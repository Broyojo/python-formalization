import PyLean.CoreLibs.InspectMod.Text
import PyLean.CoreLibs.InspectMod.Static

/-! What the registry names for Text.lean and Static.lean, with wrong functions. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- Wrong: the first line counts for the margin; the first line keeps its spaces; empty lines at the end stay; blank lines count for the margin; tabs are single characters. -/
theorem cleandocWrong :
    ¬ OnlyP CleanIs (fun s => join [10] (popFront (popEnd (match marginLoop (lines (expand 0 s)) none with | some m => (lines (expand 0 s)).map fun l : PStr => l.drop m | none => lines (expand 0 s))))) ∧
    ¬ OnlyP CleanIs (fun s => cleandoc s ++ [10]) ∧ ¬ OnlyP CleanIs (fun s => cleandoc (s.filter (· ≠ 9))) ∧
    ¬ OnlyP CleanIs (fun s => join [10] (popFront (popEnd ((lines (expand 0 s)).map lstrip)))) :=
  ⟨notOnlyP cleandocE (cs "a\n  b") (by decide +kernel), notOnlyP cleandocE (cs "a") (by decide +kernel), notOnlyP cleandocE (cs "a\n b\n\tc") (by decide +kernel), notOnlyP cleandocE (cs "a\n b\n  c") (by decide +kernel)⟩
/-- `cleandoc` of a clean text is that text, if the first line of the first text is not blank; and not for every text: the empty first line goes the first time, and the second time the spaces of the new first line. -/
def CleanRow : Prop := OnlyP CleanIs cleandoc ∧ (∀ s : PStr, solid ((lines (expand 0 s)).headD []) → cleandoc (cleandoc s) = cleandoc s) ∧
  cleandoc (cs "\n  a\n b") = cs " a\nb" ∧ cleandoc (cs " a\nb") = cs "a\nb" ∧ (type_of% cleandocWrong)
theorem cleanRow_proven : CleanRow := ⟨cleandocE, cleandoc_twice, by decide +kernel, by decide +kernel, cleandocWrong⟩
def sp0 (c : Nat) : Bool := c = 32 ∨ (9 ≤ c ∧ c ≤ 13)
/-- Wrong: a tab is one; only spaces count; the length without the white space at the end. -/
theorem indentWrong : ¬ OnlyP (IndentIs sp0) (fun s => s.length - (s.dropWhile sp0).length) ∧ ¬ OnlyP (IndentIs sp0) (indentsize (· = 32)) ∧ ¬ OnlyP (IndentIs sp0) (fun s => (expand 0 s).length) :=
  ⟨notOnlyP (indentsizeE _) [9, 97] (by decide +kernel), notOnlyP (indentsizeE _) [12, 97] (by decide +kernel), notOnlyP (indentsizeE _) [97] (by decide +kernel)⟩
def IndentRow : Prop := (∀ space, OnlyP (IndentIs space) (indentsize space)) ∧ (type_of% indentWrong)
theorem indentRow_proven : IndentRow := ⟨indentsizeE, indentWrong⟩
/-- Wrong: the suffixes in the order in which they are given; the directory stays; everything after the first dot goes; the name itself if no suffix fits. -/
theorem modNameWrong : ¬ IsModName (fun l p => modLoop (basename p) l) ∧ ¬ IsModName (fun l p => modLoop p (sortSufs l)) ∧ ¬ IsModName (fun _ p => some ((basename p).takeWhile (· ≠ 46))) ∧
    ¬ IsModName (fun l p => some ((getmodulename l p).getD (basename p))) := by
  have k : ∀ (f : List PStr → PStr → Option PStr) (l : List PStr) (p : PStr), (∀ s ∈ l, s ≠ []) → f l p ≠ getmodulename l p → ¬ IsModName f := fun f l p h hn h' => hn ((h' l h p _).1 ((getmodulename_is l h p _).2 rfl)).symm
  exact ⟨k _ [cs ".so", cs ".abi3.so"] (cs "/a/b.abi3.so") (by decide) (by decide +kernel), k _ [cs ".py"] (cs "/a/b.py") (by decide) (by decide +kernel), k _ [cs ".py"] (cs "b.c.py") (by decide) (by decide +kernel),
    k _ [cs ".py"] (cs "b.txt") (by decide) (by decide +kernel)⟩
def ModNameRow : Prop := IsModName getmodulename ∧ (type_of% modNameWrong)
theorem modNameRow_proven : ModNameRow := ⟨getmodulename_is, modNameWrong⟩

/-! ### `getattr_static` -/

/-- 0 is `type`, 1 `object`; 2 a class, 3 an object of it with its own `x` = 50 and `y` = 51, where `x` is 60, a data descriptor of the class 4, and `y` is 61, of the class 5 with `__get__` only; `w` is only in the class.
6 is a metaclass with a `__dict__` of its own, 7 a class of it, 8 an object with a `__dict__` that is no slot, 9 its class. -/
def Sta : Stat Nat where
  typeOf o := match o with | 3 => 2 | 60 => 4 | 61 => 5 | 7 => 6 | 8 => 9 | 10 => 7 | _ => 0
  mro c := if c = 1 then [1] else if c = 0 ∨ c = 6 then (if c = 0 then [0, 1] else [6, 0, 1]) else [c, 1]
  dict c n := if c = 1 ∧ n = cs "__dict__" then some 70 else if c = 6 ∧ n = cs "__dict__" then some 71 else if c = 9 ∧ n = cs "__dict__" then some 72 else if c = 2 ∧ n = cs "x" then some 60 else if c = 5 ∧ n = cs "x" then some 56 else if c = 2 ∧ n = cs "y" then some 61
    else if c = 2 ∧ n = cs "w" then some 53 else if c = 7 ∧ n = cs "x" then some 54 else if c = 0 ∧ n = cs "mro" then some 55 else if (c = 4 ∨ c = 5) ∧ n = cs "__get__" then some 73 else if c = 4 ∧ n = cs "__set__" then some 74 else none
  inst o := if o = 3 then .dict fun n => if n = cs "x" then some 50 else if n = cs "y" then some 51 else none else if o = 8 then .dict fun _ => some 52 else .none
  type_ := 0
  own _ d := d = 70
  isMember _ := false
def IsStatic (f : Nat → PStr → Option Nat → Except (Exc Nat) Nat) : Prop := ∀ o a d r, StaticIs Sta o a d r ↔ r = f o a d
/-- Wrong: the instance wins always; the class wins always; the metaclass is not looked at; the dict of an instance with a `__dict__` of its own is read; a class with such a metaclass is trusted; the default is forgotten. -/
theorem staticWrong : ¬ IsStatic (fun o a d => match (instPart Sta o a).1 with | .ok (some v) => .ok v | _ => getattrStatic Sta o a d) ∧
    ¬ IsStatic (fun o a d => match checkClass Sta (instPart Sta o a).2 a with | some v => .ok v | none => getattrStatic Sta o a d) ∧
    ¬ IsStatic (fun o a d => match (instPart Sta o a).1, checkClass Sta (instPart Sta o a).2 a with | .ok none, none => (match d with | some d => .ok d | none => .error (.py "AttributeError" a)) | _, _ => getattrStatic Sta o a d) ∧
    ¬ IsStatic (getattrStatic { Sta with isMember := fun _ => true }) ∧ ¬ IsStatic (getattrStatic { Sta with own := fun _ _ => true }) ∧ ¬ IsStatic (fun o a _ => getattrStatic Sta o a none) := by
  have k : ∀ (f : Nat → PStr → Option Nat → Except (Exc Nat) Nat) (o : Nat) (a : PStr) (d : Option Nat), f o a d ≠ getattrStatic Sta o a d → ¬ IsStatic f := fun f o a d hn h' => hn ((h' o a d _).1 ((static_is Sta o a d _).2 rfl)).symm
  exact ⟨k _ 3 (cs "x") none (by decide +kernel), k _ 3 (cs "y") none (by decide +kernel), k _ 2 (cs "mro") none (by decide +kernel), k _ 8 (cs "z") none (by decide +kernel), k _ 10 (cs "x") none (by decide +kernel),
    k _ 3 (cs "z") (some 5) (by decide +kernel)⟩
/-- Wrong `_shadowed_dict`: the last one; also those that the interpreter made; none. Wrong `_check_class`: the last class; classes that cannot be trusted; a name that is there or not. Wrong `_check_instance`: never found;
no dict gives an error; the TypeError is passed over. -/
theorem staticHelpWrong : (¬ ∀ l r, ShadowIs Sta l r ↔ r = shadowMro Sta l.reverse) ∧ (¬ ∀ l r, ShadowIs Sta l r ↔ r = shadowMro { Sta with own := fun _ _ => false } l) ∧ (¬ ∀ l r, ShadowIs Sta l r ↔ r = none) ∧
    (¬ ∀ l a v, Found Sta l a v ↔ classLoop Sta a l.reverse = some v) ∧ (¬ ∀ l a v, Found Sta l a v ↔ classLoop { Sta with own := fun _ _ => true } a l = some v) ∧ (¬ ∀ l a v, Found Sta l a v ↔ (none : Option Nat) = some v) := by
  have k : ∀ (f : List Nat → Option Nat) (l : List Nat), f l ≠ shadowMro Sta l → ¬ ∀ l r, ShadowIs Sta l r ↔ r = f l := fun f l hn h => hn ((h l _).1 (shadow_is Sta l)).symm
  have q : ∀ (f : List Nat → PStr → Option Nat) (l : List Nat) (a : PStr) (v : Nat), classLoop Sta a l = some v → f l a ≠ some v → ¬ ∀ l a v, Found Sta l a v ↔ f l a = some v := fun f l a v h1 hn h => hn ((h l a v).1 (((classLoop_found Sta a l).1 v).1 h1))
  refine ⟨k _ [6, 9] (by decide +kernel), k _ [1] (by decide +kernel), k _ [6] (by decide +kernel), q (fun l a => classLoop Sta a l.reverse) [2, 5] (cs "x") 60 (by decide +kernel) ?_, ?_, q (fun _ _ => none) [2] (cs "x") 60 (by decide +kernel) (by simp)⟩
  · decide +kernel
  · intro h
    have := ((classLoop_found Sta (cs "x") [7]).1 54).2 ((h [7] (cs "x") 54).2 (by decide +kernel))
    exact absurd this (by decide +kernel)
def CheckInstanceIs {U : Type} (E : Stat U) (o : U) (a : PStr) (r : Except (Exc U) (Option U)) : Prop := match E.inst o with
  | .none => r = .ok none
  | .dict g => r = .ok (g a)
  | .other t => r = .error (.py "TypeError" (cs "descriptor 'get' for 'dict' objects doesn't apply to a '" ++ t ++ cs "' object"))
  | .fail e => r = .error e
theorem checkInstanceE {U : Type} (E : Stat U) (o : U) (a : PStr) (r : Except (Exc U) (Option U)) : CheckInstanceIs E o a r ↔ r = checkInstance E o a := by unfold CheckInstanceIs checkInstance; cases E.inst o <;> exact Iff.rfl
theorem checkInstanceWrong : (¬ ∀ o a r, CheckInstanceIs Sta o a r ↔ r = .ok none) ∧ (¬ ∀ o a r, CheckInstanceIs Sta o a r ↔ r = checkInstance { Sta with inst := fun _ => .none } o a) ∧ (¬ ∀ o a r, CheckInstanceIs Sta o a r ↔ r = checkInstance { Sta with inst := fun _ => .other [] } o a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd ((h 3 (cs "x") _).1 ((checkInstanceE Sta 3 (cs "x") _).2 rfl)) (by decide +kernel)
def StaticRow : Prop :=
  (∀ (U : Type) (_ : DecidableEq U) (E : Stat U), (∀ o a d r, StaticIs E o a d r ↔ r = getattrStatic E o a d) ∧ (∀ l r, ShadowIs E l r ↔ r = shadowMro E l) ∧ (∀ c r, ShadowIs E (E.mro c) r ↔ r = shadowed E c) ∧
    (∀ c a, (∀ v, checkClass E c a = some v ↔ Found E (E.mro c) a v) ∧ (checkClass E c a = none ↔ Missing E (E.mro c) a)) ∧ ∀ o a r, CheckInstanceIs E o a r ↔ r = checkInstance E o a) ∧
  (type_of% staticWrong) ∧ (type_of% staticHelpWrong) ∧ (type_of% checkInstanceWrong)
theorem staticRow_proven : StaticRow := ⟨fun _ _ E => ⟨static_is E, fun l _ => ⟨shadow_only E l _, fun h => h ▸ shadow_is E l⟩, fun c _ => ⟨shadow_only E (E.mro c) _, fun h => h ▸ shadow_is E (E.mro c)⟩,
  fun c a => classLoop_found E a (E.mro c), checkInstanceE E⟩, staticWrong, staticHelpWrong, checkInstanceWrong⟩

/-- `_check_class` with the question `entry.__dict__` as it is written, :1719-1723: `hook M` is what the `__getattribute__` of the metaclass `M` does for `__dict__`, if `M` has one. -/
def checkClassM {ω U : Type} [DecidableEq U] (E : Stat U) (hook : U → Option (M ω U (PStr → Option U))) (a : PStr) : List U → M ω U (Option U)
  | [] => pure none
  | c :: l => if shadowed E (E.typeOf c) = none then do
      let g ← (hook (E.typeOf c)).getD (pure (E.dict c))
      if (g a).isSome then do
        let g ← (hook (E.typeOf c)).getD (pure (E.dict c))
        match g a with | some v => pure (some v) | none => err "KeyError" a
      else checkClassM E hook a l
    else checkClassM E hook a l
/-- The search changes nothing outside. -/
def NoCode : Prop := ∀ (ω U : Type) (_ : DecidableEq U) (E : Stat U) (hook : U → Option (M ω U (PStr → Option U))) (a : PStr) (l : List U) (s : ω), (checkClassM E hook a l s).2 = s
/-- False: the metaclass `type` of the class 2 is one that writes down each call. -/
theorem noCode_refuted : ¬ NoCode := fun h => absurd (h Nat Nat inferInstance Sta (fun _ => some fun s => (.ok (Sta.dict 2), s + 1)) (cs "w") [2] 0) (by decide +kernel)
/-- Without such a metaclass nothing runs, and the result is that of `_check_class` above. -/
theorem checkClassM_plain {ω U : Type} [DecidableEq U] (E : Stat U) (hook : U → Option (M ω U (PStr → Option U))) (a : PStr) : ∀ (l : List U) (s : ω), (∀ c ∈ l, hook (E.typeOf c) = none) → checkClassM E hook a l s = (.ok (classLoop E a l), s)
  | [], s, _ => rfl
  | c :: l, s, h => by
    have ih := checkClassM_plain E hook a l s fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold checkClassM classLoop
    by_cases h1 : shadowed E (E.typeOf c) = none
    · rw [if_pos h1, h c (by simp), Option.getD_none, bind_run, pure_run]
      dsimp only
      cases hd : E.dict c a with
      | none => simp [h1, ih]
      | some v => simp [h1, bind_run, pure_run, hd]
    · rw [if_neg h1, ih]; simp [h1]
def StaticQuiet : Prop := ∀ (ω U : Type) (_ : DecidableEq U) (E : Stat U) (hook : U → Option (M ω U (PStr → Option U))) (a : PStr) (l : List U) (s : ω), (∀ c ∈ l, hook (E.typeOf c) = none) →
  checkClassM E hook a l s = (.ok (classLoop E a l), s)
theorem staticQuiet_proven : StaticQuiet := fun _ _ _ E hook a => checkClassM_plain E hook a
end PyLean.CoreLibs.InspectMod
