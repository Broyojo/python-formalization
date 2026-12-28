import PyLean.CoreLibs.ValMod.InVal

/-! # Wrong bodies for `InVal.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Ins.Wrong

open PyLean.CoreLibs.ValMod.Ins

/-! `_findclass`: the objects are texts, an attribute adds its name -/

def mods (t : T) : Option T := if t = [109] then some [77] else none
def ga (o n : T) : Except Nat T := if n = [] then .error 7 else .ok (o ++ 46 :: n)
def fA : FnO Nat := ⟨.ok (some [109]), .ok [65, 46, 102]⟩   -- m, "A.f"

/-- The last name is followed too (the note's): the method, not its class. -/
def fcLast (mods : T → Option T) (ga : T → T → Except Nat T) (ic : T → Bool) (f : FnO Nat) : Except Nat (Option T) := do
  match (← f.modName).bind mods with
  | none => return none
  | some c => do
    let c ← follow ga c (splitDot (← f.qual))
    return if ic c then some c else none
/-- `rpartition('.')[0]` as one name: right for a class of the module, not for one inside a class. -/
def fcOne (mods : T → Option T) (ga : T → T → Except Nat T) (ic : T → Bool) (f : FnO Nat) : Except Nat (Option T) := do
  match (← f.modName).bind mods with
  | none => return none
  | some c => do
    let c ← ga c (joinDot (splitDot (← f.qual)).dropLast)
    return if ic c then some c else none
/-- No test for a class. -/
def fcAny (mods : T → Option T) (ga : T → T → Except Nat T) (_ : T → Bool) (f : FnO Nat) : Except Nat (Option T) :=
  findClass mods ga (fun _ => true) f

theorem fc_ex {F} (h : FindClassSpec (E := Nat) (O := T) F) (ic : T → Bool) :
    F mods ga ic fA = .ok (if ic [77, 46, 65] = true then some [77, 46, 65] else none) :=
  (((h.2 mods ga ic fA).2.2 _ _ rfl rfl).2 [[65]] [102] _ (by decide) rfl (.step rfl .done)).2 _ rfl

theorem not_fcLast : ¬ FindClassSpec (E := Nat) (O := T) fcLast := fun h =>
  absurd (congrArg Except.toOption (fc_ex h fun _ => true)) (by decide)
theorem not_fcAny : ¬ FindClassSpec (E := Nat) (O := T) fcAny := fun h =>
  absurd (congrArg Except.toOption (fc_ex h fun _ => false)) (by decide)
theorem not_fcOne : ¬ FindClassSpec (E := Nat) (O := T) fcOne := fun h => by
  have := (((h.2 mods ga (fun _ => true) ⟨.ok (some [109]), .ok [65, 46, 66, 46, 102]⟩).2.2 _ _ rfl rfl).2
    [[65], [66]] [102] _ (by decide) rfl (.step rfl (.step rfl .done))).2 _ rfl
  -- "A.B" as one name gives here the same text: with an object that has no attribute "A.B" it fails
  have h2 := (((h.2 mods (fun o n => if 46 ∈ n then .error 9 else ga o n) (fun _ => true)
    ⟨.ok (some [109]), .ok [65, 46, 66, 46, 102]⟩).2.2 _ _ rfl rfl).2
    [[65], [66]] [102] _ (by decide) rfl (.step rfl (.step rfl .done))).2 _ rfl
  exact absurd (congrArg Except.toOption h2) (by decide)

/-! `findsource` -/

/-- One file "f" with two lines, and nothing that fails. -/
def P0 : Src Unit Nat Unit := ⟨fun s => (s, .ok (some [102])), fun s => (s, .ok [102]), fun _ s => (s, .ok ()),
  fun _ s => (s, .ok none), fun _ _ s => (s, .ok [[1], [2]]), fun _ s => (s, .ok [])⟩

theorem fs_ex {F} (h : FindSourceSpec (S := Unit) (E := Nat) (Md := Unit) F) (ob : Ob) (n : Int) (hn : FirstLine ob n) :
    F P0 ob () = if n ≤ 2 then ((), .ok ([[1], [2]], n - 1)) else ((), .error (.new "OSError" (cs "lineno is out of bounds"))) := by
  have := ((h P0 ob () ()).2.2 [102] (.source rfl (by decide) rfl)).2.2.2 () [[1], [2]] (.got (m := none) rfl rfl (by simp)) (by decide)
  by_cases hle : n ≤ 2
  · rw [if_pos hle]; exact this.2.1 n hn hle
  · rw [if_neg hle]; exact this.2.2.1 n hn (by simp only [List.length_cons, List.length_nil]; omega)

/-- The end of the body with another rule for the line. -/
def fsWith (e : Ob → List T → SM Unit Nat (List T × Int)) (P : Src Unit Nat Unit) (ob : Ob) : SM Unit Nat (List T × Int) := do
  let f ← fileP P
  let ls ← linesP P ob f
  e ob ls

/-- `__firstlineno__` and `co_firstlineno` as they are, counted from 1 (the note's). -/
def fsOne := fsWith fun ob ls => do let r ← endP ob ls; return (r.1, match ob with | .module _ => 0 | _ => r.2 + 1)
/-- `lnum > len(lines)`. -/
def fsBound := fsWith fun ob ls s =>
  match ob with
  | .code c => if c.first - 1 > ls.length then endP ob ls s else (s, .ok (ls, c.first - 1))
  | _ => endP ob ls s
/-- A method is not unwrapped. -/
def fsMeth := fsWith fun ob ls => match ob with
  | .method _ => osErr "could not find code object"
  | _ => endP ob ls

def lineOf (r : Unit × Except (Err Nat) (List T × Int)) : Option Int := r.2.toOption.map (·.2)

theorem not_fsOne : ¬ FindSourceSpec (S := Unit) (E := Nat) (Md := Unit) fsOne := fun h => by
  have := fs_ex h (.cls (.int 2) none) 2 .cls
  exact absurd (congrArg lineOf this) (by decide)
theorem not_fsBound : ¬ FindSourceSpec (S := Unit) (E := Nat) (Md := Unit) fsBound := fun h => by
  have := fs_ex h (.code ⟨0, 3⟩) 3 (.code .code)
  exact absurd (congrArg lineOf this) (by decide)
theorem not_fsMeth : ¬ FindSourceSpec (S := Unit) (E := Nat) (Md := Unit) fsMeth := fun h => by
  have := fs_ex h (.method (.func ⟨0, 1⟩)) 1 (.method .func)
  exact absurd (congrArg lineOf this) (by decide)

/-! `formatannotation` -/

def outT (r : Except (Err Nat) T) : Option T := r.toOption
def cls (m : Mv) (q : T) : Ann Nat := ⟨.type q, m, .error 0⟩

/-- The name without the dot (the note's). -/
def fmNoDot (a : Ann Nat) (b : Mv) (q : Bool) : Except (Err Nat) T := do
  let r ← fmtAnn a b q
  match a.kind, a.mod with
  | .type n, .text m => return if r = m ++ cs "." ++ n then m ++ n else r
  | _, _ => return r
/-- `base_module` is not looked at. -/
def fmBase (a : Ann Nat) (_ : Mv) (q : Bool) : Except (Err Nat) T := fmtAnn a .missing q
/-- `repr(annotation).replace('typing.', '')`: also inside of a longer name. -/
def fmReplace (a : Ann Nat) (b : Mv) (q : Bool) : Except (Err Nat) T :=
  if a.mod = .text (cs "typing") then match a.repr with
    | .ok r => .ok (rep r.length r)
    | .error e => .error (.out e)
  else fmtAnn a b q
where rep : Nat → T → T
  | 0, s => s
  | _ + 1, [] => []
  | n + 1, c :: s => if (cs "typing.").isPrefixOf (c :: s) then rep n ((c :: s).drop 7) else c :: rep n s

theorem not_fmNoDot : ¬ FmtSpec (E := Nat) fmNoDot := fun h => by
  have := ((((h.2 (cls (.text [109]) [65]) .none true).2 (.inl rfl)).2 (by decide)).2.1 _ rfl).2 (by decide) (by decide)
  exact absurd (congrArg outT (this.1 _ rfl)) (by decide)
theorem not_fmBase : ¬ FmtSpec (E := Nat) fmBase := fun h => by
  have := ((((h.2 (cls (.text [109]) [65]) (.text [109]) true).2 (.inl rfl)).2 (by decide)).2.1 _ rfl).1 (.inr rfl)
  exact absurd (congrArg outT this) (by decide)
/-- `my.typing.X` keeps its name. -/
theorem not_fmReplace : ¬ FmtSpec (E := Nat) fmReplace := fun h => by
  have := (((h.2 ⟨.other, .text (cs "typing"), .ok (cs "a.typing.X")⟩ .none true).2 (.inl rfl)).1 rfl).2 _
    [cs "a.typing.X"] [cs "a.typing.X"] rfl
    (List.append_nil (cs "a.typing.X") ▸ Pieces.run (r := cs "a.typing.X") (s := []) (by decide) (by decide +kernel) (by simp) .nil)
    (.cons (.inr ⟨rfl, fun u hu => by have := congrArg List.head? hu; simp [cs] at this⟩) .nil)
  exact absurd (congrArg outT this) (by decide)

/-! `_signature_from_builtin`: a signature is what `_signature_fromstr` was given -/

def B0 : Bi Nat (Nat × Nat × T × Bool) Nat := ⟨fun o => .ok (o != 0), fun o => .ok (if o = 1 then some [] else some [40, 41]),
  fun _ => .ok [60, 62], fun c f t s => .ok (c, f, t, s)⟩

/-- `skip_bound_arg` is not passed on (the note's). -/
def fbSkip (P : Bi Nat (Nat × Nat × T × Bool) Nat) (c f : Nat) (_ : Bool) := fromBuiltin P c f true
/-- `cls` and `func` change places. -/
def fbSwap (P : Bi Nat (Nat × Nat × T × Bool) Nat) (c f : Nat) (s : Bool) := fromBuiltin { P with fromstr := fun a b => P.fromstr b a } c f s
/-- An empty text signature is parsed. -/
def fbEmpty (P : Bi Nat (Nat × Nat × T × Bool) Nat) (c f : Nat) (s : Bool) : Except (Err Nat) (Nat × Nat × T × Bool) :=
  match P.sigText f with
  | .ok (some []) => lift (P.fromstr c f [] s)
  | _ => fromBuiltin P c f s

theorem not_fbSkip : ¬ FromBuiltinSpec (O := Nat) (Sg := Nat × Nat × T × Bool) (E := Nat) fbSkip := fun h => by
  have := ((h B0 5 2 false).2.2 rfl).2.2 [40, 41] rfl (by decide)
  exact absurd (congrArg Except.toOption this) (by decide)
theorem not_fbSwap : ¬ FromBuiltinSpec (O := Nat) (Sg := Nat × Nat × T × Bool) (E := Nat) fbSwap := fun h => by
  have := ((h B0 5 2 false).2.2 rfl).2.2 [40, 41] rfl (by decide)
  exact absurd (congrArg Except.toOption this) (by decide)
theorem not_fbEmpty : ¬ FromBuiltinSpec (O := Nat) (Sg := Nat × Nat × T × Bool) (E := Nat) fbEmpty := fun h => by
  have := (((h B0 5 1 false).2.2 rfl).2.1 (.inr rfl)).1 _ rfl
  exact absurd (congrArg Except.toOption this) (by decide)

end PyLean.CoreLibs.ValMod.Ins.Wrong

namespace PyLean.CoreLibs.ValMod.Ins

def FindClassValues : Prop := ∀ E O : Type, FindClassSpec (E := E) (O := O) findClass
theorem findClassValues : FindClassValues := fun _ _ => findClass_spec
def FindSourceValues : Prop := ∀ S E Md : Type, FindSourceSpec (S := S) (E := E) (Md := Md) findSource
theorem findSourceValues : FindSourceValues := fun _ _ _ => findSource_spec
def FmtValues : Prop := ∀ E : Type, FmtSpec (E := E) fmtAnn
theorem fmtValues : FmtValues := fun _ => fmtAnn_spec
def FromBuiltinValues : Prop := ∀ O Sg E : Type, FromBuiltinSpec (O := O) (Sg := Sg) (E := E) fromBuiltin
theorem fromBuiltinValues : FromBuiltinValues := fun _ _ _ => fromBuiltin_spec

end PyLean.CoreLibs.ValMod.Ins
