import PyLean.CoreLibs.TypingMod.Rows6

/-! What the registry names for Lib/typing.py, seventh part: the special aliases (`List`, `Callable`, `Tuple`), `copy_with`, `__reduce__`, `get_origin` and `get_args`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `_SpecialGenericAlias.__getitem__` -/

/-- The items as `_type_check` gives them; if they are fewer than `_nparams`, the last ones of `_defaults` come after them, if these are enough. With `_nparams` arguments the alias of the origin, with the name and `_inst` of the special alias; else a TypeError: for an alias without parameters, or with the two numbers. -/
def SgaIs (i : Sga × Ob) (r : R Ob) : Prop := After ((items i.2).mapM fun a => typeCheck E a { msg := cs "Parameters to generic types must be types." }) r fun l =>
  ∀ ps, ((∃ u v, i.1.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = i.1.nparams ∧ ps = l ++ v) ∨ (¬ (∃ u v, i.1.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = i.1.nparams)) ∧ ps = l) →
    ((ps.length : Int) = i.1.nparams → GenIs E (.plain, i.1.origin, ps, some i.1.name, i.1.inst) r) ∧
    ((ps.length : Int) ≠ i.1.nparams → (i.1.nparams = 0 → r = .error ("TypeError", cs "typing." ++ cs i.1.name ++ cs " is not a generic class")) ∧
      (i.1.nparams ≠ 0 → r = .error ("TypeError", cs "Too " ++ cs (if (ps.length : Int) > i.1.nparams then "many" else "few") ++ cs " arguments for " ++ (cs "typing." ++ cs i.1.name) ++ cs "; actual " ++ num ps.length ++ cs ", expected " ++
        (if i.1.defaults = [] then num i.1.nparams else cs "at least " ++ num (i.1.nparams - i.1.defaults.length)))))
def sgaPs (s : Sga) (l : List Ob) : List Ob := if s.defaults ≠ [] ∧ (l.length : Int) < s.nparams ∧ (l.length : Int) + s.defaults.length ≥ s.nparams then l ++ s.defaults.drop ((s.defaults.length : Int) + ((l.length : Int) - s.nparams)).toNat else l
theorem sgaPs_iff (s : Sga) (l ps : List Ob) : ((∃ u v, s.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = s.nparams ∧ ps = l ++ v) ∨ (¬ (∃ u v, s.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = s.nparams)) ∧ ps = l) ↔ ps = sgaPs s l := by
  unfold sgaPs
  by_cases h : s.defaults ≠ [] ∧ (l.length : Int) < s.nparams ∧ (l.length : Int) + s.defaults.length ≥ s.nparams
  · rw [if_pos h]
    have hv : ∀ u v, s.defaults = u ++ v → (l.length : Int) + v.length = s.nparams → v = s.defaults.drop ((s.defaults.length : Int) + ((l.length : Int) - s.nparams)).toNat := by
      intro u v e hl
      have h1 : ((s.defaults.length : Int) + ((l.length : Int) - s.nparams)).toNat = u.length := by rw [e]; simp; omega
      rw [h1, e]; simp
    have hx : ∃ u v, s.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = s.nparams := by
      refine ⟨s.defaults.take ((s.defaults.length : Int) + ((l.length : Int) - s.nparams)).toNat, s.defaults.drop ((s.defaults.length : Int) + ((l.length : Int) - s.nparams)).toNat, (List.take_append_drop ..).symm, fun k => ?_, by simp; omega⟩
      have := List.drop_eq_nil_iff.1 k; omega
    constructor
    · rintro (⟨u, v, e, _, hl, rfl⟩ | ⟨h1, _⟩)
      · rw [← hv u v e hl]
      · exact absurd hx h1
    · rintro rfl; obtain ⟨u, v, e, h1, hl⟩ := hx; exact .inl ⟨u, v, e, h1, hl, by rw [← hv u v e hl]⟩
  · rw [if_neg h]
    have hx : ¬ ∃ u v, s.defaults = u ++ v ∧ v ≠ [] ∧ (l.length : Int) + v.length = s.nparams := by
      rintro ⟨u, v, e, h1, hl⟩
      have h2 : 0 < v.length := List.length_pos_iff.2 h1
      exact h ⟨by rw [e]; simp [h1], by omega, by rw [e]; simp; omega⟩
    constructor
    · rintro (⟨u, v, e, h1, hl, _⟩ | ⟨_, rfl⟩)
      · exact absurd ⟨u, v, e, h1, hl⟩ hx
      · rfl
    · rintro rfl; exact .inr ⟨hx, rfl⟩
theorem sgaE : OnlyP (SgaIs E) (fun i => i.1.getitem E i.2) := by
  rintro ⟨s, x⟩ r; unfold SgaIs Sga.getitem; dsimp only
  rw [← after_iff]; refine after_congr fun l => ?_
  simp only [sgaPs_iff, forall_eq]
  show _ ↔ r = (if ((sgaPs s l).length : Int) ≠ s.nparams then
    if s.nparams = 0 then tErr (tyRep s.name ++ cs " is not a generic class")
    else tErr (cs "Too " ++ cs (if ((sgaPs s l).length : Int) > s.nparams then "many" else "few") ++ cs " arguments for " ++ tyRep s.name ++ cs "; actual " ++ cs (toString ((sgaPs s l).length : Int)) ++ cs ", expected " ++ (if s.defaults ≠ [] then cs "at least " ++ cs (toString (s.nparams - (s.defaults.length : Int))) else cs (toString s.nparams)))
  else s.copyWith E (sgaPs s l))
  by_cases h : ((sgaPs s l).length : Int) = s.nparams
  · rw [if_neg (c := ((sgaPs s l).length : Int) ≠ s.nparams) fun k => k h]; simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]; exact genE E _ r
  · rw [if_pos (c := ((sgaPs s l).length : Int) ≠ s.nparams) h]; simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    by_cases h0 : s.nparams = 0
    · rw [if_pos h0]; simp only [h0, true_implies, not_true_eq_false, false_implies, and_true]; rfl
    · rw [if_neg h0]; simp only [h0, false_implies, not_false_eq_true, true_implies, true_and]
      by_cases hd : s.defaults = [] <;> simp only [hd, if_pos, not_true_eq_false, not_false_eq_true, if_false, if_true, reduceIte] <;> rfl
def genS : Sga := ⟨.cls 26, 3, "Generator", true, [noneType, noneType]⟩
def listS : Sga := ⟨listT, 1, "List", false, []⟩
/-- Wrong: no defaults; the first defaults; the defaults also with more missing; `_inst` always true; the name of the class; the items are not checked; the origin with one parameter for each number; the text without the defaults. -/
theorem sgaWrong : let S := SgaIs E0; let f := fun (i : Sga × Ob) => i.1.getitem E0 i.2;
    ¬ OnlyP S (fun i => f ({ i.1 with defaults := [] }, i.2)) ∧ ¬ OnlyP S (fun i => f ({ i.1 with defaults := i.1.defaults.reverse }, i.2)) ∧ ¬ OnlyP S (fun i => if (items i.2).length = 0 then .ok (.gen .plain i.1.origin i.1.defaults (some i.1.name) i.1.inst) else f i) ∧ ¬ OnlyP S (fun i => f ({ i.1 with inst := true }, i.2)) ∧
    ¬ OnlyP S (fun i => do let _ ← f i; mkGen E0 .plain i.1.origin (items i.2) none i.1.inst) ∧ ¬ OnlyP S (fun i => do let _ ← f i; mkGen E0 .plain i.1.origin (sgaPs i.1 (items i.2)) (some i.1.name) i.1.inst) ∧ ¬ OnlyP S (fun i => match f i with | .error _ => mkGen E0 .plain i.1.origin (items i.2) (some i.1.name) i.1.inst | r => r) :=
  ⟨notOnlyP (sgaE E0) (genS, intT) (by decide +kernel), notOnlyP (sgaE E0) ({ genS with defaults := [noneType, intT] }, .tup [intT, intT]) (by decide +kernel), notOnlyP (sgaE E0) (genS, .tup []) (by decide +kernel), notOnlyP (sgaE E0) (listS, intT) (by decide +kernel), notOnlyP (sgaE E0) (listS, intT) (by decide +kernel), notOnlyP (sgaE E0) (listS, .none) (by decide +kernel), notOnlyP (sgaE E0) (listS, .tup []) (by decide +kernel)⟩

/-! ### `Callable[...]` and `Tuple[...]` -/

/-- `_CallableType.__getitem_inner__`: the result as `_type_check` gives it, before the arguments; for `...` the alias with `...` first; for a tuple its items as `_type_convert` gives them, or the one object that is no tuple, and then the result. The alias is a `_CallableGenericAlias`. -/
def CallInnerIs (i : Sga × Ob × Ob) (r : R Ob) : Prop := ∀ m, CheckIs E (i.2.2, { msg := cs "Callable[args, result]: result must be a type." }) m → After m r fun b =>
  (i.2.1 = .ell → GenIs E (.callable, i.1.origin, [typingEll, b], some i.1.name, i.1.inst) r) ∧
  (i.2.1 ≠ .ell → ∀ l, (i.2.1 = .tup l ∨ (∀ t, i.2.1 ≠ .tup t) ∧ l = [i.2.1]) → After (l.mapM fun a => typeConvert E a none false none) r fun m => GenIs E (.callable, i.1.origin, m ++ [b], some i.1.name, i.1.inst) r)
theorem items_iff (x : Ob) (l : List Ob) : (x = .tup l ∨ (∀ t, x ≠ .tup t) ∧ l = [x]) ↔ l = items x := by
  cases x with
  | tup t => simp [items, eq_comm]
  | _ => simp [items]
theorem callInnerE : OnlyP (CallInnerIs E) (fun i => i.1.callInner E i.2.1 i.2.2) := by
  rintro ⟨s, a, x⟩ r; unfold CallInnerIs Sga.callInner; dsimp only
  rw [viaE (checkE E) (x, _) fun m => After m r _, ← after_iff]; refine after_congr fun b => ?_
  simp only [items_iff, forall_eq]
  by_cases h : a = .ell
  · rw [if_pos h]; simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]; exact genE E _ r
  · rw [if_neg h]; simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    exact (after_congr fun m => genE E (.callable, s.origin, m ++ [b], some s.name, s.inst) r).trans (after_iff _ _ fun m => s.callCopy E (m ++ [b]))
/-- `_CallableType.__getitem__`: a tuple of two, with a list as the first one made a tuple; else a TypeError. -/
def CallIs (i : Sga × Ob) (r : R Ob) : Prop :=
  (∀ a b, i.2 = .tup [a, b] → (∀ l, a = .lst l → CallInnerIs E (i.1, .tup l, b) r) ∧ ((∀ l, a ≠ .lst l) → CallInnerIs E (i.1, a, b) r)) ∧
  ((∀ a b, i.2 ≠ .tup [a, b]) → r = .error ("TypeError", cs "Callable must be used as Callable[[arg, ...], result]."))
theorem callE : OnlyP (CallIs E) (fun i => i.1.callGetitem E i.2) := by
  rintro ⟨s, x⟩ r; unfold CallIs; dsimp only
  by_cases h : ∃ a b, x = .tup [a, b]
  · obtain ⟨a, b, rfl⟩ := h
    have hx : (∀ c d : Ob, Ob.tup [a, b] ≠ .tup [c, d]) ↔ False := ⟨fun h => h a b rfl, False.elim⟩
    simp only [hx, false_implies, and_true, callInnerE E _ r]
    have e : ∀ P : Ob → Ob → Prop, (∀ c d, Ob.tup [a, b] = .tup [c, d] → P c d) ↔ P a b := fun P => ⟨fun k => k a b rfl, fun k c d h => by cases h; exact k⟩
    rw [e]; cases a with
    | lst l =>
      have hx : (∀ t : List Ob, Ob.lst l ≠ .lst t) ↔ False := ⟨fun h => h l rfl, False.elim⟩
      simp only [hx, false_implies, and_true, Ob.lst.injEq, forall_eq']; rfl
    | _ => simp [Sga.callGetitem]
  · have h1 : ∀ a b, x ≠ .tup [a, b] := fun a b e => h ⟨a, b, e⟩
    have e : s.callGetitem E x = .error ("TypeError", cs "Callable must be used as Callable[[arg, ...], result].") := by
      unfold Sga.callGetitem; split
      · exact absurd rfl (h1 _ _)
      · rfl
    rw [e]; exact ⟨fun k => k.2 h1, fun k => ⟨fun a b e => absurd e (h1 a b), fun _ => k⟩⟩
/-- `_TupleType.__getitem__`: with `...` as the last of two or more items, the items before it as `_type_check` gives them, and `...`; else all items. -/
def TupleIs (i : Sga × Ob) (r : R Ob) : Prop := ∀ l, (i.2 = .tup l ∨ (∀ t, i.2 ≠ .tup t) ∧ l = [i.2]) →
  (∀ u, u ≠ [] → l = u ++ [.ell] → After (u.mapM fun a => typeCheck E a { msg := cs "Tuple[t, ...]: t must be a type." }) r fun m => GenIs E (.plain, i.1.origin, m ++ [typingEll], some i.1.name, i.1.inst) r) ∧
  ((∀ u, u ≠ [] → l ≠ u ++ [.ell]) → After (l.mapM fun a => typeCheck E a { msg := cs "Tuple[t0, t1, ...]: each t must be a type." }) r fun m => GenIs E (.plain, i.1.origin, m, some i.1.name, i.1.inst) r)
theorem tupleE : OnlyP (TupleIs E) (fun i => i.1.tupleGetitem E i.2) := by
  rintro ⟨s, x⟩ r; unfold TupleIs Sga.tupleGetitem; dsimp only
  simp only [items_iff, forall_eq]
  generalize items x = l
  have hc : (l.length ≥ 2 ∧ l.getLast? = some .ell) ↔ ∃ u, u ≠ [] ∧ l = u ++ [.ell] := by
    constructor
    · rintro ⟨h1, h2⟩; obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h2; exact ⟨u, fun e => by rw [e] at h1; simp at h1, rfl⟩
    · rintro ⟨u, h1, rfl⟩; exact ⟨by have := List.length_pos_iff.2 h1; simp; omega, by simp⟩
  by_cases h : l.length ≥ 2 ∧ l.getLast? = some .ell
  · rw [if_pos h]; obtain ⟨u, hu, rfl⟩ := hc.1 h
    have h1 : ¬ ∀ v, v ≠ [] → u ++ [.ell] ≠ v ++ [Ob.ell] := fun k => k u hu rfl
    have h2 : ∀ P : List Ob → Prop, (∀ v, v ≠ [] → u ++ [Ob.ell] = v ++ [.ell] → P v) ↔ P u := fun P => ⟨fun k => k u hu rfl, fun k v _ e => by have := List.append_inj' e rfl; rw [← this.1]; exact k⟩
    simp only [h1, false_implies, and_true, h2, List.dropLast_concat]
    exact (after_congr fun m => genE E (.plain, s.origin, m ++ [typingEll], some s.name, s.inst) r).trans (after_iff _ _ fun m => s.copyWith E (m ++ [typingEll]))
  · rw [if_neg h]
    have h1 : ∀ v, v ≠ [] → l ≠ v ++ [Ob.ell] := fun v hv e => h (hc.2 ⟨v, hv, e⟩)
    refine Iff.trans ?_ ((after_congr fun m => genE E (.plain, s.origin, m, some s.name, s.inst) r).trans (after_iff _ _ fun m => s.copyWith E m))
    exact ⟨fun k => k.2 h1, fun k => ⟨fun v hv e => absurd e (h1 v hv), fun _ => k⟩⟩
def callS : Sga := ⟨abcCallable, 2, "Callable", true, []⟩
def tupS : Sga := ⟨tupleT, -1, "Tuple", false, []⟩
/-- Wrong `__getitem_inner__`: the arguments are checked and not only converted; the arguments before the result; `...` is no argument at all; the result is not converted; a plain alias. Wrong `Callable[...]`: a list of three is good; a list stays a list; any pair whose first is no list is refused. Wrong `Tuple[...]`: `...` alone is good; `...` at the first place is good; the item is not converted; only two items. -/
theorem callWrong : (let S := CallInnerIs E0; let f := fun (i : Sga × Ob × Ob) => i.1.callInner E0 i.2.1 i.2.2;
      ¬ OnlyP S (fun i => do let _ ← (items i.2.1).mapM fun a => typeCheck E0 a { msg := [] }; f i) ∧ ¬ OnlyP S (fun i => do let _ ← (items i.2.1).mapM fun a => typeConvert E0 a none false none; f i) ∧ ¬ OnlyP S (fun i => f (i.1, (if i.2.1 = .ell then .tup [] else i.2.1), i.2.2)) ∧
      ¬ OnlyP S (fun i => if i.2.2 = .none then .ok (.gen .callable i.1.origin [.ell, .none] none true) else f i) ∧ ¬ OnlyP S (fun i => do let r ← f i; pure (match r with | .gen _ o a n b => .gen .plain o a n b | r => r))) ∧
    (let S := CallIs E0; let f := fun (i : Sga × Ob) => i.1.callGetitem E0 i.2;
      ¬ OnlyP S (fun i => match i.2 with | .tup [a, b, _] => f (i.1, .tup [a, b]) | _ => f i) ∧ ¬ OnlyP S (fun i => match i.2 with | .tup [a, b] => i.1.callInner E0 a b | _ => f i) ∧ ¬ OnlyP S (fun i => match i.2 with | .tup [.lst _, _] => f i | _ => .error ("TypeError", cs "Callable must be used as Callable[[arg, ...], result]."))) ∧
    (let S := TupleIs E0; let f := fun (i : Sga × Ob) => i.1.tupleGetitem E0 i.2;
      ¬ OnlyP S (fun i => if i.2 = .tup [.ell] then .ok (.gen .plain i.1.origin [] none true) else f i) ∧ ¬ OnlyP S (fun i => match i.2 with | .tup l => f (i.1, .tup l.reverse) | _ => f i) ∧ ¬ OnlyP S (fun i => do let _ ← f i; mkGen E0 .plain i.1.origin (items i.2) (some i.1.name) i.1.inst) ∧
      ¬ OnlyP S (fun i => match i.2 with | .tup [_, _, .ell] => .error ("TypeError", []) | _ => f i)) :=
  ⟨⟨notOnlyP (callInnerE E0) (callS, .form "Final", intT) (by decide +kernel), notOnlyP (callInnerE E0) (callS, .str (cs "("), .tup []) (by decide +kernel), notOnlyP (callInnerE E0) (callS, .ell, intT) (by decide +kernel), notOnlyP (callInnerE E0) (callS, .ell, .none) (by decide +kernel), notOnlyP (callInnerE E0) (callS, .ell, intT) (by decide +kernel)⟩,
    ⟨notOnlyP (callE E0) (callS, .tup [.ell, intT, intT]) (by decide +kernel), notOnlyP (callE E0) (callS, .tup [.lst [], intT]) (by decide +kernel), notOnlyP (callE E0) (callS, .tup [.ell, intT]) (by decide +kernel)⟩,
    ⟨notOnlyP (tupleE E0) (tupS, .tup [.ell]) (by decide +kernel), notOnlyP (tupleE E0) (tupS, .tup [.ell, intT]) (by decide +kernel), notOnlyP (tupleE E0) (tupS, .none) (by decide +kernel), notOnlyP (tupleE E0) (tupS, .tup [intT, intT, .ell]) (by decide +kernel)⟩⟩
def SgaRow : Prop := (∀ E : Env, OnlyP (SgaIs E) (fun i => i.1.getitem E i.2) ∧ OnlyP (CallInnerIs E) (fun i => i.1.callInner E i.2.1 i.2.2) ∧ OnlyP (CallIs E) (fun i => i.1.callGetitem E i.2) ∧ OnlyP (TupleIs E) (fun i => i.1.tupleGetitem E i.2)) ∧ (type_of% sgaWrong) ∧ (type_of% callWrong)
theorem sgaRow_proven : SgaRow := ⟨fun E => ⟨sgaE E, callInnerE E, callE E, tupleE E⟩, sgaWrong, callWrong⟩

/-! ### `copy_with` -/

/-- An alias of typing. -/
abbrev Alias := { a : Ob // isGen a = true }
/-- The arguments of an alias of typing: those of a `_GenericAlias`, and the origin of an `_AnnotatedAlias`. -/
def ConcatCopy (i : Ob × List Ob) (r : R Ob) : Prop := ∀ o args name inst, i.1 = .gen .concat o args name inst →
  (i.2 = [] → r = .error ("IndexError", cs "tuple index out of range")) ∧ ∀ l a, i.2 = l ++ [a] → (∀ t, a = .lst t ∨ a = .tup t → r = .ok (.tup (l ++ t))) ∧
    (∀ o' l' n' b', a = .gen .concat o' l' n' b' → GenIs E (.concat, o, l ++ l', name, inst) r) ∧ ((∀ t, a ≠ .lst t ∧ a ≠ .tup t) → (∀ o' l' n' b', a ≠ .gen .concat o' l' n' b') → GenIs E (.concat, o, i.2, name, inst) r)
/-- `copy_with`: of a `_GenericAlias` a new alias of the same class, origin, name and `_inst` with the arguments; of `Concatenate` a tuple if the last argument is a list or a tuple, and the arguments of a `Concatenate` in its place if the last one is one; of an `_AnnotatedAlias` one with the only argument as the origin and the same metadata, or an AssertionError. -/
def CopyIs (i : Alias × List Ob) (r : R Ob) : Prop :=
  (∀ k o args name inst, i.1.1 = .gen k o args name inst → k ≠ .concat → GenIs E (k, o, i.2, name, inst) r) ∧ ConcatCopy E (i.1.1, i.2) r ∧
  ∀ o md, i.1.1 = .ann o md → (∀ a, i.2 = [a] → AnnIs E (a, md) r) ∧ (i.2.length ≠ 1 → r = .error ("AssertionError", []))
theorem copyE : OnlyP (CopyIs E) (fun i => copyWith E i.1.1 i.2) := by
  rintro ⟨⟨a, ha⟩, new⟩ r; unfold CopyIs ConcatCopy; dsimp only
  cases a with
  | gen k o args n b =>
    by_cases hk : k = .concat
    · subst hk
      have e : copyWith E (.gen .concat o args n b) new = match new.getLast? with
          | some (.lst l) | some (.tup l) => .ok (.tup (new.dropLast ++ l))
          | some x => if isConcat x then mkGen E .concat o (new.dropLast ++ genArgs x) n b else mkGen E .concat o new n b
          | none => .error ("IndexError", cs "tuple index out of range") := rfl
      have hq : ∀ P : Ob → List Ob → Option String → Bool → Prop, (∀ o' args' n' b', Ob.gen .concat o args n b = .gen .concat o' args' n' b' → P o' args' n' b') ↔ P o args n b := fun P => ⟨fun k => k _ _ _ _ rfl, fun k _ _ _ _ h => by cases h; exact k⟩
      rw [hq]
      have h1 : ∀ k' o' args' name inst, Ob.gen .concat o args n b = .gen k' o' args' name inst → k' ≠ .concat → GenIs E (k', o', new, name, inst) r := fun _ _ _ _ _ h h2 => by cases h; exact absurd rfl h2
      have h2 : ∀ o' md, Ob.gen .concat o args n b = .ann o' md → (∀ a, new = [a] → AnnIs E (a, md) r) ∧ (new.length ≠ 1 → r = .error ("AssertionError", [])) := fun _ _ h => by cases h
      refine Iff.trans ⟨fun k => k.2.1, fun k => ⟨h1, k, h2⟩⟩ ?_
      rcases List.eq_nil_or_concat new with rfl | ⟨l, a, rfl⟩
      · exact ⟨fun k => k.1 rfl, fun k => ⟨fun _ => k, fun l a h => by simp at h⟩⟩
      · rw [List.concat_eq_append] at *
        have hw : ∀ P : List Ob → Ob → Prop, (∀ l' a', l ++ [a] = l' ++ [a'] → P l' a') ↔ P l a := fun P => by
          refine ⟨fun k => k l a rfl, fun k l' a' h => ?_⟩
          have h1 := List.append_inj' h rfl; have h2 : a = a' := by simpa using h1.2
          rw [← h1.1, ← h2]; exact k
        rw [hw, e]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_implies, true_and]
        have gt : ∀ t : List Ob, ¬ ∀ t', Ob.lst t ≠ .lst t' ∧ Ob.lst t ≠ .tup t' := fun t h => (h t).1 rfl
        have gt' : ∀ t : List Ob, ¬ ∀ t', Ob.tup t ≠ .lst t' ∧ Ob.tup t ≠ .tup t' := fun t h => (h t).2 rfl
        have plain : (∀ t, a ≠ .lst t ∧ a ≠ .tup t) → (∀ o' l' n' b', a ≠ .gen .concat o' l' n' b') → (((∀ t, a = .lst t ∨ a = .tup t → r = .ok (.tup (l ++ t))) ∧ (∀ o' l' n' b', a = .gen .concat o' l' n' b' → GenIs E (.concat, o, l ++ l', n, b) r) ∧
            ((∀ t, a ≠ .lst t ∧ a ≠ .tup t) → (∀ o' l' n' b', a ≠ .gen .concat o' l' n' b') → GenIs E (.concat, o, l ++ [a], n, b) r)) ↔ r = mkGen E .concat o (l ++ [a]) n b) := fun g1 g2 =>
          ⟨fun k => (genE E _ r).1 (k.2.2 g1 g2), fun k => ⟨fun t h => (h.elim (g1 t).1 (g1 t).2).elim, fun _ _ _ _ h => absurd h (g2 _ _ _ _), fun _ _ => (genE E _ r).2 k⟩⟩
        cases a with
        | lst t => exact ⟨fun k => k.1 t (.inl rfl), fun k => ⟨fun t' h => (by rcases h with h | h <;> cases h; exact k), fun _ _ _ _ h => (by cases h), fun h => absurd h (gt t)⟩⟩
        | tup t => exact ⟨fun k => k.1 t (.inr rfl), fun k => ⟨fun t' h => (by rcases h with h | h <;> cases h; exact k), fun _ _ _ _ h => (by cases h), fun h => absurd h (gt' t)⟩⟩
        | gen k' o' l' n' b' =>
          by_cases hk : k' = .concat
          · subst hk
            exact ⟨fun k => (genE E _ r).1 (k.2.1 _ _ _ _ rfl), fun k => ⟨fun t' h => (by rcases h with h | h <;> cases h), fun _ _ _ _ h => (by cases h; exact (genE E _ r).2 k), fun _ h => absurd rfl (h _ _ _ _)⟩⟩
          · rw [plain (fun t => ⟨fun h => (by cases h), fun h => (by cases h)⟩) (fun _ _ _ _ h => by cases h; exact hk rfl)]
            have : isConcat (.gen k' o' l' n' b') = false := by cases k' <;> first | rfl | exact absurd rfl hk
            simp only [this, Bool.false_eq_true, if_false]
        | _ => exact plain (fun t => ⟨fun h => (by cases h), fun h => (by cases h)⟩) (fun _ _ _ _ h => by cases h)
    · have e : copyWith E (.gen k o args n b) new = mkGen E k o new n b := by unfold copyWith; dsimp only; rw [if_neg hk]
      rw [e, ← genE E (k, o, new, n, b) r]
      exact ⟨fun h => h.1 _ _ _ _ _ rfl hk, fun h => ⟨fun _ _ _ _ _ h' _ => (by cases h'; exact h), fun _ _ _ _ h' => (by cases h'; exact absurd rfl hk), fun _ _ h' => by cases h'⟩⟩
  | ann o md =>
    have h1 : ∀ k' o' args' name inst, Ob.ann o md = .gen k' o' args' name inst → k' ≠ .concat → GenIs E (k', o', new, name, inst) r := fun _ _ _ _ _ h => by cases h
    have hx : ∀ P : Ob → List Ob → Prop, (∀ o' md', Ob.ann o md = .ann o' md' → P o' md') ↔ P o md := fun P => ⟨fun k => k _ _ rfl, fun k _ _ h => by cases h; exact k⟩
    rw [hx]
    refine Iff.trans ⟨fun k => k.2.2, fun k => ⟨h1, fun _ _ _ _ h => (by cases h), k⟩⟩ ?_
    match new with
    | [] => exact ⟨fun k => k.2 (by simp), fun k => ⟨fun _ h => (by cases h), fun _ => k⟩⟩
    | [a] => exact ⟨fun k => (annE E _ r).1 (k.1 a rfl), fun k => ⟨fun _ h => (by cases h; exact (annE E _ r).2 k), fun h => absurd rfl h⟩⟩
    | a :: b :: l => exact ⟨fun k => k.2 (by simp), fun k => ⟨fun _ h => (by cases h), fun _ => k⟩⟩
  | _ => cases ha
def aI (k : Kind) (o : Ob) (n : Option String) (b : Bool) : Alias := ⟨.gen k o [intT] n b, rfl⟩
/-- Wrong: a plain alias always; without the name; `_inst` true; `Concatenate` with a list keeps it; with a `Concatenate` keeps it; the metadata are lost; the origin stays. -/
theorem copyWrong : let S := CopyIs E0; let f := fun (i : Alias × List Ob) => copyWith E0 i.1.1 i.2; let g := fun (h : Kind → Ob → Option String → Bool → List Ob → R Ob) (i : Alias × List Ob) => match i.1.1 with | .gen k o _ n b => h k o n b i.2 | _ => f i
    ¬ OnlyP S (g fun _ o n b l => mkGen E0 .plain o l n b) ∧ ¬ OnlyP S (g fun k o _ b l => copyWith E0 (.gen k o [] none b) l) ∧ ¬ OnlyP S (g fun k o n _ l => copyWith E0 (.gen k o [] n true) l) ∧ ¬ OnlyP S (g fun k o n b l => mkGen E0 k o l n b) ∧ ¬ OnlyP S (g fun k o n b l => match l.getLast? with | some (.tup _) => copyWith E0 (.gen k o [] n b) l | some (.lst _) => copyWith E0 (.gen k o [] n b) l | _ => mkGen E0 k o l n b) ∧
    ¬ OnlyP S (fun i => match i.1.1, i.2 with | .ann _ _, [a] => .ok a | _, _ => f i) ∧ ¬ OnlyP S (fun i => match i.1.1 with | .ann o m => .ok (.ann o m) | _ => f i) :=
  ⟨notOnlyP (copyE E0) (aI .callable abcCallable (some "Callable") true, [intT, intT]) (by decide +kernel), notOnlyP (copyE E0) (aI .plain listT (some "List") false, [intT]) (by decide +kernel), notOnlyP (copyE E0) (aI .plain listT (some "List") false, [intT]) (by decide +kernel), notOnlyP (copyE E0) (aI .concat (.form "Concatenate") none true, [intT, .lst [intT]]) (by decide +kernel),
    notOnlyP (copyE E0) (aI .concat (.form "Concatenate") none true, [intT, concatI]) (by decide +kernel), notOnlyP (copyE E0) (⟨.ann intT [.val 1 0], rfl⟩, [strT]) (by decide +kernel), notOnlyP (copyE E0) (⟨.ann intT [.val 1 0], rfl⟩, [strT]) (by decide +kernel)⟩
def CopyRow : Prop := (∀ E : Env, OnlyP (CopyIs E) (fun i => copyWith E i.1.1 i.2)) ∧ (type_of% copyWrong)
theorem copyRow_proven : CopyRow := ⟨copyE, copyWrong⟩
end PyLean.CoreLibs.TypingMod
