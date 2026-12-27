import PyLean.CoreLibs.TypingMod.Rows2

/-! What the registry names for Lib/typing.py, third part: the number of arguments, and `__typing_subst__` and `__typing_prepare_subst__` of the type parameters. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `_check_generic_specialization` -/

def num (n : Int) : PStr := cs (toString n)
def hasDefault (p : Ob) : Bool := (E.dflt (paramId p)).isSome
/-- `str(cls)`, `cls.__parameters__`, and the number of arguments. -/
abbrev SpecIn := R PStr × List Ob × Nat
/-- Without parameters a TypeError; as many arguments as parameters, or fewer where the first parameter without an argument has a default, are good; else a TypeError with the two numbers, where the parameters with a default do not count if there are too few arguments. The name is asked only for a text. -/
def SpecIs (i : SpecIn) (r : R Unit) : Prop :=
  (i.2.1 = [] → After i.1 r fun n => r = .error ("TypeError", n ++ cs " is not a generic class")) ∧
  (i.2.1 ≠ [] → i.2.2 = i.2.1.length → r = .ok ()) ∧
  (∀ p, i.2.1[i.2.2]? = some p → (hasDefault E p = true → r = .ok ()) ∧ (hasDefault E p = false → ∃ need : Int, need = ((i.2.1.filter fun p => !hasDefault E p).length : Int) ∧
    After i.1 r fun n => r = .error ("TypeError", cs "Too " ++ (if need < i.2.2 then cs "many" else cs "few") ++ cs " arguments for " ++ n ++ cs "; actual " ++ num i.2.2 ++ cs ", expected at least " ++ num need))) ∧
  (i.2.1 ≠ [] → i.2.1.length < i.2.2 → After i.1 r fun n => r = .error ("TypeError", cs "Too many arguments for " ++ n ++ cs "; actual " ++ num i.2.2 ++ cs ", expected " ++ num i.2.1.length))
theorem count_neg (l : List Ob) : ((l.filter fun p => !hasDefault E p).length : Int) = l.length - (l.countP (hasDefault E) : Nat) := by
  have : (l.filter fun p => !hasDefault E p).length + l.countP (hasDefault E) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : hasDefault E a <;> simp [h] at * <;> omega
  omega
theorem specE : OnlyP (SpecIs E) (fun i => checkSpec E i.1 i.2.1 i.2.2) := by
  rintro ⟨name, ps, n⟩ r
  unfold SpecIs checkSpec; dsimp only
  by_cases h0 : ps = []
  · subst h0; simp only [if_pos, true_implies, ne_eq, not_true_eq_false, false_implies, and_true, List.getElem?_nil, reduceCtorEq, implies_true]; exact after_iff _ _ _
  rw [if_neg h0]
  simp only [h0, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
  by_cases h1 : n = ps.length
  · subst h1; simp [pure, Except.pure]
  rw [if_neg h1]
  by_cases h2 : n < ps.length
  · rw [if_pos h2]
    have h3 : ¬ ps.length < n := by omega
    simp only [h1, h3, false_implies, true_and, and_true, List.getElem?_eq_getElem h2, Option.some.injEq, forall_eq', Option.map_some, Option.getD_some, count_neg]
    by_cases hd : hasDefault E ps[n] = true
    · have hd' : (E.dflt (paramId ps[n])).isSome = true := hd
      rw [if_pos hd']; simp [hd, pure, Except.pure]
    · have hd' : ¬ (E.dflt (paramId ps[n])).isSome = true := hd
      rw [if_neg hd']; simp only [eq_false_of_ne_true hd, Bool.false_eq_true, false_implies, true_implies, true_and, exists_eq_left]
      rw [after_iff]
      have : ∀ b : Prop, [Decidable b] → (if b then cs "many" else cs "few") = cs (if b then "many" else "few") := fun b _ => by split <;> rfl
      simp only [this]; rfl
  · rw [if_neg h2]
    have h3 : ps.length < n := by omega
    simp only [h1, h3, false_implies, true_implies, true_and, List.getElem?_eq_none (Nat.le_of_lt h3), reduceCtorEq, implies_true]
    exact after_iff _ _ _
/-- Wrong: a class without parameters takes no arguments; the default of the last parameter that has an argument; a default anywhere; too few is never an error; the number of all parameters in the text; too many is no error; "few" always. -/
theorem specWrong : let S := SpecIs E0; let f := fun (i : SpecIn) => checkSpec E0 i.1 i.2.1 i.2.2
    ¬ OnlyP S (fun i => if i.2.1 = [] ∧ i.2.2 = 0 then .ok () else f i) ∧ ¬ OnlyP S (fun i => if (i.2.1[i.2.2 - 1]?.map (hasDefault E0)).getD false then .ok () else f i) ∧ ¬ OnlyP S (fun i => if i.2.2 < i.2.1.length ∧ i.2.1.any (hasDefault E0) then .ok () else f i) ∧ ¬ OnlyP S (fun i => if i.2.2 < i.2.1.length then .ok () else f i) ∧
    ¬ OnlyP S (fun i => checkSpec { E0 with dflt := fun _ => none } i.1 i.2.1 i.2.2) ∧ ¬ OnlyP S (fun i => if i.2.1.length < i.2.2 then .ok () else f i) ∧ ¬ OnlyP S (fun i => do let _ ← i.1; f i) :=
  ⟨notOnlyP (specE E0) (.ok [], [], 0) (by decide +kernel), notOnlyP (specE E0) (.ok [], [.tv 7, .tv 1], 1) (by decide +kernel), notOnlyP (specE E0) (.ok [], [.tv 1, .tv 7], 0) (by decide +kernel), notOnlyP (specE E0) (.ok [], [.tv 1], 0) (by decide +kernel),
    notOnlyP (specE E0) (.ok [], [.tv 1, .tv 7], 0) (by decide +kernel), notOnlyP (specE E0) (.ok [], [.tv 1], 2) (by decide +kernel), notOnlyP (specE E0) (.error ("ValueError", []), [.tv 1], 1) (by decide +kernel)⟩
def SpecRow : Prop := (∀ E : Env, OnlyP (SpecIs E) (fun i => checkSpec E i.1 i.2.1 i.2.2)) ∧ (type_of% specWrong)
theorem specRow_proven : SpecRow := ⟨specE, specWrong⟩

/-! ### The argument of a TypeVar and of a ParamSpec -/

/-- An `Unpack[...]`, or an unpacked `types.GenericAlias` such as `*tuple[int]`. -/
def Unpacked (b : Ob) : Prop := (∃ k l n i, b = .gen k (.form "Unpack") l n i) ∨ (∃ m, b = .ann (.form "Unpack") m) ∨ ∃ o l, b = .ga o l true
theorem isUnpack_iff (b : Ob) : isUnpack b = true ↔ Unpacked b := by
  unfold Unpacked; cases b <;> simp [isUnpack, genOf]
/-- The argument as `_type_check` gives it, if it is not unpacked; else a TypeError. -/
def TvSubstIs (a : Ob) (r : R Ob) : Prop := ∀ m, CheckIs E (a, { msg := cs "Parameters to generic types must be types." }) m → After m r fun b =>
  (Unpacked b → After (strOb E b) r fun t => r = .error ("TypeError", t ++ cs " is not valid as type argument")) ∧ (¬ Unpacked b → r = .ok b)
theorem tvSubstE : OnlyP (TvSubstIs E) (typevarSubst E) := by
  intro a r; unfold TvSubstIs
  rw [viaE (checkE E) (a, { msg := cs "Parameters to generic types must be types." }) fun m => After m r _]
  rw [show typevarSubst E a = (do let b ← typeCheck E a { msg := cs "Parameters to generic types must be types." }; if isUnpack b then do tErr ((← strOb E b) ++ cs " is not valid as type argument") else pure b) from rfl, ← after_iff]
  refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ => ?_
  dsimp only; rw [← isUnpack_iff]
  by_cases h : isUnpack b = true
  · rw [if_pos h]; simp only [h, true_implies, not_true_eq_false, false_implies, and_true]; exact after_iff _ _ _
  · rw [if_neg h]; simp [h, pure, Except.pure]
/-- For a list or a tuple the tuple of its items, each as `_type_check` gives it; another expression of parameters is itself; anything else is a TypeError. -/
def PsSubstIs (a : Ob) (r : R Ob) : Prop :=
  (∀ l, a = .lst l ∨ a = .tup l → After (l.mapM fun x => typeCheck E x { msg := cs "Expected a type." }) r fun m => r = .ok (.tup m)) ∧
  ((∀ l, a ≠ .lst l ∧ a ≠ .tup l) → (IsParamExpr a → r = .ok a) ∧ (¬ IsParamExpr a → After (strOb E a) r fun t => r = .error ("TypeError", cs "Expected a list of types, an ellipsis, ParamSpec, or Concatenate. Got " ++ t)))
theorem psSubstE : OnlyP (PsSubstIs E) (paramspecSubst E) := by
  intro a r; unfold PsSubstIs
  have h1 : ∀ l, a = .lst l ∨ a = .tup l → ((∀ m, a = .lst m ∨ a = .tup m → After (m.mapM fun x => typeCheck E x { msg := cs "Expected a type." }) r fun m => r = .ok (.tup m)) ∧ ((∀ l, a ≠ .lst l ∧ a ≠ .tup l) → (IsParamExpr a → r = .ok a) ∧ (¬ IsParamExpr a → After (strOb E a) r fun t => r = .error ("TypeError", cs "Expected a list of types, an ellipsis, ParamSpec, or Concatenate. Got " ++ t))) ↔ r = paramspecSubst E a) := by
    intro l h
    have e : paramspecSubst E a = (do let m ← l.mapM fun x => typeCheck E x { msg := cs "Expected a type." }; .ok (.tup m)) := by rcases h with rfl | rfl <;> rfl
    rw [e, ← after_iff]
    refine ⟨fun k => k.1 l h, fun k => ⟨fun m h' => ?_, fun h' => ?_⟩⟩
    · have : m = l := by rcases h with rfl | rfl <;> exact (by simpa using h' : l = m).symm
      rw [this]; exact k
    · rcases h with h | h
      · exact absurd h (h' l).1
      · exact absurd h (h' l).2
  by_cases h : ∃ l, a = .lst l ∨ a = .tup l
  · obtain ⟨l, h⟩ := h; exact h1 l h
  · have h2 : ∀ l, a ≠ .lst l ∧ a ≠ .tup l := fun l => ⟨fun e => h ⟨l, .inl e⟩, fun e => h ⟨l, .inr e⟩⟩
    have e : paramspecSubst E a = if ¬ isParamExpr a then (do tErr (cs "Expected a list of types, an ellipsis, ParamSpec, or Concatenate. Got " ++ (← strOb E a))) else pure a := by
      unfold paramspecSubst; split
      · exact absurd rfl (h2 _).1
      · exact absurd rfl (h2 _).2
      · rfl
    rw [e, ← isParamExpr_iff]
    have h3 : (∀ l, a = .lst l ∨ a = .tup l → After (l.mapM fun x => typeCheck E x { msg := cs "Expected a type." }) r fun m => r = .ok (.tup m)) := fun l hl => absurd ⟨l, hl⟩ h
    by_cases hp : isParamExpr a = true
    · simp [h2, h3, hp, pure, Except.pure]
    · simp only [hp, false_implies, not_false_eq_true, true_implies, true_and, if_true, Bool.false_eq_true]
      exact ⟨fun k => (after_iff _ _ _).1 (k.2 h2), fun k => ⟨h3, fun _ => (after_iff _ _ _).2 k⟩⟩
/-- Wrong `_typevar_subst`: without the check of an unpacked one; only `Unpack`; only the star; the argument before the conversion; an unpacked TypeVarTuple is good. Wrong `_paramspec_subst`: a list stays a list; the items are not converted; a single type is taken as a list of one; `...` is refused; a tuple is refused; the items of a tuple in it are taken. -/
theorem substWrong : (let S := TvSubstIs E0; let c := fun a => typeCheck E0 a { msg := cs "Parameters to generic types must be types." }
      ¬ OnlyP S c ∧ ¬ OnlyP S (fun a => match a with | .ga _ _ _ => c a | a => typevarSubst E0 a) ∧ ¬ OnlyP S (fun a => if isGen a then c a else typevarSubst E0 a) ∧ ¬ OnlyP S (fun a => do let _ ← typevarSubst E0 a; pure a) ∧ ¬ OnlyP S (fun a => if isUnpackedTvt a then .ok a else typevarSubst E0 a)) ∧
    (let S := PsSubstIs E0; let f := paramspecSubst E0
      ¬ OnlyP S (fun a => match a, f a with | .lst _, .ok (.tup l) => .ok (.lst l) | _, r => r) ∧ ¬ OnlyP S (fun a => match a with | .lst l | .tup l => .ok (.tup l) | a => f a) ∧ ¬ OnlyP S (fun a => if isType a then f (.lst [a]) else f a) ∧ ¬ OnlyP S (fun a => if a = .ell then .error ("TypeError", []) else f a) ∧
      ¬ OnlyP S (fun a => match a with | .tup _ => .error ("TypeError", []) | a => f a) ∧ ¬ OnlyP S (fun a => match a with | .lst l => f (.lst (l.flatMap items)) | a => f a)) :=
  ⟨⟨notOnlyP (tvSubstE E0) unpackT (by decide +kernel), notOnlyP (tvSubstE E0) (.ga tupleT [intT] true) (by decide +kernel), notOnlyP (tvSubstE E0) unpackT (by decide +kernel), notOnlyP (tvSubstE E0) .none (by decide +kernel), notOnlyP (tvSubstE E0) unpackT (by decide +kernel)⟩,
    ⟨notOnlyP (psSubstE E0) (.lst []) (by decide +kernel), notOnlyP (psSubstE E0) (.lst [.none]) (by decide +kernel), notOnlyP (psSubstE E0) intT (by decide +kernel), notOnlyP (psSubstE E0) .ell (by decide +kernel), notOnlyP (psSubstE E0) (.tup []) (by decide +kernel), notOnlyP (psSubstE E0) (.lst [.tup [intT]]) (by decide +kernel)⟩⟩

/-! ### The arguments before the substitution -/

/-- `str(alias)`, `alias.__parameters__`, the type parameter itself, and the arguments. -/
abbrev PrepIn := R PStr × List Ob × Ob × Args
/-- With `self` at the place `k` of the parameters: the arguments, with the default put at their end if only that one is missing; a TypeError if there is none for the place `k`; for the only parameter, all of them as one, unless the first stands for all parameters; and a list at the place `k` becomes a tuple. The result is the arguments themselves if nothing changes. A ValueError if `self` is no parameter. -/
def PsPrepIs (i : PrepIn) (r : R Args) : Prop :=
  (i.2.2.1 ∉ i.2.1 → r = .error ("ValueError", cs "tuple.index(x): x not in tuple")) ∧
  ∀ p q, i.2.1 = p ++ i.2.2.1 :: q → i.2.2.1 ∉ p → ∀ a : Args,
    ((∀ d, E.dflt (paramId i.2.2.1) = some d → p.length = i.2.2.2.l.length → a = ⟨false, i.2.2.2.l ++ [d]⟩) ∧ ((E.dflt (paramId i.2.2.1) = none ∨ p.length ≠ i.2.2.2.l.length) → a = i.2.2.2)) →
    (a.l.length ≤ p.length → After i.1 r fun n => r = .error ("TypeError", cs "Too few arguments for " ++ n)) ∧
    ∀ u x v, a.l = u ++ x :: v → u.length = p.length →
      (p = [] → q = [] → ¬ IsParamExpr x → r = .ok ⟨false, [a.ob]⟩) ∧
      (¬ (p = [] ∧ q = [] ∧ ¬ IsParamExpr x) → (∀ l, x = .lst l → r = .ok ⟨false, u ++ .tup l :: v⟩) ∧ ((∀ l, x ≠ .lst l) → r = .ok a))
/-- What follows the default. -/
def psRest (name : R PStr) (ps : List Ob) (i : Nat) (args : Args) : R Args := match args.l[i]?, args.l with
  | some x, a :: _ =>
    if ps.length = 1 ∧ ¬ isParamExpr a then pure ⟨false, [args.ob]⟩
    else match x with
      | .lst l => pure ⟨false, args.l.take i ++ [.tup l] ++ args.l.drop (i + 1)⟩
      | _ => pure args
  | _, _ => do tErr (cs "Too few arguments for " ++ (← name))
def withDefault (p : Ob) (i : Nat) (args : Args) : Args := match E.dflt (paramId p) with
  | some d => if i = args.l.length then ⟨false, args.l ++ [d]⟩ else args
  | none => args
theorem idx_split (p q : List Ob) (s : Ob) (h : s ∉ p) : (p ++ s :: q).idxOf s = p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have h1 : (a == s) = false := by simp at h ⊢; exact fun e => h.1 e.symm
    rw [List.cons_append, List.idxOf_cons, h1, ih fun h2 => h (by simp [h2])]; rfl
theorem split_mem (l : List Ob) (s : Ob) (h : s ∈ l) : ∃ p q, l = p ++ s :: q ∧ s ∉ p := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : s = a
    · exact ⟨[], l, by rw [e]; rfl, by simp⟩
    · obtain ⟨p, q, rfl, h'⟩ := ih ((List.mem_cons.1 h).resolve_left e); exact ⟨a :: p, q, rfl, by simp [e, h']⟩
theorem split_uniq (p q p' q' : List Ob) (s : Ob) (e : p ++ s :: q = p' ++ s :: q') (h : s ∉ p) (h' : s ∉ p') : p = p' ∧ q = q' := by
  have h1 : p.length = p'.length := by rw [← idx_split p q s h, e, idx_split p' q' s h']
  have := List.append_inj e h1; exact ⟨this.1, (List.cons.inj this.2).2⟩
instance (a : Ob) : Decidable (IsParamExpr a) := decidable_of_iff _ (isParamExpr_iff a)
theorem psPrepE : OnlyP (PsPrepIs E) (fun i => paramspecPrepare E i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨name, ps, s, args⟩ r
  unfold PsPrepIs; dsimp only
  by_cases hs : s ∈ ps
  case neg =>
    rw [show paramspecPrepare E name ps s args = .error ("ValueError", cs "tuple.index(x): x not in tuple") by unfold paramspecPrepare; rw [if_pos hs]]
    exact ⟨fun k => k.1 hs, fun k => ⟨fun _ => k, fun p q e _ => absurd (by rw [e]; simp) hs⟩⟩
  obtain ⟨p, q, rfl, hp⟩ := split_mem ps s hs
  rw [show paramspecPrepare E name (p ++ s :: q) s args = psRest name (p ++ s :: q) p.length (withDefault E s p.length args) by
    unfold paramspecPrepare; rw [if_neg (fun h => h hs), idx_split p q s hp]; rfl]
  have hd : ∀ a : Args, ((∀ d, E.dflt (paramId s) = some d → p.length = args.l.length → a = ⟨false, args.l ++ [d]⟩) ∧ ((E.dflt (paramId s) = none ∨ p.length ≠ args.l.length) → a = args)) ↔ a = withDefault E s p.length args := by
    intro a; unfold withDefault; cases E.dflt (paramId s) with
    | none => simp
    | some d => by_cases h : p.length = args.l.length <;> simp [h]
  have hu : ∀ (P : List Ob → List Ob → Prop), (∀ p' q', p ++ s :: q = p' ++ s :: q' → s ∉ p' → P p' q') ↔ P p q := fun P =>
    ⟨fun k => k p q rfl hp, fun k p' q' e h' => by obtain ⟨rfl, rfl⟩ := split_uniq p q p' q' s e hp h'; exact k⟩
  rw [hu fun p' q' => ∀ a : Args, ((∀ d, E.dflt (paramId s) = some d → p'.length = args.l.length → a = ⟨false, args.l ++ [d]⟩) ∧ ((E.dflt (paramId s) = none ∨ p'.length ≠ args.l.length) → a = args)) → _]
  simp only [hd, forall_eq, hs, not_true_eq_false, false_implies, true_and]
  generalize withDefault E s p.length args = a
  by_cases hl : a.l.length ≤ p.length
  · have e : psRest name (p ++ s :: q) p.length a = (do tErr (cs "Too few arguments for " ++ (← name))) := by
      unfold psRest; rw [List.getElem?_eq_none hl]
    rw [e]; refine ⟨fun k => (after_iff _ _ _).1 (k.1 hl), fun k => ⟨fun _ => (after_iff _ _ _).2 k, fun u x v e h => ?_⟩⟩
    rw [e] at hl; simp at hl; omega
  · have hl' : p.length < a.l.length := by omega
    obtain ⟨u, x, v, e, h⟩ : ∃ u x v, a.l = u ++ x :: v ∧ u.length = p.length := ⟨a.l.take p.length, a.l[p.length], a.l.drop (p.length + 1), by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
    have hc : (p = [] ∧ q = [] ∧ ¬ IsParamExpr x) ↔ ((p ++ s :: q).length = 1 ∧ ¬ (a.l.head?.map isParamExpr).getD false = true) := by
      rw [← isParamExpr_iff]; constructor
      · rintro ⟨rfl, rfl, h3⟩; have : u = [] := List.length_eq_zero_iff.1 h
        subst this; rw [e]; exact ⟨rfl, by simpa using h3⟩
      · rintro ⟨h1, h2⟩; have h3 : p = [] := List.length_eq_zero_iff.1 (by simp at h1; omega)
        have h4 : q = [] := List.length_eq_zero_iff.1 (by simp at h1; omega)
        subst h3; have : u = [] := List.length_eq_zero_iff.1 h
        subst this; rw [e] at h2; exact ⟨rfl, h4, by simpa using h2⟩
    have hr : psRest name (p ++ s :: q) p.length a = (if p = [] ∧ q = [] ∧ ¬ IsParamExpr x then .ok ⟨false, [a.ob]⟩ else match (generalizing := false) x with | .lst l => .ok ⟨false, u ++ .tup l :: v⟩ | _ => .ok a : R Args) := by
      unfold psRest
      have h1 : a.l[p.length]? = some x := by rw [e, ← h]; simp
      have h2 : a.l.take p.length = u := by rw [e, ← h]; simp
      have h3 : a.l.drop (p.length + 1) = v := by rw [e, ← h]; simp
      rw [h1, h2, h3]
      cases hl : a.l with
      | nil => rw [hl] at hl'; simp at hl'
      | cons b m =>
        rw [hl] at hc; simp only [List.head?_cons, Option.map_some, Option.getD_some] at hc
        dsimp only
        by_cases hq : p = [] ∧ q = [] ∧ ¬ IsParamExpr x
        · rw [if_pos hq, if_pos (hc.1 hq)]; rfl
        · rw [if_neg hq, if_neg fun k => hq (hc.2 k)]; cases x <;> simp [pure, Except.pure]
    rw [hr]
    have hw : ∀ P : List Ob → Ob → List Ob → Prop, (∀ u' x' v', a.l = u' ++ x' :: v' → u'.length = p.length → P u' x' v') ↔ P u x v := fun P =>
      ⟨fun k => k u x v e h, fun k u' x' v' e' h' => by
        have := List.append_inj (e.symm.trans e') (h.trans h'.symm); obtain ⟨rfl, h2⟩ := this; cases h2; exact k⟩
    rw [hw]
    have hn : ¬ a.l.length ≤ p.length := hl
    simp only [hn, false_implies, true_and]
    by_cases hq : p = [] ∧ q = [] ∧ ¬ IsParamExpr x
    · rw [if_pos hq]; simp [hq]
    · rw [if_neg hq]
      have h5 : (p = [] → q = [] → ¬ IsParamExpr x → r = .ok ⟨false, [a.ob]⟩) := fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
      simp only [hq, not_false_eq_true, true_implies]
      cases x with
      | lst l =>
        have hx : (∀ t : List Ob, Ob.lst l ≠ .lst t) ↔ False := ⟨fun h => h l rfl, False.elim⟩
        simp only [hx, false_implies, and_true, Ob.lst.injEq, forall_eq']; exact ⟨fun k => k.2, fun k => ⟨h5, k⟩⟩
      | _ => simp only [reduceCtorEq, false_implies, implies_true, true_and, ne_eq, not_false_eq_true, true_implies]; exact ⟨fun k => k.2, fun k => ⟨h5, k⟩⟩
def al : R PStr := .ok (cs "AL")
/-- Wrong: a list stays a list; the arguments are put in one also with two parameters; never; no arguments stand for `...`; no default; the default for each number of arguments; the arguments in one as a list; the first list and not that at the place. -/
theorem psPrepWrong : let S := PsPrepIs E0; let f := fun (i : PrepIn) => paramspecPrepare E0 i.1 i.2.1 i.2.2.1 i.2.2.2
    ¬ OnlyP S (fun i => do let a ← f i; pure ⟨a.isList, a.l.zipWith (fun x y => if y = .tup [] then x else y) a.l |>.map fun x => match x with | .tup l => .lst l | x => x⟩) ∧ ¬ OnlyP S (fun i => if (i.2.2.2.l.head?.map isParamExpr).getD true then f i else .ok ⟨false, [i.2.2.2.ob]⟩) ∧ ¬ OnlyP S (fun i => if i.2.1.length = 1 then (if i.2.2.2.l = [] then f i else .ok i.2.2.2) else f i) ∧
    ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, if i.2.2.2.l = [] then ⟨false, [.ell]⟩ else i.2.2.2)) ∧ ¬ OnlyP S (fun i => paramspecPrepare { E0 with dflt := fun _ => none } i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, ⟨false, i.2.2.2.l ++ ((E0.dflt (paramId i.2.2.1)).map ([·])).getD []⟩)) ∧
    ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, { i.2.2.2 with isList := true })) ∧ ¬ OnlyP S (fun i => do let a ← f i; pure ⟨a.isList, a.l.map fun x => match x with | .lst l => .tup l | x => x⟩) :=
  ⟨notOnlyP (psPrepE E0) (al, [.ps 1], .ps 1, ⟨false, [.lst [intT]]⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.tv 1, .ps 1], .ps 1, ⟨false, [intT, .ell]⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.ps 1], .ps 1, ⟨false, [intT]⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.ps 1], .ps 1, ⟨false, []⟩) (by decide +kernel),
    notOnlyP (psPrepE E0) (al, [.ps 8], .ps 8, ⟨false, []⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.ps 8, .tv 1], .ps 8, ⟨false, [.ell]⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.ps 1], .ps 1, ⟨false, [intT]⟩) (by decide +kernel), notOnlyP (psPrepE E0) (al, [.tv 1, .ps 1], .ps 1, ⟨false, [.lst [], .ell]⟩) (by decide +kernel)⟩
def SubstRow : Prop := (∀ E : Env, OnlyP (TvSubstIs E) (typevarSubst E) ∧ OnlyP (PsSubstIs E) (paramspecSubst E) ∧ OnlyP (PsPrepIs E) (fun i => paramspecPrepare E i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧ (type_of% substWrong) ∧ (type_of% psPrepWrong)
theorem substRow_proven : SubstRow := ⟨fun E => ⟨tvSubstE E, psSubstE E, psPrepE E⟩, substWrong, psPrepWrong⟩
end PyLean.CoreLibs.TypingMod
