import PyLean.CoreLibs.TypingMod.Law3

/-! Laws for Lib/typing.py: a substitution after a substitution; the registered statement of the law of substitution; what subscription builds is taken apart by `get_origin` and `get_args`, and building again gives the same alias. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### One substitution after another -/

/-- The value of each type parameter of `σ`, in which `τ` replaces the type parameters. -/
def after (σ τ : Sub) : Sub := ⟨fun n => (subst τ false (σ.tv n)).headD (.cls 0), fun n => substs τ false (σ.ts n), fun n => (subst τ false (σ.ps n)).headD (.cls 0)⟩
theorem substs_append (σ : Sub) (c : Bool) : ∀ l m, substs σ c (l ++ m) = substs σ c l ++ substs σ c m
  | [], m => rfl
  | a :: l, m => by rw [List.cons_append, substs, substs_append σ c l m, substs, List.append_assoc]
theorem subst_free (τ : Sub) (t : Tr) (c c' : Bool) (h : ok 1 t = true) : subst τ c t = subst τ c' t := by
  cases t with
  | pvar n => simp [ok] at h
  | _ => rfl
theorem substs_free (τ : Sub) (c c' : Bool) : ∀ l, oks 1 l = true → substs τ c l = substs τ c' l
  | [], _ => rfl
  | a :: l, h => by rw [oks, Bool.and_eq_true] at h; rw [substs, substs, subst_free τ a c c' h.1, substs_free τ c c' l h.2]
theorem one_value (τ : Sub) (t : Tr) (h : ∀ n, t ≠ .star n) : [(subst τ false t).headD (.cls 0)] = subst τ false t := by
  cases t with
  | star n => exact absurd rfl (h n)
  | _ => rfl
theorem no_star {t : Tr} (h : ok 0 t = true) (n : Nat) : t ≠ .star n := fun e => by subst e; cases h
mutual
theorem comp_one (σ τ : Sub) : ∀ (t : Tr) (c : Bool), (∀ p ∈ vars t, Fits E σ p) → substs τ c (subst σ c t) = subst (after σ τ) c t
  | .cls _, _, _ => rfl
  | .var n, c, h => by
    have h1 : ok 0 (σ.tv n) = true := h (.tv n) (.head _)
    show subst τ c (σ.tv n) ++ [] = [_]
    rw [List.append_nil, subst_free τ _ c false (ok_mono _ h1 (by omega) (by omega))]; exact (one_value τ _ (no_star h1)).symm
  | .star n, c, h => substs_free τ c false _ (h (.tvt n) (.head _)).1
  | .pvar n, c, h => by
    have h1 : isPl (σ.ps n) = true := h (.ps n) (.head _)
    have h2 : (after σ τ).ps n = (subst τ false (σ.ps n)).headD (.cls 0) := rfl
    unfold subst; rw [h2]; cases hs : σ.ps n with
    | plist l =>
      rw [hs] at h1; cases c with
      | true => exact substs_free τ true false l h1
      | false => rfl
    | pvar m => cases c with
      | true => show subst τ true (.pvar m) ++ [] = _; rw [List.append_nil]; rfl
      | false => rfl
    | _ => rw [hs] at h1; cases h1
  | .plist l, c, h => by show [Tr.plist (substs τ false (substs σ false l))] = _; rw [comp_all σ τ l false h]; rfl
  | .al o nm i l, c, h => by show [Tr.al o nm i (substs τ o.isNone (substs σ o.isNone l))] = _; rw [comp_all σ τ l _ h]; rfl
theorem comp_all (σ τ : Sub) : ∀ (l : List Tr) (c : Bool), (∀ p ∈ varss l, Fits E σ p) → substs τ c (substs σ c l) = substs (after σ τ) c l
  | [], _, _ => rfl
  | a :: l, c, h => by
    rw [varss] at h
    rw [substs, substs_append, comp_one σ τ a c fun p hp => h p (List.mem_append_left _ hp), comp_all σ τ l c fun p hp => h p (List.mem_append_right _ hp), substs]
end
/-- The trees that a type parameter gets. -/
def treesOf (σ : Sub) : Ob → List Tr
  | .tv n => [σ.tv n]
  | .ps n => [σ.ps n]
  | .tvt n => σ.ts n
  | _ => []
theorem varss_append (l m : List Tr) : varss (l ++ m) = varss l ++ varss m := by simp [varss_flat]
mutual
/-- The type parameters of the values are those of the result. -/
theorem vars_in (σ : Sub) : ∀ (t : Tr) (c : Bool) (p : Ob), p ∈ vars t → ∀ q ∈ varss (treesOf σ p), q ∈ varss (subst σ c t)
  | .cls _, _, _, h => by cases h
  | .var n, _, p, h => by rw [List.mem_singleton.1 h]; exact fun q h => h
  | .star n, _, p, h => by rw [List.mem_singleton.1 h]; exact fun q h => h
  | .pvar n, c, p, h => by
    rw [List.mem_singleton.1 h]; intro q hq; unfold subst
    simp only [treesOf, varss, List.append_nil] at hq
    cases hs : σ.ps n with
    | plist l => rw [hs] at hq; cases c <;> simpa [varss, vars] using hq
    | _ => rw [hs] at hq; cases c <;> simpa [varss] using hq
  | .plist l, _, p, h => fun q hq => by rw [subst, varss, varss, vars, List.append_nil]; exact varss_in σ l false p h q hq
  | .al o nm i l, _, p, h => fun q hq => by rw [subst, varss, varss, vars, List.append_nil]; exact varss_in σ l _ p h q hq
theorem varss_in (σ : Sub) : ∀ (l : List Tr) (c : Bool) (p : Ob), p ∈ varss l → ∀ q ∈ varss (treesOf σ p), q ∈ varss (substs σ c l)
  | [], _, _, h => by cases h
  | a :: l, c, p, h => fun q hq => by
    rw [substs, varss_append]; rw [varss] at h
    exact (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (vars_in σ a c p h q hq)) fun h => List.mem_append_right _ (varss_in σ l c p h q hq)
end
theorem fits_after (σ τ : Sub) (p : Ob) (h : Fits E σ p) (hq : ∀ q ∈ varss (treesOf σ p), Fits E τ q) (hd : ∀ n, p = .tvt n → E.dflt n = none ∨ substs τ false (σ.ts n) ≠ []) : Fits E (after σ τ) p := by
  cases p with
  | tv n =>
    have h1 := ok_subst E τ (σ.tv n) false 0 h (.inr ⟨rfl, by omega, by omega⟩) fun q hq' => hq q (by simpa [treesOf, varss] using hq')
    rw [← one_value τ _ (no_star h)] at h1; simpa [oks, Fits, after] using h1
  | ps n =>
    have hq' : ∀ q ∈ vars (σ.ps n), Fits E τ q := fun q h => hq q (by simpa [treesOf, varss] using h)
    show isPl ((subst τ false (σ.ps n)).headD (.cls 0)) = true
    have h1 : isPl (σ.ps n) = true := h
    cases hs : σ.ps n with
    | plist l => rw [hs] at h1 hq'; exact ok_substs E τ l false 1 h1 (.inr ⟨rfl, by omega, by omega⟩) hq'
    | pvar m => rw [hs] at hq'; exact hq' (.ps m) (.head _)
    | _ => rw [hs] at h1; cases h1
  | tvt n => exact ⟨ok_substs E τ _ false 1 h.1 (.inr ⟨rfl, by omega, by omega⟩) hq, hd n rfl⟩
  | _ => cases h

/-! ### The law -/

/-- An alias of a class or of Callable, whose arguments are `l`; it has type parameters, at most one of them a TypeVarTuple; `σ` has a value for each; and `x` are these values, in the order in which the type parameters first appear. -/
structure Call (σ : Sub) (o : Option Nat) (nm : Option String) (i : Bool) (l : List Tr) (x : Ob) : Prop where
  ok : ok 0 (.al o nm i l) = true
  fits : ∀ p ∈ varss l, Fits E σ p
  uni : Uni (varss l)
  some : varss l ≠ []
  args : ∃ c, items x = argsFor σ c (first (varss l))
/-- `X[A]` is X with all type parameters replaced at the same time, and `__parameters__` of an alias are those of its arguments, each once, in the order of the first appearance. -/
def SubstIs (f : Sub → Bool → List Tr → List Tr) : Prop := ∀ σ o nm i l x, Call E σ o nm i l x → subscript E (emb (.al o nm i l)) x = .ok (emb (.al o nm i (f σ o.isNone l))) ∧ params E (emb (.al o nm i l)) = first (varss l)
theorem substIs : SubstIs E substs := fun σ o nm i l x h => by
  obtain ⟨c, hx⟩ := h.args; exact ⟨subst_law E σ o nm i l c x h.ok h.fits h.uni h.some hx, params_al E h.ok⟩
/-- `X[A][B]` is `X[A[B]]`: B replaces the type parameters of `X[A]`, or, before, those of the values A. A TypeVarTuple with a default is not left without a value. -/
def SubstTwice : Prop := ∀ σ τ o nm i l x y, Call E σ o nm i l x → Call E τ o nm i (substs σ o.isNone l) y → (∀ n, .tvt n ∈ varss l → E.dflt n = none ∨ substs τ false (σ.ts n) ≠ []) →
  ∃ z, subscript E (emb (.al o nm i l)) x = .ok z ∧ subscript E z y = subscript E (emb (.al o nm i l)) (.tup (argsFor (after σ τ) false (first (varss l))))
theorem substTwice : SubstTwice E := fun σ τ o nm i l x y h h' hd => by
  refine ⟨_, (substIs E σ o nm i l x h).1, ?_⟩
  rw [(substIs E τ o nm i _ y h').1, comp_all E σ τ l _ h.fits]
  refine ((substIs E (after σ τ) o nm i l _ ⟨h.ok, fun p hp => ?_, h.uni, h.some, false, rfl⟩).1).symm
  exact fits_after E σ τ p (h.fits p hp) (fun q hq => h'.fits q (varss_in σ l _ p hp q hq)) fun n e => hd n (e ▸ hp)

def T1 : Tr := .var 1
def T2 : Tr := .var 2
def lT (t : Tr) : Tr := .al (some 7) (some "List") false [t]
/-- T becomes S and S becomes T; `*Ts` becomes `int, *Ts`; P becomes `[int, S]`. -/
def swap : Sub := ⟨fun n => if n = 1 then T2 else T1, fun _ => [.cls 8, .star 3], fun _ => .plist [.cls 8, T2]⟩
theorem call1 : Call E0 swap (some 40) none true [T1, lT T2] (.tup [.tv 2, .tv 1]) := ⟨rfl, by intro p hp; simp [varss, vars, T1, T2, lT] at hp; rcases hp with rfl | rfl <;> rfl, (by intro x hx y hy h1; simp [varss, vars, T1, T2, lT] at hx; rcases hx with rfl | rfl <;> cases h1), by decide, false, by decide +kernel⟩
theorem call2 : Call E0 swap none (some "Callable") true [.pvar 1, .cls 8] (.tup [.tup [intT, .tv 2]]) := ⟨rfl, by intro p hp; simp [varss, vars] at hp; subst hp; rfl, (by intro x hx y hy h1; simp [varss, vars] at hx; subst hx; cases h1), by decide, false, by decide +kernel⟩
theorem call3 : Call E0 swap (some 40) none true [.star 3, .cls 9] (.tup [intT, emb (.star 3)]) := ⟨rfl, by intro p hp; simp [varss, vars] at hp; subst hp; exact ⟨rfl, .inl rfl⟩, (by intro x hx y hy _ _; simp [varss, vars] at hx hy; rw [hx, hy]), by decide, false, by decide +kernel⟩
theorem notSubst {f : Sub → Bool → List Tr → List Tr} {σ o nm i l x} (h : Call E0 σ o nm i l x) (hn : embs (f σ o.isNone l) ≠ embs (substs σ o.isNone l)) : ¬ SubstIs E0 f := fun k => hn (by
  have h1 := (k σ o nm i l x h).1; rw [(substIs E0 σ o nm i l x h).1] at h1; rw [emb_al, emb_al] at h1; cases o <;> (injection h1 with h1; injection h1 with _ _ h1; exact h1.symm))
/-- Wrong: one type parameter after the other, so that a value is replaced again; the list of a ParamSpec stays a list in a Callable; `*Ts` has no place among the arguments; only the direct arguments are replaced; nothing is. -/
theorem substWrongLaw : ¬ SubstIs E0 (fun σ c l => substs { σ with tv := fun n => if n = 2 then σ.tv 2 else .var n } c (substs { σ with tv := fun n => if n = 1 then σ.tv 1 else .var n } c l)) ∧ ¬ SubstIs E0 (fun σ _ l => substs σ false l) ∧ ¬ SubstIs E0 (fun σ c l => substs { σ with ts := fun _ => [] } c l) ∧
    ¬ SubstIs E0 (fun σ c l => l.flatMap fun t => match t with | .al .. => [t] | t => subst σ c t) ∧ ¬ SubstIs E0 (fun _ _ l => l) :=
  ⟨notSubst call1 (by decide +kernel), notSubst call2 (by decide +kernel), notSubst call3 (by decide +kernel), notSubst call1 (by decide +kernel), notSubst call1 (by decide +kernel)⟩
def SubstLaw : Prop := (∀ E : Env, SubstIs E substs ∧ SubstTwice E) ∧ (type_of% substWrongLaw)
theorem substLaw_proven : SubstLaw := ⟨fun E => ⟨substIs E, substTwice E⟩, substWrongLaw⟩
end PyLean.CoreLibs.TypingMod.Law
