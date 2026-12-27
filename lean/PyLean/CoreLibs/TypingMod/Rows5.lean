import PyLean.CoreLibs.TypingMod.Rows4

/-! What the registry names for Lib/typing.py, fifth part: `_typevartuple_prepare_subst`, and the cache of the subscripts. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### The unpacked tuple of any length among the arguments -/

abbrev Found := Option (Nat × Ob)
/-- The place and the item type of the only argument like `*tuple[int, ...]`; None if there is none; a TypeError if there are two; the exception of the attribute of the first argument that has one, up to the second such tuple. -/
def AnyIs (l : List Ob) (m : R Found) : Prop :=
  ((∀ a ∈ l, anyLen a = .ok none) → m = .ok none) ∧
  ∀ u a v, l = u ++ a :: v → (∀ b ∈ u, anyLen b = .ok none) → (∀ e, anyLen a = .error e → m = .error e) ∧
    ∀ x, anyLen a = .ok (some x) → ((∀ b ∈ v, anyLen b = .ok none) → m = .ok (some (u.length, x))) ∧
      ∀ v1 b v2, v = v1 ++ b :: v2 → (∀ c ∈ v1, anyLen c = .ok none) → (∀ e, anyLen b = .error e → m = .error e) ∧ (∀ y, anyLen b = .ok (some y) → m = .error ("TypeError", cs "More than one unpacked arbitrary-length tuple argument"))
theorem findAny_skip (f : Found) : ∀ (u w : List Ob) (k : Nat), (∀ b ∈ u, anyLen b = .ok none) → findAny f k (u ++ w) = findAny f (k + u.length) w
  | [], w, k, _ => rfl
  | a :: u, w, k, h => by
    rw [List.cons_append, findAny, h a (by simp)]
    show findAny f (k + 1) (u ++ w) = _
    rw [findAny_skip f u w (k + 1) fun b hb => h b (by simp [hb]), List.length_cons]; congr 1; omega
theorem findAny_none (f : Found) (u : List Ob) (k : Nat) (h : ∀ b ∈ u, anyLen b = .ok none) : findAny f k u = .ok f := by
  have := findAny_skip f u [] k h; rw [List.append_nil] at this; rw [this]; rfl
theorem findAny_err (f : Found) (a : Ob) (w : List Ob) (k : Nat) (e : Er) (h : anyLen a = .error e) : findAny f k (a :: w) = .error e := by rw [findAny, h]; rfl
theorem findAny_two (p : Nat × Ob) (a : Ob) (w : List Ob) (k : Nat) (x : Ob) (h : anyLen a = .ok (some x)) : findAny (some p) k (a :: w) = .error ("TypeError", cs "More than one unpacked arbitrary-length tuple argument") := by rw [findAny, h]; rfl
theorem findAny_one (a : Ob) (w : List Ob) (k : Nat) (x : Ob) (h : anyLen a = .ok (some x)) : findAny none k (a :: w) = findAny (some (k, x)) (k + 1) w := by rw [findAny, h]; rfl
theorem first_any (l : List Ob) : (∀ a ∈ l, anyLen a = .ok none) ∨ ∃ u a v, l = u ++ a :: v ∧ (∀ b ∈ u, anyLen b = .ok none) ∧ ((∃ e, anyLen a = .error e) ∨ ∃ x, anyLen a = .ok (some x)) := by
  induction l with
  | nil => exact .inl fun _ h => by cases h
  | cons a l ih =>
    cases h : anyLen a with
    | error e => exact .inr ⟨[], a, l, rfl, fun _ h => (by cases h), .inl ⟨e, h⟩⟩
    | ok o => cases o with
      | some x => exact .inr ⟨[], a, l, rfl, fun _ h => (by cases h), .inr ⟨x, h⟩⟩
      | none =>
        rcases ih with ih | ⟨u, b, v, rfl, h1, h2⟩
        · exact .inl fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h) (ih b)
        · exact .inr ⟨a :: u, b, v, rfl, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h) (h1 b), h2⟩
theorem anyE : OnlyP AnyIs (findAny none 0) := by
  intro l m
  have back : AnyIs l (findAny none 0 l) := by
    refine ⟨fun h => findAny_none none l 0 h, fun u a v hl hu => ?_⟩
    rw [hl, findAny_skip none u (a :: v) 0 hu, Nat.zero_add]
    refine ⟨fun e h => findAny_err none a v _ e h, fun x hx => ?_⟩
    rw [findAny_one a v _ x hx]
    refine ⟨fun h => findAny_none _ v _ h, fun v1 b v2 hv h1 => ?_⟩
    rw [hv, findAny_skip _ v1 (b :: v2) _ h1]
    exact ⟨fun e h => findAny_err _ b v2 _ e h, fun y h => findAny_two _ b v2 _ y h⟩
  refine ⟨fun k => ?_, fun e => e ▸ back⟩
  rcases first_any l with h | ⟨u, a, v, hl, hu, ⟨e, h⟩ | ⟨x, h⟩⟩
  · rw [k.1 h, back.1 h]
  · rw [(k.2 u a v hl hu).1 e h, (back.2 u a v hl hu).1 e h]
  · have k := (k.2 u a v hl hu).2 x h; have b := (back.2 u a v hl hu).2 x h
    rcases first_any v with h | ⟨v1, c, v2, hv, h1, ⟨e, h⟩ | ⟨y, h⟩⟩
    · rw [k.1 h, b.1 h]
    · rw [(k.2 v1 c v2 hv h1).1 e h, (b.2 v1 c v2 hv h1).1 e h]
    · rw [(k.2 v1 c v2 hv h1).2 y h, (b.2 v1 c v2 hv h1).2 y h]
theorem findAny_lt (l : List Ob) (k : Nat) (x : Ob) (h : findAny none 0 l = .ok (some (k, x))) : k < l.length := by
  have b := (anyE l _).2 h.symm
  rcases first_any l with h1 | ⟨u, a, v, hl, hu, ⟨e, h1⟩ | ⟨y, h1⟩⟩
  · have := b.1 h1; cases this
  · have := (b.2 u a v hl hu).1 e h1; cases this
  · have b := (b.2 u a v hl hu).2 y h1
    rcases first_any v with h | ⟨v1, c, v2, hv, h1, ⟨e, h⟩ | ⟨y, h⟩⟩
    · have := b.1 h; cases this; rw [hl]; simp
    · have := (b.2 v1 c v2 hv h1).1 e h; cases this
    · have := (b.2 v1 c v2 hv h1).2 y h; cases this

/-! ### `_typevartuple_prepare_subst` -/

/-- What takes the place of the TypeVarTuple `s`: the arguments `M` in one, a list or a tuple as the arguments are; or, if there are none and it has a default, the list that `_unpack_args` gives for the default. -/
def MidIs (s : Ob) (isList : Bool) (M : List Ob) (w : R Ob) : Prop :=
  (∀ d, M = [] → E.dflt (paramId s) = some d → After (unpackArgs [d]) w fun u => w = .ok (.lst u)) ∧ ((M ≠ [] ∨ E.dflt (paramId s) = none) → w = .ok (Args.ob ⟨isList, M⟩))
def mid (s : Ob) (isList : Bool) (M : List Ob) : R Ob := match E.dflt (paramId s) with
  | some d => if M = [] then do .ok (.lst (← unpackArgs [d])) else .ok (Args.ob ⟨isList, M⟩)
  | none => .ok (Args.ob ⟨isList, M⟩)
theorem midE (s : Ob) (b : Bool) (M : List Ob) (w : R Ob) : MidIs E s b M w ↔ w = mid E s b M := by
  unfold MidIs mid; cases E.dflt (paramId s) with
  | none => simp
  | some d =>
    by_cases h : M = []
    · simp only [h, if_pos, true_implies, Option.some.injEq, forall_eq', ne_eq, not_true_eq_false, reduceCtorEq, or_self, false_implies, and_true]; exact after_iff _ _ _
    · simp [h]
/-- The parameters are `p`, `s` and `q`. With a second TypeVarTuple in `q` a TypeError. Else the arguments are cut into `L`, `M` and `R`: with no unpacked tuple of any length as many for `L` and `R` as there are parameters in `p` and `q`, or a TypeError if they are too few; with one at the place `k` never more than there are before it and after it.
The result is `L`, the item type of that tuple for each parameter of `p` without an argument, what takes the place of `s`, the item type again, and `R`. The second number of copies is len(q) - len(R) - len(L), not less than 0; see `PrepFull`. -/
def TvtPrepIs (i : PrepIn) (r : R Args) : Prop :=
  (i.2.2.1 ∉ i.2.1 → r = .error ("ValueError", cs "tuple.index(x): x not in tuple")) ∧
  ∀ p q, i.2.1 = p ++ i.2.2.1 :: q → i.2.2.1 ∉ p →
    ((∃ t, .tvt t ∈ q) → After i.1 r fun n => r = .error ("TypeError", cs "More than one TypeVarTuple parameter in " ++ n)) ∧
    ((∀ t, .tvt t ∉ q) → ∀ m, AnyIs i.2.2.2.l m → After m r fun v =>
      (v = none → i.2.2.2.l.length < p.length + q.length → After i.1 r fun n => r = .error ("TypeError", cs "Too few arguments for " ++ n ++ cs "; actual " ++ num i.2.2.2.l.length ++ cs ", expected at least " ++ num (p.length + q.length : Nat))) ∧
      ∀ L M R x, i.2.2.2.l = L ++ M ++ R → ((v = none ∧ x = .none ∧ L.length = p.length ∧ R.length = q.length) ∨ ∃ k, v = some (k, x) ∧ L.length = min p.length k ∧ R.length = min q.length (i.2.2.2.l.length - k - 1)) →
        ∀ w, MidIs E i.2.2.1 i.2.2.2.isList M w → After w r fun c => r = .ok ⟨false, L ++ List.replicate (p.length - L.length) x ++ [c] ++ List.replicate (q.length - R.length - L.length) x ++ R⟩)
/-- The result for `a` arguments before and `b` after. -/
def cut (s : Ob) (args : Args) (pl ql a b : Nat) (x : Ob) : R Args := do
  let c ← mid E s args.isList ((args.l.take (args.l.length - b)).drop a)
  .ok ⟨false, args.l.take a ++ List.replicate (pl - a) x ++ [c] ++ List.replicate (ql - b - a) x ++ args.l.drop (args.l.length - b)⟩
theorem cut_iff (s : Ob) (args : Args) (pl ql a b : Nat) (x : Ob) (h : a + b ≤ args.l.length) (r : R Args) :
    (∀ L M R, args.l = L ++ M ++ R → L.length = a → R.length = b → ∀ w, MidIs E s args.isList M w → After w r fun c => r = .ok ⟨false, L ++ List.replicate (pl - L.length) x ++ [c] ++ List.replicate (ql - R.length - L.length) x ++ R⟩) ↔ r = cut E s args pl ql a b x := by
  have key : ∀ L M R, args.l = L ++ M ++ R → L.length = a → R.length = b → L = args.l.take a ∧ M = (args.l.take (args.l.length - b)).drop a ∧ R = args.l.drop (args.l.length - b) := by
    intro L M R e h1 h2
    have h3 : args.l.length - b = (L ++ M).length := by rw [e]; simp; omega
    rw [h3, e]; refine ⟨by rw [← h1]; simp, by rw [← h1, List.take_left' rfl]; simp, by rw [List.drop_left' rfl]⟩
  have hl1 : (args.l.take a).length = a := by simp; omega
  have hl2 : (args.l.drop (args.l.length - b)).length = b := by simp; omega
  have hsplit : args.l = args.l.take a ++ (args.l.take (args.l.length - b)).drop a ++ args.l.drop (args.l.length - b) := by
    have : args.l.take a = (args.l.take (args.l.length - b)).take a := by rw [List.take_take]; congr 1; omega
    rw [this, List.take_append_drop, List.take_append_drop]
  unfold cut; rw [← after_iff]
  constructor
  · intro k; have := k _ _ _ hsplit hl1 hl2 _ ((midE E _ _ _ _).2 rfl); rw [hl1, hl2] at this; exact this
  · intro k L M R e h1 h2 w hw
    obtain ⟨rfl, rfl, rfl⟩ := key L M R e h1 h2
    rw [(midE E _ _ _ _).1 hw, h1, h2]; exact k
def tvtRest (name : R PStr) (s : Ob) (args : Args) (pl ql : Nat) : Found → R Args
  | none => if args.l.length < pl + ql then (do .error ("TypeError", cs "Too few arguments for " ++ (← name) ++ cs "; actual " ++ num args.l.length ++ cs ", expected at least " ++ num (pl + ql : Nat))) else cut E s args pl ql pl ql .none
  | some (k, x) => cut E s args pl ql (min pl k) (min ql (args.l.length - k - 1)) x
theorem anyTvt_iff (q : List Ob) : q.any isTvt = true ↔ ∃ t, .tvt t ∈ q := by
  rw [List.any_eq_true]; constructor
  · rintro ⟨a, h1, h2⟩; cases a with
    | tvt t => exact ⟨t, h1⟩
    | _ => cases h2
  · rintro ⟨t, h⟩; exact ⟨_, h, rfl⟩
theorem tvtPrepare_eq (name : R PStr) (p q : List Ob) (s : Ob) (args : Args) (hp : s ∉ p) : tvtPrepare E name (p ++ s :: q) s args =
    if q.any isTvt = true then (do .error ("TypeError", cs "More than one TypeVarTuple parameter in " ++ (← name))) else (do let v ← findAny none 0 args.l; tvtRest E name s args p.length q.length v) := by
  unfold tvtPrepare
  rw [if_neg (by simp), idx_split p q s hp]
  dsimp only
  rw [show (p ++ s :: q).drop (p.length + 1) = q by simp]
  by_cases h : q.any isTvt = true
  · rw [if_pos h, if_pos h]; rfl
  rw [if_neg h, if_neg h]
  have hlen : (p ++ s :: q).length = p.length + 1 + q.length := by simp; omega
  rw [hlen]
  cases hv : findAny none 0 args.l with
  | error e => rfl
  | ok v =>
    have e1 : p.length + 1 + q.length - p.length - 1 = q.length := by omega
    have e3 : ∀ a b, p.length + 1 + q.length - b - a - p.length - 1 = q.length - b - a := by omega
    have hmid : ∀ a b x, a + b ≤ args.l.length → (do
        let repl ← match E.dflt (paramId s) with
          | some d => if a = args.l.length - b then do pure (Ob.lst (← unpackArgs [d])) else pure (Args.ob ⟨args.isList, (args.l.take (args.l.length - b)).drop a⟩)
          | none => pure (Args.ob ⟨args.isList, (args.l.take (args.l.length - b)).drop a⟩)
        pure ⟨false, args.l.take a ++ List.replicate (p.length - a) x ++ [repl] ++ List.replicate (p.length + 1 + q.length - b - a - p.length - 1) x ++ args.l.drop (args.l.length - b)⟩ : R Args) = cut E s args p.length q.length a b x := by
      intro a b x hab
      unfold cut mid; rw [e3]
      have : a = args.l.length - b ↔ (args.l.take (args.l.length - b)).drop a = [] := by rw [List.drop_eq_nil_iff, List.length_take]; omega
      cases E.dflt (paramId s) with
      | none => rfl
      | some d =>
        dsimp only
        by_cases h : a = args.l.length - b
        · rw [if_pos h, if_pos (this.1 h)]; cases unpackArgs [d] <;> rfl
        · rw [if_neg h, if_neg fun k => h (this.2 k)]; rfl
    cases v with
    | none =>
      unfold tvtRest; dsimp only [okB]; rw [e1]
      by_cases hn : args.l.length < p.length + q.length
      · rw [if_pos hn, if_pos hn]
        have : ((p.length + 1 + q.length : Nat) : Int) - 1 = ((p.length + q.length : Nat) : Int) := by omega
        rw [this]; cases name <;> rfl
      · rw [if_neg hn, if_neg hn]; exact hmid _ _ _ (by omega)
    | some kx =>
      obtain ⟨k, x⟩ := kx
      have hk := findAny_lt _ _ _ hv
      unfold tvtRest; dsimp only [okB]; rw [e1]
      exact hmid _ _ _ (by omega)
theorem tvtPrepE : OnlyP (TvtPrepIs E) (fun i => tvtPrepare E i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨name, ps, s, args⟩ r
  unfold TvtPrepIs; dsimp only
  by_cases hs : s ∈ ps
  case neg =>
    rw [show tvtPrepare E name ps s args = .error ("ValueError", cs "tuple.index(x): x not in tuple") by unfold tvtPrepare; rw [if_pos hs]]
    exact ⟨fun k => k.1 hs, fun k => ⟨fun _ => k, fun p q e _ => absurd (by rw [e]; simp) hs⟩⟩
  obtain ⟨p, q, rfl, hp⟩ := split_mem ps s hs
  rw [tvtPrepare_eq E name p q s args hp]
  have hu : ∀ (P : List Ob → List Ob → Prop), (∀ p' q', p ++ s :: q = p' ++ s :: q' → s ∉ p' → P p' q') ↔ P p q := fun P =>
    ⟨fun k => k p q rfl hp, fun k p' q' e h' => by obtain ⟨rfl, rfl⟩ := split_uniq p q p' q' s e hp h'; exact k⟩
  rw [hu]
  simp only [hs, not_true_eq_false, false_implies, true_and]
  by_cases h : ∃ t, .tvt t ∈ q
  · rw [if_pos ((anyTvt_iff q).2 h)]
    have h' : ¬ ∀ t, .tvt t ∉ q := fun k => h.elim fun t ht => k t ht
    simp only [h, h', true_implies, false_implies, and_true]; exact after_iff _ _ _
  · rw [if_neg fun k => h ((anyTvt_iff q).1 k)]
    have h' : ∀ t, .tvt t ∉ q := fun t ht => h ⟨t, ht⟩
    simp only [eq_false h, eq_true h', true_implies, false_implies, true_and]
    rw [viaE anyE args.l fun m => After m r _, ← after_iff]
    refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun hv => ?_
    dsimp only
    cases v with
    | none =>
      simp only [true_implies, true_and, reduceCtorEq, false_and, exists_false, or_false]
      unfold tvtRest
      by_cases hn : args.l.length < p.length + q.length
      · rw [if_pos hn, ← after_iff]; simp only [hn, true_implies]
        refine ⟨fun k => k.1, fun k => ⟨k, fun L M R x e h => ?_⟩⟩
        exfalso; rw [e] at hn; simp at hn; omega
      · rw [if_neg hn, ← cut_iff E s args p.length q.length p.length q.length .none (by omega) r]; simp only [hn, false_implies, true_and]
        exact ⟨fun k L M R e h1 h2 => k L M R _ e ⟨rfl, h1, h2⟩, fun k L M R x e ⟨h0, h1, h2⟩ => h0 ▸ k L M R e h1 h2⟩
    | some kx =>
      obtain ⟨k, x⟩ := kx
      have hk := findAny_lt _ _ _ hv
      unfold tvtRest
      rw [← cut_iff E s args p.length q.length _ _ x (by omega) r]
      simp only [reduceCtorEq, false_implies, true_and, false_and, false_or, Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun f L M R e h1 h2 => f L M R x e ⟨k, ⟨rfl, rfl⟩, h1, h2⟩, fun f L M R y e ⟨k', ⟨h0, h0'⟩, h1, h2⟩ => by subst h0; subst h0'; exact f L M R e h1 h2⟩
def anyT (o : Ob) : Ob := .ga tupleT [o, .ell] true
/-- Wrong: the arguments of the middle stay as they are; the first arguments go to the TypeVarTuple; no default; the default of the ParamSpec kind, unpacked not; too few arguments give an empty middle; None for the item type; a second unpacked tuple is good; a second TypeVarTuple is good; the middle is always a tuple. -/
theorem tvtPrepWrong : let S := TvtPrepIs E0; let f := fun (i : PrepIn) => tvtPrepare E0 i.1 i.2.1 i.2.2.1 i.2.2.2
    ¬ OnlyP S (fun i => .ok i.2.2.2) ∧ ¬ OnlyP S (fun i => do let a ← f (i.1, i.2.1, i.2.2.1, { i.2.2.2 with l := i.2.2.2.l.reverse }); pure ⟨a.isList, a.l⟩) ∧ ¬ OnlyP S (fun i => tvtPrepare { E0 with dflt := fun _ => none } i.1 i.2.1 i.2.2.1 i.2.2.2) ∧
    ¬ OnlyP S (fun i => if i.2.2.2.l.length + 1 < i.2.1.length then .ok i.2.2.2 else f i) ∧ ¬ OnlyP S (fun i => do let a ← f i; pure { a with l := a.l.map fun x => if i.2.2.2.l.any (fun y => y = anyT x) then .none else x }) ∧
    ¬ OnlyP S (fun i => match f i with | .error ("TypeError", _) => .ok i.2.2.2 | r => r) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.filter (fun x => !isTvt x || x = i.2.2.1), i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, { i.2.2.2 with isList := false })) :=
  ⟨notOnlyP (tvtPrepE E0) (al, [.tvt 3], .tvt 3, ⟨false, [intT]⟩) (by decide +kernel), notOnlyP (tvtPrepE E0) (al, [.tv 1, .tvt 3], .tvt 3, ⟨false, [intT, strT]⟩) (by decide +kernel), notOnlyP (tvtPrepE E0) (al, [.tvt 7], .tvt 7, ⟨false, []⟩) (by decide +kernel),
    notOnlyP (tvtPrepE E0) (al, [.tv 1, .tvt 3], .tvt 3, ⟨false, []⟩) (by decide +kernel), notOnlyP (tvtPrepE E0) (al, [.tv 1, .tvt 3], .tvt 3, ⟨false, [anyT intT]⟩) (by decide +kernel), notOnlyP (tvtPrepE E0) (al, [.tvt 3], .tvt 3, ⟨false, [anyT intT, anyT strT]⟩) (by decide +kernel),
    notOnlyP (tvtPrepE E0) (al, [.tvt 3, .tvt 4], .tvt 3, ⟨false, [intT]⟩) (by decide +kernel), notOnlyP (tvtPrepE E0) (al, [.tvt 3], .tvt 3, ⟨true, [intT]⟩) (by decide +kernel)⟩
def TvtPrepRow : Prop := (OnlyP AnyIs (findAny none 0) ∧ ∀ E : Env, OnlyP (TvtPrepIs E) (fun i => tvtPrepare E i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧ (type_of% tvtPrepWrong)
theorem tvtPrepRow_proven : TvtPrepRow := ⟨⟨anyE, tvtPrepE⟩, tvtPrepWrong⟩
/-- There is one argument for each parameter after the call: an unpacked tuple of any length stands for the parameters before and after the TypeVarTuple that have no argument of their own. -/
def PrepFull : Prop := ∀ (E : Env) (i : PrepIn) (a : Args), tvtPrepare E i.1 i.2.1 i.2.2.1 i.2.2.2 = .ok a → a.l.length = i.2.1.length
/-- `[T, *Ts, S]` with `[int, *tuple[str, ...]]`: `S` gets nothing. -/
theorem prepFull_refuted : ¬ PrepFull := fun h => by
  have := h E0 (al, [.tv 1, .tvt 3, .tv 2], .tvt 3, ⟨false, [intT, anyT strT]⟩) ⟨false, [intT, .tup [anyT strT]]⟩ (by decide +kernel); revert this; decide
/-- It is so without such a tuple; and with one, unless arguments come before it and too few after it. -/
def PrepFullPart : Prop := ∀ (E : Env) (name : R PStr) (p q : List Ob) (s : Ob) (args a : Args) (v : Found), s ∉ p → tvtPrepare E name (p ++ s :: q) s args = .ok a → findAny none 0 args.l = .ok v →
  (∀ k x, v = some (k, x) → p = [] ∨ k = 0 ∨ q.length ≤ args.l.length - k - 1) → a.l.length = p.length + 1 + q.length
theorem prepFullPart_proven : PrepFullPart := by
  intro E name p q s args a v hp h hv hk
  rw [tvtPrepare_eq E name p q s args hp] at h
  split at h
  · cases name <;> cases h
  rw [hv, okB] at h
  have hc : ∀ x a' b, a' + b ≤ args.l.length → a' ≤ p.length → (a' = 0 ∨ b = q.length) → b ≤ q.length → cut E s args p.length q.length a' b x = .ok a → a.l.length = p.length + 1 + q.length := by
    intro x a' b h1 h2 h3 h4 h5
    unfold cut at h5
    cases hm : mid E s args.isList ((args.l.take (args.l.length - b)).drop a') with
    | error e => rw [hm] at h5; cases h5
    | ok c => rw [hm, okB] at h5; cases h5; simp; omega
  cases v with
  | none =>
    unfold tvtRest at h
    by_cases hn : args.l.length < p.length + q.length
    · rw [if_pos hn] at h; cases name <;> cases h
    · rw [if_neg hn] at h; exact hc _ _ _ (by omega) (by omega) (.inr rfl) (by omega) h
  | some kx =>
    obtain ⟨k, x⟩ := kx; have hl := findAny_lt _ _ _ hv
    refine hc _ _ _ (by omega) (by omega) ?_ (by omega) h
    rcases hk k x rfl with rfl | rfl | h
    · left; simp
    · left; simp
    · right; omega
/-- `_collect_type_parameters` raises no AttributeError, whatever the arguments are. -/
def CollectClean : Prop := ∀ (E : Env) (i : CollIn) (t : PStr), collect E i.1 i.2.1 i.2.2 ≠ .error ("AttributeError", t)
/-- `(Generic[T], S)`. -/
theorem collectClean_refuted : ¬ CollectClean := fun h => h E0 (true, false, [gI generic [tT], sT]) (cs "'tuple' object has no attribute 'append'") (by decide +kernel)
end PyLean.CoreLibs.TypingMod
