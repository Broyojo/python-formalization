import PyLean.CoreLibs.TypingMod.Rows7

/-! What the registry names for Lib/typing.py, eighth part: the subscript of an alias and of a generic class. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `_make_substitution` -/

section
variable (sub : Ob → Ob → R Ob) (callable : Bool) (ps new : List Ob)
/-- `new_arg` for an argument that is no class: of a type parameter what its `__typing_subst__` gives for its own value; of an object without type parameters the object; of another one its subscript with the values of its type parameters, in which the value of a TypeVarTuple is taken apart. -/
def NewIs (old : Ob) (m : R Ob) : Prop :=
  (isParam old = true → After (argOf ps new old) m fun a => m = substParam E old a) ∧
  (isParam old = false → params E old = [] → m = .ok old) ∧
  (isParam old = false → params E old ≠ [] → After ((params E old).mapM fun x => do let a ← argOf ps new x; if isTvt x then iter a else pure [a]) m fun l => m = sub old (.tup l.flatten))
def newOne (old : Ob) : R Ob := if isParam old then do substParam E old (← argOf ps new old)
  else match params E old with
    | [] => pure old
    | sp => do
      let l ← sp.mapM fun x => do let a ← argOf ps new x; if isTvt x then iter a else pure [a]
      sub old (.tup l.flatten)
theorem newOneE (old : Ob) (m : R Ob) : NewIs E sub ps new old m ↔ m = newOne E sub ps new old := by
  unfold NewIs newOne
  by_cases h : isParam old = true
  · rw [if_pos h]; simp only [h, true_implies, Bool.true_eq_false, false_implies, and_true]; exact after_iff _ _ _
  · rw [if_neg h]; have h' := eq_false_of_ne_true h
    simp only [h', Bool.false_eq_true, false_implies, true_implies, true_and]
    cases hp : params E old with
    | nil => simp only [true_implies, ne_eq, not_true_eq_false, false_implies, and_true]; rfl
    | cons a l => simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]; exact after_iff _ _ _
mutual
/-- The new arguments for a list: those of each one, in order, up to the first exception. -/
inductive Make : List Ob → R (List Ob) → Prop
  | nil : Make [] (.ok [])
  | err {a l e} : One a (.error e) → Make (a :: l) (.error e)
  | later {a l x e} : One a (.ok x) → Make l (.error e) → Make (a :: l) (.error e)
  | ok {a l x y} : One a (.ok x) → Make l (.ok y) → Make (a :: l) (.ok (x ++ y))
/-- The new arguments for one: a class stays; for `Callable` a tuple is taken apart; for `*Ts` the value is taken apart; a tuple is a tuple of what its own items give; else the one `new_arg`. -/
inductive One : Ob → R (List Ob) → Prop
  | cls {a} : isType a = true → One a (.ok [a])
  | bad {a e} : isType a = false → NewIs E sub ps new a (.error e) → One a (.error e)
  | splice {a t} : isType a = false → NewIs E sub ps new a (.ok (.tup t)) → callable = true → One a (.ok t)
  | star {a b} : isType a = false → NewIs E sub ps new a (.ok b) → (callable = true → ∀ t, b ≠ .tup t) → IsUnpackedTvt a → One a (iter b)
  | tupBad {l b e} : NewIs E sub ps new (.tup l) (.ok b) → (callable = true → ∀ t, b ≠ .tup t) → Make l (.error e) → One (.tup l) (.error e)
  | tup {l b r} : NewIs E sub ps new (.tup l) (.ok b) → (callable = true → ∀ t, b ≠ .tup t) → Make l (.ok r) → One (.tup l) (.ok [.tup r])
  | one {a b} : isType a = false → NewIs E sub ps new a (.ok b) → (callable = true → ∀ t, b ≠ .tup t) → ¬ IsUnpackedTvt a → (∀ l, a ≠ .tup l) → One a (.ok [b])
end
def oneOf (n : Nat) (old : Ob) : R (List Ob) := do
  if isType old then pure [old]
  else
    let na ← newOne E sub ps new old
    if callable ∧ (anyL na).isSome then pure ((anyL na).getD [])
    else if isUnpackedTvt old then iter na
    else match old with
      | .tup l => do pure [.tup (← makeSubst E sub callable ps new n l)]
      | _ => pure [na]
theorem makeSubst_eq (n : Nat) (l : List Ob) : makeSubst E sub callable ps new (n + 1) l = (do let r ← l.mapM (oneOf E sub callable ps new n); pure r.flatten) := by
  rw [makeSubst]
  refine congrFun (congrArg _ (congrFun (congrArg _ (funext fun old => ?_)) l)) _
  unfold oneOf newOne
  by_cases h : isType old = true
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  by_cases h2 : isParam old = true
  · rw [if_pos h2, if_pos h2]; cases argOf ps new old <;> rfl
  · rw [if_neg h2, if_neg h2]
    cases params E old with
    | nil => rfl
    | cons a l =>
      dsimp only; cases (a :: l).mapM (fun x => (do let a ← argOf ps new x; if isTvt x then iter a else pure [a] : R (List Ob))) <;> rfl
theorem makeSubst_cons (n : Nat) (a : Ob) (l : List Ob) : makeSubst E sub callable ps new (n + 1) (a :: l) = (do let x ← oneOf E sub callable ps new n a; let y ← makeSubst E sub callable ps new (n + 1) l; pure (x ++ y)) := by
  rw [makeSubst_eq, makeSubst_eq, List.mapM_cons]
  cases oneOf E sub callable ps new n a with
  | error e => rfl
  | ok x => cases l.mapM (oneOf E sub callable ps new n) <;> rfl
theorem anyL_some (b : Ob) : (anyL b).isSome = true ↔ ∃ t, b = .tup t := by cases b <;> simp [anyL]
theorem one_iff (n : Nat) (h : ∀ l, depths l < n → ∀ r, Make E sub callable ps new l r ↔ r = makeSubst E sub callable ps new n l) (a : Ob) (ha : depth a ≤ n) (r : R (List Ob)) :
    One E sub callable ps new a r ↔ r = oneOf E sub callable ps new n a := by
  have hd : ∀ l, a = .tup l → depths l < n := fun l e => by rw [e] at ha; unfold depth at ha; omega
  unfold oneOf
  by_cases ht : isType a = true
  · rw [if_pos ht]
    constructor
    · intro k; cases k <;> first | rfl | simp_all [isType]
    · rintro rfl; exact .cls ht
  rw [if_neg ht]; have ht' := eq_false_of_ne_true ht
  have hn := newOneE E sub ps new a
  cases hv : newOne E sub ps new a with
  | error e =>
    have hx : ∀ m, NewIs E sub ps new a m → m = .error e := fun m k => ((hn m).1 k).trans hv
    constructor
    · intro k; cases k <;> first | (rename_i k1; have := hx _ k1; cases this; rfl) | (exfalso; first | (have := hx _ ‹NewIs E sub ps new _ _›; cases this) | exact ht ‹_›)
    · rintro rfl; exact .bad ht' ((hn _).2 hv.symm)
  | ok b =>
    have hb : NewIs E sub ps new a (.ok b) := (hn _).2 hv.symm
    have hx : ∀ m, NewIs E sub ps new a m → m = .ok b := fun m k => ((hn m).1 k).trans hv
    rw [okB]
    by_cases hc : callable = true ∧ (anyL b).isSome = true
    · rw [if_pos hc]; obtain ⟨h1, h2⟩ := hc; obtain ⟨t, rfl⟩ := (anyL_some b).1 h2
      constructor
      · intro k; cases k with
        | cls h => exact absurd h ht
        | bad _ k => cases hx _ k
        | splice _ k _ => cases hx _ k; rfl
        | star _ k h _ => cases hx _ k; exact absurd rfl (h h1 t)
        | tupBad k h _ => cases hx _ k; exact absurd rfl (h h1 t)
        | tup k h _ => cases hx _ k; exact absurd rfl (h h1 t)
        | one _ k h _ _ => cases hx _ k; exact absurd rfl (h h1 t)
      · rintro rfl; exact .splice ht' hb h1
    · rw [if_neg hc]
      have hc' : callable = true → ∀ t, b ≠ .tup t := fun h1 t e => hc ⟨h1, (anyL_some b).2 ⟨t, e⟩⟩
      by_cases hu : isUnpackedTvt a = true
      · rw [if_pos hu]; have hu' := (isUnpackedTvt_iff a).1 hu
        constructor
        · intro k; cases k with
          | cls h => exact absurd h ht
          | bad _ k => cases hx _ k
          | splice _ k h => cases hx _ k; exact absurd rfl (hc' h _)
          | star _ k h _ => cases hx _ k; rfl
          | tupBad k h _ => obtain ⟨_, _, _, _, h⟩ := hu'; cases h
          | tup k h _ => obtain ⟨_, _, _, _, h⟩ := hu'; cases h
          | one _ k h h' _ => exact absurd hu' h'
        · rintro rfl; exact .star ht' hb hc' hu'
      · rw [if_neg hu]; have hu' : ¬ IsUnpackedTvt a := fun h => hu ((isUnpackedTvt_iff a).2 h)
        by_cases hl : ∃ l, a = .tup l
        · obtain ⟨l, rfl⟩ := hl; have hm := h l (hd l rfl)
          dsimp only
          constructor
          · intro k; cases k with
            | cls h => exact absurd h ht
            | bad _ k => cases hx _ k
            | splice _ k h => cases hx _ k; exact absurd rfl (hc' h _)
            | star _ k h h' => exact absurd h' hu'
            | tupBad k h' hm' => rw [← (hm _).1 hm']; rfl
            | tup k h' hm' => rw [← (hm _).1 hm']; rfl
            | one _ k h _ h' => exact absurd rfl (h' l)
          · intro k; cases hr : makeSubst E sub callable ps new n l with
            | error e => rw [hr] at k; subst k; exact .tupBad hb hc' ((hm _).2 hr.symm)
            | ok y => rw [hr] at k; subst k; exact .tup hb hc' ((hm _).2 hr.symm)
        · have hl' : ∀ l, a ≠ .tup l := fun l e => hl ⟨l, e⟩
          split
          · exact absurd rfl (hl' _)
          constructor
          · intro k; cases k with
            | cls h => exact absurd h ht
            | bad _ k => cases hx _ k
            | splice _ k h => cases hx _ k; exact absurd rfl (hc' h _)
            | star _ k h h' => exact absurd h' hu'
            | tupBad => exact absurd rfl (hl' _)
            | tup => exact absurd rfl (hl' _)
            | one _ k h _ h' => cases hx _ k; rfl
          · rintro rfl; exact .one ht' hb hc' hu' hl'
theorem make_iff : ∀ (n : Nat) (l : List Ob), depths l < n → ∀ r, Make E sub callable ps new l r ↔ r = makeSubst E sub callable ps new n l
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _, r => ⟨fun k => by cases k; rfl, fun k => by have : r = .ok [] := k; subst this; exact .nil⟩
  | n + 1, a :: l, h, r => by
    unfold depths at h
    have h1 := one_iff E sub callable ps new n (make_iff n) a (by omega)
    have h2 := make_iff (n + 1) l (by omega)
    rw [makeSubst_cons]
    constructor
    · intro k; cases k with
      | err k => rw [← (h1 _).1 k]; rfl
      | later k k' => rw [← (h1 _).1 k, okB, ← (h2 _).1 k']; rfl
      | ok k k' => rw [← (h1 _).1 k, okB, ← (h2 _).1 k']; rfl
    · intro k; cases hx : oneOf E sub callable ps new n a with
      | error e => rw [hx] at k; subst k; exact .err ((h1 _).2 hx.symm)
      | ok x =>
        rw [hx, okB] at k; cases hy : makeSubst E sub callable ps new (n + 1) l with
        | error e => rw [hy] at k; subst k; exact .later ((h1 _).2 hx.symm) ((h2 _).2 hy.symm)
        | ok y => rw [hy] at k; subst k; exact .ok ((h1 _).2 hx.symm) ((h2 _).2 hy.symm)
end

/-! ### The number that bounds the nesting has no effect -/

theorem mapM_congr' {α β : Type} (f g : α → R β) : ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_congr' f g l fun b hb => h b (.tail _ hb)]
theorem depth_mem : ∀ (l : List Ob) (a : Ob), a ∈ l → depth a ≤ depths l
  | b :: l, a, h => by unfold depths; cases h with | head => omega | tail _ h => have := depth_mem l a h; omega
theorem makeSubst_sub (s s' : Ob → Ob → R Ob) (c : Bool) (ps new : List Ob) : ∀ (n : Nat) (l : List Ob), (∀ a x, depth a ≤ depths l → s a x = s' a x) → makeSubst E s c ps new n l = makeSubst E s' c ps new n l
  | 0, _, _ => rfl
  | n + 1, l, h => by
    rw [makeSubst_eq, makeSubst_eq, mapM_congr' _ _ l fun a ha => ?_]
    have hd := depth_mem l a ha
    have e : newOne E s ps new a = newOne E s' ps new a := by unfold newOne; rw [show s a = s' a from funext fun x => h a x hd]
    unfold oneOf; rw [e]
    cases a with
    | tup m => dsimp only; rw [makeSubst_sub s s' c ps new n m fun b x hb => h b x (by unfold depth at hd; omega)]
    | _ => rfl
theorem subsC_sub (s s' : Ob → Ob → R Ob) (name : R PStr) (ps : List Ob) : ∀ (n : Nat) (l item : List Ob), (∀ a x, depth a ≤ depths l → s a x = s' a x) → subsC E s name ps n l item = subsC E s' name ps n l item
  | 0, _, _, _ => rfl
  | n + 1, l, item, h => by
    unfold subsC
    by_cases hp : ps = []
    · rw [if_pos hp, if_pos hp]
    rw [if_neg hp, if_neg hp]
    refine congrArg _ (funext fun it => congrArg _ (funext fun a => ?_))
    by_cases hl : a.l.length ≠ ps.length
    · rw [if_pos hl, if_pos hl]
    rw [if_neg hl, if_neg hl]
    rw [mapM_congr' _ _ l fun b hb => ?_]
    have hd := depth_mem l b hb
    cases b with
    | tup m | lst m => simp only [subsC_sub s s' name ps n m a.l fun b x hb => h b x (by unfold depth at hd; omega)]
    | _ => simp only [show s _ = s' _ from funext fun x => h _ x hd]
theorem getItem_succ : ∀ (n : Nat) (a x : Ob), depth a ≤ n → getItem E n a x = getItem E (n + 1) a x
  | 0, a, _, h => by exfalso; cases a <;> simp [depth] at h
  | n + 1, a, x, h => by
    have ih : ∀ l : List Ob, depths l ≤ n → ∀ b x, depth b ≤ depths l → getItem E n b x = getItem E (n + 1) b x := fun l hl b x hb => getItem_succ n b x (by omega)
    cases a with
    | gen k o l nm i =>
      unfold depth at h; unfold getItem; simp only [newArgs, makeSubst_sub E _ _ _ _ _ _ l (ih l (by omega))]
    | ann o l =>
      unfold depth at h; unfold getItem; simp only [newArgs, makeSubst_sub E _ _ _ _ _ _ [o] (ih [o] (by simp [depths]; omega))]
    | ga o l s => unfold depth at h; unfold getItem; simp only [subsC_sub E _ _ _ _ _ l _ (ih l (by omega))]
    | union l => unfold depth at h; unfold getItem; simp only [subsC_sub E _ _ _ _ _ l _ (ih l (by omega))]
    | _ => rfl
theorem getItem_eq (a x : Ob) : ∀ n, depth a ≤ n → getItem E n a x = subscript E a x := by
  have : ∀ k, getItem E (depth a + k) a x = getItem E (depth a) a x := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, ← getItem_succ E _ a x (by omega), ih]
  intro n h; unfold subscript; rw [show n = depth a + (n - depth a) by omega, this, this 1]

/-! ### `_determine_new_args` and `__getitem__` -/

/-- `str(self)`, the origin, the own arguments, the type parameters, and the arguments. -/
abbrev DetIn := R PStr × Ob × List Ob × List Ob × List Ob
/-- The arguments go through `__typing_prepare_subst__` of each parameter in order. If there is then one for each parameter, `Make` with each parameter's own one, all at the same time, where the subscript of an inner alias is the subscript itself; else a TypeError with the two numbers. -/
def DetIs (i : DetIn) (r : R (List Ob)) : Prop := After (prepareAll E i.1 i.2.2.2.1 ⟨true, i.2.2.2.2⟩) r fun a =>
  (a.l.length = i.2.2.2.1.length → Make E (subscript E) (decide (i.2.1 = abcCallable)) i.2.2.2.1 a.l i.2.2.1 r) ∧
  (a.l.length ≠ i.2.2.2.1.length → After i.1 r fun s => r = .error ("TypeError", cs "Too " ++ cs (if a.l.length > i.2.2.2.1.length then "many" else "few") ++ cs " arguments for " ++ s ++ cs "; actual " ++ num a.l.length ++ cs ", expected " ++ num i.2.2.2.1.length))
theorem detE : OnlyP (DetIs E) (fun i => newArgs E (subscript E) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨nm, o, own, ps, args⟩ r; unfold DetIs newArgs; dsimp only
  rw [← after_iff]; refine after_congr fun a => ?_
  by_cases h : a.l.length = ps.length
  · rw [if_neg (c := a.l.length ≠ ps.length) fun k => k h]; simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]
    exact make_iff E _ _ _ _ _ _ (Nat.lt_succ_self _) r
  · rw [if_pos (c := a.l.length ≠ ps.length) h]; simp only [h, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    unfold tooMany
    cases nm with
    | error e => exact ⟨fun k => k.1 e rfl, fun k => ⟨fun e' h => (by cases h; exact k), fun _ h => (by cases h)⟩⟩
    | ok s => exact ⟨fun k => k.2 s rfl, fun k => ⟨fun _ h => (by cases h), fun s' h => (by cases h; exact k)⟩⟩
def originOf : Ob → Ob
  | .gen _ o _ _ _ | .ann o _ => o
  | a => a
/-- `Unpack[Ts][x]` is x. Else an alias of Generic or Protocol, or one without type parameters, is a TypeError; the parameters are converted, `*tuple[...]` among them is taken apart, `_determine_new_args` gives the new arguments, and `copy_with` the alias. -/
def GetIs (i : Alias × Ob) (r : R Ob) : Prop :=
  (IsUnpackedTvt i.1.1 → r = .ok i.2) ∧ (¬ IsUnpackedTvt i.1.1 →
    ((originOf i.1.1 = generic ∨ originOf i.1.1 = protocol) → After (rep E i.1.1) r fun s => r = .error ("TypeError", cs "Cannot subscript already-subscripted " ++ s)) ∧
    (¬ (originOf i.1.1 = generic ∨ originOf i.1.1 = protocol) → (params E i.1.1 = [] → After (rep E i.1.1) r fun s => r = .error ("TypeError", s ++ cs " is not a generic class")) ∧
      (params E i.1.1 ≠ [] → After ((items i.2).mapM fun p => typeConvert E p none false none) r fun l => After (unpackArgs l) r fun l =>
        ∀ m, DetIs E (rep E i.1.1, originOf i.1.1, genArgs i.1.1, params E i.1.1, l) m → After m r fun l => CopyIs E (i.1, l) r)))
theorem getE : OnlyP (GetIs E) (fun i => subscript E i.1.1 i.2) := by
  rintro ⟨⟨a, ha⟩, x⟩ r; unfold GetIs; dsimp only
  have hs : ∀ own, depths own ≤ depth a → ∀ b y, depth b ≤ depths own → getItem E (depth a) b y = subscript E b y := fun own h b y hb => getItem_eq E b y _ (by omega)
  have hd : depths (genArgs a) ≤ depth a := by cases a <;> first | (simp [genArgs, depth, depths]; done) | (simp [genArgs, depth, depths]; omega) | cases ha
  have e : subscript E a x = if isUnpackedTvt a then .ok x else if isGP (originOf a) then (do let s ← rep E a; tErr (cs "Cannot subscript already-subscripted " ++ s)) else if params E a = [] then (do let s ← rep E a; tErr (s ++ cs " is not a generic class")) else (do
      let l ← (items x).mapM fun p => typeConvert E p none false none
      let l ← unpackArgs l
      let l ← newArgs E (subscript E) (rep E a) (originOf a) (genArgs a) (params E a) l
      copyWith E a l) := by
    have hm : ∀ l, newArgs E (subscript E) (rep E a) (originOf a) (genArgs a) (params E a) l = newArgs E (getItem E (depth a)) (rep E a) (originOf a) (genArgs a) (params E a) l := fun l => by
      unfold newArgs; simp only [makeSubst_sub E _ _ _ _ _ _ (genArgs a) (hs _ hd)]
    simp only [hm]
    have hg : ∀ (p q : Prop) [Decidable p] [Decidable q] (u v w w' : R Ob), w = w' → (if p then u else if q then v else w) = (if p then u else if q then v else w') := fun _ _ _ _ _ _ _ _ h => by rw [h]
    cases a with
    | gen k o l n b =>
      unfold subscript; show getItem E (depth (.gen k o l n b) + 1) _ _ = _
      rw [getItem]; dsimp only
      split
      · rfl
      · refine hg _ _ _ _ _ _ ?_
        cases h : (items x).mapM fun p => typeConvert E p none false none with
        | error e => rfl
        | ok l => rfl
    | ann o l =>
      unfold subscript; show getItem E (depth (.ann o l) + 1) _ _ = _
      rw [getItem]; dsimp only
      rw [if_neg (c := isUnpackedTvt (.ann o l) = true) (by simp [isUnpackedTvt])]
      refine hg _ _ _ _ _ _ ?_
      cases h : (items x).mapM fun p => typeConvert E p none false none with
      | error e => rfl
      | ok l => rfl
    | _ => cases ha
  rw [e, ← isUnpackedTvt_iff]
  have hgp : isGP (originOf a) = true ↔ (originOf a = generic ∨ originOf a = protocol) := by simp [isGP]
  rw [← hgp]
  by_cases h1 : isUnpackedTvt a = true
  · rw [if_pos h1]; simp only [h1, true_implies, not_true_eq_false, false_implies, and_true]
  rw [if_neg h1]; simp only [eq_false_of_ne_true h1, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
  by_cases h2 : isGP (originOf a) = true
  · rw [if_pos h2]; simp only [h2, true_implies, not_true_eq_false, false_implies, and_true]; exact after_iff _ _ _
  rw [if_neg h2]; simp only [eq_false_of_ne_true h2, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
  by_cases h3 : params E a = []
  · rw [if_pos h3]; simp only [h3, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]; exact after_iff _ _ _
  rw [if_neg h3]; simp only [h3, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
  rw [← after_iff]; refine after_congr fun l => ?_
  rw [← after_iff]; refine after_congr fun l => ?_
  rw [viaE (detE E) (rep E a, originOf a, genArgs a, params E a, l) fun m => After m r _, ← after_iff]
  exact after_congr fun l => copyE E (⟨a, ha⟩, l) r
def aGen (k : Kind) (o : Ob) (l : List Ob) : Alias := ⟨.gen k o l none true, rfl⟩
def star3 : Ob := .gen .unpack (.form "Unpack") [.tvt 3] none true
def c20 : Ob := .cls 20
/-- Wrong `_make_substitution` and `_determine_new_args`: the values of the parameters are put in one after the other; the type parameters are looked up in the reverse order; `*Ts` is not taken apart; a tuple for `Callable` is not taken apart; it is taken apart for each alias; the items of a tuple stay; too many arguments are cut off; too few leave the parameters. Wrong `__getitem__`: `Unpack[Ts]` is no special case; `Generic[T][int]` is good; without parameters the alias; the class of the alias is lost; the arguments are not converted; `*tuple[...]` stays. -/
theorem getWrong : (let S := DetIs E0; let f := fun (i : DetIn) => newArgs E0 (subscript E0) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
      ¬ OnlyP S (fun i => do let l ← f i; f (i.1, i.2.1, l, i.2.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, i.2.2.2.1.reverse, i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => do let l ← f i; if i.2.2.1.any isUnpackedTvt then pure [.tup l] else pure l) ∧
      ¬ OnlyP S (fun i => f (i.1, .none, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, abcCallable, i.2.2)) ∧ ¬ OnlyP S (fun i => do let l ← f i; pure ((i.2.2.1.zip l).map fun p => if (anyL p.1).isSome then p.1 else p.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.take i.2.2.2.1.length)) ∧
      ¬ OnlyP S (fun i => if i.2.2.2.2.length < i.2.2.2.1.length then .ok i.2.2.1 else f i)) ∧
    (let S := GetIs E0; let f := fun (i : Alias × Ob) => subscript E0 i.1.1 i.2
      ¬ OnlyP S (fun i => if isUnpackedTvt i.1.1 then .error ("TypeError", []) else f i) ∧ ¬ OnlyP S (fun i => if isGP (originOf i.1.1) then .ok i.1.1 else f i) ∧ ¬ OnlyP S (fun i => if params E0 i.1.1 = [] then .ok i.1.1 else f i) ∧
      ¬ OnlyP S (fun i => do let r ← f i; pure (match r with | .gen _ o l n b => .gen .plain o l n b | r => r)) ∧ ¬ OnlyP S (fun i => if i.2 = .none then .ok (.gen .plain (originOf i.1.1) [.none] none true) else f i) ∧ ¬ OnlyP S (fun i => if (items i.2).any fun a => match a with | .ga _ _ s => s | _ => false then .error ("TypeError", []) else f i)) :=
  ⟨⟨notOnlyP (detE E0) (al, c20, [.tv 1, .tv 2], [.tv 1, .tv 2], [.tv 2, intT]) (by decide +kernel), notOnlyP (detE E0) (al, c20, [.tv 1, .tv 2], [.tv 1, .tv 2], [strT, intT]) (by decide +kernel), notOnlyP (detE E0) (al, c20, [star3], [.tvt 3], [strT, intT]) (by decide +kernel),
      notOnlyP (detE E0) (al, abcCallable, [.ps 1, intT], [.ps 1], [.lst [strT]]) (by decide +kernel), notOnlyP (detE E0) (al, c20, [.ps 1, intT], [.ps 1], [.lst [strT]]) (by decide +kernel), notOnlyP (detE E0) (al, c20, [.tup [.tv 1]], [.tv 1], [strT]) (by decide +kernel), notOnlyP (detE E0) (al, c20, [.tv 1], [.tv 1], [strT, intT]) (by decide +kernel),
      notOnlyP (detE E0) (al, c20, [.tv 1], [.tv 1], []) (by decide +kernel)⟩,
    ⟨notOnlyP (getE E0) (aGen .unpack (.form "Unpack") [.tvt 3], intT) (by decide +kernel), notOnlyP (getE E0) (aGen .plain generic [.tv 1], intT) (by decide +kernel), notOnlyP (getE E0) (aGen .plain c20 [intT], intT) (by decide +kernel),
      notOnlyP (getE E0) (aGen .callable abcCallable [.ell, .tv 1], intT) (by decide +kernel), notOnlyP (getE E0) (aGen .plain c20 [.tv 1], .none) (by decide +kernel), notOnlyP (getE E0) (aGen .plain c20 [.tv 1, .tv 2], .ga tupleT [intT, strT] true) (by decide +kernel)⟩⟩
def GetRow : Prop := (∀ E : Env, OnlyP (DetIs E) (fun i => newArgs E (subscript E) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP (GetIs E) (fun i => subscript E i.1.1 i.2)) ∧ (type_of% getWrong)
theorem getRow_proven : GetRow := ⟨fun E => ⟨detE E, getE E⟩, getWrong⟩

/-! ### `_generic_class_getitem` -/

/-- `cls[args]` for `Generic`, `Protocol` or a subclass. The parameters are converted. For the two: at least one, all of them type variables, each once (as keys of a dict), and the alias of these. For a subclass: `__typing_prepare_subst__` of each of its `__parameters__` in order, the check of the number, and the alias of the arguments, where that of a TypeVarTuple is taken apart. -/
def ClassIs (i : Nat × Ob) (r : R Ob) : Prop := After ((items i.2).mapM fun p => typeConvert E p none false none) r fun l =>
  (∀ n, (i.1 = 1 ∧ n = "Generic" ∨ i.1 = 2 ∧ n = "Protocol") →
    (l = [] → r = .error ("TypeError", cs "Parameter list to " ++ cs n ++ cs "[...] cannot be empty")) ∧
    (l ≠ [] → (∃ a ∈ l, ¬ IsTypeVarLike a) → r = .error ("TypeError", cs "Parameters to " ++ cs n ++ cs "[...] must all be type variables or parameter specification variables.")) ∧
    (l ≠ [] → (∀ a ∈ l, IsTypeVarLike a) → (firstItems oeq l ≠ l → r = .error ("TypeError", cs "Parameters to " ++ cs n ++ cs "[...] must all be unique")) ∧ (firstItems oeq l = l → GenIs E (.plain, .cls i.1, l, none, true) r))) ∧
  (i.1 ≠ 1 → i.1 ≠ 2 → (E.cPar i.1 = none → r = .error (E.noPar i.1)) ∧ ∀ ps, E.cPar i.1 = some ps → After (prepareAll E (E.cRep i.1) ps ⟨false, l⟩) r fun a =>
    ∀ m, SpecIs E (E.cRep i.1, ps, a.l.length) m → After m r fun _ => After ((ps.zip a.l).mapM fun p => if isTvt p.1 then iter p.2 else pure [p.2]) r fun x => GenIs E (.plain, .cls i.1, x.flatten, none, true) r)
theorem first_len (l : List Ob) : (firstsBy oeq [] l).length ≠ l.length ↔ firstItems oeq l ≠ l := by
  rw [firstsBy_eq oeqEquiv]
  have hs : ∀ l : List Ob, (firstItems oeq l).length ≤ l.length := fun l => by
    unfold firstItems; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  constructor
  · intro h e; rw [e] at h; exact h rfl
  · intro h e; apply h; clear h
    induction l using snocInd with
    | h0 => rfl
    | h1 l a ih =>
      rw [firstItems_snoc] at e ⊢; have := hs l
      by_cases h : l.any (oeq · a) = true
      · rw [if_pos h] at e; simp at e; omega
      · rw [if_neg h] at e ⊢; simp at e; rw [ih e]
theorem classE : OnlyP (ClassIs E) (fun i => classGetitem E i.1 i.2) := by
  rintro ⟨c, x⟩ r; unfold ClassIs classGetitem; dsimp only
  rw [← after_iff]; refine after_congr fun l => ?_
  have gp : ∀ n, isGP (.cls c) = true → (c = 1 ∧ n = "Generic" ∨ c = 2 ∧ n = "Protocol") → (if c = 1 then "Generic" else "Protocol") = n := fun n _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hall : (∀ a ∈ l, IsTypeVarLike a) ↔ l.all isTypeVarLike = true := by simp only [List.all_eq_true, isTypeVarLike_iff]
  have hex : (∃ a ∈ l, ¬ IsTypeVarLike a) ↔ ¬ l.all isTypeVarLike = true := by rw [← hall]; simp
  by_cases hg : isGP (.cls c) = true
  · rw [if_pos hg]
    have hc : c = 1 ∨ c = 2 := by simpa [isGP, generic, protocol] using hg
    have h1 : ∀ P : Prop, (c ≠ 1 → c ≠ 2 → P) := fun P a b => (hc.elim a b).elim
    have h2 : ∀ P : String → Prop, (∀ n, (c = 1 ∧ n = "Generic" ∨ c = 2 ∧ n = "Protocol") → P n) ↔ P (if c = 1 then "Generic" else "Protocol") := fun P =>
      ⟨fun k => k _ (by rcases hc with rfl | rfl <;> simp), fun k n h => gp n hg h ▸ k⟩
    refine Iff.trans ⟨fun k => (h2 _).1 k.1, fun k => ⟨(h2 _).2 k, h1 _⟩⟩ ?_
    rw [hall, hex, ← first_len]
    by_cases he : l = []
    · rw [if_pos he]; simp only [he, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]; rfl
    rw [if_neg he]; simp only [he, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    by_cases ha : l.all isTypeVarLike = true
    · rw [if_neg (c := ¬ l.all isTypeVarLike = true) fun k => k ha]; simp only [ha, not_true_eq_false, false_implies, true_implies, true_and]
      by_cases hu : (firstsBy oeq [] l).length = l.length
      · rw [if_neg (c := (firstsBy oeq [] l).length ≠ l.length) fun k => k hu]
        have hu' : firstItems oeq l = l := Classical.byContradiction fun k => (first_len l).2 k hu
        simp only [hu, not_true_eq_false, false_implies, true_and, hu', true_implies]; exact genE E _ r
      · rw [if_pos (c := (firstsBy oeq [] l).length ≠ l.length) hu]
        have hu' : ¬ firstItems oeq l = l := (first_len l).1 hu
        simp only [hu, not_false_eq_true, true_implies, hu', false_implies, and_true]; rfl
    · rw [if_pos (c := ¬ l.all isTypeVarLike = true) ha]; simp only [eq_false_of_ne_true ha, Bool.false_eq_true, not_false_eq_true, false_implies, true_implies, and_true]; rfl
  · rw [if_neg hg]
    have hc : c ≠ 1 ∧ c ≠ 2 := by simpa [isGP, generic, protocol] using hg
    refine Iff.trans ⟨fun k => k.2 hc.1 hc.2, fun k => ⟨fun n h => (h.elim (fun h => hc.1 h.1) (fun h => hc.2 h.1)).elim, fun _ _ => k⟩⟩ ?_
    cases hp : E.cPar c with
    | none => exact ⟨fun k => k.1 rfl, fun k => ⟨fun _ => k, fun _ h => (by cases h)⟩⟩
    | some ps =>
      refine Iff.trans ⟨fun k => k.2 ps rfl, fun k => ⟨fun h => (by cases h), fun _ h => (by cases h; exact k)⟩⟩ ?_
      dsimp only; rw [← after_iff]; refine after_congr fun a => ?_
      rw [viaE (specE E) (E.cRep c, ps, a.l.length) fun m => After m r _, ← after_iff]; refine after_congr fun _ => ?_
      exact (after_congr fun x : List (List Ob) => genE E (.plain, .cls c, x.flatten, none, true) r).trans (after_iff _ _ fun x : List (List Ob) => mkGen E .plain (.cls c) x.flatten)
/-- Wrong: no text for an empty list; a class is good for Generic; one parameter twice is good; two equal ones are taken as one; the number is not checked; the arguments are not converted; the tuple of a TypeVarTuple stays; the text of Protocol. -/
theorem classWrong : let S := ClassIs E0; let f := fun (i : Nat × Ob) => classGetitem E0 i.1 i.2
    ¬ OnlyP S (fun i => if i.2 = .tup [] then .ok (.gen .plain (.cls i.1) [] none true) else f i) ∧ ¬ OnlyP S (fun i => mkGen E0 .plain (.cls i.1) (items i.2)) ∧ ¬ OnlyP S (fun i => if i.1 = 1 then mkGen E0 .plain (.cls i.1) (items i.2) else f i) ∧ ¬ OnlyP S (fun i => if i.1 = 1 then f (1, .tup (firstItems oeq (items i.2))) else f i) ∧
    ¬ OnlyP S (fun i => f (i.1, .tup ((items i.2).take 2))) ∧ ¬ OnlyP S (fun i => match f i with | .ok (.gen k o l n b) => if l.contains .none then .ok (.gen k o l n b) else if (items i.2).contains .none then .error ("TypeError", []) else .ok (.gen k o l n b) | r => r) ∧
    ¬ OnlyP S (fun i => do let r ← f i; pure (match r with | .gen k o [a, b, c, d] n s => .gen k o [a, .tup [b, c], d] n s | r => r)) ∧ ¬ OnlyP S (fun i => f (if i.1 = 1 then 2 else i.1, i.2)) :=
  ⟨notOnlyP (classE E0) (1, .tup []) (by decide +kernel), notOnlyP (classE E0) (1, intT) (by decide +kernel), notOnlyP (classE E0) (1, .tup [.tv 1, .tv 1]) (by decide +kernel), notOnlyP (classE E0) (1, .tup [.tv 1, .tv 1]) (by decide +kernel), notOnlyP (classE E0) (20, .tup [intT, intT, intT]) (by decide +kernel),
    notOnlyP (classE E0) (20, .tup [.none, intT]) (by decide +kernel), notOnlyP (classE E0) (22, .tup [intT, strT, strT, intT]) (by decide +kernel), notOnlyP (classE E0) (1, .tup []) (by decide +kernel)⟩
def ClassRow : Prop := (∀ E : Env, OnlyP (ClassIs E) (fun i => classGetitem E i.1 i.2)) ∧ (type_of% classWrong)
theorem classRow_proven : ClassRow := ⟨classE, classWrong⟩
end PyLean.CoreLibs.TypingMod
