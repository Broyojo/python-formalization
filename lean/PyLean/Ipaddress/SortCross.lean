import PyLean.ListSort.FalliblePerm2
import PyLean.Ipaddress.SortRefine

/-!
# `list.sort` on items of two classes that cannot be compared across

`sorted(subnets.values())` (Lib/ipaddress.py:291) compares networks with `_BaseNetwork.__lt__`, which
answers for two networks of one version and raises `TypeError` for two of different versions
(:711-713). This file follows CPython's `list.sort` (`ListSort.listSortImplF`, any length) on items
with a class `v` (the version) under a comparison that answers within a class and raises across
(`Cmp`), whatever it answers within a class (it need not be an order):

* every run the sort builds holds one class until a comparison raises: `count_run` and `binarysort`
  compare a new item with one of the run, and `merge_at` first compares the right run's first item
  with an item of the left run (`gallop_right`, Objects/listobject.c:2650);
* so a list holding two classes makes the sort raise, with the exception of a comparison of an item
  with one standing before it in the array as it then is (`sortF_cross`); where the classes stand in
  the input in blocks, the item on the left of that comparison is of the later block.

Nothing here is specific to ipaddress.
-/

namespace PyLean.Ipaddress.SortCross

open PyLean PyLean.ListSort

variable {α : Type}

/-- A comparison that answers for two items of one class and raises for two of different classes. -/
structure Cmp (v : α → Nat) (lt : PLt α) : Prop where
  same : ∀ a b, v a = v b → ∃ c, lt a b = .ok c
  cross : ∀ a b, v a ≠ v b → ∃ e, lt a b = .error e

variable {v : α → Nat} {lt : PLt α} (R : Nat → Nat → Prop)

theorem Cmp.ok_same (H : Cmp v lt) {a b : α} {c : Bool} (h : lt a b = .ok c) : v a = v b := by
  refine Classical.byContradiction (fun hne => ?_)
  obtain ⟨e, he⟩ := H.cross a b hne
  rw [he] at h; cases h

theorem Cmp.err_cross (H : Cmp v lt) {a b : α} {e : PyExc} (h : lt a b = .error e) : v a ≠ v b := by
  intro hab
  obtain ⟨c, hc⟩ := H.same a b hab
  rw [hc] at h; cases h

/-- The exception of a comparison of `a` with `b` of `L`, where `b`'s class may stand before `a`'s. -/
def Bad (v : α → Nat) (lt : PLt α) (L : List α) (e : PyExc) : Prop :=
  ∃ a b, a ∈ L ∧ b ∈ L ∧ R (v b) (v a) ∧ lt a b = .error e

theorem Bad.mono {L L' : List α} {e : PyExc} (h : Bad R v lt L e) (hs : ∀ x ∈ L, x ∈ L') :
    Bad R v lt L' e := by
  obtain ⟨a, b, ha, hb, hr, he⟩ := h
  exact ⟨a, b, hs a ha, hs b hb, hr, he⟩

/-- All items of `L` are of class `c`. -/
def Mono (v : α → Nat) (c : Nat) (L : List α) : Prop := ∀ x ∈ L, v x = c

/-- Items in order of their position: `R` holds between the classes of an earlier and a later one. -/
abbrev PW (v : α → Nat) (L : List α) : Prop := L.Pairwise (fun x y => R (v x) (v y))

/-! ## count_run -/

theorem ascTakeF_cross (H : Cmp v lt) :
    ∀ (prev : α) (rest : List α) (ms : MS), PW R v (prev :: rest) →
      (∀ z ∈ (ascTakeF lt prev rest ms).1, v z = v prev) ∧
      ((ascTakeF lt prev rest ms).2.2.2 = none →
        ∀ y r', (ascTakeF lt prev rest ms).2.1 = y :: r' → v y = v prev) ∧
      (∀ e, (ascTakeF lt prev rest ms).2.2.2 = some e → Bad R v lt (prev :: rest) e)
  | _, [], _, _ => by simp [ascTakeF]
  | prev, z :: rest, ms, hp => by
    have hpz : R (v prev) (v z) := List.rel_of_pairwise_cons hp List.mem_cons_self
    simp only [ascTakeF, isltF]
    cases h : lt z prev with
    | error e =>
      simp only [List.not_mem_nil, false_imp_iff, implies_true, reduceCtorEq, true_and,
        Option.some.injEq, forall_eq']
      exact ⟨z, prev, by simp, by simp, hpz, h⟩
    | ok c =>
      have hv : v z = v prev := H.ok_same h
      cases c with
      | true =>
        simp only [List.not_mem_nil, false_imp_iff, implies_true, reduceCtorEq, List.cons.injEq,
          true_and, and_imp, forall_const]
        exact ⟨fun y r' hy _ => hy ▸ hv, trivial⟩
      | false =>
        simp only
        have ih := ascTakeF_cross H z rest { ms with ncmp := ms.ncmp + 1 } (List.pairwise_cons.mp hp).2
        generalize ascTakeF lt z rest { ms with ncmp := ms.ncmp + 1 } = A at ih
        obtain ⟨t, r, ms1, er⟩ := A
        simp only at ih ⊢
        obtain ⟨i1, i2, i3⟩ := ih
        refine ⟨?_, fun hn y r' hr => (i2 hn y r' hr).trans hv, fun e he =>
          (i3 e he).mono R (fun x hx => List.mem_cons_of_mem _ hx)⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact (i1 w hw).trans hv

theorem descLoopF_cross (H : Cmp v lt) (c : Nat) :
    ∀ (done grp : List α) (prev : α) (rest : List α) (ms : MS), Mono v c (done ++ grp) → v prev = c →
      PW R v (prev :: rest) →
      ((descLoopF lt done grp prev rest ms).2.2.2 = none →
        ∃ cons, cons ++ (descLoopF lt done grp prev rest ms).2.1 = rest ∧
          (descLoopF lt done grp prev rest ms).1.Perm (done ++ grp ++ cons) ∧
          Mono v c (descLoopF lt done grp prev rest ms).1) ∧
      (∀ e, (descLoopF lt done grp prev rest ms).2.2.2 = some e → Bad R v lt (prev :: rest) e)
  | done, grp, _, [], ms, hm, _, _ => by
    simp only [descLoopF, reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
    refine ⟨[], rfl, by simp; exact List.Perm.append_left _ (List.reverse_perm _), ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hm x (List.mem_append_left _ h)
    · exact hm x (List.mem_append_right _ (List.mem_reverse.mp h))
  | done, grp, prev, z :: rest, ms, hm, hpc, hp => by
    have hpz : R (v prev) (v z) := List.rel_of_pairwise_cons hp List.mem_cons_self
    have hp' : PW R v (z :: rest) := (List.pairwise_cons.mp hp).2
    have sub : ∀ x ∈ z :: rest, x ∈ prev :: z :: rest := fun x hx => List.mem_cons_of_mem _ hx
    simp only [descLoopF, isltF]
    cases h : lt z prev with
    | error e =>
      simp only [reduceCtorEq, false_imp_iff, Option.some.injEq, forall_eq', true_and]
      exact ⟨z, prev, by simp, by simp, hpz, h⟩
    | ok b =>
      have hv : v z = c := (H.ok_same h).trans hpc
      cases b with
      | true =>
        simp only
        have hm' : Mono v c (done ++ grp.reverse ++ [z]) := by
          intro x hx
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · exact hm x (List.mem_append_left _ hx)
          · exact hm x (List.mem_append_right _ hx)
          · exact hv
        obtain ⟨i1, i2⟩ := descLoopF_cross H c (done ++ grp.reverse) [z] z rest _ hm' hv hp'
        refine ⟨fun hn => ?_, fun e he => (i2 e he).mono R sub⟩
        obtain ⟨cons, h1, h2, h3⟩ := i1 hn
        refine ⟨z :: cons, by rw [List.cons_append, h1], h2.trans ?_, h3⟩
        have : done ++ grp.reverse ++ [z] ++ cons = done ++ grp.reverse ++ (z :: cons) := by simp
        rw [this, List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.Perm.append_right _ (List.reverse_perm _))
      | false =>
        simp only
        cases h2 : lt prev z with
        | error e =>
          exact absurd (H.ok_same h).symm (H.err_cross h2)
        | ok b2 =>
          cases b2 with
          | true =>
            simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
            refine ⟨[], by simp, by simp; exact List.Perm.append_left _ (List.reverse_perm _), ?_⟩
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hm x (List.mem_append_left _ h)
            · exact hm x (List.mem_append_right _ (List.mem_reverse.mp h))
          | false =>
            simp only
            have hm' : Mono v c (done ++ (grp ++ [z])) := by
              intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx | rfl
              · exact hm x (List.mem_append_left _ hx)
              · exact hm x (List.mem_append_right _ hx)
              · exact hv
            obtain ⟨i1, i2⟩ := descLoopF_cross H c done (grp ++ [z]) z rest _ hm' hv hp'
            refine ⟨fun hn => ?_, fun e he => (i2 e he).mono R sub⟩
            obtain ⟨cons, h1, h2, h3⟩ := i1 hn
            refine ⟨z :: cons, by rw [List.cons_append, h1], h2.trans (by simp), h3⟩

theorem pw_cons_of (a : α) (L : List α) (h : ∀ z ∈ L, R (v a) (v z)) (hL : PW R v L) : PW R v (a :: L) :=
  List.pairwise_cons.mpr ⟨h, hL⟩

theorem countRunF_cross (H : Cmp v lt) (xs : List α) (ms : MS) (hp : PW R v xs) :
    ((countRunF lt xs ms).2.2.2 = none →
      ∃ run, (countRunF lt xs ms).2.1 = run ++ xs.drop (countRunF lt xs ms).1 ∧
        run.Perm (xs.take (countRunF lt xs ms).1) ∧ ∃ c, Mono v c run) ∧
    (∀ e, (countRunF lt xs ms).2.2.2 = some e → Bad R v lt xs e) := by
  match xs with
  | [] => simp [countRunF, Mono]
  | x0 :: rest =>
    simp only [countRunF]
    have A := ascTakeF_cross R H x0 rest ms hp
    have sp := ascTakeF_spec lt x0 rest ms
    generalize ascTakeF lt x0 rest ms = T at A sp
    obtain ⟨t, r, ms1, er⟩ := T
    simp only at A sp
    obtain ⟨a1, a2, a3⟩ := A
    have hmono : Mono v (v x0) (x0 :: t) := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact a1 z hz
    cases er with
    | some e =>
      simp only [reduceCtorEq, false_imp_iff, Option.some.injEq, forall_eq', true_and]
      exact a3 e rfl
    | none =>
      simp only
      match r, sp, a2 with
      | [], sp, _ =>
        simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
        subst sp
        refine ⟨x0 :: t, by simp, by simp, _, hmono⟩
      | y :: r', sp, a2 =>
        have hy : v y = v x0 := a2 rfl y r' rfl
        subst sp
        have hxs : x0 :: (t ++ y :: r') = (x0 :: t) ++ y :: r' := rfl
        have hpr : PW R v (y :: r') := by
          rw [hxs] at hp; exact (List.pairwise_append.mp hp).2.1
        have hearly : ∃ c ms2, (if (x0 :: t).length > 1 then
            isltF lt ms1 x0 ((x0 :: t).getLast (by simp)) else (.ok false, ms1)) = (.ok c, ms2) := by
          split
          · obtain ⟨c, hc⟩ := H.same x0 ((x0 :: t).getLast (by simp))
              (hmono _ (List.getLast_mem _)).symm
            exact ⟨c, { ms1 with ncmp := ms1.ncmp + 1 }, by simp only [isltF, hc]⟩
          · exact ⟨false, ms1, rfl⟩
        obtain ⟨c, ms2, he⟩ := hearly
        rw [he]
        have hdrop1 : ((x0 :: t) ++ y :: r').drop (x0 :: t).length = y :: r' := List.drop_left
        have htake1 : ((x0 :: t) ++ y :: r').take (x0 :: t).length = x0 :: t := List.take_left
        cases c with
        | true =>
          simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
          refine ⟨x0 :: t, ?_, ?_, _, hmono⟩
          · rw [← hxs] at hdrop1; rw [hdrop1]; rfl
          · rw [← hxs] at htake1; rw [htake1]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmd : Mono v (v x0) ((x0 :: t).reverse ++ [y]) := by
            intro z hz
            simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hmono z hz
            · exact hy
          have D := descLoopF_cross R H (v x0) (x0 :: t).reverse [y] y r' ms2 hmd hy hpr
          generalize descLoopF lt (x0 :: t).reverse [y] y r' ms2 = DR at D
          obtain ⟨pre, r2, ms3, er2⟩ := DR
          simp only at D
          obtain ⟨d1, d2⟩ := D
          have subY : ∀ z ∈ y :: r', z ∈ x0 :: (t ++ y :: r') := by
            intro z hz; rw [hxs]; exact List.mem_append_right _ hz
          cases er2 with
          | some e =>
            simp only [reduceCtorEq, false_imp_iff, Option.some.injEq, forall_eq', true_and]
            exact (d2 e rfl).mono R subY
          | none =>
            obtain ⟨cons, hc1, hc2, hc3⟩ := d1 rfl
            simp only
            match hrun : pre.reverse with
            | [] => simp [Mono]
            | w :: ws =>
              simp only
              have hwmem : ∀ z ∈ w :: ws, z ∈ pre := fun z hz => by
                rw [← hrun] at hz; exact List.mem_reverse.mp hz
              have hLv : v ((w :: ws).getLast (by simp)) = v x0 := hc3 _ (hwmem _ (List.getLast_mem _))
              have hpr2 : PW R v ((w :: ws).getLast (by simp) :: r2) := by
                have h1 : PW R v (y :: (cons ++ r2)) := by rw [hc1]; exact hpr
                refine pw_cons_of R _ _ (fun z hz => ?_) (List.pairwise_append.mp (List.pairwise_cons.mp h1).2).2.1
                rw [hLv, ← hy]
                exact List.rel_of_pairwise_cons h1 (List.mem_append_right _ hz)
              have A2 := ascTakeF_cross R H _ r2 ms3 hpr2
              have sp2 := ascTakeF_spec lt ((w :: ws).getLast (by simp)) r2 ms3
              generalize ascTakeF lt ((w :: ws).getLast (by simp)) r2 ms3 = T2 at A2 sp2
              obtain ⟨e', r3, ms4, er3⟩ := T2
              simp only at A2 sp2
              obtain ⟨b1, -, b3⟩ := A2
              cases er3 with
              | some e =>
                simp only [reduceCtorEq, false_imp_iff, Option.some.injEq, forall_eq', true_and]
                refine (b3 e rfl).mono R (fun z hz => ?_)
                rcases List.mem_cons.mp hz with hz | hz
                · have := hc2.mem_iff.mp (hwmem _ (List.getLast_mem (l := w :: ws) (by simp)))
                  rw [← hz] at this
                  rw [hxs]
                  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at this ⊢
                  rcases this with (h | h) | h
                  · exact Or.inl h
                  · exact Or.inr (by rw [h]; exact List.mem_cons_self)
                  · exact Or.inr (List.mem_cons_of_mem _ (by rw [← hc1]; exact List.mem_append_left _ h))
                · rw [hxs]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [← hc1]; exact List.mem_append_right _ hz))
              | none =>
                simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
                have hlenw : (w :: ws).length = (x0 :: t).length + 1 + cons.length := by
                  rw [← hrun, List.length_reverse, hc2.length_eq]; simp; omega
                have hX : x0 :: (t ++ y :: r') = ((x0 :: t) ++ y :: cons ++ e') ++ r3 := by
                  simp [← hc1, ← sp2]
                have hn : (w :: ws).length + e'.length = ((x0 :: t) ++ y :: cons ++ e').length := by
                  rw [hlenw]; simp; omega
                refine ⟨(w :: ws) ++ e', ?_, ?_, v x0, ?_⟩
                · rw [hn, hX, List.drop_left, List.append_assoc]
                · rw [hn, hX, List.take_left]
                  refine List.Perm.append_right _ ?_
                  rw [← hrun]
                  refine (List.reverse_perm _).trans (hc2.trans ?_)
                  have : (x0 :: t).reverse ++ [y] ++ cons = (x0 :: t).reverse ++ (y :: cons) := by simp
                  rw [this]
                  exact List.Perm.append_right _ (List.reverse_perm _)
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · exact hc3 z (hwmem z hz)
                  · exact (b1 z hz).trans hLv

/-! ## binarysort -/

theorem binLoopF_ok (test : Nat → MS → Py Bool × MS) (h : ∀ m ms, ∃ c ms', test m ms = (.ok c, ms')) :
    ∀ fuel lo hi ms, ∃ l ms', binLoopF test fuel lo hi ms = (.ok l, ms')
  | 0, lo, _, ms => ⟨lo, ms, rfl⟩
  | fuel + 1, lo, hi, ms => by
    simp only [binLoopF]
    split
    · obtain ⟨c, ms', hc⟩ := h (lo + (hi - lo) / 2) ms
      rw [hc]
      simp only
      split
      · exact binLoopF_ok test h fuel _ hi ms'
      · exact binLoopF_ok test h fuel lo _ ms'
    · exact ⟨lo, ms, rfl⟩

theorem bsInsertF_same (H : Cmp v lt) (c : Nat) (sorted : List α) (p : α) (ms : MS)
    (hm : Mono v c sorted) (hp : v p = c) : ∃ s ms', bsInsertF lt sorted p ms = (.ok s, ms') := by
  simp only [bsInsertF]
  obtain ⟨l, ms', hl⟩ := binLoopF_ok (fun m ms => notF (isltF lt ms p (sorted.getD m p))) (by
    intro m ms
    have hq : v (sorted.getD m p) = c := by
      rw [List.getD_eq_getElem?_getD]
      cases h : sorted[m]? with
      | none => simpa using hp
      | some q => simpa using hm q (List.mem_of_getElem? h)
    obtain ⟨b, hb⟩ := H.same p (sorted.getD m p) (by rw [hq, hp])
    exact ⟨!b, { ms with ncmp := ms.ncmp + 1 }, by simp only [notF, isltF, hb]⟩) (sorted.length + 1) 0 sorted.length ms
  rw [hl]
  exact ⟨_, _, rfl⟩

theorem bsInsertF_cross (H : Cmp v lt) (c : Nat) (sorted : List α) (p : α) (ms : MS)
    (hm : Mono v c sorted) (hne : sorted ≠ []) (hp : v p ≠ c) :
    ∃ e ms', bsInsertF lt sorted p ms = (.error e, ms') ∧ ∃ q ∈ sorted, lt p q = .error e := by
  have hlen : 0 < sorted.length := List.length_pos_iff.mpr hne
  have hm' : sorted.length / 2 < sorted.length := Nat.div_lt_self hlen (by omega)
  have hq : sorted.getD (sorted.length / 2) p ∈ sorted := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
    exact List.getElem_mem hm'
  obtain ⟨e, he⟩ := H.cross p (sorted.getD (sorted.length / 2) p) (by rw [hm _ hq]; exact hp)
  refine ⟨e, { ms with ncmp := ms.ncmp + 1 }, ?_, _, hq, he⟩
  simp only [bsInsertF, binLoopF, Nat.zero_add, Nat.sub_zero, if_pos hlen, notF, isltF, he]

theorem bsLoopF_cross (H : Cmp v lt) (c : Nat) :
    ∀ (ps sorted : List α) (ms : MS), sorted ≠ [] → Mono v c sorted → (∀ p ∈ ps, R c (v p)) →
      ((bsLoopF lt sorted ps ms).2.2 = none → Mono v c (bsLoopF lt sorted ps ms).1) ∧
      (∀ e, (bsLoopF lt sorted ps ms).2.2 = some e → Bad R v lt (sorted ++ ps) e)
  | [], sorted, ms, _, hm, _ => by simp [bsLoopF, hm]
  | p :: ps, sorted, ms, hne, hm, hR => by
    simp only [bsLoopF]
    by_cases hp : v p = c
    · obtain ⟨s, ms', hs⟩ := bsInsertF_same H c sorted p ms hm hp
      rw [hs]
      simp only
      have hperm := bsInsertF_perm lt sorted p ms s ms' hs
      have hsm : Mono v c s := by
        intro x hx
        rcases List.mem_append.mp (hperm.mem_iff.mp hx) with h | h
        · exact hm x h
        · rw [List.mem_singleton.mp h]; exact hp
      have hsne : s ≠ [] := by
        intro h; rw [h] at hperm; have := hperm.length_eq; simp at this
      obtain ⟨i1, i2⟩ := bsLoopF_cross H c ps s ms' hsne hsm (fun q hq => hR q (List.mem_cons_of_mem _ hq))
      refine ⟨i1, fun e he => (i2 e he).mono R (fun x hx => ?_)⟩
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp (hperm.mem_iff.mp h) with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · obtain ⟨e, ms', hs, q, hq, hpq⟩ := bsInsertF_cross H c sorted p ms hm hne hp
      rw [hs]
      simp only [reduceCtorEq, false_imp_iff, Option.some.injEq, forall_eq', true_and]
      exact ⟨p, q, List.mem_append_right _ List.mem_cons_self, List.mem_append_left _ hq,
        by rw [hm q hq]; exact hR p List.mem_cons_self, hpq⟩

theorem binarysortF_cross (H : Cmp v lt) (a : List α) (n ok : Nat) (ms : MS) (hp : PW R v a)
    (hk : (if ok = 0 then 1 else ok) ≤ n) (hn : n ≤ a.length)
    (hm : ∀ x ∈ a.take (if ok = 0 then 1 else ok), ∀ y ∈ a.take (if ok = 0 then 1 else ok), v x = v y) :
    ((binarysortF lt a n ok ms).2.2 = none →
      ∃ s, (binarysortF lt a n ok ms).1 = s ++ a.drop n ∧ s.Perm (a.take n) ∧ ∃ c, Mono v c s) ∧
    (∀ e, (binarysortF lt a n ok ms).2.2 = some e → Bad R v lt a e) := by
  simp only [binarysortF]
  generalize hK : (if ok = 0 then 1 else ok) = k at hk hm
  have hk1 : 1 ≤ k := by rw [← hK]; split <;> omega
  have hne : a.take k ≠ [] := by
    have hl : (a.take k).length = k := List.length_take_of_le (by omega)
    intro h; rw [h] at hl; simp at hl; omega
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  have hmono : Mono v (v q0) (a.take k) := fun x hx => hm x hx q0 hq0
  have hsplit : a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
  have hR : ∀ p ∈ (a.take n).drop k, R (v q0) (v p) := by
    intro p hp'
    have hpd : p ∈ a.drop k := by
      rw [List.drop_take] at hp'; exact List.mem_of_mem_take hp'
    have := hp
    rw [hsplit] at this
    exact (List.pairwise_append.mp this).2.2 q0 hq0 p hpd
  have B := bsLoopF_cross R H (v q0) ((a.take n).drop k) (a.take k) ms hne hmono hR
  have P := bsLoopF_perm lt (a.take k) ((a.take n).drop k) ms
  generalize bsLoopF lt (a.take k) ((a.take n).drop k) ms = BR at B P
  obtain ⟨s, ms', e⟩ := BR
  simp only at B P ⊢
  have e1 : a.take k ++ (a.take n).drop k = a.take n := by
    conv => rhs; rw [← List.take_append_drop k (a.take n)]
    rw [List.take_take, Nat.min_eq_left hk]
  rw [e1] at B P
  refine ⟨fun h => ⟨s, rfl, P, _, B.1 h⟩, fun e he => (B.2 e he).mono R (fun x hx => List.mem_of_mem_take hx)⟩

/-! ## merge_at -/

theorem map_val_pmap {P : α → Prop} : ∀ (L : List α) (h : ∀ x ∈ L, P x),
    (L.pmap Subtype.mk h).map Subtype.val = L
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.pmap, List.map_cons, List.cons.injEq, true_and]
    exact map_val_pmap L _

/-- Two runs of one class merge without raising. -/
theorem mergeAtF_same (H : Cmp v lt) (c : Nat) (A B : List α) (ms : MS) (hA : Mono v c A) (hB : Mono v c B) :
    (mergeAtF lt A B ms).2.2 = none := by
  let f : {x // v x = c} → {x // v x = c} → Bool := fun a b =>
    match lt a.1 b.1 with
    | .ok r => r
    | .error _ => false
  have HR : SortRefine.Refines lt Subtype.val f (fun _ => False) := by
    constructor
    · intro a b r h
      show (match lt a.1 b.1 with | .ok r => r | .error _ => false) = r
      rw [h]
    · intro a b e h
      obtain ⟨r, hr⟩ := H.same a.1 b.1 (by rw [a.2, b.2])
      rw [hr] at h; cases h
  have := SortRefine.mergeAtF_ref HR (A.pmap Subtype.mk hA) (B.pmap Subtype.mk hB) ms
  have eA : (A.pmap Subtype.mk hA).map Subtype.val = A := map_val_pmap (P := fun x => v x = c) A hA
  have eB : (B.pmap Subtype.mk hB).map Subtype.val = B := map_val_pmap (P := fun x => v x = c) B hB
  rw [eA, eB] at this
  rcases this with h | ⟨_, _, _, _, hq⟩
  · rw [h]
  · exact hq.elim

/-- Runs of two classes: `merge_at`'s first comparison, `gallop_right` of the right run's first item
in the left run (Objects/listobject.c:2650), raises. -/
theorem mergeAtF_cross (H : Cmp v lt) (A B : List α) (ms : MS) (a0 b0 : α) (hA : a0 ∈ A) (hb : B.head? = some b0)
    (hAB : ∀ a ∈ A, v a ≠ v b0) :
    ∃ e, (mergeAtF lt A B ms).2.2 = some e ∧ ∃ a ∈ A, lt b0 a = .error e := by
  obtain ⟨B', rfl⟩ : ∃ B', B = b0 :: B' := by
    cases B with
    | nil => cases hb
    | cons b B' => simp at hb; exact ⟨B', by rw [hb]⟩
  have hne : 0 < A.length := List.length_pos_of_mem hA
  have hq : A.getD 0 b0 ∈ A := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hne]; exact List.getElem_mem hne
  obtain ⟨e, he⟩ := H.cross b0 (A.getD 0 b0) (fun h => hAB _ hq h.symm)
  refine ⟨e, ?_, _, hq, he⟩
  simp only [mergeAtF, gallopRightF, gallopCoreF, notF, isltF, he]

theorem seg_mem {arr : List α} {b n : Nat} {x : α} (h : x ∈ seg arr b n) : x ∈ arr :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem mono_map {c : Nat} {L L' : List α} (hp : L.Perm L') (hm : Mono v c L) : L.map v = L'.map v := by
  have hm' : Mono v c L' := fun x hx => hm x (hp.mem_iff.mpr hx)
  have e1 : L.map v = List.replicate L.length c := List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb; exact hm x hx⟩
  have e2 : L'.map v = List.replicate L'.length c := List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb; exact hm' x hx⟩
  rw [e1, e2, hp.length_eq]

/-- `merge_at` on the array, from a state without exception: two runs of one class give a run of
that class; runs of two classes give the exception of a comparison of an item of the right run with
one of the left. -/
theorem mergeAtArrF_cross (H : Cmp v lt) (b n1 n2 : Nat) (arr : List α) (ms : MS)
    (hlen : b + n1 + n2 ≤ arr.length) (h1 : 0 < n1) (h2 : 0 < n2) (hp : PW R v arr)
    (c1 c2 : Nat) (hu : Mono v c1 (seg arr b n1)) (ht : Mono v c2 (seg arr (b + n1) n2)) :
    ((mergeAtArrF lt b n1 n2 (arr, ms, none)).2.2 = none ∧
      (mergeAtArrF lt b n1 n2 (arr, ms, none)).1.length = arr.length ∧
      (mergeAtArrF lt b n1 n2 (arr, ms, none)).1.take b = arr.take b ∧
      (mergeAtArrF lt b n1 n2 (arr, ms, none)).1.drop (b + n1 + n2) = arr.drop (b + n1 + n2) ∧
      Mono v c1 (seg (mergeAtArrF lt b n1 n2 (arr, ms, none)).1 b (n1 + n2)) ∧
      (mergeAtArrF lt b n1 n2 (arr, ms, none)).1.Perm arr ∧
      (mergeAtArrF lt b n1 n2 (arr, ms, none)).1.map v = arr.map v) ∨
    ∃ e, (mergeAtArrF lt b n1 n2 (arr, ms, none)).2.2 = some e ∧ Bad R v lt arr e := by
  have hA := seg_length arr b n1 (by omega)
  have hB := seg_length arr (b + n1) n2 (by omega)
  simp only [mergeAtArrF]
  have hP := mergeAtF_perm lt (seg arr b n1) (seg arr (b + n1) n2) ms
  unfold seg at hu ht hA hB hP
  by_cases hc : c1 = c2
  · subst hc
    have hn := mergeAtF_same H c1 _ _ ms hu ht
    generalize mergeAtF lt ((arr.drop b).take n1) ((arr.drop (b + n1)).take n2) ms = M at hn hP
    obtain ⟨m, ms', e⟩ := M
    simp only at hn hP ⊢
    subst hn
    left
    have hml : m.length = n1 + n2 := by rw [hP.length_eq]; simp [hA, hB]
    have htb : (arr.take b).length = b := by simp; omega
    have hsegm : seg (arr.take b ++ m ++ arr.drop (b + n1 + n2)) b (n1 + n2) = m := by
      unfold seg
      rw [List.append_assoc, List.drop_left' htb, List.take_left' hml]
    have hmono : Mono v c1 m := by
      intro x hx
      rcases List.mem_append.mp (hP.mem_iff.mp hx) with h | h
      · exact hu x h
      · exact ht x h
    have hsplit : arr = arr.take b ++ ((arr.drop b).take n1 ++ (arr.drop (b + n1)).take n2) ++
        arr.drop (b + n1 + n2) := by
      have e1 : (arr.drop b).take n1 ++ (arr.drop (b + n1)).take n2 = (arr.drop b).take (n1 + n2) := by
        rw [List.take_add, List.drop_drop]
      have e2 : arr.drop (b + n1 + n2) = (arr.drop b).drop (n1 + n2) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e1, e2, List.append_assoc, List.take_append_drop, List.take_append_drop]
    refine ⟨rfl, by simp; omega, ?_, ?_, by rw [hsegm]; exact hmono, ?_, ?_⟩
    · rw [List.append_assoc, List.take_left' htb]
    · rw [List.drop_left' (by simp; omega)]
    · conv => rhs; rw [hsplit]
      exact (hP.append_left _).append_right _
    · conv => rhs; rw [hsplit]
      simp only [List.map_append]
      rw [mono_map hP hmono, List.map_append]
  · right
    have hne2 : (arr.drop (b + n1)).take n2 ≠ [] := by
      intro h; rw [h] at hB; simp at hB; omega
    obtain ⟨b0, hb0⟩ : ∃ b0, ((arr.drop (b + n1)).take n2).head? = some b0 := by
      cases h : (arr.drop (b + n1)).take n2 with
      | nil => exact absurd h hne2
      | cons x _ => exact ⟨x, rfl⟩
    have hb0m : b0 ∈ (arr.drop (b + n1)).take n2 := List.mem_of_head? hb0
    have hne1 : (arr.drop b).take n1 ≠ [] := by
      intro h; rw [h] at hA; simp at hA; omega
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hne1
    obtain ⟨e, he, a, ha, hab⟩ := mergeAtF_cross H _ _ ms a0 b0 ha0 hb0
      (fun a ha h => hc (by rw [← hu a ha, h, ht b0 hb0m]))
    refine ⟨e, ?_, b0, a, seg_mem hb0m, seg_mem ha, ?_, hab⟩
    · generalize mergeAtF lt ((arr.drop b).take n1) ((arr.drop (b + n1)).take n2) ms = M at he
      obtain ⟨m, ms', e'⟩ := M
      simp only at he ⊢
      exact he
    · have hsplit : arr = (arr.take (b + n1) ++ (arr.drop (b + n1))) := (List.take_append_drop _ _).symm
      have ha' : a ∈ arr.take (b + n1) := by
        have : (arr.drop b).take n1 = (arr.take (b + n1)).drop b := by rw [List.drop_take]; simp
        rw [this] at ha; exact List.mem_of_mem_drop ha
      have hb' : b0 ∈ arr.drop (b + n1) := List.mem_of_mem_take hb0m
      have := hp
      rw [hsplit] at this
      exact (List.pairwise_append.mp this).2.2 a ha' b0 hb'

/-! ## The pending runs -/

/-- The pending runs (top first) tile `[0, p)`, each holding one class. -/
def MRuns (v : α → Nat) (arr : List α) : List Slice → Nat → Prop
  | [], p => p = 0
  | e :: rest, p => e.base + e.len = p ∧ 0 < e.len ∧ (∃ c, Mono v c (seg arr e.base e.len)) ∧
      MRuns v arr rest e.base

theorem mruns_congr : ∀ (stk : List Slice) (p : Nat) (arr arr' : List α), arr'.take p = arr.take p →
    MRuns v arr stk p → MRuns v arr' stk p
  | [], _, _, _, _, h => h
  | e :: rest, p, arr, arr', ht, ⟨h1, h2, ⟨c, h3⟩, h4⟩ => by
    refine ⟨h1, h2, ⟨c, ?_⟩, mruns_congr rest e.base arr arr' ?_ h4⟩
    · rw [← seg_take arr' _ _ p (by omega), ht, seg_take arr _ _ p (by omega)]; exact h3
    · have := congrArg (List.take e.base) ht
      rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at this

/-- The sort's state: no exception yet, the runs of one class each, the array a permutation of the
input with the classes where they stood; or an exception of a comparison of an item with one whose
class may stand before it. -/
def Inv (v : α → Nat) (lt : PLt α) (xs : List α) (stk : List Slice) (p : Nat) (s : FRes α) : Prop :=
  (s.2.2 = none ∧ MRuns v s.1 stk p ∧ s.1.Perm xs ∧ s.1.map v = xs.map v) ∨
    ∃ e, s.2.2 = some e ∧ Bad R v lt xs e

theorem pw_of_map {arr xs : List α} (h : arr.map v = xs.map v) (hX : PW R v xs) : PW R v arr := by
  have : (xs.map v).Pairwise R := List.pairwise_map.mpr hX
  rw [← h] at this
  exact List.pairwise_map.mp this

theorem inv_merge_top (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (N p : Nat) (t u : Slice)
    (rest : List Slice) (s : FRes α) (q : Nat) (h : Inv R v lt xs (t :: u :: rest) p s) (hN : s.1.length = N)
    (hp : p ≤ N) :
    Inv R v lt xs (⟨u.base, u.len + t.len, q⟩ :: rest) p (mergeAtArrF lt u.base u.len t.len s) ∧
      (mergeAtArrF lt u.base u.len t.len s).1.length = N ∧
      ((mergeAtArrF lt u.base u.len t.len s).2.2 = none →
        (mergeAtArrF lt u.base u.len t.len s).1.drop p = s.1.drop p) := by
  obtain ⟨arr, ms, er⟩ := s
  rcases h with ⟨hn, hr, hperm, hmap⟩ | ⟨e, he, hb⟩
  · simp only at hn hr hperm hmap hN
    subst hn
    obtain ⟨ht1, ht2, ⟨c2, ht3⟩, hu1, hu2, ⟨c1, hu3⟩, hr'⟩ := hr
    rw [← hu1] at ht3
    rcases mergeAtArrF_cross R H u.base u.len t.len arr ms (by omega) hu2 ht2 (pw_of_map R hmap hX)
      c1 c2 hu3 ht3 with ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨e, he, hb⟩
    · refine ⟨Or.inl ⟨m1, ⟨by simp; omega, by simp; omega, ⟨c1, m5⟩,
        mruns_congr rest u.base arr _ m3 hr'⟩, m6.trans hperm, m7.trans hmap⟩, by rw [m2, hN], fun _ => ?_⟩
      rw [← show u.base + u.len + t.len = p by omega, m4]
    · exact ⟨Or.inr ⟨e, he, hb.mono R (fun x hx => hperm.mem_iff.mp hx)⟩,
        by rw [(mergeAtArrF_perm lt _ _ _ _).length_eq, hN], fun h => by rw [he] at h; cases h⟩
  · simp only at he
    subst he
    exact ⟨Or.inr ⟨e, rfl, hb⟩, hN, fun h => by cases h⟩

theorem mergeAtArrF_none {b n1 n2 : Nat} {s : FRes α} (h : (mergeAtArrF lt b n1 n2 s).2.2 = none) :
    s.2.2 = none := by
  obtain ⟨arr, ms, e⟩ := s
  cases e with
  | none => rfl
  | some e => simp [mergeAtArrF] at h

theorem inv_merge_second (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (N p : Nat) (t u w : Slice)
    (rest : List Slice) (s : FRes α) (h : Inv R v lt xs (t :: u :: w :: rest) p s) (hN : s.1.length = N)
    (hp : p ≤ N) :
    Inv R v lt xs (t :: ⟨w.base, w.len + u.len, w.power⟩ :: rest) p (mergeAtArrF lt w.base w.len u.len s) ∧
      (mergeAtArrF lt w.base w.len u.len s).1.length = N := by
  obtain ⟨arr, ms, er⟩ := s
  rcases h with ⟨hn, hr, hperm, hmap⟩ | ⟨e, he, hb⟩
  · simp only at hn hr hperm hmap hN
    subst hn
    obtain ⟨ht1, ht2, ⟨c3, ht3⟩, hu1, hu2, ⟨c2, hu3⟩, hw1, hw2, ⟨c1, hw3⟩, hr'⟩ := hr
    rw [← hw1] at hu3
    rcases mergeAtArrF_cross R H w.base w.len u.len arr ms (by omega) hw2 hu2 (pw_of_map R hmap hX)
      c1 c2 hw3 hu3 with ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨e, he, hb⟩
    · refine ⟨Or.inl ⟨m1, ⟨ht1, ht2, ⟨c3, ?_⟩, by simp; omega, by simp; omega, ⟨c1, m5⟩,
        mruns_congr rest w.base arr _ m3 hr'⟩, m6.trans hperm, m7.trans hmap⟩, by rw [m2, hN]⟩
      have : seg (mergeAtArrF lt w.base w.len u.len (arr, ms, none)).1 t.base t.len = seg arr t.base t.len := by
        unfold seg
        rw [show t.base = w.base + w.len + u.len by omega, m4]
      rw [this]; exact ht3
    · exact ⟨Or.inr ⟨e, he, hb.mono R (fun x hx => hperm.mem_iff.mp hx)⟩,
        by rw [(mergeAtArrF_perm lt _ _ _ _).length_eq, hN]⟩
  · simp only at he
    subst he
    exact ⟨Or.inr ⟨e, rfl, hb⟩, hN⟩

theorem mergeWhile_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (N p power : Nat) :
    ∀ (n : Nat) (stk : List Slice) (s : FRes α), stk.length ≤ n →
      Inv R v lt xs stk p s → s.1.length = N → p ≤ N →
      Inv R v lt xs (mergeWhile (mergeAtArrF lt) power stk s).1 p (mergeWhile (mergeAtArrF lt) power stk s).2 ∧
        (mergeWhile (mergeAtArrF lt) power stk s).2.1.length = N ∧
        ((mergeWhile (mergeAtArrF lt) power stk s).2.2.2 = none →
          s.2.2 = none ∧ (mergeWhile (mergeAtArrF lt) power stk s).2.1.drop p = s.1.drop p) := by
  intro n
  induction n with
  | zero =>
    intro stk s h hr hN hp
    match stk with
    | [] => simp only [mergeWhile]; exact ⟨hr, hN, fun h => ⟨h, trivial⟩⟩
  | succ n ih =>
    intro stk s h hr hN hp
    match stk with
    | t :: u :: rest =>
      rw [mergeWhile]
      split
      · have hm := inv_merge_top R H xs hX N p t u rest s u.power hr hN hp
        have := ih _ (mergeAtArrF lt u.base u.len t.len s) (by simp at h ⊢; omega) hm.1 hm.2.1 hp
        refine ⟨this.1, this.2.1, fun hn => ?_⟩
        obtain ⟨h1, h2⟩ := this.2.2 hn
        exact ⟨mergeAtArrF_none h1, h2.trans (hm.2.2 h1)⟩
      · exact ⟨hr, hN, fun h => ⟨h, rfl⟩⟩
    | [t] => simp only [mergeWhile]; exact ⟨hr, hN, fun h => ⟨h, trivial⟩⟩
    | [] => simp only [mergeWhile]; exact ⟨hr, hN, fun h => ⟨h, trivial⟩⟩

theorem foundNewRun_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (N p n2 : Nat)
    (stk : List Slice) (s : FRes α) (hr : Inv R v lt xs stk p s) (hN : s.1.length = N) (hp : p ≤ N) :
    Inv R v lt xs (foundNewRun (mergeAtArrF lt) N n2 stk s).1 p (foundNewRun (mergeAtArrF lt) N n2 stk s).2 ∧
      (foundNewRun (mergeAtArrF lt) N n2 stk s).2.1.length = N ∧
      ((foundNewRun (mergeAtArrF lt) N n2 stk s).2.2.2 = none →
        s.2.2 = none ∧ (foundNewRun (mergeAtArrF lt) N n2 stk s).2.1.drop p = s.1.drop p) := by
  unfold foundNewRun
  split
  · exact ⟨hr, hN, fun h => ⟨h, rfl⟩⟩
  · rename_i top rest
    have := mergeWhile_cross R H xs hX N p (powerloop top.base top.len n2 N) _ (top :: rest) s
      (Nat.le_refl _) hr hN hp
    dsimp only
    generalize mergeWhile (mergeAtArrF lt) (powerloop top.base top.len n2 N) (top :: rest) s = M at this ⊢
    obtain ⟨stk', s'⟩ := M
    match stk', this with
    | [], this => exact this
    | t :: rest', ⟨h1, h2, h3⟩ =>
      refine ⟨?_, h2, h3⟩
      rcases h1 with ⟨a, ⟨b1, b2, b3, b4⟩, c, d⟩ | h
      · exact Or.inl ⟨a, ⟨b1, b2, b3, b4⟩, c, d⟩
      · exact Or.inr h

theorem forceCollapse_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (N p : Nat) :
    ∀ (n : Nat) (stk : List Slice) (s : FRes α), stk.length ≤ n →
      Inv R v lt xs stk p s → s.1.length = N → p ≤ N →
      Inv R v lt xs (forceCollapse (mergeAtArrF lt) stk s).1 p (forceCollapse (mergeAtArrF lt) stk s).2 := by
  intro n
  induction n with
  | zero =>
    intro stk s h hr hN hp
    match stk with
    | [] => simp only [forceCollapse]; exact hr
  | succ n ih =>
    intro stk s h hr hN hp
    match stk with
    | t :: u :: w :: rest =>
      rw [forceCollapse]
      split
      · have hm := inv_merge_second R H xs hX N p t u w rest s hr hN hp
        exact ih _ _ (by simp at h ⊢; omega) hm.1 hm.2 hp
      · have hm := inv_merge_top R H xs hX N p t u (w :: rest) s u.power hr hN hp
        exact ih _ _ (by simp at h ⊢; omega) hm.1 hm.2.1 hp
    | [t, u] =>
      rw [forceCollapse]
      have hm := inv_merge_top R H xs hX N p t u [] s u.power hr hN hp
      exact ih _ _ (by simp at h ⊢; omega) hm.1 hm.2.1 hp
    | [t] => simp only [forceCollapse]; exact hr
    | [] => simp only [forceCollapse]; exact hr

/-! ## The main loop -/

theorem pw_drop {L : List α} (h : PW R v L) (k : Nat) : PW R v (L.drop k) :=
  List.Pairwise.sublist (List.drop_sublist k L) h

theorem sortStepF_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (pos : Nat) (st : Sorter α)
    (hr : MRuns v st.arr st.stk pos) (hperm : st.arr.Perm xs) (hmap : st.arr.map v = xs.map v)
    (hpos : pos < xs.length) :
    ((sortStepF lt xs.length pos st).2.2 = none →
      MRuns v (sortStepF lt xs.length pos st).1.arr (sortStepF lt xs.length pos st).1.stk
          (pos + (sortStepF lt xs.length pos st).2.1) ∧
        (sortStepF lt xs.length pos st).1.arr.Perm xs ∧
        (sortStepF lt xs.length pos st).1.arr.map v = xs.map v ∧
        1 ≤ (sortStepF lt xs.length pos st).2.1 ∧ pos + (sortStepF lt xs.length pos st).2.1 ≤ xs.length) ∧
    (∀ e, (sortStepF lt xs.length pos st).2.2 = some e → Bad R v lt xs e) := by
  have hlen : st.arr.length = xs.length := by rw [hperm.length_eq]
  have hpw : PW R v st.arr := pw_of_map R hmap hX
  have hsub : ∀ x ∈ st.arr.drop pos, x ∈ xs := fun x hx => hperm.mem_iff.mp (List.mem_of_mem_drop hx)
  have hdl : (st.arr.drop pos).length = xs.length - pos := by simp [hlen]
  have hpwS : PW R v (st.arr.drop pos) := pw_drop R hpw pos
  have harr : st.arr = st.arr.take pos ++ st.arr.drop pos := (List.take_append_drop pos st.arr).symm
  have C := countRunF_cross R H (st.arr.drop pos) st.ms hpwS
  have CP := countRunF_perm lt (st.arr.drop pos) st.ms
  simp only [sortStepF]
  generalize st.arr.drop pos = S at C CP hsub hdl hpwS harr
  generalize countRunF lt S st.ms = CR at C CP
  obtain ⟨n0, rest0, ms0, e0⟩ := CR
  simp only at C CP
  cases e0 with
  | some e =>
    simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    exact (C.2 e rfl).mono R hsub
  | none =>
    obtain ⟨run, hrest, hrunp, c, hmono⟩ := C.1 rfl
    have hne : S ≠ [] := by intro h; rw [h] at hdl; simp at hdl; omega
    obtain ⟨hn0, hn0'⟩ := CP.2 rfl hne
    rw [hdl] at hn0'
    have hrl : run.length = n0 := by rw [hrunp.length_eq]; simp; omega
    have hmapS : rest0.map v = S.map v := by
      rw [hrest, List.map_append, mono_map hrunp hmono, ← List.map_append, List.take_append_drop]
    have hpwR : PW R v rest0 := pw_of_map R hmapS hpwS
    simp only
    generalize minrunNext st.mr = MR
    obtain ⟨minrun, mr⟩ := MR
    simp only
    have hrun : ∃ n rest ms e, (if n0 < minrun then
        ((if xs.length - pos ≤ minrun then xs.length - pos else minrun),
          (binarysortF lt rest0 (if xs.length - pos ≤ minrun then xs.length - pos else minrun) n0 ms0).1,
          (binarysortF lt rest0 (if xs.length - pos ≤ minrun then xs.length - pos else minrun) n0 ms0).2.1,
          (binarysortF lt rest0 (if xs.length - pos ≤ minrun then xs.length - pos else minrun) n0 ms0).2.2)
        else (n0, rest0, ms0, none)) = (n, rest, ms, e) ∧ 1 ≤ n ∧ n ≤ xs.length - pos ∧
        (e = none → ∃ R', rest = R' ++ S.drop n ∧ R'.Perm (S.take n) ∧ ∃ c, Mono v c R') ∧
        (∀ er, e = some er → Bad R v lt S er) := by
      split
      · rename_i hlt
        have hf1 : n0 ≤ (if xs.length - pos ≤ minrun then xs.length - pos else minrun) := by split <;> omega
        have hf2 : (if xs.length - pos ≤ minrun then xs.length - pos else minrun) ≤ xs.length - pos := by
          split <;> omega
        refine ⟨_, _, _, _, rfl, by omega, hf2, ?_⟩
        generalize (if xs.length - pos ≤ minrun then xs.length - pos else minrun) = force at hf1 hf2
        have hok : (if n0 = 0 then 1 else n0) = n0 := by simp only [show n0 ≠ 0 by omega, ↓reduceIte]
        have hrl0 : rest0.length = xs.length - pos := by rw [hrest]; simp; omega
        have htk : rest0.take n0 = run := by rw [hrest, List.take_left' hrl]
        have B := binarysortF_cross R H rest0 force n0 ms0 hpwR (by rw [hok]; exact hf1) (by omega)
          (by rw [hok, htk]; intro x hx y hy; rw [hmono x hx, hmono y hy])
        generalize binarysortF lt rest0 force n0 ms0 = BR at B
        obtain ⟨bo, bms, be⟩ := BR
        simp only at B ⊢
        refine ⟨fun hbe => ?_, fun er her => (B.2 er her).mono R (fun x hx => ?_)⟩
        · obtain ⟨s, hs1, hs2, c', hs3⟩ := B.1 hbe
          refine ⟨s, ?_, ?_, c', hs3⟩
          · rw [hs1, hrest, List.drop_append, List.drop_eq_nil_of_le (by rw [hrl]; omega), List.nil_append,
              hrl, List.drop_drop, show n0 + (force - n0) = force by omega]
          · refine hs2.trans ?_
            have e1 : rest0.take force = run ++ (S.drop n0).take (force - n0) := by
              rw [hrest, List.take_append, hrl, List.take_of_length_le (by omega)]
            have e2 : S.take force = S.take n0 ++ (S.drop n0).take (force - n0) := by
              conv => lhs; rw [show force = n0 + (force - n0) by omega]
              rw [List.take_add]
            rw [e1, e2]
            exact hrunp.append_right _
        · rw [hrest] at hx
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_of_mem_take (hrunp.mem_iff.mp h)
          · exact List.mem_of_mem_drop h
      · exact ⟨_, _, _, _, rfl, hn0, hn0', fun _ => ⟨run, hrest, hrunp, c, hmono⟩, fun er h => by cases h⟩
    obtain ⟨n, rest, ms, e, hEq2, hn1, hn2, hR1, hR2⟩ := hrun
    have hlet : (if n0 < minrun then
        (let force := if xs.length - pos ≤ minrun then xs.length - pos else minrun
         let (rest, ms, e) := binarysortF lt rest0 force n0 ms0
         (force, rest, ms, e))
        else (n0, rest0, ms0, none)) = (n, rest, ms, e) := by
      rw [← hEq2]
    rw [hlet]
    cases e with
    | some e =>
      simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
      exact (hR2 e rfl).mono R hsub
    | none =>
      obtain ⟨R', hrest', hR'p, c', hR'm⟩ := hR1 rfl
      simp only
      have hR'l : R'.length = n := by rw [hR'p.length_eq]; simp; omega
      have htp : (st.arr.take pos).length = pos := by simp; omega
      have hmap1 : (st.arr.take pos ++ rest).map v = xs.map v := by
        have : (st.arr.take pos ++ rest).map v = (st.arr.take pos ++ S).map v := by
          rw [List.map_append, List.map_append, hrest', List.map_append, mono_map hR'p hR'm,
            ← List.map_append, List.take_append_drop]
        rw [this, ← harr, hmap]
      have hperm1 : (st.arr.take pos ++ rest).Perm xs := by
        refine List.Perm.trans ?_ hperm
        have : (st.arr.take pos ++ rest).Perm (st.arr.take pos ++ S) := by
          refine List.Perm.append_left _ ?_
          rw [hrest']
          conv => rhs; rw [← List.take_append_drop n S]
          exact hR'p.append_right _
        rw [← harr] at this
        exact this
      have hruns1 : MRuns v (st.arr.take pos ++ rest) st.stk pos :=
        mruns_congr st.stk pos st.arr _ (List.take_left' htp) hr
      have hlen1 : (st.arr.take pos ++ rest).length = xs.length := by
        rw [hperm1.length_eq]
      have F := foundNewRun_cross R H xs hX xs.length pos n st.stk (st.arr.take pos ++ rest, ms, none)
        (Or.inl ⟨rfl, hruns1, hperm1, hmap1⟩) hlen1 (by omega)
      generalize foundNewRun (mergeAtArrF lt) xs.length n st.stk (st.arr.take pos ++ rest, ms, none) = FR at F
      obtain ⟨stk', arr', ms', e'⟩ := FR
      simp only at F ⊢
      obtain ⟨F1, F2, F3⟩ := F
      cases e' with
      | some e' =>
        simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
        rcases F1 with ⟨h, _⟩ | ⟨e'', he, hb⟩
        · cases h
        · simp only [Option.some.injEq] at he; subst he; exact hb
      | none =>
        simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
        rcases F1 with ⟨-, hr', hp', hm'⟩ | ⟨e'', he, _⟩
        · have hd := (F3 rfl).2
          rw [List.drop_left' htp] at hd
          refine ⟨⟨rfl, (show 0 < n by omega), ⟨c', ?_⟩, hr'⟩, hp', hm', hn1, by omega⟩
          unfold seg
          rw [hd, hrest', List.take_left' hR'l]
          exact hR'm
        · cases he

theorem sortLoopF_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) :
    ∀ (fuel pos : Nat) (st : Sorter α), MRuns v st.arr st.stk pos → st.arr.Perm xs →
      st.arr.map v = xs.map v → pos < xs.length → xs.length ≤ pos + fuel →
      ((sortLoopF lt xs.length fuel pos st).2 = none →
        MRuns v (sortLoopF lt xs.length fuel pos st).1.arr (sortLoopF lt xs.length fuel pos st).1.stk xs.length ∧
          (sortLoopF lt xs.length fuel pos st).1.arr.Perm xs ∧
          (sortLoopF lt xs.length fuel pos st).1.arr.map v = xs.map v) ∧
      (∀ e, (sortLoopF lt xs.length fuel pos st).2 = some e → Bad R v lt xs e)
  | 0, pos, st, _, _, _, hpos, hf => by omega
  | fuel + 1, pos, st, hr, hp, hm, hpos, hf => by
    have hs := sortStepF_cross R H xs hX pos st hr hp hm hpos
    simp only [sortLoopF]
    generalize sortStepF lt xs.length pos st = S at hs
    obtain ⟨st', n, e⟩ := S
    simp only at hs ⊢
    cases e with
    | some e =>
      simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
      exact hs.2 e rfl
    | none =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs.1 rfl
      simp only
      split
      · exact sortLoopF_cross H xs hX fuel (pos + n) st' h1 h2 h3 (by omega) (by omega)
      · have : pos + n = xs.length := by omega
        rw [this] at h1
        simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
        exact ⟨h1, h2, h3⟩

/-- `list.sort` on a list holding two classes raises, with the exception of a comparison of an item
with one whose class may stand before it (`R` of their classes). -/
theorem sortF_cross (H : Cmp v lt) (xs : List α) (hX : PW R v xs) (a b : α) (ha : a ∈ xs) (hb : b ∈ xs)
    (hab : v a ≠ v b) : ∃ e, (listSortImplF lt xs false).2 = some e ∧ Bad R v lt xs e := by
  have h2 : ¬ xs.length < 2 := by
    intro h
    match xs, h with
    | [], _ => cases ha
    | [x], _ => simp at ha hb; subst ha; subst hb; exact hab rfl
  simp only [listSortImplF, listSortCntF, h2, ↓reduceIte, Bool.false_eq_true]
  simp only [sortCoreF, h2, ↓reduceIte]
  have L := sortLoopF_cross R H xs hX xs.length 0
    { arr := xs, ms := {}, stk := [], pushOk := true, mr := mergeInitMr xs.length }
    (show (0 : Nat) = 0 from rfl) (List.Perm.refl _) rfl (by omega) (by omega)
  generalize sortLoopF lt xs.length xs.length 0 _ = LS at L
  obtain ⟨st, e⟩ := LS
  simp only at L ⊢
  cases e with
  | some e => exact ⟨e, rfl, L.2 e rfl⟩
  | none =>
    obtain ⟨hr, hp, hm⟩ := L.1 rfl
    have F := forceCollapse_cross R H xs hX xs.length xs.length _ st.stk (st.arr, st.ms, none)
      (Nat.le_refl _) (Or.inl ⟨rfl, hr, hp, hm⟩) (by rw [hp.length_eq]) (Nat.le_refl _)
    have hfl := forceCollapse_len (mergeAtArrF lt) _ st.stk (st.arr, st.ms, none) (Nat.le_refl _)
    have hne : 1 ≤ st.stk.length := by
      cases hs : st.stk with
      | nil => rw [hs] at hr; simp only [MRuns] at hr; omega
      | cons _ _ => simp
    rw [Nat.min_eq_right hne] at hfl
    rcases hFC : forceCollapse (mergeAtArrF lt) st.stk (st.arr, st.ms, none) with ⟨stk', arr', ms', e'⟩
    rw [hFC] at F hfl
    simp only at F hfl
    rcases F with ⟨he, hr', hp', hm'⟩ | ⟨e, he, hb'⟩
    · exfalso
      simp only at he hr' hp' hm'
      match stk', hr', hfl with
      | [s0], ⟨h1, h2, ⟨c, h3⟩, h4⟩, _ =>
        simp only [MRuns] at h4
        have hl' : arr'.length = xs.length := hp'.length_eq
        have hseg : seg arr' s0.base s0.len = arr' := by
          unfold seg; rw [h4]; simp; rw [List.take_of_length_le (by omega)]
        rw [hseg] at h3
        have hma : v a ∈ arr'.map v := by rw [hm']; exact List.mem_map_of_mem ha
        have hmb : v b ∈ arr'.map v := by rw [hm']; exact List.mem_map_of_mem hb
        obtain ⟨x, hx, ex⟩ := List.mem_map.mp hma
        obtain ⟨y, hy, ey⟩ := List.mem_map.mp hmb
        exact hab (by rw [← ex, ← ey, h3 x hx, h3 y hy])
    · simp only at he
      subst he
      exact ⟨e, by simp only [hFC], hb'⟩

end PyLean.Ipaddress.SortCross
