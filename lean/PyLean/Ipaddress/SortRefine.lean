import PyLean.ListSort.FallibleSort
import PyLean.ListSort.Props

/-!
# The fallible `list.sort` against the model's, through a map of the items

`sorted(subnets.values())` (Lib/ipaddress.py:291) is CPython's `list.sort` (Objects/listobject.c),
modelled for a comparison that can raise by `ListSort.sortCoreF` (`ListSort/Fallible.lean`). This
file relates that sort, run on `l.map g` with a comparison `lt`, to the model's sort
(`ListSort.sortCore`, which cannot raise) run on `l` with a comparison `f`, when `lt` on mapped items
either answers what `f` answers or raises an exception satisfying `Q` (`Refines`):

* when the fallible sort raises `e`, `Q e` holds: every exception comes from a comparison of two
  items (`sortCoreF_ref`);
* when it does not raise, its array is the model's, mapped.

Taking `l` the list of the items with their membership proofs (`List.attach`) lets the hypotheses
speak only of the items actually sorted. Nothing here is specific to ipaddress.
-/

namespace PyLean.Ipaddress.SortRefine

open PyLean PyLean.ListSort

variable {α β : Type}

/-- `lt` on mapped items answers what `f` answers or raises an exception satisfying `Q`. -/
structure Refines (lt : PLt α) (g : β → α) (f : β → β → Bool) (Q : PyExc → Prop) : Prop where
  ok : ∀ a b v, lt (g a) (g b) = .ok v → f a b = v
  err : ∀ a b e, lt (g a) (g b) = .error e → Q e

/-- A fallible step's result is the pure one, or an exception satisfying `Q`. -/
def RP {γ : Type} (Q : PyExc → Prop) (r : Py γ × MS) (p : γ × MS) : Prop :=
  r = (.ok p.1, p.2) ∨ ∃ e ms, r = (.error e, ms) ∧ Q e

/-- A fallible array result is the pure one mapped, or carries an exception satisfying `Q`. -/
def RF (Q : PyExc → Prop) (g : β → α) (r : FRes α) (p : List β × MS) : Prop :=
  r = (p.1.map g, p.2, none) ∨ ∃ arr ms e, r = (arr, ms, some e) ∧ Q e

/-- `ascTake`/`descLoop` results. -/
def RA (Q : PyExc → Prop) (g : β → α) (r : List α × List α × MS × Option PyExc)
    (p : List β × List β × MS) : Prop :=
  r = (p.1.map g, p.2.1.map g, p.2.2, none) ∨ ∃ e, r.2.2.2 = some e ∧ Q e

/-- `count_run` results. -/
def RC (Q : PyExc → Prop) (g : β → α) (r : Nat × List α × MS × Option PyExc)
    (p : Nat × List β × MS) : Prop :=
  r = (p.1, p.2.1.map g, p.2.2, none) ∨ ∃ e, r.2.2.2 = some e ∧ Q e

theorem getD_map' (g : β → α) : ∀ (l : List β) (i : Nat) (d : β), (l.map g).getD i (g d) = g (l.getD i d)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, d => getD_map' g l i d

theorem getLast_map' (g : β → α) (l : List β) (h1 : l.map g ≠ []) (h2 : l ≠ []) :
    (l.map g).getLast h1 = g (l.getLast h2) := List.getLast_map h1

section
variable {lt : PLt α} {g : β → α} {f : β → β → Bool} {Q : PyExc → Prop}

theorem isltF_ref (H : Refines lt g f Q) (ms : MS) (a b : β) :
    RP Q (isltF lt ms (g a) (g b)) (islt f ms a b) := by
  unfold isltF islt
  cases h : lt (g a) (g b) with
  | error e => exact Or.inr ⟨e, _, rfl, H.err a b e h⟩
  | ok v => exact Or.inl (by rw [H.ok a b v h])

theorem notF_ref {r : Py Bool × MS} {p : Bool × MS} (h : RP Q r p) : RP Q (notF r) (!p.1, p.2) := by
  rcases h with h | ⟨e, ms, h, hq⟩
  · left; rw [h]; rfl
  · right; exact ⟨e, ms, by rw [h]; rfl, hq⟩

/-! ## The binary searches -/

theorem binLoopF_ref (testF : Nat → MS → Py Bool × MS) (test : Nat → MS → Bool × MS)
    (h : ∀ m ms, RP Q (testF m ms) (test m ms)) :
    ∀ (fuel lo hi : Nat) (ms : MS), RP Q (binLoopF testF fuel lo hi ms) (binLoop test fuel lo hi ms) := by
  intro fuel
  induction fuel with
  | zero => intro lo hi ms; exact Or.inl (by trivial)
  | succ fuel ih =>
    intro lo hi ms
    simp only [binLoopF, binLoop]
    by_cases hc : lo < hi
    · simp only [hc, ↓reduceIte]
      rcases h (lo + (hi - lo) / 2) ms with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize test (lo + (hi - lo) / 2) ms = T
        obtain ⟨c, ms'⟩ := T
        cases c
        · exact ih _ _ _
        · exact ih _ _ _
      · rw [h1]; exact Or.inr ⟨e, ms1, rfl, hq⟩
    · simp only [hc, ↓reduceIte]; exact Or.inl (by trivial)

theorem gallopUpF_ref (testF : Nat → MS → Py Bool × MS) (test : Nat → MS → Bool × MS)
    (h : ∀ m ms, RP Q (testF m ms) (test m ms)) (hint maxofs : Nat) :
    ∀ (fuel lastofs ofs : Nat) (ms : MS),
      RP Q (gallopUpF testF hint maxofs fuel lastofs ofs ms)
        (((gallopUp test hint maxofs fuel lastofs ofs ms).1, (gallopUp test hint maxofs fuel lastofs ofs ms).2.1),
          (gallopUp test hint maxofs fuel lastofs ofs ms).2.2) := by
  intro fuel
  induction fuel with
  | zero => intro lastofs ofs ms; exact Or.inl (by trivial)
  | succ fuel ih =>
    intro lastofs ofs ms
    simp only [gallopUpF, gallopUp]
    by_cases hc : ofs < maxofs
    · simp only [hc, ↓reduceIte]
      rcases h (hint + ofs) ms with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize test (hint + ofs) ms = T
        obtain ⟨c, ms'⟩ := T
        cases c
        · exact Or.inl (by trivial)
        · exact ih _ _ _
      · rw [h1]; exact Or.inr ⟨e, ms1, rfl, hq⟩
    · simp only [hc, ↓reduceIte]; exact Or.inl (by trivial)

theorem gallopDownF_ref (testF : Nat → MS → Py Bool × MS) (test : Nat → MS → Bool × MS)
    (h : ∀ m ms, RP Q (testF m ms) (test m ms)) (hint maxofs : Nat) :
    ∀ (fuel lastofs ofs : Nat) (ms : MS),
      RP Q (gallopDownF testF hint maxofs fuel lastofs ofs ms)
        (((gallopDown test hint maxofs fuel lastofs ofs ms).1, (gallopDown test hint maxofs fuel lastofs ofs ms).2.1),
          (gallopDown test hint maxofs fuel lastofs ofs ms).2.2) := by
  intro fuel
  induction fuel with
  | zero => intro lastofs ofs ms; exact Or.inl (by trivial)
  | succ fuel ih =>
    intro lastofs ofs ms
    simp only [gallopDownF, gallopDown]
    by_cases hc : ofs < maxofs
    · simp only [hc, ↓reduceIte]
      rcases h (hint - ofs) ms with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize test (hint - ofs) ms = T
        obtain ⟨c, ms'⟩ := T
        cases c
        · exact ih _ _ _
        · exact Or.inl (by trivial)
      · rw [h1]; exact Or.inr ⟨e, ms1, rfl, hq⟩
    · simp only [hc, ↓reduceIte]; exact Or.inl (by trivial)

theorem gallopCoreF_ref (testF : Nat → MS → Py Bool × MS) (test : Nat → MS → Bool × MS)
    (h : ∀ m ms, RP Q (testF m ms) (test m ms)) (n hint : Nat) (ms : MS) :
    RP Q (gallopCoreF testF n hint ms) (gallopCore test n hint ms) := by
  simp only [gallopCoreF, gallopCore]
  rcases h hint ms with h1 | ⟨e, ms1, h1, hq⟩
  · rw [h1]
    generalize test hint ms = T
    obtain ⟨c, ms'⟩ := T
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases gallopDownF_ref testF test h hint (hint + 1) (n + 1) 0 1 ms' with h2 | ⟨e, ms2, h2, hq⟩
      · rw [h2]
        generalize gallopDown test hint (hint + 1) (n + 1) 0 1 ms' = G
        obtain ⟨lastofs, ofs, ms2⟩ := G
        exact binLoopF_ref testF test h _ _ _ _
      · rw [h2]; exact Or.inr ⟨e, ms2, rfl, hq⟩
    · simp only [↓reduceIte]
      rcases gallopUpF_ref testF test h hint (n - hint) (n + 1) 0 1 ms' with h2 | ⟨e, ms2, h2, hq⟩
      · rw [h2]
        generalize gallopUp test hint (n - hint) (n + 1) 0 1 ms' = G
        obtain ⟨lastofs, ofs, ms2⟩ := G
        exact binLoopF_ref testF test h _ _ _ _
      · rw [h2]; exact Or.inr ⟨e, ms2, rfl, hq⟩
  · rw [h1]; exact Or.inr ⟨e, ms1, rfl, hq⟩

theorem gallopLeftF_ref (H : Refines lt g f Q) (key : β) (get : Nat → β) (n hint : Nat) (ms : MS) :
    RP Q (gallopLeftF lt (g key) (fun i => g (get i)) n hint ms) (gallopLeft f key get n hint ms) :=
  gallopCoreF_ref _ _ (fun i ms => isltF_ref H ms (get i) key) n hint ms

theorem gallopRightF_ref (H : Refines lt g f Q) (key : β) (get : Nat → β) (n hint : Nat) (ms : MS) :
    RP Q (gallopRightF lt (g key) (fun i => g (get i)) n hint ms) (gallopRight f key get n hint ms) :=
  gallopCoreF_ref _ _ (fun i ms => notF_ref (isltF_ref H ms key (get i))) n hint ms

/-! ## binarysort and count_run -/

theorem bsInsertF_ref (H : Refines lt g f Q) (sorted : List β) (p : β) (ms : MS) :
    RP Q (bsInsertF lt (sorted.map g) (g p) ms)
      ((bsInsert f sorted p ms).1.map g, (bsInsert f sorted p ms).2) := by
  have ht : (fun (m : Nat) (ms : MS) => notF (isltF lt ms (g p) ((sorted.map g).getD m (g p)))) =
      fun m ms => notF (isltF lt ms (g p) (g (sorted.getD m p))) := by
    funext m ms; rw [getD_map']
  simp only [bsInsertF, bsInsert, List.length_map, ht]
  rcases binLoopF_ref (fun m ms => notF (isltF lt ms (g p) (g (sorted.getD m p))))
      (fun m ms => let (c, ms) := islt f ms p (sorted.getD m p); (!c, ms))
      (fun m ms => notF_ref (isltF_ref H ms p (sorted.getD m p))) (sorted.length + 1) 0 sorted.length ms
    with h1 | ⟨e, ms1, h1, hq⟩
  · rw [h1]
    generalize binLoop _ (sorted.length + 1) 0 sorted.length ms = B
    obtain ⟨l, ms'⟩ := B
    left
    simp only [List.map_append, List.map_take, List.map_cons, List.map_drop]
  · rw [h1]; exact Or.inr ⟨e, ms1, rfl, hq⟩

theorem bsLoopF_ref (H : Refines lt g f Q) :
    ∀ (sorted ps : List β) (ms : MS),
      RF Q g (bsLoopF lt (sorted.map g) (ps.map g) ms) (bsLoop f sorted ps ms)
  | sorted, [], ms => Or.inl rfl
  | sorted, p :: ps, ms => by
    simp only [List.map_cons, bsLoopF, bsLoop]
    rcases bsInsertF_ref H sorted p ms with h1 | ⟨e, ms1, h1, hq⟩
    · rw [h1]
      generalize bsInsert f sorted p ms = B
      obtain ⟨s, ms'⟩ := B
      exact bsLoopF_ref H s ps ms'
    · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩

theorem binarysortF_ref (H : Refines lt g f Q) (a : List β) (n ok : Nat) (ms : MS) :
    RF Q g (binarysortF lt (a.map g) n ok ms) (binarysort f a n ok ms) := by
  simp only [binarysortF, binarysort]
  generalize (if ok = 0 then 1 else ok) = ok'
  have h := bsLoopF_ref H (a.take ok') ((a.take n).drop ok') ms
  simp only [List.map_take, List.map_drop] at h
  rcases h with h1 | ⟨arr, ms1, e, h1, hq⟩
  · rw [h1]
    generalize bsLoop f (a.take ok') ((a.take n).drop ok') ms = B
    obtain ⟨s, ms'⟩ := B
    left
    simp only [List.map_append, List.map_drop]
  · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩

theorem ascTakeF_ref (H : Refines lt g f Q) :
    ∀ (prev : β) (rest : List β) (ms : MS),
      RA Q g (ascTakeF lt (g prev) (rest.map g) ms) (ascTake f prev rest ms)
  | _, [], _ => Or.inl rfl
  | prev, z :: rest, ms => by
    simp only [List.map_cons, ascTakeF, ascTake]
    rcases isltF_ref H ms z prev with h1 | ⟨e, ms1, h1, hq⟩
    · rw [h1]
      generalize islt f ms z prev = T
      obtain ⟨c, ms'⟩ := T
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases ascTakeF_ref H z rest ms' with h2 | ⟨e, h2, hq⟩
        · rw [h2]; exact Or.inl (by trivial)
        · right
          refine ⟨e, ?_, hq⟩
          generalize ascTakeF lt (g z) (rest.map g) ms' = R at h2
          obtain ⟨t, r, ms2, er⟩ := R
          exact h2
      · exact Or.inl (by trivial)
    · rw [h1]; exact Or.inr ⟨e, rfl, hq⟩

theorem descLoopF_ref (H : Refines lt g f Q) :
    ∀ (done grp : List β) (prev : β) (rest : List β) (ms : MS),
      RA Q g (descLoopF lt (done.map g) (grp.map g) (g prev) (rest.map g) ms) (descLoop f done grp prev rest ms)
  | done, grp, _, [], ms => by
    left; simp only [List.map_nil, descLoopF, descLoop, List.map_append, List.map_reverse]
  | done, grp, prev, z :: rest, ms => by
    simp only [List.map_cons, descLoopF, descLoop]
    rcases isltF_ref H ms z prev with h1 | ⟨e, ms1, h1, hq⟩
    · rw [h1]
      generalize islt f ms z prev = T
      obtain ⟨c, ms'⟩ := T
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases isltF_ref H ms' prev z with h2 | ⟨e, ms2, h2, hq⟩
        · rw [h2]
          generalize islt f ms' prev z = T
          obtain ⟨d, ms''⟩ := T
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have := descLoopF_ref H done (grp ++ [z]) z rest ms''
            simp only [List.map_append, List.map_cons, List.map_nil] at this
            exact this
          · left; simp only [↓reduceIte, List.map_append, List.map_reverse, List.map_cons]
        · rw [h2]; exact Or.inr ⟨e, rfl, hq⟩
      · simp only [↓reduceIte]
        have := descLoopF_ref H (done ++ grp.reverse) [z] z rest ms'
        simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil] at this
        exact this
    · rw [h1]; exact Or.inr ⟨e, rfl, hq⟩

theorem countRunF_ref (H : Refines lt g f Q) (xs : List β) (ms : MS) :
    RC Q g (countRunF lt (xs.map g) ms) (countRun f xs ms) := by
  match xs with
  | [] => exact Or.inl (by trivial)
  | x0 :: rest =>
    simp only [List.map_cons, countRunF, countRun]
    rcases ascTakeF_ref H x0 rest ms with h1 | ⟨e, h1, hq⟩
    · rw [h1]
      generalize ascTake f x0 rest ms = A
      obtain ⟨t, r, ms1⟩ := A
      simp only
      match r with
      | [] => left; simp
      | y :: r' =>
        simp only [List.map_cons]
        have hlen : (g x0 :: t.map g).length = (x0 :: t).length := by simp
        have hearly : RP Q
            (if (g x0 :: t.map g).length > 1 then
              isltF lt ms1 (g x0) ((g x0 :: t.map g).getLast (by simp)) else (.ok false, ms1))
            (if (x0 :: t).length > 1 then islt f ms1 x0 ((x0 :: t).getLast (by simp)) else (false, ms1)) := by
          rw [hlen]
          split
          · have hl : (g x0 :: t.map g).getLast (by simp) = g ((x0 :: t).getLast (by simp)) :=
              getLast_map' g (x0 :: t) (by simp) (by simp)
            rw [hl]; exact isltF_ref H ms1 _ _
          · exact Or.inl (by trivial)
        rcases hearly with h2 | ⟨e, ms2, h2, hq⟩
        · rw [h2]
          generalize (if (x0 :: t).length > 1 then islt f ms1 x0 ((x0 :: t).getLast (by simp)) else (false, ms1)) = E
          obtain ⟨c, ms2⟩ := E
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h3 := descLoopF_ref H (x0 :: t).reverse [y] y r' ms2
            simp only [List.map_reverse, List.map_cons, List.map_nil] at h3
            rcases h3 with h3 | ⟨e, h3, hq⟩
            · rw [h3]
              generalize descLoop f (x0 :: t).reverse [y] y r' ms2 = D
              obtain ⟨pre, r2, ms3⟩ := D
              simp only [← List.map_reverse]
              match hrun : pre.reverse with
              | [] => left; simp
              | w :: ws =>
                simp only [List.map_cons]
                have hl : (g w :: ws.map g).getLast (by simp) = g ((w :: ws).getLast (by simp)) :=
                  getLast_map' g (w :: ws) (by simp) (by simp)
                rw [hl]
                rcases ascTakeF_ref H ((w :: ws).getLast (by simp)) r2 ms3 with h4 | ⟨e, h4, hq⟩
                · rw [h4]
                  left
                  simp
                · right
                  refine ⟨e, ?_, hq⟩
                  generalize ascTakeF lt _ (r2.map g) ms3 = R at h4
                  obtain ⟨a1, a2, a3, a4⟩ := R
                  simp only at h4
                  subst h4
                  rfl
            · right
              refine ⟨e, ?_, hq⟩
              generalize descLoopF lt _ [g y] (g y) (r'.map g) ms2 = R at h3
              obtain ⟨a1, a2, a3, a4⟩ := R
              simp only at h3
              subst h3
              rfl
          · exact Or.inl (by simp)
        · rw [h2]; exact Or.inr ⟨e, rfl, hq⟩
    · right
      refine ⟨e, ?_, hq⟩
      generalize ascTakeF lt (g x0) (rest.map g) ms = R at h1
      obtain ⟨a1, a2, a3, a4⟩ := R
      simp only at h1
      subst h1
      rfl

/-! ## merge_lo, merge_hi, merge_at -/

theorem loLoopF_ref (H : Refines lt g f Q) :
    ∀ (fuel : Nat) (gal : Bool) (mg ac bc : Nat) (out A B : List β) (ms : MS),
      RF Q g (loLoopF lt fuel gal mg ac bc (out.map g) (A.map g) (B.map g) ms)
        (loLoop f fuel gal mg ac bc out A B ms) := by
  intro fuel
  induction fuel with
  | zero => intro gal mg ac bc out A B ms; left; simp [loLoopF, loLoop]
  | succ fuel ih =>
    intro gal mg ac bc out A B ms
    cases gal with
    | false =>
      rcases A with _ | ⟨a, A'⟩
      · left; rcases B with _ | ⟨b, B'⟩ <;> simp [loLoopF, loLoop]
      rcases B with _ | ⟨b, B'⟩
      · left; simp [loLoopF, loLoop]
      simp only [List.map_cons, loLoopF, loLoop]
      rcases isltF_ref H ms b a with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize islt f ms b a = T
        obtain ⟨c, ms'⟩ := T
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
          by_cases h3 : A'.length = 1
          · simp only [h3, ↓reduceIte]; left; simp
          simp only [h3, ↓reduceIte]
          by_cases h4 : ac + 1 ≥ mg
          · simp only [h4, ↓reduceIte]
            have := ih true (mg + 1) 0 0 (out ++ [a]) A' (b :: B') ms'
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
          · simp only [h4, ↓reduceIte]
            have := ih false mg (ac + 1) 0 (out ++ [a]) A' (b :: B') ms'
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
        · simp only [↓reduceIte, List.map_eq_nil_iff]
          by_cases h3 : B' = []
          · simp only [h3, ↓reduceIte]; left; simp
          simp only [h3, ↓reduceIte]
          by_cases h4 : bc + 1 ≥ mg
          · simp only [h4, ↓reduceIte]
            have := ih true (mg + 1) 0 0 (out ++ [b]) (a :: A') B' ms'
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
          · simp only [h4, ↓reduceIte]
            have := ih false mg 0 (bc + 1) (out ++ [b]) (a :: A') B' ms'
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
      · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩
    | true =>
      rcases B with _ | ⟨b, B'⟩
      · left; simp [loLoopF, loLoop]
      simp only [List.map_cons, loLoopF, loLoop, getD_map', List.length_map]
      rcases gallopRightF_ref H b (fun i => A.getD i b) A.length 0
          { ms with minGallop := mg - (if mg > 1 then 1 else 0) } with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize gallopRight f b (fun i => A.getD i b) A.length 0 _ = G
        obtain ⟨k, ms1⟩ := G
        try dsimp only
        try simp only [← List.map_take, ← List.map_drop]
        generalize A.take k = A0
        generalize A.drop k = A1
        try simp only [List.length_map, List.map_eq_nil_iff]
        by_cases c1 : k ≠ 0 ∧ A1.length = 1
        · simp only [if_pos c1]; left; simp
        simp only [if_neg c1]
        by_cases c2 : k ≠ 0 ∧ A1.length = 0
        · simp only [if_pos c2]; left; simp
        simp only [if_neg c2]
        by_cases c3 : B' = []
        · simp only [c3, ↓reduceIte]; left; simp
        simp only [c3, ↓reduceIte]
        rcases A1 with _ | ⟨a, A'⟩
        · left; simp
        simp only [List.map_cons, getD_map', List.length_map]
        rcases gallopLeftF_ref H a (fun i => B'.getD i a) B'.length 0 ms1 with h2 | ⟨e, ms2, h2, hq⟩
        · rw [h2]
          generalize gallopLeft f a (fun i => B'.getD i a) B'.length 0 ms1 = G
          obtain ⟨k2, ms2⟩ := G
          try dsimp only
          try simp only [← List.map_take, ← List.map_drop]
          generalize B'.take k2 = B0
          generalize B'.drop k2 = B1
          try simp only [List.map_eq_nil_iff, List.length_map]
          by_cases d1 : k2 ≠ 0 ∧ B1 = []
          · simp only [if_pos d1]; left; simp
          simp only [if_neg d1]
          by_cases d2 : A'.length = 1
          · simp only [if_pos d2]; left; simp
          simp only [if_neg d2]
          by_cases d3 : k ≥ MIN_GALLOP ∨ k2 ≥ MIN_GALLOP
          · simp only [if_pos d3]
            have := ih true (mg - (if mg > 1 then 1 else 0)) 0 0 (out ++ A0 ++ [b] ++ B0 ++ [a]) A' B1 ms2
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
          · simp only [if_neg d3]
            have := ih false (mg - (if mg > 1 then 1 else 0) + 1) 0 0 (out ++ A0 ++ [b] ++ B0 ++ [a]) A' B1
              { ms2 with minGallop := mg - (if mg > 1 then 1 else 0) + 1 }
            simpa only [List.map_append, List.map_cons, List.map_nil] using this
        · rw [h2]; exact Or.inr ⟨_, _, e, rfl, hq⟩
      · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩

theorem mergeLoF_ref (H : Refines lt g f Q) (A B : List β) (ms : MS) :
    RF Q g (mergeLoF lt (A.map g) (B.map g) ms) (mergeLo f A B ms) := by
  rcases B with _ | ⟨b, B'⟩
  · left; simp [mergeLoF, mergeLo]
  simp only [List.map_cons, mergeLoF, mergeLo, List.map_eq_nil_iff, List.length_map]
  by_cases h1 : B' = []
  · simp only [h1, ↓reduceIte]; left; simp
  simp only [h1, ↓reduceIte]
  by_cases h2 : A.length = 1
  · simp only [h2, ↓reduceIte]; left; simp
  simp only [h2, ↓reduceIte]
  have := loLoopF_ref H (A.length + (b :: B').length + 1) false ms.minGallop 0 0 [b] A B' ms
  simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_map] using this

theorem hiLoopF_ref (H : Refines lt g f Q) :
    ∀ (fuel : Nat) (gal : Bool) (mg ac bc : Nat) (out Ar Br : List β) (ms : MS),
      RF Q g (hiLoopF lt fuel gal mg ac bc (out.map g) (Ar.map g) (Br.map g) ms)
        (hiLoop f fuel gal mg ac bc out Ar Br ms) := by
  intro fuel
  induction fuel with
  | zero => intro gal mg ac bc out Ar Br ms; left; simp [hiLoopF, hiLoop]
  | succ fuel ih =>
    intro gal mg ac bc out Ar Br ms
    cases gal with
    | false =>
      rcases Ar with _ | ⟨a, Ar'⟩
      · left; rcases Br with _ | ⟨b, Br'⟩ <;> simp [hiLoopF, hiLoop]
      rcases Br with _ | ⟨b, Br'⟩
      · left; simp [hiLoopF, hiLoop]
      simp only [List.map_cons, hiLoopF, hiLoop]
      rcases isltF_ref H ms b a with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize islt f ms b a = T
        obtain ⟨c, ms'⟩ := T
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
          by_cases h3 : Br'.length = 1
          · simp only [h3, ↓reduceIte]; left; simp
          simp only [h3, ↓reduceIte]
          by_cases h4 : bc + 1 ≥ mg
          · simp only [h4, ↓reduceIte]
            have := ih true (mg + 1) 0 0 (b :: out) (a :: Ar') Br' ms'
            simpa only [List.map_cons] using this
          · simp only [h4, ↓reduceIte]
            have := ih false mg 0 (bc + 1) (b :: out) (a :: Ar') Br' ms'
            simpa only [List.map_cons] using this
        · simp only [↓reduceIte, List.map_eq_nil_iff]
          by_cases h3 : Ar' = []
          · simp only [h3, ↓reduceIte]; left; simp
          simp only [h3, ↓reduceIte]
          by_cases h4 : ac + 1 ≥ mg
          · simp only [h4, ↓reduceIte]
            have := ih true (mg + 1) 0 0 (a :: out) Ar' (b :: Br') ms'
            simpa only [List.map_cons] using this
          · simp only [h4, ↓reduceIte]
            have := ih false mg (ac + 1) 0 (a :: out) Ar' (b :: Br') ms'
            simpa only [List.map_cons] using this
      · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩
    | true =>
      rcases Br with _ | ⟨b, Br'⟩
      · left; simp [hiLoopF, hiLoop]
      simp only [List.map_cons, hiLoopF, hiLoop, List.length_map, getD_map']
      rcases gallopRightF_ref H b (fun i => Ar.getD (Ar.length - 1 - i) b) Ar.length (Ar.length - 1)
          { ms with minGallop := mg - (if mg > 1 then 1 else 0) } with h1 | ⟨e, ms1, h1, hq⟩
      · rw [h1]
        generalize gallopRight f b (fun i => Ar.getD (Ar.length - 1 - i) b) Ar.length (Ar.length - 1) _ = G
        obtain ⟨k0, ms1⟩ := G
        try dsimp only
        try simp only [← List.map_take, ← List.map_drop, ← List.map_reverse]
        generalize Ar.length - k0 = k
        generalize Ar.take k = A0
        generalize Ar.drop k = A1
        try simp only [List.map_eq_nil_iff, List.length_map]
        by_cases c1 : k ≠ 0 ∧ A1 = []
        · simp only [if_pos c1]; left; simp
        simp only [if_neg c1]
        by_cases c2 : Br'.length = 1
        · simp only [if_pos c2]; left; simp
        simp only [if_neg c2]
        rcases A1 with _ | ⟨a, Ar'⟩
        · left; simp
        simp only [List.map_cons, getD_map', List.length_map]
        rcases gallopLeftF_ref H a (fun i => Br'.getD (Br'.length - 1 - i) a) Br'.length (Br'.length - 1) ms1
          with h2 | ⟨e, ms2, h2, hq⟩
        · rw [h2]
          generalize gallopLeft f a (fun i => Br'.getD (Br'.length - 1 - i) a) Br'.length (Br'.length - 1) ms1 = G
          obtain ⟨k2, ms2⟩ := G
          try dsimp only
          try simp only [← List.map_take, ← List.map_drop, ← List.map_reverse]
          generalize Br'.length - k2 = kb
          generalize Br'.take kb = B0
          generalize Br'.drop kb = B1
          try simp only [List.length_map, List.map_eq_nil_iff]
          by_cases d1 : kb ≠ 0 ∧ B1.length = 1
          · simp only [if_pos d1]; left; simp
          simp only [if_neg d1]
          by_cases d2 : kb ≠ 0 ∧ B1 = []
          · simp only [if_pos d2]; left; simp
          simp only [if_neg d2]
          by_cases d3 : Ar' = []
          · simp only [d3, ↓reduceIte]; left; simp
          simp only [d3, ↓reduceIte]
          by_cases d4 : k ≥ MIN_GALLOP ∨ kb ≥ MIN_GALLOP
          · simp only [if_pos d4]
            have := ih true (mg - (if mg > 1 then 1 else 0)) 0 0 (a :: (B0.reverse ++ b :: (A0.reverse ++ out)))
              Ar' B1 ms2
            simpa only [List.map_cons, List.map_append, List.map_reverse] using this
          · simp only [if_neg d4]
            have := ih false (mg - (if mg > 1 then 1 else 0) + 1) 0 0
              (a :: (B0.reverse ++ b :: (A0.reverse ++ out))) Ar' B1
              { ms2 with minGallop := mg - (if mg > 1 then 1 else 0) + 1 }
            simpa only [List.map_cons, List.map_append, List.map_reverse] using this
        · rw [h2]; exact Or.inr ⟨_, _, e, rfl, hq⟩
      · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩

theorem mergeHiF_ref (H : Refines lt g f Q) (A B : List β) (ms : MS) :
    RF Q g (mergeHiF lt (A.map g) (B.map g) ms) (mergeHi f A B ms) := by
  simp only [mergeHiF, mergeHi, ← List.map_reverse, List.length_map]
  generalize A.reverse = Ar
  rcases Ar with _ | ⟨a, Ar'⟩
  · left; simp
  simp only [List.map_cons, List.map_eq_nil_iff]
  by_cases h1 : Ar' = []
  · simp only [h1, ↓reduceIte]; left; simp
  simp only [h1, ↓reduceIte]
  by_cases h2 : B.length = 1
  · simp only [h2, ↓reduceIte]; left; simp
  simp only [h2, ↓reduceIte]
  have := hiLoopF_ref H (A.length + B.length + 1) false ms.minGallop 0 0 [a] Ar' B.reverse ms
  simpa only [List.map_cons, List.map_nil, List.map_reverse] using this

theorem mergeAtF_ref (H : Refines lt g f Q) (A B : List β) (ms : MS) :
    RF Q g (mergeAtF lt (A.map g) (B.map g) ms) (mergeAt f A B ms) := by
  rcases B with _ | ⟨b0, B'⟩
  · left; simp [mergeAtF, mergeAt]
  simp only [List.map_cons, mergeAtF, mergeAt]
  rw [← List.map_cons]
  generalize b0 :: B' = B
  simp only [getD_map', List.length_map]
  rcases gallopRightF_ref H b0 (fun i => A.getD i b0) A.length 0 ms with h1 | ⟨e, ms1, h1, hq⟩
  · rw [h1]
    generalize gallopRight f b0 (fun i => A.getD i b0) A.length 0 ms = G
    obtain ⟨k, ms1⟩ := G
    try dsimp only
    try simp only [← List.map_take, ← List.map_drop, List.getLast?_map]
    generalize A.take k = A0
    generalize A.drop k = A1
    rcases hl : A1.getLast? with _ | alast
    · left; simp
    simp only [Option.map_some, getD_map', List.length_map]
    rcases gallopLeftF_ref H alast (fun i => B.getD i alast) B.length (B.length - 1) ms1 with h2 | ⟨e, ms2, h2, hq⟩
    · rw [h2]
      generalize gallopLeft f alast (fun i => B.getD i alast) B.length (B.length - 1) ms1 = G
      obtain ⟨nb, ms2⟩ := G
      by_cases h0 : nb = 0
      · simp only [h0, ↓reduceIte]; left; simp
      simp only [h0, ↓reduceIte, ← List.map_take, ← List.map_drop, List.length_map]
      by_cases h3 : A1.length ≤ (B.take nb).length
      · simp only [h3, ↓reduceIte]
        rcases mergeLoF_ref H A1 (B.take nb) ms2 with h4 | ⟨arr, ms3, e, h4, hq⟩
        · rw [h4]; left; simp
        · rw [h4]; exact Or.inr ⟨_, _, e, rfl, hq⟩
      · simp only [h3, ↓reduceIte]
        rcases mergeHiF_ref H A1 (B.take nb) ms2 with h4 | ⟨arr, ms3, e, h4, hq⟩
        · rw [h4]; left; simp
        · rw [h4]; exact Or.inr ⟨_, _, e, rfl, hq⟩
    · rw [h2]; exact Or.inr ⟨_, _, e, rfl, hq⟩
  · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩

theorem mergeAtArrF_ref (H : Refines lt g f Q) (base na nb : Nat) (t : FRes α) (s : List β × MS)
    (h : RF Q g t s) : RF Q g (mergeAtArrF lt base na nb t) (mergeAtArr f base na nb s) := by
  rcases h with h | ⟨arr, ms, e, h, hq⟩
  · obtain ⟨arr, ms⟩ := s
    subst h
    simp only [mergeAtArrF, mergeAtArr, ← List.map_drop, ← List.map_take]
    rcases mergeAtF_ref H ((arr.drop base).take na) ((arr.drop (base + na)).take nb) ms
      with h1 | ⟨a, m, e, h1, hq⟩
    · rw [h1]; left; simp
    · rw [h1]; exact Or.inr ⟨_, _, e, rfl, hq⟩
  · subst h; exact Or.inr ⟨arr, ms, e, rfl, hq⟩

/-! ## The merge policy and the main loop -/

theorem mergeWhile_rel {σ τ : Type} (F : Nat → Nat → Nat → σ → σ) (G : Nat → Nat → Nat → τ → τ)
    (R : τ → σ → Prop) (h : ∀ b na nb t s, R t s → R (G b na nb t) (F b na nb s)) (p : Nat) :
    ∀ (n : Nat) (stk : List Slice) (t : τ) (s : σ), stk.length ≤ n → R t s →
      (mergeWhile G p stk t).1 = (mergeWhile F p stk s).1 ∧
        R (mergeWhile G p stk t).2 (mergeWhile F p stk s).2 := by
  intro n
  induction n with
  | zero => intro stk t s hl hr; match stk with | [] => simp [mergeWhile, hr]
  | succ n ih =>
    intro stk t s hl hr
    match stk with
    | x :: u :: rest =>
      rw [mergeWhile, mergeWhile]
      by_cases hp : u.power > p
      · simp only [hp, ↓reduceIte]
        exact ih _ _ _ (by simp at hl ⊢; omega) (h _ _ _ _ _ hr)
      · simp only [hp, ↓reduceIte]; exact ⟨by trivial, hr⟩
    | [x] => simp [mergeWhile, hr]
    | [] => simp [mergeWhile, hr]

theorem foundNewRun_rel {σ τ : Type} (F : Nat → Nat → Nat → σ → σ) (G : Nat → Nat → Nat → τ → τ)
    (R : τ → σ → Prop) (h : ∀ b na nb t s, R t s → R (G b na nb t) (F b na nb s)) (N n2 : Nat)
    (stk : List Slice) (t : τ) (s : σ) (hr : R t s) :
    (foundNewRun G N n2 stk t).1 = (foundNewRun F N n2 stk s).1 ∧
      R (foundNewRun G N n2 stk t).2 (foundNewRun F N n2 stk s).2 := by
  unfold foundNewRun
  match stk with
  | [] => exact ⟨by trivial, hr⟩
  | top :: rest =>
    simp only
    obtain ⟨h1, h2⟩ := mergeWhile_rel F G R h (powerloop top.base top.len n2 N) _ (top :: rest) t s
      (Nat.le_refl _) hr
    generalize mergeWhile G (powerloop top.base top.len n2 N) (top :: rest) t = RG at h1 h2
    generalize mergeWhile F (powerloop top.base top.len n2 N) (top :: rest) s = RS at h1 h2
    obtain ⟨stk1, t1⟩ := RG
    obtain ⟨stk2, s1⟩ := RS
    simp only at h1 h2
    subst h1
    cases stk1 <;> exact ⟨by trivial, h2⟩

theorem forceCollapse_rel {σ τ : Type} (F : Nat → Nat → Nat → σ → σ) (G : Nat → Nat → Nat → τ → τ)
    (R : τ → σ → Prop) (h : ∀ b na nb t s, R t s → R (G b na nb t) (F b na nb s)) :
    ∀ (n : Nat) (stk : List Slice) (t : τ) (s : σ), stk.length ≤ n → R t s →
      (forceCollapse G stk t).1 = (forceCollapse F stk s).1 ∧
        R (forceCollapse G stk t).2 (forceCollapse F stk s).2 := by
  intro n
  induction n with
  | zero => intro stk t s hl hr; match stk with | [] => simp [forceCollapse, hr]
  | succ n ih =>
    intro stk t s hl hr
    match stk with
    | x :: u :: v :: rest =>
      rw [forceCollapse, forceCollapse]
      by_cases hv : v.len < x.len
      · simp only [hv, ↓reduceIte]; exact ih _ _ _ (by simp at hl ⊢; omega) (h _ _ _ _ _ hr)
      · simp only [hv, ↓reduceIte]; exact ih _ _ _ (by simp at hl ⊢; omega) (h _ _ _ _ _ hr)
    | [x, u] => rw [forceCollapse, forceCollapse]; exact ih _ _ _ (by simp at hl ⊢; omega) (h _ _ _ _ _ hr)
    | [x] => simp [forceCollapse, hr]
    | [] => simp [forceCollapse, hr]

/-- The sorter state with its array mapped. -/
def mapS (g : β → α) (st : Sorter β) : Sorter α :=
  { arr := st.arr.map g, ms := st.ms, stk := st.stk, pushOk := st.pushOk, mr := st.mr }

theorem sortStepF_ref (H : Refines lt g f Q) (N pos : Nat) (st : Sorter β) :
    sortStepF lt N pos (mapS g st) = (mapS g (sortStep f N pos st).1, (sortStep f N pos st).2, none) ∨
      ∃ e, (sortStepF lt N pos (mapS g st)).2.2 = some e ∧ Q e := by
  have hm := fun b na nb t s hr => mergeAtArrF_ref (lt := lt) (g := g) (f := f) (Q := Q) H b na nb t s hr
  dsimp only [sortStepF, sortStep, mapS]
  simp only [← List.map_drop]
  rcases countRunF_ref H (st.arr.drop pos) st.ms with h1 | ⟨e, h1, hq⟩
  · rw [h1]
    generalize countRun f (st.arr.drop pos) st.ms = CR
    obtain ⟨n0, rest0, ms0⟩ := CR
    simp only
    generalize minrunNext st.mr = MR
    obtain ⟨minrun, mr⟩ := MR
    simp only
    by_cases hn : n0 < minrun
    · simp only [hn, ↓reduceIte]
      generalize (if N - pos ≤ minrun then N - pos else minrun) = force
      rcases binarysortF_ref H rest0 force n0 ms0 with h2 | ⟨arr, ms2, e, h2, hq⟩
      · rw [h2]
        generalize binarysort f rest0 force n0 ms0 = BS
        obtain ⟨rest1, ms1⟩ := BS
        simp only [← List.map_take, ← List.map_append]
        obtain ⟨hs, hR⟩ := foundNewRun_rel (mergeAtArr f) (mergeAtArrF lt) (RF Q g) hm N force st.stk
          ((st.arr.take pos ++ rest1).map g, ms1, none) (st.arr.take pos ++ rest1, ms1) (Or.inl rfl)
        generalize foundNewRun (mergeAtArrF lt) N force st.stk ((st.arr.take pos ++ rest1).map g, ms1, none)
          = FR at hs hR
        generalize foundNewRun (mergeAtArr f) N force st.stk (st.arr.take pos ++ rest1, ms1) = FP at hs hR
        obtain ⟨stk1, arr1, ms3, e1⟩ := FR
        obtain ⟨stk2, arr2, ms4⟩ := FP
        simp only at hs hR ⊢
        subst hs
        rcases hR with hR | ⟨a, m, e, hR, hq⟩
        · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; left; rfl
        · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; right; exact ⟨e, rfl, hq⟩
      · rw [h2]; right; exact ⟨e, rfl, hq⟩
    · simp only [hn, ↓reduceIte, ← List.map_take, ← List.map_append]
      obtain ⟨hs, hR⟩ := foundNewRun_rel (mergeAtArr f) (mergeAtArrF lt) (RF Q g) hm N n0 st.stk
        ((st.arr.take pos ++ rest0).map g, ms0, none) (st.arr.take pos ++ rest0, ms0) (Or.inl rfl)
      generalize foundNewRun (mergeAtArrF lt) N n0 st.stk ((st.arr.take pos ++ rest0).map g, ms0, none)
        = FR at hs hR
      generalize foundNewRun (mergeAtArr f) N n0 st.stk (st.arr.take pos ++ rest0, ms0) = FP at hs hR
      obtain ⟨stk1, arr1, ms3, e1⟩ := FR
      obtain ⟨stk2, arr2, ms4⟩ := FP
      simp only at hs hR ⊢
      subst hs
      rcases hR with hR | ⟨a, m, e, hR, hq⟩
      · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; left; rfl
      · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; right; exact ⟨e, rfl, hq⟩
  · right
    refine ⟨e, ?_, hq⟩
    generalize countRunF lt ((st.arr.drop pos).map g) st.ms = CR at h1 ⊢
    obtain ⟨a1, a2, a3, a4⟩ := CR
    simp only at h1
    subst h1
    rfl

theorem sortLoopF_ref (H : Refines lt g f Q) (N : Nat) :
    ∀ (fuel pos : Nat) (st : Sorter β),
      sortLoopF lt N fuel pos (mapS g st) = (mapS g (sortLoop f N fuel pos st), none) ∨
        ∃ e, (sortLoopF lt N fuel pos (mapS g st)).2 = some e ∧ Q e
  | 0, _, _ => Or.inl rfl
  | fuel + 1, pos, st => by
    simp only [sortLoopF, sortLoop]
    rcases sortStepF_ref H N pos st with h1 | ⟨e, h1, hq⟩
    · rw [h1]
      generalize sortStep f N pos st = S
      obtain ⟨st', n⟩ := S
      simp only
      by_cases hc : pos + n < N ∧ n ≠ 0
      · simp only [if_pos hc]; exact sortLoopF_ref H N fuel _ _
      · simp only [if_neg hc]; exact Or.inl (by trivial)
    · right
      refine ⟨e, ?_, hq⟩
      generalize sortStepF lt N pos (mapS g st) = S at h1
      obtain ⟨st', n, er⟩ := S
      simp only at h1
      subst h1
      rfl

theorem sortCoreF_ref (H : Refines lt g f Q) (xs : List β) :
    sortCoreF lt (xs.map g) = (mapS g (sortCore f xs), none) ∨
      ∃ e, (sortCoreF lt (xs.map g)).2 = some e ∧ Q e := by
  have hm := fun b na nb t s hr => mergeAtArrF_ref (lt := lt) (g := g) (f := f) (Q := Q) H b na nb t s hr
  have hl := sortLoopF_ref H xs.length xs.length 0
    { arr := xs, ms := {}, stk := [], pushOk := true, mr := mergeInitMr xs.length }
  simp only [mapS] at hl
  unfold sortCoreF sortCore
  simp only [List.length_map]
  by_cases hN : xs.length < 2
  · simp only [hN, ↓reduceIte]; exact Or.inl (by trivial)
  simp only [hN, ↓reduceIte]
  rcases hl with h1 | ⟨e, h1, hq⟩
  · rw [h1]
    simp only
    generalize sortLoop f xs.length xs.length 0 _ = st
    obtain ⟨hs, hR⟩ := forceCollapse_rel (mergeAtArr f) (mergeAtArrF lt) (RF Q g) hm _ st.stk
      (st.arr.map g, st.ms, none) (st.arr, st.ms) (Nat.le_refl _) (Or.inl rfl)
    simp only [mapS]
    generalize forceCollapse (mergeAtArrF lt) st.stk (st.arr.map g, st.ms, none) = FR at hs hR
    generalize forceCollapse (mergeAtArr f) st.stk (st.arr, st.ms) = FP at hs hR
    obtain ⟨stk1, arr1, ms1, e1⟩ := FR
    obtain ⟨stk2, arr2, ms2⟩ := FP
    simp only at hs hR ⊢
    subst hs
    rcases hR with hR | ⟨a, m, e, hR, hq⟩
    · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; left; rfl
    · simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR; right; exact ⟨e, rfl, hq⟩
  · right
    refine ⟨e, ?_, hq⟩
    generalize sortLoopF lt xs.length xs.length 0 _ = S at h1
    obtain ⟨st', er⟩ := S
    simp only at h1
    subst h1
    rfl

/-- `list.sort()` without a key (`list_sort_impl`) on `xs.map g`: it raises an exception satisfying
`Q`, or it raises nothing and leaves the model's sorted array, mapped. -/
theorem listSortImplF_ref (H : Refines lt g f Q) (xs : List β) :
    ((listSortImplF lt (xs.map g) false).2 = none ∧
      (listSortImplF lt (xs.map g) false).1 = (sortCore f xs).arr.map g) ∨
      ∃ e, (listSortImplF lt (xs.map g) false).2 = some e ∧ Q e := by
  unfold listSortImplF listSortCntF
  simp only [List.length_map]
  by_cases hN : xs.length < 2
  · simp only [hN, ↓reduceIte]
    left
    refine ⟨by trivial, ?_⟩
    unfold sortCore
    simp [hN]
  · simp only [hN, ↓reduceIte, Bool.false_eq_true]
    rcases sortCoreF_ref H xs with h | ⟨e, h, hq⟩
    · rw [h]; left; exact ⟨by trivial, by trivial⟩
    · right
      refine ⟨e, ?_, hq⟩
      generalize sortCoreF lt (xs.map g) = S at h
      obtain ⟨st, er⟩ := S
      simp only at h
      subst h
      rfl

end

end PyLean.Ipaddress.SortRefine
