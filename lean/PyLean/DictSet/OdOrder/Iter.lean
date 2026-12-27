import PyLean.DictSet.OdOrder.Move

/-!
Iterators over an `OrderedDict` that nothing changes, forwards and backwards, and the comparison of two ods and of an od with a dict
(Objects/odictobject.c, CPython 3.15.2), in the world of World.lean.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

omit [DecidableEq κ] in
theorem used_live (l : Entries κ) : usedD l = (live l).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp_all [usedD, live]

/-! ### One step -/

/-- The pairs in the direction of the iterator. -/
def along (rev : Bool) (m : List (Ob κ × Ob κ)) : List (Ob κ × Ob κ) := if rev then m.reverse else m

/-- What an iterator gives for a pair: the key, the value, or both in a tuple. -/
def given (kind : Kind) (p : Ob κ × Ob κ) : Ob κ := if kind.values then if kind.keys then .pair p.1 p.2 else p.2 else p.1

/-- The iterator `n` is over the od `j` with the pairs `m`, which was not changed since; the pairs `b` are to come. -/
def ItAt (s : S κ) (n j : Nat) (kind : Kind) (m b : List (Ob κ × Ob κ)) : Prop :=
  ∃ a, along kind.reversed m = a ++ b ∧
    s.its n = { it := ⟨true, b.head?.map (·.1), usedD (s.obj j).d.ents, (s.obj j).f.state⟩, kind := kind, od := j, seq := none }

/-- The two states differ in the tables of ods and in the iterator `n`. -/
structure Stepped (C : Cfg κ) (s s' : S κ) (n : Nat) : Prop where
  od : ∀ j m, Od C s j m → Od C s' j m
  dct : ∀ j m, Dct C s j m → Dct C s' j m
  its : ∀ n', n' ≠ n → s'.its n' = s.its n'
  nIts : s'.nIts = s.nIts
  look : ∀ j, (s'.obj j).f.state = (s.obj j).f.state ∧ (s'.obj j).d = (s.obj j).d
  objs : s'.objs = s.objs

theorem Stepped.refl (s : S κ) (n : Nat) : Stepped C s s n :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem Stepped.trans {s s' s'' : S κ} {n : Nat} (a : Stepped C s s' n) (b : Stepped C s' s'' n) : Stepped C s s'' n :=
  ⟨fun j m h => b.od j m (a.od j m h), fun j m h => b.dct j m (a.dct j m h), fun n' h => (b.its n' h).trans (a.its n' h),
    b.nIts.trans a.nIts, fun j => ⟨(b.look j).1.trans (a.look j).1, (b.look j).2.trans (a.look j).2⟩, b.objs.trans a.objs⟩

theorem dct_congr {s s' : S κ} {j : Nat} {m} (D : Dct C s j m) (h : (s'.obj j).d = (s.obj j).d) (h' : (s'.obj j).isOd = (s.obj j).isOd)
    (h0 : s.objs ≤ s'.objs) : Dct C s' j m :=
  ⟨Nat.lt_of_lt_of_le D.lt h0, by rw [h']; exact D.isOd, by rw [h]; exact D.ents, by rw [h]; exact D.items⟩

/-- The state after a step: the table of `j` may be new, and the iterator has these fields. -/
def stepSt (s : S κ) (j n : Nat) (o : ObjS κ) (x : ItS κ) : S κ := { After s j o s.nodes s.kids with its := upd s.its n x }

omit [DecidableEq κ] in
theorem seg_unique {f : OdF (Ob κ) Nat Nat} : ∀ {a b : List Nat} {p q : Option Nat}, Seg f p a none → Seg f q b none → a.head? = b.head? → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | x :: a, y :: b, _, _, h1, h2, h => by
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    have e1 := h1.2.1
    have e2 := h2.2.1
    simp only [Option.or_none] at e1 e2
    rw [seg_unique h1.2.2 h2.2.2 (e1.symm.trans e2)]
omit [DecidableEq κ] in
theorem lists_unique {f : OdF (Ob κ) Nat Nat} {a b : List Nat} (h1 : Lists f a) (h2 : Lists f b) : a = b :=
  seg_unique h1.seg h2.seg (h1.first.symm.trans h2.first)

theorem stepped (s : S κ) {j n : Nat} {o : ObjS κ} (x : ItS κ) (R : Retab (s.obj j) o) {m} (D : Od C (After s j o s.nodes s.kids) j m)
    (Dj : Od C s j m) : Stepped C s (stepSt s j n o x) n := by
  have R' := R
  obtain ⟨t, z, q, ho⟩ := R'
  refine ⟨fun j' m' h => ?_, fun j' m' h => ?_, fun n' h => by simp [stepSt, h], rfl, fun j' => ?_, rfl⟩
  · by_cases e : j' = j
    · subst e
      obtain ⟨ns, P, h1, h2⟩ := h.nodes
      obtain ⟨ns', P', h1', h2'⟩ := D.nodes
      -- the nodes of one od are one list
      have L : ns' = ns := by
        have e1 : Lists (s.obj j').f ns' := lists_congr (f := ((After s j' o s.nodes s.kids).obj j').f) (by simp [ho]) (by simp [ho]) (by simp [ho])
          (by simp [ho]) P'.lists
        exact lists_unique e1 P.lists
      subst L
      refine od_congr (s := After s j' o s.nodes s.kids) ⟨h.lt, D.isOd, ns', P', ?_, ?_⟩ rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · simpa [ho] using h1
      · simpa [ho] using h2
    · exact od_congr h (by simp [stepSt, e]) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  · by_cases e : j' = j
    · subst e
      exact absurd h.isOd (by rw [Dj.isOd]; simp)
    · exact dct_congr h (by simp [stepSt, e]) (by simp [stepSt, e]) (Nat.le_refl _)
  · by_cases e : j' = j
    · subst e; simp [stepSt, ho]
    · simp [stepSt, e]

/-- The pointers of a node lead to its neighbours. -/
theorem beside {f : OdF (Ob κ) Nat Nat} {na nb : List Nat} {n : Nat} (L : Lists f (na ++ n :: nb)) : f.next n = nb.head? ∧ f.prev n = na.getLast? := by
  have := ((seg_append f na (n :: nb) none none).1 L.seg).2
  exact ⟨by simpa using this.2.1, by simpa using this.1⟩

theorem ItAt.keep {s s' : S κ} {n j : Nat} {kind : Kind} {m b} (h : ItAt s n j kind m b) (h1 : s'.its n = s.its n)
    (h2 : (s'.obj j).f.state = (s.obj j).f.state) (h3 : (s'.obj j).d = (s.obj j).d) : ItAt s' n j kind m b := by
  obtain ⟨a, e1, e2⟩ := h
  exact ⟨a, e1, by rw [h1, e2, h2, h3]⟩

theorem critical_id {α : Type} (m : M κ α) (s : S κ) : critical id id m s = m s := rfl

theorem next_start (C : Cfg κ) (s : S κ) (n : Nat) (h : (s.its n).seq = none) : nextO C (.it n) s =
    iternextP (full (odW C (s.its n).od n).toNodeW (s.nodes + 2)) (s.its n).kind s := by
  have e : nextO C (.it n) s = stepIt C n (s.its n) (s.its n).seq s := rfl
  rw [e, h]
  show critical id id (iternextP (full (odW C (s.its n).od n).toNodeW (s.nodes + 2)) (s.its n).kind) s = _
  exact critical_id _ s

/-- `next(it)`: what is given for the next pair, or the end; after a pair the iterator is at the one after it. -/
theorem next_ok (F : Fine C) {s : S κ} {n j : Nat} {kind : Kind} {m b} (D : Od C s j m) (hi : ItAt s n j kind m b) :
    ∃ s', nextO C (.it n) s = (.ok (b.head?.map (given kind)), s') ∧ Stepped C s s' n ∧ (b ≠ [] → ItAt s' n j kind m b.tail) := by
  obtain ⟨a, hm, hi⟩ := hi
  obtain ⟨W, hW⟩ : ∃ W, W = full (odW C j n).toNodeW (s.nodes + 2) := ⟨_, rfl⟩
  have start : nextO C (.it n) s = iternextP W kind s := by
    rw [next_start C s n (by rw [hi]), hi, hW]
  have w1 (s : S κ) : W.it s = (s.its n).it := by rw [hW]; rfl
  have w2 (s : S κ) : W.odState s = (s.obj j).f.state := by rw [hW]; rfl
  have w3 (s : S κ) : W.size s = usedD (s.obj j).d.ents := by rw [hW]; rfl
  have w4 (x : It (Ob κ)) (s : S κ) : W.setIt x s = { s with its := upd s.its n { s.its n with it := x } } := by rw [hW]; rfl
  rw [start]
  cases b with
  | nil =>
    refine ⟨{ s with its := upd s.its n { s.its n with it := { (s.its n).it with od := false } } }, ?_, ⟨fun j' m' h => od_congr h ?_ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _), fun j' m' h => dct_congr h ?_ ?_ (Nat.le_refl _), fun n' h => ?_, ?_, fun j' => ⟨?_, ?_⟩, ?_⟩, fun h => absurd rfl h⟩
    · simp only [iternextP, nextkeyP, bind_run, read, w1, hi, Bool.true_eq_false, ite_false, List.head?_nil, Option.map_none, change, dropOd, pure_run, w4]
    all_goals first | rfl | exact upd_ne _ _ h
  | cons pv b =>
    obtain ⟨p, v⟩ := pv
    obtain ⟨m1, m2, hm12, hnext⟩ : ∃ m1 m2, m = m1 ++ (p, v) :: m2 ∧ (if kind.reversed then m1.getLast? else m2.head?) = b.head? := by
      cases hr : kind.reversed with
      | false => exact ⟨a, b, by simpa [along, hr] using hm, rfl⟩
      | true =>
        have : m = b.reverse ++ (p, v) :: a.reverse := by
          have := congrArg List.reverse hm
          simpa [along, hr] using this
        exact ⟨b.reverse, a.reverse, this, by simp⟩
    obtain ⟨o, ns, R, P, hns, D1, H1, _⟩ := find_ok (slot := n) (fuel := s.nodes + 2) F D (by have := nodes_le D; omega) p
    obtain ⟨na, nd, nb, h1, h2, h3, h4, FP⟩ := H1 m1 m2 p v hm12 (F.refl p)
    rw [← hW] at FP
    let x' : ItS κ := { it := ⟨true, b.head?.map (·.1), usedD (s.obj j).d.ents, (s.obj j).f.state⟩, kind := kind, od := j, seq := none }
    have ok : o.f.key = (s.obj j).f.key := by obtain ⟨t, z, q, rfl⟩ := R; rfl
    have os : o.f.state = (s.obj j).f.state := by obtain ⟨t, z, q, rfl⟩ := R; rfl
    have od : o.d = (s.obj j).d := by obtain ⟨t, z, q, rfl⟩ := R; rfl
    subst h1
    obtain ⟨nx, pv⟩ := beside P.lists
    have hcur : (if kind.reversed then o.f.prev nd else o.f.next nd).map o.f.key = b.head?.map (·.1) := by
      rw [← hnext, ok]
      cases kind.reversed with
      | false =>
        simp only [Bool.false_eq_true, ite_false, nx]
        have := congrArg List.head? h4
        simpa [List.head?_map] using this
      | true =>
        simp only [ite_true, pv]
        have := congrArg List.getLast? h3
        simpa [List.getLast?_map] using this
    have w5 (s : S κ) : W.prev nd s = (s.obj j).f.prev nd := by rw [hW]; rfl
    have w6 (s : S κ) : W.next nd s = (s.obj j).f.next nd := by rw [hW]; rfl
    have w7 (nd) (s : S κ) : W.key nd s = (s.obj j).f.key nd := by rw [hW]; rfl
    have K : nextkeyP W kind.reversed s = (.ok (some p), stepSt s j n o x') := by
      simp only [nextkeyP, bind_run, read, w1, hi, Bool.true_eq_false, ite_false, List.head?_cons, Option.map_some, w2, ne_eq,
        not_true_eq_false, w3, orElse, FP, change, pure_run, w4, w5, w6, after_its, after_same]
      have hk : (fun nd => W.key nd (After s j o s.nodes s.kids)) = o.f.key := by funext nd; rw [w7, after_same]
      rw [show (Option.map (fun nd => W.key nd (After s j o s.nodes s.kids)) (if kind.reversed = true then o.f.prev nd else o.f.next nd)) = b.head?.map (·.1) by
        rw [hk]; exact hcur]
      simp only [stepSt, x', hi]
    have ST : Stepped C s (stepSt s j n o x') n := stepped (C := C) s x' R D1 D
    have D2 := ST.od j m D
    refine ⟨stepSt s j n o x', ?_, ST, fun _ => ⟨a ++ [(p, v)], by simpa using hm, ?_⟩⟩
    · have G : W.getItemRef p (stepSt s j n o x') = (.ok (some v), stepSt s j n o x') := by
        rw [hW]; exact (get_ok F D2 p).1 p v (by rw [hm12]; simp) (F.refl p)
      have w8 (a b : Ob κ) (s : S κ) : W.newPair a b s = (.ok (.pair a b), s) := by rw [hW]; rfl
      have w9 (s : S κ) : W.resultFree s = false := by rw [hW]; rfl
      simp only [iternextP, bind_run, K, given, List.head?_cons, Option.map_some]
      cases kind.values with
      | false => simp [pure_run]
      | true =>
        simp only [Bool.true_eq_false, ite_false, bind_run, orElse, G, ite_true]
        cases kind.keys with
        | false => simp [pure_run]
        | true => simp only [Bool.true_eq_false, ite_false, bind_run, read, w9, Bool.false_eq_true, orElse, w8, pure_run, ite_true]
    · simp [stepSt, x', os, od]

/-! ### `list(it)` -/

theorem toEnd_ok (F : Fine C) {n j : Nat} {kind : Kind} {m} : ∀ (b : List (Ob κ × Ob κ)) (s : S κ) (fuel : Nat), Od C s j m → ItAt s n j kind m b →
    b.length < fuel → ∃ s', toEnd C (.it n) fuel s = (.ok (b.map (given kind)), s') ∧ Stepped C s s' n
  | b, s, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], s, fuel + 1, D, hi, _ => by
    obtain ⟨s', h1, h2, _⟩ := next_ok F D hi
    refine ⟨s', ?_, h2⟩
    have h1 : (world C).next (.it n) s = _ := h1
    simp only [toEnd, bind_run, h1, List.head?_nil, Option.map_none, pure_run, List.map_nil]
  | p :: b, s, fuel + 1, D, hi, hl => by
    obtain ⟨s', h1, h2, h3⟩ := next_ok F D hi
    obtain ⟨s'', h4, h5⟩ := toEnd_ok F b s' fuel (h2.od _ _ D) (h3 (by simp)) (by simpa using hl)
    refine ⟨s'', ?_, h2.trans h5⟩
    have h1 : (world C).next (.it n) s = _ := h1
    simp only [toEnd, bind_run, h1, List.head?_cons, Option.map_some, h4, pure_run, List.map_cons]

/-! ### New iterators -/

/-- One more iterator, and nothing else. -/
structure Slot (s s' : S κ) : Prop where
  obj : s'.obj = s.obj
  objs : s'.objs = s.objs
  nodes : s'.nodes = s.nodes
  kids : s'.kids = s.kids
  nIts : s'.nIts = s.nIts + 1
  its : ∀ n, n ≠ s.nIts → s'.its n = s.its n

theorem Slot.od {s s' : S κ} (h : Slot s s') {j : Nat} {m} (D : Od C s j m) : Od C s' j m :=
  od_congr D (by rw [h.obj]) (by rw [h.objs]; exact Nat.le_refl _) (by rw [h.nodes]; exact Nat.le_refl _) (by rw [h.kids]; exact Nat.le_refl _)
theorem Slot.dct {s s' : S κ} (h : Slot s s') {j : Nat} {m} (D : Dct C s j m) : Dct C s' j m :=
  dct_congr D (by rw [h.obj]) (by rw [h.obj]) (by rw [h.objs]; exact Nat.le_refl _)

theorem newIt_slot (s : S κ) (x : ItS κ) : ∃ s', newIt x s = (.ok (.it s.nIts), s') ∧ Slot s s' ∧ s'.its s.nIts = x :=
  ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => upd_ne _ _ h⟩, upd_same _ _ _⟩

/-- `odictiter_new(od, kind)`, and its object. -/
theorem iterNew_ok {s : S κ} {j : Nat} {m} (D : Od C s j m) (kind : Kind) : ∃ x s', iterNewP (world0 C) (.od j) kind s = (.ok x, s) ∧
    ofNew x s = (.ok (.it s.nIts), s') ∧ Slot s s' ∧ ItAt s' s.nIts j kind m (along kind.reversed m) := by
  obtain ⟨ns, P, hns, _⟩ := D.nodes
  let cur := (if kind.reversed then (s.obj j).f.last else (s.obj j).f.first).map (s.obj j).f.key
  have hcur : cur = (along kind.reversed m).head?.map (·.1) := by
    simp only [cur, along]
    cases kind.reversed with
    | false =>
      simp only [Bool.false_eq_true, ite_false, P.lists.first]
      rw [← List.head?_map, hns, List.head?_map]
    | true =>
      simp only [ite_true, P.lists.last]
      rw [← List.getLast?_map, hns, List.getLast?_map, List.head?_reverse]
  let r : Option (Ob κ) := if kind.keys && kind.values then some (.pair .none .none) else none
  let x : NewIter (Ob κ) := ⟨.od j, kind, r, ⟨true, cur, usedD (s.obj j).d.ents, (s.obj j).f.state⟩⟩
  obtain ⟨s', h1, h2, h3⟩ := newIt_slot s { it := x.it, kind := kind, od := j }
  refine ⟨x, s', ?_, h1, h2, [], rfl, ?_⟩
  · have w1 : ((world0 C).od (.od j)).od s = (s.obj j).f := rfl
    have w2 : ((world0 C).od (.od j)).ow.newPair (world0 C).none (world0 C).none s = (.ok (.pair .none .none), s) := rfl
    have w3 (s : S κ) : (world0 C).gcNew s = (.ok (), s) := rfl
    have w4 : ((world0 C).od (.od j)).ow.size s = usedD (s.obj j).d.ents := rfl
    simp only [iterNewP, bind_run, x, r, cur]
    cases kind.keys && kind.values <;> simp [bind_run, pure_run, w1, w2, w3, w4, read]
  · rw [h3, h2.obj]; simp only [x, hcur]

/-- `list(iterator)` for what one of the functions that make an iterator over an od gave: `none` is `None`. -/
def listed (C : Cfg κ) (fuel : Nat) (make : M κ (Option (NewIter (Ob κ)))) : M κ (List (Ob κ)) := do
  match ← make with
  | none => raise (.py (.typeError "'NoneType' object is not iterable"))
  | some x => do
    let it ← ofNew x
    toEnd C it fuel

theorem listed_ok (F : Fine C) {s : S κ} {j fuel : Nat} {m} (D : Od C s j m) (hn : m.length < fuel) (kind : Kind)
    (make : M κ (Option (NewIter (Ob κ)))) (h : ∀ x, iterNewP (world0 C) (.od j) kind s = (.ok x, s) → make s = (.ok (some x), s)) :
    ∃ s', listed C fuel make s = (.ok ((along kind.reversed m).map (given kind)), s') ∧ Od C s' j m := by
  obtain ⟨x, s1, h1, h2, h3, h4⟩ := iterNew_ok D kind
  obtain ⟨s2, h5, h6⟩ := toEnd_ok F (along kind.reversed m) s1 fuel (h3.od D) h4 (by unfold along; split <;> simpa using hn)
  refine ⟨s2, ?_, h6.od j m (h3.od D)⟩
  simp only [listed, bind_run, h x h1, h2, h5]

/-- For every od in step with the pairs `m`, that nothing changes meanwhile: `list(od)` are the keys in the order of the pairs, and
`list(reversed(od))` are the same objects backwards; so for the views `keys()`, `items()` and `values()`, each with the keys, the pairs
`(key, value)` and the values. Each pair comes once. The od is in step afterwards with the same pairs. -/
def ReversedOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (j : Nat) (m : List (Ob κ × Ob κ)) (fuel : Nat),
    Fine C → Od C s j m → m.length < fuel →
    let H := world0 C
    let od := Ob.od j
    let gives (make : M κ (Option (NewIter (Ob κ)))) (l : List (Ob κ)) : Prop := ∃ s', listed C fuel make s = (.ok l, s') ∧ Od C s' j m
    gives (some <$> odictIterP H od) (m.map (·.1)) ∧ gives (some <$> odictReversedP H od) (m.map (·.1)).reverse ∧
    gives (keysIterP H (some od)) (m.map (·.1)) ∧ gives (keysReversedP H (some od)) (m.map (·.1)).reverse ∧
    gives (itemsIterP H (some od)) (pairs m) ∧ gives (itemsReversedP H (some od)) (pairs m).reverse ∧
    gives (valuesIterP H (some od)) (m.map (·.2)) ∧ gives (valuesReversedP H (some od)) (m.map (·.2)).reverse

theorem reversedOrder_proven : ReversedOrder := by
  intro κ _ C s j m fuel F D hn H od gives
  have go (kind : Kind) (make : M κ (Option (NewIter (Ob κ)))) (l : List (Ob κ))
      (h : ∀ x, iterNewP (world0 C) (.od j) kind s = (.ok x, s) → make s = (.ok (some x), s))
      (hl : (along kind.reversed m).map (given kind) = l) : gives make l := hl ▸ listed_ok F D hn kind make h
  have map_run (p : M κ (NewIter (Ob κ))) (x) (h : p s = (.ok x, s)) : (some <$> p) s = (.ok (some x), s) := by
    show (p >>= fun x => pure (some x)) s = _
    simp only [bind_run, h, pure_run]
  refine ⟨go ⟨true, false, false⟩ _ _ (fun x h => map_run _ x h) ?_, go ⟨true, false, true⟩ _ _ (fun x h => map_run _ x h) ?_,
    go ⟨true, false, false⟩ _ _ (fun x h => ?_) ?_, go ⟨true, false, true⟩ _ _ (fun x h => ?_) ?_,
    go ⟨true, true, false⟩ _ _ (fun x h => ?_) ?_, go ⟨true, true, true⟩ _ _ (fun x h => ?_) ?_,
    go ⟨false, true, false⟩ _ _ (fun x h => ?_) ?_, go ⟨false, true, true⟩ _ _ (fun x h => ?_) ?_⟩
  all_goals first
    | (simp only [keysIterP, keysReversedP, itemsIterP, itemsReversedP, valuesIterP, valuesReversedP, H, od, bind_run, h, pure_run]; done)
    | (simp only [along, given, Bool.false_eq_true, ite_true, ite_false, List.map_reverse]; rfl)

end
end PyLean.DictSet.OdObj.Order
