import PyLean.DictSet.OdOrder.Steps

/-!
An item popped, a key moved, and the lookups, on an od of World.lean that is in step.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- The node of a pair. -/
theorem split_nodes {f : Nat → Ob κ} {ns : List Nat} {a b : List (Ob κ × Ob κ)} {p w : Ob κ} (h : ns.map f = (a ++ (p, w) :: b).map (·.1)) :
    ∃ na n nb, ns = na ++ n :: nb ∧ f n = p ∧ na.map f = a.map (·.1) ∧ nb.map f = b.map (·.1) := by
  rw [List.map_append] at h
  obtain ⟨na, t, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
  obtain ⟨n, nb, h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
  exact ⟨na, n, nb, by rw [h1, h4], h5, h2, h6⟩

omit [DecidableEq κ] in
theorem pre_mono {o : ObjS κ} {ub kb nb kb' : Nat} {ns : List Nat} (P : Pre C o ub kb ns) (h1 : ub ≤ nb) (h2 : kb ≤ kb') : Pre C o nb kb' ns :=
  ⟨P.lists, P.hash, P.ent, P.inj, P.ents, P.tab, fun n hn => Nat.lt_of_lt_of_le (P.nlt n hn) h1,
    fun k hk => Nat.lt_of_lt_of_le (P.sent k hk) h2, Nat.lt_of_lt_of_le P.kid h2⟩

/-- An od that nothing was done to is as it was. -/
theorem od_congr {s s' : S κ} {j : Nat} {l} (D : Od C s j l) (h : s'.obj j = s.obj j) (h0 : s.objs ≤ s'.objs) (h1 : s.nodes ≤ s'.nodes)
    (h2 : s.kids ≤ s'.kids) : Od C s' j l := by
  obtain ⟨ns, P, h3⟩ := D.nodes
  refine ⟨Nat.lt_of_lt_of_le D.lt h0, by rw [h]; exact D.isOd, ns, ?_, by rw [h]; exact h3⟩
  rw [h]; exact pre_mono P h1 h2

theorem od_other {s : S κ} {i j : Nat} {l} (D : Od C s j l) (h : j ≠ i) {o : ObjS κ} {nb kb : Nat} (h1 : s.nodes ≤ nb) (h2 : s.kids ≤ kb) :
    Od C (After s i o nb kb) j l := od_congr D (after_ne _ _ _ _ h) (Nat.le_refl _) h1 h2

/-- An od is in step whatever the table of another keys object holds. -/
theorem od_retab {s : S κ} {i : Nat} {l} {ns : List Nat} (D : Od C s i l) (hns : ns.map (s.obj i).f.key = l.map (·.1)) {o : ObjS κ}
    (R : Retab (s.obj i) o) (P : Pre C o s.nodes s.kids ns) : Od C (After s i o s.nodes s.kids) i l := by
  obtain ⟨t, z, q, rfl⟩ := R
  obtain ⟨_, _, _, h⟩ := D.nodes
  exact ⟨D.lt, by simpa using D.isOd, ns, by simpa using P, by simpa using hns, by simpa using h⟩

/-! ### Lookups -/

theorem look_od (F : Fine C) {s : S κ} {i : Nat} {l} (D : Od C s i l) (k : Ob κ) :
    (∀ p v, (p, v) ∈ l → C.e p k = true → ∃ (j : Nat) (hh : Int), (s.obj i).d.ents[j]? = some (some (p, hh, v)) ∧ look C i k (C.h k) s = (.ok (some j), s)) ∧
    ((∀ p ∈ l, C.e p.1 k = false) → look C i k (C.h k) s = (.ok none, s)) := by
  obtain ⟨ns, P, _, h⟩ := D.nodes
  refine ⟨fun p v hp he => ?_, fun hk => look_miss F P.ents (miss_of h hk)⟩
  obtain ⟨j, hh, hj⟩ := hit_of F h (k := k) hp
  exact ⟨j, hh, hj, look_hit F P.ents hj he⟩

/-- `PyDict_GetItemWithError`. -/
theorem get_ok (F : Fine C) {s : S κ} {i : Nat} {l} (D : Od C s i l) (k : Ob κ) :
    (∀ p v, (p, v) ∈ l → C.e p k = true → getD C i k s = (.ok (some v), s)) ∧
    ((∀ p ∈ l, C.e p.1 k = false) → getD C i k s = (.ok none, s)) := by
  obtain ⟨h1, h2⟩ := look_od F D k
  refine ⟨fun p v hp he => ?_, fun hk => ?_⟩
  · obtain ⟨j, hh, hj, L⟩ := h1 p v hp he
    simp only [getD, bind_run, L, read, valD, hj, Option.join_some, Option.map_some]
  · simp only [getD, bind_run, h2 hk, pure_run]

/-- `od_fast_nodes` at the index of a key, after the table was made again if it had to be. -/
theorem node_of (F : Fine C) {s : S κ} {i slot fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) (k : Ob κ) :
    ∃ o ns, Retab (s.obj i) o ∧ Pre C o s.nodes s.kids ns ∧ Fresh o ∧ ns.map (s.obj i).f.key = l.map (·.1) ∧
      (∀ a b p v, l = a ++ (p, v) :: b → C.e p k = true → ∃ j na n nb hh, ns = na ++ n :: nb ∧ (s.obj i).f.key n = p ∧
        na.map (s.obj i).f.key = a.map (·.1) ∧ nb.map (s.obj i).f.key = b.map (·.1) ∧ o.f.fast j = some n ∧
        (s.obj i).d.ents[j]? = some (some (p, hh, v)) ∧
        getIndexP (odW C i slot).toNodeW fuel k (C.h k) s = (.ok j, After s i o s.nodes s.kids)) ∧
      ((∀ p ∈ l, C.e p.1 k = false) → ∃ j, o.f.fast j = none ∧
        getIndexP (odW C i slot).toNodeW fuel k (C.h k) s = (.ok j, After s i o s.nodes s.kids)) := by
  obtain ⟨ns, P, hns, hl⟩ := D.nodes
  obtain ⟨o, ⟨t, z, q, rfl⟩, P', hf, G⟩ := refresh (slot := slot) F P (len_lt hns hn) k (C.h k)
  refine ⟨_, ns, ⟨t, z, q, rfl⟩, P', hf, hns, fun a b p v hs he => ?_, fun hk => ?_⟩
  · subst hs
    obtain ⟨na, n, nb, h1, h2, h3, h4⟩ := split_nodes hns
    obtain ⟨j, hh, hj⟩ := hit_of F hl (k := k) (p := (p, v)) (by simp)
    refine ⟨j, na, n, nb, hh, h1, h2, h3, h4, (P'.tab hf j n).2 ⟨by rw [h1]; simp, _, hj, h2.symm⟩, hj, ?_⟩
    rw [G, raw_hit F (by rw [after_same]; exact P'.ents) (by rw [after_same]; exact hj) he]
  · have M := miss_of hl hk
    refine ⟨(s.obj i).d.ents.length, ?_, ?_⟩
    · cases ht : t (s.obj i).d.ents.length with
      | none => exact ht
      | some n =>
        obtain ⟨_, x, hx, _⟩ := (P'.tab hf _ n).1 ht
        have := (List.getElem?_eq_some_iff.1 hx).1
        exact absurd this (Nat.lt_irrefl _)
    · rw [G, raw_miss F (by rw [after_same]; exact P'.ents) (by rw [after_same]; exact M), after_same]

/-! ### `od.pop(k)` -/

theorem pre_del (F : Fine C) {o : ObjS κ} {ub kb : Nat} {na nb : List Nat} {n : Nat} (P : Pre C o ub kb (na ++ n :: nb)) (hf : Fresh o) {j : Nat}
    {hh : Int} {w : Ob κ} (hj : o.d.ents[j]? = some (some (o.f.key n, hh, w))) :
    Pre C { o with f := removeNode n { o.f with fast := upd o.f.fast j none }, d := { o.d with ents := o.d.ents.set j none } } ub kb (na ++ nb) := by
  have L : Lists { o.f with fast := upd o.f.fast j none } (na ++ n :: nb) := lists_congr (f := o.f) rfl rfl rfl rfl P.lists
  obtain ⟨L', _, _, R⟩ := (removeNode_is _ _ _ { o.f with fast := upd o.f.fast j none } n).1 na nb L
  have sub {m : Nat} (h : m ∈ na ++ nb) : m ∈ na ++ n :: nb := by simp at h ⊢; grind
  have hne {m : Nat} (h : m ∈ na ++ nb) : m ≠ n := by
    rintro rfl
    have h1 := List.nodup_append.1 P.lists.nodup
    rcases List.mem_append.1 h with h | h
    · exact h1.2.2 m h m (by simp) rfl
    · exact (List.nodup_cons.1 h1.2.1).1 h
  have ent {a : Nat} {x} : (o.d.ents.set j none)[a]? = some (some x) ↔ a ≠ j ∧ o.d.ents[a]? = some (some x) := by
    rw [List.getElem?_set]
    by_cases h : j = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hk : (removeNode n { o.f with fast := upd o.f.fast j none }).key = o.f.key := R.key
  refine ⟨L', fun m hm => ?_, fun m hm => ?_, fun m hm m' hm' => ?_, ⟨fun a x hx => P.ents.hash a x (ent.1 hx).2,
    fun a b x y ha hb => P.ents.uniq a b x y (ent.1 ha).2 (ent.1 hb).2⟩, fun hf' a m => ?_, fun m hm => P.nlt m (sub hm), ?_, P.kid⟩
  · simp only [hk, R.hash]; exact P.hash m (sub hm)
  · obtain ⟨a, x, h1, h2⟩ := P.ent m (sub hm)
    refine ⟨a, x, ent.2 ⟨?_, h1⟩, by rw [hk]; exact h2⟩
    rintro rfl
    rw [hj] at h1; simp only [Option.some.injEq] at h1; subst h1
    exact hne hm (P.inj m (sub hm) n (by simp) h2.symm)
  · simp only [hk]; exact P.inj m (sub hm) m' (sub hm')
  · simp only [hk, R.fast, ent]
    by_cases ha : a = j
    · subst ha; simp
    · rw [upd_ne _ _ ha, P.tab hf a m]
      constructor
      · rintro ⟨h1, x, h2, h3⟩
        refine ⟨?_, x, ⟨ha, h2⟩, h3⟩
        have : m ≠ n := by
          rintro rfl
          exact ha (P.ents.uniq a j x _ h2 hj (by rw [h3]; exact F.refl _))
        simp at h1 ⊢; grind
      · rintro ⟨h1, x, ⟨_, h2⟩, h3⟩; exact ⟨sub h1, x, h2, h3⟩
  · simp only [R.sentinel]; exact P.sent

theorem getIndex_fresh {s : S κ} {i slot fuel : Nat} (hf : Fresh (s.obj i)) (k : Ob κ) (h : Int) :
    getIndexP (odW C i slot).toNodeW fuel k h s = indexRawP (odW C i slot).ow k h s := by
  have q1 : ((odW C i slot).toNodeW.od s) = (s.obj i).f := rfl
  have q2 : (odW C i slot).ow.keys s = (s.obj i).d.kid := rfl
  have q3 : (odW C i slot).log2 (s.obj i).d.kid s = (s.obj i).d.log2 := rfl
  simp only [getIndexP, bind_run, read, q1, q2, q3, hf.1, hf.2, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
    Bool.false_eq_true, ite_false]

theorem removeNode_fields (n : Nat) (f : OdF (Ob κ) Nat Nat) : (removeNode n f).key = f.key ∧ (removeNode n f).fast = f.fast ∧
    (removeNode n f).fastSize = f.fastSize ∧ (removeNode n f).sentinel = f.sentinel ∧ (removeNode n f).hash = f.hash := by
  simp only [removeNode]; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `od.pop(k)` for a key that is there: its value, and exactly this pair is gone. -/
theorem pop_hit (F : Fine C) {s : S κ} {i slot fuel : Nat} {a b : List (Ob κ × Ob κ)} {p w : Ob κ} (D : Od C s i (a ++ (p, w) :: b))
    (hn : (a ++ (p, w) :: b).length < fuel) {k : Ob κ} (hk : C.e p k = true) (dflt : Option (Ob κ)) :
    ∃ o, popP (odW C i slot) fuel k dflt s = (.ok w, After s i o s.nodes s.kids) ∧ Od C (After s i o s.nodes s.kids) i (a ++ b) := by
  obtain ⟨o, ns, R, P, hf, hns, H, _⟩ := node_of (slot := slot) F D hn k
  obtain ⟨j, na, n, nb, hh, h1, h2, h3, h4, h5, h6, G⟩ := H a b p w rfl hk
  obtain ⟨t, z, q, rfl⟩ := R
  obtain ⟨ns0, P0, hns0, hl⟩ := D.nodes
  subst h1
  generalize ho : ({ s.obj i with f := { (s.obj i).f with fast := t, fastSize := z, sentinel := q } } : ObjS κ) = o at *
  have od : o.d = (s.obj i).d := by rw [← ho]
  have ok : o.f.key = (s.obj i).f.key := by rw [← ho]
  have hj : o.d.ents[j]? = some (some (o.f.key n, hh, w)) := by rw [od, ok, h2]; exact h6
  have PD := pre_del F P hf hj
  let o1 : ObjS κ := { o with f := removeNode n { o.f with fast := upd o.f.fast j none } }
  let o2 : ObjS κ := { o1 with d := { o.d with ents := o.d.ents.set j none } }
  refine ⟨o2, ?_, D.lt, ?_, na ++ nb, ?_, ?_, ?_⟩
  · have first0 : (s.obj i).f.first.isNone = false := by
      rw [P0.lists.first]
      cases ns0 with
      | nil => simp at hns0
      | cons => rfl
    have first1 : o.f.first.isNone = false := by rw [← ho]; exact first0
    have q0 : (odW C i slot).ow.hash k s = (.ok (C.h k), s) := rfl
    have q1 (s : S κ) : (odW C i slot).od s = (s.obj i).f := rfl
    have q2 : getIndexP (odW C i slot).toNodeW fuel k (C.h k) (After s i o s.nodes s.kids) = (.ok j, After s i o s.nodes s.kids) := by
      rw [getIndex_fresh (by simpa using hf)]
      exact raw_hit (x := (o.f.key n, hh, w)) F (by simpa using P.ents) (by simpa using hj) (by simp only [ok, h2]; exact hk)
    have q3 (f) (s : S κ) : (odW C i slot).toNodeW.setOd f s = After s i { s.obj i with f := f } s.nodes s.kids := rfl
    have q4 (k) (s : S κ) : (odW C i slot).toNodeW.drop k s = s := rfl
    have L : look C i k (C.h k) (After s i o1 s.nodes s.kids) = (.ok (some j), After s i o1 s.nodes s.kids) :=
      look_hit (x := (o.f.key n, hh, w)) F (by simpa [o1] using P.ents) (by simpa [o1] using hj) (by simp only [ok, h2]; exact hk)
    have FH : findHashP (full (odW C i slot).toNodeW fuel) k (C.h k) s = (.ok (some n), After s i o s.nodes s.kids) := by
      simp only [findHashP, full, bind_run, read, q1, first0, Bool.false_eq_true, ite_false, G, after_same, h5]
    have CN : clearNodeP (odW C i slot).toNodeW fuel (some n) k (C.h k) (After s i o s.nodes s.kids) = (.ok (), After s i o1 s.nodes s.kids) := by
      have so : ∀ x : Option Nat, (some n <|> x) = some n := fun _ => rfl
      simp only [clearNodeP, bind_run, read, q1, after_same, first1, Bool.false_eq_true, ite_false, q2, so, change, modOd, q3, q4,
        after_after, after_nodes, after_kids]
      rfl
    have DP : (odW C i slot).ow.dictPop k (C.h k) (After s i o1 s.nodes s.kids) = (.ok (some w), After s i o2 s.nodes s.kids) := by
      have v : valD i j (After s i o1 s.nodes s.kids) = some w := by simp [valD, o1, hj]
      simp only [odW, bind_run, L, read, v, change, pure_run, withEnts, mod_eq, after_same, after_after, after_nodes, after_kids]
      rfl
    have FH' : (full (odW C i slot).toNodeW fuel).clearNode n k (C.h k) = clearNodeP (odW C i slot).toNodeW fuel (some n) k (C.h k) := rfl
    have DP' : (full (odW C i slot).toNodeW fuel).dictPop = (odW C i slot).ow.dictPop := rfl
    simp only [popP, popkeyP, bind_run, q0, FH, FH', CN, DP', DP, pure_run]
  · simp only [after_same, o2, o1, ← ho]; exact D.isOd
  · simpa using PD
  · simp only [after_same, o2, o1, (removeNode_fields _ _).1, ok, List.map_append, h3, h4]
  · obtain ⟨a', b', l1, _, l3⟩ := live_at (v := w) h6
    simp only [after_same, o2, od, l3]
    rw [l1] at hl
    exact perm_mid hl

/-- `od.pop(k)` for a key that is not there. -/
theorem pop_miss (F : Fine C) {s : S κ} {i slot fuel : Nat} {l : List (Ob κ × Ob κ)} (D : Od C s i l)
    (hn : l.length < fuel) {k : Ob κ} (hk : ∀ p ∈ l, C.e p.1 k = false) (dflt : Option (Ob κ)) :
    ∃ o, popP (odW C i slot) fuel k dflt s = ((match dflt with | some f => .ok f | none => .error (keyErr (some k))), After s i o s.nodes s.kids) ∧
      Od C (After s i o s.nodes s.kids) i l := by
  have q0 : (odW C i slot).ow.hash k s = (.ok (C.h k), s) := rfl
  have q1 (s : S κ) : (odW C i slot).od s = (s.obj i).f := rfl
  have q2 : (full (odW C i slot).toNodeW fuel).keyError = keyErr := rfl
  cases hfst : (s.obj i).f.first with
  | none =>
    refine ⟨s.obj i, ?_, by rw [after_self]; exact D⟩
    simp only [popP, popkeyP, findHashP, full, bind_run, read, q0, q1, hfst, Option.isNone_none, ite_true, pure_run, after_self]
    cases dflt <;> rfl
  | some f =>
    obtain ⟨o, ns, R, P, hf, hns, _, H⟩ := node_of (slot := slot) F D hn k
    obtain ⟨j, h5, G⟩ := H hk
    refine ⟨o, ?_, od_retab D hns R P⟩
    have FH : findHashP (full (odW C i slot).toNodeW fuel) k (C.h k) s = (.ok none, After s i o s.nodes s.kids) := by
      simp only [findHashP, full, bind_run, read, q1, hfst, Option.isNone_some, Bool.false_eq_true, ite_false, G, after_same, h5]
    simp only [popP, popkeyP, bind_run, q0, FH]
    cases dflt <;> rfl

/-! ### `_odict_find_node` -/

theorem find_ok (F : Fine C) {s : S κ} {i slot fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) (k : Ob κ) :
    ∃ o ns, Retab (s.obj i) o ∧ Pre C o s.nodes s.kids ns ∧ ns.map (s.obj i).f.key = l.map (·.1) ∧ Od C (After s i o s.nodes s.kids) i l ∧
      (∀ a b p v, l = a ++ (p, v) :: b → C.e p k = true → ∃ na n nb, ns = na ++ n :: nb ∧ (s.obj i).f.key n = p ∧
        na.map (s.obj i).f.key = a.map (·.1) ∧ nb.map (s.obj i).f.key = b.map (·.1) ∧
        findP (full (odW C i slot).toNodeW fuel) k s = (.ok (some n), After s i o s.nodes s.kids)) ∧
      (l ≠ [] → (∀ p ∈ l, C.e p.1 k = false) → findP (full (odW C i slot).toNodeW fuel) k s = (.ok none, After s i o s.nodes s.kids)) := by
  obtain ⟨o, ns, R, P, hf, hns, H1, H2⟩ := node_of (slot := slot) F D hn k
  obtain ⟨ns0, P0, hns0, hl⟩ := D.nodes
  have q0 : (full (odW C i slot).toNodeW fuel).hash k s = (.ok (C.h k), s) := rfl
  have q1 (s : S κ) : (odW C i slot).od s = (s.obj i).f := rfl
  have q2 : (full (odW C i slot).toNodeW fuel).first s = (s.obj i).f.first := rfl
  have q3 : (full (odW C i slot).toNodeW fuel).getIndex = getIndexP (odW C i slot).toNodeW fuel := rfl
  have q4 (j) (s : S κ) : (full (odW C i slot).toNodeW fuel).fastAt j s = (s.obj i).f.fast j := rfl
  have first0 (h : l ≠ []) : (s.obj i).f.first.isNone = false := by
    rw [P0.lists.first]
    cases ns0 with
    | nil => cases l with | nil => exact absurd rfl h | cons => simp at hns0
    | cons => rfl
  refine ⟨o, ns, R, P, hns, od_retab D hns R P, fun a b p v hs he => ?_, fun hne hk => ?_⟩
  · obtain ⟨j, na, n, nb, hh, h1, h2, h3, h4, h5, _, G⟩ := H1 a b p v hs he
    refine ⟨na, n, nb, h1, h2, h3, h4, ?_⟩
    simp only [findP, bind_run, read, q2, first0 (by rw [hs]; simp), Bool.false_eq_true, ite_false, q0, q3, G, q4, after_same, h5]
  · obtain ⟨j, h5, G⟩ := H2 hk
    simp only [findP, bind_run, read, q2, first0 hne, Bool.false_eq_true, ite_false, q0, q3, G, q4, after_same, h5]

end
end PyLean.DictSet.OdObj.Order
