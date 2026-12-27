import PyLean.DictSet.OdOrder.Steps2

/-!
The order of the keys of an `OrderedDict` after `od[k] = v`, `setdefault`, `pop` with a reinsertion, and `move_to_end`
(Objects/odictobject.c, CPython 3.15.2). The ods are those of World.lean, in step (`Od`), with keys that are well behaved (`Fine`).
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- `d` is an exact `dict`, and `m` are its items in order. -/
structure Dct (C : Cfg κ) (s : S κ) (j : Nat) (m : List (Ob κ × Ob κ)) : Prop where
  lt : j < s.objs
  isOd : (s.obj j).isOd = false
  ents : Ents C (s.obj j).d.ents
  items : live (s.obj j).d.ents = m

/-- Every od and dict but the one at `i` has the items that it had. -/
def Keeps (C : Cfg κ) (s s' : S κ) (i : Nat) : Prop :=
  (∀ j m, j ≠ i → Od C s j m → Od C s' j m) ∧ ∀ j m, j ≠ i → Dct C s j m → Dct C s' j m

theorem keeps_after (s : S κ) (i : Nat) (o : ObjS κ) {nb kb : Nat} (h1 : s.nodes ≤ nb) (h2 : s.kids ≤ kb) : Keeps C s (After s i o nb kb) i :=
  ⟨fun _ _ h D => od_other D h h1 h2, fun _ _ h D => ⟨D.lt, by rw [after_ne _ _ _ _ h]; exact D.isOd, by rw [after_ne _ _ _ _ h]; exact D.ents,
    by rw [after_ne _ _ _ _ h]; exact D.items⟩⟩

theorem Keeps.trans {s s' s'' : S κ} {i : Nat} (a : Keeps C s s' i) (b : Keeps C s' s'' i) : Keeps C s s'' i :=
  ⟨fun j m h D => b.1 j m h (a.1 j m h D), fun j m h D => b.2 j m h (a.2 j m h D)⟩

/-! ### `od[k] = v` and `setdefault` -/

theorem setLocked_ok (F : Fine C) {s : S κ} {i slot fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) (k v : Ob κ) :
    ∃ o nb kb, setItemLockedP (odW C i slot) fuel k v s = (.ok (), After s i o nb kb) ∧ s.nodes ≤ nb ∧ s.kids ≤ kb ∧
      Od C (After s i o nb kb) i (put C l k v) := by
  obtain ⟨o, nb, kb, h, h1, h2, h3, _⟩ := setKnown_ok (slot := slot) F D hn k v
  refine ⟨o, nb, kb, ?_, h1, h2, h3⟩
  have q0 : (odW C i slot).ow.hash k s = (.ok (C.h k), s) := rfl
  simp only [setItemLockedP, bind_run, q0, h]

theorem setItem_ok (F : Fine C) {s : S κ} {i slot fuel : Nat} {l} (D : Od C s i l) (hn : l.length < fuel) (k v : Ob κ) :
    ∃ o nb kb, setItemP (odW C i slot) fuel k v s = (.ok (), After s i o nb kb) ∧ s.nodes ≤ nb ∧ s.kids ≤ kb ∧
      Od C (After s i o nb kb) i (put C l k v) := by
  obtain ⟨o, nb, kb, h, h1⟩ := setLocked_ok (slot := slot) F D hn k v
  refine ⟨o, nb, kb, ?_, h1⟩
  show critical id id _ s = _
  simp only [critical, id, h]

/-- For every od in step with the pairs `l`, key and value, with more fuel than pairs (a loop has no bound in C):

- `od[k] = v` for a key that is equal to one of the od: the pair stays in its place, with the key object that is there, and gets the
  value `v`; for a new key the pair `(k, v)` is the last one.
- `od.setdefault(k, v)` gives the value that is there, and nothing at all changes; for a new key it gives `v`, and `(k, v)` is the
  last pair.

The od is in step afterwards, and no other od or dict changes. -/
def SetOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) (k v : Ob κ) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    (∀ a p w b, l = a ++ (p, w) :: b → C.e p k = true →
      (∃ s', setItemP ((world C).od (.od i)) fuel k v s = (.ok (), s') ∧ Od C s' i (a ++ (p, v) :: b) ∧ Keeps C s s' i) ∧
      setdefaultP (world C) fuel (.od i) k v s = (.ok w, s)) ∧
    ((∀ p ∈ l, C.e p.1 k = false) →
      (∃ s', setItemP ((world C).od (.od i)) fuel k v s = (.ok (), s') ∧ Od C s' i (l ++ [(k, v)]) ∧ Keeps C s s' i) ∧
      ∃ s', setdefaultP (world C) fuel (.od i) k v s = (.ok v, s') ∧ Od C s' i (l ++ [(k, v)]) ∧ Keeps C s s' i)

theorem setOrder_proven : SetOrder := by
  intro κ _ C s i l k v fuel F D hn
  have q1 : (world C).od (.od i) = odW C i 0 := rfl
  have q2 : (world C).isOdExact (.od i) s = true := D.isOd
  have q3 : (odW C i 0).getItemErr = getD C i := rfl
  obtain ⟨o, nb, kb, h1, h2, h3, h4⟩ := setItem_ok (slot := 0) F D hn k v
  refine ⟨fun a p w b hl he => ⟨⟨_, by rw [q1]; exact h1, ?_, keeps_after _ _ _ h2 h3⟩, ?_⟩, fun hk => ⟨⟨_, by rw [q1]; exact h1, ?_, keeps_after _ _ _ h2 h3⟩, ?_⟩⟩
  · have := D.distinct F
    subst hl
    rwa [put_old F this he] at h4
  · have G := (get_ok F D k).1 p w (by rw [hl]; simp) he
    simp only [setdefaultP, bind_run, read, q2, ite_true, q1, q3, G, pure_run]
  · rwa [put_new hk] at h4
  · obtain ⟨o, nb, kb, h1, h2, h3, h4⟩ := setLocked_ok (slot := 0) F D hn k v
    have G := (get_ok F D k).2 hk
    refine ⟨_, ?_, by rwa [put_new hk] at h4, keeps_after _ _ _ h2 h3⟩
    simp only [setdefaultP, bind_run, read, q2, ite_true, q1, q3, G, h1, pure_run]

/-! ### `pop`, then the key again -/

/-- For every od in step with the pairs `l`, and a key `k` that is equal to the key `p` of one of them:

- `od.pop(k)`, with or without a default, gives its value; exactly this pair is gone, and the others keep their order.
- After that, `od[k'] = v` for any key `k'` that is equal to `k` puts the pair `(k', v)` at the end, wherever the key was before; the
  key object is the new one. Without the `pop` it would keep its place (`SetOrder`).

For a key that no pair has, `pop` gives the default, or `KeyError(k)` without one, and the pairs are the same. -/
def PopOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) (k : Ob κ) (dflt : Option (Ob κ)) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    let W := (world C).od (.od i)
    (∀ a p w b, l = a ++ (p, w) :: b → C.e p k = true →
      ∃ s', popP W fuel k dflt s = (.ok w, s') ∧ Od C s' i (a ++ b) ∧ Keeps C s s' i ∧
        ∀ k' v, C.e k' k = true → ∃ s'', setItemP W fuel k' v s' = (.ok (), s'') ∧ Od C s'' i (a ++ b ++ [(k', v)]) ∧ Keeps C s s'' i) ∧
    ((∀ p ∈ l, C.e p.1 k = false) →
      ∃ s', popP W fuel k dflt s = ((match dflt with | some f => .ok f | none => .error (keyErr (some k))), s') ∧ Od C s' i l ∧ Keeps C s s' i)

theorem popOrder_proven : PopOrder := by
  intro κ _ C s i l k dflt fuel F D hn W
  have q1 : W = odW C i 0 := rfl
  rw [q1]
  refine ⟨fun a p w b hl he => ?_, fun hk => ?_⟩
  · subst hl
    obtain ⟨o, h1, h2⟩ := pop_hit (slot := 0) F D hn he dflt
    refine ⟨_, h1, h2, keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _), fun k' v hk' => ?_⟩
    obtain ⟨o', nb, kb, g1, g2, g3, g4⟩ := setItem_ok (slot := 0) (fuel := fuel) F h2 (by simp at hn ⊢; omega) k' v
    have O := others F (D.distinct F) (F.trans _ _ _ he (F.symm _ _ hk'))
    exact ⟨_, g1, by rwa [put_new O] at g4, (keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _)).trans (keeps_after _ _ _ g2 g3)⟩
  · obtain ⟨o, h1, h2⟩ := pop_miss (slot := 0) F D hn hk dflt
    exact ⟨_, h1, h2, keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _)⟩

/-! ### `move_to_end` -/

/-- For every od in step with the pairs `l` and key `k`: if a pair `(p, w)` has a key equal to `k`, `od.move_to_end(k)` gives `None`
and this pair, with its key object and its value, is the last one; with `last=False` it is the first one; the others keep their order.
If no pair has the key, `KeyError(k)`, and the pairs are the same, also for an empty od. -/
def MoveOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) (k : Ob κ) (last : Bool) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    (∀ a p w b, l = a ++ (p, w) :: b → C.e p k = true →
      ∃ s', moveP (world C) fuel (.od i) k last s = (.ok .none, s') ∧
        Od C s' i (if last then a ++ b ++ [(p, w)] else (p, w) :: (a ++ b)) ∧ Keeps C s s' i) ∧
    ((∀ p ∈ l, C.e p.1 k = false) →
      ∃ s', moveP (world C) fuel (.od i) k last s = (.error (keyErr (some k)), s') ∧ Od C s' i l ∧ Keeps C s s' i)

theorem moveOrder_proven : MoveOrder := by
  intro κ _ C s i l k last fuel F D hn
  obtain ⟨ns0, P0, hns0, hl0⟩ := D.nodes
  have q1 : (world C).od (.od i) = odW C i 0 := rfl
  have q2 (s : S κ) : (odW C i 0).od s = (s.obj i).f := rfl
  have q3 : (odW C i 0).ow.keyError = keyErr := rfl
  have q4 (f) (s : S κ) : (odW C i 0).toNodeW.setOd f s = After s i { s.obj i with f := f } s.nodes s.kids := rfl
  have q5 : (world C).none = .none := rfl
  have here : ∀ s', s' = s → Od C s' i l ∧ Keeps C s s' i := by
    intro s' h; rw [h]; exact ⟨D, fun _ _ _ D => D, fun _ _ _ D => D⟩
  cases hl : ns0 with
  | nil =>
    subst hl
    have hl : l = [] := by cases l with | nil => rfl | cons => simp at hns0
    subst hl
    have first : (s.obj i).f.first = none := P0.lists.first
    refine ⟨fun a p w b h => by simp at h, fun _ => ⟨s, ?_, here s rfl⟩⟩
    simp only [moveP, q1, bind_run, read, q2, first, raise_run, q3]
  | cons f0 t0 =>
    have first : (s.obj i).f.first = some f0 := by rw [P0.lists.first, hl]; rfl
    obtain ⟨e0, he0, hend⟩ : ∃ e0, (if last then (s.obj i).f.last.getD f0 else f0) = e0 ∧
        (if last then ns0.getLast? = some e0 else ns0.head? = some e0) := by
      cases last with
      | true => exact ⟨_, rfl, by simp only [ite_true, P0.lists.last, hl]; cases h : (f0 :: t0).getLast? <;> simp at h ⊢⟩
      | false => exact ⟨f0, rfl, by simp [hl]⟩
    -- the pair at the end that the key is moved to
    have hendl : ∃ pe, (if last then l.getLast? = some pe else l.head? = some pe) ∧ pe.1 = (s.obj i).f.key e0 := by
      cases last with
      | true =>
        simp only [ite_true] at hend ⊢
        have := congrArg List.getLast? hns0
        rw [List.getLast?_map, List.getLast?_map, hend] at this
        cases h : l.getLast? with
        | none => rw [h] at this; simp at this
        | some pe => rw [h] at this; simp at this; exact ⟨pe, rfl, this.symm⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hend ⊢
        have := congrArg List.head? hns0
        rw [List.head?_map, List.head?_map, hend] at this
        cases h : l.head? with
        | none => rw [h] at this; simp at this
        | some pe => rw [h] at this; simp at this; exact ⟨pe, rfl, this.symm⟩
    obtain ⟨pe, hpe, hpk⟩ := hendl
    have hpel : pe ∈ l := by
      cases last with
      | true => exact List.mem_of_getLast? (by simpa using hpe)
      | false => exact List.mem_of_head? (by simpa using hpe)
    by_cases hk : k = (s.obj i).f.key e0
    · -- the very key object is at the end
      refine ⟨fun a p w b h he => ⟨s, ?_, ?_⟩, fun h => absurd (h pe hpel) (by rw [hpk, ← hk, F.refl]; simp)⟩
      · simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_true_eq_false, ite_false, pure_run, q5]
      · have hd := D.distinct F
        subst h
        have : pe = (p, w) := by
          apply Classical.byContradiction
          intro hne
          have := others F hd he pe (by simp at hpel ⊢; grind)
          rw [hpk, ← hk, F.refl] at this; cases this
        subst this
        have same : (if last then a ++ b ++ [(p, w)] else (p, w) :: (a ++ b)) = a ++ (p, w) :: b := by
          cases last with
          | true =>
            simp only [ite_true] at hpe ⊢
            cases b with
            | nil => simp
            | cons x b =>
              have h1 : (p, w) ∈ x :: b := List.mem_of_getLast? (by simpa [List.getLast?_append, List.getLast?_cons] using hpe)
              have := (List.pairwise_cons.1 (List.pairwise_append.1 hd).2.1).1 _ h1
              rw [F.refl] at this; cases this
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hpe ⊢
            cases a with
            | nil => simp
            | cons x a =>
              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hpe
              have := (List.pairwise_append.1 hd).2.2 x (by simp) (p, w) (by simp)
              rw [hpe, F.refl] at this; cases this
        rw [same]; exact here s rfl
    · obtain ⟨o, ns, ⟨t, z, q, ho⟩, P, hns, D1, H1, H2⟩ := find_ok (slot := 0) F D hn k
      have kf : Keeps C s (After s i o s.nodes s.kids) i := keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨fun a p w b h he => ?_, fun h => ⟨_, ?_, D1, kf⟩⟩
      · obtain ⟨na, n, nb, h1, h2, h3, h4, FP⟩ := H1 a b p w h he
        subst h1
        obtain ⟨L1, _, _, R1⟩ := (removeNode_is _ _ _ o.f n).1 na nb P.lists
        have hnd := P.lists.nodup
        have hn1 : n ∉ na ++ nb := by
          intro hc
          have h1 := List.nodup_append.1 hnd
          rcases List.mem_append.1 hc with hc | hc
          · exact h1.2.2 n hc n (by simp) rfl
          · exact (List.nodup_cons.1 h1.2.1).1 hc
        have hkey : o.f.key = (s.obj i).f.key := by rw [ho]
        have hents : o.d = (s.obj i).d := by rw [ho]
        have done {f : OdF (Ob κ) Nat Nat} {ns' : List Nat} {l' : List (Ob κ × Ob κ)} (P' : Pre C { o with f := f } s.nodes s.kids ns')
            (hf : f.key = o.f.key) (hm : ns'.map o.f.key = l'.map (·.1)) (hp : l'.Perm l) :
            Od C (After s i { o with f := f } s.nodes s.kids) i l' :=
          ⟨D.lt, by simp only [after_same, ho]; exact D.isOd, ns', by simpa using P', by simp only [after_same, hf, hm],
            by simp only [after_same, hents]; exact hp.trans hl0⟩
        cases last with
        | true =>
          simp only [ite_true] at he0 ⊢
          by_cases hlast : o.f.last = some n
          · refine ⟨_, ?_, ?_, kf⟩
            · simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_false_eq_true, ite_true, FP, after_same, hlast,
                not_true_eq_false, ite_false, pure_run, q5]
            · have hb : nb = [] := by
                rw [P.lists.last] at hlast
                cases nb with
                | nil => rfl
                | cons x nb =>
                  have : n ∈ x :: nb := List.mem_of_getLast? (by simpa [List.getLast?_append, List.getLast?_cons] using hlast)
                  exact absurd (List.mem_append_right na this) hn1
              have : b = [] := by rw [hb] at h4; cases b with | nil => rfl | cons => simp at h4
              subst this; rw [h] at D1; simpa using D1
          · obtain ⟨L2, R2⟩ := addTail_is _ _ _ (removeNode n o.f) (na ++ nb) n L1 hn1
            have P' := pre_list P L2 (by intro m; simp; grind) (R2.key.trans R1.key) (R2.hash.trans R1.hash) (R2.fast.trans R1.fast)
              (R2.fastSize.trans R1.fastSize) (R2.sentinel.trans R1.sentinel)
            refine ⟨_, ?_, done (l' := a ++ b ++ [(p, w)]) P' (R2.key.trans R1.key) (by simp [hkey, h2, h3, h4]) ?_,
              keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _)⟩
            · simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_false_eq_true, ite_true, FP, after_same, hlast,
                change, modOd, q4, after_after, after_nodes, after_kids, pure_run, q5]
            · rw [h]
              have h2 : ((p, w) :: (a ++ b)).Perm (a ++ (p, w) :: b) := List.perm_middle.symm
              exact List.perm_append_comm.trans h2
        | false =>
          simp only [Bool.false_eq_true, ite_false] at he0 ⊢
          by_cases hfirst : o.f.first = some n
          · refine ⟨_, ?_, ?_, kf⟩
            · simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_false_eq_true, ite_true, FP, after_same, hfirst,
                not_true_eq_false, ite_false, pure_run, q5, Bool.false_eq_true]
            · have ha : na = [] := by
                rw [P.lists.first] at hfirst
                cases na with
                | nil => rfl
                | cons x na => simp at hfirst; exact absurd (by simp [hfirst]) hn1
              have : a = [] := by rw [ha] at h3; cases a with | nil => rfl | cons => simp at h3
              subst this; rw [h] at D1; simpa using D1
          · obtain ⟨L2, R2⟩ := addHead_is _ _ _ (removeNode n o.f) (na ++ nb) n L1 hn1
            have P' := pre_list P L2 (by intro m; simp; grind) (R2.key.trans R1.key) (R2.hash.trans R1.hash) (R2.fast.trans R1.fast)
              (R2.fastSize.trans R1.fastSize) (R2.sentinel.trans R1.sentinel)
            refine ⟨_, ?_, done (l' := (p, w) :: (a ++ b)) P' (R2.key.trans R1.key) (by simp [hkey, h2, h3, h4]) ?_,
              keeps_after _ _ _ (Nat.le_refl _) (Nat.le_refl _)⟩
            · simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_false_eq_true, ite_true, FP, after_same, hfirst,
                change, modOd, q4, after_after, after_nodes, after_kids, pure_run, q5, Bool.false_eq_true, ite_false]
            · rw [h]; exact List.perm_middle.symm
      · have FP := H2 (by rintro rfl; simp at hpel) h
        simp only [moveP, q1, bind_run, read, q2, first, he0, hk, ne_eq, not_false_eq_true, ite_true, FP, raise_run, q3]

end
end PyLean.DictSet.OdObj.Order
