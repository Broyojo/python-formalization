import PyLean.DictSet.OdOrder.Eq

/-!
The order of the keys of an `OrderedDict` after `update`, of its copy, and of the od that is made from what `__reduce__` gives
(Objects/odictobject.c, CPython 3.15.2), in the world of World.lean.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- The pairs of `ms` put into `l`, one after the other. -/
def putAll (C : Cfg κ) (l ms : List (Ob κ × Ob κ)) : List (Ob κ × Ob κ) := ms.foldl (fun l p => put C l p.1 p.2) l

/-- `d[k] = v` in the world. -/
theorem put_ok (F : Fine C) {s : S κ} {i : Nat} {l} (D : Od C s i l) (k v : Ob κ) :
    ∃ o nb kb, (world C).setItem (.od i) k v s = (.ok (), After s i o nb kb) ∧ s.nodes ≤ nb ∧ s.kids ≤ kb ∧ Od C (After s i o nb kb) i (put C l k v) :=
  setItem_ok (slot := 0) (fuel := s.nodes + 2) F D (by have := nodes_le D; omega) k v

theorem Slot.keeps {s s' : S κ} (h : Slot s s') (i : Nat) : Keeps C s s' i := ⟨fun _ _ _ D => h.od D, fun _ _ _ D => h.dct D⟩
theorem Stepped.keeps {s s' : S κ} {n : Nat} (h : Stepped C s s' n) (i : Nat) : Keeps C s s' i := ⟨fun j m _ D => h.od j m D, fun j m _ D => h.dct j m D⟩

/-! ### An iterator over pairs -/

/-- `it` gives the pairs `b`: it is over a list, or over the items of another od. -/
def Src (C : Cfg κ) (s : S κ) (i : Nat) (it : Ob κ) (b : List (Ob κ × Ob κ)) : Prop :=
  ∃ n, it = .it n ∧ n < s.nIts ∧ ((s.its n).seq = some (pairs b) ∨ ∃ j m, j ≠ i ∧ Od C s j m ∧ ItAt s n j ⟨true, true, false⟩ m b)

theorem Src.slot {s s' : S κ} {i : Nat} {it b} (h : Src C s i it b) (h' : Slot s s') : Src C s' i it b := by
  obtain ⟨n, rfl, hn, h⟩ := h
  have e := h'.its n (Nat.ne_of_lt hn)
  refine ⟨n, rfl, by rw [h'.nIts]; omega, ?_⟩
  rcases h with h | ⟨j, m, hj, D, h⟩
  · exact .inl (by rw [e]; exact h)
  · exact .inr ⟨j, m, hj, h'.od D, h.keep e (by rw [h'.obj]) (by rw [h'.obj])⟩

theorem Src.after {s : S κ} {i : Nat} {it b} (h : Src C s i it b) {o : ObjS κ} {nb kb : Nat} (h1 : s.nodes ≤ nb) (h2 : s.kids ≤ kb) :
    Src C (After s i o nb kb) i it b := by
  obtain ⟨n, rfl, hn, h⟩ := h
  refine ⟨n, rfl, hn, ?_⟩
  rcases h with h | ⟨j, m, hj, D, h⟩
  · exact .inl h
  · exact .inr ⟨j, m, hj, od_other D hj h1 h2, h.keep rfl (by rw [after_ne _ _ _ _ hj]) (by rw [after_ne _ _ _ _ hj])⟩

theorem list_step (s : S κ) {n : Nat} {l : List (Ob κ)} (h : (s.its n).seq = some l) :
    ∃ s', nextO C (.it n) s = (.ok l.head?, s') ∧ Stepped C s s' n ∧ (s'.its n).seq = some l.tail := by
  have e : nextO C (.it n) s = stepIt C n (s.its n) (s.its n).seq s := rfl
  rw [e, h]
  exact ⟨_, rfl, ⟨fun _ _ D => od_congr D rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _), fun _ _ D => dct_congr D rfl rfl (Nat.le_refl _),
    fun _ h => upd_ne _ _ h, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩, by simp⟩

theorem Src.next (F : Fine C) {s : S κ} {i : Nat} {it b} (h : Src C s i it b) :
    ∃ s' n, nextO C it s = (.ok (b.head?.map fun p => .pair p.1 p.2), s') ∧ Stepped C s s' n ∧ (b ≠ [] → Src C s' i it b.tail) := by
  obtain ⟨n, rfl, hn, h⟩ := h
  rcases h with h | ⟨j, m, hj, D, h⟩
  · obtain ⟨s', h1, h2, h3⟩ := list_step (C := C) s h
    refine ⟨s', n, by rw [h1]; simp [pairs, List.head?_map], h2, fun _ => ⟨n, rfl, by rw [h2.nIts]; exact hn, .inl (by rw [h3]; simp [pairs, List.map_tail])⟩⟩
  · obtain ⟨s', h1, h2, h3⟩ := next_ok F D h
    exact ⟨s', n, h1, h2, fun hb => ⟨n, rfl, by rw [h2.nIts]; exact hn, .inr ⟨j, m, hj, h2.od j m D, h3 hb⟩⟩⟩

/-- `iter(pair)` and three steps of it. -/
theorem unpack (s : S κ) (p v : Ob κ) : ∃ s1 s2 s3 s4, (world C).iter (.pair p v) s = (.ok (.it s.nIts), s1) ∧
    (world C).next (.it s.nIts) s1 = (.ok (some p), s2) ∧ (world C).next (.it s.nIts) s2 = (.ok (some v), s3) ∧
    (world C).next (.it s.nIts) s3 = (.ok none, s4) ∧ Slot s s4 := by
  obtain ⟨s1, h1, h2, h3⟩ := newIt_slot s { seq := some [p, v] }
  have run (s : S κ) (n : Nat) (l) (h : (s.its n).seq = some l) :
      nextO C (.it n) s = (.ok l.head?, { s with its := upd s.its n { s.its n with seq := some l.tail } }) := by
    have e : nextO C (.it n) s = stepIt C n (s.its n) (s.its n).seq s := rfl
    rw [e, h]; rfl
  refine ⟨s1, _, _, _, h1, run s1 _ [p, v] (by rw [h3]), run _ _ [v] (by simp), run _ _ [] (by simp), ⟨h2.obj, h2.objs, h2.nodes, h2.kids, h2.nIts, fun n hn => ?_⟩⟩
  simp only [upd_ne _ _ hn]
  exact h2.its n hn

/-- The loop of `mutablemapping_add_pairs`. -/
theorem pairs_loop (F : Fine C) {i : Nat} {it : Ob κ} : ∀ (b l : List (Ob κ × Ob κ)) (s : S κ) (n : Nat), Od C s i l → Src C s i it b →
    b.length < n → ∃ s', whileX (pairPass (world C) (.od i) it) n () s = (.ok (), s') ∧ Od C s' i (putAll C l b) ∧ Keeps C s s' i
  | b, l, s, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], l, s, n + 1, D, h, _ => by
    obtain ⟨s', n', h1, h2, _⟩ := h.next F
    have h1 : (world C).next it s = _ := h1
    refine ⟨s', ?_, h2.od i l D, h2.keeps i⟩
    simp only [whileX, pairPass, bind_run, h1, List.head?_nil, Option.map_none, pure_run]
  | (p, v) :: b, l, s, n + 1, D, h, hn => by
    obtain ⟨s0, n', h1, h2, h3⟩ := h.next F
    have h1 : (world C).next it s = _ := h1
    obtain ⟨s1, s2, s3, s4, u1, u2, u3, u4, u5⟩ := unpack (C := C) s0 p v
    obtain ⟨o, nb, kb, p1, p2, p3, p4⟩ := put_ok F (u5.od (h2.od i l D)) p v
    obtain ⟨s', q1, q2, q3⟩ := pairs_loop F b _ _ n p4 (((h3 (by simp)).slot u5).after p2 p3) (by simpa using hn)
    refine ⟨s', ?_, q2, (h2.keeps i).trans ((u5.keeps i).trans ((keeps_after _ _ _ p2 p3).trans q3))⟩
    simp only [whileX, pairPass, bind_run, h1, List.head?_cons, Option.map_some, u1, u2, u3, u4, Option.isSome_none, Bool.false_eq_true, ite_false,
      pure_run, p1, q1]

/-- `mutablemapping_add_pairs`. -/
theorem addPairs_ok (F : Fine C) {i fuel : Nat} {l b : List (Ob κ × Ob κ)} {s s1 : S κ} {x it : Ob κ} (D : Od C s i l)
    (h : (world C).iter x s = (.ok it, s1)) (h1 : Od C s1 i l) (h2 : Src C s1 i it b) (h3 : Keeps C s s1 i) (hn : b.length < fuel) :
    ∃ s', addPairsP (world C) fuel (.od i) x s = (.ok (), s') ∧ Od C s' i (putAll C l b) ∧ Keeps C s s' i := by
  obtain ⟨s', q1, q2, q3⟩ := pairs_loop F b l s1 fuel h1 h2 hn
  exact ⟨s', by simp only [addPairsP, bind_run, h, q1], q2, h3.trans q3⟩

omit [DecidableEq κ] in
theorem toList_ofList : ∀ l : List (Ob κ), (Ob.ofList l).toList = l
  | [] => rfl
  | a :: l => by simp [Ob.ofList, Ob.toList, toList_ofList l]

/-- A list of pairs. -/
theorem addList_ok (F : Fine C) {i fuel : Nat} {l b : List (Ob κ × Ob κ)} {s : S κ} (D : Od C s i l) (hn : b.length < fuel) :
    ∃ s', addPairsP (world C) fuel (.od i) (.lst (.ofList (pairs b))) s = (.ok (), s') ∧ Od C s' i (putAll C l b) ∧ Keeps C s s' i := by
  obtain ⟨s1, h1, h2, h3⟩ := newIt_slot s { seq := some (Ob.ofList (pairs b)).toList }
  exact addPairs_ok F D h1 (h2.od D) ⟨_, rfl, by rw [h2.nIts]; omega, .inl (by rw [h3]; exact congrArg some (toList_ofList _))⟩ (h2.keeps i) hn

/-! ### `keys()` of another od -/

theorem keys_loop (F : Fine C) {i j n0 : Nat} (hj : j ≠ i) {m} : ∀ (b l : List (Ob κ × Ob κ)) (s : S κ) (n : Nat), Od C s i l → Od C s j m →
    ItAt s n0 j ⟨true, false, false⟩ m b → b.length < n →
    ∃ s', whileX (keyPass (world C) (.od i) (.od j) (.it n0)) n () s = (.ok (), s') ∧ Od C s' i (putAll C l b) ∧ Keeps C s s' i
  | b, l, s, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], l, s, n + 1, D, D', h, _ => by
    obtain ⟨s', h1, h2, _⟩ := next_ok F D' h
    have h1 : (world C).next (.it n0) s = _ := h1
    refine ⟨s', ?_, h2.od i l D, h2.keeps i⟩
    simp only [whileX, keyPass, bind_run, h1, List.head?_nil, Option.map_none, pure_run]
  | (p, v) :: b, l, s, n + 1, D, D', h, hn => by
    obtain ⟨s0, h1, h2, h3⟩ := next_ok F D' h
    have h1 : (world C).next (.it n0) s = _ := h1
    have hm : (p, v) ∈ m := by obtain ⟨a, e, _⟩ := h; have : m = a ++ (p, v) :: b := e; rw [this]; simp
    have G := (get_ok F (h2.od j m D') p).1 p v hm (F.refl p)
    have G' : (world C).getItem (.od j) p s0 = (.ok v, s0) := by
      show (do match ← getD C j p with
        | some v => pure v
        | none => raise (keyErr (some p)) : M κ (Ob κ)) s0 = _
      simp only [bind_run, G, pure_run]
    obtain ⟨o, nb, kb, p1, p2, p3, p4⟩ := put_ok F (h2.od i l D) p v
    have I' : ItAt (After s0 i o nb kb) n0 j ⟨true, false, false⟩ m b :=
      (h3 (by simp)).keep rfl (by rw [after_ne _ _ _ _ hj]) (by rw [after_ne _ _ _ _ hj])
    obtain ⟨s', q1, q2, q3⟩ := keys_loop F hj b _ _ n p4 (od_other (h2.od j m D') hj p2 p3) I' (by simpa using hn)
    refine ⟨s', ?_, q2, (h2.keeps i).trans ((keeps_after _ _ _ p2 p3).trans q3)⟩
    simp only [whileX, keyPass, bind_run, h1, List.head?_cons, Option.map_some, given, Bool.false_eq_true, ite_false, G', p1, pure_run, q1]

/-- The keys of `ms` that are equal to none of `seen` and to none before them. -/
def newKeys (C : Cfg κ) : List (Ob κ) → List (Ob κ) → List (Ob κ)
  | _, [] => []
  | seen, k :: t => if seen.any fun a => C.e a k then newKeys C seen t else k :: newKeys C (seen ++ [k]) t

/-- The value of a key. -/
def valueIn (C : Cfg κ) (l : List (Ob κ × Ob κ)) (k : Ob κ) : Option (Ob κ) := (l.find? fun p => C.e p.1 k).map (·.2)

omit [DecidableEq κ] in
theorem put_keys (l : List (Ob κ × Ob κ)) (k v : Ob κ) : (put C l k v).map (·.1) =
    if (l.map (·.1)).any fun a => C.e a k then l.map (·.1) else l.map (·.1) ++ [k] := by
  have h : ((l.map (·.1)).any fun a => C.e a k) = l.any fun p => C.e p.1 k := by rw [List.any_map]; rfl
  rw [h, put]
  split
  · rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]; split <;> rfl
  · simp

omit [DecidableEq κ] in
theorem putAll_keys : ∀ ms l : List (Ob κ × Ob κ), (putAll C l ms).map (·.1) = l.map (·.1) ++ newKeys C (l.map (·.1)) (ms.map (·.1))
  | [], l => by simp [putAll, newKeys]
  | p :: ms, l => by
    have ih := putAll_keys ms (put C l p.1 p.2)
    rw [show putAll C l (p :: ms) = putAll C (put C l p.1 p.2) ms from rfl, ih, put_keys]
    simp only [List.map_cons, newKeys]
    split <;> simp

omit [DecidableEq κ] in
theorem put_value (F : Fine C) (l : List (Ob κ × Ob κ)) (k v k' : Ob κ) :
    valueIn C (put C l k v) k' = if C.e k k' then some v else valueIn C l k' := by
  have back {a : Ob κ} (h : C.e a k = true) : C.e a k' = C.e k k' := by
    cases h1 : C.e k k' with
    | true => exact F.trans _ _ _ h h1
    | false =>
      cases h2 : C.e a k' with
      | false => rfl
      | true => rw [F.trans _ _ _ (F.symm _ _ h) h2] at h1; cases h1
  unfold valueIn put
  split
  · rename_i ha
    induction l with
    | nil => simp at ha
    | cons p l ih =>
      simp only [List.map_cons, List.find?_cons]
      by_cases hp : C.e p.1 k = true
      · simp only [hp, ite_true, back hp]
        cases hk : C.e k k' with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          by_cases hl : (l.any fun p => C.e p.1 k) = true
          · simpa [hk] using ih hl
          · have : (l.map fun p => if C.e p.1 k then (p.1, v) else p) = l :=
              (List.map_congr_left fun q hq => by
                have hl' : ∀ a b, (a, b) ∈ l → C.e a k = false := by simpa using hl
                simp [hl' q.1 q.2 hq]).trans (List.map_id l)
            rw [this]
      · have hl : (l.any fun p => C.e p.1 k) = true := by simpa [hp] using ha
        have hp' : C.e p.1 k = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ite_false]
        cases h1 : C.e p.1 k' with
        | true =>
          have : C.e k k' = false := by
            cases h2 : C.e k k' with
            | false => rfl
            | true => exact absurd (F.trans _ _ _ h1 (F.symm _ _ h2)) hp
          simp [this]
        | false => simpa using ih hl
  · rename_i ha
    have ha : ∀ p ∈ l, C.e p.1 k = false := by simpa using ha
    rw [List.find?_append]
    cases h1 : l.find? (fun p => C.e p.1 k') with
    | none => cases h2 : C.e k k' <;> simp [h2]
    | some p =>
      have hp := List.find?_some h1
      have : C.e k k' = false := by
        cases h2 : C.e k k' with
        | false => rfl
        | true => have := ha p (List.mem_of_find?_eq_some h1); rw [F.trans _ _ _ hp (F.symm _ _ h2)] at this; cases this
      simp [this]

omit [DecidableEq κ] in
theorem putAll_value (F : Fine C) (k : Ob κ) : ∀ ms l : List (Ob κ × Ob κ), valueIn C (putAll C l ms) k = (valueIn C ms.reverse k).or (valueIn C l k)
  | [], l => by simp [putAll, valueIn]
  | p :: ms, l => by
    rw [show putAll C l (p :: ms) = putAll C (put C l p.1 p.2) ms from rfl, putAll_value F k ms, put_value F]
    simp only [valueIn, List.reverse_cons, List.find?_append, List.find?_cons, List.find?_nil]
    cases h1 : ms.reverse.find? (fun p => C.e p.1 k) with
    | some q => simp
    | none => cases h2 : C.e p.1 k <;> simp

/-- `od.update(other)` for an od in step with the pairs `l`, and an `other` that is a list of pairs `ms` (tuples of two), another od
in step with the pairs `ms`, or a `dict` of the items `ms`: it gives `None`, and the pairs of the od are `l'`, where

- the keys of `l'` are those of `l` in their order, the same objects, and then those keys of `ms` that are equal to none of them, in the
  order of `ms`, each at its first place there;
- the value of a key is that of the last pair of `ms` with an equal key, or else the one that it had.

`other` and all other ods and dicts have the pairs that they had. -/
def UpdateOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l ms : List (Ob κ × Ob κ)) (other : Ob κ) (fuel : Nat),
    Fine C → Od C s i l → ms.length < fuel →
    (other = .lst (.ofList (pairs ms)) ∨ ∃ j, j ≠ i ∧ other = .od j ∧ (Od C s j ms ∨ Dct C s j ms)) →
    ∃ s' l', updateP (world C) fuel (.od i) [other] none s = (.ok .none, s') ∧ Od C s' i l' ∧ Keeps C s s' i ∧
      l'.map (·.1) = l.map (·.1) ++ newKeys C (l.map (·.1)) (ms.map (·.1)) ∧
      ∀ k, valueIn C l' k = (valueIn C ms.reverse k).or (valueIn C l k)

theorem updateArg_ok (F : Fine C) {s : S κ} {i fuel : Nat} {l ms : List (Ob κ × Ob κ)} {other : Ob κ} (D : Od C s i l) (hn : ms.length < fuel)
    (h : other = .lst (.ofList (pairs ms)) ∨ ∃ j, j ≠ i ∧ other = .od j ∧ (Od C s j ms ∨ Dct C s j ms)) :
    ∃ s', updateArgP (world C) fuel (.od i) other s = (.ok (), s') ∧ Od C s' i (putAll C l ms) ∧ Keeps C s s' i := by
  rcases h with rfl | ⟨j, hj, rfl, D' | D'⟩
  · obtain ⟨s', h1, h2⟩ := addList_ok F D hn
    refine ⟨s', ?_, h2⟩
    have w1 : (world C).isAnyDictExact (.lst (.ofList (pairs ms))) s = false := rfl
    have w2 (name) : (world C).optAttr (.lst (.ofList (pairs ms))) name s = (.ok none, s) := rfl
    simp only [updateArgP, bind_run, read, w1, w2, Bool.false_eq_true, ite_false, h1]
  · obtain ⟨x, s1, g1, g2, g3, g4⟩ := iterNew_ok D' ⟨true, false, false⟩
    obtain ⟨s', h1, h2, h3⟩ := keys_loop F hj ms l s1 fuel (g3.od D) (g3.od D') g4 hn
    refine ⟨s', ?_, h2, (g3.keeps i).trans h3⟩
    have w1 : (world C).isAnyDictExact (.od j) s = false := by
      show (true && !(s.obj j).isOd) = false
      rw [D'.isOd]; rfl
    have w2 : (world C).optAttr (.od j) "keys" s = (.ok (some (.keysOf j)), s) := rfl
    have w3 : (world C).call0 (.keysOf j) s = (.ok (.view j false), s) := rfl
    have w4 : (world C).iter (.view j false) s = (.ok (.it s.nIts), s1) := by
      show (do match ← keysIterP (world0 C) (some (.od j)) with
        | some x => ofNew x
        | none => raise .fuel : M κ (Ob κ)) s = _
      simp only [keysIterP, bind_run, g1, pure_run, g2]
    simp only [updateArgP, bind_run, read, w1, w2, w3, w4, Bool.false_eq_true, ite_false, h1]
  · obtain ⟨s', h1, h2⟩ := addList_ok F D hn
    refine ⟨s', ?_, h2⟩
    have w1 : (world C).isAnyDictExact (.od j) s = true := by
      show (true && !(s.obj j).isOd) = true
      rw [D'.isOd]; rfl
    have w2 : (world C).dictItems (.od j) s = (.ok (.lst (.ofList (pairs ms))), s) := by
      show ((.ok (.lst (.ofList (pairs (live (s.obj j).d.ents)))), s) : Out (S κ) (Ob κ) (Ob κ)) = _
      rw [D'.items]
    simp only [updateArgP, bind_run, read, w1, w2, ite_true, h1]

theorem updateOrder_proven : UpdateOrder := by
  intro κ _ C s i l ms other fuel F D hn h
  obtain ⟨s', h1, h2, h3⟩ := updateArg_ok F D hn h
  refine ⟨s', _, ?_, h2, h3, putAll_keys ms l, fun k => putAll_value F k ms l⟩
  simp only [updateP, List.length_singleton, gt_iff_lt, Nat.lt_irrefl, ite_false, bind_run, pure_run, h1]
  rfl

end
end PyLean.DictSet.OdObj.Order
