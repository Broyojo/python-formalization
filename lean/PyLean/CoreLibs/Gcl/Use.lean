import PyLean.CoreLibs.Gcl.Proofs

/-! The laws leave one answer: a function that has the law gives what the mirror gives, for every argument and state. And: what the variables of a cleared generator are afterwards. -/

namespace PyLean.CoreLibs.Gcl
open PyLean.CoreLibs.Flp (Exc T cs)

variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O]
theorem list_det {l l' : List (Option O)} (n : l.length = l'.length) (h : ∀ j, j < l.length → l[j]? = l'[j]?) : l = l' := by
  apply List.ext_getElem?; intro j
  by_cases k : j < l.length
  · exact h j k
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem taken_det {r : IFr O} {o l l' : List (Option O)} (h : Taken r o l) (h' : Taken r o l') : l = l' :=
  list_det (h.1.trans h'.1.symm) fun j k => by
    have k' : j < l'.length := by rw [h'.1, ← h.1]; exact k
    by_cases c : j < r.sp.getD 0
    · rw [(h.2 j k).1 c, (h'.2 j k').1 c]
    · rw [(h.2 j k).2 (by omega), (h'.2 j k').2 (by omega)]
theorem lost_det {f : O} {s a b : St O S} (h : Lost f s a) (h' : Lost f s b) : a = b := h.trans h'.symm
theorem moved_det {W : World O S} {o f : O} {s a b : St O S} (h : Moved W o f s a) (h' : Moved W o f s b) : a = b := by
  obtain ⟨l, x, y⟩ := h; obtain ⟨l', x', y'⟩ := h'; rw [y, y', taken_det x x']
theorem split_first (P : O → Prop) : ∀ l : List O, (∀ f ∈ l, P f) ∨ ∃ l1 f l2, l = l1 ++ f :: l2 ∧ (∀ g ∈ l1, P g) ∧ ¬P f := by
  intro l; induction l with
  | nil => exact .inl fun _ h => nomatch h
  | cons f l ih =>
    exact (Classical.em (P f)).elim (fun h => ih.elim (fun a => .inl fun g hg => (List.mem_cons.1 hg).elim (fun e => e ▸ h) (a g)) fun ⟨l1, g, l2, e, a, b⟩ => .inr ⟨f :: l1, g, l2, by rw [e]; rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (a x), b⟩) fun h => .inr ⟨[], f, l, rfl, (fun _ h => nomatch h), h⟩
theorem linked_det {W : World O S} {o : O} {prev : List O} {s a b : St O S} (h : Linked W o prev s a) (h' : Linked W o prev s b) : a = b := by
  rcases split_first (fun p => Unshown W (s.ifr p)) prev with n | ⟨l1, p, l2, e, u, v⟩
  · rw [h.1 n, h'.1 n]
  · have x := h.2 l1 p l2 e u v; have x' := h'.2 l1 p l2 e u v
    generalize objectOf W p s = m at x x'
    obtain ⟨m, s1⟩ := m
    cases m with
    | ok c => rw [x.1 c s1 rfl, x'.1 c s1 rfl]
    | error c => rw [x.2 c s1 rfl, x'.2 c s1 rfl]
theorem cases_obj (s : St O S) (W : World O S) (f : O) : (∃ o, (s.ifr f).obj = some o ∧ W.shared s.out o = true) ∨ ∀ o, (s.ifr f).obj = some o → W.shared s.out o = false := by
  cases e : (s.ifr f).obj with
  | none => exact .inr fun _ h => nomatch h
  | some o => cases k : W.shared s.out o with
    | true => exact .inl ⟨o, rfl, k⟩
    | false => exact .inr fun o' h => by cases h; exact k
theorem cleared_det {W : World O S} {f : O} {s a b : St O S} (h : Cleared W f s a) (h' : Cleared W f s b) : a = b := by
  rcases cases_obj s W f with ⟨o, e, k⟩ | n
  · obtain ⟨l, x, y⟩ := h.1 o e k; obtain ⟨l', x', y'⟩ := h'.1 o e k; rw [y, y', taken_det x x']
  · exact (h.2 n).trans (h'.2 n).symm
theorem gone_det {W : World O S} {g : O} {s a b : St O S} (h : Gone W g s a) (h' : Gone W g s b) : a = b := by
  obtain ⟨x, y, z⟩ := h; obtain ⟨x', y', z'⟩ := h'; rw [z, z', cleared_det y y']
theorem answer_det {W : World O S} {g : O} {y : Send O × St O S} {a b : Ans O × St O S} (h : Answer W g y a) (h' : Answer W g y b) : a = b := by
  obtain ⟨y, s⟩ := y
  cases y with
  | ret v => rw [h.1 v rfl, h'.1 v rfl]
  | next v => rw [h.2.1 v rfl, h'.2.1 v rfl]
  | err e => cases e with
    | none => rw [h.2.2.1 rfl, h'.2.2.1 rfl]
    | some e => cases k : W.isExit e with
      | true => rw [(h.2.2.2 e rfl).1 k, (h'.2.2.2 e rfl).1 k]
      | false => rw [(h.2.2.2 e rfl).2 k, (h'.2.2.2 e rfl).2 k]
theorem closing_det {W : World O S} {g : O} {e : Option (Exc O)} {s : St O S} {a b : Ans O × St O S} (h : Closing W g e s a) (h' : Closing W g e s b) : a = b :=
  (Classical.em (Quick W g s)).elim (fun k => Prod.ext ((h.1 k).1.trans (h'.1 k).1.symm) (gone_det (h.1 k).2 (h'.1 k).2)) fun k => answer_det (h.2 k) (h'.2 k)
include q
theorem clearLocals_det (f : O) (s : St O S) : F.clearLocals f s = clearLocals_ f s := lost_det (q.clearLocals f s) (law.clearLocals f s)
theorem takeOwnership_det (W : World O S) (o f : O) (s : St O S) (n : W.data o ≠ f) : F.takeOwnership W o f s = takeOwnership_ W o f s := by
  obtain ⟨a, x, y⟩ := q.takeOwnership W o f s n; obtain ⟨b, x', y'⟩ := law.takeOwnership W o f s n
  cases moved_det x x'; exact linked_det y y'
theorem clearExceptCode_det (W : World O S) (f : O) (s : St O S) (n : ∀ o, W.data o ≠ f) : F.clearExceptCode W f s = clearExceptCode_ W f s := by
  have a := q.clearExceptCode W f s; have b := law.clearExceptCode W f s
  rcases cases_obj s W f with ⟨o, e, k⟩ | m
  · rw [a.1 o e k, takeOwnership_det q W o f _ (n o)]; exact (b.1 o e k).symm
  · exact (a.2 m).trans (b.2 m).symm
theorem clearFrame_det (W : World O S) (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) : F.clearFrame W g s = clearFrame_ W g s := gone_det (q.clearFrame W g s n) (law.clearFrame W g s n)
/-- gi_frame_state is one of the six values. -/
theorem genClear_det (W : World O S) (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) (k : (s.gens g).state ≤ 5) : F.genClear W g s = genClear_ W g s := by
  have a := q.genClear W g s n; have b := law.genClear W g s n
  have k : (s.gens g).state = 0 ∨ ((s.gens g).state = 1 ∨ (s.gens g).state = 2 ∨ (s.gens g).state = 3) ∨ (s.gens g).state = 4 ∨ (s.gens g).state = 5 := by omega
  rcases k with k | k | k | k
  · obtain ⟨x, y, z⟩ := a.2.2.2 k; obtain ⟨x', y', z'⟩ := b.2.2.2 k
    refine y.trans (Eq.trans ?_ y'.symm)
    cases c : W.coroutine (s.ifr (W.frameOf g)).code with
    | true => rw [gone_det (z.1 c) (z'.1 c)]
    | false => rw [gone_det (z.2 c) (z'.2 c)]
  · exact (a.2.2.1 k).trans (b.2.2.1 k).symm
  · exact (a.2.1 k).trans (b.2.1 k).symm
  · exact (a.1 k).trans (b.1 k).symm
theorem close_det (W : World O S) (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) (k : (s.gens g).state ≤ 5) : F.close W g s = close_ W g s := by
  have a := q.close W g s n; have b := law.close W g s n
  dsimp only at a b
  have k : (s.gens g).state = 0 ∨ ((s.gens g).state = 1 ∨ (s.gens g).state = 3) ∨ (s.gens g).state = 2 ∨ (s.gens g).state = 4 ∨ (s.gens g).state = 5 := by omega
  rcases k with k | k | k | k | k
  · obtain ⟨x, y, z⟩ := a.1 k; obtain ⟨x', y', z'⟩ := b.1 k
    exact y.trans ((congrArg _ (gone_det z z')).trans y'.symm)
  · exact closing_det (a.2.2.2.1 k) (b.2.2.2.1 k)
  · have a := a.2.2.2.2 k; have b := b.2.2.2.2 k
    generalize W.closeIter _ _ = c at a b
    obtain ⟨c, s1⟩ := c
    cases c with
    | ok u => exact closing_det (a.1 s1 rfl) (b.1 s1 rfl)
    | error e => exact closing_det (a.2 e s1 rfl) (b.2 e s1 rfl)
  · exact (a.2.2.1 k).trans (b.2.2.1 k).symm
  · exact (a.2.1 k).trans (b.2.1 k).symm
omit q

/-- The place i of a frame below stackpointer, NULL for one above it -/
def place (r : IFr O) (i : Nat) : Option O := if i < r.sp.getD 0 then r.fast.getD i none else none
/-- What the two cases mean for each variable. The frame object that someone holds has the whole frame of the generator afterwards, each place below stackpointer with what was in it (when its memory has room, as it has), the same stackpointer, f_locals and function, and no generator; a frame without such an object has nothing below stackpointer, and each reference that stood there has been given up. -/
theorem kept {W : World O S} {g o : O} {s s' : St O S} (h : Gone W g s s') (n : W.data o ≠ W.frameOf g) (p : s.prof ≠ some (W.frameOf g)) (e : (s.ifr (W.frameOf g)).obj = some o) (k : W.shared s.out o = true)
    (room : (s.ifr (W.frameOf g)).sp.getD 0 ≤ (s.ifr (W.data o)).fast.length) : let r := s.ifr (W.frameOf g); let r' := s'.ifr (s'.objs o).frame
    (∀ i, place r' i = place r i) ∧ r'.sp.getD 0 = r.sp.getD 0 ∧ r'.locals = r.locals ∧ r'.func = r.func ∧ r'.code = r.code ∧ r'.owner = 2 ∧ (s'.objs o).back = (s.objs o).back ∧ (s'.objs o).tracked = true ∧ (s'.ifr (W.frameOf g)).obj = none ∧ s'.dropped = s.dropped := by
  obtain ⟨s1, c, z⟩ := h
  have pa : passed (W.frameOf g) s = s := if_neg p
  rw [pa] at c
  obtain ⟨l, t, y⟩ := c.1 o e k
  have bf : ((s.onFrame (W.frameOf g) fun r => { r with obj := none, prev := [] }).ifr (W.frameOf g)) = { (s.ifr (W.frameOf g)) with obj := none, prev := [] } := frame_self ..
  have bd : ((s.onFrame (W.frameOf g) fun r => { r with obj := none, prev := [] }).ifr (W.data o)) = s.ifr (W.data o) := frame_ne _ n _
  rw [bf, bd] at t; rw [bf] at y
  have ob : (s'.objs o) = ⟨W.data o, (s.objs o).back, true⟩ := by rw [z, y]; simp [St.onGen, St.onObj, St.onFrame]
  have fr : s'.ifr (W.data o) = held W { (s.ifr (W.frameOf g)) with obj := none, prev := [] } l := by rw [z, y]; simp [St.onGen, St.onObj, St.onFrame]
  have fg : s'.ifr (W.frameOf g) = { (s.ifr (W.frameOf g)) with obj := none, prev := [] } := by rw [z, y]; simp [St.onGen, St.onObj, St.onFrame, Ne.symm n]
  dsimp only
  rw [ob, fg]; simp only [fr]
  refine ⟨fun i => ?_, rfl, rfl, rfl, rfl, rfl, trivial, trivial, trivial, by rw [z, y]; rfl⟩
  unfold place held; simp only [Option.getD_some]
  by_cases c : i < (s.ifr (W.frameOf g)).sp.getD 0
  · rw [if_pos c, if_pos c, List.getD_eq_getElem?_getD, (t.2 i (by rw [t.1]; omega)).1 c]; rfl
  · rw [if_neg c, if_neg c]
theorem lost {W : World O S} {g : O} {s s' : St O S} (h : Gone W g s s') (n : ∀ o, (s.ifr (W.frameOf g)).obj = some o → W.shared s.out o = false) : let r' := s'.ifr (W.frameOf g)
    (∀ i, place r' i = none) ∧ r'.locals = none ∧ r'.func = none ∧ r'.obj = none ∧ r'.code = (s.ifr (W.frameOf g)).code ∧ r'.fast = (s.ifr (W.frameOf g)).fast ∧
    ∀ i v, place (s.ifr (W.frameOf g)) i = some v → v ∈ s'.dropped := by
  obtain ⟨s1, c, z⟩ := h
  have pi : (passed (W.frameOf g) s).ifr = s.ifr := by unfold passed; split <;> rfl
  have po : (passed (W.frameOf g) s).out = s.out := by unfold passed; split <;> rfl
  have y := c.2 (by rw [pi, po]; exact n)
  have fg : s'.ifr (W.frameOf g) = { (s.ifr (W.frameOf g)) with obj := none, prev := [], sp := some 0, locals := none, func := none } := by
    rw [z, y]; show ((_ : St O S).ifr _) = _; rw [St.onGen]; simp only [frame_self, pi]
  dsimp only; rw [fg]
  refine ⟨fun i => if_neg (Nat.not_lt_zero i), rfl, rfl, rfl, rfl, rfl, fun i v h => ?_⟩
  have m : v ∈ refs (s.ifr (W.frameOf g)) := by
    unfold place at h; split at h
    · next c =>
      rw [List.getD_eq_getElem?_getD] at h
      refine List.mem_append_left _ (List.mem_filterMap.2 ⟨some v, List.mem_reverse.2 (List.mem_iff_getElem?.2 ⟨i, ?_⟩), rfl⟩)
      rw [List.getElem?_take_of_lt c]
      cases k : (s.ifr (W.frameOf g)).fast[i]? with
      | none => rw [k] at h; cases h
      | some x => rw [k] at h; exact congrArg some h
    · cases h
  rw [z, y]; show v ∈ _ ++ refs ((passed (W.frameOf g) s).ifr (W.frameOf g)) ++ _
  rw [pi]; exact List.mem_append_left _ (List.mem_append_right _ m)
end PyLean.CoreLibs.Gcl
