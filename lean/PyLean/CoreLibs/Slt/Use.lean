import PyLean.CoreLibs.Slt.Proofs

/-! The laws leave one answer. And two things that follow: which slots were seen, and what a plain array gives. -/

namespace PyLean.CoreLibs.Slt
open PyLean.CoreLibs.Flp (Exc T cs)

variable {F : Fns} (q : Law F) {O S : Type}
include q in
theorem kindName_det (k : Kind) : F.kindName k = kindName_ k := by obtain ⟨a, b, c, d⟩ := q.kindName; cases k <;> assumption
include q in
theorem init_det (it : It) (slots : Nat) (kind : Rk) (sk : Sk) (a : it.states.length = 5) (b : it.seen.length = 4) : F.init it slots kind sk = init_ it slots kind sk := (q.init it slots kind sk a b).trans (law.init it slots kind sk a b).symm
include q in
theorem initSlots_det (it : It) (slots : Nat) (kind : Rk) (a : it.states.length = 5) (b : it.seen.length = 4) : F.initSlots it slots kind = initSlots_ it slots kind := (q.initSlots it slots kind a b).trans (law.initSlots it slots kind a b).symm
include q in
theorem initLegacy_det (it : It) (slots : Nat) (kind : Rk) (a : it.states.length = 5) (b : it.seen.length = 4) : F.initLegacy it slots kind = initLegacy_ it slots kind := (q.initLegacy it slots kind a b).trans (law.initLegacy it slots kind a b).symm
include q in
theorem rewind_det (it : It) (slots : Nat) : F.rewind it slots = rewind_ it slots := q.rewind it slots
include q in
theorem seenIndex_det (id : Nat) (h : id < 65536) : F.seenIndex id = seenIndex_ id := by have := q.seenIndex id h; unfold seenIndex_; omega
include q in
theorem seenMask_det (id : Nat) (h : id < 65536) : F.seenMask id = seenMask_ id := by
  obtain ⟨k, a, b, c, d⟩ := q.seenMask id h; unfold seenMask_; rw [b, Nat.one_shiftLeft, show k = id % 32 by omega]
include q in
theorem sawSlot_det (it : It) (id : Nat) (h : id < 65536) : F.sawSlot it id = sawSlot_ it id := Bool.eq_iff_iff.2 ((q.sawSlot it id h).trans (law.sawSlot it id h).symm)
include q in
theorem advance_det (it : It) : F.advance it = advance_ it := (q.advance it).trans (law.advance it).symm

theorem marked_det {it a b : It} (la : a.seen.length = it.seen.length) (lb : b.seen.length = it.seen.length) (ea : a = { it with seen := a.seen }) (eb : b = { it with seen := b.seen }) (ha : Marked it a) (hb : Marked it b) : a = b := by
  have : a.seen = b.seen := by
    apply List.ext_getElem?; intro i
    by_cases h : i < it.seen.length
    · have x := fun k => Bool.eq_iff_iff.2 ((ha i k).trans (hb i k).symm)
      have y := Nat.eq_of_testBit_eq x
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at y
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at y ⊢
      exact congrArg some y
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [ea, eb, this]
theorem warned_det {W : World O S} {P : Prop} {l : Nat} {t : T} {s : S} {y y' : Except (Exc O) It × S} {A B : S → Prop} (h : Warned W P l t s y A) (h' : Warned W P l t s y' B) (k : ∀ s, A s → B s → y = y') : y = y' := by
  rcases Classical.em P with p | p
  · cases e : W.warn "DeprecationWarning" l t s with
    | mk o s' => cases o with
      | some x => rw [(h.1 p).1 x s' e, (h'.1 p).1 x s' e]
      | none => exact k s' ((h.1 p).2 s' e) ((h'.1 p).2 s' e)
  · exact k s (h.2 p) (h'.2 p)
theorem first_det {W : World O S} {it : It} {s : S} {y y' : Except (Exc O) It × S} (h : First W it s y) (h' : First W it s y') : y = y' := by
  rcases Classical.em (Unstatic it) with a | a
  · rw [h.1 a, h'.1 a]
  rcases Classical.em (Null it ∧ nullHandling it.id = .reject) with b | b
  · rw [h.2.1 a b.1 b.2, h'.2.1 a b.1 b.2]
  refine warned_det (h.2.2 a b) (h'.2.2 a b) fun s x x' => ?_
  rcases Classical.em (Seen it it.id ∧ dupHandling it.id = .reject) with c | c
  · rw [x.1 c.1 c.2, x'.1 c.1 c.2]
  refine warned_det (x.2 c) (x'.2 c) fun s ⟨i, e, a, b, c⟩ ⟨i', e', a', b', c'⟩ => ?_
  rw [e, e', marked_det b b' a a' c c']
include q in
theorem handleFirst_det (W : World O S) (it : It) (s : S) (a : it.seen.length = 4) (b : it.id < 111) : F.handleFirst W it s = handleFirst_ W it s := first_det (q.handleFirst W it s a b) (law.handleFirst W it s a b)

theorem known_lt (k : Rk) (n : Nat) (h : k.known n ≠ 0xffff) : k.known n < 111 := by
  by_cases c : n < 111
  · have : ∀ n < 111, Rk.known .type n ≠ 0xffff → Rk.known .type n < 111 := by decide +kernel
    have : ∀ n < 111, Rk.known .mod n ≠ 0xffff → Rk.known .mod n < 111 := by decide +kernel
    cases k <;> simp_all
  · refine absurd ?_ h
    have a : resolveTypeT.length = 111 := by decide +kernel
    have b : resolveModT.length = 111 := by decide +kernel
    cases k <;> simp only [Rk.known, resolveType, resolveMod] <;> rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] <;> rfl
/-- The way depends on the first visits of the slots with a number below 111 alone. -/
theorem next_congr {W : World O S} {f g : It → S → Except (Exc O) It × S} (e : ∀ it s, it.seen.length = 4 → it.id < 111 → f it s = g it s) {it : It} {s : S} {r : Ret O} {s' : S} (h : Next W f it s r s') : it.seen.length = 4 → Next W g it s r s' := by
  induction h with
  | theEnd a b => exact fun _ => .theEnd a b
  | back a b _ ih => exact fun l => .back a b (ih l)
  | skip a x b c _ ih => exact fun l => .skip a x b c (ih (by rw [x]; exact l))
  | unknown a x b c => exact fun _ => .unknown a x b c
  | badEnd a x b c => exact fun _ => .badEnd a x b c
  | arrayEnd a x b c _ ih => exact fun l => .arrayEnd a x b c (ih (by rw [x]; exact l))
  | noArray a x b c _ ih => exact fun l => .noArray a x b c (ih (by rw [x]; exact l))
  | unstatic a x b c d e f => exact fun _ => .unstatic a x b c d e f
  | deep a x b c d e => exact fun _ => .deep a x b c d e
  | enter a x b c d e _ ih => exact fun l => .enter a x b c d e (ih (by rw [x]; exact l))
  | refused a x b c d k m => exact fun l => .refused a x b c d k (by rw [← e _ _ (by rw [x]; exact l) (by rw [x] at b ⊢; exact known_lt _ _ b)]; exact m)
  | seen a x b c d k m => exact fun l => .seen a x b c d k (by rw [← e _ _ (by rw [x]; exact l) (by rw [x] at b ⊢; exact known_lt _ _ b)]; exact m)
  | again a x b c d k => exact fun _ => .again a x b c d k
theorem loop_mono {W : World O S} {y : Ret O × S} : ∀ {n m : Nat} {it : It} {s : S}, loop_ W n it s = some y → n ≤ m → loop_ W m it s = some y := by
  intro n; induction n with
  | zero => intro m it s h; cases h
  | succ n ih =>
    intro m it s h l
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [loop_] at h ⊢
    generalize round_ W it s = o at h ⊢
    obtain ⟨o, t⟩ := o
    cases o with
    | ret r => exact h
    | again i => exact ih h (by omega)
include q in
/-- Any two answers, however many rounds are allowed, are the same one. -/
theorem next_det (W : World O S) (it : It) (s : S) (l : it.seen.length = 4) (n m : Nat) (y y' : Ret O × S) (h : F.next W n it s = some y) (h' : next_ W m it s = some y') : y = y' := by
  obtain ⟨r, t⟩ := y
  have a := next_congr (fun i s a b => handleFirst_det q W i s a b) ((q.next W it s r t).1 ⟨n, h⟩) l
  obtain ⟨k, a⟩ := (law.next W it s r t).2 a
  exact Option.some.inj ((loop_mono a (Nat.le_max_left k m)).symm.trans (loop_mono h' (Nat.le_max_right k m)))

/-- After the first visit of a slot, _PySlotIterator_SawSlot() says yes for it and for those that it said yes for before. -/
theorem saw_after {it it' : It} (h : Marked it it') (id : Nat) : Seen it' id ↔ Seen it id ∨ id = it.id := (h (id / 32) (id % 32)).trans (or_congr .rfl ⟨fun a => by omega, fun a => by rw [a]; exact ⟨rfl, rfl⟩⟩)
end PyLean.CoreLibs.Slt

namespace PyLean.CoreLibs.Slt
/-- What the tables say of the slots of a module: only Py_mod_exec and Py_mod_abi may come twice; NULL is refused but for the three numbers and, with a warning, Py_mod_create; only Py_mod_methods must be static. -/
theorem module_slots : ∀ id : Nat, id < 111 → (resolveMod id = id ∧ id ≠ 0 ∧ ¬Nested id) →
    (dupHandling id = .allow ↔ id = 85 ∨ id = 109) ∧ (dupHandling id ≠ .deprecated) ∧
    (nullHandling id = .allow ↔ id = 86 ∨ id = 87 ∨ id = 102) ∧ (nullHandling id = .deprecated ↔ id = 84) ∧ (mustBeStatic id = true ↔ id = 103) := by decide +kernel
/-- The slots with a pointer or a function that may be NULL without a warning: Py_tp_doc, Py_tp_token, Py_slot_subslots, Py_tp_slots, Py_mod_slots -/
theorem null_free : ∀ id : Nat, id < 111 → ((nullHandling id = .allow ∧ (dtype id = .ptr ∨ dtype id = .func)) ↔ id = 56 ∨ id = 83 ∨ id = 92 ∨ id = 93 ∨ id = 94) := by decide +kernel
end PyLean.CoreLibs.Slt
