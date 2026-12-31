import PyLean.CoreLibs.Hamt.Node

/-! The bits of a hash and of a bitmap, and lists that belong to the bits that are set -/

namespace PyLean.CoreLibs.Hamt

variable {O E S α β : Type}

/-- Two hashes have the same lowest s bits. -/
def Agree (s : Nat) (a b : H32) : Prop := ∀ i, i < s → a.getLsbD i = b.getLsbD i
theorem Agree.refl {s a} : Agree s a a := fun _ _ => rfl
theorem Agree.symm {s a b} (h : Agree s a b) : Agree s b a := fun i l => (h i l).symm
theorem Agree.trans {s a b c} (h : Agree s a b) (g : Agree s b c) : Agree s a c := fun i l => (h i l).trans (g i l)
theorem Agree.less {s t a b} (h : Agree t a b) (l : s ≤ t) : Agree s a b := fun i q => h i (Nat.lt_of_lt_of_le q l)
theorem Agree.eq {s a b} (h : Agree s a b) (l : 32 ≤ s) : a = b := BitVec.eq_of_getLsbD_eq fun i q => h i (Nat.lt_of_lt_of_le q l)

theorem mask_lt {h s} : mask_ h s < 32 := by
  unfold mask_; rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem five : ∀ i : Fin 5, (0x01f#32).getLsbD i.val = true := by decide
theorem mask_bit {h : H32} {s i} (l : i < 5) : (mask_ h s).testBit i = h.getLsbD (s + i) := by
  have : (mask_ h s).testBit i = ((h >>> s) &&& 0x01f#32).getLsbD i := rfl
  rw [this, BitVec.getLsbD_and, five ⟨i, l⟩, BitVec.getLsbD_ushiftRight, Bool.and_true]
theorem agree_more {s a b} (h : Agree s a b) (g : mask_ a s = mask_ b s) : Agree (s + 5) a b := by
  intro i l
  by_cases q : i < s
  · exact h i q
  · have := mask_bit (h := a) (s := s) (i := i - s) (by omega)
    have t := mask_bit (h := b) (s := s) (i := i - s) (by omega)
    rw [g, t, show s + (i - s) = i by omega] at this; exact this.symm
theorem agree_mask {s a b} (h : Agree (s + 5) a b) : mask_ a s = mask_ b s := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases l : i < 5
  · rw [mask_bit l, mask_bit l]; exact h _ (by omega)
  · have big : ∀ {h : H32}, mask_ h s < 2 ^ i := fun {h} => Nat.lt_of_lt_of_le (mask_lt (h := h) (s := s)) (Nat.pow_le_pow_right (n := 2) (i := 5) (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow big, Nat.testBit_lt_two_pow big]
/-- Only two bits are left at the last level. -/
theorem mask_top {h : H32} : mask_ h 30 < 4 := by
  unfold mask_; rw [BitVec.toNat_and]
  refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := h.isLt; omega

/-- The bits that are set, in order -/
def bits (bm : H32) : List Nat := (List.range 32).filter fun i => bm.getLsbD i
def low (bm : H32) (m : Nat) : List Nat := (List.range m).filter fun i => bm.getLsbD i
def high (bm : H32) (m : Nat) : List Nat := (List.range' (m + 1) (31 - m)).filter fun i => bm.getLsbD i
theorem popcount_bits {bm} : popcount bm = (bits bm).length := rfl
theorem range_at {m} (h : m < 32) : List.range 32 = List.range m ++ m :: List.range' (m + 1) (31 - m) := by
  rw [List.range_eq_range', List.range_eq_range']
  have : 32 = m + ((31 - m) + 1) := by omega
  conv => lhs; rw [this]
  rw [← List.range'_append (s := 0) (m := m), List.range'_succ]; simp
theorem bits_at {bm : H32} {m} (h : m < 32) : bits bm = low bm m ++ (if bm.getLsbD m = true then m :: high bm m else high bm m) := by
  unfold bits; rw [range_at h, List.filter_append, List.filter_cons]; rfl
theorem low_lt {bm m i} (h : i ∈ low bm m) : i < m := List.mem_range.1 (List.mem_filter.1 h).1
theorem high_gt {bm m i} (h : i ∈ high bm m) : m < i := by
  have := (List.mem_range'_1.1 (List.mem_filter.1 h).1).1; omega
theorem bits_mem {bm : H32} {i} (h : i ∈ bits bm) : i < 32 ∧ bm.getLsbD i = true := ⟨List.mem_range.1 (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
theorem one_bit {m i} (h : m < 32) : (1#32 <<< m).getLsbD i = decide (i = m) := by
  have a : ∀ m i : Fin 32, (1#32 <<< m.val).getLsbD i.val = decide (i.val = m.val) := by decide +kernel
  by_cases l : i < 32
  · exact a ⟨m, h⟩ ⟨i, l⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; exact (decide_eq_false (by omega)).symm
theorem below_bit {m i} (h : m < 32) (l : i < 32) : ((1#32 <<< m) - 1#32).getLsbD i = decide (i < m) := by
  have a : ∀ m i : Fin 32, ((1#32 <<< m.val) - 1#32).getLsbD i.val = decide (i.val < m.val) := by decide +kernel
  exact a ⟨m, h⟩ ⟨i, l⟩
theorem filter_same {l : List Nat} {p q : Nat → Bool} (h : ∀ i ∈ l, p i = q i) : l.filter p = l.filter q := List.filter_congr h
theorem index_low {bm m} (h : m < 32) : bitindex_ bm (1#32 <<< m) = (low bm m).length := by
  unfold bitindex_; rw [popcount_bits, bits_at h]
  have a : (bm &&& (1#32 <<< m - 1#32)).getLsbD m = false := by rw [BitVec.getLsbD_and, below_bit h h]; simp
  have b : high (bm &&& (1#32 <<< m - 1#32)) m = [] := by
    refine List.filter_eq_nil_iff.2 fun i q => ?_
    have := List.mem_range'_1.1 q
    rw [BitVec.getLsbD_and, below_bit h (by omega)]; simp; omega
  have c : low (bm &&& (1#32 <<< m - 1#32)) m = low bm m := filter_same fun i q => by
    have := List.mem_range.1 q
    rw [BitVec.getLsbD_and, below_bit h (by omega)]; simp [this]
  rw [a, b, c]; simp
theorem has_bit {bm : H32} {m} (h : m < 32) : bm &&& (1#32 <<< m) = 0#32 ↔ bm.getLsbD m = false := by
  constructor
  · intro e; have := congrArg (·.getLsbD m) e
    simpa [BitVec.getLsbD_and, one_bit h] using this
  · intro e; apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and, one_bit h, BitVec.getLsbD_zero]
    by_cases q : i = m
    · subst q; simp [e]
    · simp [q]
theorem or_bits {bm : H32} {m} (h : m < 32) : bits (bm ||| (1#32 <<< m)) = low bm m ++ m :: high bm m := by
  rw [bits_at h, ite_eq_left (by rw [BitVec.getLsbD_or, one_bit h]; simp)]
  congr 1
  · exact filter_same fun i q => by have := List.mem_range.1 q; rw [BitVec.getLsbD_or, one_bit h, decide_eq_false (by omega), Bool.or_false]
  · congr 1; exact filter_same fun i q => by have := List.mem_range'_1.1 q; rw [BitVec.getLsbD_or, one_bit h, decide_eq_false (by omega), Bool.or_false]
theorem not_bits {bm : H32} {m} (h : m < 32) : bits (bm &&& ~~~(1#32 <<< m)) = low bm m ++ high bm m := by
  have e : ∀ i, i < 32 → (bm &&& ~~~(1#32 <<< m)).getLsbD i = (bm.getLsbD i && !decide (i = m)) := fun i l => by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, one_bit h]; simp [l]
  rw [bits_at h, ite_eq_right (by rw [e m h]; simp)]
  congr 1
  · exact filter_same fun i q => by have := List.mem_range.1 q; rw [e i (by omega), decide_eq_false (by omega)]; simp
  · exact filter_same fun i q => by have := List.mem_range'_1.1 q; rw [e i (by omega), decide_eq_false (by omega)]; simp

theorem index_pos {bm hash : H32} {s} : bitindex_ bm (bitpos_ hash s) = (low bm (mask_ hash s)).length := by unfold bitpos_; exact index_low mask_lt
theorem has_pos {bm hash : H32} {s} : bm &&& bitpos_ hash s = 0#32 ↔ bm.getLsbD (mask_ hash s) = false := by unfold bitpos_; exact has_bit mask_lt
theorem or_pos {bm hash : H32} {s} : bits (bm ||| bitpos_ hash s) = low bm (mask_ hash s) ++ mask_ hash s :: high bm (mask_ hash s) := by unfold bitpos_; exact or_bits mask_lt
theorem not_pos {bm hash : H32} {s} : bits (bm &&& ~~~bitpos_ hash s) = low bm (mask_ hash s) ++ high bm (mask_ hash s) := by unfold bitpos_; exact not_bits mask_lt

/-- The things of a list have the property for the numbers of another list, one for one. -/
def All2 (P : Nat → α → Prop) : List Nat → List α → Prop
  | [], [] => True
  | i :: is, x :: l => P i x ∧ All2 P is l
  | _, _ => False
theorem all2_app {P : Nat → α → Prop} : ∀ {A B : List Nat} {C D : List α}, A.length = C.length → (All2 P (A ++ B) (C ++ D) ↔ All2 P A C ∧ All2 P B D)
  | [], B, [], D, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | i :: A, B, x :: C, D, l => by
    show P i x ∧ All2 P (A ++ B) (C ++ D) ↔ (P i x ∧ All2 P A C) ∧ All2 P B D
    rw [all2_app (Nat.succ.inj l), and_assoc]
theorem all2_length {P : Nat → α → Prop} : ∀ {A : List Nat} {C : List α}, All2 P A C → A.length = C.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (all2_length h.2)
theorem all2_split {P : Nat → α → Prop} : ∀ {A B : List Nat} {l : List α}, All2 P (A ++ B) l → ∃ C D, l = C ++ D ∧ A.length = C.length ∧ All2 P A C ∧ All2 P B D
  | [], _, l, h => ⟨[], l, rfl, rfl, trivial, h⟩
  | _ :: _, _, _ :: _, h => by
    obtain ⟨C, D, e, l, a, b⟩ := all2_split h.2
    exact ⟨_ :: C, D, congrArg _ e, congrArg (· + 1) l, ⟨h.1, a⟩, b⟩
theorem all2_cut {P : Nat → α → Prop} {A B : List Nat} {m} {l : List α} (h : All2 P (A ++ m :: B) l) : ∃ C x D, l = C ++ x :: D ∧ A.length = C.length ∧ All2 P A C ∧ P m x ∧ All2 P B D := by
  obtain ⟨C, D, e, q, a, b⟩ := all2_split h
  match D, b with
  | x :: D, b => exact ⟨C, x, D, e, q, a, b.1, b.2⟩
theorem all2_mem {P : Nat → α → Prop} {x : α} : ∀ {A : List Nat} {l : List α}, All2 P A l → x ∈ l → ∃ i, i ∈ A ∧ P i x
  | [], [], _, q => by cases q
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, h, q => by
    rcases List.mem_cons.1 q with q | q
    · subst q; exact ⟨_, .head _, h.1⟩
    · obtain ⟨i, a, b⟩ := all2_mem h.2 q; exact ⟨i, .tail _ a, b⟩
theorem all2_imp {P Q : Nat → α → Prop} : ∀ {A : List Nat} {l : List α}, (∀ i x, i ∈ A → P i x → Q i x) → All2 P A l → All2 Q A l
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, f, h => ⟨f _ _ (.head _) h.1, all2_imp (fun i x q => f i x (.tail _ q)) h.2⟩
theorem cut_get {C D : List α} {x : α} {n} (h : n = C.length) : (C ++ x :: D)[n]? = some x := by subst h; simp
theorem cut_set {C D : List α} {x y : α} {n} (h : n = C.length) : (C ++ x :: D).set n y = C ++ y :: D := by subst h; simp
theorem cut_take {C D : List α} {n} (h : n = C.length) : (C ++ D).take n = C := by subst h; simp
theorem cut_drop {C D : List α} {n} (h : n = C.length) : (C ++ D).drop n = D := by subst h; simp
theorem cut_drop1 {C D : List α} {x : α} {n} (h : n = C.length) : (C ++ x :: D).drop (n + 1) = D := by subst h; simp
/-- The bits of the last level are few. -/
theorem few_bits {bm : H32} (h : ∀ i ∈ bits bm, i < 4) : (bits bm).length ≤ 4 := by
  have : bits bm = (List.range 4).filter fun i => bm.getLsbD i := by
    unfold bits; rw [show List.range 32 = List.range 4 ++ List.range' 4 28 by decide, List.filter_append]
    rw [show (List.range' 4 28).filter (fun i => bm.getLsbD i) = [] from List.filter_eq_nil_iff.2 fun i q g => by
      have a := List.mem_range'_1.1 q
      have := h i (List.mem_filter.2 ⟨List.mem_range.2 (by omega), g⟩); omega]
    exact List.append_nil _
  rw [this]; exact Nat.le_trans (List.length_filter_le _ _) (by decide)
end PyLean.CoreLibs.Hamt
