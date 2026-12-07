import PyLean.Binary64.B2dGap

/-!
`B2dSpec` with the hypothesis it needs: the three limbs `b2d` reads (dtoa.c:925-958) are below `2^32`,
as a `ULong` is in C. `B2dGap.b2dSpec_wide_limbs_refuted` shows the original statement is false without
it. The `a.val ≠ 0` hypothesis of `B2dSpec` is not needed, so it is dropped (a stronger statement).
`hi0bits_spec` is the upper bound `y < 2^(32 - hi0bits y)` that all three branches of `b2d` use.
-/

namespace PyLean.Binary64

open PyLean PyLean.Binary64 PyLean.Binary64.Bigint

theorem hi_mask_bits : ∀ j < 33, ∀ n < 32, j ≤ n → (2 ^ 32 - 2 ^ j).testBit n = true := by
  decide +kernel

theorem hi_mask_low : ∀ j < 33, ∀ n < 32, n < j → (2 ^ 32 - 2 ^ j).testBit n = false := by
  decide +kernel

theorem and_hi (j v : Nat) (hj : j ≤ 32) (hv : v < 2 ^ 32) (h : v &&& (2 ^ 32 - 2 ^ j) = 0) :
    v < 2 ^ j := by
  apply Classical.byContradiction
  intro hn
  have hv0 : v ≠ 0 := by
    intro h0; subst h0; exact hn (Nat.two_pow_pos j)
  have h1 : j ≤ v.log2 := (Nat.le_log2 hv0).mpr (by omega)
  have h2 : v.log2 < 32 := (Nat.log2_lt hv0).mpr hv
  have h3 := congrArg (fun x => x.testBit v.log2) h
  simp only [Nat.testBit_and, Nat.testBit_log2 hv0, hi_mask_bits j (by omega) _ h2 h1] at h3
  simp at h3

theorem hiStep_k (mask s : Nat) (st : Nat × Nat) : (hiStep mask s st).1 ≤ st.1 + s := by
  unfold hiStep; split <;> simp

theorem hiStep_spec (s : Nat) (hs : s = 2 ∨ s = 4 ∨ s = 8 ∨ s = 16) (mask : Nat)
    (hm : mask = 2 ^ 32 - 2 ^ (32 - s)) (y k v : Nat) (hv : v < 2 ^ 32) (hy : y * 2 ^ k = v)
    (hlow : v = 0 ∨ 2 ^ (32 - 2 * s) ≤ v) :
    (hiStep mask s (k, v)).2 < 2 ^ 32 ∧ y * 2 ^ (hiStep mask s (k, v)).1 = (hiStep mask s (k, v)).2 ∧
      ((hiStep mask s (k, v)).2 = 0 ∨ 2 ^ (32 - s) ≤ (hiStep mask s (k, v)).2) := by
  unfold hiStep
  by_cases h : (v &&& mask == 0) = true
  · simp only [h, ↓reduceIte]
    have h0 : v &&& mask = 0 := by simpa using h
    have hlt : v < 2 ^ (32 - s) := and_hi (32 - s) v (by omega) hv (hm ▸ h0)
    have e1 : y * 2 ^ (k + s) = v * 2 ^ s := by
      rw [Nat.pow_add, ← hy]; grind
    unfold shl32
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at hlt hlow ⊢ <;>
      refine ⟨by omega, ?_, by omega⟩ <;> rw [e1] <;> omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have h0 : ¬ v &&& mask = 0 := by simpa using h
    refine ⟨hv, hy, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hv0 : v ≠ 0 := by omega
    have : v < 2 ^ (32 - s) := by omega
    exact h0 (by
      have : v &&& mask = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hi : 32 - s ≤ i
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hi))]; simp
        · have hi32 : i < 32 := by omega
          have : mask.testBit i = false := by
            subst hm
            exact hi_mask_low (32 - s) (by omega) i hi32 (by omega)
          simp [this]
      exact this)

theorem lt_pow_of_mul (y k m : Nat) (hk : k ≤ m) (h : y * 2 ^ k < 2 ^ m) : y < 2 ^ (m - k) := by
  have e : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem ge_of_mul_pow (y k m : Nat) (hk : k ≤ m) (h : 2 ^ m ≤ y * 2 ^ k) : 2 ^ (m - k) ≤ y := by
  apply Classical.byContradiction
  intro hn
  have : y * 2 ^ k < 2 ^ m := by
    rw [show m = (m - k) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
  omega

theorem and_bit31 (v : Nat) (hv : v < 2 ^ 32) (h : v &&& 0x80000000 ≠ 0) : 2 ^ 31 ≤ v := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 31
  · have : (0x80000000 : Nat).testBit i = false :=
      (by decide +kernel : ∀ i < 31, (0x80000000 : Nat).testBit i = false) i hi
    simp [this]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (by omega : 31 ≤ i)))]
    simp

theorem hi0bits_spec (y : Nat) (hy : y < 2 ^ 32) :
    hi0bits y ≤ 32 ∧ y < 2 ^ (32 - hi0bits y) ∧ (0 < y → 2 ^ (31 - hi0bits y) ≤ y) := by
  have s1 := hiStep_spec 16 (by simp) 0xffff0000 (by decide) y 0 y hy (by simp)
    (by rcases Nat.eq_zero_or_pos y with h | h <;> simp [h]; omega)
  have k1 := hiStep_k 0xffff0000 16 (0, y)
  unfold hi0bits
  generalize hiStep 0xffff0000 16 (0, y) = st1 at s1 k1 ⊢
  obtain ⟨a1, b1, c1⟩ := s1
  have s2 := hiStep_spec 8 (by simp) 0xff000000 (by decide) y st1.1 st1.2 a1 b1 (by simpa using c1)
  have k2 := hiStep_k 0xff000000 8 st1
  generalize hiStep 0xff000000 8 st1 = st2 at s2 k2 ⊢
  obtain ⟨a2, b2, c2⟩ := s2
  have s3 := hiStep_spec 4 (by simp) 0xf0000000 (by decide) y st2.1 st2.2 a2 b2 (by simpa using c2)
  have k3 := hiStep_k 0xf0000000 4 st2
  generalize hiStep 0xf0000000 4 st2 = st3 at s3 k3 ⊢
  obtain ⟨a3, b3, c3⟩ := s3
  have s4 := hiStep_spec 2 (by simp) 0xc0000000 (by decide) y st3.1 st3.2 a3 b3 (by simpa using c3)
  have k4 := hiStep_k 0xc0000000 2 st3
  generalize hiStep 0xc0000000 2 st3 = st4 at s4 k4 ⊢
  obtain ⟨a4, b4, c4⟩ := s4
  obtain ⟨k, v⟩ := st4
  dsimp only at a4 b4 c4 k4 k1 ⊢
  simp only [Nat.reduceSub, Nat.reducePow] at c4
  have hk30 : k ≤ 30 := by omega
  have hlt : y * 2 ^ k < 2 ^ 32 := by rw [b4]; exact a4
  by_cases h31 : v &&& 0x80000000 = 0
  · have h31' : (v &&& 0x80000000 == 0) = true := by simpa using h31
    have hv31 : v < 2 ^ 31 := and_hi 31 v (by omega) a4 h31
    by_cases h30 : v &&& 0x40000000 = 0
    · have h30' : (v &&& 0x40000000 == 0) = true := by simpa using h30
      simp only [h31', h30', ↓reduceIte]
      have hm : (2 ^ 32 - 2 ^ 30 : Nat) = 0x80000000 ||| 0x40000000 := by decide
      have hv30 : v < 2 ^ 30 := and_hi 30 v (by omega) a4 (by
        rw [hm, Nat.and_or_distrib_left, h31, h30]; rfl)
      have hv0 : v = 0 := by omega
      have hy0 : y = 0 := by
        rcases Nat.eq_zero_or_pos y with h | h
        · exact h
        · have := Nat.mul_pos h (Nat.two_pow_pos k)
          omega
      subst hy0
      exact ⟨by omega, by simp, by omega⟩
    · have h30' : (v &&& 0x40000000 == 0) = false := by simpa using h30
      simp only [h31', h30', Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · have := lt_pow_of_mul y k 31 (by omega) (by rw [b4]; exact hv31)
        have e : 32 - (k + 1) = 31 - k := by omega
        rw [e]; exact this
      · intro hy0
        have hv0 : v ≠ 0 := by
          have := Nat.mul_pos hy0 (Nat.two_pow_pos k)
          omega
        have h30le : 2 ^ 30 ≤ v := by simp only [hv0, false_or] at c4; exact c4
        have := ge_of_mul_pow y k 30 (by omega) (by rw [b4]; exact h30le)
        rw [show 31 - (k + 1) = 30 - k by omega]; exact this
  · have h31' : (v &&& 0x80000000 == 0) = false := by simpa using h31
    simp only [h31', Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, lt_pow_of_mul y k 32 (by omega) hlt, fun _ => ?_⟩
    have h31le := and_bit31 v a4 h31
    have := ge_of_mul_pow y k 31 (by omega) (by rw [b4]; exact h31le)
    exact this

theorem mul_pow_lt (y s m n : Nat) (hy : y < 2 ^ m) (h : m + s = n) : y * 2 ^ s < 2 ^ n := by
  rw [← h, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos s)

theorem div_pow_lt (y d m n : Nat) (hy : y < 2 ^ m) (h : m ≤ d + n) : y / 2 ^ d < 2 ^ n := by
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]
  exact Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) h)

theorem shl32_lt (y s : Nat) : shl32 y s < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem shl32_small (y s n : Nat) (h : y * 2 ^ s < 2 ^ n) (hn : n ≤ 32) : shl32 y s < 2 ^ n := by
  unfold shl32
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn))]
  exact h

theorem bexp_mk (X w1 : Nat) (hX : X < 2 ^ 21) (hw1 : w1 < 2 ^ 32) :
    (mkWords (Exp_1 ||| X) w1).bexp = 1023 := by
  have hA : 0x3ff00000 ≤ Exp_1 ||| X := Nat.left_le_or
  have hB : Exp_1 ||| X < 2 ^ 30 := Nat.or_lt_two_pow (by decide) (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by decide)))
  unfold mkWords F64.ofBits F64.bexp
  simp only [Nat.reducePow] at hA hB hw1 ⊢
  omega

def B2dSpecFixed : Prop :=
  ∀ a : Bigint, a.top < 2 ^ 32 → a.x.reverse.getD 1 0 < 2 ^ 32 → a.x.reverse.getD 2 0 < 2 ^ 32 →
    (b2d a).1.bexp = 1023 ∧ (b2d a).2 = 32 - hi0bits a.top

theorem b2dSpecFixed_proven : B2dSpecFixed := by
  intro a hy hn1 hn2
  have htop : a.x.reverse.headD 0 = a.top := by
    unfold Bigint.top
    simp [List.getLastD_eq_getLast?, ← List.head?_reverse]
  unfold b2d
  dsimp only
  rw [htop]
  generalize a.x.reverse.getD 1 0 = z at hn1 ⊢
  generalize a.x.reverse.getD 2 0 = y' at hn2 ⊢
  obtain ⟨hk32, hyk, hyl⟩ := hi0bits_spec _ hy
  generalize hi0bits a.top = k at hk32 hyk ⊢
  generalize a.top = y at hy hyk ⊢
  by_cases h1 : k < Ebits
  · simp only [h1, ↓reduceIte]
    refine ⟨?_, trivial⟩
    have hlt : y / 2 ^ (Ebits - k) < 2 ^ 21 := div_pow_lt y _ (32 - k) 21 hyk (by simp [Ebits] at h1 ⊢; omega)
    exact bexp_mk _ _ hlt (Nat.or_lt_two_pow (shl32_lt _ _)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn1))
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (k - Ebits != 0) = true
    · simp only [h2, ↓reduceIte]
      refine ⟨?_, trivial⟩
      have hk' : k - Ebits ≠ 0 := by simpa using h2
      have hE : Ebits = 11 := rfl
      have hs : shl32 y (k - Ebits) < 2 ^ 21 :=
        shl32_small _ _ _ (mul_pow_lt y _ (32 - k) 21 hyk (by omega)) (by decide)
      have hd : z / 2 ^ (32 - (k - Ebits)) < 2 ^ 21 :=
        div_pow_lt z _ 32 21 hn1 (by omega)
      have e : Exp_1 ||| shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits)) =
          Exp_1 ||| (shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits))) := Nat.or_assoc _ _ _
      rw [e]
      exact bexp_mk _ _ (Nat.or_lt_two_pow hs hd) (Nat.or_lt_two_pow (shl32_lt _ _)
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn2))
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, trivial⟩
      have hk' : k - Ebits = 0 := by simpa using h2
      have hE : Ebits = 11 := rfl
      exact bexp_mk _ _ (by have := hyk; rw [show 32 - k = 21 by omega] at this; exact this) hn1

end PyLean.Binary64
