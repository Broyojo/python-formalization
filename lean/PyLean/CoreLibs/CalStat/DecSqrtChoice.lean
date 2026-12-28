import PyLean.CoreLibs.CalStat.DecSqrtRound

/-! The choice between a value and its two neighbours, in units of the last digit (Lib/statistics.py:1744-1756). -/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-! ## In units of the last digit -/

/-- A 28-digit value above a whole number of units is at least one unit above. -/
theorem step_up (j : Nat) (z : Int) (N : Nat) (hj : j < 10 ^ 28) (hN : 10 ^ 27 ≤ N) (h : (N : Rat) < j * pow10 z) :
    (N : Rat) + 1 ≤ j * pow10 z := by
  by_cases hz : 0 ≤ z
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [p10_nat, ← Rat.natCast_mul] at h ⊢
    have := Rat.natCast_le_natCast.2 (show N + 1 ≤ j * 10 ^ k from Rat.natCast_lt_natCast.1 h)
    rwa [Rat.natCast_add] at this
  · exfalso
    have a := p10_le (show z ≤ -1 by omega)
    have b := Rat.mul_le_mul_of_nonneg_left a (show (0 : Rat) ≤ j from Rat.natCast_nonneg)
    rw [show pow10 (-1) = 1 / 10 by decide +kernel] at b
    have c := Rat.natCast_lt_natCast.2 hj
    have d := Rat.natCast_le_natCast.2 hN
    rw [show ((10 ^ 28 : Nat) : Rat) = 10000000000000000000000000000 by decide +kernel] at c
    rw [show ((10 ^ 27 : Nat) : Rat) = 1000000000000000000000000000 by decide +kernel] at d
    grind

theorem step_down (j : Nat) (z : Int) (N : Nat) (hj : j < 10 ^ 28) (hN : 10 ^ 27 < N) (h : j * pow10 z < (N : Rat)) :
    j * pow10 z + 1 ≤ (N : Rat) := by
  by_cases hz : 0 ≤ z
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [p10_nat, ← Rat.natCast_mul] at h ⊢
    have := Rat.natCast_le_natCast.2 (show j * 10 ^ k + 1 ≤ N from Rat.natCast_lt_natCast.1 h)
    rwa [Rat.natCast_add] at this
  · have a := p10_le (show z ≤ -1 by omega)
    have b := Rat.mul_le_mul_of_nonneg_left a (show (0 : Rat) ≤ j from Rat.natCast_nonneg)
    rw [show pow10 (-1) = 1 / 10 by decide +kernel] at b
    have c := Rat.natCast_lt_natCast.2 hj
    have d := Rat.natCast_le_natCast.2 (show 10 ^ 27 + 1 ≤ N from hN)
    rw [show ((10 ^ 28 : Nat) : Rat) = 10000000000000000000000000000 by decide +kernel] at c
    rw [show ((10 ^ 27 + 1 : Nat) : Rat) = 1000000000000000000000000001 by decide +kernel] at d
    grind

/-- The errors of the quotient and of the first root, in units of the last digit: `X` is `n / m`, `Y` the rounded quotient,
`w` the root of it before rounding, `K` after. -/
theorem errors (K w δ X Y H : Rat) (hK : 1000000000000000000000000000 ≤ K) (k1 : K ≤ w + 1 / 2) (k2 : w ≤ K + 1 / 2) (d0 : 0 < δ)
    (d1 : 10000000000000000000000000000000000 * δ ≤ w) (w2 : w < 10000000000000000000000000000)
    (y1 : (w - δ) * (w - δ) ≤ Y) (y2 : Y ≤ (w + δ) * (w + δ))
    (x1 : 2000000000000000000000000000 * X ≤ 2000000000000000000000000000 * Y + H)
    (x2 : 2000000000000000000000000000 * Y ≤ 2000000000000000000000000000 * X + H)
    (h1 : (H ≤ 10000000000000000000000000000000000000000000000000000000 ∧ 10000000000000000000000000000000000000000000000000000000 ≤ Y) ∨
      H ≤ 1000000000000000000000000000000000000000000000000000000) :
    X ≤ (K + 3 / 2) * (K + 3 / 2) ∧ (1000000000000000000000000002 ≤ K → (K - 3 / 2) * (K - 3 / 2) ≤ X) := by
  have hδ : δ ≤ 1 / 1000 := by grind
  have a1 := Rat.le_trans y2 (sq_mono (show 0 ≤ w + δ by grind) (show w + δ ≤ K + 501 / 1000 by grind))
  have a2 := Rat.le_trans (sq_mono (show 0 ≤ K - 501 / 1000 by grind) (show K - 501 / 1000 ≤ w - δ by grind)) y1
  have a3 : H ≤ 1000000000000000000000000000000000000000000000000000000 ∨
      (H ≤ 10000000000000000000000000000000000000000000000000000000 ∧ 3100000000000000000000000000 ≤ K) := by
    rcases h1 with ⟨b1, b2⟩ | b
    · refine .inr ⟨b1, Rat.not_lt.1 fun hc => ?_⟩
      have := sq_mono (show 0 ≤ K + 501 / 1000 by grind) (show K + 501 / 1000 ≤ 3100000000000000000000000001 by grind)
      grind
    · exact .inl b
  constructor
  · rcases a3 with b | ⟨b, b2⟩ <;> grind
  · intro hK2
    rcases a3 with b | ⟨b, b2⟩ <;> grind

/-- The three-way choice over reals: what holds of a 28-digit value `y` against `k` and its neighbours `P` and `M`. -/
theorem choice_real (k X P M r y : Rat) (hk : 1000000000000000000000000000 ≤ k) (hy : 0 < y) (hM0 : 0 < M) (hMk : M < k) (hkP : k < P)
    (up : k < y → P ≤ y) (down : y < k → y ≤ M)
    (up2 : P < y → k = 10000000000000000000000000000 ∨ (P = k + 1 ∧ k + 2 ≤ y))
    (down2 : y < P → k = 10000000000000000000000000000 ∨ (P = k + 1 ∧ y ≤ k))
    (down3 : y < M → (k = 1000000000000000000000000000 ∧ M = k - 1 / 10 ∧ y ≤ k - 2 / 10) ∨
      (k = 1000000000000000000000000001 ∧ M = k - 1 ∧ y ≤ k - 1 - 1 / 10) ∨ (1000000000000000000000000002 ≤ k ∧ M = k - 1 ∧ y ≤ k - 2))
    (g1 : X ≤ (k + 3 / 2) * (k + 3 / 2)) (g2 : 1000000000000000000000000002 ≤ k → (k - 3 / 2) * (k - 3 / 2) ≤ X)
    (g3 : 999999999999999999999999999910000000000000000000000000 ≤ X)
    (g0 : X < 100000000000000000000000000000000000000000000000000000000)
    (hr : r = if 4 * X > (k + P) * (k + P) then P else if 4 * X < (k + M) * (k + M) then M else k) :
    (r < y → X ≤ (r + y) / 2 * ((r + y) / 2)) ∧ (y < r → (r + y) / 2 * ((r + y) / 2) ≤ X) := by
  have lo : ∀ t, r + y ≤ t → t * t ≤ 4 * X → 0 < r → (r + y) / 2 * ((r + y) / 2) ≤ X := fun t h1 h2 h3 => by
    have := sq_mono (show 0 ≤ r + y by grind) h1; grind
  have hi : ∀ t, t ≤ r + y → 4 * X ≤ t * t → 0 ≤ t → X ≤ (r + y) / 2 * ((r + y) / 2) := fun t h1 h2 h3 => by
    have := sq_mono h3 h1; grind
  split at hr
  · rename_i hc
    have ne : k ≠ 10000000000000000000000000000 := fun e => by
      have h2 : (20000000000000000000000000000 : Rat) ≤ k + P := by grind
      have := sq_mono (show (0 : Rat) ≤ 20000000000000000000000000000 by decide +kernel) h2
      grind
    constructor
    · intro h
      obtain ⟨a, b⟩ := (up2 (by grind)).resolve_left ne
      exact hi (2 * k + 3) (by grind) (by grind) (by grind)
    · intro h
      obtain ⟨a, b⟩ := (down2 (by grind)).resolve_left ne
      exact lo (k + P) (by grind) (Rat.le_of_lt hc) (by grind)
  · rename_i hc
    split at hr
    · rename_i hc2
      constructor
      · intro h
        have : k ≤ y := Rat.not_lt.1 fun h2 => by have := down h2; grind
        exact hi (k + M) (by grind) (Rat.le_of_lt hc2) (by grind)
      · intro h
        rcases down3 (by grind) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · refine lo (2000000000000000000000000000 - 3 / 10) (by grind) ?_ (by grind)
          grind
        · refine lo (2000000000000000000000000000 - 1 / 10) (by grind) ?_ (by grind)
          grind
        · have := g2 a
          exact lo (2 * k - 3) (by grind) (by grind) (by grind)
    · rename_i hc2
      constructor
      · intro h
        have := up (by grind)
        exact hi (k + P) (by grind) (Rat.not_lt.1 hc) (by grind)
      · intro h
        have := down (by grind)
        exact lo (k + M) (by grind) (Rat.not_lt.1 hc2) (by grind)

theorem c27 : ((10 ^ 27 : Nat) : Rat) = 1000000000000000000000000000 := by decide +kernel
theorem c271 : ((10 ^ 27 + 1 : Nat) : Rat) = 1000000000000000000000000001 := by decide +kernel
theorem c272 : ((10 ^ 27 + 2 : Nat) : Rat) = 1000000000000000000000000002 := by decide +kernel
theorem c28 : ((10 ^ 28 : Nat) : Rat) = 10000000000000000000000000000 := by decide +kernel
theorem c281 : ((10 ^ 28 - 1 : Nat) : Rat) = 9999999999999999999999999999 := by decide +kernel

theorem e10 (j : Nat) (z : Int) : (j : Rat) * pow10 (z + 1) = 10 * (j * pow10 z) := by rw [p10_succ]; grind
theorem e01 (j : Nat) (z : Int) : 10 * ((j : Rat) * pow10 (z - 1)) = j * pow10 z := by
  have := e10 j (z - 1); rw [show z - 1 + 1 = z by omega] at this; exact this.symm

/-- The three-way choice, in units of the last digit. -/
theorem choice (K : Nat) (X P M r : Rat) (hK : 10 ^ 27 ≤ K)
    (hP : (K < 10 ^ 28 ∧ P = K + 1) ∨ (K = 10 ^ 28 ∧ P = K + 10)) (hM : (K = 10 ^ 27 ∧ M = K - 1 / 10) ∨ (10 ^ 27 < K ∧ M = K - 1))
    (g1 : X ≤ ((K : Rat) + 3 / 2) * (K + 3 / 2)) (g2 : (1000000000000000000000000002 : Rat) ≤ K → ((K : Rat) - 3 / 2) * (K - 3 / 2) ≤ X)
    (g3 : 999999999999999999999999999910000000000000000000000000 ≤ X)
    (g0 : X < 100000000000000000000000000000000000000000000000000000000)
    (hr : r = if 4 * X > (K + P) * (K + P) then P else if 4 * X < (K + M) * (K + M) then M else K)
    (j : Nat) (z : Int) (j0 : 0 < j) (hj : j < 10 ^ 28) :
      (r < j * pow10 z → X ≤ (r + j * pow10 z) / 2 * ((r + j * pow10 z) / 2)) ∧
      (j * pow10 z < r → (r + j * pow10 z) / 2 * ((r + j * pow10 z) / 2) ≤ X) := by
  have hK' : (1000000000000000000000000000 : Rat) ≤ K := by
    have := Rat.natCast_le_natCast.2 hK; rwa [c27] at this
  have hy : 0 < (j : Rat) * pow10 z := Rat.mul_pos (Rat.natCast_pos.2 j0) (p10_pos z)
  have E1 := e10 j z
  have E2 := e01 j z
  have s1 := step_up j z K hj hK
  have s2 : 10 ^ 27 < K → _ := fun h => step_down j z K hj h
  have s3 := step_up j (z - 1) (10 ^ 27) hj (Nat.le_refl _)
  have s4 := step_down j (z + 1) (10 ^ 28) hj (by decide)
  have s5 := step_down j (z + 1) (10 ^ 28 - 1) hj (by decide)
  have s6 := step_up j z (K + 1) hj (by omega)
  have s7 := step_down j z (K + 1) hj (by omega)
  have s8 : 10 ^ 27 + 2 ≤ K → _ := fun h => step_down j z (K - 1) hj (by omega)
  have p1 : ((K + 1 : Nat) : Rat) = K + 1 := Rat.natCast_add K 1
  have p2 : ((K - 1 : Nat) : Rat) + 1 = K := by
    rw [show (1 : Rat) = ((1 : Nat) : Rat) by rfl, ← Rat.natCast_add]; congr 1; omega
  have q1 : 10 ^ 27 < K → (1000000000000000000000000001 : Rat) ≤ K := fun h => by
    have := Rat.natCast_le_natCast.2 (show 10 ^ 27 + 1 ≤ K from h); rwa [c271] at this
  have t0 : K = 10 ^ 27 → (K : Rat) = 1000000000000000000000000000 := fun h => by rw [h, c27]
  have t1 : K = 10 ^ 27 + 1 → (K : Rat) = 1000000000000000000000000001 := fun h => by rw [h, c271]
  have t2 : 10 ^ 27 + 2 ≤ K → (1000000000000000000000000002 : Rat) ≤ K := fun h => by
    have := Rat.natCast_le_natCast.2 h; rwa [c272] at this
  have t8 : K = 10 ^ 28 → (K : Rat) = 10000000000000000000000000000 := fun h => by rw [h, c28]
  rw [c27] at s3
  rw [c28] at s4
  rw [c281] at s5
  rw [p1] at s6 s7
  have tri : K = 10 ^ 27 ∨ K = 10 ^ 27 + 1 ∨ 10 ^ 27 + 2 ≤ K := by omega
  have lt1 : 10 ^ 27 + 2 ≤ K → 10 ^ 27 < K := fun h => by omega
  have lt2 : K = 10 ^ 27 + 1 → 10 ^ 27 < K := fun h => by omega
  have ne0 : 10 ^ 27 < K → K ≠ 10 ^ 27 := fun h => by omega
  generalize (K : Rat) = k at *
  generalize ((K - 1 : Nat) : Rat) = k' at *
  generalize (j : Rat) * pow10 z = y at *
  generalize (j : Rat) * pow10 (z + 1) = y1 at *
  generalize (j : Rat) * pow10 (z - 1) = y2 at *
  have hKP : k < P := by rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> grind
  have hMK : M < k := by rcases hM with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> grind
  have hM0 : 0 < M := by rcases hM with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> grind
  refine choice_real k X P M r y hK' hy hM0 hMK hKP ?_ ?_ ?_ ?_ ?_ g1 g2 g3 g0 hr
  · intro h
    rcases hP with ⟨-, hP⟩ | ⟨h8, hP⟩
    · rw [hP]; exact s1 h
    · have := t8 h8; have := s3 (by grind); grind
  · intro h
    rcases hM with ⟨h7, hM⟩ | ⟨h7, hM⟩
    · have := t0 h7; have := s4 (by grind); grind
    · have := s2 h7 h; grind
  · intro h
    rcases hP with ⟨-, hP⟩ | ⟨h8, hP⟩
    · refine .inr ⟨hP, ?_⟩; have := s6 (by grind); grind
    · exact .inl (t8 h8)
  · intro h
    rcases hP with ⟨-, hP⟩ | ⟨h8, hP⟩
    · refine .inr ⟨hP, ?_⟩; have := s7 (by grind); grind
    · exact .inl (t8 h8)
  · intro h
    rcases tri with h7 | h7 | h7
    · rcases hM with ⟨-, hM⟩ | ⟨h9, -⟩
      · refine .inl ⟨t0 h7, hM, ?_⟩; have := t0 h7; have := s5 (by grind); grind
      · exact absurd h7 (ne0 h9)
    · rcases hM with ⟨h9, -⟩ | ⟨-, hM⟩
      · exact absurd h9 (ne0 (lt2 h7))
      · refine .inr (.inl ⟨t1 h7, hM, ?_⟩); have := t1 h7; have := s4 (by grind); grind
    · rcases hM with ⟨h9, -⟩ | ⟨-, hM⟩
      · exact absurd h9 (ne0 (lt1 h7))
      · refine .inr (.inr ⟨t2 h7, hM, ?_⟩); have := s8 h7 (by grind); grind

end PyLean.CoreLibs.CalStat
