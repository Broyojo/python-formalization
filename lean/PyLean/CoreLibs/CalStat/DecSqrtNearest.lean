import PyLean.CoreLibs.CalStat.DecSqrtChoice
import PyLean.CoreLibs.CalStat.DistProps

/-!
`_decimal_sqrt_of_frac` (Lib/statistics.py:1731-1756) gives a 28-digit value nearest to `sqrt(n/m)`.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-- A positive decimal number with at most 28 digits. -/
def Dec28 (y : Rat) : Prop := ∃ (j : Nat) (z : Int), 0 < j ∧ j < 10 ^ 28 ∧ y = (j : Rat) * pow10 z

/-- `_decimal_sqrt_of_frac(n, m)` in the default context (28 digits, exponents to 999999). (1) For `n / m > 0` inside the
exponent range: a 28-digit value `r`, and no 28-digit value `y` is nearer to the root: the middle of `r` and `y`, squared, is
not on the near side of `n / m`. (2) `0` for `n = 0`; (3) both signs turned give the same; (4) a negative quotient, and `m = 0`,
raise what `Decimal` raises. -/
def DecimalSqrtOf (f : Int → Int → Py Rat) : Prop :=
  (∀ n m : Int, 0 < n → 0 < m → pow10 (-999999) ≤ (n : Rat) / m → (n : Rat) / m < pow10 999999 →
    ∃ r, f n m = .ok r ∧ Dec28 r ∧ ∀ y, Dec28 y →
      (r < y → (n : Rat) / m ≤ (r + y) / 2 * ((r + y) / 2)) ∧ (y < r → (r + y) / 2 * ((r + y) / 2) ≤ (n : Rat) / m)) ∧
  (∀ m, f 0 m = .ok 0) ∧ (∀ n m, 0 < n → f (-n) (-m) = f n m) ∧
  (∀ n m : Int, 0 < n → m < 0 → pow10 (-999999) ≤ (n : Rat) / (-m : Int) → (n : Rat) / (-m : Int) < pow10 999999 →
    f n m = .error (decInvalid "sqrt(-x), x > 0")) ∧
  (∀ n : Int, 0 < n → f n 0 = .error (.named "DivisionByZero" "~x / 0"))

/-! ## The two tests -/

theorem mul_cancel_iff {a b c : Rat} (hc : 0 < c) : a < b ↔ a * c < b * c :=
  ⟨fun h => Rat.mul_lt_mul_of_pos_right h hc, fun h => Rat.not_le.1 fun h2 =>
    absurd (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hc)) (Rat.not_le.2 h)⟩

theorem num_eq (a : Rat) : (a.num : Rat) = a * a.den := by
  have h : (a.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 a.den_pos)
  have h2 : (a.num : Rat) / a.den = a := by
    have := Rat.mkRat_self a; rwa [Rat.mkRat_eq_div] at this
  have g : ∀ N D : Rat, D ≠ 0 → N / D = a → N = a * D := by
    intro N D hD0 e
    rw [← e, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hD0, Rat.mul_one]
  exact g _ _ h h2

/-- `4 * n * (da * db) ** 2 - m * (da * nb + db * na) ** 2` has the sign of `4 * n / m - (a + b) ** 2`. -/
theorem test_eq (n m : Int) (hm : 0 < m) (a b : Rat) :
    ∃ c : Rat, 0 < c ∧ ((4 * n * ((a.den : Int) * (b.den : Int)) ^ 2 : Int) : Rat) = 4 * ((n : Rat) / m) * c ∧
      ((m * ((a.den : Int) * b.num + (b.den : Int) * a.num) ^ 2 : Int) : Rat) = (a + b) * (a + b) * c := by
  have hM : (0 : Rat) < (m : Rat) := Rat.intCast_pos.2 hm
  have ha : (0 : Rat) < (a.den : Rat) := Rat.natCast_pos.2 a.den_pos
  have hb : (0 : Rat) < (b.den : Rat) := Rat.natCast_pos.2 b.den_pos
  have hx : (n : Rat) = (n : Rat) / m * m := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hM), Rat.mul_one]
  have na := num_eq a
  have nb := num_eq b
  refine ⟨m * ((a.den * b.den) * (a.den * b.den)), Rat.mul_pos hM (Rat.mul_pos (Rat.mul_pos ha hb) (Rat.mul_pos ha hb)), ?_, ?_⟩
  · rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    simp only [Rat.intCast_mul]
    rw [show (((a.den : Nat) : Int) : Rat) = (a.den : Rat) by rfl, show (((b.den : Nat) : Int) : Rat) = (b.den : Rat) by rfl,
      show ((4 : Int) : Rat) = 4 by rfl]
    conv => lhs; rw [hx]
    grind
  · rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    simp only [Rat.intCast_mul, Rat.intCast_add]
    rw [show (((a.den : Nat) : Int) : Rat) = (a.den : Rat) by rfl, show (((b.den : Nat) : Int) : Rat) = (b.den : Rat) by rfl, na, nb]
    grind

theorem test_gt (n m : Int) (hm : 0 < m) (a b : Rat) :
    4 * n * ((a.den : Int) * (b.den : Int)) ^ 2 > m * ((a.den : Int) * b.num + (b.den : Int) * a.num) ^ 2 ↔
      4 * ((n : Rat) / m) > (a + b) * (a + b) := by
  obtain ⟨c, hc, e1, e2⟩ := test_eq n m hm a b
  show _ < _ ↔ _ < _
  rw [mul_cancel_iff hc, ← e1, ← e2, Rat.intCast_lt_intCast]

theorem test_lt (n m : Int) (hm : 0 < m) (a b : Rat) :
    4 * n * ((a.den : Int) * (b.den : Int)) ^ 2 < m * ((a.den : Int) * b.num + (b.den : Int) * a.num) ^ 2 ↔
      4 * ((n : Rat) / m) < (a + b) * (a + b) := by
  obtain ⟨c, hc, e1, e2⟩ := test_eq n m hm a b
  rw [mul_cancel_iff hc, ← e1, ← e2, Rat.intCast_lt_intCast]

/-- The function on positive integers, with the tests on fractions. -/
theorem body_eq (n m : Int) (hn : 0 < n) (hm : 0 < m) (hQ : 0 ≤ decRound ((n : Rat) / m)) :
    decimalSqrtOfFrac n m = .ok (
      if 4 * ((n : Rat) / m) > (decSqrtFin (decRound ((n : Rat) / m)) + decNextPlus (decSqrtFin (decRound ((n : Rat) / m)))) *
          (decSqrtFin (decRound ((n : Rat) / m)) + decNextPlus (decSqrtFin (decRound ((n : Rat) / m)))) then
        decNextPlus (decSqrtFin (decRound ((n : Rat) / m)))
      else if 4 * ((n : Rat) / m) < (decSqrtFin (decRound ((n : Rat) / m)) + decNextMinus (decSqrtFin (decRound ((n : Rat) / m)))) *
          (decSqrtFin (decRound ((n : Rat) / m)) + decNextMinus (decSqrtFin (decRound ((n : Rat) / m)))) then
        decNextMinus (decSqrtFin (decRound ((n : Rat) / m)))
      else decSqrtFin (decRound ((n : Rat) / m))) := by
  have hM : (m : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.2 hm)
  unfold decimalSqrtOfFrac
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Dec.div, hM, if_false, if_neg (Rat.not_lt.2 hQ), test_gt n m hm, test_lt n m hm]
  split
  · rfl
  · split <;> rfl

/-! ## The neighbours -/

theorem next_plus_pos {q : Rat} (h : 0 < q) : decNextPlus q = q + ulp28 q := by
  unfold decNextPlus
  rw [if_neg (Rat.ne_of_gt h), if_pos h]; rfl

theorem next_minus_pos {q : Rat} (h : 0 < q) :
    decNextMinus q = if q = pow10 (decExp q) then q - pow10 (decExp q - 28) else q - ulp28 q := by
  unfold decNextMinus decNextPlus
  rw [if_neg (by grind), if_neg (by grind)]
  simp only [Rat.neg_neg]
  rw [show decUlpExp q + 27 = decExp q by unfold decUlpExp; omega, show decUlpExp q - 1 = decExp q - 28 by unfold decUlpExp; omega]
  split
  · exact Rat.neg_neg _
  · exact Rat.neg_neg _

/-- A product with a positive unit taken out. -/
theorem unit_le {a b u : Rat} (hu : 0 < u) : a ≤ b ↔ a * u ≤ b * u :=
  ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hu), fun h => Rat.le_of_mul_le_mul_right h hu⟩

theorem p10_28 (e : Int) : pow10 e = 10 * pow10 (e - 1) := by rw [← p10_succ]; congr 1; omega

/-- The neighbours of `K` units, `10 ** 27 <= K <= 10 ** 28`. -/
theorem neighbours (K : Nat) (e : Int) (h1 : 10 ^ 27 ≤ K) (h2 : K ≤ 10 ^ 28) (hi : InExp ((K : Rat) * pow10 (e - 27))) :
    ∃ P M : Rat, decNextPlus ((K : Rat) * pow10 (e - 27)) = P * pow10 (e - 27) ∧ decNextMinus ((K : Rat) * pow10 (e - 27)) = M * pow10 (e - 27) ∧
      ((K < 10 ^ 28 ∧ P = K + 1) ∨ (K = 10 ^ 28 ∧ P = K + 10)) ∧ ((K = 10 ^ 27 ∧ M = K - 1 / 10) ∨ (10 ^ 27 < K ∧ M = K - 1)) := by
  have hu : 0 < pow10 (e - 27) := p10_pos _
  have hq : 0 < (K : Rat) * pow10 (e - 27) := Rat.mul_pos (Rat.natCast_pos.2 (by omega)) hu
  have t27 : ((10 ^ 27 : Nat) : Rat) * pow10 (e - 27) = pow10 e := by rw [← p10_nat, ← p10_add]; congr 1; omega
  have t28 : ((10 ^ 28 : Nat) : Rat) * pow10 (e - 27) = pow10 (e + 1) := by rw [← p10_nat, ← p10_add]; congr 1; omega
  rw [next_plus_pos hq, next_minus_pos hq]
  by_cases hk : K = 10 ^ 28
  · have hx : decExp ((K : Rat) * pow10 (e - 27)) = e + 1 := by
      refine decExp_eq hi ?_ ?_ <;> rw [hk, t28]
      · exact Rat.le_refl
      · exact p10_lt (by omega)
    refine ⟨K + 10, K - 1, ?_, ?_, .inr ⟨hk, rfl⟩, .inr ⟨by rw [hk]; decide, rfl⟩⟩
    · rw [ulp28, hx, show e + 1 - 27 = e - 27 + 1 by omega, p10_succ]; grind
    · rw [hx, if_pos (by rw [hk, t28]), show e + 1 - 28 = e - 27 by omega]; grind
  · have hx : decExp ((K : Rat) * pow10 (e - 27)) = e := by
      refine decExp_eq hi ?_ ?_
      · rw [← t27]; exact (unit_le hu).1 (Rat.natCast_le_natCast.2 h1)
      · rw [← t28]; exact (mul_cancel_iff hu).1 (Rat.natCast_lt_natCast.2 (by omega))
    by_cases h7 : K = 10 ^ 27
    · refine ⟨K + 1, K - 1 / 10, ?_, ?_, .inl ⟨by omega, rfl⟩, .inl ⟨h7, rfl⟩⟩
      · rw [ulp28, hx]; grind
      · rw [hx, if_pos (by rw [h7, t27]), p10_28 (e - 27), show e - 27 - 1 = e - 28 by omega]; grind
    · refine ⟨K + 1, K - 1, ?_, ?_, .inl ⟨by omega, rfl⟩, .inr ⟨by omega, rfl⟩⟩
      · rw [ulp28, hx]; grind
      · rw [hx, if_neg, ulp28, hx]
        · grind
        · intro hc
          rw [← t27] at hc
          have := (mul_cancel_iff hu).1 (Rat.natCast_lt_natCast.2 (show 10 ^ 27 < K by omega))
          grind

theorem half_unit {a b u : Rat} (h1 : a ≤ (b + 1 / 2) * u) : 2 * a ≤ 2 * (b * u) + u := by grind
theorem half_unit' {a b u : Rat} (h1 : (b - 1 / 2) * u ≤ a) : 2 * (b * u) ≤ 2 * a + u := by grind

/-- (1) of `DecimalSqrtOf`. -/
theorem nearest (n m : Int) (hn : 0 < n) (hm : 0 < m) (h1 : pow10 (-999999) ≤ (n : Rat) / m) (h2 : (n : Rat) / m < pow10 999999) :
    ∃ r, decimalSqrtOfFrac n m = .ok r ∧ Dec28 r ∧ ∀ y, Dec28 y →
      (r < y → (n : Rat) / m ≤ (r + y) / 2 * ((r + y) / 2)) ∧ (y < r → (r + y) / 2 * ((r + y) / 2) ≤ (n : Rat) / m) := by
  have body := body_eq n m hn hm
  generalize (n : Rat) / m = q at *
  have iq : InExp q := ⟨Rat.le_trans (p10_le (by decide)) h1, Rat.le_of_lt (ltle h2 (p10_le (by decide)))⟩
  obtain ⟨a1, a2⟩ := decExp_spec q iq
  have ra := p10_lt_iff.1 (lelt h1 a2)
  have ra2 := p10_lt_iff.1 (lelt a1 h2)
  obtain ⟨k, k1, k2, hQ, k3, k4⟩ := round_spec q iq
  unfold ulp28 at hQ k3 k4
  generalize decExp q = a at *
  have hua : 0 < pow10 (a - 27) := p10_pos _
  have Qlo : pow10 a ≤ decRound q := by
    rw [hQ, show pow10 a = ((10 ^ 27 : Nat) : Rat) * pow10 (a - 27) by rw [← p10_nat, ← p10_add]; congr 1; omega]
    exact (unit_le hua).1 (Rat.natCast_le_natCast.2 k1)
  have Qhi : decRound q ≤ pow10 (a + 1) := by
    rw [hQ, show pow10 (a + 1) = ((10 ^ 28 : Nat) : Rat) * pow10 (a - 27) by rw [← p10_nat, ← p10_add]; congr 1; omega]
    exact (unit_le hua).1 (Rat.natCast_le_natCast.2 k2)
  replace k3 := half_unit k3
  replace k4 := half_unit' k4
  rw [← hQ] at k3 k4
  replace body := body (Rat.le_trans (Rat.le_of_lt (p10_pos a)) Qlo)
  generalize decRound q = Q at *
  have iQ : InExp Q := ⟨Rat.le_trans (p10_le (by omega)) Qlo, Rat.le_trans Qhi (p10_le (by omega))⟩
  obtain ⟨v, d, hv, iv, d0, d1, v1, v2, v3, v4⟩ := sqrt_spec Q iQ
  obtain ⟨b1, b2⟩ := decExp_spec v iv
  obtain ⟨K, K1, K2, hR, K3, K4⟩ := round_spec v iv
  rw [hv] at body
  clear hv
  unfold ulp28 at hR K3 K4
  have T1 := v3 _ b1
  have T2 := v4 _ b2
  clear v3 v4
  generalize decExp v = e at *
  rw [← p10_add] at T1 T2
  have ea := p10_lt_iff.1 (lelt T1 (lelt Qhi (p10_lt (show a + 1 < a + 2 by omega))))
  have ea2 := p10_lt_iff.1 (lelt Qlo T2)
  have t27 : pow10 e = ((10 ^ 27 : Nat) : Rat) * pow10 (e - 27) := by rw [← p10_nat, ← p10_add]; congr 1; omega
  have t28 : pow10 (e + 1) = ((10 ^ 28 : Nat) : Rat) * pow10 (e - 27) := by rw [← p10_nat, ← p10_add]; congr 1; omega
  have hu : 0 < pow10 (e - 27) := p10_pos _
  have iR : InExp ((K : Rat) * pow10 (e - 27)) := by
    refine ⟨Rat.le_trans (p10_le (show -1000000 ≤ e by omega)) ?_, Rat.le_trans ?_ (p10_le (show e + 1 ≤ 1000000 by omega))⟩
    · rw [t27]; exact (unit_le hu).1 (Rat.natCast_le_natCast.2 K1)
    · rw [t28]; exact (unit_le hu).1 (Rat.natCast_le_natCast.2 K2)
  obtain ⟨P, M, hP, hM, cP, cM⟩ := neighbours K e K1 K2 iR
  rw [hR, hP, hM] at body
  -- everything in units of the last digit
  generalize hU : pow10 (27 - e) = U
  have hU0 : 0 < U := by rw [← hU]; exact p10_pos _
  have uU : pow10 (e - 27) * U = 1 := by
    rw [← hU, show (27 : Int) - e = -(e - 27) by omega, p10_neg_mul]
  have hUU : 0 < U * U := Rat.mul_pos hU0 hU0
  have w1 : 1000000000000000000000000000 ≤ v * U := by
    have := (unit_le hU0).1 b1
    rwa [t27, Rat.mul_assoc, uU, Rat.mul_one, c27] at this
  have w2 : v * U < 10000000000000000000000000000 := by
    have := (mul_cancel_iff hU0).1 b2
    rwa [t28, Rat.mul_assoc, uU, Rat.mul_one, c28] at this
  have hUU2 : U * U = pow10 (2 * (27 - e)) := by rw [← hU, ← p10_add]; congr 1; omega
  have Y1 : 1000000000000000000000000000000000000000000000000000000 ≤ Q * (U * U) := by
    have := (unit_le hUU).1 T1
    rwa [hUU2, ← p10_add, show e + e + 2 * (27 - e) = 54 by omega,
      show pow10 54 = 1000000000000000000000000000000000000000000000000000000 by decide +kernel, ← hUU2] at this
  have H0 : 0 < pow10 a * (U * U) := Rat.mul_pos (p10_pos a) hUU
  have X10 : q * (U * U) < 10 * (pow10 a * (U * U)) := by
    have := (mul_cancel_iff hUU).1 a2
    rw [p10_succ, Rat.mul_assoc] at this; exact this
  have Hv : pow10 a * (U * U) = pow10 (a + 2 * (27 - e)) := by rw [hUU2, ← p10_add]
  have YH : pow10 a * (U * U) ≤ Q * (U * U) := (unit_le hUU).1 Qlo
  have H1 : (pow10 a * (U * U) ≤ 10000000000000000000000000000000000000000000000000000000 ∧
      10000000000000000000000000000000000000000000000000000000 ≤ Q * (U * U)) ∨
      pow10 a * (U * U) ≤ 1000000000000000000000000000000000000000000000000000000 := by
    by_cases hc : a = 2 * e + 1
    · have : pow10 a * (U * U) = 10000000000000000000000000000000000000000000000000000000 := by
        rw [Hv, show a + 2 * (27 - e) = 55 by omega]; decide +kernel
      exact .inl ⟨by rw [this]; exact Rat.le_refl, by rw [← this]; exact YH⟩
    · have := p10_le (show a + 2 * (27 - e) ≤ 54 by omega)
      rw [← Hv, show pow10 54 = 1000000000000000000000000000000000000000000000000000000 by decide +kernel] at this
      exact .inr this
  have H2 : 1000000000000000000000000000000000000000000000000000000 ≤ q * (U * U) ∨
      pow10 a * (U * U) ≤ 100000000000000000000000000000000000000000000000000000 := by
    by_cases hc : 2 * e ≤ a
    · refine .inl (Rat.le_trans ?_ ((unit_le hUU).1 a1))
      have := p10_le (show 54 ≤ a + 2 * (27 - e) by omega)
      rwa [← Hv, show pow10 54 = 1000000000000000000000000000000000000000000000000000000 by decide +kernel] at this
    · have := p10_le (show a + 2 * (27 - e) ≤ 53 by omega)
      rw [← Hv, show pow10 53 = 100000000000000000000000000000000000000000000000000000 by decide +kernel] at this
      exact .inr this
  have ha27 : pow10 a = 1000000000000000000000000000 * pow10 (a - 27) := by
    rw [show pow10 a = ((10 ^ 27 : Nat) : Rat) * pow10 (a - 27) by rw [← p10_nat, ← p10_add]; congr 1; omega, c27]
  have x1 : 2000000000000000000000000000 * (q * (U * U)) ≤ 2000000000000000000000000000 * (Q * (U * U)) + pow10 a * (U * U) := by
    have := (unit_le hUU).1 k3; rw [ha27]; grind
  have x2 : 2000000000000000000000000000 * (Q * (U * U)) ≤ 2000000000000000000000000000 * (q * (U * U)) + pow10 a * (U * U) := by
    have := (unit_le hUU).1 k4; rw [ha27]; grind
  have sq : ∀ t : Rat, (t * U) * (t * U) = t * t * (U * U) := fun t => by grind
  have y1 : (v * U - d * U) * (v * U - d * U) ≤ Q * (U * U) := by
    have := (unit_le hUU).1 v1; rw [← sq] at this; rwa [show v * U - d * U = (v - d) * U by grind]
  have y2 : Q * (U * U) ≤ (v * U + d * U) * (v * U + d * U) := by
    have := (unit_le hUU).1 v2; rw [← sq] at this; rwa [show v * U + d * U = (v + d) * U by grind]
  have w3 : (K : Rat) ≤ v * U + 1 / 2 := by
    have := (unit_le hU0).1 K4; rw [Rat.mul_assoc, uU] at this; grind
  have w4 : v * U ≤ K + 1 / 2 := by
    have := (unit_le hU0).1 K3; rw [Rat.mul_assoc, uU] at this; grind
  have K1' : (1000000000000000000000000000 : Rat) ≤ K := by
    have := Rat.natCast_le_natCast.2 K1; rwa [c27] at this
  have dU : 10000000000000000000000000000000000 * (d * U) ≤ v * U := by
    have := (unit_le hU0).1 d1; rwa [Rat.mul_assoc] at this
  obtain ⟨g1, g2⟩ := errors K (v * U) (d * U) (q * (U * U)) (Q * (U * U)) (pow10 a * (U * U)) K1' w3 w4 (Rat.mul_pos d0 hU0) dU w2 y1 y2 x1 x2 H1
  have g0 : q * (U * U) < 100000000000000000000000000000000000000000000000000000000 := by
    rcases H1 with ⟨b, -⟩ | b <;> grind
  have g3 : 999999999999999999999999999910000000000000000000000000 ≤ q * (U * U) := by
    rcases H2 with b | b <;> grind
  -- the result in units
  have cmp : ∀ A B : Rat, (4 * q > (A * pow10 (e - 27) + B * pow10 (e - 27)) * (A * pow10 (e - 27) + B * pow10 (e - 27)) ↔
      4 * (q * (U * U)) > (A + B) * (A + B)) ∧ (4 * q < (A * pow10 (e - 27) + B * pow10 (e - 27)) * (A * pow10 (e - 27) + B * pow10 (e - 27)) ↔
      4 * (q * (U * U)) < (A + B) * (A + B)) := fun A B => by
    have e1 : (A * pow10 (e - 27) + B * pow10 (e - 27)) * (A * pow10 (e - 27) + B * pow10 (e - 27)) * (U * U) = (A + B) * (A + B) := by
      have : (A * pow10 (e - 27) + B * pow10 (e - 27)) * U = A + B := by
        rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, uU, Rat.mul_one, Rat.mul_one]
      rw [← sq, this]
    have e2 : 4 * q * (U * U) = 4 * (q * (U * U)) := Rat.mul_assoc _ _ _
    constructor
    · show _ < _ ↔ _ < _
      rw [mul_cancel_iff hUU, e1, e2]
    · rw [mul_cancel_iff hUU, e1, e2]
  simp only [(cmp K P).1, (cmp K M).2] at body
  have body2 : decimalSqrtOfFrac n m = .ok ((if 4 * (q * (U * U)) > (K + P) * (K + P) then P else
      if 4 * (q * (U * U)) < (K + M) * (K + M) then M else (K : Rat)) * pow10 (e - 27)) := by
    rw [body]; split
    · rfl
    · split <;> rfl
  clear body
  have ch := choice K (q * (U * U)) P M _ K1 cP cM g1 g2 g3 g0 rfl
  have dec : Dec28 ((if 4 * (q * (U * U)) > (K + P) * (K + P) then P else
      if 4 * (q * (U * U)) < (K + M) * (K + M) then M else (K : Rat)) * pow10 (e - 27)) := by
    have whole : ∀ N : Nat, 0 < N → N ≤ 10 ^ 28 → Dec28 ((N : Rat) * pow10 (e - 27)) := fun N n0 n1 => by
      by_cases hN : N = 10 ^ 28
      · exact ⟨1, e + 1, by decide, by decide, by rw [hN, ← t28]; exact (Rat.one_mul _).symm⟩
      · exact ⟨N, e - 27, n0, by omega, rfl⟩
    have big : K = 10 ^ 28 → Dec28 (((K : Rat) + 10) * pow10 (e - 27)) := fun h => by
      refine ⟨10 ^ 27 + 1, e - 26, by decide, by decide, ?_⟩
      rw [c271, h, c28, show e - 26 = e - 27 + 1 by omega, p10_succ]; grind
    have less : (K : Rat) - 1 = ((K - 1 : Nat) : Rat) := by
      have : ((K - 1 : Nat) : Rat) + 1 = K := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) by rfl, ← Rat.natCast_add]; congr 1; omega
      grind
    split
    · rcases cP with ⟨h, hh⟩ | ⟨h, hh⟩
      · rw [hh, show (K : Rat) + 1 = ((K + 1 : Nat) : Rat) from (Rat.natCast_add K 1).symm]; exact whole _ (by omega) (by omega)
      · rw [hh]; exact big h
    · split
      · rcases cM with ⟨h, hh⟩ | ⟨h, hh⟩
        · refine ⟨10 ^ 28 - 1, e - 28, by decide, by decide, ?_⟩
          rw [hh, h, c27, c281, p10_28 (e - 27), show e - 27 - 1 = e - 28 by omega]; grind
        · rw [hh, less]; exact whole _ (by omega) (by omega)
      · exact whole K (by omega) K2
  refine ⟨_, body2, dec, ?_⟩
  generalize (if 4 * (q * (U * U)) > (K + P) * (K + P) then P else
      if 4 * (q * (U * U)) < (K + M) * (K + M) then M else (K : Rat)) = r at *
  rintro y ⟨j, z, j0, hj, rfl⟩
  have hc := ch j (z + (27 - e)) j0 hj
  have hy : (j : Rat) * pow10 (z + (27 - e)) = j * pow10 z * U := by rw [p10_add, hU, Rat.mul_assoc]
  rw [hy] at hc
  generalize (j : Rat) * pow10 z = y at *
  have hrU : r * pow10 (e - 27) * U = r := by rw [Rat.mul_assoc, uU, Rat.mul_one]
  have mid : (r * pow10 (e - 27) + y) / 2 * ((r * pow10 (e - 27) + y) / 2) * (U * U) = (r + y * U) / 2 * ((r + y * U) / 2) := by
    have : (r * pow10 (e - 27) + y) / 2 * U = (r + y * U) / 2 := by
      conv => rhs; rw [← hrU]
      grind
    rw [← sq, this]
  constructor
  · intro h
    refine (unit_le hUU).2 ?_
    rw [mid]
    exact hc.1 (by have := (mul_cancel_iff hU0).1 h; rwa [hrU] at this)
  · intro h
    refine (unit_le hUU).2 ?_
    rw [mid]
    exact hc.2 (by have := (mul_cancel_iff hU0).1 h; rwa [hrU] at this)

theorem round_neg {x : Rat} (hx : 0 < x) : decRound (-x) = -(decRound x) := by
  unfold decRound
  rw [if_neg (by grind), if_pos (by grind), if_neg (Rat.ne_of_gt hx), if_neg (Rat.not_lt.2 (Rat.le_of_lt hx)), Rat.neg_neg]

theorem decimalSqrtOfFrac_spec : DecimalSqrtOf decimalSqrtOfFrac := by
  refine ⟨nearest, fun m => rfl, fun n m hn => (decimalSqrtSign_proven n m hn).2, fun n m hn hm h1 h2 => ?_, fun n hn => ?_⟩
  · have hM : (m : Rat) ≠ 0 := fun h => by have := Rat.intCast_eq_zero_iff.1 h; omega
    have iq : InExp ((n : Rat) / (-m : Int)) := ⟨Rat.le_trans (p10_le (by decide)) h1, Rat.le_of_lt (ltle h2 (p10_le (by decide)))⟩
    have e : (n : Rat) / m = -((n : Rat) / (-m : Int)) := by
      rw [Rat.intCast_neg]; grind
    obtain ⟨k, k1, -, hk, -, -⟩ := round_spec _ iq
    have hx : 0 < (n : Rat) / (-m : Int) := by have := p10_pos (-1000000); have := iq.1; grind
    have hneg : decRound ((n : Rat) / m) < 0 := by
      rw [e, round_neg hx, hk]
      have := Rat.mul_pos (Rat.natCast_pos.2 (show 0 < k by omega)) (show 0 < ulp28 ((n : Rat) / (-m : Int)) from p10_pos _)
      grind
    unfold decimalSqrtOfFrac
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [Dec.div, hM, if_false, if_pos hneg]
  · unfold decimalSqrtOfFrac
    have hN : (n : Rat) ≠ 0 := fun h => by have := Rat.intCast_eq_zero_iff.1 h; omega
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [Dec.div, show ((0 : Int) : Rat) = 0 by rfl, hN, if_true, if_false]

/-- `DecimalSqrtOf` of the model of the function. -/
def DecimalSqrtFrac : Prop := DecimalSqrtOf decimalSqrtOfFrac
theorem decimalSqrtFrac_proven : DecimalSqrtFrac := decimalSqrtOfFrac_spec

/-! ## Wrong functions -/

/-- The body with the two tests, the turn of the signs and the zero as parameters. -/
def sqrtWith (up lo : Rat → Rat → Bool) (turn : Bool) (zero : Py Rat) (n m : Int) : Py Rat :=
  if n = 0 then zero
  else
    let (n, m) := if n ≤ 0 ∧ turn then (-n, -m) else (n, m)
    match Dec.div (.fin (n : Rat)) (.fin (m : Rat)) with
    | .ok (.fin quot) =>
      if quot < 0 then .error (decInvalid "sqrt(-x), x > 0")
      else
        let root := decSqrtFin quot
        let plus := decNextPlus root
        let minus := decNextMinus root
        if up (4 * n) (m * ((root + plus) * (root + plus))) then .ok plus
        else if lo (4 * n) (m * ((root + minus) * (root + minus))) then .ok minus else .ok root
    | .ok _ => .error invalidOp
    | .error e => .error e

def gt' (a b : Rat) : Bool := decide (b < a)
def lt' (a b : Rat) : Bool := decide (a < b)

theorem refute {f : Int → Int → Py Rat} (n m : Int) (R y : Rat) (hn : 0 < n) (hm : 0 < m) (l1 : pow10 (-1) ≤ (n : Rat) / m)
    (l2 : (n : Rat) / m < pow10 1) (hf : f n m = .ok R) (hy : Dec28 y)
    (hbad : (R < y ∧ (R + y) / 2 * ((R + y) / 2) < (n : Rat) / m) ∨ (y < R ∧ (n : Rat) / m < (R + y) / 2 * ((R + y) / 2))) :
    ¬ DecimalSqrtOf f := by
  intro h
  obtain ⟨r, h1, -, h2⟩ := h.1 n m hn hm (Rat.le_trans (p10_le (by decide)) l1) (ltle l2 (p10_le (by decide)))
  rw [hf] at h1
  cases h1
  obtain ⟨a, b⟩ := h2 y hy
  rcases hbad with ⟨c, d⟩ | ⟨c, d⟩
  · exact absurd (a c) (Rat.not_le.2 d)
  · exact absurd (b c) (Rat.not_le.2 d)

def A6 : Rat := 9128709291752768557616163046 * pow10 (-28)
def B6 : Rat := 9128709291752768557616163047 * pow10 (-28)
def C6 : Rat := 1080123449734643371827661240 * pow10 (-27)
def D6 : Rat := 1080123449734643371827661239 * pow10 (-27)
theorem dB : Dec28 B6 := ⟨9128709291752768557616163047, -28, by decide, by decide, rfl⟩
theorem dD : Dec28 D6 := ⟨1080123449734643371827661239, -27, by decide, by decide, rfl⟩

/-- The root of the rounded quotient as it is. -/
theorem not_rootOnly : ¬ DecimalSqrtOf (sqrtWith (fun _ _ => false) (fun _ _ => false) true (.ok 0)) :=
  refute 5 6 A6 B6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) dB (by decide +kernel)
/-- No step up. -/
theorem not_noPlus : ¬ DecimalSqrtOf (sqrtWith (fun _ _ => false) lt' true (.ok 0)) :=
  refute 5 6 A6 B6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) dB (by decide +kernel)
/-- No step down. -/
theorem not_noMinus : ¬ DecimalSqrtOf (sqrtWith gt' (fun _ _ => false) true (.ok 0)) :=
  refute 7 6 C6 D6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) dD (by decide +kernel)
/-- Always a step up. -/
theorem not_always : ¬ DecimalSqrtOf (sqrtWith (fun _ _ => true) lt' true (.ok 0)) :=
  refute 7 6 (C6 + pow10 (-27)) D6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) dD (by decide +kernel)
/-- The tests the wrong way round. -/
theorem not_swapped : ¬ DecimalSqrtOf (sqrtWith lt' gt' true (.ok 0)) :=
  refute 7 6 (C6 + pow10 (-27)) D6 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) dD (by decide +kernel)
/-- Two negative numbers as they are: the tests multiplied by a negative `m`. -/
theorem not_noTurn : ¬ DecimalSqrtOf (sqrtWith gt' lt' false (.ok 0)) := fun h => by
  have := h.2.2.1 7 6 (by decide)
  revert this; decide +kernel
/-- A zero that raises. -/
theorem not_zero : ¬ DecimalSqrtOf (sqrtWith gt' lt' true (.error invalidOp)) := fun h => by
  have := h.2.1 1
  revert this; decide +kernel

end PyLean.CoreLibs.CalStat
