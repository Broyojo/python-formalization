import PyLean.CoreLibs.CalStat.StatFlt

/-!
The decimal exponent `decExp` of the model of `Decimal`: `10 ** decExp q <= q < 10 ** (decExp q + 1)` for every `q` between
`10 ** -1000000` and `10 ** 1000000`, the exponents of the default context.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean
open PyLean.Binary64 (pw pw_pos pw_natCast pw_neg natAbs_div_den floorLog2Q_spec)

theorem p10_eq (e : Int) : pow10 e = (10 : Rat) ^ e := by
  unfold pow10
  split
  · rename_i h
    have : e = ((e.toNat : Nat) : Int) := by omega
    conv => rhs; rw [this]
    rw [Rat.zpow_natCast]; simp
  · rename_i h
    have : e = -(((-e).toNat : Nat) : Int) := by omega
    conv => rhs; rw [this]
    rw [Rat.zpow_neg, Rat.zpow_natCast, Rat.mkRat_eq_div]
    simp [Rat.div_def]

theorem p10_pos (e : Int) : 0 < pow10 e := by rw [p10_eq]; exact Rat.zpow_pos (by decide)
theorem p10_add (a b : Int) : pow10 (a + b) = pow10 a * pow10 b := by
  rw [p10_eq, p10_eq, p10_eq]; exact Rat.zpow_add (by decide) a b
theorem p10_zero : pow10 0 = 1 := by decide +kernel
theorem p10_nat (k : Nat) : pow10 (k : Int) = ((10 ^ k : Nat) : Rat) := by
  unfold pow10; rw [if_pos (by omega)]; simp
theorem p10_neg_mul (a : Int) : pow10 a * pow10 (-a) = 1 := by
  rw [← p10_add, show a + -a = 0 by omega, p10_zero]

theorem p10_le {a b : Int} (h : a ≤ b) : pow10 a ≤ pow10 b := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  rw [← hk, p10_add, p10_nat]
  have h1 : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.2 (Nat.one_le_pow k 10 (by decide)); simpa using this
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (p10_pos a))
  rwa [Rat.mul_one] at this

theorem p10_succ (a : Int) : pow10 (a + 1) = 10 * pow10 a := by
  rw [p10_add, show pow10 1 = 10 by decide +kernel, Rat.mul_comm]

theorem p10_lt {a b : Int} (h : a < b) : pow10 a < pow10 b := by
  have h1 := p10_le (show a + 1 ≤ b by omega)
  have h2 := p10_pos a
  rw [p10_succ] at h1; grind

theorem p10_le_iff {a b : Int} : pow10 a ≤ pow10 b ↔ a ≤ b :=
  ⟨fun h => Int.not_lt.1 fun h2 => absurd (p10_lt h2) (Rat.not_lt.2 h), p10_le⟩

theorem p10_lt_iff {a b : Int} : pow10 a < pow10 b ↔ a < b :=
  ⟨fun h => Int.not_le.1 fun h2 => absurd (p10_le h2) (Rat.not_le.2 h), p10_lt⟩

/-! ## Powers of two between powers of ten -/

theorem two_ten_up : 2 ^ 100000 ≤ 10 ^ 30103 := by decide +kernel
theorem two_ten_lo : 10 ^ 3010299 ≤ 2 ^ 10000000 := by decide +kernel

theorem two_le_ten (l k : Nat) (h : 30103 * l ≤ 100000 * k) : 2 ^ l ≤ 10 ^ k := by
  refine (Nat.pow_le_pow_iff_left (n := 100000) (by decide)).1 ?_
  calc (2 ^ l) ^ 100000 = (2 ^ 100000) ^ l := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (10 ^ 30103) ^ l := Nat.pow_le_pow_left two_ten_up l
    _ = 10 ^ (30103 * l) := (Nat.pow_mul 10 30103 l).symm
    _ ≤ 10 ^ (100000 * k) := Nat.pow_le_pow_right (by decide) h
    _ = (10 ^ k) ^ 100000 := by rw [← Nat.pow_mul, Nat.mul_comm]

theorem ten_le_two (l k : Nat) (h : 10000000 * k ≤ 3010299 * l) : 10 ^ k ≤ 2 ^ l := by
  refine (Nat.pow_le_pow_iff_left (n := 10000000) (by decide)).1 ?_
  calc (10 ^ k) ^ 10000000 = 10 ^ (10000000 * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 10 ^ (3010299 * l) := Nat.pow_le_pow_right (by decide) h
    _ = (10 ^ 3010299) ^ l := Nat.pow_mul 10 3010299 l
    _ ≤ (2 ^ 10000000) ^ l := Nat.pow_le_pow_left two_ten_lo l
    _ = (2 ^ l) ^ 10000000 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

theorem inv_le {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have h2 : b * b⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  have h3 : 0 < a⁻¹ := Rat.inv_pos.2 ha
  have h4 : 0 < b⁻¹ := Rat.inv_pos.2 hb
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos h3 h4))
  have e1 : a * (a⁻¹ * b⁻¹) = b⁻¹ := by rw [← Rat.mul_assoc, h1, Rat.one_mul]
  have e2 : b * (a⁻¹ * b⁻¹) = a⁻¹ := by rw [Rat.mul_comm a⁻¹, ← Rat.mul_assoc, h2, Rat.one_mul]
  rwa [e1, e2] at this

theorem p10_neg (a : Int) : pow10 (-a) = (pow10 a)⁻¹ := by rw [p10_eq, p10_eq, Rat.zpow_neg]

/-- `10 ** (a - 1) <= 2 ** l <= 10 ** (a + 2)` for `a = floor(l * 0.30103)`. -/
theorem two_between (l : Int) (h : -4000000 ≤ l) (h2 : l ≤ 4000000) :
    pow10 (l * 30103 / 100000 - 1) ≤ pw l ∧ pw l ≤ pow10 (l * 30103 / 100000 + 2) := by
  rcases Int.le_total 0 l with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [pw_natCast]
    constructor
    · by_cases hn : 30103 * n / 100000 = 0
      · have h1 : pow10 ((n : Int) * 30103 / 100000 - 1) ≤ pow10 0 := p10_le (by omega)
        have h3 : (1 : Rat) ≤ ((2 ^ n : Nat) : Rat) := by
          have := Rat.natCast_le_natCast.2 (Nat.one_le_pow n 2 (by decide)); simpa using this
        rw [p10_zero] at h1; exact Rat.le_trans h1 h3
      · have e : (n : Int) * 30103 / 100000 - 1 = ((30103 * n / 100000 - 1 : Nat) : Int) := by omega
        rw [e, p10_nat]
        exact Rat.natCast_le_natCast.2 (ten_le_two _ _ (by omega))
    · have e : (n : Int) * 30103 / 100000 + 2 = ((30103 * n / 100000 + 2 : Nat) : Int) := by omega
      rw [e, p10_nat]
      exact Rat.natCast_le_natCast.2 (two_le_ten _ _ (by omega))
  · obtain ⟨n, hn⟩ : ∃ n : Nat, l = -(n : Int) := ⟨(-l).toNat, by omega⟩
    subst hn
    rw [pw_neg, pw_natCast]
    have hp : 0 < ((2 ^ n : Nat) : Rat) := Rat.natCast_pos.2 (Nat.two_pow_pos n)
    constructor
    · have e : -(n : Int) * 30103 / 100000 - 1 = -((1 - (-(n : Int) * 30103 / 100000)).toNat : Int) := by omega
      rw [e, p10_neg, p10_nat]
      exact inv_le hp (Rat.natCast_le_natCast.2 (two_le_ten _ _ (by omega)))
    · by_cases hk : -(n : Int) * 30103 / 100000 + 2 ≤ 0
      · have e : -(n : Int) * 30103 / 100000 + 2 = -((-(-(n : Int) * 30103 / 100000 + 2)).toNat : Int) := by omega
        rw [e, p10_neg, p10_nat]
        exact inv_le (Rat.natCast_pos.2 (Nat.pow_pos (by decide))) (Rat.natCast_le_natCast.2 (ten_le_two _ _ (by omega)))
      · have h1 : pow10 0 ≤ pow10 (-(n : Int) * 30103 / 100000 + 2) := p10_le (by omega)
        rw [p10_zero] at h1
        have h3 : (1 : Rat) ≤ ((2 ^ n : Nat) : Rat) := by
          have := Rat.natCast_le_natCast.2 (Nat.one_le_pow n 2 (by decide)); simpa using this
        have h4 := inv_le (by decide) h3
        rw [show (1 : Rat)⁻¹ = 1 by decide +kernel] at h4
        exact Rat.le_trans h4 h1

/-! ## The exponent -/

theorem go_eq (q : Rat) (x : Int) (h1 : pow10 x ≤ q) (h2 : q < pow10 (x + 1)) : ∀ (f : Nat) (e : Int), x ≤ e + f → e ≤ x + f →
    decExp.go q f e = x
  | 0, e, a, b => by unfold decExp.go; omega
  | f + 1, e, a, b => by
    unfold decExp.go
    split
    · rename_i h
      have := p10_lt_iff.1 (show pow10 (e + 1) < pow10 (x + 1) by grind)
      exact go_eq q x h1 h2 f (e + 1) (by omega) (by omega)
    · rename_i h
      split
      · rename_i h3
        have := p10_lt_iff.1 (show pow10 x < pow10 e by grind)
        exact go_eq q x h1 h2 f (e - 1) (by omega) (by omega)
      · rename_i h3
        have a1 := p10_lt_iff.1 (show pow10 e < pow10 (x + 1) by grind)
        have a2 := p10_lt_iff.1 (show pow10 x < pow10 (e + 1) by grind)
        omega

theorem exists_exp (q : Rat) (a : Int) : ∀ k : Nat, pow10 a ≤ q → q < pow10 (a + k) →
    ∃ x, a ≤ x ∧ x < a + k ∧ pow10 x ≤ q ∧ q < pow10 (x + 1)
  | 0, h, h2 => by simp at h2; grind
  | k + 1, h, h2 => by
    by_cases h3 : q < pow10 (a + k)
    · obtain ⟨x, b1, b2, b3, b4⟩ := exists_exp q a k h h3
      exact ⟨x, b1, by omega, b3, b4⟩
    · refine ⟨a + k, by omega, by omega, Rat.not_lt.1 h3, ?_⟩
      rw [show a + (k : Int) + 1 = a + ((k + 1 : Nat) : Int) by omega]; exact h2

/-- Of the size that a `Decimal` of the default context has. -/
def InExp (q : Rat) : Prop := pow10 (-1000000) ≤ q ∧ q ≤ pow10 1000000

theorem pw_mono_lt {a b : Int} (h : pw a < pw b) : a < b :=
  Int.not_le.1 fun h2 => absurd (Binary64.pw_le h2) (Rat.not_le.2 h)

theorem decExp_spec (q : Rat) (h : InExp q) : pow10 (decExp q) ≤ q ∧ q < pow10 (decExp q + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hq : 0 < q := by have := p10_pos (-1000000); grind
  obtain ⟨hn, -, hv⟩ := natAbs_div_den (Rat.ne_of_gt hq)
  rw [if_neg (Rat.not_lt.2 (Rat.le_of_lt hq))] at hv
  have hfl := floorLog2Q_spec hn q.den_pos
  rw [hv, ← floorLog2_eq] at hfl
  generalize hL : Flt.floorLog2 q.num.natAbs q.den = l at hfl
  obtain ⟨f1, f2⟩ := hfl
  have big : pow10 1000000 ≤ pw 3400000 := by
    rw [show (1000000 : Int) = ((1000000 : Nat) : Int) by rfl, show (3400000 : Int) = ((3400000 : Nat) : Int) by rfl, p10_nat, pw_natCast]
    exact Rat.natCast_le_natCast.2 (ten_le_two _ _ (by decide))
  have small : pw (-3400000) ≤ pow10 (-1000000) := by
    rw [pw_neg, p10_neg]; exact inv_le (p10_pos _) big
  have l1 : l ≤ 3400000 := by
    refine Int.not_lt.1 fun hc => ?_
    have := Binary64.pw_le (show (3400000 : Int) + 1 ≤ l by omega)
    rw [Binary64.pw_succ] at this
    have := pw_pos 3400000
    grind
  have l2 : -3400001 ≤ l := by
    refine Int.not_lt.1 fun hc => ?_
    have := Binary64.pw_le (show l + 1 ≤ (-3400000 : Int) by omega)
    grind
  have b1 := (two_between l (by omega) (by omega)).1
  have b2 := (two_between (l + 1) (by omega) (by omega)).2
  have b3 : pow10 ((l + 1) * 30103 / 100000 + 2) < pow10 (l * 30103 / 100000 - 1 + (5 : Nat)) := p10_lt (by omega)
  obtain ⟨x, x1, x2, x3, x4⟩ := exists_exp q (l * 30103 / 100000 - 1) 5 (by grind) (by grind)
  have e : decExp q = x := by
    unfold decExp
    simp only [hL]
    exact go_eq q x x3 x4 8 _ (by omega) (by omega)
  rw [e]; exact ⟨x3, x4⟩

theorem decExp_eq {q : Rat} (h : InExp q) {x : Int} (h1 : pow10 x ≤ q) (h2 : q < pow10 (x + 1)) : decExp q = x := by
  obtain ⟨a, b⟩ := decExp_spec q h
  have := p10_lt_iff.1 (show pow10 x < pow10 (decExp q + 1) by grind)
  have := p10_lt_iff.1 (show pow10 (decExp q) < pow10 (x + 1) by grind)
  omega

end PyLean.CoreLibs.CalStat
