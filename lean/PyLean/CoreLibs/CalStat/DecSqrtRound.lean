import PyLean.CoreLibs.CalStat.DecSqrtExp

/-! `decRound` and `decSqrtFin` of the model of `Decimal` within half a unit in the last place. -/

namespace PyLean.CoreLibs.CalStat

open PyLean
open PyLean.Binary64 (natAbs_div_den)

theorem ltle {a b c : Rat} (h : a < b) (h2 : b ≤ c) : a < c := by grind
theorem lelt {a b c : Rat} (h : a ≤ b) (h2 : b < c) : a < c := by grind

theorem sq_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h h0
  have h2 := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ b by grind)
  grind

theorem sq_lt {a b : Rat} (hb : 0 ≤ b) (h : a * a < b * b) : a < b :=
  Rat.not_le.1 fun hc => absurd (sq_mono hb hc) (Rat.not_le.2 h)

theorem natFloor_spec {s : Rat} (h : 0 < s) : ((natFloor s : Nat) : Rat) ≤ s ∧ s < ((natFloor s + 1 : Nat) : Rat) := by
  obtain ⟨-, hd, hv⟩ := natAbs_div_den (Rat.ne_of_gt h)
  rw [if_neg (Rat.not_lt.2 (Rat.le_of_lt h))] at hv
  have hD : (0 : Rat) < (s.den : Rat) := Rat.natCast_pos.2 hd
  have hs : s * s.den = (s.num.natAbs : Rat) := by
    have g : ∀ N D : Rat, D ≠ 0 → N / D = s → s * D = N := by
      intro N D hD0 e
      rw [← e, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hD0, Rat.mul_one]
    exact g _ _ (Rat.ne_of_gt hD) hv
  unfold natFloor
  constructor
  · refine Rat.le_of_mul_le_mul_right (c := (s.den : Rat)) ?_ hD
    rw [hs, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.2 (Nat.div_mul_le_self _ _)
  · refine Rat.not_le.1 fun hc => ?_
    have := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hD)
    rw [hs, ← Rat.natCast_mul] at this
    have := Rat.natCast_le_natCast.1 this
    have := Nat.lt_div_mul_add (a := s.num.natAbs) hd
    rw [Nat.add_mul] at *
    omega

/-- The unit of the last of 28 digits. -/
def ulp28 (q : Rat) : Rat := pow10 (decExp q - 27)

theorem round_spec (q : Rat) (h : InExp q) :
    ∃ k : Nat, 10 ^ 27 ≤ k ∧ k ≤ 10 ^ 28 ∧ decRound q = (k : Rat) * ulp28 q ∧ q ≤ (k + 1 / 2) * ulp28 q ∧ (k - 1 / 2) * ulp28 q ≤ q := by
  obtain ⟨h1, h2⟩ := decExp_spec q h
  have hq : 0 < q := by have := p10_pos (decExp q); grind
  have hu : 0 < ulp28 q := p10_pos _
  have hi : ulp28 q * (ulp28 q)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hu)
  have hip : 0 < (ulp28 q)⁻¹ := Rat.inv_pos.2 hu
  have e1 : pow10 (decExp q) = 1000000000000000000000000000 * ulp28 q := by
    rw [ulp28, show decExp q = 27 + (decExp q - 27) by omega, p10_add, show 27 + (decExp q - 27) - 27 = decExp q - 27 by omega]
    congr 1
  have e2 : pow10 (decExp q + 1) = 10000000000000000000000000000 * ulp28 q := by rw [p10_succ, e1]; grind
  have hsq : (q / ulp28 q) * ulp28 q = q := by rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ (ulp28 q), hi, Rat.mul_one]
  have hs : 0 < q / ulp28 q := by rw [Rat.div_def]; exact Rat.mul_pos hq hip
  have lo : 1000000000000000000000000000 ≤ q / ulp28 q := by
    refine Rat.le_of_mul_le_mul_right (c := ulp28 q) ?_ hu; rw [hsq, ← e1]; exact h1
  have hi2 : q / ulp28 q < 10000000000000000000000000000 := by
    refine Rat.not_le.1 fun hc => ?_
    have := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hu)
    rw [hsq, ← e2] at this; grind
  obtain ⟨f1, f2⟩ := natFloor_spec hs
  have hval : decRound q = ((if q / ulp28 q - (natFloor (q / ulp28 q) : Rat) > mkRat 1 2 ∨
      (q / ulp28 q - (natFloor (q / ulp28 q) : Rat) = mkRat 1 2 ∧ natFloor (q / ulp28 q) % 2 = 1) then natFloor (q / ulp28 q) + 1
        else natFloor (q / ulp28 q) : Nat) : Rat) * ulp28 q := by
    unfold decRound
    rw [if_neg (Rat.ne_of_gt hq), if_neg (Rat.not_lt.2 (Rat.le_of_lt hq))]; rfl
  rw [show mkRat 1 2 = (1 / 2 : Rat) by decide +kernel] at hval
  generalize hm : natFloor (q / ulp28 q) = m at *
  generalize q / ulp28 q = s at *
  have m1 : 10 ^ 27 ≤ m := by
    have : ((10 ^ 27 : Nat) : Rat) < ((m + 1 : Nat) : Rat) := by
      rw [show ((10 ^ 27 : Nat) : Rat) = 1000000000000000000000000000 by decide +kernel]; grind
    have := Rat.natCast_lt_natCast.1 this; omega
  have m2 : m < 10 ^ 28 := by
    have : (m : Rat) < ((10 ^ 28 : Nat) : Rat) := by
      rw [show ((10 ^ 28 : Nat) : Rat) = 10000000000000000000000000000 by decide +kernel]; grind
    exact Rat.natCast_lt_natCast.1 this
  have back : ∀ x : Rat, s ≤ x → q ≤ x * ulp28 q := fun x hx => by
    have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hu); rwa [hsq] at this
  have back2 : ∀ x : Rat, x ≤ s → x * ulp28 q ≤ q := fun x hx => by
    have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hu); rwa [hsq] at this
  rw [Rat.natCast_add] at f2
  have one : ((1 : Nat) : Rat) = 1 := rfl
  rw [one] at f2
  have hH : (1 / 2 : Rat) + 1 / 2 = 1 := by decide +kernel
  generalize (1 / 2 : Rat) = H at *
  split at hval
  · rename_i hc
    refine ⟨m + 1, by omega, by omega, hval, back _ ?_, back2 _ ?_⟩ <;> rw [Rat.natCast_add, one] <;> grind
  · rename_i hc
    refine ⟨m, by omega, by omega, hval, back _ ?_, back2 _ ?_⟩ <;> grind

/-- What `Decimal.sqrt` rounds: a value `v` within `d` of the root, `d` at most `10 ** -34` of it, on the same side of every power
of ten as the root. -/
theorem sqrt_spec (Q : Rat) (h : InExp Q) : ∃ v d : Rat, decSqrtFin Q = decRound v ∧ InExp v ∧ 0 < d ∧
    10000000000000000000000000000000000 * d ≤ v ∧ (v - d) * (v - d) ≤ Q ∧ Q ≤ (v + d) * (v + d) ∧
    (∀ z, pow10 z ≤ v → pow10 z * pow10 z ≤ Q) ∧ (∀ z, v < pow10 z → Q < pow10 z * pow10 z) := by
  obtain ⟨h1, h2⟩ := decExp_spec Q h
  have hq : 0 < Q := by have := p10_pos (decExp Q); grind
  have r1 := p10_lt_iff.1 (show pow10 (-1000000) < pow10 (decExp Q + 1) by have := h.1; grind)
  have r2 := p10_le_iff.1 (show pow10 (decExp Q) ≤ pow10 1000000 by have := h.2; grind)
  generalize hp : (34 : Int) - decExp Q / 2 = p
  have hd : 0 < pow10 (-p) := p10_pos _
  have hc : Q * pow10 (2 * p) * (pow10 (-p) * pow10 (-p)) = Q := by
    rw [← p10_add, Rat.mul_assoc, ← p10_add, show 2 * p + (-p + -p) = 0 by omega, p10_zero, Rat.mul_one]
  have hsp : 0 < Q * pow10 (2 * p) := Rat.mul_pos hq (p10_pos _)
  obtain ⟨f1, f2⟩ := natFloor_spec hsp
  obtain ⟨r, hr, r3, r4⟩ := MathInt.isqrtFloorSqrt_proven (natFloor (Q * pow10 (2 * p)))
  have slo : ((10 ^ 68 : Nat) : Rat) ≤ Q * pow10 (2 * p) := by
    have a := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (p10_pos (2 * p)))
    rw [← p10_add] at a
    have b := p10_le (show ((68 : Nat) : Int) ≤ decExp Q + 2 * p by omega)
    rw [p10_nat] at b; exact Rat.le_trans b a
  have shi : Q * pow10 (2 * p) < ((10 ^ 70 : Nat) : Rat) := by
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h2) (Rat.le_of_lt (p10_pos (2 * p)))
    have a' : Q * pow10 (2 * p) < pow10 (decExp Q + 1) * pow10 (2 * p) := by
      refine Rat.lt_of_le_of_ne a fun he => ?_
      have := p10_pos (2 * p)
      have hz := congrArg (· * pow10 (-(2 * p))) he
      simp only [Rat.mul_assoc, p10_neg_mul, Rat.mul_one] at hz
      grind
    rw [← p10_add] at a'
    have b := p10_le (show decExp Q + 1 + 2 * p ≤ ((70 : Nat) : Int) by omega)
    rw [p10_nat] at b; grind
  have rlo : 10 ^ 34 ≤ r := by
    refine Nat.not_lt.1 fun hc => ?_
    have a := Rat.natCast_lt_natCast.1 (lelt slo f2)
    have b := Nat.mul_le_mul hc hc
    have : (10 ^ 34 : Nat) * 10 ^ 34 = 10 ^ 68 := by decide +kernel
    have b' : (r + 1) * (r + 1) ≤ 10 ^ 34 * 10 ^ 34 := b
    omega
  have rhi : r < 10 ^ 35 := by
    refine Nat.not_le.1 fun hc => ?_
    have a := Rat.natCast_lt_natCast.1 (show ((natFloor (Q * pow10 (2 * p)) : Nat) : Rat) < ((10 ^ 70 : Nat) : Rat) by grind)
    have b := Nat.mul_le_mul hc hc
    have : (10 ^ 35 : Nat) * 10 ^ 35 = 10 ^ 70 := by decide +kernel
    omega
  have s1 : ((r : Nat) : Rat) * r ≤ Q * pow10 (2 * p) := by
    rw [← Rat.natCast_mul]; exact Rat.le_trans (Rat.natCast_le_natCast.2 r3) f1
  have s2 : Q * pow10 (2 * p) < ((r : Nat) + 1 : Rat) * (r + 1) := by
    have : ((natFloor (Q * pow10 (2 * p)) + 1 : Nat) : Rat) ≤ (((r + 1) * (r + 1) : Nat) : Rat) := Rat.natCast_le_natCast.2 r4
    rw [Rat.natCast_mul, Rat.natCast_add r 1] at this
    exact ltle f2 this
  have R1 : (10000000000000000000000000000000000 : Rat) ≤ r := by
    have := Rat.natCast_le_natCast.2 rlo
    rwa [show ((10 ^ 34 : Nat) : Rat) = 10000000000000000000000000000000000 by decide +kernel] at this
  have R2 : (r : Rat) + 1 ≤ 100000000000000000000000000000000000 := by
    have := Rat.natCast_le_natCast.2 (show r + 1 ≤ 10 ^ 35 from rhi)
    rw [show ((10 ^ 35 : Nat) : Rat) = 100000000000000000000000000000000000 by decide +kernel, Rat.natCast_add] at this
    exact this
  -- the value before the last rounding is `t * d` with `r <= t < r + 1`
  obtain ⟨t, hv, t1, t2, t3, t4⟩ : ∃ t : Rat, decSqrtFin Q = decRound (t * pow10 (-p)) ∧ (r : Rat) ≤ t ∧ t < r + 1 ∧
      (t - 1) * (t - 1) ≤ Q * pow10 (2 * p) ∧ Q * pow10 (2 * p) ≤ (t + 1) * (t + 1) := by
    have hdef : decSqrtFin Q = decRound (((if (decide ((r * r : Nat) = natFloor (Q * pow10 (2 * p))) && decide ((Q * pow10 (2 * p)).den = 1)) = true
        then r else r * 10 + 1 : Nat) : Rat) * pow10 (if (decide ((r * r : Nat) = natFloor (Q * pow10 (2 * p))) &&
          decide ((Q * pow10 (2 * p)).den = 1)) = true then -p else -p - 1)) := by
      unfold decSqrtFin
      rw [if_neg (Rat.ne_of_gt hq)]
      simp only [hp, hr]
    split at hdef
    · refine ⟨r, hdef, Rat.le_refl, by grind, ?_, ?_⟩
      · exact Rat.le_trans (sq_mono (by grind) (by grind)) s1
      · grind
    · refine ⟨r + 1 / 10, ?_, by grind, by grind, ?_, ?_⟩
      · rw [hdef]; congr 1
        have : pow10 (-p) = 10 * pow10 (-p - 1) := by rw [← p10_succ]; congr 1; omega
        rw [this, Rat.natCast_add, Rat.natCast_mul, show ((10 : Nat) : Rat) = 10 by rfl, show ((1 : Nat) : Rat) = 1 by rfl]
        grind
      · exact Rat.le_trans (sq_mono (by grind) (by grind)) s1
      · exact Rat.le_trans (Rat.le_of_lt s2) (sq_mono (by grind) (by grind))
  have dd : 0 ≤ pow10 (-p) * pow10 (-p) := Rat.le_of_lt (Rat.mul_pos hd hd)
  have scale : ∀ x : Rat, x * x ≤ Q * pow10 (2 * p) → (x * pow10 (-p)) * (x * pow10 (-p)) ≤ Q := fun x hx => by
    have := Rat.mul_le_mul_of_nonneg_right hx dd
    rw [hc] at this; grind
  have scale2 : ∀ x : Rat, Q * pow10 (2 * p) ≤ x * x → Q ≤ (x * pow10 (-p)) * (x * pow10 (-p)) := fun x hx => by
    have := Rat.mul_le_mul_of_nonneg_right hx dd
    rw [hc] at this; grind
  have ten : ∀ z : Int, 0 ≤ z + p → pow10 z = ((10 ^ (z + p).toNat : Nat) : Rat) * pow10 (-p) := fun z hz => by
    rw [← p10_nat, ← p10_add]; congr 1; omega
  have tle : ∀ a b : Rat, a ≤ b → a * pow10 (-p) ≤ b * pow10 (-p) := fun a b hab =>
    Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt hd)
  refine ⟨t * pow10 (-p), pow10 (-p), hv, ⟨?_, ?_⟩, hd, tle _ _ (by grind), ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have a := tle _ _ (show ((10 ^ 34 : Nat) : Rat) ≤ t by
      rw [show ((10 ^ 34 : Nat) : Rat) = 10000000000000000000000000000000000 by decide +kernel]; grind)
    rw [← p10_nat, ← p10_add] at a
    exact Rat.le_trans (p10_le (by omega)) a
  · have a := tle _ _ (show t ≤ ((10 ^ 35 : Nat) : Rat) by
      rw [show ((10 ^ 35 : Nat) : Rat) = 100000000000000000000000000000000000 by decide +kernel]; grind)
    rw [← p10_nat, ← p10_add] at a
    exact Rat.le_trans a (p10_le (by omega))
  · have := scale _ t3; grind
  · have := scale2 _ t4; grind
  · by_cases hz0 : 0 ≤ z + p
    · rw [ten z hz0] at hz ⊢
      have a : ((10 ^ (z + p).toNat : Nat) : Rat) ≤ t := Rat.le_of_mul_le_mul_right hz hd
      have b : 10 ^ (z + p).toNat ≤ r := by
        have : ((10 ^ (z + p).toNat : Nat) : Rat) < ((r + 1 : Nat) : Rat) := by
          rw [Rat.natCast_add]; exact lelt a t2
        have := Rat.natCast_lt_natCast.1 this; omega
      refine scale _ (Rat.le_trans ?_ s1)
      exact sq_mono Rat.natCast_nonneg (Rat.natCast_le_natCast.2 b)
    · have a := p10_le (show z ≤ -p by omega)
      have b := sq_mono (Rat.le_of_lt (p10_pos z)) a
      have c := scale 1 (by have := sq_mono (show (0 : Rat) ≤ 1 by decide) (show (1 : Rat) ≤ r by grind); grind)
      grind
  · by_cases hz0 : 0 ≤ z + p
    · rw [ten z hz0] at hz ⊢
      have a : t < ((10 ^ (z + p).toNat : Nat) : Rat) := Rat.not_le.1 fun hc => absurd (tle _ _ hc) (Rat.not_le.2 hz)
      have b : r + 1 ≤ 10 ^ (z + p).toNat := Rat.natCast_lt_natCast.1 (lelt t1 a)
      have b' : ((r : Nat) : Rat) + 1 ≤ ((10 ^ (z + p).toNat : Nat) : Rat) := by
        have := Rat.natCast_le_natCast.2 b; rwa [Rat.natCast_add] at this
      have c := ltle s2 (sq_mono (by grind) b')
      refine Rat.not_le.1 fun hc2 => ?_
      have c3 := Rat.mul_lt_mul_of_pos_right c (Rat.mul_pos hd hd)
      rw [hc] at c3; grind
    · have a := p10_le (show z ≤ -p by omega)
      have := tle _ _ (show (1 : Rat) ≤ t by grind)
      grind

end PyLean.CoreLibs.CalStat
