import PyLean.CoreLibs.CalStat.StatFlt
import PyLean.MathInt.FltEft

/-!
The rounding error of the float model `Flt`: half a unit in the last place, for `+ - * /` and `fma`, and the exact operations.
-/

namespace PyLean.CoreLibs.CalStat.SqrtP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid sterbenzQ)

/-- Half of the least subnormal, `2 ** -1075`. -/
def eta : Rat := pw (-1075)
theorem eta_pos : 0 < eta := pw_pos _
theorem two_eta : pw (-1074) = 2 * eta := by
  show pw (-1074) = 2 * pw (-1075)
  rw [show (-1074 : Int) = -1075 + 1 by omega, Binary64.pw_succ]

/-- The magnitude that `ofRat` rounds to. -/
def mag (q : Rat) : Rat := ((Flt.roundMag q.num.natAbs q.den).1 : Rat) * pw (Flt.roundMag q.num.natAbs q.den).2

theorem mag_nearest {q : Rat} (hq : q ≠ 0) {y : Rat} (hy : Rep binary64 y) : Rat.abs (Rat.abs q - mag q) ≤ Rat.abs (Rat.abs q - y) := by
  have := roundMag_nearest hq hy
  rw [pow2_eq] at this
  rw [abs_eq_ite q]; exact this

theorem mag_half {q : Rat} (hq : q ≠ 0) :
    Rat.abs (Rat.abs q - mag q) ≤ eta ∨ Rat.abs (Rat.abs q - mag q) ≤ 1 / 9007199254740992 * Rat.abs q := by
  obtain ⟨hn, hd, hv⟩ := natAbs_div_den hq
  rw [← abs_eq_ite] at hv
  unfold mag
  rw [roundMag_eq]; dsimp only
  rw [← hv]
  generalize q.num.natAbs = n at hn ⊢
  generalize q.den = d at hd ⊢
  obtain ⟨s1, s2, s3⟩ := roundExp_spec binary64 (by decide) hn hd
  generalize roundExp binary64 n d = e at *
  obtain ⟨d1, d2, d3⟩ := divPow2_spec (n := n) hd e
  have n0 := roundInt_nearest (q := (divPow2 n d e).1) d1 d2 ((divPow2 n d e).1 : Int)
  have n1 := roundInt_nearest (q := (divPow2 n d e).1) d1 d2 (((divPow2 n d e).1 : Int) + 1)
  rw [d3] at n0 n1
  have fl : ((divPow2 n d e).1 : Rat) ≤ (n : Rat) / d / pw e := by
    rw [← d3]
    have : (0 : Rat) ≤ ((divPow2 n d e).2.1 : Rat) / ((divPow2 n d e).2.2 : Nat) :=
      (frac_facts d1 d2).1
    grind
  have fu : (n : Rat) / d / pw e < ((divPow2 n d e).1 : Rat) + 1 := by
    rw [← d3]
    have : ((divPow2 n d e).2.1 : Rat) / ((divPow2 n d e).2.2 : Nat) < 1 := by
      rw [Rat.div_lt_iff (by exact_mod_cast d1), Rat.one_mul]; exact_mod_cast d2
    grind
  generalize roundInt _ _ _ = m at *
  generalize (divPow2 n d e).1 = a at *
  have hp := pw_pos e
  have hx : (n : Rat) / d = ((n : Rat) / d / pw e) * pw e := (Rat.div_mul_cancel (Rat.ne_of_gt hp)).symm
  generalize hX : (n : Rat) / d / pw e = x at *
  rw [hx] at s2 ⊢
  have hh : Rat.abs (x - (m : Rat)) ≤ 1 / 2 := by
    push_cast at n0 n1
    rw [abs_eq_ite] at n0 n1 ⊢
    rw [abs_eq_ite] at n0 n1
    split at n0 <;> split at n0 <;> split at n1 <;> split at n1 <;> grind
  have he : Rat.abs (x * pw e - (m : Rat) * pw e) = Rat.abs (x - m) * pw e := by
    rw [← Binary64.abs_mul_pos _ hp]; congr 1; grind
  rw [he]
  have hle : Rat.abs (x - m) * pw e ≤ 1 / 2 * pw e := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt hp)
  rcases s2 with h | h
  · left
    have : e = -1074 := h
    rw [this, two_eta] at hle ⊢; grind
  · right
    have h2 : pw (e + 52) ≤ x * pw e := h
    rw [pw_add, show pw 52 = 4503599627370496 by decide +kernel] at h2
    grind

theorem mag_nonneg (q : Rat) : 0 ≤ mag q := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))

theorem abs_abs (q : Rat) : Rat.abs (Rat.abs q) = Rat.abs q := abs_of_nonneg (abs_nonneg q)

theorem limit_eq : overflowLimit = pw 1024 - pw 970 := by decide +kernel
theorem maxRep : Rep binary64 (pw 1024 - pw 971) := ⟨2 ^ 53 - 1, 971, by decide, by decide, .inl (by decide +kernel)⟩
theorem pwRep {k : Int} (h : -1074 ≤ k) : Rep binary64 (pw k) := ⟨1, k, by decide, by simp [Binary64.Fmt.etiny, binary64]; omega, .inl (by simp)⟩

theorem mag_lt {q : Rat} (hq : q ≠ 0) (h : Rat.abs q < overflowLimit) : mag q < pw 1024 := by
  have n := mag_nearest hq maxRep
  rw [limit_eq] at h
  have e1 : pw 971 = 2 * pw 970 := by decide +kernel
  have e2 : 0 < pw 970 := pw_pos _
  have e3 : pw 971 < pw 1024 := by decide +kernel
  rw [abs_eq_ite (Rat.abs q - mag q), abs_eq_ite (Rat.abs q - _)] at n
  split at n <;> split at n <;> grind

/-- The value of a rounded number. -/
def R (q : Rat) : Rat := (Flt.ofRat q).toRat

theorem ofRat_of {q : Rat} (hq : q ≠ 0) (h : mag q < pw 1024) :
    (Flt.ofRat q).isFinite = true ∧ R q = if q < 0 then -mag q else mag q := by
  unfold R Flt.ofRat
  rw [if_neg hq]
  unfold mag at h ⊢
  generalize Flt.roundMag q.num.natAbs q.den = r at *
  obtain ⟨m, e⟩ := r
  dsimp only at h ⊢
  split
  · rename_i h0; subst h0; refine ⟨rfl, ?_⟩; simp [Flt.toRat]
  · rw [pow2_eq, pow2_eq, if_neg (by grind)]
    refine ⟨rfl, ?_⟩; simp [Flt.toRat]

theorem fin_of {q : Rat} (h : Rat.abs q < overflowLimit) : (Flt.ofRat q).isFinite = true := by
  by_cases hq : q = 0
  · subst hq; rfl
  · exact (ofRat_of hq (mag_lt hq h)).1

theorem R_zero : R 0 = 0 := rfl

theorem abs_R {q : Rat} (hq : q ≠ 0) (h : Rat.abs q < overflowLimit) : Rat.abs (q - R q) = Rat.abs (Rat.abs q - mag q) := by
  rw [(ofRat_of hq (mag_lt hq h)).2, abs_eq_ite q]
  split
  · rw [← abs_neg]; congr 1; grind
  · rfl

theorem R_nearest {q y : Rat} (h : Rat.abs q < overflowLimit) (hy : Rep binary64 y) : Rat.abs (q - R q) ≤ Rat.abs (q - y) := by
  by_cases hq : q = 0
  · subst hq; rw [R_zero, show (0 : Rat) - 0 = 0 by grind]; exact abs_nonneg _
  · rw [abs_R hq h]
    by_cases h0 : q < 0
    · have := mag_nearest hq (rep_neg hy)
      rw [show Rat.abs (q - y) = Rat.abs (Rat.abs q - -y) by rw [abs_eq_ite q, if_pos h0, ← abs_neg]; congr 1; grind]; exact this
    · have := mag_nearest hq hy
      rw [show Rat.abs (q - y) = Rat.abs (Rat.abs q - y) by rw [abs_eq_ite q, if_neg h0]]; exact this

/-- Half a unit in the last place: relative, or half of the least subnormal. -/
theorem R_err {q : Rat} (h : Rat.abs q < overflowLimit) :
    Rat.abs (q - R q) ≤ eta ∨ Rat.abs (q - R q) ≤ 1 / 9007199254740992 * Rat.abs q := by
  by_cases hq : q = 0
  · subst hq; left; rw [R_zero, show Rat.abs (0 - 0) = 0 by decide +kernel]; exact Rat.le_of_lt eta_pos
  · rw [abs_R hq h]; exact mag_half hq

theorem R_err' {q : Rat} (h : Rat.abs q < overflowLimit) : Rat.abs (q - R q) ≤ 1 / 9007199254740992 * Rat.abs q + eta := by
  have := eta_pos; have := abs_nonneg q
  rcases R_err h with h | h <;> grind

theorem R_exact' {q : Rat} (h : Rat.abs q < pw 1024) (hr : Rep binary64 q) : R q = q := by
  by_cases hq : q = 0
  · subst hq; rfl
  · unfold R; rw [ofRat_exact hq hr (by rw [pow2_eq]; exact h)]; rfl
theorem lim_lt : overflowLimit < pw 1024 := by decide +kernel
theorem R_exact {q : Rat} (h : Rat.abs q < overflowLimit) (hr : Rep binary64 q) : R q = q := R_exact' (by have := lim_lt; grind) hr

/-- The value of a finite float is a number of the format. -/
theorem R_rep {q : Rat} (h : Rat.abs q < overflowLimit) : Rep binary64 (R q) := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, 0, by decide, by decide, .inl (by rw [R_zero]; simp)⟩
  have hm : Rep binary64 (mag q) := by
    obtain ⟨hn, hd, hv⟩ := natAbs_div_den hq
    unfold mag; rw [roundMag_eq]; dsimp only
    generalize q.num.natAbs = n at hn ⊢
    generalize q.den = d at hd ⊢
    obtain ⟨s1, s2, s3⟩ := roundExp_spec binary64 (by decide) hn hd
    generalize roundExp binary64 n d = e at *
    obtain ⟨d1, d2, d3⟩ := divPow2_spec (n := n) hd e
    have hp := pw_pos e
    have ha : (divPow2 n d e).1 < 2 ^ 53 := by
      have h0 : (0 : Rat) ≤ ((divPow2 n d e).2.1 : Rat) / ((divPow2 n d e).2.2 : Nat) := (frac_facts d1 d2).1
      have h1 : (n : Rat) / d / pw e < ((2 ^ 53 : Nat) : Rat) := by
        rw [Rat.div_lt_iff hp, ← pw_natCast, ← pw_add, Int.add_comm]; exact s1
      have : ((divPow2 n d e).1 : Rat) < ((2 ^ 53 : Nat) : Rat) := by grind
      exact Rat.natCast_lt_natCast.1 this
    have hc := Binary64.roundInt_cases (divPow2 n d e).1 (divPow2 n d e).2.1 (divPow2 n d e).2.2
    generalize roundInt _ _ _ = m at *
    by_cases hm : m < 2 ^ 53
    · exact ⟨m, e, hm, s3, .inl rfl⟩
    · have : m = 2 ^ 53 := by omega
      refine ⟨1, 53 + e, by decide, by omega, .inl ?_⟩
      rw [this, pw_add, show pw 53 = ((2 ^ 53 : Nat) : Rat) by decide +kernel]; simp
  rw [(ofRat_of hq (mag_lt hq h)).2]
  split
  · exact rep_neg hm
  · exact hm

/-! ### The operations -/

/-- A finite float with this value, which is a number of the format in range. -/
def Is (x : Flt) (q : Rat) : Prop := x.isFinite = true ∧ x.toRat = q ∧ Rep binary64 q ∧ Rat.abs q < pw 1024

theorem lim_pos : 0 < overflowLimit := by decide +kernel

theorem R_lt {q : Rat} (h : Rat.abs q < overflowLimit) : Rat.abs (R q) < pw 1024 := by
  by_cases hq : q = 0
  · subst hq; exact pw_pos _
  have m0 := mag_nonneg q
  have m1 := mag_lt hq h
  rw [(ofRat_of hq m1).2]
  split
  · rw [abs_neg, abs_of_nonneg m0]; exact m1
  · rw [abs_of_nonneg m0]; exact m1

theorem is_ofRat {q : Rat} (h : Rat.abs q < overflowLimit) : Is (Flt.ofRat q) (R q) := ⟨fin_of h, rfl, R_rep h, R_lt h⟩

theorem is_neg {x : Flt} {a : Rat} (h : Is x a) : Is (Flt.neg x) (-a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, rep_neg h3, by rw [abs_neg]; exact h4⟩ <;> cases x <;> simp_all [Flt.neg, Flt.isFinite, Flt.toRat]
  rw [← h2]; rfl

theorem is_add {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a + b) < overflowLimit) : Is (Flt.add x y) (R (a + b)) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  refine ⟨?_, ?_, R_rep h, R_lt h⟩
  · cases x <;> cases y <;> simp_all [Flt.add, Flt.isFinite, Flt.toRat]
    exact fin_of h
  · cases x <;> cases y <;> simp only [Flt.add, Flt.toRat, Flt.isFinite] at * <;> first | (cases x1; done) | (cases y1; done) | skip
    · subst x2 y2; rw [Rat.add_zero, R_zero]
    · subst x2; rw [Rat.zero_add, R_exact' y4 y3]; exact y2
    · subst y2; rw [Rat.add_zero, R_exact' x4 x3]; exact x2
    · subst x2 y2; rfl

theorem is_mul {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a * b) < overflowLimit) : Is (Flt.mul x y) (R (a * b)) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have f := fin_of h
  refine ⟨?_, ?_, R_rep h, R_lt h⟩
  · cases x <;> cases y <;> simp_all [Flt.mul, Flt.isFinite, Flt.toRat]
    split <;> simp_all
  · cases x <;> cases y <;> simp only [Flt.mul, Flt.toRat, Flt.isFinite] at * <;> first | (cases x1; done) | (cases y1; done) | skip
    · subst x2; rw [Rat.zero_mul]; rfl
    · subst x2; rw [Rat.zero_mul]; rfl
    · subst y2; rw [Rat.mul_zero]; rfl
    · subst x2 y2; unfold R
      generalize Flt.ofRat _ = z
      cases z <;> rfl

theorem is_div {x : Flt} {a b : Rat} (hx : Is x a) (hb : b ≠ 0) (h : Rat.abs (a / b) < overflowLimit) :
    Is (Flt.div x (.fin b)) (R (a / b)) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  have f := fin_of h
  refine ⟨?_, ?_, R_rep h, R_lt h⟩
  · cases x <;> simp_all [Flt.div, Flt.isFinite, Flt.toRat]
    split <;> simp_all
  · cases x <;> simp only [Flt.div, Flt.toRat, Flt.isFinite] at * <;> first | (cases x1; done) | skip
    · subst x2; rw [Rat.div_def, Rat.zero_mul]; rfl
    · subst x2; unfold R
      generalize Flt.ofRat _ = z
      cases z <;> rfl

/-- `fma(x, y, z)` for `x, y` that are not zero. -/
theorem is_fma {a b : Rat} {z : Flt} {c : Rat} (hz : Is z c) (h : Rat.abs (a * b + c) < overflowLimit) :
    Is (Flt.fma (.fin a) (.fin b) z) (R (a * b + c)) := by
  obtain ⟨z1, z2, z3, z4⟩ := hz
  refine ⟨?_, ?_, R_rep h, R_lt h⟩
  · cases z <;> simp only [Flt.fma, Flt.isFinite, Flt.toRat] at * <;> first | (cases z1; done) | skip
    · subst z2; rw [Rat.add_zero] at h; exact fin_of h
    · subst z2; exact fin_of h
  · cases z <;> simp only [Flt.fma, Flt.isFinite, Flt.toRat] at * <;> first | (cases z1; done) | skip
    · subst z2; rw [Rat.add_zero]; rfl
    · subst z2; rfl

/-- The error of a sum of two floats is relative only: a subnormal sum is exact. -/
theorem add_rel {a b : Rat} (ha : Rep binary64 a) (hb : Rep binary64 b) (h : Rat.abs (a + b) < overflowLimit) :
    Rat.abs (a + b - R (a + b)) ≤ 1 / 9007199254740992 * Rat.abs (a + b) := by
  by_cases hs : Rat.abs (a + b) < pw (-1021)
  · rw [R_exact h (rep_of_onGrid (k := -1074) (by omega) (onGrid_add (rep_onGrid ha) (rep_onGrid hb)) hs), show a + b - (a + b) = 0 by grind]
    exact Rat.mul_nonneg (by decide +kernel) (abs_nonneg _)
  · rcases R_err h with h1 | h1
    · refine Rat.le_trans h1 ?_
      have e : pw (-1021) = 18014398509481984 * eta := by
        show pw (-1021) = 18014398509481984 * pw (-1075)
        rw [show (-1021 : Int) = 54 + -1075 by omega, pw_add, show pw 54 = 18014398509481984 by decide +kernel]
      have := eta_pos
      grind
    · exact h1

end PyLean.CoreLibs.CalStat.SqrtP
