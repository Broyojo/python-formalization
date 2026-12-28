import PyLean.CoreLibs.CalStat.PairLaw

/-!
`math.sumprod` of any floats of moderate size: the triple-length sum is the exact one, rounded, up to a very small part of the sum of the absolute values.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid onGrid_zero twoSumQ abs_add_le)
open SqrtP

/-- The two models round alike. -/
theorem R_rnd {q : Rat} (h : Rat.abs q < overflowLimit) : R q = MathInt.rnd q := by
  by_cases hq : q = 0
  · subst hq; rw [R_zero, MathInt.rnd_zero]
  have e := (ofRat_of hq (mag_lt hq h)).2
  rcases F64.ofRat_cases hq with ⟨h1, -⟩ | ⟨m, k, hd, hv, -⟩
  · rw [← abs_eq_ite] at h1; grind
  · have hf : (F64.ofRat q).isFinite = true := (F64.ofRat_isFinite q).2 h
    unfold MathInt.rnd
    have h3 := F64.toRat_of_finite hf
    rw [h3, hd.sign, hd.mant, hd.lsb, e, hv]
    unfold mag; rw [roundMag_eq]
    simp only [decide_eq_true_eq]
    rfl

/-- `dl_sum`: the rounded sum, and exactly what is missing. -/
theorem dlSum_two {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs a + Rat.abs b ≤ pw 1000) :
    Is (dlSum x y).hi (R (a + b)) ∧ Is (dlSum x y).lo (a + b - R (a + b)) ∧ Rat.abs (a + b - R (a + b)) ≤ 1 / 9007199254740992 * Rat.abs (a + b) := by
  have e1 : pw 1001 = 2 * pw 1000 := by decide +kernel
  have p0 := pw_pos 1000
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have ll := lim_big
  have hab := abs_add_le a b
  have l0 : Rat.abs (a + b) < overflowLimit := by grind
  obtain ⟨-, -, -, -, -, -, ts⟩ := twoSumQ hx.2.2.1 hy.2.2.1 (by grind)
  obtain ⟨h1, -, L, h2, -⟩ := dlSum_near (M := Rat.abs a + Rat.abs b) hx hy (by grind) (by grind) (by sorry)
  refine ⟨h1, ?_, add_rel hx.2.2.1 hy.2.2.1 l0⟩
  sorry

end PyLean.CoreLibs.CalStat.PairP
