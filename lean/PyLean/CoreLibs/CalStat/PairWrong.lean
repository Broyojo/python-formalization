import PyLean.CoreLibs.CalStat.PairAny

/-!
Wrong versions of `_sqrtprod`, `covariance` and `correlation` that the statements refuse.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite)
open PyLean.MathInt (OnGrid)
open SqrtP
open PyLean.CoreLibs.ValMod.St (Real qOf)

theorem float_int (i : Int) (h : i.natAbs < 2 ^ 53) : IsFloat (i : Rat) := by
  refine ⟨rep_int i h, ?_⟩
  have h2 : Rat.abs (i : Rat) = ((i.natAbs : Nat) : Rat) := by
    have hx : (0 : Rat) ≤ ((i.natAbs : Nat) : Rat) := Rat.natCast_nonneg
    rcases Int.natAbs_eq i with h1 | h1
    · rw [h1, Rat.intCast_natCast, abs_of_nonneg hx]; simp
    · rw [h1, Rat.intCast_neg, Rat.intCast_natCast, F64.abs_neg, abs_of_nonneg hx]; simp
  rw [h2]
  have h3 : ((i.natAbs : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h
  have : ((2 ^ 53 : Nat) : Rat) < pw 1024 := by decide +kernel
  grind

/-! ### `_sqrtprod` -/

/-- `sqrt(x * y)` with the rescaling and without the correction. -/
def sNoFix : Nat → Flt → Flt → Py Flt
  | 0, _, _ => .error .modelFuel
  | f + 1, x, y => do
    let h ← mathSqrt (Flt.mul x y)
    if h.isInf && !x.isInf && !y.isInf then
      return Flt.div (← sNoFix f (Flt.mul (.fin (pw (-512))) x) (Flt.mul (.fin (pw (-512))) y)) (.fin (pw (-512)))
    if h.isFinite && !h.truthy && x.truthy && y.truthy then
      return Flt.div (← sNoFix f (Flt.mul (.fin (pw 537)) x) (Flt.mul (.fin (pw 537)) y)) (.fin (pw 537))
    return h
/-- The correction is `d / h`. -/
def sTwice (x y : Flt) : Py Flt := do
  let h ← mathSqrt (Flt.mul x y)
  let d ← toFloat (← sumprod [(Val.flt x).toN, (Val.flt h).toN] [(Val.flt y).toN, (Val.flt (Flt.neg h)).toN])
  return Flt.add h (Flt.div d h)
/-- No rescaling. -/
def sPlain (x y : Flt) : Py Flt := mathSqrt (Flt.mul x y)
/-- The rescaled result is not scaled back. -/
def sNoBack (x y : Flt) : Py Flt := do
  let h ← mathSqrt (Flt.mul x y)
  if h.isInf then sqrtprodGo 2 (Flt.mul (.fin (pw (-512))) x) (Flt.mul (.fin (pw (-512))) y) else sqrtprodGo 1 x y

theorem near_no {f : Flt → Flt → Py Flt} (m n : Int) (hm : 0 < m ∧ m.natAbs < 2 ^ 53) (hn : 0 < n ∧ n.natAbs < 2 ^ 53) (hl : pw (-900) ≤ (m : Rat) * n) (h : ∃ v, f (.fin m) (.fin n) = .ok (.fin v) ∧
    ¬Rat.abs (v * v - (m : Rat) * n) ≤ 1099511627777 / 1099511627776 * pw (-52) * ((m : Rat) * n)) : ¬SqrtprodLawOf f := fun hf => by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨w, -, w1, w2⟩ := hf.2 m n (by exact_mod_cast hm.1) (by exact_mod_cast hn.1) (float_int m hm.2) (float_int n hn.2) hl
  rw [h1] at w1
  injection w1 with w1; injection w1 with w1
  rw [← w1] at w2; exact h2 w2
def valOf (r : Py Flt) : Rat := match r with | .ok (.fin q) => q | _ => 0
theorem sNoFix_no : ¬SqrtprodLawOf (sNoFix 4) := near_no 34 9007199254740991 (by decide) (by decide) (by decide +kernel) ⟨valOf (sNoFix 4 (.fin 34) (.fin 9007199254740991)), by decide +kernel, by decide +kernel⟩
theorem sTwice_no : ¬SqrtprodLawOf sTwice := near_no 65 9007199254740944 (by decide) (by decide) (by decide +kernel) ⟨valOf (sTwice (.fin 65) (.fin 9007199254740944)), by decide +kernel, by decide +kernel⟩
theorem pw_float {k : Int} (h : -1074 ≤ k) (h2 : k ≤ 1023) : IsFloat (pw k) :=
  ⟨pwRep h, by rw [abs_of_nonneg (Rat.le_of_lt (pw_pos _))]; exact pw_lt (by omega)⟩
theorem big_no {f : Flt → Flt → Py Flt} (h : ∀ v : Rat, 1 < v → f (.fin (pw 1000)) (.fin (pw 1000)) = .ok (.fin v) → v < pw 900) : ¬SqrtprodLawOf f := fun hl => by
  have p0 := pw_pos 1000
  obtain ⟨v, v0, w1, w2⟩ := hl.2 (pw 1000) (pw 1000) p0 p0 (pw_float (by omega) (by omega)) (pw_float (by omega) (by omega)) (by decide +kernel)
  have e : pw (-52) = 1 / 4503599627370496 := by decide +kernel
  have big : pw 900 * pw 900 < 1 / 2 * (pw 1000 * pw 1000) := by decide +kernel
  have b1 : 1 < pw 900 := by decide +kernel
  rw [abs_iff, e] at w2
  have v9 : v < pw 900 := by
    by_cases hv : 1 < v
    · exact h v hv w1
    · grind
  have := mul_mono (Rat.le_of_lt v9) (Rat.le_of_lt v9) (Rat.le_of_lt v0) (Rat.le_of_lt (pw_pos _))
  have := Rat.mul_pos p0 p0
  grind
theorem sPlain_no : ¬SqrtprodLawOf sPlain := big_no fun v _ h => by
  have : sPlain (.fin (pw 1000)) (.fin (pw 1000)) = .ok (.inf false) := by decide +kernel
  rw [this] at h; cases h
theorem sNoBack_no : ¬SqrtprodLawOf sNoBack := big_no fun v _ h => by
  have h2 : ∃ w, sNoBack (.fin (pw 1000)) (.fin (pw 1000)) = .ok (.fin w) ∧ w < pw 900 := ⟨valOf (sNoBack (.fin (pw 1000)) (.fin (pw 1000))), by decide +kernel, by decide +kernel⟩
  obtain ⟨w, h3, h4⟩ := h2
  rw [h3] at h; injection h with h; injection h with h; rw [← h]; exact h4

/-! ### `covariance` -/

theorem items3 (a b c : Int) (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53) (hc : c.natAbs < 2 ^ 53) : Items (ints [a, b, c]) [(a : Rat), b, c] :=
  ⟨.int a (float_int a ha), .int b (float_int b hb), .int c (float_int c hc), trivial⟩

theorem grid0 (i : Int) : OnGrid 0 (i : Rat) := ⟨i, by rw [pw_zero, Rat.mul_one]⟩

/-- Three ints whose mean is an int. -/
theorem fit3 (a b c m : Int) (hm : mean [(a : Rat), b, c] = m) (h : asum [(a : Rat), b, c] < pw 52) : Fit 0 [(a : Rat), b, c] := by
  refine ⟨by omega, by omega, ?_, by rw [hm]; exact grid0 m, h⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact grid0 _

/-- Over `n`. -/
def cOverN (x y : List PyN) : Py Val := do
  if y.length != x.length then throw (statErr "covariance requires that both inputs have same number of data points")
  if x.length < 2 then throw (statErr "covariance requires at least two data points")
  vdiv (← sumprod (← centered x (← fbar x)) (← centered y (← fbar y))) (.int x.length)
/-- Neither input is centred. -/
def cRaw (x y : List PyN) : Py Val := do
  if y.length != x.length then throw (statErr "covariance requires that both inputs have same number of data points")
  if x.length < 2 then throw (statErr "covariance requires at least two data points")
  vdiv (← sumprod x y) (.int ((x.length : Int) - 1))
/-- One point is enough. -/
def cOne (x y : List PyN) : Py Val := do
  if y.length != x.length then throw (statErr "covariance requires that both inputs have same number of data points")
  if x.length < 1 then throw (statErr "covariance requires at least two data points")
  vdiv (← sumprod (← centered x (← fbar x)) (← centered y (← fbar y))) (.int ((x.length : Int) - 1))
/-- The variance of `x`. -/
def cVar (x y : List PyN) : Py Val := do
  if y.length != x.length then throw (statErr "covariance requires that both inputs have same number of data points")
  if x.length < 2 then throw (statErr "covariance requires at least two data points")
  covariance x x

theorem cov_at {f : List PyN → List PyN → Py Val} (h : CovarianceLawOf f) : f (ints [1, 2, 3]) (ints [6, 4, 2]) = .ok (.flt (.fin (-2))) := by
  have := h.2.2 (ints [1, 2, 3]) (ints [6, 4, 2]) [((1 : Int) : Rat), (2 : Int), (3 : Int)] [((6 : Int) : Rat), (4 : Int), (2 : Int)] 0 0
    (items3 1 2 3 (by decide) (by decide) (by decide)) (items3 6 4 2 (by decide) (by decide) (by decide)) rfl (by decide) (by decide)
    (fit3 1 2 3 2 (by decide +kernel) (by decide +kernel)) (fit3 6 4 2 4 (by decide +kernel) (by decide +kernel)) ⟨by omega, by omega, by decide +kernel⟩
  rw [this]; decide +kernel
theorem cOverN_no : ¬CovarianceLawOf cOverN := fun h => absurd (cov_at h) (by decide +kernel)
theorem cRaw_no : ¬CovarianceLawOf cRaw := fun h => absurd (cov_at h) (by decide +kernel)
theorem cVar_no : ¬CovarianceLawOf cVar := fun h => absurd (cov_at h) (by decide +kernel)
theorem cOne_no : ¬CovarianceLawOf cOne := fun h => absurd (h.2.1 (ints [1]) (ints [1]) rfl (by decide)) (by decide +kernel)

/-! ### `correlation` -/

def cChecks (x y : List PyN) (m : String) (r : Py Val) : Py Val := do
  if y.length != x.length then throw (statErr "correlation requires that both inputs have same number of data points")
  if x.length < 2 then throw (statErr "correlation requires at least two data points")
  if m != "linear" && m != "ranked" then throw (.valueError s!"~Unknown method: '{m}'")
  r
/-- The checks, and then a constant. -/
def rHalf (x y : List PyN) (m : String) : Py Val := cChecks x y m (.ok (.flt Flt.half))
/-- The inputs are not centred. -/
def rRaw (x y : List PyN) (m : String) : Py Val := cChecks x y m (if m = "linear" then tail x y else correlation x y m)
/-- "ranked" is done as "linear". -/
def rLinear (x y : List PyN) (m : String) : Py Val := cChecks x y m (correlation x y "linear")
/-- The slope: over the sum of squares of `x`. -/
def rSlope (x y : List PyN) (m : String) : Py Val := cChecks x y m (do
  let x' ← centered x (← fbar x)
  vdiv (← sumprod x' (← centered y (← fbar y))) (← sumprod x' x'))
/-- 0.0 for a constant input. -/
def rZero (x y : List PyN) (m : String) : Py Val := match correlation x y m with
  | .error (.named "StatisticsError" "at least one of the inputs is constant") => .ok (.flt Flt.pz)
  | r => r

theorem coef_one {as bs : List Rat} {r : Py Val} (h : Coef as bs r) (P : Rat) (hP : dot as as * dot bs bs = P * P) (h0 : 0 < P) (hl : pw (-900) ≤ P * P)
    (s : Rat) (hs : dot as bs = s) (hc : s = P ∨ s = -P) (q : Rat) (hq : r = .ok (.flt (.fin q))) : 9 / 10 ≤ Rat.abs q ∧ Rat.abs q ≤ 11 / 10 := by
  have hz : dot as as * dot bs bs ≠ 0 := by rw [hP]; have := Rat.mul_pos h0 h0; grind
  obtain ⟨v, v0, v1, v2⟩ := h.2 (by intro h; rw [h, Rat.zero_mul] at hz; exact hz rfl) (by intro h; rw [h, Rat.mul_zero] at hz; exact hz rfl) (by rw [hP]; exact hl)
  rw [hP, abs_iff, show pw (-52) = 1 / 4503599627370496 by decide +kernel] at v1
  have PP := Rat.mul_pos h0 h0
  have b1 : v ≤ 101 / 100 * P := by
    apply Rat.not_lt.1; intro hc
    have := mul_mono (Rat.le_of_lt hc) (Rat.le_of_lt hc) (by grind) (Rat.le_of_lt v0)
    grind
  have b2 : 99 / 100 * P ≤ v := by
    apply Rat.not_lt.1; intro hc
    have := mul_mono (Rat.le_of_lt hc) (Rat.le_of_lt hc) (Rat.le_of_lt v0) (by grind)
    grind
  have e1 : s / v * v = s := Rat.div_mul_cancel (by grind)
  have e2 : Rat.abs (s / v) * v = P := by
    rw [← Binary64.abs_mul_pos _ v0, e1]
    rcases hc with h | h <;> rw [h]
    · exact abs_of_nonneg (Rat.le_of_lt h0)
    · rw [F64.abs_neg]; exact abs_of_nonneg (Rat.le_of_lt h0)
  have b3 : Rat.abs (s / v) ≤ 102 / 100 := by
    refine Rat.le_of_mul_le_mul_right (c := v) ?_ v0; grind
  have b4 : 98 / 100 ≤ Rat.abs (s / v) := by
    refine Rat.le_of_mul_le_mul_right (c := v) ?_ v0; grind
  have l : Rat.abs (s / v) < overflowLimit := by have : 2 < overflowLimit := by decide +kernel
                                                 grind
  have er := R_err' l
  have el := eta_lt
  rw [hs, hq] at v2
  injection v2 with v2; injection v2 with v2
  have e3 : q = R (s / v) := by unfold R; rw [← v2]; rfl
  rw [e3]
  have t1 := MathInt.abs_sub_ge (s / v) (R (s / v))
  have t2 := MathInt.abs_add_le (R (s / v) - s / v) (s / v)
  rw [show R (s / v) - s / v + s / v = R (s / v) by grind, ← F64.abs_neg (R (s / v) - s / v), show -(R (s / v) - s / v) = s / v - R (s / v) by grind] at t2
  constructor <;> grind

theorem corr_at {f : List PyN → List PyN → String → Py Val} (h : CorrelationLawOf f) (q : Rat) (hq : f (ints [1, 2, 3]) (ints [6, 4, 2]) "linear" = .ok (.flt (.fin q))) :
    9 / 10 ≤ Rat.abs q ∧ Rat.abs q ≤ 11 / 10 := by
  have := (h.2.2.2.1 (ints [1, 2, 3]) (ints [6, 4, 2]) [((1 : Int) : Rat), (2 : Int), (3 : Int)] [((6 : Int) : Rat), (4 : Int), (2 : Int)] 0 0
    (items3 1 2 3 (by decide) (by decide) (by decide)) (items3 6 4 2 (by decide) (by decide) (by decide)) rfl (by decide) (by decide)
    (fit3 1 2 3 2 (by decide +kernel) (by decide +kernel)) (fit3 6 4 2 4 (by decide +kernel) (by decide +kernel)) ⟨by omega, by omega, by decide +kernel⟩
    ⟨by omega, by omega, by decide +kernel⟩ ⟨by omega, by omega, by decide +kernel⟩).1
  exact coef_one this 4 (by decide +kernel) (by decide) (by decide +kernel) (-4) (by decide +kernel) (.inr rfl) q hq
theorem corr_ranked {f : List PyN → List PyN → String → Py Val} (h : CorrelationLawOf f) (q : Rat) (hq : f (ints [1, 2, 3]) (ints [1, 2, 100]) "ranked" = .ok (.flt (.fin q))) :
    9 / 10 ≤ Rat.abs q ∧ Rat.abs q ≤ 11 / 10 := by
  have := (h.2.2.2.2 (ints [1, 2, 3]) (ints [1, 2, 100]) (by unfold Real; decide +kernel) (by unfold Real; decide +kernel) rfl (by decide) (by decide)).1
  exact coef_one this 2 (by decide +kernel) (by decide) (by decide +kernel) 2 (by decide +kernel) (.inl rfl) q hq
def valV (r : Py Val) : Rat := match r with | .ok (.flt (.fin q)) => q | _ => 0
theorem rHalf_no : ¬CorrelationLawOf rHalf := fun h => absurd (corr_at h (valV (rHalf (ints [1, 2, 3]) (ints [6, 4, 2]) "linear")) (by decide +kernel)) (by decide +kernel)
theorem rRaw_no : ¬CorrelationLawOf rRaw := fun h => absurd (corr_at h (valV (rRaw (ints [1, 2, 3]) (ints [6, 4, 2]) "linear")) (by decide +kernel)) (by decide +kernel)
theorem rSlope_no : ¬CorrelationLawOf rSlope := fun h => absurd (corr_at h (valV (rSlope (ints [1, 2, 3]) (ints [6, 4, 2]) "linear")) (by decide +kernel)) (by decide +kernel)
theorem rLinear_no : ¬CorrelationLawOf rLinear := fun h => absurd (corr_ranked h (valV (rLinear (ints [1, 2, 3]) (ints [1, 2, 100]) "ranked")) (by decide +kernel)) (by decide +kernel)
theorem rZero_no : ¬CorrelationLawOf rZero := fun h => by
  have := ((h.2.2.2.2 (ints [1, 1, 1]) (ints [1, 2, 9]) (by unfold Real; decide +kernel) (by unfold Real; decide +kernel) rfl (by decide) (by decide)).1.1 (.inl (by decide +kernel)))
  exact absurd this (by decide +kernel)

end PyLean.CoreLibs.CalStat.PairP
