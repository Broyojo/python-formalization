import PyLean.MathInt.FltLemmas

/-!
# Properties: `fmax`, `fmin`, `degrees`, `radians`

`math.fmax`/`math.fmin` (new in 3.15) return the C library's `fmax(x, y)`/`fmin(x, y)` of the
converted arguments (mathmodule.c:1094-1116). Doc/library/math.rst:158-179 describes them as
the larger/smaller value treating NaNs as missing data, citing C11 Annex F (F.10.0.3, F.10.9.2-3),
which is IEEE 754-2008 maxNum/minNum: NaNs are missing data, and the sign
of a zero result of two zeros (and the NaN returned for two NaNs) is implementation-defined.
`MaxNumSpec`/`MinNumSpec` state that description; the theorem holds for every C library
meeting it, and the platform's own `fmax`/`fmin` (`glibcFmax`/`glibcFmin`, difftested bit for
bit) meet it. Scope limit: which zero and which NaN come back is the platform's; on glibc
2.43/x86-64 equal zeros give `y`.

`math.degrees`/`math.radians` multiply by a constant the compiler rounds (mathmodule.c:2435-2436):
the result is `x * K` rounded once, with no `OverflowError` (an overflow gives an infinity), a
NaN argument kept (quieted), and `K` within half an ulp of `180 / pi` (`pi / 180`).
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## Specifications -/

/-- IEEE 754-2008 maxNum as Doc/library/math.rst:158-165 describes `fmax`, for result `r` of
`x`, `y`: the larger of two non-NaN values (an equal nonzero pair is one value), a zero for
two zeros (sign unspecified); the other argument when exactly one is a quiet NaN ("treating
NaNs as missing data"); a NaN for two NaNs or a signaling NaN (IEEE 754-2008 5.3.1). -/
def MaxNumSpec (x y r : F64) : Prop :=
  (x.isNaN = false → y.isNaN = false →
     (F64.lt y x = true → r = x) ∧ (F64.lt x y = true → r = y) ∧
     (F64.eq x y = true → x.isZero = false → r = x) ∧
     (x.isZero = true → y.isZero = true → r.isZero = true)) ∧
  (x.isNaN = true → isSignaling x = false → y.isNaN = false → r = y) ∧
  (y.isNaN = true → isSignaling y = false → x.isNaN = false → r = x) ∧
  ((x.isNaN && y.isNaN || isSignaling x || isSignaling y) = true → r.isNaN = true)

/-- IEEE 754-2008 minNum, as Doc/library/math.rst:170-177 describes `fmin`. -/
def MinNumSpec (x y r : F64) : Prop :=
  (x.isNaN = false → y.isNaN = false →
     (F64.lt x y = true → r = x) ∧ (F64.lt y x = true → r = y) ∧
     (F64.eq x y = true → x.isZero = false → r = x) ∧
     (x.isZero = true → y.isZero = true → r.isZero = true)) ∧
  (x.isNaN = true → isSignaling x = false → y.isNaN = false → r = y) ∧
  (y.isNaN = true → isSignaling y = false → x.isNaN = false → r = x) ∧
  ((x.isNaN && y.isNaN || isSignaling x || isSignaling y) = true → r.isNaN = true)

/-- What a two-argument clinic function `name` returning `spec`'s result gives for `args`:
the arity `TypeError` of `_PyArg_CheckPositional`, then the conversion error of `x`, then of
`y` (`PyFloat_AsDouble`), then a float `r` with `spec x y r`. -/
def MinMaxOutcome (name : String) (res : Py F64) (args : List Arg)
    (spec : F64 → F64 → F64 → Prop) : Prop :=
  match args with
  | [a, b] =>
    match asDouble a with
    | .error e => res = .error e
    | .ok x =>
      match asDouble b with
      | .error e => res = .error e
      | .ok y => ∃ r, res = .ok r ∧ spec x y r
  | _ => ∃ e, checkPositional name args.length 2 2 = .error e ∧ res = .error e

/-- `math.fmax` and `math.fmin` for every argument list and every C library whose `fmax`/`fmin`
are maxNum/minNum (the documented behaviour), and the platform's are. -/
def FmaxFmin : Prop :=
  (∀ x y, MaxNumSpec x y (glibcFmax x y)) ∧ (∀ x y, MinNumSpec x y (glibcFmin x y)) ∧
  ∀ cfmax cfmin : F64 → F64 → F64,
    (∀ x y, MaxNumSpec x y (cfmax x y)) → (∀ x y, MinNumSpec x y (cfmin x y)) →
    ∀ args : List Arg,
      MinMaxOutcome "fmax" (math_fmax cfmax args) args MaxNumSpec ∧
      MinMaxOutcome "fmin" (math_fmin cfmin args) args MinNumSpec

/-- `Py_MATH_PI`, Include/pymath.h:15, and the next 20-digit decimal: `pi` lies between them. -/
def PI_LO : Rat := 314159265358979323846 / 100000000000000000000
def PI_HI : Rat := 314159265358979323847 / 100000000000000000000

/-- The value `degrees`/`radians` return for the converted argument `x` and constant `k`:
`x * k` rounded once for a finite nonzero `x` (an infinity past `DBL_MAX`, no error), `x`
itself for zeros and infinities (`k > 0`), and the NaN `x` quieted. -/
def angleResult (k x : F64) : F64 :=
  if x.isNaN then quietNaN x
  else if x.isFinite && !x.isZero then F64.ofRat (x.toRat * k.toRat)
  else x

/-- `math.degrees` and `math.radians` for every argument: the conversion error, or
`angleResult` with the constants `radToDeg = 57.29577951308232` and
`degToRad = 0.017453292519943295`, each within half an ulp of the exact `180 / pi` and
`pi / 180` (the doubles in `[32, 64)` are `2 ** -47` apart, those in `[2 ** -6, 2 ** -5)`
`2 ** -58`), so each is the double nearest the exact ratio. -/
def DegreesRadians : Prop :=
  radToDeg = F64.ofBits 0x404ca5dc1a63c1f8 ∧ degToRad = F64.ofBits 0x3f91df46a2529d39 ∧
  (∀ p : Rat, PI_LO ≤ p → p ≤ PI_HI →
    Rat.abs (radToDeg.toRat - 180 / p) < 1 / 281474976710656 ∧
    Rat.abs (degToRad.toRat - p / 180) < 1 / 576460752303423488) ∧
  ∀ o : Arg,
    math_degrees o = (match asDouble o with
      | .ok x => .ok (angleResult radToDeg x) | .error e => .error e) ∧
    math_radians o = (match asDouble o with
      | .ok x => .ok (angleResult degToRad x) | .error e => .error e)

/-! ## NaN bits -/

theorem quietNaN_isNaN {x : F64} (h : x.isNaN = true) : (quietNaN x).isNaN = true := by
  unfold quietNaN isQuiet
  split
  · exact h
  · rename_i hq
    have hl := x.isLt
    simp only [beq_iff_eq] at hq
    unfold F64.isNaN F64.bexp F64.frac at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h ⊢
    rw [bits_ofBits_of_lt (by omega)]
    omega

theorem signaling_nan {x : F64} (h : isSignaling x = true) : x.isNaN = true := by
  unfold isSignaling at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem not_signaling_of_not_nan {x : F64} (h : x.isNaN = false) : isSignaling x = false := by
  unfold isSignaling; simp [h]

/-! ## Comparisons -/

theorem lt_asymm' {x y : F64} (h : F64.lt x y = true) : F64.lt y x = false := by
  unfold F64.lt at *
  cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp only [hxn, hyn] at h ⊢ <;>
    simp at h ⊢ <;>
    cases hxi : x.isInf <;> cases hyi : y.isInf <;> cases hxs : x.sign <;> cases hys : y.sign <;>
    simp_all <;> grind

theorem eq_not_lt {x y : F64} (h : F64.eq x y = true) : F64.lt y x = false := by
  unfold F64.eq at h; unfold F64.lt
  cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp only [hxn, hyn] at h ⊢ <;>
    simp at h ⊢ <;>
    cases hxi : x.isInf <;> cases hyi : y.isInf <;> cases hxs : x.sign <;> cases hys : y.sign <;>
    simp_all

theorem eq_not_lt' {x y : F64} (h : F64.eq x y = true) : F64.lt x y = false := by
  unfold F64.eq at h; unfold F64.lt
  cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp only [hxn, hyn] at h ⊢ <;>
    simp at h ⊢ <;>
    cases hxi : x.isInf <;> cases hyi : y.isInf <;> cases hxs : x.sign <;> cases hys : y.sign <;>
    simp_all

theorem eq_nonzero {x y : F64} (h : F64.eq x y = true) (hz : x.isZero = false) : x = y := by
  unfold F64.eq at h
  cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp only [hxn, hyn] at h <;> simp at h
  cases hxi : x.isInf <;> cases hyi : y.isInf <;> simp only [hxi, hyi] at h <;> simp at h
  · -- both finite
    have fx : x.isFinite = true := by
      rcases classify x with h1 | h1 | h1
      · exact h1
      · rw [hxi] at h1; cases h1
      · rw [hxn] at h1; cases h1
    have fy : y.isFinite = true := by
      rcases classify y with h1 | h1 | h1
      · exact h1
      · rw [hyi] at h1; cases h1
      · rw [hyn] at h1; cases h1
    exact toRat_inj fx fy hz h
  · -- both infinite, same sign
    apply eq_of_fields h
    · have a := (isInf_eq x).1 hxi; have b := (isInf_eq y).1 hyi; omega
    · have a := (isInf_eq x).1 hxi; have b := (isInf_eq y).1 hyi; omega

theorem zeros_not_lt {x y : F64} (hx : x.isZero = true) (hy : y.isZero = true) :
    F64.lt y x = false := by
  have fx := isFinite_of_isZero hx
  have fy := isFinite_of_isZero hy
  unfold F64.lt
  rw [isNaN_false_of_finite fx, isNaN_false_of_finite fy, isInf_false_of_finite fx,
    isInf_false_of_finite fy, toRat_of_isZero hx, toRat_of_isZero hy]
  simp

/-! ## The platform's `fmax`/`fmin` are maxNum/minNum -/

theorem nan_case (x y : F64)
    (hc : (x.isNaN && y.isNaN || isSignaling x || isSignaling y) = true) :
    (if x.isNaN then quietNaN x else quietNaN y).isNaN = true := by
  split
  · exact quietNaN_isNaN (by assumption)
  · rename_i hx
    simp only [Bool.not_eq_true] at hx
    rw [not_signaling_of_not_nan hx, hx] at hc
    simp at hc
    exact quietNaN_isNaN (signaling_nan hc)

theorem glibcFmax_spec (x y : F64) : MaxNumSpec x y (glibcFmax x y) := by
  unfold MaxNumSpec glibcFmax
  refine ⟨fun hx hy => ?_, fun hx hs hy => ?_, fun hy hs hx => ?_, fun hc => ?_⟩
  · simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => by simp [h], fun h => by simp [lt_asymm' h], fun h hz => ?_, fun h1 h2 => ?_⟩
    · rw [eq_not_lt h]; exact (eq_nonzero h hz).symm
    · rw [zeros_not_lt h1 h2]; exact h2
  · simp [hx, hy, hs, not_signaling_of_not_nan hy]
  · simp [hx, hy, hs, not_signaling_of_not_nan hx]
  · have hn : (x.isNaN || y.isNaN) = true := by
      cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp_all [not_signaling_of_not_nan]
    simp only [hn, hc, ↓reduceIte]
    exact nan_case x y hc

theorem glibcFmin_spec (x y : F64) : MinNumSpec x y (glibcFmin x y) := by
  unfold MinNumSpec glibcFmin
  refine ⟨fun hx hy => ?_, fun hx hs hy => ?_, fun hy hs hx => ?_, fun hc => ?_⟩
  · simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => by simp [h], fun h => by simp [lt_asymm' h], fun h hz => ?_, fun h1 h2 => ?_⟩
    · rw [eq_not_lt' h]; exact (eq_nonzero h hz).symm
    · rw [zeros_not_lt h2 h1]; exact h2
  · simp [hx, hy, hs, not_signaling_of_not_nan hy]
  · simp [hx, hy, hs, not_signaling_of_not_nan hx]
  · have hn : (x.isNaN || y.isNaN) = true := by
      cases hxn : x.isNaN <;> cases hyn : y.isNaN <;> simp_all [not_signaling_of_not_nan]
    simp only [hn, hc, ↓reduceIte]
    exact nan_case x y hc

/-! ## The wrappers -/

theorem convDouble_eq (o : Arg) : convDouble o = asDouble o := by cases o <;> rfl

theorem minmax_outcome (name : String) (c : F64 → F64 → F64) (spec : F64 → F64 → F64 → Prop)
    (hc : ∀ x y, spec x y (c x y)) (f : List Arg → Py F64)
    (hf : ∀ args, f args = (do
      checkPositional name args.length 2 2
      let x ← convDouble (args.getD 0 default)
      let y ← convDouble (args.getD 1 default)
      return c x y)) (args : List Arg) :
    MinMaxOutcome name (f args) args spec := by
  rw [hf]
  match args with
  | [] =>
    exact ⟨_, rfl, by simp [checkPositional, bind, Except.bind]⟩
  | [a] =>
    exact ⟨_, rfl, by simp [checkPositional, bind, Except.bind]⟩
  | a :: b :: c :: rest =>
    have hn : ¬ (a :: b :: c :: rest).length < 2 := by simp
    have hm : 2 < (a :: b :: c :: rest).length := by simp
    refine ⟨_, rfl, ?_⟩
    simp only [checkPositional, hn, hm, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind]
  | [a, b] =>
    simp only [MinMaxOutcome, checkPositional, List.length, List.getD, convDouble_eq, bind,
      Except.bind, pure, Except.pure]
    cases ha : asDouble a <;> cases hb : asDouble b <;> simp [ha, hb, hc]

theorem fmaxFmin_proven : FmaxFmin := by
  refine ⟨glibcFmax_spec, glibcFmin_spec, fun cfmax cfmin h1 h2 args => ⟨?_, ?_⟩⟩
  · exact minmax_outcome "fmax" cfmax MaxNumSpec h1 (math_fmax cfmax) (fun _ => rfl) args
  · exact minmax_outcome "fmin" cfmin MinNumSpec h2 (math_fmin cfmin) (fun _ => rfl) args

/-! ## `degrees`, `radians` -/

theorem radToDeg_bits : radToDeg = F64.ofBits 0x404ca5dc1a63c1f8 := by decide +kernel
theorem degToRad_bits : degToRad = F64.ofBits 0x3f91df46a2529d39 := by decide +kernel

theorem radToDeg_val : (F64.ofBits 0x404ca5dc1a63c1f8).toRat =
    1007958012753983 / 17592186044416 := by decide +kernel
theorem degToRad_val : (F64.ofBits 0x3f91df46a2529d39).toRat =
    5030569068109113 / 288230376151711744 := by decide +kernel
theorem radToDeg_facts : radToDeg.isFinite = true ∧ radToDeg.sign = false ∧ radToDeg.isNaN = false := by
  rw [radToDeg_bits]; decide +kernel
theorem degToRad_facts : degToRad.isFinite = true ∧ degToRad.sign = false ∧ degToRad.isNaN = false := by
  rw [degToRad_bits]; decide +kernel
theorem radToDeg_nz : radToDeg.isZero = false := by rw [radToDeg_bits]; decide +kernel
theorem degToRad_nz : degToRad.isZero = false := by rw [degToRad_bits]; decide +kernel

theorem inf_eq_self {x : F64} (h : x.isInf = true) : F64.inf x.sign = x := by
  apply eq_of_fields
  · cases hs : x.sign <;> decide +kernel
  · have := (isInf_eq x).1 h; cases x.sign <;> simp [this] <;> decide +kernel
  · have := (isInf_eq x).1 h; cases x.sign <;> simp [this] <;> decide +kernel

theorem zero_eq_self {x : F64} (h : x.isZero = true) : F64.zero x.sign = x := by
  apply eq_of_fields
  · cases hs : x.sign <;> decide +kernel
  · have := (isZero_eq x).1 h; cases x.sign <;> simp [this] <;> decide +kernel
  · have := (isZero_eq x).1 h; cases x.sign <;> simp [this] <;> decide +kernel

theorem mul_const_eq {k : F64} (hk : k.isFinite = true ∧ k.sign = false ∧ k.isNaN = false)
    (hk0 : k.isZero = false) (x : F64) : x86Mul x k = angleResult k x := by
  obtain ⟨kf, ks, kn⟩ := hk
  unfold x86Mul angleResult
  by_cases hxn : x.isNaN = true
  · simp [hxn]
  · simp only [Bool.not_eq_true] at hxn
    simp only [hxn, kn, Bool.false_eq_true, ↓reduceIte]
    rcases classify x with hf | hi | hn
    · cases hz : x.isZero
      · -- finite nonzero
        have hq : x.toRat * k.toRat ≠ 0 := by
          intro h0
          rcases Rat.mul_eq_zero.1 h0 with h | h
          · have := toRat_inj hf (isFinite_of_isZero (zero_isZero false)) hz (by rw [h, zero_toRat])
            rw [this] at hz; simp [zero_isZero] at hz
          · have := toRat_inj kf (isFinite_of_isZero (zero_isZero false)) hk0 (by rw [h, zero_toRat])
            rw [this] at hk0; simp [zero_isZero] at hk0
        simp [F64.mul, hxn, kn, isInf_false_of_finite hf, isInf_false_of_finite kf, hq, hf,
          ofRat_isNaN]
      · -- zero
        have hq : x.toRat * k.toRat = 0 := by rw [toRat_of_isZero hz]; simp
        simp [F64.mul, hxn, kn, isInf_false_of_finite hf, isInf_false_of_finite kf, hq, hf, ks,
          zero_eq_self hz]
    · have hxf : x.isFinite = false := by
        have := (isInf_eq x).1 hi; unfold F64.isFinite; simp [this]
      have hm : F64.mul x k = x := by
        unfold F64.mul; simp [hxn, kn, hi, hk0, ks]; exact inf_eq_self hi
      rw [hm]; simp [hxn, hxf]
    · rw [hxn] at hn; cases hn

theorem pi_bounds (p : Rat) (h1 : PI_LO ≤ p) (h2 : p ≤ PI_HI) :
    Rat.abs (radToDeg.toRat - 180 / p) < 1 / 281474976710656 ∧
    Rat.abs (degToRad.toRat - p / 180) < 1 / 576460752303423488 := by
  rw [radToDeg_bits, degToRad_bits, radToDeg_val, degToRad_val]
  have hlo : (0 : Rat) < PI_LO := by unfold PI_LO; decide +kernel
  have hp : 0 < p := by grind
  have hd : 180 / p * p = 180 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  constructor
  · generalize 180 / p = t at hd ⊢
    have hA : ¬ (1007958012753983 / 17592186044416 + 1 / 281474976710656 ≤ t) := by
      intro h
      have a1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
      have a2 := Rat.mul_le_mul_of_nonneg_left h1
        (show (0 : Rat) ≤ 1007958012753983 / 17592186044416 + 1 / 281474976710656 by decide +kernel)
      have a3 : (180 : Rat) < (1007958012753983 / 17592186044416 + 1 / 281474976710656) * PI_LO := by
        unfold PI_LO; decide +kernel
      grind
    have hB : ¬ (t ≤ 1007958012753983 / 17592186044416 - 1 / 281474976710656) := by
      intro h
      have a1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
      have a2 := Rat.mul_le_mul_of_nonneg_left h2
        (show (0 : Rat) ≤ 1007958012753983 / 17592186044416 - 1 / 281474976710656 by decide +kernel)
      have a3 : (1007958012753983 / 17592186044416 - 1 / 281474976710656) * PI_HI < (180 : Rat) := by
        unfold PI_HI; decide +kernel
      grind
    rw [abs_eq_ite]; split <;> grind
  · unfold PI_LO PI_HI at *
    rw [abs_eq_ite]; split <;> grind

theorem degreesRadians_proven : DegreesRadians := by
  refine ⟨radToDeg_bits, degToRad_bits, pi_bounds, fun o => ⟨?_, ?_⟩⟩
  · unfold math_degrees; rw [convDouble_eq]
    cases asDouble o <;>
      simp [bind, Except.bind, pure, Except.pure, mul_const_eq radToDeg_facts radToDeg_nz]
  · unfold math_radians; rw [convDouble_eq]
    cases asDouble o <;>
      simp [bind, Except.bind, pure, Except.pure, mul_const_eq degToRad_facts degToRad_nz]

end PyLean.MathInt
