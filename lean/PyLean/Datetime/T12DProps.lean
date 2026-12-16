import PyLean.Datetime.TdFloatProps
import PyLean.Binary64.ComplexAnnexG

/-!
Whole-body statement for `timedelta.__new__` (Lib/_pydatetime.py:657-768, model `deltaNumPy`
in `TdFloat`) over `int`, `float` and other arguments, CPython 3.15.2: the type loop, the int
case, every float in each of the three fractional paths (`microseconds`, `seconds`, `days`),
and witnesses run on 3.15.2 that fix the rounding (half-even), the order of the fractional
steps (`daysecondsfrac` joins `secondsfrac`), the overflow message and the NaN/infinity errors.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64 PyLean.Binary64.F64

/-- Py:751-761: carry microseconds into seconds and seconds into days, then the day range
check with its `"%d"`-formatted message. -/
def tdFinish (d s us : Int) : Py Delta :=
  let s := s + us / 1000000
  let us := us % 1000000
  let d := d + s / 86400
  let s := s % 86400
  if d.natAbs > 999999999 then fmtIntErr d (fun t => .overflowError s!"timedelta # of days is too large: {t}")
  else .ok ⟨d, s, us⟩

/-- Py:735-737 / :740-743: whole seconds of a microsecond count go to `d`, `s`. -/
def tdCarry (d s m : Int) : Py Delta :=
  let sec := m / 1000000
  tdFinish (d + sec / 86400) (s + sec % 86400) (m % 1000000)

abbrev z0 : F64 := F64.zero false
abbrev I (n : Int) : TdNum := .int n

/-- The whole behaviour of `timedelta(days, seconds, microseconds, milliseconds, minutes,
hours, weeks)` in Python:
* the first argument (signature order) that is neither `int` nor `float` raises `TypeError`;
* all ints: the int model `deltaPy` (whose value and overflow are `TimedeltaCtorExact`);
* `microseconds=x` alone, every double `x`: `round(x)` (half-even; `ValueError`/`OverflowError`
  for NaN/infinity), carried into seconds and days, then the range check;
* `seconds=x` alone, with `y = x + 0` (`seconds += minutes*60 + hours*3600`): `int` of the
  integral part of `y` (`modf`), and `round(0 + (frac + 0.) * 1e6)` microseconds;
* `days=x` alone, with `y = x + 0` (`days += weeks*7`): `int` of the integral part, `int` of
  the integral part of `frac * 86400.` seconds, and `round(0 + frac2 * 1e6)` microseconds of
  the remaining fraction;
* on 3.15.2: `days=0.5` is 12h, `days=-0.5` is -1 day + 12h, `days=1e-6` is 86400us,
  `days=1e-6, seconds=0.5` is 586400us, `microseconds` 2.5, 3.5, -1.5 and 0.7 round to 2, 4, -2 and 1,
  `hours=10000000.1` is 416666 days 57960 s (the double product), `days=1e9` and
  `microseconds=1e300` overflow with the day count, `days=nan` is `ValueError`, `seconds=inf`
  and `microseconds=-inf` `OverflowError`. -/
def TimedeltaNewSpec (f : TdNum → TdNum → TdNum → TdNum → TdNum → TdNum → TdNum → Py Delta) : Prop :=
  (∀ a1 a2 a3 a4 a5 a6 a7 name ty,
    firstOther [("days", a1), ("seconds", a2), ("microseconds", a3), ("milliseconds", a4),
      ("minutes", a5), ("hours", a6), ("weeks", a7)] = some (name, ty) →
    f a1 a2 a3 a4 a5 a6 a7 = .error (.typeError s!"~unsupported type for timedelta {name} component: {ty}")) ∧
  (∀ a b c d e g h : Int, f (I a) (I b) (I c) (I d) (I e) (I g) (I h) = deltaPy a b c d e g h) ∧
  (∀ x, f (I 0) (I 0) (.float x) (I 0) (I 0) (I 0) (I 0) = (do tdCarry 0 0 (← float_round_int x))) ∧
  (∀ x, f (I 0) (.float x) (I 0) (I 0) (I 0) (I 0) (I 0) = (do
    let y := F64.add x z0
    let w ← PyLong_FromDouble (modfF y).2
    let u ← float_round_int (F64.add z0 (F64.mul (F64.add (modfF y).1 z0) f1e6))
    tdFinish (w / 86400) (w % 86400) u)) ∧
  (∀ x, f (.float x) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = (do
    let y := F64.add x z0
    let ds := modfF (F64.mul (modfF y).1 f86400)
    let s ← PyLong_FromDouble ds.2
    let d ← PyLong_FromDouble (modfF y).2
    let u ← float_round_int (F64.add z0 (F64.mul ds.1 f1e6))
    tdFinish d s u)) ∧
  f (.float (F64.ofBits 0x3fe0000000000000)) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 43200, 0⟩ ∧
  f (.float (F64.ofBits 0xbfe0000000000000)) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨-1, 43200, 0⟩ ∧
  f (.float (F64.ofBits 0x3eb0c6f7a0b5ed8d)) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 86400⟩ ∧
  f (.float (F64.ofBits 0x3eb0c6f7a0b5ed8d)) (.float (F64.ofBits 0x3fe0000000000000)) (I 0) (I 0) (I 0) (I 0) (I 0)
    = .ok ⟨0, 0, 586400⟩ ∧
  f (I 0) (I 0) (.float (F64.ofBits 0x4004000000000000)) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 2⟩ ∧
  f (I 0) (I 0) (.float (F64.ofBits 0x400c000000000000)) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 4⟩ ∧
  f (I 0) (I 0) (.float (F64.ofBits 0xbff8000000000000)) (I 0) (I 0) (I 0) (I 0) = .ok ⟨-1, 86399, 999998⟩ ∧
  f (I 0) (I 0) (.float (F64.ofBits 0x3fe6666666666666)) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 1⟩ ∧
  f (I 0) (I 0) (I 0) (I 0) (I 0) (.float (F64.ofBits 0x416312d003333333)) (I 0) = .ok ⟨416666, 57960, 0⟩ ∧
  f (.float (F64.ofBits 0x41cdcd6500000000)) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "timedelta # of days is too large: 1000000000") ∧
  f (.float F64.qnan) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .error (.valueError "cannot convert float NaN to integer") ∧
  f (I 0) (.float (F64.inf false)) (I 0) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "cannot convert float infinity to integer") ∧
  f (I 0) (I 0) (.float (F64.inf true)) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "cannot convert float infinity to integer")

/-! ### Lemmas -/

theorem asDouble_zero : PyLong_AsDouble 0 = .ok z0 := by decide +kernel

/-- `round(x + 0.0 + 0.0)` is `round(x)` for every double. -/
theorem round_add_zero (x : F64) : float_round_int (F64.add (F64.add x z0) z0) = float_round_int x := by
  rcases classify x with hf | hi | hn
  · by_cases hz : x.isZero = true
    · have hx := eq_zero_of_isZero hz
      rw [hx]; cases x.sign <;> decide +kernel
    · have hz' : x.isZero = false := by simpa using hz
      have hq : x.toRat ≠ 0 := fun h => by
        rw [(isZero_iff_toRat hf).2 h] at hz'; cases hz'
      have e1 : F64.add x z0 = x := by
        rw [add_of_finite hf (zero_isFinite false), zero_toRat, Rat.add_zero, if_neg hq, ofRat_toRat hf hz']
      rw [e1, e1]
  · have hx := eq_inf_of_isInf hi
    rw [hx]; cases x.sign <;> decide +kernel
  · have e : ∀ y, F64.add x y = F64.qnan := fun y => by simp [F64.add, hn]
    rw [e, show F64.add F64.qnan z0 = F64.qnan by decide +kernel]
    have h1 : F64.roundAway x = F64.qnan := by simp [F64.roundAway, hn]
    have h2 : F64.sub x F64.qnan = F64.qnan := by simp [F64.sub, F64.add, hn]
    have h3 : F64.eq (F64.abs F64.qnan) dHalf = false := by decide +kernel
    have l : float_round_int F64.qnan = .error (.valueError "cannot convert float NaN to integer") := by
      decide +kernel
    rw [l]
    unfold float_round_int
    simp only [h1, h2, h3, Bool.false_eq_true, ite_false]
    decide +kernel

theorem tdFinish_eq (d s m : Int) : (do
    let s := s + m / 1000000
    let us := m % 1000000
    let d := d + s / 86400
    let s := s % 86400
    if d.natAbs > 999999999 then fmtIntErr d (fun t => .overflowError s!"timedelta # of days is too large: {t}")
    else return (⟨d, s, us⟩ : Delta) : Py Delta) = tdFinish d s m := rfl

theorem timedeltaNewWhole_proven : TimedeltaNewSpec deltaNumPy := by
  refine ⟨timedeltaTypeLoop_proven, timedeltaNumPyInt_proven, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp only [deltaNumPy, tdTypeCheckPy, tdMul, tdAdd, tdToFloat, tdDaysSplitPy, tdSecondsSplitPy,
      tdMicroPy, bind, Except.bind, pure, Except.pure, Int.zero_mul, Int.zero_add, Int.add_zero, Int.zero_emod,
      Int.zero_ediv, asDouble_zero, mul_zero_f1e6]
    rw [round_add_zero]
    cases float_round_int x <;> simp [tdCarry, tdFinish]
  · simp only [deltaNumPy, tdTypeCheckPy, tdMul, tdAdd, tdToFloat, tdDaysSplitPy, tdSecondsSplitPy,
      tdMicroPy, bind, Except.bind, pure, Except.pure, Int.zero_mul, Int.zero_add, Int.add_zero, Int.zero_emod,
      Int.zero_ediv, asDouble_zero, mul_zero_f1e6]
    generalize modfF (F64.add x z0) = p
    rcases p with ⟨fr, wh⟩
    cases PyLong_FromDouble wh <;> simp only []
    cases float_round_int (F64.add z0 (F64.mul (F64.add fr z0) f1e6)) <;> simp [tdFinish]
  · simp only [deltaNumPy, tdTypeCheckPy, tdMul, tdAdd, tdToFloat, tdDaysSplitPy, tdSecondsSplitPy,
      tdMicroPy, bind, Except.bind, pure, Except.pure, Int.zero_mul, Int.zero_add, Int.add_zero, Int.zero_emod,
      Int.zero_ediv, asDouble_zero, mul_zero_f1e6]
    generalize modfF (F64.add x z0) = p
    rcases p with ⟨fr, wh⟩
    generalize modfF (F64.mul fr f86400) = p2
    rcases p2 with ⟨fr2, wh2⟩
    cases PyLong_FromDouble wh2 <;> simp only []
    cases PyLong_FromDouble wh <;> simp only []
    cases float_round_int (F64.add z0 (F64.mul fr2 f1e6)) <;> simp [tdFinish]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Wrong functions -/

/-- `tdMicroPy` with another rounding. -/
def tdMicroVar (rnd : F64 → Py Int) (d s : Int) (usdouble : F64) : TdNum → Py (Int × Int × Int)
  | .float x => do
    let m ← rnd (F64.add x usdouble)
    let sec := m / 1000000
    pure (d + sec / 86400, s + sec % 86400, m % 1000000)
  | .int n => do
    let sec := n / 1000000
    let m ← rnd (F64.add (← tdToFloat (n % 1000000)) usdouble)
    pure (d + sec / 86400, s + sec % 86400, m)
  | .other _ => throw .modelFuel

/-- `deltaNumPy` with the day fraction's seconds fraction dropped (`dropFrac`) or another
rounding of the microseconds. -/
def deltaVar (dropFrac : Bool) (rnd : F64 → Py Int)
    (days seconds microseconds milliseconds minutes hours weeks : TdNum) : Py Delta := do
  tdTypeCheckPy [("days", days), ("seconds", seconds), ("microseconds", microseconds),
      ("milliseconds", milliseconds), ("minutes", minutes), ("hours", hours), ("weeks", weeks)]
  let days ← tdAdd days (← tdMul weeks 7)
  let seconds ← tdAdd seconds (← tdAdd (← tdMul minutes 60) (← tdMul hours 3600))
  let microseconds ← tdAdd microseconds (← tdMul milliseconds 1000)
  let (d, s, daysecondsfrac) ← tdDaysSplitPy days
  let (seconds, secondsfrac) ← tdSecondsSplitPy (if dropFrac then z0 else daysecondsfrac) seconds
  let d := d + seconds / 86400
  let s := s + seconds % 86400
  let usdouble := F64.mul secondsfrac f1e6
  let (d, s, microseconds) ← tdMicroVar rnd d s usdouble microseconds
  tdFinish d s microseconds

/-- Wrong function: `daysecondsfrac` not carried into `secondsfrac`. -/
def tdWrongDropFrac := deltaVar true float_round_int
/-- Wrong function: `int()` (truncation) instead of `round()`. -/
def tdWrongTrunc := deltaVar false PyLong_FromDouble
/-- Wrong function: round half away from zero. -/
def tdWrongHalfAway := deltaVar false (fun x => PyLong_FromDouble (F64.roundAway x))
/-- Wrong function: C's exact accumulation (`delta_new`), every argument given. -/
def tdWrongC (a1 a2 a3 a4 a5 a6 a7 : TdNum) : Py Delta :=
  deltaNumC (some a1) (some a2) (some a3) (some a4) (some a5) (some a6) (some a7)

theorem tdWrongDropFrac_rejected : ¬ TimedeltaNewSpec tdWrongDropFrac := by
  intro h; have := h.2.2.2.2.2.2.2.1; revert this; decide +kernel

theorem tdWrongTrunc_rejected : ¬ TimedeltaNewSpec tdWrongTrunc := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

theorem tdWrongHalfAway_rejected : ¬ TimedeltaNewSpec tdWrongHalfAway := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

theorem tdWrongC_rejected : ¬ TimedeltaNewSpec tdWrongC := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

end PyLean.Datetime.T12
