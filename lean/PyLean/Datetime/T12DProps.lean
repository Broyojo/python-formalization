import PyLean.Datetime.TdFloatProps
import PyLean.Datetime.T12A
import PyLean.Binary64.ComplexAnnexG

/-!
Whole-body statement for `timedelta.__new__` (Lib/_pydatetime.py:657-768, model `deltaNumPy`
in `TdFloat`), CPython 3.15.2, for every combination of `int` and `float` arguments.

The statement (`specTd`) is written apart from the model: Python's `*` and `+` on an `int` or
a `float` (`numMulK`, `numAdd` of `T12A`), then the value of the result in microseconds, built
from the binary64 operations of each step (the two `modf` splits of a float `days`, the `modf`
of a float `seconds`, `secondsfrac = frac + daysecondsfrac`, `usdouble = secondsfrac * 1e6`,
one round-half-even of `microseconds + usdouble`), and `tdOfUs`, the canonical
`(days, seconds, microseconds)` of that many microseconds with the day-range check. The model
instead carries through `divmod` at four places (:721-723, :734-737, :740-743, :751-754);
`tdFinish_ofUs` is the integer fact that the carries keep the value.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64 PyLean.Binary64.F64

/-- An `int` or `float` argument as the constructor receives it. -/
def Num.td : Num → TdNum
  | .int n => .int n
  | .float x => .float x

/-- The `timedelta` of `T` microseconds: `days, rest = divmod(T, 86400 * 10**6)`, seconds and
microseconds of the rest, and the range check `abs(days) > 999999999` with its `"%d"` message
(`fmtIntErr`: past 4300 digits `"%d"` itself raises the int/str limit `ValueError`). -/
def tdOfUs (T : Int) : Py Delta :=
  let d := T / 86400000000
  if d.natAbs > 999999999 then fmtIntErr d (fun t => .overflowError s!"timedelta # of days is too large: {t}")
  else .ok ⟨d, T % 86400000000 / 1000000, T % 1000000⟩

/-- `days` (after `days += weeks*7`) as whole seconds and `daysecondsfrac`. A float `x`:
`dayfrac, days = modf(x)`, `daysecondsfrac, daysecondswhole = modf(dayfrac * 86400.)`, then
`int(daysecondswhole)` and `int(days)` (truncation; `ValueError` for NaN, `OverflowError` for
an infinity), in that order. An int: `86400 * n` seconds and `daysecondsfrac = 0.0`. -/
def specDays : Num → Py (Int × F64)
  | .int n => .ok (86400 * n, F64.zero false)
  | .float x => do
    let s ← PyLong_FromDouble (modfF (F64.mul (modfF x).1 f86400)).2
    let d ← PyLong_FromDouble (modfF x).2
    return (86400 * d + s, (modfF (F64.mul (modfF x).1 f86400)).1)

/-- `seconds` (after `seconds += minutes*60 + hours*3600`) as whole seconds and `secondsfrac`:
a float `y` gives `int` of its integral part and `frac(y) + daysecondsfrac` (one double
addition); an int gives itself and `daysecondsfrac`. -/
def specSecs (dsf : F64) : Num → Py (Int × F64)
  | .int n => .ok (n, dsf)
  | .float y => do
    let s ← PyLong_FromDouble (modfF y).2
    return (s, F64.add (modfF y).1 dsf)

/-- The microseconds (after `microseconds += milliseconds*1000`) with `usdouble` added: a float
`z` is `round(z + usdouble)` (one double addition, then round half to even); an int `n` keeps
its whole seconds exactly and rounds `float(n % 10**6) + usdouble`. -/
def specMicro (usd : F64) : Num → Py Int
  | .float z => float_round_int (F64.add z usd)
  | .int n => do
    let r ← float_round_int (F64.add (F64.ofInt (n % 1000000)) usd)
    return n / 1000000 * 1000000 + r

/-- `timedelta(days, seconds, microseconds, milliseconds, minutes, hours, weeks)` on ints and
floats: Python's arithmetic for the three sums (in source order, each `int`-to-`float`
conversion able to raise `OverflowError`), then the value in microseconds
`10**6 * (days seconds + seconds seconds) + microseconds`, with
`usdouble = secondsfrac * 1e6`. -/
def specTd (days seconds microseconds milliseconds minutes hours weeks : Num) : Py Delta := do
  let D ← numAdd days (← numMulK weeks 7)
  let S ← numAdd seconds (← numAdd (← numMulK minutes 60) (← numMulK hours 3600))
  let U ← numAdd microseconds (← numMulK milliseconds 1000)
  let (ds, dsf) ← specDays D
  let (ss, sf) ← specSecs dsf S
  let m ← specMicro (F64.mul sf f1e6) U
  tdOfUs (1000000 * (ds + ss) + m)

abbrev I (n : Int) : TdNum := .int n
abbrev Fb (b : Nat) : TdNum := .float (F64.ofBits b)

/-- The whole behaviour of `timedelta(days, seconds, microseconds, milliseconds, minutes,
hours, weeks)` in Python:
* the first argument (signature order) that is neither `int` nor `float` raises `TypeError`;
* every combination of `int` and `float` arguments (each float any double: `-0.0`, NaN,
  infinities, huge values included) is `specTd`;
* all ints: also the int model `deltaPy` (whose value and overflow are `TimedeltaCtorExact`);
* on 3.15.2 (two fractional sources meeting): `seconds=0.5, microseconds=0.0` is 500000us,
  `seconds=2.5e-06, microseconds=1` is 4us, `seconds=2.5e-06, minutes=1e-07, hours=2.5` is
  2:30:00.000009, `milliseconds=1.5` is 1500us, `seconds=2.5e-06, hours=3.0, weeks=-3` is
  -21 days 3:00:00.000003, `days=1e-06, seconds=0.5` is 586400us;
* on 3.15.2 (one source): `days=0.5` is 12h, `days=-0.5` is -1 day + 12h, `days=1e-06` is
  86400us, `microseconds` 2.5, 3.5, -1.5 and 0.7 round to 2, 4, -2 and 1,
  `hours=10000000.1` is 416666 days 57960 s, `days=1e9` overflows with the day count,
  `days=nan` is `ValueError`, `seconds=inf` and `microseconds=-inf` `OverflowError`. -/
def TimedeltaNewSpec (f : TdNum → TdNum → TdNum → TdNum → TdNum → TdNum → TdNum → Py Delta) : Prop :=
  (∀ a1 a2 a3 a4 a5 a6 a7 name ty,
    firstOther [("days", a1), ("seconds", a2), ("microseconds", a3), ("milliseconds", a4),
      ("minutes", a5), ("hours", a6), ("weeks", a7)] = some (name, ty) →
    f a1 a2 a3 a4 a5 a6 a7 = .error (.typeError s!"~unsupported type for timedelta {name} component: {ty}")) ∧
  (∀ a1 a2 a3 a4 a5 a6 a7 : Num,
    f a1.td a2.td a3.td a4.td a5.td a6.td a7.td = specTd a1 a2 a3 a4 a5 a6 a7) ∧
  (∀ a b c d e g h : Int, f (I a) (I b) (I c) (I d) (I e) (I g) (I h) = deltaPy a b c d e g h) ∧
  -- two fractional sources (3.15.2)
  f (I 0) (Fb 0x3fe0000000000000) (Fb 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 500000⟩ ∧
  f (I 0) (Fb 0x3ec4f8b588e368f1) (I 1) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 4⟩ ∧
  f (I 0) (Fb 0x3ec4f8b588e368f1) (I 0) (I 0) (Fb 0x3e7ad7f29abcaf48) (Fb 0x4004000000000000) (I 0)
    = .ok ⟨0, 9000, 9⟩ ∧
  f (I 0) (I 0) (I 0) (Fb 0x3ff8000000000000) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 1500⟩ ∧
  f (I 0) (Fb 0x3ec4f8b588e368f1) (I 0) (I 0) (I 0) (Fb 0x4008000000000000) (I (-3)) = .ok ⟨-21, 10800, 3⟩ ∧
  f (Fb 0x3eb0c6f7a0b5ed8d) (Fb 0x3fe0000000000000) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 586400⟩ ∧
  -- one source (3.15.2)
  f (Fb 0x3fe0000000000000) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 43200, 0⟩ ∧
  f (Fb 0xbfe0000000000000) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨-1, 43200, 0⟩ ∧
  f (Fb 0x3eb0c6f7a0b5ed8d) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 86400⟩ ∧
  f (I 0) (I 0) (Fb 0x4004000000000000) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 2⟩ ∧
  f (I 0) (I 0) (Fb 0x400c000000000000) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 4⟩ ∧
  f (I 0) (I 0) (Fb 0xbff8000000000000) (I 0) (I 0) (I 0) (I 0) = .ok ⟨-1, 86399, 999998⟩ ∧
  f (I 0) (I 0) (Fb 0x3fe6666666666666) (I 0) (I 0) (I 0) (I 0) = .ok ⟨0, 0, 1⟩ ∧
  f (I 0) (I 0) (I 0) (I 0) (I 0) (Fb 0x416312d003333333) (I 0) = .ok ⟨416666, 57960, 0⟩ ∧
  f (Fb 0x41cdcd6500000000) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "timedelta # of days is too large: 1000000000") ∧
  f (.float F64.qnan) (I 0) (I 0) (I 0) (I 0) (I 0) (I 0) = .error (.valueError "cannot convert float NaN to integer") ∧
  f (I 0) (.float (F64.inf false)) (I 0) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "cannot convert float infinity to integer") ∧
  f (I 0) (I 0) (.float (F64.inf true)) (I 0) (I 0) (I 0) (I 0)
    = .error (.overflowError "cannot convert float infinity to integer")

/-! ### Lemmas -/

theorem ok_bind {α β : Type} (a : α) (g : α → Py β) : ((Except.ok a : Py α) >>= g) = g a := rfl

theorem typeCheck_td (name : String) (a : Num) (l : List (String × TdNum)) :
    tdTypeCheckPy ((name, a.td) :: l) = tdTypeCheckPy l := by
  cases a <;> rfl

theorem tdMul_td (a : Num) (k : Int) : tdMul a.td k = Num.td <$> numMulK a k := by
  cases a with
  | int n => rfl
  | float x =>
    simp only [tdMul, numMulK, Num.td, tdToFloat]
    cases PyLong_AsDouble k <;> rfl

theorem tdAdd_td (a b : Num) : tdAdd a.td b.td = Num.td <$> numAdd a b := by
  cases a <;> cases b <;> simp only [tdAdd, numAdd, Num.td, tdToFloat]
  · rfl
  · rename_i m y; cases PyLong_AsDouble m <;> rfl
  · rename_i x n; cases PyLong_AsDouble n <;> rfl
  · rfl

theorem map_bind' {α β γ : Type} (f : α → β) (x : Py α) (g : β → Py γ) :
    ((f <$> x) >>= g) = (x >>= fun a => g (f a)) := by
  cases x <;> rfl

/-- The model's last carry and range check (Py:751-761). -/
def tdFinish (d s us : Int) : Py Delta :=
  let s := s + us / 1000000
  let us := us % 1000000
  let d := d + s / 86400
  let s := s % 86400
  if d.natAbs > 999999999 then fmtIntErr d (fun t => .overflowError s!"timedelta # of days is too large: {t}")
  else .ok ⟨d, s, us⟩

/-- The model after the three sums (Py:692-761), copied from `deltaNumPy`. -/
def coreM (days seconds microseconds : TdNum) : Py Delta := do
  let (d, s, daysecondsfrac) ← tdDaysSplitPy days
  let (seconds, secondsfrac) ← tdSecondsSplitPy daysecondsfrac seconds
  let d := d + seconds / 86400
  let s := s + seconds % 86400
  let usdouble := F64.mul secondsfrac f1e6
  let (d, s, microseconds) ← tdMicroPy d s usdouble microseconds
  tdFinish d s microseconds

theorem deltaNumPy_core (a1 a2 a3 a4 a5 a6 a7 : Num) :
    deltaNumPy a1.td a2.td a3.td a4.td a5.td a6.td a7.td = (do
      let D ← numAdd a1 (← numMulK a7 7)
      let S ← numAdd a2 (← numAdd (← numMulK a5 60) (← numMulK a6 3600))
      let U ← numAdd a3 (← numMulK a4 1000)
      coreM D.td S.td U.td) := by
  unfold deltaNumPy
  simp only [typeCheck_td, tdMul_td, tdAdd_td, map_bind']
  rfl

/-- The carries keep the value: `tdFinish d s us` is the `timedelta` of
`d * 86400 * 10**6 + s * 10**6 + us` microseconds. -/
theorem tdFinish_ofUs (d s u : Int) : tdFinish d s u = tdOfUs (86400000000 * d + 1000000 * s + u) := by
  unfold tdFinish tdOfUs
  have e1 : d + (s + u / 1000000) / 86400 = (86400000000 * d + 1000000 * s + u) / 86400000000 := by omega
  have e2 : (s + u / 1000000) % 86400 = (86400000000 * d + 1000000 * s + u) % 86400000000 / 1000000 := by omega
  have e3 : u % 1000000 = (86400000000 * d + 1000000 * s + u) % 1000000 := by omega
  simp only [e1, e2, e3]

theorem tdOfUs_congr {a b : Int} (h : a = b) : tdOfUs a = tdOfUs b := by rw [h]

theorem ofInt_mod (n : Int) : tdToFloat (n % 1000000) = .ok (F64.ofInt (n % 1000000)) := by
  have h0 : 0 ≤ n % 1000000 := Int.emod_nonneg _ (by decide)
  have h1 : n % 1000000 < 1000000 := Int.emod_lt_of_pos _ (by decide)
  exact tdToFloat_small (by omega)

/-- The model after the sums is `specTd`'s value in microseconds, for every kind of the three
sums. -/
theorem coreM_spec (D S U : Num) : coreM D.td S.td U.td = (do
    let (ds, dsf) ← specDays D
    let (ss, sf) ← specSecs dsf S
    let m ← specMicro (F64.mul sf f1e6) U
    tdOfUs (1000000 * (ds + ss) + m)) := by
  cases D with
  | int dn =>
    cases S with
    | int sn =>
      cases U with
      | int un =>
        simp only [coreM, Num.td, tdDaysSplitPy, tdSecondsSplitPy, tdMicroPy, specDays, specSecs, specMicro,
          ok_bind, ofInt_mod, pure, Except.pure]
        cases float_round_int (F64.add (F64.ofInt (un % 1000000)) (F64.mul (F64.zero false) f1e6)) with
        | error e => rfl
        | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
      | float z =>
        simp only [coreM, Num.td, tdDaysSplitPy, tdSecondsSplitPy, tdMicroPy, specDays, specSecs, specMicro,
          ok_bind, pure, Except.pure]
        cases float_round_int (F64.add z (F64.mul (F64.zero false) f1e6)) with
        | error e => rfl
        | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
    | float y =>
      simp only [coreM, Num.td, tdDaysSplitPy, tdSecondsSplitPy, specDays, specSecs, ok_bind]
      generalize modfF y = p; rcases p with ⟨yf, yw⟩
      simp only []
      cases PyLong_FromDouble yw with
      | error e => rfl
      | ok sw =>
        simp only [ok_bind, pure, Except.pure]
        cases U with
        | int un =>
          simp only [tdMicroPy, specMicro, Num.td, ok_bind, ofInt_mod, pure, Except.pure]
          cases float_round_int (F64.add (F64.ofInt (un % 1000000)) (F64.mul (F64.add yf (F64.zero false)) f1e6)) with
          | error e => rfl
          | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
        | float z =>
          simp only [tdMicroPy, specMicro, Num.td, ok_bind, pure, Except.pure]
          cases float_round_int (F64.add z (F64.mul (F64.add yf (F64.zero false)) f1e6)) with
          | error e => rfl
          | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
  | float x =>
    simp only [coreM, Num.td, tdDaysSplitPy, specDays]
    generalize modfF x = p; rcases p with ⟨xf, xw⟩
    generalize modfF (F64.mul xf f86400) = p2; rcases p2 with ⟨xf2, xw2⟩
    simp only []
    cases PyLong_FromDouble xw2 with
    | error e => rfl
    | ok s0 =>
      simp only [ok_bind]
      cases PyLong_FromDouble xw with
      | error e => rfl
      | ok d0 =>
        simp only [ok_bind, pure, Except.pure]
        cases S with
        | int sn =>
          simp only [tdSecondsSplitPy, specSecs, Num.td, ok_bind, pure, Except.pure]
          cases U with
          | int un =>
            simp only [tdMicroPy, specMicro, Num.td, ok_bind, ofInt_mod, pure, Except.pure]
            cases float_round_int (F64.add (F64.ofInt (un % 1000000)) (F64.mul xf2 f1e6)) with
            | error e => rfl
            | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
          | float z =>
            simp only [tdMicroPy, specMicro, Num.td, ok_bind, pure, Except.pure]
            cases float_round_int (F64.add z (F64.mul xf2 f1e6)) with
            | error e => rfl
            | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
        | float y =>
          simp only [tdSecondsSplitPy, specSecs, Num.td, ok_bind]
          generalize modfF y = p; rcases p with ⟨yf, yw⟩
          simp only []
          cases PyLong_FromDouble yw with
          | error e => rfl
          | ok sw =>
            simp only [ok_bind, pure, Except.pure]
            cases U with
            | int un =>
              simp only [tdMicroPy, specMicro, Num.td, ok_bind, ofInt_mod, pure, Except.pure]
              cases float_round_int (F64.add (F64.ofInt (un % 1000000)) (F64.mul (F64.add yf xf2) f1e6)) with
              | error e => rfl
              | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)
            | float z =>
              simp only [tdMicroPy, specMicro, Num.td, ok_bind, pure, Except.pure]
              cases float_round_int (F64.add z (F64.mul (F64.add yf xf2) f1e6)) with
              | error e => rfl
              | ok r => simp only [ok_bind]; rw [tdFinish_ofUs]; exact tdOfUs_congr (by omega)

theorem deltaNumPy_spec (a1 a2 a3 a4 a5 a6 a7 : Num) :
    deltaNumPy a1.td a2.td a3.td a4.td a5.td a6.td a7.td = specTd a1 a2 a3 a4 a5 a6 a7 := by
  rw [deltaNumPy_core]
  unfold specTd
  simp only [coreM_spec]

theorem timedeltaNewWhole_proven : TimedeltaNewSpec deltaNumPy := by
  refine ⟨timedeltaTypeLoop_proven, deltaNumPy_spec, timedeltaNumPyInt_proven, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Wrong functions

Each differs from `deltaNumPy` on a 3.15.2 witness of `TimedeltaNewSpec` (and the same
mutation of `_pydatetime.timedelta.__new__` gives the wrong value on 3.15.2). -/

/-- Variations of the model: `noUsd` drops `usdouble` in the float branch (`round(z)`, Py:733),
`roundEach` rounds `usdouble` alone in the int branch (`m + round(usdouble)`, Py:744),
`leftAssoc` sums the seconds as `(seconds + minutes*60) + hours*3600` (Py:687),
`milliTrunc` uses `int(milliseconds)*1000` (Py:688), `dropFrac` leaves `daysecondsfrac` out
of `secondsfrac` (Py:712), `rnd` replaces `round`. -/
structure TdVar where
  noUsd : Bool := false
  roundEach : Bool := false
  leftAssoc : Bool := false
  milliTrunc : Bool := false
  dropFrac : Bool := false
  rnd : F64 → Py Int := float_round_int

def tdTruncArg : TdNum → Py TdNum
  | .float x => do return .int (← PyLong_FromDouble x)
  | a => .ok a

def deltaVar (v : TdVar) (days seconds microseconds milliseconds minutes hours weeks : TdNum) : Py Delta := do
  tdTypeCheckPy [("days", days), ("seconds", seconds), ("microseconds", microseconds),
      ("milliseconds", milliseconds), ("minutes", minutes), ("hours", hours), ("weeks", weeks)]
  let days ← tdAdd days (← tdMul weeks 7)
  let seconds ← if v.leftAssoc then do tdAdd (← tdAdd seconds (← tdMul minutes 60)) (← tdMul hours 3600)
    else tdAdd seconds (← tdAdd (← tdMul minutes 60) (← tdMul hours 3600))
  let ms ← if v.milliTrunc then tdTruncArg milliseconds else pure milliseconds
  let microseconds ← tdAdd microseconds (← tdMul ms 1000)
  let (d, s, daysecondsfrac) ← tdDaysSplitPy days
  let (seconds, secondsfrac) ← tdSecondsSplitPy (if v.dropFrac then F64.zero false else daysecondsfrac) seconds
  let d := d + seconds / 86400
  let s := s + seconds % 86400
  let usdouble := F64.mul secondsfrac f1e6
  let (d, s, m) ← match microseconds with
    | .float x => do
      let m ← v.rnd (if v.noUsd then x else F64.add x usdouble)
      let sec := m / 1000000
      pure (d + sec / 86400, s + sec % 86400, m % 1000000)
    | .int n => do
      let sec := n / 1000000
      let m ← if v.roundEach then do pure (n % 1000000 + (← v.rnd usdouble))
        else v.rnd (F64.add (← tdToFloat (n % 1000000)) usdouble)
      pure (d + sec / 86400, s + sec % 86400, m)
    | .other _ => throw .modelFuel
  tdFinish d s m

/-- Wrong function: `usdouble` dropped from the float branch (`round(microseconds)`). -/
def tdWrongNoUsd := deltaVar { noUsd := true }
/-- Wrong function: the int branch rounds `usdouble` alone (`m + round(usdouble)`). -/
def tdWrongRoundEach := deltaVar { roundEach := true }
/-- Wrong function: the seconds summed in another order. -/
def tdWrongOrder := deltaVar { leftAssoc := true }
/-- Wrong function: `int(milliseconds) * 1000`. -/
def tdWrongMilli := deltaVar { milliTrunc := true }
/-- Wrong function: `daysecondsfrac` not carried into `secondsfrac`. -/
def tdWrongDropFrac := deltaVar { dropFrac := true }
/-- Wrong function: `int()` (truncation) instead of `round()`. -/
def tdWrongTrunc := deltaVar { rnd := PyLong_FromDouble }
/-- Wrong function: round half away from zero. -/
def tdWrongHalfAway := deltaVar { rnd := fun x => PyLong_FromDouble (F64.roundAway x) }
/-- Wrong function: everything accumulated exactly and rounded once at the end (C's
`delta_new`, every argument given). -/
def tdWrongC (a1 a2 a3 a4 a5 a6 a7 : TdNum) : Py Delta :=
  deltaNumC (some a1) (some a2) (some a3) (some a4) (some a5) (some a6) (some a7)

theorem tdWrongNoUsd_rejected : ¬ TimedeltaNewSpec tdWrongNoUsd := by
  intro h; have := h.2.2.2.1; revert this; decide +kernel
theorem tdWrongRoundEach_rejected : ¬ TimedeltaNewSpec tdWrongRoundEach := by
  intro h; have := h.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongOrder_rejected : ¬ TimedeltaNewSpec tdWrongOrder := by
  intro h; have := h.2.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongMilli_rejected : ¬ TimedeltaNewSpec tdWrongMilli := by
  intro h; have := h.2.2.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongC_rejected : ¬ TimedeltaNewSpec tdWrongC := by
  intro h; have := h.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongDropFrac_rejected : ¬ TimedeltaNewSpec tdWrongDropFrac := by
  intro h; have := h.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongTrunc_rejected : ¬ TimedeltaNewSpec tdWrongTrunc := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem tdWrongHalfAway_rejected : ¬ TimedeltaNewSpec tdWrongHalfAway := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

end PyLean.Datetime.T12
