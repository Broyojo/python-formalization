import PyLean.Datetime.FromtsConv

/-!
Whole-body statements for the C side of `datetime.fromtimestamp` and `utcfromtimestamp`
(`datetime_from_timet_and_us`, `datetime_from_timestamp`, `datetime_datetime_fromtimestamp_impl`,
`datetime_datetime_utcfromtimestamp_impl`, Modules/_datetimemodule.c:5614-5844, models in
`T12E`), the wrong functions each one rejects, and the twin statements against `_pydatetime`.
The C library is `TsEnv`: `gm`/`lt` give the `struct tm` fields with the year as the exact
`tm_year + 1900` (`tm_year` itself an `int`), or fail (`OSError`). Witness libraries are the TZif
zones of `T12EProps` (`nyEnv`: America/New_York's 2020 fold; `leapEnvG`: one leap second), which
difftest/datetime_t12_diff.py writes the same way. CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64 PyLean.Binary64.F64

theorem sameOutcome_refl {α : Type} (p : Py α) : SameOutcome p p := by
  cases p <;> simp [SameOutcome]

/-- The year `2**31`, as glibc's `gmtime` gives it for `67767976233532800` (`tm_year` is
`2**31 - 1900`, an `int`). -/
def tsYear31 : Int := 67767976233532800

/-! ### `datetime_from_timet_and_us` -/

/-- The local seconds `local(epoch + n)` computes for the `time_t` `n` (:5588-5607, the
`epoch` added by the caller and taken off again): `localtime(n)`'s fields, unclamped, through
`utc_to_seconds` (year from `tm_year + 1900` in `int`). -/
def localSecs (env : TsEnv) (n : Int) : Py Int :=
  if fitsTimeT n then do
    let f ← env.lt n
    utcToSecondsC (cIntWrap (fld f 0)) (fld f 1) (fld f 2) (fld f 3) (fld f 4) (fld f 5)
  else .error timeTOverflow

theorem localC9_eq (env : TsEnv) (n : Int) : localC9 env (epochC + n) = localSecs env n := by
  unfold localC9 localSecs
  have e : epochC + n - epochC = n := by omega
  rw [e]
  by_cases h : fitsTimeT n
  · simp only [h, not_true_eq_false, ite_false, if_true] <;> rfl
  · simp only [h, not_false_eq_true, ite_true, ite_false] <;> rfl

/-- The whole behaviour of `datetime_from_timet_and_us(datetime, f, timet, us, tzinfo)`
(:5614-5661) for every C library, `time_t`, microsecond and `tzinfo`:
* the converter's failure (`gmtime` for `utc`, else `localtime`) is the result;
* with `gmtime`, or with a `tzinfo`, the datetime of the fields with `year = tm_year + 1900`
  evaluated in a 32-bit `int`, the second clamped to 59 (a leap second), `fold=0`;
* with `localtime` and no `tzinfo`, the fold probe in local seconds: the result's seconds
  `rs` (`utc_to_seconds`, its year `ValueError` first), the probe one day earlier, at the
  `time_t` `timet - 86400` (the `epoch` cancels), `transition = rs - probe - 86400`, and when it is
  negative the second probe at `timet + transition`, whose equality with `rs` sets `fold=1`; the
  probes read `localtime`'s second unclamped (a leap second is 60);
* on 3.15.2: in America/New_York's 2020 fold the second 01:30 has `fold=1` and the first
  `fold=0`; under a leap-second zone `78796800` is 23:59:59 with `fold=1` in local time and
  `fold=0` in UTC, `78796801` is 1972-07-01 00:00:00 with `fold=1` (the second probe lands on
  23:59:60, which `utc_to_seconds` takes as 00:00:00), and `78883200` is 23:59:59 with `fold=0`;
  the year `2**31` from `gmtime` is the `ValueError` for the year `-2147483648`. -/
def FromTimetUsSpec (f : TsEnv → Bool → Int → Int → Option Nat → Py DT) : Prop :=
  (∀ env utc timet us tz e, (if utc then env.gm timet else env.lt timet) = .error e →
    f env utc timet us tz = .error e) ∧
  (∀ env timet us tz fs, env.gm timet = .ok fs →
    f env true timet us tz = newDT ⟨cIntWrap (fld fs 0), fld fs 1, fld fs 2, fld fs 3, fld fs 4,
      min 59 (fld fs 5), us, 0, tz.map fun o => ⟨o, .custom 0⟩⟩) ∧
  (∀ env timet us o fs, env.lt timet = .ok fs →
    f env false timet us (some o) = newDT ⟨cIntWrap (fld fs 0), fld fs 1, fld fs 2, fld fs 3, fld fs 4,
      min 59 (fld fs 5), us, 0, some ⟨o, .custom 0⟩⟩) ∧
  (∀ env timet us fs, env.lt timet = .ok fs →
    f env false timet us none = (do
      let rs ← utcToSecondsC (cIntWrap (fld fs 0)) (fld fs 1) (fld fs 2) (fld fs 3) (fld fs 4) (min 59 (fld fs 5))
      let ps ← localSecs env (timet - 86400)
      let tr := rs - ps - 86400
      let fold : Int ← if tr < 0 then do
          let ps2 ← localSecs env (timet + tr)
          pure (if ps2 = rs then 1 else 0)
        else pure 0
      newDT ⟨cIntWrap (fld fs 0), fld fs 1, fld fs 2, fld fs 3, fld fs 4, min 59 (fld fs 5), us, fold, none⟩)) ∧
  f nyEnv false 1604212200 0 none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ ∧
  f nyEnv false 1604208600 0 none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ ∧
  f leapEnvG false 78796800 0 none = .ok ⟨1972, 6, 30, 23, 59, 59, 0, 1, none⟩ ∧
  f leapEnvG true 78796800 0 none = .ok ⟨1972, 6, 30, 23, 59, 59, 0, 0, none⟩ ∧
  f leapEnvG false 78796801 0 none = .ok ⟨1972, 7, 1, 0, 0, 0, 0, 1, none⟩ ∧
  f leapEnvG false 78883200 0 none = .ok ⟨1972, 7, 1, 23, 59, 59, 0, 0, none⟩ ∧
  f utcEnv true tsYear31 0 none = .error (.valueError "year must be in 1..9999, not -2147483648")

theorem fromTimetUsSpec_proven : FromTimetUsSpec fromTimetUsC := by
  refine ⟨fun env utc timet us tz e h => ?_, fun env timet us tz fs h => ?_, fun env timet us o fs h => ?_,
    fun env timet us fs h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases utc <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h <;>
      simp only [fromTimetUsC, h, bind, Except.bind, ite_true, Bool.false_eq_true, ite_false]
  · unfold fromTimetUsC
    simp only [ite_true, h, bind, Except.bind, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, pure,
      Except.pure]
  · unfold fromTimetUsC
    simp only [Bool.false_eq_true, ite_false, h, bind, Except.bind, Option.isNone_some, Bool.false_and, pure,
      Except.pure, Option.map_some]
  · simp only [fromTimetUsC, Bool.false_eq_true, ite_false, h, Option.isNone_none, Bool.not_false,
      Bool.and_self, ite_true, Option.map_none, bind, Except.bind, pure, Except.pure]
    have e1 : epochC + timet - maxFoldSeconds = epochC + (timet - 86400) := by unfold maxFoldSeconds; omega
    rw [e1, localC9_eq]
    cases utcToSecondsC (cIntWrap (fld fs 0)) (fld fs 1) (fld fs 2) (fld fs 3) (fld fs 4) (min 59 (fld fs 5)) with
    | error e => rfl
    | ok rs =>
      simp only
      cases localSecs env (timet - 86400) with
      | error e => rfl
      | ok ps =>
        simp only [show maxFoldSeconds = 86400 from rfl]
        have e2 : epochC + timet + (rs - ps - 86400) = epochC + (timet + (rs - ps - 86400)) := by omega
        rw [e2, localC9_eq]
  all_goals decide +kernel

/-- Wrong function: no leap-second clamp (`second = tm.tm_sec`). -/
def fromTimetUsNoClamp (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  newDT ⟨cIntWrap (fld f 0), fld f 1, fld f 2, fld f 3, fld f 4, fld f 5, us, 0, tz.map fun o => ⟨o, .custom 0⟩⟩

/-- Wrong function: no fold probe (`fold` always 0). -/
def fromTimetUsNoFold (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  newDT ⟨cIntWrap (fld f 0), fld f 1, fld f 2, fld f 3, fld f 4, min 59 (fld f 5), us, 0,
    tz.map fun o => ⟨o, .custom 0⟩⟩

/-- Wrong function: the year read without the `int` overflow of `tm_year + 1900`. -/
def fromTimetUsNoWrap (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  let year := fld f 0
  let second := min 59 (fld f 5)
  let fold ← if tz.isNone && !utc then do
      let rs ← utcToSecondsC year (fld f 1) (fld f 2) (fld f 3) (fld f 4) second
      let ps ← localC9 env (epochC + timet - maxFoldSeconds)
      let tr := rs - ps - maxFoldSeconds
      if tr < 0 then do
        let ps ← localC9 env (epochC + timet + tr)
        pure (if ps = rs then (1 : Int) else 0)
      else pure 0
    else pure 0
  newDT ⟨year, fld f 1, fld f 2, fld f 3, fld f 4, second, us, fold, tz.map fun o => ⟨o, .custom 0⟩⟩

/-- Wrong function: the probes as datetimes, built with the constructor's checks (Python's
`_fromtimestamp` probe, Py:1897-1899), so a leap second there is a `ValueError`. -/
def fromTimetUsChecked (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  if tz.isNone && !utc then do
    let p ← env.lt (timet - 86400)
    let _ ← newDT ⟨cIntWrap (fld p 0), fld p 1, fld p 2, fld p 3, fld p 4, fld p 5, 0, 0, none⟩
    let rs ← utcToSecondsC (cIntWrap (fld f 0)) (fld f 1) (fld f 2) (fld f 3) (fld f 4) (min 59 (fld f 5))
    let ps ← localSecs env (timet - 86400)
    let tr := rs - ps - 86400
    if tr < 0 then do
      let p2 ← env.lt (timet + tr)
      let _ ← newDT ⟨cIntWrap (fld p2 0), fld p2 1, fld p2 2, fld p2 3, fld p2 4, fld p2 5, 0, 0, none⟩
    fromTimetUsC env utc timet us tz
  else fromTimetUsC env utc timet us tz

/-- Wrong function: the first probe a day ahead (`epoch + timet + max_fold_seconds`). -/
def fromTimetUsAhead (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  let year := cIntWrap (fld f 0)
  let second := min 59 (fld f 5)
  let fold ← if tz.isNone && !utc then do
      let rs ← utcToSecondsC year (fld f 1) (fld f 2) (fld f 3) (fld f 4) second
      let ps ← localC9 env (epochC + timet + maxFoldSeconds)
      let tr := rs - ps - maxFoldSeconds
      if tr < 0 then do
        let ps ← localC9 env (epochC + timet + tr)
        pure (if ps = rs then (1 : Int) else 0)
      else pure 0
    else pure 0
  newDT ⟨year, fld f 1, fld f 2, fld f 3, fld f 4, second, us, fold, tz.map fun o => ⟨o, .custom 0⟩⟩

/-- A leap second in UTC is 23:59:59, not `ValueError`. -/
theorem fromTimetUsNoClamp_rejected : ¬ FromTimetUsSpec fromTimetUsNoClamp := by
  intro h; have := h.2.2.2.2.2.2.2.1; revert this; decide +kernel
/-- The second 01:30 of the New York fold has `fold=1`. -/
theorem fromTimetUsNoFold_rejected : ¬ FromTimetUsSpec fromTimetUsNoFold := by
  intro h; have := h.2.2.2.2.1; revert this; decide +kernel
/-- The year `2**31` is reported as `-2147483648` on 3.15.2. -/
theorem fromTimetUsNoWrap_rejected : ¬ FromTimetUsSpec fromTimetUsNoWrap := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2; revert this; decide +kernel
/-- `78796801` under the leap-second zone is a datetime in C (`local()` does not check the
probe's second 60), `ValueError` with checked probes. -/
theorem fromTimetUsChecked_rejected : ¬ FromTimetUsSpec fromTimetUsChecked := by
  intro h; have := h.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
/-- With the probe a day ahead the New York fold is missed. -/
theorem fromTimetUsAhead_rejected : ¬ FromTimetUsSpec fromTimetUsAhead := by
  intro h; have := h.2.2.2.2.1; revert this; decide +kernel

/-! ### `datetime_from_timestamp` -/

def fI : TsArg := .obj "FI" "FI" (oD 0x3ff4000000000000) (some (.ok (.exact 7)))
def iOver : TsArg := .obj "IO" "IO" none (some (.error (.overflowError "boom")))

/-- The whole behaviour of `datetime_from_timestamp(datetime, f, timestamp, tzinfo)`
(:5671-5682), i.e. `_PyTime_ObjectToTimeval(timestamp, ROUND_HALF_EVEN)` (pytime.c:530-534,
:453-480, :405-450) then `datetime_from_timet_and_us`, for every C library, flag, `tzinfo` and
timestamp:
* an `int` is the `time_t` itself with 0 microseconds (`OverflowError` outside 64 bits);
* an object whose type has `__index__` goes that way first, whatever its `__float__`: the
  value as an `int`; an `OverflowError` out of `__index__` (or out of the deprecation warning
  for an `int` subclass) becomes `timestamp out of range for platform time_t`, any other
  exception passes; a strict `int` subclass is warned about at the caller's frame; another type
  is `TypeError`;
* otherwise `PyFloat_AsDouble`: `__float__`'s exception, value, warned subclass value or
  `TypeError`; without `__float__` the `TypeError` naming `tp_name` cut to 50 UTF-8 bytes;
* a NaN is `ValueError: Invalid value NaN (not a number)`;
* every other double goes through exactly Python's conversion (`math.modf`, `round()` half
  even of `frac * 1e6`, the one-second carry, the `time_t` of the integral part,
  `pyTimeval`), so C and Python take the same `time_t` and microseconds for every double;
* on 3.15.2 (`TZ=UTC`): `0.9999995` is 00:00:01, `-0.9999995` 1969-12-31 23:59:59, `1.5e-06`
  and `2.5e-06` 2us, `-1.5e-06` 23:59:59.999998, `5e-07` 0us, `-0.0` the epoch, `2.0**63` and an
  infinity `OverflowError`, `-2.0**63` the library's `OSError`; an object with `__float__`
  returning 1.25 and `__index__` returning 7 is 00:00:07; an `__index__` raising
  `OverflowError('boom')` gives the `time_t` message. -/
def FromTimestampSpec (f : TsEnv → Bool → TsArg → Option Nat → Py DT) : Prop :=
  (∀ env utc tz n, -2 ^ 63 ≤ n → n < 2 ^ 63 → f env utc (.int n) tz = fromTimetUsC env utc n 0 tz) ∧
  (∀ env utc tz n, ¬(-2 ^ 63 ≤ n ∧ n < 2 ^ 63) → f env utc (.int n) tz = .error timeTOverflow) ∧
  (∀ env utc tz tp fq flt n, f env utc (.obj tp fq flt (some (.ok (.exact n)))) tz = f env utc (.int n) tz) ∧
  (∀ env utc tz tp fq flt m, f env utc (.obj tp fq flt (some (.error (.overflowError m)))) tz = .error timeTOverflow) ∧
  (∀ env utc tz tp fq flt e, (∀ m, e ≠ .overflowError m) →
    f env utc (.obj tp fq flt (some (.error e))) tz = .error e) ∧
  (∀ env utc tz tp fq flt n ty, f env utc (.obj tp fq flt (some (.ok (.sub n ty)))) tz =
    match env.warn (indexSubMsg fq ty) 0 with
    | .error (.overflowError _) => .error timeTOverflow
    | .error e => .error e
    | .ok () => f env utc (.int n) tz) ∧
  (∀ env utc tz tp fq flt ty, f env utc (.obj tp fq flt (some (.ok (.wrong ty)))) tz =
    .error (.typeError s!"{fq}.__index__() must return an int, not {ty}")) ∧
  (∀ env utc tz tp fq e, f env utc (.obj tp fq (some (.error e)) none) tz = .error e) ∧
  (∀ env utc tz tp fq v, f env utc (.obj tp fq (some (.ok (.exact v))) none) tz = f env utc (.float v) tz) ∧
  (∀ env utc tz tp fq v ty, f env utc (.obj tp fq (some (.ok (.sub v ty))) none) tz =
    (do env.warn (floatSubMsg fq ty) 0; f env utc (.float v) tz)) ∧
  (∀ env utc tz tp fq ty, f env utc (.obj tp fq (some (.ok (.wrong ty))) none) tz =
    .error (.typeError s!"{fq}.__float__() must return a float, not {ty}")) ∧
  (∀ env utc tz tp fq, f env utc (.obj tp fq none none) tz =
    .error (.typeError s!"must be real number, not {MathInt.tpNameCut 50 tp}")) ∧
  (∀ env utc tz x, x.isNaN = true → f env utc (.float x) tz = .error (.valueError "Invalid value NaN (not a number)")) ∧
  (∀ env utc tz x, x.isNaN = false →
    f env utc (.float x) tz = (pyTimeval x).bind fun p => fromTimetUsC env utc p.1 p.2 tz) ∧
  f utcEnv true (fl 0x3feffffef39085f5) none = .ok ⟨1970, 1, 1, 0, 0, 1, 0, 0, none⟩ ∧
  f utcEnv true (fl 0xbfeffffef39085f5) none = .ok ⟨1969, 12, 31, 23, 59, 59, 0, 0, none⟩ ∧
  f utcEnv true (fl 0x3eb92a737110e454) none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv true (fl 0x3ec4f8b588e368f1) none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv true (fl 0xbeb92a737110e454) none = .ok ⟨1969, 12, 31, 23, 59, 59, 999998, 0, none⟩ ∧
  f utcEnv true (fl 0x3ea0c6f7a0b5ed8d) none = .ok ⟨1970, 1, 1, 0, 0, 0, 0, 0, none⟩ ∧
  f utcEnv true (fl 0x8000000000000000) none = .ok ⟨1970, 1, 1, 0, 0, 0, 0, 0, none⟩ ∧
  f utcEnv true (fl 0x43e0000000000000) none = .error timeTOverflow ∧
  f utcEnv true (fl 0x7ff0000000000000) none = .error timeTOverflow ∧
  f utcEnv true (fl 0xc3e0000000000000) none = .error (.named "OSError" "[Errno 75] Value too large for defined data type") ∧
  f utcEnv true fI none = .ok ⟨1970, 1, 1, 0, 0, 7, 0, 0, none⟩ ∧
  f utcEnv true iOver none = .error timeTOverflow

theorem fromTimestampSpec_proven : FromTimestampSpec fromTimestampC := by
  refine ⟨fun env utc tz n h1 h2 => ?_, fun env utc tz n h => ?_, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun env utc tz tp fq flt e he => ?_, fun env utc tz tp fq flt n ty => ?_, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun env utc tz tp fq v ty => ?_, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun env utc tz x hx => ?_, fun env utc tz x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fromTimestampC
    rw [show objToTimeval env (.int n) = .ok (n, 0) from if_pos ⟨h1, h2⟩]; rfl
  · unfold fromTimestampC
    rw [show objToTimeval env (.int n) = .error timeTOverflow from if_neg h]; rfl
  · unfold fromTimestampC objToTimeval numberIndex
    cases e with
    | overflowError m => exact absurd rfl (he m)
    | _ => rfl
  · unfold fromTimestampC objToTimeval numberIndex
    simp only [bind, Except.bind]
    cases hw : env.warn (indexSubMsg fq ty) 0 with
    | error e => cases e <;> rfl
    | ok u => rfl
  · unfold fromTimestampC objToTimeval floatAsDouble
    simp only [bind, Except.bind]
    cases env.warn (floatSubMsg fq ty) 0 <;> rfl
  · unfold fromTimestampC objToTimeval floatAsDouble doubleToTimeval
    simp [bind, Except.bind, hx]
  · unfold fromTimestampC objToTimeval floatAsDouble
    simp only [bind, Except.bind]
    rw [doubleToTimeval_eq x hx]
  all_goals decide +kernel

/-- Wrong function: `__float__` before `__index__` (Python's `math.modf` order). -/
def fromTimestampFloatFirst (env : TsEnv) (utc : Bool) (t : TsArg) (tz : Option Nat) : Py DT :=
  match t with
  | .obj tp fq (some r) _ => fromTimestampC env utc (.obj tp fq (some r) none) tz
  | t => fromTimestampC env utc t tz

/-- Wrong function: `__index__`'s own `OverflowError` passed on unchanged. -/
def fromTimestampKeepOverflow (env : TsEnv) (utc : Bool) (t : TsArg) (tz : Option Nat) : Py DT :=
  match t with
  | .obj _ _ _ (some (.error e)) => .error e
  | t => fromTimestampC env utc t tz

/-- `doubleToTimeval` with another rounding of `frac * 1e6`. -/
def doubleToTimevalWith (rnd : F64 → F64) (d : F64) : Py (Int × Int) :=
  if d.isNaN then .error (.valueError "Invalid value NaN (not a number)")
  else
    let (fp, ip) := modfF d
    let fp := rnd (F64.mul fp f1e6)
    let (fp, ip) :=
      if F64.ge fp f1e6 then (F64.sub fp f1e6, F64.add ip (F64.ofInt 1))
      else if F64.lt fp (F64.zero false) then (F64.add fp f1e6, F64.sub ip (F64.ofInt 1))
      else (fp, ip)
    if F64.le (F64.ofInt (-2 ^ 63)) ip && F64.lt ip (F64.ofInt (2 ^ 63)) then .ok (ip.truncInt, fp.truncInt)
    else .error timeTOverflow

def fromTimestampWith (rnd : F64 → F64) (env : TsEnv) (utc : Bool) (t : TsArg) (tz : Option Nat) : Py DT :=
  match t with
  | .float x => do let (timet, us) ← doubleToTimevalWith rnd x; fromTimetUsC env utc timet us tz
  | t => fromTimestampC env utc t tz

/-- An object with `__float__` 1.25 and `__index__` 7 is 7 seconds in C. -/
theorem fromTimestampFloatFirst_rejected : ¬ FromTimestampSpec fromTimestampFloatFirst := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
/-- `__index__` raising `OverflowError('boom')` gives the `time_t` message. -/
theorem fromTimestampKeepOverflow_rejected : ¬ FromTimestampSpec fromTimestampKeepOverflow := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; revert this; decide +kernel
/-- Half away from zero (`round` alone): `2.5e-06` would be 3us. -/
theorem fromTimestampHalfAway_rejected : ¬ FromTimestampSpec (fromTimestampWith F64.roundAway) := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
/-- Truncation: `0.9999995` would be 999999us. -/
theorem fromTimestampTrunc_rejected : ¬ FromTimestampSpec (fromTimestampWith F64.trunc) := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

/-! ### `datetime_datetime_fromtimestamp_impl` -/

def lookupFu : DT → Py DT := fun _ => .error (.named "LookupError" "fu")

/-- The whole behaviour of `datetime.fromtimestamp(timestamp, tz)` in C
(`datetime_datetime_fromtimestamp_impl`, :5783-5803) for every C library, `fromutc` callback,
timestamp and `tz`:
* a `tz` that is neither `None` nor a `tzinfo` is `TypeError` naming its type, before the
  timestamp is read (so a NaN timestamp with `tz=5` is that `TypeError`);
* `None`: `datetime_from_timestamp` with `localtime` (the fold probe);
* a `tzinfo`: `datetime_from_timestamp` with `gmtime` and that `tzinfo`, then
  `tz.fromutc(...)`, whose exception or result is the result; `localtime` is never consulted;
* on 3.15.2: the New York fold (`fold=1` for the second 01:30), the leap-second zone's
  `78796801` as 1972-07-01 00:00:00 `fold=1`, a `fromutc` raising `LookupError` passed on. -/
def FromtimestampImplSpec (f : TsEnv → (DT → Py DT) → TsArg → TzArg → Py DT) : Prop :=
  (∀ env cb t ty, f env cb t (.other ty) =
    .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not type '{ty}'")) ∧
  (∀ env cb t, f env cb t .none_ = fromTimestampC env false t none) ∧
  (∀ env cb t o, f env cb t (.tz o) = (fromTimestampC env true t (some o)).bind cb) ∧
  (∀ env env' cb t o, env.gm = env'.gm → env.warn = env'.warn → f env cb t (.tz o) = f env' cb t (.tz o)) ∧
  f nyEnv pure (.int 1604212200) .none_ = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ ∧
  f nyEnv pure (.int 1604208600) .none_ = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ ∧
  f leapEnvG pure (.int 78796801) .none_ = .ok ⟨1972, 7, 1, 0, 0, 0, 0, 1, none⟩ ∧
  f utcEnv lookupFu (.int 0) (.tz 3) = .error (.named "LookupError" "fu") ∧
  f utcEnv pure (fl 0x7ff8000000000000) (.other "int") =
    .error (.typeError "~tzinfo argument must be None or of a tzinfo subclass, not type 'int'")

/-- `_PyTime_ObjectToTimeval` never reads `localtime`. -/
theorem objToTimeval_lt (g l l' : Int → Py (List Int)) (w : String → Int → Py Unit) (t : TsArg) :
    objToTimeval ⟨g, l, w⟩ t = objToTimeval ⟨g, l', w⟩ t := by
  cases t <;> rfl

theorem fromtimestampImplSpec_proven : FromtimestampImplSpec fromtimestampC := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun env env' cb t o hg hw => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, l, w⟩ := env
    obtain ⟨g', l', w'⟩ := env'
    simp only at hg hw
    subst hg hw
    unfold fromtimestampC fromTimestampC fromTimetUsC
    simp only [ite_true, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [objToTimeval_lt g l l' w t]
  all_goals decide +kernel

/-- Wrong function: the `tz` path in local time (`localtime` for every `tz`). -/
def fromtimestampLocal (env : TsEnv) (cb : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .tz o => do cb (← fromTimestampC env false t (some o))
  | tz => fromtimestampC env cb t tz

/-- Wrong function: the timestamp converted before `check_tzinfo_subclass`. -/
def fromtimestampLateCheck (env : TsEnv) (cb : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT := do
  let _ ← objToTimeval env t
  fromtimestampC env cb t tz

/-- Wrong function: the UTC datetime returned without `tz.fromutc`. -/
def fromtimestampNoFromutc (env : TsEnv) (cb : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .tz o => fromTimestampC env true t (some o)
  | tz => fromtimestampC env cb t tz

/-- Wrong function: Python's message (no `type`). -/
def fromtimestampPyMsg (env : TsEnv) (cb : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not '{ty}'")
  | tz => fromtimestampC env cb t tz

theorem fromtimestampLocal_rejected : ¬ FromtimestampImplSpec fromtimestampLocal := by
  intro h
  have := h.2.2.2.1 nyEnv ⟨nyEnv.gm, glibcGm, nyEnv.warn⟩ pure (.int 1604212200) 3 rfl rfl
  revert this; decide +kernel
theorem fromtimestampLateCheck_rejected : ¬ FromtimestampImplSpec fromtimestampLateCheck := by
  intro h; have := h.2.2.2.2.2.2.2.2; revert this; decide +kernel
theorem fromtimestampNoFromutc_rejected : ¬ FromtimestampImplSpec fromtimestampNoFromutc := by
  intro h; have := h.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtimestampPyMsg_rejected : ¬ FromtimestampImplSpec fromtimestampPyMsg := by
  intro h; have := h.2.2.2.2.2.2.2.2; revert this; decide +kernel

/-! ### `datetime_datetime_utcfromtimestamp_impl` -/

/-- The whole behaviour of `datetime.utcfromtimestamp(timestamp)` in C
(`datetime_datetime_utcfromtimestamp_impl`, :5831-5844) for every C library and timestamp: the
`DeprecationWarning` with C's text at the caller's frame first, its exception (a filter) ending
the call before the timestamp is read; then `datetime_from_timestamp` with `gmtime` and no
`tzinfo` (no fold probe, `localtime` never consulted); on 3.15.2 under an `"error"` filter a NaN
timestamp is the `DeprecationWarning`, a leap second is 23:59:59 `fold=0`, the year `2**31` is
the `ValueError` for `-2147483648`, and an object with `__float__` 1.25 and `__index__` 7 is
00:00:07. -/
def UtcfromtimestampImplSpec (f : TsEnv → TsArg → Py DT) : Prop :=
  (∀ env t, f env t = (env.warn utcMsgC 0).bind fun _ => fromTimestampC env true t none) ∧
  (∀ env env' t, env.gm = env'.gm → env.warn = env'.warn → f env t = f env' t) ∧
  f errWarnEnv (fl 0x7ff8000000000000) = .error (.named "DeprecationWarning" utcMsgC) ∧
  f leapEnvG (.int 78796800) = .ok ⟨1972, 6, 30, 23, 59, 59, 0, 0, none⟩ ∧
  f utcEnv (.int tsYear31) = .error (.valueError "year must be in 1..9999, not -2147483648") ∧
  f utcEnv fI = .ok ⟨1970, 1, 1, 0, 0, 7, 0, 0, none⟩

theorem utcfromtimestampImplSpec_proven : UtcfromtimestampImplSpec utcfromtimestampC := by
  refine ⟨fun _ _ => rfl, fun env env' t hg hw => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, l, w⟩ := env
    obtain ⟨g', l', w'⟩ := env'
    simp only at hg hw
    subst hg hw
    unfold utcfromtimestampC fromTimestampC fromTimetUsC
    simp only [ite_true, Option.isNone_none, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [objToTimeval_lt g l l' w t]
  all_goals decide +kernel

/-- Wrong function: the warning after the conversion. -/
def utcfromtimestampLate (env : TsEnv) (t : TsArg) : Py DT := do
  let r ← fromTimestampC env true t none
  env.warn utcMsgC 0
  pure r

/-- Wrong function: the warning attributed one frame higher (`stacklevel=2` from C). -/
def utcfromtimestampStack (env : TsEnv) (t : TsArg) : Py DT := do
  env.warn utcMsgC 1
  fromTimestampC env true t none

/-- Wrong function: local time. -/
def utcfromtimestampLocal (env : TsEnv) (t : TsArg) : Py DT := do
  env.warn utcMsgC 0
  fromTimestampC env false t none

/-- Wrong function: Python's text. -/
def utcfromtimestampPyText (env : TsEnv) (t : TsArg) : Py DT := do
  env.warn utcMsgPy 0
  fromTimestampC env true t none

theorem utcfromtimestampLate_rejected : ¬ UtcfromtimestampImplSpec utcfromtimestampLate := by
  intro h; have := h.2.2.1; revert this; decide +kernel
theorem utcfromtimestampStack_rejected : ¬ UtcfromtimestampImplSpec utcfromtimestampStack := by
  intro h
  have := h.1 ⟨glibcGm, glibcGm, fun _ l => if l = 0 then .ok () else .error (.named "DeprecationWarning" "")⟩ (.int 0)
  revert this; decide +kernel
theorem utcfromtimestampLocal_rejected : ¬ UtcfromtimestampImplSpec utcfromtimestampLocal := by
  intro h
  have := h.2.1 nyEnv ⟨nyEnv.gm, glibcGm, nyEnv.warn⟩ (.int 1604212200) rfl rfl
  revert this; decide +kernel
theorem utcfromtimestampPyText_rejected : ¬ UtcfromtimestampImplSpec utcfromtimestampPyText := by
  intro h; have := h.2.2.1; revert this; decide +kernel

/-! ### Twins -/

theorem pyTimeval_nan {x : F64} (hx : x.isNaN = true) :
    pyTimeval x = .error (.valueError "cannot convert float NaN to integer") := by
  have hm : modfF x = (x, x) := by simp [modfF, hx]
  have hmul : F64.mul x f1e6 = qnan := by simp [F64.mul, hx]
  have hr : float_round_int qnan = .error (.valueError "cannot convert float NaN to integer") := by decide +kernel
  unfold pyTimeval
  rw [hm]; simp only; rw [hmul, hr]; rfl

/-- `fromtimestamp(x, tz)` with a `tzinfo`, in Python, after `math.modf`: the conversion, then
`gmtime`, `datetime(...)` with the clamped second, then `tz.fromutc`. -/
theorem fromtimestampPy_tz (env : TsEnv) (cb : DT → Py DT) (x : F64) (o : Nat) :
    fromtimestampPy env cb (.float x) (.tz o) =
      (pyTimeval x).bind fun p => (env.gm p.1).bind fun fs =>
        (newDT ⟨fld fs 0, fld fs 1, fld fs 2, fld fs 3, fld fs 4, min (fld fs 5) 59, p.2, 0, some ⟨o, .custom 0⟩⟩).bind cb := by
  unfold fromtimestampPy fromtsPy tsToDouble floatAsDouble pyTimeval convPy mkFromFields
  simp only [bind, Except.bind, ite_true, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    Option.isSome_some, Option.map_some, pure, Except.pure]
  rcases modfF x with ⟨frac, w⟩
  simp only
  cases float_round_int (F64.mul frac f1e6) with
  | error _ => rfl
  | ok us =>
    simp only [asDouble_one]
    split
    · cases floatToTimeT (F64.add w (F64.ofInt 1)) with
      | error _ => rfl
      | ok n => simp only <;> cases env.gm n <;> rfl
    · split
      · cases floatToTimeT (F64.sub w (F64.ofInt 1)) with
        | error _ => rfl
        | ok n => simp only <;> cases env.gm n <;> rfl
      · cases floatToTimeT w with
        | error _ => rfl
        | ok n => simp only <;> cases env.gm n <;> rfl

/-- `utcfromtimestamp(x)` in Python after the warning: the conversion, `gmtime`, the
constructor. -/
theorem utcfromtimestampPy_eq (env : TsEnv) (cb : DT → Py DT) (x : F64) :
    utcfromtimestampPy env cb (.float x) = (env.warn utcMsgPy (2 - 2)).bind fun _ =>
      (pyTimeval x).bind fun p => (env.gm p.1).bind fun fs =>
        newDT ⟨fld fs 0, fld fs 1, fld fs 2, fld fs 3, fld fs 4, min (fld fs 5) 59, p.2, 0, none⟩ := by
  unfold utcfromtimestampPy fromtsPy tsToDouble floatAsDouble pyTimeval convPy mkFromFields
  simp only [bind, Except.bind, ite_true, Option.isNone_none, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ite_false, Option.isSome_none, Option.map_none, pure, Except.pure]
  cases env.warn utcMsgPy (2 - 2) with
  | error _ => rfl
  | ok _ =>
    simp only
    rcases modfF x with ⟨frac, w⟩
    simp only
    cases float_round_int (F64.mul frac f1e6) with
    | error _ => rfl
    | ok us =>
      simp only [asDouble_one]
      split
      · cases floatToTimeT (F64.add w (F64.ofInt 1)) with
        | error _ => rfl
        | ok n =>
          simp only; cases env.gm n with
          | error _ => rfl
          | ok fs => simp only; split <;> next _ h => exact h.symm
      · split
        · cases floatToTimeT (F64.sub w (F64.ofInt 1)) with
          | error _ => rfl
          | ok n =>
            simp only; cases env.gm n with
            | error _ => rfl
            | ok fs => simp only; split <;> next _ h => exact h.symm
        · cases floatToTimeT w with
          | error _ => rfl
          | ok n =>
            simp only; cases env.gm n with
            | error _ => rfl
            | ok fs => simp only; split <;> next _ h => exact h.symm

/-- `tm_year` is an `int`: the C library's year `y` has `y - 1900` in the 32-bit range. -/
def GmYearsC (env : TsEnv) : Prop :=
  ∀ n fs, env.gm n = .ok fs → -2 ^ 31 ≤ fld fs 0 - 1900 ∧ fld fs 0 - 1900 < 2 ^ 31

theorem cIntWrap_id {y : Int} (h1 : -2 ^ 31 ≤ y) (h2 : y < 2 ^ 31) : cIntWrap y = y := by
  unfold cIntWrap
  simp only [show (2 : Int) ^ 32 = 4294967296 from rfl, show (2 : Int) ^ 31 = 2147483648 from rfl] at *
  split <;> omega

theorem cIntWrap_bad {y : Int} (h1 : 2 ^ 31 ≤ y) (h2 : y < 2 ^ 31 + 1900) : cIntWrap y < 1 := by
  unfold cIntWrap
  simp only [show (2 : Int) ^ 32 = 4294967296 from rfl, show (2 : Int) ^ 31 = 2147483648 from rfl] at *
  split <;> omega

theorem newDT_badYear (y m d h mi s us fold : Int) (tz : Option Tz) (hy : ¬(1 ≤ y ∧ y ≤ 9999)) :
    ∃ msg, newDT ⟨y, m, d, h, mi, s, us, fold, tz⟩ = .error (.valueError msg) := by
  refine ⟨s!"year must be in 1..9999, not {y}", ?_⟩
  unfold newDT checkDate
  simp only [MINYEAR, MAXYEAR]
  rw [if_pos hy]; rfl

/-- The same datetime in both twins once the fields are in: C's year is the `int` evaluation of
`tm_year + 1900`, which differs from the exact year only when both are out of range. -/
theorem newDT_twin (env : TsEnv) (hy : GmYearsC env) (n : Int) (fs : List Int) (hg : env.gm n = .ok fs)
    (m d h mi s us : Int) (tz : Option Tz) :
    SameOutcome (newDT ⟨fld fs 0, m, d, h, mi, s, us, 0, tz⟩) (newDT ⟨cIntWrap (fld fs 0), m, d, h, mi, s, us, 0, tz⟩) := by
  obtain ⟨h1, h2⟩ := hy n fs hg
  by_cases hr : -2 ^ 31 ≤ fld fs 0 ∧ fld fs 0 < 2 ^ 31
  · rw [cIntWrap_id hr.1 hr.2]; exact sameOutcome_refl _
  · have hb : 2 ^ 31 ≤ fld fs 0 ∧ fld fs 0 < 2 ^ 31 + 1900 := by omega
    obtain ⟨m1, e1⟩ := newDT_badYear (fld fs 0) m d h mi s us 0 tz (by omega)
    obtain ⟨m2, e2⟩ := newDT_badYear (cIntWrap (fld fs 0)) m d h mi s us 0 tz
      (by have := cIntWrap_bad hb.1 hb.2; omega)
    rw [e1, e2]; simp [SameOutcome, PyExc.className]

theorem sameOutcome_bind {α β : Type} (p : Py α) (k1 k2 : α → Py β) (h : ∀ a, SameOutcome (k1 a) (k2 a)) :
    SameOutcome (p.bind k1) (p.bind k2) := by
  cases p with
  | error e => simp [Except.bind, SameOutcome]
  | ok a => exact h a

theorem sameOutcome_bind2 {α β : Type} (p q : Py α) (k : α → Py β) (h : SameOutcome p q)
    (hk : ∀ a, SameOutcome (k a) (k a)) : SameOutcome (p.bind k) (q.bind k) := by
  cases p with
  | error e => cases q with
    | error e' => simp [Except.bind, SameOutcome] at h ⊢; exact h
    | ok _ => simp [SameOutcome] at h
  | ok a => cases q with
    | error _ => simp [SameOutcome] at h
    | ok b => simp [SameOutcome] at h; subst h; exact hk a

/-- `datetime.fromtimestamp(x, tz)` with a `tzinfo` agrees between the twins (value, or exception
class) for every double `x`, every `fromutc` callback and every C library whose `tm_year` is an
`int`; so does `utcfromtimestamp(x)` when the deprecation warning does not raise (its text
differs between the twins: `UtcWarningTwins`). Both take the same `time_t` and microseconds for
every double (round half even, the carry, the `time_t` range), the same `gmtime` fields and the
same clamped second; C's year is `tm_year + 1900` evaluated in `int`, which only changes a year
that is out of range anyway; a NaN is `ValueError` in both (`Invalid value NaN (not a number)` in
C, `cannot convert float NaN to integer` in Python). The local-time path is not covered: its
fold probes differ (`datetime-pydatetime-fromtimestamp-twins-small`). -/
def FromtimestampUtcTwins : Prop :=
  ∀ (env : TsEnv) (cb : DT → Py DT) (x : F64), GmYearsC env →
    (∀ o, SameOutcome (fromtimestampPy env cb (.float x) (.tz o)) (fromtimestampC env cb (.float x) (.tz o))) ∧
    ((∀ m l, env.warn m l = .ok ()) →
      SameOutcome (utcfromtimestampPy env cb (.float x)) (utcfromtimestampC env (.float x)))

theorem fromtimestampUtcTwins_proven : FromtimestampUtcTwins := by
  intro env cb x hy
  have hc : ∀ tz : Option Nat, fromTimestampC env true (.float x) tz =
      (doubleToTimeval x).bind fun p => (env.gm p.1).bind fun fs =>
        newDT ⟨cIntWrap (fld fs 0), fld fs 1, fld fs 2, fld fs 3, fld fs 4, min 59 (fld fs 5), p.2, 0,
          tz.map fun o => ⟨o, .custom 0⟩⟩ := by
    intro tz
    unfold fromTimestampC objToTimeval floatAsDouble fromTimetUsC
    simp only [bind, Except.bind, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, pure,
      Except.pure]
  have core : ∀ (tz : Option Tz) (k : DT → Py DT),
      SameOutcome ((pyTimeval x).bind fun p => (env.gm p.1).bind fun fs =>
          (newDT ⟨fld fs 0, fld fs 1, fld fs 2, fld fs 3, fld fs 4, min (fld fs 5) 59, p.2, 0, tz⟩).bind k)
        ((doubleToTimeval x).bind fun p => (env.gm p.1).bind fun fs =>
          (newDT ⟨cIntWrap (fld fs 0), fld fs 1, fld fs 2, fld fs 3, fld fs 4, min 59 (fld fs 5), p.2, 0, tz⟩).bind k) := by
    intro tz k
    by_cases hn : x.isNaN = true
    · rw [pyTimeval_nan hn]
      simp [doubleToTimeval, hn, Except.bind, SameOutcome, PyExc.className]
    · have hn' : x.isNaN = false := by simpa using hn
      rw [doubleToTimeval_eq x hn']
      apply sameOutcome_bind; intro p
      cases hg : env.gm p.1 with
      | error e => exact sameOutcome_refl _
      | ok fs =>
        simp only [Except.bind]
        rw [Int.min_comm (fld fs 5) 59]
        apply sameOutcome_bind2 _ _ _ (newDT_twin env hy p.1 fs hg _ _ _ _ _ _ _)
        intro a; exact sameOutcome_refl _
  refine ⟨fun o => ?_, fun hw => ?_⟩
  · rw [fromtimestampPy_tz]
    show SameOutcome _ ((fromTimestampC env true (.float x) (some o)).bind cb)
    rw [hc]
    have := core (some ⟨o, .custom 0⟩) cb
    revert this
    cases doubleToTimeval x with
    | error _ => intro h; exact h
    | ok p =>
      simp only [Except.bind]
      cases env.gm p.1 with
      | error _ => intro h; exact h
      | ok fs => simp only [Option.map_some]; intro h; exact h
  · rw [utcfromtimestampPy_eq]
    unfold utcfromtimestampC
    simp only [hw, bind, Except.bind]
    rw [hc]
    have := core none pure
    revert this
    have hb : ∀ q : Py DT, q.bind (pure : DT → Py DT) = q := by intro q; cases q <;> rfl
    simp only [hb]
    cases doubleToTimeval x with
    | error _ => intro h; exact h
    | ok p =>
      simp only [Except.bind]
      cases env.gm p.1 with
      | error _ => intro h; exact h
      | ok fs => simp only [Option.map_none]; intro h; exact h

/-- `fromtimestamp` of an object with both `__float__` and `__index__` agrees between the twins. -/
def FromtimestampObjTwins : Prop :=
  ∀ env cb tp fq flt idx tz,
    SameOutcome (fromtimestampPy env cb (.obj tp fq flt idx) tz) (fromtimestampC env cb (.obj tp fq flt idx) tz)

/-- An object whose `__float__` returns 1.25 and whose `__index__` returns 7: Python's
`math.modf` calls `__float__` (`PyFloat_AsDouble`, 00:00:01.25), C's `_PyTime_ObjectToTimeval`
checks `__index__` first (`PyIndex_Check`, pytime.c:458, 00:00:07). The same on 3.15.2 and main. -/
theorem fromtimestampObjTwins_refuted : ¬ FromtimestampObjTwins := by
  intro h
  have := h utcEnv pure "FI" "FI" (oD 0x3ff4000000000000) (some (.ok (.exact 7))) .none_
  revert this; decide +kernel

/-- The year in `fromtimestamp`'s and `utcfromtimestamp`'s out-of-range `ValueError` is the year
the C library returned. -/
def FromtimestampYearMessage : Prop :=
  ∀ (env : TsEnv) (n : Int), GmYearsC env → (∀ m l, env.warn m l = .ok ()) → -2 ^ 63 ≤ n → n < 2 ^ 63 →
    ∀ fs, env.gm n = .ok fs → ¬(1 ≤ fld fs 0 ∧ fld fs 0 ≤ 9999) →
    utcfromtimestampC env (.int n) = .error (.valueError s!"year must be in 1..9999, not {fld fs 0}")

/-- glibc's `gmtime` gives the year `2**31` (`tm_year = 2**31 - 1900`, an `int`) for
`67767976233532800`; C computes `tm.tm_year + 1900` in `int` (:5623), a signed overflow that the
3.15.2 build wraps to `-2147483648`, which the message reports. -/
theorem fromtimestampYearMessage_refuted : ¬ FromtimestampYearMessage := by
  intro h
  have hy : GmYearsC utcEnv := by
    intro n fs hg
    unfold utcEnv zoneEnv glibcGm at hg
    simp only at hg
    split at hg
    · rename_i hb; cases hg; exact hb
    · cases hg
  have := h utcEnv tsYear31 hy (fun _ _ => rfl) (by decide) (by decide) (civil tsYear31) (by decide +kernel)
    (by decide +kernel)
  revert this; decide +kernel


/-! ### Registry statements (the specs applied to the C models) -/

/-- `FromTimetUsSpec` of the C model `fromTimetUsC` (`datetime_from_timet_and_us`). -/
def FromTimetUsC : Prop := FromTimetUsSpec fromTimetUsC
theorem fromTimetUsC_proven : FromTimetUsC := fromTimetUsSpec_proven
/-- `FromTimestampSpec` of the C model `fromTimestampC` (`datetime_from_timestamp`). -/
def FromTimestampC : Prop := FromTimestampSpec fromTimestampC
theorem fromTimestampC_proven : FromTimestampC := fromTimestampSpec_proven
/-- `FromtimestampImplSpec` of the C model `fromtimestampC`. -/
def FromtimestampImplC : Prop := FromtimestampImplSpec fromtimestampC
theorem fromtimestampImplC_proven : FromtimestampImplC := fromtimestampImplSpec_proven
/-- `UtcfromtimestampImplSpec` of the C model `utcfromtimestampC`. -/
def UtcfromtimestampImplC : Prop := UtcfromtimestampImplSpec utcfromtimestampC
theorem utcfromtimestampImplC_proven : UtcfromtimestampImplC := utcfromtimestampImplSpec_proven

end PyLean.Datetime.T12
