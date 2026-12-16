import PyLean.Datetime.T12E
import PyLean.Datetime.T12AProps
import PyLean.Datetime.DtProps
import PyLean.Datetime.TdFloatProps

/-!
Whole-body statements for `datetime._fromtimestamp`, `fromtimestamp`, `utcfromtimestamp` and
`timestamp` (see `T12E`), the twin statements and the wrong functions named in the registry
notes. Witness zones are TZif files with one transition (`zoneEnv`), run on 3.15.2 the same way
(difftest/datetime_t12_diff.py `zone_path`).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64

/-- 2020-11-01 02:00 EDT -> 01:00 EST (a fold), as America/New_York. -/
def nyEnv : TsEnv := zoneEnv (-14400) (-18000) 1604210400
/-- 2020-03-08 02:00 EST -> 03:00 EDT (a gap). -/
def gapEnv : TsEnv := zoneEnv (-18000) (-14400) 1583650800
def utcEnv : TsEnv := zoneEnv 0 0 0

def fl (b : Nat) : TsArg := .float (F64.ofBits b)

/-- `1.0` and `86400.0`, the doubles of `t += 1`, `t -= 1` and `t - max_fold_seconds`. -/
def tsOne : F64 := F64.ofBits 0x3ff0000000000000

/-- A C library with a leap second at `78796800` (1972-07-01 00:00:00 UTC), as glibc reads a
TZif file with one leap record (offset 0): `gmtime` and `localtime` both give 23:59:60 there
and are one second behind after it. -/
def leapFn (n : Int) : Py (List Int) :=
  if n = 78796800 then .ok [1972, 6, 30, 23, 59, 60] else glibcGm (if n > 78796800 then n - 1 else n)
def leapEnvG : TsEnv := ⟨leapFn, leapFn, fun _ _ => .ok ()⟩
/-- Warnings turned into exceptions (`simplefilter("error")`). -/
def errWarnEnv : TsEnv := { utcEnv with warn := fun m _ => .error (.named "DeprecationWarning" m) }

/-- `_fromtimestamp` once `math.modf` has the double `x` (Py:1871-1907), written out:
`frac, w = modf(x)`; `us = round(frac * 1e6)` (half even; NaN `ValueError`); a carry of one
second either way (`w + 1.0`, `w - 1.0`); the fields of `gmtime`/`localtime(w)` (`time_t` of the
floor, `OverflowError` outside it); `datetime(y, m, d, hh, mm, min(ss, 59), us, tz)`. With a
`tz`, its `fromutc` of that; UTC without one, that; local time without one: the fold probe at
`w - 86400.0` and, when the difference minus a day is negative, at `w + that many seconds`, both
built unclamped, `fold=1` when the second equals the result. -/
def fromtsFloatSpec (env : TsEnv) (cb : DT → Py DT) (x : F64) (utc : Bool) (tz : Option Nat) : Py DT := do
  let (frac, w) := modfF x
  let us ← float_round_int (F64.mul frac f1e6)
  let (w, us) ←
    if us ≥ 1000000 then pure (F64.add w tsOne, us - 1000000)
    else if us < 0 then pure (F64.sub w tsOne, us + 1000000)
    else pure (w, us)
  let f ← (if utc then env.gm else env.lt) (← floatToTimeT w)
  let r ← newDT ⟨fld f 0, fld f 1, fld f 2, fld f 3, fld f 4, min (fld f 5) 59, us, 0,
    tz.map fun o => ⟨o, .custom 0⟩⟩
  match tz, utc with
  | some _, _ => cb r
  | none, true => pure r
  | none, false => do
    let p ← env.lt (← floatToTimeT (F64.sub w f86400))
    let probe1 ← newDT ⟨fld p 0, fld p 1, fld p 2, fld p 3, fld p 4, fld p 5, us, 0, none⟩
    let trans ← (← dtSubPy emptyEnv r probe1).subPy ⟨1, 0, 0⟩
    if trans.days < 0 then
      let p2 ← env.lt (← floatToTimeT (F64.add w (← PyLong_AsDouble (trans.toUs / 1000000))))
      let probe2 ← newDT ⟨fld p2 0, fld p2 1, fld p2 2, fld p2 3, fld p2 4, fld p2 5, us, 0, none⟩
      if probe2.base = r.base then return { r with fold := 1 }
    return r

def oD (b : Nat) : Option (Py (DunRes F64)) := some (.ok (.exact (F64.ofBits b)))

/-- The whole behaviour of `datetime._fromtimestamp(t, utc, tz)` (Py:1866-1907) for every C
library, `fromutc` callback, timestamp, flag and `tz`:
* `math.modf(t)` converts with `PyFloat_AsDouble`: an object with neither `__float__` nor
  `__index__` is `TypeError` (`tp_name` cut by `%.50s` to the whole characters whose UTF-8 fits
  in 50 bytes); `__float__` comes first: its exception passed on, an
  exact float used, a float subclass instance warned about (`DeprecationWarning` inside
  `_pydatetime`, which a filter may raise) and used, another type `TypeError`; else
  `__index__`: the same for ints, the int then converted as an int is; an int is converted to
  the nearest double (`OverflowError` past the double range);
* a float `x` is `fromtsFloatSpec` (the leap-second clamp `min(ss, 59)` on the result only,
  round half even with the carry, the converter, the unclamped fold probes, `tz.fromutc`);
* on 3.15.2 under a leap-second zone: `78796800` (23:59:60 in `localtime`) is 23:59:59 with
  `fold=1` in local time and 23:59:59 in UTC, and `78796801` is `ValueError` (the second probe,
  at the leap second, is not clamped);
* on 3.15.2 with `TZ=UTC`: `Decimal('1.5')` is 00:00:01.5, an object with `__index__` returning
  7 is 00:00:07, one with `__float__` returning 1.25 and `__index__` returning 7 is 00:00:01.25,
  `__float__` returning an int is `TypeError`, returning a float subclass instance is the
  `DeprecationWarning` (raised under an `"error"` filter);
* on 3.15.2: in a fold (America/New_York 2020-11-01) the second 01:30 has `fold=1`, the first
  `fold=0`; the fraction is rounded half-even to microseconds and carried (`-0.9999995` is
  23:59:59, `0.9999995` is 00:00:01, `1.5e-06` and `2.5e-06` are 2us, `-1.5e-06` is
  23:59:59.999998, `5e-07` is 0us); `2**63 - 1` (as a double, `2**63`) is the `OverflowError`
  of `time_t` and `-2**63` the C library's `OSError`.;
* on 3.15.2: a class named `'A'*60` gives `must be real number, not ` and `'A'*50`, one named
  `'é'*30` (60 bytes) gives `'é'*25`, and one named `'A'*49 + 'é' + 'B'` gives `'A'*49` (the
  `é` straddling byte 50 is dropped). -/
def FromtsSpec (f : TsEnv → (DT → Py DT) → TsArg → Bool → Option Nat → Py DT) : Prop :=
  (∀ env cb utc tz tp fq, f env cb (.obj tp fq none none) utc tz =
    .error (.typeError s!"must be real number, not {MathInt.tpNameCut 50 tp}")) ∧
  (∀ env cb utc tz tp fq idx e, f env cb (.obj tp fq (some (.error e)) idx) utc tz = .error e) ∧
  (∀ env cb utc tz tp fq idx v, f env cb (.obj tp fq (some (.ok (.exact v))) idx) utc tz = f env cb (.float v) utc tz) ∧
  (∀ env cb utc tz tp fq idx v ty, f env cb (.obj tp fq (some (.ok (.sub v ty))) idx) utc tz =
    (do env.warn (floatSubMsg fq ty) (-1); f env cb (.float v) utc tz)) ∧
  (∀ env cb utc tz tp fq idx ty, f env cb (.obj tp fq (some (.ok (.wrong ty))) idx) utc tz =
    .error (.typeError s!"{fq}.__float__() must return a float, not {ty}")) ∧
  (∀ env cb utc tz tp fq e, f env cb (.obj tp fq none (some (.error e))) utc tz = .error e) ∧
  (∀ env cb utc tz tp fq n, f env cb (.obj tp fq none (some (.ok (.exact n)))) utc tz = f env cb (.int n) utc tz) ∧
  (∀ env cb utc tz tp fq n ty, f env cb (.obj tp fq none (some (.ok (.sub n ty)))) utc tz =
    (do env.warn (indexSubMsg fq ty) (-1); f env cb (.int n) utc tz)) ∧
  (∀ env cb utc tz tp fq ty, f env cb (.obj tp fq none (some (.ok (.wrong ty)))) utc tz =
    .error (.typeError s!"{fq}.__index__() must return an int, not {ty}")) ∧
  (∀ env cb utc tz n, (F64.ofInt n).isInf = true →
    f env cb (.int n) utc tz = .error (.overflowError "int too large to convert to float")) ∧
  (∀ env cb utc tz n, (F64.ofInt n).isInf = false → f env cb (.int n) utc tz = f env cb (.float (F64.ofInt n)) utc tz) ∧
  (∀ env cb x utc tz, f env cb (.float x) utc tz = fromtsFloatSpec env cb x utc tz) ∧
  -- leap second (3.15.2)
  f leapEnvG pure (.int 78796800) false none = .ok ⟨1972, 6, 30, 23, 59, 59, 0, 1, none⟩ ∧
  f leapEnvG pure (.int 78796800) true none = .ok ⟨1972, 6, 30, 23, 59, 59, 0, 0, none⟩ ∧
  f leapEnvG pure (.int 78796801) false none = .error (.valueError "second must be in 0..59, not 60") ∧
  -- objects (3.15.2, TZ=UTC)
  f utcEnv pure (.obj "decimal.Decimal" "decimal.Decimal" (oD 0x3ff8000000000000) none) false none =
    .ok ⟨1970, 1, 1, 0, 0, 1, 500000, 0, none⟩ ∧
  f utcEnv pure (.obj "I" "I" none (some (.ok (.exact 7)))) false none = .ok ⟨1970, 1, 1, 0, 0, 7, 0, 0, none⟩ ∧
  f utcEnv pure (.obj "FI" "FI" (oD 0x3ff4000000000000) (some (.ok (.exact 7)))) false none =
    .ok ⟨1970, 1, 1, 0, 0, 1, 250000, 0, none⟩ ∧
  f utcEnv pure (.obj "FB" "FB" (some (.ok (.wrong "int"))) none) false none =
    .error (.typeError "FB.__float__() must return a float, not int") ∧
  f errWarnEnv pure (.obj "FSub" "FSub" (some (.ok (.sub (F64.ofBits 0x4004000000000000) "FS"))) none) false none =
    .error (.named "DeprecationWarning" "FSub.__float__() must return a float, not FS.  The ability to return an instance of a strict subclass of float is deprecated, and may be removed in a future version of Python.") ∧
  -- folds and rounding (3.15.2)
  f nyEnv pure (.int 1604212200) false none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ ∧
  f nyEnv pure (.int 1604208600) false none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0xbfeffffef39085f5) true none = .ok ⟨1969, 12, 31, 23, 59, 59, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0x3feffffef39085f5) true none = .ok ⟨1970, 1, 1, 0, 0, 1, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0x3eb92a737110e454) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv pure (fl 0x3ec4f8b588e368f1) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv pure (fl 0xbeb92a737110e454) true none = .ok ⟨1969, 12, 31, 23, 59, 59, 999998, 0, none⟩ ∧
  f utcEnv pure (fl 0x3ea0c6f7a0b5ed8d) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 0, 0, none⟩ ∧
  f utcEnv pure (.int (2 ^ 63 - 1)) false none = .error timeTOverflow ∧
  f utcEnv pure (.int (-2 ^ 63)) false none =
    .error (.named "OSError" "[Errno 75] Value too large for defined data type") ∧
  -- `%.50s` of `tp_name` (3.15.2, C and Python alike): 50 bytes, a character cut at byte 50 dropped
  f utcEnv pure (.other "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA") false none =
    .error (.typeError "must be real number, not AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA") ∧
  f utcEnv pure (.other "éééééééééééééééééééééééééééééé") true none =
    .error (.typeError "must be real number, not ééééééééééééééééééééééééé") ∧
  f utcEnv pure (.other "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAéB") false none =
    .error (.typeError "must be real number, not AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA")

/-! ### Lemmas -/

theorem okb {α β : Type} (a : α) (g : α → Py β) : ((Except.ok a : Py α) >>= g) = g a := rfl
theorem asD_one : PyLong_AsDouble 1 = .ok tsOne := by decide +kernel
theorem asD_fold : PyLong_AsDouble maxFoldSeconds = .ok f86400 := by decide +kernel

theorem fromtsPy_float (env : TsEnv) (cb : DT → Py DT) (x : F64) (utc : Bool) (tz : Option Nat) :
    fromtsPy env cb (.float x) utc tz = fromtsFloatSpec env cb x utc tz := by
  cases tz <;> cases utc <;>
    simp only [fromtsPy, fromtsFloatSpec, tsToDouble, floatAsDouble, asD_one, asD_fold, convPy, mkFromFields,
      okb, bind_assoc, Option.isNone_none, Option.isNone_some, Option.isSome_some, Option.isSome_none,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ite_true, ite_false, Option.map_some, Option.map_none] <;> rfl

theorem fromtsWhole_proven : FromtsSpec fromtsPy := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun env cb utc tz tp fq idx v ty => ?_, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun env cb utc tz tp fq n ty => ?_, fun _ _ _ _ _ _ _ => rfl,
    fun env cb utc tz n h => ?_, fun env cb utc tz n h => ?_, fromtsPy_float, ?_⟩
  · simp only [fromtsPy, tsToDouble, floatAsDouble, bind, Except.bind]
    cases env.warn (floatSubMsg fq ty) (-1) <;> rfl
  · simp only [fromtsPy, tsToDouble, floatAsDouble, numberIndex, bind, Except.bind]
    cases env.warn (indexSubMsg fq ty) (-1) <;> rfl
  · simp [fromtsPy, tsToDouble, floatAsDouble, PyLong_AsDouble, h]; rfl
  · simp only [fromtsPy, tsToDouble, floatAsDouble, PyLong_AsDouble, h, Bool.false_eq_true, ite_false]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### `fromtimestamp` and `utcfromtimestamp` -/

/-- `datetime.fromtimestamp(t, tz)` (Py:1910-1917): a `tz` that is neither `None` nor a `tzinfo`
is `TypeError` (Python's message, `'int'`); `None` is `_fromtimestamp(t, False, None)` (local
time, fold probe); a `tzinfo` is `_fromtimestamp(t, True, tz)` (UTC, then `tz.fromutc`). With
`FromtsSpec` this is the whole behaviour. -/
def FromtimestampSpec (f : TsEnv → (DT → Py DT) → TsArg → TzArg → Py DT) : Prop :=
  (∀ env cb t ty, f env cb t (.other ty) =
    .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not '{ty}'")) ∧
  (∀ env cb t, f env cb t .none_ = fromtsPy env cb t false none) ∧
  (∀ env cb t o, f env cb t (.tz o) = fromtsPy env cb t true (some o))

theorem fromtimestampWhole_proven : FromtimestampSpec fromtimestampPy :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Wrong function: a `tz` reads local time. -/
def fromtimestampWrongLocal (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .tz o => fromtsPy env cb t false (some o)
  | a => fromtimestampPy env cb t a
/-- Wrong function: no `_check_tzinfo_arg` (another object is treated as `None`). -/
def fromtimestampWrongNoCheck (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .other _ => fromtimestampPy env cb t .none_
  | a => fromtimestampPy env cb t a
/-- Wrong function: C's message (`not type 'int'`). -/
def fromtimestampWrongMsg (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not type '{ty}'")
  | a => fromtimestampPy env cb t a

theorem fromtimestampWrongLocal_rejected : ¬ FromtimestampSpec fromtimestampWrongLocal := by
  intro h; have := h.2.2 nyEnv pure (.int 0) 7; revert this; decide +kernel
theorem fromtimestampWrongNoCheck_rejected : ¬ FromtimestampSpec fromtimestampWrongNoCheck := by
  intro h; have := h.1 utcEnv pure (.int 0) "int"; revert this; decide +kernel
theorem fromtimestampWrongMsg_rejected : ¬ FromtimestampSpec fromtimestampWrongMsg := by
  intro h; have := h.1 utcEnv pure (.int 0) "int"; revert this; decide

/-- `datetime.utcfromtimestamp(t)` (Py:1920-1929): first the `DeprecationWarning` with this
exact text, attributed to the caller (`stacklevel=2`), whose exception (a filter set to
`"error"`) ends the call; then `_fromtimestamp(t, True, None)` (UTC, no probe, naive). -/
def UtcfromtimestampSpec (f : TsEnv → (DT → Py DT) → TsArg → Py DT) : Prop :=
  ∀ env cb t, f env cb t = (do
    env.warn "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(t, datetime.UTC)." 0
    fromtsPy env cb t true none)

theorem utcfromtimestampWhole_proven : UtcfromtimestampSpec utcfromtimestampPy := fun _ _ _ => rfl

/-- Wrong function: `stacklevel=1` (the warning points into `_pydatetime`). -/
def utcWrongStack (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgPy (1 - 2); fromtsPy env cb t true none
/-- Wrong function: the warning after the conversion. -/
def utcWrongLate (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  let r ← fromtsPy env cb t true none; env.warn utcMsgPy 0; return r
/-- Wrong function: C's text. -/
def utcWrongText (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgC 0; fromtsPy env cb t true none

/-- Warnings as errors that show the frame. -/
def warnEnv : TsEnv := { utcEnv with warn := fun m k => .error (.named "W" s!"{k}{m}") }

theorem utcWrongStack_rejected : ¬ UtcfromtimestampSpec utcWrongStack := by
  intro h; have := h warnEnv pure (.int 0); revert this; decide +kernel
theorem utcWrongLate_rejected : ¬ UtcfromtimestampSpec utcWrongLate := by
  intro h; have := h warnEnv pure (.other "str"); revert this; decide +kernel
theorem utcWrongText_rejected : ¬ UtcfromtimestampSpec utcWrongText := by
  intro h; have := h warnEnv pure (.int 0); revert this; decide +kernel

/-! ### Wrong functions for `_fromtimestamp` -/

/-- The conversion of the old model: only an `int` or a `float`, any other object `TypeError`
(`math.modf` taking neither `__float__` nor `__index__`). -/
def tsToDoubleOld : TsArg → Py F64
  | .int n => PyLong_AsDouble n
  | .float x => .ok x
  | .obj tp _ _ _ => .error (.typeError s!"must be real number, not {tp}")

/-- `_fromtimestamp` with another rounding (`rnd`), with or without the carry, the fold probe
at `probe` seconds (Python: `-max_fold_seconds`), with or without the clamp of the result
(`clamp`) and of the probes (`clampProbe`), and another conversion (`old`). -/
def fromtsVar (rnd : F64 → Py Int) (carry : Bool) (probe : Int) (clamp clampProbe old : Bool)
    (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (utc : Bool) (tz : Option Nat) : Py DT := do
  let x ← if old then tsToDoubleOld t else tsToDouble env t
  let (frac, w) := modfF x
  let us ← rnd (F64.mul frac f1e6)
  let (w, us) ←
    if carry && us ≥ 1000000 then pure (F64.add w (← PyLong_AsDouble 1), us - 1000000)
    else if carry && us < 0 then pure (F64.sub w (← PyLong_AsDouble 1), us + 1000000)
    else pure (w, us)
  let f ← convPy env utc w
  let ss := if clamp then min (fld f 5) 59 else fld f 5
  let tzo : Option Tz := tz.map fun o => ⟨o, .custom 0⟩
  let result ← mkFromFields f ss us tzo
  if tz.isNone && !utc then
    let p ← convPy env utc (F64.add w (← PyLong_AsDouble probe))
    let probe1 ← mkFromFields p (if clampProbe then min (fld p 5) 59 else fld p 5) us tzo
    let trans ← (← dtSubPy emptyEnv result probe1).subPy ⟨1, 0, 0⟩
    if trans.days < 0 then
      let p2 ← convPy env utc (F64.add w (← PyLong_AsDouble (trans.toUs / 1000000)))
      let probe2 ← mkFromFields p2 (if clampProbe then min (fld p2 5) 59 else fld p2 5) us tzo
      if probe2.base = result.base then return { result with fold := 1 }
    return result
  else if tz.isSome then fromutc result
  else return result

/-- Wrong function: `int()` instead of `round()`. -/
def fromtsWrongTrunc := fromtsVar PyLong_FromDouble true (-86400) true false false
/-- Wrong function: no carry of a negative microsecond count. -/
def fromtsWrongNoCarry := fromtsVar float_round_int false (-86400) true false false
/-- Wrong function: the probe 24 hours ahead. -/
def fromtsWrongAhead := fromtsVar float_round_int true 86400 true false false
/-- Wrong function: no leap-second clamp (`ss = min(ss, 59)` left out, Py:1882). -/
def fromtsWrongNoClamp := fromtsVar float_round_int true (-86400) false false false
/-- Wrong function: the probes clamped too. -/
def fromtsWrongClampProbe := fromtsVar float_round_int true (-86400) true true false
/-- Wrong function: the previous model, `TypeError` for `Decimal`, `Fraction` and every object
other than an `int` or a `float`. -/
def fromtsWrongOld := fromtsVar float_round_int true (-86400) true false true

theorem fromtsWrongTrunc_rejected : ¬ FromtsSpec fromtsWrongTrunc := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongNoCarry_rejected : ¬ FromtsSpec fromtsWrongNoCarry := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongAhead_rejected : ¬ FromtsSpec fromtsWrongAhead := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongNoClamp_rejected : ¬ FromtsSpec fromtsWrongNoClamp := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongClampProbe_rejected : ¬ FromtsSpec fromtsWrongClampProbe := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongOld_rejected : ¬ FromtsSpec fromtsWrongOld := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

/-- Wrong function: the uncut type name in the `PyFloat_AsDouble` `TypeError` (`%s` for
`%.50s`), the previous model. -/
def fromtsWrongFullName (env : TsEnv) (cb : DT → Py DT) : TsArg → Bool → Option Nat → Py DT
  | .obj tp _ none none, _, _ => .error (.typeError s!"must be real number, not {tp}")
  | t, utc, tz => fromtsPy env cb t utc tz
/-- Wrong function: the type name cut to 50 characters rather than 50 bytes. -/
def fromtsWrongChars (env : TsEnv) (cb : DT → Py DT) : TsArg → Bool → Option Nat → Py DT
  | .obj tp _ none none, _, _ => .error (.typeError s!"must be real number, not {String.ofList (tp.toList.take 50)}")
  | t, utc, tz => fromtsPy env cb t utc tz

theorem fromtsWrongFullName_rejected : ¬ FromtsSpec fromtsWrongFullName := by
  intro h; have := h.1 utcEnv pure false none "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"; revert this; decide +kernel
theorem fromtsWrongChars_rejected : ¬ FromtsSpec fromtsWrongChars := by
  intro h; have := h.1 utcEnv pure true none "éééééééééééééééééééééééééééééé" "éééééééééééééééééééééééééééééé"; revert this; decide +kernel

/-! ### `timestamp()` -/

/-- The whole behaviour of `datetime.timestamp()` (Py:2064-2070) for every C library and tzinfo:
* naive: `_mktime()`'s exception, or its int `s` (below `2**53`) plus `microsecond / 1e6`, both
  as doubles (`float(s) + us / 1e6`);
* aware: `self - _EPOCH`'s exception (`TypeError` for a `None` offset, the offset checks), or
  the exact value of that `timedelta` in seconds correctly rounded (`TotalSecondsSpec`);
* on 3.15.2: in the America/New_York fold 01:30 is `1604208600.0` (`fold=0`) and
  `1604212200.0` (`fold=1`); in the gap 02:30 is `1583652600.0` (`fold=0`) and `1583649000.0`
  (`fold=1`); naive 1970-01-01 00:00:00.5 under UTC is `0.5`; 2020-01-01 at UTC+1 is
  `1577833200.0`. -/
def TimestampSpec (f : TzEnv → TsEnv → DT → Py F64) : Prop :=
  (∀ tzenv env self e, self.tz = none → dtMktimePy (lt6 env) self = .error e → f tzenv env self = .error e) ∧
  (∀ tzenv env self s, self.tz = none → dtMktimePy (lt6 env) self = .ok s → s.natAbs < 2 ^ 53 →
    0 ≤ self.us → self.us < 1000000 →
    f tzenv env self = .ok (F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6))) ∧
  (∀ tzenv env self z e, self.tz = some z → dtSubPy tzenv self epochDT = .error e → f tzenv env self = .error e) ∧
  (∀ tzenv env self z d, self.tz = some z → dtSubPy tzenv self epochDT = .ok d → d.Valid →
    f tzenv env self = .ok (F64.ofRat ((d.toUs : Rat) / 1000000))) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1604208600) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1604212200) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1583652600) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1583649000) ∧
  f emptyEnv utcEnv ⟨1970, 1, 1, 0, 0, 0, 500000, 0, none⟩ = .ok (F64.ofBits 0x3fe0000000000000) ∧
  f emptyEnv utcEnv ⟨2020, 1, 1, 0, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩ = .ok (F64.ofInt 1577833200)

theorem timestampWhole_proven : TimestampSpec timestampPy := by
  refine ⟨fun tzenv env self e hz h => ?_, fun tzenv env self s hz h hs h0 h1 => ?_,
    fun tzenv env self z e hz h => ?_, fun tzenv env self z d hz h hv => ?_, ?_⟩
  · simp only [timestampPy, hz, h]; rfl
  · have a1 := tdToFloat_small hs
    have a2 := tdToFloat_small (m := self.us) (by omega)
    unfold tdToFloat at a1 a2
    simp only [timestampPy, hz, h, a1, a2, bind, Except.bind, pure, Except.pure]
  · simp only [timestampPy, hz, h]; rfl
  · simp only [timestampPy, hz, h, bind, Except.bind]
    exact totalSecondsWhole_proven.1 d hv
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Wrong function: microseconds dropped. -/
def timestampWrongNoUs (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with us := 0 }
/-- Wrong function: `fold` ignored. -/
def timestampWrongNoFold (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with fold := 0 }
/-- Wrong function: an aware datetime read as local time. -/
def timestampWrongNaive (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with tz := none }

theorem timestampWrongNoUs_rejected : ¬ TimestampSpec timestampWrongNoUs := by
  intro h; have := h.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampWrongNoFold_rejected : ¬ TimestampSpec timestampWrongNoFold := by
  intro h; have := h.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampWrongNaive_rejected : ¬ TimestampSpec timestampWrongNaive := by
  intro h; have := h.2.2.2.2.2.2.2.2.2; revert this; decide +kernel

/-! ### Twins -/

/-- `fromtimestamp` agrees between the twins (value, or exception class) for every C library,
callback, timestamp and `tz`. -/
def FromtimestampTwins : Prop :=
  ∀ env cb t tz, SameOutcome (fromtimestampPy env cb t tz) (fromtimestampC env cb t tz)

/-- `fromtimestamp(2**63 - 1)` with glibc: Python converts the int to the double `2**63`
(`math.modf`), outside `time_t` (`OverflowError`); C takes the int as a `time_t` and glibc's
`localtime` fails (`OSError`). The same on 3.15.2. -/
theorem fromtimestampTwins_refuted : ¬ FromtimestampTwins := by
  intro h
  have := h utcEnv pure (.int (2 ^ 63 - 1)) .none_
  have e1 : fromtimestampPy utcEnv pure (.int (2 ^ 63 - 1)) .none_ = .error timeTOverflow := by decide +kernel
  have e2 : fromtimestampC utcEnv pure (.int (2 ^ 63 - 1)) .none_ =
      .error (.named "OSError" "[Errno 75] Value too large for defined data type") := by decide +kernel
  rw [e1, e2] at this; revert this; decide

/-- A C library with a leap second at `78796800` (1972-07-01 00:00:00 UTC): `localtime` gives
23:59:60 there and is one second behind after it (a TZif file with one leap record). -/
def leapEnv : TsEnv :=
  ⟨glibcGm, fun n => if n = 78796800 then .ok [1972, 6, 30, 23, 59, 60] else
    glibcGm (if n > 78796800 then n - 1 else n), fun _ _ => .ok ()⟩

/-- The twins agree on every timestamp below `2**53` in magnitude, every C library. -/
def FromtimestampTwinsSmall : Prop :=
  ∀ env cb (n : Int) tz, n.natAbs < 2 ^ 53 →
    SameOutcome (fromtimestampPy env cb (.int n) tz) (fromtimestampC env cb (.int n) tz)

/-- One day after the leap second, local time: Python's fold probe builds
`datetime(1972, 6, 30, 23, 59, 60)` (`ValueError`, the probe is not clamped, Py:1897-1898); C's
`local()` passes second 60 to `utc_to_seconds`, which does not check it. -/
theorem fromtimestampTwinsSmall_refuted : ¬ FromtimestampTwinsSmall := by
  intro h
  have := h leapEnv pure (78796800 + 86400) .none_ (by decide)
  have e1 : fromtimestampPy leapEnv pure (.int (78796800 + 86400)) .none_ =
      .error (.valueError "second must be in 0..59, not 60") := by decide +kernel
  have e2 : fromtimestampC leapEnv pure (.int (78796800 + 86400)) .none_ =
      .ok ⟨1972, 7, 1, 23, 59, 59, 0, 0, none⟩ := by decide +kernel
  rw [e1, e2] at this; exact this

/-- `utcfromtimestamp`'s warning is the same in both twins: the same text at the same frame. -/
def UtcWarningTwins : Prop := utcMsgPy = utcMsgC ∧ (2 - 2 : Int) = 1 - 1

/-- The texts differ in the suggested call: `fromtimestamp(t, datetime.UTC)` in Python,
`fromtimestamp(timestamp, datetime.UTC)` in C (both at the caller's frame). -/
theorem utcWarningTwins_refuted : ¬ UtcWarningTwins := by
  intro h
  have hne : utcMsgPy ≠ utcMsgC := by
    intro e; have := congrArg String.length e; revert this; unfold utcMsgPy utcMsgC; decide +kernel
  exact hne h.1

/-- `timestamp()` of an aware datetime agrees between the twins for every valid datetime and
every valid tzinfo environment. -/
def TimestampAwareTwins : Prop :=
  ∀ tzenv env (self : DT) z, tzenv.Valid → self.Valid → self.tz = some z →
    SameOutcome (timestampPy tzenv env self) (timestampC tzenv env self)

theorem epochDT_valid : epochDT.Valid := by
  simp only [epochDT, DT.Valid, OptTzOk, Tz.Ok, tzUTC]; decide

theorem timestampAwareTwins_proven : TimestampAwareTwins := by
  intro tzenv env self z hv hs hz
  have T := datetimeSubTwins_proven tzenv self epochDT hv hs epochDT_valid
  simp only [timestampPy, timestampC, hz]
  cases hp : dtSubPy tzenv self epochDT <;> cases hc : dtSubC tzenv self epochDT <;>
    rw [hp, hc] at T <;> simp only [SameOutcome] at T
  · exact T
  · rename_i d1 d2
    subst T
    simp only [bind, Except.bind]
    rw [← totalSecondsTwins_proven]
    cases totalSecondsC d1 <;> rfl

/-- `timestamp()` of a naive datetime agrees between the twins whenever `_mktime()` and
`local_to_seconds` agree (`MktimeLocalTwins`; a leap-second zone is the refuted
`MktimeLocalTwinsAll`) on a value below `2**53`. -/
def TimestampNaiveTwins : Prop :=
  ∀ tzenv env (self : DT) s, self.tz = none → 0 ≤ self.us → self.us < 1000000 →
    dtMktimePy (lt6 env) self = .ok s → dtLocalToSecondsC (lt6 env) self = .ok s → s.natAbs < 2 ^ 53 →
    timestampPy tzenv env self = timestampC tzenv env self

theorem timestampNaiveTwins_proven : TimestampNaiveTwins := by
  intro tzenv env self s hz h0 h1 hp hc hs
  rw [timestampWhole_proven.2.1 tzenv env self s hz hp hs h0 h1]
  simp only [timestampC, hz, hc, bind, Except.bind, pure, Except.pure]

end PyLean.Datetime.T12
