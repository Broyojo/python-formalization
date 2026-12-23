import PyLean.Datetime.T12A
import PyLean.Datetime.TdFloat
import PyLean.Datetime.TimeProps
import PyLean.MathInt.FltBase

/-!
`datetime._fromtimestamp`, `datetime.fromtimestamp`, `datetime.utcfromtimestamp`
(Lib/_pydatetime.py:1866-1907, :1910-1917, :1920-1929) and `datetime.timestamp` (:2064-2070),
with their C twins
`datetime_from_timestamp`, `datetime_from_timet_and_us`, `local`, `utc_to_seconds`
(Modules/_datetimemodule.c:5571-5683), `datetime_datetime_fromtimestamp_impl` (:5783-5803),
`datetime_datetime_utcfromtimestamp_impl` (:5831-5844), `datetime_timestamp` (:7083-7118) and
`_PyTime_ObjectToTimeval` (Python/pytime.c:369-480, :530-534), CPython 3.15.2.

The C library is an environment: `gm` and `lt` are `gmtime`/`localtime` of a `time_t`, giving
the nine `struct_time` fields or failing (`OSError`); the warnings machinery is `warn` (a filter
may turn the warning into an exception). The timestamp is an exact `int` (or `bool`), a `float`
(or a `float` subclass instance: `PyFloat_Check` reads its value), or any other object, given by
its type names and the outcomes of its `__float__` and `__index__` (absent, raising, or
returning an exact `float`/`int`, a strict subclass instance, or another type), as
`PyFloat_AsDouble` (Objects/floatobject.c:247-303) and `_PyNumber_Index`
(Objects/abstract.c:1410-1449) dispatch on them. Scope limits: Linux (the Windows-only early
return at Py:1894-1895 is not taken); `cls` is `datetime` itself; a `tzinfo` argument is a
`tzinfo` subclass instance whose `fromutc` is the callback `fromutc`; an object's `__float__`
and `__index__` each give the same outcome whenever called (each is called at most once per
conversion).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64

/-- The C library and the warnings machinery. -/
structure TsEnv where
  /-- `gmtime(t)`: the nine `struct_time` fields, or `OSError`. -/
  gm : Int → Py (List Int)
  /-- `localtime(t)`, the same. -/
  lt : Int → Py (List Int)
  /-- `warnings.warn(msg, DeprecationWarning)` attributed to the frame `k` levels above the
  caller of the `datetime` method (`0`: the caller; `-1`: inside `_pydatetime` itself). -/
  warn : String → Int → Py Unit

/-- What a `__float__` or `__index__` call returns: an exact `float`/`int`, an instance of a
strict subclass (its value and its type's fully qualified name), or an object of another type
(that name). -/
inductive DunRes (α : Type) where
  | exact (v : α)
  | sub (v : α) (ty : String)
  | wrong (ty : String)

/-- A timestamp argument. `obj tp fq flt idx`: an object whose type has `tp_name` `tp` and
fully qualified name `fq` (`%T`; the two agree for a class defined at the top level of
`__main__` and for builtins), whose `__float__` (`nb_float`) gives `flt` and whose `__index__`
(`nb_index`) gives `idx`, when the type defines them. -/
inductive TsArg where
  | int (n : Int)
  | float (x : F64)
  | obj (tp fq : String) (flt : Option (Py (DunRes F64))) (idx : Option (Py (DunRes Int)))

/-- An object of a type with neither `__float__` nor `__index__` (`str`, `None`, `complex`). -/
def TsArg.other (ty : String) : TsArg := .obj ty ty none none

/-- The `tz` argument of `fromtimestamp`: `None`, a `tzinfo` subclass instance (its id), or an
object of another type. -/
inductive TzArg where
  | none_
  | tz (oid : Nat)
  | other (ty : String)
  deriving DecidableEq

def maxFoldSeconds : Int := 24 * 3600

def floatSubMsg (fq ty : String) : String :=
  s!"{fq}.__float__() must return a float, not {ty}.  The ability to return an instance of a strict subclass of float is deprecated, and may be removed in a future version of Python."

def indexSubMsg (fq ty : String) : String :=
  s!"{fq}.__index__() must return an int, not {ty}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python."

/-- `_PyNumber_Index(obj)` for an object whose type defines `__index__` (Objects/abstract.c:
1426-1448): the call's exception passed on; an exact `int` taken; another type `TypeError`; a
strict `int` subclass `DeprecationWarning` (`PyErr_WarnFormat(..., 1, ...)`, attributed to the
Python frame `lvl`; its exception, from a filter, ends the call), then its value. -/
def numberIndex (env : TsEnv) (lvl : Int) (fq : String) (r : Py (DunRes Int)) : Py Int := do
  match ← r with
  | .exact n => pure n
  | .wrong ty => throw (.typeError s!"{fq}.__index__() must return an int, not {ty}")
  | .sub n ty => do env.warn (indexSubMsg fq ty) lvl; pure n

/-- `PyFloat_AsDouble(obj)`, Objects/floatobject.c:247-303, as `math.modf`'s argument clinic
(Modules/clinic/mathmodule.c.h:294-303) and `pytime_object_to_denominator` (pytime.c:467)
call it: a `float` (or subclass) gives its value (:258-260); an exact `int` goes through
`int.__float__` (`PyLong_AsDouble`, `OverflowError` past the double range); another object
through its `__float__` (:278-298: its exception passed on, an exact `float` taken, a strict
subclass warned about at the Python frame `lvl` then taken, another type `TypeError`), else
its `__index__` (:264-271, then `PyLong_AsDouble`), else `TypeError` naming `tp_name` with
`%.50s` (:273-274): `MathInt.tpNameCut 50`, the longest prefix of whole characters whose UTF-8
fits in 50 bytes (`unicode_fromformat_write_utf8`, Objects/unicodeobject.c:2623-2661, drops an
incomplete sequence at the cut). -/
def floatAsDouble (env : TsEnv) (lvl : Int) : TsArg → Py F64
  | .int n => PyLong_AsDouble n
  | .float x => .ok x
  | .obj _ fq (some r) _ => do
    match ← r with
    | .exact v => pure v
    | .wrong ty => throw (.typeError s!"{fq}.__float__() must return a float, not {ty}")
    | .sub v ty => do env.warn (floatSubMsg fq ty) lvl; pure v
  | .obj _ fq none (some r) => do PyLong_AsDouble (← numberIndex env lvl fq r)
  | .obj tp _ none none => .error (.typeError s!"must be real number, not {MathInt.tpNameCut 50 tp}")

/-- `math.modf(t)`'s conversion in `_fromtimestamp` (Py:1871): `PyFloat_AsDouble`, whose
warnings (C code called from `_fromtimestamp`'s frame) are attributed inside `_pydatetime`
(`-1`). -/
def tsToDouble (env : TsEnv) : TsArg → Py F64 := floatAsDouble env (-1)

/-- `time.gmtime(t)`/`time.localtime(t)` on a float `t` (Modules/timemodule.c,
`_PyTime_ObjectToTime_t(t, ROUND_FLOOR)`, pytime.c:484-520): NaN is `ValueError`, the floor
must fit `time_t` (`OverflowError`), then the C library. -/
def floatToTimeT (x : F64) : Py Int :=
  if x.isNaN then .error (.valueError "Invalid value NaN (not a number)")
  else
    let d := F64.floor x
    if F64.le (F64.ofInt (-2 ^ 63)) d && F64.lt d (F64.ofInt (2 ^ 63)) then .ok d.truncInt
    else .error timeTOverflow

def fld (l : List Int) (i : Nat) : Int := l.getD i 0

/-- `converter(t)[:6]` for a float `t`. -/
def convPy (env : TsEnv) (utc : Bool) (t : F64) : Py (List Int) := do
  let n ← floatToTimeT t
  if utc then env.gm n else env.lt n

/-- `cls(y, m, d, hh, mm, ss, us, tz)` from fields. -/
def mkFromFields (l : List Int) (ss us : Int) (tz : Option Tz) : Py DT :=
  newDT ⟨fld l 0, fld l 1, fld l 2, fld l 3, fld l 4, ss, us, 0, tz⟩

/-- `datetime._fromtimestamp(t, utc, tz)`, Py:1866-1907. `tz` is `None` or the id of a
`tzinfo` instance whose `fromutc` is `fromutc`. -/
def fromtsPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (utc : Bool) (tz : Option Nat) : Py DT := do
  -- :1871, `math.modf(t)`
  let x ← tsToDouble env t
  let (frac, w) := modfF x
  -- :1872
  let us ← float_round_int (F64.mul frac f1e6)
  -- :1873-1878; `t += 1` is `float + int`
  let (w, us) ←
    if us ≥ 1000000 then pure (F64.add w (← PyLong_AsDouble 1), us - 1000000)
    else if us < 0 then pure (F64.sub w (← PyLong_AsDouble 1), us + 1000000)
    else pure (w, us)
  -- :1880-1883 (`converter(t)`, `ss = min(ss, 59)`, `cls(...)`)
  let f ← convPy env utc w
  let ss := min (fld f 5) 59
  let tzo : Option Tz := tz.map fun o => ⟨o, .custom 0⟩
  let result ← mkFromFields f ss us tzo
  if tz.isNone && !utc then
    -- :1888; :1894-1895 (Windows only) not taken
    -- :1897-1899: the probe is not clamped
    let p ← convPy env utc (F64.sub w (← PyLong_AsDouble maxFoldSeconds))
    let probe1 ← mkFromFields p (fld p 5) us tzo
    let trans ← (← dtSubPy emptyEnv result probe1).subPy ⟨1, 0, 0⟩
    -- :1900-1904; `trans // timedelta(0, 1)` floors the microseconds
    if trans.days < 0 then
      let p2 ← convPy env utc (F64.add w (← PyLong_AsDouble (trans.toUs / 1000000)))
      let probe2 ← mkFromFields p2 (fld p2 5) us tzo
      if probe2.base = result.base then return { result with fold := 1 }
    return result
  else if tz.isSome then
    -- :1905-1906
    fromutc result
  else
    return result

/-- `datetime.fromtimestamp(timestamp, tz)`, Py:1910-1917: `_check_tzinfo_arg(tz)`
(:1915, Py:608-613) then `cls._fromtimestamp(timestamp, tz is not None, tz)` (:1917). -/
def fromtimestampPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not '{ty}'")
  | .none_ => fromtsPy env fromutc t false none
  | .tz o => fromtsPy env fromutc t true (some o)

def utcMsgPy : String :=
  "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(t, datetime.UTC)."

def utcMsgC : String :=
  "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(timestamp, datetime.UTC)."

/-- `datetime.utcfromtimestamp(t)`, Py:1920-1929: `warnings.warn(..., stacklevel=2)` from
`utcfromtimestamp`'s own frame, i.e. at its caller (`0`) (:1923-1928), then
`cls._fromtimestamp(t, True, None)` (:1929). -/
def utcfromtimestampPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgPy (2 - 2)
  fromtsPy env fromutc t true none

/-! ### C -/

/-- `pytime_round_half_even`, pytime.c:369-377 (`round`, then the halfway case to even). -/
def pytimeRoundHalfEven (x : F64) : F64 :=
  let rounded := F64.roundAway x
  if F64.eq (F64.sub x rounded).abs dHalf then F64.mul Binary64.d2 (F64.roundAway (F64.div x Binary64.d2)) else rounded

/-- `pytime_double_to_denominator(d, ..., 10**6, ROUND_HALF_EVEN)`, pytime.c:405-450, after the
NaN check of :472-476: `modf`, the fraction times `1e6` rounded half-even as a double, carried
into the integral part, which must fit `time_t`. -/
def doubleToTimeval (d : F64) : Py (Int × Int) :=
  if d.isNaN then .error (.valueError "Invalid value NaN (not a number)")
  else
    let (fp, ip) := modfF d
    let fp := pytimeRoundHalfEven (F64.mul fp f1e6)
    let (fp, ip) :=
      if F64.ge fp f1e6 then (F64.sub fp f1e6, F64.add ip (F64.ofInt 1))
      else if F64.lt fp (F64.zero false) then (F64.add fp f1e6, F64.sub ip (F64.ofInt 1))
      else (fp, ip)
    if F64.le (F64.ofInt (-2 ^ 63)) ip && F64.lt ip (F64.ofInt (2 ^ 63)) then .ok (ip.truncInt, fp.truncInt)
    else .error timeTOverflow

/-- `_PyTime_ObjectToTimeval(obj, &sec, &us, _PyTime_ROUND_HALF_EVEN)`, pytime.c:530-534 and
`pytime_object_to_denominator`, :453-480: an object with `__index__` (`PyIndex_Check`, :458:
an int, or an object whose type defines it, checked before `__float__`) through
`_PyLong_AsTime_t` (:205-221: `PyLong_AsLongLong`, i.e. `_PyNumber_Index`, then
`OverflowError` outside `time_t`, and an `OverflowError` the `__index__` call raised itself
replaced by that one: `PyErr_ExceptionMatches(PyExc_OverflowError)` at pytime.c:215; a user subclass of
`OverflowError` is out of scope, `PyExc.named` exceptions being taken as unrelated classes),
microseconds 0; otherwise `PyFloat_AsDouble` (:467, its
warnings attributed to the calling Python frame, `0`), then `doubleToTimeval`. -/
def objToTimeval (env : TsEnv) : TsArg → Py (Int × Int)
  | .int n => if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then .ok (n, 0) else .error timeTOverflow
  | .obj _ fq _ (some r) =>
    -- pytime.c:214-219: an `OverflowError` out of `PyLong_AsLongLong`, the one `__index__` itself
    -- raised included, becomes `pytime_time_t_overflow()` (:99-103)
    match numberIndex env 0 fq r with
    | .error (.overflowError _) => .error timeTOverflow
    | .error e => .error e
    | .ok n => if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then .ok (n, 0) else .error timeTOverflow
  | t => do doubleToTimeval (← floatAsDouble env 0 t)

/-- An `int` expression of C evaluated in two's complement: `tm.tm_year + 1900` is computed in
`int`, and for a `tm_year` above `INT_MAX - 1900` (which glibc's `gmtime`/`localtime` return for
years 2**31 .. 2**31 + 1899) the sum overflows. ISO C leaves that undefined; the 3.15.2 build
wraps (`utcfromtimestamp(67767976233532800)`, the year 2**31, reports the year `-2147483648`). -/
def cIntWrap (x : Int) : Int :=
  let r := x % 2 ^ 32
  if r ≥ 2 ^ 31 then r - 2 ^ 32 else r

/-- `local(u)` over the nine-field `localtime`, :5588-5607: `u -= epoch` (:5592), the `time_t`
check (:5593-5598; it cannot fail with a 64-bit `time_t`, and the model's unbounded `u - epoch`
stands for a `long long` subtraction that can only overflow when `localtime` already accepted a
`time_t` within a day of `-2**63`), `_PyTime_localtime` (:5599-5600), then `utc_to_seconds` of
the unclamped fields (:5601-5606, `tm_year + 1900` in `int`). -/
def localC9 (env : TsEnv) (u : Int) : Py Int := do
  let t := u - epochC
  if ¬ fitsTimeT t then throw (.overflowError "timestamp out of range for platform time_t")
  let f ← env.lt t
  utcToSecondsC (cIntWrap (fld f 0)) (fld f 1) (fld f 2) (fld f 3) (fld f 4) (fld f 5)

/-- `datetime_from_timet_and_us(cls, f, timet, us, tzinfo)`, :5614-5661, for `cls` the
`datetime` class: `f(timet, &tm)` (:5620-5621; `utc` selects `_PyTime_gmtime`, else
`_PyTime_localtime`); the fields, `year = tm.tm_year + 1900` in `int` (:5623) and
`second = Py_MIN(59, tm.tm_sec)` (:5634); the fold probe only for `tzinfo == Py_None` with
`localtime` (:5637): `utc_to_seconds` of the result (:5640-5644), `local(epoch + timet -
max_fold_seconds)` (:5647-5649), `transition` (:5650) and, when negative, `local(epoch + timet +
transition)` equal to the result giving `fold = 1` (:5651-5657); then
`new_datetime_subclass_fold_ex(...)` (:5659-5660). -/
def fromTimetUsC (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  let year := cIntWrap (fld f 0)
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

/-- `datetime_from_timestamp(cls, f, timestamp, tzinfo)`, :5671-5682:
`_PyTime_ObjectToTimeval(timestamp, &timet, &us, _PyTime_ROUND_HALF_EVEN)` (:5677-5679), then
`datetime_from_timet_and_us(cls, f, timet, (int)us, tzinfo)` (:5681; `us` is in `[0, 10**6)`). -/
def fromTimestampC (env : TsEnv) (utc : Bool) (t : TsArg) (tz : Option Nat) : Py DT := do
  let (timet, us) ← objToTimeval env t
  fromTimetUsC env utc timet us tz

/-- `datetime_datetime_fromtimestamp_impl(type, timestamp, tzinfo)`, :5783-5803:
`check_tzinfo_subclass(tzinfo)` (:5788-5789, :1489-1498, before the timestamp is read);
`datetime_from_timestamp` with `_PyTime_localtime` for `None` and `_PyTime_gmtime` otherwise
(:5791-5795); with a `tzinfo`, `tzinfo.fromutc(self)` (:5796-5801), whose exception or result is
the result. -/
def fromtimestampC (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not type '{ty}'")
  | .none_ => fromTimestampC env false t none
  | .tz o => do fromutc (← fromTimestampC env true t (some o))

/-- `datetime_datetime_utcfromtimestamp_impl`, :5831-5844: `PyErr_WarnEx(PyExc_DeprecationWarning,
..., 1)` (:5835-5841) from C, i.e. at the calling Python frame (`0`), whose exception (a filter)
ends the call; then `datetime_from_timestamp(type, _PyTime_gmtime, timestamp, Py_None)` (:5843). -/
def utcfromtimestampC (env : TsEnv) (t : TsArg) : Py DT := do
  env.warn utcMsgC (1 - 1)
  fromTimestampC env true t none

/-! ### `timestamp()` -/

/-- The first six `localtime` fields, as `_mktime`'s `local()` reads them. -/
def lt6 (env : TsEnv) (u : Int) : Py LocalTm := do
  let f ← env.lt u
  return (fld f 0, fld f 1, fld f 2, fld f 3, fld f 4, fld f 5)

/-- `datetime.timestamp()`, Py:2064-2070: naive, `self._mktime() + self.microsecond / 1e6`
(`int / float` then `int + float`, both through `PyLong_AsDouble`); aware,
`(self - _EPOCH).total_seconds()`. -/
def timestampPy (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  match self.tz with
  | none => do
    let s ← dtMktimePy (lt6 env) self
    let q := F64.div (← PyLong_AsDouble self.us) f1e6
    return F64.add (← PyLong_AsDouble s) q
  | some _ => do
    let d ← dtSubPy tzenv self epochDT
    totalSecondsPy (TdProps.ofDelta d)

/-- The `SystemError` the call machinery raises when a C function returns `NULL` without
setting an exception (`_Py_CheckFunctionResult`, Objects/call.c). Its text depends on the call
site: `"<method 'timestamp' of 'datetime.datetime' objects> returned NULL without setting an
exception"` for a plain call on 3.15.2, `"error return without exception set"` from a
specialized one; hence `~`. -/
def nullNoExcTs : PyExc :=
  .named "SystemError" "~<method 'timestamp' of 'datetime.datetime' objects> returned NULL without setting an exception"

/-- `datetime_timestamp`, :7083-7118: aware (:7088), `datetime_subtract(self, epoch)`
(:7096), its `NULL` (:7098-7099), `delta_total_seconds` (:7100); naive,
`local_to_seconds(...)` (:7104-7111; its `utc_to_seconds` cannot fail for a valid datetime),
then the unconditional sentinel test `if (seconds == -1) return NULL;` (:7112-7113): `-1` is
`local_to_seconds`' error return, with an exception set, but also a value it can compute
(`u1`, `u2` or the gap's min/max, :7060, :7071, :7073, :7076) under a local offset beyond 24
hours, in which case `NULL` goes back with no exception set (`SystemError`); else the C double
`seconds - EPOCH_SECONDS + us / 1e6` (:7114-7115: the `long long` difference converted, then one
double addition). -/
def timestampC (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  match self.tz with
  | some _ => do
    let d ← dtSubC tzenv self epochDT
    totalSecondsC d
  | none => do
    let t ← utcToSecondsC self.y self.m self.d self.h self.mi self.s
    let seconds ← localToSecondsC (localC (lt6 env)) t self.fold
    if seconds = -1 then throw nullNoExcTs
    return F64.add (F64.ofInt (seconds - epochC)) (F64.div (F64.ofInt self.us) f1e6)

/-! ### A C library for witnesses and the difftest -/

/-- `gmtime` of a `time_t` on the proleptic Gregorian calendar (days from civil, any year):
`[year, month, day, hour, minute, second]`. -/
def civil (n : Int) : List Int :=
  let days := n / 86400
  let secs := n % 86400
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  [y, m, d, secs / 3600, secs / 60 % 60, secs % 60]

/-- glibc's `gmtime`: `EOVERFLOW` (`OSError`) when `tm_year` does not fit an `int`. -/
def glibcGm (n : Int) : Py (List Int) :=
  let f := civil n
  let y := f.getD 0 0 - 1900
  if -2 ^ 31 ≤ y ∧ y < 2 ^ 31 then .ok f
  else .error (.named "OSError" "[Errno 75] Value too large for defined data type")

/-- The C library under a TZif zone with one transition at `t0` from offset `o1` to `o2`
(both standard time), warnings ignored. -/
def zoneEnv (o1 o2 t0 : Int) : TsEnv :=
  ⟨glibcGm, fun n => glibcGm (n + if n < t0 then o1 else o2), fun _ _ => .ok ()⟩

end PyLean.Datetime.T12
