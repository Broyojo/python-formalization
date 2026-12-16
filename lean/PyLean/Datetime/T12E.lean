import PyLean.Datetime.T12A
import PyLean.Datetime.TdFloat
import PyLean.Datetime.TimeProps

/-!
`datetime._fromtimestamp`, `datetime.fromtimestamp`, `datetime.utcfromtimestamp`
(Lib/_pydatetime.py:1866-1928) and `datetime.timestamp` (:2064-2070), with their C twins
`datetime_from_timestamp`, `datetime_from_timet_and_us`, `local`, `utc_to_seconds`
(Modules/_datetimemodule.c:5571-5683), `datetime_datetime_fromtimestamp_impl` (:5783-5800),
`datetime_datetime_utcfromtimestamp_impl` (:5831-5844), `datetime_timestamp` (:7083-7118) and
`_PyTime_ObjectToTimeval` (Python/pytime.c:369-479), CPython 3.15.2.

The C library is an environment: `gm` and `lt` are `gmtime`/`localtime` of a `time_t`, giving
the nine `struct_time` fields or failing (`OSError`); the warnings machinery is `warn` (a filter
may turn the warning into an exception). Scope limits: the timestamp is an exact `int`, an
exact `float` or an object of another type; Linux (the Windows-only early return at Py:1889-1890
is not taken); `cls` is `datetime` itself; a `tzinfo` argument is a `tzinfo` subclass instance
whose `fromutc` is the callback `fromutc`.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64

/-- A timestamp argument. -/
inductive TsArg where
  | int (n : Int)
  | float (x : F64)
  | other (ty : String)
  deriving DecidableEq

/-- The C library and the warnings machinery. -/
structure TsEnv where
  /-- `gmtime(t)`: the nine `struct_time` fields, or `OSError`. -/
  gm : Int → Py (List Int)
  /-- `localtime(t)`, the same. -/
  lt : Int → Py (List Int)
  /-- `warnings.warn(msg, DeprecationWarning)` attributed to the frame `k` levels above the
  caller of `utcfromtimestamp` (`0`: the caller; `-1`: inside `_pydatetime` itself). -/
  warn : String → Int → Py Unit

/-- The `tz` argument of `fromtimestamp`: `None`, a `tzinfo` subclass instance (its id), or an
object of another type. -/
inductive TzArg where
  | none_
  | tz (oid : Nat)
  | other (ty : String)
  deriving DecidableEq

def maxFoldSeconds : Int := 24 * 3600

/-- `PyFloat_AsDouble` of the timestamp, as `math.modf` (Modules/mathmodule.c) and
`pytime_object_to_denominator` (pytime.c:464-469) call it: an int is converted
(`OverflowError` past the double range), another type is `TypeError`. -/
def tsToDouble : TsArg → Py F64
  | .int n => PyLong_AsDouble n
  | .float x => .ok x
  | .other ty => .error (.typeError s!"~must be real number, not {ty}")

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

/-- `datetime._fromtimestamp(t, utc, tz)`, Py:1866-1906. `tz` is `None` or the id of a
`tzinfo` instance whose `fromutc` is `fromutc`. -/
def fromtsPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (utc : Bool) (tz : Option Nat) : Py DT := do
  -- :1871, `math.modf(t)`
  let x ← tsToDouble t
  let (frac, w) := modfF x
  -- :1872
  let us ← float_round_int (F64.mul frac f1e6)
  -- :1873-1878; `t += 1` is `float + int`
  let (w, us) ←
    if us ≥ 1000000 then pure (F64.add w (← PyLong_AsDouble 1), us - 1000000)
    else if us < 0 then pure (F64.sub w (← PyLong_AsDouble 1), us + 1000000)
    else pure (w, us)
  -- :1880-1883
  let f ← convPy env utc w
  let ss := min (fld f 5) 59
  let tzo : Option Tz := tz.map fun o => ⟨o, .custom 0⟩
  let result ← mkFromFields f ss us tzo
  if tz.isNone && !utc then
    -- :1888-1890 (Windows only) not taken
    -- :1892-1894: the probe is not clamped
    let p ← convPy env utc (F64.sub w (← PyLong_AsDouble maxFoldSeconds))
    let probe1 ← mkFromFields p (fld p 5) us tzo
    let trans ← (← dtSubPy emptyEnv result probe1).subPy ⟨1, 0, 0⟩
    -- :1895-1899; `trans // timedelta(0, 1)` floors the microseconds
    if trans.days < 0 then
      let p2 ← convPy env utc (F64.add w (← PyLong_AsDouble (trans.toUs / 1000000)))
      let probe2 ← mkFromFields p2 (fld p2 5) us tzo
      if probe2.base = result.base then return { result with fold := 1 }
    return result
  else if tz.isSome then
    -- :1900-1901
    fromutc result
  else
    return result

/-- `_check_tzinfo_arg(tz)` (Py:608-613) then `_fromtimestamp`, Py:1908-1916. -/
def fromtimestampPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not '{ty}'")
  | .none_ => fromtsPy env fromutc t false none
  | .tz o => fromtsPy env fromutc t true (some o)

def utcMsgPy : String :=
  "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(t, datetime.UTC)."

def utcMsgC : String :=
  "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(timestamp, datetime.UTC)."

/-- `datetime.utcfromtimestamp(t)`, Py:1918-1928: `warnings.warn(..., stacklevel=2)` from
`utcfromtimestamp`'s own frame, i.e. at its caller (`0`), then `_fromtimestamp(t, True, None)`. -/
def utcfromtimestampPy (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgPy (2 - 2)
  fromtsPy env fromutc t true none

/-! ### C -/

/-- `pytime_round_half_even`, pytime.c:369-377 (`round`, then the halfway case to even). -/
def pytimeRoundHalfEven (x : F64) : F64 :=
  let rounded := F64.roundAway x
  if F64.eq (F64.sub x rounded).abs dHalf then F64.mul Binary64.d2 (F64.roundAway (F64.div x Binary64.d2)) else rounded

/-- `_PyTime_ObjectToTimeval(obj, &sec, &us, _PyTime_ROUND_HALF_EVEN)`, pytime.c:453-479 and
`pytime_double_to_denominator`, :405-450: an int through `_PyLong_AsTime_t` (`OverflowError`
outside `time_t`), microseconds 0; a float: NaN `ValueError`, `modf`, the fraction times `1e6`
rounded half-even as a double, carried into the integral part, which must fit `time_t`. -/
def objToTimeval : TsArg → Py (Int × Int)
  | .int n => if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then .ok (n, 0) else .error timeTOverflow
  | .other ty => .error (.typeError s!"~must be real number, not {ty}")
  | .float d =>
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

/-- `local(u)` over the nine-field `localtime`, :5588-5607. -/
def localC9 (env : TsEnv) (u : Int) : Py Int := do
  let t := u - epochC
  if ¬ fitsTimeT t then throw (.overflowError "timestamp out of range for platform time_t")
  let f ← env.lt t
  utcToSecondsC (fld f 0) (fld f 1) (fld f 2) (fld f 3) (fld f 4) (fld f 5)

/-- `datetime_from_timet_and_us`, :5614-5662. -/
def fromTimetUsC (env : TsEnv) (utc : Bool) (timet us : Int) (tz : Option Nat) : Py DT := do
  let f ← if utc then env.gm timet else env.lt timet
  let second := min 59 (fld f 5)
  let fold ← if tz.isNone && !utc then do
      let rs ← utcToSecondsC (fld f 0) (fld f 1) (fld f 2) (fld f 3) (fld f 4) second
      let ps ← localC9 env (epochC + timet - maxFoldSeconds)
      let tr := rs - ps - maxFoldSeconds
      if tr < 0 then do
        let ps ← localC9 env (epochC + timet + tr)
        pure (if ps = rs then (1 : Int) else 0)
      else pure 0
    else pure 0
  newDT ⟨fld f 0, fld f 1, fld f 2, fld f 3, fld f 4, second, us, fold, tz.map fun o => ⟨o, .custom 0⟩⟩

/-- `datetime_datetime_fromtimestamp_impl`, :5783-5800 (`datetime_from_timestamp`, :5671-5683):
`check_tzinfo_subclass`, localtime for `None` and gmtime otherwise, then `tz.fromutc`. -/
def fromtimestampC (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (tz : TzArg) : Py DT :=
  match tz with
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not type '{ty}'")
  | .none_ => do
    let (timet, us) ← objToTimeval t
    fromTimetUsC env false timet us none
  | .tz o => do
    let (timet, us) ← objToTimeval t
    fromutc (← fromTimetUsC env true timet us (some o))

/-- `datetime_datetime_utcfromtimestamp_impl`, :5831-5844: `PyErr_WarnEx(..., 1)` from C, i.e.
at the calling Python frame (`0`). -/
def utcfromtimestampC (env : TsEnv) (t : TsArg) : Py DT := do
  env.warn utcMsgC (1 - 1)
  let (timet, us) ← objToTimeval t
  fromTimetUsC env true timet us none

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

/-- `datetime_timestamp`, :7083-7118: aware, `datetime_subtract` and `delta_total_seconds`;
naive, `local_to_seconds(...)` and the C double `seconds - EPOCH_SECONDS + us / 1e6`. -/
def timestampC (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  match self.tz with
  | some _ => do
    let d ← dtSubC tzenv self epochDT
    totalSecondsC d
  | none => do
    let s ← dtLocalToSecondsC (lt6 env) self
    return F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6)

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
