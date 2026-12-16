import PyLean.Datetime.LocalZoneProps

/-!
`tzinfo.fromutc` (Lib/_pydatetime.py:1341-1366) and its C twin `tzinfo_fromutc`
(Modules/_datetimemodule.c:4179-4249), CPython 3.15.2, over a `tzinfo` subclass whose
`utcoffset()` and `dst()` are arbitrary fallible callbacks. `dst()` is indexed by its call
number as well as its argument, so a `tzinfo` with state (or one that raises the second time)
is in scope; `utcoffset()` is called once in both twins.

Scope: the argument is a `datetime` that does not override `utcoffset`, `dst`, `tzinfo` or
`__add__` (the twins read them differently: Python calls the methods, C the struct), or an
object of another type.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- The two methods of the `tzinfo` subclass `fromutc` calls. -/
structure FuCalls where
  /-- `self.utcoffset(dt)`. -/
  utcoffset : DT → Py OffRet
  /-- The `n`-th call of `self.dst(x)` (from 0). -/
  dst : Nat → DT → Py OffRet

/-- The argument of `fromutc`: a `datetime`, or an object of another type. -/
inductive FuArg where
  | dt (x : DT)
  | other
  deriving DecidableEq, Repr

/-- `tzinfo.fromutc(self, dt)`, Py:1341-1366. `self` is the tzinfo's id. `dt.utcoffset()` and
`dt.dst()` are `datetime.utcoffset`/`dst` (Py:2234-2241, :2256-2269): the tzinfo method, then
`_check_utc_offset` (`checkUtcOffset`); `dtoff - dtdst` is `timedelta.__sub__`; `dt + delta`
is `datetime.__add__` (`dtAddPy`). -/
def fromutcPy (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  -- :1344-1345
  let .dt dt := arg | throw (.typeError "fromutc() requires a datetime argument")
  -- :1346-1347
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "dt.tzinfo is not self")
  -- :1349-1352
  let dtoff ← checkUtcOffset "utcoffset" (← cb.utcoffset dt)
  let some dtoff := dtoff | throw (.valueError "fromutc() requires a non-None utcoffset() result")
  -- :1356-1358
  let dtdst ← checkUtcOffset "dst" (← cb.dst 0 dt)
  let some dtdst := dtdst | throw (.valueError "fromutc() requires a non-None dst() result")
  -- :1359
  let delta ← dtoff.subPy dtdst
  -- :1360-1365
  if delta.bool then
    let dt ← dtAddPy dt delta
    let dtdst ← checkUtcOffset "dst" (← cb.dst 1 dt)
    let some dtdst := dtdst
      | throw (.valueError "fromutc(): dt.dst gave inconsistent results; cannot convert")
    dtAddPy dt dtdst
  else
    -- :1366
    dtAddPy dt dtdst

/-- `tzinfo_fromutc`, :4179-4249: `datetime_utcoffset`/`datetime_dst` (`call_tzinfo_method` with
its checks, `callTzinfoCheckC`), `delta_subtract`, `add_datetime_timedelta` with the delta
whatever it is, `call_dst` on the result (the second `dst()` call, made also when the delta is
zero), and the second addition only for a nonzero `dst` (`delta_bool`). -/
def fromutcC (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  -- :4185-4189
  let .dt dt := arg | throw (.typeError "fromutc: argument must be a datetime")
  -- :4190-4194
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "fromutc: dt.tzinfo is not self")
  -- :4196-4203
  let off ← callTzinfoCheckC "utcoffset" (← cb.utcoffset dt)
  let some off := off | throw (.valueError "fromutc: non-None utcoffset() result required")
  -- :4205-4212
  let dst ← callTzinfoCheckC "dst" (← cb.dst 0 dt)
  let some dst := dst | throw (.valueError "fromutc: non-None dst() result required")
  -- :4214-4219
  let delta ← off.subC dst
  let result ← addDatetimeTimedeltaC dt delta 1
  -- :4221-4226
  let dst ← callTzinfoCheckC "dst" (← cb.dst 1 result)
  let some dst := dst | throw (.valueError "fromutc: tz.dst() gave inconsistent results; cannot convert")
  -- :4227-4232
  if dst.bool then addDatetimeTimedeltaC result dst 1 else return result

end PyLean.Datetime.T12
