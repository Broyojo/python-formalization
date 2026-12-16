import PyLean.Datetime.WrapScanProps

/-!
`date.strftime` (Lib/_pydatetime.py:1122-1130, inherited by `datetime`) and `time.strftime`
(Py:1672-1684), with their C twins `datetime_date_strftime_impl` (Modules/_datetimemodule.c:
3664-3679) and `datetime_time_strftime_impl` (:4976-4999), CPython 3.15.2, down to the C
library's `strftime`, which is an explicit environment function (`StrfLib`).

`_wrap_strftime` is `wrapStrftimePy` (Strftime.lean, its own row): `norm` is
`_need_normalize_century()` and `gyear` is `int(time.strftime('%G', timetuple))`, both answers
of the C library. Scope: `self`'s `microsecond`, `utcoffset` and `tzname` are the inherited ones
(a subclass overriding them is `datetime-strftime-ignores-utcoffset-override`), and the format
is a `str` (Python iterates any sequence; C's clinic converter requires `str`).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- `time.strftime(format, timetuple)` of the C library (Modules/timemodule.c `time_strftime`),
here an arbitrary function that may raise. -/
abbrev StrfLib := List Char → TimeTuple → Py String

/-- The receiver of `date.strftime`: a `date` (fields) or a `datetime`. -/
inductive DSelf where
  | date (y m d : Int)
  | dt (x : DT)
  deriving DecidableEq, Repr

def DSelf.obj : DSelf → StrfObj
  | .date .. => .date
  | .dt x => .dt x

/-- The inherited `timetuple()`: `date.timetuple` (Py:1171-1174) or `datetime.timetuple`
(Py:2016-2027, which calls `dst()`). -/
def DSelf.timetuplePy (env : TzEnv) : DSelf → Py TimeTuple
  | .date y m d => .ok (dateTimetuplePy y m d)
  | .dt x => dtTimetuplePy env x

/-- `date.strftime(format)`, Py:1122-1130: `_wrap_strftime(self, format, self.timetuple())`,
whose last step is `_time.strftime(newformat, timetuple)` (Py:294-295). `timetuple` is the
outcome of the method call `self.timetuple()` (a subclass may override it, and it may raise). -/
def dateStrftimeWholePy (env : TzEnv) (lib : StrfLib) (s : DSelf) (timetuple : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String := do
  let tt ← timetuple
  let nf ← wrapStrftimePy env s.obj format tt gyear norm
  lib nf tt

/-- `datetime_date_strftime_impl`, :3664-3679: `PyObject_CallMethodNoArgs(self, "timetuple")`,
then `wrap_strftime(self, format, tuple, self)` (:1884-2066), which ends with the call of
`time.strftime` (:2051-2052). -/
def dateStrftimeWholeC (env : TzEnv) (lib : StrfLib) (s : DSelf) (timetuple : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String := do
  let tt ← timetuple
  let nf ← wrapStrftimeC env s.obj format tt gyear norm
  lib nf tt

/-- The tuple `time.strftime` builds, Py:1680-1682: the dummy date 1900-01-01 (a Monday,
weekday 0, day of year 1) and `dst` -1. -/
def timeTuple1900 (t : TM) : TimeTuple := [1900, 1, 1, t.h, t.mi, t.s, 0, 1, -1]

/-- `time.strftime(format)`, Py:1672-1684. `gyear` and `norm` are the C library answers
`_wrap_strftime` would consult; with the year 1900 it never does. -/
def timeStrftimeWholePy (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let timetuple := timeTuple1900 t
  let nf ← wrapStrftimePy env (.time t) format timetuple gyear norm
  lib nf timetuple

/-- `datetime_time_strftime_impl`, :4976-4999: `Py_BuildValue("iiiiiiiii", 1900, 1, 1, hour,
minute, second, 0, 1, -1)`, then `wrap_strftime(self, format, tuple, Py_None)`. -/
def timeStrftimeWholeC (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let timetuple := timeTuple1900 t
  let nf ← wrapStrftimeC env (.time t) format timetuple gyear norm
  lib nf timetuple

end PyLean.Datetime.T12
