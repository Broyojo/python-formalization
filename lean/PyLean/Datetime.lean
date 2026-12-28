import PyLean.Registry
import PyLean.Datetime.Diff
import PyLean.Datetime.DeltaProps
import PyLean.Datetime.CalendarProps
import PyLean.Datetime.IsoCalProps
import PyLean.Datetime.IsoRefute
import PyLean.Datetime.IsoRoundtrip
import PyLean.Datetime.ObjProps
import PyLean.Datetime.DateProps
import PyLean.Datetime.TzProps
import PyLean.Datetime.TimeProps
import PyLean.Datetime.DtProps
import PyLean.Datetime.CmpProps
import PyLean.Datetime.Refute2
import PyLean.Datetime.MiscProps
import PyLean.Datetime.OpenProps
import PyLean.Datetime.StrptimeBodies
import PyLean.Datetime.StrptimeWrong
import PyLean.Datetime.ChangedProps
import PyLean.Datetime.ZoneRuleProps
import PyLean.Datetime.ZoneLoadProps
import PyLean.Datetime.ZoneProps
import PyLean.Datetime.ZoneCacheErrProps
import PyLean.Datetime.ZoneCacheIdProps
import PyLean.Datetime.ZoneCacheEqProps
import PyLean.Datetime.ZoneCacheSubProps
import PyLean.Datetime.ZoneTzpathAvail
import PyLean.Datetime.ZoneInstProps
import PyLean.Datetime.ZoneInstStr
import PyLean.Datetime.ZoneInstTdProps
import PyLean.Datetime.ZoneInstModProps
import PyLean.Datetime.TwinsProps
import PyLean.Datetime.FmtTwinsProps
import PyLean.Datetime.FloatProps
import PyLean.Datetime.IsoFormsProps
import PyLean.Datetime.IndexProps
import PyLean.Datetime.IsoTimeProps
import PyLean.Datetime.WrapScanProps
import PyLean.Datetime.DeltaStrProps

import PyLean.Datetime.EdgeProps
import PyLean.Datetime.Twins2Props
import PyLean.Datetime.ArgCheckProps
import PyLean.Datetime.PickleProps
import PyLean.Datetime.CmpProps2
import PyLean.Datetime.ReprProps
import PyLean.Datetime.Misc2Props
import PyLean.Datetime.FromisoBodyProps
import PyLean.Datetime.AstzProps
import PyLean.Datetime.Hollow0506Props
import PyLean.Datetime.LocalZoneProps
import PyLean.Datetime.TdFloat
import PyLean.Datetime.DeltaObjProps
import PyLean.Datetime.CalendarCProps
import PyLean.Datetime.IsoDateCProps
import PyLean.Datetime.SubclassCtor
import PyLean.Datetime.IsoformatCProps
import PyLean.Datetime.FromtimestampProps
import PyLean.Datetime.StrptimeImpl
import PyLean.Datetime.Misc3Props
import PyLean.Datetime.SubObjProps
import PyLean.Datetime.StrfMemberProps
import PyLean.Datetime.ReduceDispatchProps
import PyLean.Datetime.FromtsClsProps
import PyLean.Datetime.TdFloatProps
import PyLean.Datetime.Hour24AstzProps
import PyLean.Datetime.StrptimeLocaleDT
import PyLean.Datetime.T12AProps
import PyLean.Datetime.T12BProps
import PyLean.Datetime.T12CProps
import PyLean.Datetime.T12DProps
import PyLean.Datetime.T12EProps
import PyLean.Datetime.T12Whole
import PyLean.Datetime.FromtsCProps
import PyLean.Datetime.StrftimeCProps
import PyLean.Datetime.T13A
import PyLean.Datetime.T13B
import PyLean.Datetime.T13C
import PyLean.Datetime.TzNewObj
import PyLean.Datetime.IsoMend
import PyLean.Datetime.ZoneMend
import PyLean.Datetime.ZoneLoadErr
import PyLean.Datetime.HashMend
/-!
`Lib/_pydatetime.py`, `Modules/_datetimemodule.c` and `Lib/_strptime.py`, CPython 3.15.2.

Both twins of every class are modelled over ints: `timedelta`, `date`, `time`, `datetime`,
`timezone`, `tzinfo` through an abstract method table (`TzEnv`), comparison, hash, pickle,
`strftime` up to the call of `time.strftime`, `strptime` from `found.groupdict()` on, and
`fromisoformat`. Float paths, the OS clock and the local time zone are not modelled yet.
-/

namespace PyLean.Datetime

open PyLean.Registry

def entries : List Entry := [
  { id := "datetime-date-replace-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_date_replace_impl", "C new_date_subclass_ex", "date.replace"]
    statement := "date.replace in both twins, for every receiver class (date, datetime, a subclass), valid date and omitted or C-int int fields: C builds through Py_TYPE(self) as Python's type(self)(year, month, day) does, a subclass is called with exactly the kept or given fields positionally, and a field outside C int is OverflowError in C before any construction."
    source := "C/Python twins; mirror of :3956-3961", status := .proven
    prop := ``DateReplaceCls, thm := some ``dateReplaceCls_proven },
  { id := "datetime-time-replace-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time_replace_impl", "C new_time_subclass_fold_ex"]
    statement := "C time.replace for every receiver type: for time it is tmReplaceC; for a subclass with C-int fields the class is called with the fields and tzinfo positionally and fold as a keyword only when nonzero; a field outside C int is OverflowError before any call."
    source := "mirror of :5171-5178", status := .proven
    prop := ``TimeReplaceCls, thm := some ``timeReplaceCls_proven },
  { id := "datetime-datetime-replace-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_replace_impl", "C new_datetime_subclass_fold_ex"]
    statement := "C datetime.replace for every receiver type: for datetime it is dtReplaceC; for a subclass with C-int fields the class is called with the eight fields positionally and fold as a keyword only when nonzero; a field outside C int is OverflowError before any call."
    source := "mirror of :6753-6762", status := .proven
    prop := ``DatetimeReplaceCls, thm := some ``datetimeReplaceCls_proven },
  { id := "datetime-combine-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_combine_impl", "C new_datetime_subclass_fold_ex"]
    statement := "C datetime.combine for every class: the date then time TypeErrors first; for datetime it is dtCombineArgC; a subclass is called with the date and time fields and the tzinfo (the time's when omitted) positionally, fold as a keyword only when the time's fold is set."
    source := "mirror of :5891-5911", status := .proven
    prop := ``CombineCls, thm := some ``combineCls_proven },
  { id := "datetime-time-strptime-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time_strptime_impl", "time.strptime", "_strptime_datetime_time"]
    statement := "time.strptime in both twins for every class: C passes its class to _strptime_datetime_time as Python does; time gives strptimeDatetimeTime's result; a subclass is called with hour, minute, second, fraction and, only with an offset, the timezone; parse and offset errors come before any call."
    source := "C/Python twins; mirror of :4793-4808 and _strptime.py:829-839", status := .proven
    prop := ``TimeStrptimeCls, thm := some ``timeStrptimeCls_proven },
  { id := "datetime-datetime-strptime-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_strptime_impl", "datetime.strptime", "_strptime_datetime_datetime"]
    statement := "datetime.strptime in both twins for every class: C passes its class to _strptime_datetime_datetime as Python does; datetime gives strptimeDatetime's result; a subclass is called with the seven parsed fields and, only with an offset, the timezone; parse and offset errors come before any call."
    source := "C/Python twins; mirror of :5862-5877 and _strptime.py:841-851", status := .proven
    prop := ``DatetimeStrptimeCls, thm := some ``datetimeStrptimeCls_proven },
  { id := "datetime-time-fromisoformat-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time_fromisoformat_impl", "C tzinfo_from_isoformat_results"]
    statement := "C time.fromisoformat for every class: for time it is timeFromIsoC; the parse's error is the result for every class before any call; on success time checks the values and a subclass is called with hour, minute, second, microsecond and tzinfo positionally, unchecked."
    source := "mirror of :5191-5258", status := .proven
    prop := ``TimeFromIsoCls, thm := some ``timeFromIsoCls_proven },
  { id := "datetime-datetime-fromisoformat-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_fromisoformat_impl", "C _sanitize_isoformat_str", "C new_datetime_subclass_ex"]
    statement := "C datetime.fromisoformat for every class, on the code points of any str: a surrogate-free string is datetimeFromIsoC for datetime; a surrogate at the separator position the sanitizer picks behaves as T; a surrogate left after sanitizing is ValueError; the parse's error is the result for every class; on success a subclass is called with the eight values positionally, no fold keyword."
    source := "mirror of :6079-6194", status := .proven
    prop := ``DatetimeFromIsoCls, thm := some ``datetimeFromIsoCls_proven },
  { id := "datetime-sanitize-isoformat-full", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C _sanitize_isoformat_str"]
    statement := "_sanitize_isoformat_str on every path: NULL below 7 code points; the first of positions 7, 8, 10 holding a surrogate (index len read as NUL, stopping past it) becomes T and nothing else changes; with none there the string is unchanged."
    source := "mirror of :5914-5966; code comment (:5922-5926)", status := .proven
    prop := ``SanitizeIsoformatFull, thm := some ``sanitizeIsoformatFull_proven },
  { id := "datetime-find-sep-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C _find_isoformat_datetime_separator", "_find_isoformat_datetime_separator"]
    statement := "C _find_isoformat_datetime_separator (on UTF-8 bytes) and Python's (on code points) give the same separator index on every ASCII string of at least 7 characters, on every branch, and C's -1 exactly where Python raises ValueError('Invalid ISO string')."
    source := "C/Python twins", status := .proven
    prop := ``FindSepTwins, thm := some ``findSepTwins_proven },
  { id := "datetime-date-reduce-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_reduce", "date.__reduce__"]
    statement := "date.__reduce__ in both twins is (type(self), (bytes,)) with the receiver's own type for every class, and date(*state) gives every valid date back in both twins."
    source := "C/Python twins; pickle contract", status := .proven
    prop := ``DateReduceCls, thm := some ``dateReduceCls_proven },
  { id := "datetime-time-reduce-ex-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time___reduce_ex___impl", "C datetime_time___reduce___impl", "time.__reduce_ex__", "time.__reduce__"]
    statement := "time.__reduce_ex__(p) in C for every receiver type: the clinic int converter first (OverflowError outside C int, a failure for objects without __index__), then (type(self), state); for every p in C int it is Python's (self.__class__, self._getstate(p)), and __reduce__ is the protocol-2 state in both twins."
    source := "C/Python twins; mirror of :5297-5311 and clinic .h:1234-1247", status := .proven
    prop := ``TimeReduceExCls, thm := some ``timeReduceExCls_proven },
  { id := "datetime-datetime-reduce-ex-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime___reduce_ex___impl", "C datetime_datetime___reduce___impl", "datetime.__reduce_ex__", "datetime.__reduce__"]
    statement := "datetime.__reduce_ex__(p) in C for every receiver type: the clinic int converter first, then (type(self), state); for every p in C int it is Python's, and __reduce__ is the protocol-2 state in both twins."
    source := "C/Python twins; mirror of :7229-7245 and clinic .h:2063-2076", status := .proven
    prop := ``DatetimeReduceExCls, thm := some ``datetimeReduceExCls_proven },
  { id := "datetime-time-reduce-ex-all-int", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time___reduce_ex___impl", "time.__reduce_ex__"]
    statement := "time.__reduce_ex__(p) agrees between C and Python for every valid time and every int p."
    source := "C/Python twins", status := .refuted
    prop := ``TimeReduceExTwinsAllInt, thm := some ``timeReduceExTwinsAllInt_refuted
    bug := some "datetime-reduce-ex-protocol-int-converter"
    notes := "p = 2**31: C OverflowError from the clinic int converter, Python returns the state." },
  { id := "datetime-datetime-reduce-ex-all-int", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime___reduce_ex___impl", "datetime.__reduce_ex__"]
    statement := "datetime.__reduce_ex__(p) agrees between C and Python for every valid datetime and every int p."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeReduceExTwinsAllInt, thm := some ``datetimeReduceExTwinsAllInt_refuted
    bug := some "datetime-reduce-ex-protocol-int-converter"
    notes := "p = 2**31: C OverflowError, Python returns the state." },
  { id := "datetime-tzinfo-reduce-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C tzinfo_reduce", "tzinfo.__reduce__"]
    statement := "tzinfo.__reduce__ in both twins for every receiver type: (type(self), args, state) with tzinfoReduceC's / tzinfoReducePy's args and state, so the triples agree where those do, and the first element is always the receiver's type."
    source := "C/Python twins; mirror of :4257-4283", status := .proven
    prop := ``TzinfoReduceCls, thm := some ``tzinfoReduceCls_proven },
  { id := "datetime-isocalendar-date-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C iso_calendar_date_year", "C iso_calendar_date_week", "C iso_calendar_date_weekday", "C iso_calendar_date_reduce", "C iso_calendar_date_new_impl", "C date_isocalendar"]
    statement := "IsoCalendarDate in C: for C-int fields the object is the 3-tuple Python builds, year/week/weekday read items 0/1/2 (never PyTuple_GetItem's NULL) as Python's self[0..2] do, __reduce__ is the same plain tuple, a field outside C int is OverflowError; isocalendar()'s attributes are the ISO triple fromisocalendar inverts."
    source := "C/Python twins; mirror of :3743-3876", status := .proven
    prop := ``IsoCalendarDateObj, thm := some ``isoCalendarDateObj_proven },
  { id := "datetime-date-toordinal-c", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_toordinal", "C ymd_to_ord"]
    statement := "C date.toordinal() (ymd_to_ord of the fields) equals Python's toordinal on every valid date, lies in 1..date.max.toordinal(), and C date.fromordinal of it gives the date back."
    source := "C/Python twins; toordinal docs", status := .proven
    prop := ``DateToordinalC, thm := some ``dateToordinalC_proven },
  { id := "datetime-timezone-richcompare", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C timezone_richcompare", "timezone.__eq__"]
    statement := "timezone comparison in both twins for every operator and right operand: == and != against a timezone compare offsets only and != negates ==; <, <=, >, >= and any operator against a non-timezone are NotImplemented."
    source := "C/Python twins", status := .proven
    prop := ``TimezoneRichcompare, thm := some ``timezoneRichcompare_proven },
  { id := "datetime-init-types-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C _PyDateTime_InitTypes", "C create_timezone_from_delta", "C look_up_timezone", "C create_timezone"]
    statement := "The class attributes timedelta/date/time/datetime min, max, resolution and timezone utc/min/max are the same values in C (built by new_delta, new_date, new_time, new_datetime, create_timezone_from_delta) and Python; timezone.min/max are -/+23:59; create_timezone_from_delta reaches look_up_timezone's utc branch exactly for a zero offset."
    source := "C/Python twins; datetime docs (class attributes)", status := .proven
    prop := ``InitTypesTwins, thm := some ``initTypesTwins_proven },
  { id := "datetime-datetime-str-call", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_str", "datetime.__str__"]
    statement := "str(dt) calls the object's own isoformat in both twins, C with ' ' positional and Python with sep=' '; for the built-in isoformat both are dt.isoformat(' ')."
    source := "C/Python twins; datetime.__str__ docs", status := .proven
    prop := ``DatetimeStrCall, thm := some ``datetimeStrCall_proven },
  { id := "datetime-datetime-str-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_str", "datetime.__str__"]
    statement := "str(dt) agrees between the twins for every isoformat a subclass defines."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeStrTwins, thm := some ``datetimeStrTwins_refuted
    bug := some "datetime-pydatetime-str-isoformat-alias"
    notes := "An override isoformat(self, *a, **k) sees (' ',) in C and sep=' ' in Python." },
  { id := "datetime-now-checks", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_now_impl"]
    statement := "datetime.now(tz) in C: a tz that is neither None nor a tzinfo is TypeError whatever the clock does; None is the local reading; a tzinfo gets the UTC reading passed to its fromutc, whose result or exception is returned, a clock error first."
    source := "mirror of :5721-5743 (the clock is a parameter)", status := .proven
    prop := ``DatetimeNowChecks, thm := some ``datetimeNowChecks_proven },
  { id := "datetime-add-timedelta-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C add_datetime_timedelta", "C new_datetime_subclass_ex", "C new_datetime_subclass_fold_ex", "C call_subclass_fold"]
    statement := "C datetime +/- timedelta (add_datetime_timedelta) for every receiver type: a normalization error comes before any constructor call; for datetime itself the result is the base model (pinned against Python elsewhere); for a subclass the class is called once with the eight normalized fields and the receiver's tzinfo positionally, no fold keyword, and its result (any object) is returned."
    source := "mirror of :6241-6266 and :1288-1314", status := .proven
    prop := ``AddDatetimeTimedeltaObj, thm := some ``addDatetimeTimedeltaObj_proven },
  { id := "datetime-utctimetuple-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_utctimetuple", "C add_datetime_timedelta"]
    statement := "C utctimetuple for every receiver type: for datetime it is the base model; for a subclass with an aware receiver and any timedelta offset, zero included, the subclass is called on the normalized self - offset fields and the struct_time is the returned datetime's fields; a naive receiver or a None offset never calls it."
    source := "mirror of :7154-7191", status := .proven
    prop := ``UtctimetupleObj, thm := some ``utctimetupleObj_proven },
  { id := "datetime-utctimetuple-obj-defined", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_utctimetuple", "C add_datetime_timedelta"]
    statement := "C utctimetuple never reads the datetime fields of an object that is not a datetime."
    source := "invariant (no memory-unsafe reads)", status := .refuted
    prop := ``UtctimetupleObjDefined, thm := some ``utctimetupleObjDefined_refuted
    bug := some "datetime-subclass-arith-result-type-confusion"
    notes := "A subclass __new__ returning bytearray(200) gives struct_time (0, 0, 0, 0, 0, 0, -2, 0, 0) on 3.15.2 and main; same root cause as gh-145166." },
  { id := "datetime-astimezone-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_astimezone_impl", "C add_datetime_timedelta"]
    statement := "C astimezone for every receiver type: for datetime with the built-in fromutc it is the base model dtAstimezoneFullC; for a subclass, an aware receiver, a target that is not its own tzinfo and a timedelta offset, the subclass is called once on the normalized self - offset fields with the receiver's tzinfo, and the returned datetime, given tzinfo tz (rebuilt aware in its own type if it was naive), is passed to tz.fromutc, whose result is returned."
    source := "mirror of :6914-7004", status := .proven
    prop := ``AstimezoneObj, thm := some ``astimezoneObj_proven },
  { id := "datetime-astimezone-obj-defined", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_astimezone_impl", "C add_datetime_timedelta"]
    statement := "C astimezone never reads or writes the tzinfo slot of an object that is not a datetime."
    source := "invariant (no crash)", status := .refuted
    prop := ``AstimezoneObjDefined, thm := some ``astimezoneObjDefined_refuted
    bug := some "datetime-subclass-arith-result-type-confusion"
    notes := "Segfault on 3.15.2 and main when the subclass __new__ returns 1 or three zero bytes; open PR #145181 (gh-145166) would add the check in add_datetime_timedelta." },
  { id := "datetime-pep495-obj-same-kind", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C pep495_eq_exception", "C delta_cmp"]
    statement := "When each side's offset and flip offset are both None or both timedeltas, C pep495_eq_exception (pointer test, then delta_cmp) equals Python's value test in _cmp(allow_mixed=True), errors of either flip-offset call included, and the second flip offset is consulted only when the first test does not fire."
    source := "C/Python twins; mirror of :6560-6586", status := .proven
    prop := ``Pep495ObjSameKind, thm := some ``pep495ObjSameKind_proven },
  { id := "datetime-pep495-obj-defined", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C pep495_eq_exception", "C delta_cmp"]
    statement := "pep495_eq_exception never reads a non-timedelta as a timedelta: for all None/timedelta offsets and flip offsets its result is defined."
    source := "invariant (no out-of-object reads)", status := .refuted
    prop := ``Pep495ObjDefined, thm := some ``pep495ObjDefined_refuted
    bug := some "datetime-pep495-delta-cmp-none"
    notes := "utcoffset None for fold 0 and timedelta(0) for fold 1: C == is True, Python False, on 3.15.2 and main." },
  { id := "datetime-ordinal-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromordinal", "date.toordinal", "_ymd2ord", "_ord2ymd", "_is_leap", "_days_before_year", "_days_in_month", "_days_before_month", "_check_date_fields", "C datetime_date_fromordinal_impl", "C date_toordinal", "C ord_to_ymd", "C ymd_to_ord", "C is_leap", "C days_in_month", "C check_date_args"]
    statement := "For every date d, date.fromordinal(d.toordinal()) == d, in both the C and the Python implementation."
    source := "date.toordinal docs (inverse of fromordinal); invariant", status := .proven
    prop := ``FromordinalToordinal, thm := some ``fromordinalToordinal_proven },
  { id := "datetime-toordinal-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromordinal", "date.toordinal", "_ord2ymd", "_ymd2ord", "C ord_to_ymd", "C ymd_to_ord"]
    statement := "For every 1 <= n <= date.max.toordinal(), date.fromordinal(n) returns the same valid date in both twins, and its toordinal() is n."
    source := "date.fromordinal docs; invariant", status := .proven
    prop := ``ToordinalFromordinal, thm := some ``toordinalFromordinal_proven },
  { id := "datetime-date-add-timedelta", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__add__", "_ymd2ord", "_ord2ymd", "_check_date_fields", "C add_date_timedelta", "C date_add", "C normalize_y_m_d", "C normalize_date", "C ord_to_ymd", "C ymd_to_ord"]
    statement := "For every date d and timedelta t: if d.toordinal() + t.days is in 1..MAXORDINAL, C and Python both return the same valid date with that ordinal; otherwise both raise OverflowError."
    source := "date + timedelta docs (\"date2 is moved forward ... timedelta.days days\"); C/Python twins", status := .proven
    prop := ``DateAddTimedelta, thm := some ``dateAddTimedelta_proven },
  { id := "datetime-isocalendar-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.isocalendar", "date.fromisocalendar", "_isoweek_to_gregorian", "_isoweek1monday", "C date_isocalendar", "C datetime_date_fromisocalendar_impl", "C iso_week1_monday", "C weekday"]
    statement := "For every date d, date.fromisocalendar(*d.isocalendar()) == d, in both twins."
    source := "date.fromisocalendar docstring (\"inverse of the date.isocalendar() function\")", status := .proven
    prop := ``FromisocalendarIsocalendar, thm := some ``fromisocalendarIsocalendar_proven },
  { id := "datetime-fromisocalendar-exact", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisocalendar", "date.isocalendar", "_isoweek_to_gregorian", "_isoweek1monday"]
    statement := "date.fromisocalendar(Y, W, D) succeeds only for valid ISO triples (week 53 only in years with 53 ISO weeks) and the result's isocalendar() is (Y, W, D)."
    source := "date.fromisocalendar docstring; ISO 8601 week rules", status := .proven
    prop := ``FromisocalendarExact, thm := some ``fromisocalendarExact_proven },
  { id := "datetime-fromisocalendar-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisocalendar", "_isoweek_to_gregorian"]
    statement := "For all ints Y, W, D, C and Python date.fromisocalendar(Y, W, D) return the same date or both raise ValueError."
    source := "C/Python twins", status := .refuted
    prop := ``FromisocalendarTwins, thm := some ``fromisocalendarTwins_refuted
    bug := some "datetime-fromisocalendar-overflow-class"
    notes := "fromisocalendar(2**31, 1, 1): OverflowError from the clinic conversion in C, ValueError in Python. New in 3.15: the 3.14 C code converted it to ValueError." },
  { id := "datetime-fromisocalendar-twins-cint", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisocalendar", "_isoweek_to_gregorian", "C datetime_date_fromisocalendar_impl"]
    statement := "For all C ints Y, W, D, C and Python date.fromisocalendar(Y, W, D) return the same date or both raise ValueError."
    source := "C/Python twins", status := .proven
    prop := ``FromisocalendarTwinsCInt, thm := some ``fromisocalendarTwinsCInt_proven },
  { id := "datetime-timedelta-ctor-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__", "C delta_new_impl", "C accum", "C microseconds_to_delta_ex", "C check_delta_day_range"]
    statement := "For all int arguments days, seconds, microseconds, milliseconds, minutes, hours, weeks whose total has a day count of at most 4300 digits, C and Python timedelta(...) return the same value or raise the same exception class (OverflowError); past that Python raises the ValueError of the int/str digit limit (formatting the day count for its OverflowError message) and C raises OverflowError."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaCtorTwins, thm := some ``timedeltaCtorTwins_proven
    notes := "Float arguments wait for the binary64 model." },
  { id := "datetime-timedelta-ctor-exact", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__", "timedelta.days", "timedelta.seconds", "timedelta.microseconds"]
    statement := "timedelta(...) with int arguments returns the normalized value (0 <= seconds < 86400, 0 <= microseconds < 10**6, |days| <= 999999999) equal to the sum of the arguments exactly when that sum is within [timedelta.min, timedelta.max], and raises OverflowError otherwise, except that a day count of more than 4300 digits raises the ValueError of the int/str digit limit (from formatting it for that message)."
    source := "timedelta docs (normalization, \"If the normalized value of days lies outside the indicated range, OverflowError is raised\")", status := .proven
    prop := ``TimedeltaCtorExact, thm := some ``timedeltaCtorExact_proven },
  { id := "datetime-timedelta-ops-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__add__", "timedelta.__sub__", "timedelta.__neg__", "timedelta.__abs__", "timedelta.__mul__", "timedelta.__floordiv__", "timedelta.__truediv__", "timedelta.__mod__", "timedelta.__divmod__", "timedelta._to_microseconds", "_divide_and_round", "C delta_add", "C delta_subtract", "C delta_negative", "C delta_abs", "C delta_divide", "C delta_remainder", "C delta_divmod", "C multiply_int_timedelta", "C divide_timedelta_int", "C divide_timedelta_timedelta", "C truedivide_timedelta_int", "C divide_nearest", "C delta_to_microseconds", "C normalize_d_s_us", "C normalize_pair", "C divmod"]
    statement := "For all valid timedeltas a, b and every int k, a+b, a-b, -a, abs(a), a*k, a//k, a/k, a//b, a%b and divmod(a, b) agree between C and Python in value and exception class, except a*k when the day count of k*a has more than 4300 digits: ValueError (int/str digit limit) in Python, OverflowError in C."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaOpsTwins, thm := some ``timedeltaOpsTwins_proven
    notes := "Float multipliers and timedelta/timedelta (a float) wait for the binary64 model." },
  { id := "datetime-divide-and-round", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_divide_and_round", "C divide_nearest"]
    statement := "For all ints a, b: _divide_and_round(a, b) equals C divide_nearest(a, b) (_PyLong_DivmodNear); for b != 0 it is a / b rounded to the nearest int with ties to even, for b == 0 it raises ZeroDivisionError."
    source := "_divide_and_round docstring; C/Python twins", status := .proven
    prop := ``DivideAndRound, thm := some ``divideAndRound_proven },
  { id := "datetime-timedelta-divmod", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__divmod__", "timedelta.__floordiv__", "timedelta.__mod__", "timedelta._to_microseconds"]
    statement := "For valid timedeltas a, b with b != 0, divmod(a, b) == (a // b, a % b) with q*b + r == a and r zero or of b's sign with |r| < |b|; for b == 0 it raises ZeroDivisionError."
    source := "timedelta docs (q, r = divmod(t1, t2)); invariant", status := .proven
    prop := ``TimedeltaDivmod, thm := some ``timedeltaDivmod_proven },
  { id := "datetime-timedelta-compare", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__eq__", "timedelta.__le__", "timedelta.__lt__", "timedelta.__ge__", "timedelta.__gt__", "timedelta._cmp", "timedelta._getstate", "_cmp", "C delta_cmp", "C delta_richcompare", "C diff_to_bool"]
    statement := "For valid timedeltas a, b and every operator op, a op b in Python and in C is the comparison of a._to_microseconds() and b._to_microseconds() by op."
    source := "C/Python twins; timedelta docs (comparison)", status := .proven
    prop := ``TimedeltaCompare, thm := some ``timedeltaCompare_proven },
  { id := "datetime-timedelta-bool-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__bool__", "timedelta.__hash__", "C delta_bool", "C delta_hash", "C delta_getstate"]
    statement := "bool(t) is t != timedelta(0); hash(t) is the hash of the state tuple (days, seconds, microseconds) in both twins, so two valid timedeltas have the same hash key exactly when they are equal."
    source := "timedelta docs; __hash__ contract", status := .proven
    prop := ``TimedeltaBoolHash, thm := some ``timedeltaBoolHash_proven },
  { id := "datetime-timedelta-reduce", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__reduce__", "timedelta._getstate", "C delta_getstate"]
    statement := "timedelta(*t.__reduce__()[1]) == t in both twins."
    source := "pickle contract", status := .proven
    prop := ``TimedeltaReduce, thm := some ``timedeltaReduce_proven },
  { id := "datetime-timedelta-pos", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__pos__", "C delta_positive"]
    statement := "For every valid timedelta t, Python's +t is t itself; C's +t is a new timedelta equal to t, except that a zero t is the zero_delta singleton and +t is t."
    source := "C/Python twins (identity is observable: +t is t)", status := .proven
    prop := ``TimedeltaPos, thm := some ``timedeltaPos_proven },
  { id := "datetime-timedelta-rsub", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__rsub__", "C delta_subtract"]
    statement := "For valid timedeltas a, b: if -a is a timedelta, a.__rsub__(b) agrees between the twins; otherwise Python raises OverflowError."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaRsub, thm := some ``timedeltaRsub_proven
    notes := "The excluded case is on record as datetime-timedelta-rsub-twins." },
  { id := "datetime-timedelta-rsub-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__rsub__"]
    statement := "For all valid timedeltas a, b, a.__rsub__(b) agrees between C and Python."
    source := "C/Python twins", status := .refuted
    prop := ``TimedeltaRsubTwins, thm := some ``timedeltaRsubTwins_refuted
    bug := some "datetime-pydatetime-rsub-negate-overflow"
    notes := "timedelta.max.__rsub__(timedelta.max): Python computes -self + other and -self overflows; C returns timedelta(0)." },
  { id := "datetime-timezone-range", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__new__", "C new_timezone"]
    statement := "timezone(offset) accepts exactly the offsets strictly between -24h and 24h (returning that offset) and otherwise raises ValueError, identically in both twins."
    source := "timezone docs (\"strictly between -timedelta(hours=24) and timedelta(hours=24)\")", status := .proven
    prop := ``TimezoneRange, thm := some ``timezoneRange_proven },
  { id := "datetime-timezone-name", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__str__", "timezone.tzname", "timezone._name_from_offset", "C timezone_str", "C timezone_tzname"]
    statement := "str(tz) and tz.tzname(dt) are the same text in both twins for every timezone."
    source := "C/Python twins", status := .proven
    prop := ``TimezoneName, thm := some ``timezoneName_proven },
  { id := "datetime-tzinfo-base", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.tzname", "tzinfo.utcoffset", "tzinfo.dst", "C tzinfo_nogo", "C tzinfo_tzname", "C tzinfo_utcoffset", "C tzinfo_dst"]
    statement := "The abstract tzinfo methods raise NotImplementedError in both twins."
    source := "tzinfo docs", status := .proven
    prop := ``TzinfoBase, thm := some ``tzinfoBase_proven },
  { id := "datetime-timezone-methods", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.utcoffset", "timezone.dst", "timezone.__eq__", "timezone.__hash__", "C timezone_utcoffset", "C timezone_dst", "C timezone_richcompare", "C timezone_hash"]
    statement := "For every timezone: utcoffset is its offset, dst is None, == compares offsets only and agrees between the twins, ordering is NotImplemented, equal timezones hash alike."
    source := "timezone docs; C/Python twins", status := .proven
    prop := ``TimezoneMethods, thm := some ``timezoneMethods_proven },
  { id := "datetime-timezone-new", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__new__", "timezone._create", "C timezone_new_impl", "C create_timezone", "C new_timezone", "C look_up_timezone"]
    statement := "timezone(offset[, name]) agrees between the twins for every valid timedelta and name; a zero offset without a name is timezone.utc in both, a zero offset with a name and every nonzero in-range offset a new timezone."
    source := "C/Python twins; timezone docs", status := .proven
    prop := ``TimezoneNew, thm := some ``timezoneNew_proven },
  { id := "datetime-time-offsets", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.utcoffset", "time.dst", "_check_utc_offset", "C call_tzinfo_method", "C call_utcoffset", "C call_dst", "C time_utcoffset", "C time_dst"]
    statement := "time.utcoffset() and time.dst() agree between the twins for every tzinfo, and an offset returned is strictly inside 24 hours."
    source := "tzinfo docs; C/Python twins", status := .proven
    prop := ``TimeOffsets, thm := some ``timeOffsets_proven },
  { id := "datetime-datetime-offsets", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.utcoffset", "datetime.dst", "_check_utc_offset", "C call_tzinfo_method", "C call_utcoffset", "C call_dst", "C datetime_utcoffset", "C datetime_dst"]
    statement := "datetime.utcoffset() and datetime.dst() agree between the twins for every tzinfo, and an offset returned is strictly inside 24 hours."
    source := "tzinfo docs; C/Python twins", status := .proven
    prop := ``DatetimeOffsets, thm := some ``datetimeOffsets_proven },
  { id := "datetime-tzname-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.tzname", "datetime.tzname", "_check_tzname", "C time_tzname", "C datetime_tzname", "C call_tzname"]
    statement := "tzname() agrees between the twins in value or exception class for every tzinfo."
    source := "C/Python twins", status := .proven
    prop := ``TznameTwins, thm := some ``tznameTwins_proven },
  { id := "datetime-time-repr", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__repr__", "_get_class_module", "C time_repr", "C append_keyword_tzinfo"]
    statement := "repr(time) of the base class is the same text in both twins."
    source := "C/Python twins", status := .proven
    prop := ``TimeRepr, thm := some ``timeRepr_proven },
  { id := "datetime-datetime-repr", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__repr__", "_get_class_module", "C datetime_repr", "C append_keyword_tzinfo"]
    statement := "repr(datetime) of the base class is the same text in both twins unless both fold and tzinfo are set."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeRepr, thm := some ``datetimeRepr_proven
    notes := "With fold=1 and a tzinfo the keywords come in a different order: C prints fold first, Python tzinfo first; refuted on record as datetime-repr-fold-tzinfo-twins." },
  { id := "datetime-time-isoformat-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.isoformat", "time._tzstr", "_format_time", "_format_offset", "C datetime_time_isoformat_impl", "C format_utcoffset"]
    statement := "time.isoformat(timespec) and str(time) agree between the twins for every timespec and tzinfo."
    source := "C/Python twins", status := .proven
    prop := ``TimeIsoformatTwins, thm := some ``timeIsoformatTwins_proven },
  { id := "datetime-datetime-isoformat-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.isoformat", "datetime.__str__", "_format_time", "_format_offset", "C datetime_datetime_isoformat_impl", "C datetime_str", "C format_utcoffset"]
    statement := "datetime.isoformat(sep, timespec) agrees between the twins for every separator, timespec and tzinfo; str(datetime) is its sep=\" \" case."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeIsoformatTwins, thm := some ``datetimeIsoformatTwins_proven },
  { id := "datetime-replace-combine", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.replace", "datetime.replace", "datetime.combine", "datetime.date", "datetime.time", "datetime.timetz", "C datetime_time_replace_impl", "C datetime_datetime_replace_impl", "C datetime_datetime_combine_impl", "C datetime_getdate", "C datetime_gettime", "C datetime_gettimetz"]
    statement := "t.replace() == t, d.replace() == d, datetime.combine(d.date(), d.timetz()) == d, datetime.combine(d.date(), d.time(), d.tzinfo) == d, and d.time() is naive."
    source := "datetime docs", status := .proven
    prop := ``ReplaceCombine, thm := some ``replaceCombine_proven },
  { id := "datetime-time-pickle", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time._getstate", "time.__setstate", "time.__reduce_ex__", "time.__reduce__", "C time_getstate", "C time_from_pickle", "C datetime_time___reduce_ex___impl", "C datetime_time___reduce___impl"]
    statement := "time(*t.__reduce_ex__(p)[1]) == t in both twins, with fold kept above protocol 3 and dropped otherwise."
    source := "pickle contract; PEP 495", status := .proven
    prop := ``TimePickle, thm := some ``timePickle_proven },
  { id := "datetime-datetime-pickle", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._getstate", "datetime.__setstate", "datetime.__reduce_ex__", "datetime.__reduce__", "C datetime_getstate", "C datetime_from_pickle", "C datetime_datetime___reduce_ex___impl", "C datetime_datetime___reduce___impl"]
    statement := "datetime(*d.__reduce_ex__(p)[1]) == d in both twins, with fold kept above protocol 3 and dropped otherwise."
    source := "pickle contract; PEP 495", status := .proven
    prop := ``DatetimePickle, thm := some ``datetimePickle_proven },
  { id := "datetime-time-ctor", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__new__", "_check_time_fields", "_check_tzinfo_arg", "C time_new", "C datetime_time_impl", "C new_time_ex2", "C check_time_args", "C check_tzinfo_subclass"]
    statement := "time(h, m, s, us, tz, fold=f) with C-int fields agrees between the twins."
    source := "C/Python twins", status := .proven
    prop := ``TimeCtorInt, thm := some ``timeCtorInt_proven
    notes := "Fields outside int: OverflowError versus ValueError is the rejected class of gh-158778. fold is on record as datetime-time-ctor-fold-twins." },
  { id := "datetime-time-ctor-fold-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__new__", "_check_time_fields", "C time_new"]
    statement := "time(h, m, s, us, tz, fold=f) with C-int h, m, s, us and any int fold agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``TimeCtorFoldTwins, thm := some ``timeCtorFoldTwins_refuted
    bug := some "datetime-ctor-fold-overflow-class"
    notes := "fold=2**31: OverflowError from the clinic conversion in C, ValueError in Python. Only the exception class differs." },
  { id := "datetime-datetime-ctor", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__new__", "_check_date_fields", "_check_time_fields", "_check_tzinfo_arg", "C datetime_new", "C datetime_datetime_impl", "C new_datetime_ex2", "C check_date_args", "C check_time_args", "C check_tzinfo_subclass"]
    statement := "datetime(y, m, d, h, mi, s, us, tz, fold=f) with C-int fields agrees between the twins."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeCtorInt, thm := some ``datetimeCtorInt_proven
    notes := "Fields outside int: gh-158778. fold is on record as datetime-datetime-ctor-fold-twins." },
  { id := "datetime-datetime-ctor-fold-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__new__", "_check_date_fields", "_check_time_fields", "C datetime_new"]
    statement := "datetime(y, m, d, h, mi, s, us, tz, fold=f) with C-int fields and any int fold agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeCtorFoldTwins, thm := some ``datetimeCtorFoldTwins_refuted
    bug := some "datetime-ctor-fold-overflow-class"
    notes := "fold=2**31: OverflowError from the clinic conversion in C, ValueError in Python. Only the exception class differs." },
  { id := "datetime-time-compare-base", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__eq__", "time.__le__", "time.__lt__", "time.__ge__", "time.__gt__", "time._cmp", "_cmp", "C time_richcompare", "C diff_to_bool"]
    statement := "time comparison with the same tzinfo object agrees between the twins, field by field."
    source := "C/Python twins", status := .proven
    prop := ``TimeCompareBase, thm := some ``timeCompareBase_proven },
  { id := "datetime-time-compare-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__eq__", "time._cmp", "C time_richcompare"]
    statement := "For all valid times and tzinfos, C and Python time comparison agree."
    source := "C/Python twins", status := .refuted
    prop := ``TimeCompareTwins, thm := some ``timeCompareTwins_refuted
    bug := some "datetime-time-subminute-offset"
    notes := "Python floors offsets to minutes; C drops microseconds. Fixed on main (gh-99772)." },
  { id := "datetime-time-hash-total", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__hash__"]
    statement := "hash(time) returns a value for every time with a valid offset."
    source := "no internal error leaking", status := .refuted
    prop := ``TimeHashTotal, thm := some ``timeHashTotal_refuted
    bug := some "datetime-time-subminute-offset"
    notes := "_pydatetime raises AssertionError('whole minute'). Fixed on main." },
  { id := "datetime-time-eq-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["C time_hash", "C time_richcompare"]
    statement := "Equal time objects have equal hashes in C."
    source := "__hash__ contract", status := .refuted
    prop := ``TimeEqHash, thm := some ``timeEqHash_refuted
    bug := some "datetime-time-subminute-offset"
    notes := "Offsets of 1 and 2 microseconds. Fixed on main." },
  { id := "datetime-date-compare", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__eq__", "date.__le__", "date.__lt__", "date.__ge__", "date.__gt__", "date._cmp", "_cmp", "C date_richcompare", "C diff_to_bool"]
    statement := "For valid dates a, b and every operator op, a op b in Python and in C is the comparison of a.toordinal() and b.toordinal() by op; comparing with a datetime is NotImplemented in both."
    source := "date docs; C/Python twins", status := .proven
    prop := ``DateCompare, thm := some ``dateCompare_proven },
  { id := "datetime-date-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__hash__", "date._getstate", "C date_hash", "C generic_hash", "C date_getstate"]
    statement := "In each twin two valid dates have the same hash key exactly when they are equal; Python hashes the 1-tuple _getstate(), C the state bytes."
    source := "__hash__ contract", status := .proven
    prop := ``DateHash, thm := some ``dateHash_proven },
  { id := "datetime-date-weekday", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.weekday", "date.isoweekday", "C date_weekday", "C date_isoweekday", "C weekday"]
    statement := "weekday() and isoweekday() agree between the twins, isoweekday() is weekday() + 1 and is the third field of isocalendar()."
    source := "date docs", status := .proven
    prop := ``DateWeekday, thm := some ``dateWeekday_proven },
  { id := "datetime-date-subtract", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__sub__", "C date_subtract", "C add_date_timedelta"]
    statement := "date - date is the ordinal difference in both twins; date - timedelta agrees between the twins in value and exception class."
    source := "date docs; C/Python twins", status := .proven
    prop := ``DateSubtract, thm := some ``dateSubtract_proven },
  { id := "datetime-date-replace", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.replace", "date.__new__", "C datetime_date_replace", "C datetime_date_replace_impl", "C new_date_subclass_ex", "C new_date_ex", "C check_date_args"]
    statement := "d.replace() == d in both twins and d.replace(None, None, None) == d in Python; with no explicit None and C-int ints, replace agrees between the twins for every int or other argument."
    source := "date docs; C/Python twins", status := .proven
    prop := ``DateReplace, thm := some ``dateReplace_proven
    notes := "An explicit None is on record as datetime-date-replace-twins; ints beyond C int are gh-158778's class." },
  { id := "datetime-date-replace-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.replace"]
    statement := "date.replace agrees between the twins for every combination of omitted, None, int and other arguments."
    source := "C/Python twins", status := .refuted
    prop := ``DateReplaceTwins, thm := some ``dateReplaceTwins_refuted
    bug := some "datetime-pydatetime-none-as-omitted"
    notes := "date(2020, 1, 1).replace(year=None): Python keeps the year, C raises TypeError." },
  { id := "datetime-date-timetuple", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.timetuple", "_build_struct_time", "C date_timetuple", "C build_struct_time"]
    statement := "date.timetuple() agrees between the twins and is (y, m, d, 0, 0, 0, weekday, yday, -1)."
    source := "date.timetuple docs", status := .proven
    prop := ``DateTimetuple, thm := some ``dateTimetuple_proven },
  { id := "datetime-ctime", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.ctime", "datetime.ctime", "C date_ctime", "C datetime_ctime", "C format_ctime"]
    statement := "ctime() is the same text in both twins for every valid date and any time fields."
    source := "C/Python twins", status := .proven
    prop := ``DateCtime, thm := some ``dateCtime_proven },
  { id := "datetime-date-repr", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__repr__", "_get_class_module", "C date_repr"]
    statement := "repr(date) agrees between the twins for the base class and for every subclass whose __qualname__ is its __name__ and whose module is not named datetime."
    source := "C/Python twins", status := .proven
    prop := ``DateRepr, thm := some ``dateRepr_proven
    notes := "Other classes are on record as datetime-date-repr-twins." },
  { id := "datetime-date-repr-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__repr__", "_get_class_module", "C date_repr"]
    statement := "repr(date) is the same text in both twins for every class."
    source := "C/Python twins", status := .refuted
    prop := ``DateReprTwins, thm := some ``dateReprTwins_refuted
    bug := some "datetime-repr-qualname-vs-tp-name"
    notes := "A nested subclass: Python prints __qualname__ (Outer.D), C tp_name (D)." },
  { id := "datetime-date-pickle", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date._getstate", "date.__setstate", "date.__reduce__", "C date_getstate", "C date_from_pickle", "C date_reduce"]
    statement := "date(*d.__reduce__()[1]) == d in both twins."
    source := "pickle contract", status := .proven
    prop := ``DatePickle, thm := some ``datePickle_proven },
  { id := "datetime-date-ctor", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__new__", "_check_date_fields", "C date_new", "C datetime_date_impl", "C new_date_ex", "C check_date_args"]
    statement := "date(y, m, d) with C-int fields agrees between the twins."
    source := "C/Python twins", status := .proven
    prop := ``DateCtorInt, thm := some ``dateCtorInt_proven
    notes := "Fields outside int: gh-158778." },
  { id := "datetime-date-ctor-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__new__", "C date_new"]
    statement := "date(*args) agrees between the twins for every positional argument list whose ints fit a C int."
    source := "C/Python twins", status := .refuted
    prop := ``DateNewTwins, thm := some ``dateNewTwins_refuted
    bug := some "datetime-date-pickle-test-month-none"
    notes := "date(b'\\x07\\xd0\\x01\\x01', None): Python unpickles (its test is month is None), C raises TypeError (its test is one positional argument)." },
  { id := "datetime-date-isoformat-text", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.isoformat", "C date_isoformat"]
    statement := "For every valid date, date.isoformat() is the ten characters YYYY-MM-DD (four year digits, '-', two month digits, '-', two day digits), and C date_isoformat gives the same text."
    source := "date.isoformat docstring (\"This is 'YYYY-MM-DD'.\"); C/Python twins", status := .proven
    prop := ``DateIsoformatText, thm := some ``dateIsoformatText_proven },
  { id := "datetime-format-time-text", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_format_time", "C datetime_time_isoformat_impl"]
    statement := "For valid hh, mm, ss, us and every timespec, _format_time is HH, HH:MM, HH:MM:SS, HH:MM:SS.sss (us // 1000) or HH:MM:SS.ffffff, auto choosing microseconds exactly when us != 0, and the C time formatter gives the same text."
    source := "time.isoformat docs (timespec); C/Python twins", status := .proven
    prop := ``FormatTimeText, thm := some ``formatTimeText_proven },
  { id := "datetime-format-offset-text", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_format_offset", "C format_utcoffset"]
    statement := "For every separator and every utcoffset() result (None, or a valid offset strictly inside +-24h), _format_offset is '' for None and otherwise +-HH sep MM, then sep SS when seconds or microseconds are nonzero, then .ffffff when microseconds are nonzero; C format_utcoffset gives the same text."
    source := "utcoffset/isoformat docs; C/Python twins", status := .proven
    prop := ``FormatOffsetText, thm := some ``formatOffsetText_proven },
  { id := "datetime-timespec-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_format_time", "C datetime_time_isoformat_impl"]
    statement := "isoformat(timespec=x) refuses the same arguments with the same exception class in both twins."
    source := "C/Python twins; time.isoformat docs (ValueError for an invalid timespec)", status := .refuted
    prop := ``TimespecTwins, thm := some ``timespecTwins_refuted
    bug := some "datetime-timespec-non-str-class"
    notes := "time(1).isoformat(timespec=1): ValueError in Python, TypeError in C." },
  { id := "datetime-timespec-str-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_format_time", "C datetime_time_isoformat_impl", "C datetime_time_isoformat", "C datetime_datetime_isoformat"]
    statement := "For every str timespec the twins give the same spec or the same ValueError, message included."
    source := "C/Python twins", status := .refuted
    prop := ``TimespecStrTwins, thm := some ``timespecStrTwins_refuted
    bug := some "datetime-timespec-non-str-class"
    notes := "time(1).isoformat(timespec='auto\\0'): Python 'Unknown timespec value', C's clinic str converter 'embedded null character' (clinic/_datetimemodule.c.h:965-968)." },
  { id := "datetime-timespec-str", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_format_time", "C datetime_time_isoformat_impl", "C datetime_time_isoformat", "C datetime_datetime_isoformat"]
    statement := "For every str timespec without NUL or lone surrogate the twins give the same result, the spec its documented name selects or ValueError('Unknown timespec value'); with a NUL Python raises 'Unknown timespec value' and C 'embedded null character' (both ValueError); with a lone surrogate Python raises ValueError and C UnicodeEncodeError; an unhashable non-str is a TypeError in both."
    source := "C/Python twins; time.isoformat docs (timespec values)", status := .proven
    prop := ``TimespecStr, thm := some ``timespecStr_proven },
  { id := "datetime-timedelta-float-ops", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__mul__", "timedelta.__truediv__", "_divide_and_round", "C multiply_truedivide_timedelta_float", "C get_float_as_integer_ratio", "C divide_nearest"]
    statement := "For every valid timedelta t and float x, t * x and t / x agree between the twins; for finite x = n/d (as_integer_ratio), t * x is t_us * n / d and t / x is t_us * d / n microseconds rounded half to even (OverflowError out of range, ZeroDivisionError for x == 0); infinities raise OverflowError and NaN ValueError."
    source := "timedelta docs (t1 * f, t1 / f: rounded using round-half-to-even); C/Python twins", status := .proven
    prop := ``TimedeltaFloatOps, thm := some ``timedeltaFloatOps_proven },
  { id := "datetime-timedelta-float-ratio-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__mul__", "timedelta.__truediv__", "C multiply_truedivide_timedelta_float", "C get_float_as_integer_ratio"]
    statement := "For every valid timedelta t and every float operand, a float subclass with its own as_integer_ratio included, t * x and t / x agree between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``TimedeltaFloatRatioTwins, thm := some ``timedeltaFloatRatioTwins_refuted
    bug := some "datetime-timedelta-float-ratio-not-tuple"
    notes := "A float subclass whose as_integer_ratio returns [3, 2]: Python unpacks it, C's get_float_as_integer_ratio raises TypeError for a non-tuple." },
  { id := "datetime-timedelta-float-ratio", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__mul__", "timedelta.__truediv__", "_divide_and_round", "C multiply_truedivide_timedelta_float", "C get_float_as_integer_ratio", "C divide_nearest"]
    statement := "For every valid timedelta t: a plain float operand is the float.as_integer_ratio model; for a float subclass whose as_integer_ratio returns a 2-tuple (n, d) of ints, t * x is t_us * n / d (t / x is d * t_us / n) rounded half to even and the twins agree, except when that count's day count has more than 4300 digits (ValueError of the int/str digit limit in Python, OverflowError in C); a 2-list gives the same in Python and TypeError in C; a tuple of another length is ValueError in both, a list of another length ValueError in Python and TypeError in C; a non-iterable is TypeError in both; an exception of the method propagates in both."
    source := "C/Python twins; timedelta docs (round-half-to-even)", status := .proven
    prop := ``TimedeltaFloatRatio, thm := some ``timedeltaFloatRatio_proven },
  { id := "datetime-timedelta-truediv-delta", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__truediv__", "C truedivide_timedelta_timedelta"]
    statement := "For valid timedeltas a, b with b != 0, a / b is the correctly rounded double of a_us / b_us in both twins."
    source := "timedelta docs (t2 / t3 returns a float)", status := .open
    prop := ``TimedeltaTruedivDelta
    notes := "Both twins reach long_true_divide, mirrored in LongObj.trueDivide; its correct rounding is the open longobj-true-divide-rounds." },
  { id := "datetime-date-format", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__format__", "C datetime_date___format__", "C datetime_date___format___impl"]
    statement := "For every fmt and every result of the str and strftime methods, format(d, fmt) agrees between the twins: TypeError for a non-str, str(d) for '', d.strftime(fmt) otherwise."
    source := "date.__format__ docs; C/Python twins", status := .proven
    prop := ``DateFormat, thm := some ``dateFormat_proven },
  { id := "datetime-date-strptime", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.strptime"]
    statement := "For every parse, date.strptime(s, fmt) is date(*(time.strptime(s, fmt)[0:3])) through the date constructor, exceptions included; for a parse with a valid date, no offset and second 60 or 61 it returns the date while datetime.strptime raises ValueError; and '2024 1 2 60' with %Y %m %d %S is such a parse."
    source := "date.strptime docs; _strptime_datetime_date", status := .proven
    prop := ``DateStrptime, thm := some ``dateStrptime_proven },
  { id := "datetime-parse-isodate-forms", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_isoformat_date", "_read_isoformat_component", "_isoweek_to_gregorian"]
    statement := "For all ASCII digits, _parse_isoformat_date parses YYYYMMDD to its fields, YYYY-Www-D, YYYYWwwD, YYYY-Www and YYYYWww to _isoweek_to_gregorian(Y, W, D or 1), and raises 'Inconsistent use of dash separator' when only one of the two separators is a dash (month and week forms)."
    source := "date.fromisoformat docs (ISO 8601 formats); _parse_isoformat_date", status := .proven
    prop := ``ParseIsoDateForms, thm := some ``parseIsoDateForms_proven },
  { id := "datetime-parse-isodate-refusals", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_isoformat_date"]
    statement := "For every string, _parse_isoformat_date raises 'Invalid isoformat string' when its length is not 7, 8 or 10, and when it is not ASCII."
    source := "_parse_isoformat_date", status := .proven
    prop := ``ParseIsoDateRefusals, thm := some ``parseIsoDateRefusals_proven },
  { id := "datetime-is-ascii-digit", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_is_ascii_digit"]
    statement := "For every character c, _is_ascii_digit(c) holds exactly when c is U+0030..U+0039, so no Unicode digit counts."
    source := "the function's name and body (c in '0123456789')", status := .proven
    prop := ``IsAsciiDigit, thm := some ``isAsciiDigit_proven },
  { id := "datetime-find-sep-forms", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_find_isoformat_datetime_separator", "_is_ascii_digit"]
    statement := "For all digits, any separator x and any time text t, _find_isoformat_datetime_separator returns the length of the date part for YYYY-MM-DD, YYYYMMDD, YYYY-Www-D (x outside U+0030..U+0039), YYYY-Www followed by -DD and YYYY-Www (x not a digit or '-'), and raises 'Invalid ISO string' for the nine characters YYYY-Www-."
    source := "datetime.fromisoformat docs; the ambiguity rule at _pydatetime.py:315-323", status := .proven
    prop := ``FindSepForms, thm := some ``findSepForms_proven },
  { id := "datetime-find-sep-week-digits", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_find_isoformat_datetime_separator", "_is_ascii_digit"]
    statement := "For every YYYYWww followed by a run of n ASCII digits and then a non-digit or the end, _find_isoformat_datetime_separator returns 7 for n = 0, 8 for n = 1, and for n >= 2 returns 7 when n is odd and 8 when n is even (idx = 7 + n, :336-353)."
    source := "datetime.fromisoformat docs (YYYYWww, YYYYWwwD); _pydatetime.py:336-353", status := .proven
    prop := ``FindSepWeekDigits, thm := some ``findSepWeekDigits_proven },
  { id := "datetime-date-fromisoformat", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisoformat", "_parse_isoformat_date"]
    statement := "For every string, date.fromisoformat refuses non-ASCII text ('Argument must be an ASCII str') and lengths other than 7, 8, 10 (ValueError), returns the checked date of an accepted parse, and raises ValueError for a refused parse or an invalid date."
    source := "date.fromisoformat docs", status := .proven
    prop := ``DateFromisoformat, thm := some ``dateFromisoformat_proven },
  { id := "datetime-date-fromisoformat-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisoformat", "C datetime_date_fromisoformat", "C datetime_date_fromisoformat_impl"]
    statement := "For every argument, date.fromisoformat raises TypeError('Argument must be a str') for a non-str (C: TypeError from the clinic converter), ValueError('Argument must be an ASCII str') for a str with a lone surrogate (C: ValueError), and is the str parser otherwise."
    source := "date.fromisoformat docs; C/Python twins", status := .proven
    prop := ``DateFromisoformatArg, thm := some ``dateFromisoformatArg_proven },
  { id := "datetime-parse-hhmmssff-forms", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_hh_mm_ss_ff", "_read_isoformat_component"]
    statement := "For all ASCII digits, _parse_hh_mm_ss_ff parses HH, HH:MM, HHMMSS, HH:MM:SS.ffffff, HH:MM:SS,fff (times 1000) and truncates a seventh fraction digit; it raises 'Invalid time separator' for a non-colon after HH:MM, 'Invalid microsecond separator' for a separator other than . or ,, and 'Non-digit values in fraction'."
    source := "time.fromisoformat docs; _parse_hh_mm_ss_ff", status := .proven
    prop := ``ParseHHMMSSFFForms, thm := some ``parseHHMMSSFFForms_proven },
  { id := "datetime-parse-isotime-forms", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_isoformat_time"]
    statement := "For every ASCII time part t (no -, + or Z, at least 2 characters) and offset text tz: t alone is naive; t + 'Z' is UTC; t + sign + tz is Malformed for len(tz) in (0, 1, 3), UTC for an all-zero offset, sign * ((a*3600 + b*60 + d)*10**6 + u) microseconds for a valid one, and an error_from_tz ValueError with no tzinfo for an out-of-range one; t + 'Z' + nonempty tz is Malformed; hour 24 becomes 0 with became_next_day only for 24:00[:00[.0]], otherwise error_from_components; parse errors of t propagate."
    source := "time.fromisoformat docs; _pydatetime.py:453-519", status := .proven
    prop := ``ParseIsoTimeForms, thm := some ``parseIsoTimeForms_proven },
  { id := "datetime-parse-hhmmssff-fraction", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_hh_mm_ss_ff", "_read_isoformat_component"]
    statement := "For all ASCII digits, HH:MM:SS or HHMMSS followed by '.' or ',' and a nonempty run of k ASCII digits parses to the first min(k, 6) digits times 10**(6 - min(k, 6)) microseconds, which pins every _FRACTION_CORRECTION entry."
    source := "time.fromisoformat docs (fractional seconds); _pydatetime.py:432-449", status := .proven
    prop := ``ParseHHMMSSFFFraction, thm := some ``parseHHMMSSFFFraction_proven },
  { id := "datetime-date-ctor-args", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__new__", "_check_date_fields", "C date_new", "C datetime_date", "C datetime_date_impl", "C new_date_ex", "C check_date_args", "C date_from_pickle"]
    statement := "date(*args) agrees between the twins for every positional argument list whose second argument is not None, whose ints (given or returned by __index__) fit a C int, and in which no __index__ raises: pickle state, int and __index__ fields, non-int fields, missing or extra arguments."
    source := "C/Python twins", status := .proven
    prop := ``DateNewArgs, thm := some ``dateNewArgs_proven
    notes := "A None second argument is on record as datetime-date-ctor-twins; ints beyond C int are gh-158778's class; a raising __index__ with a missing field is datetime-date-new-index-missing." },
  { id := "datetime-date-sub-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__sub__", "C date_subtract"]
    statement := "date - x agrees between the twins for every valid right operand: timedelta, date, datetime or another object."
    source := "C/Python twins; date docs (date - date, date - timedelta only)", status := .refuted
    prop := ``DateSubTwins, thm := some ``dateSubTwins_refuted
    bug := some "datetime-pydatetime-date-sub-datetime"
    notes := "date(2020, 1, 2) - datetime(2020, 1, 1): timedelta(days=1) in Python, TypeError in C." },
  { id := "datetime-date-sub-operand", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__sub__", "C date_subtract", "C add_date_timedelta"]
    statement := "For every valid date and every right operand other than a datetime, date - x agrees between the twins, and another object is NotImplemented in both."
    source := "C/Python twins", status := .proven
    prop := ``DateSubOperand, thm := some ``dateSubOperand_proven },
  { id := "datetime-fromordinal-range", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromordinal", "_ord2ymd", "C datetime_date_fromordinal_impl", "C ord_to_ymd"]
    statement := "date.fromordinal(n) raises ValueError in Python for every int n outside 1..date.max.toordinal(); C raises ValueError for such C ints and OverflowError beyond int; for C ints the twins agree."
    source := "date.fromordinal docs (ValueError unless 1 <= ordinal <= date.max.toordinal())", status := .proven
    prop := ``FromordinalRange, thm := some ``fromordinalRange_proven },
  { id := "datetime-date-fromtimestamp", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromtimestamp", "C date_fromtimestamp", "C datetime_date_fromtimestamp_impl"]
    statement := "For every clock and argument, date.fromtimestamp(None) raises TypeError in both twins without consulting the clock, and otherwise both return the checked localtime date of the same time_t."
    source := "date.fromtimestamp docs; C/Python twins", status := .proven
    prop := ``DateFromtimestamp, thm := some ``dateFromtimestamp_proven
    notes := "The clock (time(NULL), localtime(3) and the float-to-time_t path) is an abstract parameter: platform." },
  { id := "datetime-days-in-month", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_days_in_month", "C days_in_month", "C is_leap"]
    statement := "For 1 <= m <= 12, _days_in_month(y, m) is 31, 28 or 29 (Gregorian leap rule), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; it agrees with C days_in_month for 0 <= y < 2**31, is the step of _days_before_month, and the months sum to 365 or 366."
    source := "Gregorian calendar; C/Python twins", status := .proven
    prop := ``DaysInMonth, thm := some ``daysInMonth_proven },
  { id := "datetime-check-date-fields", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_date_fields", "C check_date_args"]
    statement := "For all ints y, m, d of at most 4300 digits, _check_date_fields and C check_date_args give the same result and message; for all ints it succeeds exactly for valid dates, returning the fields, and raises ValueError otherwise, the int/str digit-limit ValueError when the offending int (year, then month, then day) has more than 4300 digits."
    source := "date docs (ValueError out of range); C/Python twins", status := .proven
    prop := ``CheckDateFields, thm := some ``checkDateFields_proven },
  { id := "datetime-check-date-fields-index", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_date_fields", "date.__new__", "C check_date_args", "C datetime_date", "C PyLong_AsInt"]
    statement := "For all arguments, _check_date_fields equals C's clinic date() conversions plus check_date_args whenever every argument fits a C int; __index__ results are the fields, an exception of __index__ propagates unchanged in argument order, and a non-int __index__ result or a float is a TypeError."
    source := "operator.index docs; C/Python twins", status := .proven
    prop := ``CheckDateFieldsIndex, thm := some ``checkDateFieldsIndex_proven },
  { id := "datetime-date-new-index-missing", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__new__", "_check_date_fields", "C date_new", "C datetime_date"]
    statement := "date(a, b) where a.__index__ raises e and b is not None raises e in Python (day=None is reached after a's conversion) and TypeError for the missing day in C."
    source := "C/Python twins (the case DateNewArgs excludes)", status := .proven
    prop := ``DateNewIndexMissing, thm := some ``dateNewIndexMissing_proven },
  { id := "datetime-check-time-fields-index", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_time_fields", "time.__new__", "C check_time_args", "C datetime_time", "C time_new", "C PyLong_AsInt"]
    statement := "For all arguments, _check_time_fields on ints is the int-level check with fold returned as given; __index__ results are the fields; an exception of __index__ propagates unchanged in argument order; a non-int __index__ result is a TypeError; and time(h, m, s, us, fold=f) with fields that are ints or __index__ objects within a C int and an int fold within a C int is the same in both twins."
    source := "operator.index docs; C/Python twins", status := .proven
    prop := ``CheckTimeFieldsIndex, thm := some ``checkTimeFieldsIndex_proven },
  { id := "datetime-time-fold-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_time_fields", "time.__new__", "C datetime_time", "C PyLong_AsInt"]
    statement := "time(fold=x) agrees between the twins for every fold that fits a C int."
    source := "C/Python twins; time docs (fold in [0, 1])", status := .refuted
    prop := ``TimeFoldTwins, thm := some ``timeFoldTwins_refuted
    bug := some "datetime-pydatetime-fold-ordinal-no-index"
    notes := "time(fold=1.0): Python's fold not in (0, 1) accepts 1.0 (no _index); C's int converter raises TypeError." },
  { id := "datetime-datetime-fold-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_time_fields", "datetime.__new__", "C datetime_datetime", "C PyLong_AsInt"]
    statement := "datetime(2020, 1, 1, fold=x) agrees between the twins for every fold that fits a C int."
    source := "C/Python twins; datetime docs (fold in [0, 1])", status := .refuted
    prop := ``DatetimeFoldTwins, thm := some ``datetimeFoldTwins_refuted
    bug := some "datetime-pydatetime-fold-ordinal-no-index"
    notes := "datetime(2020, 1, 1, fold=1.0): accepted by Python, TypeError in C." },
  { id := "datetime-time-fold-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_time_fields", "time.__new__", "C datetime_time"]
    statement := "time(fold=x) for every float x succeeds in Python exactly when x == 0 or x == 1 (so -0.0 too) and is a TypeError in C; for an object whose __index__ returns n it is a ValueError in Python and C's time(fold=n)."
    source := "C/Python twins; time docs (fold)", status := .proven
    prop := ``TimeFoldArg, thm := some ``timeFoldArg_proven },
  { id := "datetime-fromordinal-index-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromordinal", "_ord2ymd", "C datetime_date_fromordinal", "C datetime_date_fromordinal_impl"]
    statement := "date.fromordinal(x) agrees between the twins for every argument that fits a C int."
    source := "C/Python twins", status := .refuted
    prop := ``FromordinalIndexTwins, thm := some ``fromordinalIndexTwins_refuted
    bug := some "datetime-pydatetime-fold-ordinal-no-index"
    notes := "date.fromordinal(obj) with obj.__index__() == 5: date(1, 1, 5) in C, TypeError from n -= 1 in Python." },
  { id := "datetime-fromordinal-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromordinal", "_ord2ymd", "C datetime_date_fromordinal", "C datetime_date_fromordinal_impl"]
    statement := "date.fromordinal(x) for every argument: an int is the int-level model in each twin; an object whose __index__ returns n is fromordinal(n) in C and a TypeError in Python; an exception of __index__ propagates in C; every argument without __index__ (None, str, bytes, any other object) is a TypeError in both; a float is a TypeError in C and runs _ord2ymd on floats in Python (date.fromordinal(0.1) is AssertionError, date.fromordinal(1.5) a TypeError from >>)."
    source := "C/Python twins", status := .proven
    prop := ``FromordinalArg, thm := some ``fromordinalArg_proven },
  { id := "datetime-check-time-fields", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_time_fields", "C check_time_args"]
    statement := "For all ints h, m, s, us of at most 4300 digits and every fold, _check_time_fields and C check_time_args give the same result and message; for all ints it succeeds exactly when every field is in range and fold is 0 or 1, and raises ValueError otherwise, the int/str digit-limit ValueError when the offending field has more than 4300 digits."
    source := "time docs; C/Python twins", status := .proven
    prop := ``CheckTimeFields, thm := some ``checkTimeFields_proven },
  { id := "datetime-check-tzinfo-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_check_tzinfo_arg", "C check_tzinfo_subclass"]
    statement := "For every argument, _check_tzinfo_arg and C check_tzinfo_subclass accept None and tzinfo instances and raise TypeError for anything else."
    source := "time/datetime docs; C/Python twins", status := .proven
    prop := ``TzinfoArg, thm := some ``tzinfoArg_proven },
  { id := "datetime-build-struct-time", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_build_struct_time", "C build_struct_time"]
    statement := "For every valid date and any ints hh, mm, ss, dstflag, _build_struct_time is (y, m, d, hh, mm, ss, weekday, yday, dstflag) with weekday in 0..6 and yday in 1..366, the tuple C build_struct_time passes to struct_time."
    source := "time.struct_time docs; C/Python twins", status := .proven
    prop := ``BuildStructTime, thm := some ``buildStructTime_proven },
  { id := "datetime-isocalendardate", pyFile := "Lib/_pydatetime.py"
    pyFns := ["IsoCalendarDate.__new__", "IsoCalendarDate.year", "IsoCalendarDate.week", "IsoCalendarDate.weekday", "IsoCalendarDate.__repr__", "C iso_calendar_date_repr", "C iso_calendar_date_year", "C iso_calendar_date_week", "C iso_calendar_date_weekday"]
    statement := "The named fields of IsoCalendarDate are its tuple items, and repr in C is repr in Python with the module prefix."
    source := "IsoCalendarDate docs", status := .proven
    prop := ``IsoCalendarDateFields, thm := some ``isoCalendarDateFields_proven
    notes := "The repr prefix differs by design: _pydatetime names the class without the module." },
  { id := "datetime-datetime-sub-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__sub__", "C datetime_subtract", "C delta_cmp", "C delta_subtract"]
    statement := "datetime - datetime agrees between the twins in value or exception class for every tzinfo."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeSubTwins, thm := some ``datetimeSubTwins_proven },
  { id := "datetime-datetime-add", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__add__", "C datetime_add", "C add_datetime_timedelta", "C normalize_datetime"]
    statement := "For every valid datetime d and timedelta t: if the sum is in range both twins return the same datetime at d + t, same tzinfo, fold=0; otherwise both raise OverflowError."
    source := "datetime docs; C/Python twins", status := .proven
    prop := ``DatetimeAddTimedelta, thm := some ``datetimeAddTimedelta_proven },
  { id := "datetime-datetime-sub-delta", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__sub__", "C datetime_subtract", "C add_datetime_timedelta", "C normalize_datetime"]
    statement := "For every valid datetime d and timedelta t: if the difference is in range both twins return the same datetime; otherwise both raise OverflowError."
    source := "datetime docs; C/Python twins", status := .proven
    prop := ``DatetimeSubTimedelta, thm := some ``datetimeSubTimedelta_proven },
  { id := "datetime-timezone-fromutc", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.fromutc", "C timezone_fromutc"]
    statement := "timezone.fromutc(dt) agrees between the twins for every valid dt, including the dt.tzinfo-is-not-self error."
    source := "C/Python twins", status := .proven
    prop := ``TimezoneFromutc, thm := some ``timezoneFromutc_proven },
  { id := "datetime-datetime-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__hash__", "C datetime_hash"]
    statement := "hash(datetime) uses the same key in both twins for every tzinfo: the UTC value when aware, the packed fields when naive."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeHashTwins, thm := some ``datetimeHashTwins_proven },
  { id := "datetime-datetime-timetuple", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.timetuple", "C datetime_timetuple"]
    statement := "datetime.timetuple() agrees between the twins for every tzinfo."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeTimetuple, thm := some ``datetimeTimetuple_proven },
  { id := "datetime-datetime-utctimetuple", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.utctimetuple", "C datetime_utctimetuple"]
    statement := "datetime.utctimetuple() agrees between the twins for every tzinfo, in value or exception class."
    source := "C/Python twins", status := .proven
    prop := ``DatetimeUtctimetuple, thm := some ``datetimeUtctimetuple_proven },
  { id := "datetime-datetime-compare", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__eq__", "datetime.__le__", "datetime.__lt__", "datetime.__ge__", "datetime.__gt__", "datetime._cmp", "_cmp", "C datetime_richcompare", "C diff_to_bool", "C flip_fold", "C get_flip_fold_offset", "C pep495_eq_exception"]
    statement := "datetime comparison agrees between the twins for every tzinfo whose utcoffset does not raise on the operands with fold flipped, including the PEP 495 exception to ==."
    source := "C/Python twins; PEP 495", status := .proven
    prop := ``DatetimeCompareTwins, thm := some ``datetimeCompareTwins_proven
    notes := "Python asks for the flipped offsets up front, C only when the operands are otherwise equal, so a method that raises only there is an exception in one twin." },
  { id := "datetime-wrap-scan-directives", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_wrap_strftime"]
    statement := "Step by step, for every object, tzinfo environment and remaining format, _wrap_strftime copies a non-% character, replaces %f by the six-digit microsecond, %z and %:z by _format_offset(utcoffset()) without and with ':' (empty for a date; exceptions propagate), %Z by tzname() with % doubled (empty for None or a date), keeps %:x, %% and every other directive, keeps a trailing % and drops a trailing %:, and for a year below 1000 with the normalization needed writes %Y, %G, %C, %F itself."
    source := "strftime docs (%f, %z, %:z, %Z); _pydatetime.py:227-292", status := .proven
    prop := ``WrapScanDirectives, thm := some ``wrapScanDirectives_proven },
  { id := "datetime-strftime-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_wrap_strftime", "C wrap_strftime"]
    statement := "For every format, both twins hand the same format to time.strftime."
    source := "C/Python twins", status := .refuted
    prop := ``StrftimeTwins, thm := some ``strftimeTwins_refuted
    bug := some "datetime-strftime-bare-colon"
    notes := "A bare %: at the end of the format is dropped by Python and kept by C; '%:%Z' also differs. Still on main." },
  { id := "datetime-astimezone-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "C datetime_datetime_astimezone_impl"]
    statement := "astimezone agrees between the twins for every tzinfo and valid datetime."
    source := "C/Python twins", status := .refuted
    prop := ``AstimezoneTwins, thm := some ``astimezoneTwins_refuted
    bug := some "datetime-pydatetime-astimezone-unchecked-offset"
    notes := "_pydatetime does not check mytz.utcoffset(self), and calls it before the 'tz is mytz' shortcut." },
  { id := "datetime-time-pickle-ctor-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__new__", "C time_new"]
    statement := "The pickle form time(state, tzinfo) takes the same second argument in both twins."
    source := "C/Python twins", status := .refuted
    prop := ``TimePickleCtorTwins, thm := some ``timePickleCtorTwins_refuted
    bug := some "datetime-time-pickle-falsy-tzinfo"
    notes := "Python's `minute or None` accepts any falsy object as tzinfo." },
  { id := "datetime-mktime-fixed", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._mktime", "C local_to_seconds"]
    statement := "In a zone with a fixed offset, local seconds t are POSIX seconds t - offset, for either fold."
    source := "datetime.timestamp docs; invariant", status := .proven
    prop := ``MktimeFixedOffset, thm := some ``mktimeFixedOffset_proven },
  { id := "datetime-utc-to-seconds", pyFile := "Lib/_pydatetime.py"
    pyFns := ["C utc_to_seconds", "C ymd_to_ord"]
    statement := "utc_to_seconds is the ordinal times 86400 plus the time of day for a valid date, and raises ValueError for a year out of range."
    source := "invariant", status := .proven
    prop := ``UtcToSeconds, thm := some ``utcToSeconds_proven },
  { id := "datetime-packed-accessors", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.year", "date.month", "date.day", "time.hour", "time.minute", "time.second", "time.microsecond", "datetime.hour", "datetime.minute", "datetime.second", "datetime.microsecond", "C date_year", "C time_hour", "C time_minute", "C py_time_second", "C time_microsecond", "C datetime_hour", "C datetime_minute", "C datetime_second", "C datetime_microsecond", "C set_date_fields"]
    statement := "For every valid object, each C accessor reads back from the packed bytes the field the Python class keeps as an attribute."
    source := "C/Python twins", status := .proven
    prop := ``PackedAccessors, thm := some ``packedAccessors_proven },
  { id := "datetime-format-via-strftime", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.__format__", "time.__format__", "C datetime_date___format___impl", "C datetime_time___format___impl"]
    statement := "format(x, '') is str(x) and format(x, f) is x.strftime(f) for nonempty f, for date and time, in both twins."
    source := "date.__format__ docs", status := .proven
    prop := ``FormatViaStrftime, thm := some ``formatViaStrftime_proven },
  { id := "datetime-sanitize-isoformat", pyFile := "Lib/_pydatetime.py"
    pyFns := ["C _sanitize_isoformat_str"]
    statement := "Short strings fail, a string with no surrogate at positions 7, 8 or 10 comes back unchanged, and a surrogate at 7 becomes T."
    source := "code comment (:5922-5926)", status := .proven
    prop := ``SanitizeIsoformat, thm := some ``sanitizeIsoformat_proven },
  { id := "strptime-julian-weekday", pyFile := "Lib/_strptime.py"
    pyFns := ["_calc_julian_from_U_or_W"]
    statement := "The day of the year computed from a week number falls on the requested weekday, for weeks counted from Monday or Sunday, including week 0."
    source := "time.strptime %U/%W docs; invariant", status := .proven
    prop := ``CalcJulianWeekday, thm := some ``calcJulianWeekday_proven },
  { id := "strptime-seqtore-sorted", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.__seqToRE"]
    statement := "__seqToRE keeps every alternative and sorts them longest first, so a name that is a prefix of another cannot shadow it."
    source := "code comment; invariant", status := .proven
    prop := ``SeqToRESorted, thm := some ``seqToRESorted_proven },
  { id := "strptime-compile-errors", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.compile"]
    statement := "TimeRE.compile(format) in every world: an exception of pattern(format) is the outcome, so a bad directive is a KeyError here and not a ValueError; otherwise the outcome is that of re.compile for the pattern and re.IGNORECASE, whatever it is, such as re.PatternError (no ValueError) for a format that has a group twice ('%d %d %Y'). Nothing else happens."
    source := "_strptime.py:502-504", status := .proven
    prop := ``CompileBody, thm := some ``compileBody_proven
    notes := "StrptimeWhole.lean, StrptimePatSpec.lean, StrptimeCoreSpec.lean, StrptimeWrong.lean. What leaves the file (_getlang, time.tzname and time.daylight, LocaleTime(), the truth of the argument, warnings.warn, re.compile, the match) is any function of the state that can raise and change anything. The re engine is a parameter. pattern is strptime-pattern-exact. An earlier version of this entry said that a bad format gives only ValueError, which is false in CPython: gh-48680 (closed) is about the PatternError. Wrong functions refuted: no flag, every exception made a ValueError, the format compiled as it is, compiled twice." },
  { id := "strptime-methods", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime", "_strptime_datetime_date", "_strptime_datetime_time", "_strptime_datetime_datetime", "_parse_tz", "C datetime_time_strptime_impl", "C datetime_datetime_strptime_impl"]
    statement := "When datetime.strptime succeeds, date.strptime gives its date and time.strptime its time and tzinfo, for the same match."
    source := "method vs equivalent method", status := .proven
    prop := ``StrptimeMethods, thm := some ``strptimeMethods_proven },
  { id := "datetime-strptime-wrappers", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.strptime", "time.strptime", "datetime.strptime"]
    statement := "When datetime.strptime succeeds, date.strptime gives its date and time.strptime its time and tzinfo, for the same match."
    source := "method vs equivalent method", status := .proven
    prop := ``StrptimeMethods, thm := some ``strptimeMethods_proven },
  { id := "datetime-date-isoformat-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.isoformat", "date.fromisoformat", "datetime.fromisoformat", "_parse_isoformat_date", "_read_isoformat_component", "_find_isoformat_datetime_separator", "_is_ascii_digit", "C date_isoformat", "C datetime_date_fromisoformat_impl", "C datetime_datetime_fromisoformat_impl", "C tzinfo_from_isoformat_results", "C parse_isoformat_date", "C _find_isoformat_datetime_separator"]
    statement := "For every date d, date.fromisoformat(d.isoformat()) == d and datetime.fromisoformat(d.isoformat()) == datetime(d.year, d.month, d.day), in both twins."
    source := "date.fromisoformat docs (\"the output of date.isoformat()\" is accepted)", status := .proven
    prop := ``DateIsoformatRoundtrip, thm := some ``dateIsoformatRoundtrip_proven },
  { id := "datetime-date-fromiso-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisoformat", "C datetime_date_fromisoformat_impl", "C parse_isoformat_date"]
    statement := "For every string s, C and Python date.fromisoformat(s) return the same date or both raise the same exception class."
    source := "C/Python twins", status := .refuted
    prop := ``DateFromisoTwins, thm := some ``dateFromisoTwins_refuted
    bug := some "datetime-date-fromisoformat-ignores-trailing-chars"
    notes := "Witness '20040509\\u0660': C measures UTF-8 bytes and ignores what follows the day, Python refuses non-ASCII text. The 3.14.7 witness '2020-+1-01' is gone: _read_isoformat_component (gh-152205) demands digits." },
  { id := "datetime-time-fromiso-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.fromisoformat", "_parse_hh_mm_ss_ff", "_parse_isoformat_time", "C datetime_time_fromisoformat_impl", "C parse_hh_mm_ss_ff", "C parse_isoformat_time"]
    statement := "For every string s, C and Python time.fromisoformat(s) return the same time or both raise the same exception class."
    source := "C/Python twins", status := .refuted
    prop := ``TimeFromisoTwins, thm := some ``timeFromisoTwins_refuted
    bug := some "datetime-c-fromisoformat-fraction-without-decimal-mark"
    notes := "C reads digits after HHMMSS as a fraction with no '.' or ','. Another witness on 3.15.2: stray text before an offset ('12:30x+05:00', gh-158501, fixed on main)." },
  { id := "datetime-datetime-fromiso-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromisoformat", "_parse_isoformat_time", "C datetime_datetime_fromisoformat_impl", "C parse_isoformat_time"]
    statement := "For every string s, C and Python datetime.fromisoformat(s) return the same datetime or both raise the same exception class."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeFromisoTwins, thm := some ``datetimeFromisoTwins_refuted
    bug := some "datetime-c-fromisoformat-nul-after-z"
    notes := "Witness '2020-01-01T12:00Z\\x00junk' (still on main). On 3.15.2 an embedded NUL also ends the time in other positions ('...T12\\x00')." },
  { id := "datetime-datetime-fromiso-bare-separator", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromisoformat", "_find_isoformat_datetime_separator"]
    statement := "For every date d and character c, datetime.fromisoformat(d.isoformat() + c) raises ValueError in both twins (a separator needs a time after it)."
    source := "datetime.fromisoformat docs (any valid ISO 8601 format); C behaviour", status := .refuted
    prop := ``DatetimeFromisoBareSeparator, thm := some ``datetimeFromisoBareSeparator_refuted
    bug := some "datetime-pydatetime-fromisoformat-trailing-separator" },
  { id := "datetime-datetime-fromiso-midnight-valid-date", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromisoformat", "C datetime_datetime_fromisoformat_impl"]
    statement := "For every string D, if datetime.fromisoformat(D + 'T24:00') returns a value then datetime.fromisoformat(D) does too, in both twins."
    source := "datetime.fromisoformat docs (24:00 is midnight at the end of the day)", status := .refuted
    prop := ``DatetimeFromisoMidnightNeedsValidDate, thm := some ``datetimeFromisoMidnightNeedsValidDate_refuted
    bug := some "datetime-fromisoformat-midnight-day-zero" },
  { id := "datetime-date-fromiso-ten-chars", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.fromisoformat", "_parse_isoformat_date", "C parse_isoformat_date"]
    statement := "If date.fromisoformat(s) succeeds for a 10-character s then s[4] == '-' (only YYYY-MM-DD and YYYY-Www-D have 10 characters), in both twins."
    source := "date.fromisoformat docs (any valid ISO 8601 format)", status := .refuted
    prop := ``DateFromisoTenChars, thm := some ``dateFromisoTenChars_refuted
    bug := some "datetime-date-fromisoformat-ignores-trailing-chars" },
  { id := "datetime-read-isoformat-component", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_read_isoformat_component"]
    statement := "_read_isoformat_component(s, n) returns the value of n ASCII digits and, for an ASCII s, raises ValueError for any other length, the empty string and any non-digit."
    source := "code comment (:359-360); the C parser it matches", status := .proven
    prop := ``ReadIsoComponentExact, thm := some ``readIsoComponentExact_proven
    notes := "ASCII is the function's precondition: str.isdigit takes non-ASCII digits, so ('١٢', 2) returns 12. Both callers check isascii() first." },
  { id := "datetime-fromiso-offset-range", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.fromisoformat", "_parse_isoformat_time", "_parse_hh_mm_ss_ff", "_check_time_fields", "C datetime_time_fromisoformat_impl", "C parse_isoformat_time", "C parse_hh_mm_ss_ff", "C check_time_args", "C tzinfo_from_isoformat_results"]
    statement := "For every two-digit HH and MM, time.fromisoformat('12:00±HH:MM') in both twins raises the ValueError naming the hour above 23 or the minute above 59, and otherwise has an offset of exactly that many microseconds."
    source := "C/Python twins; datetime.fromisoformat docs", status := .proven
    prop := ``FromisoOffsetRange, thm := some ``fromisoOffsetRange_proven
    notes := "New in 3.15: 3.14.7 took '+05:60' as +06:00. An offset that fails to parse differs in the message only: C checks the fields it read first, so '+99x' names the hour where Python says Invalid isoformat string." },
  { id := "strptime-abbreviations", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.__init__"]
    statement := "In every locale whose formats translate, %D and %F are the regexes of %m/%d/%y and %Y-%m-%d."
    source := "strftime docs (%D, %F are those formats)", status := .proven
    prop := ``TimeREAbbreviations, thm := some ``timeREAbbreviations_proven },
  { id := "strptime-end-check", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime"]
    statement := "After the match, with found.end() within the string: a full match goes on, and otherwise _strptime raises ValueError, never an IndexError from rest[0], blaming a missing colon exactly when %:z matched and the rest does not start with one."
    source := "no internal error leaking", status := .proven
    prop := ``StrptimeEndCheckExact, thm := some ``strptimeEndCheckExact_proven },
  { id := "strptime-z-colon", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime"]
    statement := "%z and %:z read the same text the same way, and a group that did not take part leaves the state unchanged."
    source := "method vs equivalent method", status := .proven
    prop := ``StrptimeZColon, thm := some ``strptimeZColon_proven },
  { id := "strptime-day-needs-year", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.pattern", "TimeRE.__init__", "TimeRE.compile"]
    statement := "TimeRE.pattern raises 'may not be used without a year directive' only for a format whose translation captures no year."
    source := "strptime docs (\"%d without a year now raises ValueError\"); the error message", status := .refuted
    prop := ``StrptimeDayNeedsYear, thm := some ``strptimeDayNeedsYear_refuted
    bug := some "datetime-strptime-oy-day-without-year"
    notes := "Witness '%d/%m/%Oy' with LC_alt_digits None: %Oy fills group y but does not set year_in_format. Needs a locale with alt digits or no ALT_DIGITS; in the C locale %Oy is empty and the error is right." },
  { id := "datetime-time-isoformat-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.isoformat", "time.fromisoformat", "_parse_isoformat_time", "_parse_hh_mm_ss_ff", "_format_time", "_format_offset", "C datetime_time_fromisoformat_impl", "C parse_isoformat_time", "C parse_hh_mm_ss_ff"]
    statement := "time.fromisoformat(t.isoformat()) == t for every time, naive or with any offset in range, in both twins."
    source := "time.fromisoformat docs", status := .open
    prop := ``TimeIsoformatRoundtrip
    notes := "Needs the digit lemmas of IsoRoundtrip carried through _parse_hh_mm_ss_ff and the sign and fraction branches of the offset, for both parsers. No counterexample in 40000 random round trips." },
  { id := "datetime-datetime-isoformat-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.isoformat", "datetime.fromisoformat", "_find_isoformat_datetime_separator", "C datetime_datetime_isoformat_impl", "C datetime_datetime_fromisoformat_impl"]
    statement := "datetime.fromisoformat(d.isoformat()) == d for every datetime, in both twins."
    source := "datetime.fromisoformat docs", status := .open
    prop := ``DatetimeIsoformatRoundtrip
    notes := "Needs datetime-time-isoformat-roundtrip and the separator search on a well-formed string." },
  { id := "datetime-datetime-eq-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["C datetime_hash", "C datetime_richcompare"]
    statement := "Equal datetime objects have equal hashes, for every tzinfo."
    source := "__hash__ contract", status := .open
    prop := ``DatetimeEqHash
    notes := "Needs a case split on the PEP 495 path: equal offsets with fold flipped, then the UTC keys of datetimes equal across zones." },
  { id := "datetime-strftime-twins-narrow", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_wrap_strftime", "C wrap_strftime", "C make_freplacement", "C make_somezreplacement", "C make_Zreplacement", "C format_utcoffset"]
    statement := "Without a bare %:, and with the century normalization not in play, both twins hand the same format to time.strftime."
    source := "C/Python twins", status := .open
    prop := ``StrftimeTwinsNoBareColon
    notes := "Needs an induction relating the list scan of _wrap_strftime to the index loop of wrap_strftime." },
  { id := "datetime-time-compare-whole-minutes", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time._cmp", "time.__eq__", "time.__le__", "time.__lt__", "time.__ge__", "time.__gt__", "_cmp", "C time_richcompare", "C diff_to_bool"]
    statement := "With whole-minute offsets, time comparison agrees between the twins for every operator: the same tzinfo, equal offsets of different tzinfos, naive against aware (== False, != True, ordering TypeError in both), and different offsets compared in UTC."
    source := "C/Python twins (narrows datetime-time-compare-twins)", status := .proven
    prop := ``TimeCompareWholeMinutes, thm := some ``timeCompareWholeMinutes_proven },
  { id := "datetime-astimezone-to-timezone", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "timezone.fromutc", "C datetime_datetime_astimezone_impl", "C timezone_fromutc"]
    statement := "astimezone to a timezone agrees between the twins when utcoffset(self) is a timedelta in range."
    source := "C/Python twins", status := .proven
    prop := ``AstimezoneToTimezone, thm := some ``astimezoneToTimezone_proven },
  { id := "datetime-tzinfo-fromutc", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.fromutc", "C tzinfo_fromutc"]
    statement := "tzinfo.fromutc agrees between the twins for a subclass whose dst() is constant."
    source := "tzinfo.fromutc docs; C/Python twins", status := .open
    prop := ``TzinfoFromutcFixedDst
    notes := "Both add dst in two steps; the intermediate overflow cases need care." },
  { id := "datetime-timedelta-str-repr", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__str__", "timedelta.__repr__", "C delta_str", "C delta_repr"]
    statement := "For every timedelta, str(t) ('[D day[s], ]H:MM:SS[.ffffff]') and repr(t) of the base class are the same text in both twins."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaStrRepr, thm := some ``timedeltaStrRepr_proven },
  { id := "datetime-timedelta-repr-cls", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__repr__", "_get_class_module", "C delta_repr"]
    statement := "repr(t) agrees between the twins for timedelta and for every subclass whose __qualname__ is its __name__ and whose module is not named datetime, and for the base class it is datetime.timedelta(...) with the nonzero fields."
    source := "C/Python twins (gh-107773)", status := .proven
    prop := ``TimedeltaReprCls, thm := some ``timedeltaReprCls_proven },
  { id := "datetime-timedelta-repr-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__repr__", "_get_class_module", "C delta_repr"]
    statement := "repr(t) agrees between the twins for every timedelta subclass."
    source := "C/Python twins (gh-107773)", status := .refuted
    prop := ``TimedeltaReprTwins, thm := some ``timedeltaReprTwins_refuted
    bug := some "datetime-repr-qualname-vs-tp-name"
    notes := "class Outer: class TSub(timedelta): repr(Outer.TSub(1)) is Outer.TSub(days=1) in Python, TSub(days=1) in C." },
  { id := "datetime-zoneinfo-rule-date-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C calendarrule_year_to_timestamp", "C dayrule_year_to_timestamp", "C ymd_to_ord", "C is_leap_year", "_CalendarOffset.year_to_epoch", "_CalendarOffset._ymd2ord", "_DayOffset.year_to_epoch", "_post_epoch_days_before_year"]
    statement := "For every rule either TZ parser can build (Mm.w.d, Jn or n with a time of at most 167 hours) and every datetime year, C and Python compute the same local transition timestamp."
    source := "C/Python twins", status := .proven
    prop := ``Zone.RuleDateTwins, thm := some ``Zone.ruleDateTwins_proven
    notes := "C int8_t/uint8_t/uint16_t locals and int64 sums are shown not to wrap for these fields." },
  { id := "datetime-zoneinfo-calendar-rule-meaning", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["_CalendarOffset.year_to_epoch", "_CalendarOffset._ymd2ord", "_post_epoch_days_before_year"]
    statement := "Mm.w.d/time is time on the d-th weekday (0 = Sunday) of week w of month m, week 5 meaning the last such weekday, in every datetime year."
    source := "POSIX TZ (IEEE Std 1003.1 8.3); RFC 9636 3.3.1", status := .proven
    prop := ``Zone.CalendarRuleMeaning, thm := some ``Zone.calendarRuleMeaning_proven
    notes := "C gives the same timestamp by datetime-zoneinfo-rule-date-twins." },
  { id := "datetime-zoneinfo-julian-rule-meaning", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["_DayOffset.year_to_epoch", "_post_epoch_days_before_year"]
    statement := "Jn/time is the n-th day of a year without February 29 (March 1 is J60 in every year)."
    source := "POSIX TZ (IEEE Std 1003.1 8.3)", status := .proven
    prop := ``Zone.JulianRuleMeaning, thm := some ``Zone.julianRuleMeaning_proven
    notes := "The 3.15 change from d >= 59 to d >= 60 is what makes this hold." },
  { id := "datetime-zoneinfo-zero-based-rule", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["_DayOffset.year_to_epoch", "C dayrule_year_to_timestamp"]
    statement := "The zero-based rule n/time is n days after January 1, in both twins."
    source := "POSIX TZ (IEEE Std 1003.1 8.3: zero-based Julian day)", status := .refuted
    prop := ``Zone.ZeroBasedRuleMeaning, thm := some ``Zone.zeroBasedRuleMeaning_refuted
    bug := some "datetime-zoneinfo-zero-based-day"
    notes := "Both start from December 31; duplicate of gh-159712." },
  { id := "datetime-zoneinfo-dstoff-twins", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo._utcoff_to_dstoff", "C utcoff_to_dstoff"]
    statement := "For every tuple _common.load_data can return, C and Python give every type the same dst() offset."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.DstoffTwins, thm := some ``Zone.dstoffTwins_refuted
    bug := some "datetime-zoneinfo-isdst-sum"
    notes := "An isdst byte 0xff makes sum(isdsts) undercount the DST types." },
  { id := "datetime-zoneinfo-dstoff-twins-flags", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C load_timedelta", "C utcoff_to_dstoff", "ZoneInfo._utcoff_to_dstoff"]
    statement := "With isdst flags 0 or 1, C and Python give every type the same dst() offset."
    source := "C/Python twins; no silent wraparound", status := .refuted
    prop := ``Zone.DstoffTwinsFlags, thm := some ``Zone.dstoffTwinsFlags_refuted
    bug := some "datetime-zoneinfo-dstoff-int-narrowing"
    notes := "load_timedelta passes a long to the int parameter of Delta_FromDelta." },
  { id := "datetime-zoneinfo-dstoff-twins-narrow", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo._utcoff_to_dstoff", "C utcoff_to_dstoff", "C load_timedelta"]
    statement := "With isdst flags 0 or 1 and type offsets below 2**30, C and Python give every type the same dst() offset."
    source := "C/Python twins (narrows datetime-zoneinfo-dstoff-twins-flags)", status := .proven
    prop := ``Zone.DstoffTwinsNarrow, thm := some ``Zone.dstoffTwinsNarrow_proven
    notes := "Python breaks when its DST count is reached and C runs on; the proof shows the remaining C steps change nothing and the 3600 fallbacks agree." },
  { id := "datetime-zoneinfo-ts-to-local-twins", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo._ts_to_local", "C ts_to_local"]
    statement := "C and Python compute the same wall-clock transition times for both folds."
    source := "C/Python twins; no silent wraparound", status := .refuted
    prop := ``Zone.TsToLocalTwins, thm := some ``Zone.tsToLocalTwins_refuted
    bug := some "datetime-zoneinfo-transition-int64-wrap" },
  { id := "datetime-zoneinfo-ts-to-local-narrow", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo._ts_to_local", "C ts_to_local"]
    statement := "When no transition time plus type offset leaves int64_t, C and Python compute the same wall-clock transition times."
    source := "C/Python twins (narrows datetime-zoneinfo-ts-to-local-twins)", status := .proven
    prop := ``Zone.TsToLocalTwinsNarrow, thm := some ``Zone.tsToLocalTwinsNarrow_proven },
  { id := "datetime-zoneinfo-load-data-valueerror", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_data", "_TZifHeader.from_file"]
    statement := "_common.load_data, which both twins call, raises only ValueError (or UnicodeDecodeError) on data that is not a valid TZif file."
    source := "ZoneInfo.from_file docs (ValueError for an invalid TZif file)", status := .refuted
    prop := ``Zone.LoadDataValueError, thm := some ``Zone.loadDataValueError_refuted
    bug := some "datetime-zoneinfo-load-data-not-valueerror"
    notes := "A short header raises struct.error; a footer without its leading newline raises AssertionError." },
  { id := "datetime-zoneinfo-load-data-shape", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_data", "_TZifHeader.from_file", "_TZifHeader.__init__"]
    statement := "On success _common.load_data returns lists of matching lengths whose transition indices name types and whose values fit their struct formats."
    source := "invariant (C load_data relies on it)", status := .proven
    prop := ``Zone.LoadDataShape, thm := some ``Zone.loadDataShape_proven
    notes := "Through the staged readTrans/readTypesStage/readFooter mirror of _common.py:32-132: unpack counts, the max(trans_idx) check and the per-type abbreviation reads." },
  { id := "datetime-zoneinfo-load-data-no-assertion", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_data", "_TZifHeader.from_file"]
    statement := "_common.load_data reports a malformed file with an exception, never with a failed assert (which python -O removes)."
    source := "invariant (no internal error leaking); ZoneInfo.from_file docs", status := .refuted
    prop := ``Zone.LoadDataNoAssertion, thm := some ``Zone.loadDataNoAssertion_refuted
    bug := some "datetime-zoneinfo-load-data-not-valueerror"
    notes := "A complete version 2 file whose footer lacks its leading newline fails the assert at _common.py:123." },
  { id := "datetime-zoneinfo-tzpath-validate-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["_validate_tzfile_path"]
    statement := "For every str or bytes key, _validate_tzfile_path refuses a key starting with / as absolute, then a key whose normpath has another length as not normalized, then raises join's TypeError for bytes, and accepts a str key exactly when normpath(join('_/', normpath(key))) starts with '_/', refusing it otherwise; each ValueError ends with f'{key}' (repr for bytes)."
    source := "_tzpath.py:92-112; ZoneInfo docs (keys are normalized relative paths)", status := .proven
    prop := ``Zone.Tzpath.ValidateExact, thm := some ``Zone.Tzpath.validateExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Witnesses (decide +kernel, each run on 3.15.2): 'a/../b', 'a/', '' not normalized; '.', '..', '../a' outside TZPATH; '/a' absolute; 'a\\b', 'a\\x00b', '\\ud800', '...' accepted; b'/a' (repr in the message), b'a' (TypeError). Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): no length check ('a/../b' accepted), startswith('_') for startswith(_base) ('.' accepted), no absolute check ('/a' gets the subdirectory message), no normpath after join ('../a' accepted)." },
  { id := "datetime-zoneinfo-tzpath-find-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["find_tzfile"]
    statement := "find_tzfile(key) raises what _validate_tzfile_path raises, and otherwise returns the first os.path.join(p, key), for p in TZPATH in order, that os.path.isfile accepts, or None."
    source := "_tzpath.py:78-86 (docstring: the path to a TZif file from a key)", status := .proven
    prop := ``Zone.Tzpath.FindExact, thm := some ``Zone.Tzpath.findExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): last match returned (tree/UTC vs tree2/UTC), exists for isfile (a directory key found), no validation ('../tree2/UTC' found)." },
  { id := "datetime-zoneinfo-tzpath-invalid-msg-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["_get_invalid_paths_message"]
    statement := "_get_invalid_paths_message is the header followed by a newline and four spaces before each relative path in order, or by one newline and four spaces when no path is relative."
    source := "_tzpath.py:66-75", status := .proven
    prop := ``Zone.Tzpath.InvalidMsgExact, thm := some ``Zone.Tzpath.invalidMsgExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): two-space indent, every path listed ('/a' too), no leading prefix ('...paths:b')." },
  { id := "datetime-zoneinfo-tzpath-parse-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["_parse_python_tzpath"]
    statement := "_parse_python_tzpath gives () without warning for None or ''; otherwise env_var.split(':') unchanged without warning when every part is absolute, and when some part is relative exactly one warnings.warn('Invalid paths specified in PYTHONTZPATH environment variable. ' + the invalid-paths message, InvalidTZPathWarning, stacklevel) then the absolute parts in order, or the exception warn raised."
    source := "_tzpath.py:43-63; zoneinfo docs (InvalidTZPathWarning)", status := .proven
    prop := ``Zone.Tzpath.ParseExact, thm := some ``Zone.Tzpath.parseExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Witness: '/a::b' warns once naming '' and 'b' (decide +kernel; same on 3.15.2). Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): no warning, stacklevel + 1, unfiltered result ('/a::b' gives ['/a', '', 'b']), 'is None' for 'not' ('' warns)." },
  { id := "datetime-zoneinfo-tzpath-reset-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["_reset_tzpath"]
    statement := "_reset_tzpath(to, stacklevel): None reads PYTHONTZPATH when set (even ''), else sysconfig's TZPATH or its exception, through _parse_python_tzpath with this stacklevel; a str or bytes raises TypeError('tzpaths must be a list or tuple, not <type>: <repr>') or repr's exception; otherwise no warning and, in order, iter's exception, the first element whose os.fspath raises, the iteration's exception, TypeError if an element converted to bytes, ValueError with the invalid-paths message if one is relative, else TZPATH becomes the converted strs; TZPATH is unchanged on any exception."
    source := "_tzpath.py:5-32; zoneinfo.reset_tzpath docs", status := .proven
    prop := ``Zone.Tzpath.ResetExact, thm := some ``Zone.Tzpath.resetExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): bytes iterated (b'/x' gives fspath's TypeError), relative paths accepted, empty PYTHONTZPATH falling back to sysconfig, absolute check before the str check ([... b'/b'] gives ValueError)." },
  { id := "datetime-zoneinfo-tzpath-reset-public-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["reset_tzpath"]
    statement := "reset_tzpath(to) behaves as _reset_tzpath(to) with stacklevel 4 (ResetSpec at 4): its InvalidTZPathWarning names reset_tzpath's caller."
    source := "_tzpath.py:35-40; zoneinfo.reset_tzpath docs", status := .proven
    prop := ``Zone.Tzpath.ResetPublicExact, thm := some ``Zone.Tzpath.resetPublicExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): stacklevel 5, stacklevel 3, the argument ignored (reset_tzpath(['/q']) keeps the default TZPATH)." },
  { id := "datetime-zoneinfo-available-timezones-exact", pyFile := "Lib/zoneinfo/_tzpath.py"
    pyFns := ["available_timezones"]
    statement := "available_timezones() propagates an exception of the tzdata stage that is not an ImportError or FileNotFoundError; else the first TZPATH root whose walk or relpath raises gives that exception; else it returns a set holding exactly the names other than posixrules and localtime that are a non-empty stripped line of tzdata's zones file (if opened; lines before a caught exception count) or the non-empty relpath key of a file os.walk lists under an existing root (right/ and posix/ pruned only at the top) whose first four bytes are b'TZif'."
    source := "_tzpath.py:118-185; zoneinfo.available_timezones docs", status := .proven
    prop := ``Zone.Tzpath.AvailableExact, thm := some ``Zone.Tzpath.availableExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Proof: fileLoop/tripleLoop/scanRoot equal mapM of the candidates then a set fold (skipping keys already present changes no membership), roots fold with first-error order, erase on a list without repeats. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): right/posix pruned at every level (Europe/right/X lost), posixrules kept, only ImportError caught (FileNotFoundError from files() escapes), zones lines only rstripped of newline." },
  { id := "datetime-zoneinfo-load-tzdata-exact", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_tzdata"]
    statement := "load_tzdata(key) calls resources.files(package), joinpath(resource), is_dir() and open('rb') in order for package 'tzdata.zoneinfo' plus the '/'-components but the last joined by '.', and resource the last component; it returns the opened file, raises ZoneInfoNotFoundError('No time zone found with key <key>') for a directory or for an exception of those calls that is an ImportError, FileNotFoundError, UnicodeEncodeError or IsADirectoryError (or a subclass), and lets any other exception through."
    source := "_common.py:4-29", status := .proven
    prop := ``Zone.Tzpath.LoadExact, thm := some ``Zone.Tzpath.loadExact_proven
    notes := "Environment (ZoneTzpath.lean), every part an arbitrary function: os.stat of a path (Fs.stat, none for the OSError/ValueError that exists/isfile catch), os.path.islink, os.scandir with entry.is_dir() (an OSError swallowed by os.walk, anything else propagating), open(p,'rb').read(4) (none for any Exception), the tzdata resource calls (files, joinpath, open, the lines iteration yields, the exception that ends it, close in __exit__), os.environ.get('PYTHONTZPATH'), sysconfig.get_config_var('TZPATH') (None, a str, or an exception) and warnings.warn (records the call; returns or raises). posixpath is the TextLibs model (isabs, join, C normpath, relpath); os.walk is mirrored top-down with fuel. Text is code points, exceptions carry their MRO and args[0]. Scope: exact str/bytes keys and paths, no audit hooks, Windows (ntpath) not modelled. Difftest datetime_zoneinfo_diff.py zi_tz_* (private copies of _tzpath.py/_common.py; random keys with NUL, lone surrogates, '..', '.', backslash, empty, long; a temporary tree per case as TZPATH with TZif and other files, directories, symlinks to files, directories, nowhere and themselves, non-UTF-8 names; real os.environ; patched importlib.resources.files, sysconfig, warnings.warn): seeds 1, 2, 3 x 17000, 17000/17000 each. Witnesses: package/resource of 'America/Argentina/Buenos_Aires', 'UTC', 'a/', '' (decide +kernel). Observed, stated, not filed: with tzdata installed a key holding NUL passes _validate_tzfile_path and open() raises ValueError('embedded null byte'), which load_tzdata does not catch, so ZoneInfo('a\\x00b') raises ValueError there and ZoneInfoNotFoundError without tzdata. Wrong functions rejected on 3.15.2 (mutated copy in a subprocess with a timeout, temporary TZPATH tree and tzdata package): package including the last component ('UTC' not found), UnicodeEncodeError not caught ('\\ud800' escapes), message without the key, is_dir check and IsADirectoryError dropped ('America' raises IsADirectoryError)." },
  { id := "datetime-zoneinfo-tzstr-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C parse_tz_str", "C parse_abbr", "C parse_tz_delta", "C parse_transition_time", "C parse_digits", "C build_tzrule", "_parse_tz_str"]
    statement := "C and Python accept the same TZ footers with the same rule and refuse the same ones with ValueError."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.TzStrTwins, thm := some ``Zone.tzStrTwins_refuted
    bug := some "datetime-zoneinfo-footer-nul"
    notes := "C stops at an embedded NUL (PyBytes_AsString)." },
  { id := "datetime-zoneinfo-tzstr-twins-nonul", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C parse_tz_str", "C parse_abbr", "C parse_tz_delta", "C parse_transition_rule", "C parse_transition_time", "C parse_digits", "C calendarrule_new", "C dayrule_new", "C build_tzrule", "_parse_tz_str", "_parse_dst_start_end", "_parse_transition_time", "_parse_tz_delta", "_CalendarOffset.__init__", "_DayOffset.__init__", "_TZStr.__init__"]
    statement := "For footers without a NUL byte, C and Python accept the same TZ strings with the same rule and refuse the same ones."
    source := "C/Python twins (narrows datetime-zoneinfo-tzstr-twins)", status := .proven
    prop := ``Zone.TzStrTwinsNoNul, thm := some ``Zone.tzStrTwinsNoNul_proven
    notes := "Component-wise: each C pointer walk (parse_abbr, parse_tz_delta, parse_transition_rule, parse_transition_time) is shown equal to the matching regex group; ASCII decomposition and comma/slash tail locality carry it across components. 3.15 already fixed three regex/C differences (gh-152212, gh-152246, gh-152248)." },
  { id := "datetime-zoneinfo-load-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C load_data", "ZoneInfo._load_file", "C build_ttinfo", "C ttinfo_eq", "_ttinfo.__eq__", "_ttinfo.__init__"]
    statement := "From the same well-formed tuple with isdst flags 0 or 1, type offsets below 2**30, no int64_t overflow in transition plus offset and a footer without NUL (the refuted cases), and some non-DST type or a first transition to type 0 (outside textlibs-zoneinfo-before-first-transition), _load_file and C load_data build corresponding zones or both raise."
    source := "C/Python twins (narrows the dstoff, ts_to_local, tzstr and before-first-transition refutations)", status := .proven
    prop := ``Zone.LoadTwins, thm := some ``Zone.loadTwins_proven
    notes := "Composes datetime-zoneinfo-dstoff-twins-narrow, -ts-to-local-narrow and -tzstr-twins-nonul with the per-transition ttinfo list, ttinfo_before and the fixed-offset flag. The before-first-transition hypothesis is exactly the complement of the textlibs refutation." },
  { id := "datetime-zoneinfo-ttinfo-eq", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C ttinfo_eq", "_ttinfo.__eq__"]
    statement := "On two _ttinfo objects, C ttinfo_eq gives 1 and _ttinfo.__eq__ True exactly when utcoff, dstoff and tzname are all equal (else 0 and False); over arbitrary field comparisons both compare utcoff, then dstoff, then tzname, stopping at the same field, so an error, False or True comes out of the same comparison."
    source := "C/Python twins", status := .proven
    prop := ``Zone.TtinfoEq, thm := some ``Zone.ttinfoEq_proven
    notes := "Each twin has its own mirror (ttinfoEqWithC over RichCompareBool results with the rv < 1 exits, ttinfoEqWithPy as the and-chain); C load_data's fixed_offset and _load_file's _fixed_offset use them, so datetime-zoneinfo-load-twins rests on both specs." },
  { id := "datetime-zoneinfo-lookup-twins", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo._find_trans", "ZoneInfo._get_local_timestamp", "_TZStr._get_trans_info", "_TZStr.transitions", "C get_local_timestamp", "C find_ttinfo", "C _bisect", "C find_tzrule_ttinfo", "C tzrule_transitions"]
    statement := "For corresponding zones, C find_ttinfo and Python _find_trans pick the same ttinfo for None and for every plain datetime (type(dt) is datetime, both folds), through the bisect over local transitions and the rule after the last one."
    source := "C/Python twins", status := .proven
    prop := ``Zone.LookupTwins, thm := some ``Zone.lookupTwins_proven
    notes := "Plain datetime objects only: subclasses are datetime-zoneinfo-lookup-twins-instances (refuted), a non-datetime argument is datetime-zoneinfo-find-ttinfo-defined. The zones correspond by hypothesis, which datetime-zoneinfo-load-twins establishes." },
  { id := "datetime-zoneinfo-lookup-twins-instances", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C get_local_timestamp", "C find_ttinfo", "ZoneInfo._get_local_timestamp", "ZoneInfo._find_trans"]
    statement := "For corresponding zones, C find_ttinfo and Python _find_trans pick the same ttinfo for every datetime instance, subclasses included."
    source := "C/Python twins; no silent wraparound", status := .refuted
    prop := ``Zone.LookupTwinsInstances, thm := some ``Zone.lookupTwinsInstances_refuted
    bug := some "datetime-zoneinfo-subclass-lookup"
    notes := "For a subclass C calls toordinal() and narrows it with PyLong_AsLong into int ord (Modules/_zoneinfo.c:2301-2307); toordinal() + 2**32 gives +00:00 in C and +07:00 in Python." },
  { id := "datetime-zoneinfo-lookup-methods", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_utcoffset_impl", "C zoneinfo_ZoneInfo_dst_impl", "C zoneinfo_ZoneInfo_tzname_impl", "ZoneInfo.utcoffset", "ZoneInfo.dst", "ZoneInfo.tzname"]
    statement := "For corresponding zones, utcoffset(), dst() and tzname() return the same values in both twins for None and every plain datetime (type(dt) is datetime)."
    source := "C/Python twins", status := .proven
    prop := ``Zone.LookupMethodsTwins, thm := some ``Zone.lookupMethodsTwins_proven },
  { id := "datetime-zoneinfo-find-ttinfo-defined", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C find_ttinfo", "C get_local_timestamp"]
    statement := "C find_ttinfo never reads memory it does not own: every argument whose toordinal(), hour, minute and second it can read gets a defined result."
    source := "invariant (no crash)", status := .refuted
    prop := ``Zone.FindTtinfoDefined, thm := some ``Zone.findTtinfoDefined_refuted
    bug := some "datetime-zoneinfo-non-datetime-crash"
    notes := "Duplicate of gh-125318 and gh-111306; segfaults on 3.15.2 and main." },
  { id := "datetime-zoneinfo-fromutc-twins", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo.fromutc", "C zoneinfo_fromutc", "C find_tzrule_ttinfo_fromutc", "_TZStr._get_trans_info_fromutc"]
    statement := "For corresponding zones and every datetime, C and Python fromutc add the same offset and set the same fold."
    source := "C/Python twins; tzinfo.fromutc contract", status := .refuted
    prop := ``Zone.FromutcTwins, thm := some ``Zone.fromutcTwins_refuted
    bug := some "datetime-zoneinfo-fromutc-fold-last-transition"
    notes := "Python misses the fold of the last explicit transition; duplicate of gh-159707." },
  { id := "datetime-zoneinfo-fromutc-twins-notrans", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo.fromutc", "C zoneinfo_fromutc", "C find_tzrule_ttinfo_fromutc", "_TZStr._get_trans_info_fromutc"]
    statement := "For corresponding zones without explicit transitions, C and Python fromutc add the same offset and set the same fold."
    source := "C/Python twins (narrows datetime-zoneinfo-fromutc-twins)", status := .proven
    prop := ``Zone.FromutcTwinsNoTrans, thm := some ``Zone.fromutcTwinsNoTrans_proven },
  { id := "datetime-zoneinfo-fromutc-twins-static", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo.fromutc", "C zoneinfo_fromutc"]
    statement := "For corresponding zones whose rule after the last transition is a fixed offset, C and Python fromutc add the same offset and set the same fold for every plain datetime."
    source := "C/Python twins; tzinfo.fromutc contract (result consistent with utcoffset)", status := .refuted
    prop := ``Zone.FromutcTwinsStatic, thm := some ``Zone.fromutcTwinsStatic_refuted
    bug := some "datetime-zoneinfo-fromutc-static-footer"
    notes := "With two or more transitions, Python takes self._ttinfos[idx - 2 : idx] (_zoneinfo.py:144-145) after the last transition and adds that transition's offset instead of the footer's; C adds the footer's." },
  { id := "datetime-zoneinfo-fromutc-twins-sorted", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo.fromutc", "C zoneinfo_fromutc", "C _bisect", "ZoneInfo._get_local_timestamp", "C get_local_timestamp"]
    statement := "For corresponding zones with ascending transitions (RFC 9636 3.2), TZif-sized offsets and transition times within 2**62, C and Python fromutc add the same offset and set the same fold for every plain datetime not after the last transition, or after it when the rule there is the last transition's own ttinfo."
    source := "C/Python twins (narrows datetime-zoneinfo-fromutc-twins and -fromutc-twins-static)", status := .proven
    prop := ``Zone.FromutcTwinsSorted, thm := some ``Zone.fromutcTwinsSorted_proven
    notes := "Three exclusions, each refuted: after the last transition with a TZ rule (datetime-zoneinfo-fromutc-twins, fold of the last transition) or with a different fixed footer offset (datetime-zoneinfo-fromutc-twins-static), and transition times beyond 2**62, where C's int64_t difference at :712 can wrap (datetime-zoneinfo-fromutc-twins-wide)." },
  { id := "datetime-zoneinfo-fromutc-twins-wide", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_fromutc", "C _bisect", "ZoneInfo.fromutc"]
    statement := "datetime-zoneinfo-fromutc-twins-sorted with transition times anywhere in the int64_t range a TZif v2+ file can hold, instead of within 2**62."
    source := "C/Python twins; no silent wraparound", status := .refuted
    prop := ``Zone.FromutcTwinsSortedWide, thm := some ``Zone.fromutcTwinsSortedWide_refuted
    bug := some "datetime-zoneinfo-transition-int64-wrap"
    notes := "Transitions [-2**63, 2**60] (all +00:00), 2000-01-01 00:00 UTC: timestamp - trans_list_utc[idx - 1] (Modules/_zoneinfo.c:712) wraps negative, so C sets fold=1; Python gives fold=0." },
  { id := "datetime-zoneinfo-fromutc-twins-instances", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_fromutc", "C get_local_timestamp", "ZoneInfo.fromutc", "ZoneInfo._get_local_timestamp"]
    statement := "For corresponding zones, C and Python fromutc agree for every datetime instance whose tzinfo is the zone, subclasses included."
    source := "C/Python twins; no silent wraparound", status := .refuted
    prop := ``Zone.FromutcTwinsInstances, thm := some ``Zone.fromutcTwinsInstances_refuted
    bug := some "datetime-zoneinfo-subclass-lookup"
    notes := "The same narrowed toordinal(): fromutc of 2021-01-01 adds +00:00 in C and +07:00 in Python." },
  { id := "datetime-zoneinfo-cache-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_impl", "C zone_from_strong_cache", "C find_in_strong_cache", "C move_strong_cache_node_to_front", "C remove_from_strong_cache", "C update_strong_cache", "C strong_cache_node_new", "C strong_cache_free", "C strong_cache_node_free", "C eject_from_strong_cache", "C clear_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "ZoneInfo.__new__", "ZoneInfo.clear_cache"]
    statement := "For every run of ZoneInfo(key), clear_cache and instance-collection steps on the base class ZoneInfo, with keys whose equality cannot raise or re-enter and that have no finalizers, both twins keep the same keys in the same recency order in the strong cache, never more than 8, and fail the same calls (a call fails only when loading the key fails)."
    source := "C/Python twins; _strong_cache_size", status := .proven
    prop := ``Zone.CacheTwins, thm := some ``Zone.cacheTwins_proven
    notes := "The abstract model; datetime-zoneinfo-cache-twins-fallible carries it to the mirrors with fallible keys. Scope limits, each refuted outside: subclasses (datetime-zoneinfo-cache-twins-subclass), a key __eq__ that re-enters (datetime-zoneinfo-strong-lookup-defined) or raises (datetime-zoneinfo-cache-err-twins), key finalizers during clear_cache (datetime-zoneinfo-clear-cache-defined)." },
  { id := "datetime-zoneinfo-cache-twins-fallible", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_impl", "C zone_from_strong_cache", "C find_in_strong_cache", "C update_strong_cache", "C eject_from_strong_cache", "C clear_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "C get_weak_cache", "ZoneInfo.__new__", "ZoneInfo.clear_cache"]
    statement := "On the base class, for keys whose == is identity and whose hash() does not raise, every run of ZoneInfo(key), clear_cache(), clear_cache(only_keys=...) with an iterator that may raise after any prefix, and instance collections gives the same outcome in both twins (the same instance, the same exception) and the same strong-cache entries in recency order, never more than 8."
    source := "C/Python twins; _strong_cache_size", status := .proven
    prop := ``Zone.CacheTwinsFallible, thm := some ``Zone.cacheTwinsFallible_proven
    notes := "The mirrors (ZoneCacheErr.lean) make the real lookups: C compares the key with every node through PyObject_RichCompareBool, the weak cache and Python's OrderedDict hash then compare equal-hash stored keys; get/setdefault/pop and the rv < 0 returns are fallible. With identity keys each step equals the abstract step of ZoneCache.lean, so the proof reuses CacheTwins. Value-equal distinct key objects (two equal str objects) are not covered by this statement." },
  { id := "datetime-zoneinfo-cache-twins-equiv", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_impl", "C zone_from_strong_cache", "C find_in_strong_cache", "C update_strong_cache", "C eject_from_strong_cache", "C clear_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "ZoneInfo.__new__", "ZoneInfo.clear_cache"]
    statement := "On the base class, for keys whose == compares a value and never raises and whose hash() is a function of that value (separate str objects with equal text are equal keys), every run of ZoneInfo(key), clear_cache(), clear_cache(only_keys=...) with an iterator that may raise after any prefix, and instance collections gives the same outcome in both twins (the same instance, the same exception), and the strong caches hold the same key values with the same instances in recency order, never more than 8."
    source := "C/Python twins; _strong_cache_size", status := .proven
    prop := ``Zone.CacheTwinsEquiv, thm := some ``Zone.cacheTwinsEquiv_proven
    notes := "A strong-cache hit for an equal but distinct key is the main case: C keeps the first key object and moves the node to the front, Python's OrderedDict pop then __setitem__ stores the latest key object; the proof relates both to ZoneCache.lean over values, each value naming its current instance. A lookup that ignored a True __eq__ would leave two C nodes for one value and break the strong-cache conjunct. Raising (datetime-zoneinfo-cache-err-twins) and re-entering (datetime-zoneinfo-strong-lookup-defined) comparisons are refuted." },
  { id := "datetime-zoneinfo-sub-cache-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C get_weak_cache", "C zoneinfo_init_subclass", "C new_weak_cache", "C zoneinfo_ZoneInfo_impl", "C zone_from_strong_cache", "C update_strong_cache", "C eject_from_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "ZoneInfo.__init_subclass__", "ZoneInfo.__new__", "ZoneInfo.clear_cache"]
    statement := "After class Sub(ZoneInfo), while the instances stay referenced, every run of Sub(key), Sub.clear_cache() and Sub.clear_cache(only_keys=...) gives the same results and leaves the same weak cache in both twins, for keys whose __hash__ and __eq__ do not raise."
    source := "C/Python twins", status := .proven
    prop := ``Zone.SubCacheTwins, thm := some ``Zone.subCacheTwins_proven
    notes := "C get_weak_cache's subclass branch returns the _weak_cache attribute zoneinfo_init_subclass stored (:299-301); a version returning a fresh dictionary would lose the cached instance and fail. Collections are excluded: once unreferenced, C's subclass instance dies and Python's strong cache keeps it (datetime-zoneinfo-cache-twins-subclass, -cache-err-subclass)." },
  { id := "datetime-zoneinfo-weak-cache-type", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_impl", "C get_weak_cache", "ZoneInfo.__new__"]
    statement := "For a fresh subclass, Sub(key) behaves the same in both twins on every run that does not delete Sub._weak_cache, replacing it included."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.WeakCacheTypeTwins, thm := some ``Zone.weakCacheTypeTwins_refuted
    bug := some "datetime-zoneinfo-get-weak-cache-fallback"
    notes := "Sub._weak_cache = {'a': 1}; Sub('a'): C's PyObject_TypeCheck (:352-358) raises RuntimeError, Python returns 1." },
  { id := "datetime-zoneinfo-clear-keys-breaks", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_clear_cache_impl", "C eject_from_strong_cache", "C strong_cache_node_free", "ZoneInfo.clear_cache"]
    statement := "In clear_cache(only_keys=[k, *rest]) on the base class, with any set of zones the caller has released, each failure on k stops the loop with that exception and the state at that point, whatever rest is: C's failed eject leaves both caches as they were; C's failed weak pop keeps the eject done, including the weak entry the freed node's zone lost if the caller had released it; Python's failed weak pop changes nothing, its failed strong pop keeps the weak pop done."
    source := "CPython source (loop exits at Modules/_zoneinfo.c:542-544, :552-553; exception propagation in _zoneinfo.py:97-99)", status := .proven
    prop := ``Zone.ClearKeysBreaks, thm := some ``Zone.clearKeysBreaks_proven
    notes := "Restated after the third review: the eject's strong_cache_node_free can drop a released zone's last reference, whose KeyedRef callback removes its weak entry before the pop (freeCb); the pop then runs on that weak cache, and can succeed where it used to be said to fail. A loop that went on to the next key after either failure would depend on rest." },
  { id := "datetime-zoneinfo-clear-keys-stop", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_clear_cache_impl", "C eject_from_strong_cache", "C find_in_strong_cache", "C strong_cache_node_free", "ZoneInfo.clear_cache"]
    statement := "On the base class, while the weak cache holds a zone the caller still references, clear_cache(only_keys=[k, *rest]) with a k whose __hash__ raises (and whose __eq__ does not) raises that exception in both twins and processes no later key: Python changes nothing; C has at most ejected the strong node equal to k and, if the caller had released that node's zone, dropped its weak entry, whatever rest and the iterator are."
    source := "C/Python twins", status := .proven
    prop := ``Zone.ClearKeysStop, thm := some ``Zone.clearKeysStop_proven
    notes := "Restated after the third review measured the earlier hypothesis (a weak entry under a key not equal to k) false: with a non-transitive __eq__ that entry can be the freed zone's own. A referenced zone survives every callback, so the weak cache stays non-empty and dict.pop hashes. Without one, C carries on: datetime-zoneinfo-cache-twins-released. Measured on 3.15.2: with u = ZoneInfo('UTC') held and 'k' released, only_keys=[NoHash('k'), 'UTC'] raises TypeError in both and ZoneInfo('UTC') is u afterwards." },
  { id := "datetime-zoneinfo-cache-twins-released", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_clear_cache_impl", "C eject_from_strong_cache", "C strong_cache_node_free", "ZoneInfo.clear_cache"]
    statement := "On the base class, the twins give the same outcomes on every run in which the caller may let go of zones the strong cache still holds."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.CacheTwinsReleased, thm := some ``Zone.cacheTwinsReleased_refuted
    bug := some "datetime-zoneinfo-cache-eq-raises"
    notes := "z = ZoneInfo('k'); del z; clear_cache(only_keys=[NoHash('k'), 'UTC']): C's eject frees the node, the zone is collected and its KeyedRef callback empties the weak cache, dict.pop returns without hashing, and C clears the later keys and returns None; Python raises TypeError. Measured on 3.15.2." },
  { id := "datetime-zoneinfo-cache-err-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_impl", "C zone_from_strong_cache", "C find_in_strong_cache", "C eject_from_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "ZoneInfo.__new__", "ZoneInfo.clear_cache"]
    statement := "On the base class, ZoneInfo(key) and clear_cache give the same outcomes in both twins for every run, whatever the keys' __hash__ and __eq__ do."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.CacheErrTwins, thm := some ``Zone.cacheErrTwins_refuted
    bug := some "datetime-zoneinfo-cache-eq-raises"
    notes := "ZoneInfo(0), clear_cache(only_keys=[1]), ZoneInfo(1) with a key 1 whose __eq__ raises: C compares it with node 0 (rv < 0 at :2442-2444, returned at :320-321 and as eject's -1 at :2475-2477) and raises twice; Python's dicts never compare keys of different hash." },
  { id := "datetime-zoneinfo-cache-err-subclass", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C eject_from_strong_cache", "C zoneinfo_ZoneInfo_clear_cache_impl", "C get_weak_cache", "C zone_from_strong_cache", "C update_strong_cache", "C zoneinfo_ZoneInfo_impl", "ZoneInfo.clear_cache", "ZoneInfo.__new__"]
    statement := "For a fresh subclass, Sub(key), clear_cache and instance collections give the same outcomes in both twins for every run, whatever the keys' __hash__ and __eq__ do."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.CacheErrTwinsSub, thm := some ``Zone.cacheErrTwinsSub_refuted
    bug := some "datetime-zoneinfo-subclass-strong-cache"
    notes := "Sub(0), its instance collected, then Sub.clear_cache(only_keys=[1]) with a same-hash key whose __eq__ raises: Python's subclass strong cache kept key 0 in the weak cache, so pop compares and raises; C's subclass branch of eject_from_strong_cache (:2463-2465) returns 0 and the weak entry is gone." },
  { id := "datetime-zoneinfo-weak-cache-attr", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C get_weak_cache", "C zoneinfo_ZoneInfo_impl", "ZoneInfo.__new__"]
    statement := "For a fresh subclass, Sub(key) behaves the same in both twins on every run, del Sub._weak_cache included."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.WeakCacheAttrTwins, thm := some ``Zone.weakCacheAttrTwins_refuted
    bug := some "datetime-zoneinfo-get-weak-cache-fallback"
    notes := "After del Sub._weak_cache, C's PyObject_GetAttrString(type, \"_weak_cache\") (:299-301) raises AttributeError; Python's cls._weak_cache finds ZoneInfo._weak_cache." },
  { id := "datetime-zoneinfo-init-subclass-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_init_subclass", "ZoneInfo.__init_subclass__"]
    statement := "With sys.modules['weakref'] the module _zoneinfo.py imported, class S(ZoneInfo, **kw) succeeds or fails alike in both twins."
    source := "C/Python twins; data model (__init_subclass__ receives the class keywords)", status := .refuted
    prop := ``Zone.InitSubclassTwins, thm := some ``Zone.initSubclassTwins_refuted
    bug := some "datetime-zoneinfo-init-subclass"
    notes := "class S(ZoneInfo, foo=1): C ignores the keyword (METH_VARARGS | METH_KEYWORDS, :2654-2656), Python's __init_subclass__(cls) raises TypeError." },
  { id := "datetime-zoneinfo-init-subclass-weakref", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C new_weak_cache", "C zoneinfo_init_subclass", "ZoneInfo.__init_subclass__"]
    statement := "Without class keywords, the twins create a subclass alike whatever sys.modules['weakref'] is at that point."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.InitSubclassWeakref, thm := some ``Zone.initSubclassWeakref_refuted
    bug := some "datetime-zoneinfo-init-subclass"
    notes := "new_weak_cache imports weakref at call time (PyImport_ImportModuleAttrString, :2595-2596); Python uses the weakref it bound at import. A replaced module without WeakValueDictionary makes C raise AttributeError." },
  { id := "datetime-zoneinfo-init-subclass-same-module", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C new_weak_cache", "C zoneinfo_init_subclass", "ZoneInfo.__init_subclass__"]
    statement := "Without class keywords and with sys.modules['weakref'] the module _zoneinfo.py imported, both twins read WeakValueDictionary from it and call it: the same outcome when the attribute is missing, when the call raises, and on success (a fresh subclass state)."
    source := "C/Python twins (narrows datetime-zoneinfo-init-subclass-twins and -weakref)", status := .proven
    prop := ``Zone.InitSubclassSameModule, thm := some ``Zone.initSubclassSameModule_proven },
  { id := "datetime-zoneinfo-cache-twins-subclass", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_init_subclass", "C new_weak_cache", "C get_weak_cache", "C zone_from_strong_cache", "C update_strong_cache", "C zoneinfo_ZoneInfo_impl", "ZoneInfo.__init_subclass__", "ZoneInfo.__new__"]
    statement := "For a subclass of ZoneInfo, after __init_subclass__ runs (through new_weak_cache), every run of Sub(key) calls leaves the same keys in the strong cache in both twins."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.CacheTwinsSubclass, thm := some ``Zone.cacheTwinsSubclass_refuted
    bug := some "datetime-zoneinfo-subclass-strong-cache"
    notes := "Python gives each subclass its own strong cache (_zoneinfo.py:36-38); C has none for subclasses (Modules/_zoneinfo.c:2520-2522, :2547-2549), so in C Sub(key) is Sub(key) only while a reference is held." },
  { id := "datetime-zoneinfo-clear-cache-defined", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C clear_strong_cache", "C strong_cache_free", "C strong_cache_node_free", "C zoneinfo_ZoneInfo_clear_cache_impl"]
    statement := "ZoneInfo.clear_cache() never reads or frees C memory twice, whatever the cached keys' finalizers do."
    source := "invariant (no crash)", status := .refuted
    prop := ``Zone.ClearCacheDefined, thm := some ``Zone.clearCacheDefined_refuted
    bug := some "datetime-zoneinfo-clear-cache-reentrant-free"
    notes := "strong_cache_free runs key destructors before state->ZONEINFO_STRONG_CACHE is reset (:2588-2589); a finalizer that constructs a ZoneInfo walks freed nodes." },
  { id := "datetime-zoneinfo-strong-lookup-defined", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C find_in_strong_cache", "C zone_from_strong_cache"]
    statement := "Looking a key up in the C strong cache never reads freed memory, whatever the keys' __eq__ does."
    source := "invariant (no crash)", status := .refuted
    prop := ``Zone.StrongLookupDefined, thm := some ``Zone.strongLookupDefined_refuted
    bug := some "datetime-zoneinfo-strong-cache-eq-reentry"
    notes := "Duplicate of gh-142782: an __eq__ that calls ZoneInfo.clear_cache() frees the node find_in_strong_cache reads next." },
  { id := "datetime-zoneinfo-new-instance-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_new_instance", "ZoneInfo._new_instance", "ZoneInfo._find_tzfile"]
    statement := "For every key, TZPATH search, load_tzdata, open, io file object and class that does not override _find_tzfile or _load_file, C zoneinfo_new_instance and Python _new_instance build corresponding instances (same class and key, data related as the load twins relate it) or raise the same exception, including the exceptions of close()/__exit__ after a failed or successful load."
    source := "Modules/_zoneinfo.c:227-290; Lib/zoneinfo/_zoneinfo.py:65-79, :226-227", status := .proven
    prop := ``Zone.Inst.NewInstanceTwins, thm := some ``Zone.Inst.newInstanceTwins_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. C: find_tzfile captured at import, load_tzdata looked up at call, io.open captured, close() once on success, a close error in cleanup replacing the load error; Python: obj._find_tzfile, open/load_tzdata, with-statement (IoFile hypothesis: __exit__ is close() and returns False, a type invariant of io objects). Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): _new_instance: module find_tzfile for obj._find_tzfile (a subclass override ignored), no with-statement (file left open), key not stored; C: a _find_tzfile override called, _tzpath.find_tzfile read at call, the file left open (each differs from the C build). Not in the difftest (C's import-time captures); the mutants run instead." },
  { id := "datetime-zoneinfo-new-instance-hooks", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_new_instance", "ZoneInfo._new_instance", "ZoneInfo._find_tzfile"]
    statement := "C and Python construction agree for every class, including subclasses that override _find_tzfile."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.NewInstanceHooks, thm := some ``Zone.Inst.newInstanceHooks_refuted
    bug := some "datetime-zoneinfo-find-tzfile-hook"
    notes := "Witness (decide +kernel): a subclass whose _find_tzfile returns a path where C finds nothing: C raises ZoneInfoNotFoundError, Python loads. Run on 3.15.2 (override returning None: C loads 'UTC', Python ZoneInfoNotFoundError)." },
  { id := "datetime-zoneinfo-no-cache-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_no_cache_impl", "ZoneInfo.no_cache", "C zoneinfo_new_instance", "ZoneInfo._new_instance", "ZoneInfo._find_tzfile"]
    statement := "C and Python no_cache correspond as new-instance-twins and mark the zone uncached: source SOURCE_NOCACHE in C, _from_cache False in Python."
    source := "Modules/_zoneinfo.c:480-491; Lib/zoneinfo/_zoneinfo.py:58-63", status := .proven
    prop := ``Zone.Inst.NoCacheTwins, thm := some ``Zone.Inst.noCacheTwins_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): no_cache through cls(key) (returns the cached zone), _from_cache True, the flag not set (__reduce__ raises); C: the cached zone returned, a True/bool flag, a missing flag (C gives ('k', 0)). Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-from-file-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_from_file_impl", "ZoneInfo.from_file"]
    statement := "C and Python from_file raise the same exception or store the same repr of the file, whatever the file object."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.FromFileTwins, thm := some ``Zone.Inst.fromFileTwins_refuted
    bug := some "datetime-zoneinfo-repr-str-twins"
    notes := "Witness (decide +kernel): a file whose repr shows whether it was read: C stores the repr before reading (Modules/_zoneinfo.c:446, :452), Python after (Lib/zoneinfo/_zoneinfo.py:86-87). On 3.15.2 'F@0' vs 'F@114'." },
  { id := "datetime-zoneinfo-from-file-narrow", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo_from_file_impl", "ZoneInfo.from_file"]
    statement := "For every file object whose repr reading does not change: when repr succeeds both twins raise the same exception or build corresponding file zones storing that repr (key, class, SOURCE_FILE / file-based, no _from_cache) and leave the file in the same state; when repr raises, C raises it without reading and Python raises the reading's or processing's exception if any, else the repr's."
    source := "Modules/_zoneinfo.c:434-466; Lib/zoneinfo/_zoneinfo.py:81-92", status := .proven
    prop := ``Zone.Inst.FromFileNarrow, thm := some ``Zone.Inst.fromFileNarrow_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): repr before load (C order), pickling not disabled (obj.__reduce__ not set), key dropped; C: repr after load, key dropped, pickling allowed. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-repr-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_repr", "ZoneInfo.__repr__"]
    statement := "repr() of a zone is the same in C and Python for every class, key and stored file repr."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.ReprTwins, thm := some ``Zone.Inst.reprTwins_refuted
    bug := some "datetime-zoneinfo-repr-str-twins"
    notes := "Witness (decide +kernel): repr(ZoneInfo('UTC')) is zoneinfo.ZoneInfo(key='UTC') in C (%T, fully qualified) and ZoneInfo(key='UTC') in Python (__name__); same on 3.15.2." },
  { id := "datetime-zoneinfo-repr-narrow", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_repr", "ZoneInfo.__repr__"]
    statement := "For every class and key: C repr is <fully qualified name>(key=<repr(key)>) or <fully qualified name>.from_file(<file repr>) (or the AttributeError('__module__') of a class without __module__, or repr(key)'s exception), and C and Python agree whenever the fully qualified name is __name__ and every str formatted is an exact str."
    source := "Modules/_zoneinfo.c:765-774; Lib/zoneinfo/_zoneinfo.py:203-207; Objects/typeobject.c:1694-1724", status := .proven
    prop := ``Zone.Inst.ReprNarrow, thm := some ``Zone.Inst.reprNarrow_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): __qualname__ for __name__, key formatted by str, file repr repr'd; C: __name__ (Python's; C prints f.<locals>.L), key by str, file repr repr'd. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-str-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_str", "ZoneInfo.__str__", "C zoneinfo_repr", "ZoneInfo.__repr__"]
    statement := "str() of a zone gives the same result in C and Python."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.StrTwins, thm := some ``Zone.Inst.strTwins_refuted
    bug := some "datetime-zoneinfo-repr-str-twins"
    notes := "Witness (decide +kernel): from_file(f, key=5): C TypeError('zoneinfo.ZoneInfo.__str__() must return a str, not int'), Python '5'; same on 3.15.2." },
  { id := "datetime-zoneinfo-str-narrow", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_str", "ZoneInfo.__str__", "C zoneinfo_repr", "ZoneInfo.__repr__"]
    statement := "For every key: an exact str key is returned itself by both twins; a None key gives each twin's repr; C returns any other key object, which PyObject_Str accepts exactly when it is a str (a subclass instance unformatted) and otherwise raises TypeError('<zone type>.__str__() must return a str, not <key type>')."
    source := "Modules/_zoneinfo.c:776-784; Objects/object.c:800-841; Lib/zoneinfo/_zoneinfo.py:197-201", status := .proven
    prop := ``Zone.Inst.StrNarrow, thm := some ``Zone.Inst.strNarrow_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): the key returned itself (C's), str(key) for format (a str subclass's __str__ for its __format__), the file repr for None; C: format(key) (Python's; C raises TypeError for key 5), str(key), the file repr for None. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-str-whole", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["ZoneInfo.__str__"]
    statement := "For every key object, every str() of an exact int and every outcome of repr(self), ZoneInfo.__str__ (pure Python) gives: key None: repr(self) (its text or exception); an exact str: the key object itself; an exact int n: str(n) (its text or the digit-limit ValueError); another object whose class's __format__ is object.__format__ or a built-in one that formats '' as str(self) (an unoverridden str/int/float subclass): __str__'s exception, the text of its str result, or TypeError('<key type>.__str__() must return a str, not <result type>'); any other __format__: its exception, the text of its str result, or TypeError('<key type>.__format__() must return a str, not <result type>')."
    source := "Lib/zoneinfo/_zoneinfo.py:197-201; Python/bytecodes.c:5883-5897; Objects/abstract.c:853-909; Objects/typeobject.c:8501-8513; Objects/unicode_formatter.c:1778-1808; Objects/object.c:801-841", status := .proven
    prop := ``Zone.Inst.StrWhole, thm := some ``Zone.Inst.strWhole_proven
    notes := "Model lean/PyLean/Datetime/ZoneInstStr.lean: strPy (ZoneInst.lean, the body) over objOps, whose format is formatSimple, the mirror of f\"{self._key}\" (dis on 3.15.2: LOAD_ATTR _key, FORMAT_SIMPLE) through PyObject_Format, the __format__ the key's class has, and PyObject_Str with its result check. The key is a fallible object: its class's __format__ and __str__ may raise or return non-str objects. StrSpec states each case's result without the model. Wrong functions rejected in Lean (decide +kernel witnesses) and on 3.15.2 (the pure-Python class with __str__ replaced): the key returned unformatted (C's; key 5), str(key) for format(key) (SF('x') with __format__ returning 'FMT'), f-string for a None key ('None' for repr(self)), the __format__ result unchecked (an object whose __format__ returns 7 must raise TypeError('SN.__format__() must return a str, not int')); the real __str__ gives every expected result. Scope: a str result is described by its text (a subclass instance is returned as it is); __format__ is always found (object defines it; a lookup error or __format__ = None is a raising call); str() of an exact int is a parameter (int.__repr__ with the digit limit); repr is the builtin. Non-str keys reach _key through from_file(f, key=k); no_cache(k) takes str subclass keys whose text names a zone. Difftest datetime_zoneinfo_diff.py zi_inst_str (None, exact str, exact int keys including 10**4300 and -(10**4300) at the 4300-digit limit; generated classes over object/str/int with __module__ m, __main__, builtins or a.b, __format__ inherited or returning str, str subclass, int/None/self/list/bytes, raising or set to None, and __str__ likewise; from_file and no_cache zones): seeds 11, 12, 13 x 17000, 17000/17000 each (712, 659, 632 str cases)." },
  { id := "datetime-zoneinfo-reduce-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_reduce", "ZoneInfo.__reduce__", "ZoneInfo._file_reduce"]
    statement := "For corresponding zones, __reduce__ raises the same exception or gives (_unpickle, (key, from_cache)) with equal flags in C and Python."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.ReduceTwins, thm := some ``Zone.Inst.reduceTwins_refuted
    bug := some "datetime-zoneinfo-repr-str-twins"
    notes := "Witness (decide +kernel): a from_file zone: C PicklingError('Cannot pickle a ZoneInfo file from a file stream.'), Python '...file created from a file stream.'; same on 3.15.2, where the flag is also int 1 in C and True in Python." },
  { id := "datetime-zoneinfo-reduce-narrow", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_reduce", "ZoneInfo.__reduce__", "ZoneInfo._file_reduce"]
    statement := "For corresponding zones: a from_file zone raises PicklingError in both twins (each with its own message) or the import's exception; any other gives each twin's _unpickle (or the lookup's exception), the key, and the flag, an int 1/0 in C where Python has True/False."
    source := "Modules/_zoneinfo.c:798-826; Lib/zoneinfo/_zoneinfo.py:209-217", status := .proven
    prop := ``Zone.Inst.ReduceNarrow, thm := some ``Zone.Inst.reduceNarrow_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): __reduce__: (cls, (key,)), int flag (C's), always True; _file_reduce: C's message, TypeError, pickling by key; C: a bool flag, (cls, (key,)), Python's message. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-unpickle-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo__unpickle_impl", "ZoneInfo._unpickle"]
    statement := "_unpickle(key, from_cache) takes the cached constructor in C exactly when Python does, for every int from_cache."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.UnpickleTwins, thm := some ``Zone.Inst.unpickleTwins_refuted
    bug := some "datetime-zoneinfo-repr-str-twins"
    notes := "Witness (decide +kernel): from_cache 256: C's unsigned_char(bitwise=True) keeps the low byte 0 and builds an uncached zone (after a DeprecationWarning), Python's if 256: calls cls(key); same on 3.15.2." },
  { id := "datetime-zoneinfo-unpickle-narrow", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_ZoneInfo__unpickle_impl", "ZoneInfo._unpickle"]
    statement := "_unpickle takes the same branch in both twins for every int from -128 to 255 and every bool (the cached constructor exactly for a nonzero value); C converts through __index__ and keeps the low byte with a DeprecationWarning outside that range, Python takes any object's truth."
    source := "Modules/_zoneinfo.c:840-856; Modules/clinic/_zoneinfo.c.h:436-450; Lib/zoneinfo/_zoneinfo.py:219-224", status := .proven
    prop := ``Zone.Inst.UnpickleNarrow, thm := some ``Zone.Inst.unpickleNarrow_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): the low byte (C's), always cls(key), 'is True' for truth; C: truth (Python's; 256 is uncached in C), str accepted (C TypeError), always cached. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-pickle-round-trip", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_reduce", "ZoneInfo.__reduce__", "ZoneInfo._file_reduce", "C zoneinfo_ZoneInfo__unpickle_impl", "ZoneInfo._unpickle", "C zoneinfo_ZoneInfo_no_cache_impl", "ZoneInfo.no_cache", "C zoneinfo_new_instance"]
    statement := "In each twin, a zone not from from_file reduces to arguments with which _unpickle calls the constructor it was built with (the cache exactly for SOURCE_CACHE / _from_cache True), and no_cache and zoneinfo_new_instance build zones marked uncached, so they round-trip to themselves."
    source := "Modules/_zoneinfo.c:798-856; Lib/zoneinfo/_zoneinfo.py:58-63, :209-224", status := .proven
    prop := ``Zone.Inst.PickleRoundTrip, thm := some ``Zone.Inst.pickleRoundTrip_proven
    notes := "Model lean/PyLean/Datetime/ZoneInst.lean: file objects, open, load_tzdata, find_tzfile, repr, __enter__/__exit__, close and the class's hooks are arbitrary fallible functions; keys are an abstract type with fallible repr/format. Wrong functions as in reduce-narrow and unpickle-narrow (an always-cached flag or always-cls(key) _unpickle breaks the round trip). Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-load-timedelta-lru", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["_load_timedelta"]
    statement := "For every reachable lru_cache state, value type, constructor and set of interned values: a raising constructor leaves the cache as it was; otherwise the next call for x returns the same object if and only if fewer than 512 distinct other accepted values were called in between or the value is interned (timedelta(0) is the static zero_delta), and from 512 on the object built then."
    source := "Lib/zoneinfo/_zoneinfo.py:25-27; Modules/_functoolsmodule.c:1408-1612; Modules/_datetimemodule.c:3166-3181, :1397-1400", status := .proven
    prop := ``Zone.Inst.LruIdentity, thm := some ``Zone.Inst.lruIdentity_proven
    notes := "Model lean/PyLean/Datetime/ZoneInstTd.lean: the bounded C lru_cache wrapper (hit moves the link to the front, miss appends or evicts the oldest; a raising call caches nothing), objects as zero_delta or a serial. Invariant over keys newest-first; exact characterisation by the number of distinct accepted values (distOk). Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): maxsize=None, maxsize=511, no cache. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-load-timedelta-c-identity", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C load_timedelta"]
    statement := "C load_timedelta returns, for a value it returned before, the same object, after any calls in between."
    source := "Modules/_zoneinfo.c:871-891", status := .proven
    prop := ``Zone.Inst.TdCIdentity, thm := some ``Zone.Inst.tdCIdentity_proven
    notes := "The dict TIMEDELTA_CACHE is never trimmed while the module lives. Not difftested directly (internal); the zone-level reproducer of datetime-zoneinfo-timedelta-cache-identity shows it on 3.15.2." },
  { id := "datetime-zoneinfo-timedelta-twins", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C load_timedelta", "_load_timedelta"]
    statement := "From fresh caches, the next call for x returns the object the previous one did in Python exactly when it does in C."
    source := "C/Python twins", status := .refuted
    prop := ``Zone.Inst.TdTwins, thm := some ``Zone.Inst.tdTwins_refuted
    bug := some "datetime-zoneinfo-timedelta-cache-identity"
    notes := "Derived from load-timedelta-lru and load-timedelta-c-identity: offset 3600, then the 512 offsets 1..512, then 3600 again: Python a new timedelta, C the first; same with zones on 3.15.2." },
  { id := "datetime-zoneinfo-module-getattr", pyFile := "Lib/zoneinfo/__init__.py"
    pyFns := ["__getattr__"]
    statement := "For every module name, current _tzpath.TZPATH and name object: a name comparing equal to 'TZPATH' gets the TZPATH of the moment without repr being called; an exception of the comparison, its truth or repr(name) comes out; any other name raises AttributeError(\"module 'zoneinfo' has no attribute <repr(name)>\"); for an exact str name exactly 'TZPATH' succeeds."
    source := "Lib/zoneinfo/__init__.py:26-30", status := .proven
    prop := ``Zone.Inst.ModGetattr, thm := some ``Zone.Inst.modGetattr_proven
    notes := "Model lean/PyLean/Datetime/ZoneInstMod.lean (repr is UnicodeObj.unicodeRepr). Witnesses 'nope' and \"it's\" (decide +kernel, as on 3.15.2). Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): a TZPATH snapshot taken at import (misses reset_tzpath), name formatted by str, forwarding getattr(_tzpath, name) (find_tzfile returned). Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-module-dir", pyFile := "Lib/zoneinfo/__init__.py"
    pyFns := ["__dir__"]
    statement := "For every list of global names, __dir__ returns them with 'TZPATH' added, in str order, each as often as it occurs (twice after zoneinfo.TZPATH = ...)."
    source := "Lib/zoneinfo/__init__.py:33-34", status := .proven
    prop := ``Zone.Inst.ModDir, thm := some ``Zone.Inst.modDir_proven
    notes := "Scope: global names are str (a non-str key in vars(zoneinfo) makes sorted raise); timsort's result is fixed by the order, so any stable sort stands for it. Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): unsorted, deduplicated (sorted(set(...))), without 'TZPATH'. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-dealloc-order", pyFile := "Modules/_zoneinfo.c"
    pyFns := ["C zoneinfo_dealloc"]
    statement := "For every world, release hook and weak reference list, zoneinfo_dealloc runs every weakref callback first, in list order, each in the world the previous one left, reporting their exceptions to sys.unraisablehook in that order without stopping, and only then releases the zone's references (key, file_repr, ttinfos, type) in the world the callbacks left."
    source := "Modules/_zoneinfo.c:385-419; Objects/weakrefobject.c:1016-1117; Include/internal/pycore_weakref.h:46-52", status := .proven
    prop := ``Zone.Inst.DeallocOrder, thm := some ``Zone.Inst.deallocOrder_proven
    notes := "Dealloc is modelled, not excluded: FT_CLEAR_WEAKREFS calls PyObject_ClearWeakRefs, an explicit effect. The releases are one hook (finalization scope limit: a key's __del__ runs there). Scope: dying weakrefs skipped by _Py_TryIncref and the MemoryError path are out. Witness (decide +kernel): callbacks a (raises), b, c (raises): log a b c then the release, two unraisables in order. Wrong behaviours the C build rejects on 3.15.2: release before callbacks (the key's __del__ logs after the callbacks), stop at the first error (all three callbacks run, in reverse creation order), errors not reported (unraisablehook gets ValueError then TypeError). Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-zoneinfo-ttinfo-repr", pyFile := "Lib/zoneinfo/_zoneinfo.py"
    pyFns := ["_ttinfo.__repr__"]
    statement := "For every class name and every outcome of reading and formatting the fields, _ttinfo.__repr__ raises the exception of utcoff, else dstoff, else tzname, or returns <class name>(<utcoff>, <dstoff>, <tzname>) with the fields formatted by format(x, '')."
    source := "Lib/zoneinfo/_zoneinfo.py:415-419", status := .proven
    prop := ``Zone.Inst.TtinfoRepr, thm := some ``Zone.Inst.ttinfoRepr_proven
    notes := "Witness (decide +kernel, as on 3.15.2): _ttinfo(timedelta(seconds=-18000), timedelta(0), 'EST') is '_ttinfo(-1 day, 19:00:00, 0:00:00, EST)'; _NO_TTINFO is '_ttinfo(None, None, None)'. An unset slot raises AttributeError (the field outcome). Wrong functions rejected on 3.15.2 (mutated copy of the module loaded under another name, or the C build's behaviour): fields by repr, a fixed '_ttinfo' name (subclass), another separator. Difftest datetime_zoneinfo_diff.py zi_inst_* (generated subclasses with any __name__/__qualname__ and a str, non-str or absent __module__; str, int, None and str-subclass keys; cached, uncached and file zones; bool/int/str/None/list/custom from_cache with DeprecationWarning ignored or raised; files whose repr shows their position or raises, over good and bad data; _load_timedelta call sequences up to 1300 long; module names and extra globals; _ttinfo fields; weakref callbacks that log or raise): seeds 11, 12, 13 x 17000, 17000/17000 each." },
  { id := "datetime-wrap-scan-end", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_wrap_strftime"]
    statement := "For every object, tzinfo environment and format, _wrap_strftime's scan appends nothing once the format is used up, the format's length is enough fuel (any larger fuel gives the same result), and _wrap_strftime is that scan from the start of the format with the time tuple's year, month and day."
    source := "_pydatetime.py:225-294 (while i < n; \"\".join); invariant (no early stop)", status := .proven
    prop := ``WrapScanEnd, thm := some ``wrapScanEnd_proven },
  { id := "datetime-find-sep-len7", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_find_isoformat_datetime_separator"]
    statement := "_find_isoformat_datetime_separator returns 7 for every string of length 7, whatever its characters."
    source := "_pydatetime.py:303-304", status := .proven
    prop := ``FindSepLen7, thm := some ``findSepLen7_proven },
  { id := "datetime-parse-isotime-edges", pyFile := "Lib/_pydatetime.py"
    pyFns := ["_parse_isoformat_time"]
    statement := "_parse_isoformat_time raises 'Isoformat time too short' for fewer than two characters and 'Invalid isoformat string' for any non-ASCII string before parsing; hour 24 next to a Z or an offset sets the same flags as without one (24:00 is midnight with became_next_day, other hour-24 times set error_from_components) and keeps the offset."
    source := "_pydatetime.py:455-459, :471-478", status := .proven
    prop := ``ParseIsoTimeEdges, thm := some ``parseIsoTimeEdges_proven },
  { id := "datetime-tzinfo-reduce-body", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.__reduce__", "C tzinfo_reduce"]
    statement := "For every lookup of __getinitargs__ and every state: a lookup error propagates; a missing attribute gives () and the state; Python tests the object's truth (an error propagates), gives () for a false object without calling it and calls a true one, C calls whatever it found; an error of the call propagates before the state is asked for."
    source := "_pydatetime.py:1370-1376; _datetimemodule.c:4257-4283; pickle contract", status := .proven
    prop := ``TzinfoReduceBody, thm := some ``tzinfoReduceBody_proven },
  { id := "datetime-tzinfo-reduce-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.__reduce__", "C tzinfo_reduce"]
    statement := "tzinfo.__reduce__ agrees between the twins for every __getinitargs__ attribute."
    source := "C/Python twins", status := .refuted
    prop := ``TzinfoReduceTwins, thm := some ``tzinfoReduceTwins_refuted
    bug := some "datetime-pydatetime-tzinfo-reduce-truthiness"
    notes := "__getinitargs__ = None: Python's `if getinitargs:` is false and gives (); C calls None and raises TypeError." },
  { id := "datetime-tzinfo-reduce-twins-truthy", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.__reduce__", "C tzinfo_reduce"]
    statement := "tzinfo.__reduce__ returns the same value or exception in both twins whenever __getinitargs__ is missing or true (every function and bound method is true)."
    source := "C/Python twins (narrows datetime-tzinfo-reduce-twins)", status := .proven
    prop := ``TzinfoReduceTwinsTruthy, thm := some ``tzinfoReduceTwinsTruthy_proven },
  { id := "datetime-isoformat-sep-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.isoformat", "C datetime_datetime_isoformat_impl"]
    statement := "datetime.isoformat(sep, timespec) agrees between the twins for every sep object."
    source := "C/Python twins", status := .refuted
    prop := ``IsoformatSepTwins, thm := some ``isoformatSepTwins_refuted
    bug := some "datetime-pydatetime-isoformat-int-sep"
    notes := "isoformat(sep=65): Python's '%c' gives 'A', C's clinic converter raises TypeError." },
  { id := "datetime-isoformat-sep-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.isoformat", "C datetime_datetime_isoformat_impl"]
    statement := "For a one-character str sep both twins give the same text; any other str is a TypeError in both; every non-str sep is a TypeError in C, while Python takes an int n in 0..0x10FFFF as chr(n) and raises OverflowError outside it."
    source := "C/Python twins; datetime.isoformat docs (one-character separator)", status := .proven
    prop := ``IsoformatSepArg, thm := some ``isoformatSepArg_proven },
  { id := "datetime-datetime-compare-all", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__eq__", "datetime._cmp", "C datetime_richcompare", "C pep495_eq_exception"]
    statement := "datetime comparison agrees between the twins for every valid tzinfo environment and valid operands, with no assumption on the flipped-fold offsets."
    source := "C/Python twins; PEP 495", status := .refuted
    prop := ``DatetimeCompareTwinsAll, thm := some ``datetimeCompareTwinsAll_refuted
    bug := some "datetime-pydatetime-pep495-eager-flip"
    notes := "Python asks for the flipped-fold offset of both operands up front for ==; C only for otherwise-equal operands. A utcoffset that raises for fold=1 makes == raise in Python and return False in C. datetime-datetime-compare is the narrowed statement." },
  { id := "datetime-time-replace-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.replace", "C datetime_time_replace_impl"]
    statement := "time.replace agrees between the twins for every combination of omitted, None, int and other arguments, on every valid time."
    source := "C/Python twins", status := .refuted
    prop := ``TimeReplaceTwins, thm := some ``timeReplaceTwins_refuted
    bug := some "datetime-pydatetime-none-as-omitted"
    notes := "time(1, 2, 3).replace(hour=None): Python keeps the hour, C raises TypeError." },
  { id := "datetime-time-replace-int", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.replace", "C datetime_time_replace_impl", "C new_time_subclass_fold_ex"]
    statement := "On a valid time, time.replace with each field and fold omitted or an int within C int, and any tzinfo argument, gives in both twins exactly the time with the new fields (omitted ones from self), checked in the constructor's order with its messages."
    source := "time.replace docs; C/Python twins (narrows datetime-time-replace-twins)", status := .proven
    prop := ``TimeReplaceInt, thm := some ``timeReplaceInt_proven },
  { id := "datetime-datetime-replace-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.replace", "C datetime_datetime_replace_impl"]
    statement := "datetime.replace agrees between the twins for every combination of omitted, None, int and other arguments, on every valid datetime."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeReplaceTwins, thm := some ``datetimeReplaceTwins_refuted
    bug := some "datetime-pydatetime-none-as-omitted"
    notes := "datetime(2020, 2, 3).replace(year=None): Python keeps the year, C raises TypeError." },
  { id := "datetime-datetime-replace-int", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.replace", "C datetime_datetime_replace_impl", "C new_datetime_subclass_fold_ex"]
    statement := "On a valid datetime, datetime.replace with each field and fold omitted or an int within C int, and any tzinfo argument, gives in both twins exactly the datetime with the new fields (omitted ones from self), checked in the constructor's order with its messages."
    source := "datetime.replace docs; C/Python twins (narrows datetime-datetime-replace-twins)", status := .proven
    prop := ``DatetimeReplaceInt, thm := some ``datetimeReplaceInt_proven },
  { id := "datetime-mktime-local-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._mktime", "C local_to_seconds", "C local", "C utc_to_seconds"]
    statement := "For every valid naive datetime and every C-library localtime whose fields a datetime accepts, Python's _mktime and C's local_to_seconds(...) - epoch give the same seconds or the same exception."
    source := "C/Python twins (narrows datetime-mktime-local-twins-all)", status := .proven
    prop := ``MktimeLocalTwins, thm := some ``mktimeLocalTwins_proven },
  { id := "datetime-mktime-local-twins-all", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._mktime", "C local_to_seconds", "C local", "C utc_to_seconds"]
    statement := "Python's _mktime and C's local_to_seconds agree for every valid naive datetime and every C-library localtime, a leap-second zone included."
    source := "C/Python twins", status := .refuted
    prop := ``MktimeLocalTwinsAll, thm := some ``mktimeLocalTwinsAll_refuted
    bug := some "datetime-pydatetime-mktime-leap-second"
    notes := "A localtime reporting second 60: Python's local() builds datetime(..., 60) and raises ValueError; C's utc_to_seconds takes the second as it is." },
  { id := "datetime-local-timezone-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._local_timezone", "datetime._mktime", "C local_timezone_from_local", "C local_to_seconds"]
    statement := "datetime._local_timezone and C local_timezone_from_local pick the same timestamp for every valid datetime and every localtime with fields a datetime accepts: in a gap or fold the other fold's seconds exactly when (ts2 > ts) == fold."
    source := "C/Python twins (narrows datetime-local-timezone-twins-all)", status := .proven
    prop := ``LocalTimezoneTwins, thm := some ``localTimezoneTwins_proven },
  { id := "datetime-local-timezone-twins-all", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._local_timezone", "C local_timezone_from_local"]
    statement := "datetime._local_timezone and C local_timezone_from_local pick the same timestamp for every valid datetime and every localtime."
    source := "C/Python twins", status := .refuted
    prop := ``LocalTimezoneTwinsAll, thm := some ``localTimezoneTwinsAll_refuted
    bug := some "datetime-pydatetime-mktime-leap-second"
    notes := "datetime(1972, 7, 1).astimezone() in a leap-second zone: Python raises ValueError, C returns." },
  { id := "datetime-timezone-method-args", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.utcoffset", "timezone.tzname", "timezone.dst", "timezone.fromutc", "C timezone_utcoffset", "C timezone_tzname", "C timezone_dst", "C timezone_fromutc", "C _timezone_check_argument"]
    statement := "For every valid timezone and every argument: one that is neither a datetime nor None is a TypeError in both twins for utcoffset, tzname and dst; otherwise utcoffset is the offset, dst None and tzname the name, the same in both; fromutc refuses None and other objects with TypeError in both and agrees on valid datetimes."
    source := "timezone docs; C/Python twins", status := .proven
    prop := ``TimezoneMethodArgs, thm := some ``timezoneMethodArgs_proven },
  { id := "datetime-timezone-new-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__new__", "C timezone_new_impl", "C new_timezone"]
    statement := "timezone(offset, name) on every offset object: a non-timedelta offset is a TypeError in both twins whatever the name; a timedelta agrees between the twins."
    source := "timezone docs; C/Python twins", status := .refuted
    prop := ``TimezoneNewArg, thm := some ``timezoneNewArg_refuted
    bug := some "datetime-timezone-new-timedelta-subclass"
    notes := "The offset was a value, so a timedelta subclass instance could not be said. It is a timedelta to both twins, but Python asks it for its truth and its comparisons (Lib/_pydatetime.py:2466, 2471) and C reads its fields (Modules/_datetimemodule.c:1465-1471): for class T(timedelta) with __bool__ returning False, timezone(T(hours=1)) is timezone.utc in _pydatetime and a new UTC+01:00 in _datetime. datetime-timezone-new-arg-exact is the statement for exact timedeltas." },
  { id := "datetime-timezone-new-arg-exact", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__new__", "C timezone_new_impl", "C new_timezone"]
    statement := "timezone(offset, name) for an offset that is an ordinary non-timedelta object or an exact timedelta (not an instance of a subclass): the first is a TypeError in both twins whatever the name; an exact timedelta agrees between the twins, giving timezone.utc itself for a zero offset with the name omitted and otherwise, for an offset strictly inside a day with the name omitted or a str, a new object holding that offset and the name."
    source := "timezone docs; C/Python twins", status := .proven
    prop := ``TimezoneNewArgExact, thm := some ``timezoneNewArgExact_proven
    notes := "An object whose __class__ misreports its type or raises is not an ordinary object here: isinstance consults it (Lib/_pydatetime.py:2463), the clinic check does not. The name is omitted, a str, or an ordinary non-str object." },
  { id := "datetime-timezone-new-any", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__new__", "C timezone_new_impl", "C new_timezone", "C create_timezone"]
    statement := "timezone(offset, name) for arguments of any type, what they answer or raise being arbitrary. In _pydatetime: an offset that isinstance denies is the TypeError 'offset must be a timedelta', before the name is looked at; without a name the truth of the offset is asked once, and a false one gives timezone.utc; with a name it is never asked, and one that isinstance does not call a str is 'name must be a string'; then `_minoffset <= offset` is asked, and `offset <= _maxoffset` only when that holds; a false answer of either is the ValueError whose text ends with repr(offset), asked then and only then; else a new timezone holds the very offset and name. Every exception comes out unchanged, and only one function satisfies this. For an exact timedelta with the name omitted or a str the result is stated by the value alone. In _datetime only the struct decides: a wrong type is a TypeError that names it, cut to 50 bytes, and __bool__, __ge__ and __le__ of a subclass are never called, only repr for the text. On an offset that overrides none of the three the twins agree, texts included."
    source := "Lib/_pydatetime.py:2462-2475; Modules/_datetimemodule.c:1459-1479; clinic/_datetimemodule.c.h:711-725; C/Python twins", status := .proven
    prop := ``TzNewAny, thm := some ``tzNewAny_proven
    notes := "The two comparisons are their truth: an instance of a subclass answers `_minoffset <= offset` with its __ge__, and NotImplemented hands the question to the other operand. cls is timezone, which cannot be subclassed (Lib/_pydatetime.py:2477-2478). The call without an offset or with too many arguments and an allocation that fails are not modelled. Wrong functions refuted in WrongTzNew. difftest/datetime_tznew_diff.py runs both twins on scripted objects." },
  { id := "datetime-timezone-getinitargs", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__getinitargs__", "C timezone_getinitargs"]
    statement := "For every valid timezone, __getinitargs__ is the same in both twins, the one-tuple (offset,) exactly when there is no name, and timezone(*args) rebuilds a timezone with the same offset and name (timezone.utc itself for timezone.utc)."
    source := "pickle contract; C/Python twins", status := .proven
    prop := ``TimezoneGetinitargs, thm := some ``timezoneGetinitargs_proven },
  { id := "datetime-timezone-hash", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__hash__", "C timezone_hash"]
    statement := "hash(timezone) uses the same key in both twins, the key of its offset, and two timezones hash alike exactly when their offsets are equal."
    source := "C/Python twins; hash/eq contract", status := .proven
    prop := ``TimezoneHash, thm := some ``timezoneHash_proven },
  { id := "datetime-combine-args", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.combine", "C datetime_datetime_combine_impl"]
    statement := "datetime.combine on every argument: a non-date first argument, then a non-time second argument, is a TypeError in both twins; for a valid date and time and a tzinfo omitted or given (not True), both give exactly the datetime of their fields with the time's fold and the time's (or the given) tzinfo."
    source := "datetime.combine docs; C/Python twins", status := .proven
    prop := ``CombineArgs, thm := some ``combineArgs_proven },
  { id := "datetime-combine-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.combine", "C datetime_datetime_combine_impl"]
    statement := "datetime.combine agrees between the twins for every valid date and time and every tzinfo argument."
    source := "C/Python twins", status := .refuted
    prop := ``CombineTwins, thm := some ``combineTwins_refuted
    bug := some "datetime-pydatetime-none-as-omitted"
    notes := "tzinfo=True: Python's `if tzinfo is True` keeps the time's tzinfo, C passes True to check_tzinfo_subclass and raises TypeError." },
  { id := "datetime-astimezone-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "C datetime_datetime_astimezone_impl"]
    statement := "datetime.astimezone(tz) with tz neither None nor a tzinfo is a TypeError in both twins for every datetime and tzinfo environment, before any tzinfo method or the local zone is consulted."
    source := "datetime.astimezone docs; C/Python twins", status := .proven
    prop := ``AstimezoneArg, thm := some ``astimezoneArg_proven },
  { id := "datetime-time-format", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__format__", "C datetime_time___format___impl"]
    statement := "format(t, fmt) agrees between the twins for every fmt and every result of str and strftime: a non-str fmt is a TypeError in both, '' gives str(t) and a nonempty format t.strftime(fmt)."
    source := "time.__format__ docs; C/Python twins", status := .proven
    prop := ``TimeFormat, thm := some ``timeFormat_proven },
  { id := "datetime-fromiso-arg", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.fromisoformat", "datetime.fromisoformat", "C datetime_time_fromisoformat_impl", "C datetime_datetime_fromisoformat_impl"]
    statement := "time.fromisoformat and datetime.fromisoformat raise TypeError in both twins for a non-str argument; time.fromisoformat raises ValueError in both for a str with a lone surrogate."
    source := "fromisoformat docs; C/Python twins", status := .proven
    prop := ``FromisoArg, thm := some ``fromisoArg_proven },
  { id := "datetime-time-fromiso-body", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.fromisoformat"]
    statement := "time.fromisoformat(s), by what _parse_isoformat_time returns for s without a leading T: a parser ValueError becomes 'Invalid isoformat string', another exception propagates, error_from_tz is raised, error_from_components is the hour-24 ValueError, otherwise the parsed time checked by the constructor."
    source := "_pydatetime.py:1653-1670", status := .proven
    prop := ``TimeFromIsoBody, thm := some ``timeFromIsoBody_proven },
  { id := "datetime-time-reduce-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time._getstate", "time.__reduce_ex__", "time.__reduce__", "time.__setstate", "time.__new__", "C time_getstate", "C datetime_time___reduce_ex___impl", "C datetime_time___reduce___impl", "C time_from_pickle", "C time_new"]
    statement := "For every valid time and protocol p as the C impl receives it (after the clinic int converter, which rejects p outside C int: datetime-time-reduce-ex-all-int), both twins' __reduce_ex__(p) give the same state tuple (with the tzinfo when there is one), __reduce__ is __reduce_ex__(2), and time(*state) gives back the time with its tzinfo, its fold above protocol 3 and fold 0 otherwise, in both twins."
    source := "pickle contract; PEP 495; C/Python twins", status := .proven
    prop := ``TimeReduceRoundtrip, thm := some ``timeReduceRoundtrip_proven },
  { id := "datetime-datetime-reduce-roundtrip", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._getstate", "datetime.__reduce_ex__", "datetime.__reduce__", "datetime.__setstate", "datetime.__new__", "C datetime_getstate", "C datetime_datetime___reduce_ex___impl", "C datetime_datetime___reduce___impl", "C datetime_from_pickle", "C datetime_new"]
    statement := "For every valid datetime and protocol p as the C impl receives it (after the clinic int converter: datetime-datetime-reduce-ex-all-int), both twins' __reduce_ex__(p) give the same state tuple, __reduce__ is __reduce_ex__(2), and datetime(*state) gives back the datetime with its tzinfo, its fold above protocol 3 and fold 0 otherwise, in both twins."
    source := "pickle contract; PEP 495; C/Python twins", status := .proven
    prop := ``DatetimeReduceRoundtrip, thm := some ``datetimeReduceRoundtrip_proven },
  { id := "datetime-time-new-pickle", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__new__", "time.__setstate", "C time_new", "C time_from_pickle"]
    statement := "time(state, tzinfo) for every byte string: the header test selects the pickle branch, which decodes hour, fold, minute, second and microsecond unchecked and keeps a None or tzinfo argument in both twins; another non-falsy second argument is TypeError('bad tzinfo state arg') in both; a str state above U+00FF is the latin-1 ValueError in both; bytes failing the header are a TypeError in both."
    source := "pickle contract; C/Python twins", status := .proven
    prop := ``TimeNewPickle, thm := some ``timeNewPickle_proven },
  { id := "datetime-datetime-new-pickle", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__new__", "datetime.__setstate", "C datetime_new", "C datetime_from_pickle"]
    statement := "datetime(state, tzinfo) for every byte string: the header test selects the pickle branch, which decodes every field and fold unchecked and keeps a None or tzinfo argument in both twins; any other second argument is TypeError('bad tzinfo state arg') in both; a str state above U+00FF is the latin-1 ValueError in both; bytes failing the header are a TypeError in both."
    source := "pickle contract; C/Python twins", status := .proven
    prop := ``DatetimeNewPickle, thm := some ``datetimeNewPickle_proven },
  { id := "datetime-time-repr-cls", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__repr__", "_get_class_module", "C time_repr", "C append_keyword_tzinfo"]
    statement := "repr(time) is the same text in both twins for the base class and every subclass whose __qualname__ is its __name__ and whose module is not named datetime, for every field value, tzinfo and fold."
    source := "C/Python twins", status := .proven
    prop := ``TimeReprCls, thm := some ``timeReprCls_proven },
  { id := "datetime-time-repr-cls-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__repr__", "_get_class_module", "C time_repr"]
    statement := "repr(time) is the same text in both twins for every class."
    source := "C/Python twins", status := .refuted
    prop := ``TimeReprClsTwins, thm := some ``timeReprClsTwins_refuted
    bug := some "datetime-repr-qualname-vs-tp-name"
    notes := "A nested subclass: Python prints __qualname__ (Outer.T(1, 2)), C tp_name (T(1, 2))." },
  { id := "datetime-datetime-repr-cls", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__repr__", "_get_class_module", "C datetime_repr", "C append_keyword_tzinfo"]
    statement := "repr(datetime) is the same text in both twins for the base class and every plain subclass, for every valid datetime without both fold=1 and a tzinfo."
    source := "C/Python twins (narrows datetime-repr-fold-tzinfo-twins)", status := .proven
    prop := ``DatetimeReprCls, thm := some ``datetimeReprCls_proven },
  { id := "datetime-repr-fold-tzinfo-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__repr__", "C datetime_repr"]
    statement := "repr(datetime) of the base class is the same text in both twins for every valid datetime, fold=1 with a tzinfo included."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeReprFoldTzTwins, thm := some ``datetimeReprFoldTzTwins_refuted
    bug := some "datetime-repr-fold-tzinfo-order"
    notes := "C appends fold before tzinfo, Python after." },
  { id := "datetime-tzinfo-base-dispatch", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.tzname", "tzinfo.utcoffset", "tzinfo.dst", "C tzinfo_nogo", "C tzinfo_tzname", "C tzinfo_utcoffset", "C tzinfo_dst"]
    statement := "For a tzinfo subclass that does not override utcoffset, dst or tzname, datetime.utcoffset()/dst()/tzname() and time.utcoffset()/dst()/tzname() run the base method and raise NotImplementedError in both twins, with each twin's message."
    source := "tzinfo docs (subclasses must override); C/Python twins", status := .proven
    prop := ``TzinfoBaseDispatch, thm := some ``tzinfoBaseDispatch_proven },
  { id := "datetime-isocalendardate-new", pyFile := "Lib/_pydatetime.py"
    pyFns := ["IsoCalendarDate.__new__"]
    statement := "IsoCalendarDate(year, week, weekday) with ints within C int holds the same three items in both twins, unchecked; Python stores any three objects as they are."
    source := "IsoCalendarDate (date.isocalendar docs); C/Python twins", status := .proven
    prop := ``IsoCalendarDateNew, thm := some ``isoCalendarDateNew_proven },
  { id := "datetime-isocalendardate-new-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["IsoCalendarDate.__new__"]
    statement := "IsoCalendarDate(year, week, weekday) agrees between the twins for every argument."
    source := "C/Python twins", status := .refuted
    prop := ``IsoCalendarDateNewTwins, thm := some ``isoCalendarDateNewTwins_refuted
    bug := some "datetime-pydatetime-fold-ordinal-no-index"
    notes := "IsoCalendarDate('a', 2, 3): Python stores the str, C's int converter raises TypeError." },
  { id := "datetime-strptime-time-datetime", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.strptime", "datetime.strptime", "C datetime_time_strptime_impl", "C datetime_datetime_strptime_impl"]
    statement := "time.strptime and datetime.strptime for every parse: a _strptime exception propagates; without an offset they are the naive time/datetime of the parsed fields through the constructor; with one they attach _parse_tz's timezone; and '%H:%M' on 12:30 is time(12, 30), '%Y %m %d %H %M' on 2024 1 2 12 30 is datetime(2024, 1, 2, 12, 30)."
    source := "time.strptime/datetime.strptime docs", status := .proven
    prop := ``StrptimeTimeDatetime, thm := some ``strptimeTimeDatetime_proven
    notes := "Scope: the class and _strptime's datetime module are one implementation (Lib/datetime.py's setup); a _pydatetime class with the C _strptime refuses a parsed offset, datetime-strptime-class-impl." },
  { id := "datetime-datetime-fromiso-body", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromisoformat", "_find_isoformat_datetime_separator", "_parse_isoformat_date", "_parse_isoformat_time"]
    statement := "datetime.fromisoformat(s) for every string, by its parsers' results: short strings and refused date parts are 'Invalid isoformat string'; no time part is midnight of the date; a time-part ValueError is 'Invalid isoformat string', error_from_tz is raised, hour 24 with other fields is the hour-24 ValueError, and 24:00 on a valid date other than 9999-12-31 is midnight of the next day (ordinal + 1, a valid date)."
    source := "datetime.fromisoformat docs (24:00 is the next day's midnight); _pydatetime.py:1969-2014", status := .proven
    prop := ``DatetimeFromIsoBody, thm := some ``datetimeFromIsoBody_proven },
  { id := "datetime-time-new-str-state", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__new__", "time.__setstate", "C time_new", "C time_from_pickle"]
    statement := "time(state, tzinfo) with a str state that passes the header test and has every character at most U+00FF builds, in both twins, exactly the time of the same six bytes (hour, fold, minute, second, microsecond, the tzinfo argument kept), the same as for the bytes state."
    source := "pickle contract (Python 2 pickles loaded with encoding='latin1'); C/Python twins", status := .proven
    prop := ``TimeNewStrState, thm := some ``timeNewStrState_proven },
  { id := "datetime-datetime-new-str-state", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__new__", "datetime.__setstate", "C datetime_new", "C datetime_from_pickle"]
    statement := "datetime(state, tzinfo) with a str state that passes the header test and has every character at most U+00FF builds, in both twins, exactly the datetime of the same ten bytes (every field and fold, the tzinfo argument kept), the same as for the bytes state."
    source := "pickle contract (Python 2 pickles loaded with encoding='latin1'); C/Python twins", status := .proven
    prop := ``DatetimeNewStrState, thm := some ``datetimeNewStrState_proven },
  { id := "datetime-strptime-offset-range", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.strptime", "datetime.strptime", "C datetime_time_strptime_impl", "C datetime_datetime_strptime_impl"]
    statement := "When the parse has a UTC offset that _parse_tz refuses, time.strptime and datetime.strptime raise its exception; '+9900' with '%z' passes the %z regex and both raise the timezone range ValueError, whatever the locale."
    source := "_strptime.py:375, :706-711, :822-851; timezone docs (offset strictly inside a day)", status := .proven
    prop := ``StrptimeOffsetRange, thm := some ``strptimeOffsetRange_proven },
  { id := "datetime-datetime-fromiso-rollover", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromisoformat"]
    statement := "datetime.fromisoformat with a 24:00 time part is the constructor on the rolled-over date for every parsed date; when the guard 1 <= month <= 12 and day <= days_in_month is false the date stays as parsed and the constructor's ValueError is the result; 9999-12-31T24:00 is 'year must be in 1..9999, not 10000'; and 2021-02-29T24:00, 2021-02-28T24:00, 9999-12-31T24:00 give what CPython gives."
    source := "_pydatetime.py:1998-2014; datetime.fromisoformat docs", status := .proven
    prop := ``DatetimeFromIsoRollover, thm := some ``datetimeFromIsoRollover_proven },
  { id := "datetime-time-repr-fallible", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__repr__", "_get_class_module", "C time_repr", "C append_keyword_tzinfo"]
    statement := "repr(time) with a tzinfo whose __repr__ may raise or return a non-str: both twins agree on every outcome for the base class and plain subclasses; a raising __repr__ propagates its exception, a non-str result is TypeError, a str result r is inserted as tzinfo=r before fold, in both; with str results it is the infallible text of TimeReprCls."
    source := "C/Python twins; PyObject_Repr contract", status := .proven
    prop := ``TimeReprFallible, thm := some ``timeReprFallible_proven },
  { id := "datetime-datetime-repr-fallible", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__repr__", "_get_class_module", "C datetime_repr", "C append_keyword_tzinfo"]
    statement := "repr(datetime) with a tzinfo whose __repr__ may raise or return a non-str: both twins agree for plain classes when fold is 0, there is no tzinfo, or the tzinfo repr fails; a raising __repr__ propagates, a non-str is TypeError, a str r is inserted in each twin's order; with str results it is DatetimeReprCls's text."
    source := "C/Python twins; PyObject_Repr contract", status := .proven
    prop := ``DatetimeReprFallible, thm := some ``datetimeReprFallible_proven },
  { id := "datetime-datetime-repr-cls-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.__repr__", "_get_class_module", "C datetime_repr"]
    statement := "repr(datetime) is the same text in both twins for every class."
    source := "C/Python twins", status := .refuted
    prop := ``DatetimeReprClsTwins, thm := some ``datetimeReprClsTwins_refuted
    bug := some "datetime-repr-qualname-vs-tp-name"
    notes := "A nested subclass: Python prints __qualname__ (Outer.DT(2020, 1, 1, 0, 0)), C tp_name (DT(2020, 1, 1, 0, 0))." },
  { id := "datetime-local-timezone-full", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._local_timezone", "datetime._mktime", "C local_timezone_from_local", "C local_timezone", "C local_timezone_from_timestamp", "C local_to_seconds"]
    statement := "datetime._local_timezone against C, for every valid datetime and localtime with fields a datetime accepts and a tm_gmtoff that fits a C long: a naive datetime gets the same zone or exception class in both twins; an aware one with offset o uses the timestamp floor((self - o - epoch) / 1 s); an aware one whose utcoffset() is None raises TypeError('cannot mix naive and timezone-aware time'); the zone of a timestamp is timezone(timedelta(seconds=tm_gmtoff), tm_zone) when tm_gmtoff is inside a day, in both twins, and a localtime error propagates."
    source := "C/Python twins; _pydatetime.py:2121-2135", status := .proven
    prop := ``LocalTimezoneFull, thm := some ``localTimezoneFull_proven },
  { id := "datetime-astimezone-local", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "datetime._local_timezone", "C datetime_datetime_astimezone_impl", "C local_timezone_from_local", "C local_timezone"]
    statement := "datetime.astimezone with the local zone, the new zones fresh, tm_gmtoff a C long: to a timezone from a naive datetime or one whose utcoffset() is None, both twins agree; to the local zone (tz=None) from an aware datetime with an offset whose self - offset is in range, both agree; a non-tzinfo argument is TypeError in both."
    source := "datetime.astimezone docs; C/Python twins", status := .proven
    prop := ``AstimezoneLocal, thm := some ``astimezoneLocal_proven },
  { id := "datetime-astimezone-local-naive-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "datetime._local_timezone", "C datetime_datetime_astimezone_impl", "C local_timezone"]
    statement := "astimezone() (tz=None) on a naive datetime agrees between the twins for every localtime with fields a datetime accepts."
    source := "C/Python twins", status := .refuted
    prop := ``AstimezoneLocalNaiveTwins, thm := some ``astimezoneLocalNaiveTwins_refuted
    bug := some "datetime-pydatetime-astimezone-local-target"
    notes := "A wall time in a gap: Python takes the target zone from the naive wall time (keeps 00:30, old offset), C from the UTC result (01:30, new offset)." },
  { id := "datetime-astimezone-local-none-offset-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "datetime._local_timezone", "C datetime_datetime_astimezone_impl"]
    statement := "astimezone() (tz=None) on an aware datetime whose tzinfo's utcoffset() is None agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``AstimezoneLocalNoneOffsetTwins, thm := some ``astimezoneLocalNoneOffsetTwins_refuted
    bug := some "datetime-pydatetime-astimezone-local-target"
    notes := "Python's self._local_timezone() subtracts _EPOCH and raises TypeError; C goes to naive: and converts." },
  { id := "datetime-timedelta-float-ctor-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__", "C delta_new", "C delta_new_impl", "C accum"]
    statement := "timedelta(...) agrees between the twins for every combination of int and float arguments."
    source := "C/Python twins; timedelta docs (fractional microseconds of all arguments combined, then rounded)", status := .refuted
    prop := ``TimedeltaFloatCtorTwins, thm := some ``timedeltaFloatCtorTwins_refuted
    bug := some "datetime-pydatetime-timedelta-float-precision"
    notes := "timedelta(hours=10000000.1): C 416666 days 57959 s 999999 us (exact), Python 416666 days 57960 s (hours*3600 rounded as a double first). gh-160806, fixed on main. Not on record as a refutation: the type checks run in a different order (timedelta(days='x', microseconds=inf) is TypeError in Python, OverflowError in C)." },
  { id := "datetime-c-normalize-helpers", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C divmod", "C normalize_pair", "C normalize_d_s_us"]
    statement := "The C divmod helper is Python's divmod for every positive divisor; normalize_pair keeps hi*factor + lo with 0 <= lo < factor and leaves an in-range pair alone; normalize_d_s_us keeps the total microseconds with seconds and microseconds in range and leaves in-range fields alone."
    source := "C/Python twins (divmod); invariant (the asserts at :384, :734, :760-761)", status := .proven
    prop := ``CNormalizeHelpers, thm := some ``cNormalizeHelpers_proven },
  { id := "datetime-new-delta-ex", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C new_delta_ex", "C look_up_delta", "C normalize_d_s_us"]
    statement := "new_delta_ex(d, s, us, normalize, type) is the normalized value of (d*86400 + s)*10**6 + us microseconds as an object of class type, the zero value of timedelta itself being the zero_delta singleton, and OverflowError out of the day range; with normalize false, for in-range s and us."
    source := "invariant (new_delta_ex comment, :1377-1382); timedelta(0) is timedelta(0) in C", status := .proven
    prop := ``NewDeltaEx, thm := some ``newDeltaEx_proven },
  { id := "datetime-timedelta-ctor-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C delta_new_impl", "C microseconds_to_delta_ex", "C new_delta_ex", "C look_up_delta"]
    statement := "timedelta(...) with int arguments in C, for every class: the value of the value model (equal to Python's) as an object of that class; timedelta(0) is the zero_delta singleton, a subclass's zero a new object."
    source := "C/Python twins (value); identity as CPython 3.15.2 behaves", status := .proven
    prop := ``TimedeltaCtorObj, thm := some ``timedeltaCtorObj_proven },
  { id := "datetime-us-to-delta-obj", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C microseconds_to_delta_ex", "C checked_divmod"]
    statement := "microseconds_to_delta_ex on any object: an int converts exactly; for another object, an exception from divmod propagates, a non-tuple and a tuple of size other than 2 are checked_divmod's TypeErrors, an out-of-range int remainder is 'divmod() returned a value out of range', a remainder without __index__ is TypeError, and a pair of ints (q, r) with 0 <= r < 10**6 converts like q*10**6 + r."
    source := "invariant (no crash, errors as in the source); messages checked on CPython 3.15.2", status := .proven
    prop := ``UsToDeltaExObj, thm := some ``usToDeltaExObj_proven },
  { id := "datetime-timedelta-mul-int-subclass", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["timedelta.__mul__", "C delta_multiply", "C multiply_int_timedelta", "C microseconds_to_delta_ex", "C checked_divmod"]
    statement := "timedelta * n agrees between the twins for every int operand, an int subclass with its own __mul__ included."
    source := "C/Python twins", status := .refuted
    prop := ``TimedeltaMulIntSubclassTwins, thm := some ``timedeltaMulIntSubclassTwins_refuted
    bug := some "datetime-timedelta-mul-int-subclass"
    notes := "class I(int): __mul__ = lambda s, o: 2.5; timedelta(1) * I(2): Python timedelta(days=2) (int.__mul__ on the fields), C TypeError (PyNumber_Multiply(intobj, us) runs I.__mul__)." },
  { id := "datetime-timedelta-mul-dispatch", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["timedelta.__mul__", "C delta_multiply", "C multiply_int_timedelta", "C multiply_truedivide_timedelta_float"]
    statement := "For operands without overridden arithmetic and a timedelta on either side, x * y agrees between the twins: NotImplemented for two timedeltas or another object, the same outcome for timedelta*int, int*timedelta, timedelta*float and float*timedelta, except a product t*n whose day count has more than 4300 digits (ValueError of the int/str digit limit in Python, OverflowError in C); C's result is of class timedelta."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaMulDispatch, thm := some ``timedeltaMulDispatch_proven },
  { id := "datetime-timedelta-truediv-dispatch", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["timedelta.__truediv__", "C delta_truedivide", "C truedivide_timedelta_int", "C multiply_truedivide_timedelta_float"]
    statement := "For operands without overridden arithmetic and a timedelta on either side, x / y agrees between the twins: NotImplemented unless a timedelta is divided by a timedelta, int or float; the same outcome for each of those; C's timedelta / timedelta is long_true_divide of the microsecond counts and its timedelta results are of class timedelta."
    source := "C/Python twins", status := .proven
    prop := ``TimedeltaTruedivDispatch, thm := some ``timedeltaTruedivDispatch_proven },
  { id := "datetime-timedelta-reduce-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["timedelta.__reduce__", "C delta_reduce", "C delta_getstate"]
    statement := "t.__reduce__() is (type(t), (days, seconds, microseconds)) in both twins for every class, and calling that class on those arguments gives back an object of the same class and value (the zero_delta singleton for a zero timedelta in C)."
    source := "pickle contract (__reduce__); C/Python twins", status := .proven
    prop := ``TimedeltaReduceCls, thm := some ``timedeltaReduceCls_proven },
  { id := "datetime-ymd-to-ord-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C ymd_to_ord", "C days_before_year", "C days_before_month", "C is_leap", "_ymd2ord", "_days_before_year", "_days_before_month"]
    statement := "For every year in 1..9999 and month in 1..12, C days_before_year, days_before_month and ymd_to_ord equal Python's _days_before_year, _days_before_month and _ymd2ord; at year 0 (unvalidated pickle state) days_before_year is -365 in C and -366 in Python."
    source := "C/Python twins", status := .proven
    prop := ``YmdToOrdTwins, thm := some ``ymdToOrdTwins_proven },
  { id := "datetime-date-subclass-ctor", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C new_date_subclass_ex", "C new_date_ex", "C new_datetime_ex", "date.fromordinal"]
    statement := "new_date_subclass_ex(y, m, d, cls) is Python's cls(y, m, d) for every class and all C-int fields: date and datetime check the fields as their constructors do (ValueError, the same text; midnight for datetime), another class is called with (y, m, d) and no keyword."
    source := "C/Python twins", status := .proven
    prop := ``DateSubclassCtor, thm := some ``dateSubclassCtor_proven },
  { id := "datetime-new-datetime-ex-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C new_datetime_ex", "C new_time_ex"]
    statement := "new_datetime_ex (DateTime_FromDateAndTime) is datetime(y, m, d, hh, mm, ss, us, tzinfo) and new_time_ex (Time_FromTime) is time(hh, mm, ss, us, tzinfo) for all C-int fields and a None or tzinfo tzinfo, with fold 0."
    source := "C/Python twins (C API constructors against the Python constructors)", status := .proven
    prop := ``NewDatetimeExTwins, thm := some ``newDatetimeExTwins_proven },
  { id := "datetime-subclass-fold-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C call_subclass_fold", "C new_datetime_subclass_fold_ex", "C new_time_subclass_fold_ex", "datetime.replace", "time.replace"]
    statement := "For every class whose constructor treats an omitted fold like fold=0, new_datetime_subclass_fold_ex and new_time_subclass_fold_ex agree with replace's type(self)(..., fold=fold): the base classes run the same checks, a subclass gets the fields positionally in order and fold as a keyword, which C passes only when nonzero."
    source := "C/Python twins", status := .proven
    prop := ``SubclassFoldTwins, thm := some ``subclassFoldTwins_proven },
  { id := "datetime-replace-subclass-fold-any", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C call_subclass_fold", "C new_datetime_subclass_fold_ex", "datetime.replace"]
    statement := "datetime.replace on a subclass agrees between the twins for every subclass constructor."
    source := "C/Python twins", status := .refuted
    prop := ``DtReplaceSubclassAnyTwins, thm := some ``dtReplaceSubclassAnyTwins_refuted
    bug := some "datetime-pydatetime-replace-fold-keyword"
    notes := "A subclass whose __new__ takes no fold keyword: Python's replace always passes fold=0 and raises TypeError; C's call_subclass_fold leaves a zero fold out and succeeds." },
  { id := "datetime-parse-digits-c", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C parse_digits", "C is_digit"]
    statement := "parse_digits(p, var, n) fails exactly when one of the n bytes from p is not an ASCII digit (is_digit is the 0x30..0x39 test), and otherwise returns p + n and the value the C loop accumulates."
    source := "invariant (no read past the NUL terminator; the value of the digits)", status := .proven
    prop := ``ParseDigitsSpec, thm := some ``parseDigitsSpec_proven },
  { id := "datetime-parse-isoformat-date-c", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C parse_isoformat_date", "C parse_digits", "C is_digit"]
    statement := "parse_isoformat_date returns -1 unless the first four bytes are digits; in the week branch, for every len and every following bytes, YYYY-Www with len <= 8 (YYYYWww with len <= 7) is iso_to_ymd(Y, W, 1) or -3 + its code (so datetime.fromisoformat('2004-W01T00:00'), whose len is the separator position, parses), and past len the separator (-2 unless '-'), the day digit (-4 unless a digit) and iso_to_ymd(Y, W, D); a non-digit week byte is -3; outside the week branch a non-digit month or day byte is -1, a wrong separator -2, and YYYY-MM-DD and YYYYMMDD give their fields for every two-digit month and day, whatever follows and whatever len is."
    source := "code comment (return codes, :946-955); invariant", status := .proven
    prop := ``ParseIsoDateCSpec, thm := some ``parseIsoDateCSpec_proven
    notes := "awaiting re-review (answers the HOLLOW review: the week forms are stated for every len and every following bytes, so the (p - dtstr) < len test of :978 is pinned). Wrong functions rejected in Lean and on 3.15.2 (datetime.fromisoformat('2004-W01T00:00') is 2003-12-29): the day read while the byte is not NUL (Nul: -2 for the 'T'), <= for < (Le: -2), default ISO day 0 (Day0: date.fromisoformat('2004-W01') would fail). difftest datetime_diff.py datetime_fromiso." },
  { id := "datetime-str-via-isoformat", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_str", "C time_str", "date.__str__", "time.__str__"]
    statement := "str() of a date or time whose class keeps isoformat is the same text in both twins (YYYY-MM-DD for a date); in C, a class that overrides isoformat gets its override's result or exception."
    source := "C/Python twins; date.__str__ docs (\"For a date d, str(d) is equivalent to d.isoformat()\")", status := .proven
    prop := ``StrViaIsoformat, thm := some ``strViaIsoformat_proven },
  { id := "datetime-str-isoformat-override-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_str", "date.__str__"]
    statement := "str() of a date agrees between the twins for every class, a subclass overriding isoformat included."
    source := "C/Python twins", status := .refuted
    prop := ``StrIsoformatOverrideTwins, thm := some ``strIsoformatOverrideTwins_refuted
    bug := some "datetime-pydatetime-str-isoformat-alias"
    notes := "class D(date): def isoformat(self): return 'X'; str(D(2000, 1, 1)) is 'X' in C, '2000-01-01' in _pydatetime (__str__ = isoformat binds date.isoformat). time is the same; datetime.__str__ calls self.isoformat(sep=' ') in both." },
  { id := "datetime-append-fold-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C append_keyword_fold"]
    statement := "C append_keyword_fold (', fold=%d)') and Python's s[:-1] + ', fold=1)' agree for folds 0 and 1: no change for 0, ', fold=1)' for 1."
    source := "C/Python twins", status := .proven
    prop := ``AppendFoldTwins, thm := some ``appendFoldTwins_proven },
  { id := "datetime-timestamp-conversion", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_fromtimestamp", "C datetime_date_fromtimestamp_impl", "date.fromtimestamp"]
    statement := "date.fromtimestamp(t) in both twins: an int outside the 64-bit time_t range is OverflowError (an int inside it goes to localtime as is), a NaN ValueError, an infinity OverflowError, a str TypeError."
    source := "_PyTime_ObjectToTime_t (Python/pytime.c:484-520); messages checked on CPython 3.15.2", status := .proven
    prop := ``TimestampConversion, thm := some ``timestampConversion_proven },
  { id := "datetime-timestamp-floor", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_fromtimestamp", "C datetime_date_fromtimestamp_impl", "date.fromtimestamp"]
    statement := "For a finite float t and every class, date.fromtimestamp(t) uses floor(t) (toward minus infinity: -1.5 is -2, -1e-300 is -1) when it lies in [-2**63, 2**63), hands it to localtime and then to cls(y, m, d), and raises OverflowError otherwise, in both twins."
    source := "date.fromtimestamp docs; _PyTime_ObjectToTime_t with _PyTime_ROUND_FLOOR (Python/pytime.c:484-520)", status := .proven
    prop := ``TimestampFloor, thm := some ``timestampFloor_proven },
  { id := "datetime-date-strptime-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_date_strptime_impl", "date.strptime", "_strptime_datetime_date"]
    statement := "date.strptime in both twins passes its class to _strptime_datetime_date: for date the checked parsed date, a subclass is called with the parsed year, month and day, and a parse error propagates."
    source := "C/Python twins", status := .proven
    prop := ``DateStrptimeCls, thm := some ``dateStrptimeCls_proven },
  { id := "datetime-strptime-class-impl", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.strptime", "datetime.strptime", "_strptime_datetime_time", "_strptime_datetime_datetime", "_check_tzinfo_arg"]
    statement := "time.strptime and datetime.strptime give the StrptimeTimeDatetime results when the class and _strptime's datetime module are one implementation; when they differ (a _pydatetime class with the C _strptime), a parsed %z offset is TypeError from the class's tzinfo check and a format without %z gives the same value."
    source := "Lib/datetime.py:7-10 and _strptime.py:22-24 (configuration); _check_tzinfo_arg", status := .proven
    prop := ``StrptimeClassImpl, thm := some ``strptimeClassImpl_proven },
  { id := "datetime-timedelta-type-loop", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__"]
    statement := "timedelta(...) in Python raises TypeError naming the first component, in signature order, that is neither an int nor a float, before any arithmetic."
    source := "timedelta docs (arguments may be integers or floats); Py:667-679", status := .proven
    prop := ``TimedeltaTypeLoop, thm := some ``timedeltaTypeLoop_proven },
  { id := "datetime-timedelta-num-py-int", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__"]
    statement := "With int arguments the float-capable model of timedelta.__new__ is the int-only model (so TimedeltaCtorTwins and TimedeltaCtorExact apply to it)."
    source := "invariant (the float branches are not taken; round(m + 0.0) is m)", status := .proven
    prop := ``TimedeltaNumPyInt, thm := some ``timedeltaNumPyInt_proven },
  { id := "datetime-astimezone-local-aware-edge-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone", "datetime._local_timezone", "C datetime_datetime_astimezone_impl"]
    statement := "astimezone() (tz=None) on an aware datetime with an offset agrees between the twins, where self - offset leaves the datetime range included."
    source := "C/Python twins", status := .refuted
    prop := ``AstimezoneLocalAwareEdgeTwins, thm := some ``astimezoneLocalAwareEdgeTwins_refuted
    bug := some "datetime-pydatetime-astimezone-local-target"
    notes := "datetime(1, 1, 1, tzinfo=timezone(timedelta(hours=1))).astimezone() with TZ='XXX-24:30': Python builds the local timezone first and raises ValueError (offset 24:30), C subtracts first and raises OverflowError." },
  { id := "datetime-tzinfo-member-replacements", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C get_tzinfo_member", "C make_somezreplacement", "C make_Zreplacement"]
    statement := "For every struct get_tzinfo_member may see: neither a datetime nor a time, hastzinfo 0, or a Py_None member gives '' for %z, %:z and %Z without calling anything; a datetime or time with hastzinfo set calls its tzinfo's utcoffset(tzinfoarg) and tzname(tzinfoarg) (checked as call_tzinfo_method and call_tzname do), formats the offset with format_utcoffset and doubles % in the name, errors propagating."
    source := "mirror of :1505-1515, :1799-1817, :1820-1860", status := .proven
    prop := ``TzinfoMemberReplacements, thm := some ``tzinfoMemberReplacements_proven },
  { id := "datetime-strftime-z-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C get_tzinfo_member", "C make_somezreplacement", "C make_Zreplacement", "C format_utcoffset"]
    statement := "For every date, time or datetime whose utcoffset and tzname are the inherited ones, every separator and every tzinfo, strftime's %z/%:z replacement is the same text or exception in both twins and %Z the same text or an exception of the same class."
    source := "C/Python twins (narrows datetime-strftime-z-override-twins)", status := .proven
    prop := ``StrftimeZTwins, thm := some ``strftimeZTwins_proven },
  { id := "datetime-strftime-z-override-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C get_tzinfo_member", "C make_somezreplacement", "C wrap_strftime", "_wrap_strftime"]
    statement := "strftime's %z replacement agrees between the twins for every object, a subclass that overrides utcoffset() included."
    source := "C/Python twins", status := .refuted
    prop := ``StrftimeZOverrideTwins, thm := some ``strftimeZOverrideTwins_refuted
    bug := some "datetime-strftime-ignores-utcoffset-override"
    notes := "class D(datetime) with utcoffset() returning +5h: D(2000, 1, 1).strftime('%z') is '+0500' in Python, '' in C (get_tzinfo_member reads the struct, which has no tzinfo)." },
  { id := "datetime-reduce-dispatch-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__reduce__", "datetime.__reduce__", "C datetime_time___reduce___impl", "C datetime_datetime___reduce___impl"]
    statement := "time.__reduce__() and datetime.__reduce__() agree between the twins for every receiver class, whatever __reduce_ex__ that class has."
    source := "C/Python twins", status := .refuted
    prop := ``ReduceDispatchTwins, thm := some ``reduceDispatchTwins_refuted
    bug := some "datetime-pydatetime-reduce-dispatches-reduce-ex"
    notes := "Python's __reduce__ is self.__reduce_ex__(2), a lookup that runs a subclass override (one that delegates to __reduce__ recurses into RecursionError); C builds (Py_TYPE(self), getstate(self, 2)) itself." },
  { id := "datetime-reduce-dispatch-inherited", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__reduce__", "datetime.__reduce__", "C datetime_time___reduce___impl", "C datetime_datetime___reduce___impl"]
    statement := "For a class that keeps the inherited __reduce_ex__, Python's __reduce__ (the lookup of __reduce_ex__ called with 2) is C's (type(self), protocol-2 state) for every valid time and datetime, and unpickling that state gives the value back with fold 0."
    source := "C/Python twins (narrows datetime-reduce-dispatch-twins); pickle contract", status := .proven
    prop := ``ReduceDispatchInherited, thm := some ``reduceDispatchInherited_proven },
  { id := "datetime-date-fromtimestamp-cls", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C date_fromtimestamp", "C datetime_date_fromtimestamp_impl", "date.fromtimestamp"]
    statement := "date.fromtimestamp in both twins for every class and argument (localtime's fields being C ints): None is TypeError; otherwise C and Python are the same conversion and localtime followed by cls(y, m, d): the checked date for date, midnight for datetime, a subclass called with the three fields and nothing else; conversion and localtime errors come before any call."
    source := "C/Python twins; mirror of :3291-3306, :3369-3373 and Py:1035-1041", status := .proven
    prop := ``DateFromtimestampCls, thm := some ``dateFromtimestampCls_proven },
  { id := "datetime-timedelta-integral-float-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__", "C delta_new_impl", "C accum"]
    statement := "For every combination of ints, integral-valued floats and (in C) omitted arguments, each below 2**31 in magnitude, timedelta(...) agrees between the twins and is the int model of the values."
    source := "C/Python twins (narrows datetime-timedelta-float-ctor-twins); timedelta docs (int and float arguments)", status := .proven
    prop := ``TimedeltaIntegralFloatTwins, thm := some ``timedeltaIntegralFloatTwins_proven
    notes := "Excluded and on record through the refuted float twin: fractional floats (Python rounds hours*3600 and the sums as doubles, gh-160806) and integral floats large enough for those products or sums to be inexact." },
  { id := "datetime-time-fromiso-hour24-c", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time_fromisoformat_impl"]
    statement := "C time.fromisoformat for every class and every string whose time part parses with hour 24: with minute, second and microsecond zero it is midnight with the parsed tzinfo (time itself, or the class called with (0, 0, 0, 0, tzinfo)); otherwise ValueError 'minute, second, and microsecond must be 0 when hour is 24' before the tzinfo is built; '24:00' is time(0, 0) and 'T24:00:00+01:00' midnight at +01:00."
    source := "time.fromisoformat docs (24:00 accepted as midnight); mirror of :5204-5250", status := .proven
    prop := ``TimeFromIsoHour24C, thm := some ``timeFromIsoHour24C_proven },
  { id := "datetime-astimezone-keeps-objects", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_astimezone_impl", "C add_datetime_timedelta"]
    statement := "astimezone(tz) on an aware datetime never changes a datetime that existed before the call, for every subclass call and fromutc that only allocate objects."
    source := "datetime docs (immutable objects); __hash__ contract", status := .refuted
    prop := ``AstimezoneKeepsObjects, thm := some ``astimezoneKeepsObjects_refuted
    bug := some "datetime-astimezone-mutates-subclass-result"
    notes := "A subclass __new__ returning a cached instance for the eight-argument call: C's Py_SETREF(result->tzinfo, ...) (:6983, :6996) writes into the cached object." },
  { id := "datetime-astimezone-keeps-objects-py", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.astimezone"]
    statement := "Python's astimezone(tz) on an aware datetime with an offset never changes a datetime that existed before the call, for every subclass call and fromutc that only allocate objects: it only calls the class (self - offset, replace) and tz.fromutc."
    source := "datetime docs (immutable objects); Py:2157-2160", status := .proven
    prop := ``AstimezoneKeepsObjectsPy, thm := some ``astimezoneKeepsObjectsPy_proven },
  { id := "strptime-findall-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_findall"]
    statement := "_findall(h, n) yields exactly the leftmost non-overlapping occurrences of n in h, in order, and nothing for an empty needle (len(h) < PY_SSIZE_T_MAX)."
    source := "_strptime.py:33-43", status := .proven
    prop := ``StrpLoc.FindallExact, thm := some ``StrpLoc.findallExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): overlapping (i += 1), first match only, skip one past a match, no empty-needle check (hangs)." },
  { id := "strptime-fixmonths-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_fixmonths"]
    statement := "_fixmonths(months) yields months, then each name containing 'i\\u0307' with every occurrence replaced by '\\u0130', in order."
    source := "_strptime.py:45-52", status := .proven
    prop := ``StrpLoc.FixMonthsExact, thm := some ``StrpLoc.fixMonthsExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): no `yield from months`, replace first occurrence only, no containment test." },
  { id := "strptime-calc-weekday-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_weekday"]
    statement := "a_weekday and f_weekday are the lowered day_abbr[0..6] and day_name[0..6], abbreviations first; the first lookup or lower() exception propagates."
    source := "_strptime.py:119-125", status := .proven
    prop := ``StrpLoc.CalcWeekdayExact, thm := some ``StrpLoc.calcWeekdayExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): a_weekday from day_name, f_weekday not lowered, a_weekday not lowered, range(1, 8)." },
  { id := "strptime-calc-month-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_month"]
    statement := "a_month and f_month are the lowered month_abbr[0..12] and month_name[0..12], abbreviations first; the first exception propagates."
    source := "_strptime.py:127-132", status := .proven
    prop := ``StrpLoc.CalcMonthExact, thm := some ``StrpLoc.calcMonthExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): a_month from month_name, range(1, 13), f_month not lowered." },
  { id := "strptime-calc-am-pm-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_am_pm"]
    statement := "am_pm is [strftime('%p') of hour 1, of hour 22], each lowered then stripped; the first exception propagates."
    source := "_strptime.py:134-145", status := .proven
    prop := ``StrpLoc.CalcAmPmExact, thm := some ``StrpLoc.calcAmPmExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): no strip, hours reversed, casefold for lower." },
  { id := "strptime-calc-alt-digits-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_alt_digits"]
    statement := "LC_alt_digits for every strftime: () for ASCII %x%X; for ten consecutive non-ASCII decimal digits the 100 two-digit strings, with single digits 0-9 when %x %X of 2000-01-01 lacks the two-digit 01; lzh_TW_alt_digits when the signs are present; else None; strftime exceptions propagate."
    source := "_strptime.py:147-179", status := .proven
    prop := ``StrpLoc.AltDigitsExact, thm := some ``StrpLoc.altDigitsExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): digits in first-seen order, leading-zero test inverted, span + 10." },
  { id := "strptime-calc-date-time-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_date_time"]
    statement := "replacement_pairs in closed form for None, () / [] and a nonempty LC_alt_digits; each of %c, %x, %X, %r goes through the replacement round in order, the first exception propagating."
    source := "_strptime.py:181-258", status := .proven
    prop := ``StrpLoc.DateTimeExact, thm := some ``StrpLoc.dateTimeExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): weekday replaced everywhere, % not doubled, U/W swapped, '3' before '03', tz before am/pm." },
  { id := "strptime-find-month-format-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__find_month_format"]
    statement := "Returns (f_month, '%B') if some position holds the full name in all twelve probes, else (a_month, '%b') likewise, else (None, None); a probe exception propagates unless both common position sets were already empty."
    source := "_strptime.py:260-292", status := .proven
    prop := ``StrpLoc.FindMonthExact, thm := some ``StrpLoc.findMonthExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): prefer abbreviation, union of full positions, a_month[m-1], no early return." },
  { id := "strptime-find-weekday-format-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__find_weekday_format"]
    statement := "The same over the seven weekdays, reusing the full positions when the abbreviation equals the name."
    source := "_strptime.py:294-320", status := .proven
    prop := ``StrpLoc.FindWeekdayExact, thm := some ``StrpLoc.findWeekdayExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): prefer abbreviation, weekday fixed at 2, union of full positions." },
  { id := "strptime-calc-timezone-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_timezone"]
    statement := "tzset AttributeError is ignored, any other exception propagates; tzname/daylight are read once; timezone is (frozenset{'utc','gmt',tzname[0].lower()}, frozenset{tzname[1].lower()} if daylight else frozenset()), in any iteration order."
    source := "_strptime.py:322-337", status := .proven
    prop := ``StrpLoc.CalcTimezoneExact, thm := some ``StrpLoc.calcTimezoneExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): no gmt, daylight ignored, tzname not lowered, every tzset exception swallowed." },
  { id := "strptime-locale-init-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__init__"]
    statement := "__init__ runs _getlang, weekday, month, am_pm, alt_digits, timezone, date_time in that order, then raises 'locale changed during initialization' if _getlang() differs and then 'timezone changed during initialization' if tzname or daylight differ; on success the attributes come from one locale and one time zone state."
    source := "_strptime.py:87-117", status := .proven
    prop := ``StrpLoc.InitExact, thm := some ``StrpLoc.initExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): checks swapped, daylight not rechecked, locale not rechecked, timezone after date_time (AttributeError)." },
  { id := "strptime-time-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime_time"]
    statement := "_strptime_time returns struct_time of the first 11 items of _strptime's tuple, or _strptime's exception."
    source := "_strptime.py:809-813", status := .proven
    prop := ``StrpLoc.StrptimeTimeExact, thm := some ``StrpLoc.strptimeTimeExact_proven
    notes := "Locale is an explicit Env (strftime, calendar names, _getlang per call, tzset, tzname/daylight read twice, frozenset order). difftest datetime_strptime_diff.py (slt_*), 3 seeds x 17000, 100%, random locales plus real glibc locales (localedef) x 5 TZs. Wrong functions rejected on 3.15.2 (mutated _strptime.py): tt[:9], tt[:10], whole _strptime result." },
  { id := "strptime-date-format-tz-independent", pyFile := "Lib/_strptime.py"
    pyFns := ["LocaleTime.__calc_date_time"]
    statement := "LC_date (the %x format) does not depend on the time zone names."
    source := "time.strftime/strptime docs: %x is the locale's date representation", status := .refuted
    prop := ``StrpLoc.DateFormatTzIndependent, thm := some ``StrpLoc.dateFormatTzIndependent_refuted
    bug := some "datetime-strptime-tzname-in-date-format"
    notes := "Witness (decide +kernel): an sv_SE-like Env (%x = %Y-%m-%d) with names [[utc, gmt, -03], []] (TZ=America/Sao_Paulo) gives LC_date %Y%Z-%d, and %Y-%m-%d without -03. Same result on 3.15.2 with the real sv_SE.UTF-8 locale; strptime(strftime(%x), %x) then fails outside March." },
  { id := "datetime-pydatetime-total-seconds-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.total_seconds"]
    statement := "timedelta.total_seconds() is, for a timedelta that does not override its properties, toUs / 10**6 correctly rounded to a double and never raises; for int-valued properties (each read may raise, in the order days, seconds, microseconds) one long_true_divide of (days*86400 + seconds)*10**6 + microseconds by 10**6 (OverflowError past DBL_MAX); for a float days, the double operations in source order."
    source := "timedelta docs (total_seconds); Py:796-799", status := .proven
    prop := ``T12.TotalSecondsWhole, thm := some ``T12.totalSecondsWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2 (mutated _pydatetime): float division per field (Fdiv), floor division (Floor), struct fields instead of properties (Fields). difftest datetime_t12_diff.py t12_total." },
  { id := "datetime-pydatetime-total-seconds-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.total_seconds", "C delta_total_seconds"]
    statement := "For every timedelta that does not override days, seconds or microseconds, total_seconds() is the same double in C and Python."
    source := "C/Python twins", status := .proven
    prop := ``T12.TotalSecondsTwins, thm := some ``T12.totalSecondsTwins_proven },
  { id := "datetime-pydatetime-total-seconds-twins-sub", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.total_seconds", "C delta_total_seconds"]
    statement := "For every timedelta subclass instance, total_seconds() agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``T12.TotalSecondsTwinsSub, thm := some ``T12.totalSecondsTwinsSub_refuted
    bug := some "datetime-pydatetime-total-seconds-properties"
    notes := "A days property returning 2.5: TD(1).total_seconds() is 216000.0 in Python, 86400.0 in C." },
  { id := "datetime-pydatetime-isocalendar-reduce-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["IsoCalendarDate.__reduce__"]
    statement := "IsoCalendarDate.__reduce__() is (tuple, (tuple(self),)) for every instance, tuple(self) going through __iter__ (a subclass's, whose exception passes)."
    source := "Py:1396-1399 (pickles as a plain tuple)", status := .proven
    prop := ``T12.IsoReduceWhole, thm := some ``T12.isoReduceWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: type(self) instead of tuple (Cls), self instead of tuple(self) (Self), the items unwrapped (Flat). difftest t12_isored." },
  { id := "datetime-pydatetime-isocalendar-reduce-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["IsoCalendarDate.__reduce__", "C iso_calendar_date_reduce"]
    statement := "IsoCalendarDate.__reduce__() agrees between the twins for every instance of the base class."
    source := "C/Python twins", status := .proven
    prop := ``T12.IsoReduceTwins, thm := some ``T12.isoReduceTwins_proven },
  { id := "datetime-pydatetime-timezone-init-subclass-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__init_subclass__"]
    statement := "class X(timezone, **kw) in Python runs the class body's __set_name__ hooks (the first exception ends it), then raises TypeError(\"type 'datetime.timezone' is not an acceptable base type\") without keywords, the multiple-values TypeError for cls=, and the unexpected-keyword TypeError for another keyword."
    source := "Py:2477-2478; gh-112451", status := .proven
    prop := ``T12.InitSubclassWhole, thm := some ``T12.initSubclassWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: an empty body (Pass), **kwargs accepted (Kw), a cls parameter that is not positional (Cls). difftest t12_tzsub." },
  { id := "datetime-pydatetime-timezone-init-subclass-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__init_subclass__"]
    statement := "Subclassing timezone fails the same way in both twins for every class body."
    source := "C/Python twins; gh-112451", status := .refuted
    prop := ``T12.InitSubclassTwins, thm := some ``T12.initSubclassTwins_refuted
    bug := some "datetime-pydatetime-timezone-init-subclass-hook"
    notes := "A raising __set_name__ in the body: RuntimeError in Python (hooks run first), TypeError in C (best_base). Narrowed: InitSubclassTwinsNoHook (proven)." },
  { id := "datetime-pydatetime-timezone-init-subclass-twins-nohook", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__init_subclass__"]
    statement := "Subclassing timezone without keywords raises TypeError in both twins when no __set_name__ hook raises."
    source := "C/Python twins; gh-112451", status := .proven
    prop := ``T12.InitSubclassTwinsNoHook, thm := some ``T12.initSubclassTwinsNoHook_proven },
  { id := "datetime-pydatetime-timezone-init-subclass-direct-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__init_subclass__"]
    statement := "timezone.__init_subclass__() called directly agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``T12.InitSubclassDirectTwins, thm := some ``T12.initSubclassDirectTwins_refuted
    bug := some "datetime-pydatetime-timezone-init-subclass-hook"
    notes := "Python raises the TypeError, C (object.__init_subclass__) returns None." },
  { id := "datetime-pydatetime-timezone-repr-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__repr__", "_get_class_module"]
    statement := "timezone.__repr__() is 'datetime.timezone.utc' (module from _get_class_module) for the utc singleton, else '<module>.<qualname>(<repr(offset)>)' or with ', <repr(name)>' for a named zone, the reprs' exceptions passed on in that order."
    source := "Py:2501-2519", status := .proven
    prop := ``T12.TzReprWhole, thm := some ``T12.tzReprWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: no utc branch (NoUtc), no module prefix (Prefix), name before offset (Order). difftest t12_tzrepr." },
  { id := "datetime-pydatetime-timezone-repr-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timezone.__repr__", "C timezone_repr"]
    statement := "timezone.__repr__() agrees between the twins under the default class attributes (__module__ 'datetime', qualname 'timezone')."
    source := "C/Python twins", status := .proven
    prop := ``T12.TzReprTwins, thm := some ``T12.tzReprTwins_proven },
  { id := "datetime-pydatetime-date-strftime-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.strftime"]
    statement := "date.strftime(fmt) is _wrap_strftime(self, fmt, self.timetuple()) over every C-library strftime: %z/%:z/%Z/%f/%G and the century directives expanded by the scan, the rest passed to the library; a format without % reaches the library unchanged."
    source := "Py:1122-1130; strftime docs", status := .proven
    prop := ``T12.DateStrftimeWhole, thm := some ``T12.dateStrftimeWhole_holds
    notes := "awaiting re-review. The library is an environment function (StrfLib). Wrong functions rejected in Lean and on 3.15.2: fields instead of timetuple (Fields), format not scanned (Raw), utctimetuple (Utc). difftest t12_dstrf (fake time.strftime)." },
  { id := "datetime-pydatetime-date-strftime-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["date.strftime", "C datetime_date_strftime_impl", "C wrap_strftime"]
    statement := "date.strftime agrees between the twins for every format and library."
    source := "C/Python twins", status := .refuted
    prop := ``T12.DateStrftimeTwins, thm := some ``T12.dateStrftimeTwins_refuted
    bug := some "datetime-strftime-bare-colon"
    notes := "Format 'abc%:': Python keeps the bare '%:', C refuses it." },
  { id := "datetime-pydatetime-time-strftime-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.strftime"]
    statement := "time.strftime(fmt) is _wrap_strftime over the dummy timetuple (1900, 1, 1, h, m, s, 0, 1, -1), so the century and %G answers never matter (year 1900)."
    source := "Py:1672-1684", status := .proven
    prop := ``T12.TimeStrftimeWhole, thm := some ``T12.timeStrftimeWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: 1970 dummy date (1970), weekday 1 (Wday), year 0 (Year0), format not scanned (Raw). difftest t12_tstrf." },
  { id := "datetime-pydatetime-time-strftime-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.strftime", "C datetime_time_strftime_impl", "C wrap_strftime"]
    statement := "time.strftime agrees between the twins for every format and library."
    source := "C/Python twins", status := .refuted
    prop := ``T12.TimeStrftimeTwins, thm := some ``T12.timeStrftimeTwins_refuted
    bug := some "datetime-strftime-bare-colon"
    notes := "Format 'abc%:', as for date.strftime." },
  { id := "datetime-pydatetime-tzinfo-fromutc-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.fromutc"]
    statement := "tzinfo.fromutc(dt) for every fallible utcoffset()/dst() (dst() possibly different at each call) and argument: TypeError for a non-datetime, ValueError for a foreign tzinfo, the callbacks' exceptions and None/type/range errors in call order, then in exact microseconds dt + d when utcoffset == dst, else dt + (o - d) and the second dst() d' (None: inconsistent ValueError) giving dt + (o - d) + d', each sum OverflowError out of range."
    source := "Py:1341-1366; tzinfo.fromutc docs", status := .proven
    prop := ``T12.FromutcWhole, thm := some ``T12.fromutcWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: dst() asked again when delta is 0 (Always), first dst() reused (Reuse), no tzinfo-is-self check (NoSelf), dt + utcoffset (3.15.2 only). difftest t12_fromutc." },
  { id := "datetime-pydatetime-tzinfo-fromutc-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.fromutc", "C tzinfo_fromutc"]
    statement := "tzinfo.fromutc agrees between the twins for every utcoffset()/dst()."
    source := "C/Python twins", status := .refuted
    prop := ``T12.FromutcTwins, thm := some ``T12.fromutcTwins_refuted
    bug := some "datetime-tzinfo-fromutc-second-dst-call"
    notes := "C always calls dst() a second time (:4222), Python only when utcoffset != dst; a tzinfo whose second dst() returns None separates them (ValueError in C, a value in Python). Narrowed: FromutcTwinsConstDst (proven)." },
  { id := "datetime-pydatetime-tzinfo-fromutc-twins-const", pyFile := "Lib/_pydatetime.py"
    pyFns := ["tzinfo.fromutc", "C tzinfo_fromutc"]
    statement := "tzinfo.fromutc agrees between the twins (value or exception class) when dst() is one constant in-range timedelta and utcoffset(dt) is in range."
    source := "C/Python twins", status := .proven
    prop := ``T12.FromutcTwinsConstDst, thm := some ``T12.fromutcTwinsConstDst_proven },
  { id := "datetime-pydatetime-timedelta-new-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["timedelta.__new__"]
    statement := "timedelta(...) in Python: TypeError for the first non-number argument; for every combination of int and float arguments (each float any double) the result is specTd: Python's * and + for days + weeks*7, seconds + (minutes*60 + hours*3600), microseconds + milliseconds*1000, then the value in microseconds 10**6 * (86400*int(whole(days)) + int(whole(frac(days)*86400.)) + whole seconds) + round_half_even(microseconds + (frac(seconds) + frac(frac(days)*86400.)) * 1e6) (an int microseconds keeps its whole seconds exactly and rounds float(m % 10**6) + usdouble), each step one binary64 operation, then the canonical (days, seconds, microseconds) with the day-range OverflowError; with 3.15.2 witnesses where two fractional sources meet."
    source := "timedelta docs (fractions combined, then rounded half-even); Py:657-768", status := .proven
    prop := ``T12.TimedeltaNewWhole, thm := some ``T12.timedeltaNewWhole_holds
    notes := "awaiting re-review (answers the second HOLLOW review: every combination of fractional sources is stated by specTd, written apart from the model as a value in microseconds; tdFinish_ofUs proves the model's divmod carries keep it). Wrong functions rejected in Lean on 3.15.2 witnesses, and the same mutation of _pydatetime differs on 3.15.2: usdouble dropped from the float branch (NoUsd: seconds=0.5, microseconds=0.0 gives 0), m + round(usdouble) in the int branch (RoundEach: seconds=2.5e-06, microseconds=1 gives 3), (seconds + minutes*60) + hours*3600 (Order: seconds=2.5e-06, minutes=1e-07, hours=2.5 gives 8us), int(milliseconds)*1000 (Milli: milliseconds=1.5 gives 1000), C's exact accumulation rounded once at the end (C: seconds=2.5e-06, hours=3.0, weeks=-3 gives 2us), daysecondsfrac dropped (DropFrac), int() instead of round (Trunc), half away from zero (HalfAway). difftest datetime_t12_diff.py t12_td (two to four fractional sources)." },
  { id := "datetime-pydatetime-fromtimestamp-core-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime._fromtimestamp"]
    statement := "datetime._fromtimestamp(t, utc, tz) for every C library (fallible gmtime/localtime, warnings), fromutc callback and timestamp: math.modf's PyFloat_AsDouble dispatch for every object (TypeError naming tp_name cut by %.50s to the whole characters whose UTF-8 fits in 50 bytes, without __float__/__index__; __float__ first: its exception, an exact float, a float subclass after a DeprecationWarning inside _pydatetime, TypeError for another type; else __index__ the same for ints; an int to the nearest double or OverflowError); for every double x, fromtsFloatSpec: modf, round half even of frac * 1e6 with a one-second carry, gmtime/localtime of the time_t floor, datetime(..., min(ss, 59), us, tz), tz.fromutc, or the unclamped fold probes at w - 86400.0 and w + trans seconds in local time; with 3.15.2 witnesses (leap second clamp and unclamped probe, Decimal, __index__, __float__ before __index__, wrong __float__ result, float-subclass DeprecationWarning, a fold, half-even rounding and carry, class names 'A'*60, 'é'*30 and 'A'*49+'é'+'B' cut to 'A'*50, 'é'*25 and 'A'*49)."
    source := "Py:1866-1907; fromtimestamp docs (fold, rounding); PyFloat_AsDouble Objects/floatobject.c:247-303", status := .proven
    prop := ``T12.FromtsWhole, thm := some ``T12.fromtsWhole_holds
    notes := "awaiting re-review (answers the second HOLLOW review: the no-__float__/__index__ TypeError is now \"must be real number, not %.50s\" of tp_name (Objects/floatobject.c:273-274, unicodeobject.c:2623-2661) through MathInt.tpNameCut 50, in floatAsDouble and in FromtsSpec, with three 3.15.2 witnesses; wrong functions FullName (uncut name, 'A'*60) and Chars (50 characters, 'é'*30) rejected in Lean; difftest draws ASCII and 2/3/4-byte class names around byte 50. Earlier: citations checked against 3.15.2 (whole :1866-1907, Windows return :1894-1895, probe :1897-1899, trans :1900-1904, tz.fromutc :1905-1906); every object timestamp goes through PyFloat_AsDouble's __float__/__index__ dispatch, each call fallible; the success path is stated for every double). Environment: TsEnv (gmtime, localtime as nine fields or an exception; warnings), Linux (the Windows early return is a stated scope limit). Wrong functions rejected in Lean on 3.15.2 witnesses: no min(ss, 59) clamp (NoClamp: a leap second is ValueError), probes clamped too (ClampProbe: 78796801 local is ValueError on 3.15.2), the previous model with TypeError for every object (Old: Decimal('1.5')), int() instead of round (Trunc), no negative carry (NoCarry), probe 24h ahead (Ahead). difftest t12_fromts on generated TZif zones (a leap-second zone included) with Decimal, Fraction and __float__/__index__ objects." },
  { id := "datetime-pydatetime-fromtimestamp-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromtimestamp", "_check_tzinfo_arg"]
    statement := "datetime.fromtimestamp(t, tz): TypeError (Python's message) for a tz that is neither None nor a tzinfo, before the timestamp is read; _fromtimestamp(t, False, None) for None; _fromtimestamp(t, True, tz) for a tzinfo."
    source := "Py:1910-1917", status := .proven
    prop := ``T12.FromtimestampWhole, thm := some ``T12.fromtimestampWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: fromtsPy now cuts the tp_name in PyFloat_AsDouble's TypeError to 50 UTF-8 bytes, %.50s, as FromtsSpec states; citation :1910-1917, _fromtimestamp takes __float__/__index__ objects). Wrong functions rejected in Lean and on 3.15.2: tz reads local time (Local), no tzinfo check (NoCheck: on 3.15.2 the check moves after the timestamp), C's message (Msg, Lean). difftest t12_fromts." },
  { id := "datetime-pydatetime-utcfromtimestamp-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.utcfromtimestamp"]
    statement := "datetime.utcfromtimestamp(t) first warns DeprecationWarning with its exact text at the caller's frame (stacklevel=2), whose exception ends the call, then is _fromtimestamp(t, True, None)."
    source := "Py:1920-1929", status := .proven
    prop := ``T12.UtcfromtimestampWhole, thm := some ``T12.utcfromtimestampWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: fromtsPy now cuts the tp_name in PyFloat_AsDouble's TypeError to 50 UTF-8 bytes, %.50s, as FromtsSpec states; citation :1920-1929, _fromtimestamp takes __float__/__index__ objects). Wrong functions rejected in Lean and on 3.15.2: stacklevel=1 (Stack), warning after the conversion (Late), C's text (Text, Lean). difftest t12_fromts (warn error/record)." },
  { id := "datetime-pydatetime-timestamp-whole", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.timestamp"]
    statement := "datetime.timestamp(): naive, _mktime()'s exception or float(s) + us / 1e6; aware, (self - _EPOCH)'s exception or its exact value in seconds correctly rounded; with 3.15.2 witnesses in a fold and a gap for both folds, microseconds, and an aware offset."
    source := "Py:2064-2070; timestamp docs", status := .proven
    prop := ``T12.TimestampWhole, thm := some ``T12.timestampWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: microseconds dropped (NoUs), fold ignored (NoFold), aware read as local (Naive). difftest t12_tstamp." },
  { id := "datetime-pydatetime-fromtimestamp-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromtimestamp", "datetime._fromtimestamp", "C datetime_datetime_fromtimestamp_impl", "C datetime_from_timestamp", "C datetime_from_timet_and_us"]
    statement := "fromtimestamp agrees between the twins (value or exception class) for every C library, timestamp and tz."
    source := "C/Python twins", status := .refuted
    prop := ``T12.FromtimestampTwins, thm := some ``T12.fromtimestampTwins_refuted
    bug := some "datetime-pydatetime-fromtimestamp-int-via-float"
    notes := "fromtimestamp(2**63 - 1) with glibc: OverflowError in Python (the int becomes the double 2**63), OSError in C. Fixed on main." },
  { id := "datetime-pydatetime-fromtimestamp-twins-small", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.fromtimestamp", "datetime._fromtimestamp", "C datetime_from_timet_and_us", "C local"]
    statement := "fromtimestamp agrees between the twins for every int timestamp below 2**53 and every C library."
    source := "C/Python twins", status := .refuted
    prop := ``T12.FromtimestampTwinsSmall, thm := some ``T12.fromtimestampTwinsSmall_refuted
    bug := some "datetime-pydatetime-mktime-leap-second"
    notes := "A leap-second localtime: one day after the leap second Python's fold probe builds second 60 (ValueError), C's local() accepts it. The narrowed twin (no second 60, |t| < 2**53) is open: it needs the double rounding of modf/round against _PyTime_ObjectToTimeval and the probe arithmetic of dtSubPy against utc_to_seconds." },
  { id := "datetime-pydatetime-utcfromtimestamp-warning-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.utcfromtimestamp", "C datetime_datetime_utcfromtimestamp_impl"]
    statement := "utcfromtimestamp's DeprecationWarning has the same text and frame in both twins."
    source := "C/Python twins", status := .refuted
    prop := ``T12.UtcWarningTwins, thm := some ``T12.utcWarningTwins_refuted
    bug := some "datetime-utcfromtimestamp-warning-text"
    notes := "fromtimestamp(t, datetime.UTC) in Python, fromtimestamp(timestamp, datetime.UTC) in C; both at the caller's frame." },
  { id := "datetime-pydatetime-timestamp-aware-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.timestamp", "C datetime_timestamp"]
    statement := "timestamp() of an aware datetime agrees between the twins for every valid datetime and tzinfo environment."
    source := "C/Python twins", status := .proven
    prop := ``T12.TimestampAwareTwins, thm := some ``T12.timestampAwareTwins_proven },
  { id := "datetime-pydatetime-timestamp-naive-twins", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.timestamp", "C datetime_timestamp"]
    statement := "timestamp() of a naive datetime is the same double in both twins whenever _mktime() and local_to_seconds agree on a value below 2**53."
    source := "C/Python twins", status := .refuted
    prop := ``T12.TimestampNaiveTwins, thm := some ``T12.timestampNaiveTwins_refuted
    bug := some "datetime-timestamp-minus-one-sentinel"
    notes := "Under a local offset of +24:00:01 (TZ='UTC-24:00:01' on glibc), naive datetime(1, 1, 1, fold=1): both compute u1 = -1 (C's scale), Python returns -62135683201.0, C's unconditional seconds == -1 test (:7112-7113) returns NULL without an exception (SystemError). Narrowed: datetime-pydatetime-timestamp-naive-twins-nosentinel (proven). Where _mktime and local_to_seconds disagree (a leap-second zone) is MktimeLocalTwinsAll, refuted." },
  { id := "datetime-pydatetime-timestamp-naive-twins-nosentinel", pyFile := "Lib/_pydatetime.py"
    pyFns := ["datetime.timestamp", "C datetime_timestamp"]
    statement := "timestamp() of a naive datetime is the same double in both twins whenever _mktime() and local_to_seconds agree on a value below 2**53 other than C's sentinel -1 (before the epoch subtraction)."
    source := "C/Python twins (narrows datetime-pydatetime-timestamp-naive-twins)", status := .proven
    prop := ``T12.TimestampNaiveTwinsNoSentinel, thm := some ``T12.timestampNaiveTwinsNoSentinel_proven },
  { id := "datetime-c-truediv-delta-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C truedivide_timedelta_timedelta"]
    statement := "For every pair of valid timedeltas (subclass instances through their struct fields), timedelta / timedelta in C is ZeroDivisionError('division by zero') for a zero divisor, 0.0 or -0.0 (the divisor's sign) for a zero dividend, and otherwise the exact quotient of the microsecond counts correctly rounded, never OverflowError; with the 3.15.2 witness timedelta(512989051, 56607, 467920) / timedelta(0, 8, 529982) == 5196054817349.846."
    source := "timedelta docs (t2 / t3 is a float); long_true_divide, longobject.c:4601 (correctly rounded); :2414-2434", status := .proven
    prop := ``T12.TruedivDeltaCWhole, thm := some ``T12.truedivDeltaCWhole_holds
    notes := "awaiting re-review. long_true_divide is taken at its documented result (intTrueDiv); its digit mirror is the open longobj-true-divide-rounds. Wrong functions rejected in Lean and on 3.15.2: float(a_us) / float(b_us) (Fdiv: 5196054817349.845 on the witness), floor division (Floor), operands swapped (Swap: timedelta(1) / timedelta(0) would be 0.0), +0.0 for a zero dividend (Sign: timedelta(0) / timedelta(microseconds=-1) is -0.0). difftest datetime_diff.py t13_truediv." },
  { id := "datetime-c-truediv-delta-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C truedivide_timedelta_timedelta", "timedelta.__truediv__"]
    statement := "timedelta / timedelta is the same double or exception in both twins for every pair of timedeltas whose class does not override _to_microseconds."
    source := "C/Python twins", status := .proven
    prop := ``T12.TruedivDeltaTwins, thm := some ``T12.truedivDeltaTwins_proven },
  { id := "datetime-c-total-seconds-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C delta_total_seconds"]
    statement := "For every valid timedelta (subclass instances included; their properties are never read), total_seconds() in C is toUs / 10**6 correctly rounded to a double and never raises; on 3.15.2 timedelta(933969, 13107, 194936).total_seconds() is 80694934707.19493 and timedelta.min.total_seconds() is -86399999913600.0."
    source := "timedelta docs (total_seconds); :3032-3053", status := .proven
    prop := ``T12.TotalSecondsCWhole, thm := some ``T12.totalSecondsCWhole_holds
    notes := "awaiting re-review. Wrong functions rejected in Lean and on 3.15.2: float(us) / 1e6 (Fdiv: 80694934707.19495), floor division (Floor), microseconds dropped (NoUs). difftest datetime_t12_diff.py t12_total (impl c)." },
  { id := "datetime-c-timezone-repr-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C timezone_repr"]
    statement := "repr() of a C timezone, for every outcome of repr(offset) and repr(name): 'datetime.timezone.utc' for the utc singleton without calling either; 'datetime.timezone(<repr(offset)>)' without a name; 'datetime.timezone(<repr(offset)>, <repr(name)>)' with one, the offset's repr first, either's exception ending the call; on 3.15.2 repr(timezone(timedelta(hours=1), 'a%b')) is \"datetime.timezone(datetime.timedelta(seconds=3600), 'a%b')\"."
    source := ":4413-4429; timezone docs", status := .proven
    prop := ``T12.TzReprCWhole, thm := some ``T12.tzReprCWhole_holds
    notes := "awaiting re-review. tp_name is 'datetime.timezone' and the C type is not subclassable (no Py_TPFLAGS_BASETYPE), so a subclass's name never reaches it. Wrong functions rejected in Lean and on 3.15.2: no utc branch (NoUtc), __qualname__ for tp_name (Qual: 'timezone.utc'), the name's repr before the offset's (Order: an offset repr raising TypeError and a name repr raising ValueError gives TypeError on 3.15.2). difftest datetime_t12_diff.py t12_tzrepr (impl c)." },
  { id := "datetime-c-timestamp-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_timestamp"]
    statement := "datetime.timestamp() in C for every C library and tzinfo: aware, datetime_subtract(self, epoch)'s exception or that timedelta's exact value in seconds correctly rounded; naive, local_to_seconds' exception; SystemError ('... returned NULL without setting an exception', Objects/call.c:34) when local_to_seconds computes the value -1 (its sentinel, before the epoch subtraction); otherwise that value s (minus the epoch) as the double (double)s + us / 1e6; with 3.15.2 witnesses in the America/New_York fold and gap for both folds, microseconds under UTC, naive 1969-12-31 23:59:59 under UTC (-1.0), an aware UTC+1 datetime, and datetime(1, 1, 1, fold=1) under TZ='UTC-24:00:01' (SystemError)."
    source := ":7083-7118 (sentinel :7112-7113, value :7114-7115, delta_total_seconds :7100); :7032-7077; timestamp docs", status := .proven
    prop := ``T12.TimestampCWhole, thm := some ``T12.timestampCWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: timestampC now mirrors the unconditional seconds == -1 test, so a value of -1 that local_to_seconds legitimately computes (u1 under an offset of +24:00:01) is SystemError, stated and witnessed; citations rechecked: delta_total_seconds :7100, the -1 test :7112-7113, the double :7114-7115). The local time zone is the localtime environment (TsEnv), as in datetime-pydatetime-timestamp-whole; local_to_seconds is its own model (localToSecondsC over localC). Wrong functions rejected in Lean and on 3.15.2: no sentinel test, the previous model (NoSentinel: SystemError on 3.15.2 under TZ='UTC-24:00:01'), the sentinel read after the epoch subtraction (UnixSentinel: naive 1969-12-31 23:59:59 under UTC is -1.0), microseconds dropped (NoUs), fold ignored (NoFold), aware read as local (Naive). difftest datetime_t12_diff.py t12_tstamp (impl c; zones with offsets 86400..86401 and year-1 datetimes)." },
  { id := "datetime-c-tzinfo-fromutc-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C tzinfo_fromutc"]
    statement := "tzinfo.fromutc(dt) in C for every argument object, datetime subclass instances included, every fallible utcoffset()/dst() (dst() possibly different at each call) and every subclass constructor: TypeError('fromutc: argument must be a datetime'), ValueError('fromutc: dt.tzinfo is not self'); the tzinfo's utcoffset()/dst() get the argument object itself (a subclass's own utcoffset, dst, __add__, __sub__ are never called), their exceptions and None ('fromutc: non-None utcoffset() result required' / 'fromutc: non-None dst() result required'), type and range errors in call order; then dt + (o - d): normalize_datetime's OverflowError before any constructor runs, else for a subclass its constructor called once with eight positional fields and dt's tzinfo and no fold keyword, its exception ending the call and any object it returns (a non-datetime included) handed to the always-made second dst(): its exception, None ('fromutc: tz.dst() gave inconsistent results; cannot convert'), type or range error, zero (that object returned as is), or d' added in the object's own type, undefined for a non-datetime (gh-145166); for datetime itself in exact microseconds, dt + (o - d) + d' with fold 0."
    source := ":4179-4249 (None -> Inconsistent :4225-4226, delta_bool :4227-4232); :6241-6266, :1287-1314, :1254-1285, :6216-6225; tzinfo.fromutc docs", status := .proven
    prop := ``T12.FromutcCWholeObj, thm := some ``T12.fromutcCWholeObj_holds
    notes := "awaiting re-review (answers the HOLLOW review: the argument is now an object of any datetime type, fromutcObjC over DtType/DtAny as in SubObj, with the subclass constructor's result, any object, carried to the second dst() and the second addition; fromutcObjC_base equates it with the exact-datetime model fromutcC; FromutcCSpec's citations corrected to :4225-4226 and :4227-4232). On 3.15.2: D.__new__ returning 'X' and a zero second dst() makes fromutc return 'X'; returning datetime(1999, 5, 5, 3) and dst() +1h gives the naive datetime(1999, 5, 5, 4, 0); overrides of utcoffset/dst/__add__ are ignored (14:00 where _pydatetime gives 19:00). Wrong functions rejected in Lean and on 3.15.2: the previous exact-datetime scope (Exact: 'X' is returned, not a datetime), PR #145181's PyDateTime_Check (Checked: no TypeError on 3.15.2), the second addition in Py_TYPE(dt) (FirstType: the swap case gives 04:00 in datetime, not 03:00 again), the fold passed to the constructor (Fold: fold=1 gives fold 0 and no fold keyword), and for datetime itself Python's order without the second dst() when utcoffset == dst (PyOrder), first dst() reused (Reuse), no tzinfo-is-self check (NoSelf), Python's messages (PyMsg). difftest datetime_t12_diff.py t12_fromutc (impl c) and t13_fromutc_sub (exact, plain, overriding, str-, datetime- and raising-constructor subclasses)." },
  { id := "datetime-c-tzinfo-fromutc-obj-defined", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C tzinfo_fromutc", "C add_datetime_timedelta"]
    statement := "No argument makes C tzinfo.fromutc read memory it does not own: the object the first addition returns is a datetime whenever the second addition reads it."
    source := "no crash from pure Python code; :4228-4229, :6262-6265", status := .refuted
    prop := ``T12.FromutcObjDefined, thm := some ``T12.fromutcObjDefined_refuted
    bug := some "datetime-subclass-arith-result-type-confusion"
    notes := "D.__new__ returning 1 for eight arguments, utcoffset() +2h, dst() +1h: the second add_datetime_timedelta casts 1 to PyDateTime_DateTime * (gh-145166, open; PR #145181 open). OverflowError('date value out of range') from the garbage fields on 3.15.2, a segfault in one run on main." },
  { id := "datetime-c-freplacement-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C make_freplacement"]
    statement := "make_freplacement (%f) is C's '%06d' of the struct's microsecond for every time or datetime (subclass instances included) and every three microsecond bytes the struct can hold, so every n in 0..2**24-1 (pickle state is not range-checked): six digits below 10**6, all seven below 10**7, all eight above; '000000' for any other object whatever its struct holds; on 3.15.2 time(b'\\x00\\x00\\x00\\x0fB@') gives '1000000' and the datetime with bytes ff ff ff '16777215'; through wrap_strftime, datetime(2020, 1, 1, 0, 0, 0, 5).strftime('%f|%%f|%%%f') hands '000005|%%f|%%000005' to time.strftime."
    source := "strftime docs (%f: microsecond, zero-padded to 6 digits); :1863-1874; Include/datetime.h:130-133, :142-145; :4678-4707, :5455-5484", status := .proven
    prop := ``FreplacementCWhole, thm := some ``freplacementCWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: the field is the struct's three bytes, FView.b0..b2, so every 24-bit value the pickle-state constructors accept unchecked is stated; neither twin range-checks state, Py:1776, :2429 assemble the same bytes, so no finding). Wrong functions rejected in Lean and on 3.15.2: us % 10**6 (Mod: time(b'\\x00\\x00\\x00\\x0fB@') is '1000000', not '000000'), cut to six characters (Cut), clamped to 999999 (Clamp), bytes little-endian (Endian), %d without padding (NoPad: '5'), %03d of milliseconds (Ms), the struct read for a date too (Any), no PyTime_Check branch (Time: time(1, 2, 3, 40) gives '000040'). difftest datetime_diff.py t13_freplace (constructor and pickle-state objects, us up to 2**24-1)." },
  { id := "datetime-c-freplacement-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C make_freplacement", "_wrap_strftime"]
    statement := "%f is the same replacement in both twins for every date, time and datetime whose class keeps the inherited microsecond, for every microsecond 0 <= us < 2**24 a struct (or Python's __setstate) can hold."
    source := "C/Python twins", status := .proven
    prop := ``FreplacementTwins, thm := some ``freplacementTwins_proven },
  { id := "datetime-c-freplacement-override-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C make_freplacement", "_wrap_strftime"]
    statement := "%f is the same replacement in both twins for every object, a subclass defining microsecond included."
    source := "C/Python twins", status := .refuted
    prop := ``FreplacementOverrideTwins, thm := some ``freplacementOverrideTwins_refuted
    bug := some "datetime-strftime-ignores-utcoffset-override"
    notes := "class D(date): microsecond = 7: D(2020, 1, 1).strftime('%f') is '000007' in Python (getattr), '000000' in C (neither PyTime_Check nor PyDateTime_Check); a datetime subclass with a microsecond property gives the property in Python, the struct in C." },
  { id := "datetime-c-zreplacement-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C make_Zreplacement", "C call_tzname"]
    statement := "make_Zreplacement (%Z) for every struct and every outcome of tzname(): '' without a tzinfo member or with None there (no call); the call's exception; '' for None; TypeError for a non-str; an exact str, or a str subclass that keeps str.replace, with every % doubled; a str subclass with its own replace: that method's exception, its str result as it is, or TypeError('tzname.replace() did not return a string') for another type (both seen on 3.15.2)."
    source := ":1820-1860, :1597-1620", status := .proven
    prop := ``ZreplacementCWhole, thm := some ``zreplacementCWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: tzname()'s result may be a str subclass whose own replace runs, its exception and non-str result included; the model inside wrap_strftime is this one on an exact str, makeZreplacementViewC_obj). Wrong functions rejected in Lean and on 3.15.2: str.replace always (Exact: replace returning 'Q%' gives 'Q%'), no PyUnicode_Check of the replacement (NoCheck: replace returning 5 is TypeError), % not doubled (NoEscape). difftest datetime_diff.py t13_zrepl." },
  { id := "datetime-c-zreplacement-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C make_Zreplacement", "_wrap_strftime"]
    statement := "For every object whose class keeps tzname and every tzname() outcome, %Z agrees between the twins: the same string when Python's replacement is a str; when it is another type C raises TypeError at once and Python's ''.join raises TypeError; every other exception of the same class."
    source := "C/Python twins", status := .proven
    prop := ``ZreplacementTwins, thm := some ``zreplacementTwins_proven },
  { id := "datetime-c-tzinfo-getters-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C time_tzinfo", "C datetime_tzinfo"]
    statement := "The C tzinfo getters give None for a naive struct (hastzinfo 0) whatever lies where an aware struct keeps the member, the member for an aware one, and so, for every tzinfo argument of the constructors and of unpickling (hastzinfo = tzinfo is not None), that argument, as the Python property does."
    source := ":4649-4654, :5426-5431; :1210-1240 (:1234-1236), :1318-1345 (:1339-1341), :4678-4707 (:4695-4697), :5455-5484 (:5472-5474); Py:1507-1510, :1856-1859", status := .proven
    prop := ``TzinfoGetCWhole, thm := some ``tzinfoGetCWhole_holds
    notes := "awaiting re-review (answers the HOLLOW review: new_time_ex2's member assignment is cited :1339-1341 in tzSlotOf and here, and every constructor citation was rechecked against 3.15.2: new_datetime_ex2 :1210-1240 with the member at :1234-1236, the pickle paths :4695-4697 and :5472-5474, tp_alloc(type, aware) :1331, :1226, :4688, :5465; the Python properties are Py:1507-1510 and :1856-1859). Wrong functions rejected in Lean and on 3.15.2: the member read without HASTZINFO (Member: a naive struct's trailing bytes), always None (None: time(tzinfo=timezone.utc).tzinfo is timezone.utc), the test inverted (Neg). difftest datetime_diff.py t13_tzget (constructor and pickle paths)." },
  { id := "datetime-c-from-timet-and-us-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_from_timet_and_us", "C local", "C utc_to_seconds"]
    statement := "datetime_from_timet_and_us(datetime, f, timet, us, tzinfo) for every C library (fallible gmtime/localtime giving struct tm fields), time_t, microsecond and tzinfo: the converter's failure; with gmtime or a tzinfo, datetime(tm_year + 1900 evaluated in int, ..., min(59, tm_sec), us) with fold=0; with localtime and no tzinfo, the fold probe in local seconds (utc_to_seconds of the result, local() at timet - 86400 and, when transition = rs - probe - 86400 < 0, at timet + transition, probes unclamped, equality giving fold=1); with 3.15.2 witnesses (America/New_York fold, leap-second zone 78796800/78796801/78883200 local and UTC, the year 2**31 reported as -2147483648)."
    source := ":5614-5661, :5588-5607, :5571-5585", status := .proven
    prop := ``T12.FromTimetUsC, thm := some ``T12.fromTimetUsC_proven
    notes := "Environment: TsEnv (gmtime/localtime as struct tm fields with the exact tm_year + 1900, or an exception); cls is datetime (scope limit, as for the Python twin). Wrong functions rejected in Lean on 3.15.2 witnesses: no leap-second clamp (NoClamp: 78796800 UTC), no fold probe (NoFold: New York 1604212200), year without the int overflow (NoWrap: 67767976233532800), probes built with the constructor's checks as in Python (Checked: leap zone 78796801 is a datetime in C), first probe a day ahead (Ahead). difftest datetime_t12_diff.py t12_fromts impl c (generated TZif zones, leap zone, years near 2**31)." },
  { id := "datetime-c-from-timestamp-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_from_timestamp", "C datetime_from_timet_and_us"]
    statement := "datetime_from_timestamp(datetime, f, timestamp, tzinfo) for every C library, flag, tzinfo and timestamp: an int is the time_t with 0 microseconds (OverflowError outside 64 bits); an object with __index__ goes that way first whatever its __float__, an OverflowError out of __index__ or its deprecation warning replaced by the time_t message, other exceptions passed, an int subclass warned about, another type TypeError; otherwise PyFloat_AsDouble's __float__ outcomes or the TypeError naming tp_name cut to 50 bytes; NaN ValueError('Invalid value NaN (not a number)'); every other double through exactly Python's modf/round-half-even/carry/time_t conversion (pyTimeval, proven equal to pytime_double_to_denominator for every double); with 3.15.2 witnesses (half-even and carry at 0.9999995, -0.9999995, 1.5e-06, 2.5e-06, -1.5e-06, 5e-07, -0.0, 2.0**63, inf, -2.0**63, __float__ 1.25 with __index__ 7 giving 7 s, __index__ raising OverflowError)."
    source := ":5671-5682; _PyTime_ObjectToTimeval Python/pytime.c:530-534, :453-480, :405-450, :369-377, :204-221", status := .proven
    prop := ``T12.FromTimestampC, thm := some ``T12.fromTimestampC_proven
    notes := "objToTimeval now replaces an OverflowError raised by __index__ itself (pytime.c:214-219; a user subclass of OverflowError is out of scope). Wrong functions rejected in Lean on 3.15.2 witnesses: __float__ before __index__ (FloatFirst: the FI object), __index__'s OverflowError kept (KeepOverflow), round half away (HalfAway: 2.5e-06), truncation (Trunc: 0.9999995). difftest datetime_t12_diff.py t12_fromts impl c (__index__ raising OverflowError added)." },
  { id := "datetime-c-fromtimestamp-impl-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_fromtimestamp_impl", "C check_tzinfo_subclass", "C datetime_from_timestamp"]
    statement := "datetime.fromtimestamp(timestamp, tz) in C for every C library, fallible fromutc callback, timestamp and tz: TypeError naming the type for a tz that is neither None nor a tzinfo, before the timestamp is read; None: datetime_from_timestamp with localtime; a tzinfo: datetime_from_timestamp with gmtime then tz.fromutc, whose exception or result is the result, localtime never read; with 3.15.2 witnesses (New York fold, leap zone 78796801, fromutc raising, tz=5 with a NaN timestamp)."
    source := ":5783-5803, :1489-1498", status := .proven
    prop := ``T12.FromtimestampImplC, thm := some ``T12.fromtimestampImplC_proven
    notes := "Wrong functions rejected in Lean and on 3.15.2: the tz path in local time (Local), the timestamp read before the tz check (LateCheck: NaN with tz=5 is TypeError), no fromutc (NoFromutc: a raising fromutc), Python's message (PyMsg). difftest datetime_t12_diff.py t12_fromts impl c." },
  { id := "datetime-c-utcfromtimestamp-impl-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_utcfromtimestamp_impl", "C datetime_from_timestamp"]
    statement := "datetime.utcfromtimestamp(timestamp) in C: the DeprecationWarning with C's text at the caller's frame first, its exception ending the call before the timestamp is read, then datetime_from_timestamp with gmtime and no tzinfo (localtime never read); with 3.15.2 witnesses (an error filter with a NaN timestamp, a leap second, the year 2**31, __index__ before __float__)."
    source := ":5831-5844", status := .proven
    prop := ``T12.UtcfromtimestampImplC, thm := some ``T12.utcfromtimestampImplC_proven
    notes := "Warnings are the fallible effect TsEnv.warn. Wrong functions rejected in Lean and on 3.15.2: the warning after the conversion (Late: NaN under an error filter), one frame higher (Stack), local time (Local), Python's text (PyText). difftest datetime_t12_diff.py t12_fromts kind utc impl c (warn error/record)." },
  { id := "datetime-c-date-strftime-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_date_strftime_impl", "C wrap_strftime"]
    statement := "date.strftime(format) in C for every receiver, outcome of self.timetuple(), format and C library: timetuple()'s exception first, then wrap_strftime(self, format, tuple, self) (self as the tzinfo methods' argument), then the library's strftime of the rewritten format and that same tuple; a format without % reaches the library unchanged; with 3.15.2 witnesses ('abc%:' kept, date(99, 1, 2) '%Y|%F|%C|%G' as '0099|0099-%m-%d|00|0099', an aware datetime's %z/%Z, a subclass's timetuple())."
    source := ":3664-3679, :1884-2066", status := .proven
    prop := ``T12.DateStrftimeC, thm := some ``T12.dateStrftimeC_proven
    notes := "The library's strftime is StrfLib (any function, may raise); the format is a str (clinic). Wrong functions rejected in Lean and on 3.15.2: the fields' tuple (Fields: a timetuple() override), no wrap_strftime (Raw), Python's scan (PyScan: 'abc%:'), the UTC tuple (Utc). difftest datetime_t12_diff.py t12_dstrf impl c." },
  { id := "datetime-c-time-strftime-whole", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_time_strftime_impl", "C wrap_strftime"]
    statement := "time.strftime(format) in C for every time, tzinfo environment, format and C library: the tuple (1900, 1, 1, hour, minute, second, 0, 1, -1), wrap_strftime(self, format, tuple, None), then the library's strftime of the rewritten format and that tuple; the century answers never matter; with 3.15.2 witnesses ('abc%:' kept, %f/%z/%Z of a naive and an aware time)."
    source := ":4976-4999, :1884-2066", status := .proven
    prop := ``T12.TimeStrftimeC, thm := some ``T12.timeStrftimeC_proven
    notes := "Wrong functions rejected in Lean and on 3.15.2: a 1970 date (1970), weekday 3 (Wday), year 0 (Year0: '%Y' rewritten as '0000' under the normalization), Python's scan (PyScan), no wrap_strftime (Raw). difftest datetime_t12_diff.py t12_tstrf impl c." },
  { id := "datetime-fromtimestamp-utc-float-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_datetime_fromtimestamp_impl", "C datetime_datetime_utcfromtimestamp_impl", "C datetime_from_timestamp", "C datetime_from_timet_and_us", "datetime.fromtimestamp", "datetime.utcfromtimestamp", "datetime._fromtimestamp"]
    statement := "For every double x, fromutc callback and C library whose tm_year is an int: fromtimestamp(x, tz) with a tzinfo agrees between the twins (value or exception class), and so does utcfromtimestamp(x) when the deprecation warning does not raise; both take the same time_t and microseconds for every double (C's pytime_double_to_denominator with ROUND_HALF_EVEN equals Python's modf/round/carry/time_t value for value)."
    source := "C/Python twins (narrows datetime-pydatetime-fromtimestamp-twins to floats on the UTC path)", status := .proven
    prop := ``T12.FromtimestampUtcTwins, thm := some ``T12.fromtimestampUtcTwins_proven },
  { id := "datetime-fromtimestamp-obj-twins", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_from_timestamp", "datetime._fromtimestamp"]
    statement := "fromtimestamp of an object with __float__ and __index__ agrees between the twins."
    source := "C/Python twins", status := .refuted
    prop := ``T12.FromtimestampObjTwins, thm := some ``T12.fromtimestampObjTwins_refuted
    bug := some "datetime-fromtimestamp-index-before-float"
    notes := "__float__ returning 1.25 and __index__ returning 7: Python 00:00:01.25 (math.modf calls __float__), C 00:00:07 (PyIndex_Check first). Still on main." },
  { id := "datetime-c-fromtimestamp-year-message", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C datetime_from_timet_and_us", "C datetime_datetime_utcfromtimestamp_impl"]
    statement := "utcfromtimestamp's out-of-range year ValueError names the year the C library returned (tm_year an int)."
    source := "undisputed invariant (no signed overflow); check_date_args message", status := .refuted
    prop := ``T12.FromtimestampYearMessage, thm := some ``T12.fromtimestampYearMessage_refuted
    bug := some "datetime-tm-year-int-overflow"
    notes := "utcfromtimestamp(67767976233532800): glibc's tm_year is 2**31 - 1900; tm.tm_year + 1900 overflows int (:5623), and the 3.15.2 build reports year -2147483648." },
  { id := "strptime-seqtore-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.__seqToRE"]
    statement := "__seqToRE(to_convert, directive, altregex) for all texts: '' when there is no value or all are empty, also with an altregex; otherwise '(?P<directive>...)' around the values, longest first and those of one length in the order they came, each with a backslash before every character that re.escape escapes, joined with '|', and then '|' and altregex as it is, if there is one."
    source := "_strptime.py:433-451; Lib/re/__init__.py (escape)", status := .proven
    prop := ``SeqToREBody, thm := some ``seqToREBody_proven
    notes := "StrptimeSpec.lean; seqToRE_unique: one function satisfies it. Values are str. Wrong functions refuted: always '', the given order, altregex escaped, altregex dropped, the reverse order among values of one length. difftest datetime_strptime_diff.py slt_seq." },
  { id := "strptime-julian-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_calc_julian_from_U_or_W"]
    statement := "_calc_julian_from_U_or_W for all ints: for a year from 1 to 9999, week 1 starts at the first Monday of January (the first Sunday when weeks start on Sunday), week w starts 7 * (w - 1) days later, and the result is the day of the year of the weekday asked for in that week, 0 or less before January 1; week 0 is the week before week 1, but in a year that starts with week 1 it is week 1 itself. For any other year it is the ValueError of date(year, 1, 1), or its OverflowError when the year does not fit a C int."
    source := "_strptime.py:513-531; time.strftime %U and %W docs", status := .proven
    prop := ``JulianBody, thm := some ``julianBody_proven
    notes := "StrptimeSpec.lean; calcJulian_unique. date is the one of _datetime. In a year that starts with week 1 the regular expression lets week 0 through and the date is one of week 1, as the body does. Wrong functions refuted: one week late, week 0 always taken as week 1, always an exception, weeks that always start on Monday. difftest datetime_strptime_diff.py slt_julian." },
  { id := "strptime-parse-tz-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_parse_tz"]
    statement := "_parse_tz(tzname, gmtoff, gmtoff_fraction) for None or any str and all ints: an offset of gmtoff seconds and gmtoff_fraction microseconds strictly inside one day either way gives a timezone with exactly that offset and with the name if it is not empty; None and '' give one without a name, which is timezone.utc itself for no offset. An offset of a day or more is the ValueError of timezone, and one that no timedelta holds is an OverflowError."
    source := "_strptime.py:822-827; Modules/_datetimemodule.c (new_timezone, timedelta)", status := .proven
    prop := ``ParseTzBody, thm := some ``parseTzBody_proven
    notes := "StrptimeSpec.lean; parseTz_unique. timedelta and timezone are those of _datetime. The ValueError text ends with the repr of the offset and is modelled as '~'. Wrong functions refuted: the name dropped, the microseconds dropped, the sign dropped, an empty name kept, UTC for an offset of a day. difftest datetime_strptime_diff.py slt_parse_tz." },
  { id := "strptime-pattern-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.pattern"]
    statement := "TimeRE.pattern(format) for every str, every mapping and every world: each of \\ . ^ $ * + ? ( ) { } [ ] | gets a backslash, then each longest run of white space becomes \\s+, then each apostrophe becomes ['ʼ]; then from left to right each % with what follows it (flags -_0^#, a width, O or E, a colon or a backslash, one character that is no newline, each as long as it can be) is replaced by its entry in the mapping, and the first one that has none is a KeyError with that directive. Then, with none of the directives Y, y and G, a d is the ValueError about a day of month without a year, and otherwise an e gives the DeprecationWarning, whose exception is the outcome."
    source := "_strptime.py:453-500", status := .proven
    prop := ``PatternBody, thm := some ``patternBody_proven
    notes := "StrptimeWhole.lean, StrptimePatSpec.lean, StrptimeCoreSpec.lean, StrptimeWrong.lean. What leaves the file (_getlang, time.tzname and time.daylight, LocaleTime(), the truth of the argument, warnings.warn, re.compile, the match) is any function of the state that can raise and change anything. pattern_unique. Limits: no lone surrogates, no subclass of str. A directive with a flag or a width, such as %-d, is looked up with it, so it is a KeyError. Wrong functions refuted: always '', no warning for %e, the warning also with a year, the KeyError made a ValueError, an unknown directive kept, the exception of the warning dropped. strptime-day-needs-year is the bug that O forms such as %Od are not seen by these checks." },
  { id := "strptime-time-re-init", pyFile := "Lib/_strptime.py"
    pyFns := ["TimeRE.__init__"]
    statement := "TimeRE(locale_time) for every LocaleTime and every world: an argument that is false, or none, is replaced by a new LocaleTime(), and the exception of its truth test or of LocaleTime() is the outcome. Then the mapping is the table of baseEntry: every key with its regular expression, the names of the locale through __seqToRE, the months without the empty name of month 0 and with what _fixmonths adds, the O keys with LC_alt_digits or, without them, two digits. Then D, F, T, R, r, X, x and c are set in this order to pattern() of %m/%d/%y, %Y-%m-%d, %H:%M:%S, %H:%M and the four formats of the locale, where each sees the ones before it, and an exception (KeyError for an unknown directive, ValueError for %d without a year) is the outcome. No other key is there."
    source := "_strptime.py:343-431", status := .proven
    prop := ``TimeREInitBody, thm := some ``timeREInitBody_proven
    notes := "StrptimeWhole.lean, StrptimePatSpec.lean, StrptimeCoreSpec.lean, StrptimeWrong.lean. What leaves the file (_getlang, time.tzname and time.daylight, LocaleTime(), the truth of the argument, warnings.warn, re.compile, the match) is any function of the state that can raise and change anything. init_unique. The LocaleTime has lists of str and str formats, as LocaleTime.__init__ makes them (strptime-locale-init-exact); timezone is in the order its sets are iterated. __seqToRE is strptime-seqtore-exact, _fixmonths strptime-fixmonths-exact, pattern strptime-pattern-exact. Wrong functions refuted: a false argument used, full names for %a, a bad locale format left out, a key for every directive." },
  { id := "strptime-core-exact", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime"]
    statement := "_strptime after the match, for every LocaleTime and all groups in the order of the pattern. Each group in turn: Y, G, m, d, H, M, S, j, U, W, V as numbers (m, d, H, I, M, S, y, C by the alternative digits first); y below 69 is 20yy and otherwise 19yy, with C it is 100 * C + y; I with the second am_pm name adds 12, and 12 is 0 without it; f is padded to six digits; the names by their position in lower case; w and u as Monday 0; z and :z as sign, hours, minutes, seconds and fraction, with 'Inconsistent use of :'; Z as the position of the name, which is not used when both names are the same with daylight saving time, except for utc and gmt. An exception of one ends it. Then the refused combinations with their texts in this order: %G with %j, %G without %V or a weekday, %V without %G and without a year or a weekday, %V with %Y. The year is 1900, or 1904 for February 29 and 1900 in the result; without other fields the result is January 1, midnight, isdst -1. The date is from the day of the year, else with a weekday from the %U or %W week, where a day before January 1 is in the year before, or from the ISO week, else from month and day; the weekday is the one given or that of the date."
    source := "_strptime.py:589-807; time.strptime docs (defaults)", status := .proven
    prop := ``StrptimeCoreBody, thm := some ``strptimeCoreBody_proven
    notes := "StrptimeCoreSpec.lean; core_unique. Limits: the groups are what the match found, and the re engine that finds them is a parameter; only the groups z and colon_z can have taken no part, which the regular expressions of strptime-time-re-init ensure; a text of an offset that they do not match has the outcome of the mirror (parseZ). int() and str.lower() are the models of the project. Wrong functions refuted: 1970 as the default year, 1904 kept, %G with %j not refused, %U as %W, the weekday always from the date, %C ignored, the sign of the offset ignored." },
  { id := "strptime-whole", pyFile := "Lib/_strptime.py"
    pyFns := ["_strptime"]
    statement := "_strptime(data_string, format) as a whole, in every world: a TypeError with its text for an argument that is no str, the first one first; then the cached TimeRE is replaced, and the cache of regular expressions emptied, when the language, the time zone names or the daylight flag changed, with nothing changed if TimeRE() raises; a cache of more than five is emptied; the regular expression comes from the cache or from compile(), and then goes into it. A KeyError of compile() is the ValueError 'stray % in format ...' or '... is a bad directive in format ...', any other exception is the outcome as it is, so also re.PatternError. No match is the ValueError 'time data %r does not match format %r'. A match that ends early is 'unconverted data remains: ...', or 'Missing colon in %:z before ...'. Otherwise the result is that of strptime-core-exact with the time zone names of now."
    source := "_strptime.py:534-807; time.strptime docs", status := .proven
    prop := ``StrptimeBody, thm := some ``strptimeBody_proven
    notes := "StrptimeWhole.lean, StrptimePatSpec.lean, StrptimeCoreSpec.lean, StrptimeWrong.lean. What leaves the file (_getlang, time.tzname and time.daylight, LocaleTime(), the truth of the argument, warnings.warn, re.compile, the match) is any function of the state that can raise and change anything. strptime_unique; the part after the match is strptimeCore, for which strptime-core-exact leaves one function. Limits: the re engine is a parameter: which texts a pattern matches and what the groups are is stated nowhere; no lone surrogates and no subclass of str; the lock is taken to be free; a KeyError that a hook raises has one str argument. re.PatternError for '%d %d %Y' is gh-48680 (closed), so it has no bug record here. Wrong functions refuted: a change of the locale not seen, the cache never used, a full cache loses one entry only, PatternError made a ValueError, the format checked first, the rest of the text ignored. difftest datetime_strptime_diff.py slt_whole." },
  { id := "datetime-iso-week1-monday", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C iso_week1_monday"]
    statement := "iso_week1_monday(year), for every year from 1 on, is the ordinal of a Monday, and the week that begins there has January 4 in it."
    source := "_datetimemodule.c:587-598; ISO 8601", status := .proven
    prop := ``IsoMend.Week1, thm := some ``IsoMend.week1_proven
    notes := "Datetime/IsoMend.lean. Wrong functions refuted there: the Sunday before, the Monday on or before January 1, the first Monday of the year, Thursday counted to the next week." },
  { id := "datetime-zoneinfo-tzif-header", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["_TZifHeader.from_file", "_TZifHeader.__init__"]
    statement := "_TZifHeader.from_file on every header of 44 bytes: version (1 for NUL, else the digit) and the six counts, big-endian and signed, each in its slot, with the stream left after them; ValueError for another magic or less than 4 bytes; struct.error for a header cut after the version byte."
    source := "Lib/zoneinfo/_common.py:146-148, :151-168; RFC 8536, 3.1", status := .proven
    prop := ``Zone.Mend.HeaderRead, thm := some ``Zone.Mend.headerRead_proven
    notes := "Datetime/ZoneMend.lean. Wrong functions refuted there: always struct.error, two counts exchanged, version 0, no test of the magic. Limits: the stream is an io.BytesIO; the version byte is NUL or a digit (any other is the ValueError of int()); __init__ with its seven values only." },
  { id := "datetime-zoneinfo-load-data-values", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_data"]
    statement := "load_data on every well-formed file written by an encoder that follows RFC 8536: version 1 gives the 4-byte transition times, their type indices, each type's offset, DST byte and designation, and None; version 2 or later skips the first block, gives these from the second block with 8-byte times, and the TZ string between the last two newlines."
    source := "Lib/zoneinfo/_common.py:32-132; RFC 8536, 3", status := .proven
    prop := ``Zone.Mend.Load, thm := some ``Zone.Mend.load_proven
    notes := "Datetime/ZoneMend.lean. Wrong functions refuted there: always a failure, times off by one, the first block of a version 2 file, no TZ string, offsets of the wrong types. Limits: the stream is an io.BytesIO; no type index of a designation above 127; malformed files are in the difftest (zi_data) and in datetime-zoneinfo-load-data-valueerror." },
  { id := "datetime-zoneinfo-load-data-errors", pyFile := "Lib/zoneinfo/_common.py"
    pyFns := ["load_data"]
    statement := "load_data on a file that is well formed up to one place, of version 1 or, with any first block, of version 2 to 9: a transition index m, the largest, that is not below the number of types gives ValueError('Invalid transition index found while reading TZif: m'), whatever follows; fewer bytes than the transition times need give struct.error('unpack requires a buffer of n bytes'); from version 2 on, a byte other than a newline after the leap seconds and the indicators, or the end of the file there, gives AssertionError with this byte (b'' at the end), and a TZ line without a newline up to the end of the file gives ValueError('Invalid TZif file: unexpected end of file')."
    source := "Lib/zoneinfo/_common.py:32-132", status := .proven
    prop := ``Zone.Mend.LoadErr, thm := some ``Zone.Mend.loadErr_proven
    notes := "Datetime/ZoneLoadErr.lean. Wrong functions refuted there: no check of the newline (noAssert_wrong), IndexError for the index (indexError_wrong), another number in the message (wrongIndex_wrong), a TZ line taken without its newline (noEof_wrong), every failure a ValueError (allValue_wrong). Limits: the stream is an io.BytesIO; asserts are on: with python -O the byte is not looked at. A file cut inside the indices, the types or the designations is in the difftest only (zi_data)." },
  { id := "datetime-time-hash-key", pyFile := "Modules/_datetimemodule.c"
    pyFns := ["C time_hash"]
    statement := "hash(t) of a valid time in C: an exception of utcoffset() passes; without an offset the 6 bytes hour, minute, second and microsecond are hashed; with an offset the timedelta local time - offset, normalized, is hashed, so two times with offsets hash the same key exactly when they are the same moment; fold never counts."
    source := "_datetimemodule.c:5098-5154", status := .proven
    prop := ``HashMend.TimeHash, thm := some ``HashMend.timeHash_proven
    notes := "Datetime/HashMend.lean. Equal times with whole-second offsets are the same moment, so they hash alike; datetime-time-eq-hash has the case of offsets with microseconds, where == drops them. Wrong functions refuted there: the packed fields with the offset ignored, the offset added, one key for all, fold counted. Limits: the hash of the bytes and of the timedelta's three ints is the key itself; the cache in hashcode only saves the work." },
  { id := "datetime-time-hash-python", pyFile := "Lib/_pydatetime.py"
    pyFns := ["time.__hash__"]
    statement := "hash(t) of a valid _pydatetime.time: an exception of utcoffset() passes; without an offset, or with a zero one, the 6 bytes hour, minute, second and microsecond are hashed; with an offset of k minutes, k not 0, and m = hour * 60 + minute - k: the 6 bytes of m // 60, m % 60, second, microsecond when m is in the day, else the tuple of these four; with an offset that is no whole number of minutes the assert fails with AssertionError('whole minute'); fold never counts."
    source := "Lib/_pydatetime.py:1578-1597", status := .proven
    prop := ``HashMend.TimeHashPy, thm := some ``HashMend.timeHashPy_proven
    notes := "Datetime/HashMend.lean. Wrong functions refuted there: always the AssertionError, the offset ignored, the tuple for a time of the same day too. Limits: what is hashed is the key, not the number; the cache in _hashcode only saves the work; asserts are on (no -O)." }
]

end PyLean.Datetime
