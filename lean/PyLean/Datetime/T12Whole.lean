import PyLean.Datetime.T12AProps
import PyLean.Datetime.T12BProps
import PyLean.Datetime.T12CProps
import PyLean.Datetime.T12DProps
import PyLean.Datetime.T12EProps

/-!
The whole-body statements of the `T12*Props` files applied to the `_pydatetime` models, as the
closed propositions the registry names (each `XSpec` is also refuted for the wrong functions
listed in the registry notes).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- `TotalSecondsSpec` for `timedelta.total_seconds` (Py:796-799). -/
def TotalSecondsWhole : Prop := TotalSecondsSpec totalSecondsPy
theorem totalSecondsWhole_holds : TotalSecondsWhole := totalSecondsWhole_proven

/-- `IsoReduceSpec` for `IsoCalendarDate.__reduce__` (Py:1396-1399). -/
def IsoReduceWhole : Prop := IsoReduceSpec (fun α t => isoReducePy (α := α) t)
theorem isoReduceWhole_holds : IsoReduceWhole := isoReduceWhole_proven

/-- `InitSubclassSpec` for `timezone.__init_subclass__` (Py:2477-2478) in a class statement. -/
def InitSubclassWhole : Prop := InitSubclassSpec classStmtTzPy
theorem initSubclassWhole_holds : InitSubclassWhole := initSubclassWhole_proven

/-- `TzReprSpec` for `timezone.__repr__` (Py:2501-2519). -/
def TzReprWhole : Prop := TzReprSpec tzReprPy
theorem tzReprWhole_holds : TzReprWhole := tzReprWhole_proven

/-- `DateStrftimeSpec` for `date.strftime` (Py:1122-1130). -/
def DateStrftimeWhole : Prop := DateStrftimeSpec dateStrftimeWholePy
theorem dateStrftimeWhole_holds : DateStrftimeWhole := dateStrftimeWhole_proven

/-- `TimeStrftimeSpec` for `time.strftime` (Py:1672-1684). -/
def TimeStrftimeWhole : Prop := TimeStrftimeSpec timeStrftimeWholePy
theorem timeStrftimeWhole_holds : TimeStrftimeWhole := timeStrftimeWhole_proven

/-- `FromutcSpec` for `tzinfo.fromutc` (Py:1341-1366). -/
def FromutcWhole : Prop := FromutcSpec fromutcPy
theorem fromutcWhole_holds : FromutcWhole := fromutcWhole_proven

/-- `TimedeltaNewSpec` for `timedelta.__new__` (Py:657-768). -/
def TimedeltaNewWhole : Prop := TimedeltaNewSpec deltaNumPy
theorem timedeltaNewWhole_holds : TimedeltaNewWhole := timedeltaNewWhole_proven

/-- `FromtsSpec` for `datetime._fromtimestamp` (Py:1866-1907). -/
def FromtsWhole : Prop := FromtsSpec fromtsPy
theorem fromtsWhole_holds : FromtsWhole := fromtsWhole_proven

/-- `FromtimestampSpec` for `datetime.fromtimestamp` (Py:1910-1917). -/
def FromtimestampWhole : Prop := FromtimestampSpec fromtimestampPy
theorem fromtimestampWhole_holds : FromtimestampWhole := fromtimestampWhole_proven

/-- `UtcfromtimestampSpec` for `datetime.utcfromtimestamp` (Py:1920-1929). -/
def UtcfromtimestampWhole : Prop := UtcfromtimestampSpec utcfromtimestampPy
theorem utcfromtimestampWhole_holds : UtcfromtimestampWhole := utcfromtimestampWhole_proven

/-- `TimestampSpec` for `datetime.timestamp` (Py:2064-2070). -/
def TimestampWhole : Prop := TimestampSpec timestampPy
theorem timestampWhole_holds : TimestampWhole := timestampWhole_proven

end PyLean.Datetime.T12
