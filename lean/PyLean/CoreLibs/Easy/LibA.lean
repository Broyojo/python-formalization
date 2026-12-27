import PyLean.CoreLibs.Easy.Chain

/-! Small bodies of datetime, contextlib, io, decimal and enum, CPython 3.15.2. Each function is its body; the row of a file has one conjunct for each. -/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

/-! ### Lib/_pydatetime.py -/

/-- `timedelta.days`, :803-805. -/
def pydatetime_timedelta_days : Body := fun _ W self _ => getA W self "_days"
/-- `timedelta.seconds`, :808-810. -/
def pydatetime_timedelta_seconds : Body := fun _ W self _ => getA W self "_seconds"
/-- `timedelta.microseconds`, :813-815. -/
def pydatetime_timedelta_microseconds : Body := fun _ W self _ => getA W self "_microseconds"
/-- `date.year`, :1154-1156. -/
def pydatetime_date_year : Body := fun _ W self _ => getA W self "_year"
/-- `date.month`, :1159-1161. -/
def pydatetime_date_month : Body := fun _ W self _ => getA W self "_month"
/-- `date.day`, :1164-1166. -/
def pydatetime_date_day : Body := fun _ W self _ => getA W self "_day"
/-- `IsoCalendarDate.year`, :1385-1386. -/
def pydatetime_IsoCalendarDate_year : Body := fun _ W self _ => W.item self 0
/-- `IsoCalendarDate.week`, :1389-1390. -/
def pydatetime_IsoCalendarDate_week : Body := fun _ W self _ => W.item self 1
/-- `IsoCalendarDate.weekday`, :1393-1394. -/
def pydatetime_IsoCalendarDate_weekday : Body := fun _ W self _ => W.item self 2
/-- `time.hour`, :1488-1490. -/
def pydatetime_time_hour : Body := fun _ W self _ => getA W self "_hour"
/-- `time.minute`, :1493-1495. -/
def pydatetime_time_minute : Body := fun _ W self _ => getA W self "_minute"
/-- `time.second`, :1498-1500. -/
def pydatetime_time_second : Body := fun _ W self _ => getA W self "_second"
/-- `time.microsecond`, :1503-1505. -/
def pydatetime_time_microsecond : Body := fun _ W self _ => getA W self "_microsecond"
/-- `time.tzinfo`, :1508-1510. -/
def pydatetime_time_tzinfo : Body := fun _ W self _ => getA W self "_tzinfo"
/-- `time.fold`, :1513-1514. -/
def pydatetime_time_fold : Body := fun _ W self _ => getA W self "_fold"
/-- `datetime.hour`, :1837-1839. -/
def pydatetime_datetime_hour : Body := fun _ W self _ => getA W self "_hour"
/-- `datetime.minute`, :1842-1844. -/
def pydatetime_datetime_minute : Body := fun _ W self _ => getA W self "_minute"
/-- `datetime.second`, :1847-1849. -/
def pydatetime_datetime_second : Body := fun _ W self _ => getA W self "_second"
/-- `datetime.microsecond`, :1852-1854. -/
def pydatetime_datetime_microsecond : Body := fun _ W self _ => getA W self "_microsecond"
/-- `datetime.tzinfo`, :1857-1859. -/
def pydatetime_datetime_tzinfo : Body := fun _ W self _ => getA W self "_tzinfo"
/-- `datetime.fold`, :1862-1863. -/
def pydatetime_datetime_fold : Body := fun _ W self _ => getA W self "_fold"
def pydatetime_row : Prop :=
  GivesAttr pydatetime_timedelta_days "_days" ∧
  GivesAttr pydatetime_timedelta_seconds "_seconds" ∧
  GivesAttr pydatetime_timedelta_microseconds "_microseconds" ∧
  GivesAttr pydatetime_date_year "_year" ∧
  GivesAttr pydatetime_date_month "_month" ∧
  GivesAttr pydatetime_date_day "_day" ∧
  ItemOf pydatetime_IsoCalendarDate_year 0 ∧
  ItemOf pydatetime_IsoCalendarDate_week 1 ∧
  ItemOf pydatetime_IsoCalendarDate_weekday 2 ∧
  GivesAttr pydatetime_time_hour "_hour" ∧
  GivesAttr pydatetime_time_minute "_minute" ∧
  GivesAttr pydatetime_time_second "_second" ∧
  GivesAttr pydatetime_time_microsecond "_microsecond" ∧
  GivesAttr pydatetime_time_tzinfo "_tzinfo" ∧
  GivesAttr pydatetime_time_fold "_fold" ∧
  GivesAttr pydatetime_datetime_hour "_hour" ∧
  GivesAttr pydatetime_datetime_minute "_minute" ∧
  GivesAttr pydatetime_datetime_second "_second" ∧
  GivesAttr pydatetime_datetime_microsecond "_microsecond" ∧
  GivesAttr pydatetime_datetime_tzinfo "_tzinfo" ∧
  GivesAttr pydatetime_datetime_fold "_fold" ∧
  Pins ∧ ChainPins
theorem pydatetime_row_proven : pydatetime_row := ⟨gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, pins, chainPins⟩

/-! ### Lib/contextlib.py -/

/-- `AbstractContextManager.__enter__`, :31-33. -/
def contextlib_AbstractContextManager___enter__ : Body := fun _ _ self _ => pure self
/-- `AbstractContextManager.__exit__`, :36-38. -/
def contextlib_AbstractContextManager___exit__ : Body := fun _ _ _ _ => pure (.none)
/-- `AbstractAsyncContextManager.__aenter__`, :55-57. The body runs when the coroutine is awaited. -/
def contextlib_AbstractAsyncContextManager___aenter__ : Body := fun _ _ self _ => pure self
/-- `AbstractAsyncContextManager.__aexit__`, :60-62. The body runs when the coroutine is awaited. -/
def contextlib_AbstractAsyncContextManager___aexit__ : Body := fun _ _ _ _ => pure (.none)
/-- `ContextDecorator._recreate_cm`, :75-85. -/
def contextlib_ContextDecorator__recreate_cm : Body := fun _ _ self _ => pure self
/-- `AsyncContextDecorator._recreate_cm`, :124-127. -/
def contextlib_AsyncContextDecorator__recreate_cm : Body := fun _ _ self _ => pure self
/-- `closing.__init__`, :421-422. -/
def contextlib_closing___init__ : Body := fun _ W self args => do setA W self "thing" (args.headD .none); pure .none
/-- `closing.__enter__`, :423-424. -/
def contextlib_closing___enter__ : Body := fun _ W self _ => getA W self "thing"
/-- `aclosing.__init__`, :447-448. -/
def contextlib_aclosing___init__ : Body := fun _ W self args => do setA W self "thing" (args.headD .none); pure .none
/-- `aclosing.__aenter__`, :449-450. The body runs when the coroutine is awaited. -/
def contextlib_aclosing___aenter__ : Body := fun _ W self _ => getA W self "thing"
/-- `suppress.__init__`, :506-507. -/
def contextlib_suppress___init__ : Body := fun _ W self args => do setA W self "_exceptions" (.tuple args); pure .none
/-- `suppress.__enter__`, :509-510. -/
def contextlib_suppress___enter__ : Body := fun _ _ _ _ => pure (.none)
/-- `_BaseExitStack.__init__`, :557-558. -/
def contextlib__BaseExitStack___init__ : Body := fun _ W self _ => do let d ← alloc ⟨"deque", [], []⟩; setA W self "_exit_callbacks" d; pure .none
/-- `ExitStack.__enter__`, :627-628. -/
def contextlib_ExitStack___enter__ : Body := fun _ _ self _ => pure self
/-- `AsyncExitStack.__aenter__`, :758-759. The body runs when the coroutine is awaited. -/
def contextlib_AsyncExitStack___aenter__ : Body := fun _ _ self _ => pure self
/-- `nullcontext.__init__`, :831-832. -/
def contextlib_nullcontext___init__ : Body := fun _ W self args => do setA W self "enter_result" (args.headD .none); pure .none
/-- `nullcontext.__enter__`, :834-835. -/
def contextlib_nullcontext___enter__ : Body := fun _ W self _ => getA W self "enter_result"
/-- `nullcontext.__exit__`, :837-838. -/
def contextlib_nullcontext___exit__ : Body := fun _ _ _ _ => pure (.none)
/-- `nullcontext.__aenter__`, :840-841. The body runs when the coroutine is awaited. -/
def contextlib_nullcontext___aenter__ : Body := fun _ W self _ => getA W self "enter_result"
/-- `nullcontext.__aexit__`, :843-844. The body runs when the coroutine is awaited. -/
def contextlib_nullcontext___aexit__ : Body := fun _ _ _ _ => pure (.none)
def contextlib_row : Prop :=
  GivesSelf contextlib_AbstractContextManager___enter__ ∧
  Gives contextlib_AbstractContextManager___exit__ (.ok (.none)) ∧
  GivesSelf contextlib_AbstractAsyncContextManager___aenter__ ∧
  Gives contextlib_AbstractAsyncContextManager___aexit__ (.ok (.none)) ∧
  GivesSelf contextlib_ContextDecorator__recreate_cm ∧
  GivesSelf contextlib_AsyncContextDecorator__recreate_cm ∧
  (SetsAttr contextlib_closing___init__ "thing" fun args => args.headD .none) ∧
  GivesAttr contextlib_closing___enter__ "thing" ∧
  (SetsAttr contextlib_aclosing___init__ "thing" fun args => args.headD .none) ∧
  GivesAttr contextlib_aclosing___aenter__ "thing" ∧
  (SetsAttr contextlib_suppress___init__ "_exceptions" fun args => .tuple args) ∧
  Gives contextlib_suppress___enter__ (.ok (.none)) ∧
  SetsNew contextlib__BaseExitStack___init__ "_exit_callbacks" ⟨"deque", [], []⟩ ∧
  GivesSelf contextlib_ExitStack___enter__ ∧
  GivesSelf contextlib_AsyncExitStack___aenter__ ∧
  (SetsAttr contextlib_nullcontext___init__ "enter_result" fun args => args.headD .none) ∧
  GivesAttr contextlib_nullcontext___enter__ "enter_result" ∧
  Gives contextlib_nullcontext___exit__ (.ok (.none)) ∧
  GivesAttr contextlib_nullcontext___aenter__ "enter_result" ∧
  Gives contextlib_nullcontext___aexit__ (.ok (.none)) ∧
  Pins ∧ ChainPins
theorem contextlib_row_proven : contextlib_row := ⟨gives_self, gives_pure _, gives_self, gives_pure _, gives_self, gives_self, sets_attr _ _, gives_attr _, sets_attr _ _, gives_attr _, sets_attr _ _, gives_pure _, sets_new _ _, gives_self, gives_self, sets_attr _ _, gives_attr _, gives_pure _, gives_attr _, gives_pure _, pins, chainPins⟩

/-! ### Lib/_pyio.py -/

/-- `IOBase.seekable`, :422-428. -/
def pyio_IOBase_seekable : Body := fun _ _ _ _ => pure (.bool false)
/-- `IOBase.readable`, :437-442. -/
def pyio_IOBase_readable : Body := fun _ _ _ _ => pure (.bool false)
/-- `IOBase.writable`, :451-456. -/
def pyio_IOBase_writable : Body := fun _ _ _ _ => pure (.bool false)
/-- `IOBase.closed`, :466-471. -/
def pyio_IOBase_closed : Body := fun _ W self _ => getA W self "_IOBase__closed"
/-- `_BufferedIOMixin.raw`, :835-836. -/
def pyio__BufferedIOMixin_raw : Body := fun _ W self _ => getA W self "_raw"
/-- `FileIO.closefd`, :1876-1878. -/
def pyio_FileIO_closefd : Body := fun _ W self _ => getA W self "_closefd"
/-- `TextIOBase.encoding`, :1948-1950. -/
def pyio_TextIOBase_encoding : Body := fun _ _ _ _ => pure (.none)
/-- `TextIOBase.newlines`, :1953-1960. -/
def pyio_TextIOBase_newlines : Body := fun _ _ _ _ => pure (.none)
/-- `TextIOBase.errors`, :1963-1967. -/
def pyio_TextIOBase_errors : Body := fun _ _ _ _ => pure (.none)
/-- `TextIOWrapper.encoding`, :2182-2183. -/
def pyio_TextIOWrapper_encoding : Body := fun _ W self _ => getA W self "_encoding"
/-- `TextIOWrapper.errors`, :2186-2187. -/
def pyio_TextIOWrapper_errors : Body := fun _ W self _ => getA W self "_errors"
/-- `TextIOWrapper.line_buffering`, :2190-2191. -/
def pyio_TextIOWrapper_line_buffering : Body := fun _ W self _ => getA W self "_line_buffering"
/-- `TextIOWrapper.write_through`, :2194-2195. -/
def pyio_TextIOWrapper_write_through : Body := fun _ W self _ => getA W self "_write_through"
/-- `TextIOWrapper.buffer`, :2198-2199. -/
def pyio_TextIOWrapper_buffer : Body := fun _ W self _ => getA W self "_buffer"
/-- `StringIO.errors`, :2779-2780. -/
def pyio_StringIO_errors : Body := fun _ _ _ _ => pure (.none)
/-- `StringIO.encoding`, :2783-2784. -/
def pyio_StringIO_encoding : Body := fun _ _ _ _ => pure (.none)
def pyio_row : Prop :=
  Gives pyio_IOBase_seekable (.ok (.bool false)) ∧
  Gives pyio_IOBase_readable (.ok (.bool false)) ∧
  Gives pyio_IOBase_writable (.ok (.bool false)) ∧
  GivesAttr pyio_IOBase_closed "_IOBase__closed" ∧
  GivesAttr pyio__BufferedIOMixin_raw "_raw" ∧
  GivesAttr pyio_FileIO_closefd "_closefd" ∧
  Gives pyio_TextIOBase_encoding (.ok (.none)) ∧
  Gives pyio_TextIOBase_newlines (.ok (.none)) ∧
  Gives pyio_TextIOBase_errors (.ok (.none)) ∧
  GivesAttr pyio_TextIOWrapper_encoding "_encoding" ∧
  GivesAttr pyio_TextIOWrapper_errors "_errors" ∧
  GivesAttr pyio_TextIOWrapper_line_buffering "_line_buffering" ∧
  GivesAttr pyio_TextIOWrapper_write_through "_write_through" ∧
  GivesAttr pyio_TextIOWrapper_buffer "_buffer" ∧
  Gives pyio_StringIO_errors (.ok (.none)) ∧
  Gives pyio_StringIO_encoding (.ok (.none)) ∧
  Pins
theorem pyio_row_proven : pyio_row := ⟨gives_pure _, gives_pure _, gives_pure _, gives_attr _, gives_attr _, gives_attr _, gives_pure _, gives_pure _, gives_pure _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_pure _, gives_pure _, pins⟩

/-! ### Lib/_pydecimal.py -/

/-- `DecimalException.handle`, :119-120. -/
def pydecimal_DecimalException_handle : Body := fun _ _ _ _ => pure (.none)
/-- `ConversionSyntax.handle`, :171-172. -/
def pydecimal_ConversionSyntax_handle : Body := fun _ _ _ _ => pure (.glob "_NaN")
/-- `DivisionImpossible.handle`, :198-199. -/
def pydecimal_DivisionImpossible_handle : Body := fun _ _ _ _ => pure (.glob "_NaN")
/-- `DivisionUndefined.handle`, :209-210. -/
def pydecimal_DivisionUndefined_handle : Body := fun _ _ _ _ => pure (.glob "_NaN")
/-- `InvalidContext.handle`, :236-237. -/
def pydecimal_InvalidContext_handle : Body := fun _ _ _ _ => pure (.glob "_NaN")
/-- `Decimal.real`, :1688-1689. -/
def pydecimal_Decimal_real : Body := fun _ _ self _ => pure self
/-- `Decimal.imag`, :1692-1693. -/
def pydecimal_Decimal_imag : Body := fun _ _ _ _ => alloc ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "0")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩
/-- `Decimal.conjugate`, :1695-1696. -/
def pydecimal_Decimal_conjugate : Body := fun _ _ self _ => pure self
/-- `Decimal.canonical`, :2979-2985. -/
def pydecimal_Decimal_canonical : Body := fun _ _ self _ => pure self
/-- `Decimal.is_canonical`, :3176-3182. -/
def pydecimal_Decimal_is_canonical : Body := fun _ _ _ _ => pure (.bool true)
/-- `Decimal.is_signed`, :3212-3214. -/
def pydecimal_Decimal_is_signed : Body := fun _ W self _ => do let v ← getA W self "_sign"; isOne W v
/-- `Decimal.radix`, :3709-3711. -/
def pydecimal_Decimal_radix : Body := fun _ _ _ _ => alloc ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩
/-- `Context.radix`, :5362-5368. -/
def pydecimal_Context_radix : Body := fun _ _ _ _ => alloc ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩
def pydecimal_row : Prop :=
  Gives pydecimal_DecimalException_handle (.ok (.none)) ∧
  Gives pydecimal_ConversionSyntax_handle (.ok (.glob "_NaN")) ∧
  Gives pydecimal_DivisionImpossible_handle (.ok (.glob "_NaN")) ∧
  Gives pydecimal_DivisionUndefined_handle (.ok (.glob "_NaN")) ∧
  Gives pydecimal_InvalidContext_handle (.ok (.glob "_NaN")) ∧
  GivesSelf pydecimal_Decimal_real ∧
  (GivesNew pydecimal_Decimal_imag fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "0")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩) ∧
  GivesSelf pydecimal_Decimal_conjugate ∧
  GivesSelf pydecimal_Decimal_canonical ∧
  Gives pydecimal_Decimal_is_canonical (.ok (.bool true)) ∧
  (∀ (ω : Type) (W : World ω) self args s R, R = pydecimal_Decimal_is_signed ω W self args s ↔ After W self "_sign" s R fun v s => R = isOne W v s) ∧
  (GivesNew pydecimal_Decimal_radix fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩) ∧
  (GivesNew pydecimal_Context_radix fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩) ∧
  Pins ∧ ChainPins
theorem pydecimal_row_proven : pydecimal_row := ⟨gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_self, gives_new (fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "0")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩), gives_self, gives_self, gives_pure _, by
    intro ω W self args s R; rw [← then_last]; unfold pydecimal_Decimal_is_signed; simp only [then_bind, after_iff]; simp only [then_last], gives_new (fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩), gives_new (fun _ => ⟨"Decimal", [("_sign", .value (.int 0)), ("_int", .value (.str "10")), ("_exp", .value (.int 0)), ("_is_special", .value (.bool false))], []⟩), pins, chainPins⟩

/-! ### Lib/enum.py -/

/-- `_not_given.__repr__`, :156-157. -/
def enum__not_given___repr__ : Body := fun _ _ _ _ => pure (.str "<not given>")
/-- `_auto_null.__repr__`, :161-162. -/
def enum__auto_null___repr__ : Body := fun _ _ _ _ => pure (.str "_auto_null")
/-- `EnumType.__bool__`, :695-699. -/
def enum_EnumType___bool__ : Body := fun _ _ _ _ => pure (.bool true)
/-- `Enum._missing_`, :1286-1287. -/
def enum_Enum__missing_ : Body := fun _ _ _ _ => pure (.none)
/-- `Enum.__deepcopy__`, :1334-1335. -/
def enum_Enum___deepcopy__ : Body := fun _ _ self _ => pure self
/-- `Enum.__copy__`, :1337-1338. -/
def enum_Enum___copy__ : Body := fun _ _ self _ => pure self
/-- `Enum.name`, :1349-1351. -/
def enum_Enum_name : Body := fun _ W self _ => getA W self "_name_"
/-- `Enum.value`, :1354-1356. -/
def enum_Enum_value : Body := fun _ W self _ => getA W self "_value_"
/-- `verify.__init__`, :1966-1967. -/
def enum_verify___init__ : Body := fun _ W self args => do setA W self "checks" (.tuple args); pure .none
def enum_row : Prop :=
  Gives enum__not_given___repr__ (.ok (.str "<not given>")) ∧
  Gives enum__auto_null___repr__ (.ok (.str "_auto_null")) ∧
  Gives enum_EnumType___bool__ (.ok (.bool true)) ∧
  Gives enum_Enum__missing_ (.ok (.none)) ∧
  GivesSelf enum_Enum___deepcopy__ ∧
  GivesSelf enum_Enum___copy__ ∧
  GivesAttr enum_Enum_name "_name_" ∧
  GivesAttr enum_Enum_value "_value_" ∧
  (SetsAttr enum_verify___init__ "checks" fun args => .tuple args) ∧
  Pins
theorem enum_row_proven : enum_row := ⟨gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_self, gives_self, gives_attr _, gives_attr _, sets_attr _ _, pins⟩
end PyLean.CoreLibs.Easy
