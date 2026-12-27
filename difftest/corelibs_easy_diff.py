"""Functions of Lib/ with a small body (constants, fixed exceptions, self, one attribute, a few steps) vs. CoreLibs/Easy.

Each case calls the function object of the source file itself on an instance X of a subclass of its class (of a plain class where that
cannot be made), with attributes that are values, missing, or properties that return, raise or change the object; and compares the result,
the attributes of three objects, and the log of what was called. The C-level rows are tested in corelibs_easyc_diff.py.
"""

import gc
import importlib
import json
import sys
import types

for m in ("_operator", "_stat"):  # the Python bodies, not the C twins that replace them
    sys.modules[m] = None
for m in ("operator", "stat"):
    sys.modules.pop(m, None)

from common import main

# name, file, qualified name, lines, attributes of self that are used, attributes of what they give, whether more is done with them
TABLE = """
numbers_Complex___complex__ Lib/numbers.py Complex.__complex__ 71-72 - - -
numbers_Complex_real Lib/numbers.py Complex.real 80-85 - - -
numbers_Complex_imag Lib/numbers.py Complex.imag 89-94 - - -
numbers_Complex___add__ Lib/numbers.py Complex.__add__ 97-99 - - -
numbers_Complex___radd__ Lib/numbers.py Complex.__radd__ 102-104 - - -
numbers_Complex___neg__ Lib/numbers.py Complex.__neg__ 107-109 - - -
numbers_Complex___pos__ Lib/numbers.py Complex.__pos__ 112-114 - - -
numbers_Complex___mul__ Lib/numbers.py Complex.__mul__ 125-127 - - -
numbers_Complex___rmul__ Lib/numbers.py Complex.__rmul__ 130-132 - - -
numbers_Complex___truediv__ Lib/numbers.py Complex.__truediv__ 135-137 - - -
numbers_Complex___rtruediv__ Lib/numbers.py Complex.__rtruediv__ 140-142 - - -
numbers_Complex___pow__ Lib/numbers.py Complex.__pow__ 145-147 - - -
numbers_Complex___rpow__ Lib/numbers.py Complex.__rpow__ 150-152 - - -
numbers_Complex___abs__ Lib/numbers.py Complex.__abs__ 155-157 - - -
numbers_Complex_conjugate Lib/numbers.py Complex.conjugate 160-162 - - -
numbers_Complex___eq__ Lib/numbers.py Complex.__eq__ 165-167 - - -
numbers_Real___float__ Lib/numbers.py Real.__float__ 184-188 - - -
numbers_Real___trunc__ Lib/numbers.py Real.__trunc__ 191-201 - - -
numbers_Real___floor__ Lib/numbers.py Real.__floor__ 204-206 - - -
numbers_Real___ceil__ Lib/numbers.py Real.__ceil__ 209-211 - - -
numbers_Real___round__ Lib/numbers.py Real.__round__ 214-220 - - -
numbers_Real___floordiv__ Lib/numbers.py Real.__floordiv__ 239-241 - - -
numbers_Real___rfloordiv__ Lib/numbers.py Real.__rfloordiv__ 244-246 - - -
numbers_Real___mod__ Lib/numbers.py Real.__mod__ 249-251 - - -
numbers_Real___rmod__ Lib/numbers.py Real.__rmod__ 254-256 - - -
numbers_Real___lt__ Lib/numbers.py Real.__lt__ 259-263 - - -
numbers_Real___le__ Lib/numbers.py Real.__le__ 266-268 - - -
numbers_Rational_numerator Lib/numbers.py Rational.numerator 303-305 - - -
numbers_Rational_denominator Lib/numbers.py Rational.denominator 309-314 - - -
numbers_Integral___int__ Lib/numbers.py Integral.__int__ 338-340 - - -
numbers_Integral___pow__ Lib/numbers.py Integral.__pow__ 347-355 - - -
numbers_Integral___lshift__ Lib/numbers.py Integral.__lshift__ 358-360 - - -
numbers_Integral___rlshift__ Lib/numbers.py Integral.__rlshift__ 363-365 - - -
numbers_Integral___rshift__ Lib/numbers.py Integral.__rshift__ 368-370 - - -
numbers_Integral___rrshift__ Lib/numbers.py Integral.__rrshift__ 373-375 - - -
numbers_Integral___and__ Lib/numbers.py Integral.__and__ 378-380 - - -
numbers_Integral___rand__ Lib/numbers.py Integral.__rand__ 383-385 - - -
numbers_Integral___xor__ Lib/numbers.py Integral.__xor__ 388-390 - - -
numbers_Integral___rxor__ Lib/numbers.py Integral.__rxor__ 393-395 - - -
numbers_Integral___or__ Lib/numbers.py Integral.__or__ 398-400 - - -
numbers_Integral___ror__ Lib/numbers.py Integral.__ror__ 403-405 - - -
numbers_Integral___invert__ Lib/numbers.py Integral.__invert__ 408-410 - - -
numbers_Real_imag Lib/numbers.py Real.imag 281-283 - - -
numbers_Integral_denominator Lib/numbers.py Integral.denominator 423-425 - - -
codecs_Codec_encode Lib/codecs.py Codec.encode 141-158 - - -
codecs_Codec_decode Lib/codecs.py Codec.decode 160-181 - - -
codecs_IncrementalEncoder_encode Lib/codecs.py IncrementalEncoder.encode 200-204 - - -
codecs_IncrementalEncoder_getstate Lib/codecs.py IncrementalEncoder.getstate 211-215 - - -
codecs_BufferedIncrementalEncoder__buffer_encode Lib/codecs.py BufferedIncrementalEncoder._buffer_encode 234-237 - - -
codecs_IncrementalDecoder_decode Lib/codecs.py IncrementalDecoder.decode 273-277 - - -
codecs_IncrementalDecoder_getstate Lib/codecs.py IncrementalDecoder.getstate 284-296 - - -
codecs_BufferedIncrementalDecoder__buffer_decode Lib/codecs.py BufferedIncrementalDecoder._buffer_decode 317-320 - - -
codecs_StreamReader_decode Lib/codecs.py StreamReader.decode 454-455 - - -
codecs_StreamWriter___enter__ Lib/codecs.py StreamWriter.__enter__ 414-415 - - -
codecs_StreamReader___iter__ Lib/codecs.py StreamReader.__iter__ 656-657 - - -
codecs_StreamReader___enter__ Lib/codecs.py StreamReader.__enter__ 666-667 - - -
codecs_StreamReaderWriter___iter__ Lib/codecs.py StreamReaderWriter.__iter__ 725-726 - - -
codecs_StreamReaderWriter___enter__ Lib/codecs.py StreamReaderWriter.__enter__ 756-757 - - -
codecs_StreamRecoder___iter__ Lib/codecs.py StreamRecoder.__iter__ 843-844 - - -
codecs_StreamRecoder___enter__ Lib/codecs.py StreamRecoder.__enter__ 875-876 - - -
glob__GlobberBase_lexists Lib/glob.py _GlobberBase.lexists 356-359 - - -
glob__GlobberBase_scandir Lib/glob.py _GlobberBase.scandir 362-365 - - -
glob__GlobberBase_concat_path Lib/glob.py _GlobberBase.concat_path 368-371 - - -
glob__GlobberBase_stringify_path Lib/glob.py _GlobberBase.stringify_path 374-377 - - -
glob__StringGlobber_stringify_path Lib/glob.py _StringGlobber.stringify_path 552-553 - - -
uuid_UUID___setattr__ Lib/uuid.py UUID.__setattr__ 328-329 - - -
uuid_UUID___int__ Lib/uuid.py UUID.__int__ 322-323 int - -
abc_Hashable___hash__ Lib/_collections_abc.py Hashable.__hash__ 125-126 - - -
abc_Awaitable___await__ Lib/_collections_abc.py Awaitable.__await__ 140-141 - - -
abc_Coroutine_send Lib/_collections_abc.py Coroutine.send 157-161 - - -
abc_AsyncIterable___aiter__ Lib/_collections_abc.py AsyncIterable.__aiter__ 201-202 - - -
abc_AsyncIterator___anext__ Lib/_collections_abc.py AsyncIterator.__anext__ 218-220 - - -
abc_AsyncIterator___aiter__ Lib/_collections_abc.py AsyncIterator.__aiter__ 222-223 - - -
abc_AsyncGenerator___anext__ Lib/_collections_abc.py AsyncGenerator.__anext__ 236-240 asend - more
abc_AsyncGenerator_asend Lib/_collections_abc.py AsyncGenerator.asend 243-247 - - -
abc_Iterable___iter__ Lib/_collections_abc.py Iterable.__iter__ 288-290 - - -
abc_Iterator___next__ Lib/_collections_abc.py Iterator.__next__ 306-308 - - -
abc_Iterator___iter__ Lib/_collections_abc.py Iterator.__iter__ 310-311 - - -
abc_Reversible___reversed__ Lib/_collections_abc.py Reversible.__reversed__ 341-343 - - -
abc_Generator___next__ Lib/_collections_abc.py Generator.__next__ 356-360 send - more
abc_Generator_send Lib/_collections_abc.py Generator.send 363-367 - - -
abc_Sized___len__ Lib/_collections_abc.py Sized.__len__ 408-409 - - -
abc_Container___contains__ Lib/_collections_abc.py Container.__contains__ 423-424 - - -
abc_Buffer___buffer__ Lib/_collections_abc.py Buffer.__buffer__ 451-452 - - -
abc_Callable___call__ Lib/_collections_abc.py Callable.__call__ 534-535 - - -
abc_Set__from_iterable Lib/_collections_abc.py Set._from_iterable 598-604 - - more
abc_MutableSet_add Lib/_collections_abc.py MutableSet.add 705-707 - - -
abc_MutableSet_discard Lib/_collections_abc.py MutableSet.discard 710-712 - - -
abc_Mapping_keys Lib/_collections_abc.py Mapping.keys 807-809 - - -
abc_Mapping_items Lib/_collections_abc.py Mapping.items 811-813 - - -
abc_Mapping_values Lib/_collections_abc.py Mapping.values 815-817 - - -
abc_MappingView___init__ Lib/_collections_abc.py MappingView.__init__ 835-836 _mapping - -
abc_MappingView___len__ Lib/_collections_abc.py MappingView.__len__ 838-839 _mapping - more
abc_KeysView___iter__ Lib/_collections_abc.py KeysView.__iter__ 858-859 _mapping - more
abc_MutableMapping___delitem__ Lib/_collections_abc.py MutableMapping.__delitem__ 925-926 - - -
abc_MutableSequence___setitem__ Lib/_collections_abc.py MutableSequence.__setitem__ 1115-1116 - - -
abc_MutableSequence___delitem__ Lib/_collections_abc.py MutableSequence.__delitem__ 1119-1120 - - -
pydatetime_timedelta_days Lib/_pydatetime.py timedelta.days 803-805 _days - -
pydatetime_timedelta_seconds Lib/_pydatetime.py timedelta.seconds 808-810 _seconds - -
pydatetime_timedelta_microseconds Lib/_pydatetime.py timedelta.microseconds 813-815 _microseconds - -
pydatetime_date_year Lib/_pydatetime.py date.year 1154-1156 _year - -
pydatetime_date_month Lib/_pydatetime.py date.month 1159-1161 _month - -
pydatetime_date_day Lib/_pydatetime.py date.day 1164-1166 _day - -
pydatetime_IsoCalendarDate_year Lib/_pydatetime.py IsoCalendarDate.year 1385-1386 - - -
pydatetime_IsoCalendarDate_week Lib/_pydatetime.py IsoCalendarDate.week 1389-1390 - - -
pydatetime_IsoCalendarDate_weekday Lib/_pydatetime.py IsoCalendarDate.weekday 1393-1394 - - -
pydatetime_time_hour Lib/_pydatetime.py time.hour 1488-1490 _hour - -
pydatetime_time_minute Lib/_pydatetime.py time.minute 1493-1495 _minute - -
pydatetime_time_second Lib/_pydatetime.py time.second 1498-1500 _second - -
pydatetime_time_microsecond Lib/_pydatetime.py time.microsecond 1503-1505 _microsecond - -
pydatetime_time_tzinfo Lib/_pydatetime.py time.tzinfo 1508-1510 _tzinfo - -
pydatetime_time_fold Lib/_pydatetime.py time.fold 1513-1514 _fold - -
pydatetime_datetime_hour Lib/_pydatetime.py datetime.hour 1837-1839 _hour - -
pydatetime_datetime_minute Lib/_pydatetime.py datetime.minute 1842-1844 _minute - -
pydatetime_datetime_second Lib/_pydatetime.py datetime.second 1847-1849 _second - -
pydatetime_datetime_microsecond Lib/_pydatetime.py datetime.microsecond 1852-1854 _microsecond - -
pydatetime_datetime_tzinfo Lib/_pydatetime.py datetime.tzinfo 1857-1859 _tzinfo - -
pydatetime_datetime_fold Lib/_pydatetime.py datetime.fold 1862-1863 _fold - -
contextlib_AbstractContextManager___enter__ Lib/contextlib.py AbstractContextManager.__enter__ 31-33 - - -
contextlib_AbstractContextManager___exit__ Lib/contextlib.py AbstractContextManager.__exit__ 36-38 - - -
contextlib_AbstractAsyncContextManager___aenter__ Lib/contextlib.py AbstractAsyncContextManager.__aenter__ 55-57 - - -
contextlib_AbstractAsyncContextManager___aexit__ Lib/contextlib.py AbstractAsyncContextManager.__aexit__ 60-62 - - -
contextlib_ContextDecorator__recreate_cm Lib/contextlib.py ContextDecorator._recreate_cm 75-85 - - -
contextlib_AsyncContextDecorator__recreate_cm Lib/contextlib.py AsyncContextDecorator._recreate_cm 124-127 - - -
contextlib_closing___init__ Lib/contextlib.py closing.__init__ 421-422 thing - -
contextlib_closing___enter__ Lib/contextlib.py closing.__enter__ 423-424 thing - -
contextlib_aclosing___init__ Lib/contextlib.py aclosing.__init__ 447-448 thing - -
contextlib_aclosing___aenter__ Lib/contextlib.py aclosing.__aenter__ 449-450 thing - -
contextlib_suppress___init__ Lib/contextlib.py suppress.__init__ 506-507 _exceptions - -
contextlib_suppress___enter__ Lib/contextlib.py suppress.__enter__ 509-510 - - -
contextlib__BaseExitStack___init__ Lib/contextlib.py _BaseExitStack.__init__ 557-558 _exit_callbacks - -
contextlib_ExitStack___enter__ Lib/contextlib.py ExitStack.__enter__ 627-628 - - -
contextlib_AsyncExitStack___aenter__ Lib/contextlib.py AsyncExitStack.__aenter__ 758-759 - - -
contextlib_nullcontext___init__ Lib/contextlib.py nullcontext.__init__ 831-832 enter_result - -
contextlib_nullcontext___enter__ Lib/contextlib.py nullcontext.__enter__ 834-835 enter_result - -
contextlib_nullcontext___exit__ Lib/contextlib.py nullcontext.__exit__ 837-838 - - -
contextlib_nullcontext___aenter__ Lib/contextlib.py nullcontext.__aenter__ 840-841 enter_result - -
contextlib_nullcontext___aexit__ Lib/contextlib.py nullcontext.__aexit__ 843-844 - - -
pyio_IOBase_seekable Lib/_pyio.py IOBase.seekable 422-428 - - -
pyio_IOBase_readable Lib/_pyio.py IOBase.readable 437-442 - - -
pyio_IOBase_writable Lib/_pyio.py IOBase.writable 451-456 - - -
pyio_IOBase_closed Lib/_pyio.py IOBase.closed 466-471 _IOBase__closed - -
pyio__BufferedIOMixin_raw Lib/_pyio.py _BufferedIOMixin.raw 835-836 _raw - -
pyio_FileIO_closefd Lib/_pyio.py FileIO.closefd 1876-1878 _closefd - -
pyio_TextIOBase_encoding Lib/_pyio.py TextIOBase.encoding 1948-1950 - - -
pyio_TextIOBase_newlines Lib/_pyio.py TextIOBase.newlines 1953-1960 - - -
pyio_TextIOBase_errors Lib/_pyio.py TextIOBase.errors 1963-1967 - - -
pyio_TextIOWrapper_encoding Lib/_pyio.py TextIOWrapper.encoding 2182-2183 _encoding - -
pyio_TextIOWrapper_errors Lib/_pyio.py TextIOWrapper.errors 2186-2187 _errors - -
pyio_TextIOWrapper_line_buffering Lib/_pyio.py TextIOWrapper.line_buffering 2190-2191 _line_buffering - -
pyio_TextIOWrapper_write_through Lib/_pyio.py TextIOWrapper.write_through 2194-2195 _write_through - -
pyio_TextIOWrapper_buffer Lib/_pyio.py TextIOWrapper.buffer 2198-2199 _buffer - -
pyio_StringIO_errors Lib/_pyio.py StringIO.errors 2779-2780 - - -
pyio_StringIO_encoding Lib/_pyio.py StringIO.encoding 2783-2784 - - -
pydecimal_DecimalException_handle Lib/_pydecimal.py DecimalException.handle 119-120 - - -
pydecimal_ConversionSyntax_handle Lib/_pydecimal.py ConversionSyntax.handle 171-172 - - -
pydecimal_DivisionImpossible_handle Lib/_pydecimal.py DivisionImpossible.handle 198-199 - - -
pydecimal_DivisionUndefined_handle Lib/_pydecimal.py DivisionUndefined.handle 209-210 - - -
pydecimal_InvalidContext_handle Lib/_pydecimal.py InvalidContext.handle 236-237 - - -
pydecimal_Decimal_real Lib/_pydecimal.py Decimal.real 1688-1689 - - -
pydecimal_Decimal_imag Lib/_pydecimal.py Decimal.imag 1692-1693 - - -
pydecimal_Decimal_conjugate Lib/_pydecimal.py Decimal.conjugate 1695-1696 - - -
pydecimal_Decimal_canonical Lib/_pydecimal.py Decimal.canonical 2979-2985 - - -
pydecimal_Decimal_is_canonical Lib/_pydecimal.py Decimal.is_canonical 3176-3182 - - -
pydecimal_Decimal_is_signed Lib/_pydecimal.py Decimal.is_signed 3212-3214 _sign - more
pydecimal_Decimal_radix Lib/_pydecimal.py Decimal.radix 3709-3711 - - -
pydecimal_Context_radix Lib/_pydecimal.py Context.radix 5362-5368 - - -
enum__not_given___repr__ Lib/enum.py _not_given.__repr__ 156-157 - - -
enum__auto_null___repr__ Lib/enum.py _auto_null.__repr__ 161-162 - - -
enum_EnumType___bool__ Lib/enum.py EnumType.__bool__ 695-699 - - -
enum_Enum__missing_ Lib/enum.py Enum._missing_ 1286-1287 - - -
enum_Enum___deepcopy__ Lib/enum.py Enum.__deepcopy__ 1334-1335 - - -
enum_Enum___copy__ Lib/enum.py Enum.__copy__ 1337-1338 - - -
enum_Enum_name Lib/enum.py Enum.name 1349-1351 _name_ - -
enum_Enum_value Lib/enum.py Enum.value 1354-1356 _value_ - -
enum_verify___init__ Lib/enum.py verify.__init__ 1966-1967 checks - -
res_adapters_TraversableResourcesLoader___init__ Lib/importlib/resources/_adapters.py TraversableResourcesLoader.__init__ 25-26 spec - -
res_adapters_CompatibilityFiles_SpecPath_is_file Lib/importlib/resources/_adapters.py CompatibilityFiles.SpecPath.is_file 64-65 - - -
res_adapters_CompatibilityFiles_SpecPath_name Lib/importlib/resources/_adapters.py CompatibilityFiles.SpecPath.name 75-76 _spec name more
res_adapters_CompatibilityFiles_ChildPath_iterdir Lib/importlib/resources/_adapters.py CompatibilityFiles.ChildPath.iterdir 91-92 - - -
res_adapters_CompatibilityFiles_ChildPath_name Lib/importlib/resources/_adapters.py CompatibilityFiles.ChildPath.name 104-105 _name - -
res_adapters_CompatibilityFiles_OrphanPath_iterdir Lib/importlib/resources/_adapters.py CompatibilityFiles.OrphanPath.iterdir 123-124 - - -
res_adapters_CompatibilityFiles_OrphanPath_is_file Lib/importlib/resources/_adapters.py CompatibilityFiles.OrphanPath.is_file 126-127 - - -
res_adapters_CompatibilityFiles_OrphanPath_open Lib/importlib/resources/_adapters.py CompatibilityFiles.OrphanPath.open 138-139 - - -
res_adapters_CompatibilityFiles___init__ Lib/importlib/resources/_adapters.py CompatibilityFiles.__init__ 141-142 spec - -
bootstrap_external__LoaderBasics_create_module Lib/importlib/_bootstrap_external.py _LoaderBasics.create_module 742-743 - - -
bootstrap_external_SourcelessFileLoader_get_source Lib/importlib/_bootstrap_external.py SourcelessFileLoader.get_source 1003-1005 - - -
bootstrap_external_ExtensionFileLoader_get_code Lib/importlib/_bootstrap_external.py ExtensionFileLoader.get_code 1047-1049 - - -
bootstrap_external_ExtensionFileLoader_get_source Lib/importlib/_bootstrap_external.py ExtensionFileLoader.get_source 1051-1053 - - -
bootstrap_external_NamespaceLoader_is_package Lib/importlib/_bootstrap_external.py NamespaceLoader.is_package 1154-1155 - - -
bootstrap_external_NamespaceLoader_get_source Lib/importlib/_bootstrap_external.py NamespaceLoader.get_source 1157-1158 - - -
bootstrap_external_NamespaceLoader_create_module Lib/importlib/_bootstrap_external.py NamespaceLoader.create_module 1163-1164 - - -
res_simple_ResourceContainer___init__ Lib/importlib/resources/simple.py ResourceContainer.__init__ 55-56 reader - -
res_simple_ResourceContainer_is_dir Lib/importlib/resources/simple.py ResourceContainer.is_dir 58-59 - - -
res_simple_ResourceContainer_is_file Lib/importlib/resources/simple.py ResourceContainer.is_file 61-62 - - -
res_simple_ResourceContainer_open Lib/importlib/resources/simple.py ResourceContainer.open 69-70 - - -
res_simple_ResourceHandle_is_file Lib/importlib/resources/simple.py ResourceHandle.is_file 82-83 - - -
res_simple_ResourceHandle_is_dir Lib/importlib/resources/simple.py ResourceHandle.is_dir 85-86 - - -
res_simple_ResourceHandle_joinpath Lib/importlib/resources/simple.py ResourceHandle.joinpath 94-95 - - -
aio_tasks_Task_get_coro Lib/asyncio/tasks.py Task.get_coro 140-141 _coro - -
aio_tasks_Task_get_context Lib/asyncio/tasks.py Task.get_context 143-144 _context - -
aio_tasks_Task_get_name Lib/asyncio/tasks.py Task.get_name 146-147 _name - -
aio_tasks_Task_cancelling Lib/asyncio/tasks.py Task.cancelling 234-240 _num_cancels_requested - -
aio_tasks__AsCompletedIterator___aiter__ Lib/asyncio/tasks.py _AsCompletedIterator.__aiter__ 591-592 - - -
aio_tasks__AsCompletedIterator___iter__ Lib/asyncio/tasks.py _AsCompletedIterator.__iter__ 594-595 - - -
operator_attrgetter___reduce__ Lib/operator.py attrgetter.__reduce__ 276-277 __class__,_attrs - -
operator_itemgetter___reduce__ Lib/operator.py itemgetter.__reduce__ 307-308 __class__,_items - -
email_hvp_WhiteSpaceTokenList_value Lib/email/_header_value_parser.py WhiteSpaceTokenList.value 207-208 - - -
email_hvp_InvalidMailbox_display_name Lib/email/_header_value_parser.py InvalidMailbox.display_name 510-511 - - -
email_hvp_Terminal_pop_trailing_ws Lib/email/_header_value_parser.py Terminal.pop_trailing_ws 936-938 - - -
email_hvp_ValueTerminal_startswith_fws Lib/email/_header_value_parser.py ValueTerminal.startswith_fws 967-968 - - -
email_hvp_EWWhiteSpaceTerminal_value Lib/email/_header_value_parser.py EWWhiteSpaceTerminal.value 974-975 - - -
res_abc_ResourceReader_open_resource Lib/importlib/resources/abc.py ResourceReader.open_resource 28-37 - - -
res_abc_ResourceReader_resource_path Lib/importlib/resources/abc.py ResourceReader.resource_path 40-50 - - -
res_abc_ResourceReader_is_resource Lib/importlib/resources/abc.py ResourceReader.is_resource 53-58 - - -
res_abc_ResourceReader_contents Lib/importlib/resources/abc.py ResourceReader.contents 61-63 - - -
res_abc_TraversableResources_resource_path Lib/importlib/resources/abc.py TraversableResources.resource_path 182-183 - - -
res_readers_FileReader_files Lib/importlib/resources/readers.py FileReader.files 33-34 path - -
res_readers_MultiplexedPath_is_dir Lib/importlib/resources/readers.py MultiplexedPath.is_dir 91-92 - - -
res_readers_MultiplexedPath_is_file Lib/importlib/resources/readers.py MultiplexedPath.is_file 94-95 - - -
res_readers_NamespaceReader_files Lib/importlib/resources/readers.py NamespaceReader.files 183-184 path - -
statistics_NormalDist_mean Lib/statistics.py NormalDist.mean 1344-1346 _mu - -
statistics_NormalDist_median Lib/statistics.py NormalDist.median 1349-1351 _mu - -
statistics_NormalDist_mode Lib/statistics.py NormalDist.mode 1354-1360 _mu - -
statistics_NormalDist_stdev Lib/statistics.py NormalDist.stdev 1363-1365 _sigma - -
weakref_WeakValueDictionary___len__ Lib/weakref.py WeakValueDictionary.__len__ 125-126 data - more
weakref_WeakValueDictionary___repr__ Lib/weakref.py WeakValueDictionary.__repr__ 135-136 __class__ __name__ -
weakref_WeakKeyDictionary___len__ Lib/weakref.py WeakKeyDictionary.__len__ 328-329 data - more
weakref_WeakKeyDictionary___repr__ Lib/weakref.py WeakKeyDictionary.__repr__ 331-332 __class__ __name__ -
aio_locks_Lock_locked Lib/asyncio/locks.py Lock.locked 86-88 _locked - -
aio_locks_Event_is_set Lib/asyncio/locks.py Event.is_set 178-180 _value - -
aio_locks_Barrier_parties Lib/asyncio/locks.py Barrier.parties 603-605 _parties - -
csv_DictReader___iter__ Lib/csv.py DictReader.__iter__ 154-155 - - -
csv_DictReader_fieldnames Lib/csv.py DictReader.fieldnames 168-169 _fieldnames - -
csv_Sniffer___init__ Lib/csv.py Sniffer.__init__ 236-238 preferred - -
cookies_Morsel_key Lib/http/cookies.py Morsel.key 292-293 _key - -
cookies_Morsel_value Lib/http/cookies.py Morsel.value 296-297 _value - -
cookies_Morsel_coded_value Lib/http/cookies.py Morsel.coded_value 300-301 _coded_value - -
metadata_EntryPoint_module Lib/importlib/metadata/__init__.py EntryPoint.module 228-229 _match module more
metadata_EntryPoint_attr Lib/importlib/metadata/__init__.py EntryPoint.attr 232-233 _match attr more
metadata_EntryPoint__key Lib/importlib/metadata/__init__.py EntryPoint._key 295-296 name,value,group - -
ipaddress__BaseAddress___int__ Lib/ipaddress.py _BaseAddress.__int__ 566-567 _ip - -
ipaddress__BaseNetwork_prefixlen Lib/ipaddress.py _BaseNetwork.prefixlen 785-786 _prefixlen - -
ipaddress_IPv6Address_scope_id Lib/ipaddress.py IPv6Address.scope_id 2021-2030 _scope_id - -
stat_S_ISDOOR Lib/stat.py S_ISDOOR 78-80 - - -
stat_S_ISPORT Lib/stat.py S_ISPORT 82-84 - - -
stat_S_ISWHT Lib/stat.py S_ISWHT 86-88 - - -
dataclasses__HAS_DEFAULT_FACTORY_CLASS___repr__ Lib/dataclasses.py _HAS_DEFAULT_FACTORY_CLASS.__repr__ 176-177 - - -
dataclasses__FIELD_BASE___repr__ Lib/dataclasses.py _FIELD_BASE.__repr__ 195-196 name - -
fractions_Fraction_numerator Lib/fractions.py Fraction.numerator 442-443 _numerator - -
fractions_Fraction_denominator Lib/fractions.py Fraction.denominator 446-447 _denominator - -
genericpath_ALL_BUT_LAST___repr__ Lib/genericpath.py ALL_BUT_LAST.__repr__ 209-210 - - -
genericpath_ALLOW_MISSING___repr__ Lib/genericpath.py ALLOW_MISSING.__repr__ 217-218 - - -
gettext_NullTranslations_info Lib/gettext.py NullTranslations.info 322-323 _info - -
gettext_NullTranslations_charset Lib/gettext.py NullTranslations.charset 325-326 _charset - -
importlib_abc_MetaPathFinder_discover Lib/importlib/abc.py MetaPathFinder.discover 48-55 - - -
importlib_abc_PathEntryFinder_discover Lib/importlib/abc.py PathEntryFinder.discover 71-78 - - -
random_SystemRandom_seed Lib/random.py SystemRandom.seed 924-926 - - -
random_SystemRandom__notimplemented Lib/random.py SystemRandom._notimplemented 928-930 - - -
shlex_shlex_punctuation_chars Lib/shlex.py shlex.punctuation_chars 67-68 _punctuation_chars - -
shlex_shlex___iter__ Lib/shlex.py shlex.__iter__ 295-296 - - -
threading_Event_is_set Lib/threading.py Event.is_set 610-612 _flag - -
threading_Barrier_parties Lib/threading.py Barrier.parties 824-826 _parties - -
urlparse__ResultBase___copy__ Lib/urllib/parse.py _ResultBase.__copy__ 302-303 - - -
urlparse__ResultBase___deepcopy__ Lib/urllib/parse.py _ResultBase.__deepcopy__ 305-306 - - -
aio_futures_Future__log_traceback Lib/asyncio/futures.py Future._log_traceback 117-118 _Future__log_traceback - -
aio_queues_Queue_maxsize Lib/asyncio/queues.py Queue.maxsize 106-108 _maxsize - -
collections_Counter___missing__ Lib/collections/__init__.py Counter.__missing__ 619-622 - - -
getopt_GetoptError___str__ Lib/getopt.py GetoptError.__str__ 44-45 msg - -
importlib__abc_Loader_create_module Lib/importlib/_abc.py Loader.create_module 10-18 - - -
bootstrap_ModuleSpec_cached Lib/importlib/_bootstrap.py ModuleSpec.cached 626-627 _cached - -
meta_context_ExceptionTrap___enter__ Lib/importlib/metadata/_context.py ExceptionTrap.__enter__ 47-48 - - -
meta_functools_noop Lib/importlib/metadata/_functools.py noop 110-115 - - -
pickletools_StackObject___repr__ Lib/pickletools.py StackObject.__repr__ 976-977 name - -
plistlib_UID___index__ Lib/plistlib.py UID.__index__ 90-91 data - -
py_compile_PyCompileError___str__ Lib/py_compile.py PyCompileError.__str__ 62-63 msg - -
re_parser_State_groups Lib/re/_parser.py State.groups 84-85 groupwidths - more
elementpath__SelectorContext___init__ Lib/xml/etree/ElementPath.py _SelectorContext.__init__ 359-360 root - -
zoneinfo_ZoneInfo_key Lib/zoneinfo/_zoneinfo.py ZoneInfo.key 106-107 _key - -
"""
ROWS = [r.split(" ") for r in TABLE.strip().split("\n")]
LOG = []
OBJS = []
ID = [0]


def modname(path):
    m = path[4:-3].replace("/", ".")
    return m[:-9] if m.endswith(".__init__") else m


def stem(filename):
    return filename.strip("<>").split()[-1].removesuffix(".py").replace("/", ".").removesuffix(".__init__")


def unwrap(v):
    if isinstance(v, (staticmethod, classmethod)):
        return [v.__func__]
    return [f for f in (getattr(v, "fget", None), getattr(v, "fset", None), v) if f is not None]


def load():
    keep, bad = {}, []
    for r in ROWS:
        importlib.import_module(modname(r[1]))
    objs = gc.get_objects()
    funs = {}
    for o in objs:
        if type(o) is types.FunctionType:
            funs.setdefault(o.__qualname__, []).append(o)
    classes = {}
    for o in objs:
        if isinstance(o, type):
            classes.setdefault(o.__qualname__, []).append(o)
    for nm, path, q, lines, names, second, more in ROWS:
        a, b = map(int, lines.split("-"))
        fs = [f for f in funs.get(q, []) if stem(f.__code__.co_filename).endswith(modname(path)) and a - 3 <= f.__code__.co_firstlineno <= b
              and max(l for _, _, l in f.__code__.co_lines() if l) <= b]
        if not fs:
            bad.append(q)
            continue
        f = fs[0]
        cls = object
        if "." in q:
            for c in classes.get(q.rpartition(".")[0], []):
                if any(f is g for g in unwrap(c.__dict__.get(q.rpartition(".")[2]))):
                    cls = c
        keep[nm] = (f, cls, sys.modules[f.__module__] if f.__module__ in sys.modules else None, names.split(","), second.split(","), path, q, more == "more")
    assert not bad, bad
    return keep


def hook(w, ok):
    def f(self, *a):
        k = type(self).__name__
        if k == "N":
            raise AssertionError
        LOG.append(w + " " + k)
        if k == "B":
            raise ValueError("boom")
        return ok(self, *a)
    return f


def advance(self):
    LOG.append("next " + type(self).__name__)
    if not self.stock:
        raise StopIteration
    v = self.stock.pop(0)
    if v is None:
        raise ValueError("boom")
    return v


HOOKS = {
    "__call__": hook("call", lambda self, *a: OBJS[2] if type(self).__name__ == "G" else a),
    "__await__": hook("await", lambda self: Nine()),
    "__len__": hook("len", lambda self: 5),
    "__iter__": hook("iter", lambda self: self),
    "__next__": advance,
    "__eq__": hook("eq", lambda self, o: "eq"),
    "__str__": hook("str", lambda self: "S"),
    "__hash__": hook("hash", lambda self: 0),
    "__bool__": hook("bool", lambda self: True),
}
class Nine:
    def __iter__(self):
        return self

    def __next__(self):
        raise StopIteration(9)


KINDS = {k: type(k, (), dict(HOOKS)) for k in "FGB"}
KINDS["N"] = type("N", (), {"__str__": lambda self: "N"})


def code_property(c):
    def run(self, w):
        if c == 0:
            LOG.append(w)
            return "P"
        if c == 1:
            raise ValueError("boom")
        if c == 2:
            raise AttributeError("boo")
        object.__setattr__(self, "zz", 1)
        return 3
    return property(lambda self: run(self, "get"), lambda self, v: run(self, "set") and None)


FUN = load()


def make(cls, spec, module):
    ns = {k: code_property(v["code"]) for k, v in spec["attrs"] if isinstance(v, dict) and "code" in v}
    ns["__call__"] = HOOKS["__call__"]
    ns["__del__"] = lambda self: None  # the one of the class would run in a later case
    for k, v in spec["attrs"]:
        if k == "__class__" and k not in ns:
            ns[k] = dec(v)
    ns["__module__"] = module
    for c in (cls, object):
        try:
            X = type("X", (c,), dict(ns))
            X.__abstractmethods__ = frozenset()
            items = [dec(v) for v in spec["items"]]
            for b in (object, str, list, tuple, int, dict, BaseException):
                try:
                    return X, b.__new__(X, items) if b is tuple else b.__new__(X)
                except TypeError:
                    pass
        except (TypeError, AttributeError):  # an enum class, a final class
            pass
    raise AssertionError(cls)


def dec(j):
    if isinstance(j, list):
        return tuple(map(dec, j))
    if isinstance(j, dict):
        return OBJS[j["ref"]] if "ref" in j else bytes(j["bytes"])
    return j


FIELDS = {"KeysView": ["_mapping"], "ItemsView": ["_mapping"], "ValuesView": ["_mapping"], "Decimal": ["_sign", "_int", "_exp", "_is_special"],
          "deque": [], "list": [], "tuple_iterator": []}


def enc(v, mod):
    for i, o in enumerate(OBJS):
        if o is v:
            return {"ref": i}
    if v is None or type(v) in (bool, int, str):
        return v
    if type(v) is bytes:
        return {"bytes": list(v)}
    if type(v) is tuple:
        return [enc(x, mod) for x in v]
    if v is getattr(mod, "_NaN", OBJS):
        return {"glob": "_NaN"}
    n = type(v).__name__
    assert set(getattr(v, "__dict__", {})) <= set(FIELDS[n])
    return {"new": n, "attrs": [[a, enc(getattr(v, a), mod)] for a in FIELDS[n]], "items": [] if n in ("KeysView", "ItemsView", "ValuesView", "Decimal") else [enc(x, mod) for x in list(v)]}


def raised(e, mod):
    return ["raise", type(e).__name__, [enc(a, mod) for a in e.args]]


def attempt(thunk, mod):
    try:
        return ["gives", enc(thunk(), mod)]
    except Exception as e:
        return raised(e, mod)


def drive(co):
    try:
        co.send(None)
    except StopIteration as e:
        return e.value
    raise AssertionError("a pause")


def run(case):
    f, cls, mod, names, second, *_ = FUN[case["f"]]
    LOG.clear()
    OBJS[:] = [None, KINDS[case["objs"][1]["cls"]](), KINDS[case["objs"][2]["cls"]]()]
    X, x = make(cls, case["objs"][0], case["module"])
    OBJS[0] = x
    for o, spec in zip(OBJS, case["objs"]):
        o_items = [dec(v) for v in spec["items"]]
        if o is not x:
            o.stock = o_items
        for k, v in spec["attrs"]:
            if isinstance(v, dict) and "code" in v:
                if o is not x:
                    raise AssertionError
            elif k != "__class__":
                object.__setattr__(o, k, dec(v))
    this = dec(case["self"])
    args = [dec(a) for a in case["args"]]
    if case["id"]:
        f.__globals__["id"] = lambda o: case["id"] if o is this else 1 / 0
    try:
        if f.__code__.co_flags & 0x20:
            r, g = [], f(this, *args)
            for _ in range(5):
                try:
                    r.append(["yields", enc(next(g), mod)])
                except StopIteration:
                    r.append("end")
                except Exception as e:
                    r.append(raised(e, mod))
        elif f.__code__.co_flags & 0x80:
            co = f(this, *args)
            assert not LOG
            r = attempt(lambda: drive(co), mod)
        else:
            r = attempt(lambda: f(this, *args), mod)
    finally:
        if case["id"]:
            del f.__globals__["id"]
    log = list(LOG)
    heap = []
    for o, spec in zip(OBJS, case["objs"]):
        l = []
        codes = {k for k, v in spec["attrs"] if isinstance(v, dict) and "code" in v}
        for n in case["names"]:
            if o is x and n in second and n not in names:
                continue
            if n in codes:
                l.append([n, "code"])
            elif n == "__class__":
                if any(k == n for k, _ in spec["attrs"]):
                    l.append([n, enc(X.__dict__[n], mod)])
            else:
                try:
                    l.append([n, enc(object.__getattribute__(o, n), mod)])
                except AttributeError:
                    pass
        heap.append(l + [[enc(v, mod) for v in (spec["items"] and [dec(v) for v in spec["items"]] if o is x else o.stock)]])
    return {"ok": [r, heap, log]}


CONST = [None, True, False, 0, 1, -3, 2**70, "", "ab", {"bytes": []}, {"bytes": [120]}, [], [1, "a", None]]
ORDER = []


def value(rng):
    return {"ref": rng.randrange(3)} if rng.random() < 0.45 else rng.choice(CONST)


def gen(rng):
    if not ORDER:
        ORDER.extend(FUN)
        rng.shuffle(ORDER)
    nm = ORDER.pop()
    f, cls, mod, names, second, path, q, more = FUN[nm]
    code = f.__code__
    lo = code.co_argcount - len(f.__defaults__ or ()) - 1
    n = rng.randint(max(lo, 0), max(code.co_argcount - 1, 0)) + (rng.randrange(3) if code.co_flags & 4 else 0)
    args = [value(rng) for _ in range(n)]
    attrs = []
    for k in dict.fromkeys(names + rng.sample(["zz", "qq"], rng.randrange(3))):
        if k == "-":
            continue
        t = rng.random()
        if k == "__class__":
            attrs.append([k, (value(rng) if t < 0.2 else {"ref": rng.randrange(1, 3)}) if t < 0.7 else {"code": rng.randrange(4)}])
        elif t < 0.55:
            attrs.append([k, value(rng)])
        elif t < 0.85 and k in names:
            attrs.append([k, {"code": rng.randrange(4)}])
        elif cls is not object and k in names and hasattr(cls, k) and not isinstance(cls.__dict__.get(k), types.MemberDescriptorType):
            attrs.append([k, value(rng)])  # the class has a default
    rng.shuffle(attrs)
    items = [rng.choice(CONST) for _ in range(rng.randrange(4))]
    objs = [{"cls": "X", "attrs": attrs, "items": items if issubclass(cls, tuple) else []}]
    for _ in range(2):
        objs.append({"cls": rng.choice("FFGBN"), "attrs": [[k, value(rng)] for k in second if k != "-" and rng.random() < 0.7],
                     "items": [rng.choice(CONST) for _ in range(rng.randrange(4))]})
    if any(k == "__class__" and v == {"ref": 0} for k, v in attrs):
        return None
    if more and any(k in names and v == {"ref": 0} for k, v in attrs):
        return None  # the hooks are on the objects 1 and 2 only
    module = rng.choice(["m", "__main__"])
    if module == "m" and any(isinstance(cls.__dict__.get(k), types.MemberDescriptorType) for k in names):
        objs[0]["cls"] = "m.X"  # the text for an empty slot has the module
    this = {"ref": 0}
    if names == ["-"] and "." not in q or path == "Lib/glob.py":
        this = value(rng)
    ident = rng.choice([1, 9, 10, 255, 2**31, rng.randrange(1, 2**64)]) if "repr" in q and path == "Lib/weakref.py" else 0
    if ident:  # the text of a non-empty tuple or bytes is not in the model
        flat = [v for o in objs for _, v in o["attrs"]]
        if any(isinstance(v, list) and v or isinstance(v, dict) and v.get("bytes") for v in flat) or any(v == {"ref": 0} for v in flat):
            return None
    return {"mod": "corelibs", "fn": "easy.run", "f": nm, "objs": objs, "self": this, "args": args, "id": ident,
            "module": module, "names": [k for k in dict.fromkeys(names + second + ["zz", "qq"]) if k != "-"]}


def run_python(case):
    return json.loads(json.dumps(run(case)))


if __name__ == "__main__":
    main(gen, run_python)
