import PyLean.CoreLibs.Easy.Stubs
import PyLean.CoreLibs.Easy.Abc
import PyLean.CoreLibs.Easy.LibA
import PyLean.CoreLibs.Easy.LibB

/-! The Python functions with a small body, by name, for the difftest. -/

namespace PyLean.CoreLibs.Easy

def table_numbers : List (String × (Body ⊕ Gen)) := [
  ("numbers_Complex___complex__", .inl numbers_Complex___complex__),
  ("numbers_Complex_real", .inl numbers_Complex_real),
  ("numbers_Complex_imag", .inl numbers_Complex_imag),
  ("numbers_Complex___add__", .inl numbers_Complex___add__),
  ("numbers_Complex___radd__", .inl numbers_Complex___radd__),
  ("numbers_Complex___neg__", .inl numbers_Complex___neg__),
  ("numbers_Complex___pos__", .inl numbers_Complex___pos__),
  ("numbers_Complex___mul__", .inl numbers_Complex___mul__),
  ("numbers_Complex___rmul__", .inl numbers_Complex___rmul__),
  ("numbers_Complex___truediv__", .inl numbers_Complex___truediv__),
  ("numbers_Complex___rtruediv__", .inl numbers_Complex___rtruediv__),
  ("numbers_Complex___pow__", .inl numbers_Complex___pow__),
  ("numbers_Complex___rpow__", .inl numbers_Complex___rpow__),
  ("numbers_Complex___abs__", .inl numbers_Complex___abs__),
  ("numbers_Complex_conjugate", .inl numbers_Complex_conjugate),
  ("numbers_Complex___eq__", .inl numbers_Complex___eq__),
  ("numbers_Real___float__", .inl numbers_Real___float__),
  ("numbers_Real___trunc__", .inl numbers_Real___trunc__),
  ("numbers_Real___floor__", .inl numbers_Real___floor__),
  ("numbers_Real___ceil__", .inl numbers_Real___ceil__),
  ("numbers_Real___round__", .inl numbers_Real___round__),
  ("numbers_Real___floordiv__", .inl numbers_Real___floordiv__),
  ("numbers_Real___rfloordiv__", .inl numbers_Real___rfloordiv__),
  ("numbers_Real___mod__", .inl numbers_Real___mod__),
  ("numbers_Real___rmod__", .inl numbers_Real___rmod__),
  ("numbers_Real___lt__", .inl numbers_Real___lt__),
  ("numbers_Real___le__", .inl numbers_Real___le__),
  ("numbers_Rational_numerator", .inl numbers_Rational_numerator),
  ("numbers_Rational_denominator", .inl numbers_Rational_denominator),
  ("numbers_Integral___int__", .inl numbers_Integral___int__),
  ("numbers_Integral___pow__", .inl numbers_Integral___pow__),
  ("numbers_Integral___lshift__", .inl numbers_Integral___lshift__),
  ("numbers_Integral___rlshift__", .inl numbers_Integral___rlshift__),
  ("numbers_Integral___rshift__", .inl numbers_Integral___rshift__),
  ("numbers_Integral___rrshift__", .inl numbers_Integral___rrshift__),
  ("numbers_Integral___and__", .inl numbers_Integral___and__),
  ("numbers_Integral___rand__", .inl numbers_Integral___rand__),
  ("numbers_Integral___xor__", .inl numbers_Integral___xor__),
  ("numbers_Integral___rxor__", .inl numbers_Integral___rxor__),
  ("numbers_Integral___or__", .inl numbers_Integral___or__),
  ("numbers_Integral___ror__", .inl numbers_Integral___ror__),
  ("numbers_Integral___invert__", .inl numbers_Integral___invert__),
  ("numbers_Real_imag", .inl numbers_Real_imag),
  ("numbers_Integral_denominator", .inl numbers_Integral_denominator)]
def table_codecs : List (String × (Body ⊕ Gen)) := [
  ("codecs_Codec_encode", .inl codecs_Codec_encode),
  ("codecs_Codec_decode", .inl codecs_Codec_decode),
  ("codecs_IncrementalEncoder_encode", .inl codecs_IncrementalEncoder_encode),
  ("codecs_IncrementalEncoder_getstate", .inl codecs_IncrementalEncoder_getstate),
  ("codecs_BufferedIncrementalEncoder__buffer_encode", .inl codecs_BufferedIncrementalEncoder__buffer_encode),
  ("codecs_IncrementalDecoder_decode", .inl codecs_IncrementalDecoder_decode),
  ("codecs_IncrementalDecoder_getstate", .inl codecs_IncrementalDecoder_getstate),
  ("codecs_BufferedIncrementalDecoder__buffer_decode", .inl codecs_BufferedIncrementalDecoder__buffer_decode),
  ("codecs_StreamReader_decode", .inl codecs_StreamReader_decode),
  ("codecs_StreamWriter___enter__", .inl codecs_StreamWriter___enter__),
  ("codecs_StreamReader___iter__", .inl codecs_StreamReader___iter__),
  ("codecs_StreamReader___enter__", .inl codecs_StreamReader___enter__),
  ("codecs_StreamReaderWriter___iter__", .inl codecs_StreamReaderWriter___iter__),
  ("codecs_StreamReaderWriter___enter__", .inl codecs_StreamReaderWriter___enter__),
  ("codecs_StreamRecoder___iter__", .inl codecs_StreamRecoder___iter__),
  ("codecs_StreamRecoder___enter__", .inl codecs_StreamRecoder___enter__)]
def table_glob : List (String × (Body ⊕ Gen)) := [
  ("glob__GlobberBase_lexists", .inl glob__GlobberBase_lexists),
  ("glob__GlobberBase_scandir", .inl glob__GlobberBase_scandir),
  ("glob__GlobberBase_concat_path", .inl glob__GlobberBase_concat_path),
  ("glob__GlobberBase_stringify_path", .inl glob__GlobberBase_stringify_path),
  ("glob__StringGlobber_stringify_path", .inl glob__StringGlobber_stringify_path)]
def table_uuid : List (String × (Body ⊕ Gen)) := [
  ("uuid_UUID___setattr__", .inl uuid_UUID___setattr__),
  ("uuid_UUID___int__", .inl uuid_UUID___int__)]
def table_abc : List (String × (Body ⊕ Gen)) := [
  ("abc_Hashable___hash__", .inl abc_Hashable___hash__),
  ("abc_Awaitable___await__", .inr abc_Awaitable___await__),
  ("abc_Coroutine_send", .inl abc_Coroutine_send),
  ("abc_AsyncIterable___aiter__", .inl abc_AsyncIterable___aiter__),
  ("abc_AsyncIterator___anext__", .inl abc_AsyncIterator___anext__),
  ("abc_AsyncIterator___aiter__", .inl abc_AsyncIterator___aiter__),
  ("abc_AsyncGenerator___anext__", .inl abc_AsyncGenerator___anext__),
  ("abc_AsyncGenerator_asend", .inl abc_AsyncGenerator_asend),
  ("abc_Iterable___iter__", .inr abc_Iterable___iter__),
  ("abc_Iterator___next__", .inl abc_Iterator___next__),
  ("abc_Iterator___iter__", .inl abc_Iterator___iter__),
  ("abc_Reversible___reversed__", .inr abc_Reversible___reversed__),
  ("abc_Generator___next__", .inl abc_Generator___next__),
  ("abc_Generator_send", .inl abc_Generator_send),
  ("abc_Sized___len__", .inl abc_Sized___len__),
  ("abc_Container___contains__", .inl abc_Container___contains__),
  ("abc_Buffer___buffer__", .inl abc_Buffer___buffer__),
  ("abc_Callable___call__", .inl abc_Callable___call__),
  ("abc_Set__from_iterable", .inl abc_Set__from_iterable),
  ("abc_MutableSet_add", .inl abc_MutableSet_add),
  ("abc_MutableSet_discard", .inl abc_MutableSet_discard),
  ("abc_Mapping_keys", .inl abc_Mapping_keys),
  ("abc_Mapping_items", .inl abc_Mapping_items),
  ("abc_Mapping_values", .inl abc_Mapping_values),
  ("abc_MappingView___init__", .inl abc_MappingView___init__),
  ("abc_MappingView___len__", .inl abc_MappingView___len__),
  ("abc_KeysView___iter__", .inr abc_KeysView___iter__),
  ("abc_MutableMapping___delitem__", .inl abc_MutableMapping___delitem__),
  ("abc_MutableSequence___setitem__", .inl abc_MutableSequence___setitem__),
  ("abc_MutableSequence___delitem__", .inl abc_MutableSequence___delitem__)]
def table_pydatetime : List (String × (Body ⊕ Gen)) := [
  ("pydatetime_timedelta_days", .inl pydatetime_timedelta_days),
  ("pydatetime_timedelta_seconds", .inl pydatetime_timedelta_seconds),
  ("pydatetime_timedelta_microseconds", .inl pydatetime_timedelta_microseconds),
  ("pydatetime_date_year", .inl pydatetime_date_year),
  ("pydatetime_date_month", .inl pydatetime_date_month),
  ("pydatetime_date_day", .inl pydatetime_date_day),
  ("pydatetime_IsoCalendarDate_year", .inl pydatetime_IsoCalendarDate_year),
  ("pydatetime_IsoCalendarDate_week", .inl pydatetime_IsoCalendarDate_week),
  ("pydatetime_IsoCalendarDate_weekday", .inl pydatetime_IsoCalendarDate_weekday),
  ("pydatetime_time_hour", .inl pydatetime_time_hour),
  ("pydatetime_time_minute", .inl pydatetime_time_minute),
  ("pydatetime_time_second", .inl pydatetime_time_second),
  ("pydatetime_time_microsecond", .inl pydatetime_time_microsecond),
  ("pydatetime_time_tzinfo", .inl pydatetime_time_tzinfo),
  ("pydatetime_time_fold", .inl pydatetime_time_fold),
  ("pydatetime_datetime_hour", .inl pydatetime_datetime_hour),
  ("pydatetime_datetime_minute", .inl pydatetime_datetime_minute),
  ("pydatetime_datetime_second", .inl pydatetime_datetime_second),
  ("pydatetime_datetime_microsecond", .inl pydatetime_datetime_microsecond),
  ("pydatetime_datetime_tzinfo", .inl pydatetime_datetime_tzinfo),
  ("pydatetime_datetime_fold", .inl pydatetime_datetime_fold)]
def table_contextlib : List (String × (Body ⊕ Gen)) := [
  ("contextlib_AbstractContextManager___enter__", .inl contextlib_AbstractContextManager___enter__),
  ("contextlib_AbstractContextManager___exit__", .inl contextlib_AbstractContextManager___exit__),
  ("contextlib_AbstractAsyncContextManager___aenter__", .inl contextlib_AbstractAsyncContextManager___aenter__),
  ("contextlib_AbstractAsyncContextManager___aexit__", .inl contextlib_AbstractAsyncContextManager___aexit__),
  ("contextlib_ContextDecorator__recreate_cm", .inl contextlib_ContextDecorator__recreate_cm),
  ("contextlib_AsyncContextDecorator__recreate_cm", .inl contextlib_AsyncContextDecorator__recreate_cm),
  ("contextlib_closing___init__", .inl contextlib_closing___init__),
  ("contextlib_closing___enter__", .inl contextlib_closing___enter__),
  ("contextlib_aclosing___init__", .inl contextlib_aclosing___init__),
  ("contextlib_aclosing___aenter__", .inl contextlib_aclosing___aenter__),
  ("contextlib_suppress___init__", .inl contextlib_suppress___init__),
  ("contextlib_suppress___enter__", .inl contextlib_suppress___enter__),
  ("contextlib__BaseExitStack___init__", .inl contextlib__BaseExitStack___init__),
  ("contextlib_ExitStack___enter__", .inl contextlib_ExitStack___enter__),
  ("contextlib_AsyncExitStack___aenter__", .inl contextlib_AsyncExitStack___aenter__),
  ("contextlib_nullcontext___init__", .inl contextlib_nullcontext___init__),
  ("contextlib_nullcontext___enter__", .inl contextlib_nullcontext___enter__),
  ("contextlib_nullcontext___exit__", .inl contextlib_nullcontext___exit__),
  ("contextlib_nullcontext___aenter__", .inl contextlib_nullcontext___aenter__),
  ("contextlib_nullcontext___aexit__", .inl contextlib_nullcontext___aexit__)]
def table_pyio : List (String × (Body ⊕ Gen)) := [
  ("pyio_IOBase_seekable", .inl pyio_IOBase_seekable),
  ("pyio_IOBase_readable", .inl pyio_IOBase_readable),
  ("pyio_IOBase_writable", .inl pyio_IOBase_writable),
  ("pyio_IOBase_closed", .inl pyio_IOBase_closed),
  ("pyio__BufferedIOMixin_raw", .inl pyio__BufferedIOMixin_raw),
  ("pyio_FileIO_closefd", .inl pyio_FileIO_closefd),
  ("pyio_TextIOBase_encoding", .inl pyio_TextIOBase_encoding),
  ("pyio_TextIOBase_newlines", .inl pyio_TextIOBase_newlines),
  ("pyio_TextIOBase_errors", .inl pyio_TextIOBase_errors),
  ("pyio_TextIOWrapper_encoding", .inl pyio_TextIOWrapper_encoding),
  ("pyio_TextIOWrapper_errors", .inl pyio_TextIOWrapper_errors),
  ("pyio_TextIOWrapper_line_buffering", .inl pyio_TextIOWrapper_line_buffering),
  ("pyio_TextIOWrapper_write_through", .inl pyio_TextIOWrapper_write_through),
  ("pyio_TextIOWrapper_buffer", .inl pyio_TextIOWrapper_buffer),
  ("pyio_StringIO_errors", .inl pyio_StringIO_errors),
  ("pyio_StringIO_encoding", .inl pyio_StringIO_encoding)]
def table_pydecimal : List (String × (Body ⊕ Gen)) := [
  ("pydecimal_DecimalException_handle", .inl pydecimal_DecimalException_handle),
  ("pydecimal_ConversionSyntax_handle", .inl pydecimal_ConversionSyntax_handle),
  ("pydecimal_DivisionImpossible_handle", .inl pydecimal_DivisionImpossible_handle),
  ("pydecimal_DivisionUndefined_handle", .inl pydecimal_DivisionUndefined_handle),
  ("pydecimal_InvalidContext_handle", .inl pydecimal_InvalidContext_handle),
  ("pydecimal_Decimal_real", .inl pydecimal_Decimal_real),
  ("pydecimal_Decimal_imag", .inl pydecimal_Decimal_imag),
  ("pydecimal_Decimal_conjugate", .inl pydecimal_Decimal_conjugate),
  ("pydecimal_Decimal_canonical", .inl pydecimal_Decimal_canonical),
  ("pydecimal_Decimal_is_canonical", .inl pydecimal_Decimal_is_canonical),
  ("pydecimal_Decimal_is_signed", .inl pydecimal_Decimal_is_signed),
  ("pydecimal_Decimal_radix", .inl pydecimal_Decimal_radix),
  ("pydecimal_Context_radix", .inl pydecimal_Context_radix)]
def table_enum : List (String × (Body ⊕ Gen)) := [
  ("enum__not_given___repr__", .inl enum__not_given___repr__),
  ("enum__auto_null___repr__", .inl enum__auto_null___repr__),
  ("enum_EnumType___bool__", .inl enum_EnumType___bool__),
  ("enum_Enum__missing_", .inl enum_Enum__missing_),
  ("enum_Enum___deepcopy__", .inl enum_Enum___deepcopy__),
  ("enum_Enum___copy__", .inl enum_Enum___copy__),
  ("enum_Enum_name", .inl enum_Enum_name),
  ("enum_Enum_value", .inl enum_Enum_value),
  ("enum_verify___init__", .inl enum_verify___init__)]
def table_res_adapters : List (String × (Body ⊕ Gen)) := [
  ("res_adapters_TraversableResourcesLoader___init__", .inl res_adapters_TraversableResourcesLoader___init__),
  ("res_adapters_CompatibilityFiles_SpecPath_is_file", .inl res_adapters_CompatibilityFiles_SpecPath_is_file),
  ("res_adapters_CompatibilityFiles_SpecPath_name", .inl res_adapters_CompatibilityFiles_SpecPath_name),
  ("res_adapters_CompatibilityFiles_ChildPath_iterdir", .inl res_adapters_CompatibilityFiles_ChildPath_iterdir),
  ("res_adapters_CompatibilityFiles_ChildPath_name", .inl res_adapters_CompatibilityFiles_ChildPath_name),
  ("res_adapters_CompatibilityFiles_OrphanPath_iterdir", .inl res_adapters_CompatibilityFiles_OrphanPath_iterdir),
  ("res_adapters_CompatibilityFiles_OrphanPath_is_file", .inl res_adapters_CompatibilityFiles_OrphanPath_is_file),
  ("res_adapters_CompatibilityFiles_OrphanPath_open", .inl res_adapters_CompatibilityFiles_OrphanPath_open),
  ("res_adapters_CompatibilityFiles___init__", .inl res_adapters_CompatibilityFiles___init__)]
def table_bootstrap_external : List (String × (Body ⊕ Gen)) := [
  ("bootstrap_external__LoaderBasics_create_module", .inl bootstrap_external__LoaderBasics_create_module),
  ("bootstrap_external_SourcelessFileLoader_get_source", .inl bootstrap_external_SourcelessFileLoader_get_source),
  ("bootstrap_external_ExtensionFileLoader_get_code", .inl bootstrap_external_ExtensionFileLoader_get_code),
  ("bootstrap_external_ExtensionFileLoader_get_source", .inl bootstrap_external_ExtensionFileLoader_get_source),
  ("bootstrap_external_NamespaceLoader_is_package", .inl bootstrap_external_NamespaceLoader_is_package),
  ("bootstrap_external_NamespaceLoader_get_source", .inl bootstrap_external_NamespaceLoader_get_source),
  ("bootstrap_external_NamespaceLoader_create_module", .inl bootstrap_external_NamespaceLoader_create_module)]
def table_res_simple : List (String × (Body ⊕ Gen)) := [
  ("res_simple_ResourceContainer___init__", .inl res_simple_ResourceContainer___init__),
  ("res_simple_ResourceContainer_is_dir", .inl res_simple_ResourceContainer_is_dir),
  ("res_simple_ResourceContainer_is_file", .inl res_simple_ResourceContainer_is_file),
  ("res_simple_ResourceContainer_open", .inl res_simple_ResourceContainer_open),
  ("res_simple_ResourceHandle_is_file", .inl res_simple_ResourceHandle_is_file),
  ("res_simple_ResourceHandle_is_dir", .inl res_simple_ResourceHandle_is_dir),
  ("res_simple_ResourceHandle_joinpath", .inl res_simple_ResourceHandle_joinpath)]
def table_aio_tasks : List (String × (Body ⊕ Gen)) := [
  ("aio_tasks_Task_get_coro", .inl aio_tasks_Task_get_coro),
  ("aio_tasks_Task_get_context", .inl aio_tasks_Task_get_context),
  ("aio_tasks_Task_get_name", .inl aio_tasks_Task_get_name),
  ("aio_tasks_Task_cancelling", .inl aio_tasks_Task_cancelling),
  ("aio_tasks__AsCompletedIterator___aiter__", .inl aio_tasks__AsCompletedIterator___aiter__),
  ("aio_tasks__AsCompletedIterator___iter__", .inl aio_tasks__AsCompletedIterator___iter__)]
def table_operator : List (String × (Body ⊕ Gen)) := [
  ("operator_attrgetter___reduce__", .inl operator_attrgetter___reduce__),
  ("operator_itemgetter___reduce__", .inl operator_itemgetter___reduce__)]
def table_email_hvp : List (String × (Body ⊕ Gen)) := [
  ("email_hvp_WhiteSpaceTokenList_value", .inl email_hvp_WhiteSpaceTokenList_value),
  ("email_hvp_InvalidMailbox_display_name", .inl email_hvp_InvalidMailbox_display_name),
  ("email_hvp_Terminal_pop_trailing_ws", .inl email_hvp_Terminal_pop_trailing_ws),
  ("email_hvp_ValueTerminal_startswith_fws", .inl email_hvp_ValueTerminal_startswith_fws),
  ("email_hvp_EWWhiteSpaceTerminal_value", .inl email_hvp_EWWhiteSpaceTerminal_value)]
def table_res_abc : List (String × (Body ⊕ Gen)) := [
  ("res_abc_ResourceReader_open_resource", .inl res_abc_ResourceReader_open_resource),
  ("res_abc_ResourceReader_resource_path", .inl res_abc_ResourceReader_resource_path),
  ("res_abc_ResourceReader_is_resource", .inl res_abc_ResourceReader_is_resource),
  ("res_abc_ResourceReader_contents", .inl res_abc_ResourceReader_contents),
  ("res_abc_TraversableResources_resource_path", .inl res_abc_TraversableResources_resource_path)]
def table_res_readers : List (String × (Body ⊕ Gen)) := [
  ("res_readers_FileReader_files", .inl res_readers_FileReader_files),
  ("res_readers_MultiplexedPath_is_dir", .inl res_readers_MultiplexedPath_is_dir),
  ("res_readers_MultiplexedPath_is_file", .inl res_readers_MultiplexedPath_is_file),
  ("res_readers_NamespaceReader_files", .inl res_readers_NamespaceReader_files)]
def table_statistics : List (String × (Body ⊕ Gen)) := [
  ("statistics_NormalDist_mean", .inl statistics_NormalDist_mean),
  ("statistics_NormalDist_median", .inl statistics_NormalDist_median),
  ("statistics_NormalDist_mode", .inl statistics_NormalDist_mode),
  ("statistics_NormalDist_stdev", .inl statistics_NormalDist_stdev)]
def table_weakref : List (String × (Body ⊕ Gen)) := [
  ("weakref_WeakValueDictionary___len__", .inl weakref_WeakValueDictionary___len__),
  ("weakref_WeakValueDictionary___repr__", .inl weakref_WeakValueDictionary___repr__),
  ("weakref_WeakKeyDictionary___len__", .inl weakref_WeakKeyDictionary___len__),
  ("weakref_WeakKeyDictionary___repr__", .inl weakref_WeakKeyDictionary___repr__)]
def table_aio_locks : List (String × (Body ⊕ Gen)) := [
  ("aio_locks_Lock_locked", .inl aio_locks_Lock_locked),
  ("aio_locks_Event_is_set", .inl aio_locks_Event_is_set),
  ("aio_locks_Barrier_parties", .inl aio_locks_Barrier_parties)]
def table_csv : List (String × (Body ⊕ Gen)) := [
  ("csv_DictReader___iter__", .inl csv_DictReader___iter__),
  ("csv_DictReader_fieldnames", .inl csv_DictReader_fieldnames),
  ("csv_Sniffer___init__", .inl csv_Sniffer___init__)]
def table_cookies : List (String × (Body ⊕ Gen)) := [
  ("cookies_Morsel_key", .inl cookies_Morsel_key),
  ("cookies_Morsel_value", .inl cookies_Morsel_value),
  ("cookies_Morsel_coded_value", .inl cookies_Morsel_coded_value)]
def table_metadata : List (String × (Body ⊕ Gen)) := [
  ("metadata_EntryPoint_module", .inl metadata_EntryPoint_module),
  ("metadata_EntryPoint_attr", .inl metadata_EntryPoint_attr),
  ("metadata_EntryPoint__key", .inl metadata_EntryPoint__key)]
def table_ipaddress : List (String × (Body ⊕ Gen)) := [
  ("ipaddress__BaseAddress___int__", .inl ipaddress__BaseAddress___int__),
  ("ipaddress__BaseNetwork_prefixlen", .inl ipaddress__BaseNetwork_prefixlen),
  ("ipaddress_IPv6Address_scope_id", .inl ipaddress_IPv6Address_scope_id)]
def table_stat : List (String × (Body ⊕ Gen)) := [
  ("stat_S_ISDOOR", .inl stat_S_ISDOOR),
  ("stat_S_ISPORT", .inl stat_S_ISPORT),
  ("stat_S_ISWHT", .inl stat_S_ISWHT)]
def table_dataclasses : List (String × (Body ⊕ Gen)) := [
  ("dataclasses__HAS_DEFAULT_FACTORY_CLASS___repr__", .inl dataclasses__HAS_DEFAULT_FACTORY_CLASS___repr__),
  ("dataclasses__FIELD_BASE___repr__", .inl dataclasses__FIELD_BASE___repr__)]
def table_fractions : List (String × (Body ⊕ Gen)) := [
  ("fractions_Fraction_numerator", .inl fractions_Fraction_numerator),
  ("fractions_Fraction_denominator", .inl fractions_Fraction_denominator)]
def table_genericpath : List (String × (Body ⊕ Gen)) := [
  ("genericpath_ALL_BUT_LAST___repr__", .inl genericpath_ALL_BUT_LAST___repr__),
  ("genericpath_ALLOW_MISSING___repr__", .inl genericpath_ALLOW_MISSING___repr__)]
def table_gettext : List (String × (Body ⊕ Gen)) := [
  ("gettext_NullTranslations_info", .inl gettext_NullTranslations_info),
  ("gettext_NullTranslations_charset", .inl gettext_NullTranslations_charset)]
def table_importlib_abc : List (String × (Body ⊕ Gen)) := [
  ("importlib_abc_MetaPathFinder_discover", .inl importlib_abc_MetaPathFinder_discover),
  ("importlib_abc_PathEntryFinder_discover", .inl importlib_abc_PathEntryFinder_discover)]
def table_random : List (String × (Body ⊕ Gen)) := [
  ("random_SystemRandom_seed", .inl random_SystemRandom_seed),
  ("random_SystemRandom__notimplemented", .inl random_SystemRandom__notimplemented)]
def table_shlex : List (String × (Body ⊕ Gen)) := [
  ("shlex_shlex_punctuation_chars", .inl shlex_shlex_punctuation_chars),
  ("shlex_shlex___iter__", .inl shlex_shlex___iter__)]
def table_threading : List (String × (Body ⊕ Gen)) := [
  ("threading_Event_is_set", .inl threading_Event_is_set),
  ("threading_Barrier_parties", .inl threading_Barrier_parties)]
def table_urlparse : List (String × (Body ⊕ Gen)) := [
  ("urlparse__ResultBase___copy__", .inl urlparse__ResultBase___copy__),
  ("urlparse__ResultBase___deepcopy__", .inl urlparse__ResultBase___deepcopy__)]
def table_aio_futures : List (String × (Body ⊕ Gen)) := [
  ("aio_futures_Future__log_traceback", .inl aio_futures_Future__log_traceback)]
def table_aio_queues : List (String × (Body ⊕ Gen)) := [
  ("aio_queues_Queue_maxsize", .inl aio_queues_Queue_maxsize)]
def table_collections : List (String × (Body ⊕ Gen)) := [
  ("collections_Counter___missing__", .inl collections_Counter___missing__)]
def table_getopt : List (String × (Body ⊕ Gen)) := [
  ("getopt_GetoptError___str__", .inl getopt_GetoptError___str__)]
def table_importlib__abc : List (String × (Body ⊕ Gen)) := [
  ("importlib__abc_Loader_create_module", .inl importlib__abc_Loader_create_module)]
def table_bootstrap : List (String × (Body ⊕ Gen)) := [
  ("bootstrap_ModuleSpec_cached", .inl bootstrap_ModuleSpec_cached)]
def table_meta_context : List (String × (Body ⊕ Gen)) := [
  ("meta_context_ExceptionTrap___enter__", .inl meta_context_ExceptionTrap___enter__)]
def table_meta_functools : List (String × (Body ⊕ Gen)) := [
  ("meta_functools_noop", .inl meta_functools_noop)]
def table_pickletools : List (String × (Body ⊕ Gen)) := [
  ("pickletools_StackObject___repr__", .inl pickletools_StackObject___repr__)]
def table_plistlib : List (String × (Body ⊕ Gen)) := [
  ("plistlib_UID___index__", .inl plistlib_UID___index__)]
def table_py_compile : List (String × (Body ⊕ Gen)) := [
  ("py_compile_PyCompileError___str__", .inl py_compile_PyCompileError___str__)]
def table_re_parser : List (String × (Body ⊕ Gen)) := [
  ("re_parser_State_groups", .inl re_parser_State_groups)]
def table_elementpath : List (String × (Body ⊕ Gen)) := [
  ("elementpath__SelectorContext___init__", .inl elementpath__SelectorContext___init__)]
def table_zoneinfo : List (String × (Body ⊕ Gen)) := [
  ("zoneinfo_ZoneInfo_key", .inl zoneinfo_ZoneInfo_key)]
def table : List (String × (Body ⊕ Gen)) := table_numbers ++ table_codecs ++ table_glob ++ table_uuid ++ table_abc ++ table_pydatetime ++ table_contextlib ++ table_pyio ++ table_pydecimal ++ table_enum ++ table_res_adapters ++ table_bootstrap_external ++ table_res_simple ++ table_aio_tasks ++ table_operator ++ table_email_hvp ++ table_res_abc ++ table_res_readers ++ table_statistics ++ table_weakref ++ table_aio_locks ++ table_csv ++ table_cookies ++ table_metadata ++ table_ipaddress ++ table_stat ++ table_dataclasses ++ table_fractions ++ table_genericpath ++ table_gettext ++ table_importlib_abc ++ table_random ++ table_shlex ++ table_threading ++ table_urlparse ++ table_aio_futures ++ table_aio_queues ++ table_collections ++ table_getopt ++ table_importlib__abc ++ table_bootstrap ++ table_meta_context ++ table_meta_functools ++ table_pickletools ++ table_plistlib ++ table_py_compile ++ table_re_parser ++ table_elementpath ++ table_zoneinfo
end PyLean.CoreLibs.Easy
