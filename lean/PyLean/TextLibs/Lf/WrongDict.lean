import PyLean.TextLibs.Lf.WrongDefs
import PyLean.TextLibs.Lf.Tape
import PyLean.TextLibs.Lf.FileSpec
import PyLean.TextLibs.Lf.DictSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/config.py that it is named after. -/

namespace PyLean.TextLibs.Lf
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `_is_queue_like_object`: the opposite of what `isinstance(_, (queue.Queue, queue.SimpleQueue))` says -/
theorem lf_is_queue_like_object_wrong1 : Refuted (queueLike_only fW) (queueLike (deny "isinstance(_, (queue.Queue, queue.SimpleQueue))" fW)) :=
  bad (queueLike_only fW), (ob 4), { tape := [yes] }

/-- `_is_queue_like_object`: without `from multiprocessing.queues import Queue`, as if it gave None, no or 0 -/
theorem lf_is_queue_like_object_wrong2 : Refuted (queueLike_only fW) (queueLike (skip "from multiprocessing.queues import Queue" fW)) :=
  bad (queueLike_only fW), (ob 3), { tape := [no, { raise := some (errV "ValueError" 2) }] }

/-- `_is_queue_like_object`: None in place of its value -/
theorem lf_is_queue_like_object_wrong3 : Refuted (queueLike_only fW) (fun a => forget (queueLike fW a)) :=
  bad (queueLike_only fW), (ob 4), { tape := [yes] }

/-- `_is_queue_like_object`: all of it twice -/
theorem lf_is_queue_like_object_wrong4 : Refuted (queueLike_only fW) (fun a => again (queueLike fW a)) :=
  bad (queueLike_only fW), (ob 4), { tape := [yes] }

/-- `DictConfigurator.configure` is not `alwaysFull`. -/
theorem lfDictConfigurator_configure_wrong1 : Refuted (configure_only fW fuel) (alwaysFull fW fuel) :=
  bad (configure_only fW fuel), (ob 1), { tape := [ok (ob 2), yes, ok (ob 4), no, ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 5), { raise := some (errV "ValueError" 1) }, ok (ob 3)] }

/-- `DictConfigurator.configure`: the opposite of what `_ != _` says -/
theorem lfDictConfigurator_configure_wrong2 : Refuted (configure_only fW fuel) (configure (deny "_ != _" fW) fuel) :=
  bad (configure_only fW fuel), (ob 1), { tape := [ok (ob 0), yes, ok (ob 3), no, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `DictConfigurator.configure`: no `except Exception` -/
theorem lfDictConfigurator_configure_wrong3 : Refuted (configure_only fW fuel) (configure (lose "Exception" fW) fuel) :=
  bad (configure_only fW fuel), (ob 3), { tape := [ok (ob 3), yes, ok (ob 5), no, ok (ob 3), ok (ob 0), ok (ob 5), ok (ob 3), no, ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 0), { stop := false, o := ob 2 }, ok (ob 1), ok (ob 3), { raise := some (errV "ValueError" 0) }, ok (ob 5), { raise := some (errV "OSError" 0) }, ok (ob 2)] }

/-- `DictConfigurator.configure`: without `_ % _`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_wrong4 : Refuted (configure_only fW fuel) (configure (skip "_ % _" fW) fuel) :=
  bad (configure_only fW fuel), (ob 4), { tape := [ok (ob 5), yes, ok (ob 2), yes, ok (ob 2), ok (ob 5)] }

/-- `DictConfigurator.configure_formatter`: each truth is taken for its opposite -/
theorem lfDictConfigurator_configure_formatter_wrong1 : Refuted (confFormatter_only fW) (confFormatter (denyAll fW)) :=
  bad (confFormatter_only fW), (ob 4, ob 2), { tape := [no, ok (ob 2), {}, ok (ob 5), {}, ok (ob 5), { raise := some (errV "TypeError" 1) }] }

/-- `DictConfigurator.configure_formatter`: no `except TypeError` -/
theorem lfDictConfigurator_configure_formatter_wrong2 : Refuted (confFormatter_only fW) (confFormatter (lose "TypeError" fW)) :=
  bad (confFormatter_only fW), (ob 1, ob 4), { tape := [yes, ok (ob 3), { raise := some (errV "TypeError" 2) }, { raise := some (errV "TypeError" 2) }] }

/-- `DictConfigurator.configure_formatter`: without `_(_, _, _, _, **_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_formatter_wrong3 : Refuted (confFormatter_only fW) (confFormatter (skip "_(_, _, _, _, **_)" fW)) :=
  bad (confFormatter_only fW), (ob 4, ob 3), { tape := [no, ok (ob 4), {}, ok (ob 2), {}, {}, ok (ob 3), yes, ok (ob 1), ok (ob 5)] }

/-- `DictConfigurator.configure_formatter`: the text `datefmtx` in place of `datefmt` -/
theorem lfDictConfigurator_configure_formatter_wrong4 : Refuted (confFormatter_only fW) (confFormatter (text' "datefmt" "datefmtx" fW)) :=
  bad (confFormatter_only fW), (ob 0, ob 0), { tape := [no, ok (ob 2), { raise := some (errV "OSError" 0) }] }

/-- `DictConfigurator.configure_filter` is not `filterPlain`. -/
theorem lfDictConfigurator_configure_filter_wrong1 : Refuted (confFilter_only fW) (filterPlain fW) :=
  bad (confFilter_only fW), (ob 1, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `DictConfigurator.configure_filter`: the opposite of what `_ in _` says -/
theorem lfDictConfigurator_configure_filter_wrong2 : Refuted (confFilter_only fW) (confFilter (deny "_ in _" fW)) :=
  bad (confFilter_only fW), (ob 4, ob 5), { tape := [yes, ok (ob 5)] }

/-- `DictConfigurator.configure_filter`: without `_.get(_, _)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_filter_wrong3 : Refuted (confFilter_only fW) (confFilter (skip "_.get(_, _)" fW)) :=
  bad (confFilter_only fW), (ob 3, ob 3), { tape := [no, { raise := some (errV "OSError" 2) }] }

/-- `DictConfigurator.configure_filter`: the text `namex` in place of `name` -/
theorem lfDictConfigurator_configure_filter_wrong4 : Refuted (confFilter_only fW) (confFilter (text' "name" "namex" fW)) :=
  bad (confFilter_only fW), (ob 3, ob 3), { tape := [no, { raise := some (errV "OSError" 2) }] }

/-- `DictConfigurator.add_filters` is not `filtersByName`. -/
theorem lfDictConfigurator_add_filters_wrong1 : Refuted (addFilters_only fW fuel) (filtersByName fW fuel) :=
  bad (addFilters_only fW fuel), (ob 3, ob 4, ob 4), { tape := [ok (ob 5), { stop := false, o := ob 4 }, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `DictConfigurator.add_filters`: the opposite of what `callable(_)` says -/
theorem lfDictConfigurator_add_filters_wrong2 : Refuted (addFilters_only fW fuel) (addFilters (deny "callable(_)" fW) fuel) :=
  bad (addFilters_only fW fuel), (ob 4, ob 0, ob 5), { tape := [ok (ob 4), { stop := false, o := ob 2 }, yes, { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `DictConfigurator.add_filters`: no `except Exception` -/
theorem lfDictConfigurator_add_filters_wrong3 : Refuted (addFilters_only fW fuel) (addFilters (lose "Exception" fW) fuel) :=
  bad (addFilters_only fW fuel), (ob 4, ob 3, ob 3), { tape := [ok (ob 5), { stop := false, o := ob 5 }, { raise := some (errV "OSError" 1) }, ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `DictConfigurator.add_filters`: without `callable(_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_add_filters_wrong4 : Refuted (addFilters_only fW fuel) (addFilters (skip "callable(_)" fW) fuel) :=
  bad (addFilters_only fW fuel), (ob 3, ob 4, ob 4), { tape := [ok (ob 5), { stop := false, o := ob 4 }, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `DictConfigurator._configure_queue_handler` is not `queueStarts`. -/
theorem lfDictConfigurator__configure_queue_handler_wrong1 : Refuted (queueHandler_only fW) (queueStarts fW) :=
  bad (queueHandler_only fW), (ob 2, ob 1, ob 5), { tape := [no, ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3)] }

/-- `DictConfigurator._configure_queue_handler`: the opposite of what `_ in _` says -/
theorem lfDictConfigurator__configure_queue_handler_wrong2 : Refuted (queueHandler_only fW) (queueHandler (deny "_ in _" fW)) :=
  bad (queueHandler_only fW), (ob 4, ob 0, ob 4), { tape := [no, { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `DictConfigurator._configure_queue_handler`: without `_(_, **_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator__configure_queue_handler_wrong3 : Refuted (queueHandler_only fW) (queueHandler (skip "_(_, **_)" fW)) :=
  bad (queueHandler_only fW), (ob 2, ob 4, ob 0), { tape := [yes, ok (ob 4), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 5), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `DictConfigurator._configure_queue_handler`: `listener` is not set -/
theorem lfDictConfigurator__configure_queue_handler_wrong4 : Refuted (queueHandler_only fW) (queueHandler (skip "listener" fW)) :=
  bad (queueHandler_only fW), (ob 2, ob 1, ob 5), { tape := [no, ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3)] }

/-- `DictConfigurator.configure_handler`: the opposite of what `isinstance(_, logging.Handler)` says -/
theorem lfDictConfigurator_configure_handler_wrong1 : Refuted (confHandler_only fW fuel) (confHandler (deny "isinstance(_, logging.Handler)" fW) fuel) :=
  bad (confHandler_only fW fuel), (ob 1, ob 0), { tape := [ok (ob 3), {}, ok (ob 2), ok (ob 2), no, ok (ob 1), no, ok (ob 5), yes, no, yes, ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 0), no, ok (ob 5), ok (ob 3), ok (ob 2)] }

/-- `DictConfigurator.configure_handler`: no `except Exception` -/
theorem lfDictConfigurator_configure_handler_wrong2 : Refuted (confHandler_only fW fuel) (confHandler (lose "Exception" fW) fuel) :=
  bad (confHandler_only fW fuel), (ob 3, ob 3), { tape := [ok (ob 5), ok (ob 2), yes, { raise := some (errV "TypeError" 2) }, ok (ob 2), { raise := some (errV "TypeError" 2) }] }

/-- `DictConfigurator.configure_handler`: without `isinstance(_, dict)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_handler_wrong3 : Refuted (confHandler_only fW fuel) (confHandler (skip "isinstance(_, dict)" fW) fuel) :=
  bad (confHandler_only fW fuel), (ob 4, ob 5), { tape := [ok (ob 4), {}, {}, ok (ob 3), no, ok (ob 0), no, ok (ob 2), no, yes, yes, ok (ob 0), no, no, ok (ob 3), no, ok (ob 1)] }

/-- `DictConfigurator.configure_handler`: `__cause__` is not set -/
theorem lfDictConfigurator_configure_handler_wrong4 : Refuted (confHandler_only fW fuel) (confHandler (skip "__cause__" fW) fuel) :=
  bad (confHandler_only fW fuel), (ob 3, ob 3), { tape := [ok (ob 5), ok (ob 2), yes, { raise := some (errV "TypeError" 2) }, ok (ob 2), { raise := some (errV "TypeError" 2) }] }

/-- `DictConfigurator.add_handlers`: `except Exception` takes every exception -/
theorem lfDictConfigurator_add_handlers_wrong1 : Refuted (addHandlers_only fW fuel) (addHandlers (grab "Exception" fW) fuel) :=
  bad (addHandlers_only fW fuel), (ob 3, ob 3, ob 1), { tape := [ok (ob 2), { stop := false, o := ob 2 }, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `DictConfigurator.add_handlers`: without `_.addHandler(_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_add_handlers_wrong2 : Refuted (addHandlers_only fW fuel) (addHandlers (skip "_.addHandler(_)" fW) fuel) :=
  bad (addHandlers_only fW fuel), (ob 1, ob 0, ob 1), { tape := [ok (ob 4), { stop := false, o := ob 4 }, ok (ob 2), ok (ob 0), ok (ob 5), ok (ob 2), {}] }

/-- `DictConfigurator.add_handlers`: `__cause__` is not set -/
theorem lfDictConfigurator_add_handlers_wrong3 : Refuted (addHandlers_only fW fuel) (addHandlers (skip "__cause__" fW) fuel) :=
  bad (addHandlers_only fW fuel), (ob 5, ob 4, ob 1), { tape := [ok (ob 4), { stop := false, o := ob 2 }, { raise := some (errV "OSError" 1) }, ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `DictConfigurator.add_handlers`: the text `handlersx` in place of `handlers` -/
theorem lfDictConfigurator_add_handlers_wrong4 : Refuted (addHandlers_only fW fuel) (addHandlers (text' "handlers" "handlersx" fW) fuel) :=
  bad (addHandlers_only fW fuel), (ob 5, ob 1, ob 3), { tape := [ok (ob 1), { stop := false, o := ob 1 }, ok (ob 5), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `DictConfigurator.common_logger_config` is not `dropIfNamed`. -/
theorem lfDictConfigurator_common_logger_config_wrong1 : Refuted (commonConfig_only fW fuel) (dropIfNamed fW fuel) :=
  bad (commonConfig_only fW fuel), (ob 5, ob 0, ob 5, some none_), { tape := [{}, { raise := some (errV "OSError" 0) }] }

/-- `DictConfigurator.common_logger_config`: each truth is taken for its opposite -/
theorem lfDictConfigurator_common_logger_config_wrong2 : Refuted (commonConfig_only fW fuel) (commonConfig (denyAll fW) fuel) :=
  bad (commonConfig_only fW fuel), (ob 5, ob 0, ob 5, some none_), { tape := [{}, { raise := some (errV "OSError" 0) }] }

/-- `DictConfigurator.common_logger_config`: None is not known as None -/
theorem lfDictConfigurator_common_logger_config_wrong3 : Refuted (commonConfig_only fW fuel) (commonConfig (noNone fW) fuel) :=
  bad (commonConfig_only fW fuel), (ob 2, ob 2, ob 5, some none_), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `DictConfigurator.common_logger_config`: without `logging._checkLevel(_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_common_logger_config_wrong4 : Refuted (commonConfig_only fW fuel) (commonConfig (skip "logging._checkLevel(_)" fW) fuel) :=
  bad (commonConfig_only fW fuel), (ob 0, ob 0, ob 0, some none_), { tape := [ok (ob 5), { raise := some (errV "OSError" 0) }] }

/-- `DictConfigurator.configure_logger` is not `staysDisabled`. -/
theorem lfDictConfigurator_configure_logger_wrong1 : Refuted (confLogger_only fW) (staysDisabled fW) :=
  bad (confLogger_only fW), (ob 0, ob 0, ob 2, some none_), { tape := [ok (ob 0), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `DictConfigurator.configure_logger`: None is not known as None -/
theorem lfDictConfigurator_configure_logger_wrong2 : Refuted (confLogger_only fW) (confLogger (noNone fW)) :=
  bad (confLogger_only fW), (ob 3, ob 1, ob 1, some none_), { tape := [ok (ob 5), ok (ob 2), ok (ob 2), {}] }

/-- `DictConfigurator.configure_logger`: without `logging.getLogger(_)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_logger_wrong3 : Refuted (confLogger_only fW) (confLogger (skip "logging.getLogger(_)" fW)) :=
  bad (confLogger_only fW), (ob 5, ob 0, ob 1, some none_), { tape := [{ raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `DictConfigurator.configure_logger`: `propagate` is not set -/
theorem lfDictConfigurator_configure_logger_wrong4 : Refuted (confLogger_only fW) (confLogger (skip "propagate" fW)) :=
  bad (confLogger_only fW), (ob 5, ob 5, ob 4, some none_), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 2)] }

/-- `DictConfigurator.configure_root` is not `rootEnabled`. -/
theorem lfDictConfigurator_configure_root_wrong1 : Refuted (confRoot_only fW) (rootEnabled fW) :=
  bad (confRoot_only fW), (ob 5, ob 5, some none_), { tape := [ok (ob 0), ok (ob 5)] }

/-- `DictConfigurator.configure_root`: without `_.common_logger_config(_, _, _)`, as if it gave None, no or 0 -/
theorem lfDictConfigurator_configure_root_wrong2 : Refuted (confRoot_only fW) (confRoot (skip "_.common_logger_config(_, _, _)" fW)) :=
  bad (confRoot_only fW), (ob 5, ob 5, some none_), { tape := [ok (ob 0), ok (ob 5)] }

/-- `DictConfigurator.configure_root`: the arguments of `_.common_logger_config(_, _, _)` the other way round -/
theorem lfDictConfigurator_configure_root_wrong3 : Refuted (confRoot_only fW) (confRoot (turn "_.common_logger_config(_, _, _)" fW)) :=
  bad (confRoot_only fW), (ob 5, ob 5, some none_), { tape := [ok (ob 0), ok (ob 5)] }

/-- `DictConfigurator.configure_root`: all of it twice -/
theorem lfDictConfigurator_configure_root_wrong4 : Refuted (confRoot_only fW) (fun a => again (confRoot fW a)) :=
  bad (confRoot_only fW), (ob 5, ob 5, some none_), { tape := [ok (ob 0), ok (ob 5)] }

/-- `dictConfig`: without `_.configure()`, as if it gave None, no or 0 -/
theorem lfdictConfig_wrong1 : Refuted (dictConfig_only fW) (dictConfig (skip "_.configure()" fW)) :=
  bad (dictConfig_only fW), (ob 4), { tape := [ok (ob 4), ok (ob 2), ok (ob 5)] }

/-- `dictConfig`: the arguments of `_(_)` the other way round -/
theorem lfdictConfig_wrong2 : Refuted (dictConfig_only fW) (dictConfig (turn "_(_)" fW)) :=
  bad (dictConfig_only fW), (ob 5), { tape := [ok (ob 2), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `dictConfig`: all of it twice -/
theorem lfdictConfig_wrong3 : Refuted (dictConfig_only fW) (fun a => again (dictConfig fW a)) :=
  bad (dictConfig_only fW), (ob 4), { tape := [ok (ob 4), ok (ob 2), ok (ob 5)] }

/-- `dictConfig`: without `_(_)`, as if it gave None, no or 0 -/
theorem lfdictConfig_wrong4 : Refuted (dictConfig_only fW) (dictConfig (skip "_(_)" fW)) :=
  bad (dictConfig_only fW), (ob 5), { tape := [ok (ob 2), { raise := some (errV "KeyboardInterrupt" 1) }] }
end PyLean.TextLibs.Lf
