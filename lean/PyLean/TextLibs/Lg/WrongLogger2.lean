import PyLean.TextLibs.Lg.WrongDefs
import PyLean.TextLibs.Lg.FmtSpec
import PyLean.TextLibs.Lg.HandSpec
import PyLean.TextLibs.Lg.LoggerSpec
import PyLean.TextLibs.Lg.ConfSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/__init__.py that it is named after. -/

namespace PyLean.TextLibs.Lg
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `Logger._log`: the answer of `isinstance(_, BaseException)` the other way round -/
theorem lgLogger__log_wrong1 : Refuted (logLow_only lW) (logLow (deny "isinstance(_, BaseException)" lW)) :=
  bad (logLow_only lW), (ob 5, ⟨ob 1, ob 3, ob 3, some (ob 0), none, some (ob 5), some (ob 0)⟩), { tape := [ok (ob 3), no, yes, yes, { raise := some (errV "OSError" 1) }] }

/-- `Logger._log`: `_.filter(_)` in place of `_.handle(_)` -/
theorem lgLogger__log_wrong2 : Refuted (logLow_only lW) (logLow (swap "_.handle(_)" "_.filter(_)" lW)) :=
  bad (logLow_only lW), (ob 0, ⟨ob 1, ob 2, ob 4, some (none_), some (none_), some (none_), some (none_)⟩), { tape := [ok (ob 3), no, ok (ob 0), ok (ob 2), ok (ob 5)] }

/-- `Logger._log`: the arguments of `_.findCaller(_, _)` the other way round -/
theorem lgLogger__log_wrong3 : Refuted (logLow_only lW) (logLow (turn "_.findCaller(_, _)" lW)) :=
  bad (logLow_only lW), (ob 2, ⟨ob 0, ob 4, ob 5, none, some (none_), none, none⟩), { tape := [ok (ob 5), yes, { raise := some (errV "OSError" 0) }] }

/-- `Logger._log`: without `_srcfile`, as if it gave None, no or 0 -/
theorem lgLogger__log_wrong4 : Refuted (logLow_only lW) (logLow (skip "_srcfile" lW)) :=
  bad (logLow_only lW), (ob 2, ⟨ob 1, ob 2, ob 3, some (none_), some (ob 0), some (none_), some (none_)⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.handle`: the answer of `isinstance(_, LogRecord)` the other way round -/
theorem lgLogger_handle_wrong1 : Refuted (loggerHandle_only lW) (loggerHandle (deny "isinstance(_, LogRecord)" lW)) :=
  bad (loggerHandle_only lW), (ob 2, ob 3), { tape := [ok (ob 5), no, ok (ob 4), yes, yes, ok (ob 2)] }

/-- `Logger.handle`: `_.handle(_)` in place of `_.filter(_)` -/
theorem lgLogger_handle_wrong2 : Refuted (loggerHandle_only lW) (loggerHandle (swap "_.filter(_)" "_.handle(_)" lW)) :=
  bad (loggerHandle_only lW), (ob 4, ob 0), { tape := [ok (ob 3), no, { raise := some (errV "OSError" 0) }] }

/-- `Logger.handle`: the arguments of `_.filter(_)` the other way round -/
theorem lgLogger_handle_wrong3 : Refuted (loggerHandle_only lW) (loggerHandle (turn "_.filter(_)" lW)) :=
  bad (loggerHandle_only lW), (ob 4, ob 0), { tape := [ok (ob 3), no, { raise := some (errV "OSError" 0) }] }

/-- `Logger.handle`: without `_.filter(_)`, as if it gave None, no or 0 -/
theorem lgLogger_handle_wrong4 : Refuted (loggerHandle_only lW) (loggerHandle (skip "_.filter(_)" lW)) :=
  bad (loggerHandle_only lW), (ob 4, ob 0), { tape := [ok (ob 3), no, { raise := some (errV "OSError" 0) }] }

/-- `Logger.addHandler` is not `removeHandler`. -/
theorem lgLogger_addHandler_wrong1 : Refuted (addHandler_only lW) (removeHandler lW) :=
  bad (addHandler_only lW), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 5), yes, ok (ob 3)] }

/-- `Logger.addHandler`: the answer of `_ in _` the other way round -/
theorem lgLogger_addHandler_wrong2 : Refuted (addHandler_only lW) (addHandler (deny "_ in _" lW)) :=
  bad (addHandler_only lW), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 5), yes, ok (ob 3)] }

/-- `Logger.addHandler`: `_.remove(_)` in place of `_.append(_)` -/
theorem lgLogger_addHandler_wrong3 : Refuted (addHandler_only lW) (addHandler (swap "_.append(_)" "_.remove(_)" lW)) :=
  bad (addHandler_only lW), (ob 3, ob 0), { tape := [ok (ob 4), ok (ob 0), no, ok (ob 5), ok (ob 4), ok (ob 0)] }

/-- `Logger.addHandler`: the arguments of `_.append(_)` the other way round -/
theorem lgLogger_addHandler_wrong4 : Refuted (addHandler_only lW) (addHandler (turn "_.append(_)" lW)) :=
  bad (addHandler_only lW), (ob 3, ob 0), { tape := [ok (ob 4), ok (ob 0), no, ok (ob 5), ok (ob 4), ok (ob 0)] }

/-- `Logger.removeHandler` is not `addHandler`. -/
theorem lgLogger_removeHandler_wrong1 : Refuted (removeHandler_only lW) (addHandler lW) :=
  bad (removeHandler_only lW), (ob 4, ob 4), { tape := [ok (ob 0), ok (ob 0), no, ok (ob 2)] }

/-- `Logger.removeHandler`: the answer of `_ in _` the other way round -/
theorem lgLogger_removeHandler_wrong2 : Refuted (removeHandler_only lW) (removeHandler (deny "_ in _" lW)) :=
  bad (removeHandler_only lW), (ob 4, ob 4), { tape := [ok (ob 0), ok (ob 0), no, ok (ob 2)] }

/-- `Logger.removeHandler`: `_.append(_)` in place of `_.remove(_)` -/
theorem lgLogger_removeHandler_wrong3 : Refuted (removeHandler_only lW) (removeHandler (swap "_.remove(_)" "_.append(_)" lW)) :=
  bad (removeHandler_only lW), (ob 0, ob 3), { tape := [ok (ob 1), ok (ob 1), yes, ok (ob 0), ok (ob 0), { raise := some (errV "OSError" 2) }, ok (ob 2)] }

/-- `Logger.removeHandler`: `handlers` is not set -/
theorem lgLogger_removeHandler_wrong4 : Refuted (removeHandler_only lW) (removeHandler (skip "handlers" lW)) :=
  bad (removeHandler_only lW), (ob 3, ob 5), { tape := [ok (ob 4), ok (ob 5), yes, ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 4), ok (ob 5)] }

/-- `Logger.hasHandlers`: `propagate` in place of `handlers` -/
theorem lgLogger_hasHandlers_wrong1 : Refuted (hasHandlers_only lW 200) (hasHandlers (swap "handlers" "propagate" lW) 200) :=
  bad (hasHandlers_only lW 200), (ob 2), { tape := [yes, { raise := some (errV "OSError" 0) }] }

/-- `Logger.hasHandlers`: the attribute `other` in place of `handlers` -/
theorem lgLogger_hasHandlers_wrong2 : Refuted (hasHandlers_only lW 200) (hasHandlers (swap "handlers" "other" lW) 200) :=
  bad (hasHandlers_only lW 200), (ob 2), { tape := [yes, { raise := some (errV "OSError" 0) }] }

/-- `Logger.hasHandlers`: a value that is true is taken for a false one, and the other way round -/
theorem lgLogger_hasHandlers_wrong3 : Refuted (hasHandlers_only lW 200) (hasHandlers (denyAll lW) 200) :=
  bad (hasHandlers_only lW 200), (ob 0), { tape := [no] }

/-- `Logger.hasHandlers`: all of it twice -/
theorem lgLogger_hasHandlers_wrong4 : Refuted (hasHandlers_only lW 200) (fun a => again (hasHandlers lW 200 a)) :=
  bad (hasHandlers_only lW 200), (ob 0), { tape := [no] }

/-- `Logger.callHandlers` is not `callCounted`. -/
theorem lgLogger_callHandlers_wrong1 : Refuted (callHandlers_only lW 200) (callCounted lW 200) :=
  bad (callHandlers_only lW 200), (ob 0, ob 2), { tape := [yes, ok (ob 0), ok (ob 3), { o := ob 3, stop := false }, ok (ob 0), ok (ob 3), no, { stop := true }, ok (ob 5), no] }

/-- `Logger.callHandlers`: the answer of `_ >= _` the other way round -/
theorem lgLogger_callHandlers_wrong2 : Refuted (callHandlers_only lW 200) (callHandlers (deny "_ >= _" lW) 200) :=
  bad (callHandlers_only lW 200), (ob 5, ob 0), { tape := [no, ok (ob 1), yes, ok (ob 2), ok (ob 5), ok (ob 4), no] }

/-- `Logger.callHandlers`: `_ > _` in place of `_ >= _` -/
theorem lgLogger_callHandlers_wrong3 : Refuted (callHandlers_only lW 200) (callHandlers (swap "_ >= _" "_ > _" lW) 200) :=
  bad (callHandlers_only lW 200), (ob 5, ob 0), { tape := [no, ok (ob 1), yes, ok (ob 2), ok (ob 5), ok (ob 4), no] }

/-- `Logger.callHandlers`: `emittedNoHandlerWarning` is not set -/
theorem lgLogger_callHandlers_wrong4 : Refuted (callHandlers_only lW 200) (callHandlers (skip "emittedNoHandlerWarning" lW) 200) :=
  bad (callHandlers_only lW 200), (ob 0, ob 3), { tape := [no, ok (none_), ok ((.at 1 [1])), ok (ob 0), ok (ob 3), no, ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 0), ok (ob 2)] }

/-- `Logger.getEffectiveLevel` is not `ownLevel`. -/
theorem lgLogger_getEffectiveLevel_wrong1 : Refuted (effectiveLevel_only lW 200) (ownLevel lW) :=
  bad (effectiveLevel_only lW 200), (ob 1), { tape := [no] }

/-- `Logger.getEffectiveLevel`: `parent` in place of `level` -/
theorem lgLogger_getEffectiveLevel_wrong2 : Refuted (effectiveLevel_only lW 200) (effectiveLevel (swap "level" "parent" lW) 200) :=
  bad (effectiveLevel_only lW 200), (ob 3), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `Logger.getEffectiveLevel`: the attribute `other` in place of `level` -/
theorem lgLogger_getEffectiveLevel_wrong3 : Refuted (effectiveLevel_only lW 200) (effectiveLevel (swap "level" "other" lW) 200) :=
  bad (effectiveLevel_only lW 200), (ob 3), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `Logger.getEffectiveLevel`: a value that is true is taken for a false one, and the other way round -/
theorem lgLogger_getEffectiveLevel_wrong4 : Refuted (effectiveLevel_only lW 200) (effectiveLevel (denyAll lW) 200) :=
  bad (effectiveLevel_only lW 200), (ob 1), { tape := [no] }

/-- `Logger.isEnabledFor` is not `enabledCacheFirst`. -/
theorem lgLogger_isEnabledFor_wrong1 : Refuted (isEnabledFor_only lW) (enabledCacheFirst lW) :=
  bad (isEnabledFor_only lW), (ob 1, ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.isEnabledFor` is not `enabledNoManager`. -/
theorem lgLogger_isEnabledFor_wrong2 : Refuted (isEnabledFor_only lW) (enabledNoManager lW) :=
  bad (isEnabledFor_only lW), (ob 4, ob 5), { tape := [ok (ob 3), no, { raise := some (errV "KeyError" 0) }, ok (ob 0), ok (ob 5), { raise := some (errV "KeyError" 0) }, ok (ob 5)] }

/-- `Logger.isEnabledFor`: `_ > _` in place of `_ >= _` -/
theorem lgLogger_isEnabledFor_wrong3 : Refuted (isEnabledFor_only lW) (isEnabledFor (swap "_ >= _" "_ > _" lW)) :=
  bad (isEnabledFor_only lW), (ob 5, ob 4), { tape := [ok (ob 2), no, { raise := some (errV "KeyError" 0) }, ok (ob 0), ok (ob 2), ok (ob 4), { raise := some (errV "OSError" 0) }, ok (ob 5)] }

/-- `Logger.isEnabledFor`: the arguments of `_[_]` the other way round -/
theorem lgLogger_isEnabledFor_wrong4 : Refuted (isEnabledFor_only lW) (isEnabledFor (turn "_[_]" lW)) :=
  bad (isEnabledFor_only lW), (ob 4, ob 5), { tape := [ok (ob 5), no, ok (ob 2), ok (ob 0)] }

/-- `Logger.getChild`: the arguments of `_.getLogger(_)` the other way round -/
theorem lgLogger_getChild_wrong1 : Refuted (getChild_only lW) (getChild (turn "_.getLogger(_)" lW)) :=
  bad (getChild_only lW), (ob 1, ob 5), { tape := [ok (ob 1), ok (ob 4), ok (ob 5)] }

/-- `Logger.getChild`: without `_.getLogger(_)`, as if it gave None, no or 0 -/
theorem lgLogger_getChild_wrong2 : Refuted (getChild_only lW) (getChild (skip "_.getLogger(_)" lW)) :=
  bad (getChild_only lW), (ob 1, ob 5), { tape := [ok (ob 1), ok (ob 4), ok (ob 5)] }

/-- `Logger.getChild`: `name` in place of `root` -/
theorem lgLogger_getChild_wrong3 : Refuted (getChild_only lW) (getChild (swap "root" "name" lW)) :=
  bad (getChild_only lW), (ob 4, ob 2), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.getChild`: the attribute `other` in place of `root` -/
theorem lgLogger_getChild_wrong4 : Refuted (getChild_only lW) (getChild (swap "root" "other" lW)) :=
  bad (getChild_only lW), (ob 4, ob 2), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.getChildren` is not `childrenDeep`. -/
theorem lgLogger_getChildren_wrong1 : Refuted (getChildren_only lW 200) (childrenDeep lW 200) :=
  bad (getChildren_only lW 200), (ob 0), { tape := [ok (ob 2), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 3), { o := ob 5, stop := false }, yes, ok (ob 0), { raise := some (errV "OSError" 1) }, ok (ob 4)] }

/-- `Logger.getChildren`: the answer of `isinstance(_, Logger)` the other way round -/
theorem lgLogger_getChildren_wrong2 : Refuted (getChildren_only lW 200) (getChildren (deny "isinstance(_, Logger)" lW) 200) :=
  bad (getChildren_only lW 200), (ob 4), { tape := [ok (ob 0), ok (ob 4), ok (ob 5), ok (ob 3), ok (ob 4), { o := ob 5, stop := false }, yes, { raise := some (errV "OSError" 1) }, ok (ob 2)] }

/-- `Logger.getChildren`: `_.keys()` in place of `_.values()` -/
theorem lgLogger_getChildren_wrong3 : Refuted (getChildren_only lW 200) (getChildren (swap "_.values()" "_.keys()" lW) 200) :=
  bad (getChildren_only lW 200), (ob 0), { tape := [ok (ob 5), ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 2) }, ok (ob 3)] }

/-- `Logger.getChildren`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgLogger_getChildren_wrong4 : Refuted (getChildren_only lW 200) (getChildren (skip "_.__enter__()" lW) 200) :=
  bad (getChildren_only lW 200), (ob 5), { tape := [ok (ob 0), ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `Logger.__repr__`: `_.getLevel()` in place of `_.getEffectiveLevel()` -/
theorem lgLogger___repr___wrong1 : Refuted (loggerRepr_only lW) (loggerRepr (swap "_.getEffectiveLevel()" "_.getLevel()" lW)) :=
  bad (loggerRepr_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.__repr__`: without `_.getEffectiveLevel()`, as if it gave None, no or 0 -/
theorem lgLogger___repr___wrong2 : Refuted (loggerRepr_only lW) (loggerRepr (skip "_.getEffectiveLevel()" lW)) :=
  bad (loggerRepr_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.__repr__`: `__name__` in place of `__class__` -/
theorem lgLogger___repr___wrong3 : Refuted (loggerRepr_only lW) (loggerRepr (swap "__class__" "__name__" lW)) :=
  bad (loggerRepr_only lW), (ob 1), { tape := [ok (ob 5), ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `Logger.__repr__`: the attribute `other` in place of `__class__` -/
theorem lgLogger___repr___wrong4 : Refuted (loggerRepr_only lW) (loggerRepr (swap "__class__" "other" lW)) :=
  bad (loggerRepr_only lW), (ob 1), { tape := [ok (ob 5), ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `Logger.__reduce__`: without `getLogger(_)`, as if it gave None, no or 0 -/
theorem lgLogger___reduce___wrong1 : Refuted (loggerReduce_only lW) (loggerReduce (skip "getLogger(_)" lW)) :=
  bad (loggerReduce_only lW), (ob 4), { tape := [ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `Logger.__reduce__`: the attribute `other` in place of `name` -/
theorem lgLogger___reduce___wrong2 : Refuted (loggerReduce_only lW) (loggerReduce (swap "name" "other" lW)) :=
  bad (loggerReduce_only lW), (ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.__reduce__`: the text 'x' in place of 'logger cannot be pickled' -/
theorem lgLogger___reduce___wrong3 : Refuted (loggerReduce_only lW) (loggerReduce (text' "logger cannot be pickled" "x" lW)) :=
  bad (loggerReduce_only lW), (ob 0), { tape := [ok (ob 5), ok (ob 2), ok (ob 2)] }

/-- `Logger.__reduce__`: all of it twice -/
theorem lgLogger___reduce___wrong4 : Refuted (loggerReduce_only lW) (fun a => again (loggerReduce lW a)) :=
  bad (loggerReduce_only lW), (ob 2), { tape := [ok (ob 5), ok (ob 2), ok (ob 0)] }

/-- `RootLogger.__init__`: the arguments of `Logger.__init__(_, _, _)` the other way round -/
theorem lgRootLogger___init___wrong1 : Refuted (rootInit_only lW) (rootInit (turn "Logger.__init__(_, _, _)" lW)) :=
  bad (rootInit_only lW), (ob 4, ob 3), { tape := [ok (ob 2)] }

/-- `RootLogger.__init__`: without `Logger.__init__(_, _, _)`, as if it gave None, no or 0 -/
theorem lgRootLogger___init___wrong2 : Refuted (rootInit_only lW) (rootInit (skip "Logger.__init__(_, _, _)" lW)) :=
  bad (rootInit_only lW), (ob 4, ob 3), { tape := [ok (ob 2)] }

/-- `RootLogger.__init__`: the text 'x' in place of 'root' -/
theorem lgRootLogger___init___wrong3 : Refuted (rootInit_only lW) (rootInit (text' "root" "x" lW)) :=
  bad (rootInit_only lW), (ob 4, ob 3), { tape := [ok (ob 2)] }

/-- `RootLogger.__init__`: all of it twice -/
theorem lgRootLogger___init___wrong4 : Refuted (rootInit_only lW) (fun a => again (rootInit lW a)) :=
  bad (rootInit_only lW), (ob 4, ob 3), { tape := [ok (ob 2)] }

/-- `RootLogger.__reduce__` is not `reduceName`. -/
theorem lgRootLogger___reduce___wrong1 : Refuted (rootReduce_only lW) (reduceName lW) :=
  bad (rootReduce_only lW), (ob 0), { tape := [] }

/-- `RootLogger.__reduce__` is not `loggerReduce`. -/
theorem lgRootLogger___reduce___wrong2 : Refuted (rootReduce_only lW) (loggerReduce lW) :=
  bad (rootReduce_only lW), (ob 0), { tape := [] }

/-- `LoggerAdapter.__init__`: `logger` is not set -/
theorem lgLoggerAdapter___init___wrong1 : Refuted (adapterInit_only lW) (adapterInit (skip "logger" lW)) :=
  bad (adapterInit_only lW), (ob 0, ob 0, some (none_), some ((.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.__init__`: `other` is set in place of `logger` -/
theorem lgLoggerAdapter___init___wrong2 : Refuted (adapterInit_only lW) (adapterInit (swap "logger" "other" lW)) :=
  bad (adapterInit_only lW), (ob 0, ob 0, some (none_), some ((.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.__init__`: None is not known as None -/
theorem lgLoggerAdapter___init___wrong3 : Refuted (adapterInit_only lW) (adapterInit (noNone lW)) :=
  bad (adapterInit_only lW), (ob 1, ob 2, none, some (ob 1)), { tape := [ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.__init__`: all of it twice -/
theorem lgLoggerAdapter___init___wrong4 : Refuted (adapterInit_only lW) (fun a => again (adapterInit lW a)) :=
  bad (adapterInit_only lW), (ob 2, ob 4, some (none_), some ((.at 1 [1]))), { tape := [ok (ob 0), ok (ob 4), ok (ob 0)] }

/-- `LoggerAdapter.process`: the arguments of `_.get(_)` the other way round -/
theorem lgLoggerAdapter_process_wrong1 : Refuted (adapterProcess_only lW) (adapterProcess (turn "_.get(_)" lW)) :=
  bad (adapterProcess_only lW), (ob 4, ob 0, ob 2), { tape := [ok ((.at 1 [1])), { raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.process`: without `_.get(_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_process_wrong2 : Refuted (adapterProcess_only lW) (adapterProcess (skip "_.get(_)" lW)) :=
  bad (adapterProcess_only lW), (ob 4, ob 0, ob 2), { tape := [ok ((.at 1 [1])), { raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.process`: `extra` in place of `merge_extra` -/
theorem lgLoggerAdapter_process_wrong3 : Refuted (adapterProcess_only lW) (adapterProcess (swap "merge_extra" "extra" lW)) :=
  bad (adapterProcess_only lW), (ob 2, ob 0, ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.process`: the attribute `other` in place of `merge_extra` -/
theorem lgLoggerAdapter_process_wrong4 : Refuted (adapterProcess_only lW) (adapterProcess (swap "merge_extra" "other" lW)) :=
  bad (adapterProcess_only lW), (ob 2, ob 0, ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `LoggerAdapter.debug` is not `adaptAt 20`. -/
theorem lgLoggerAdapter_debug_wrong1 : Refuted (adaptAt_only lW 10) (adaptAt lW 20) :=
  bad (adaptAt_only lW 10), (ob 2, ob 3, ob 3, ob 3), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.debug` is not `logAt 10`. -/
theorem lgLoggerAdapter_debug_wrong2 : Refuted (adaptAt_only lW 10) (logAt lW 10) :=
  bad (adaptAt_only lW 10), (ob 2, ob 3, ob 3, ob 3), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.debug`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lgLoggerAdapter_debug_wrong3 : Refuted (adaptAt_only lW 10) (adaptAt (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW) 10) :=
  bad (adaptAt_only lW 10), (ob 2, ob 3, ob 3, ob 3), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.debug`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lgLoggerAdapter_debug_wrong4 : Refuted (adaptAt_only lW 10) (adaptAt (turn "_.log(_, _, *_, **_)" lW) 10) :=
  bad (adaptAt_only lW 10), (ob 2, ob 3, ob 3, ob 3), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.info` is not `adaptAt 10`. -/
theorem lgLoggerAdapter_info_wrong1 : Refuted (adaptAt_only lW 20) (adaptAt lW 10) :=
  bad (adaptAt_only lW 20), (ob 1, ob 5, ob 1, ob 4), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.info` is not `logAt 20`. -/
theorem lgLoggerAdapter_info_wrong2 : Refuted (adaptAt_only lW 20) (logAt lW 20) :=
  bad (adaptAt_only lW 20), (ob 1, ob 5, ob 1, ob 4), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.info`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lgLoggerAdapter_info_wrong3 : Refuted (adaptAt_only lW 20) (adaptAt (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW) 20) :=
  bad (adaptAt_only lW 20), (ob 1, ob 5, ob 1, ob 4), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.info`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lgLoggerAdapter_info_wrong4 : Refuted (adaptAt_only lW 20) (adaptAt (turn "_.log(_, _, *_, **_)" lW) 20) :=
  bad (adaptAt_only lW 20), (ob 1, ob 5, ob 1, ob 4), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.warning` is not `adaptAt 40`. -/
theorem lgLoggerAdapter_warning_wrong1 : Refuted (adaptAt_only lW 30) (adaptAt lW 40) :=
  bad (adaptAt_only lW 30), (ob 0, ob 5, ob 3, ob 0), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.warning` is not `logAt 30`. -/
theorem lgLoggerAdapter_warning_wrong2 : Refuted (adaptAt_only lW 30) (logAt lW 30) :=
  bad (adaptAt_only lW 30), (ob 0, ob 5, ob 3, ob 0), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.warning`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lgLoggerAdapter_warning_wrong3 : Refuted (adaptAt_only lW 30) (adaptAt (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW) 30) :=
  bad (adaptAt_only lW 30), (ob 0, ob 5, ob 3, ob 0), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.warning`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lgLoggerAdapter_warning_wrong4 : Refuted (adaptAt_only lW 30) (adaptAt (turn "_.log(_, _, *_, **_)" lW) 30) :=
  bad (adaptAt_only lW 30), (ob 0, ob 5, ob 3, ob 0), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.warn` is not `adaptAt 30`. -/
theorem lgLoggerAdapter_warn_wrong1 : Refuted (warn_only lW) (adaptAt lW 30) :=
  bad (warn_only lW), (ob 4, ob 4, ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.warn`: the arguments of `_.warn(_, _, _)` the other way round -/
theorem lgLoggerAdapter_warn_wrong2 : Refuted (warn_only lW) (warn_ (turn "_.warn(_, _, _)" lW)) :=
  bad (warn_only lW), (ob 4, ob 4, ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.warn`: without `_.warn(_, _, _)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_warn_wrong3 : Refuted (warn_only lW) (warn_ (skip "_.warn(_, _, _)" lW)) :=
  bad (warn_only lW), (ob 4, ob 4, ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.warn`: the text 'x' in place of "The 'warn' method is deprecated, use 'warning' instead" -/
theorem lgLoggerAdapter_warn_wrong4 : Refuted (warn_only lW) (warn_ (text' "The 'warn' method is deprecated, use 'warning' instead" "x" lW)) :=
  bad (warn_only lW), (ob 4, ob 4, ob 4, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `LoggerAdapter.error` is not `adaptAt 50`. -/
theorem lgLoggerAdapter_error_wrong1 : Refuted (adaptAt_only lW 40) (adaptAt lW 50) :=
  bad (adaptAt_only lW 40), (ob 5, ob 4, ob 5, ob 1), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.error` is not `logAt 40`. -/
theorem lgLoggerAdapter_error_wrong2 : Refuted (adaptAt_only lW 40) (logAt lW 40) :=
  bad (adaptAt_only lW 40), (ob 5, ob 4, ob 5, ob 1), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.error`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lgLoggerAdapter_error_wrong3 : Refuted (adaptAt_only lW 40) (adaptAt (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW) 40) :=
  bad (adaptAt_only lW 40), (ob 5, ob 4, ob 5, ob 1), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.error`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lgLoggerAdapter_error_wrong4 : Refuted (adaptAt_only lW 40) (adaptAt (turn "_.log(_, _, *_, **_)" lW) 40) :=
  bad (adaptAt_only lW 40), (ob 5, ob 4, ob 5, ob 1), { tape := [ok (ob 5)] }

/-- `LoggerAdapter.exception`: `_._log(_, _, *_, exc_info=_, **_)` in place of `_.log(_, _, *_, exc_info=_, **_)` -/
theorem lgLoggerAdapter_exception_wrong1 : Refuted (adaptException_only lW) (adaptException (swap "_.log(_, _, *_, exc_info=_, **_)" "_._log(_, _, *_, exc_info=_, **_)" lW)) :=
  bad (adaptException_only lW), (ob 3, ob 5, ob 3, ob 2, some (none_)), { tape := [ok (ob 2)] }

/-- `LoggerAdapter.exception`: the arguments of `_.log(_, _, *_, exc_info=_, **_)` the other way round -/
theorem lgLoggerAdapter_exception_wrong2 : Refuted (adaptException_only lW) (adaptException (turn "_.log(_, _, *_, exc_info=_, **_)" lW)) :=
  bad (adaptException_only lW), (ob 3, ob 5, ob 3, ob 2, some (none_)), { tape := [ok (ob 2)] }

/-- `LoggerAdapter.exception`: without `_.log(_, _, *_, exc_info=_, **_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_exception_wrong3 : Refuted (adaptException_only lW) (adaptException (skip "_.log(_, _, *_, exc_info=_, **_)" lW)) :=
  bad (adaptException_only lW), (ob 3, ob 5, ob 3, ob 2, some (none_)), { tape := [ok (ob 2)] }

/-- `LoggerAdapter.exception`: all of it twice -/
theorem lgLoggerAdapter_exception_wrong4 : Refuted (adaptException_only lW) (fun a => again (adaptException lW a)) :=
  bad (adaptException_only lW), (ob 3, ob 5, ob 3, ob 2, some (none_)), { tape := [ok (ob 2)] }

/-- `LoggerAdapter.critical` is not `adaptAt 40`. -/
theorem lgLoggerAdapter_critical_wrong1 : Refuted (adaptAt_only lW 50) (adaptAt lW 40) :=
  bad (adaptAt_only lW 50), (ob 1, ob 4, ob 2, ob 2), { tape := [ok (ob 0)] }

/-- `LoggerAdapter.critical` is not `logAt 50`. -/
theorem lgLoggerAdapter_critical_wrong2 : Refuted (adaptAt_only lW 50) (logAt lW 50) :=
  bad (adaptAt_only lW 50), (ob 1, ob 4, ob 2, ob 2), { tape := [ok (ob 0)] }

/-- `LoggerAdapter.critical`: `_._log(_, _, *_, **_)` in place of `_.log(_, _, *_, **_)` -/
theorem lgLoggerAdapter_critical_wrong3 : Refuted (adaptAt_only lW 50) (adaptAt (swap "_.log(_, _, *_, **_)" "_._log(_, _, *_, **_)" lW) 50) :=
  bad (adaptAt_only lW 50), (ob 1, ob 4, ob 2, ob 2), { tape := [ok (ob 0)] }

/-- `LoggerAdapter.critical`: the arguments of `_.log(_, _, *_, **_)` the other way round -/
theorem lgLoggerAdapter_critical_wrong4 : Refuted (adaptAt_only lW 50) (adaptAt (turn "_.log(_, _, *_, **_)" lW) 50) :=
  bad (adaptAt_only lW 50), (ob 1, ob 4, ob 2, ob 2), { tape := [ok (ob 0)] }

/-- `LoggerAdapter.log` is not `log_`. -/
theorem lgLoggerAdapter_log_wrong1 : Refuted (adaptLog_only lW) (log_ lW) :=
  bad (adaptLog_only lW), (ob 4, ob 1, ob 4, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.log`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLoggerAdapter_log_wrong2 : Refuted (adaptLog_only lW) (adaptLog (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW)) :=
  bad (adaptLog_only lW), (ob 4, ob 1, ob 4, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.log`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLoggerAdapter_log_wrong3 : Refuted (adaptLog_only lW) (adaptLog (turn "_.isEnabledFor(_)" lW)) :=
  bad (adaptLog_only lW), (ob 4, ob 1, ob 4, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LoggerAdapter.log`: without `_.isEnabledFor(_)`, as if it gave None, no or 0 -/
theorem lgLoggerAdapter_log_wrong4 : Refuted (adaptLog_only lW) (adaptLog (skip "_.isEnabledFor(_)" lW)) :=
  bad (adaptLog_only lW), (ob 4, ob 1, ob 4, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

end PyLean.TextLibs.Lg
