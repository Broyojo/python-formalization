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

/-- `PlaceHolder.__init__`: `loggerMap` is not set -/
theorem lgPlaceHolder___init___wrong1 : Refuted (placeInit_only lW) (placeInit (skip "loggerMap" lW)) :=
  bad (placeInit_only lW), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 0)] }

/-- `PlaceHolder.__init__`: without `{_: None}`, as if it gave None, no or 0 -/
theorem lgPlaceHolder___init___wrong2 : Refuted (placeInit_only lW) (placeInit (skip "{_: None}" lW)) :=
  bad (placeInit_only lW), (ob 1, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `PlaceHolder.__init__`: `other` is set in place of `loggerMap` -/
theorem lgPlaceHolder___init___wrong3 : Refuted (placeInit_only lW) (placeInit (swap "loggerMap" "other" lW)) :=
  bad (placeInit_only lW), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 0)] }

/-- `PlaceHolder.__init__`: all of it twice -/
theorem lgPlaceHolder___init___wrong4 : Refuted (placeInit_only lW) (fun a => again (placeInit lW a)) :=
  bad (placeInit_only lW), (ob 2, ob 3), { tape := [ok (ob 3), ok (ob 0)] }

/-- `PlaceHolder.append`: the answer of `_ in _` the other way round -/
theorem lgPlaceHolder_append_wrong1 : Refuted (placeAppend_only lW) (placeAppend (deny "_ in _" lW)) :=
  bad (placeAppend_only lW), (ob 3, ob 0), { tape := [ok (ob 3), yes] }

/-- `PlaceHolder.append`: the arguments of `_[_] = _` the other way round -/
theorem lgPlaceHolder_append_wrong2 : Refuted (placeAppend_only lW) (placeAppend (turn "_[_] = _" lW)) :=
  bad (placeAppend_only lW), (ob 1, ob 0), { tape := [ok (ob 2), no, ok (ob 5), ok (ob 2)] }

/-- `PlaceHolder.append`: without `_ in _`, as if it gave None, no or 0 -/
theorem lgPlaceHolder_append_wrong3 : Refuted (placeAppend_only lW) (placeAppend (skip "_ in _" lW)) :=
  bad (placeAppend_only lW), (ob 3, ob 0), { tape := [ok (ob 3), yes] }

/-- `PlaceHolder.append`: the attribute `other` in place of `loggerMap` -/
theorem lgPlaceHolder_append_wrong4 : Refuted (placeAppend_only lW) (placeAppend (swap "loggerMap" "other" lW)) :=
  bad (placeAppend_only lW), (ob 5, ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `setLoggerClass`: the answer of `_ != _` the other way round -/
theorem lgsetLoggerClass_wrong1 : Refuted (setLoggerClass_only lW) (setLoggerClass (deny "_ != _" lW)) :=
  bad (setLoggerClass_only lW), (ob 5), { tape := [no, no] }

/-- `setLoggerClass`: `_ == _` in place of `_ != _` -/
theorem lgsetLoggerClass_wrong2 : Refuted (setLoggerClass_only lW) (setLoggerClass (swap "_ != _" "_ == _" lW)) :=
  bad (setLoggerClass_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `setLoggerClass`: the arguments of `_ + _` the other way round -/
theorem lgsetLoggerClass_wrong3 : Refuted (setLoggerClass_only lW) (setLoggerClass (turn "_ + _" lW)) :=
  bad (setLoggerClass_only lW), (ob 4), { tape := [yes, no, ok (ob 5), ok (ob 1)] }

/-- `setLoggerClass`: without `_ != _`, as if it gave None, no or 0 -/
theorem lgsetLoggerClass_wrong4 : Refuted (setLoggerClass_only lW) (setLoggerClass (skip "_ != _" lW)) :=
  bad (setLoggerClass_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Manager.__init__`: `root` is not set -/
theorem lgManager___init___wrong1 : Refuted (managerInit_only lW) (managerInit (skip "root" lW)) :=
  bad (managerInit_only lW), (ob 4, ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Manager.__init__`: without `{}`, as if it gave None, no or 0 -/
theorem lgManager___init___wrong2 : Refuted (managerInit_only lW) (managerInit (skip "{}" lW)) :=
  bad (managerInit_only lW), (ob 4, ob 4), { tape := [ok (ob 1), ok (ob 1), ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `Manager.__init__`: `other` is set in place of `root` -/
theorem lgManager___init___wrong3 : Refuted (managerInit_only lW) (managerInit (swap "root" "other" lW)) :=
  bad (managerInit_only lW), (ob 4, ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Manager.__init__`: None is not known as None -/
theorem lgManager___init___wrong4 : Refuted (managerInit_only lW) (managerInit (noNone lW)) :=
  bad (managerInit_only lW), (ob 3, ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `Manager.disable:1367` is not `loggerSetLevel`. -/
theorem lgManager_disable_1367_wrong1 : Refuted (managerSetDisable_only lW) (loggerSetLevel lW) :=
  bad (managerSetDisable_only lW), (ob 4, ob 0), { tape := [ok (ob 4), ok (ob 4)] }

/-- `Manager.disable:1367`: `_disable` is not set -/
theorem lgManager_disable_1367_wrong2 : Refuted (managerSetDisable_only lW) (managerSetDisable (skip "_disable" lW)) :=
  bad (managerSetDisable_only lW), (ob 4, ob 0), { tape := [ok (ob 4), ok (ob 4)] }

/-- `Manager.disable:1367`: without `_checkLevel(_)`, as if it gave None, no or 0 -/
theorem lgManager_disable_1367_wrong3 : Refuted (managerSetDisable_only lW) (managerSetDisable (skip "_checkLevel(_)" lW)) :=
  bad (managerSetDisable_only lW), (ob 4, ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Manager.disable:1367`: `other` is set in place of `_disable` -/
theorem lgManager_disable_1367_wrong4 : Refuted (managerSetDisable_only lW) (managerSetDisable (swap "_disable" "other" lW)) :=
  bad (managerSetDisable_only lW), (ob 4, ob 0), { tape := [ok (ob 4), ok (ob 4)] }

/-- `Manager.getLogger` is not `getParentsFirst`. -/
theorem lgManager_getLogger_wrong1 : Refuted (getLogger__only lW) (getParentsFirst lW) :=
  bad (getLogger__only lW), (ob 5, ob 3), { tape := [yes, ok (ob 2), ok (ob 4), yes, ok (ob 0), ok (ob 1), yes, ok (ob 1), yes, ok (ob 1), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 4)] }

/-- `Manager.getLogger`: the answer of `isinstance(_, str)` the other way round -/
theorem lgManager_getLogger_wrong2 : Refuted (getLogger__only lW) (getLogger_ (deny "isinstance(_, str)" lW)) :=
  bad (getLogger__only lW), (ob 5, ob 0), { tape := [no] }

/-- `Manager.getLogger`: `loggerClass` in place of `_loggerClass` -/
theorem lgManager_getLogger_wrong3 : Refuted (getLogger__only lW) (getLogger_ (swap "_loggerClass" "loggerClass" lW)) :=
  bad (getLogger__only lW), (ob 4, ob 2), { tape := [yes, ok (ob 0), ok (ob 4), no, ok (ob 4), no, { raise := some (errV "OSError" 0) }, ok (ob 5)] }

/-- `Manager.getLogger`: `manager` is not set -/
theorem lgManager_getLogger_wrong4 : Refuted (getLogger__only lW) (getLogger_ (skip "manager" lW)) :=
  bad (getLogger__only lW), (ob 5, ob 2), { tape := [yes, ok (ob 4), ok (ob 1), no, ok (ob 5), yes, ok (ob 0), { raise := some (errV "OSError" 0) }, ok (ob 2)] }

/-- `Manager.setLoggerClass`: the answer of `_ != _` the other way round -/
theorem lgManager_setLoggerClass_wrong1 : Refuted (managerSetClass_only lW) (managerSetClass (deny "_ != _" lW)) :=
  bad (managerSetClass_only lW), (ob 2, ob 0), { tape := [no, ok (ob 0)] }

/-- `Manager.setLoggerClass`: `_ == _` in place of `_ != _` -/
theorem lgManager_setLoggerClass_wrong2 : Refuted (managerSetClass_only lW) (managerSetClass (swap "_ != _" "_ == _" lW)) :=
  bad (managerSetClass_only lW), (ob 1, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Manager.setLoggerClass`: `loggerClass` is not set -/
theorem lgManager_setLoggerClass_wrong3 : Refuted (managerSetClass_only lW) (managerSetClass (skip "loggerClass" lW)) :=
  bad (managerSetClass_only lW), (ob 2, ob 0), { tape := [no, ok (ob 0)] }

/-- `Manager.setLoggerClass`: the arguments of `_ + _` the other way round -/
theorem lgManager_setLoggerClass_wrong4 : Refuted (managerSetClass_only lW) (managerSetClass (turn "_ + _" lW)) :=
  bad (managerSetClass_only lW), (ob 2, ob 3), { tape := [yes, no, ok (ob 4), ok (ob 2)] }

/-- `Manager._fixupParents` is not `parentsAll`. -/
theorem lgManager__fixupParents_wrong1 : Refuted (fixupParents_only lW 200) (parentsAll lW 200) :=
  bad (fixupParents_only lW 200), (ob 1, ob 5), { tape := [ok (ob 0), is 1, ok (ob 2), ok (ob 0), no, ok (ob 5), ok (ob 0), ok (ob 5), { raise := some (errV "OSError" 0) }] }

/-- `Manager._fixupParents`: the answer of `_ in _` the other way round -/
theorem lgManager__fixupParents_wrong2 : Refuted (fixupParents_only lW 200) (fixupParents (deny "_ in _" lW) 200) :=
  bad (fixupParents_only lW 200), (ob 5, ob 3), { tape := [ok (ob 5), is 3, ok (ob 3), ok (ob 5), yes, { raise := some (errV "OSError" 2) }] }

/-- `Manager._fixupParents`: `_.find(_)` in place of `_.rfind(_)` -/
theorem lgManager__fixupParents_wrong3 : Refuted (fixupParents_only lW 200) (fixupParents (swap "_.rfind(_)" "_.find(_)" lW) 200) :=
  bad (fixupParents_only lW 200), (ob 4, ob 0), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `Manager._fixupParents`: `parent` is not set -/
theorem lgManager__fixupParents_wrong4 : Refuted (fixupParents_only lW 200) (fixupParents (skip "parent" lW) 200) :=
  bad (fixupParents_only lW 200), (ob 4, ob 1), { tape := [ok (ob 5), is 0, ok (ob 1), ok (ob 1)] }

/-- `Manager._fixupChildren` is not `childrenOwn`. -/
theorem lgManager__fixupChildren_wrong1 : Refuted (fixupChildren_only lW 200) (childrenOwn lW 200) :=
  bad (fixupChildren_only lW 200), (ob 3, ob 2, ob 3), { tape := [ok (ob 0), is 1, ok (ob 0), ok (ob 4), ok (ob 3), { o := ob 3, stop := false }, { raise := some (errV "OSError" 1) }] }

/-- `Manager._fixupChildren`: the answer of `_ != _` the other way round -/
theorem lgManager__fixupChildren_wrong2 : Refuted (fixupChildren_only lW 200) (fixupChildren (deny "_ != _" lW) 200) :=
  bad (fixupChildren_only lW 200), (ob 3, ob 2, ob 0), { tape := [ok (ob 1), is 5, ok (ob 4), ok (ob 2), ok (ob 0), { o := ob 0, stop := false }, ok (ob 0), ok (ob 5), ok (ob 3), no, { stop := true }] }

/-- `Manager._fixupChildren`: `_.values()` in place of `_.keys()` -/
theorem lgManager__fixupChildren_wrong3 : Refuted (fixupChildren_only lW 200) (fixupChildren (swap "_.keys()" "_.values()" lW) 200) :=
  bad (fixupChildren_only lW 200), (ob 5, ob 5, ob 4), { tape := [ok (ob 3), is 0, ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `Manager._fixupChildren`: `parent` is not set -/
theorem lgManager__fixupChildren_wrong4 : Refuted (fixupChildren_only lW 200) (fixupChildren (skip "parent" lW) 200) :=
  bad (fixupChildren_only lW 200), (ob 1, ob 1, ob 1), { tape := [ok (ob 3), is 5, ok (ob 2), ok (ob 2), ok (ob 0), { o := ob 2, stop := false }, ok (ob 5), ok (ob 1), ok (ob 1), yes, ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `Manager._clear_cache`: the answer of `isinstance(_, Logger)` the other way round -/
theorem lgManager__clear_cache_wrong1 : Refuted (clearCache_only lW 200) (clearCache (deny "isinstance(_, Logger)" lW) 200) :=
  bad (clearCache_only lW 200), (ob 1), { tape := [ok (ob 0), ok (ob 4), ok (ob 5), ok (ob 0), { o := ob 3, stop := false }, no, { raise := some (errV "OSError" 1) }, ok (ob 1)] }

/-- `Manager._clear_cache`: `_.keys()` in place of `_.values()` -/
theorem lgManager__clear_cache_wrong2 : Refuted (clearCache_only lW 200) (clearCache (swap "_.values()" "_.keys()" lW) 200) :=
  bad (clearCache_only lW 200), (ob 1), { tape := [ok (ob 4), ok (ob 0), { raise := some (errV "OSError" 1) }, ok (ob 1)] }

/-- `Manager._clear_cache`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgManager__clear_cache_wrong3 : Refuted (clearCache_only lW 200) (clearCache (skip "_.__enter__()" lW) 200) :=
  bad (clearCache_only lW 200), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Manager._clear_cache`: `root` in place of `loggerDict` -/
theorem lgManager__clear_cache_wrong4 : Refuted (clearCache_only lW 200) (clearCache (swap "loggerDict" "root" lW) 200) :=
  bad (clearCache_only lW 200), (ob 1), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }, ok (ob 5)] }

/-- `Logger.__init__`: `name` is not set -/
theorem lgLogger___init___wrong1 : Refuted (loggerInit_only lW) (loggerInit (skip "name" lW)) :=
  bad (loggerInit_only lW), (ob 0, ob 3, some (.int 0)), { tape := [ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `Logger.__init__`: without `Filterer.__init__(_)`, as if it gave None, no or 0 -/
theorem lgLogger___init___wrong2 : Refuted (loggerInit_only lW) (loggerInit (skip "Filterer.__init__(_)" lW)) :=
  bad (loggerInit_only lW), (ob 5, ob 4, some (.int 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.__init__`: `other` is set in place of `name` -/
theorem lgLogger___init___wrong3 : Refuted (loggerInit_only lW) (loggerInit (swap "name" "other" lW)) :=
  bad (loggerInit_only lW), (ob 0, ob 3, some (.int 0)), { tape := [ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `Logger.__init__`: None is not known as None -/
theorem lgLogger___init___wrong4 : Refuted (loggerInit_only lW) (loggerInit (noNone lW)) :=
  bad (loggerInit_only lW), (ob 2, ob 3, none), { tape := [ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `Logger.setLevel` is not `setLevel`. -/
theorem lgLogger_setLevel_wrong1 : Refuted (loggerSetLevel_only lW) (setLevel lW) :=
  bad (loggerSetLevel_only lW), (ob 1, ob 5), { tape := [ok (ob 4), ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `Logger.setLevel`: `level` is not set -/
theorem lgLogger_setLevel_wrong2 : Refuted (loggerSetLevel_only lW) (loggerSetLevel (skip "level" lW)) :=
  bad (loggerSetLevel_only lW), (ob 4, ob 2), { tape := [ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `Logger.setLevel`: without `_checkLevel(_)`, as if it gave None, no or 0 -/
theorem lgLogger_setLevel_wrong3 : Refuted (loggerSetLevel_only lW) (loggerSetLevel (skip "_checkLevel(_)" lW)) :=
  bad (loggerSetLevel_only lW), (ob 5, ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.setLevel`: `other` is set in place of `level` -/
theorem lgLogger_setLevel_wrong4 : Refuted (loggerSetLevel_only lW) (loggerSetLevel (swap "level" "other" lW)) :=
  bad (loggerSetLevel_only lW), (ob 4, ob 2), { tape := [ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `Logger.debug` is not `logAt 20`. -/
theorem lgLogger_debug_wrong1 : Refuted (logAt_only lW 10) (logAt lW 20) :=
  bad (logAt_only lW 10), (ob 0, ob 1, ob 2, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.debug`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_debug_wrong2 : Refuted (logAt_only lW 10) (logAt (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) 10) :=
  bad (logAt_only lW 10), (ob 0, ob 1, ob 2, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.debug`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_debug_wrong3 : Refuted (logAt_only lW 10) (logAt (turn "_.isEnabledFor(_)" lW) 10) :=
  bad (logAt_only lW 10), (ob 0, ob 1, ob 2, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.debug`: without `_.isEnabledFor(_)`, as if it gave None, no or 0 -/
theorem lgLogger_debug_wrong4 : Refuted (logAt_only lW 10) (logAt (skip "_.isEnabledFor(_)" lW) 10) :=
  bad (logAt_only lW 10), (ob 0, ob 1, ob 2, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.info` is not `logAt 10`. -/
theorem lgLogger_info_wrong1 : Refuted (logAt_only lW 20) (logAt lW 10) :=
  bad (logAt_only lW 20), (ob 2, ob 2, ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.info`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_info_wrong2 : Refuted (logAt_only lW 20) (logAt (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) 20) :=
  bad (logAt_only lW 20), (ob 2, ob 2, ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.info`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_info_wrong3 : Refuted (logAt_only lW 20) (logAt (turn "_.isEnabledFor(_)" lW) 20) :=
  bad (logAt_only lW 20), (ob 2, ob 2, ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.info`: without `_.isEnabledFor(_)`, as if it gave None, no or 0 -/
theorem lgLogger_info_wrong4 : Refuted (logAt_only lW 20) (logAt (skip "_.isEnabledFor(_)" lW) 20) :=
  bad (logAt_only lW 20), (ob 2, ob 2, ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.warning` is not `logAt 40`. -/
theorem lgLogger_warning_wrong1 : Refuted (logAt_only lW 30) (logAt lW 40) :=
  bad (logAt_only lW 30), (ob 1, ob 2, ob 1, ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warning` is not `warn_`. -/
theorem lgLogger_warning_wrong2 : Refuted (logAt_only lW 30) (warn_ lW) :=
  bad (logAt_only lW 30), (ob 1, ob 2, ob 1, ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warning`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_warning_wrong3 : Refuted (logAt_only lW 30) (logAt (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) 30) :=
  bad (logAt_only lW 30), (ob 1, ob 2, ob 1, ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warning`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_warning_wrong4 : Refuted (logAt_only lW 30) (logAt (turn "_.isEnabledFor(_)" lW) 30) :=
  bad (logAt_only lW 30), (ob 1, ob 2, ob 1, ob 0), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warn` is not `logAt 30`. -/
theorem lgLogger_warn_wrong1 : Refuted (warn_only lW) (logAt lW 30) :=
  bad (warn_only lW), (ob 0, ob 1, ob 5, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warn`: the arguments of `_.warn(_, _, _)` the other way round -/
theorem lgLogger_warn_wrong2 : Refuted (warn_only lW) (warn_ (turn "_.warn(_, _, _)" lW)) :=
  bad (warn_only lW), (ob 0, ob 1, ob 5, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warn`: without `_.warn(_, _, _)`, as if it gave None, no or 0 -/
theorem lgLogger_warn_wrong3 : Refuted (warn_only lW) (warn_ (skip "_.warn(_, _, _)" lW)) :=
  bad (warn_only lW), (ob 0, ob 1, ob 5, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.warn`: the text 'x' in place of "The 'warn' method is deprecated, use 'warning' instead" -/
theorem lgLogger_warn_wrong4 : Refuted (warn_only lW) (warn_ (text' "The 'warn' method is deprecated, use 'warning' instead" "x" lW)) :=
  bad (warn_only lW), (ob 0, ob 1, ob 5, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.error` is not `logAt 50`. -/
theorem lgLogger_error_wrong1 : Refuted (logAt_only lW 40) (logAt lW 50) :=
  bad (logAt_only lW 40), (ob 2, ob 0, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.error`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_error_wrong2 : Refuted (logAt_only lW 40) (logAt (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) 40) :=
  bad (logAt_only lW 40), (ob 2, ob 0, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.error`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_error_wrong3 : Refuted (logAt_only lW 40) (logAt (turn "_.isEnabledFor(_)" lW) 40) :=
  bad (logAt_only lW 40), (ob 2, ob 0, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.error`: without `_.isEnabledFor(_)`, as if it gave None, no or 0 -/
theorem lgLogger_error_wrong4 : Refuted (logAt_only lW 40) (logAt (skip "_.isEnabledFor(_)" lW) 40) :=
  bad (logAt_only lW 40), (ob 2, ob 0, ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.exception`: the arguments of `_.error(_, *_, exc_info=_, **_)` the other way round -/
theorem lgLogger_exception_wrong1 : Refuted (exception_only lW) (exception_ (turn "_.error(_, *_, exc_info=_, **_)" lW)) :=
  bad (exception_only lW), (ob 2, ob 1, ob 4, ob 5, some (none_)), { tape := [ok (ob 0)] }

/-- `Logger.exception`: without `_.error(_, *_, exc_info=_, **_)`, as if it gave None, no or 0 -/
theorem lgLogger_exception_wrong2 : Refuted (exception_only lW) (exception_ (skip "_.error(_, *_, exc_info=_, **_)" lW)) :=
  bad (exception_only lW), (ob 2, ob 1, ob 4, ob 5, some (none_)), { tape := [ok (ob 0)] }

/-- `Logger.exception`: all of it twice -/
theorem lgLogger_exception_wrong3 : Refuted (exception_only lW) (fun a => again (exception_ lW a)) :=
  bad (exception_only lW), (ob 2, ob 1, ob 4, ob 5, some (none_)), { tape := [ok (ob 0)] }

/-- `Logger.exception`: a value in place of each exception -/
theorem lgLogger_exception_wrong4 : Refuted (exception_only lW) (fun a => mute () (exception_ lW a)) :=
  bad (exception_only lW), (ob 1, ob 3, ob 5, ob 2, some (none_)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.critical` is not `logAt 40`. -/
theorem lgLogger_critical_wrong1 : Refuted (logAt_only lW 50) (logAt lW 40) :=
  bad (logAt_only lW 50), (ob 0, ob 4, ob 2, ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.critical` is not `fatal_`. -/
theorem lgLogger_critical_wrong2 : Refuted (logAt_only lW 50) (fatal_ lW) :=
  bad (logAt_only lW 50), (ob 0, ob 4, ob 2, ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.critical`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_critical_wrong3 : Refuted (logAt_only lW 50) (logAt (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW) 50) :=
  bad (logAt_only lW 50), (ob 0, ob 4, ob 2, ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.critical`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_critical_wrong4 : Refuted (logAt_only lW 50) (logAt (turn "_.isEnabledFor(_)" lW) 50) :=
  bad (logAt_only lW 50), (ob 0, ob 4, ob 2, ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Logger.fatal` is not `logAt 50`. -/
theorem lgLogger_fatal_wrong1 : Refuted (fatal_only lW) (logAt lW 50) :=
  bad (fatal_only lW), (ob 3, ob 5, ob 0, ob 4), { tape := [ok (ob 0)] }

/-- `Logger.fatal`: the arguments of `_.critical(_, *_, **_)` the other way round -/
theorem lgLogger_fatal_wrong2 : Refuted (fatal_only lW) (fatal_ (turn "_.critical(_, *_, **_)" lW)) :=
  bad (fatal_only lW), (ob 3, ob 5, ob 0, ob 4), { tape := [ok (ob 0)] }

/-- `Logger.fatal`: without `_.critical(_, *_, **_)`, as if it gave None, no or 0 -/
theorem lgLogger_fatal_wrong3 : Refuted (fatal_only lW) (fatal_ (skip "_.critical(_, *_, **_)" lW)) :=
  bad (fatal_only lW), (ob 3, ob 5, ob 0, ob 4), { tape := [ok (ob 0)] }

/-- `Logger.fatal`: all of it twice -/
theorem lgLogger_fatal_wrong4 : Refuted (fatal_only lW) (fun a => again (fatal_ lW a)) :=
  bad (fatal_only lW), (ob 3, ob 5, ob 0, ob 4), { tape := [ok (ob 0)] }

/-- `Logger.log` is not `logQuiet`. -/
theorem lgLogger_log_wrong1 : Refuted (log_only lW) (logQuiet lW) :=
  bad (log_only lW), (ob 3, ob 2, ob 2, ob 3, ob 1), { tape := [no, ok ((.at 1 [0]))] }

/-- `Logger.log`: the answer of `isinstance(_, int)` the other way round -/
theorem lgLogger_log_wrong2 : Refuted (log_only lW) (log_ (deny "isinstance(_, int)" lW)) :=
  bad (log_only lW), (ob 3, ob 2, ob 2, ob 3, ob 1), { tape := [no, ok ((.at 1 [0]))] }

/-- `Logger.log`: `_.hasHandlers(_)` in place of `_.isEnabledFor(_)` -/
theorem lgLogger_log_wrong3 : Refuted (log_only lW) (log_ (swap "_.isEnabledFor(_)" "_.hasHandlers(_)" lW)) :=
  bad (log_only lW), (ob 2, ob 2, ob 4, ob 1, ob 3), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `Logger.log`: the arguments of `_.isEnabledFor(_)` the other way round -/
theorem lgLogger_log_wrong4 : Refuted (log_only lW) (log_ (turn "_.isEnabledFor(_)" lW)) :=
  bad (log_only lW), (ob 4, ob 2, ob 1, ob 4, ob 0), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `Logger.findCaller`: the answer of `_ == _` the other way round -/
theorem lgLogger_findCaller_wrong1 : Refuted (findCaller_only lW 200) (findCaller (deny "_ == _" lW) 200) :=
  bad (findCaller_only lW 200), (ob 4, some (ob 1), some (0)), { tape := [ok (ob 1), ok (ob 0), yes, ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 1), no, { raise := some (errV "ValueError" 2) }] }

/-- `Logger.findCaller`: `_ != _` in place of `_ == _` -/
theorem lgLogger_findCaller_wrong2 : Refuted (findCaller_only lW 200) (findCaller (swap "_ == _" "_ != _" lW) 200) :=
  bad (findCaller_only lW 200), (ob 4, some (ob 1), some (0)), { tape := [ok (ob 1), ok (ob 0), yes, ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 1), no, { raise := some (errV "ValueError" 2) }] }

/-- `Logger.findCaller`: the arguments of `_.write(_)` the other way round -/
theorem lgLogger_findCaller_wrong3 : Refuted (findCaller_only lW 200) (findCaller (turn "_.write(_)" lW) 200) :=
  bad (findCaller_only lW 200), (ob 0, some ((.at 1 [1])), some (0)), { tape := [ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 1), { raise := some (errV "KeyboardInterrupt" 2) }, { raise := some (errV "ValueError" 1) }] }

/-- `Logger.findCaller`: without `currentframe()`, as if it gave None, no or 0 -/
theorem lgLogger_findCaller_wrong4 : Refuted (findCaller_only lW 200) (findCaller (skip "currentframe()" lW) 200) :=
  bad (findCaller_only lW 200), (ob 0, none, some (1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Logger.makeRecord`: the answer of `_ == _` the other way round -/
theorem lgLogger_makeRecord_wrong1 : Refuted (makeRecord_only lW 200) (makeRecord (deny "_ == _" lW) 200) :=
  bad (makeRecord_only lW 200), (ob 4, ⟨ob 1, ob 2, ob 3, ob 2, ob 2, ob 2, ob 0, none, some (ob 5), some (ob 3)⟩), { tape := [ok (ob 3), ok (ob 1), ok (ob 2), { o := ob 3, stop := false }, no, { raise := some (errV "OSError" 0) }] }

/-- `Logger.makeRecord`: `logRecordFactory` in place of `_logRecordFactory` -/
theorem lgLogger_makeRecord_wrong2 : Refuted (makeRecord_only lW 200) (makeRecord (swap "_logRecordFactory" "logRecordFactory" lW) 200) :=
  bad (makeRecord_only lW 200), (ob 2, ⟨ob 5, ob 4, ob 3, ob 0, ob 1, ob 3, ob 5, some (none_), some (none_), some (none_)⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Logger.makeRecord`: the arguments of `_(_, _, _, _, _, _, _, _, _)` the other way round -/
theorem lgLogger_makeRecord_wrong3 : Refuted (makeRecord_only lW 200) (makeRecord (turn "_(_, _, _, _, _, _, _, _, _)" lW) 200) :=
  bad (makeRecord_only lW 200), (ob 0, ⟨ob 3, ob 5, ob 4, ob 4, ob 5, ob 3, ob 5, some (none_), some (none_), some (none_)⟩), { tape := [ok (ob 5), ok (ob 5)] }

/-- `Logger.makeRecord`: without `_logRecordFactory`, as if it gave None, no or 0 -/
theorem lgLogger_makeRecord_wrong4 : Refuted (makeRecord_only lW 200) (makeRecord (skip "_logRecordFactory" lW) 200) :=
  bad (makeRecord_only lW 200), (ob 2, ⟨ob 5, ob 4, ob 3, ob 0, ob 1, ob 3, ob 5, some (none_), some (none_), some (none_)⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

end PyLean.TextLibs.Lg
