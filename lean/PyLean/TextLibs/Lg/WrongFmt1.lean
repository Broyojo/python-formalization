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

/-- `getLevelNamesMapping`: without `_.copy()`, as if it gave None, no or 0 -/
theorem lggetLevelNamesMapping_wrong1 : Refuted (levelNamesMapping_only lW) (levelNamesMapping (skip "_.copy()" lW)) :=
  bad (levelNamesMapping_only lW), (), { tape := [ok (ob 1)] }

/-- `getLevelNamesMapping`: all of it twice -/
theorem lggetLevelNamesMapping_wrong2 : Refuted (levelNamesMapping_only lW) (fun a => again (levelNamesMapping lW a)) :=
  bad (levelNamesMapping_only lW), (), { tape := [ok (ob 1)] }

/-- `getLevelNamesMapping`: None in place of the value -/
theorem lggetLevelNamesMapping_wrong3 : Refuted (levelNamesMapping_only lW) (fun a => forget (levelNamesMapping lW a)) :=
  bad (levelNamesMapping_only lW), (), { tape := [ok (ob 1)] }

/-- `getLevelNamesMapping`: a value in place of each exception -/
theorem lggetLevelNamesMapping_wrong4 : Refuted (levelNamesMapping_only lW) (fun a => mute none_ (levelNamesMapping lW a)) :=
  bad (levelNamesMapping_only lW), (), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `getLevelName` is not `levelTruth`. -/
theorem lggetLevelName_wrong1 : Refuted (getLevelName_only lW) (levelTruth lW) :=
  bad (getLevelName_only lW), (ob 5), { tape := [ok (ob 0)] }

/-- `getLevelName`: the arguments of `_.get(_)` the other way round -/
theorem lggetLevelName_wrong2 : Refuted (getLevelName_only lW) (getLevelName (turn "_.get(_)" lW)) :=
  bad (getLevelName_only lW), (ob 5), { tape := [ok (ob 0)] }

/-- `getLevelName`: without `_.get(_)`, as if it gave None, no or 0 -/
theorem lggetLevelName_wrong3 : Refuted (getLevelName_only lW) (getLevelName (skip "_.get(_)" lW)) :=
  bad (getLevelName_only lW), (ob 5), { tape := [ok (ob 0)] }

/-- `getLevelName`: None is not known as None -/
theorem lggetLevelName_wrong4 : Refuted (getLevelName_only lW) (getLevelName (noNone lW)) :=
  bad (getLevelName_only lW), (ob 4), { tape := [ok (none_), ok (ob 3)] }

/-- `addLevelName`: the arguments of `_[_] = _` the other way round -/
theorem lgaddLevelName_wrong1 : Refuted (addLevelName_only lW) (addLevelName (turn "_[_] = _" lW)) :=
  bad (addLevelName_only lW), (ob 3, ob 1), { tape := [ok (ob 5), { raise := some (errV "OSError" 2) }, ok (ob 4)] }

/-- `addLevelName`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgaddLevelName_wrong2 : Refuted (addLevelName_only lW) (addLevelName (skip "_.__enter__()" lW)) :=
  bad (addLevelName_only lW), (ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `addLevelName`: all of it twice -/
theorem lgaddLevelName_wrong3 : Refuted (addLevelName_only lW) (fun a => again (addLevelName lW a)) :=
  bad (addLevelName_only lW), (ob 5, ob 4), { tape := [ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 0)] }

/-- `addLevelName`: a value in place of each exception -/
theorem lgaddLevelName_wrong4 : Refuted (addLevelName_only lW) (fun a => mute () (addLevelName lW a)) :=
  bad (addLevelName_only lW), (ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `currentframe`: `tb_frame` in place of `__traceback__` -/
theorem lgcurrentframe_wrong1 : Refuted (currentframe_only lW) (currentframe (swap "__traceback__" "tb_frame" lW)) :=
  bad (currentframe_only lW), (), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `currentframe`: the attribute `other` in place of `__traceback__` -/
theorem lgcurrentframe_wrong2 : Refuted (currentframe_only lW) (currentframe (swap "__traceback__" "other" lW)) :=
  bad (currentframe_only lW), (), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `currentframe`: all of it twice -/
theorem lgcurrentframe_wrong3 : Refuted (currentframe_only lW) (fun a => again (currentframe lW a)) :=
  bad (currentframe_only lW), (), { tape := [ok (ob 0), ok (ob 1), ok (ob 0)] }

/-- `currentframe`: None in place of the value -/
theorem lgcurrentframe_wrong4 : Refuted (currentframe_only lW) (fun a => forget (currentframe lW a)) :=
  bad (currentframe_only lW), (), { tape := [ok (ob 0), ok (ob 1), ok (ob 0)] }

/-- `_is_internal_frame`: the answer of `_ in _` the other way round -/
theorem lg_is_internal_frame_wrong1 : Refuted (isInternal_only lW) (isInternal (deny "_ in _" lW)) :=
  bad (isInternal_only lW), (ob 5), { tape := [ok (ob 3), ok (ob 0), ok (ob 3), ok (ob 1), ok (ob 3), no, no] }

/-- `_is_internal_frame`: `_ != _` in place of `_ == _` -/
theorem lg_is_internal_frame_wrong2 : Refuted (isInternal_only lW) (isInternal (swap "_ == _" "_ != _" lW)) :=
  bad (isInternal_only lW), (ob 0), { tape := [ok (ob 5), ok (ob 2), ok (ob 4), ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `_is_internal_frame`: the arguments of `_ == _` the other way round -/
theorem lg_is_internal_frame_wrong3 : Refuted (isInternal_only lW) (isInternal (turn "_ == _" lW)) :=
  bad (isInternal_only lW), (ob 0), { tape := [ok (ob 5), ok (ob 2), ok (ob 4), ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `_is_internal_frame`: without `os.path.normcase(_)`, as if it gave None, no or 0 -/
theorem lg_is_internal_frame_wrong4 : Refuted (isInternal_only lW) (isInternal (skip "os.path.normcase(_)" lW)) :=
  bad (isInternal_only lW), (ob 3), { tape := [ok (ob 1), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `_checkLevel`: the answer of `isinstance(_, int)` the other way round -/
theorem lg_checkLevel_wrong1 : Refuted (checkLevel_only lW) (checkLevel (deny "isinstance(_, int)" lW)) :=
  bad (checkLevel_only lW), (ob 2), { tape := [yes] }

/-- `_checkLevel`: `_ != _` in place of `_ == _` -/
theorem lg_checkLevel_wrong2 : Refuted (checkLevel_only lW) (checkLevel (swap "_ == _" "_ != _" lW)) :=
  bad (checkLevel_only lW), (ob 3), { tape := [no, ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `_checkLevel`: the arguments of `_[_]` the other way round -/
theorem lg_checkLevel_wrong3 : Refuted (checkLevel_only lW) (checkLevel (turn "_[_]" lW)) :=
  bad (checkLevel_only lW), (ob 3), { tape := [no, ok (ob 4), yes, yes, ok (ob 2)] }

/-- `_checkLevel`: without `isinstance(_, int)`, as if it gave None, no or 0 -/
theorem lg_checkLevel_wrong4 : Refuted (checkLevel_only lW) (checkLevel (skip "isinstance(_, int)" lW)) :=
  bad (checkLevel_only lW), (ob 2), { tape := [yes] }

/-- `_prepareFork` is not `prepareGive`. -/
theorem lg_prepareFork_wrong1 : Refuted (prepareFork_only lW) (prepareGive lW) :=
  bad (prepareFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_prepareFork` is not `prepareKeep`. -/
theorem lg_prepareFork_wrong2 : Refuted (prepareFork_only lW) (prepareKeep lW) :=
  bad (prepareFork_only lW), (), { tape := [{ raise := some (errV "OSError" 0) }, ok (ob 0)] }

/-- `_prepareFork`: `_.release()` in place of `_.acquire()` -/
theorem lg_prepareFork_wrong3 : Refuted (prepareFork_only lW) (prepareFork (swap "_.acquire()" "_.release()" lW)) :=
  bad (prepareFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_prepareFork`: without `_.acquire()`, as if it gave None, no or 0 -/
theorem lg_prepareFork_wrong4 : Refuted (prepareFork_only lW) (prepareFork (skip "_.acquire()" lW)) :=
  bad (prepareFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_afterFork`: `_.acquire()` in place of `_.release()` -/
theorem lg_afterFork_wrong1 : Refuted (afterFork_only lW) (afterFork (swap "_.release()" "_.acquire()" lW)) :=
  bad (afterFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_afterFork`: without `_.release()`, as if it gave None, no or 0 -/
theorem lg_afterFork_wrong2 : Refuted (afterFork_only lW) (afterFork (skip "_.release()" lW)) :=
  bad (afterFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_afterFork`: all of it twice -/
theorem lg_afterFork_wrong3 : Refuted (afterFork_only lW) (fun a => again (afterFork lW a)) :=
  bad (afterFork_only lW), (), { tape := [ok (ob 2)] }

/-- `_afterFork`: a value in place of each exception -/
theorem lg_afterFork_wrong4 : Refuted (afterFork_only lW) (fun a => mute () (afterFork lW a)) :=
  bad (afterFork_only lW), (), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `_register_at_fork_reinit_lock:254` is not `registerFork`. -/
theorem lg_register_at_fork_reinit_lock_254_wrong1 : Refuted (noFork_only (U := St) (O := V)) (registerFork lW) :=
  bad (noFork_only (U := St) (O := V)), (ob 5), { tape := [] }

/-- `_register_at_fork_reinit_lock:262`: `_.append(_)` in place of `_.add(_)` -/
theorem lg_register_at_fork_reinit_lock_262_wrong1 : Refuted (registerFork_only lW) (registerFork (swap "_.add(_)" "_.append(_)" lW)) :=
  bad (registerFork_only lW), (ob 1), { tape := [ok (ob 5), ok (ob 5), ok (ob 3)] }

/-- `_register_at_fork_reinit_lock:262`: the arguments of `_.add(_)` the other way round -/
theorem lg_register_at_fork_reinit_lock_262_wrong2 : Refuted (registerFork_only lW) (registerFork (turn "_.add(_)" lW)) :=
  bad (registerFork_only lW), (ob 1), { tape := [ok (ob 5), ok (ob 5), ok (ob 3)] }

/-- `_register_at_fork_reinit_lock:262`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lg_register_at_fork_reinit_lock_262_wrong3 : Refuted (registerFork_only lW) (registerFork (skip "_.__enter__()" lW)) :=
  bad (registerFork_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `_register_at_fork_reinit_lock:262`: all of it twice -/
theorem lg_register_at_fork_reinit_lock_262_wrong4 : Refuted (registerFork_only lW) (fun a => again (registerFork lW a)) :=
  bad (registerFork_only lW), (ob 1), { tape := [ok (ob 5), ok (ob 5), ok (ob 3)] }

/-- `_after_at_fork_child_reinit_locks`: without `iter(_)`, as if it gave None, no or 0 -/
theorem lg_after_at_fork_child_reinit_locks_wrong1 : Refuted (childFork_only lW 200) (childFork (skip "iter(_)" lW) 200) :=
  bad (childFork_only lW 200), (), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_after_at_fork_child_reinit_locks`: all of it twice -/
theorem lg_after_at_fork_child_reinit_locks_wrong2 : Refuted (childFork_only lW 200) (fun a => again (childFork lW 200 a)) :=
  bad (childFork_only lW 200), (), { tape := [ok (ob 4), { stop := true }, ok (ob 0)] }

/-- `_after_at_fork_child_reinit_locks`: a value in place of each exception -/
theorem lg_after_at_fork_child_reinit_locks_wrong3 : Refuted (childFork_only lW 200) (fun a => mute () (childFork lW 200 a)) :=
  bad (childFork_only lW 200), (), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_after_at_fork_child_reinit_locks`: without `_._at_fork_reinit()`, as if it gave None, no or 0 -/
theorem lg_after_at_fork_child_reinit_locks_wrong4 : Refuted (childFork_only lW 200) (childFork (skip "_._at_fork_reinit()" lW) 200) :=
  bad (childFork_only lW 200), (), { tape := [ok (ob 4), { stop := true }, ok (ob 0)] }

/-- `LogRecord.__init__`: the answer of `isinstance(_, collections.abc.Mapping)` the other way round -/
theorem lgLogRecord___init___wrong1 : Refuted (recordInit_only lW) (recordInit (deny "isinstance(_, collections.abc.Mapping)" lW)) :=
  bad (recordInit_only lW), (ob 0, ⟨ob 1, ob 0, ob 5, ob 5, ob 5, ob 4, ob 5, none, none⟩), { tape := [ok (ob 0), ok (ob 2), ok (ob 0), yes, is 1, ok (ob 3), yes, { raise := some (errV "OSError" 2) }] }

/-- `LogRecord.__init__`: `time.monotonic_ns()` in place of `time.time_ns()` -/
theorem lgLogRecord___init___wrong2 : Refuted (recordInit_only lW) (recordInit (swap "time.time_ns()" "time.monotonic_ns()" lW)) :=
  bad (recordInit_only lW), (ob 4, ⟨ob 2, ob 3, ob 3, ob 2, ob 3, ob 2, ob 0, some (none_), some (none_)⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LogRecord.__init__`: `name` is not set -/
theorem lgLogRecord___init___wrong3 : Refuted (recordInit_only lW) (recordInit (skip "name" lW)) :=
  bad (recordInit_only lW), (ob 0, ⟨ob 4, ob 4, ob 4, ob 5, ob 0, ob 4, ob 0, some (none_), some (none_)⟩), { tape := [ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `LogRecord.__init__`: the arguments of `_[_]` the other way round -/
theorem lgLogRecord___init___wrong4 : Refuted (recordInit_only lW) (recordInit (turn "_[_]" lW)) :=
  bad (recordInit_only lW), (ob 5, ⟨ob 1, ob 4, ob 1, ob 1, ob 2, ob 0, ob 2, some (none_), some (none_)⟩), { tape := [ok (ob 0), ok (ob 0), ok (ob 5), yes, is 1, { raise := some (errV "OSError" 0) }] }

/-- `LogRecord.__repr__`: `levelno` in place of `name` -/
theorem lgLogRecord___repr___wrong1 : Refuted (recordRepr_only lW) (recordRepr (swap "name" "levelno" lW)) :=
  bad (recordRepr_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LogRecord.__repr__`: the attribute `other` in place of `name` -/
theorem lgLogRecord___repr___wrong2 : Refuted (recordRepr_only lW) (recordRepr (swap "name" "other" lW)) :=
  bad (recordRepr_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `LogRecord.__repr__`: all of it twice -/
theorem lgLogRecord___repr___wrong3 : Refuted (recordRepr_only lW) (fun a => again (recordRepr lW a)) :=
  bad (recordRepr_only lW), (ob 0), { tape := [ok (ob 4), { t := cs "" }, ok (ob 2), { t := cs "a" }, ok (ob 2), { t := cs "" }, ok (ob 3), { t := cs "" }, ok (ob 5), { t := cs "" }] }

/-- `LogRecord.__repr__`: None in place of the value -/
theorem lgLogRecord___repr___wrong4 : Refuted (recordRepr_only lW) (fun a => forget (recordRepr lW a)) :=
  bad (recordRepr_only lW), (ob 0), { tape := [ok (ob 4), { t := cs "" }, ok (ob 2), { t := cs "a" }, ok (ob 2), { t := cs "" }, ok (ob 3), { t := cs "" }, ok (ob 5), { t := cs "" }] }

/-- `LogRecord.getMessage` is not `messageAlways`. -/
theorem lgLogRecord_getMessage_wrong1 : Refuted (getMessage_only lW) (messageAlways lW) :=
  bad (getMessage_only lW), (ob 4), { tape := [ok (ob 5), ok (ob 4), ok (ob 1), no] }

/-- `LogRecord.getMessage`: the arguments of `_ % _` the other way round -/
theorem lgLogRecord_getMessage_wrong2 : Refuted (getMessage_only lW) (getMessage (turn "_ % _" lW)) :=
  bad (getMessage_only lW), (ob 2), { tape := [ok (ob 4), ok (ob 1), ok (ob 1), yes, ok (ob 4), ok (ob 4)] }

/-- `LogRecord.getMessage`: without `str(_)`, as if it gave None, no or 0 -/
theorem lgLogRecord_getMessage_wrong3 : Refuted (getMessage_only lW) (getMessage (skip "str(_)" lW)) :=
  bad (getMessage_only lW), (ob 0), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `LogRecord.getMessage`: `args` in place of `msg` -/
theorem lgLogRecord_getMessage_wrong4 : Refuted (getMessage_only lW) (getMessage (swap "msg" "args" lW)) :=
  bad (getMessage_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `setLogRecordFactory`: `logRecordFactory = _` in place of `_logRecordFactory = _` -/
theorem lgsetLogRecordFactory_wrong1 : Refuted (setGlobal_only lW "_logRecordFactory = _") (setGlobal (swap "_logRecordFactory = _" "logRecordFactory = _" lW) "_logRecordFactory = _") :=
  bad (setGlobal_only lW "_logRecordFactory = _"), (ob 4), { tape := [no] }

/-- `setLogRecordFactory`: without `_logRecordFactory = _`, as if it gave None, no or 0 -/
theorem lgsetLogRecordFactory_wrong2 : Refuted (setGlobal_only lW "_logRecordFactory = _") (setGlobal (skip "_logRecordFactory = _" lW) "_logRecordFactory = _") :=
  bad (setGlobal_only lW "_logRecordFactory = _"), (ob 4), { tape := [no] }

/-- `setLogRecordFactory`: all of it twice -/
theorem lgsetLogRecordFactory_wrong3 : Refuted (setGlobal_only lW "_logRecordFactory = _") (fun a => again (setGlobal lW "_logRecordFactory = _" a)) :=
  bad (setGlobal_only lW "_logRecordFactory = _"), (ob 4), { tape := [no] }

/-- `getLogRecordFactory` is not `getGlobal "_loggerClass"`. -/
theorem lggetLogRecordFactory_wrong1 : Refuted (getGlobal_only lW "_logRecordFactory") (getGlobal lW "_loggerClass") :=
  bad (getGlobal_only lW "_logRecordFactory"), (), { tape := [ok (ob 4)] }

/-- `getLogRecordFactory`: `logRecordFactory` in place of `_logRecordFactory` -/
theorem lggetLogRecordFactory_wrong2 : Refuted (getGlobal_only lW "_logRecordFactory") (getGlobal (swap "_logRecordFactory" "logRecordFactory" lW) "_logRecordFactory") :=
  bad (getGlobal_only lW "_logRecordFactory"), (), { tape := [ok (ob 4)] }

/-- `getLogRecordFactory`: without `_logRecordFactory`, as if it gave None, no or 0 -/
theorem lggetLogRecordFactory_wrong3 : Refuted (getGlobal_only lW "_logRecordFactory") (getGlobal (skip "_logRecordFactory" lW) "_logRecordFactory") :=
  bad (getGlobal_only lW "_logRecordFactory"), (), { tape := [ok (ob 4)] }

/-- `getLogRecordFactory`: all of it twice -/
theorem lggetLogRecordFactory_wrong4 : Refuted (getGlobal_only lW "_logRecordFactory") (fun a => again (getGlobal lW "_logRecordFactory" a)) :=
  bad (getGlobal_only lW "_logRecordFactory"), (), { tape := [ok (ob 4)] }

/-- `makeLogRecord`: `logRecordFactory` in place of `_logRecordFactory` -/
theorem lgmakeLogRecord_wrong1 : Refuted (makeLogRecord_only lW) (makeLogRecord (swap "_logRecordFactory" "logRecordFactory" lW)) :=
  bad (makeLogRecord_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `makeLogRecord`: the arguments of `_(_, _, _, _, _, _, _, _)` the other way round -/
theorem lgmakeLogRecord_wrong2 : Refuted (makeLogRecord_only lW) (makeLogRecord (turn "_(_, _, _, _, _, _, _, _)" lW)) :=
  bad (makeLogRecord_only lW), (ob 0), { tape := [ok (ob 1), { raise := some (errV "OSError" 1) }] }

/-- `makeLogRecord`: without `_logRecordFactory`, as if it gave None, no or 0 -/
theorem lgmakeLogRecord_wrong3 : Refuted (makeLogRecord_only lW) (makeLogRecord (skip "_logRecordFactory" lW)) :=
  bad (makeLogRecord_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `makeLogRecord`: the attribute `other` in place of `__dict__` -/
theorem lgmakeLogRecord_wrong4 : Refuted (makeLogRecord_only lW) (makeLogRecord (swap "__dict__" "other" lW)) :=
  bad (makeLogRecord_only lW), (ob 4), { tape := [ok (ob 3), ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.__init__`: `_fmt` is not set -/
theorem lgPercentStyle___init___wrong1 : Refuted (percentInit_only lW) (percentInit (skip "_fmt" lW)) :=
  bad (percentInit_only lW), (ob 1, ob 3, some (none_)), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.__init__`: `other` is set in place of `_fmt` -/
theorem lgPercentStyle___init___wrong2 : Refuted (percentInit_only lW) (percentInit (swap "_fmt" "other" lW)) :=
  bad (percentInit_only lW), (ob 1, ob 3, some (none_)), { tape := [yes, { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.__init__`: the attribute `other` in place of `default_format` -/
theorem lgPercentStyle___init___wrong3 : Refuted (percentInit_only lW) (percentInit (swap "default_format" "other" lW)) :=
  bad (percentInit_only lW), (ob 0, ob 5, some (none_)), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.__init__`: a value that is true is taken for a false one, and the other way round -/
theorem lgPercentStyle___init___wrong4 : Refuted (percentInit_only lW) (percentInit (denyAll lW)) :=
  bad (percentInit_only lW), (ob 0, ob 5, some (none_)), { tape := [no, { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.usesTime`: `_.rfind(_)` in place of `_.find(_)` -/
theorem lgPercentStyle_usesTime_wrong1 : Refuted (percentTime_only lW) (percentTime (swap "_.find(_)" "_.rfind(_)" lW)) :=
  bad (percentTime_only lW), (ob 2), { tape := [ok (ob 5), ok (ob 3), is 3] }

/-- `PercentStyle.usesTime`: without `_.find(_)`, as if it gave None, no or 0 -/
theorem lgPercentStyle_usesTime_wrong2 : Refuted (percentTime_only lW) (percentTime (skip "_.find(_)" lW)) :=
  bad (percentTime_only lW), (ob 2), { tape := [ok (ob 5), ok (ob 3), is 3] }

/-- `PercentStyle.usesTime`: `asctime_search` in place of `_fmt` -/
theorem lgPercentStyle_usesTime_wrong3 : Refuted (percentTime_only lW) (percentTime (swap "_fmt" "asctime_search" lW)) :=
  bad (percentTime_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `PercentStyle.usesTime`: the attribute `other` in place of `_fmt` -/
theorem lgPercentStyle_usesTime_wrong4 : Refuted (percentTime_only lW) (percentTime (swap "_fmt" "other" lW)) :=
  bad (percentTime_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `PercentStyle.validate`: the arguments of `_.search(_)` the other way round -/
theorem lgPercentStyle_validate_wrong1 : Refuted (percentValidate_only lW) (percentValidate (turn "_.search(_)" lW)) :=
  bad (percentValidate_only lW), (ob 0), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `PercentStyle.validate`: without `_.search(_)`, as if it gave None, no or 0 -/
theorem lgPercentStyle_validate_wrong2 : Refuted (percentValidate_only lW) (percentValidate (skip "_.search(_)" lW)) :=
  bad (percentValidate_only lW), (ob 0), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `PercentStyle.validate`: `_fmt` in place of `validation_pattern` -/
theorem lgPercentStyle_validate_wrong3 : Refuted (percentValidate_only lW) (percentValidate (swap "validation_pattern" "_fmt" lW)) :=
  bad (percentValidate_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `PercentStyle.validate`: the attribute `other` in place of `validation_pattern` -/
theorem lgPercentStyle_validate_wrong4 : Refuted (percentValidate_only lW) (percentValidate (swap "validation_pattern" "other" lW)) :=
  bad (percentValidate_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `PercentStyle._format` is not `percentFormat`. -/
theorem lgPercentStyle__format_wrong1 : Refuted (percentFormat__only lW) (percentFormat lW) :=
  bad (percentFormat__only lW), (ob 3, ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `PercentStyle._format` is not `braceFormat_`. -/
theorem lgPercentStyle__format_wrong2 : Refuted (percentFormat__only lW) (braceFormat_ lW) :=
  bad (percentFormat__only lW), (ob 5, ob 4), { tape := [ok (ob 1), no, ok (ob 0), ok (ob 4), ok (ob 5)] }

/-- `PercentStyle._format`: the arguments of `_ | _` the other way round -/
theorem lgPercentStyle__format_wrong3 : Refuted (percentFormat__only lW) (percentFormat_ (turn "_ | _" lW)) :=
  bad (percentFormat__only lW), (ob 4, ob 2), { tape := [ok (ob 4), yes, ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle._format`: without `_ | _`, as if it gave None, no or 0 -/
theorem lgPercentStyle__format_wrong4 : Refuted (percentFormat__only lW) (percentFormat_ (skip "_ | _" lW)) :=
  bad (percentFormat__only lW), (ob 4, ob 2), { tape := [ok (ob 4), yes, ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `PercentStyle.format` is not `percentFormat_`. -/
theorem lgPercentStyle_format_wrong1 : Refuted (percentFormat_only lW) (percentFormat_ lW) :=
  bad (percentFormat_only lW), (ob 0, ob 2), { tape := [ok (ob 2)] }

/-- `PercentStyle.format`: the arguments of `_._format(_)` the other way round -/
theorem lgPercentStyle_format_wrong2 : Refuted (percentFormat_only lW) (percentFormat (turn "_._format(_)" lW)) :=
  bad (percentFormat_only lW), (ob 0, ob 2), { tape := [ok (ob 2)] }

/-- `PercentStyle.format`: without `_._format(_)`, as if it gave None, no or 0 -/
theorem lgPercentStyle_format_wrong3 : Refuted (percentFormat_only lW) (percentFormat (skip "_._format(_)" lW)) :=
  bad (percentFormat_only lW), (ob 0, ob 2), { tape := [ok (ob 2)] }

/-- `PercentStyle.format`: an exception of the class KeyError is not caught by its clause -/
theorem lgPercentStyle_format_wrong4 : Refuted (percentFormat_only lW) (percentFormat (lose "KeyError" lW)) :=
  bad (percentFormat_only lW), (ob 3, ob 5), { tape := [{ raise := some (errV "KeyError" 2) }, ok (ob 5)] }

/-- `StrFormatStyle._format` is not `percentFormat_`. -/
theorem lgStrFormatStyle__format_wrong1 : Refuted (braceFormat__only lW) (percentFormat_ lW) :=
  bad (braceFormat__only lW), (ob 3, ob 1), { tape := [ok (ob 1), no, ok (ob 1), ok (ob 2), ok (ob 2)] }

/-- `StrFormatStyle._format` is not `dollarFormat_`. -/
theorem lgStrFormatStyle__format_wrong2 : Refuted (braceFormat__only lW) (dollarFormat_ lW) :=
  bad (braceFormat__only lW), (ob 3, ob 4), { tape := [ok (ob 2), no, ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `StrFormatStyle._format`: the arguments of `_ | _` the other way round -/
theorem lgStrFormatStyle__format_wrong3 : Refuted (braceFormat__only lW) (braceFormat_ (turn "_ | _" lW)) :=
  bad (braceFormat__only lW), (ob 0, ob 0), { tape := [ok (ob 5), yes, ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `StrFormatStyle._format`: without `_ | _`, as if it gave None, no or 0 -/
theorem lgStrFormatStyle__format_wrong4 : Refuted (braceFormat__only lW) (braceFormat_ (skip "_ | _" lW)) :=
  bad (braceFormat__only lW), (ob 0, ob 0), { tape := [ok (ob 5), yes, ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `StrFormatStyle.validate`: the answer of `_ in _` the other way round -/
theorem lgStrFormatStyle_validate_wrong1 : Refuted (braceValidate_only lW 200) (braceValidate (deny "_ in _" lW) 200) :=
  bad (braceValidate_only lW 200), (ob 2), { tape := [ok (ob 0), ok (ob 0), ok (ob 3), { o := tupV [ob 5, tx "", none_, tx "a"], stop := false }, { stop := true }] }

/-- `StrFormatStyle.validate`: the arguments of `_.parse(_)` the other way round -/
theorem lgStrFormatStyle_validate_wrong2 : Refuted (braceValidate_only lW 200) (braceValidate (turn "_.parse(_)" lW) 200) :=
  bad (braceValidate_only lW 200), (ob 5), { tape := [ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `StrFormatStyle.validate`: without `_.parse(_)`, as if it gave None, no or 0 -/
theorem lgStrFormatStyle_validate_wrong3 : Refuted (braceValidate_only lW 200) (braceValidate (skip "_.parse(_)" lW) 200) :=
  bad (braceValidate_only lW 200), (ob 5), { tape := [ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `StrFormatStyle.validate`: an exception of the class ValueError is not caught by its clause -/
theorem lgStrFormatStyle_validate_wrong4 : Refuted (braceValidate_only lW 200) (braceValidate (lose "ValueError" lW) 200) :=
  bad (braceValidate_only lW 200), (ob 3), { tape := [{ raise := some (errV "ValueError" 2) }, ok (ob 5)] }

/-- `StringTemplateStyle.__init__`: `_tpl` is not set -/
theorem lgStringTemplateStyle___init___wrong1 : Refuted (dollarInit_only lW) (dollarInit (skip "_tpl" lW)) :=
  bad (dollarInit_only lW), (ob 2, ob 0, ob 2), { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1)] }

/-- `StringTemplateStyle.__init__`: the arguments of `super().__init__(*_, **_)` the other way round -/
theorem lgStringTemplateStyle___init___wrong2 : Refuted (dollarInit_only lW) (dollarInit (turn "super().__init__(*_, **_)" lW)) :=
  bad (dollarInit_only lW), (ob 4, ob 3, ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `StringTemplateStyle.__init__`: without `super().__init__(*_, **_)`, as if it gave None, no or 0 -/
theorem lgStringTemplateStyle___init___wrong3 : Refuted (dollarInit_only lW) (dollarInit (skip "super().__init__(*_, **_)" lW)) :=
  bad (dollarInit_only lW), (ob 4, ob 3, ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `StringTemplateStyle.__init__`: `other` is set in place of `_tpl` -/
theorem lgStringTemplateStyle___init___wrong4 : Refuted (dollarInit_only lW) (dollarInit (swap "_tpl" "other" lW)) :=
  bad (dollarInit_only lW), (ob 2, ob 0, ob 2), { tape := [ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1)] }

end PyLean.TextLibs.Lg
