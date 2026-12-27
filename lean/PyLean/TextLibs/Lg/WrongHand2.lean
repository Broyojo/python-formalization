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

/-- `StreamHandler.__init__`: `stream` is not set -/
theorem lgStreamHandler___init___wrong1 : Refuted (streamInit_only lW) (streamInit (skip "stream" lW)) :=
  bad (streamInit_only lW), (ob 2, some (ob 1)), { tape := [ok (ob 4), ok (ob 5)] }

/-- `StreamHandler.__init__`: without `Handler.__init__(_)`, as if it gave None, no or 0 -/
theorem lgStreamHandler___init___wrong2 : Refuted (streamInit_only lW) (streamInit (skip "Handler.__init__(_)" lW)) :=
  bad (streamInit_only lW), (ob 4, some (none_)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.__init__`: `other` is set in place of `stream` -/
theorem lgStreamHandler___init___wrong3 : Refuted (streamInit_only lW) (streamInit (swap "stream" "other" lW)) :=
  bad (streamInit_only lW), (ob 2, some (ob 1)), { tape := [ok (ob 4), ok (ob 5)] }

/-- `StreamHandler.__init__`: None is not known as None -/
theorem lgStreamHandler___init___wrong4 : Refuted (streamInit_only lW) (streamInit (noNone lW)) :=
  bad (streamInit_only lW), (ob 0, some (none_)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.flush`: the answer of `hasattr(_, 'flush')` the other way round -/
theorem lgStreamHandler_flush_wrong1 : Refuted (streamFlush_only lW) (streamFlush (deny "hasattr(_, 'flush')" lW)) :=
  bad (streamFlush_only lW), (ob 1), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), yes, ok (ob 1), no, ok (ob 2)] }

/-- `StreamHandler.flush`: `_.close()` in place of `_.flush()` -/
theorem lgStreamHandler_flush_wrong2 : Refuted (streamFlush_only lW) (streamFlush (swap "_.flush()" "_.close()" lW)) :=
  bad (streamFlush_only lW), (ob 5), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), yes, ok (ob 4), yes, ok (ob 0), ok (ob 3), ok (ob 3)] }

/-- `StreamHandler.flush`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgStreamHandler_flush_wrong3 : Refuted (streamFlush_only lW) (streamFlush (skip "_.__enter__()" lW)) :=
  bad (streamFlush_only lW), (ob 5), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `StreamHandler.flush`: `stream` in place of `lock` -/
theorem lgStreamHandler_flush_wrong4 : Refuted (streamFlush_only lW) (streamFlush (swap "lock" "stream" lW)) :=
  bad (streamFlush_only lW), (ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.emit`: `_.close()` in place of `_.flush()` -/
theorem lgStreamHandler_emit_wrong1 : Refuted (streamEmit_only lW) (streamEmit (swap "_.flush()" "_.close()" lW)) :=
  bad (streamEmit_only lW), (ob 5, ob 0), { tape := [ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 3)] }

/-- `StreamHandler.emit`: the arguments of `_.format(_)` the other way round -/
theorem lgStreamHandler_emit_wrong2 : Refuted (streamEmit_only lW) (streamEmit (turn "_.format(_)" lW)) :=
  bad (streamEmit_only lW), (ob 1, ob 4), { tape := [{ raise := some (errV "RecursionError" 1) }] }

/-- `StreamHandler.emit`: without `_.format(_)`, as if it gave None, no or 0 -/
theorem lgStreamHandler_emit_wrong3 : Refuted (streamEmit_only lW) (streamEmit (skip "_.format(_)" lW)) :=
  bad (streamEmit_only lW), (ob 1, ob 4), { tape := [{ raise := some (errV "RecursionError" 1) }] }

/-- `StreamHandler.emit`: an exception of the class RecursionError is not caught by its clause -/
theorem lgStreamHandler_emit_wrong4 : Refuted (streamEmit_only lW) (streamEmit (lose "RecursionError" lW)) :=
  bad (streamEmit_only lW), (ob 1, ob 4), { tape := [{ raise := some (errV "RecursionError" 1) }] }

/-- `StreamHandler.setStream` is not `setStreamNew`. -/
theorem lgStreamHandler_setStream_wrong1 : Refuted (setStream_only lW) (setStreamNew lW) :=
  bad (setStream_only lW), (ob 4, ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 5)] }

/-- `StreamHandler.setStream`: `_.close()` in place of `_.flush()` -/
theorem lgStreamHandler_setStream_wrong2 : Refuted (setStream_only lW) (setStream (swap "_.flush()" "_.close()" lW)) :=
  bad (setStream_only lW), (ob 2, ob 2), { tape := [ok (ob 3), ok (ob 3), ok (ob 5), ok (ob 5), { raise := some (errV "OSError" 0) }, ok (ob 3)] }

/-- `StreamHandler.setStream`: `stream` is not set -/
theorem lgStreamHandler_setStream_wrong3 : Refuted (setStream_only lW) (setStream (skip "stream" lW)) :=
  bad (setStream_only lW), (ob 4, ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 5)] }

/-- `StreamHandler.setStream`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lgStreamHandler_setStream_wrong4 : Refuted (setStream_only lW) (setStream (skip "_.__enter__()" lW)) :=
  bad (setStream_only lW), (ob 2, ob 2), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.__repr__` is not `handlerRepr`. -/
theorem lgStreamHandler___repr___wrong1 : Refuted (streamRepr_only lW) (handlerRepr lW) :=
  bad (streamRepr_only lW), (ob 1), { tape := [ok (ob 4), ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.__repr__`: the arguments of `_ += _` the other way round -/
theorem lgStreamHandler___repr___wrong2 : Refuted (streamRepr_only lW) (streamRepr (turn "_ += _" lW)) :=
  bad (streamRepr_only lW), (ob 1), { tape := [ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 3), ok (ob 3), yes, { raise := some (errV "OSError" 1) }] }

/-- `StreamHandler.__repr__`: without `getLevelName(_)`, as if it gave None, no or 0 -/
theorem lgStreamHandler___repr___wrong3 : Refuted (streamRepr_only lW) (streamRepr (skip "getLevelName(_)" lW)) :=
  bad (streamRepr_only lW), (ob 3), { tape := [ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `StreamHandler.__repr__`: `stream` in place of `level` -/
theorem lgStreamHandler___repr___wrong4 : Refuted (streamRepr_only lW) (streamRepr (swap "level" "stream" lW)) :=
  bad (streamRepr_only lW), (ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `FileHandler.__init__` is not `fileFirst`. -/
theorem lgFileHandler___init___wrong1 : Refuted (fileInit_only lW) (fileFirst lW) :=
  bad (fileInit_only lW), (ob 4, ⟨ob 1, some (ob 1), some (none_), some ((.at 1 [1])), some (none_)⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `FileHandler.__init__`: the answer of `_ in _` the other way round -/
theorem lgFileHandler___init___wrong2 : Refuted (fileInit_only lW) (fileInit (deny "_ in _" lW)) :=
  bad (fileInit_only lW), (ob 5, ⟨ob 1, none, some (none_), some ((.at 1 [0])), some (ob 3)⟩), { tape := [ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `FileHandler.__init__`: `os.path.realpath(_)` in place of `os.path.abspath(_)` -/
theorem lgFileHandler___init___wrong3 : Refuted (fileInit_only lW) (fileInit (swap "os.path.abspath(_)" "os.path.realpath(_)" lW)) :=
  bad (fileInit_only lW), (ob 1, ⟨ob 2, some (ob 1), some (none_), none, some (none_)⟩), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `FileHandler.__init__`: `baseFilename` is not set -/
theorem lgFileHandler___init___wrong4 : Refuted (fileInit_only lW) (fileInit (skip "baseFilename" lW)) :=
  bad (fileInit_only lW), (ob 1, ⟨ob 3, some (ob 1), some (none_), some (ob 1), some (none_)⟩), { tape := [ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `FileHandler.close` is not `fileNoFinally`. -/
theorem lgFileHandler_close_wrong1 : Refuted (fileClose_only lW) (fileNoFinally lW) :=
  bad (fileClose_only lW), (ob 4), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "OSError" 2) }, ok (ob 1), ok (ob 4)] }

/-- `FileHandler.close`: the answer of `hasattr(_, 'close')` the other way round -/
theorem lgFileHandler_close_wrong2 : Refuted (fileClose_only lW) (fileClose (deny "hasattr(_, 'close')" lW)) :=
  bad (fileClose_only lW), (ob 5), { tape := [ok (ob 3), ok (ob 5), ok (ob 1), yes, ok (ob 2), ok (ob 1), ok (ob 1), no, ok (ob 0), ok (ob 4)] }

/-- `FileHandler.close`: `StreamHandler.flush(_)` in place of `StreamHandler.close(_)` -/
theorem lgFileHandler_close_wrong3 : Refuted (fileClose_only lW) (fileClose (swap "StreamHandler.close(_)" "StreamHandler.flush(_)" lW)) :=
  bad (fileClose_only lW), (ob 4), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "OSError" 2) }, ok (ob 1), ok (ob 4)] }

/-- `FileHandler.close`: `stream` is not set -/
theorem lgFileHandler_close_wrong4 : Refuted (fileClose_only lW) (fileClose (skip "stream" lW)) :=
  bad (fileClose_only lW), (ob 1), { tape := [ok (ob 0), ok (ob 3), ok (ob 3), yes, ok (ob 2), ok (ob 0), { raise := some (errV "OSError" 1) }, ok (ob 3), ok (ob 4)] }

/-- `FileHandler._open`: the arguments of `_(_, _, encoding=_, errors=_)` the other way round -/
theorem lgFileHandler__open_wrong1 : Refuted (fileOpen_only lW) (fileOpen (turn "_(_, _, encoding=_, errors=_)" lW)) :=
  bad (fileOpen_only lW), (ob 0), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `FileHandler._open`: without `_(_, _, encoding=_, errors=_)`, as if it gave None, no or 0 -/
theorem lgFileHandler__open_wrong2 : Refuted (fileOpen_only lW) (fileOpen (skip "_(_, _, encoding=_, errors=_)" lW)) :=
  bad (fileOpen_only lW), (ob 0), { tape := [ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `FileHandler._open`: `baseFilename` in place of `_builtin_open` -/
theorem lgFileHandler__open_wrong3 : Refuted (fileOpen_only lW) (fileOpen (swap "_builtin_open" "baseFilename" lW)) :=
  bad (fileOpen_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `FileHandler._open`: the attribute `other` in place of `_builtin_open` -/
theorem lgFileHandler__open_wrong4 : Refuted (fileOpen_only lW) (fileOpen (swap "_builtin_open" "other" lW)) :=
  bad (fileOpen_only lW), (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `FileHandler.emit` is not `fileReopen`. -/
theorem lgFileHandler_emit_wrong1 : Refuted (fileEmit_only lW) (fileReopen lW) :=
  bad (fileEmit_only lW), (ob 2, ob 0), { tape := [ok (none_), { raise := some (errV "OSError" 0) }] }

/-- `FileHandler.emit`: the answer of `_ != _` the other way round -/
theorem lgFileHandler_emit_wrong2 : Refuted (fileEmit_only lW) (fileEmit (deny "_ != _" lW)) :=
  bad (fileEmit_only lW), (ob 0, ob 1), { tape := [ok (none_), ok (ob 3), no, { raise := some (errV "OSError" 1) }] }

/-- `FileHandler.emit`: `_ == _` in place of `_ != _` -/
theorem lgFileHandler_emit_wrong3 : Refuted (fileEmit_only lW) (fileEmit (swap "_ != _" "_ == _" lW)) :=
  bad (fileEmit_only lW), (ob 4, ob 0), { tape := [ok (none_), ok (ob 3), { raise := some (errV "OSError" 0) }] }

/-- `FileHandler.emit`: `stream` is not set -/
theorem lgFileHandler_emit_wrong4 : Refuted (fileEmit_only lW) (fileEmit (skip "stream" lW)) :=
  bad (fileEmit_only lW), (ob 5, ob 4), { tape := [ok (none_), ok (ob 2), yes, ok (ob 5), ok (ob 1), ok (none_)] }

/-- `FileHandler.__repr__` is not `streamRepr`. -/
theorem lgFileHandler___repr___wrong1 : Refuted (fileRepr_only lW) (streamRepr lW) :=
  bad (fileRepr_only lW), (ob 0), { tape := [ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `FileHandler.__repr__`: without `getLevelName(_)`, as if it gave None, no or 0 -/
theorem lgFileHandler___repr___wrong2 : Refuted (fileRepr_only lW) (fileRepr (skip "getLevelName(_)" lW)) :=
  bad (fileRepr_only lW), (ob 5), { tape := [ok (ob 1), { raise := some (errV "OSError" 1) }] }

/-- `FileHandler.__repr__`: `__class__` in place of `level` -/
theorem lgFileHandler___repr___wrong3 : Refuted (fileRepr_only lW) (fileRepr (swap "level" "__class__" lW)) :=
  bad (fileRepr_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `FileHandler.__repr__`: the attribute `other` in place of `level` -/
theorem lgFileHandler___repr___wrong4 : Refuted (fileRepr_only lW) (fileRepr (swap "level" "other" lW)) :=
  bad (fileRepr_only lW), (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `_StderrHandler.__init__` is not `streamInit`. -/
theorem lg_StderrHandler___init___wrong1 : Refuted (stderrInit_only lW) (streamInit lW) :=
  bad (stderrInit_only lW), (ob 1, some (.int 30)), { tape := [ok (ob 2)] }

/-- `_StderrHandler.__init__`: the arguments of `Handler.__init__(_, _)` the other way round -/
theorem lg_StderrHandler___init___wrong2 : Refuted (stderrInit_only lW) (stderrInit (turn "Handler.__init__(_, _)" lW)) :=
  bad (stderrInit_only lW), (ob 1, some (.int 30)), { tape := [ok (ob 2)] }

/-- `_StderrHandler.__init__`: without `Handler.__init__(_, _)`, as if it gave None, no or 0 -/
theorem lg_StderrHandler___init___wrong3 : Refuted (stderrInit_only lW) (stderrInit (skip "Handler.__init__(_, _)" lW)) :=
  bad (stderrInit_only lW), (ob 1, some (.int 30)), { tape := [ok (ob 2)] }

/-- `_StderrHandler.__init__`: 1 in place of 0 -/
theorem lg_StderrHandler___init___wrong4 : Refuted (stderrInit_only lW) (stderrInit (int' 0 1 lW)) :=
  bad (stderrInit_only lW), (ob 3, none), { tape := [ok (ob 2)] }

/-- `_StderrHandler.stream`: without `sys.stderr`, as if it gave None, no or 0 -/
theorem lg_StderrHandler_stream_wrong1 : Refuted (stderrStream_only lW) (stderrStream (skip "sys.stderr" lW)) :=
  bad (stderrStream_only lW), (ob 2), { tape := [ok (none_)] }

/-- `_StderrHandler.stream`: all of it twice -/
theorem lg_StderrHandler_stream_wrong2 : Refuted (stderrStream_only lW) (fun a => again (stderrStream lW a)) :=
  bad (stderrStream_only lW), (ob 2), { tape := [ok (none_)] }

/-- `_StderrHandler.stream`: None in place of the value -/
theorem lg_StderrHandler_stream_wrong3 : Refuted (stderrStream_only lW) (fun a => forget (stderrStream lW a)) :=
  bad (stderrStream_only lW), (ob 1), { tape := [ok (ob 4)] }

/-- `_StderrHandler.stream`: a value in place of each exception -/
theorem lg_StderrHandler_stream_wrong4 : Refuted (stderrStream_only lW) (fun a => mute none_ (stderrStream lW a)) :=
  bad (stderrStream_only lW), (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Manager.disable:1363`: the attribute `other` in place of `_disable` -/
theorem lgManager_disable_1363_wrong1 : Refuted (getAttr_only lW "_disable") (getAttr (swap "_disable" "other" lW) "_disable") :=
  bad (getAttr_only lW "_disable"), (ob 1), { tape := [ok (ob 5)] }

/-- `Manager.disable:1363`: all of it twice -/
theorem lgManager_disable_1363_wrong2 : Refuted (getAttr_only lW "_disable") (fun a => again (getAttr lW "_disable" a)) :=
  bad (getAttr_only lW "_disable"), (ob 1), { tape := [ok (ob 5)] }

/-- `Manager.disable:1363`: None in place of the value -/
theorem lgManager_disable_1363_wrong3 : Refuted (getAttr_only lW "_disable") (fun a => forget (getAttr lW "_disable" a)) :=
  bad (getAttr_only lW "_disable"), (ob 1), { tape := [ok (ob 5)] }

/-- `Manager.disable:1363`: a value in place of each exception -/
theorem lgManager_disable_1363_wrong4 : Refuted (getAttr_only lW "_disable") (fun a => mute none_ (getAttr lW "_disable" a)) :=
  bad (getAttr_only lW "_disable"), (ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Manager.setLogRecordFactory`: `logRecordFactory` is not set -/
theorem lgManager_setLogRecordFactory_wrong1 : Refuted (setAttr_only lW "logRecordFactory") (setAttr_ (skip "logRecordFactory" lW) "logRecordFactory") :=
  bad (setAttr_only lW "logRecordFactory"), (ob 3, ob 4), { tape := [ok (ob 2)] }

/-- `Manager.setLogRecordFactory`: `other` is set in place of `logRecordFactory` -/
theorem lgManager_setLogRecordFactory_wrong2 : Refuted (setAttr_only lW "logRecordFactory") (setAttr_ (swap "logRecordFactory" "other" lW) "logRecordFactory") :=
  bad (setAttr_only lW "logRecordFactory"), (ob 3, ob 4), { tape := [ok (ob 2)] }

/-- `Manager.setLogRecordFactory`: all of it twice -/
theorem lgManager_setLogRecordFactory_wrong3 : Refuted (setAttr_only lW "logRecordFactory") (fun a => again (setAttr_ lW "logRecordFactory" a)) :=
  bad (setAttr_only lW "logRecordFactory"), (ob 3, ob 4), { tape := [ok (ob 2)] }

/-- `Manager.setLogRecordFactory`: a value in place of each exception -/
theorem lgManager_setLogRecordFactory_wrong4 : Refuted (setAttr_only lW "logRecordFactory") (fun a => mute () (setAttr_ lW "logRecordFactory" a)) :=
  bad (setAttr_only lW "logRecordFactory"), (ob 5, ob 2), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `shutdown` is not `shutTidy`. -/
theorem lgshutdown_wrong1 : Refuted (shutdown_only lW 200) (shutTidy lW 200) :=
  bad (shutdown_only lW 200), (some (ob 1)), { tape := [ok (ob 5), ok (ob 1), ok (ob 2), { o := ob 4, stop := false }, ok (ob 1), yes, { raise := some (errV "ValueError" 2) }, ok (ob 0), { stop := true }] }

/-- `shutdown`: `_.release()` in place of `_.acquire()` -/
theorem lgshutdown_wrong2 : Refuted (shutdown_only lW 200) (shutdown (swap "_.acquire()" "_.release()" lW) 200) :=
  bad (shutdown_only lW 200), (some (ob 1)), { tape := [ok (ob 5), ok (ob 1), ok (ob 2), { o := ob 4, stop := false }, ok (ob 1), yes, { raise := some (errV "ValueError" 2) }, ok (ob 0), { stop := true }] }

/-- `shutdown`: without `_[:]`, as if it gave None, no or 0 -/
theorem lgshutdown_wrong3 : Refuted (shutdown_only lW 200) (shutdown (skip "_[:]" lW) 200) :=
  bad (shutdown_only lW 200), (some (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `shutdown`: an exception of the class ValueError is not caught by its clause -/
theorem lgshutdown_wrong4 : Refuted (shutdown_only lW 200) (shutdown (lose "ValueError" lW) 200) :=
  bad (shutdown_only lW 200), (some (ob 1)), { tape := [ok (ob 5), ok (ob 1), ok (ob 2), { o := ob 4, stop := false }, ok (ob 1), yes, { raise := some (errV "ValueError" 2) }, ok (ob 0), { stop := true }] }

/-- `NullHandler.handle` is not `nullTrue`. -/
theorem lgNullHandler_handle_wrong1 : Refuted (nullDo_only lW) (nullTrue lW) :=
  bad (nullDo_only lW), (ob 5, ob 0), { tape := [] }

/-- `NullHandler.handle` is not `handlerHandle`. -/
theorem lgNullHandler_handle_wrong2 : Refuted (nullDo_only lW) (handlerHandle lW) :=
  bad (nullDo_only lW), (ob 5, ob 0), { tape := [] }

/-- `NullHandler.emit` is not `nullTrue`. -/
theorem lgNullHandler_emit_wrong1 : Refuted (nullDo_only lW) (nullTrue lW) :=
  bad (nullDo_only lW), (ob 4, ob 3), { tape := [] }

/-- `NullHandler.createLock` is not `createLock`. -/
theorem lgNullHandler_createLock_wrong1 : Refuted (nullLock_only lW) (createLock lW) :=
  bad (nullLock_only lW), (ob 5), { tape := [ok (ob 3)] }

/-- `NullHandler.createLock`: `lock` is not set -/
theorem lgNullHandler_createLock_wrong2 : Refuted (nullLock_only lW) (nullLock (skip "lock" lW)) :=
  bad (nullLock_only lW), (ob 5), { tape := [ok (ob 3)] }

/-- `NullHandler.createLock`: `other` is set in place of `lock` -/
theorem lgNullHandler_createLock_wrong3 : Refuted (nullLock_only lW) (nullLock (swap "lock" "other" lW)) :=
  bad (nullLock_only lW), (ob 5), { tape := [ok (ob 3)] }

/-- `NullHandler.createLock`: None is not known as None -/
theorem lgNullHandler_createLock_wrong4 : Refuted (nullLock_only lW) (nullLock (noNone lW)) :=
  bad (nullLock_only lW), (ob 5), { tape := [ok (ob 3)] }

/-- `NullHandler._at_fork_reinit` is not `forkReinit`. -/
theorem lgNullHandler__at_fork_reinit_wrong1 : Refuted (nullFork_only (U := St) (O := V)) (forkReinit lW) :=
  bad (nullFork_only (U := St) (O := V)), (ob 1), { tape := [] }

end PyLean.TextLibs.Lg
