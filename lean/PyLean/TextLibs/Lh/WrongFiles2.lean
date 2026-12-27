import PyLean.TextLibs.Lh.WrongDefs
import PyLean.TextLibs.Lh.FilesSpec
import PyLean.TextLibs.Lh.NetSpec
import PyLean.TextLibs.Lh.QueueSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/handlers.py that it is named after. -/

namespace PyLean.TextLibs.Lh
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `TimedRotatingFileHandler.__init__`: each truth is taken for its opposite -/
theorem lhTimedRotatingFileHandler___init___wrong1 : Refuted (timedInit_only hW) (timedInit (denyAll hW)) :=
  bad (timedInit_only hW), (ob 3, ⟨ob 4, some none_, some none_, some none_, none, some none_, some none_, some (ob 1), some none_⟩), { tape := [ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 3), no, ok (ob 4), no, ok (ob 3), no, ok (ob 0), no, ok (ob 0), no, ok (ob 3), ok (ob 3), no, ok (ob 2), ok (ob 3)] }

/-- `TimedRotatingFileHandler.__init__`: None is not known as None -/
theorem lhTimedRotatingFileHandler___init___wrong2 : Refuted (timedInit_only hW) (timedInit (noNone hW)) :=
  bad (timedInit_only hW), (ob 1, ⟨ob 5, some (ob 3), some none_, some (ob 2), none, some (ob 0), some none_, some none_, some (ob 5)⟩), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `TimedRotatingFileHandler.__init__`: without `os.path.exists(_)`, as if it gave None, no or 0 -/
theorem lhTimedRotatingFileHandler___init___wrong3 : Refuted (timedInit_only hW) (timedInit (skip "os.path.exists(_)" hW)) :=
  bad (timedInit_only hW), (ob 3, ⟨ob 2, some none_, none, none, some none_, some none_, some (ob 4), some none_, some none_⟩), { tape := [ok (ob 0), ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 2), ok (ob 5), yes, ok (ob 1), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 5), no, ok (ob 3), ok (ob 1), ok (ob 1), ok (ob 3)] }

/-- `TimedRotatingFileHandler.__init__`: `dayOfWeek` is not set -/
theorem lhTimedRotatingFileHandler___init___wrong4 : Refuted (timedInit_only hW) (timedInit (skip "dayOfWeek" hW)) :=
  bad (timedInit_only hW), (ob 1, ⟨ob 4, some (ob 2), none, some none_, some (ob 3), some none_, some (ob 3), some none_, some none_⟩), { tape := [ok (ob 0), ok (ob 3), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 3), ok (ob 4), no, ok (ob 0), no, ok (ob 5), no, ok (ob 1), no, ok (ob 0), no, ok (ob 1), ok (ob 0), yes, ok (ob 0), ok (ob 2), is 2, ok (ob 0), ok (ob 0), no, ok (ob 5), ok (ob 3), no, ok (ob 4), ok (ob 1), ok (ob 4), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `TimedRotatingFileHandler.computeRollover` is not `computePlain`. -/
theorem lhTimedRotatingFileHandler_computeRollover_wrong1 : Refuted (compute_only hW) (computePlain hW) :=
  bad (compute_only hW), (ob 4, ob 4), { tape := [ok (ob 0), ok (ob 0), ok (ob 3), yes, ok (ob 4), yes, ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 1), {}, ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 0), ok (ob 5), no, ok (ob 3), ok (ob 3), ok (ob 0), no, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 2), yes] }

/-- `TimedRotatingFileHandler.computeRollover`: `_ < _` in place of `_ <= _` -/
theorem lhTimedRotatingFileHandler_computeRollover_wrong2 : Refuted (compute_only hW) (computeRollover (swap "_ <= _" "_ < _" hW)) :=
  bad (compute_only hW), (ob 0, ob 2), { tape := [ok (ob 3), ok (ob 1), ok (ob 3), yes, ok (ob 5), yes, ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 0), {}, ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `TimedRotatingFileHandler.computeRollover`: None is not known as None -/
theorem lhTimedRotatingFileHandler_computeRollover_wrong3 : Refuted (compute_only hW) (computeRollover (noNone hW)) :=
  bad (compute_only hW), (ob 2, ob 0), { tape := [ok (ob 1), ok (ob 3), ok (ob 5), yes, ok (ob 1), yes, ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 0), {}, ok (ob 2), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `TimedRotatingFileHandler.computeRollover`: without `_ % _`, as if it gave None, no or 0 -/
theorem lhTimedRotatingFileHandler_computeRollover_wrong4 : Refuted (compute_only hW) (computeRollover (skip "_ % _" hW)) :=
  bad (compute_only hW), (ob 1, ob 0), { tape := [ok (ob 5), ok (ob 5), ok (ob 5), yes, ok (ob 0), yes, ok (ob 1), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 4), {}, ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 2), yes, ok (ob 3), ok (ob 1), ok (ob 0), ok (ob 3), ok (ob 4), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `TimedRotatingFileHandler.shouldRollover`: each truth is taken for its opposite -/
theorem lhTimedRotatingFileHandler_shouldRollover_wrong1 : Refuted (timedShould_only hW) (timedShould (denyAll hW)) :=
  bad (timedShould_only hW), (ob 3, ob 4), { tape := [ok (ob 1), ok (ob 5), ok (ob 0), yes, ok (ob 2), ok (ob 0), no] }

/-- `TimedRotatingFileHandler.shouldRollover`: without `time.time()`, as if it gave None, no or 0 -/
theorem lhTimedRotatingFileHandler_shouldRollover_wrong2 : Refuted (timedShould_only hW) (timedShould (skip "time.time()" hW)) :=
  bad (timedShould_only hW), (ob 3, ob 3), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `TimedRotatingFileHandler.shouldRollover`: `rolloverAt` is not set -/
theorem lhTimedRotatingFileHandler_shouldRollover_wrong3 : Refuted (timedShould_only hW) (timedShould (skip "rolloverAt" hW)) :=
  bad (timedShould_only hW), (ob 3, ob 1), { tape := [ok (ob 5), ok (ob 5), ok (ob 1), yes, ok (ob 1), ok (ob 4), yes, ok (ob 2), ok (ob 2), no, ok (ob 5), ok (ob 0)] }

/-- `TimedRotatingFileHandler.shouldRollover`: the attribute `rolloverAt` has another name -/
theorem lhTimedRotatingFileHandler_shouldRollover_wrong4 : Refuted (timedShould_only hW) (timedShould (swap "rolloverAt" "other" hW)) :=
  bad (timedShould_only hW), (ob 1, ob 1), { tape := [ok (ob 5), ok (ob 0), { raise := some (errV "ValueError" 2) }] }

/-- `TimedRotatingFileHandler.getFilesToDelete` is not `deleteNewest`. -/
theorem lhTimedRotatingFileHandler_getFilesToDelete_wrong1 : Refuted (filesToDelete_only hW fuel) (deleteNewest hW fuel) :=
  bad (filesToDelete_only hW fuel), (ob 2), { tape := [ok (ob 2), ok (tupV [(ob 3), (ob 0)]), ok (ob 0), ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `TimedRotatingFileHandler.getFilesToDelete`: the opposite of what `_ < _` says -/
theorem lhTimedRotatingFileHandler_getFilesToDelete_wrong2 : Refuted (filesToDelete_only hW fuel) (filesToDelete (deny "_ < _" hW) fuel) :=
  bad (filesToDelete_only hW fuel), (ob 1), { tape := [ok (ob 1), ok (tupV [(ob 4), (ob 0)]), ok (ob 1), ok (ob 1), ok (ob 3), {}, ok (ob 5), yes] }

/-- `TimedRotatingFileHandler.getFilesToDelete`: None is not known as None -/
theorem lhTimedRotatingFileHandler_getFilesToDelete_wrong3 : Refuted (filesToDelete_only hW fuel) (filesToDelete (noNone hW) fuel) :=
  bad (filesToDelete_only hW fuel), (ob 5), { tape := [ok (ob 1), ok (tupV [(ob 1), (ob 0)]), ok (ob 1), {}, { raise := some (errV "OSError" 1) }] }

/-- `TimedRotatingFileHandler.getFilesToDelete`: without `_[_]`, as if it gave None, no or 0 -/
theorem lhTimedRotatingFileHandler_getFilesToDelete_wrong4 : Refuted (filesToDelete_only hW fuel) (filesToDelete (skip "_[_]" hW) fuel) :=
  bad (filesToDelete_only hW fuel), (ob 2), { tape := [ok (ob 1), ok (tupV [(ob 1), (ob 4)]), ok (ob 5), ok (ob 5), ok (ob 4), { stop := false, o := ob 5 }, ok (ob 4), ok (ob 2), yes, ok (ob 1), ok (ob 3), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `TimedRotatingFileHandler.doRollover` is not `timedOver`. -/
theorem lhTimedRotatingFileHandler_doRollover_wrong1 : Refuted (timedRollover_only hW fuel) (timedOver hW fuel) :=
  bad (timedRollover_only hW fuel), (ob 5), { tape := [ok (ob 2), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 0), ok (ob 1), yes, ok (ob 5), ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 1), yes] }

/-- `TimedRotatingFileHandler.doRollover`: the opposite of what `_ > _` says -/
theorem lhTimedRotatingFileHandler_doRollover_wrong2 : Refuted (timedRollover_only hW fuel) (timedRollover (deny "_ > _" hW) fuel) :=
  bad (timedRollover_only hW fuel), (ob 3), { tape := [ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 5), yes, ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 5), ok (ob 5), ok (ob 3), ok (.at 1 [0]), ok (ob 4), no, ok (ob 2), ok (ob 3), ok (ob 0), no, ok (ob 1), yes] }

/-- `TimedRotatingFileHandler.doRollover`: None is not known as None -/
theorem lhTimedRotatingFileHandler_doRollover_wrong3 : Refuted (timedRollover_only hW fuel) (timedRollover (noNone hW) fuel) :=
  bad (timedRollover_only hW fuel), (ob 2), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 5), yes, ok (ob 1), ok (ob 2), ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 4), ok (.at 1 [0]), ok (ob 3), yes, ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 0), no, ok (ob 5), yes] }

/-- `TimedRotatingFileHandler.doRollover`: without `_.getFilesToDelete()`, as if it gave None, no or 0 -/
theorem lhTimedRotatingFileHandler_doRollover_wrong4 : Refuted (timedRollover_only hW fuel) (timedRollover (skip "_.getFilesToDelete()" hW) fuel) :=
  bad (timedRollover_only hW fuel), (ob 0), { tape := [ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 1), yes, ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 3), ok (ob 5), ok (.at 1 [0]), ok (ob 5), no, ok (ob 1), ok (ob 2), ok (ob 5), yes, ok (ob 5), ok (ob 2), {}, ok (ob 3), yes] }

/-- `WatchedFileHandler.__init__`: the opposite of what `_ in _` says -/
theorem lhWatchedFileHandler___init___wrong1 : Refuted (watchedInit_only hW) (watchedInit (deny "_ in _" hW)) :=
  bad (watchedInit_only hW), (ob 5, ⟨ob 0, none, some (ob 5), some none_, some (ob 1)⟩), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `WatchedFileHandler.__init__`: None is not known as None -/
theorem lhWatchedFileHandler___init___wrong2 : Refuted (watchedInit_only hW) (watchedInit (noNone hW)) :=
  bad (watchedInit_only hW), (ob 5, ⟨ob 5, none, none, some (ob 1), some none_⟩), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `WatchedFileHandler.__init__`: without `_._statstream()`, as if it gave None, no or 0 -/
theorem lhWatchedFileHandler___init___wrong3 : Refuted (watchedInit_only hW) (watchedInit (skip "_._statstream()" hW)) :=
  bad (watchedInit_only hW), (ob 2, ⟨ob 0, some (tx "wb"), some none_, some none_, some none_⟩), { tape := [ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 3)] }

/-- `WatchedFileHandler.__init__`: `ino` is not set -/
theorem lhWatchedFileHandler___init___wrong4 : Refuted (watchedInit_only hW) (watchedInit (skip "ino" hW)) :=
  bad (watchedInit_only hW), (ob 0, ⟨ob 0, some (tx "wb"), some none_, some (ob 3), some none_⟩), { tape := [ok (ob 5), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `WatchedFileHandler._statstream`: None is not known as None -/
theorem lhWatchedFileHandler__statstream_wrong1 : Refuted (statStream_only hW) (statStream (noNone hW)) :=
  bad (statStream_only hW), (ob 3), { tape := [{}] }

/-- `WatchedFileHandler._statstream`: without `os.fstat(_)`, as if it gave None, no or 0 -/
theorem lhWatchedFileHandler__statstream_wrong2 : Refuted (statStream_only hW) (statStream (skip "os.fstat(_)" hW)) :=
  bad (statStream_only hW), (ob 3), { tape := [ok (ob 3), ok (ob 1), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `WatchedFileHandler._statstream`: `ino` is not set -/
theorem lhWatchedFileHandler__statstream_wrong3 : Refuted (statStream_only hW) (statStream (skip "ino" hW)) :=
  bad (statStream_only hW), (ob 4), { tape := [ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 4)] }

/-- `WatchedFileHandler._statstream`: the attribute `ino` has another name -/
theorem lhWatchedFileHandler__statstream_wrong4 : Refuted (statStream_only hW) (statStream (swap "ino" "other" hW)) :=
  bad (statStream_only hW), (ob 4), { tape := [ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 4)] }

/-- `WatchedFileHandler.reopenIfNeeded` is not `reopenAlways`. -/
theorem lhWatchedFileHandler_reopenIfNeeded_wrong1 : Refuted (reopen_only hW) (reopenAlways hW) :=
  bad (reopen_only hW), (ob 4), { tape := [ok (ob 5), { raise := some (errV "ValueError" 2) }] }

/-- `WatchedFileHandler.reopenIfNeeded`: the opposite of what `_ != _` says -/
theorem lhWatchedFileHandler_reopenIfNeeded_wrong2 : Refuted (reopen_only hW) (reopenIfNeeded (deny "_ != _" hW)) :=
  bad (reopen_only hW), (ob 4), { tape := [ok (ob 5), ok (ob 1), ok (ob 4), ok (ob 2), ok (ob 1), yes, { raise := some (errV "FileNotFoundError" 1) }] }

/-- `WatchedFileHandler.reopenIfNeeded`: None is not known as None -/
theorem lhWatchedFileHandler_reopenIfNeeded_wrong3 : Refuted (reopen_only hW) (reopenIfNeeded (noNone hW)) :=
  bad (reopen_only hW), (ob 0), { tape := [{}] }

/-- `WatchedFileHandler.reopenIfNeeded`: without `_.close()`, as if it gave None, no or 0 -/
theorem lhWatchedFileHandler_reopenIfNeeded_wrong4 : Refuted (reopen_only hW) (reopenIfNeeded (skip "_.close()" hW)) :=
  bad (reopen_only hW), (ob 5), { tape := [ok (ob 4), { raise := some (errV "FileNotFoundError" 0) }, ok (ob 0), ok (ob 3), ok (ob 3), { raise := some (errV "FileNotFoundError" 0) }] }

/-- `WatchedFileHandler.emit`: `except Exception` takes every exception -/
theorem lhWatchedFileHandler_emit_wrong1 : Refuted (watchedEmit_only hW) (watchedEmit (grab "Exception" hW)) :=
  bad (watchedEmit_only hW), (ob 4, ob 0), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `WatchedFileHandler.emit`: without `_.handleError(_)`, as if it gave None, no or 0 -/
theorem lhWatchedFileHandler_emit_wrong2 : Refuted (watchedEmit_only hW) (watchedEmit (skip "_.handleError(_)" hW)) :=
  bad (watchedEmit_only hW), (ob 3, ob 0), { tape := [{ raise := some (errV "OSError" 1) }, ok (ob 4)] }

/-- `WatchedFileHandler.emit`: the arguments of `_.handleError(_)` the other way round -/
theorem lhWatchedFileHandler_emit_wrong3 : Refuted (watchedEmit_only hW) (watchedEmit (turn "_.handleError(_)" hW)) :=
  bad (watchedEmit_only hW), (ob 3, ob 0), { tape := [{ raise := some (errV "OSError" 1) }, ok (ob 4)] }

/-- `WatchedFileHandler.emit`: all of it twice -/
theorem lhWatchedFileHandler_emit_wrong4 : Refuted (watchedEmit_only hW) (fun a => again (watchedEmit hW a)) :=
  bad (watchedEmit_only hW), (ob 0, ob 4), { tape := [ok (ob 3), ok (ob 3)] }
end PyLean.TextLibs.Lh
