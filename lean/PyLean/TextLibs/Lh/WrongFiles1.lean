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

/-- `BaseRotatingHandler.__init__`: None is not known as None -/
theorem lhBaseRotatingHandler___init___wrong1 : Refuted (rotBaseInit_only hW) (rotBaseInit (noNone hW)) :=
  bad (rotBaseInit_only hW), (ob 1, ⟨ob 2, ob 3, none, some none_, some none_⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `BaseRotatingHandler.__init__`: without `logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)`, as if it gave None, no or 0 -/
theorem lhBaseRotatingHandler___init___wrong2 : Refuted (rotBaseInit_only hW) (rotBaseInit (skip "logging.FileHandler.__init__(_, _, mode=_, encoding=_, delay=_, errors=_)" hW)) :=
  bad (rotBaseInit_only hW), (ob 1, ⟨ob 5, ob 0, some none_, some none_, some none_⟩), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `BaseRotatingHandler.__init__`: `errors` is not set -/
theorem lhBaseRotatingHandler___init___wrong3 : Refuted (rotBaseInit_only hW) (rotBaseInit (skip "errors" hW)) :=
  bad (rotBaseInit_only hW), (ob 2, ⟨ob 1, ob 0, some none_, some none_, some none_⟩), { tape := [ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 3)] }

/-- `BaseRotatingHandler.__init__`: the attribute `encoding` has another name -/
theorem lhBaseRotatingHandler___init___wrong4 : Refuted (rotBaseInit_only hW) (rotBaseInit (swap "encoding" "other" hW)) :=
  bad (rotBaseInit_only hW), (ob 4, ⟨ob 4, ob 4, some none_, some none_, none⟩), { tape := [ok (ob 5), ok (ob 0), { raise := some (errV "ValueError" 0) }] }

/-- `BaseRotatingHandler.emit` is not `emitAnyway`. -/
theorem lhBaseRotatingHandler_emit_wrong1 : Refuted (rotBaseEmit_only hW) (emitAnyway hW) :=
  bad (rotBaseEmit_only hW), (ob 4, ob 0), { tape := [{ raise := some (errV "ValueError" 0) }, ok (ob 5)] }

/-- `BaseRotatingHandler.emit`: each truth is taken for its opposite -/
theorem lhBaseRotatingHandler_emit_wrong2 : Refuted (rotBaseEmit_only hW) (rotBaseEmit (denyAll hW)) :=
  bad (rotBaseEmit_only hW), (ob 0, ob 5), { tape := [ok (ob 2), no, ok (ob 3)] }

/-- `BaseRotatingHandler.emit`: `except Exception` takes every exception -/
theorem lhBaseRotatingHandler_emit_wrong3 : Refuted (rotBaseEmit_only hW) (rotBaseEmit (grab "Exception" hW)) :=
  bad (rotBaseEmit_only hW), (ob 4, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `BaseRotatingHandler.emit`: without `_.doRollover()`, as if it gave None, no or 0 -/
theorem lhBaseRotatingHandler_emit_wrong4 : Refuted (rotBaseEmit_only hW) (rotBaseEmit (skip "_.doRollover()" hW)) :=
  bad (rotBaseEmit_only hW), (ob 2, ob 3), { tape := [ok (ob 3), yes, { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `BaseRotatingHandler.rotation_filename`: the opposite of what `callable(_)` says -/
theorem lhBaseRotatingHandler_rotation_filename_wrong1 : Refuted (rotationFilename_only hW) (rotationFilename (deny "callable(_)" hW)) :=
  bad (rotationFilename_only hW), (ob 3, ob 3), { tape := [ok (ob 1), no] }

/-- `BaseRotatingHandler.rotation_filename`: without `callable(_)`, as if it gave None, no or 0 -/
theorem lhBaseRotatingHandler_rotation_filename_wrong2 : Refuted (rotationFilename_only hW) (rotationFilename (skip "callable(_)" hW)) :=
  bad (rotationFilename_only hW), (ob 3, ob 3), { tape := [ok (ob 1), no] }

/-- `BaseRotatingHandler.rotation_filename`: the attribute `namer` has another name -/
theorem lhBaseRotatingHandler_rotation_filename_wrong3 : Refuted (rotationFilename_only hW) (rotationFilename (swap "namer" "other" hW)) :=
  bad (rotationFilename_only hW), (ob 2, ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `BaseRotatingHandler.rotation_filename`: the arguments of `_(_)` the other way round -/
theorem lhBaseRotatingHandler_rotation_filename_wrong4 : Refuted (rotationFilename_only hW) (rotationFilename (turn "_(_)" hW)) :=
  bad (rotationFilename_only hW), (ob 2, ob 3), { tape := [ok (ob 2), yes, ok (ob 2), ok (ob 2)] }

/-- `BaseRotatingHandler.rotate` is not `rotateBlind`. -/
theorem lhBaseRotatingHandler_rotate_wrong1 : Refuted (rotate_only hW) (rotateBlind hW) :=
  bad (rotate_only hW), (ob 1, ob 3, ob 0), { tape := [ok (ob 0), no, { raise := some (errV "OSError" 2) }] }

/-- `BaseRotatingHandler.rotate`: the opposite of what `callable(_)` says -/
theorem lhBaseRotatingHandler_rotate_wrong2 : Refuted (rotate_only hW) (rotate (deny "callable(_)" hW)) :=
  bad (rotate_only hW), (ob 1, ob 3, ob 0), { tape := [ok (ob 0), no, { raise := some (errV "OSError" 2) }] }

/-- `BaseRotatingHandler.rotate`: without `callable(_)`, as if it gave None, no or 0 -/
theorem lhBaseRotatingHandler_rotate_wrong3 : Refuted (rotate_only hW) (rotate (skip "callable(_)" hW)) :=
  bad (rotate_only hW), (ob 1, ob 2, ob 4), { tape := [ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `BaseRotatingHandler.rotate`: the attribute `rotator` has another name -/
theorem lhBaseRotatingHandler_rotate_wrong4 : Refuted (rotate_only hW) (rotate (swap "rotator" "other" hW)) :=
  bad (rotate_only hW), (ob 5, ob 2, ob 4), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `RotatingFileHandler.__init__`: the opposite of what `_ in _` says -/
theorem lhRotatingFileHandler___init___wrong1 : Refuted (sizeInit_only hW) (sizeInit (deny "_ in _" hW)) :=
  bad (sizeInit_only hW), (ob 5, ⟨ob 1, some (tx "a"), some (.int 0), some none_, some none_, some none_, some none_⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `RotatingFileHandler.__init__`: None is not known as None -/
theorem lhRotatingFileHandler___init___wrong2 : Refuted (sizeInit_only hW) (sizeInit (noNone hW)) :=
  bad (sizeInit_only hW), (ob 2, ⟨ob 5, some (tx "w"), some (.int 0), none, none, some none_, some none_⟩), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `RotatingFileHandler.__init__`: without `BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)`, as if it gave None, no or 0 -/
theorem lhRotatingFileHandler___init___wrong3 : Refuted (sizeInit_only hW) (sizeInit (skip "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)" hW)) :=
  bad (sizeInit_only hW), (ob 5, ⟨ob 5, some (tx "ab"), some (.int (-1)), some (ob 4), some (ob 0), none, some none_⟩), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `RotatingFileHandler.__init__`: `backupCount` is not set -/
theorem lhRotatingFileHandler___init___wrong4 : Refuted (sizeInit_only hW) (sizeInit (skip "backupCount" hW)) :=
  bad (sizeInit_only hW), (ob 1, ⟨ob 5, some (tx "ab"), some (.int 0), some none_, some none_, none, some none_⟩), { tape := [ok (ob 1), ok (ob 0), ok (ob 4)] }

/-- `RotatingFileHandler.doRollover` is not `rolloverUp`. -/
theorem lhRotatingFileHandler_doRollover_wrong1 : Refuted (sizeRollover_only hW fuel) (rolloverUp hW fuel) :=
  bad (sizeRollover_only hW fuel), (ob 1), { tape := [ok (ob 2), no, ok (ob 4), yes, ok (ob 0), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `RotatingFileHandler.doRollover`: `_ >= _` in place of `_ > _` -/
theorem lhRotatingFileHandler_doRollover_wrong2 : Refuted (sizeRollover_only hW fuel) (sizeRollover (swap "_ > _" "_ >= _" hW) fuel) :=
  bad (sizeRollover_only hW fuel), (ob 1), { tape := [ok (ob 4), no, ok (ob 0), { raise := some (errV "ValueError" 0) }] }

/-- `RotatingFileHandler.doRollover`: None is not known as None -/
theorem lhRotatingFileHandler_doRollover_wrong3 : Refuted (sizeRollover_only hW fuel) (sizeRollover (noNone hW) fuel) :=
  bad (sizeRollover_only hW fuel), (ob 4), { tape := [ok (ob 2), yes, ok (ob 2), ok (ob 2), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `RotatingFileHandler.doRollover`: without `os.path.exists(_)`, as if it gave None, no or 0 -/
theorem lhRotatingFileHandler_doRollover_wrong4 : Refuted (sizeRollover_only hW fuel) (sizeRollover (skip "os.path.exists(_)" hW) fuel) :=
  bad (sizeRollover_only hW fuel), (ob 4), { tape := [ok (ob 1), yes, ok (ob 2), ok (ob 1), ok (ob 2), ok (ob 5), yes, ok (ob 0), ok (ob 4), ok (ob 5), ok (ob 2), {}, ok (ob 2), ok (ob 5), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `RotatingFileHandler.shouldRollover` is not `shouldBare`. -/
theorem lhRotatingFileHandler_shouldRollover_wrong1 : Refuted (sizeShould_only hW) (shouldBare hW) :=
  bad (sizeShould_only hW), (ob 3, ob 1), { tape := [ok (ob 4), ok (ob 3), yes, ok (ob 5), { raise := some (errV "io.UnsupportedOperation" 0) }] }

/-- `RotatingFileHandler.shouldRollover`: the opposite of what `_ >= _` says -/
theorem lhRotatingFileHandler_shouldRollover_wrong2 : Refuted (sizeShould_only hW) (sizeShould (deny "_ >= _" hW)) :=
  bad (sizeShould_only hW), (ob 1, ob 5), { tape := [ok (ob 2), ok (ob 2), yes, ok (ob 3), ok (ob 0), yes, ok (ob 0), ok (ob 2), is 0, ok (ob 4), ok (ob 1), no] }

/-- `RotatingFileHandler.shouldRollover`: `except io.UnsupportedOperation` takes every exception -/
theorem lhRotatingFileHandler_shouldRollover_wrong3 : Refuted (sizeShould_only hW) (sizeShould (grab "io.UnsupportedOperation" hW)) :=
  bad (sizeShould_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 3), yes, { raise := some (errV "OSError" 0) }] }

/-- `RotatingFileHandler.shouldRollover`: without `_._open()`, as if it gave None, no or 0 -/
theorem lhRotatingFileHandler_shouldRollover_wrong4 : Refuted (sizeShould_only hW) (sizeShould (skip "_._open()" hW)) :=
  bad (sizeShould_only hW), (ob 5, ob 0), { tape := [{}, { raise := some (errV "io.UnsupportedOperation" 1) }] }
end PyLean.TextLibs.Lh
