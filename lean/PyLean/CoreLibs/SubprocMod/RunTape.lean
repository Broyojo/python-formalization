import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.Run

/-! The functions of oreLibs.SubprocMod.Run by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def runIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "CalledProcessError.__init__" => some (unit (errInit W (x.v 0, x.v 1, x.v 2, x.o 3, x.o 4)))
  | "CalledProcessError.__str__" => some (errStr W (x.v 0))
  | "CalledProcessError.stdout" => some (errStdout W (x.v 0))
  | "CalledProcessError.stdout=" => some (unit (errStdoutSet W (x.v 0, x.v 1)))
  | "TimeoutExpired.__init__" => some (unit (timeInit W (x.v 0, x.v 1, x.v 2, x.o 3, x.o 4)))
  | "TimeoutExpired.__str__" => some (timeStr W (x.v 0))
  | "TimeoutExpired.stdout" => some (timeStdout W (x.v 0))
  | "TimeoutExpired.stdout=" => some (unit (timeStdoutSet W (x.v 0, x.v 1)))
  | "_cleanup" => some (unit (cleanupActive W fuel ()))
  | "_deadline_remaining" => some (deadlineRemaining W (x.v 0))
  | "_flush_stdin" => some (unit (flushStdin W (x.v 0)))
  | "_make_input_view" => some (makeInputView W (x.v 0))
  | "_translate_newlines" => some (translate W (x.v 0, x.v 1, x.v 2))
  | "getstatusoutput" => some (getStatusOutput W (x.v 0, x.o 1, x.o 2))
  | "getoutput" => some (getOutput W (x.v 0, x.o 1, x.o 2))
  | "call" => some (callIt W (elems (x.v 0), x.o 1, kwIn (x.v 2)))
  | "check_call" => some (checkCall W (elems (x.v 0), kwIn (x.v 1)))
  | "check_output" => some (checkOutput W (elems (x.v 0), x.o 1, kwIn (x.v 2)))
  | "CompletedProcess.__init__" => some (unit (doneInit W (x.v 0, x.v 1, x.v 2, x.o 3, x.o 4)))
  | "CompletedProcess.__repr__" => some (doneRepr W (x.v 0))
  | "CompletedProcess.check_returncode" => some (unit (checkReturncode W (x.v 0)))
  | "run" => some (runIt W (elems (x.v 0), x.o 1, x.o 2, x.o 3, x.o 4, kwIn (x.v 5)))
  | _ => none
end PyLean.CoreLibs.SubprocMod
