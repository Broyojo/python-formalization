import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.Popen

/-! The functions of oreLibs.SubprocMod.Popen by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def popenIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Popen.__repr__" => some ((do return .at 2 (← popenRepr W (x.v 0))))
  | "Popen.universal_newlines" => some (universalNewlines W (x.v 0))
  | "Popen.universal_newlines=" => some (unit (universalNewlinesSet W (x.v 0, x.v 1)))
  | "Popen._translate_newlines" => some (popenTranslate W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "Popen.__enter__" => some (popenEnter W (x.v 0))
  | "Popen.__exit__" => some (unit (popenExit W (x.v 0, x.v 1, x.v 2, x.v 3)))
  | "Popen.__del__" => some (unit (popenDel W (x.v 0, x.o 1, x.o 2)))
  | "Popen._get_devnull" => some (getDevnull W (x.v 0))
  | "Popen._stdin_write" => some (unit (stdinWrite W (x.v 0, x.v 1)))
  | "Popen.communicate" => some (popenCommunicate W (x.v 0, x.o 1, x.o 2))
  | "Popen.poll" => some (popenPoll W (x.v 0))
  | "Popen._check_timeout" => some (unit (checkTimeout W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.o 5)))
  | "Popen.wait" => some (popenWait W (x.v 0, x.o 1))
  | "Popen._close_pipe_fds" => some (unit (closePipeFds W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6)))
  | "Popen._on_error_fd_closer" => some (unit (onErrorCloser W fuel (x.v 0)))
  | _ => none
end PyLean.CoreLibs.SubprocMod
