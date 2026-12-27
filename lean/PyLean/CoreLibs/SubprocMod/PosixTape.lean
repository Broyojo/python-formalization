import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.Posix

/-! The functions of oreLibs.SubprocMod.Posix by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def posixIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Popen._get_handles" => some (getHandles W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "Popen._posix_spawn" => some (unit (posixSpawn W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6, x.v 7, x.v 8, x.v 9, x.v 10, x.v 11)))
  | "Popen._handle_exitstatus" => some (unit (handleExit W (x.v 0, x.v 1, x.o 2)))
  | "Popen._internal_poll" => some (internalPoll W (x.v 0, x.o 1, x.o 2))
  | "Popen._try_wait" => some (tryWait W (x.v 0, x.v 1))
  | "Popen._wait_pidfd" => some (waitPidfd W fuel (x.v 0, x.v 1))
  | "Popen._wait_kqueue" => some (waitKqueue W fuel (x.v 0, x.v 1))
  | "Popen._wait" => some (waitInner W fuel (x.v 0, x.v 1))
  | "Popen._communicate" => some (popenTalk W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "Popen._save_input" => some (unit (saveInput W (x.v 0, x.v 1)))
  | "Popen.send_signal" => some (unit (sendSignal W (x.v 0, x.v 1)))
  | "Popen.terminate" => some (unit (terminate W (x.v 0)))
  | "Popen.kill" => some (unit (killIt W (x.v 0)))
  | _ => none
end PyLean.CoreLibs.SubprocMod
