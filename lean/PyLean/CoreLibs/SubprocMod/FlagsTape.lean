import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.Flags

/-! The functions of oreLibs.SubprocMod.Flags by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def flagsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_communicate_io_posix" => some (communicateIo W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.o 6))
  | "_optim_args_from_interpreter_flags" => some (optimArgs W ())
  | "_args_from_interpreter_flags" => some (interpreterArgs W fuel ())
  | "_text_encoding" => some (textEncoding W fuel ())
  | "list2cmdline" => some (listToCmdline W fuel (x.v 0))
  | "_use_posix_spawn" => some (usePosixSpawn W fuel ())
  | "_can_use_pidfd_open" => some (canPidfd W ())
  | "_can_use_kqueue" => some (canKqueue W ())
  | _ => none
end PyLean.CoreLibs.SubprocMod
