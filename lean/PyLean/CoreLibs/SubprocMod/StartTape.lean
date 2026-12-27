import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.Start

/-! The functions of oreLibs.SubprocMod.Start by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def startIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Popen._execute_child" => some (unit (executeChild W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6, x.v 7, x.v 8, x.v 9, x.v 10, x.v 11, x.v 12, x.v 13, x.v 14, x.v 15, x.v 16, x.v 17, x.v 18, x.v 19, x.v 20, x.v 21, x.v 22, x.v 23)))
  | "Popen.__init__" => some (unit (popenInit W fuel (x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, x.o 5, x.o 6, x.o 7, x.o 8, x.o 9, x.o 10, x.o 11, x.o 12, x.o 13, x.o 14, x.o 15, x.o 16, x.o 17, x.o 18, x.o 19, x.o 20, x.o 21, x.o 22, x.o 23, x.o 24, x.o 25, x.o 26)))
  | _ => none
end PyLean.CoreLibs.SubprocMod
