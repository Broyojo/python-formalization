import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.Execs

/-! The functions of Execs.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def execsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "ba:as_completed" => some (asCompleted W fuel (x.v 0, x.o 1))
  | "ba:wait" => some (waitFor W fuel (x.v 0, x.o 1, x.o 2))
  | "ba:Executor.submit" => some (executorSubmit W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "ba:Executor.map" => some (executorMap W fuel (x.v 0, x.v 1, x.v 2, x.o 3, x.o 4, x.o 5))
  | "ba:Executor.map.result_iterator" => some (executorMapResultIterator W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6))
  | "ba:Executor.shutdown" => some (executorShutdown W (x.v 0, x.o 1, x.o 2))
  | "ba:Executor.__enter__" => some (executorEnter W (x.v 0))
  | "ba:Executor.__exit__" => some (executorExit W (x.v 0, x.v 1, x.v 2, x.v 3))
  | _ => none
end PyLean.CoreLibs.FutMod
