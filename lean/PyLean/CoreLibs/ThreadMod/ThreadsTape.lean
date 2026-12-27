import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Threads

/-! The functions of Threads.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def threadsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "th:_newname" => some (newName W (x.v 0))
  | "th:Thread.__init__" => some (threadInit W (x.v 0, x.o 1, x.o 2, x.o 3, x.o 4, x.o 5, x.o 6, x.o 7))
  | "th:Thread._after_fork" => some (threadAfterFork W (x.v 0, x.o 1))
  | "th:Thread.__repr__" => some (threadRepr W (x.v 0))
  | "th:Thread.start" => some (threadStart W (x.v 0))
  | "th:Thread.run" => some (threadRun W (x.v 0))
  | "th:Thread._bootstrap" => some (threadBootstrap W (x.v 0))
  | "th:Thread._set_ident" => some (threadSetIdent W (x.v 0))
  | "th:Thread._set_native_id" => some (threadSetNativeId W (x.v 0))
  | "th:Thread._set_os_name" => some (threadSetOsName W (x.v 0))
  | "th:Thread._bootstrap_inner" => some (threadBootstrapInner W (x.v 0))
  | "th:Thread._delete" => some (threadDelete W (x.v 0))
  | "th:Thread.join" => some (threadJoin W (x.v 0, x.o 1))
  | "th:Thread.name" => some (threadName W (x.v 0))
  | "th:Thread.name=" => some (threadNameSet W (x.v 0, x.v 1))
  | "th:Thread.ident" => some (threadIdent W (x.v 0))
  | "th:Thread.native_id" => some (threadNativeId W (x.v 0))
  | "th:Thread.is_alive" => some (threadIsAlive W (x.v 0))
  | "th:Thread.daemon" => some (threadDaemon W (x.v 0))
  | "th:Thread.daemon=" => some (threadDaemonSet W (x.v 0, x.v 1))
  | "th:Thread.isDaemon" => some (threadIsDaemon W (x.v 0))
  | "th:Thread.setDaemon" => some (threadSetDaemon W (x.v 0, x.v 1))
  | "th:Thread.getName" => some (threadGetName W (x.v 0))
  | "th:Thread.setName" => some (threadSetName W (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.ThreadMod
