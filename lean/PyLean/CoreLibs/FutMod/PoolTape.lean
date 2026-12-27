import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.Pool

/-! The functions of Pool.lean by their names, for the difftest -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def poolIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "po:_python_exit" => some (pythonExit W fuel ())
  | "po:WorkerContext.prepare" => some (workerContextPrepare W (x.v 0, x.v 1, x.v 2))
  | "po:WorkerContext.prepare.create_context" => some (workerContextPrepareCreateContext W (x.v 0, x.v 1, x.v 2))
  | "po:WorkerContext.prepare.resolve_task" => some (workerContextPrepareResolveTask W (x.v 0, x.v 1, x.v 2))
  | "po:WorkerContext.__init__" => some (workerContextInit W (x.v 0, x.v 1, x.v 2))
  | "po:WorkerContext.initialize" => some (workerContextInitialize W (x.v 0))
  | "po:WorkerContext.finalize" => some (workerContextFinalize W (x.v 0))
  | "po:WorkerContext.run" => some (workerContextRun W (x.v 0, x.v 1))
  | "po:_WorkItem.__init__" => some (workItemInit W (x.v 0, x.v 1, x.v 2))
  | "po:_WorkItem.run" => some (workItemRun W (x.v 0, x.v 1))
  | "po:_worker" => some (workerRun W fuel (x.v 0, x.v 1, x.v 2))
  | "po:ThreadPoolExecutor.prepare_context" => some (poolPrepareContext W (x.v 0, x.v 1, x.v 2))
  | "po:ThreadPoolExecutor.__init__" => some (poolInit W (x.v 0, x.o 1, x.o 2, x.o 3, x.o 4, x.o 5))
  | "po:ThreadPoolExecutor.submit" => some (poolSubmit W (x.v 0, x.v 1, x.v 2, x.v 3))
  | "po:ThreadPoolExecutor._adjust_thread_count" => some (poolAdjustThreadCount W (x.v 0))
  | "po:ThreadPoolExecutor._adjust_thread_count.weakref_cb" => some (poolAdjustThreadCountWeakrefCb W (x.v 0, x.v 1))
  | "po:ThreadPoolExecutor._initializer_failed" => some (poolInitializerFailed W fuel (x.v 0))
  | "po:ThreadPoolExecutor.shutdown" => some (poolShutdown W fuel (x.v 0, x.o 1, x.o 2))
  | _ => none
end PyLean.CoreLibs.FutMod
