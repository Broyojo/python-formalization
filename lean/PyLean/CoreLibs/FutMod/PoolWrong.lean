import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.PoolSpec
import PyLean.CoreLibs.FutMod.PoolWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_python_exit` that wakes no thread before it waits for them -/
theorem pythonExit_wrong1 : Refuted (pythonExit_only sW 9) (pythonExit_w1 sW 9) :=
  bad (pythonExit_only sW 9), (), { tape := [ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 5), ok (ob 0), item (ob 1), ok (tupV [(ob 2), (ob 5)]), ok (ob 2), err "KeyboardInterrupt" 0] }
/-- A `_python_exit` that does not wait for the threads -/
theorem pythonExit_wrong2 : Refuted (pythonExit_only sW 9) (pythonExit_w2 sW 9) :=
  bad (pythonExit_only sW 9), (), { tape := [ok (ob 5), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 0), {}, ok (ob 4), item (ob 3), ok (tupV [(ob 4), (ob 2)]), ok (ob 3), {}] }
/-- A `_python_exit` that does not say that the interpreter ends -/
theorem pythonExit_wrong3 : Refuted (pythonExit_only sW 9) (pythonExit_w3 sW 9) :=
  bad (pythonExit_only sW 9), (), { tape := [ok (ob 1), err "KeyboardInterrupt" 0, ok (ob 0)] }
/-- A `_python_exit` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem pythonExit_wrong4 : Refuted (pythonExit_only sW 9) (pythonExit (skip "_.__enter__()" sW) 9) :=
  bad (pythonExit_only sW 9), (), { tape := [err "ValueError" 2] }
/-- A `WorkerContext.prepare` that refuses what one can call -/
theorem workerContextPrepare_wrong1 : Refuted (workerContextPrepare_only sW) (workerContextPrepare_w1 sW) :=
  bad (workerContextPrepare_only sW), ((ob 4), (ob 5), (ob 3)), { tape := [ok (.at 1 [1])] }
/-- A `WorkerContext.prepare` that forgets the initializer -/
theorem workerContextPrepare_wrong2 : Refuted (workerContextPrepare_only sW) (workerContextPrepare_w2 sW) :=
  bad (workerContextPrepare_only sW), ((ob 4), (ob 5), (ob 3)), { tape := [ok (.at 1 [1])] }
/-- A `WorkerContext.prepare` that gives the two functions in the other order -/
theorem workerContextPrepare_wrong3 : Refuted (workerContextPrepare_only sW) (workerContextPrepare_w3 sW) :=
  bad (workerContextPrepare_only sW), ((ob 4), (ob 5), (ob 3)), { tape := [ok (.at 1 [1])] }
/-- A `WorkerContext.prepare` that does not have the step `callable(_)`, as if it gave None, no or 0 -/
theorem workerContextPrepare_wrong4 : Refuted (workerContextPrepare_only sW) (workerContextPrepare (skip "callable(_)" sW)) :=
  bad (workerContextPrepare_only sW), ((ob 4), (ob 5), (ob 3)), { tape := [ok (.at 1 [1])] }
/-- A `WorkerContext.prepare.create_context` that changes the two arguments -/
theorem workerContextPrepareCreateContext_wrong1 : Refuted (workerContextPrepareCreateContext_only sW) (workerContextPrepareCreateContext_w1 sW) :=
  bad (workerContextPrepareCreateContext_only sW), ((ob 4), (ob 2), (ob 1)), { tape := [ok (ob 1)] }
/-- A `WorkerContext.prepare.create_context` that does not have the step `_(_, _)`, as if it gave None, no or 0 -/
theorem workerContextPrepareCreateContext_wrong2 : Refuted (workerContextPrepareCreateContext_only sW) (workerContextPrepareCreateContext (skip "_(_, _)" sW)) :=
  bad (workerContextPrepareCreateContext_only sW), ((ob 4), (ob 2), (ob 1)), { tape := [ok (ob 1)] }
/-- A `WorkerContext.prepare.resolve_task` that changes the order of the task -/
theorem workerContextPrepareResolveTask_wrong1 : Refuted (workerContextPrepareResolveTask_only sW) (workerContextPrepareResolveTask_w1 sW) :=
  bad (workerContextPrepareResolveTask_only sW), ((ob 1), (ob 4), (ob 5)), { tape := [] }
/-- A `WorkerContext.__init__` that forgets the initializer -/
theorem workerContextInit_wrong1 : Refuted (workerContextInit_only sW) (workerContextInit_w1 sW) :=
  bad (workerContextInit_only sW), ((ob 2), (ob 2), (ob 0)), { tape := [err "OSError" 2] }
/-- A `WorkerContext.__init__` that forgets the arguments -/
theorem workerContextInit_wrong2 : Refuted (workerContextInit_only sW) (workerContextInit_w2 sW) :=
  bad (workerContextInit_only sW), ((ob 3), (ob 1), (ob 0)), { tape := [ok (ob 3), ok (ob 1)] }
/-- A `WorkerContext.__init__` that does not set `initializer` -/
theorem workerContextInit_wrong3 : Refuted (workerContextInit_only sW) (workerContextInit (skip "initializer" sW)) :=
  bad (workerContextInit_only sW), ((ob 2), (ob 2), (ob 0)), { tape := [err "OSError" 2] }
/-- A `WorkerContext.initialize` that calls the initializer only if there is none -/
theorem workerContextInitialize_wrong1 : Refuted (workerContextInitialize_only sW) (workerContextInitialize_w1 sW) :=
  bad (workerContextInitialize_only sW), (ob 2), { tape := [ok (.at 0 [])] }
/-- A `WorkerContext.initialize` that gives the arguments as one -/
theorem workerContextInitialize_wrong2 : Refuted (workerContextInitialize_only sW) (workerContextInitialize_w2 sW) :=
  bad (workerContextInitialize_only sW), (ob 5), { tape := [ok (ob 1), ok (ob 2), err "ValueError" 1] }
/-- A `WorkerContext.initialize` that does not have the step `_.initializer(*_)`, as if it gave None, no or 0 -/
theorem workerContextInitialize_wrong3 : Refuted (workerContextInitialize_only sW) (workerContextInitialize (skip "_.initializer(*_)" sW)) :=
  bad (workerContextInitialize_only sW), (ob 5), { tape := [ok (ob 1), ok (ob 2), err "ValueError" 1] }
/-- A `WorkerContext.finalize` that gives the context -/
theorem workerContextFinalize_wrong1 : Refuted (workerContextFinalize_only sW) (workerContextFinalize_w1 sW) :=
  bad (workerContextFinalize_only sW), (ob 2), { tape := [] }
/-- A `WorkerContext.run` that drops the keywords -/
theorem workerContextRun_wrong1 : Refuted (workerContextRun_only sW) (workerContextRun_w1 sW) :=
  bad (workerContextRun_only sW), ((ob 5), (ob 2)), { tape := [ok (tupV [(ob 0), (ob 2), (ob 2)]), ok (ob 1)] }
/-- A `WorkerContext.run` that drops the result -/
theorem workerContextRun_wrong2 : Refuted (workerContextRun_only sW) (workerContextRun_w2 sW) :=
  bad (workerContextRun_only sW), ((ob 5), (ob 2)), { tape := [ok (tupV [(ob 0), (ob 2), (ob 2)]), ok (ob 1)] }
/-- A `WorkerContext.run` that does not have the step `_(*_, **_)`, as if it gave None, no or 0 -/
theorem workerContextRun_wrong3 : Refuted (workerContextRun_only sW) (workerContextRun (skip "_(*_, **_)" sW)) :=
  bad (workerContextRun_only sW), ((ob 5), (ob 2)), { tape := [ok (tupV [(ob 0), (ob 2), (ob 2)]), ok (ob 1)] }
/-- A `_WorkItem.__init__` that forgets the task -/
theorem workItemInit_wrong1 : Refuted (workItemInit_only sW) (workItemInit_w1 sW) :=
  bad (workItemInit_only sW), ((ob 0), (ob 5), (ob 1)), { tape := [ok (ob 3), ok (ob 2)] }
/-- A `_WorkItem.__init__` that takes the task for the future -/
theorem workItemInit_wrong2 : Refuted (workItemInit_only sW) (workItemInit_w2 sW) :=
  bad (workItemInit_only sW), ((ob 0), (ob 5), (ob 3)), { tape := [err "OSError" 2] }
/-- A `_WorkItem.__init__` that does not set `future` -/
theorem workItemInit_wrong3 : Refuted (workItemInit_only sW) (workItemInit (skip "future" sW)) :=
  bad (workItemInit_only sW), ((ob 0), (ob 5), (ob 3)), { tape := [err "OSError" 2] }
/-- A `_WorkItem.run` that runs the cancelled tasks and no other -/
theorem workItemRun_wrong1 : Refuted (workItemRun_only sW) (workItemRun_w1 sW) :=
  bad (workItemRun_only sW), ((ob 3), (ob 1)), { tape := [ok (ob 3), ok (.at 1 [0])] }
/-- A `_WorkItem.run` that lets KeyboardInterrupt out, so that the future is never done -/
theorem workItemRun_wrong2 : Refuted (workItemRun_only sW) (workItemRun_w2 sW) :=
  bad (workItemRun_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 4), ok (.at 1 [1]), err "KeyboardInterrupt" 0, err "OSError" 2] }
/-- A `_WorkItem.run` that forgets the result -/
theorem workItemRun_wrong3 : Refuted (workItemRun_only sW) (workItemRun_w3 sW) :=
  bad (workItemRun_only sW), ((ob 2), (ob 5)), { tape := [ok (ob 5), ok (.at 1 [1]), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- A `_WorkItem.run` that does not have the step `_.set_running_or_notify_cancel()`, as if it gave None, no or 0 -/
theorem workItemRun_wrong4 : Refuted (workItemRun_only sW) (workItemRun (skip "_.set_running_or_notify_cancel()" sW)) :=
  bad (workItemRun_only sW), ((ob 3), (ob 1)), { tape := [ok (ob 3), ok (.at 1 [0])] }
/-- A `_worker` that does not wake the next thread -/
theorem workerRun_wrong1 : Refuted (workerRun_only sW 9) (workerRun_w1 sW 9) :=
  bad (workerRun_only sW 9), ((ob 1), (ob 5), (ob 0)), { tape := [ok (ob 1), ok (.at 0 []), ok (.at 0 []), ok (.at 1 [0]), ok (ob 1), ok (ob 1)] }
/-- A `_worker` that does not say that it is idle -/
theorem workerRun_wrong2 : Refuted (workerRun_only sW 9) (workerRun_w2 sW 9) :=
  bad (workerRun_only sW 9), ((ob 5), (ob 3), (ob 5)), { tape := [ok (ob 2), err "queue.Empty" 0, ok (ob 5), err "ValueError" 2, ok (ob 3), ok (ob 4)] }
/-- A `_worker` that does not run the item -/
theorem workerRun_wrong3 : Refuted (workerRun_only sW 9) (workerRun_w3 sW 9) :=
  bad (workerRun_only sW 9), ((ob 5), (ob 0), (ob 4)), { tape := [ok (ob 4), ok (ob 3), err "queue.Empty" 2, ok (ob 4), err "GeneratorExit" 0] }
/-- A `_worker` that does not say that the pool is broken -/
theorem workerRun_wrong4 : Refuted (workerRun_only sW 9) (workerRun_w4 sW 9) :=
  bad (workerRun_only sW 9), ((ob 4), (ob 4), (ob 2)), { tape := [err "GeneratorExit" 2, ok (ob 2), ok (ob 2), ok (ob 4)] }
/-- A `_worker` that does not have the step `_.get_nowait()`, as if it gave None, no or 0 -/
theorem workerRun_wrong5 : Refuted (workerRun_only sW 9) (workerRun (skip "_.get_nowait()" sW) 9) :=
  bad (workerRun_only sW 9), ((ob 4), (ob 1), (ob 2)), { tape := [ok (ob 1), ok (.at 0 []), err "KeyboardInterrupt" 0, ok (ob 0), ok (ob 4)] }
/-- A `ThreadPoolExecutor.prepare_context` that changes the two arguments -/
theorem poolPrepareContext_wrong1 : Refuted (poolPrepareContext_only sW) (poolPrepareContext_w1 sW) :=
  bad (poolPrepareContext_only sW), ((ob 1), (ob 4), (ob 2)), { tape := [ok (ob 4)] }
/-- A `ThreadPoolExecutor.prepare_context` that asks the class of the executor -/
theorem poolPrepareContext_wrong2 : Refuted (poolPrepareContext_only sW) (poolPrepareContext_w2 sW) :=
  bad (poolPrepareContext_only sW), ((ob 1), (ob 4), (ob 2)), { tape := [ok (ob 4)] }
/-- A `ThreadPoolExecutor.prepare_context` that does not have the step `WorkerContext.prepare(_, _)`, as if it gave None, no or 0 -/
theorem poolPrepareContext_wrong3 : Refuted (poolPrepareContext_only sW) (poolPrepareContext (skip "WorkerContext.prepare(_, _)" sW)) :=
  bad (poolPrepareContext_only sW), ((ob 1), (ob 4), (ob 2)), { tape := [ok (ob 4)] }
/-- A `ThreadPoolExecutor.__init__` that takes a pool of no thread -/
theorem poolInit_wrong1 : Refuted (poolInit_only sW) (poolInit_w1 sW) :=
  bad (poolInit_only sW), ((ob 0), (some (ob 3)), (some (tx "")), none, none, (some (ob 1))), { tape := [yes] }
/-- A `ThreadPoolExecutor.__init__` that starts with an idle thread that is not there -/
theorem poolInit_wrong2 : Refuted (poolInit_only sW) (poolInit_w2 sW) :=
  bad (poolInit_only sW), ((ob 2), (some (.int 1)), (some (tx "a")), (some (.at 0 [])), (some (tupV [])), (some (ob 0))), { tape := [ok (ob 0), ok (ob 5), ok (tupV [(ob 1), (ob 5)]), ok (ob 5), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 0), err "KeyboardInterrupt" 0] }
/-- A `ThreadPoolExecutor.__init__` that forgets the four threads more -/
theorem poolInit_wrong3 : Refuted (poolInit_only sW) (poolInit_w3 sW) :=
  bad (poolInit_only sW), ((ob 4), (some (.at 0 [])), (some (tx "")), (some (.at 0 [])), none, (some (ob 1))), { tape := [ok (.at 0 []), err "ValueError" 2] }
/-- A `ThreadPoolExecutor.__init__` that keeps an empty prefix -/
theorem poolInit_wrong4 : Refuted (poolInit_only sW) (poolInit_w4 sW) :=
  bad (poolInit_only sW), ((ob 5), (some (.int 1)), (some (tx "")), none, none, (some (ob 3))), { tape := [ok (ob 1), ok (ob 5), ok (tupV [(ob 1), (ob 1)]), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 3), ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 3), ok (ob 4), ok (.int 1), ok (ob 4)] }
/-- A `ThreadPoolExecutor.__init__` that does not have the step `type(_)`, as if it gave None, no or 0 -/
theorem poolInit_wrong5 : Refuted (poolInit_only sW) (poolInit (skip "type(_)" sW)) :=
  bad (poolInit_only sW), ((ob 5), (some (.int 7)), (some (tx "a")), (some (.at 0 [])), none, (some (ob 4))), { tape := [err "OSError" 2] }
/-- A `ThreadPoolExecutor.submit` that starts no thread -/
theorem poolSubmit_wrong1 : Refuted (poolSubmit_only sW) (poolSubmit_w1 sW) :=
  bad (poolSubmit_only sW), ((ob 5), (ob 3), (tupV []), (ob 2)), { tape := [ok (ob 0), ok (ob 4), ok (ob 5), ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 3), err "KeyboardInterrupt" 0, ok (ob 2)] }
/-- A `ThreadPoolExecutor.submit` that does not put the item into the queue -/
theorem poolSubmit_wrong2 : Refuted (poolSubmit_only sW) (poolSubmit_w2 sW) :=
  bad (poolSubmit_only sW), ((ob 5), (ob 3), (tupV []), (ob 2)), { tape := [ok (ob 0), ok (ob 4), ok (ob 5), ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 1), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 3), err "KeyboardInterrupt" 0, ok (ob 2)] }
/-- A `ThreadPoolExecutor.submit` that takes work only after the shutdown -/
theorem poolSubmit_wrong3 : Refuted (poolSubmit_only sW) (poolSubmit_w3 sW) :=
  bad (poolSubmit_only sW), ((ob 0), (ob 3), (tupV []), (ob 3)), { tape := [ok (ob 1), ok (ob 1), ok (ob 5), ok (.at 1 [0]), ok (.at 1 [1]), ok (ob 5), ok (ob 0)] }
/-- A `ThreadPoolExecutor.submit` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem poolSubmit_wrong4 : Refuted (poolSubmit_only sW) (poolSubmit (skip "_.__enter__()" sW)) :=
  bad (poolSubmit_only sW), ((ob 5), (ob 5), (tupV []), (ob 1)), { tape := [ok (ob 1), err "KeyboardInterrupt" 1] }
end PyLean.CoreLibs.FutMod
