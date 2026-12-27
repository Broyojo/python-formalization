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

/-- A `ThreadPoolExecutor._adjust_thread_count` that starts one thread too many -/
theorem poolAdjustThreadCount_wrong1 : Refuted (poolAdjustThreadCount_only sW) (poolAdjustThreadCount_w1 sW) :=
  bad (poolAdjustThreadCount_only sW), (ob 2), { tape := [ok (ob 0), ok (.at 1 [0]), ok (ob 1), ok (ob 4), is 1, ok (.int 1)] }
/-- A `ThreadPoolExecutor._adjust_thread_count` that does not ask for an idle thread -/
theorem poolAdjustThreadCount_wrong2 : Refuted (poolAdjustThreadCount_only sW) (poolAdjustThreadCount_w2 sW) :=
  bad (poolAdjustThreadCount_only sW), (ob 1), { tape := [err "ValueError" 1] }
/-- A `ThreadPoolExecutor._adjust_thread_count` that does not wake the threads when the executor is gone -/
theorem poolAdjustThreadCount_wrong3 : Refuted (poolAdjustThreadCount_only sW) (poolAdjustThreadCount_w3 sW) :=
  bad (poolAdjustThreadCount_only sW), (ob 0), { tape := [ok (ob 5), ok (ob 1), no, ok (ob 2), ok (ob 0), is 0, ok (.int 2), ok (tx "a"), err "ValueError" 2] }
/-- A `ThreadPoolExecutor._adjust_thread_count` that does not count the thread -/
theorem poolAdjustThreadCount_wrong4 : Refuted (poolAdjustThreadCount_only sW) (poolAdjustThreadCount_w4 sW) :=
  bad (poolAdjustThreadCount_only sW), (ob 0), { tape := [ok (ob 0), ok (.at 1 [0]), ok (ob 2), ok (ob 4), is 0, ok (.int 1), ok (ob 4), no, { t := cs "b/c" }, ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 5), ok (ob 2), err "OSError" 0] }
/-- A `ThreadPoolExecutor._adjust_thread_count` that does not have the step `_.acquire(timeout=_)`, as if it gave None, no or 0 -/
theorem poolAdjustThreadCount_wrong5 : Refuted (poolAdjustThreadCount_only sW) (poolAdjustThreadCount (skip "_.acquire(timeout=_)" sW)) :=
  bad (poolAdjustThreadCount_only sW), (ob 1), { tape := [ok (ob 0), ok (.at 1 [1])] }
/-- A `ThreadPoolExecutor._adjust_thread_count.weakref_cb` that takes an item from the queue when the executor is gone -/
theorem poolAdjustThreadCountWeakrefCb_wrong1 : Refuted (poolAdjustThreadCountWeakrefCb_only sW) (poolAdjustThreadCountWeakrefCb_w1 sW) :=
  bad (poolAdjustThreadCountWeakrefCb_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 3)] }
/-- A `ThreadPoolExecutor._adjust_thread_count.weakref_cb` that does not have the step `_.put(_)`, as if it gave None, no or 0 -/
theorem poolAdjustThreadCountWeakrefCb_wrong2 : Refuted (poolAdjustThreadCountWeakrefCb_only sW) (poolAdjustThreadCountWeakrefCb (skip "_.put(_)" sW)) :=
  bad (poolAdjustThreadCountWeakrefCb_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 3)] }
/-- A `ThreadPoolExecutor._initializer_failed` that forgets those who wait for the items -/
theorem poolInitializerFailed_wrong1 : Refuted (poolInitializerFailed_only sW 9) (poolInitializerFailed_w1 sW 9) :=
  bad (poolInitializerFailed_only sW 9), (ob 4), { tape := [ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 4), err "ValueError" 2, err "KeyboardInterrupt" 1] }
/-- A `ThreadPoolExecutor._initializer_failed` that cancels the futures -/
theorem poolInitializerFailed_wrong2 : Refuted (poolInitializerFailed_only sW 9) (poolInitializerFailed_w2 sW 9) :=
  bad (poolInitializerFailed_only sW 9), (ob 0), { tape := [ok (ob 3), ok (ob 2), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), err "queue.Empty" 2, ok (ob 4)] }
/-- A `ThreadPoolExecutor._initializer_failed` that looks for the future of None -/
theorem poolInitializerFailed_wrong3 : Refuted (poolInitializerFailed_only sW 9) (poolInitializerFailed_w3 sW 9) :=
  bad (poolInitializerFailed_only sW 9), (ob 3), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 1), ok (.at 0 []), err "ValueError" 2, ok (ob 4)] }
/-- A `ThreadPoolExecutor._initializer_failed` that does not have the step `_.get_nowait()`, as if it gave None, no or 0 -/
theorem poolInitializerFailed_wrong4 : Refuted (poolInitializerFailed_only sW 9) (poolInitializerFailed (skip "_.get_nowait()" sW) 9) :=
  bad (poolInitializerFailed_only sW 9), (ob 2), { tape := [ok (ob 1), ok (ob 0), ok (ob 3), ok (ob 1), err "queue.Empty" 2, ok (ob 5)] }
/-- A `ThreadPoolExecutor.shutdown` that does not wake the threads -/
theorem poolShutdown_wrong1 : Refuted (poolShutdown_only sW 9) (poolShutdown_w1 sW 9) :=
  bad (poolShutdown_only sW 9), ((ob 4), (some (.at 1 [1])), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 1), ok (ob 5), err "KeyboardInterrupt" 0, ok (ob 4)] }
/-- A `ThreadPoolExecutor.shutdown` that waits only if it was told not to -/
theorem poolShutdown_wrong2 : Refuted (poolShutdown_only sW 9) (poolShutdown_w2 sW 9) :=
  bad (poolShutdown_only sW 9), ((ob 1), (some (.at 1 [1])), (some (.at 1 [0]))), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 3), ok (ob 4), err "queue.Empty" 2] }
/-- A `ThreadPoolExecutor.shutdown` that cancels the futures if it was not asked to -/
theorem poolShutdown_wrong3 : Refuted (poolShutdown_only sW 9) (poolShutdown_w3 sW 9) :=
  bad (poolShutdown_only sW 9), ((ob 1), (some (ob 2)), none), { tape := [ok (ob 2), ok (ob 2), ok (ob 2), err "queue.Empty" 1, ok (ob 2)] }
/-- A `ThreadPoolExecutor.shutdown` that does not say that it is shut down -/
theorem poolShutdown_wrong4 : Refuted (poolShutdown_only sW 9) (poolShutdown_w4 sW 9) :=
  bad (poolShutdown_only sW 9), ((ob 0), none, (some (.at 1 [1]))), { tape := [ok (ob 0), ok (ob 1), err "queue.Empty" 0, err "ValueError" 1] }
/-- A `ThreadPoolExecutor.shutdown` that does not have the step `_.get_nowait()`, as if it gave None, no or 0 -/
theorem poolShutdown_wrong5 : Refuted (poolShutdown_only sW 9) (poolShutdown (skip "_.get_nowait()" sW) 9) :=
  bad (poolShutdown_only sW 9), ((ob 0), (some (ob 3)), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 3), ok (ob 1), ok (ob 1), ok (ob 3), err "queue.Empty" 0, ok (ob 0)] }
end PyLean.CoreLibs.FutMod
