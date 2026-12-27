import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.WaitersSpec
import PyLean.CoreLibs.FutMod.WaitersWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_AllCompletedWaiter.add_cancelled` that wakes the one who waits at the first cancelled future -/
theorem allWaiterAddCancelled_wrong1 : Refuted (allWaiterAddCancelled_only sW) (allWaiterAddCancelled_w1 sW) :=
  bad (allWaiterAddCancelled_only sW), ((ob 3), (ob 5)), { tape := [ok (ob 0), ok (ob 2)] }
/-- A `_AllCompletedWaiter.add_cancelled` that does not add the future -/
theorem allWaiterAddCancelled_wrong2 : Refuted (allWaiterAddCancelled_only sW) (allWaiterAddCancelled_w2 sW) :=
  bad (allWaiterAddCancelled_only sW), ((ob 0), (ob 3)), { tape := [err "OSError" 0] }
/-- A `_AllCompletedWaiter.add_cancelled` that does not have the step `super().add_cancelled(_)`, as if it gave None, no or 0 -/
theorem allWaiterAddCancelled_wrong3 : Refuted (allWaiterAddCancelled_only sW) (allWaiterAddCancelled (skip "super().add_cancelled(_)" sW)) :=
  bad (allWaiterAddCancelled_only sW), ((ob 0), (ob 3)), { tape := [err "OSError" 0] }
/-- A `_AcquireFutures.__init__` that keeps the order that it was given, so that two of them can block each other -/
theorem acquireFuturesInit_wrong1 : Refuted (acquireFuturesInit_only sW) (acquireFuturesInit_w1 sW) :=
  bad (acquireFuturesInit_only sW), ((ob 4), (ob 1)), { tape := [err "ValueError" 2] }
/-- A `_AcquireFutures.__init__` that sorts by another number -/
theorem acquireFuturesInit_wrong2 : Refuted (acquireFuturesInit_only sW) (acquireFuturesInit_w2 sW) :=
  bad (acquireFuturesInit_only sW), ((ob 4), (ob 1)), { tape := [err "ValueError" 2] }
/-- A `_AcquireFutures.__init__` that does not have the step `sorted(_, key=_)`, as if it gave None, no or 0 -/
theorem acquireFuturesInit_wrong3 : Refuted (acquireFuturesInit_only sW) (acquireFuturesInit (skip "sorted(_, key=_)" sW)) :=
  bad (acquireFuturesInit_only sW), ((ob 4), (ob 1)), { tape := [err "ValueError" 2] }
/-- A `_AcquireFutures.__enter__` that releases the conditions -/
theorem acquireFuturesEnter_wrong1 : Refuted (acquireFuturesEnter_only sW 9) (acquireFuturesEnter_w1 sW 9) :=
  bad (acquireFuturesEnter_only sW 9), (ob 5), { tape := [ok (ob 3), ok (ob 3), item (ob 4), ok (ob 2), err "KeyboardInterrupt" 1] }
/-- A `_AcquireFutures.__enter__` that takes the conditions in the other order -/
theorem acquireFuturesEnter_wrong2 : Refuted (acquireFuturesEnter_only sW 9) (acquireFuturesEnter_w2 sW 9) :=
  bad (acquireFuturesEnter_only sW 9), (ob 0), { tape := [ok (ob 3), err "OSError" 1] }
/-- A `_AcquireFutures.__enter__` that does not have the step `_.acquire()`, as if it gave None, no or 0 -/
theorem acquireFuturesEnter_wrong3 : Refuted (acquireFuturesEnter_only sW 9) (acquireFuturesEnter (skip "_.acquire()" sW) 9) :=
  bad (acquireFuturesEnter_only sW 9), (ob 5), { tape := [ok (ob 3), ok (ob 3), item (ob 4), ok (ob 2), err "KeyboardInterrupt" 1] }
/-- A `_AcquireFutures.__exit__` that acquires again -/
theorem acquireFuturesExit_wrong1 : Refuted (acquireFuturesExit_only sW 9) (acquireFuturesExit_w1 sW 9) :=
  bad (acquireFuturesExit_only sW 9), ((ob 4), (tupV [(ob 1)])), { tape := [ok (ob 5), ok (ob 2), item (ob 4), ok (ob 0), err "KeyboardInterrupt" 0] }
/-- A `_AcquireFutures.__exit__` that releases nothing if there are arguments -/
theorem acquireFuturesExit_wrong2 : Refuted (acquireFuturesExit_only sW 9) (acquireFuturesExit_w2 sW 9) :=
  bad (acquireFuturesExit_only sW 9), ((ob 0), (tupV [(ob 5)])), { tape := [err "OSError" 0] }
/-- A `_AcquireFutures.__exit__` that does not have the step `_.release()`, as if it gave None, no or 0 -/
theorem acquireFuturesExit_wrong3 : Refuted (acquireFuturesExit_only sW 9) (acquireFuturesExit (skip "_.release()" sW) 9) :=
  bad (acquireFuturesExit_only sW 9), ((ob 4), (tupV [(ob 1)])), { tape := [ok (ob 5), ok (ob 2), item (ob 4), ok (ob 0), err "KeyboardInterrupt" 0] }
/-- A `_create_and_install_waiters` that does not stop at an exception for FIRST_EXCEPTION -/
theorem createAndInstallWaiters_wrong1 : Refuted (createAndInstallWaiters_only sW 9) (createAndInstallWaiters_w1 sW 9) :=
  bad (createAndInstallWaiters_only sW 9), ((ob 2), (tx "FIRST_EXCEPTION")), { tape := [ok (ob 1), {}, ok (ob 3), ok (ob 2), ok (ob 1), {}] }
/-- A `_create_and_install_waiters` that counts the cancelled futures as pending -/
theorem createAndInstallWaiters_wrong2 : Refuted (createAndInstallWaiters_only sW 9) (createAndInstallWaiters_w2 sW 9) :=
  bad (createAndInstallWaiters_only sW 9), ((ob 5), (tx "no")), { tape := [ok (ob 2), item (ob 2), ok (tx "CANCELLED_AND_NOTIFIED"), {}, ok (.int (-1)), ok (ob 4)] }
/-- A `_create_and_install_waiters` that tells no future of the waiter -/
theorem createAndInstallWaiters_wrong3 : Refuted (createAndInstallWaiters_only sW 9) (createAndInstallWaiters_w3 sW 9) :=
  bad (createAndInstallWaiters_only sW 9), ((ob 5), (ob 4)), { tape := [yes, ok (ob 3), ok (ob 4), item (ob 3), ok (ob 3), err "ValueError" 2] }
/-- A `_create_and_install_waiters` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem createAndInstallWaiters_wrong4 : Refuted (createAndInstallWaiters_only sW 9) (createAndInstallWaiters (skip "_ == _" sW) 9) :=
  bad (createAndInstallWaiters_only sW 9), ((ob 1), (.at 0 [])), { tape := [err "KeyboardInterrupt" 1] }
/-- A `_yield_finished_futures` that removes another future than it yields -/
theorem yieldFinishedFutures_wrong1 : Refuted (yieldFinishedFutures_only sW 9) (yieldFinishedFutures_w1 sW 9) :=
  bad (yieldFinishedFutures_only sW 9), ((ob 0), (ob 5), (ob 3)), { tape := [yes, err "GeneratorExit" 1] }
/-- A `_yield_finished_futures` that leaves the future in the sets -/
theorem yieldFinishedFutures_wrong2 : Refuted (yieldFinishedFutures_only sW 9) (yieldFinishedFutures_w2 sW 9) :=
  bad (yieldFinishedFutures_only sW 9), ((ob 2), (ob 1), (ob 3)), { tape := [yes, ok (tx "finished"), ok (ob 2), item (ob 3), err "GeneratorExit" 2] }
/-- A `_yield_finished_futures` that leaves the waiter in the future -/
theorem yieldFinishedFutures_wrong3 : Refuted (yieldFinishedFutures_only sW 9) (yieldFinishedFutures_w3 sW 9) :=
  bad (yieldFinishedFutures_only sW 9), ((ob 1), (ob 0), (ob 3)), { tape := [yes, ok (tx "finished"), ok (ob 3), {}, ok (ob 3), ok (ob 1), ok (ob 1), ok (ob 1), err "GeneratorExit" 0] }
/-- A `_yield_finished_futures` that does not have the step `_.remove(_)`, as if it gave None, no or 0 -/
theorem yieldFinishedFutures_wrong4 : Refuted (yieldFinishedFutures_only sW 9) (yieldFinishedFutures (skip "_.remove(_)" sW) 9) :=
  bad (yieldFinishedFutures_only sW 9), ((ob 1), (ob 3), (ob 0)), { tape := [yes, ok (ob 0), ok (ob 4), item (ob 5), ok (ob 0), err "KeyboardInterrupt" 0] }
end PyLean.CoreLibs.FutMod
