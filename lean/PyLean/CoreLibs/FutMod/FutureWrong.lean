import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.FutMod.Tape0
import PyLean.CoreLibs.FutMod.FutureSpec
import PyLean.CoreLibs.FutMod.FutureWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_result_or_cancel` that does not cancel the future -/
theorem resultOrCancel_wrong1 : Refuted (resultOrCancel_only sW) (resultOrCancel_w1 sW) :=
  bad (resultOrCancel_only sW), ((ob 4), (some (.int 0))), { tape := [ok (ob 4), ok (ob 2)] }
/-- A `_result_or_cancel` that does not pass the timeout on -/
theorem resultOrCancel_wrong2 : Refuted (resultOrCancel_only sW) (resultOrCancel_w2 sW) :=
  bad (resultOrCancel_only sW), ((ob 4), (some (.int 0))), { tape := [ok (ob 4), ok (ob 2)] }
/-- A `_result_or_cancel` that does not have the step `_.result(_)`, as if it gave None, no or 0 -/
theorem resultOrCancel_wrong3 : Refuted (resultOrCancel_only sW) (resultOrCancel (skip "_.result(_)" sW)) :=
  bad (resultOrCancel_only sW), ((ob 4), (some (.int 0))), { tape := [ok (ob 4), ok (ob 2)] }
/-- A `Future.__init__` that starts in the running state -/
theorem futureInit_wrong1 : Refuted (futureInit_only sW) (futureInit_w1 sW) :=
  bad (futureInit_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3), err "ValueError" 2] }
/-- A `Future.__init__` that has no list of callbacks -/
theorem futureInit_wrong2 : Refuted (futureInit_only sW) (futureInit_w2 sW) :=
  bad (futureInit_only sW), (ob 0), { tape := [ok (ob 1), ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 4), ok (ob 0), err "OSError" 2] }
/-- A `Future.__init__` that does not have the step `[]`, as if it gave None, no or 0 -/
theorem futureInit_wrong3 : Refuted (futureInit_only sW) (futureInit (skip "[]" sW)) :=
  bad (futureInit_only sW), (ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 4), ok (ob 1), err "ValueError" 2] }
/-- A `Future._invoke_callbacks` that lets the exception of a callback out -/
theorem futureInvokeCallbacks_wrong1 : Refuted (futureInvokeCallbacks_only sW 9) (futureInvokeCallbacks_w1 sW 9) :=
  bad (futureInvokeCallbacks_only sW 9), (ob 5), { tape := [ok (ob 0), ok (ob 4), item (ob 1), err "OSError" 1, err "OSError" 0] }
/-- A `Future._invoke_callbacks` that does not give the future to the callback -/
theorem futureInvokeCallbacks_wrong2 : Refuted (futureInvokeCallbacks_only sW 9) (futureInvokeCallbacks_w2 sW 9) :=
  bad (futureInvokeCallbacks_only sW 9), (ob 1), { tape := [ok (ob 1), ok (ob 0), item (ob 3), err "GeneratorExit" 2] }
/-- A `Future._invoke_callbacks` that catches KeyboardInterrupt -/
theorem futureInvokeCallbacks_wrong3 : Refuted (futureInvokeCallbacks_only sW 9) (futureInvokeCallbacks_w3 sW 9) :=
  bad (futureInvokeCallbacks_only sW 9), (ob 1), { tape := [ok (ob 1), ok (ob 0), item (ob 3), err "GeneratorExit" 2] }
/-- A `Future._invoke_callbacks` that does not have the step `_(_)`, as if it gave None, no or 0 -/
theorem futureInvokeCallbacks_wrong4 : Refuted (futureInvokeCallbacks_only sW 9) (futureInvokeCallbacks (skip "_(_)" sW) 9) :=
  bad (futureInvokeCallbacks_only sW 9), (ob 1), { tape := [ok (ob 1), ok (ob 0), item (ob 3), err "GeneratorExit" 2] }
/-- A `Future.__repr__` that looks at the result to know if there is an exception -/
theorem futureRepr_wrong1 : Refuted (futureRepr_only sW) (futureRepr_w1 sW) :=
  bad (futureRepr_only sW), (ob 3), { tape := [ok (ob 4), ok (ob 0), ok (tx "FINISHED"), err "OSError" 0, ok (ob 3)] }
/-- A `Future.__repr__` that shows the result itself -/
theorem futureRepr_wrong2 : Refuted (futureRepr_only sW) (futureRepr_w2 sW) :=
  bad (futureRepr_only sW), (ob 5), { tape := [ok (ob 4), ok (ob 2), ok (tx "FINISHED"), ok (.at 0 []), ok (ob 0), ok (tx "Future"), ok (ob 4), ok (ob 4), ok (tx "RUNNING"), ok (tx "pending"), ok (.at 0 []), ok (ob 0)] }
/-- A `Future.__repr__` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureRepr_wrong3 : Refuted (futureRepr_only sW) (futureRepr (skip "_.__enter__()" sW)) :=
  bad (futureRepr_only sW), (ob 3), { tape := [ok (ob 3), err "KeyboardInterrupt" 1] }
/-- A `Future.cancel` that cancels a running future -/
theorem futureCancel_wrong1 : Refuted (futureCancel_only sW) (futureCancel_w1 sW) :=
  bad (futureCancel_only sW), (ob 3), { tape := [ok (ob 4), ok (ob 4), ok (tx "RUNNING"), ok (ob 4)] }
/-- A `Future.cancel` that does not call the callbacks -/
theorem futureCancel_wrong2 : Refuted (futureCancel_only sW) (futureCancel_w2 sW) :=
  bad (futureCancel_only sW), (ob 2), { tape := [ok (ob 5), ok (ob 0), ok (tx "PENDING"), ok (tx "FINISHED"), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 3)] }
/-- A `Future.cancel` that wakes only one of those who wait -/
theorem futureCancel_wrong3 : Refuted (futureCancel_only sW) (futureCancel_w3 sW) :=
  bad (futureCancel_only sW), (ob 2), { tape := [ok (ob 5), ok (ob 0), ok (tx "PENDING"), ok (tx "FINISHED"), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 3)] }
/-- A `Future.cancel` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureCancel_wrong4 : Refuted (futureCancel_only sW) (futureCancel (skip "_.__enter__()" sW)) :=
  bad (futureCancel_only sW), (ob 4), { tape := [ok (ob 4), err "ValueError" 1] }
/-- A `Future.cancelled` that forgets the state after the notification -/
theorem futureCancelled_wrong1 : Refuted (futureCancelled_only sW) (futureCancelled_w1 sW) :=
  bad (futureCancelled_only sW), (ob 3), { tape := [ok (ob 4), ok (ob 5), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 4)] }
/-- A `Future.cancelled` that does not take the lock -/
theorem futureCancelled_wrong2 : Refuted (futureCancelled_only sW) (futureCancelled_w2 sW) :=
  bad (futureCancelled_only sW), (ob 3), { tape := [err "OSError" 2] }
/-- A `Future.cancelled` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureCancelled_wrong3 : Refuted (futureCancelled_only sW) (futureCancelled (skip "_.__enter__()" sW)) :=
  bad (futureCancelled_only sW), (ob 3), { tape := [ok (ob 4), ok (ob 5), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 4)] }
/-- A `Future.running` that asks for another state -/
theorem futureRunning_wrong1 : Refuted (futureRunning_only sW) (futureRunning_w1 sW) :=
  bad (futureRunning_only sW), (ob 2), { tape := [ok (ob 5), ok (ob 4), ok (tx "PENDING"), ok (ob 2)] }
/-- A `Future.running` that does not take the lock -/
theorem futureRunning_wrong2 : Refuted (futureRunning_only sW) (futureRunning_w2 sW) :=
  bad (futureRunning_only sW), (ob 0), { tape := [err "ValueError" 1] }
/-- A `Future.running` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureRunning_wrong3 : Refuted (futureRunning_only sW) (futureRunning (skip "_.__enter__()" sW)) :=
  bad (futureRunning_only sW), (ob 5), { tape := [ok (ob 3), err "KeyboardInterrupt" 1] }
/-- A `Future.done` that is not done when it is cancelled -/
theorem futureDone_wrong1 : Refuted (futureDone_only sW) (futureDone_w1 sW) :=
  bad (futureDone_only sW), (ob 3), { tape := [ok (ob 5), ok (ob 5), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 4)] }
/-- A `Future.done` that does not take the lock -/
theorem futureDone_wrong2 : Refuted (futureDone_only sW) (futureDone_w2 sW) :=
  bad (futureDone_only sW), (ob 4), { tape := [err "ValueError" 0] }
/-- A `Future.done` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureDone_wrong3 : Refuted (futureDone_only sW) (futureDone (skip "_.__enter__()" sW)) :=
  bad (futureDone_only sW), (ob 1), { tape := [ok (ob 5), err "OSError" 1] }
/-- A `Future.__get_result` that asks for the truth of the exception -/
theorem futureGetResult_wrong1 : Refuted (futureGetResult_only sW) (futureGetResult_w1 sW) :=
  bad (futureGetResult_only sW), (ob 0), { tape := [ok (ob 2), ok (errV "ValueError" 1)] }
/-- A `Future.__get_result` that gives the exception as a value -/
theorem futureGetResult_wrong2 : Refuted (futureGetResult_only sW) (futureGetResult_w2 sW) :=
  bad (futureGetResult_only sW), (ob 1), { tape := [ok (errV "ValueError" 1), ok (errV "ValueError" 2)] }
/-- A `Future.__get_result` that asks for another attribute than `_result` -/
theorem futureGetResult_wrong3 : Refuted (futureGetResult_only sW) (futureGetResult (swap "_result" "other" sW)) :=
  bad (futureGetResult_only sW), (ob 4), { tape := [ok (.at 0 []), ok (.at 0 [])] }
/-- A `Future.add_done_callback` that keeps a callback of a cancelled future that nobody will call -/
theorem futureAddDoneCallback_wrong1 : Refuted (futureAddDoneCallback_only sW) (futureAddDoneCallback_w1 sW) :=
  bad (futureAddDoneCallback_only sW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (ob 1), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 5), ok (ob 3)] }
/-- A `Future.add_done_callback` that calls the callback at once too when the future is not done -/
theorem futureAddDoneCallback_wrong2 : Refuted (futureAddDoneCallback_only sW) (futureAddDoneCallback_w2 sW) :=
  bad (futureAddDoneCallback_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 4), ok (ob 4), ok (tx "PENDING"), ok (ob 3), ok (ob 2), ok (ob 3)] }
/-- A `Future.add_done_callback` that catches KeyboardInterrupt -/
theorem futureAddDoneCallback_wrong3 : Refuted (futureAddDoneCallback_only sW) (futureAddDoneCallback_w3 sW) :=
  bad (futureAddDoneCallback_only sW), ((ob 2), (ob 3)), { tape := [ok (ob 5), ok (ob 2), ok (tx "FINISHED"), ok (ob 1), err "KeyboardInterrupt" 1] }
/-- A `Future.add_done_callback` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureAddDoneCallback_wrong4 : Refuted (futureAddDoneCallback_only sW) (futureAddDoneCallback (skip "_.__enter__()" sW)) :=
  bad (futureAddDoneCallback_only sW), ((ob 4), (ob 5)), { tape := [ok (ob 5), err "ValueError" 0] }
/-- A `Future.result` that gives None after the timeout -/
theorem futureResult_wrong1 : Refuted (futureResult_only sW) (futureResult_w1 sW) :=
  bad (futureResult_only sW), ((ob 4), (some (.int 5))), { tape := [ok (ob 0), ok (ob 3), ok (tx "RUNNING"), ok (tx "CANCELLED"), ok (ob 2), ok (ob 5), ok (tx "FINISHED"), ok (tx "RUNNING"), ok (ob 0)] }
/-- A `Future.result` that does not pass the timeout on -/
theorem futureResult_wrong2 : Refuted (futureResult_only sW) (futureResult_w2 sW) :=
  bad (futureResult_only sW), ((ob 3), none), { tape := [ok (ob 3), ok (ob 2), ok (tx "FINISHED"), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 4), err "KeyboardInterrupt" 0, err "KeyboardInterrupt" 0] }
/-- A `Future.result` that raises after the timeout also if the result is there -/
theorem futureResult_wrong3 : Refuted (futureResult_only sW) (futureResult_w3 sW) :=
  bad (futureResult_only sW), ((ob 2), (some (.int 0))), { tape := [ok (ob 2), ok (ob 5), ok (tx "FINISHED"), ok (tx "RUNNING"), ok (ob 1), ok (ob 0), ok (tx "CANCELLED_AND_NOTIFIED"), ok (ob 3)] }
/-- A `Future.result` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureResult_wrong4 : Refuted (futureResult_only sW) (futureResult (skip "_.__enter__()" sW)) :=
  bad (futureResult_only sW), ((ob 1), (some (.int 0))), { tape := [ok (ob 5), err "ValueError" 2] }
/-- A `Future.exception` that gives None after the timeout, as if there were no exception -/
theorem futureExceptionOf_wrong1 : Refuted (futureExceptionOf_only sW) (futureExceptionOf_w1 sW) :=
  bad (futureExceptionOf_only sW), ((ob 4), (some (.int 0))), { tape := [ok (ob 5), ok (ob 2), ok (tx "FINISHED"), ok (tx "RUNNING"), ok (ob 2), ok (ob 2), ok (tx "FINISHED"), ok (tx "PENDING"), ok (ob 3)] }
/-- A `Future.exception` that does not pass the timeout on -/
theorem futureExceptionOf_wrong2 : Refuted (futureExceptionOf_only sW) (futureExceptionOf_w2 sW) :=
  bad (futureExceptionOf_only sW), ((ob 1), (some (.int 5))), { tape := [ok (ob 0), ok (ob 0), ok (tx "RUNNING"), ok (tx "RUNNING"), ok (ob 1), err "ValueError" 0, ok (ob 4)] }
/-- A `Future.exception` that gives the result -/
theorem futureExceptionOf_wrong3 : Refuted (futureExceptionOf_only sW) (futureExceptionOf_w3 sW) :=
  bad (futureExceptionOf_only sW), ((ob 5), (some (.int 0))), { tape := [ok (ob 1), ok (ob 1), ok (tx "PENDING"), ok (tx "FINISHED"), ok (errV "KeyboardInterrupt" 1), ok (ob 0)] }
/-- A `Future.exception` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureExceptionOf_wrong4 : Refuted (futureExceptionOf_only sW) (futureExceptionOf (skip "_.__enter__()" sW)) :=
  bad (futureExceptionOf_only sW), ((ob 5), (some (.at 0 []))), { tape := [ok (ob 5), err "ValueError" 1] }
/-- A `Future.set_running_or_notify_cancel` that leaves the state CANCELLED -/
theorem futureSetRunningOrNotifyCancel_wrong1 : Refuted (futureSetRunningOrNotifyCancel_only sW 9) (futureSetRunningOrNotifyCancel_w1 sW 9) :=
  bad (futureSetRunningOrNotifyCancel_only sW 9), (ob 0), { tape := [ok (ob 1), ok (ob 3), ok (tx "CANCELLED"), err "ValueError" 2, err "ValueError" 1] }
/-- A `Future.set_running_or_notify_cancel` that tells no waiter -/
theorem futureSetRunningOrNotifyCancel_wrong2 : Refuted (futureSetRunningOrNotifyCancel_only sW 9) (futureSetRunningOrNotifyCancel_w2 sW 9) :=
  bad (futureSetRunningOrNotifyCancel_only sW 9), (ob 4), { tape := [ok (ob 5), ok (ob 5), ok (tx "CANCELLED"), ok (ob 3), ok (ob 4), ok (ob 0), item (ob 1), ok (ob 4), {}, ok (ob 0)] }
/-- A `Future.set_running_or_notify_cancel` that gives False for a future that runs already -/
theorem futureSetRunningOrNotifyCancel_wrong3 : Refuted (futureSetRunningOrNotifyCancel_only sW 9) (futureSetRunningOrNotifyCancel_w3 sW 9) :=
  bad (futureSetRunningOrNotifyCancel_only sW 9), (ob 3), { tape := [ok (ob 2), ok (ob 5), ok (tx "RUNNING"), ok (tx "CANCELLED"), ok (ob 1), ok (tx "PENDING"), ok (ob 0), ok (ob 0)] }
/-- A `Future.set_running_or_notify_cancel` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem futureSetRunningOrNotifyCancel_wrong4 : Refuted (futureSetRunningOrNotifyCancel_only sW 9) (futureSetRunningOrNotifyCancel (skip "_.__enter__()" sW) 9) :=
  bad (futureSetRunningOrNotifyCancel_only sW 9), (ob 5), { tape := [ok (ob 4), err "KeyboardInterrupt" 2] }
end PyLean.CoreLibs.FutMod
