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

/-- A `_Waiter.__init__` that has no list -/
theorem waiterInit_wrong1 : Refuted (waiterInit_only sW) (waiterInit_w1 sW) :=
  bad (waiterInit_only sW), (ob 1), { tape := [ok (ob 4), ok (ob 4), err "OSError" 2] }
/-- A `_Waiter.__init__` that makes a condition in place of an event -/
theorem waiterInit_wrong2 : Refuted (waiterInit_only sW) (waiterInit_w2 sW) :=
  bad (waiterInit_only sW), (ob 0), { tape := [err "OSError" 2] }
/-- A `_Waiter.__init__` that does not have the step `threading.Event()`, as if it gave None, no or 0 -/
theorem waiterInit_wrong3 : Refuted (waiterInit_only sW) (waiterInit (skip "threading.Event()" sW)) :=
  bad (waiterInit_only sW), (ob 0), { tape := [err "OSError" 2] }
/-- A `_Waiter.add_result` that forgets the futures before -/
theorem waiterAddResult_wrong1 : Refuted (waiterAddResult_only sW) (waiterAddResult_w1 sW) :=
  bad (waiterAddResult_only sW), ((ob 5), (ob 4)), { tape := [err "OSError" 2] }
/-- A `_Waiter.add_result` that sets the event, which only the subclasses do -/
theorem waiterAddResult_wrong2 : Refuted (waiterAddResult_only sW) (waiterAddResult_w2 sW) :=
  bad (waiterAddResult_only sW), ((ob 3), (ob 4)), { tape := [ok (ob 4), ok (ob 5)] }
/-- A `_Waiter.add_result` that does not have the step `_.append(_)`, as if it gave None, no or 0 -/
theorem waiterAddResult_wrong3 : Refuted (waiterAddResult_only sW) (waiterAddResult (skip "_.append(_)" sW)) :=
  bad (waiterAddResult_only sW), ((ob 3), (ob 4)), { tape := [ok (ob 4), ok (ob 5)] }
/-- A `_Waiter.add_exception` that forgets the futures before -/
theorem waiterAddException_wrong1 : Refuted (waiterAddException_only sW) (waiterAddException_w1 sW) :=
  bad (waiterAddException_only sW), ((ob 1), (ob 4)), { tape := [err "OSError" 0] }
/-- A `_Waiter.add_exception` that sets the event, which only the subclasses do -/
theorem waiterAddException_wrong2 : Refuted (waiterAddException_only sW) (waiterAddException_w2 sW) :=
  bad (waiterAddException_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 5)] }
/-- A `_Waiter.add_exception` that does not have the step `_.append(_)`, as if it gave None, no or 0 -/
theorem waiterAddException_wrong3 : Refuted (waiterAddException_only sW) (waiterAddException (skip "_.append(_)" sW)) :=
  bad (waiterAddException_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 5)] }
/-- A `_Waiter.add_cancelled` that forgets the futures before -/
theorem waiterAddCancelled_wrong1 : Refuted (waiterAddCancelled_only sW) (waiterAddCancelled_w1 sW) :=
  bad (waiterAddCancelled_only sW), ((ob 3), (ob 2)), { tape := [err "KeyboardInterrupt" 0] }
/-- A `_Waiter.add_cancelled` that sets the event, which only the subclasses do -/
theorem waiterAddCancelled_wrong2 : Refuted (waiterAddCancelled_only sW) (waiterAddCancelled_w2 sW) :=
  bad (waiterAddCancelled_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 2), ok (ob 1)] }
/-- A `_Waiter.add_cancelled` that does not have the step `_.append(_)`, as if it gave None, no or 0 -/
theorem waiterAddCancelled_wrong3 : Refuted (waiterAddCancelled_only sW) (waiterAddCancelled (skip "_.append(_)" sW)) :=
  bad (waiterAddCancelled_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 2), ok (ob 1)] }
/-- A `_AsCompletedWaiter.__init__` that has no event and no list -/
theorem asWaiterInit_wrong1 : Refuted (asWaiterInit_only sW) (asWaiterInit_w1 sW) :=
  bad (asWaiterInit_only sW), (ob 1), { tape := [err "OSError" 1] }
/-- A `_AsCompletedWaiter.__init__` that makes a lock that one can take twice -/
theorem asWaiterInit_wrong2 : Refuted (asWaiterInit_only sW) (asWaiterInit_w2 sW) :=
  bad (asWaiterInit_only sW), (ob 2), { tape := [ok (ob 5), err "OSError" 1] }
/-- A `_AsCompletedWaiter.__init__` that does not have the step `super(_AsCompletedWaiter, _).__init__()`, as if it gave None, no or 0 -/
theorem asWaiterInit_wrong3 : Refuted (asWaiterInit_only sW) (asWaiterInit (skip "super(_AsCompletedWaiter, _).__init__()" sW)) :=
  bad (asWaiterInit_only sW), (ob 1), { tape := [err "OSError" 1] }
/-- A `_AsCompletedWaiter.add_result` that does not wake the one who waits -/
theorem asWaiterAddResult_wrong1 : Refuted (asWaiterAddResult_only sW) (asWaiterAddResult_w1 sW) :=
  bad (asWaiterAddResult_only sW), ((ob 0), (ob 0)), { tape := [ok (ob 1), ok (ob 2), ok (ob 5), err "OSError" 2, err "OSError" 1] }
/-- A `_AsCompletedWaiter.add_result` that adds the future after the lock is free again -/
theorem asWaiterAddResult_wrong2 : Refuted (asWaiterAddResult_only sW) (asWaiterAddResult_w2 sW) :=
  bad (asWaiterAddResult_only sW), ((ob 0), (ob 5)), { tape := [ok (ob 4), ok (ob 3), err "ValueError" 2, ok (ob 0)] }
/-- A `_AsCompletedWaiter.add_result` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem asWaiterAddResult_wrong3 : Refuted (asWaiterAddResult_only sW) (asWaiterAddResult (skip "_.__enter__()" sW)) :=
  bad (asWaiterAddResult_only sW), ((ob 3), (ob 3)), { tape := [ok (ob 1), err "OSError" 1] }
/-- A `_AsCompletedWaiter.add_exception` that does not wake the one who waits -/
theorem asWaiterAddException_wrong1 : Refuted (asWaiterAddException_only sW) (asWaiterAddException_w1 sW) :=
  bad (asWaiterAddException_only sW), ((ob 2), (ob 3)), { tape := [ok (ob 1), ok (ob 4), ok (ob 0), err "OSError" 0, ok (ob 2)] }
/-- A `_AsCompletedWaiter.add_exception` that adds the future after the lock is free again -/
theorem asWaiterAddException_wrong2 : Refuted (asWaiterAddException_only sW) (asWaiterAddException_w2 sW) :=
  bad (asWaiterAddException_only sW), ((ob 5), (ob 2)), { tape := [ok (ob 5), ok (ob 0), err "KeyboardInterrupt" 0, ok (ob 5)] }
/-- A `_AsCompletedWaiter.add_exception` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem asWaiterAddException_wrong3 : Refuted (asWaiterAddException_only sW) (asWaiterAddException (skip "_.__enter__()" sW)) :=
  bad (asWaiterAddException_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 0), err "OSError" 0] }
/-- A `_AsCompletedWaiter.add_cancelled` that does not wake the one who waits -/
theorem asWaiterAddCancelled_wrong1 : Refuted (asWaiterAddCancelled_only sW) (asWaiterAddCancelled_w1 sW) :=
  bad (asWaiterAddCancelled_only sW), ((ob 2), (ob 2)), { tape := [ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 4)] }
/-- A `_AsCompletedWaiter.add_cancelled` that adds the future after the lock is free again -/
theorem asWaiterAddCancelled_wrong2 : Refuted (asWaiterAddCancelled_only sW) (asWaiterAddCancelled_w2 sW) :=
  bad (asWaiterAddCancelled_only sW), ((ob 0), (ob 4)), { tape := [ok (ob 5), ok (ob 3), err "OSError" 2, ok (ob 1)] }
/-- A `_AsCompletedWaiter.add_cancelled` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem asWaiterAddCancelled_wrong3 : Refuted (asWaiterAddCancelled_only sW) (asWaiterAddCancelled (skip "_.__enter__()" sW)) :=
  bad (asWaiterAddCancelled_only sW), ((ob 5), (ob 1)), { tape := [ok (ob 3), err "OSError" 1] }
/-- A `_FirstCompletedWaiter.add_result` that does not wake the one who waits -/
theorem firstWaiterAddResult_wrong1 : Refuted (firstWaiterAddResult_only sW) (firstWaiterAddResult_w1 sW) :=
  bad (firstWaiterAddResult_only sW), ((ob 3), (ob 2)), { tape := [ok (ob 3), err "ValueError" 2] }
/-- A `_FirstCompletedWaiter.add_result` that wakes the one who waits before the future is in the list -/
theorem firstWaiterAddResult_wrong2 : Refuted (firstWaiterAddResult_only sW) (firstWaiterAddResult_w2 sW) :=
  bad (firstWaiterAddResult_only sW), ((ob 2), (ob 2)), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_FirstCompletedWaiter.add_result` that does not have the step `super().add_result(_)`, as if it gave None, no or 0 -/
theorem firstWaiterAddResult_wrong3 : Refuted (firstWaiterAddResult_only sW) (firstWaiterAddResult (skip "super().add_result(_)" sW)) :=
  bad (firstWaiterAddResult_only sW), ((ob 2), (ob 2)), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_FirstCompletedWaiter.add_exception` that does not wake the one who waits -/
theorem firstWaiterAddException_wrong1 : Refuted (firstWaiterAddException_only sW) (firstWaiterAddException_w1 sW) :=
  bad (firstWaiterAddException_only sW), ((ob 2), (ob 1)), { tape := [ok (ob 1), err "KeyboardInterrupt" 0] }
/-- A `_FirstCompletedWaiter.add_exception` that wakes the one who waits before the future is in the list -/
theorem firstWaiterAddException_wrong2 : Refuted (firstWaiterAddException_only sW) (firstWaiterAddException_w2 sW) :=
  bad (firstWaiterAddException_only sW), ((ob 3), (ob 5)), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_FirstCompletedWaiter.add_exception` that does not have the step `super().add_exception(_)`, as if it gave None, no or 0 -/
theorem firstWaiterAddException_wrong3 : Refuted (firstWaiterAddException_only sW) (firstWaiterAddException (skip "super().add_exception(_)" sW)) :=
  bad (firstWaiterAddException_only sW), ((ob 3), (ob 5)), { tape := [err "KeyboardInterrupt" 2] }
/-- A `_FirstCompletedWaiter.add_cancelled` that does not wake the one who waits -/
theorem firstWaiterAddCancelled_wrong1 : Refuted (firstWaiterAddCancelled_only sW) (firstWaiterAddCancelled_w1 sW) :=
  bad (firstWaiterAddCancelled_only sW), ((ob 1), (ob 5)), { tape := [ok (ob 2), err "ValueError" 0] }
/-- A `_FirstCompletedWaiter.add_cancelled` that wakes the one who waits before the future is in the list -/
theorem firstWaiterAddCancelled_wrong2 : Refuted (firstWaiterAddCancelled_only sW) (firstWaiterAddCancelled_w2 sW) :=
  bad (firstWaiterAddCancelled_only sW), ((ob 4), (ob 1)), { tape := [err "ValueError" 1] }
/-- A `_FirstCompletedWaiter.add_cancelled` that does not have the step `super().add_cancelled(_)`, as if it gave None, no or 0 -/
theorem firstWaiterAddCancelled_wrong3 : Refuted (firstWaiterAddCancelled_only sW) (firstWaiterAddCancelled (skip "super().add_cancelled(_)" sW)) :=
  bad (firstWaiterAddCancelled_only sW), ((ob 4), (ob 1)), { tape := [err "ValueError" 1] }
/-- A `_AllCompletedWaiter.__init__` that has no event and no list -/
theorem allWaiterInit_wrong1 : Refuted (allWaiterInit_only sW) (allWaiterInit_w1 sW) :=
  bad (allWaiterInit_only sW), ((ob 2), (.int 0), (.at 1 [1])), { tape := [ok (ob 3), ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 3)] }
/-- A `_AllCompletedWaiter.__init__` that never stops at an exception -/
theorem allWaiterInit_wrong2 : Refuted (allWaiterInit_only sW) (allWaiterInit_w2 sW) :=
  bad (allWaiterInit_only sW), ((ob 2), (ob 3), (.at 1 [1])), { tape := [ok (ob 4), err "ValueError" 2] }
/-- A `_AllCompletedWaiter.__init__` that does not have the step `threading.Lock()`, as if it gave None, no or 0 -/
theorem allWaiterInit_wrong3 : Refuted (allWaiterInit_only sW) (allWaiterInit (skip "threading.Lock()" sW)) :=
  bad (allWaiterInit_only sW), ((ob 0), (.int 2), (ob 0)), { tape := [ok (ob 1), ok (ob 2), err "OSError" 2] }
/-- A `_AllCompletedWaiter._decrement_pending_calls` that wakes the one who waits while futures are pending -/
theorem allWaiterDecrementPendingCalls_wrong1 : Refuted (allWaiterDecrementPendingCalls_only sW) (allWaiterDecrementPendingCalls_w1 sW) :=
  bad (allWaiterDecrementPendingCalls_only sW), (ob 2), { tape := [ok (ob 1), ok (ob 1), ok (.int (-1)), ok (ob 4), ok (.int 2), ok (ob 2)] }
/-- A `_AllCompletedWaiter._decrement_pending_calls` that does not count -/
theorem allWaiterDecrementPendingCalls_wrong2 : Refuted (allWaiterDecrementPendingCalls_only sW) (allWaiterDecrementPendingCalls_w2 sW) :=
  bad (allWaiterDecrementPendingCalls_only sW), (ob 1), { tape := [ok (ob 2), ok (ob 0), ok (ob 5), err "OSError" 2, ok (ob 5)] }
/-- A `_AllCompletedWaiter._decrement_pending_calls` that does not have the step `_.__enter__()`, as if it gave None, no or 0 -/
theorem allWaiterDecrementPendingCalls_wrong3 : Refuted (allWaiterDecrementPendingCalls_only sW) (allWaiterDecrementPendingCalls (skip "_.__enter__()" sW)) :=
  bad (allWaiterDecrementPendingCalls_only sW), (ob 2), { tape := [ok (ob 0), err "ValueError" 2] }
/-- A `_AllCompletedWaiter.add_result` that wakes the one who waits at the first result -/
theorem allWaiterAddResult_wrong1 : Refuted (allWaiterAddResult_only sW) (allWaiterAddResult_w1 sW) :=
  bad (allWaiterAddResult_only sW), ((ob 5), (ob 5)), { tape := [ok (ob 1), ok (ob 5)] }
/-- A `_AllCompletedWaiter.add_result` that does not add the future -/
theorem allWaiterAddResult_wrong2 : Refuted (allWaiterAddResult_only sW) (allWaiterAddResult_w2 sW) :=
  bad (allWaiterAddResult_only sW), ((ob 1), (ob 3)), { tape := [err "OSError" 2] }
/-- A `_AllCompletedWaiter.add_result` that does not have the step `super().add_result(_)`, as if it gave None, no or 0 -/
theorem allWaiterAddResult_wrong3 : Refuted (allWaiterAddResult_only sW) (allWaiterAddResult (skip "super().add_result(_)" sW)) :=
  bad (allWaiterAddResult_only sW), ((ob 1), (ob 3)), { tape := [err "OSError" 2] }
/-- A `_AllCompletedWaiter.add_exception` that stops at an exception if it was told not to -/
theorem allWaiterAddException_wrong1 : Refuted (allWaiterAddException_only sW) (allWaiterAddException_w1 sW) :=
  bad (allWaiterAddException_only sW), ((ob 0), (ob 5)), { tape := [ok (ob 3), ok (.at 1 [0]), ok (ob 5)] }
/-- A `_AllCompletedWaiter.add_exception` that never stops at an exception -/
theorem allWaiterAddException_wrong2 : Refuted (allWaiterAddException_only sW) (allWaiterAddException_w2 sW) :=
  bad (allWaiterAddException_only sW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (.at 1 [1]), err "OSError" 2] }
/-- A `_AllCompletedWaiter.add_exception` that does not have the step `super().add_exception(_)`, as if it gave None, no or 0 -/
theorem allWaiterAddException_wrong3 : Refuted (allWaiterAddException_only sW) (allWaiterAddException (skip "super().add_exception(_)" sW)) :=
  bad (allWaiterAddException_only sW), ((ob 0), (ob 3)), { tape := [err "OSError" 1] }
end PyLean.CoreLibs.FutMod
