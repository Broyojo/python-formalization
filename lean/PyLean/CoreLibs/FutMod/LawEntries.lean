import PyLean.Registry
import PyLean.CoreLibs.FutMod.FutThm
import PyLean.CoreLibs.FutMod.FutLawWrong
import PyLean.CoreLibs.FutMod.PoolLaw

/-! Laws of Lib/concurrent/futures: `Future` for all schedules, and what becomes of the futures in the queue of a thread pool -/

namespace PyLean.CoreLibs.FutMod
open PyLean.Registry

def lawEntries : List Entry := [
  { id := "futures-future-law", pyFile := "Lib/concurrent/futures/_base.py", pyFns := ["Future.set_result", "Future.set_exception", "Future.cancel", "Future.set_running_or_notify_cancel", "Future.result", "Future.__get_result"]
    statement := "A new `Future`, with calls of `set_result`, `set_exception`, `cancel`, `set_running_or_notify_cancel` and `result` (without a timeout, or with any whole number) by any threads. The outcome is what the state shows: cancelled, a result, or an exception. Once a call that depends on the outcome has ended the outcome never changes: `set_result(v)` gives None only if the outcome is the result v from then on, and `set_exception(e)` only if it is the exception e (with None for e it is the result None); at most one of all these calls gives None, and each other raises an InvalidStateError when the future has an outcome. `cancel` gives True only if the outcome is cancelled, else False. `set_running_or_notify_cancel` gives True, or False only if the outcome is cancelled, or raises RuntimeError('Future in unexpected state'). `result` returns exactly the result, raises exactly the exception (a TypeError if it is no exception) or CancelledError, as the outcome says, or, only with a timeout, TimeoutError. When the lock is free and there is an outcome, no thread sleeps that has not been woken."
    source := "Lib/concurrent/futures/_base.py:359-376, 393-401, 424-459, 495-534, 536-549, 551-564", status := .proven, prop := ``FutureLaw, thm := some ``futureLaw_proven
    notes := "About all schedules: any number of threads, each with any sequence of these calls, in any order of their steps. A step is one read or change of a field or one call of the condition; what each thread asks for is computed by the mirrored bodies, the same as those of the rows, from the answers that it got so far (ThreadMod/Sched.lean), and the machine that the proof uses is proved to be these bodies (FutLink.lean). Limits: `_waiters` is empty and `_invoke_callbacks` is one step that does nothing, so nothing is said of callbacks, `wait` or `as_completed`; an exception class (not an instance) given to `set_exception`, which `raise` would call, is taken for something that is no exception; `repr` of the future is a fixed text; `__get_result` is not one step but its mirrored body. The condition is a model of `Condition` and not its body, for a thread that has the lock: `wait` starts to sleep and frees the lock in one step; its time, if it has a timeout, can end at any later moment; `notify_all` wakes all. The lock is taken by one thread at a time; that the real one is an RLock makes no difference, as no body takes it twice. No exception comes from outside between two steps, as KeyboardInterrupt would. `future_w1_refuted` to `future_w4_refuted` refute it for a `set_result` and a `set_exception` that do not refuse a finished future (`futureSetResult_w1`, `futureSetException_w1`), a `result` that gives None after its timeout (`futureResult_w1`) and a `cancel` that calls `notify()` for `notify_all()` (`futureCancel_w3`). Direct test, with the real `Condition` and random schedules: futures-future-law." },
  { id := "futures-init-failed", pyFile := "Lib/concurrent/futures/thread.py", pyFns := ["ThreadPoolExecutor._initializer_failed"]
    statement := "When `_initializer_failed` has ended, each future whose work item was in the queue is done."
    source := "Lib/concurrent/futures/thread.py:241-252", status := .refuted, prop := ``InitFailsAll, thm := some ``initFailsAll_refuted
    bug := some "corelibs-futures-init-failed-cancelled"
    notes := "False if one of them has been cancelled: `set_exception` raises InvalidStateError for it, and the futures behind it stay PENDING. The mirrored body runs on a queue of any futures in any states; `get_nowait`, `set_exception` and `cancel` are single steps that do to the state what their own bodies do. Known: python/cpython#164534, open." },
  { id := "futures-shutdown-cancel", pyFile := "Lib/concurrent/futures/thread.py", pyFns := ["ThreadPoolExecutor.shutdown"]
    statement := "When `shutdown(wait=False, cancel_futures=True)` has ended, each future whose work item was in the queue is in one of the two states that `wait` and `as_completed` count as done, CANCELLED_AND_NOTIFIED and FINISHED."
    source := "Lib/concurrent/futures/thread.py:254-273", status := .refuted, prop := ``ShutdownNotifies, thm := some ``shutdownNotifies_refuted
    bug := some "corelibs-futures-shutdown-cancel-wait"
    notes := "False for each future that was pending: it stays CANCELLED, and no worker gets it any more. The mirrored body runs on a queue as in futures-init-failed. Known: python/cpython#87893, #109934, #92001 and others, open." }]
end PyLean.CoreLibs.FutMod
