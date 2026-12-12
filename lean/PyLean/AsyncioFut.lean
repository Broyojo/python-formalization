import PyLean.Registry
import PyLean.AsyncioFut.Model
import PyLean.AsyncioFut.Refute
import PyLean.AsyncioFut.Counter
import PyLean.AsyncioFut.HOps

/-!
asyncio's `Future` and `Task`, both twins (`Modules/_asynciomodule.c`, `Lib/asyncio/futures.py`,
`Lib/asyncio/tasks.py`), CPython 3.15.2. Model and scope: `AsyncioFut/Model.lean`.

Scope: one thread; loops are `FakeLoop`s whose `call_soon` is a user hook and whose `get_debug`
is False (no source tracebacks); futures are always created with an explicit loop; contexts,
`_asyncio_awaited_by`, eager tasks, `__del__`/finalizers and task names are not modelled. Task
construction is abstracted (`taskInit`: no coroutine check, no registration), so no entry credits
`Task.__init__`. User code (`__eq__`, done callbacks, `call_soon`, exception-class constructors,
coroutines) is scripted and may re-enter any modelled operation.
-/

namespace PyLean.AsyncioFut

open PyLean.Registry

def entries : List Entry := [
  { id := "asynciofut-c-outcome-final", pyFile := "Modules/_asynciomodule.c"
    pyFns := []
    statement := "For every program of C Future/Task operations with re-entrant user code, a done _CFuture never changes its (state, result, exception) again."
    source := "set_result/set_exception/cancel docstrings (futures.py:157-161, 262-265, 274-277; same C docstrings)"
    status := .open, prop := ``OutcomeFinalC
    notes := "Open: needs an invariant over runOp (every writer of st/result/exc is guarded by a PENDING check after the last call into user code; the C set_exception re-checks after the class call). The difftest checks agreement, not this invariant." },
  { id := "asynciofut-py-outcome-final", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.__init__", "Future.set_exception", "Future.set_result", "Future.__schedule_callbacks"]
    statement := "For every program of pure-Python Future operations with re-entrant user code, a done _PyFuture never changes its (state, result, exception) again."
    source := "set_result/set_exception/cancel docstrings (futures.py:157-161, 262-265, 274-277)"
    status := .refuted, prop := ``OutcomeFinalPy, thm := some ``outcomeFinalPy_refuted
    bug := some "asynciofut-py-set-exception-reentrant-overwrites"
    notes := "set_exception(E) where E.__init__ calls fut.set_result(7): the state check (futures.py:279-280) runs before the class call (:281-282) and is not repeated, so the finished future's result is replaced by the exception. C re-checks (_asynciomodule.c future_set_exception) and raises InvalidStateError. Smoke-tested on 3.15.2 and main." },
  { id := "asynciofut-c-no-lost-callback", pyFile := "Modules/_asynciomodule.c"
    pyFns := ["future_init", "_asyncio_Future_add_done_callback_impl", "future_add_done_callback",
      "_asyncio_Future_remove_done_callback_impl", "_asyncio_Future_set_result_impl", "future_set_result",
      "future_schedule_callbacks"]
    statement := "For every program with re-entrant __eq__ and callbacks in which no call_soon raises, every callback added to a pending _CFuture is scheduled when it completes unless remove_done_callback compared it equal to its argument."
    source := "add_done_callback/remove_done_callback docstrings (futures.py:230-235, 246-249; same C docstrings)"
    status := .refuted, prop := ``NoLostCallbackC, thm := some ``noLostCallbackC_refuted
    bug := some "asynciofut-c-remove-done-callback-drops-callback"
    notes := "fut_callback0 = A, fut_callbacks = [X]; remove_done_callback(Y) with X == Y takes the len == 1 path; X.__eq__ adds callback L; the comparison answers true and Py_CLEAR(self->fut_callbacks) (_asynciomodule.c:1185) drops L, never compared. Smoke-tested on 3.15.2 and main (Python twin runs L)." },
  { id := "asynciofut-py-no-lost-callback", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.__init__", "Future.add_done_callback", "Future.remove_done_callback",
      "Future.set_result", "Future.__schedule_callbacks"]
    statement := "For every program with re-entrant __eq__ and callbacks in which no call_soon raises, every callback added to a pending _PyFuture is scheduled when it completes unless remove_done_callback compared it equal to its argument."
    source := "add_done_callback/remove_done_callback docstrings (futures.py:230-235, 246-249)"
    status := .refuted, prop := ``NoLostCallbackPy, thm := some ``noLostCallbackPy_refuted
    bug := some "asynciofut-py-remove-done-callback-drops-callback"
    notes := "Callbacks [A, B, C]; remove_done_callback(F) walks the live list (futures.py:251-253); B.__eq__ calls remove_done_callback(A), which rewrites the list in place to [B, C], and answers true; the outer walk ends early and writes back [A] (:254-256): C is lost and A, already removed, comes back. Smoke-tested on 3.15.2 and main (C twin runs C)." },
  { id := "asynciofut-c-result-after-set", pyFile := "Modules/_asynciomodule.c"
    pyFns := []
    statement := "In every reachable world, after set_result(v) succeeds on a _CFuture (not a task), result() returns v."
    source := "set_result/result docstrings (futures.py:199-204, 262-265)"
    status := .open, prop := ``ResultAfterSetC
    notes := "Open: needs that call_soon hooks run during set_result cannot change a finished C future's fields (the asynciofut-c-outcome-final invariant) and that fut_exception is NULL while pending." },
  { id := "asynciofut-py-result-after-set", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.__init__", "Future.set_exception", "Future.set_result", "Future.result"]
    statement := "In every reachable world, after set_result(v) succeeds on a _PyFuture (not a task), result() returns v."
    source := "set_result/result docstrings (futures.py:199-204, 262-265)"
    status := .refuted, prop := ``ResultAfterSetPy, thm := some ``resultAfterSetPy_refuted
    bug := some "asynciofut-py-set-exception-non-exception"
    notes := "set_exception(42) stores 42 in _exception (futures.py:290) before failing on 42.__traceback__ (:291); the future stays pending, set_result(1) succeeds, and result() raises AttributeError from 42.with_traceback (:211-212). C rejects 42 with TypeError before storing it. Smoke-tested on 3.15.2 and main." },
  { id := "asynciofut-twins-future", pyFile := "Modules/_asynciomodule.c"
    pyFns := ["future_init", "future_new_iter", "FutureIter_iternext", "FutureIter_am_send",
      "FutureIter_am_send_lock_held", "_asyncio_Future_set_result_impl", "future_set_result",
      "_asyncio_Future_result_impl", "future_get_result",
      "Future.__init__", "Future.__await__", "Future.set_result", "Future.result"]
    statement := "Every program of Future operations gives the same log (results, exceptions, coroutine inputs, handler errors) on _CFuture and _PyFuture."
    source := "invariant: C accelerator vs pure-Python twin (futures.py:305-306)"
    status := .refuted, prop := ``TwinAgreeFuture, thm := some ``twinAgreeFuture_refuted
    bug := some "asynciofut-twin-divergences"
    notes := "await iterator advanced again after the future finished: FutureIter still holds the future and returns the result again (_asynciomodule.c:1843-1847); the __await__ generator is exhausted and stops with None. The bug record lists the other twin differences the difftest normalises per flavour." },
  { id := "asynciofut-twins-task", pyFile := "Modules/_asynciomodule.c"
    pyFns := ["task_step", "task_step_impl", "task_step_handle_result_impl", "task_set_error_soon",
      "enter_task", "leave_task",
      "Task.__step", "Task.__step_run_and_handle_result", "_enter_task", "_leave_task"]
    statement := "Every program of Task operations gives the same log on _CTask and _PyTask."
    source := "invariant: C accelerator vs pure-Python twin (tasks.py:386-395)"
    status := .refuted, prop := ``TwinAgreeTask, thm := some ``twinAgreeTask_refuted
    bug := some "asynciofut-twin-divergences"
    notes := "A coroutine that yields its own task (bare yield): C tests result == task first (_asynciomodule.c:3206-3209) and throws 'Task cannot await on itself'; Python tests _asyncio_future_blocking first (tasks.py:318-347), which is False, and throws 'yield was used instead of yield from'. Smoke-tested on 3.15.2 and main." },
  { id := "asynciofut-twins-current-task", pyFile := "Modules/_asynciomodule.c"
    pyFns := ["swap_current_task", "_asyncio__swap_current_task_impl", "_swap_current_task"]
    statement := "Every program of _enter_task/_leave_task/_swap_current_task/current_task calls gives the same log with the C and the Python functions."
    source := "invariant: C accelerator vs pure-Python twin (tasks.py:1135-1153)"
    status := .refuted, prop := ``TwinAgreeCurrent, thm := some ``twinAgreeCurrent_refuted
    bug := some "asynciofut-twin-divergences"
    notes := "_swap_current_task(loop, None) with no current task: C returns None (_asynciomodule.c:2277-2295); Python runs del _current_tasks[loop] and raises KeyError (tasks.py:1109-1115). Private helpers; recorded for the twin ledger." },
  { id := "asynciofut-py-cancel-counts", pyFile := "Lib/asyncio/tasks.py"
    pyFns := ["Task.cancel", "Task.uncancel"]
    statement := "For every pending _PyTask with no _fut_waiter and 0 <= cancelling() <= INT_MAX, and every cancel hook: cancel(msg) returns True, adds 1 to the count, stores msg; uncancel() right after returns the old count and leaves _must_cancel set exactly when that count is non-zero."
    source := "Task.cancelling/uncancel docstrings (tasks.py:234-249)"
    status := .proven, prop := ``CancelCountsPy, thm := some ``cancelCountsPy_proven
    notes := "Quantified over every world. The waiter branch (fut_waiter.cancel) is mirrored but not pinned here. The INT_MAX bound is there so that the same statement applies to the C int counter." },
  { id := "asynciofut-py-cancel-waiter", pyFile := "Lib/asyncio/tasks.py"
    pyFns := ["Task.cancel"]
    statement := "For every pending _PyTask with a _fut_waiter, every message and every waiter cancel hook (user code that may raise, re-enter or change the world): cancel(msg) clears _log_traceback and adds 1 to the count before calling _fut_waiter.cancel(msg=msg); an exception from that call is cancel()'s result with the count left raised; a true result returns True without touching _must_cancel or the message; a false one sets _must_cancel, stores msg on the world the hook left, and returns True."
    source := "Lib/asyncio/tasks.py:213-232"
    status := .proven, prop := ``CancelWaiterPy, thm := some ``cancelWaiterPy_proven
    notes := "The waiter branch that asynciofut-py-cancel-counts assumes away. Wrong-function test: skipping the waiter call, swallowing its exception, raising the count after it, or setting _must_cancel on a true result each fail one clause. Checked on 3.15.2 with tasks._PyTask and a Future subclass whose cancel raises / returns True, False, 0, 'x': the hook sees cancelling() == 1 and _log_traceback False; raise propagates with cancelling() 1; falsy results set _must_cancel and _cancel_message. Scope: the hook's result is a model Obj, whose truth test cannot raise (a __bool__ that raises is not modelled)." },
  { id := "asynciofut-c-cancel-counts", pyFile := "Modules/_asynciomodule.c"
    pyFns := ["_asyncio_Task_cancel_impl", "_asyncio_Task_uncancel_impl"]
    statement := "For every pending _CTask with no task_fut_waiter and 0 <= cancelling() <= INT_MAX: cancel(msg) returns True, adds 1 to the count, stores msg; uncancel() right after returns the old count and leaves _must_cancel set exactly when that count is non-zero."
    source := "Task.cancelling/uncancel docstrings (tasks.py:234-249)"
    status := .refuted, prop := ``CancelCountsC, thm := some ``cancelCountsC_refuted
    bug := some "asynciofut-c-cancelling-overflow"
    notes := "At INT_MAX, task_num_cancels_requested += 1 (_asynciomodule.c:2601) is signed int overflow; under -fno-strict-overflow it wraps to -2**31, so cancelling() is negative and uncancel() can never bring it back to 0. Reproduced on 3.15.2 and main with 2**31 cancel() calls (about 30 s)." }
]

end PyLean.AsyncioFut
