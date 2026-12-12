import PyLean.Registry
import PyLean.AsyncioFut.Model
import PyLean.AsyncioFut.Refute
import PyLean.AsyncioFut.Counter
import PyLean.AsyncioFut.HOps
import PyLean.AsyncioFut.HFut
import PyLean.AsyncioFut.HFut2
import PyLean.AsyncioFut.HMod
import PyLean.AsyncioFut.HMod2
import PyLean.AsyncioFut.HMod3
import PyLean.AsyncioFut.HRepr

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
    notes := "At INT_MAX, task_num_cancels_requested += 1 (_asynciomodule.c:2601) is signed int overflow; under -fno-strict-overflow it wraps to -2**31, so cancelling() is negative and uncancel() can never bring it back to 0. Reproduced on 3.15.2 and main with 2**31 cancel() calls (about 30 s)." },
  { id := "asynciofut-h-cancelled", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.cancelled"]
    statement := "For every _PyFuture: cancelled() returns True exactly when _state is CANCELLED (False for PENDING and FINISHED) and changes nothing."
    source := "Lib/asyncio/futures.py:185-187"
    status := .proven, prop := ``H.CancelledSpec, thm := some ``H.cancelledSpec_proven
    notes := "Wrong-function test on 3.15.2 (mutated futures.py, _PyFuture): state != PENDING, constant True, state == FINISHED each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-done", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.done"]
    statement := "For every _PyFuture: done() returns True exactly when _state is not PENDING and changes nothing."
    source := "Lib/asyncio/futures.py:191-197"
    status := .proven, prop := ``H.DoneSpec, thm := some ``H.doneSpec_proven
    notes := "Wrong-function test: == FINISHED, == CANCELLED, constant False each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-get-loop", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.get_loop"]
    statement := "For every _PyFuture: get_loop() returns _loop when it is not None and otherwise raises a fresh RuntimeError('Future object is not initialized.'), changing nothing else."
    source := "Lib/asyncio/futures.py:132-137"
    status := .proven, prop := ``H.GetLoopSpec, thm := some ``H.getLoopSpec_proven
    notes := "Wrong-function test: other message, no None check, returning None each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-make-cancelled-error", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future._make_cancelled_error"]
    statement := "For every _PyFuture: a stored _cancelled_exc is returned (the same object) and cleared; otherwise a fresh CancelledError() when _cancel_message is None, else CancelledError(_cancel_message), with nothing stored."
    source := "Lib/asyncio/futures.py:139-154"
    status := .proven, prop := ``H.MakeCancelledErrorSpec, thm := some ``H.makeCancelledErrorSpec_proven
    notes := "Wrong-function test: not clearing _cancelled_exc, dropping the message, never reusing the stored exception each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-log-traceback-setter", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future._log_traceback"]
    statement := "For every _PyFuture and value v: the setter takes v's truth (its exception propagates, nothing stored); a true v raises a fresh ValueError('_log_traceback can only be set to False'); a false v stores False (not v)."
    source := "Lib/asyncio/futures.py:121-124"
    status := .proven, prop := ``H.SetLogTbSpec, thm := some ``H.setLogTbSpec_proven
    notes := "Covers the setter row (line 121); the getter (117) is excluded trivial:. Wrong-function test: inverted check, storing v itself, raising only for v is True each rejected. Prefill sees two rows named Future._log_traceback, so it cannot settle this one by itself. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-cancel", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.cancel", "Future.__schedule_callbacks"]
    statement := "For every _PyFuture and msg: cancel() first clears __log_traceback; if not PENDING it returns False; otherwise it sets CANCELLED and _cancel_message = msg before scheduling, empties _callbacks, and calls loop.call_soon(cb, self, context=ctx) for each callback in order, an exception from call_soon propagating with the remaining callbacks dropped; then True."
    source := "Lib/asyncio/futures.py:156-169, 171-183"
    status := .proven, prop := ``H.CancelSpec, thm := some ``H.cancelSpec_proven
    notes := "Wrong-function test: clearing __log_traceback only when pending, storing the message after scheduling, dropping msg each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-exception", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.exception"]
    statement := "For every _PyFuture: CANCELLED raises type(self)._make_cancelled_error()'s result (TypeError if it is not an exception, the method's own exception propagating); not FINISHED raises InvalidStateError('Exception is not set.'); FINISHED clears __log_traceback and returns _exception."
    source := "Lib/asyncio/futures.py:215-228"
    status := .proven, prop := ``H.ExceptionSpec, thm := some ``H.exceptionSpec_proven
    notes := "Wrong-function test: not clearing __log_traceback, returning None when pending, raising a plain CancelledError instead of _make_cancelled_error() each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-del", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.__del__"]
    statement := "For every _PyFuture: unless __log_traceback is true nothing happens; otherwise loop.call_exception_handler gets {'message': '<ClassName> exception was never retrieved', 'exception': _exception, 'future': self} plus 'source_traceback' when _source_traceback is non-empty."
    source := "Lib/asyncio/futures.py:98-112"
    status := .proven, prop := ``H.DelSpec, thm := some ``H.delSpec_proven
    notes := "Wrong-function test: omitting source_traceback, inverted flag, exception None each rejected. Called directly (no finalization model). Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-awaited-by", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future._asyncio_awaited_by"]
    statement := "For every _PyFuture: _asyncio_awaited_by is None when no waiter was recorded and otherwise a new frozenset of the recorded set's current elements."
    source := "Lib/asyncio/futures.py:127-130"
    status := .proven, prop := ``H.AwaitedBySpec, thm := some ``H.awaitedBySpec_proven
    notes := "Wrong-function test: returning the set itself, frozenset() for None, an empty frozenset each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-repr", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["Future.__repr__"]
    statement := "For every _PyFuture and every Ops: under reprlib.recursive_repr a future already being repr'd gives '...'; otherwise _future_repr_info runs with the future marked, the mark is removed on success and on failure, and the result is '<' + class name + ' ' + ' '.join(info) + '>'; _future_repr_info is stated step by step (state, exception= repr(exc) or result= reprlib.repr(result), _callbacks read, _format_callbacks of the list object it is bound to, created at file:line of the last source-traceback frame) and _format_callbacks for every size of that list object (size taken once on entry; 0, 1, 2 reading cb[1] from the same object after the first format_cb ran, 3+ as '{}, <{} more>, {}' with cb[-1] read from the same object then, IndexError if it was emptied or shortened in place; deleting or rebinding the future's _callbacks attribute does not affect it: the model's _callbacks is a list object by identity, CW.cbl). reprlib.repr is modelled with Repr.repr1's exact dispatch (typename split/joined, _lookup module check) and repr_int (including the ValueError branch for the int/str digit limit), repr_str, repr_instance, repr_tuple/set/frozenset/dict, under reprlib.aRepr's current limits. For CPython's classes and every C log10 (a parameter of the world), every state, every list of the world's callables, every source traceback, an exception object with plain arguments or a plain result (None, bool, int of any size, any str, CB, loops, exceptions with plain arguments) give the exact outcome: exception= is BaseException_repr (Name(), Name(repr(a)), Name(repr(a), ...)) with str arguments quoted by unicode_repr (double quotes iff the text has ' and no \"; escapes); for an int beyond the limit '<int instance with roughly k digits (limit at L) at 0x...>' with k = 1 + int(math.log10(abs(x))) computed as CPython does (loghelper_int in binary64: fma(log10(2.0), e, log10(x)) of _PyLong_Frexp, then PyLong_FromDouble), its errors propagating. Pins: for every C log10, 10**5000-1 and 10**5000 give the same text (so k is not the digit count); with glibc's correctly rounded log10 at the two points evaluated, 10**5000-1 prints roughly 5001 digits; repr(\"it's\") is double-quoted, repr('a\\'b\"c') single-quoted with \\', ValueError(\"it's\") renders so; an exception whose argument is an int beyond the limit makes repr(future) raise ValueError; a self-result gives result=... cut by maxother; a missing _callbacks raises AttributeError. Aliasing (ops0, a pending future whose list holds (CB(k), ctx) first and >= 2 callbacks, CB(k)'s __qualname__ lookup acting on that future): _callbacks.clear() gives IndexError('list index out of range') and an empty list; pop() gives IndexError for 2 callbacks and, for (CB(k), ctx) :: mid ++ [b, z], shows b after <len(mid)+1 more>; del fut._callbacks and fut._callbacks = [] give the original list's text, the attribute deleted or bound to a new list."
    source := "Lib/asyncio/futures.py:95-96; Lib/asyncio/base_futures.py:24-67; Lib/asyncio/format_helpers.py:10-19, 22-27, 51-67; Lib/reprlib.py:15-24, 39-49, 70-91, 93-126, 128-151, 156-218, 220-227, 229-230; Objects/longobject.c:469-498, 2120-2145, 2207-2217; Modules/mathmodule.c:687-707, 1582-1620, 1700-1705; Objects/exceptions.c:185-202; Objects/tupleobject.c:286-353; Objects/unicodeobject.c:12707-12795"
    status := .proven, prop := ``H.ReprSpec, thm := some ``H.reprSpec_proven
    notes := "Wrong-function test, aliasing (mutated copies of base_futures in a subprocess with a timeout, 3.15.2, against clauses 5 and 12-15): _format_callbacks reading fut._callbacks again for cb[1]/cb[-1] (AttributeError after del, IndexError after rebind), a snapshot copy of the list on entry (no IndexError after clear/pop), size recounted after the first format_cb (<1 more> instead of <2 more> after pop), cb[-1] read before format_cb(cb[0][0]) (shows CB(3) after pop) each rejected; the unmutated module gives every instance. Earlier rounds (mutated copies on 3.15.2, scratch harness): _format_callbacks without the <n more> elision, cb[1] for the last callback, _future_repr_info without created at, builtins.repr instead of reprlib.repr, Repr.repr_int without its ValueError branch each rejected; and (scratch harness, 3.15.2, the theorem's instances against the real interpreter) repr_int with the exact digit count (5000 for 10**5000-1, and different texts for 10**5000-1 and 10**5000), str repr always single-quoted (ValueError('it's')), the quote not escaped when both quotes occur, an exception repr that never raises on an int argument beyond the limit, and BaseException repr of one argument as the args tuple (ValueError('ab',)) each rejected. Scope: a Future subclass is never defined in builtins/array/collections; reprlib.aRepr holds ints, a str fill and an int/str/None indent; the C log10 is a world parameter (theorems hold for all; the pin of 5001 assumes glibc's two correctly rounded values, checked on the pod with 80-digit Decimal: 0.41 and 0.05 ulp); a Lean String has no lone surrogate; tuple_repr's '(...)' cycle text needs an exception containing itself in args, which nothing here builds. Clause 5 covers callbacks that are the world's callables (CB, the _chain_future closures; futures.py stands for futures.__file__). The int.__repr__ digit limit is mirrored with the _pylong path for more than 1000 30-bit digits, which skips the exact check. The list objects are allocated (r < ncbl) in the rebind clause; every list a future binds is (newAF, create_future, rebind). Difftest suite h (asynciofut_diff.py) uses the pod's libm log10, mut ops that make CB(k)'s __qualname__ lookup clear/pop/del/rebind a future's _callbacks (difftest HCB.__getattr__, HModel CbMut), and sets reprlib.aRepr limits, sys.set_int_max_str_digits (0, 640, 641, 999, 4300, 4301, 5000, 10000), huge ints at and near powers of ten (10**d-1, 10**d, 10**d+1 for d up to 12000), exception arguments with quotes, backslashes, controls and non-printable/non-BMP characters or huge ints, 2..6 callbacks and source tracebacks; containers are not results there. Scope (H world, AsyncioFut/HModel.lean): one thread; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses)." },
  { id := "asynciofut-h-get-loop-helper", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_get_loop"]
    statement := "For every object fut: fut.get_loop is looked up (an AttributeError from the lookup falls back to fut._loop, any other exception propagates); if found it is called and its result or exception (even AttributeError) is returned."
    source := "Lib/asyncio/futures.py:311-320"
    status := .proven, prop := ``H.GetLoopHSpec, thm := some ``H.getLoopHSpec_proven
    notes := "Wrong-function test: always reading _loop, catching every exception, catching AttributeError from the call each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-set-result-unless-cancelled", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_set_result_unless_cancelled"]
    statement := "For every fut and result: fut.cancelled() is called and its truth taken (exceptions propagate); if true nothing else happens; otherwise fut.set_result(result) is called and None returned whatever it returns."
    source := "Lib/asyncio/futures.py:323-327"
    status := .proven, prop := ``H.SetResultUnlessCancelledSpec, thm := some ``H.setResultUnlessCancelledSpec_proven
    notes := "Wrong-function test: testing done(), returning set_result's value, `is True` each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-convert-future-exc", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_convert_future_exc"]
    statement := "For every exception object: an exact concurrent.futures.CancelledError becomes a new asyncio CancelledError with the same args (and traceback), an exact concurrent InvalidStateError a new asyncio InvalidStateError; any other object, subclasses included, is returned unchanged."
    source := "Lib/asyncio/futures.py:330-337"
    status := .proven, prop := ``H.ConvertSpec, thm := some ``H.convertSpec_proven
    notes := "Wrong-function test: issubclass instead of `is`, dropping args, returning exc for InvalidStateError each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-set-concurrent-future-state", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_set_concurrent_future_state"]
    statement := "For every concurrent future and source: assert source.done(); a cancelled source cancels the concurrent future; then set_running_or_notify_cancel() (a false result returns); then source.exception() decides between set_exception(_convert_future_exc(e)) and set_result(source.result()), each exception propagating in order."
    source := "Lib/asyncio/futures.py:340-352"
    status := .proven, prop := ``H.SetConcSpec, thm := some ``H.setConcSpec_proven
    notes := "Wrong-function test: ignoring set_running_or_notify_cancel's result, not converting the exception, dropping the assert each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-copy-future-state", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_copy_future_state"]
    statement := "For every source and dest: dest.cancelled() true returns; assert not dest.done(); (done, cancelled, result, exception) = source._get_snapshot(); assert done; cancelled cancels dest, a non-None exception goes through _convert_future_exc to dest.set_exception, otherwise dest.set_result(result)."
    source := "Lib/asyncio/futures.py:355-370"
    status := .proven, prop := ``H.CopySpec, thm := some ``H.copySpec_proven
    notes := "3.15.2 body (snapshot, not exception()/result()). Wrong-function test: dropping assert not done, set_result(None) for cancelled, unconverted exception each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-chain-future", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["_chain_future"]
    statement := "For every source and destination: each must be an asyncio future (isfuture) or a concurrent.futures.Future, else TypeError naming the argument; loops come from _get_loop for asyncio futures; destination.add_done_callback(_call_check_cancel) then source.add_done_callback(_call_set_state). The nested functions (ClosuresSpec, closuresSpec_proven): _set_state dispatches on isfuture; _call_check_cancel checks destination.cancelled(), cancels directly on the source's own or no loop, else evaluates source_loop.call_soon_threadsafe(source.cancel) in Python's order (callee lookup, then the argument source.cancel, then the call); _call_set_state returns early for a cancelled destination on a closed loop, else sets the state directly or via call_soon_threadsafe after re-checking is_closed. For CPython's classes: with both lookups failing the call_soon_threadsafe AttributeError surfaces; with only source.cancel failing its AttributeError surfaces even on a closed loop."
    source := "Lib/asyncio/futures.py:372-413"
    status := .proven, prop := ``H.ChainSpec, thm := some ``H.chainSpec_proven
    notes := "The nested functions are not inventory rows; closuresSpec_proven is part of this entry. Evaluation order confirmed on 3.15.2 (loop lookup raising E1, source.cancel raising E2: E1 surfaces). Wrong-function test (mutated copies on 3.15.2): argument evaluated before the callee, a lambda without the source.cancel lookup, always cancelling directly, no cancelled() check each rejected; earlier also swapped registration order and no cancelled-and-closed early return. Difftest suite h uses duck-typed sources without cancel and loops without call_soon_threadsafe. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses)." },
  { id := "asynciofut-h-wrap-future", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["wrap_future"]
    statement := "For every future and loop: an asyncio future is returned as is; a non-concurrent future fails the assert with its repr; otherwise the loop (events.get_event_loop() when None) creates a new future, _chain_future(future, new_future) runs and new_future is returned."
    source := "Lib/asyncio/futures.py:416-426"
    status := .proven, prop := ``H.WrapSpec, thm := some ``H.wrapSpec_proven
    notes := "Wrong-function test: no isfuture shortcut, swapped chain arguments, message without repr each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-add-to-awaited-by", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["future_add_to_awaited_by"]
    statement := "For every fut and waiter: unless both are _PyFuture instances nothing happens; otherwise the awaited-by set is created on first use and waiter is added (once)."
    source := "Lib/asyncio/futures.py:429-454, 469"
    status := .proven, prop := ``H.AddAwaitedSpec, thm := some ``H.addAwaitedSpec_proven
    notes := "The pure-Python function, kept as _py_future_add_to_awaited_by. Wrong-function test: replacing the set by {waiter}, checking only fut, adding fut each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." },
  { id := "asynciofut-h-discard-from-awaited-by", pyFile := "Lib/asyncio/futures.py"
    pyFns := ["future_discard_from_awaited_by"]
    statement := "For every fut and waiter: unless both are _PyFuture instances nothing happens; otherwise when the awaited-by set exists waiter is discarded from it (absent waiters ignored)."
    source := "Lib/asyncio/futures.py:457-466, 470"
    status := .proven, prop := ``H.DiscardAwaitedSpec, thm := some ``H.discardAwaitedSpec_proven
    notes := "Kept as _py_future_discard_from_awaited_by. Wrong-function test: remove (KeyError on absent), clearing the set, no-op each rejected. Scope (H world, AsyncioFut/HModel.lean): one thread; the loop is a parameter whose call_soon / call_soon_threadsafe record (callback, args, context, threadsafe) and raise 'Event loop is closed' when closed; methods, attributes, truth tests, unpacking and repr dispatch through an arbitrary Ops record (generic clauses), and ops0 is CPython's own classes (concrete clauses). Difftest suite h of asynciofut_diff.py runs _PyFuture." }
]

end PyLean.AsyncioFut
