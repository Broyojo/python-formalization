import PyLean.Registry
import PyLean.AsyncioLocks.Model
import PyLean.AsyncioLocks.Lock
import PyLean.AsyncioLocks.BoundedSem
import PyLean.AsyncioLocks.Open
import PyLean.AsyncioLocks.EventWake
import PyLean.AsyncioLocks.SemConserve

/-!
asyncio's synchronization primitives (`Lib/asyncio/locks.py`) and queues
(`Lib/asyncio/queues.py`), CPython 3.15.2, as deterministic concurrency under one event loop.

Scope (`AsyncioLocks/Model.lean`): one loop, no threads, no I/O, no timeouts; tasks run
programs of primitive operations, `asyncio.sleep(0)` and `Task.cancel()` (no cancel message,
no `uncancel`); futures carry only `True`/`None`/int results; queue items are ints (so
`PriorityQueue` comparisons cannot raise). Properties quantify over every schedule (`Reach`
runs any ready handle), which includes CPython's FIFO order; the difftest checks the FIFO loop
against CPython.
-/

namespace PyLean.AsyncioLocks

open PyLean.Registry

def entries : List Entry := [
  { id := "asynciolocks-lock-mutex", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Lock.acquire", "Lock.release", "Lock._wake_up_first"]
    statement := "For every program of Lock operations, sleep(0) and Task.cancel() and every schedule: successful acquire()s minus successful release()s is 1 while locked and 0 otherwise (a cancelled acquire never leaks the lock); an unlocked lock's first waiter is never still asleep; a waiter handed the lock is the first waiter and the lock is free; acquire() takes the lock at once exactly when it is unlocked and every waiter is cancelled, else appends a fresh pending future; release() unlocks a locked lock and raises RuntimeError('Lock is not acquired.') on an unlocked one."
    source := "invariant; Lock docstring (locks.py:23-73), the comments at locks.py:96-97, :116-122"
    status := .proven, prop := ``LockMutex, thm := some ``lockMutex_proven
    notes := "Smoke-tested on 3.15.2 over 20000 random programs with cancellation, checked after every loop iteration. Lock.locked is `return self._locked` (trivial)." },
  { id := "asynciolocks-boundedsemaphore-bound", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["BoundedSemaphore.release", "BoundedSemaphore.__init__", "Semaphore.release",
      "Semaphore._wake_up_next", "Semaphore.acquire", "Semaphore.locked"]
    statement := "Under every schedule, a BoundedSemaphore(v)'s value never exceeds v."
    source := "BoundedSemaphore docstring (locks.py:452-455), Doc/library/asyncio-sync.rst:349-351"
    status := .refuted, prop := ``BSemBounded, thm := some ``bSemBounded_refuted
    bug := some "asynciolocks-boundedsemaphore-over-bound"
    notes := "BoundedSemaphore(1): acquire; a waiter is woken by release(); a second release() is accepted while the permit is in flight; cancelling the woken waiter gives the permit back, so _value is 2. Computed on the FIFO loop (runLoop)." },
  { id := "asynciolocks-semaphore-conserve", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Semaphore.acquire", "Semaphore.release", "Semaphore._wake_up_next", "Semaphore.locked"]
    statement := "For plain semaphores (Semaphore(v), v >= 0) under every schedule with cancellation: _value >= 0, and _value + waiters handed a permit + successful acquire()s = initial value + successful release()s; acquire() takes a permit at once exactly when _value != 0 and every waiter is cancelled, else appends one fresh pending future; release() adds one to _value when no waiter is pending, else hands True to the first pending waiter and leaves _value unchanged."
    source := "Semaphore docstring (locks.py:356-357); invariant; locks.py:380-448"
    status := .proven, prop := ``SemConserve, thm := some ``semConserve_proven
    notes := "Smoke-tested on 3.15.2 (20000 random programs). Proof: runAt_pres instance (SemConserve.lean); the wake loop in acquire's outer finally gets fuel len(waiters)+1, which is shown to exceed the number of pending waiters, so modelFuel is unreachable." },
  { id := "asynciolocks-queue-count", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.put", "Queue.put_nowait", "Queue.get", "Queue.get_nowait", "Queue.task_done",
      "Queue.join", "Queue.shutdown", "Queue.full"]
    statement := "For every queue program under every schedule: qsize() <= maxsize when maxsize > 0, _unfinished_tasks >= 0, and _finished is set exactly when _unfinished_tasks == 0."
    source := "Queue docstrings (queues.py:114-123, :220-238, :252-262); invariant"
    status := .open, prop := ``QueueCount
    notes := "Smoke-tested on 3.15.2 (20000 random programs, all three queue kinds, shutdown both ways). Needs a runAt_pres instance for queues." },
  { id := "asynciolocks-event-no-lost-wakeup", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Event.set", "Event.clear", "Event.wait"]
    statement := "Under every schedule with cancellation, while an event is set every future in its _waiters is done; set() leaves the flag true with every waiter done; wait() on a set event returns True without suspending, on a clear one appends one fresh pending future; clear() leaves the flag false and _waiters unchanged."
    source := "Event docstring (locks.py:159-165), set docstring (:183-186); locks.py:182-216"
    status := .proven, prop := ``EventNoLostWakeup, thm := some ``eventNoLostWakeup_proven
    notes := "Smoke-tested on 3.15.2 (20000 random programs). Proof: runAt_pres instance (EventWake.lean). Event.is_set is `return self._value` (trivial)." }
]

end PyLean.AsyncioLocks
