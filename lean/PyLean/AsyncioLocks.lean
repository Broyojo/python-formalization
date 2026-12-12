import PyLean.Registry
import PyLean.AsyncioLocks.Model
import PyLean.AsyncioLocks.Lock
import PyLean.AsyncioLocks.BoundedSem
import PyLean.AsyncioLocks.Open
import PyLean.AsyncioLocks.EventWake
import PyLean.AsyncioLocks.SemConserve
import PyLean.AsyncioLocks.QueueCount
import PyLean.AsyncioLocks.QueueShutdown
import PyLean.AsyncioLocks.Objects
import PyLean.AsyncioLocks.CondNotify
import PyLean.AsyncioLocks.CondWait
import PyLean.AsyncioLocks.Barrier
import PyLean.AsyncioLocks.BarrierIndex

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
      "Queue.join", "Queue.shutdown", "Queue.full", "Queue._get"]
    statement := "For every queue program (FIFO, LIFO, priority; any maxsize) under every schedule with cancellation: qsize() <= maxsize when maxsize > 0, _unfinished_tasks >= 0, and _finished is set exactly when _unfinished_tasks == 0; put_nowait raises QueueShutDown after shutdown, else QueueFull when full, else adds one item and one unfinished task and clears _finished; get_nowait on an empty queue raises QueueShutDown/QueueEmpty, else removes one item (the leftmost for Queue); task_done raises ValueError at zero, else counts down; join returns without waiting exactly when no task is unfinished; shutdown(immediate=True) empties the queue; one test of put's while-full loop is put_nowait when not full, raises QueueShutDown after shutdown, else appends one fresh future to _putters (get's while-empty loop likewise)."
    source := "Queue docstrings (queues.py:114-123, :220-238, :252-262); invariant; queues.py:156-280"
    status := .proven, prop := ``QueueCount, thm := some ``queueCount_proven
    notes := "Smoke-tested on 3.15.2 (20000 random programs, all three queue kinds, shutdown both ways, clauses checked after every operation). Proof: runAt_pres instance (QueueCount.lean); the drain loop of shutdown(immediate=True) is given fuel qsize()+1, shown enough because every _get (heappop included) removes exactly one item. Not credited: _wakeup_next (no clause pins which waiter is woken), _put and the LIFO/priority _get (only item counts are pinned); shutdown(immediate=False) is pinned only through the invariant." },
  { id := "asynciolocks-queue-full-shutdown", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.full", "Queue.shutdown"]
    statement := "For every queue program under every schedule, in every reachable world, for every queue: full() is False when maxsize <= 0, and with maxsize > 0 it is True exactly when the queue holds maxsize items; shutdown() (immediate=False) returns None and leaves the same queue with _is_shutdown set and _getters and _putters empty (items, count and _finished kept), other queues unchanged, every former getter and putter future done, and every other future's state unchanged."
    source := "Queue.full docstring (queues.py:114-123); Queue.shutdown docstring (queues.py:252-262); queues.py:264-280"
    status := .proven, prop := ``QueueFullShutdown, thm := some ``queueFullShutdown_proven
    notes := "Wrong-function test: full = always True fails the maxsize <= 0 clause, always False the bounded clause; a no-op shutdown() fails the _is_shutdown and release clauses; one that drains the items fails the kept-items clause; one that cancels other futures fails the last clause. Checked on 3.15.2: full() of Queue(0)/Queue(-1) stays False after 3 puts, Queue(2) becomes True at 2 items; after shutdown() a blocked put and get raise QueueShutDown, items and _unfinished_tasks are kept. Hypothesis on futures: index in range (made by create_future)." },
  { id := "asynciolocks-event-no-lost-wakeup", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Event.set", "Event.clear", "Event.wait"]
    statement := "Under every schedule with cancellation, while an event is set every future in its _waiters is done; set() leaves the flag true with every waiter done; wait() on a set event returns True without suspending, on a clear one appends one fresh pending future; clear() leaves the flag false and _waiters unchanged."
    source := "Event docstring (locks.py:159-165), set docstring (:183-186); locks.py:182-216"
    status := .proven, prop := ``EventNoLostWakeup, thm := some ``eventNoLostWakeup_proven
    notes := "Smoke-tested on 3.15.2 (20000 random programs). Proof: runAt_pres instance (EventWake.lean). Event.is_set is `return self._value` (trivial)." },
  { id := "asynciolocks-lock-init", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Lock.__init__"]
    statement := "Lock() appends exactly one lock, unlocked with no waiter, and changes nothing else; on it locked() is False, release() raises RuntimeError('Lock is not acquired.') and changes nothing, acquire() takes the lock at once without creating a future, and its repr ends [unlocked]>."
    source := "Lock docstring (locks.py:23-73); locks.py:75-77"
    status := .proven, prop := ``LockInitSpec, thm := some ``lockInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): _locked = True; _locked = 0 (locked() must be False itself); _waiters = deque([None]). initWorld (the difftest's start) builds its locks from lockInit (initWorld_objs)." },
  { id := "asynciolocks-lock-repr", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Lock.__repr__"]
    statement := "For every super().__repr__() string res and every lock state, repr is '<' + res[1:-1] + ' [' + locked/unlocked + (', waiters:' + len(_waiters) when _waiters is non-empty, cancelled waiters included) + ']>'."
    source := "locks.py:79-84"
    status := .proven, prop := ``LockReprSpec, thm := some ``lockRepr_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): res instead of res[1:-1]; counting only non-cancelled waiters (checked with a cancelled future still in the deque); locked/unlocked swapped. Scope: super().__repr__() is object.__repr__, a str. The difftest compares the repr of every lock at the end of each run." },
  { id := "asynciolocks-event-init", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Event.__init__"]
    statement := "Event() appends exactly one event, clear with no waiter; on it is_set() is False, wait() appends one fresh pending future (the next future index) to _waiters instead of returning, and its repr ends [unset]>."
    source := "Event docstring (locks.py:159-165: 'The flag is initially false'); locks.py:167-169"
    status := .proven, prop := ``EventInitSpec, thm := some ``evInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): _value = True; _value = None (is_set() must be False itself); _waiters = deque([None])." },
  { id := "asynciolocks-event-repr", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Event.__repr__"]
    statement := "For every res and every event state, repr is '<' + res[1:-1] + ' [' + set/unset + (', waiters:' + len(_waiters) when non-empty) + ']>'."
    source := "locks.py:171-176"
    status := .proven, prop := ``EventReprSpec, thm := some ``evRepr_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): set/unset swapped; len - 1 waiters; res[1:-2]." },
  { id := "asynciolocks-condition-init", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.__init__"]
    statement := "For a lock object of any type, Condition(lock) looks up lock.locked, lock.acquire, lock.release in this order and the first lookup that raises is the outcome; otherwise it stores the lock, the three bound methods and an empty _waiters. In the world, Condition() appends a new unlocked Lock and then a condition on it; Condition(lock) appends a condition on that lock and creates no lock."
    source := "Condition docstring (locks.py:220-227); locks.py:229-239"
    status := .proven, prop := ``CondInitSpec, thm := some ``condInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): acquire looked up before locked (order of the AttributeError probe); always making a new Lock; _waiters = deque([None]). Scope: an exception leaves __init__ at once; the partly initialised object is unobservable unless a subclass __init__ catches it (not modelled)." },
  { id := "asynciolocks-condition-repr", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.__repr__"]
    statement := "For every res, every outcome of self.locked() (the stored bound method, which for a duck-typed lock may raise or return any object) and every _waiters: an exception from self.locked() is the outcome; else repr is '<' + res[1:-1] + ' [' + locked/unlocked by the truth of the result + (', waiters:N' when non-empty) + ']>'. In the world self.locked() is the lock's _locked."
    source := "locks.py:241-246"
    status := .proven, prop := ``CondReprSpec, thm := some ``condRepr_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): reading self._lock._locked instead of calling self.locked(); 'self.locked() is True' instead of truthiness (a lock whose locked() returns 1); swallowing an exception from self.locked()." },
  { id := "asynciolocks-semaphore-init", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Semaphore.__init__"]
    statement := "For a value of any type, Semaphore(value) raises what value < 0 (or its truth value) raises, raises ValueError('Semaphore initial value must be >= 0') when it is true, and otherwise stores value itself with _waiters None; for an int v the semaphore has _value v, no waiter, and locked() is True exactly when v == 0."
    source := "Semaphore docstring (locks.py:362-364); locks.py:367-371"
    status := .proven, prop := ``SemInitSpec, thm := some ``semInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): value <= 0 (refuses Semaphore(0)); _value = int(value) (2.5 must be stored as is); 'not value >= 0' (a __lt__ that raises must propagate; checked with a user class). The scheduler model's semaphore value is an int (semNew)." },
  { id := "asynciolocks-semaphore-repr", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Semaphore.__repr__"]
    statement := "For every res and every world, repr is '<' + res[1:-1] + ' [' + ('locked' when self.locked(), i.e. _value == 0 or some waiter not cancelled; else 'unlocked, value:' + _value) + (', waiters:' + len(_waiters) when non-empty) + ']>' and the world is unchanged."
    source := "locks.py:373-378"
    status := .proven, prop := ``SemReprSpec, thm := some ``semRepr_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): testing _value == 0 instead of locked() (a semaphore with value 1 and a pending waiter); printing the value when locked; counting only non-cancelled waiters." },
  { id := "asynciolocks-barrier-init", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.__init__"]
    statement := "For parties of any type, Barrier(parties) raises what parties < 1 raises, raises ValueError('parties must be >= 1') with the world unchanged when it is true, and otherwise appends one new Lock and one Condition on it and holds that condition, parties itself, state FILLING and count 0."
    source := "Barrier docstring (locks.py:477-483); locks.py:485-494"
    status := .proven, prop := ``BarInitSpec, thm := some ``barInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): parties < 0 (accepts Barrier(0) and Barrier(0.5)); _parties = int(parties); _count = 1." },
  { id := "asynciolocks-barrier-repr", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.__repr__"]
    statement := "For every res, state, count and format(parties) outcome: in state BROKEN repr is '<' + res[1:-1] + ' [broken]>' and parties is not formatted; otherwise an exception from formatting parties is the outcome, else '<' + res[1:-1] + ' [' + state value + ', waiters:' + (count while FILLING, else 0) + '/' + format(parties) + ']>'."
    source := "locks.py:496-501"
    status := .proven, prop := ``BarReprSpec, thm := some ``barRepr_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): waiters part also when broken; _count instead of n_waiting; parties/n_waiting swapped. A parties whose __format__ raises was checked." },
  { id := "asynciolocks-barrier-n-waiting", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.n_waiting"]
    statement := "n_waiting is _count while the state is FILLING and 0 in DRAINING, RESETTING and BROKEN, for every count."
    source := "n_waiting docstring (locks.py:609); locks.py:607-612"
    status := .proven, prop := ``BarNWaitingSpec, thm := some ``barNWaiting_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): always _count; _count unless BROKEN; -1 outside FILLING." },
  { id := "asynciolocks-barrier-broken", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.broken"]
    statement := "broken is True exactly in state BROKEN."
    source := "broken docstring (locks.py:616); locks.py:614-617"
    status := .proven, prop := ``BarBrokenSpec, thm := some ``barBroken_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): state is RESETTING; state is not FILLING; always False." },
  { id := "asynciolocks-condition-notify-in", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition._notify"]
    statement := "For every n comparing like an integer threshold m (every int; a float as its ceiling), _notify(n) completes exactly the first max(m, 0) distinct waiters still pending, in deque order, with False and schedules their callbacks in that order, skipping and not counting done waiters, and changes nothing else; with no waiter n is never compared (no error for any n); with a waiter an exception from 0 >= n is raised before any change."
    source := "notify docstring (locks.py:322-323: 'wakes up n of the tasks'); locks.py:333-341"
    status := .proven, prop := ``CondNotifyInSpec, thm := some ``condNotifyIn_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): counting done waiters toward n; set_result(True); idx > n; comparing 0 >= n before the loop (raises on an empty deque). Checked with cancelled, already-done and repeated futures in the deque and n in {-1, 0, 1, 2, 5, 1.5, 'x'}. Hypothesis (type invariant): every waiter is a future made by create_future (index in range). Not stated: a comparison that raises only at a later idx." },
  { id := "asynciolocks-condition-notify", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.notify"]
    statement := "notify(n) on a condition whose lock is not locked raises RuntimeError('cannot notify on un-acquired lock') before n is looked at and changes nothing; with the lock locked and an int n it completes the first max(n, 0) distinct pending waiters with False, callbacks scheduled in deque order, and changes nothing else."
    source := "notify docstring (locks.py:318-327); locks.py:317-331"
    status := .proven, prop := ``CondNotifySpec, thm := some ``condNotify_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): checking the lock after _notify (n = 'x' must give RuntimeError); _notify(n + 1); no lock check; waking every waiter." },
  { id := "asynciolocks-condition-notify-all", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.notify_all"]
    statement := "notify_all() on a condition whose lock is not locked raises RuntimeError('cannot notify on un-acquired lock') and changes nothing; with the lock locked it completes every distinct pending waiter with False, callbacks scheduled in deque order, and changes nothing else."
    source := "notify_all docstring (locks.py:344-348); locks.py:343-349"
    status := .proven, prop := ``CondNotifyAllSpec, thm := some ``condNotifyAll_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): notify(1); _notify without the lock check; notify(len - 1)." },
  { id := "asynciolocks-aenter", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["_ContextManagerMixin.__aenter__"]
    statement := "For a Lock (and a Condition, whose acquire is its lock's), in every world: when acquire() would take the lock at once, __aenter__ takes it and returns None without suspending; otherwise it appends one fresh pending future to the lock's _waiters and suspends on it, exactly as acquire() does. Resumed in any world with any thrown-in exception, it has exactly the effect of acquire()'s resumption, raises what that raises (CancelledError included) and otherwise returns None where acquire() returns True."
    source := "locks.py:13-17 ('We have no use for the \"as ...\" clause'); Lock docstring (locks.py:55-63)"
    status := .proven, prop := ``AEnterSpec, thm := some ``aenter_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): return True; catching CancelledError around acquire(); acquiring only when not locked (a contended __aenter__ returns at once). Checked by running the same contended/cancelled schedules with acquire() and __aenter__() and comparing outcomes. Scope: Semaphore's async with (the same mixin over Semaphore.acquire) is not in the scheduler model's ops." },
  { id := "asynciolocks-aexit", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["_ContextManagerMixin.__aexit__"]
    statement := "For a lock (or a condition's lock) whose waiters are futures, __aexit__ on a locked lock unlocks it, counts the release, completes the first waiter with True if it is still pending and returns None (so an exception from the async with body propagates); on an unlocked lock it raises RuntimeError('Lock is not acquired.') and changes nothing."
    source := "locks.py:19-20; Lock.release docstring (locks.py:128-136)"
    status := .proven, prop := ``AExitSpec, thm := some ``aexit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): return True (swallows the body's exception; checked with async with raising KeyError); not releasing; releasing only when locked (no RuntimeError). The exception arguments are ignored by the body; the model's lExit takes none." },
  { id := "asynciolocks-condition-wait", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.wait"]
    statement := "Every segment of Condition.wait(), in every world and for every thrown-in exception: at the start, RuntimeError('cannot wait on un-acquired lock') with no change when the lock is not locked, else a new pending future is created, the lock released (first lock waiter completed with True), the future appended to _waiters and the task suspends on it; after await fut, the future is removed (ValueError if gone) giving True or the exception, then the lock is re-acquired: taken at once, the outcome is returned and an exception first runs _notify(1); else the task suspends on a new lock future; after each await self.acquire() in the loop, a caught CancelledError is raised (after _notify(1)) once the lock is held, a CancelledError from acquire() loops again, any other exception is raised after _notify(1)."
    source := "wait docstring (locks.py:249-262); the comments at locks.py:278-280, :295-299; locks.py:263-301"
    status := .proven, prop := ``CondWaitSpec, thm := some ``condWait_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): breaking out of the re-acquire loop on CancelledError (the task raises while another task holds the lock); no _notify(1) in except (a notified-then-cancelled waiter's wake-up is lost); _notify(2); return await fut (False) instead of True; not removing fut from _waiters. Hypotheses (type invariants): the condition's lock exists and its waiters are futures. Scope: _get_loop's different-loop RuntimeError is outside the one-loop model." },
  { id := "asynciolocks-condition-wait-for", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Condition.wait_for"]
    statement := "For every predicate (a fallible world action returning an object plus a fallible truth test) and every caller, in every world and for every thrown-in exception: the predicate is called first; its exception, or one from the truth test, is the outcome; a true result returns the predicate's object itself; a false one starts Condition.wait() (raising what its start raises or suspending); when that wait() segment returns the predicate is called again, when it raises (CancelledError included) the exception propagates without another predicate call, and while it is suspended the task stays suspended."
    source := "locks.py:303-315 (docstring: 'The final predicate value is the return value')"
    status := .proven, prop := ``WaitForSpec, thm := some ``waitFor_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): return True instead of result; an extra wait() before the first predicate call; swallowing CancelledError from wait(); treating a raising predicate as false. Generic over the predicate: evIsSet/qSize are real world reads, boom raises, and truth testing an arbitrary object is a fallible step (checked with an object whose __bool__ raises)." },
  { id := "asynciolocks-barrier-wait", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.wait"]
    statement := "Every segment of Barrier.wait() in every world: async with self._cond acquires as Lock.acquire does (suspending or raising as it does) and its exit releases the lock after the finally, a release error replacing the outcome; the body runs _block(); in the try, index is _count read once and _count becomes index + 1; when index + 1 == parties, _release() is run and index returned, otherwise _wait() runs with that index; the finally (on return or exception, never on suspension) decrements _count and runs _exit(), whose exception replaces the outcome."
    source := "locks.py:511-532"
    status := .proven, prop := ``BarWaitSpec, thm := some ``barWait_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): index read after the increment; no decrement in the finally; releasing at index == parties; _exit() before the decrement. _block, _wait, _release and _exit are pinned by their own entries; this one fixes their order and the try/finally. The index-uniqueness docstring sentence is refuted separately (asynciolocks-barrier-index-unique)." },
  { id := "asynciolocks-barrier-block", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier._block"]
    statement := "_block() waits with wait_for on the predicate state not in (DRAINING, RESETTING), read at every call: in those states the task starts Condition.wait(), otherwise the loop ends at once. When wait_for has an outcome: an exception propagates; still waiting, the task stays suspended; done, a BROKEN barrier raises BrokenBarrierError('Barrier aborted') with nothing changed, any other state goes on into wait()'s try body."
    source := "locks.py:534-548"
    status := .proven, prop := ``BarBlockSpec, thm := some ``barBlock_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): predicate checks only DRAINING; no BROKEN check; inverted predicate (state in ...). Checked with a reset while two tasks wait, then new arrivals that must block until the barrier is filling again." },
  { id := "asynciolocks-barrier-wait-inner", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier._wait"]
    statement := "_wait() waits with wait_for on the predicate state is not FILLING: while filling the task starts Condition.wait(), otherwise the loop ends at once. When wait_for has an outcome: an exception propagates; still waiting, the task stays suspended; done, a BROKEN or RESETTING barrier raises BrokenBarrierError('Abort or reset of barrier') with nothing changed, otherwise wait() returns the task's index."
    source := "locks.py:558-567"
    status := .proven, prop := ``BarWaitInSpec, thm := some ``barWaitIn_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): raising only for BROKEN (a reset lets waiters return); waiting only while DRAINING; no broken check at all." },
  { id := "asynciolocks-barrier-release", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier._release"]
    statement := "For a barrier whose condition waiters are futures (type invariant), in every world: the state becomes DRAINING first; then with the lock locked every distinct pending condition waiter is completed with False (callbacks scheduled in order) and None is returned; with it not locked RuntimeError('cannot notify on un-acquired lock') is raised and the DRAINING state is kept."
    source := "locks.py:550-556"
    status := .proven, prop := ``BarReleaseSpec, thm := some ``barRelease_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): notify_all() before the state change; notify(1) instead of notify_all(); RESETTING instead of DRAINING. Also checked by calling _release() directly without the lock (RuntimeError after the state change)." },
  { id := "asynciolocks-barrier-exit", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier._exit"]
    statement := "For a barrier whose condition waiters are futures (type invariant), in every world: with _count not 0 nothing happens; with _count == 0 a RESETTING or DRAINING barrier becomes FILLING (FILLING and BROKEN are kept), then notify_all() wakes every distinct pending condition waiter with False if the lock is locked, else raises RuntimeError('cannot notify on un-acquired lock') after the state change."
    source := "locks.py:569-575"
    status := .proven, prop := ``BarExitSpec, thm := some ``barExit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): _count <= 0 instead of == 0 (checked with _count == -1); setting FILLING in every state (un-breaks a BROKEN barrier); notifying only when the state changed. Also checked by calling _exit() directly with _count 1, -1 and 0 in DRAINING and BROKEN." },
  { id := "asynciolocks-barrier-reset", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.reset"]
    statement := "reset() in every world: async with self._cond acquires as Lock.acquire does; the body sets RESETTING when _count > 0 and the state is not already RESETTING (else leaves it), sets FILLING when _count <= 0, then notify_all() (waking every pending condition waiter with False); the exit releases the lock even when notify_all() raised, a release error replacing the outcome; the result is None."
    source := "locks.py:577-590"
    status := .proven, prop := ``BarResetSpec, thm := some ``barReset_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): always FILLING; no notify_all(); _count >= 0 instead of > 0. Checked with reset while two tasks wait (both get BrokenBarrierError, the barrier then fills again) and with reset on an empty barrier." },
  { id := "asynciolocks-barrier-abort", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.abort"]
    statement := "abort() in every world: async with self._cond acquires as Lock.acquire does; the body sets BROKEN in every state and runs notify_all() (waking every pending condition waiter with False); the exit releases the lock even when notify_all() raised, a release error replacing the outcome; the result is None."
    source := "locks.py:592-600"
    status := .proven, prop := ``BarAbortSpec, thm := some ``barAbort_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies run under a hand-driven loop): no notify_all() (waiters hang); RESETTING instead of BROKEN; notify_all() without holding the lock (RuntimeError). Checked with abort while a task waits (BrokenBarrierError 'Abort or reset of barrier') and a later wait() ('Barrier aborted')." },
  { id := "asynciolocks-barrier-index-unique", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.wait", "Barrier._block", "Barrier._wait", "Barrier._release", "Barrier._exit", "Barrier.__init__"]
    statement := "For every program of Barrier(p).wait(), yields and cancellations under every schedule: when at most p wait() calls have returned normally (one round), their indices are pairwise distinct."
    source := "Barrier.wait docstring (locks.py:516): 'Returns an unique and individual index number from 0 to parties-1'"
    status := .refuted, prop := ``BarIndexUnique, thm := some ``barIndexUnique_refuted
    bug := some "asynciolocks-barrier-duplicate-index"
    notes := "Barrier(3): two tasks wait (indices 0 and 1), the first is cancelled and its finally drops _count to 1; a third arrival takes index 1 again and a fourth completes the round with 2, so the round returns [1, 1, 2]. Computed on the FIFO loop (runLoop). Duplicate of gh-155233 (closed, fixed on main; 3.15.2 still reproduces)." }
]

end PyLean.AsyncioLocks
