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
import PyLean.AsyncioLocks.Mixin
import PyLean.AsyncioLocks.BarState
import PyLean.AsyncioLocks.QueueItems
import PyLean.AsyncioLocks.StepSpecs

/-!
asyncio's synchronization primitives (`Lib/asyncio/locks.py`) and queues
(`Lib/asyncio/queues.py`), CPython 3.15.2, as deterministic concurrency under one event loop.

Scope (`AsyncioLocks/Model.lean`): one loop, no threads, no I/O, no timeouts; tasks run
programs of primitive operations, `asyncio.sleep(0)` and `Task.cancel()` (no cancel message,
no `uncancel`); futures carry only `True`/`None`/int results; queue items are ints (so
`PriorityQueue` comparisons cannot raise) in the event-loop world, while the queue object's own
methods (`QueueObj.lean`, `QueueItems.lean`) are modelled for any `maxsize` and item type, with
`repr` and `__lt__` as Python code that may raise (and, for `heapq`, re-enter). Properties quantify over every schedule (`Reach`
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
  { id := "asynciolocks-queue-init", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.__init__", "Queue._init", "PriorityQueue._init", "LifoQueue._init"]
    statement := "For every maxsize of any type and each of Queue, LifoQueue, PriorityQueue, __init__ stores maxsize itself (unchecked), empty _getters/_putters deques, _unfinished_tasks 0, a set _finished Event with no waiter, an empty _queue that is a deque for Queue and a list for the other two (each class's _init), and _is_shutdown False; qsize() is 0, empty() True, _format() 'maxsize=' + repr(maxsize) (its exception propagating) for a repr that leaves the queue as it is (asynciolocks-queue-format covers the others). In the event-loop world (int maxsize) the new queue is appended and nothing else changes; full() is False, get_nowait() raises QueueEmpty, task_done() raises ValueError('task_done() called too many times'), join() returns at once, put_nowait(x) stores [x], counts one task and clears _finished."
    source := "Queue class docstring (queues.py:34-43); queues.py:45-61, :289-290, :302-303"
    status := .proven, prop := ``QueueInitSpec, thm := some ``queueInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated queues.py copies loaded as asyncio.queues in a subprocess, checks = concrete instances of the statement): _unfinished_tasks = 1; no _finished.set(); _is_shutdown = True; Queue._init storing a list; PriorityQueue._init and LifoQueue._init storing a deque; _maxsize = maxsize or 0. initWorld (the difftest's start) builds its queues with queueInit (initWorld_queues). The difftest's qobj cases start from queueInit for each class and maxsize type." },
  { id := "asynciolocks-queue-format", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue._format", "Queue.__repr__", "Queue.__str__"]
    statement := "The reprs _format calls are Python code run on the state: they may raise and may change the queue (its _getters, _putters, _unfinished_tasks, _is_shutdown, _queue) and its class. For every state type, view of the queue, maxsize and item repr callbacks and state s: _format runs repr(_maxsize read from s), reaching s1, then reads _queue from s1 and runs the reprs of those items left to right (List.mapM), reaching s2, then reads _getters, _putters, _unfinished_tasks, _is_shutdown from s2; the first exception propagates with the effects made so far, a count of more than 4300 digits raises ValueError; otherwise the text is 'maxsize=' + repr + ' _queue=[r1, r2, ...]' when _queue had items in s1 (items the reprs add do not show) + ' _getters[n]'/' _putters[n]' with the lengths in s2 when non-empty + ' tasks=n' when the count in s2 is non-zero + ' shutdown' when set in s2, leaving s2. For every class map, __repr__ reads type(self) from s, calls that class's _format (an override is called) and gives '<' + the name of the class read before _format ran + ' at 0x' + lowercase hex id + ' ' + the text + '>'; __str__ '<' + that name + ' ' + the text + '>'; both propagate _format's exception with its effects. Concrete instances checked on 3.15.2 are part of the statement."
    source := "queues.py:79-99; list_repr (Objects/listobject.c:601-668, the loop :623-640); the int/str digit limit (Objects/longobject.c:33, :2207-2216)"
    status := .proven, prop := ``QueueFormatSpec, thm := some ``queueFormat_proven
    notes := "Wrong functions rejected on 3.15.2 (patched onto asyncio.Queue, checks = the QueueFormatInstances cases): _format reading every attribute before repr(maxsize) (ms_put, item_getter, item_shut); reading _getters/_putters/_unfinished_tasks/_is_shutdown after repr(maxsize) but before the item reprs (item_getter, item_shut); joining reprs over the live _queue instead of the list snapshot (item_appendq); testing _queue before repr(maxsize) (ms_put); __repr__ reading type(self).__name__ after _format() (cls_repr), calling Queue._format directly (dispatch), {id(self):x} (cls_repr); __str__ reading the name after _format() (cls_str), calling Queue._format directly (dispatch), with ' at id' (all). Earlier wrong functions also rejected (mutated queues.py copies): `if self._unfinished_tasks > 0`; `_queue={self._queue!r}`; no ' shutdown'; `maxsize={self._maxsize}`. Scope (stated in QueueObj.lean): attributes keep their types (a repr deleting _getters or storing an object with its own __bool__/__len__/__format__ is out), no instance attribute _format or __getattribute__ override, classes by identity with a fixed __name__, the list(self._queue) snapshot unreachable from Python code (only via gc.get_referrers), so list_repr's per-iteration Py_SIZE re-read and Py_ReprEnter never see a change. The difftest's qobj cases (ASYNCIOLOCKS_ONLY=qobj for focused runs) add maxsize and item reprs running scripts of effects (append/pop getters, putters, set _is_shutdown/_unfinished_tasks incl. the digit limit, append to or delete _queue, reassign __class__ among the class, a subclass and a subclass overriding _format, raise) and compare every logged result plus the final attributes and class: seeds 11/12/13 x 20000, 100%." },
  { id := "asynciolocks-queue-size", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.qsize", "Queue.empty"]
    statement := "For every object: qsize() is len(self._queue), the number of items of the deque or list, and empty() is True exactly when it has no item; with _queue absent both raise AttributeError. In the event-loop world the qsize()/empty() operations of a task return these methods' results on the queue's object and change nothing."
    source := "Queue.qsize and Queue.empty docstrings (queues.py:102, :111); queues.py:101-112"
    status := .proven, prop := ``QueueSizeSpec, thm := some ``queueSize_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated queues.py copies): qsize returning _maxsize; qsize counting _getters too; empty testing _getters; empty returning bool(self._queue). Queue.maxsize is `return self._maxsize` (excluded as trivial)." },
  { id := "asynciolocks-queue-wakeup-next", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue._wakeup_next"]
    statement := "In every world, for _getters and for _putters of every queue: when every future in the deque is done the deque is emptied and nothing else changes; otherwise, with the deque D + [f] + R, every future of D done and f pending, D and f are popped, f gets the result None (its callbacks scheduled in order), the deque becomes R (later futures untouched, even pending ones) and nothing else changes; it never raises."
    source := "the comment at queues.py:72 ('Wake up the next waiter (if any) that isn't cancelled'); queues.py:71-77"
    status := .proven, prop := ``QueueWakeupNext, thm := some ``queueWakeupNext_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated queues.py copies, run on a deque [done, pending, pending, done] of stand-in futures): no break (wakes every pending waiter); no done() check (set_result on a done future raises InvalidStateError); peeking waiters[0] and popping only done ones (the woken future stays in the deque). The two cases cover every deque." },
  { id := "asynciolocks-queue-shutdown", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.shutdown"]
    statement := "In every world, for every queue and both values of immediate: _is_shutdown becomes True; with immediate=True _queue is emptied and _unfinished_tasks u becomes max(u - n, 0) for u > 0 (n items drained) and stays u for u <= 0, then when it is 0 _finished is set and, if it was clear, its pending waiters get True in order; with immediate=False _queue, the count and _finished are kept; then every pending future of the former _getters, then of the former _putters, gets None in deque order and both deques become empty; nothing else changes and the call returns None."
    source := "Queue.shutdown docstring (queues.py:253-262); queues.py:264-280"
    status := .proven, prop := ``QueueShutdownSpec, thm := some ``queueShutdown_proven
    notes := "Exact for every world, not only reachable ones (asynciolocks-queue-full-shutdown pins immediate=False in reachable worlds). Wrong functions rejected on 3.15.2 (mutated queues.py copies, stand-in futures): unguarded `_unfinished_tasks -= 1` (u < n); no drain; `_finished.set()` outside `if immediate` (checked on a clear _finished with count 0); break after the first released getter; putters not released. Scope: queue items are ints in the event-loop world, so the drain's _get() cannot raise; a PriorityQueue _get whose comparison raises is pinned in asynciolocks-priorityqueue-heap." },
  { id := "asynciolocks-queue-fifo-lifo", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue._put", "Queue._get", "LifoQueue._put", "LifoQueue._get"]
    statement := "For every item type: Queue._put and LifoQueue._put append the item; Queue._get pops the leftmost item, IndexError('pop from an empty deque') when empty; LifoQueue._get pops the rightmost item, IndexError('pop from empty list') when empty. The event-loop world's _put/_get are these. On an open queue that is not full, put_nowait(i) appends i; then get_nowait() returns i and restores the items for a LifoQueue, and returns y leaving ys + [i] for a Queue holding y, *ys."
    source := "LifoQueue docstring (queues.py:300: 'retrieves most recently added entries first'); Queue class docstring; queues.py:63-67, :305-309"
    status := .proven, prop := ``QueueFifoLifoSpec, thm := some ``queueFifoLifo_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated queues.py copies): Queue._put with appendleft; Queue._get with pop(); LifoQueue._get with pop(0); LifoQueue._put with insert(0, item). The difftest's qobj cases run _put/_get directly on all three classes, including empty deques and lists." },
  { id := "asynciolocks-priorityqueue-heap", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["PriorityQueue._put", "PriorityQueue._get"]
    statement := "For every item type and every comparison (Python code that may raise, keep state, read or change the heap list), with heappush/heappop the C functions of _heapq: under an honest strict weak order on a heap, _put keeps a heap of the old items plus the item and _get returns an item no other is less than and keeps a heap of the rest (lowest first); _get on an empty list raises IndexError('index out of range'), _put on it stores [item] without comparing; _put's first comparison is item < old[(n-1)//2] on the list with item appended, whose exception propagates with item left in the list, a length change raising RuntimeError('list changed size during iteration'), a false result ending the call; on x0, x1, x2, ..., last, _get's first comparison is x1 < x2 on [last, x1, x2, ...], whose exception propagates with x0 gone; every outcome is a success with one more (one fewer) item, an exception the comparison raised, the size-change RuntimeError for a length-changing comparison, or IndexError on an empty list, never a crash."
    source := "PriorityQueue docstring (queues.py:284-287: 'retrieves entries in priority order (lowest first)'); queues.py:292-296; Lib/heapq.py:595-599 (the C functions); Modules/_heapqmodule.c:25-200"
    status := .proven, prop := ``PrioQueueSpec, thm := some ``prioQueue_proven
    notes := "heappush/heappop are PyLean.Accel.Heapq.cHeappush/cHeappop (the reviewed re-entrant model of _heapqmodule.c); the lowest-first clauses reuse HeapOpsKeepInvariant through HeapTwinsAgree, the no-crash clauses CHeapRobust. Wrong functions rejected on 3.15.2 (mutated queues.py copies): _put as plain append (no heap); bisect.insort; the pure-Python heappush; _get as pop(0); min()+remove(); the pure-Python heappop (empty message 'pop from empty list'). Checked on 3.15.2: a raising first comparison leaves [C1, C2] after put_nowait and drops the root in get_nowait ([C3, C1, C2]). Not filed: the inconsistent queue after a raising comparison is the heapq behaviour maintainers declined to change (gh-100968, which names PriorityQueue)." },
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
    statement := "For parties of any type, Barrier(parties) raises what parties < 1 raises, raises ValueError('parties must be >= 1') with the world unchanged when it is true, and otherwise appends one new Lock and one Condition on it and holds that condition, parties itself, state FILLING and count 0. For every int p: ValueError('parties must be >= 1') with the world unchanged exactly when p < 1, else exactly that new lock, condition and those fields with parties = p."
    source := "Barrier docstring (locks.py:477-483); locks.py:485-494"
    status := .proven, prop := ``BarInitSpec, thm := some ``barInit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies loaded in a subprocess with a timeout, checked against the theorem's clauses): parties < 0 (Barrier(0) must be refused); parties <= 1 (Barrier(1) must be accepted); _count = 1; _state = DRAINING. Each was also checked for p in -2, -1, 0, 1, 2, 5. The int clause uses intLt1, the comparison the difftest's Barrier(p) runs (Diff.lean)." },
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
    statement := "Against every write to _state, for an existing barrier in every world: the broken property is True exactly in state BROKEN and changes nothing; a Barrier(parties) that succeeds (parties of any type) is not broken; abort()'s body leaves it broken and reset()'s body leaves it not broken, in every state with every count; _release() leaves it not broken and _exit() keeps broken as it was; with the barrier broken and its lock held, a new wait()'s body raises BrokenBarrierError('Barrier aborted') and its only effect is releasing the lock, so the barrier stays broken."
    source := "broken docstring (locks.py:616: 'True if the barrier is in a broken state'); abort docstring (:593-596); locks.py:485-617"
    status := .proven, prop := ``BarBrokenSpec, thm := some ``barBroken_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies loaded in a subprocess with a timeout, checked against the theorem's clauses): state is RESETTING (abort clause); state is not FILLING (reset with _count > 0, and _release); always False (abort clause); state in (BROKEN, DRAINING) (_release clause). Smoke-tested on 3.15.2: broken after init, abort, a refused wait(), reset at count 0 and count > 0, _release and _exit in DRAINING and BROKEN. Hypotheses (type invariants): the barrier exists; for the wait clause its lock is held (inside async with self._cond) and the lock's waiters are futures." },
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
    statement := "For every receiver (Lock, Condition, Semaphore, BoundedSemaphore or any subclass; self.acquire() any fallible call giving any awaitable, looked up on self) and every sequence of send(None)/throw(e) inputs: driving __aenter__() calls self.acquire() exactly once at the first send (its exception is the outcome), then yields exactly what the awaited acquire yields, with its state changes and exceptions, and returns None where acquire returns any value; a throw before the start raises e and calls nothing. In the scheduler model: for a Lock (a Condition through its lock) and a Semaphore/BoundedSemaphore, __aenter__ has exactly acquire()'s segments (take the lock or a permit at once, or append the same fresh pending future and suspend; resumed, acquire's resumption with its exceptions) with None where acquire returns True."
    source := "locks.py:13-17 ('We have no use for the \"as ...\" clause'); the mixin's users (locks.py:23, 219, 352, 451)"
    status := .proven, prop := ``AEnterSpec, thm := some ``aenter_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies loaded in a subprocess with a timeout, checked against the theorem's clauses): return await self.acquire() for semaphores (True); acquiring only for Lock instances; calling the base class's acquire instead of self.acquire (a subclass override and a Condition's instance attribute are skipped); catching CancelledError around acquire(). Difftest: sEnter/cEnter/lEnter in the scheduler runs, and the 'mixin' cases drive __aenter__ by hand over subclasses of Lock, Semaphore, BoundedSemaphore with acquire overridden and a Condition with the instance attribute replaced (scripted acquire: call error, yields, caught or propagated throws, return value or exception). Scope: close()/GeneratorExit not modelled." },
  { id := "asynciolocks-aexit", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["_ContextManagerMixin.__aexit__"]
    statement := "For every receiver and every self.release() (any fallible call, looked up on self; an async def release only returns a coroutine): the first send calls it exactly once, its exception propagates with its state change, otherwise __aexit__ returns None whatever release() returned (so async with never suppresses); a throw before the start raises e and calls nothing. In the scheduler model: a Lock (a Condition's lock) as Lock.release (unlock and wake the first pending waiter, or RuntimeError('Lock is not acquired.') with nothing changed); a Semaphore/BoundedSemaphore exactly release()'s effect then None, a BoundedSemaphore at its initial value raising ValueError('BoundedSemaphore released too many times') with nothing changed, a plain Semaphore with no waiter adding one to _value."
    source := "locks.py:19-20; Lock.release docstring (locks.py:128-136); BoundedSemaphore (locks.py:451-465)"
    status := .proven, prop := ``AExitSpec, thm := some ``aexit_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies loaded in a subprocess with a timeout, checked against the theorem's clauses): releasing only for Lock instances (skips semaphores); swallowing ValueError from release(); release() then return True; calling the next base class's release instead of self.release. Difftest: sExit/cExit/lExit in the scheduler runs and 'mixin' cases with release overridden (returning a value, raising, or async def). The exception arguments are not read by the body." },
  { id := "asynciolocks-barrier-aenter", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Barrier.__aenter__"]
    statement := "For every barrier and every self.wait() (any fallible call giving any awaitable, looked up on self: Barrier.wait or a subclass override) and every sequence of send(None)/throw(e) inputs: driving __aenter__() calls self.wait() exactly once at the first send (its exception is the outcome), then yields exactly what the awaited wait yields, with its state changes and exceptions, and returns the value it returns unchanged; a throw before the start raises e and calls nothing. In the scheduler model async with barrier enters through Barrier.wait() (asynciolocks-barrier-wait), segment for segment."
    source := "locks.py:503-506 (comment: 'return index of waited task')"
    status := .proven, prop := ``BarAEnterSpec, thm := some ``barAEnter_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated locks.py copies loaded in a subprocess with a timeout, checked against the theorem's clauses): await self.wait() then return None; return await Barrier.wait(self) (a subclass override is skipped); catching exceptions from wait() and returning -1. Difftest: bEnter in the scheduler runs and 'mixin' cases (meth baenter) over a Barrier subclass with a scripted wait." },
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
    notes := "Barrier(3): two tasks wait (indices 0 and 1), the first is cancelled and its finally drops _count to 1; a third arrival takes index 1 again and a fourth completes the round with 2, so the round returns [1, 1, 2]. Computed on the FIFO loop (runLoop). Duplicate of gh-155233 (closed, fixed on main; 3.15.2 still reproduces)." },
  { id := "asynciolocks-step-put", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.put_nowait", "Queue.put", "Queue._wakeup_next"]
    statement := "put_nowait(x) of a queue that is shut down raises QueueShutDown (also if it is full), of a full one QueueFull, and nothing changes; else x is added (at the right end; for a PriorityQueue the heap has the old items and x), _unfinished_tasks goes up by one, _finished is cleared, and the first getter that is not done gets the result None, so its callbacks are made ready, and leaves _getters together with the done ones before it; those behind it stay asleep. put(x) that starts is the same, except that for a full queue it makes a fresh pending future at the end of _putters and waits on it. Resumed with the result of its future it makes the test again, with these same outcomes. Resumed with an exception (CancelledError or any other thrown in, or its future was cancelled) it raises that exception, its future has left _putters, and: a future that was pending is cancelled and nobody is woken; one that was cancelled wakes nobody; one that has a result passes the wake-up on exactly if the queue is not full: the first putter that is not done gets None and leaves the deque."
    source := "Queue.put and put_nowait docstrings and comments (queues.py:125-170), _wakeup_next (queues.py:71-77)"
    status := .proven, prop := ``StepPut, thm := some ``stepPut
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. For a future with an index that does not exist nothing is said. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted (StepWrong.lean): put_nowait without the wake-up; that looks at the first getter only; that wakes all; that tests full before the shutdown; put whose except clause leaves the putter in the deque; that does not pass the wake-up on; that passes it on without a look at cancelled(); that makes no second test. The change of the heap is that of heapq.heappush, whose laws are proven elsewhere." },
  { id := "asynciolocks-step-get", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.get_nowait", "Queue.get", "Queue._wakeup_next"]
    statement := "get_nowait() of an empty queue raises QueueShutDown if it is shut down, else QueueEmpty, and nothing changes; else, also after a shutdown, it returns the oldest item of a Queue, the newest of a LifoQueue, a least one of a PriorityQueue (whose list is a heap, and stays one), the other items stay, and the first putter that is not done gets the result None and leaves _putters together with the done ones before it. get() that starts is the same, except that for an empty queue that is not shut down it makes a fresh pending future at the end of _getters and waits on it. Resumed with the result of its future it makes the test again, with these same outcomes. Resumed with an exception it raises that exception, its future has left _getters, and: a future that was pending is cancelled and nobody is woken; one that was cancelled wakes nobody; one that has a result passes the wake-up on exactly if the queue is not empty: the first getter that is not done gets None and leaves the deque."
    source := "Queue.get and get_nowait docstrings and comments (queues.py:172-218), _wakeup_next (queues.py:71-77)"
    status := .proven, prop := ``StepGet, thm := some ``stepGet
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. For a PriorityQueue the clause about the item assumes that _queue is a heap, as _put and _get keep it. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: get_nowait without the wake-up; that wakes the getters; that gives the oldest item of a LifoQueue; that raises QueueShutDown while items are there; get whose except clause leaves the getter in the deque; that does not pass the wake-up on; that wakes a getter for an empty queue; that makes no second test." },
  { id := "asynciolocks-step-join", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.join", "Queue.task_done"]
    statement := "join() returns None at once if no task is unfinished, or if _finished is set, and nothing changes; else it makes a fresh pending future at the end of the waiters of _finished and waits on it. Resumed, its future leaves those waiters for every outcome and nothing else changes, and it returns None, or the exception goes on. The task_done() that brings _unfinished_tasks from 1 to 0 sets _finished and gives True to every waiter of it that is still pending, in their order, and to no other future."
    source := "Queue.join and task_done docstrings (queues.py:220-250), Event.wait (locks.py:200-216)"
    status := .proven, prop := ``StepJoin, thm := some ``stepJoin
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. A future that somebody took out of the waiters by hand gives ValueError from deque.remove, which is stated. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: a join that waits for a future which nobody completes; that waits also if there is nothing to do; without the finally; that returns True." },
  { id := "asynciolocks-queue-conserve", pyFile := "Lib/asyncio/queues.py"
    pyFns := ["Queue.put", "Queue.put_nowait", "Queue.get", "Queue.get_nowait"]
    statement := "For every list of steps, in any order: starts of put() and get(), resumptions of one of them with the result of its future or with any exception (a cancellation at any moment, before or after it was woken), calls of put_nowait() and get_nowait(), and any other changes that leave the items of the queue alone: the items that were there followed by those whose put returned, in the order of the returns, are for a Queue the items that the gets returned, in that order, followed by those that are there at the end; for a LifoQueue, and for a PriorityQueue that is a heap, they are the same items, each as often. So no item is lost, none is given twice, and a put or get that raises has put or taken nothing."
    source := "invariant; Doc/library/asyncio-queue.rst, class Queue: a first in, first out (FIFO) queue"
    status := .proven, prop := ``QueueLaw, thm := some ``queueLaw
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. The runs include every schedule of the event loop, and more. shutdown(immediate=True), which throws items away, is not a step of these runs. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). The programs of difftest/asynciolocks_diff.py run whole schedules on the real loop." },
  { id := "asynciolocks-step-lock-acquire", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Lock.acquire", "Lock._wake_up_first"]
    statement := "acquire() takes the lock at once and returns True exactly if it is not locked and every waiter is cancelled; else it makes a fresh pending future at the end of _waiters and waits on it. Resumed, its future leaves _waiters for every outcome; then, if it was woken, the lock is locked and the result is True; with CancelledError that exception goes on, and if the lock is not locked the first of the waiters that stay gets True if it is still pending, else nobody is woken; with any other exception that one goes on and nobody is woken. Nothing else changes."
    source := "Lock.acquire docstring and comments (locks.py:90-125), _wake_up_first (locks.py:144-155)"
    status := .proven, prop := ``StepLock, thm := some ``stepLock
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. A future that somebody took out of _waiters by hand gives ValueError from deque.remove, with nothing changed, which is stated. That at most one task holds the lock is asynciolocks-lock-mutex. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: no finally; the wake-up of a cancelled acquire lost; the next one woken while the lock is held; a free lock taken past the tasks that wait." },
  { id := "asynciolocks-step-event-wait", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Event.wait"]
    statement := "wait() returns True at once, with nothing changed, exactly if the event is set; else it makes a fresh pending future at the end of _waiters and waits on it. Resumed, its future leaves _waiters for every outcome, nothing else changes, and the result is True, or the exception goes on; the flag is not looked at again, so that a set() that is followed by a clear() still ends the wait."
    source := "Event.wait docstring (locks.py:200-216)"
    status := .proven, prop := ``StepEvent, thm := some ``stepEvent
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. A future that somebody took out of _waiters by hand gives ValueError from deque.remove, which is stated. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: no finally; the flag tested again in a loop; None returned after the wake-up." },
  { id := "asynciolocks-step-semaphore-acquire", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["Semaphore.acquire", "Semaphore._wake_up_next"]
    statement := "_wake_up_next() returns True exactly if a waiter is pending; then the first pending one gets True and _value goes down by one; else it returns False and nothing changes; _waiters stays as it is. acquire() takes a permit at once and returns True exactly if _value is not 0 and every waiter is cancelled; else it makes a fresh pending future at the end of _waiters and waits on it. Resumed, its future leaves _waiters for every outcome; _value goes up by one exactly if CancelledError comes and the future has a result (cancelled after the grant); then, for every outcome, with v the value and n the number of pending waiters, the first min(v, n) of them get True, in order, and _value is v - min(v, n); the result is True, or the exception goes on. So no waiter sleeps while permits are left."
    source := "Semaphore.acquire docstring and comments (locks.py:386-426), _wake_up_next (locks.py:437-448)"
    status := .proven, prop := ``StepSem, thm := some ``stepSem
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. For a resumption it is assumed that the futures in _waiters exist and are there once each, and that the coroutine's own is among them, as acquire() makes a fresh one each time; the test has also deques that break this. The number of grants against the value is asynciolocks-semaphore-conserve. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: _wake_up_next without return True; that keeps the value; that looks at the first waiter only; acquire without the loop at the end; that puts a permit back which it was not given; that wakes one at most; that wakes only after a cancellation; that takes a permit past the tasks that wait." },
  { id := "asynciolocks-step-bounded", pyFile := "Lib/asyncio/locks.py"
    pyFns := ["BoundedSemaphore.__init__", "BoundedSemaphore.release", "Semaphore.release"]
    statement := "BoundedSemaphore(v) for an int v: below 0 ValueError('Semaphore initial value must be >= 0'); else _bound_value and _value are v and _waiters is None, so that for v > 0 an acquire() takes a permit at once, for v = 0 it waits, and a release() before any acquire() raises. release(): if _value >= _bound_value, ValueError('BoundedSemaphore released too many times') and nothing changes; else, and for a semaphore without a bound always, the first pending waiter gets True and _value stays, or, if none is pending, _value goes up by one."
    source := "BoundedSemaphore docstring (locks.py:451-456), locks.py:367-371, :428-435, :458-465"
    status := .proven, prop := ``StepBounded, thm := some ``stepBounded
    notes := "The step is that of the mirrored body, on any world: any futures in any state, any deques (also with done futures, or with one twice), any ready list. An object that exists is assumed (its number is in range), one event loop, items and semaphore values that are ints. The value is an int. That _value can still go above the bound after a cancellation is the refutation asynciolocks-boundedsemaphore-bound. Tested against CPython 3.15.2 with C and Python futures: random lists of starts, resumptions by send and throw, calls, completions and states set by hand, the whole world compared after each action (difftest/asyncio_step_diff.py). Wrong functions refuted: _bound_value = value + 1; value or 1; value <= 0 refused; release without a check; with > for >=; that raises the value before the test." }
]

end PyLean.AsyncioLocks
