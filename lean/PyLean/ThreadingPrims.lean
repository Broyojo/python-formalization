import PyLean.Registry
import PyLean.ThreadingPrims.Model
import PyLean.ThreadingPrims.SemEntries
import PyLean.ThreadingPrims.LostWakeup
import PyLean.ThreadingPrims.Open

/-!
`threading`'s `Condition`, `Semaphore`, `BoundedSemaphore`, `Event` and `Barrier`
(`Lib/threading.py`, CPython 3.15.2) under an interleaving model of threads with the GIL.

Scope (`ThreadingPrims/Model.lean`): the scheduler switches threads only at park points (before
each operation, before each blocking `lock.acquire()`, before `waiter.acquire(False)`), which is
sound by reduction because the code between two park points either holds the condition's lock
that guards every field it touches or runs thread-local code; a user `Condition` used while
another thread holds its lock is out of scope (`Ctl.oos`). Conditions wrap a `_thread.lock` (no
`RLock`); no positive timeouts or real time (`timeout=0` is in scope); no asynchronous
exceptions; default (GIL) build. Properties quantify over every schedule (`Reach`); the
difftest checks the model against CPython under forced schedules.
-/

namespace PyLean.ThreadingPrims

open PyLean.Registry

def entries : List Entry := [
  { id := "threadingprims-semaphore-conserve", pyFile := "Lib/threading.py"
    pyFns := ["Semaphore.__init__", "Semaphore.acquire", "Semaphore.release"]
    statement := "For every program and every schedule: a Semaphore's _value is never negative, and _value + the acquire calls that set rc = True = the initial value + the sum of n over release(n) calls that added n (so successful acquires never exceed the initial value plus releases); an acquire critical section that starts with _value > 0 returns True and takes one permit, one that starts with _value == 0 and blocking=False returns False and changes nothing; a release(n) critical section adds n."
    source := "Semaphore docstring (threading.py:455-461); invariant"
    status := .proven, prop := ``SemConserve, thm := some ``semConserve_proven
    notes := "Includes acquire(blocking=False), acquire(timeout=0) and release(n) racing with woken waiters. Smoke-tested on 3.15.2 with free-running threads (setswitchinterval 1e-6), sampling _value under the lock; difftest 100% on forced schedules." },
  { id := "threadingprims-boundedsemaphore-bound", pyFile := "Lib/threading.py"
    pyFns := ["BoundedSemaphore.__init__", "BoundedSemaphore.release"]
    statement := "For every program and every schedule, a BoundedSemaphore's _value never exceeds its initial value; a release(n) critical section raises ValueError('Semaphore released too many times') and changes nothing exactly when _value + n > _initial_value, and otherwise adds n."
    source := "BoundedSemaphore docstring (threading.py:544-545); compare asynciolocks-boundedsemaphore-bound (refuted)"
    status := .proven, prop := ``BSemBounded, thm := some ``bSemBounded_proven
    notes := "Unlike asyncio's BoundedSemaphore, a woken waiter holds no permit outside _value: it re-tests _value after re-acquiring the lock (threading.py:506-519), so release() racing with a waiter cannot push _value over the bound." },
  { id := "threadingprims-semaphore-init", pyFile := "Lib/threading.py"
    pyFns := ["Semaphore.__init__", "BoundedSemaphore.__init__"]
    statement := "For every world, int value and class: Semaphore(value) and BoundedSemaphore(value) with value < 0 raise ValueError('semaphore initial value must be >= 0') and create nothing; otherwise the new semaphore has _value = value, _initial_value = value, the class asked for, and a fresh Condition(Lock()) on a new unlocked lock with no waiters, and the existing semaphores are unchanged."
    source := "Lib/threading.py:466-470, :558-560"
    status := .proven, prop := ``SemInit, thm := some ``semInit_proven
    notes := "Wrong-function test: an __init__ storing 0 or a constant, or an _initial_value other than value, fails the _value/_initial_value clause; with threadingprims-semaphore-conserve and threadingprims-boundedsemaphore-bound this ties every later _value to the argument. Checked on 3.15.2: Semaphore(3)._value == 3, BoundedSemaphore(2) has _value 2 and _initial_value 2, both refuse -1 with that message. Scope: int values (Semaphore(2.5) is accepted by CPython; the model's value is Int)." },
  { id := "threadingprims-condition-acquire-restore", pyFile := "Lib/threading.py"
    pyFns := ["Condition._acquire_restore", "Condition.wait"]
    statement := "For a thread in Condition.wait() parked at _acquire_restore's self._lock.acquire() (after its waiter returned gotit and a pending result): while the condition's lock is held it cannot run; when it runs the lock was free and it now holds the lock, wait's finally removes its waiter from _waiters exactly when gotit is false, and wait returns the pending result."
    source := "Lib/threading.py:319-320, :373-378"
    status := .proven, prop := ``AcquireRestore, thm := some ``acquireRestore_proven
    notes := "Wrong-function test: an _acquire_restore that does not take the lock, or takes it non-blocking, fails the blocking or the holder clause; a finally that always (or never) removes the waiter fails the _waiters clause. Checked on 3.15.2: wait(0) inside `with c` returns False with _waiters empty and the lock held." },
  { id := "threadingprims-condition-no-lost-wakeup", pyFile := "Lib/threading.py"
    pyFns := ["Condition.wait", "Condition.notify", "Condition._is_owned", "Condition._release_save",
      "Condition._acquire_restore"]
    statement := "Under every schedule, a waiter that notify() took out of _waiters (counting it against n) belongs to a wait() that returns True: a thread finishing wait() with gotit == False still has its waiter in _waiters."
    source := "Condition.notify docstring (threading.py:404-410); Doc/library/threading.rst:1046-1047, :1077"
    status := .refuted, prop := ``CondNoLostWakeup, thm := some ``condNoLostWakeup_refuted
    bug := some "threadingprims-condition-notify-timed-out-waiter"
    notes := "Counterexample in the model with wait(0): thread 0's waiter.acquire(False) fails, thread 1 waits untimed, thread 2's notify(1) picks thread 0's waiter before thread 0 re-acquires the lock; thread 0 returns False and thread 1 sleeps on. The reproducer uses wait(timeout=0.05) (the same window, :370). Duplicate of gh-160414 (open, PR gh-160503)." },
  { id := "threadingprims-condition-notify-exact", pyFile := "Lib/threading.py"
    pyFns := ["Condition.notify", "Condition._is_owned", "Condition.wait"]
    statement := "Under every schedule every lock in a condition's _waiters is locked and the deque has no duplicates, and notify(n) by the lock holder releases and removes exactly the first min(n, len(_waiters)) waiter locks and returns None."
    source := "Condition.notify docstring (threading.py:403-410); invariant"
    status := .open, prop := ``CondNotifyExact
    notes := "Smoke-tested on 3.15.2 (k untimed waiters, notify(n) wakes exactly min(n, k)). Still open. Missing: an invariant tying each waiter lock wl in a _waiters deque to the unique thread whose ctl stack holds wBlocked c wl or wTried c wl (parked on .acq wl or .tryW wl), with every such wl locked and its id above every cond lock (allocLock order), and a Guar lemma that a segment of thread t releases another thread's waiter lock only inside notifyLoop, together with its removal. With it, notifyLoop's lockRelease never raises, so the except RuntimeError (:420-425) is dead and the loop consumes exactly min(n, len) waiters." },
  { id := "threadingprims-condition-wakeup", pyFile := "Lib/threading.py"
    pyFns := ["Condition.wait", "Condition.notify"]
    statement := "Under every schedule, a thread blocked in Condition.wait() (no timeout) at waiter.acquire() can run exactly when its waiter is no longer in _waiters."
    source := "Condition.wait/notify docstrings (threading.py:331-431); invariant"
    status := .open, prop := ``CondWakeup
    notes := "The untimed half of the refuted threadingprims-condition-no-lost-wakeup. Smoke-tested on 3.15.2. Still open; needs the waiter-lock ownership invariant of threadingprims-condition-notify-exact, plus: a thread parked at .acq wl under head frame wBlocked c wl has wl in _waiters iff wl is locked (wl leaves the deque only through notify, which releases it in the same segment, or through the thread's own removeWaiter after it ran)." },
  { id := "threadingprims-event-wakeup", pyFile := "Lib/threading.py"
    pyFns := ["Event.set", "Event.clear", "Event.wait"]
    statement := "Under every schedule, while an Event is set its condition has no registered waiter, so every thread blocked in its wait() can run (and that wait() returns True)."
    source := "Event.set docstring (threading.py:626-629); invariant"
    status := .open, prop := ``EventWakeup
    notes := "Smoke-tested on 3.15.2 (k waiters, set() then optionally clear(): all return True). Still open; needs the invariant of threadingprims-condition-wakeup, then: evSetBody's notifyAll empties the event condition's _waiters (fuel = length), and a waiter registers (evWaitBody's waitBegin) only while the flag is false under the condition lock." },
  { id := "threadingprims-barrier-state", pyFile := "Lib/threading.py"
    pyFns := ["Barrier.wait", "Barrier._enter", "Barrier._release", "Barrier._wait", "Barrier._exit",
      "Barrier.reset", "Barrier.abort", "Barrier._break"]
    statement := "Under every schedule every Barrier has 0 <= _count <= parties, _state in {0, 1, -1, -2}, and _count < parties while filling."
    source := "Barrier comments (threading.py:669-679); invariant"
    status := .open, prop := ``BarrierState
    notes := "Smoke-tested on 3.15.2 with free-running threads (timeouts, reset, abort, raising actions), sampling under the lock. Still open. Missing: (1) the ghost count _count = number of barWaitForWaited b frames over all threads' ctl stacks, which needs a per-segment accounting lemma through ret/barFinally (a park keeps the frames below and adds one barWaitForWaited exactly when barAfterEnter incremented; a finished finally decrements once); (2) from it, _count >= 0 at barFinally's decrement; (3) _state = 0 -> _count < parties, because barAfterEnter's last arrival runs barRelease (callAction, then state 1 or barBreak) in the same segment (callAction and notifyAll never park)." }
]

end PyLean.ThreadingPrims
