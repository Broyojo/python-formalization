import PyLean.AsyncioLocks.Lock

/-!
Statements stated but not yet proved (registry entries `.open`). Each was run against CPython
3.15.2 on 20000 random programs (`Semaphore`, `Queue`/`LifoQueue`/`PriorityQueue`, `Event`,
`sleep(0)`, `Task.cancel`), checked after every loop iteration, with no counterexample. The
proofs need instances of `runAt_pres` like `Lock.lean`'s (the semaphore wake loop and the queue
drain loops carry fuel, which the invariants must survive).
-/

namespace PyLean.AsyncioLocks

def World.queue (w : World) (q : Nat) : QSt := w.queues.getD q default
def World.event (w : World) (e : Nat) : EvSt := w.events.getD e default

def SemOp (nS : Nat) : Op → Prop
  | .sAcq s | .sRel s | .sLocked s => s < nS
  | .sleep0 | .cancel _ => True
  | _ => False

def QueueOp (nQ : Nat) : Op → Prop
  | .qPut q _ | .qGet q | .qPutNw q _ | .qGetNw q | .qDone q | .qJoin q | .qShutdown q _
  | .qSize q | .qFull q | .qEmpty q => q < nQ
  | .sleep0 | .cancel _ => True
  | _ => False

def EventOp (nE : Nat) : Op → Prop
  | .eWait e | .eSet e | .eClear e | .eIsSet e => e < nE
  | .sleep0 | .cancel _ => True
  | _ => False

/-- **Semaphore: the counter never goes below zero, and permits are conserved**
(`locks.py:352-448`). For plain semaphores (`Semaphore(v)`, `v ≥ 0`), under every schedule:
`_value ≥ 0` (class docstring, `locks.py:356-357`: "The counter can never go below zero"), and
`_value` + the waiters already handed a permit + successful `acquire()`s
= initial value + successful `release()`s. So no permit leaks or is duplicated when an
`acquire()` is cancelled before or after being woken (`locks.py:412-426`).

The function-level clauses pin the bodies, in every reachable world (so a semaphore that never
grants, or never wakes, fails this):
* `acquire()` takes a permit and returns at once exactly when `_value != 0` and every waiter is
  cancelled (`locked()` is false, `locks.py:380-384, :395-398`); otherwise it appends one fresh
  pending future to `_waiters` and leaves `_value` alone (`:400-403`);
* `release()` returns `None`; with no pending waiter it adds one to `_value`, and otherwise the
  first pending waiter gets the result `True` and `_value` is unchanged (`:428-447`). -/
def SemConserve : Prop :=
  ∀ (progs : List (List Op)) (ss : List SemSt) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, SemOp ss.length op) → (∀ x ∈ ss, ∃ v, semNew v false = .ok x) →
    Reach (initWorld progs 0 0 [] ss []) w → ∀ s < ss.length,
      0 ≤ (w.sem s).value ∧
      (w.sem s).value + (((w.sem s).waiters.filter fun f =>
          (w.fut f).st != .pending && (w.fut f).st != .cancelled).length : Int) +
        ((w.sem s).acqOk : Int) = (ss.getD s default).value + ((w.sem s).relOk : Int) ∧
      (((w.sem s).value ≠ 0 ∧ ∀ f ∈ (w.sem s).waiters, (w.fut f).st = .cancelled) →
        (semAcquire0 s w).2 = .ok none ∧ ((semAcquire0 s w).1.sem s).value = (w.sem s).value - 1) ∧
      (¬((w.sem s).value ≠ 0 ∧ ∀ f ∈ (w.sem s).waiters, (w.fut f).st = .cancelled) →
        (semAcquire0 s w).2 = .ok (some w.futs.length) ∧
        ((semAcquire0 s w).1.sem s).waiters = (w.sem s).waiters ++ [w.futs.length] ∧
        ((semAcquire0 s w).1.sem s).value = (w.sem s).value ∧
        ((semAcquire0 s w).1.fut w.futs.length).st = .pending) ∧
      (semRelease s w).2 = .ok () ∧
      ((∀ f ∈ (w.sem s).waiters, (w.fut f).st ≠ .pending) →
        ((semRelease s w).1.sem s).value = (w.sem s).value + 1) ∧
      (∀ pre f post, (w.sem s).waiters = pre ++ f :: post → (∀ g ∈ pre, (w.fut g).st ≠ .pending) →
        (w.fut f).st = .pending →
        ((semRelease s w).1.sem s).value = (w.sem s).value ∧
        ((semRelease s w).1.fut f).st = .result (.bool true))

/-- **Queue: size bound and `task_done`/`join` counting** (`queues.py`). For every program on
queues (any kind, any `maxsize`) under every schedule with cancellation: `qsize() <= maxsize`
when `maxsize > 0` (`queues.py:114-123, :125-170`); `_unfinished_tasks >= 0` (`task_done` raises
before going below zero, `queues.py:234-235`); and `_finished` is set exactly when
`_unfinished_tasks == 0`, so `join()` (`queues.py:249-250`) blocks exactly while work is
outstanding, including after `shutdown(immediate=True)` (`queues.py:264-271`).

The function-level clauses pin the bodies, in every reachable world (so a queue that drops items,
never counts, or never raises fails this):
* `put_nowait` raises `QueueShutDown` after `shutdown()`, else `QueueFull` when `full()`, changing
  nothing (`queues.py:163-166`); otherwise it adds one item and one unfinished task and clears
  `_finished` (`:167-169`);
* `get_nowait` on an empty queue raises `QueueShutDown` after `shutdown()`, else `QueueEmpty`
  (`:212-215`); otherwise it removes one item, the leftmost for `Queue` (`:63-64, :216`);
* `task_done` raises `ValueError` when no task is unfinished and otherwise counts one down
  (`:234-236`);
* `join` returns without waiting exactly when no task is unfinished (`:249-250`);
* `shutdown(immediate=True)` leaves the queue empty (`:265-269`);
* one test of `put`'s `while self.full()` loop: when not full it is `put_nowait`
  (`:133, :154`); when full it raises `QueueShutDown` after `shutdown()` (`:134-135`), else
  appends one fresh future to `_putters` and leaves the items alone (`:136-139`); `get`'s
  `while self.empty()` loop likewise (`:180-186, :201`). -/
def QueueCount : Prop :=
  ∀ (progs : List (List Op)) (qs : List (QKind × Int)) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, QueueOp qs.length op) →
    Reach (initWorld progs 0 0 [] [] qs) w → ∀ q < qs.length,
      ((w.queue q).maxsize > 0 → ((w.queue q).items.length : Int) ≤ (w.queue q).maxsize) ∧
      0 ≤ (w.queue q).unfinished ∧
      ((w.queue q).finished.value = true ↔ (w.queue q).unfinished = 0) ∧
      (∀ i, (w.queue q).isShutdown = true → qPutNowait q i w = (w, .error .queueShutDown)) ∧
      (∀ i, (w.queue q).isShutdown = false → (w.queue q).full = true →
        qPutNowait q i w = (w, .error .queueFull)) ∧
      (∀ i, (w.queue q).isShutdown = false → (w.queue q).full = false →
        (qPutNowait q i w).2 = .ok () ∧
        ((qPutNowait q i w).1.queue q).items.length = (w.queue q).items.length + 1 ∧
        ((qPutNowait q i w).1.queue q).unfinished = (w.queue q).unfinished + 1 ∧
        ((qPutNowait q i w).1.queue q).finished.value = false) ∧
      ((w.queue q).items = [] →
        qGetNowait q w = (w, .error (if (w.queue q).isShutdown then .queueShutDown else .queueEmpty))) ∧
      (∀ a t, (w.queue q).items = a :: t →
        ((qGetNowait q w).1.queue q).items.length = t.length ∧
        ((w.queue q).kind = .fifo → (qGetNowait q w).2 = .ok a)) ∧
      ((w.queue q).unfinished = 0 →
        qTaskDone q w = (w, .error (.valueError "task_done() called too many times"))) ∧
      (0 < (w.queue q).unfinished → (qTaskDone q w).2 = .ok () ∧
        ((qTaskDone q w).1.queue q).unfinished = (w.queue q).unfinished - 1) ∧
      ((qJoinStart q w).2 = .ok (.ret .none) ↔ (w.queue q).unfinished = 0) ∧
      (qShutdown q true w).2 = .ok () ∧ ((qShutdown q true w).1.queue q).items = [] ∧
      (∀ i, ((w.queue q).full = false → qPutLoop q i w =
          ((qPutNowait q i w).1, match (qPutNowait q i w).2 with
            | .ok _ => .ok none | .error e => .error e)) ∧
        ((w.queue q).full = true → (w.queue q).isShutdown = true →
          qPutLoop q i w = (w, .error .queueShutDown)) ∧
        ((w.queue q).full = true → (w.queue q).isShutdown = false →
          (qPutLoop q i w).2 = .ok (some w.futs.length) ∧
          ((qPutLoop q i w).1.queue q).putters = (w.queue q).putters ++ [w.futs.length] ∧
          ((qPutLoop q i w).1.queue q).items = (w.queue q).items ∧
          ((qPutLoop q i w).1.queue q).unfinished = (w.queue q).unfinished)) ∧
      (((w.queue q).items ≠ [] → qGetLoop q w =
          ((qGetNowait q w).1, match (qGetNowait q w).2 with
            | .ok v => .ok (.inr v) | .error e => .error e)) ∧
        ((w.queue q).items = [] → (w.queue q).isShutdown = true →
          qGetLoop q w = (w, .error .queueShutDown)) ∧
        ((w.queue q).items = [] → (w.queue q).isShutdown = false →
          (qGetLoop q w).2 = .ok (.inl w.futs.length) ∧
          ((qGetLoop q w).1.queue q).getters = (w.queue q).getters ++ [w.futs.length]))

/-- **Event: no lost wakeup** (`locks.py:158-216`). Under every schedule, while an event is
set, every future in its `_waiters` is done, so no `wait()` sleeps on a set event (class
docstring, `locks.py:159-165`; `set` docstring, `:183-186`: "All tasks waiting for it to become
true are awakened. Tasks that call wait() once the flag is true will not block at all").

The function-level clauses pin the bodies, in every reachable world (so an `Event` whose `set`
never sets the flag, or that leaves a waiter asleep, fails this):
* `set()` returns `None`, leaves the flag true and `_waiters` as it was, with every waiter done
  (`locks.py:187-192`);
* `wait()` on a set event returns `True` at once without touching anything (`:207-208`); on a
  clear one it appends one fresh pending future to `_waiters` and awaits it (`:210-213`);
* `clear()` leaves the flag false and `_waiters` as it was (`:194-198`). -/
def EventNoLostWakeup : Prop :=
  ∀ (progs : List (List Op)) (nE : Nat) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, EventOp nE op) →
    Reach (initWorld progs 0 nE [] [] []) w → ∀ e < nE,
      ((w.event e).value = true → ∀ f ∈ (w.event e).waiters, (w.fut f).st ≠ .pending) ∧
      ((evSet (.ev e) w).2 = .ok () ∧ ((evSet (.ev e) w).1.event e).value = true ∧
        ((evSet (.ev e) w).1.event e).waiters = (w.event e).waiters ∧
        ∀ f ∈ (w.event e).waiters, ((evSet (.ev e) w).1.fut f).st ≠ .pending) ∧
      ((w.event e).value = true → evWait0 (.ev e) w = (w, .ok none)) ∧
      ((w.event e).value = false → (evWait0 (.ev e) w).2 = .ok (some w.futs.length) ∧
        ((evWait0 (.ev e) w).1.event e).waiters = (w.event e).waiters ++ [w.futs.length] ∧
        ((evWait0 (.ev e) w).1.fut w.futs.length).st = .pending) ∧
      ((evClear (.ev e) w).1.event e).value = false ∧
      ((evClear (.ev e) w).1.event e).waiters = (w.event e).waiters

end PyLean.AsyncioLocks
