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
`acquire()` is cancelled before or after being woken (`locks.py:412-426`). -/
def SemConserve : Prop :=
  ∀ (progs : List (List Op)) (ss : List SemSt) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, SemOp ss.length op) → (∀ x ∈ ss, ∃ v, semNew v false = .ok x) →
    Reach (initWorld progs 0 0 [] ss []) w → ∀ s < ss.length,
      0 ≤ (w.sem s).value ∧
      (w.sem s).value + (((w.sem s).waiters.filter fun f =>
          (w.fut f).st != .pending && (w.fut f).st != .cancelled).length : Int) +
        ((w.sem s).acqOk : Int) = (ss.getD s default).value + ((w.sem s).relOk : Int)

/-- **Queue: size bound and `task_done`/`join` counting** (`queues.py`). For every program on
queues (any kind, any `maxsize`) under every schedule: `qsize() <= maxsize` when `maxsize > 0`
(`queues.py:114-123, :125-170`); `_unfinished_tasks >= 0` (`task_done` raises before going
below zero, `queues.py:234-235`); and `_finished` is set exactly when `_unfinished_tasks == 0`,
so `join()` (`queues.py:249-250`) blocks exactly while work is outstanding, including after
`shutdown(immediate=True)` (`queues.py:264-271`). -/
def QueueCount : Prop :=
  ∀ (progs : List (List Op)) (qs : List (QKind × Int)) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, QueueOp qs.length op) →
    Reach (initWorld progs 0 0 [] [] qs) w → ∀ q < qs.length,
      ((w.queue q).maxsize > 0 → ((w.queue q).items.length : Int) ≤ (w.queue q).maxsize) ∧
      0 ≤ (w.queue q).unfinished ∧
      ((w.queue q).finished.value = true ↔ (w.queue q).unfinished = 0)

/-- **Event: no lost wakeup** (`locks.py:182-216`). Under every schedule, while an event is
set, every future in its `_waiters` is done, so no `wait()` sleeps on a set event. -/
def EventNoLostWakeup : Prop :=
  ∀ (progs : List (List Op)) (nE : Nat) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, EventOp nE op) →
    Reach (initWorld progs 0 nE [] [] []) w → ∀ e < nE,
      (w.event e).value = true → ∀ f ∈ (w.event e).waiters, (w.fut f).st ≠ .pending

end PyLean.AsyncioLocks
