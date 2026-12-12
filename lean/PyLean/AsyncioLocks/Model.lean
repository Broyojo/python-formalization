import PyLean.Core
import PyLean.CoreLibs.Misc.HeapP

/-!
`asyncio` synchronization primitives and queues under one event loop, CPython 3.15.2:
`Lib/asyncio/locks.py` (Lock, Event, Condition, Semaphore, BoundedSemaphore) and
`Lib/asyncio/queues.py` (Queue, LifoQueue, PriorityQueue, shutdown), run by a model of the parts
of `Lib/asyncio/futures.py`, `Lib/asyncio/tasks.py` and `BaseEventLoop._run_once` they observe.

**The loop.** `World.ready` is `BaseEventLoop._ready` (`Lib/asyncio/base_events.py:851-860`
appends, `:2056-2058` pops from the left). A handle is `Task.__step(exc)` or
`Task.__wakeup(fut)`. A future has a state and a list of done callbacks; every callback in this
model is a task's `__wakeup`, because each future a lock or queue creates is awaited by exactly
the one task that created it. `Future.set_result` and `Future.cancel` schedule the callbacks with
`call_soon` (`futures.py:156-183, 261-272`).

**Tasks.** A task runs a straight-line *program* of operations, as the difftest's coroutine does:
```
for op in ops:
    try: r = await op()        # log (task, index, r)
    except BaseException as e: # log (task, index, e); the program continues
```
A coroutine suspended inside an operation is a `Frame`: which `await` it is stopped at and the
local variables it still needs. `taskStep` mirrors `Task.__step` (`tasks.py:275-366`) and
`taskCancel` mirrors `Task.cancel` (`tasks.py:192-232`), including `_must_cancel` and the
re-cancel of a newly awaited future (`tasks.py:338-342`).

**Scope.** One event loop, no threads, no I/O, no timers (`wait_for`/`timeout` are not modelled),
no `call_soon_threadsafe`. Futures are only awaited by their creator (true of every future the
two files create). Values put on queues are Python ints (so `PriorityQueue`'s `<` cannot raise);
a semaphore's value is an int (a float `value` is out of scope). `Task.cancel(msg)` messages,
`cancelling()`/`uncancel()` counters and `__repr__` are not modelled; `Condition.wait_for` and
`Barrier` are not modelled in this pass. The fields `acqOk`/`relOk` and `Fut.owner` are ghost
state for stating properties; Python has no such fields.
-/

namespace PyLean.AsyncioLocks

open PyLean

/-- Exceptions the primitives raise. Messages are the source's. -/
inductive Exc where
  | cancelled
  | runtimeError (msg : String)
  | valueError (msg : String)
  | queueShutDown
  | queueFull
  | queueEmpty
  | invalidState (msg : String)
  /-- `asyncio.BrokenBarrierError` (`Lib/asyncio/exceptions.py:61-62`), a `RuntimeError` subclass. -/
  | brokenBarrier (msg : String)
  /-- An exception raised by user code the primitives call (a predicate, a comparison, an
  attribute lookup, `__bool__`, `__format__`): its class name and message. -/
  | raised (cls msg : String)
  | modelFuel
  deriving Repr, DecidableEq, Inhabited

def Exc.className : Exc → String
  | .cancelled => "CancelledError"
  | .runtimeError _ => "RuntimeError"
  | .valueError _ => "ValueError"
  | .queueShutDown => "QueueShutDown"
  | .queueFull => "QueueFull"
  | .queueEmpty => "QueueEmpty"
  | .invalidState _ => "InvalidStateError"
  | .brokenBarrier _ => "BrokenBarrierError"
  | .raised c _ => c
  | .modelFuel => "<model fuel exhausted>"

def Exc.message : Exc → String
  | .runtimeError m | .valueError m | .invalidState m | .brokenBarrier m | .raised _ m => m
  | _ => ""

/-- Python values an operation returns. -/
inductive Val where
  | none
  | bool (b : Bool)
  | int (i : Int)
  deriving Repr, DecidableEq, Inhabited

/-- Which awaited `Event` a frame refers to: a user `Event`, or a queue's `_finished`. -/
inductive EvRef where
  | ev (e : Nat)
  | qfin (q : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Ghost: the object whose waiter list a future was created for. -/
inductive Owner where
  | lock (l : Nat)
  | ev (r : EvRef)
  | cond (c : Nat)
  | sem (s : Nat)
  | qget (q : Nat)
  | qput (q : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `_PENDING`, `_FINISHED` with a result, `_CANCELLED` (`futures.py:20-22`). -/
inductive FSt where
  | pending
  | result (v : Val)
  | cancelled
  deriving Repr, DecidableEq, Inhabited

structure Fut where
  st : FSt := .pending
  /-- `_callbacks`: the tasks whose `__wakeup` is registered. -/
  cbs : List Nat := []
  owner : Owner := .lock 0
  deriving Repr, DecidableEq, Inhabited

/-- `Future.done()`, `futures.py:191-197`. -/
def Fut.done (f : Fut) : Bool := f.st != .pending
/-- `Future.cancelled()`, `futures.py:185-187`. -/
def Fut.isCancelled (f : Fut) : Bool := f.st == .cancelled

inductive Handle where
  | step (t : Nat) (exc : Option Exc)
  | wakeup (t : Nat) (f : Nat)
  deriving Repr, DecidableEq, Inhabited

structure LockSt where
  locked : Bool := false
  /-- `_waiters`; `None` (`locks.py:76`) reads the same as an empty deque at :98-99 and :146. -/
  waiters : List Nat := []
  acqOk : Nat := 0
  relOk : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure EvSt where
  value : Bool := false
  waiters : List Nat := []
  deriving Repr, DecidableEq, Inhabited

structure CondSt where
  lock : Nat := 0
  waiters : List Nat := []
  deriving Repr, DecidableEq, Inhabited

structure SemSt where
  value : Int := 1
  /-- `_waiters`; `None` (`locks.py:370`) reads as an empty deque at :384, :439. -/
  waiters : List Nat := []
  /-- `BoundedSemaphore._bound_value`; `none` for a plain `Semaphore`. -/
  bound : Option Int := none
  acqOk : Nat := 0
  relOk : Nat := 0
  deriving Repr, DecidableEq, Inhabited

inductive QKind where
  | fifo
  | lifo
  | prio
  deriving Repr, DecidableEq, Inhabited

structure QSt where
  kind : QKind := .fifo
  maxsize : Int := 0
  items : List Int := []
  getters : List Nat := []
  putters : List Nat := []
  unfinished : Int := 0
  finished : EvSt := { value := true }
  isShutdown : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `_BarrierState`, `locks.py:469-473`. -/
inductive BState where
  | filling
  | draining
  | resetting
  | broken
  deriving Repr, DecidableEq, Inhabited

/-- A barrier's attributes (`locks.py:490-494`); `parties` is whatever object was passed (in the
event-loop world an `int`). -/
structure BarSt (α : Type) where
  cond : Nat
  parties : α
  state : BState := .filling
  count : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- A `wait_for` predicate a program can pass (the difftest's lambdas); its meaning is `predRun`.
Statements about `wait_for` quantify over every predicate (any world action), not these. -/
inductive Pred where
  /-- `lambda: ev.is_set()` -/
  | evIsSet (e : Nat)
  /-- `lambda: q.qsize()`, an int (true when non-zero) -/
  | qSize (q : Nat)
  /-- `lambda: 1 / 0` -/
  | boom
  deriving Repr, DecidableEq, Inhabited

/-- Who called `Condition.wait_for` (and so what happens when it returns or raises). -/
inductive WK where
  /-- `await cond.wait_for(p)` in a program. -/
  | user (p : Pred)
  /-- `Barrier._block` inside `Barrier.wait` (`locks.py:540-544`). -/
  | barBlock (b : Nat)
  /-- `Barrier._wait` inside `Barrier.wait`, with the task's `index` (`locks.py:564`). -/
  | barWait (b : Nat) (index : Int)
  deriving Repr, DecidableEq, Inhabited

/-- The body of an `async with self._cond:` in a barrier method. -/
inductive BOp where
  | wait
  | reset
  | abort
  deriving Repr, DecidableEq, Inhabited

/-- One step of a task program. -/
inductive Op where
  | lAcq (l : Nat) | lRel (l : Nat) | lLocked (l : Nat) | lEnter (l : Nat) | lExit (l : Nat)
  | eWait (e : Nat) | eSet (e : Nat) | eClear (e : Nat) | eIsSet (e : Nat)
  | cWait (c : Nat) | cNotify (c : Nat) (n : Int) | cNotifyAll (c : Nat)
  | cAcq (c : Nat) | cRel (c : Nat) | cLocked (c : Nat)
  | sAcq (s : Nat) | sRel (s : Nat) | sLocked (s : Nat)
  | qPut (q : Nat) (x : Int) | qGet (q : Nat) | qPutNw (q : Nat) (x : Int) | qGetNw (q : Nat)
  | qDone (q : Nat) | qJoin (q : Nat) | qShutdown (q : Nat) (imm : Bool)
  | qSize (q : Nat) | qFull (q : Nat) | qEmpty (q : Nat)
  | sleep0
  | cancel (t : Nat)
  | cWaitFor (c : Nat) (p : Pred)
  | bWait (b : Nat) | bEnter (b : Nat) | bReset (b : Nat) | bAbort (b : Nat)
  | bNWaiting (b : Nat) | bBroken (b : Nat)
  /-- `async with` on a `Semaphore`/`BoundedSemaphore` or a `Condition`: the inherited
  `_ContextManagerMixin.__aenter__`/`__aexit__` (`locks.py:13-20`). -/
  | sEnter (s : Nat) | sExit (s : Nat) | cEnter (c : Nat) | cExit (c : Nat)
  deriving Repr, DecidableEq, Inhabited

instance : DecidableEq (Except Exc Val)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- What a suspended `Lock.acquire` returns into. -/
inductive LKont where
  /-- `await lock.acquire()` (or `cond.acquire()`), value `True`. -/
  | op
  /-- `_ContextManagerMixin.__aenter__`, value `None` (`locks.py:13-17`). -/
  | enter
  /-- The re-acquire loop of `Condition.wait` (`locks.py:282-293`): the outcome of the inner
  `try` (`pend`) and whether a `CancelledError` was caught so far (`err`). -/
  | reacq (c : Nat) (pend : Except Exc Val) (err : Bool)
  /-- The same loop inside a `Condition.wait` called by `wait_for` on behalf of `k`. -/
  | reacqK (c : Nat) (pend : Except Exc Val) (err : Bool) (k : WK)
  /-- `async with self._cond:` entering a barrier method (`locks.py:518, 583, 598`). -/
  | barEnter (b : Nat) (op : BOp)
  deriving Repr, DecidableEq, Inhabited

/-- Where a task's coroutine is suspended. -/
inductive Frame where
  /-- Created; `__step` scheduled, coroutine not started. -/
  | start
  /-- At the bare `yield` of `__sleep0` (`tasks.py:699-707`). -/
  | sleep0
  /-- `await fut` in `Lock.acquire`, `locks.py:110`. -/
  | lockAcq (l f : Nat) (k : LKont)
  /-- `await fut` in `Event.wait`, `locks.py:213` (for `qfin q`: inside `Queue.join`). -/
  | evWait (r : EvRef) (f : Nat)
  /-- `await fut` in `Condition.wait`, `locks.py:272`. -/
  | condWait (c f : Nat)
  /-- `await fut` in a `Condition.wait` called by `wait_for` on behalf of `k`. -/
  | condWaitK (c f : Nat) (k : WK)
  /-- `await fut` in `Semaphore.acquire`, `locks.py:407`. -/
  | semAcq (s f : Nat)
  /-- The same `await fut`, in a `Semaphore.acquire` awaited by `_ContextManagerMixin.__aenter__`
  (`locks.py:14`), which returns `None` (`:17`). -/
  | semEnter (s f : Nat)
  /-- `await putter` in `Queue.put`, `queues.py:139`. -/
  | qPut (q f : Nat) (x : Int)
  /-- `await getter` in `Queue.get`, `queues.py:186`. -/
  | qGet (q f : Nat)
  /-- The coroutine returned or raised. -/
  | finished
  deriving Repr, DecidableEq, Inhabited

inductive TEnd where
  | pending
  | ok
  | cancelled
  deriving Repr, DecidableEq, Inhabited

structure Task where
  frame : Frame := .start
  /-- Program operations after the current one. -/
  rest : List Op := []
  /-- Index of the current operation (for the log). -/
  pc : Nat := 0
  mustCancel : Bool := false
  futWaiter : Option Nat := none
  done : TEnd := .pending
  deriving Repr, DecidableEq, Inhabited

structure World where
  futs : List Fut := []
  tasks : List Task := []
  ready : List Handle := []
  locks : List LockSt := []
  events : List EvSt := []
  conds : List CondSt := []
  sems : List SemSt := []
  queues : List QSt := []
  /-- Barriers (with `int` parties). -/
  bars : List (BarSt Int) := []
  /-- `(task, op index, outcome)` in the order operations finish. -/
  log : List (Nat × Nat × Except Exc Val) := []
  deriving Repr, Inhabited

/-! ### The state-and-exception monad: an exception keeps the state changes made before it. -/

def M (α : Type) := World → World × Except Exc α

instance : Monad M where
  pure a := fun w => (w, .ok a)
  bind m k := fun w => match m w with
    | (w', .ok a) => k a w'
    | (w', .error e) => (w', .error e)

instance : MonadExceptOf Exc M where
  throw e := fun w => (w, .error e)
  tryCatch m h := fun w => match m w with
    | (w', .ok a) => (w', .ok a)
    | (w', .error e) => h e w'

@[simp] theorem M.pure_run {α} (a : α) (w : World) : (pure a : M α) w = (w, .ok a) := rfl
@[simp] theorem M.bind_run {α β} (m : M α) (k : α → M β) (w : World) :
    (m >>= k) w = match m w with
      | (w', .ok a) => k a w'
      | (w', .error e) => (w', .error e) := rfl
@[simp] theorem M.throw_run {α} (e : Exc) (w : World) : (throw e : M α) w = (w, .error e) := rfl

/-- Run `m` and return its outcome as a value (Python `try`/`except BaseException`). -/
def capture {α} (m : M α) : M (Except Exc α) := fun w => let (w', r) := m w; (w', .ok r)

/-- `try: m finally: fin` — an exception from `fin` replaces `m`'s outcome. -/
def finallyM {α} (m : M α) (fin : M Unit) : M α := fun w =>
  let (w1, r) := m w
  match fin w1 with
  | (w2, .ok ()) => (w2, r)
  | (w2, .error e) => (w2, .error e)

def rethrow {α} : Except Exc α → M α
  | .ok a => pure a
  | .error e => throw e

def modify' (f : World → World) : M Unit := fun w => (f w, .ok ())
def read {α} (f : World → α) : M α := fun w => (w, .ok (f w))

/-! ### Futures and the ready queue -/

def getFut (f : Nat) : M Fut := read (·.futs.getD f default)
def setFut (f : Nat) (x : Fut) : M Unit := modify' fun w => { w with futs := w.futs.set f x }

/-- `loop.create_future()`: a pending future with no callbacks. -/
def newFut (o : Owner) : M Nat := fun w =>
  ({ w with futs := w.futs ++ [{ owner := o }] }, .ok w.futs.length)

/-- `loop.call_soon`, `base_events.py:851-860`: append to `_ready`. -/
def schedule (h : Handle) : M Unit := modify' fun w => { w with ready := w.ready ++ [h] }

/-- `Future.__schedule_callbacks`, `futures.py:171-183`: copy, clear, then `call_soon` each. -/
def scheduleCallbacks (f : Nat) : M Unit := do
  let x ← getFut f
  setFut f { x with cbs := [] }
  modify' fun w => { w with ready := w.ready ++ x.cbs.map (Handle.wakeup · f) }

/-- `Future.cancel`, `futures.py:156-169`. -/
def futCancel (f : Nat) : M Bool := do
  let x ← getFut f
  if x.st != .pending then return false
  setFut f { x with st := .cancelled }
  scheduleCallbacks f
  return true

/-- `Future.set_result`, `futures.py:261-272`. -/
def futSetResult (f : Nat) (v : Val) : M Unit := do
  let x ← getFut f
  if x.st != .pending then throw (.invalidState "~state")
  setFut f { x with st := .result v }
  scheduleCallbacks f

/-- `Future.add_done_callback(task.__wakeup)`, `futures.py:230-243`. -/
def futAddDoneCb (f t : Nat) : M Unit := do
  let x ← getFut f
  if x.st != .pending then schedule (.wakeup t f)
  else setFut f { x with cbs := x.cbs ++ [t] }

/-- The rest of `await fut` after the task is resumed (`futures.py:296-302`): with an exception
the `yield` raises it; otherwise `done()` is re-checked and `result()` (`:199-213`) returns or
raises `CancelledError`. -/
def awaitResume (f : Nat) (exc : Option Exc) : M Val := do
  match exc with
  | some e => throw e
  | none =>
    let x ← getFut f
    match x.st with
    | .pending => throw (.runtimeError "await wasn't used with future")
    | .result v => pure v
    | .cancelled => throw .cancelled

/-- `deque.remove(fut)` (by identity), `Modules/_collectionsmodule.c:1461-1497`. -/
def dequeRemove (l : List Nat) (f : Nat) : Except Exc (List Nat) :=
  if f ∈ l then .ok (l.erase f) else .error (.valueError "deque.remove(x): x not in deque")

/-! ### Lock, `locks.py:23-155` -/

def getL (l : Nat) : M LockSt := read (·.locks.getD l default)
def setL (l : Nat) (s : LockSt) : M Unit := modify' fun w => { w with locks := w.locks.set l s }

/-- `all(w.cancelled() for w in self._waiters)`, `locks.py:99`. -/
def allCancelled (ws : List Nat) : M Bool := do
  let fs ← read (·.futs)
  return ws.all fun f => (fs.getD f default).isCancelled

/-- `Lock._wake_up_first`, `locks.py:144-155`. -/
def lockWakeUpFirst (l : Nat) : M Unit := do
  let s ← getL l
  match s.waiters with
  | [] => pure ()
  | f :: _ =>
    let x ← getFut f
    if !x.done then futSetResult f (.bool true)

/-- `Lock.acquire` up to its `await` (`locks.py:98-106`): `none` when the fast path took the
lock (`return True`), `some fut` when the task must wait on `fut`. -/
def lockAcquire0 (l : Nat) : M (Option Nat) := do
  let s ← getL l
  if !s.locked && (← allCancelled s.waiters) then
    setL l { s with locked := true, acqOk := s.acqOk + 1 }
    return none
  let f ← newFut (.lock l)
  let s ← getL l
  setL l { s with waiters := s.waiters ++ [f] }
  return some f

/-- `Lock.acquire` after `await fut` (`locks.py:108-125`). -/
def lockAcquireResume (l f : Nat) (exc : Option Exc) : M Unit := do
  let r ← capture (finallyM (discard (awaitResume f exc)) (do
    let s ← getL l
    let ws ← rethrow (dequeRemove s.waiters f)
    setL l { s with waiters := ws }))
  match r with
  | .error .cancelled =>
    if !(← getL l).locked then lockWakeUpFirst l
    throw .cancelled
  | .error e => throw e
  | .ok () =>
    let s ← getL l
    setL l { s with locked := true, acqOk := s.acqOk + 1 }

/-- `Lock.release`, `locks.py:127-142`. -/
def lockRelease (l : Nat) : M Unit := do
  let s ← getL l
  if s.locked then
    setL l { s with locked := false, relOk := s.relOk + 1 }
    lockWakeUpFirst l
  else throw (.runtimeError "Lock is not acquired.")

/-! ### Event, `locks.py:158-216` -/

def getEv : EvRef → M EvSt
  | .ev e => read (·.events.getD e default)
  | .qfin q => read fun w => (w.queues.getD q default).finished
def setEv : EvRef → EvSt → M Unit
  | .ev e, s => modify' fun w => { w with events := w.events.set e s }
  | .qfin q, s => modify' fun w =>
      { w with queues := w.queues.set q { w.queues.getD q default with finished := s } }

/-- `Event.set`, `locks.py:182-192`. -/
def evSet (r : EvRef) : M Unit := do
  let s ← getEv r
  if !s.value then
    setEv r { s with value := true }
    for f in s.waiters do
      if !(← getFut f).done then futSetResult f (.bool true)

/-- `Event.clear`, `locks.py:194-198`. -/
def evClear (r : EvRef) : M Unit := do
  let s ← getEv r
  setEv r { s with value := false }

/-- `Event.wait` up to its `await` (`locks.py:207-211`). -/
def evWait0 (r : EvRef) : M (Option Nat) := do
  if (← getEv r).value then return none
  let f ← newFut (.ev r)
  let s ← getEv r
  setEv r { s with waiters := s.waiters ++ [f] }
  return some f

/-- `Event.wait` after `await fut` (`locks.py:212-216`). -/
def evWaitResume (r : EvRef) (f : Nat) (exc : Option Exc) : M Unit :=
  finallyM (discard (awaitResume f exc)) (do
    let s ← getEv r
    let ws ← rethrow (dequeRemove s.waiters f)
    setEv r { s with waiters := ws })

/-! ### Semaphore and BoundedSemaphore, `locks.py:352-465` -/

def getS (s : Nat) : M SemSt := read (·.sems.getD s default)
def setS (s : Nat) (x : SemSt) : M Unit := modify' fun w => { w with sems := w.sems.set s x }

/-- `Semaphore.__init__` / `BoundedSemaphore.__init__`, `locks.py:367-371, 458-460`. -/
def semNew (value : Int) (bounded : Bool) : Except Exc SemSt :=
  if value < 0 then .error (.valueError "Semaphore initial value must be >= 0")
  else .ok { value, bound := if bounded then some value else none }

/-- `Semaphore.locked`, `locks.py:380-384`. -/
def semLocked (s : Nat) : M Bool := do
  let x ← getS s
  let fs ← read (·.futs)
  return x.value == 0 || x.waiters.any fun f => !(fs.getD f default).isCancelled

/-- The `for` loop of `Semaphore._wake_up_next`, `locks.py:442-448`. -/
def semWakeScan (s : Nat) : List Nat → M Bool
  | [] => pure false
  | f :: fs => do
    if !(← getFut f).done then
      let x ← getS s
      setS s { x with value := x.value - 1 }
      futSetResult f (.bool true)
      return true
    semWakeScan s fs

/-- `Semaphore._wake_up_next`, `locks.py:437-448`. -/
def semWakeUpNext (s : Nat) : M Bool := do
  let x ← getS s
  if x.waiters.isEmpty then return false
  semWakeScan s x.waiters

/-- `while self._value > 0: if not self._wake_up_next(): break`, `locks.py:423-425`. Each
iteration that continues marks one more waiter done, so `len(_waiters) + 1` iterations are
enough; the caller passes that fuel. -/
def semWakeLoop (s : Nat) : Nat → M Unit
  | 0 => throw .modelFuel
  | n + 1 => do
    if (← getS s).value > 0 then
      if ← semWakeUpNext s then semWakeLoop s n

/-- `Semaphore.acquire` up to its `await` (`locks.py:395-403`). -/
def semAcquire0 (s : Nat) : M (Option Nat) := do
  if !(← semLocked s) then
    let x ← getS s
    setS s { x with value := x.value - 1, acqOk := x.acqOk + 1 }
    return none
  let f ← newFut (.sem s)
  let x ← getS s
  setS s { x with waiters := x.waiters ++ [f] }
  return some f

/-- `Semaphore.acquire` after `await fut` (`locks.py:405-426`). -/
def semAcquireResume (s f : Nat) (exc : Option Exc) : M Unit := do
  let r ← capture (finallyM (discard (awaitResume f exc)) (do
    let x ← getS s
    let ws ← rethrow (dequeRemove x.waiters f)
    setS s { x with waiters := ws }))
  let r2 ← capture (do
    match r with
    | .error .cancelled =>
      let y ← getFut f
      if y.done && !y.isCancelled then
        let x ← getS s
        setS s { x with value := x.value + 1 }
      throw .cancelled
    | .error e => throw e
    | .ok () => pure ())
  semWakeLoop s ((← getS s).waiters.length + 1)
  rethrow r2
  let x ← getS s
  setS s { x with acqOk := x.acqOk + 1 }

/-- `Semaphore.release` (`locks.py:428-435`), behind `BoundedSemaphore.release`'s check
(`locks.py:462-465`) when the semaphore is bounded. -/
def semRelease (s : Nat) : M Unit := do
  let x ← getS s
  if let some b := x.bound then
    if x.value >= b then throw (.valueError "BoundedSemaphore released too many times")
  setS s { x with value := x.value + 1, relOk := x.relOk + 1 }
  discard (semWakeUpNext s)

/-! ### Condition, `locks.py:219-349` -/

def getC (c : Nat) : M CondSt := read (·.conds.getD c default)
def setC (c : Nat) (x : CondSt) : M Unit := modify' fun w => { w with conds := w.conds.set c x }

/-- The `for` loop of `Condition._notify`, `locks.py:334-341`: for each waiter in deque order,
first `if idx >= n: break`, then `if not fut.done(): idx += 1; fut.set_result(False)`. `ge idx` is
the outcome of `idx >= n` with its truth value (for an `int` `n`, `intGe n`; a float or another
object compares however its `__le__`/`__ge__` says, and may raise). -/
def condNotifyLoop (ge : Int → Except Exc Bool) : List Nat → Int → M Unit
  | [], _ => pure ()
  | f :: fs, idx => do
    if ← rethrow (ge idx) then return
    if !(← getFut f).done then
      futSetResult f (.bool false)
      condNotifyLoop ge fs (idx + 1)
    else condNotifyLoop ge fs idx

/-- `idx >= n` for an `int` `n`. -/
def intGe (n : Int) (idx : Int) : Except Exc Bool := .ok (decide (idx ≥ n))

/-- `Condition._notify(n)`, `locks.py:333-341`: `idx = 0`, then the loop over `self._waiters`. -/
def condNotifyIn (c : Nat) (ge : Int → Except Exc Bool) : M Unit := do
  condNotifyLoop ge (← getC c).waiters 0

/-- `Condition.notify(n)`, `locks.py:317-331`: `self.locked()` (the lock's `_locked`) is tested
before `n` is used at all. -/
def condNotifyG (c : Nat) (ge : Int → Except Exc Bool) : M Unit := do
  let x ← getC c
  if !(← getL x.lock).locked then throw (.runtimeError "cannot notify on un-acquired lock")
  condNotifyIn c ge

def condNotify (c : Nat) (n : Int) : M Unit := condNotifyG c (intGe n)

/-- `Condition.notify_all`, `locks.py:343-349`: `self.notify(len(self._waiters))`. -/
def condNotifyAll (c : Nat) : M Unit := do
  condNotify c (← getC c).waiters.length

/-! ### Queue, `queues.py:33-309` -/

def getQ (q : Nat) : M QSt := read (·.queues.getD q default)
def setQ (q : Nat) (x : QSt) : M Unit := modify' fun w => { w with queues := w.queues.set q x }

def intLt : CoreLibs.Misc.LtP Int := fun a b => .ok (decide (a < b))

/-- `_put`: `Queue._put` (`queues.py:66-67`), `LifoQueue._put` (`:305-306`) append;
`PriorityQueue._put` (`:292-293`) is `heapq.heappush`. -/
def qPutRaw (x : QSt) (item : Int) : QSt :=
  match x.kind with
  | .prio => { x with items := (CoreLibs.Misc.heappushP intLt x.items item).1 }
  | _ => { x with items := x.items ++ [item] }

/-- `_get` on a non-empty queue: `Queue._get` (`queues.py:63-64`) pops the left,
`LifoQueue._get` (`:308-309`) the right, `PriorityQueue._get` (`:295-296`) is `heappop`. -/
def qGetRaw (x : QSt) : QSt × Int :=
  match x.kind with
  | .fifo => ({ x with items := x.items.tail }, x.items.headD 0)
  | .lifo => ({ x with items := x.items.dropLast }, x.items.getLastD 0)
  | .prio =>
    let (h, r) := CoreLibs.Misc.heappopP intLt x.items
    ({ x with items := h }, match r with | .ok v => v | .error _ => 0)

/-- `Queue.full`, `queues.py:114-123`. -/
def QSt.full (x : QSt) : Bool :=
  if x.maxsize <= 0 then false else decide ((x.items.length : Int) >= x.maxsize)

/-- `Queue._wakeup_next`, `queues.py:71-77`. -/
def qWakeupLoop : List Nat → M (List Nat)
  | [] => pure []
  | f :: fs => do
    if !(← getFut f).done then
      futSetResult f .none
      return fs
    qWakeupLoop fs

def qWakeupGetters (q : Nat) : M Unit := do
  let ws ← qWakeupLoop (← getQ q).getters
  let x ← getQ q
  setQ q { x with getters := ws }

def qWakeupPutters (q : Nat) : M Unit := do
  let ws ← qWakeupLoop (← getQ q).putters
  let x ← getQ q
  setQ q { x with putters := ws }

/-- `Queue.put_nowait`, `queues.py:156-170`. -/
def qPutNowait (q : Nat) (item : Int) : M Unit := do
  let x ← getQ q
  if x.isShutdown then throw .queueShutDown
  if x.full then throw .queueFull
  let x := qPutRaw x item
  setQ q { x with unfinished := x.unfinished + 1 }
  evClear (.qfin q)
  qWakeupGetters q

/-- `Queue.get_nowait`, `queues.py:203-218`. -/
def qGetNowait (q : Nat) : M Int := do
  let x ← getQ q
  if x.items.isEmpty then
    if x.isShutdown then throw .queueShutDown
    throw .queueEmpty
  let (x, item) := qGetRaw x
  setQ q x
  qWakeupPutters q
  return item

/-- One test of `while self.full():` in `Queue.put` (`queues.py:133-137`) and the final
`return self.put_nowait(item)` (`:154`). -/
def qPutLoop (q : Nat) (item : Int) : M (Option Nat) := do
  let x ← getQ q
  if x.full then
    if x.isShutdown then throw .queueShutDown
    let f ← newFut (.qput q)
    let x ← getQ q
    setQ q { x with putters := x.putters ++ [f] }
    return some f
  qPutNowait q item
  return none

/-- The `except:` clause of `Queue.put`, `queues.py:140-153`. -/
def qPutExcept (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.putters f with
  | .ok ws => setQ q { x with putters := ws }
  | .error _ => pure ()
  if !(← getQ q).full && !(← getFut f).isCancelled then qWakeupPutters q
  throw e

/-- One test of `while self.empty():` in `Queue.get` (`queues.py:180-184`), and the final
`return self.get_nowait()` (`:201`). -/
def qGetLoop (q : Nat) : M (Sum Nat Int) := do
  let x ← getQ q
  if x.items.isEmpty then
    if x.isShutdown && x.items.isEmpty then throw .queueShutDown
    let f ← newFut (.qget q)
    let x ← getQ q
    setQ q { x with getters := x.getters ++ [f] }
    return .inl f
  return .inr (← qGetNowait q)

/-- The `except:` clause of `Queue.get`, `queues.py:187-200`. -/
def qGetExcept (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.getters f with
  | .ok ws => setQ q { x with getters := ws }
  | .error _ => pure ()
  if !(← getQ q).items.isEmpty && !(← getFut f).isCancelled then qWakeupGetters q
  throw e

/-- `Queue.task_done`, `queues.py:220-238`. -/
def qTaskDone (q : Nat) : M Unit := do
  let x ← getQ q
  if x.unfinished <= 0 then throw (.valueError "task_done() called too many times")
  setQ q { x with unfinished := x.unfinished - 1 }
  if x.unfinished - 1 == 0 then evSet (.qfin q)

/-- `while not self.empty(): self._get(); ...` in `Queue.shutdown`, `queues.py:266-269`. -/
def qDrain (q : Nat) : Nat → M Unit
  | 0 => throw .modelFuel
  | n + 1 => do
    let x ← getQ q
    if !x.items.isEmpty then
      let (x, _) := qGetRaw x
      setQ q (if x.unfinished > 0 then { x with unfinished := x.unfinished - 1 } else x)
      qDrain q n

/-- `while waiters: w = waiters.popleft(); if not w.done(): w.set_result(None)`,
`queues.py:273-280`. -/
def qReleaseAll : List Nat → M Unit
  | [] => pure ()
  | f :: fs => do
    if !(← getFut f).done then futSetResult f .none
    qReleaseAll fs

/-- `Queue.shutdown`, `queues.py:252-280`. -/
def qShutdown (q : Nat) (immediate : Bool) : M Unit := do
  let x ← getQ q
  setQ q { x with isShutdown := true }
  if immediate then
    qDrain q (x.items.length + 1)
    if (← getQ q).unfinished == 0 then evSet (.qfin q)
  let gs := (← getQ q).getters
  let x ← getQ q
  setQ q { x with getters := [] }
  qReleaseAll gs
  let ps := (← getQ q).putters
  let x ← getQ q
  setQ q { x with putters := [] }
  qReleaseAll ps

/-! ### Tasks -/

def getT (t : Nat) : M Task := read (·.tasks.getD t default)
def setT (t : Nat) (x : Task) : M Unit := modify' fun w => { w with tasks := w.tasks.set t x }

/-- `Task.cancel`, `tasks.py:192-232` (the message and `_num_cancels_requested` are not
modelled). -/
def taskCancel (j : Nat) : M Bool := do
  let x ← getT j
  if x.done != .pending then return false
  let cancelled ← match x.futWaiter with
    | some f => futCancel f
    | none => pure false
  if cancelled then return true
  let x ← getT j
  setT j { x with mustCancel := true }
  return true

/-- How an operation's coroutine leaves the task: it returned, it awaits a future, or it
reached the bare `yield` of `sleep(0)`. -/
inductive Susp where
  | ret (v : Val)
  | wait (f : Nat) (fr : Frame)
  | bare

def lockAcqOp (l : Nat) (k : LKont) (v : Val) : M Susp := do
  match ← lockAcquire0 l with
  | none => return .ret v
  | some f => return .wait f (.lockAcq l f k)

/-- `if err is not None: raise err`, then the inner `try`'s outcome (`locks.py:289-293`). -/
def condAfterReacq (pend : Except Exc Val) (err : Bool) : M Susp :=
  if err then throw .cancelled else .ret <$> rethrow pend

/-- `while True: try: await self.acquire(); break ...`, `locks.py:282-288`, started afresh; a
suspension resumes in frame `.lockAcq lk f (rk pend err)`. -/
def condReacqF (c : Nat) (pend : Except Exc Val) (err : Bool) (rk : Except Exc Val → Bool → LKont) :
    M Susp := do
  let lk := (← getC c).lock
  match ← lockAcquire0 lk with
  | none => condAfterReacq pend err
  | some f => return .wait f (.lockAcq lk f (rk pend err))

def condReacq (c : Nat) (pend : Except Exc Val) (err : Bool) : M Susp := condReacqF c pend err (.reacq c)

/-- `except BaseException: self._notify(1); raise`, `locks.py:294-301`. -/
def condOuter (c : Nat) (m : M Susp) : M Susp :=
  tryCatch m fun e => do condNotifyIn c (intGe 1); throw e

/-- `Condition.wait` up to `await fut` (`locks.py:263-272`), suspending in frame `mk fut`. -/
def condWaitStartF (c : Nat) (mk : Nat → Frame) : M Susp := do
  let x ← getC c
  if !(← getL x.lock).locked then throw (.runtimeError "cannot wait on un-acquired lock")
  let f ← newFut (.cond c)
  lockRelease x.lock
  let x ← getC c
  setC c { x with waiters := x.waiters ++ [f] }
  return .wait f (mk f)

def condWaitStart (c : Nat) : M Susp := condWaitStartF c (.condWait c)

/-- `Condition.wait` after `await fut` (`locks.py:272-301`). -/
def condWaitResumeF (c f : Nat) (exc : Option Exc) (rk : Except Exc Val → Bool → LKont) : M Susp :=
  condOuter c (do
    let pend ← capture (finallyM (do discard (awaitResume f exc); pure (Val.bool true)) (do
      let x ← getC c
      let ws ← rethrow (dequeRemove x.waiters f)
      setC c { x with waiters := ws }))
    condReacqF c pend false rk)

def condWaitResume (c f : Nat) (exc : Option Exc) : M Susp := condWaitResumeF c f exc (.reacq c)

/-- `Condition.wait` after `await self.acquire()` in the re-acquire loop (`locks.py:284-301`). -/
def condReacqResumeF (c l f : Nat) (pend : Except Exc Val) (err : Bool) (exc : Option Exc)
    (rk : Except Exc Val → Bool → LKont) : M Susp :=
  condOuter c (do
    match ← capture (lockAcquireResume l f exc) with
    | .ok () => condAfterReacq pend err
    | .error .cancelled => condReacqF c pend true rk
    | .error e => throw e)

/-! ### `Condition.wait_for` and `Barrier`, `locks.py:303-315, 476-617` -/

def getB (b : Nat) : M (BarSt Int) := read (·.bars.getD b default)
def setB (b : Nat) (x : BarSt Int) : M Unit := modify' fun w => { w with bars := w.bars.set b x }

/-- What a predicate returns: the object and the outcome of its truth test (`not result` calls
`__bool__`, which may raise). -/
abbrev PRes := Val × Except Exc Bool

def valTruth : Val → Bool
  | .none => false
  | .bool b => b
  | .int i => i != 0

/-- The difftest's predicates. -/
def predRun : Pred → M PRes
  | .evIsSet e => do let v := (← getEv (.ev e)).value; return (.bool v, .ok v)
  | .qSize q => do let n : Int := (← getQ q).items.length; return (.int n, .ok (n != 0))
  | .boom => throw (.raised "ZeroDivisionError" "division by zero")

/-- `Barrier._block`'s predicate, `lambda: self._state not in (DRAINING, RESETTING)`
(`locks.py:541-543`), and `Barrier._wait`'s, `lambda: self._state is not FILLING` (`:564`). -/
def predOf : WK → M PRes
  | .user p => predRun p
  | .barBlock b => do
    let st := (← getB b).state
    let t := !(st == .draining || st == .resetting)
    return (.bool t, .ok t)
  | .barWait b _ => do
    let t := (← getB b).state != .filling
    return (.bool t, .ok t)

/-- `Condition.wait_for(predicate)`, `locks.py:311-313`: `result = predicate()`, then
`while not result:` starts `await self.wait()` (suspending in frame `condWaitK c fut k`), or the
loop ends with the predicate's object. `pred` is any world action. -/
def wfLoopG (c : Nat) (pred : M PRes) (k : WK) : M (Sum Val Susp) := do
  let (v, t) ← pred
  if ← rethrow t then return .inl v
  return .inr (← condWaitStartF c (fun f => .condWaitK c f k))

/-- One pass of `wait_for`'s loop after a `self.wait()` segment ended with `r`
(`locks.py:312-314`): still suspended, or (returned) evaluate the predicate again, or (raised)
propagate. -/
def wfStageG (c : Nat) (pred : M PRes) (k : WK) (r : Except Exc Susp) : M (Sum Val Susp) :=
  match r with
  | .ok (.wait f fr) => pure (.inr (.wait f fr))
  | .ok _ => wfLoopG c pred k
  | .error e => throw e

/-- `async with self._cond:`'s `__aexit__` (`locks.py:19-20`) after the body of a barrier method
ended with `r`: a suspended body is not exited yet; otherwise `self.release()`, whose exception
replaces the body's outcome. -/
def barWithExit (b : Nat) (r : Except Exc Susp) : M Susp :=
  match r with
  | .ok (.wait f fr) => pure (.wait f fr)
  | _ => do
    lockRelease (← getC (← getB b).cond).lock
    rethrow r

/-- `Barrier._exit`, `locks.py:569-575`. -/
def barExit (b : Nat) : M Unit := do
  let x ← getB b
  if x.count == 0 then
    if x.state == .resetting || x.state == .draining then setB b { x with state := .filling }
    condNotifyAll (← getB b).cond

/-- The `finally:` of `Barrier.wait` (`locks.py:529-532`) after the `try` body ended with `r`: a
suspended body has not left the `try`; otherwise `self._count -= 1; self._exit()`, whose
exception replaces the body's outcome. -/
def barFinally (b : Nat) (r : Except Exc Susp) : M Susp :=
  match r with
  | .ok (.wait f fr) => pure (.wait f fr)
  | _ => do
    let x ← getB b
    setB b { x with count := x.count - 1 }
    barExit b
    rethrow r

/-- `Barrier._release`, `locks.py:550-556`. -/
def barRelease (b : Nat) : M Unit := do
  let x ← getB b
  setB b { x with state := .draining }
  condNotifyAll x.cond

/-- After `await self._cond.wait_for(...)` in `Barrier._wait` (`locks.py:566-567`), then
`return index` (`:528`). -/
def barWaitAfter (b : Nat) (index : Int) : M Susp := do
  let st := (← getB b).state
  if st == .broken || st == .resetting then throw (.brokenBarrier "Abort or reset of barrier")
  return .ret (.int index)

/-- `Barrier._wait` (`locks.py:558-567`) as a stage: the `wait_for` loop's outcome `r`. -/
def barWaitStage (b : Nat) (index : Int) (r : Except Exc (Sum Val Susp)) : M Susp :=
  match r with
  | .ok (.inr s) => pure s
  | .ok (.inl _) => barWaitAfter b index
  | .error e => throw e

/-- The `try:` body of `Barrier.wait` after `_block` (`locks.py:520-528`). -/
def barTryBody (b : Nat) : M Susp := do
  let x ← getB b
  let index := x.count
  setB b { x with count := x.count + 1 }
  if index + 1 == x.parties then
    barRelease b
    return .ret (.int index)
  else
    let r ← capture (wfLoopG x.cond (predOf (.barWait b index)) (.barWait b index))
    barWaitStage b index r

/-- After `await self._cond.wait_for(...)` in `Barrier._block` (`locks.py:546-548`), then the
`try`/`finally` of `Barrier.wait`. -/
def barBlockAfter (b : Nat) : M Susp := do
  if (← getB b).state == .broken then throw (.brokenBarrier "Barrier aborted")
  let r ← capture (barTryBody b)
  barFinally b r

/-- `Barrier._block` (`locks.py:534-548`) as a stage: the `wait_for` loop's outcome `r`. -/
def barBlockStage (b : Nat) (r : Except Exc (Sum Val Susp)) : M Susp :=
  match r with
  | .ok (.inr s) => pure s
  | .ok (.inl _) => barBlockAfter b
  | .error e => throw e

/-- The body of `async with self._cond:` in `Barrier.wait`, `reset`, `abort`, once the lock is
held, followed by `__aexit__`. -/
def barBody (b : Nat) : BOp → M Susp
  | .wait => do
    let c := (← getB b).cond
    let r ← capture (wfLoopG c (predOf (.barBlock b)) (.barBlock b))
    let r ← capture (barBlockStage b r)
    barWithExit b r
  | .reset => do
    -- `locks.py:584-590`
    let r ← capture (do
      let x ← getB b
      if x.count > 0 then
        if x.state != .resetting then setB b { x with state := .resetting }
      else setB b { x with state := .filling }
      condNotifyAll (← getB b).cond
      return Susp.ret .none)
    barWithExit b r
  | .abort => do
    -- `locks.py:599-600`
    let r ← capture (do
      let x ← getB b
      setB b { x with state := .broken }
      condNotifyAll (← getB b).cond
      return Susp.ret .none)
    barWithExit b r

/-- `async with self._cond:` (`locks.py:518, 583, 598`): `__aenter__` is `await lock.acquire()`;
taken at once, the body runs; else suspend in frame `lockAcq lk fut (barEnter b op)`. -/
def barStart (b : Nat) (op : BOp) : M Susp := do
  let lk := (← getC (← getB b).cond).lock
  match ← lockAcquire0 lk with
  | none => barBody b op
  | some f => return .wait f (.lockAcq lk f (.barEnter b op))

/-- Where a `wait_for` called on behalf of `k` continues once its loop has an outcome `r`, inside
the enclosing coroutines (`Barrier._block`/`_wait`, the `try`/`finally`, the `async with`). -/
def wkCont (k : WK) (r : Except Exc (Sum Val Susp)) : M Susp :=
  match k with
  | .user _ => match r with
    | .ok (.inl v) => pure (.ret v)
    | .ok (.inr s) => pure s
    | .error e => throw e
  | .barBlock b => do
    let r ← capture (barBlockStage b r)
    barWithExit b r
  | .barWait b index => do
    let r ← capture (barWaitStage b index r)
    let r ← capture (barFinally b r)
    barWithExit b r

/-- `Queue.join` (`queues.py:240-250`) up to `await self._finished.wait()`. -/
def qJoinStart (q : Nat) : M Susp := do
  if (← getQ q).unfinished > 0 then
    match ← evWait0 (.qfin q) with
    | none => return .ret .none
    | some f => return .wait f (.evWait (.qfin q) f)
  return .ret .none

/-- Start operation `op` in task `t`: run its coroutine until it returns or suspends. -/
def opStart (_t : Nat) : Op → M Susp
  | .lAcq l => lockAcqOp l .op (.bool true)
  | .lEnter l => lockAcqOp l .enter .none
  | .lRel l => do lockRelease l; return .ret .none
  | .lExit l => do lockRelease l; return .ret .none
  | .lLocked l => do return .ret (.bool (← getL l).locked)
  | .eWait e => do
    match ← evWait0 (.ev e) with
    | none => return .ret (.bool true)
    | some f => return .wait f (.evWait (.ev e) f)
  | .eSet e => do evSet (.ev e); return .ret .none
  | .eClear e => do evClear (.ev e); return .ret .none
  | .eIsSet e => do return .ret (.bool (← getEv (.ev e)).value)
  | .cWait c => condWaitStart c
  | .cNotify c n => do condNotify c n; return .ret .none
  | .cNotifyAll c => do condNotifyAll c; return .ret .none
  | .cAcq c => do lockAcqOp (← getC c).lock .op (.bool true)
  | .cRel c => do lockRelease (← getC c).lock; return .ret .none
  | .cLocked c => do return .ret (.bool (← getL (← getC c).lock).locked)
  | .sAcq s => do
    match ← semAcquire0 s with
    | none => return .ret (.bool true)
    | some f => return .wait f (.semAcq s f)
  | .sRel s => do semRelease s; return .ret .none
  | .sLocked s => do return .ret (.bool (← semLocked s))
  | .qPut q x => do
    match ← qPutLoop q x with
    | none => return .ret .none
    | some f => return .wait f (.qPut q f x)
  | .qGet q => do
    match ← qGetLoop q with
    | .inr v => return .ret (.int v)
    | .inl f => return .wait f (.qGet q f)
  | .qPutNw q x => do qPutNowait q x; return .ret .none
  | .qGetNw q => do return .ret (.int (← qGetNowait q))
  | .qDone q => do qTaskDone q; return .ret .none
  | .qJoin q => qJoinStart q
  | .qShutdown q imm => do qShutdown q imm; return .ret .none
  | .qSize q => do return .ret (.int (← getQ q).items.length)
  | .qFull q => do return .ret (.bool (← getQ q).full)
  | .qEmpty q => do return .ret (.bool (← getQ q).items.isEmpty)
  | .sleep0 => return .bare
  | .cancel j => do return .ret (.bool (← taskCancel j))
  | .cWaitFor c p => do
    let r ← capture (wfLoopG c (predRun p) (.user p))
    wkCont (.user p) r
  | .bWait b | .bEnter b => barStart b .wait
  | .bReset b => barStart b .reset
  | .bAbort b => barStart b .abort
  | .bNWaiting b => do
    let x ← getB b
    return .ret (.int (if x.state = .filling then x.count else 0))
  | .bBroken b => do return .ret (.bool ((← getB b).state == .broken))
  | .sEnter s => do
    match ← semAcquire0 s with
    | none => return .ret .none
    | some f => return .wait f (.semEnter s f)
  | .sExit s => do semRelease s; return .ret .none
  | .cEnter c => do lockAcqOp (← getC c).lock .enter .none
  | .cExit c => do lockRelease (← getC c).lock; return .ret .none

/-- Resume a suspended frame, `exc` being what `Task.__step` throws in (or `none` to send). -/
def resumeFrame (fr : Frame) (exc : Option Exc) : M Susp :=
  match fr with
  | .sleep0 => match exc with
    | some e => throw e
    | none => return .ret .none
  | .lockAcq l f .op => do lockAcquireResume l f exc; return .ret (.bool true)
  | .lockAcq l f .enter => do lockAcquireResume l f exc; return .ret .none
  | .lockAcq l f (.reacq c pend err) => condReacqResumeF c l f pend err exc (.reacq c)
  | .lockAcq l f (.reacqK c pend err k) => do
    let r ← capture (condReacqResumeF c l f pend err exc (fun p e => .reacqK c p e k))
    let r ← capture (wfStageG c (predOf k) k r)
    wkCont k r
  | .lockAcq l f (.barEnter b op) => do
    lockAcquireResume l f exc
    barBody b op
  | .evWait r f => do
    evWaitResume r f exc
    return .ret (match r with | .ev _ => .bool true | .qfin _ => .none)
  | .condWait c f => condWaitResume c f exc
  | .condWaitK c f k => do
    let r ← capture (condWaitResumeF c f exc (fun p e => .reacqK c p e k))
    let r ← capture (wfStageG c (predOf k) k r)
    wkCont k r
  | .semAcq s f => do semAcquireResume s f exc; return .ret (.bool true)
  | .semEnter s f => do semAcquireResume s f exc; return .ret .none
  | .qPut q f x => do
    match ← capture (awaitResume f exc) with
    | .error e => do qPutExcept q f e; return .bare
    | .ok _ =>
      match ← qPutLoop q x with
      | none => return .ret .none
      | some g => return .wait g (.qPut q g x)
  | .qGet q f => do
    match ← capture (awaitResume f exc) with
    | .error e => do qGetExcept q f e; return .bare
    | .ok _ =>
      match ← qGetLoop q with
      | .inr v => return .ret (.int v)
      | .inl g => return .wait g (.qGet q g)
  | .start | .finished => throw (.invalidState "~frame")

def logOp (t : Nat) (r : Except Exc Val) : M Unit := do
  let x ← getT t
  modify' fun w => { w with log := w.log ++ [(t, x.pc, r)] }
  let x ← getT t
  setT t { x with pc := x.pc + 1 }

def setFrame (t : Nat) (fr : Frame) (rest : List Op) : M Unit := do
  let x ← getT t
  setT t { x with frame := fr, rest }

def setWaiter (t f : Nat) : M Unit := do
  let x ← getT t
  setT t { x with futWaiter := some f }

/-- `if self._must_cancel: if self._fut_waiter.cancel(): self._must_cancel = False`. -/
def cancelIfMust (t f : Nat) : M Unit := do
  let x ← getT t
  if x.mustCancel then
    if ← futCancel f then
      let x ← getT t
      setT t { x with mustCancel := false }

/-- The coroutine yielded future `f` (`tasks.py:322-342`): register `__wakeup`, set
`_fut_waiter`, and cancel `f` at once if `_must_cancel` is set. -/
def suspendOn (t f : Nat) (fr : Frame) (rest : List Op) : M Unit := do
  setFrame t fr rest
  futAddDoneCb f t
  setWaiter t f
  cancelIfMust t f

/-- The coroutine returned (`StopIteration`, `tasks.py:299-305`). -/
def finishTask (t : Nat) : M Unit := do
  let x ← getT t
  if x.mustCancel then setT t { x with mustCancel := false, frame := .finished, done := .cancelled }
  else setT t { x with frame := .finished, done := .ok }

/-- What happens after the current operation's coroutine returns control: log its outcome and
start the next operation, or suspend. `next` runs the remaining operations. -/
def afterOp (t : Nat) (r : Except Exc Susp) (rest : List Op) (next : M Unit) : M Unit :=
  match r with
  | .ok (.ret v) => do logOp t (.ok v); next
  | .error e => do logOp t (.error e); next
  | .ok (.wait f fr) => suspendOn t f fr rest
  | .ok .bare => do
    setFrame t .sleep0 rest
    schedule (.step t none)

/-- Run operations of task `t` until one suspends or the program ends. -/
def runOps (t : Nat) : List Op → M Unit
  | [] => finishTask t
  | op :: rest => do
    let r ← capture (opStart t op)
    afterOp t r rest (runOps t rest)

/-- `if self._must_cancel: if not isinstance(exc, CancelledError): exc = ...CancelledError()`,
`tasks.py:279-282`. -/
def adjExc (mustCancel : Bool) (exc : Option Exc) : Option Exc :=
  if mustCancel then (if exc == some .cancelled then exc else some .cancelled) else exc

/-- `Task.__step(exc)`, `tasks.py:275-366`. -/
def taskStep (t : Nat) (exc : Option Exc) : M Unit := do
  let x ← getT t
  if x.done != .pending then throw (.invalidState "~already done")
  let exc := adjExc x.mustCancel exc
  setT t { x with mustCancel := false, futWaiter := none }
  if x.frame == .start then
    -- `coro.throw(CancelledError)` into an unstarted coroutine raises at once (`tasks.py:306-309`)
    if exc == some .cancelled then
      let x ← getT t
      setT t { x with frame := .finished, done := .cancelled }
    else runOps t x.rest
  else
    let r ← capture (resumeFrame x.frame exc)
    afterOp t r x.rest (runOps t x.rest)

/-- Run one handle: `Task.__step` or `Task.__wakeup` (`tasks.py:368-381`). -/
def runHandle : Handle → M Unit
  | .step t exc => taskStep t exc
  | .wakeup t f => do
    match (← getFut f).st with
    | .cancelled => taskStep t (some .cancelled)
    | .pending => taskStep t (some (.invalidState "Result is not ready."))
    | .result _ => taskStep t none

/-- Run the `i`-th ready handle. `i = 0` is `_run_once`'s `popleft` (`base_events.py:2058`);
other `i` give every other order the properties quantify over. An exception escaping a callback
goes to the loop's exception handler and is otherwise ignored (`events.py` `Handle._run`). -/
def runAt (i : Nat) (w : World) : World :=
  match w.ready[i]? with
  | none => w
  | some h => (runHandle h { w with ready := w.ready.eraseIdx i }).1

/-- One loop step may run any ready handle. -/
def Sched (w w' : World) : Prop := ∃ i < w.ready.length, w' = runAt i w

/-- The FIFO loop: run handles in order until none is ready. -/
def runLoop : Nat → World → Option World
  | 0, _ => none
  | n + 1, w => if w.ready.isEmpty then some w else runLoop n (runAt 0 w)

/-- A fresh world: tasks created in order with `loop.create_task`, each `__step` scheduled. -/
def initWorld (progs : List (List Op)) (nLocks nEvents : Nat) (condLocks : List Nat)
    (sems : List SemSt) (queues : List (QKind × Int)) : World :=
  { tasks := progs.map fun p => { rest := p }
    ready := (List.range progs.length).map (Handle.step · none)
    locks := List.replicate nLocks {}
    events := List.replicate nEvents {}
    conds := condLocks.map fun l => { lock := l }
    sems
    queues := queues.map fun (k, m) => { kind := k, maxsize := m } }

end PyLean.AsyncioLocks
