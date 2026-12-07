import PyLean.Core

/-!
`threading`'s synchronization primitives (`Lib/threading.py`, CPython 3.15.2) under an
interleaving model of threads with the GIL (default build).

**Objects.** `_thread.lock` objects (`Modules/_threadmodule.c:767-1004`) live in `World.locks`:
user locks, the private lock of each `Condition(Lock())` inside a `Semaphore`, `Event` and
`Barrier`, and the per-waiter locks `Condition.wait` allocates (`threading.py:356`). A
`Condition` (`threading.py:284-301`) always wraps a `_thread.lock` here, so its
`_release_save`/`_acquire_restore`/`_is_owned` are the Python versions at `threading.py:316-329`
(a `_thread.lock` has none of those attributes, `_threadmodule.c:1004-1016`).

**Atomic steps (the scope limit that matters).** A thread runs a straight-line program of
operations (like the difftest's thread body: each operation's value or exception is logged and
the program continues). The scheduler may switch threads only at *park points*:

* before each program operation (`Ctl.next`);
* before each *blocking* `lock.acquire()` (`Park.acq`): enabled only while the lock is unlocked,
  then the acquire takes it atomically (the C call is atomic with respect to Python code);
* before `waiter.acquire(False)` in `Condition.wait` with `timeout <= 0` (`Park.tryW`,
  `threading.py:367`), the one non-blocking acquire that runs outside the condition's lock.

Everything between two park points runs as one step. This is coarser than bytecode granularity
(the GIL can switch between any two bytecodes), and it is sound by the usual reduction
(movers) argument: between two park points a thread either holds the condition's lock, so every
field it reads or writes (`_waiters`, `_value`, `_flag`, `_state`, `_count`) is touched by no
other thread at the same time (each is accessed only under that lock), or it runs thread-local
code (after `_release_save` until the next park; after a `with` exit until the operation ends).
The only shared objects touched outside the lock are per-waiter locks, by C calls that commute
with the step they could interleave with. Unlocked single reads (`Event.is_set`,
`Barrier.n_waiting`, `Barrier.broken`) are single attribute loads. The reduction needs the
condition's lock to protect its state, which user code can break for a user `Condition` by
calling `wait`/`notify` while *another* thread holds its lock (`_is_owned` only checks that the
lock is locked); that misuse is out of scope: the model stops such a thread in `Ctl.oos` (never a
Python outcome), using the ghost `LockSt.holder`.

**Not modelled.** Real time and positive timeouts (`timeout > 0`, `Barrier` timeouts,
`wait_for` with a timeout); `timeout=0` is in scope where it does not read the clock in a way
that matters (`Condition.wait(0)`, `Event.wait(0)`, `Semaphore.acquire(timeout=0)`: the
second `endtime - _time()` is `<= 0` because `monotonic()` never decreases). Asynchronous
exceptions (signals, `KeyboardInterrupt` between two bytecodes, so the `except RuntimeError` of
`notify` at `threading.py:420-425`, gh-92530, is unreachable here). `RLock` and `Condition()`
with its default `RLock` (`threading.py:286`). The free-threaded build. `Barrier` actions are
an opaque callable that returns or raises; an action that calls back into the barrier is out of
scope. `Thread` objects themselves. Ghost fields (`holder`, `acqOk`, `relSum`, `init` of a plain
`Semaphore`, the log's operation) exist for stating properties; Python has no such fields.
-/

namespace PyLean.ThreadingPrims

/-- Exceptions the primitives raise. Messages are the source's. -/
inductive Exc where
  /-- `RuntimeError` (also `_thread.error`, which is `RuntimeError`). -/
  | runtimeError (msg : String)
  | valueError (msg : String)
  /-- `BrokenBarrierError` (`threading.py:843-844`), raised bare. -/
  | brokenBarrier
  /-- The exception a raising `Barrier` action raises (the difftest uses `1/0`). -/
  | action
  deriving Repr, DecidableEq, Inhabited

def Exc.className : Exc → String
  | .runtimeError _ => "RuntimeError"
  | .valueError _ => "ValueError"
  | .brokenBarrier => "BrokenBarrierError"
  | .action => "ZeroDivisionError"

def Exc.message : Exc → String
  | .runtimeError m | .valueError m => m
  | .brokenBarrier => ""
  | .action => "division by zero"

inductive Val where
  | none
  | bool (b : Bool)
  | int (i : Int)
  deriving Repr, DecidableEq, Inhabited

instance : DecidableEq (Except Exc Val)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- A `Barrier` action: `None`, a callable that returns, or one that raises. -/
inductive Act where
  | none
  | ok
  | raise
  deriving Repr, DecidableEq, Inhabited

structure LockSt where
  locked : Bool := false
  /-- Ghost: the thread whose acquire took the lock, `none` once released. -/
  holder : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

structure CondSt where
  /-- `_lock`. -/
  lock : Nat := 0
  /-- `_waiters`, a deque of waiter-lock ids. -/
  waiters : List Nat := []
  deriving Repr, DecidableEq, Inhabited

structure SemSt where
  /-- `_cond`. -/
  cond : Nat := 0
  /-- `_value`. -/
  value : Int := 1
  /-- `BoundedSemaphore._initial_value`; ghost for a plain `Semaphore`. -/
  init : Int := 1
  /-- Whether the object is a `BoundedSemaphore` (which `release` method runs). -/
  bounded : Bool := false
  /-- Ghost: acquire calls that reached `rc = True` (`threading.py:519`). -/
  acqOk : Nat := 0
  /-- Ghost: the sum of `n` over release calls that reached `self._value += n`. -/
  relSum : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure EvSt where
  cond : Nat := 0
  /-- `_flag`. -/
  flag : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure BarSt where
  cond : Nat := 0
  /-- `_action`. -/
  action : Act := .none
  /-- `_parties`. -/
  parties : Int := 1
  /-- `_state`: 0 filling, 1 draining, -1 resetting, -2 broken. -/
  state : Int := 0
  /-- `_count`. -/
  count : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- One program operation. `tmo` means `timeout=0` (else `None`). -/
inductive Op where
  /-- `cond.acquire()` (the lock's `acquire`, `threading.py:291`). -/
  | cAcq (c : Nat)
  /-- `cond.release()`. -/
  | cRel (c : Nat)
  | cWait (c : Nat) (tmo : Bool)
  | cNotify (c : Nat) (n : Int)
  | cNotifyAll (c : Nat)
  /-- `sem.acquire(blocking, timeout=0 if tmo else None)`. -/
  | sAcq (s : Nat) (blocking tmo : Bool)
  | sRel (s : Nat) (n : Int)
  | eSet (e : Nat)
  | eClear (e : Nat)
  | eWait (e : Nat) (tmo : Bool)
  | eIsSet (e : Nat)
  | bWait (b : Nat)
  | bReset (b : Nat)
  | bAbort (b : Nat)
  | bNWaiting (b : Nat)
  | bBroken (b : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A park point: the thread is about to call into `_thread.lock`. -/
inductive Park where
  /-- A blocking `lock.acquire()`. -/
  | acq (l : Nat)
  /-- `waiter.acquire(False)`, `threading.py:367`. -/
  | tryW (l : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A return point: where Python code continues when the call below it returns (a value) or
raises. The stack of these is the suspended Python call stack. -/
inductive Pt where
  /-- The exit of `with lock:` (`_thread.lock.__exit__` is `release`, `_threadmodule.c:953-966`). -/
  | withExit (l : Nat)
  /-- `Condition.wait`, `threading.py:363-364`: the blocking `waiter.acquire()` returned. -/
  | wBlocked (c wl : Nat)
  /-- `threading.py:367`: `gotit = waiter.acquire(False)` returned. -/
  | wTried (c wl : Nat)
  /-- `threading.py:373-378`: `self._acquire_restore(saved_state)` returned, inside `finally`;
  `pend` is the outcome of the `try` (`return gotit` or an exception). -/
  | wRestored (c wl : Nat) (gotit : Bool) (pend : Except Exc Val)
  /-- `Semaphore.acquire`, `threading.py:505`: entered `with self._cond:`. -/
  | semEntered (s : Nat) (blocking tmo : Bool)
  /-- `threading.py:516`: `self._cond.wait(timeout)` returned; `endSet` is `endtime is not None`. -/
  | semWaited (s : Nat) (blocking tmo endSet : Bool)
  /-- `Semaphore.release` / `BoundedSemaphore.release` (`:533`, `:579`): entered the `with`;
  `n >= 1` was checked before (`:531-532`, `:577-578`), so it is kept as a `Nat`. -/
  | semRelEntered (s : Nat) (n : Nat)
  | evSetEntered (e : Nat)
  | evClearEntered (e : Nat)
  | evWaitEntered (e : Nat) (tmo : Bool)
  /-- `Event.wait`, `threading.py:665`: `self._cond.wait(timeout)` returned. -/
  | evWaited (e : Nat)
  /-- `Barrier.wait`, `threading.py:725`: entered `with self._cond:`. -/
  | barWaitEntered (b : Nat)
  /-- `Barrier._enter`, `threading.py:747`: `self._cond.wait()` returned. -/
  | barEnterWaited (b : Nat)
  /-- `Condition.wait_for`, `threading.py:399` (called from `Barrier._wait`, `:770`):
  `self.wait(waittime)` returned, inside `Barrier.wait`'s `try` with `index`. -/
  | barWaitForWaited (b : Nat) (index : Int)
  | barResetEntered (b : Nat)
  | barAbortEntered (b : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What a segment of Python code ends in. -/
inductive Res where
  /-- Parked at a lock call, with the Python call stack above it (innermost first). -/
  | park (p : Park) (k : List Pt)
  /-- The code returned or raised to its caller. -/
  | ret (r : Except Exc Val)
  /-- Out of scope (see the module docstring); the thread stops. -/
  | oos
  deriving Repr, DecidableEq, Inhabited

inductive Ctl where
  /-- About to start the next operation. -/
  | next
  | park (p : Park) (k : List Pt)
  | oos
  deriving Repr, DecidableEq, Inhabited

structure Th where
  ctl : Ctl := .next
  /-- The operations after the current one. -/
  rest : List Op := []
  /-- Index of the current (or next) operation. -/
  pc : Nat := 0
  /-- The current operation (for the log). -/
  op : Op := .eIsSet 0
  deriving Repr, DecidableEq, Inhabited

structure World where
  locks : List LockSt := []
  conds : List CondSt := []
  sems : List SemSt := []
  evs : List EvSt := []
  bars : List BarSt := []
  ths : List Th := []
  /-- The running thread (`threading.get_ident()`). -/
  cur : Nat := 0
  /-- `(thread, operation index, operation, outcome)` in completion order. -/
  log : List (Nat × Nat × Op × Except Exc Val) := []
  deriving Repr, Inhabited

def World.lock (w : World) (l : Nat) : LockSt := w.locks.getD l default
def World.cond (w : World) (c : Nat) : CondSt := w.conds.getD c default
def World.sem (w : World) (s : Nat) : SemSt := w.sems.getD s default
def World.ev (w : World) (e : Nat) : EvSt := w.evs.getD e default
def World.bar (w : World) (b : Nat) : BarSt := w.bars.getD b default
def World.th (w : World) (t : Nat) : Th := w.ths.getD t default

/-! ### State and exceptions: an exception keeps the state changes made before it. -/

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

def read {α} (f : World → α) : M α := fun w => (w, .ok (f w))
def modify' (f : World → World) : M Unit := fun w => (f w, .ok ())

def getL (l : Nat) : M LockSt := read (·.lock l)
def setL (l : Nat) (x : LockSt) : M Unit := modify' fun w => { w with locks := w.locks.set l x }
def getC (c : Nat) : M CondSt := read (·.cond c)
def setC (c : Nat) (x : CondSt) : M Unit := modify' fun w => { w with conds := w.conds.set c x }
def getS (s : Nat) : M SemSt := read (·.sem s)
def setS (s : Nat) (x : SemSt) : M Unit := modify' fun w => { w with sems := w.sems.set s x }
def getE (e : Nat) : M EvSt := read (·.ev e)
def setE (e : Nat) (x : EvSt) : M Unit := modify' fun w => { w with evs := w.evs.set e x }
def getB (b : Nat) : M BarSt := read (·.bar b)
def setB (b : Nat) (x : BarSt) : M Unit := modify' fun w => { w with bars := w.bars.set b x }

/-! ### `_thread.lock` (`Modules/_threadmodule.c`) -/

/-- `lock.acquire(False)` (`_threadmodule.c:834-855`, timeout 0): take the lock if it is
unlocked; report whether it did. A blocking `acquire()` is this call made at a park point
whose step is enabled only while the lock is unlocked. -/
def lockTry (l : Nat) : M Bool := do
  let x ← getL l
  if x.locked then return false
  let t ← read (·.cur)
  setL l { locked := true, holder := some t }
  return true

/-- `lock.release()` (`_threadmodule.c:880-891`): any thread may release a locked lock; an
unlocked one raises `RuntimeError('release unlocked lock')` (`ThreadError` is `RuntimeError`). -/
def lockRelease (l : Nat) : M Unit := do
  let x ← getL l
  if !x.locked then throw (.runtimeError "release unlocked lock")
  setL l { locked := false, holder := none }

/-- `_thread.allocate_lock()` (`threading.py:38`, `_threadmodule.c:1001-1013`): a new
unlocked lock. -/
def allocLock : M Nat := fun w => ({ w with locks := w.locks ++ [{}] }, .ok w.locks.length)

/-! ### `Condition` over a `_thread.lock` (`threading.py:272-451`) -/

/-- `Condition._is_owned`, `threading.py:322-329`. -/
def isOwned (c : Nat) : M Bool := do
  let cd ← getC c
  if ← lockTry cd.lock then
    lockRelease cd.lock
    return false
  else
    return true

/-- `self._waiters.remove(waiter)`, with `except ValueError: pass` (`threading.py:375-378`,
`:428-431`): drop the first occurrence, if any. -/
def removeWaiter (c wl : Nat) : M Unit := do
  let cd ← getC c
  setC c { cd with waiters := cd.waiters.erase wl }

/-- `Condition.wait(timeout)`, `threading.py:354-370`, up to its first park point: the blocking
`waiter.acquire()` (`timeout is None`) or `waiter.acquire(False)` (`timeout <= 0`). Returns the
park point and the frames above it. -/
def waitBegin (c : Nat) (tmo : Bool) : M (Park × List Pt) := do
  if !(← isOwned c) then throw (.runtimeError "cannot wait on un-acquired lock")  -- :354-355
  let wl ← allocLock                                                              -- :356
  let _ ← lockTry wl  -- :357 `waiter.acquire()` on the new lock no other thread can see
  let cd ← getC c
  setC c { cd with waiters := cd.waiters ++ [wl] }                                -- :358
  lockRelease cd.lock                     -- :359 `_release_save()` (:316-317)
  -- :360-370 (`gotit = False`; `try:`)
  if !tmo then return (.acq wl, [.wBlocked c wl])                                 -- :362-364
  else return (.tryW wl, [.wTried c wl])                                          -- :366-367

/-- The `while waiters and n > 0` loop of `Condition.notify`, `threading.py:416-431`. Each
iteration removes `waiters[0]`, so the deque's length bounds the iterations (`fuel`). -/
def notifyLoop (c : Nat) : Nat → Int → M Unit
  | 0, _ => pure ()
  | fuel + 1, n => do
    let cd ← getC c
    match cd.waiters with
    | [] => pure ()
    | wl :: _ =>
      if n > 0 then
        let n' ← tryCatch (do lockRelease wl; pure (n - 1))        -- :417-419, :426-427
          (fun e => match e with
            | .runtimeError _ => pure n                             -- :420-425
            | e => throw e)
        removeWaiter c wl                                           -- :428-431
        notifyLoop c fuel n'
      else pure ()

/-- `Condition.notify(n)`, `threading.py:413-431`. -/
def notify (c : Nat) (n : Int) : M Unit := do
  if !(← isOwned c) then throw (.runtimeError "cannot notify on un-acquired lock")  -- :413-414
  let cd ← getC c
  notifyLoop c cd.waiters.length n

/-- `Condition.notify_all()`, `threading.py:440`. -/
def notifyAll (c : Nat) : M Unit := do
  let cd ← getC c
  notify c cd.waiters.length

/-! ### `Semaphore` and `BoundedSemaphore` (`threading.py:454-583`) -/

/-- The `while self._value == 0:` loop of `Semaphore.acquire`, `threading.py:506-519`, entered
with the lock held; `endSet` is `endtime is not None`. A `break` or the `else` clause ends the
`with` body; `rc` is returned after the `with` exit (`:520`). -/
def semLoop (s : Nat) (blocking tmo endSet : Bool) : M Res := do
  let st ← getS s
  if st.value == 0 then                                             -- :506
    if !blocking then return .ret (.ok (.bool false))               -- :507-508
    -- :509-515: with `timeout` 0, the first pass sets `endtime`; the next computes
    -- `endtime - _time() <= 0` (`monotonic()` never decreases) and breaks.
    if tmo && endSet then return .ret (.ok (.bool false))
    let (p, k) ← waitBegin st.cond tmo                              -- :516
    return .park p (k ++ [.semWaited s blocking tmo (endSet || tmo)])
  else
    setS s { st with value := st.value - 1, acqOk := st.acqOk + 1 } -- :517-518
    return .ret (.ok (.bool true))                                  -- :519 `rc = True`

/-- `Semaphore.release(n)` body inside `with self._cond:`, `threading.py:534-535`. -/
def semRelBody (s : Nat) (n : Nat) : M Res := do
  let st ← getS s
  setS s { st with value := st.value + n, relSum := st.relSum + n }
  notify st.cond n
  return .ret (.ok .none)

/-- `BoundedSemaphore.release(n)` body inside `with self._cond:`, `threading.py:580-583`. -/
def bsemRelBody (s : Nat) (n : Nat) : M Res := do
  let st ← getS s
  if st.value + n > st.init then throw (.valueError "Semaphore released too many times")
  setS s { st with value := st.value + n, relSum := st.relSum + n }
  notify st.cond n
  return .ret (.ok .none)

/-! ### `Event` (`threading.py:586-666`) -/

def evSetBody (e : Nat) : M Res := do      -- :633-634
  let x ← getE e
  setE e { x with flag := true }
  notifyAll x.cond
  return .ret (.ok .none)

def evClearBody (e : Nat) : M Res := do    -- :644
  let x ← getE e
  setE e { x with flag := false }
  return .ret (.ok .none)

def evWaitBody (e : Nat) (tmo : Bool) : M Res := do   -- :663-666
  let x ← getE e
  if !x.flag then
    let (p, k) ← waitBegin x.cond tmo
    return .park p (k ++ [.evWaited e])
  return .ret (.ok (.bool x.flag))

/-! ### `Barrier` (`threading.py:680-840`) -/

/-- `Barrier._break`, `threading.py:817-821`. -/
def barBreak (b : Nat) : M Unit := do
  let x ← getB b
  setB b { x with state := -2 }
  notifyAll x.cond

/-- `if self._action: self._action()`, `threading.py:757-758`. -/
def callAction : Act → M Unit
  | .none => pure ()
  | .ok => pure ()
  | .raise => throw .action

/-- `Barrier._release`, `threading.py:755-765`: run the action, enter draining, wake all; an
exception (from the action or the notify) breaks the barrier and is re-raised. -/
def barRelease (b : Nat) : M Unit :=
  tryCatch (do
    let x ← getB b
    callAction x.action                                           -- :757-758
    let x ← getB b
    setB b { x with state := 1 }                                  -- :760
    notifyAll x.cond)                                             -- :761
    (fun e => do barBreak b; throw e)                             -- :762-765

/-- `Barrier._exit`, `threading.py:780-785`. -/
def barExit (b : Nat) : M Unit := do
  let x ← getB b
  if x.count == 0 then
    if x.state == -1 || x.state == 1 then
      setB b { x with state := 0 }
      notifyAll x.cond

/-- The `finally` of `Barrier.wait`, `threading.py:737-740`, around a `try` body that returned
or raised; a parked body keeps the `finally` pending in its frames. -/
def barFinally (b : Nat) (body : M Res) : M Res := fun w =>
  match body w with
  | (w1, .ok (.park p k)) => (w1, .ok (.park p k))
  | (w1, r) =>
    let fin : M Unit := do
      let x ← getB b
      setB b { x with count := x.count - 1 }                       -- :738
      barExit b                                                     -- :740
    match fin w1 with
    | (w2, .ok ()) => (w2, r)
    | (w2, .error e) => (w2, .error e)

/-- `Barrier._wait(None)` (`threading.py:769-776`) with `Condition.wait_for` inlined
(`:388-401`, `waittime` is `None`): wait while `self._state == 0`; then raise if broken or
resetting, else `Barrier.wait` returns `index` (`:736`). -/
def barWaitFor (b : Nat) (index : Int) : M Res := do
  let x ← getB b
  if !(x.state != 0) then                                       -- :390-391 `while not result`
    let (p, k) ← waitBegin x.cond false                          -- :399
    return .park p (k ++ [.barWaitForWaited b index])
  -- `wait_for` returned the true `result`, so `:770-773` does not fire.
  if x.state < 0 then throw .brokenBarrier                       -- :774-775
  return .ret (.ok (.int index))                                 -- :736

/-- `Barrier.wait`, `threading.py:727-740`, after `_enter` returned. -/
def barAfterEnter (b : Nat) : M Res := do
  let x ← getB b
  let index := x.count                                            -- :727
  setB b { x with count := x.count + 1 }                         -- :728
  barFinally b (do                                                -- :729
    let x ← getB b
    if index + 1 == x.parties then                                -- :730
      barRelease b                                                -- :732
      return .ret (.ok (.int index))                              -- :736
    else
      barWaitFor b index)                                         -- :735

/-- `Barrier._enter`, `threading.py:744-751`, then the rest of `Barrier.wait`. -/
def barEnter (b : Nat) : M Res := do
  let x ← getB b
  if x.state == -1 || x.state == 1 then                           -- :745
    let (p, k) ← waitBegin x.cond false                           -- :747
    return .park p (k ++ [.barEnterWaited b])
  if x.state < 0 then throw .brokenBarrier                        -- :749-750
  barAfterEnter b

/-- `Barrier.reset` body, `threading.py:795-805`. -/
def barResetBody (b : Nat) : M Res := do
  let x ← getB b
  if x.count > 0 then
    if x.state == 0 then setB b { x with state := -1 }
    else if x.state == -2 then setB b { x with state := -1 }
  else setB b { x with state := 0 }
  notifyAll x.cond
  return .ret (.ok .none)

/-! ### Resuming a suspended call stack -/

/-- Turn an exception escaping a segment into the value delivered to the caller's frame. -/
def seg (m : M Res) : M Res := fun w =>
  match m w with
  | (w', .ok r) => (w', .ok r)
  | (w', .error e) => (w', .ok (.ret (.error e)))

def rethrow {α} : Except Exc α → M α
  | .ok a => pure a
  | .error e => throw e

/-- Continue the Python code of frame `p` once the call it was waiting on returned `r`. -/
def resume : Pt → Except Exc Val → M Res
  | .withExit l, r => do lockRelease l; return .ret r              -- `__exit__` then propagate
  | .wBlocked c wl, r => do
    let (gotit, pend) := match r with
      | .ok _ => (true, Except.ok (Val.bool true))                 -- :363-364, :371
      | .error e => (false, .error e)
    let cd ← getC c
    return .park (.acq cd.lock) [.wRestored c wl gotit pend]       -- :373 `_acquire_restore` (:319-320)
  | .wTried c wl, r => do
    let (gotit, pend) := match r with
      | .ok (.bool g) => (g, Except.ok (Val.bool g))               -- :367, :371
      | .ok v => (false, .ok v)
      | .error e => (false, .error e)
    let cd ← getC c
    return .park (.acq cd.lock) [.wRestored c wl gotit pend]       -- :373
  | .wRestored c wl gotit pend, r => do
    let _ ← rethrow r
    if !gotit then removeWaiter c wl                               -- :374-378
    return .ret pend
  | .semEntered s blocking tmo, r => do
    let _ ← rethrow r
    semLoop s blocking tmo false
  | .semWaited s blocking tmo endSet, r => do
    let _ ← rethrow r
    semLoop s blocking tmo endSet
  | .semRelEntered s n, r => do
    let _ ← rethrow r
    let st ← getS s
    if st.bounded then bsemRelBody s n else semRelBody s n
  | .evSetEntered e, r => do let _ ← rethrow r; evSetBody e
  | .evClearEntered e, r => do let _ ← rethrow r; evClearBody e
  | .evWaitEntered e tmo, r => do let _ ← rethrow r; evWaitBody e tmo
  | .evWaited _, r => return .ret r                                -- :665-666
  | .barWaitEntered b, r => do let _ ← rethrow r; barEnter b
  | .barEnterWaited b, r => do let _ ← rethrow r; barEnter b
  | .barWaitForWaited b index, r =>
    barFinally b (do let _ ← rethrow r; barWaitFor b index)        -- :399-400 `result = predicate()`
  | .barResetEntered b, r => do let _ ← rethrow r; barResetBody b
  | .barAbortEntered b, r => do let _ ← rethrow r; barBreak b; return .ret (.ok .none)  -- :814-815

/-- Deliver `r` up the frame stack until a frame parks again or the stack is empty. -/
def ret : List Pt → Except Exc Val → M Res
  | [], r => pure (.ret r)
  | p :: k, r => fun w =>
    match seg (resume p r) w with
    | (w', .ok (.park q k')) => (w', .ok (.park q (k' ++ k)))
    | (w', .ok (.ret r')) => ret k r' w'
    | (w', .ok .oos) => (w', .ok .oos)
    | (w', .error e) => (w', .error e)

/-! ### Starting an operation -/

/-- `with <lock>:` around `body`: park at the blocking `__enter__` (`_threadmodule.c:938-948`). -/
def withLock (l : Nat) (body : Pt) : M Res := return .park (.acq l) [body, .withExit l]

/-- Out-of-scope misuse of a user condition (module docstring): its lock is held by another
thread. -/
def condRace (c : Nat) : M Bool := fun w =>
  let x := w.lock (w.cond c).lock
  (w, .ok (x.locked && x.holder != some w.cur))

def startOp : Op → M Res
  | .cAcq c => do let cd ← getC c; return .park (.acq cd.lock) []
  | .cRel c => do let cd ← getC c; lockRelease cd.lock; return .ret (.ok .none)
  | .cWait c tmo => do
    if ← condRace c then return .oos
    let (p, k) ← waitBegin c tmo
    return .park p k
  | .cNotify c n => do
    if ← condRace c then return .oos
    notify c n; return .ret (.ok .none)
  | .cNotifyAll c => do
    if ← condRace c then return .oos
    notifyAll c; return .ret (.ok .none)
  | .sAcq s blocking tmo => do
    if !blocking && tmo then                                             -- :501-502
      throw (.valueError "can't specify timeout for non-blocking acquire")
    let st ← getS s
    withLock (← getC st.cond).lock (.semEntered s blocking tmo)          -- :503-505
  | .sRel s n => do
    if n < 1 then throw (.valueError "n must be one or more")            -- :531-532, :577-578
    let st ← getS s
    withLock (← getC st.cond).lock (.semRelEntered s n.toNat)            -- :533, :579
  | .eSet e => do let x ← getE e; withLock (← getC x.cond).lock (.evSetEntered e)      -- :632
  | .eClear e => do let x ← getE e; withLock (← getC x.cond).lock (.evClearEntered e)  -- :643
  | .eWait e tmo => do let x ← getE e; withLock (← getC x.cond).lock (.evWaitEntered e tmo)  -- :662
  | .eIsSet e => do let x ← getE e; return .ret (.ok (.bool x.flag))   -- :612
  | .bWait b => do let x ← getB b; withLock (← getC x.cond).lock (.barWaitEntered b)    -- :723-725
  | .bReset b => do let x ← getB b; withLock (← getC x.cond).lock (.barResetEntered b)  -- :794
  | .bAbort b => do let x ← getB b; withLock (← getC x.cond).lock (.barAbortEntered b)  -- :814
  | .bNWaiting b => do                                                   -- :833-835
    let x ← getB b
    return .ret (.ok (.int (if x.state == 0 then x.count else 0)))
  | .bBroken b => do let x ← getB b; return .ret (.ok (.bool (x.state == -2)))  -- :840

/-! ### Threads and the scheduler -/

def setTh (t : Nat) (x : Th) (w : World) : World := { w with ths := w.ths.set t x }

/-- Record a segment's end for thread `t`. -/
def finish (t : Nat) (wr : World × Except Exc Res) : World :=
  let (w, r) := wr
  let th := w.th t
  match r with
  | .ok (.park p k) => setTh t { th with ctl := .park p k } w
  | .ok .oos => setTh t { th with ctl := .oos } w
  | .ok (.ret out) =>
    setTh t { th with ctl := .next, pc := th.pc + 1 }
      { w with log := w.log ++ [(t, th.pc, th.op, out)] }
  | .error e =>
    setTh t { th with ctl := .next, pc := th.pc + 1 }
      { w with log := w.log ++ [(t, th.pc, th.op, .error e)] }

/-- One atomic step of thread `t`, or `none` if `t` cannot run (finished, blocked on a locked
lock, or out of scope). -/
def step (w : World) (t : Nat) : Option World :=
  let th := w.th t
  let w := { w with cur := t }
  match th.ctl with
  | .next =>
    match th.rest with
    | [] => none
    | op :: rest => some (finish t (seg (startOp op) (setTh t { th with rest, op } w)))
  | .park (.acq l) k =>
    if (w.lock l).locked then none
    else some (finish t (seg (do let _ ← lockTry l; ret k (.ok (.bool true))) w))
  | .park (.tryW l) k =>
    some (finish t (seg (do let g ← lockTry l; ret k (.ok (.bool g))) w))
  | .oos => none

/-- Every schedule: any thread that can run takes the next step. -/
inductive Reach (w0 : World) : World → Prop
  | refl : Reach w0 w0
  | step {w w' : World} (t : Nat) : Reach w0 w → step w t = some w' → Reach w0 w'

/-! ### Construction (`__init__`) -/

/-- `Condition(Lock())`: a new lock and a condition on it (`threading.py:284-301`). -/
def newPrivCond : M Nat := do
  let l ← allocLock
  fun w => ({ w with conds := w.conds ++ [{ lock := l }] }, .ok w.conds.length)

/-- `Semaphore(value)` (`threading.py:466-470`) or `BoundedSemaphore(value)` (`:558-560`). -/
def newSem (v : Int) (bounded : Bool) : M Unit := do
  if v < 0 then throw (.valueError "semaphore initial value must be >= 0")
  let c ← newPrivCond
  fun w => ({ w with sems := w.sems ++ [{ cond := c, value := v, init := v, bounded }] }, .ok ())

/-- `Event()` (`threading.py:597-599`). -/
def newEv : M Unit := do
  let c ← newPrivCond
  fun w => ({ w with evs := w.evs ++ [{ cond := c }] }, .ok ())

/-- `Barrier(parties, action)` (`threading.py:689-705`, `timeout=None`). -/
def newBar (parties : Int) (a : Act) : M Unit := do
  if parties < 1 then throw (.valueError "parties must be >= 1")
  let c ← newPrivCond
  fun w => ({ w with bars := w.bars ++ [{ cond := c, action := a, parties }] }, .ok ())

def newSems : List (Int × Bool) → M Unit
  | [] => pure ()
  | (v, b) :: rest => do newSem v b; newSems rest

def newEvs : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do newEv; newEvs n

def newBars : List (Int × Act) → M Unit
  | [] => pure ()
  | (p, a) :: rest => do newBar p a; newBars rest

/-- Build the objects of a case: `nL` user locks, a user `Condition` on each lock in `condLocks`,
then the semaphores, events and barriers, in that order; one thread per program. -/
def initWorld (nL : Nat) (condLocks : List Nat) (sems : List (Int × Bool)) (nE : Nat)
    (bars : List (Int × Act)) (progs : List (List Op)) : Except Exc World :=
  let w0 : World := { locks := List.replicate nL {}, conds := condLocks.map fun l => { lock := l },
                      ths := progs.map fun p => { rest := p } }
  match (do newSems sems; newEvs nE; newBars bars : M Unit) w0 with
  | (w, .ok ()) => .ok w
  | (_, .error e) => .error e

/-- The threads that can run, in id order. -/
def enabled (w : World) : List Nat :=
  (List.range w.ths.length).filter fun t => (step w t).isSome

/-- The difftest's schedule: at step `i` run `enabled[choice_i mod |enabled|]`, with the
choices cycling, until no thread can run or `fuel` steps. -/
def runSched (choices : List Nat) : Nat → Nat → World → Option World
  | 0, _, _ => none
  | fuel + 1, i, w =>
    match enabled w with
    | [] => some w
    | en =>
      let c := choices.getD (i % (max choices.length 1)) 0
      match step w (en.getD (c % en.length) 0) with
      | some w' => runSched choices fuel (i + 1) w'
      | none => none

end PyLean.ThreadingPrims
