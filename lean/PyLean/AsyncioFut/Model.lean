import PyLean.Core

/-!
`asyncio.Future` and `asyncio.Task`, both twins, CPython 3.15.2: the C implementation
(`Modules/_asynciomodule.c`, classes `_asyncio.Future`/`_asyncio.Task`, exposed as
`asyncio.futures._CFuture`/`asyncio.tasks._CTask`) and the pure-Python one
(`Lib/asyncio/futures.py`, `Lib/asyncio/tasks.py`, exposed as `_PyFuture`/`_PyTask`).

**Objects.** A world holds futures and tasks (`World.futs`, each with its flavour `Flav.c` or
`Flav.py`), `__await__` iterators, two event loops (loop `0` and loop `1`) with their ready
queues, the C current task (`ts->asyncio_running_task`) and the Python `_current_tasks` dict.
The loops are the difftest's fake loops: `call_soon` runs a user hook and then appends a handle;
`get_debug()` returns `False`.

**User code is fallible and re-entrant.** Every place where CPython calls user code runs a
*hook*: `__eq__` of a callback (inside `remove_done_callback`), `loop.call_soon`, the
constructor of a user exception class passed to `set_exception`, a done-callback run by the
loop, and the `send`/`throw` of a task's coroutine. A hook takes the next action from the
world's script: it first runs a list of nested operations (any operation of this file, on any
future or task, logged like top-level ones), then answers (an `__eq__` result, success, or an
exception). An empty script answers by default: `__eq__` returns `World.eqv` on two callback
objects and `False` against anything else; every other hook succeeds. Quantifying over scripts
covers every run of user code whose side effects are operations of this file.

**Scope.** Contexts (`context=`) are not modelled; `get_debug()` is `False` (no source
tracebacks); `__repr__`-formatted messages end in `~` placeholders (the model's message starts
with `~` and gives the fixed prefix); `_asyncio_awaited_by` (introspection only) and the task
registries of `all_tasks()` are not modelled; tasks start lazily (`eager_start=False`); a
coroutine is a scripted object implementing `collections.abc.Coroutine`; one thread. The
`ghost` field of a future and `World.sched` are ghost state for stating properties.
-/

namespace PyLean.AsyncioFut

inductive Flav where
  | c
  | py
  deriving Repr, DecidableEq, Inhabited

/-- Exception classes. `user n` is `class U<n>(Exception)`, whose `__init__` runs a hook;
`notExc` is the class `int` (callable, not an exception class). -/
inductive ECls where
  | cancelled
  | invalidState
  | runtime
  | typeErr
  | attribute
  | keyErr
  | stopIteration
  | valueErr
  | keyboard
  | indexErr
  | user (n : Nat)
  | notExc
  | fuel
  deriving Repr, DecidableEq, Inhabited

def ECls.name : ECls → String
  | .cancelled => "CancelledError"
  | .invalidState => "InvalidStateError"
  | .runtime => "RuntimeError"
  | .typeErr => "TypeError"
  | .attribute => "AttributeError"
  | .keyErr => "KeyError"
  | .stopIteration => "StopIteration"
  | .valueErr => "ValueError"
  | .keyboard => "KeyboardInterrupt"
  | .indexErr => "IndexError"
  | .user n => s!"U{n}"
  | .notExc => "int"
  | .fuel => "<model fuel exhausted>"

/-- An exception instance: class, `str()`, the difftest's identity tag for exceptions the script
created, and the class of `__cause__` (set only by the `StopIteration` wrapping). -/
structure PExc where
  cls : ECls
  msg : String := ""
  tag : Option Nat := none
  cause : Option ECls := none
  deriving Repr, DecidableEq, Inhabited

/-- Python objects that flow through the API. -/
inductive Obj where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  /-- A user callable `CB(k)` with a scripted `__eq__`. -/
  | cb (k : Nat)
  /-- A future or task of this world. -/
  | fut (f : Nat)
  | exc (e : PExc)
  | cls (c : ECls)
  /-- An `__await__` iterator. -/
  | it (i : Nat)
  | loop (l : Nat)
  /-- A generator object (yielded by a coroutine). -/
  | gen
  /-- `task.__wakeup` (Python bound method) / the `task_wakeup` builtin (C). -/
  | wakeup (t : Nat)
  /-- The value a `next()` on an iterator stops with (`StopIteration.value`). Op outcome only. -/
  | stopIter (v : Obj)
  /-- A list of registered callables (`_callbacks`): `(is task.__wakeup, CB index or task)`. -/
  | fnList (l : List (Bool × Nat))
  deriving Repr, DecidableEq, Inhabited

def Obj.truthy : Obj → Bool
  | .none => false
  | .bool b => b
  | .int i => i != 0
  | .str s => s != ""
  | .fnList l => !l.isEmpty
  | _ => true

/-- `type(o).__name__` for the non-exception objects `set_exception` may receive. -/
def Obj.typeName : Obj → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | _ => "object"

/-- `str(o)` for cancel messages. -/
def Obj.strOf : Obj → String
  | .none => "None"
  | .bool b => if b then "True" else "False"
  | .int i => toString i
  | .str s => s
  | _ => "~"

/-- The callables `_callbacks` can hold. -/
def Obj.ref : Obj → Bool × Nat
  | .wakeup t => (true, t)
  | .cb k => (false, k)
  | _ => (false, 0)

/-- `_PENDING`, `_CANCELLED`, `_FINISHED` (`Lib/asyncio/base_futures.py:6-8`; C `fut_state`). -/
inductive FSt where
  | pending
  | cancelled
  | finished
  deriving Repr, DecidableEq, Inhabited

def FSt.name : FSt → String
  | .pending => "PENDING"
  | .cancelled => "CANCELLED"
  | .finished => "FINISHED"

/-- A registered done callback: the callable and a ghost registration id. -/
structure Cb where
  fn : Obj
  rid : Nat
  deriving Repr, DecidableEq, Inhabited

structure TaskSt where
  coro : Nat
  mustCancel : Bool := false
  /-- C `int task_num_cancels_requested` / Python `_num_cancels_requested`. -/
  numCancels : Int := 0
  /-- `_fut_waiter`. -/
  waiter : Obj := .none
  deriving Repr, DecidableEq, Inhabited

/-- What a done future reports: its state, `_result`, `_exception`. -/
abbrev Outcome := FSt × Obj × Obj

structure Fut where
  flav : Flav
  /-- C `fut_loop != NULL` (`future_is_alive`, `_asynciomodule.c:402-405`); Python
  `self._loop is not None`. -/
  alive : Bool := false
  loop : Nat := 0
  st : FSt := .pending
  result : Obj := .none
  /-- C `fut_exception` (`none` for NULL); Python `_exception`, which may hold any object. -/
  exc : Obj := .none
  /-- C `fut_callback0` (unused by the Python twin). -/
  cb0 : Option Cb := none
  /-- C `fut_callbacks` (`none` for NULL); Python `_callbacks` (`none`: attribute missing). -/
  cbs : Option (List Cb) := none
  cancelMsg : Obj := .none
  cancelledExc : Option PExc := none
  logTb : Bool := false
  /-- C `fut_blocking` (stored as a bool); Python `_asyncio_future_blocking` (any object). -/
  blocking : Obj := .bool false
  task : Option TaskSt := none
  /-- Ghost: the outcome recorded when the state first left `PENDING`. -/
  ghost : Option Outcome := none
  deriving Repr, DecidableEq, Inhabited

/-- A C `futureiterobject` (`fut`, cleared by `throw`/`close`) or a Python `__await__`
generator (`pc`: 0 not started, 1 suspended at the `yield`, 2 finished). -/
structure It where
  flav : Flav
  fut : Option Nat
  pc : Nat := 0
  deriving Repr, DecidableEq, Inhabited

inductive Handle where
  /-- `call_soon(fn, fut)`: a done callback. -/
  | cb (fn : Obj) (arg : Nat) (rid : Nat)
  /-- `call_soon(task.__step, exc)` / `TaskStepMethWrapper(task, exc)`. -/
  | step (t : Nat) (exc : Option PExc)
  deriving Repr, DecidableEq, Inhabited

inductive Out where
  /-- Default answer (see the module docstring). -/
  | dflt
  | ret (b : Bool)
  | raise (e : PExc)
  deriving Repr, DecidableEq, Inhabited

/-- A coroutine's answer to `send`/`throw`. -/
inductive Resp where
  | yld (o : Obj)
  | ret (v : Obj)
  | raise (e : PExc)
  deriving Repr, DecidableEq, Inhabited

/-- Operations: the API calls of the two files, run top-level or from inside a hook. -/
inductive Op where
  /-- `f = K.__new__(K); f.__init__(loop=L<l>)`. -/
  | new (fl : Flav) (l : Nat)
  /-- `K.__new__(K)` without `__init__`. -/
  | newUninit (fl : Flav)
  | init (f l : Nat)
  | result (f : Nat)
  | exception (f : Nat)
  | setResult (f : Nat) (v : Obj)
  | setException (f : Nat) (a : Obj)
  | cancel (f : Nat) (msg : Obj)
  | cancelled (f : Nat)
  | done (f : Nat)
  | addCb (f k : Nat)
  | removeCb (f k : Nat)
  | getLoop (f : Nat)
  | makeCancelledError (f : Nat)
  | getBlocking (f : Nat)
  | setBlocking (f : Nat) (v : Obj)
  | getCallbacks (f : Nat)
  | getState (f : Nat)
  | getLogTb (f : Nat)
  | setLogTb (f : Nat) (v : Obj)
  | getCancelMsg (f : Nat)
  | setCancelMsg (f : Nat) (v : Obj)
  | getResultAttr (f : Nat)
  | getExcAttr (f : Nat)
  /-- `f.__await__()`. -/
  | iter (f : Nat)
  | iterNext (i : Nat)
  | iterThrow (i : Nat) (e : PExc)
  | iterClose (i : Nat)
  /-- Loop `l` runs its first ready handle. -/
  | runOne (l : Nat)
  /-- `t = K.__new__(K); t.__init__(Coro<c>(), loop=L<l>)`. -/
  | newTask (fl : Flav) (c l : Nat)
  | cancelling (t : Nat)
  | uncancel (t : Nat)
  | getMustCancel (t : Nat)
  | getFutWaiter (t : Nat)
  /-- `asyncio.tasks._c_enter_task(L<l>, o)` / `_py_enter_task`. -/
  | enterTask (fl : Flav) (l : Nat) (o : Obj)
  | leaveTask (fl : Flav) (l : Nat) (o : Obj)
  | swapTask (fl : Flav) (l : Nat) (o : Obj)
  | currentTask (fl : Flav) (l : Nat)
  deriving Repr, Inhabited

structure Act where
  ops : List Op := []
  out : Out := .dflt
  deriving Repr, Inhabited

structure CoAct where
  ops : List Op := []
  resp : Resp
  deriving Repr, Inhabited

instance : DecidableEq (Except PExc Obj)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

inductive Ent where
  | op (r : Except PExc Obj)
  /-- A coroutine received `send(None)` (`none`) or `throw(e)`. -/
  | recv (c : Nat) (e : Option PExc)
  /-- The loop's handler caught an exception from a handle. -/
  | handler (e : PExc)
  deriving Repr, DecidableEq, Inhabited

structure World where
  futs : List Fut := []
  iters : List It := []
  ready : List (Nat × Handle) := []
  script : List Act := []
  coros : List (List CoAct) := []
  log : List Ent := []
  nextRid : Nat := 0
  /-- Ghost: registration ids in the order `call_soon` accepted them. -/
  sched : List Nat := []
  /-- Ghost: `(future, registration id)` of every callback stored on a pending future. -/
  regs : List (Nat × Nat) := []
  /-- Ghost: registration ids `remove_done_callback` compared equal to its argument. -/
  cmpd : List Nat := []
  /-- Ghost: some `loop.call_soon` raised. -/
  csFail : Bool := false
  /-- The loop `_set_running_loop` has installed. -/
  running : Nat := 0
  /-- C `ts->asyncio_running_task`. -/
  curC : Option Obj := none
  /-- Python `tasks._current_tasks` (loop id ↦ task). -/
  curPy : List (Nat × Obj) := []
  /-- Default `__eq__` between two callback objects. -/
  eqv : Nat → Nat → Bool := fun a b => a == b

instance : Inhabited World := ⟨{}⟩

/-! ### The state-and-exception monad -/

def M (α : Type) := World → World × Except PExc α

instance : Monad M where
  pure a := fun w => (w, .ok a)
  bind m k := fun w => match m w with
    | (w', .ok a) => k a w'
    | (w', .error e) => (w', .error e)

@[simp] theorem M.pure_run {α} (a : α) (w : World) : (pure a : M α) w = (w, .ok a) := rfl
@[simp] theorem M.bind_run {α β} (m : M α) (k : α → M β) (w : World) :
    (m >>= k) w = match m w with
      | (w', .ok a) => k a w'
      | (w', .error e) => (w', .error e) := rfl

def throwE {α} (e : PExc) : M α := fun w => (w, .error e)
@[simp] theorem throwE_run {α} (e : PExc) (w : World) : (throwE e : M α) w = (w, .error e) := rfl

def err {α} (c : ECls) (m : String) : M α := throwE { cls := c, msg := m }

/-- Run `m` and return its outcome as a value (`try`/`except BaseException`). -/
def capture {α} (m : M α) : M (Except PExc α) := fun w => let (w', r) := m w; (w', .ok r)

def rethrow {α} : Except PExc α → M α
  | .ok a => pure a
  | .error e => throwE e

def modify' (f : World → World) : M Unit := fun w => (f w, .ok ())
def read {α} (f : World → α) : M α := fun w => (w, .ok (f w))

def World.fut (w : World) (f : Nat) : Fut := w.futs.getD f default

def getFut (f : Nat) : M Fut := read (·.fut f)

/-- Write a future's fields. `setSt` below is the only writer of `st`. -/
def modFut (f : Nat) (g : Fut → Fut) : M Unit :=
  modify' fun w => { w with futs := w.futs.modify f g }

/-- Write `fut_state`/`_state`; the ghost records the outcome when the state first leaves
`PENDING`. -/
def Fut.withSt (x : Fut) (s : FSt) : Fut :=
  if x.st = .pending ∧ s ≠ .pending then { x with st := s, ghost := some (s, x.result, x.exc) }
  else { x with st := s }

def setSt (f : Nat) (s : FSt) : M Unit := modFut f (·.withSt s)

def ghostReg (f rid : Nat) : M Unit := modify' fun w => { w with regs := w.regs ++ [(f, rid)] }
def ghostCmpd (rid : Nat) : M Unit := modify' fun w => { w with cmpd := w.cmpd ++ [rid] }

def logEnt (e : Ent) : M Unit := modify' fun w => { w with log := w.log ++ [e] }

def freshRid : M Nat := fun w => ({ w with nextRid := w.nextRid + 1 }, .ok w.nextRid)

/-- Pop the next scripted action. -/
def popAct : M (Option Act) := fun w =>
  match w.script with
  | [] => (w, .ok none)
  | a :: r => ({ w with script := r }, .ok (some a))

/-- What hooks need from the operation runner: run nested operations, and a loop bound. -/
structure Rn where
  ops : List Op → M Unit
  fuel : Nat

/-- Call user code: run the next scripted action's nested operations, return its answer. -/
def hook (R : Rn) : M Out := do
  match ← popAct with
  | none => pure .dflt
  | some a => R.ops a.ops; pure a.out

/-- One `__eq__` call between a registered callable `x` and `fn` (`fn` is always a `CB`):
`CB.__eq__`, or the reflected `fn.__eq__(x)` when `x` is a builtin/bound method whose own
`__eq__` returns `NotImplemented` (`Objects/methodobject.c:313-337`,
`Objects/classobject.c:224-250`). Either way one hook runs. -/
def eqCall (R : Rn) (x fn : Obj) : M Bool := do
  match ← hook R with
  | .raise e => throwE e
  | .ret b => pure b
  | .dflt => do
    let w ← read id
    match x, fn with
    | .cb a, .cb b => pure (w.eqv a b)
    | _, _ => pure false

/-- `PyObject_RichCompareBool(x, fn, Py_EQ)`: identity first (`Objects/object.c:1029-1037`). -/
def cmpEqC (R : Rn) (x fn : Obj) : M Bool :=
  if x = fn then pure true else eqCall R x fn

/-- Python `x != fn` with no `__ne__` override: `object.__ne__` calls `__eq__` and negates
(`Objects/typeobject.c`, `object_richcompare`); no identity shortcut. -/
def cmpNePy (R : Rn) (x fn : Obj) : M Bool := do
  let b ← eqCall R x fn
  pure !b

/-- `loop.call_soon(...)` on a fake loop: the hook runs, then the handle is appended. The
ghost `sched` records accepted callback registrations. -/
def callSoon (R : Rn) (l : Nat) (h : Handle) : M Unit := do
  match ← hook R with
  | .raise e => do
    modify' fun w => { w with csFail := true }
    throwE e
  | _ =>
    modify' fun w => { w with
      ready := w.ready ++ [(l, h)]
      sched := match h with
        | .cb _ _ rid => w.sched ++ [rid]
        | .step _ _ => w.sched }

def notInit : PExc := { cls := .runtime, msg := "Future object is not initialized." }

/-- `ENSURE_FUTURE_ALIVE` (`_asynciomodule.c:420-428`) / `future_ensure_alive` (`:409-417`). -/
def ensureAlive (f : Nat) : M Unit := do
  let x ← getFut f
  if x.alive then pure () else throwE notInit

def cancelledErr (msg : Obj) : PExc :=
  match msg with
  | .none => { cls := .cancelled }
  | m => { cls := .cancelled, msg := m.strOf }

/-! ### C `Future` (`Modules/_asynciomodule.c`) -/

/-- `future_schedule_callbacks`, `_asynciomodule.c:431-496`. Unregistering a finished task
(`:437-442`) has no effect this model observes. -/
def cScheduleCallbacks (R : Rn) (f : Nat) : M Unit := do
  let x ← getFut f
  match x.cb0 with
  | some c0 =>
    -- `:451-454`: transfer ownership before `call_soon`.
    modFut f fun y => { y with cb0 := none }
    let r ← capture (callSoon R x.loop (.cb c0.fn f c0.rid))
    match r with
    | .error e =>
      -- `:461-466`: all callbacks are cleared.
      modFut f fun y => { y with cbs := none }
      throwE e
    | .ok () => cScheduleList R f
  | none => cScheduleList R f
where
  /-- `:470-495`: transfer the list, then `call_soon` each; an error drops the rest. -/
  cScheduleList (R : Rn) (f : Nat) : M Unit := do
    let x ← getFut f
    match x.cbs with
    | none => pure ()
    | some l =>
      modFut f fun y => { y with cbs := none }
      l.forM fun c => callSoon R x.loop (.cb c.fn f c.rid)

/-- `future_init`, `_asynciomodule.c:500-551` (the loop is always passed; `get_debug()` is
`False`, so `:530-548` capture no traceback). -/
def cInit (f l : Nat) : M Unit := do
  let x ← getFut f
  if x.alive then
    err .runtime s!"{if x.task.isSome then "_asyncio.Task" else "_asyncio.Future"} object is already initialized"
  else
    -- `:507-511`: the state is set before the loop (`fut_blocking` and `fut_log_tb` cleared).
    setSt f .pending
    modFut f fun y => { y with logTb := false, blocking := .bool false, alive := true, loop := l }

/-- `future_set_result`, `_asynciomodule.c:629-650`. -/
def cFutSetResult (R : Rn) (f : Nat) (v : Obj) : M Obj := do
  ensureAlive f
  let x ← getFut f
  if x.st ≠ .pending then err .invalidState "invalid state"
  else
    modFut f fun y => { y with result := v }
    setSt f .finished
    cScheduleCallbacks R f
    pure .none

/-- Call an exception class with no arguments: builtin classes construct directly, a user
class runs its `__init__` hook, `int()` returns `0`. -/
def callClass (R : Rn) (c : ECls) : M Obj := do
  match c with
  | .notExc => pure (.int 0)
  | .user _ =>
    match ← hook R with
    | .raise e => throwE e
    | _ => pure (.exc { cls := c })
  | c => pure (.exc { cls := c })

def stopIterWrap (e : PExc) : PExc :=
  { cls := .runtime,
    msg := "StopIteration interacts badly with generators and cannot be raised into a Future",
    cause := some e.cls }

/-- `future_set_exception`, `_asynciomodule.c:653-718`. -/
def cFutSetException (R : Rn) (f : Nat) (a : Obj) : M Obj := do
  let x ← getFut f
  if x.st ≠ .pending then err .invalidState "invalid state"
  else
    -- `:664-676`: an exception class is called, then the state is checked again.
    let v ← match a with
      | .cls c =>
        if c = .notExc then pure a
        else do
          let v ← callClass R c
          let y ← getFut f
          if y.st ≠ .pending then err .invalidState "invalid state" else pure v
      | _ => pure a
    match v with
    | .exc e =>
      let e := if e.cls = .stopIteration then stopIterWrap e else e
      modFut f fun y => { y with exc := .exc e }
      setSt f .finished
      cScheduleCallbacks R f
      modFut f fun y => { y with logTb := true }
      pure .none
    | _ => err .typeErr "invalid exception object"

/-- `create_cancelled_error`, `_asynciomodule.c:721-739`. -/
def cCreateCancelledError (f : Nat) : M PExc := do
  let x ← getFut f
  match x.cancelledExc with
  | some e => modFut f (fun y => { y with cancelledExc := none }); pure e
  | none => pure (cancelledErr x.cancelMsg)

/-- `future_get_result`, `_asynciomodule.c:755-786`. -/
def cGetResult (f : Nat) : M Obj := do
  let x ← getFut f
  if x.st = .cancelled then throwE (← cCreateCancelledError f)
  else if x.st ≠ .finished then err .invalidState "Result is not set."
  else
    modFut f fun y => { y with logTb := false }
    match x.exc with
    | .exc e => throwE e
    | _ => pure x.result

/-- `_asyncio_Future_result_impl`, `_asynciomodule.c:963-990`. -/
def cResult (f : Nat) : M Obj := do
  let x ← getFut f
  if !x.alive then err .invalidState "Future object is not initialized."
  else cGetResult f

/-- `_asyncio_Future_exception_impl`, `_asynciomodule.c:1008-1037`. -/
def cException (f : Nat) : M Obj := do
  let x ← getFut f
  if !x.alive then err .invalidState "Future object is not initialized."
  else if x.st = .cancelled then throwE (← cCreateCancelledError f)
  else if x.st ≠ .finished then err .invalidState "Exception is not set."
  else match x.exc with
    | .none => pure .none
    | e => do modFut f (fun y => { y with logTb := false }); pure e

/-- `future_add_done_callback`, `_asynciomodule.c:789-859`. -/
def cAddDoneCallback (R : Rn) (f : Nat) (fn : Obj) (rid : Nat) : M Obj := do
  let x ← getFut f
  if !x.alive then err .runtime "uninitialized Future object"
  else if x.st ≠ .pending then do
    callSoon R x.loop (.cb fn f rid); pure .none
  else
    let c : Cb := { fn, rid }
    ghostReg f rid
    match x.cbs, x.cb0 with
    | none, none => modFut f (fun y => { y with cb0 := some c }); pure .none
    | some l, _ => modFut f (fun y => { y with cbs := some (l ++ [c]) }); pure .none
    | none, some _ => modFut f (fun y => { y with cbs := some [c] }); pure .none

/-- The loop of `remove_done_callback` (`_asynciomodule.c:1199-1218`): `i` walks the live
`fut_callbacks` (re-read every iteration, `:1201`), `kept` is `newlist` (its first `len` slots
are preallocated, later items appended), `j` counts preallocated slots filled. -/
def cRemoveLoop (R : Rn) (f : Nat) (fn : Obj) (len : Nat) :
    Nat → Nat → List Cb → Nat → M (List Cb × Nat)
  | 0, _, _, _ => throwE { cls := .fuel }
  | n + 1, i, kept, j => do
    let x ← getFut f
    match x.cbs with
    | none => pure (kept, j)
    | some l =>
      if h : i < l.length then do
        let item := l[i]
        let eq ← cmpEqC R item.fn fn
        if eq then do ghostCmpd item.rid; cRemoveLoop R f fn len n (i + 1) kept j
        else if j < len then cRemoveLoop R f fn len n (i + 1) (kept ++ [item]) (j + 1)
        else cRemoveLoop R f fn len n (i + 1) (kept ++ [item]) j
      else pure (kept, j)

/-- `_asyncio_Future_remove_done_callback_impl`, `_asynciomodule.c:1136-1244`. -/
def cRemoveDoneCallback (R : Rn) (f : Nat) (fn : Obj) : M Obj := do
  ensureAlive f
  let x ← getFut f
  -- `:1147-1163`: compare `fut_callback0`; on a match clear whatever is in the slot now.
  let cleared ← match x.cb0 with
    | some c0 => do
      let cmp ← cmpEqC R c0.fn fn
      if cmp then do
        ghostCmpd c0.rid
        modFut f fun y => { y with cb0 := none }
        pure 1
      else pure 0
    | none => pure 0
  let x ← getFut f
  match x.cbs with
  | none => pure (.int cleared)
  | some l =>
    let len := l.length
    if len = 0 then do
      modFut f fun y => { y with cbs := none }
      pure (.int cleared)
    else match l with
    | [c] => do
      -- `:1175-1190`.
      let cmp ← cmpEqC R c.fn fn
      if cmp then do
        ghostCmpd c.rid
        modFut f fun y => { y with cbs := none }
        pure (.int (1 + cleared))
      else pure (.int cleared)
    | _ => do
      let (kept, j) ← cRemoveLoop R f fn len R.fuel 0 [] 0
      let x ← getFut f
      -- `:1220-1225`
      if j = 0 ∨ x.cbs = none then do
        modFut f fun y => { y with cbs := none }
        pure (.int (len + cleared))
      else
        -- `:1227-1238`: `newlist` is truncated to `j`; its size is `kept.length`.
        let jj := kept.length
        let len2 := (x.cbs.getD []).length
        if jj ≠ len2 then modFut f fun y => { y with cbs := some kept }
        pure (.int ((len2 : Int) - jj + cleared))

/-- `future_cancel`, `_asynciomodule.c:862-881`. -/
def cFutCancel (R : Rn) (f : Nat) (msg : Obj) : M Obj := do
  modFut f fun y => { y with logTb := false }
  let x ← getFut f
  if x.st ≠ .pending then pure (.bool false)
  else
    setSt f .cancelled
    modFut f fun y => { y with cancelMsg := msg }
    cScheduleCallbacks R f
    pure (.bool true)

/-- `_asyncio_Future_cancel_impl`, `_asynciomodule.c:1262-1269`. -/
def cCancel (R : Rn) (f : Nat) (msg : Obj) : M Obj := do
  ensureAlive f
  cFutCancel R f msg

/-- `FutureIter_am_send_lock_held`, `_asynciomodule.c:1825-1850`, after `FutureIter_am_send`
(`:1853-1877`) found the iterator's future (none: `StopIteration`). -/
def cIterNext (i : Nat) : M Obj := do
  let it ← read (·.iters.getD i default)
  match it.fut with
  | none => pure (.stopIter .none)
  | some f =>
    let x ← getFut f
    if x.st = .pending then
      if !x.blocking.truthy then do
        modFut f fun y => { y with blocking := .bool true }
        pure (.fut f)
      else err .runtime "await wasn't used with future"
    else do
      let v ← cResult f
      pure (.stopIter v)

/-! ### Python `Future` (`Lib/asyncio/futures.py`) -/

def attrErr {α} (o : String) (a : String) : M α := err .attribute s!"'{o}' object has no attribute '{a}'"

/-- `repr(o)` inside an error message: an uninitialised C future's `FutureObj_repr` raises
(`_asynciomodule.c:1634-1640`); an uninitialised Python future's `_future_repr_info` reads the
missing `_callbacks` (`Lib/asyncio/base_futures.py:57`). -/
def reprCheck (o : Obj) : M Unit := do
  match o with
  | .fut g =>
    let y ← getFut g
    if y.alive then pure ()
    else match y.flav with
      | .c => throwE notInit
      | .py => attrErr "Future" "_callbacks"
  | _ => pure ()

/-- `Future.__init__`, `futures.py:75-93`. -/
def pyInit (f l : Nat) : M Unit := do
  let x ← getFut f
  if x.alive then
    err .runtime s!"{if x.task.isSome then "Task" else "Future"} object is already initialized"
  else
    modFut f fun y => { y with alive := true, loop := l }
    modFut f fun y => { y with cbs := some [] }

/-- `Future.__schedule_callbacks`, `futures.py:171-183`. -/
def pyScheduleCallbacks (R : Rn) (f : Nat) : M Unit := do
  let x ← getFut f
  match x.cbs with
  | none => attrErr "Future" "_callbacks"
  | some l =>
    if l.isEmpty then pure ()
    else do
      modFut f fun y => { y with cbs := some [] }
      l.forM fun c => callSoon R x.loop (.cb c.fn f c.rid)

/-- `Future._make_cancelled_error`, `futures.py:139-154` (C: `create_cancelled_error`). -/
def pyMakeCancelledError (f : Nat) : M PExc := do
  let x ← getFut f
  match x.cancelledExc with
  | some e => modFut f (fun y => { y with cancelledExc := none }); pure e
  | none => pure (cancelledErr x.cancelMsg)

/-- `Future.cancel`, `futures.py:156-169`. -/
def pyCancel (R : Rn) (f : Nat) (msg : Obj) : M Obj := do
  modFut f fun y => { y with logTb := false }
  let x ← getFut f
  if x.st ≠ .pending then pure (.bool false)
  else
    setSt f .cancelled
    modFut f fun y => { y with cancelMsg := msg }
    pyScheduleCallbacks R f
    pure (.bool true)

/-- `Future.result`, `futures.py:199-213`. -/
def pyResult (f : Nat) : M Obj := do
  let x ← getFut f
  if x.st = .cancelled then throwE (← pyMakeCancelledError f)
  else if x.st ≠ .finished then err .invalidState "Result is not ready."
  else
    modFut f fun y => { y with logTb := false }
    match x.exc with
    | .none => pure x.result
    | .exc e => throwE e
    | o => attrErr o.typeName "with_traceback"

/-- `Future.exception`, `futures.py:215-228`. -/
def pyException (f : Nat) : M Obj := do
  let x ← getFut f
  if x.st = .cancelled then throwE (← pyMakeCancelledError f)
  else if x.st ≠ .finished then err .invalidState "Exception is not set."
  else do
    modFut f fun y => { y with logTb := false }
    pure x.exc

/-- `Future.add_done_callback`, `futures.py:230-242`. -/
def pyAddDoneCallback (R : Rn) (f : Nat) (fn : Obj) (rid : Nat) : M Obj := do
  let x ← getFut f
  if x.st ≠ .pending then
    if !x.alive then attrErr "NoneType" "call_soon"
    else do callSoon R x.loop (.cb fn f rid); pure .none
  else match x.cbs with
    | none => attrErr "Future" "_callbacks"
    | some l => do
      ghostReg f rid
      modFut f (fun y => { y with cbs := some (l ++ [{ fn, rid }]) }); pure .none

/-- The list comprehension of `remove_done_callback` (`futures.py:251-253`): iterates the live
`self._callbacks` by index. -/
def pyFilterLoop (R : Rn) (f : Nat) (fn : Obj) : Nat → Nat → List Cb → M (List Cb)
  | 0, _, _ => throwE { cls := .fuel }
  | n + 1, i, kept => do
    let x ← getFut f
    let l := x.cbs.getD []
    if h : i < l.length then do
      let item := l[i]
      let ne ← cmpNePy R item.fn fn
      if !ne then ghostCmpd item.rid
      pyFilterLoop R f fn n (i + 1) (if ne then kept ++ [item] else kept)
    else pure kept

/-- `Future.remove_done_callback`, `futures.py:246-257`. -/
def pyRemoveDoneCallback (R : Rn) (f : Nat) (fn : Obj) : M Obj := do
  let x ← getFut f
  match x.cbs with
  | none => attrErr "Future" "_callbacks"
  | some _ => do
    let filtered ← pyFilterLoop R f fn R.fuel 0 []
    let x ← getFut f
    let n : Int := ((x.cbs.getD []).length : Int) - filtered.length
    if n ≠ 0 then modFut f fun y => { y with cbs := some filtered }
    pure (.int n)

/-- `Future.set_result`, `futures.py:261-271`. -/
def pySetResult (R : Rn) (f : Nat) (v : Obj) : M Obj := do
  let x ← getFut f
  if x.st ≠ .pending then do
    reprCheck (.fut f)
    err .invalidState s!"~{x.st.name}: "
  else
    modFut f fun y => { y with result := v }
    setSt f .finished
    pyScheduleCallbacks R f
    pure .none

/-- `Future.set_exception`, `futures.py:273-294`. -/
def pySetException (R : Rn) (f : Nat) (a : Obj) : M Obj := do
  let x ← getFut f
  if x.st ≠ .pending then do
    reprCheck (.fut f)
    err .invalidState s!"~{x.st.name}: "
  else
    let v ← match a with
      | .cls c => callClass R c
      | _ => pure a
    let v := match v with
      | .exc e => if e.cls = .stopIteration then .exc (stopIterWrap e) else v
      | _ => v
    modFut f fun y => { y with exc := v }
    match v with
    | .exc _ => do
      setSt f .finished
      pyScheduleCallbacks R f
      modFut f fun y => { y with logTb := true }
      pure .none
    | o => attrErr o.typeName "__traceback__"

/-- `Future.__await__`, `futures.py:296-302`, as a generator. -/
def pyIterNext (i : Nat) : M Obj := do
  let it ← read (·.iters.getD i default)
  let setPc (p : Nat) : M Unit :=
    modify' fun w => { w with iters := w.iters.modify i fun y => { y with pc := p } }
  let f := it.fut.getD 0
  match it.pc with
  | 0 => do
    let x ← getFut f
    if x.st = .pending then do
      modFut f fun y => { y with blocking := .bool true }
      setPc 1
      pure (.fut f)
    else do
      setPc 2
      let v ← pyResult f
      pure (.stopIter v)
  | 1 => do
    setPc 2
    let x ← getFut f
    if x.st = .pending then err .runtime "await wasn't used with future"
    else do
      let v ← pyResult f
      pure (.stopIter v)
  | _ => pure (.stopIter .none)

/-! ### Dispatch on the receiver's class -/

def isTask (f : Nat) : M Bool := do pure (← getFut f).task.isSome

def dResult (f : Nat) : M Obj := do
  match (← getFut f).flav with
  | .c => cResult f
  | .py => pyResult f

def dCancelFut (R : Rn) (f : Nat) (msg : Obj) : M Obj := do
  match (← getFut f).flav with
  | .c => cCancel R f msg
  | .py => pyCancel R f msg

def dAddDoneCallback (R : Rn) (f : Nat) (fn : Obj) : M Obj := do
  let rid ← freshRid
  match (← getFut f).flav with
  | .c => cAddDoneCallback R f fn rid
  | .py => pyAddDoneCallback R f fn rid

/-! ### Tasks -/

def getTask (t : Nat) : M TaskSt := do pure ((← getFut t).task.getD default)
def modTask (t : Nat) (g : TaskSt → TaskSt) : M Unit :=
  modFut t fun y => { y with task := y.task.map g }

/-- C `int` arithmetic: `task_num_cancels_requested += 1` wraps (signed overflow; the build uses `-fno-strict-overflow`). -/
def wrapI32 (i : Int) : Int := (i + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- `Task.cancel`: C `_asyncio_Task_cancel_impl` (`_asynciomodule.c:2592-2635`), Python
`tasks.py:192-232`. The waiter's `cancel` is a method call (dispatched by its class). -/
def taskCancel (_R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (msg : Obj) : M Obj := do
  let x ← getFut t
  modFut t fun y => { y with logTb := false }
  if x.st ≠ .pending then pure (.bool false)
  else
    modTask t fun s => { s with
      numCancels := if x.flav = .c then wrapI32 (s.numCancels + 1) else s.numCancels + 1 }
    let s ← getTask t
    let r ← match s.waiter with
      | .none => pure false
      | wt => do
        let r ← cancelObj wt msg
        pure r.truthy
    if r then pure (.bool true)
    else do
      modTask t fun s => { s with mustCancel := true }
      modFut t fun y => { y with cancelMsg := msg }
      pure (.bool true)

/-- `Task.uncancel`: C `:2668-2679`, Python `tasks.py:242-254`. -/
def taskUncancel (t : Nat) : M Obj := do
  let s ← getTask t
  if s.numCancels > 0 then
    modTask t fun s => { s with numCancels := s.numCancels - 1 }
    let s ← getTask t
    if s.numCancels = 0 then modTask t fun s => { s with mustCancel := false }
  pure (.int (← getTask t).numCancels)

/-- C `enter_task`, `_asynciomodule.c:2236-2254`. -/
def cEnterTask (l : Nat) (o : Obj) : M Unit := do
  let w ← read id
  if w.running ≠ l then err .runtime "~loop "
  else match w.curC with
    | some cur => do reprCheck o; reprCheck cur; err .runtime "~Cannot enter into task "
    | none => modify' fun w => { w with curC := some o }

/-- C `leave_task`, `_asynciomodule.c:2257-2274`. -/
def cLeaveTask (l : Nat) (o : Obj) : M Unit := do
  let w ← read id
  if w.running ≠ l then err .runtime "~loop "
  else if w.curC ≠ some o then do
    reprCheck o; reprCheck (w.curC.getD .none)
    err .runtime "~Invalid attempt to leave task "
  else modify' fun w => { w with curC := none }

/-- C `swap_current_task`, `_asynciomodule.c:2277-2295`. -/
def cSwapTask (l : Nat) (o : Obj) : M Obj := do
  let w ← read id
  if w.running ≠ l then err .runtime "~loop "
  else do
    modify' fun w => { w with curC := if o = .none then none else some o }
    pure (w.curC.getD .none)

def pyCur (w : World) (l : Nat) : Option Obj := (w.curPy.find? (·.1 = l)).map (·.2)

/-- `_enter_task`, `tasks.py:1093-1098` (`_current_tasks.get(loop)`: a stored `None` reads as
no current task). -/
def pyEnterTask (l : Nat) (o : Obj) : M Unit := do
  let w ← read id
  if (pyCur w l).getD .none ≠ .none then do
    reprCheck o; reprCheck ((pyCur w l).getD .none)
    err .runtime "~Cannot enter into task "
  else modify' fun w => { w with curPy := w.curPy.filter (·.1 ≠ l) ++ [(l, o)] }

/-- `_leave_task`, `tasks.py:1101-1106`: `del _current_tasks[loop]` raises `KeyError` when the
loop has no entry (leaving `None`). -/
def pyLeaveTask (l : Nat) (o : Obj) : M Unit := do
  let w ← read id
  if (pyCur w l).getD .none ≠ o then do
    reprCheck o; reprCheck ((pyCur w l).getD .none)
    err .runtime "~Leaving task "
  else if (pyCur w l).isNone then err .keyErr "~"
  else modify' fun w => { w with curPy := w.curPy.filter (·.1 ≠ l) }

/-- `_swap_current_task`, `tasks.py:1109-1115`. -/
def pySwapTask (l : Nat) (o : Obj) : M Obj := do
  let w ← read id
  let prev := pyCur w l
  if o = .none then
    if prev.isNone then err .keyErr "~"
    else modify' fun w => { w with curPy := w.curPy.filter (·.1 ≠ l) }
  else modify' fun w => { w with curPy := w.curPy.filter (·.1 ≠ l) ++ [(l, o)] }
  pure (prev.getD .none)

/-- `current_task(loop)`: C `_asynciomodule.c:3906-3949` (another loop than the running one has
no current task on this single thread), Python `tasks.py:37-41`. -/
def currentTask (fl : Flav) (l : Nat) : M Obj := do
  let w ← read id
  match fl with
  | .c => pure (if w.running = l then w.curC.getD .none else .none)
  | .py => pure ((pyCur w l).getD .none)

/-- Pop the coroutine's next scripted answer (an exhausted script returns `None`). -/
def popCo (c : Nat) : M CoAct := fun w =>
  match w.coros.getD c [] with
  | [] => (w, .ok { resp := .ret .none })
  | a :: r => ({ w with coros := w.coros.set c r }, .ok a)

/-- `coro.send(None)` / `coro.throw(exc)` on the scripted coroutine. -/
def coroResume (R : Rn) (c : Nat) (exc : Option PExc) : M Resp := do
  logEnt (.recv c exc)
  let a ← popCo c
  R.ops a.ops
  -- A `StopIteration(v)` out of `send`/`throw` is a return of `v` (C `gen_status_from_result`,
  -- `:3053-3064`; Python `except StopIteration as exc`, `tasks.py:304`).
  match a.resp with
  | .raise e => if e.cls = .stopIteration then pure (.ret (if e.msg = "" then .none else .str e.msg)) else pure a.resp
  | r => pure r

def isCancelledExc (e : PExc) : Bool := e.cls = .cancelled

/-- The step error raised into the coroutine on the next step (`task_set_error_soon`,
`_asynciomodule.c:3023-3050`; Python `call_soon(self.__step, new_exc)`). -/
def stepSoon (R : Rn) (t : Nat) (e : Option PExc) : M Unit := do
  callSoon R (← getFut t).loop (.step t e)

def rtErr (m : String) : Option PExc := some { cls := .runtime, msg := m }

/-- `task_step_handle_result_impl`, `_asynciomodule.c:3198-3443`. `cancelObj`/`addCbObj`
are method calls dispatched by the receiver's class. -/
def cHandleResult (R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (res : Obj) : M Unit := do
  let task ← getFut t
  if res = .fut t then stepSoon R t (rtErr "~Task cannot await on itself: ")
  else
  -- `:3215-3271`: an exact `_asyncio.Future`/`_asyncio.Task`.
  let exact ← match res with
    | .fut g => do pure ((← getFut g).flav == .c)
    | _ => pure false
  match res with
  | .fut g =>
    if exact then do
      let y ← getFut g
      -- `fut_loop` is NULL for an uninitialised future: a different loop; the message's `%R`
      -- of the future then fails in `FutureObj_repr` (`:1634-1640`).
      if !y.alive then throwE notInit
      else if y.loop ≠ task.loop then
        stepSoon R t (rtErr "~Task |attached to a different loop")
      else if !y.blocking.truthy then
        stepSoon R t (rtErr "~yield was used instead of yield from in task ")
      else do
        modFut g fun z => { z with blocking := .bool false }
        let rid ← freshRid
        discard (cAddDoneCallback R g (.wakeup t) rid)
        modTask t fun s => { s with waiter := .fut g }
        cMustCancel t g
    else do
      -- `:3283-3361`: a Future-compatible object (here: a Python future).
      let y ← getFut g
      let blocking := y.blocking
      if blocking = .none then badYield t res
      else do
        -- `get_future_loop` (`:319-340`) calls `get_loop()`.
        if !y.alive then throwE notInit
        else if y.loop ≠ task.loop then stepSoon R t (rtErr "~Task |attached to a different loop")
        else if !blocking.truthy then
          stepSoon R t (rtErr "~yield was used instead of yield from in task ")
        else do
          modFut g fun z => { z with blocking := .bool false }
          let rid ← freshRid
          discard (pyAddDoneCallback R g (.wakeup t) rid)
          modTask t fun s => { s with waiter := .fut g }
          cMustCancel t g
  | .none => stepSoon R t none
  | _ => badYield t res
where
  cMustCancel (t g : Nat) : M Unit := do
    let s ← getTask t
    if s.mustCancel then do
      let msg := (← getFut t).cancelMsg
      let r ← cancelObj (.fut g) msg
      if r.truthy then modTask t fun s => { s with mustCancel := false }
  badYield (t : Nat) (res : Obj) : M Unit := do
    -- The message's `%R` of the result (`:3373-3382`) can fail.
    reprCheck res
    if res = .gen then stepSoon R t (rtErr "~yield was used instead of yield from for generator in task ")
    else stepSoon R t (rtErr "~Task got bad yield: ")

/-- `Task.__step_run_and_handle_result`'s `else` branch, `tasks.py:323-364`. -/
def pyHandleResult (R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (res : Obj) : M Unit := do
  let task ← getFut t
  -- `getattr(result, '_asyncio_future_blocking', None)`: C futures answer through the getter.
  let blocking ← match res with
    | .fut g => do
      let y ← getFut g
      pure (if y.flav = .c then .bool (y.alive && y.blocking.truthy) else y.blocking)
    | _ => pure .none
  if blocking ≠ .none then
    let g := match res with | .fut g => g | _ => 0
    -- `futures._get_loop(result)` calls `get_loop()`.
    let y ← getFut g
    if !y.alive then throwE notInit
    else if y.loop ≠ task.loop then stepSoon R t (rtErr "~Task |attached to a different loop")
    else if blocking.truthy then
      if res = .fut t then stepSoon R t (rtErr "~Task cannot await on itself: ")
      else do
        -- `result._asyncio_future_blocking = False`: the C setter checks the future is alive.
        modFut g fun z => { z with blocking := .bool false }
        discard (dAddDoneCallback R g (.wakeup t))
        modTask t fun s => { s with waiter := .fut g }
        let s ← getTask t
        if s.mustCancel then do
          let r ← cancelObj (.fut g) (← getFut t).cancelMsg
          if r.truthy then modTask t fun s => { s with mustCancel := false }
    else stepSoon R t (rtErr "~yield was used instead of yield from in task ")
  else if res = .none then stepSoon R t none
  else do
    -- The f-string's `{result!r}` (`tasks.py:355-364`) can fail.
    reprCheck res
    if res = .gen then
      stepSoon R t (rtErr "~yield was used instead of yield from for generator in task ")
    else stepSoon R t (rtErr "~Task got bad yield: ")

/-- What the coroutine's answer does to the task: C `task_step_impl` `:3127-3189`, Python
`tasks.py:300-322`. -/
def finishStep (R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (r : Resp) : M Unit := do
  let x ← getFut t
  match x.flav with
  | .c =>
    match r with
    | .ret v => do
      let s ← getTask t
      if s.mustCancel then do
        modTask t fun s => { s with mustCancel := false }
        discard (cFutCancel R t (← getFut t).cancelMsg)
      else discard (cFutSetResult R t v)
    | .raise e =>
      if isCancelledExc e then do
        modFut t fun y => { y with cancelledExc := some e }
        discard (cFutCancel R t .none)
      else do
        discard (cFutSetException R t (.exc e))
        if e.cls = .keyboard then throwE e
    | .yld o => cHandleResult R cancelObj t o
  | .py =>
    match r with
    | .ret v => do
      let s ← getTask t
      if s.mustCancel then do
        modTask t fun s => { s with mustCancel := false }
        discard (pyCancel R t (← getFut t).cancelMsg)
      else discard (pySetResult R t v)
    | .raise e =>
      if isCancelledExc e then do
        modFut t fun y => { y with cancelledExc := some e }
        discard (pyCancel R t .none)
      else do
        discard (pySetException R t (.exc e))
        if e.cls = .keyboard then throwE e
    | .yld o => pyHandleResult R cancelObj t o

/-- C `task_step` + `task_step_impl` (`_asynciomodule.c:3446-3473`, `:3067-3194`). -/
def cTaskStep (R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (exc : Option PExc) : M Unit := do
  let x ← getFut t
  cEnterTask x.loop (.fut t)
  let r ← capture (do
    let x ← getFut t
    if x.st ≠ .pending then err .invalidState "~__step(): already done: "
    else
      let s ← getTask t
      let exc ← if s.mustCancel then do
          let e ← match exc with
            | some e => if isCancelledExc e then pure e else cCreateCancelledError t
            | none => cCreateCancelledError t
          modTask t fun s => { s with mustCancel := false }
          pure (some e)
        else pure exc
      modTask t fun s => { s with waiter := .none }
      let resp ← coroResume R s.coro exc
      finishStep R cancelObj t resp)
  match r with
  | .ok () => cLeaveTask x.loop (.fut t)
  | .error e =>
    let l ← capture (cLeaveTask x.loop (.fut t))
    match l with
    | .error e2 => throwE e2
    | .ok () => throwE e

/-- Python `Task.__step`, `tasks.py:275-290`: `done()`, `_must_cancel` and `_fut_waiter` are
handled *before* `_py_enter_task`. -/
def pyTaskStep (R : Rn) (cancelObj : Obj → Obj → M Obj) (t : Nat) (exc : Option PExc) : M Unit := do
  let x ← getFut t
  if x.st ≠ .pending then err .invalidState "~__step(): already done: "
  else
    let s ← getTask t
    let exc ← if s.mustCancel then do
        let e ← match exc with
          | some e => if isCancelledExc e then pure e else pyMakeCancelledError t
          | none => pyMakeCancelledError t
        modTask t fun s => { s with mustCancel := false }
        pure (some e)
      else pure exc
    modTask t fun s => { s with waiter := .none }
    pyEnterTask x.loop (.fut t)
    let r ← capture (do
      let resp ← coroResume R s.coro exc
      finishStep R cancelObj t resp)
    -- `finally: _py_leave_task(...)`: an exception there replaces the step's outcome.
    pyLeaveTask x.loop (.fut t)
    rethrow r

/-- `__wakeup(future)`: C `task_wakeup_lock_held` (`_asynciomodule.c:3536-3592`; an exact
future's result is read with `future_get_result`, anything else with `result()`), Python
`tasks.py:368-383`. -/
def taskWakeup (R : Rn) (cancelObj : Obj → Obj → M Obj) (t f : Nat) : M Unit := do
  let x ← getFut t
  let y ← getFut f
  let r ← capture (if x.flav = .c ∧ y.flav = .c then cGetResult f else dResult f)
  let exc := match r with
    | .ok _ => none
    | .error e => some e
  match x.flav with
  | .c => cTaskStep R cancelObj t exc
  | .py => pyTaskStep R cancelObj t exc

/-- `Task.__init__`: C `_asyncio_Task___init___impl` (`_asynciomodule.c:2313-2408`), Python
`tasks.py:84-122`. The coroutine check passes (a `Coroutine` instance), the name and context
have no effect here, `eager_start` is false. -/
def taskInit (R : Rn) (t c l : Nat) : M Unit := do
  let x ← getFut t
  match x.flav with
  | .c => cInit t l
  | .py => pyInit t l
  modFut t fun y => { y with task := some { coro := c } }
  stepSoon R t none

/-! ### The runner -/

/-- The C or Python method behind `o.cancel(msg)` for an object of this world. -/
def cancelObjOf (R : Rn) (cancelTask : Nat → Obj → M Obj) (o msg : Obj) : M Obj := do
  match o with
  | .fut g =>
    if (← getFut g).task.isSome then cancelTask g msg
    else dCancelFut R g msg
  | _ => err .attribute "~"

def newObj (x : Fut) : M Nat := fun w =>
  ({ w with futs := w.futs ++ [x] }, .ok w.futs.length)

/-- The difftest's object list: an index past its end raises `IndexError`. -/
def needFut (f : Nat) : M Unit := do
  let w ← read id
  if f < w.futs.length then pure () else err .indexErr "list index out of range"

def needObj (o : Obj) : M Unit :=
  match o with
  | .fut g => needFut g
  | _ => pure ()

def needIt (i : Nat) : M It := do
  let w ← read id
  if h : i < w.iters.length then pure w.iters[i] else err .indexErr "list index out of range"

/-- `task.cancel(msg)` with nested `cancel()` calls bounded by `n` (a chain of tasks waiting on
each other cancels down the chain). -/
def taskCancelN (R : Rn) : Nat → Nat → Obj → M Obj
  | 0, _, _ => throwE { cls := .fuel }
  | n + 1, t, msg => taskCancel R (cancelObjOf R (taskCancelN R n)) t msg

def cancelObjR (R : Rn) : Obj → Obj → M Obj := cancelObjOf R (taskCancelN R R.fuel)

/-- Run the loop's first handle for loop `l` with `l` as the running loop; an exception from the
handle goes to the loop's handler (logged). -/
def runOneLoop (R : Rn) (l : Nat) : M Obj := do
  let w ← read id
  match w.ready.find? (·.1 = l) with
  | none => pure (.bool false)
  | some (_, h) =>
    modify' fun w => { w with ready := w.ready.erase (l, h) }
    let prev := w.running
    modify' fun w => { w with running := l }
    let r ← capture (match h with
      | .cb (.wakeup t) f _ => taskWakeup R (cancelObjR R) t f
      | .cb _ _ _ => do
        match ← hook R with
        | .raise e => throwE e
        | _ => pure ()
      | .step t exc => do
        match (← getFut t).flav with
        | .c => cTaskStep R (cancelObjR R) t exc
        | .py => pyTaskStep R (cancelObjR R) t exc)
    modify' fun w => { w with running := prev }
    match r with
    | .error e => logEnt (.handler e)
    | .ok () => pure ()
    pure (.bool true)

/-- One operation. Methods dispatch on the receiver's flavour; `Task` overrides `cancel`,
`set_result` and `set_exception`. -/
def dispatch (R : Rn) : Op → M Obj
  | .new fl l => do
    let f ← newObj { flav := fl, cbs := if fl = .py then none else none }
    match fl with
    | .c => cInit f l
    | .py => pyInit f l
    pure (.fut f)
  | .newUninit fl => do pure (.fut (← newObj { flav := fl }))
  | .init f l => do
    needFut f
    match (← getFut f).flav with
    | .c => cInit f l
    | .py => pyInit f l
    pure .none
  | .result f => do needFut f; dResult f
  | .exception f => do
    needFut f
    match (← getFut f).flav with
    | .c => cException f
    | .py => pyException f
  | .setResult f v => do
    needFut f
    if ← isTask f then err .runtime "Task does not support set_result operation"
    else match (← getFut f).flav with
      | .c => cFutSetResult R f v
      | .py => pySetResult R f v
  | .setException f a => do
    needFut f
    if ← isTask f then err .runtime "Task does not support set_exception operation"
    else match (← getFut f).flav with
      | .c => do ensureAlive f; cFutSetException R f a
      | .py => pySetException R f a
  | .cancel f msg => do
    needFut f
    if ← isTask f then taskCancelN R R.fuel f msg else dCancelFut R f msg
  | .cancelled f => do
    needFut f
    let x ← getFut f
    match x.flav with
    | .c => pure (.bool (x.alive && x.st = .cancelled))
    | .py => pure (.bool (x.st = .cancelled))
  | .done f => do
    needFut f
    let x ← getFut f
    match x.flav with
    | .c => pure (.bool (x.alive && x.st ≠ .pending))
    | .py => pure (.bool (x.st ≠ .pending))
  | .addCb f k => do needFut f; dAddDoneCallback R f (.cb k)
  | .removeCb f k => do
    needFut f
    match (← getFut f).flav with
    | .c => cRemoveDoneCallback R f (.cb k)
    | .py => pyRemoveDoneCallback R f (.cb k)
  | .getLoop f => do
    needFut f
    let x ← getFut f
    if x.alive then pure (.loop x.loop) else throwE notInit
  | .makeCancelledError f => do
    needFut f
    match (← getFut f).flav with
    | .c => pure (.exc (← cCreateCancelledError f))
    | .py => pure (.exc (← pyMakeCancelledError f))
  | .getBlocking f => do
    needFut f
    let x ← getFut f
    match x.flav with
    | .c => pure (.bool (x.alive && x.blocking.truthy))
    | .py => pure x.blocking
  | .setBlocking f v => do
    needFut f
    match (← getFut f).flav with
    | .c => do ensureAlive f; modFut f (fun y => { y with blocking := .bool v.truthy }); pure .none
    | .py => do modFut f (fun y => { y with blocking := v }); pure .none
  | .getCallbacks f => do
    needFut f
    let x ← getFut f
    match x.flav with
    | .c => do
      ensureAlive f
      let l := x.cb0.toList ++ x.cbs.getD []
      pure (if l.isEmpty then .none else .fnList (l.map (·.fn.ref)))
    | .py => match x.cbs with
      | none => attrErr "Future" "_callbacks"
      | some l => pure (.fnList (l.map (·.fn.ref)))
  | .getState f => do
    needFut f
    let x ← getFut f
    if x.flav = .c then ensureAlive f
    pure (.str x.st.name)
  | .getLogTb f => do
    needFut f
    let x ← getFut f
    if x.flav = .c then ensureAlive f
    pure (.bool x.logTb)
  | .setLogTb f v => do
    needFut f
    if v.truthy then err .valueErr "_log_traceback can only be set to False"
    else do modFut f (fun y => { y with logTb := false }); pure .none
  | .getCancelMsg f => do needFut f; pure (← getFut f).cancelMsg
  | .setCancelMsg f v => do needFut f; modFut f (fun y => { y with cancelMsg := v }); pure .none
  | .getResultAttr f => do
    needFut f
    let x ← getFut f
    if x.flav = .c then ensureAlive f
    pure x.result
  | .getExcAttr f => do
    needFut f
    let x ← getFut f
    if x.flav = .c then ensureAlive f
    pure x.exc
  | .iter f => do
    needFut f
    let x ← getFut f
    if x.flav = .c then ensureAlive f
    let i ← fun w => ({ w with iters := w.iters ++ [{ flav := x.flav, fut := some f }] },
      Except.ok w.iters.length)
    pure (.it i)
  | .iterNext i => do
    let it ← needIt i
    match it.flav with
    | .c => cIterNext i
    | .py => pyIterNext i
  | .iterThrow i e => do
    let it ← needIt i
    modify' fun w => { w with iters := w.iters.modify i fun y =>
      match it.flav with
      | .c => { y with fut := none }
      | .py => { y with pc := 2 } }
    -- A generator suspended at its `yield` turns a thrown `StopIteration` into `RuntimeError`
    -- (PEP 479); an unstarted or finished one, and `FutureIter_throw`, re-raise it as is.
    if it.flav = .py ∧ it.pc = 1 ∧ e.cls = .stopIteration then
      throwE { cls := .runtime, msg := "generator raised StopIteration", cause := some .stopIteration }
    else throwE e
  | .iterClose i => do
    let it ← needIt i
    modify' fun w => { w with iters := w.iters.modify i fun y =>
      match it.flav with
      | .c => { y with fut := none }
      | .py => { y with pc := 2 } }
    pure .none
  | .runOne l => runOneLoop R l
  | .newTask fl c l => do
    let t ← newObj { flav := fl }
    taskInit R t c l
    pure (.fut t)
  | .cancelling t => do needFut t; pure (.int (← getTask t).numCancels)
  | .uncancel t => do needFut t; taskUncancel t
  | .getMustCancel t => do needFut t; pure (.bool (← getTask t).mustCancel)
  | .getFutWaiter t => do needFut t; pure (← getTask t).waiter
  | .enterTask fl l o => do
    needObj o
    match fl with
    | .c => cEnterTask l o
    | .py => pyEnterTask l o
    pure .none
  | .leaveTask fl l o => do
    needObj o
    match fl with
    | .c => cLeaveTask l o
    | .py => pyLeaveTask l o
    pure .none
  | .swapTask fl l o => do
    needObj o
    match fl with
    | .c => cSwapTask l o
    | .py => pySwapTask l o
  | .currentTask fl l => currentTask fl l

/-- Run a list of operations, logging each outcome; exceptions are caught (the hook's
`try`/`except` around each nested call). -/
def runList (g : Op → M Obj) : List Op → M Unit
  | [] => pure ()
  | op :: ops => do
    let r ← capture (g op)
    logEnt (.op r)
    runList g ops

def runOp : Nat → Op → M Obj
  | 0, _ => throwE { cls := .fuel }
  | n + 1, op => dispatch ⟨runList (fun o => runOp n o), n + 1⟩ op

/-- A whole program from world `w`. -/
def runProg (fuel : Nat) (ops : List Op) (w : World) : World :=
  (runList (runOp fuel) ops w).1

end PyLean.AsyncioFut
