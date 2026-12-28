import PyLean.AsyncioFut.CAwait

/-!
# The C `Task` (`Modules/_asynciomodule.c:236-341, 2062-3610`)

One task with its future part (`CVal.Fut`), all other futures and tasks by number, the exception objects, the running loop and the current task of
the thread, the registered tasks, and the rest of the program, of any type `R`. What the C code calls is `Ops`: each is any function on the whole
state. So the coroutine may give a value, return or raise whatever it likes, and it may cancel the task, look at the current task or
finish the task before it does. `U` are the objects that are no futures; `NULL` is `none` and so is `None`, unless something else is said.
-/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

/-- An object that is not `None`: a future or a task, of a subclass too, by its number, or something else. -/
inductive Ob (U : Type) where
  | fut (i : Nat)
  | other (u : U)
  deriving DecidableEq

/-- What is given to `call_soon` and to `add_done_callback`: `TaskStepMethWrapper(task, arg)`, the method `task_wakeup` of a task,
or a callback of the user. -/
inductive Cb (U : Type) where
  | step (task : Nat) (exc : Option Nat)
  | wakeup (task : Nat)
  | user (u : U)
  deriving DecidableEq

/-- `task_name`: a number whose text is still to be made, or a `str` object, by its text or as the object that a `__str__` returned. -/
inductive Name (U : Type) where
  | num (n : Nat)
  | text (s : String)
  | obj (u : U)
  deriving DecidableEq

/-- What `TaskObj` has beside the fields of a future (`:59-74`). -/
structure Tk (U : Type) where
  coro : Option U := none
  context : Option Ctx := none
  name : Option (Name U) := none
  futWaiter : Option (Ob U) := none
  mustCancel : Bool := false
  logDestroy : Bool := false
  cancels : Int := 0

abbrev Fu (U : Type) := Fut U (Ob U) (Cb U)

structure W (U R : Type) where
  tk : Tk U
  /-- The other futures and tasks. -/
  others : Nat → Fu U
  /-- `asyncio_running_loop` of this thread. -/
  loop : Option U := none
  /-- `asyncio_running_task`: `none` is `NULL`, `some none` is `None`. -/
  current : Option (Option (Ob U)) := none
  /-- `task_name_counter` of the module, and the types in `iscoroutine_typecache`. -/
  counter : Nat := 0
  coroTypes : List Nat := []
  rest : R

abbrev S (U R : Type) := St U (Ob U) (Cb U) (W U R)
abbrev T (U R α : Type) := M (S U R) α

/-- The answer of `PyIter_Send`: `PYGEN_NEXT`, `PYGEN_RETURN` or `PYGEN_ERROR`. -/
inductive Sent (U : Type) where
  | next (v : Option (Ob U))
  | ret (v : Option (Ob U))
  | err (e : Nat)
  deriving DecidableEq

structure Ops (U R : Type) where
  /-- The number of this task. -/
  me : Nat
  /-- `Future_CheckExact || Task_CheckExact`: not of a subclass. -/
  exact : Nat → Bool
  /-- `get_event_loop()` of the event loop policy, which is asked only if no loop runs. -/
  policyLoop : T U R U
  getDebug : U → T U R Bool
  extractStack : T U R (Option (Ob U))
  /-- `call_soon(state, loop, func, arg, ctx)` (`:367-398`): `loop.call_soon(func, arg, context=ctx)`, without `arg` for `none`. -/
  callSoon : Option U → Cb U → Option (Ob U) → Ctx → T U R Unit
  /-- `PyIter_Send(coro, None)`. -/
  send : U → S U R → S U R × Sent U
  /-- `coro.throw(exc)`. -/
  throw : U → Nat → T U R (Option (Ob U))
  /-- `value` of a `StopIteration` object. -/
  stopValue : Exn → Option (Ob U)
  reprV : Option (Ob U) → T U R String
  reprE : Nat → T U R String
  /-- `obj.cancel(msg)` and its truth. -/
  cancel : Ob U → Option (String ⊕ Nat) → T U R Bool
  /-- `getattr(obj, '_asyncio_future_blocking', None)`. -/
  blockingAttr : Ob U → T U R (Option U)
  truth : U → T U R Bool
  /-- `getattr(obj, 'get_loop', NULL)`, a call without arguments, `obj._loop`. -/
  getLoopAttr : Ob U → T U R (Option U)
  call0 : U → T U R (Option U)
  loopAttr : Ob U → T U R (Option U)
  /-- `obj._asyncio_future_blocking = False` and `obj.add_done_callback(cb, context=ctx)`. -/
  clearBlocking : Ob U → T U R Unit
  addDone : Ob U → Cb U → Ctx → T U R Unit
  /-- `isinstance(obj, types.GeneratorType)`. -/
  isGen : Ob U → T U R Bool
  /-- `obj.result()`. -/
  resultOf : Ob U → T U R (Option (Ob U))
  /-- `hash(f)` of a future. -/
  hash : Nat → T U R Unit
  /-- `PyCoro_CheckExact`, `type(coro)`, and `asyncio.iscoroutine(coro)` with its truth. -/
  isCoro : U → Bool
  typeOf : U → Nat
  isCoroutine : U → T U R Bool
  /-- `str(value)`. -/
  str : Option (Ob U) → T U R (Name U)
  /-- `type(x)` as `%T` gives it. -/
  typeName : U → String
  /-- `loop.is_running()`: whether it gives `True` itself. -/
  isRunning : Option U → T U R Bool
  /-- `_PyContext_Enter` and `_PyContext_Exit`. -/
  ctxEnter : Ctx → T U R Unit
  ctxExit : Ctx → T U R Unit

section
variable {U R : Type} [DecidableEq U]

/-! ### Exceptions -/

/-- `PyErr_GivenExceptionMatches(e, CancelledError)`. -/
def isCancelled (x : Exn) : Bool := x.cls == "CancelledError" || x.bases.contains "CancelledError"
/-- `KeyboardInterrupt` or `SystemExit`. -/
def isExit (x : Exn) : Bool :=
  x.cls == "KeyboardInterrupt" || x.cls == "SystemExit" || x.bases.contains "KeyboardInterrupt" || x.bases.contains "SystemExit"
def exnOf (s : S U R) (e : Nat) : Exn := s.exns[e]?.getD { cls := "" }

/-! ### The state -/

def modTk (f : Tk U → Tk U) : T U R Unit := fun s => ({ s with rest := { s.rest with tk := f s.rest.tk } }, .ok ())
/-- The future `i` in the place of this one, and back again. -/
def swap (i : Nat) (s : S U R) : S U R :=
  { s with fut := s.rest.others i, rest := { s.rest with others := fun j => if j = i then s.fut else s.rest.others j } }
/-- A function on the other future `i`. -/
def onOther {α : Type} (i : Nat) (m : T U R α) : T U R α := fun s => (swap i (m (swap i s)).1, (m (swap i s)).2)
/-- A function on the future `i`, which may be this task. -/
def on {α : Type} (P : Ops U R) (i : Nat) (m : T U R α) : T U R α := if i = P.me then m else onOther i m

/-- `get_event_loop` (`:342-363`). -/
def eventLoop (P : Ops U R) : T U R U := do
  match (← get).rest.loop with
  | some l => return l
  | none => P.policyLoop

/-- The calls out of the functions of the future part, for the future `i`. The exception classes and the `==` of a callback are not used here. -/
def Ops.out (P : Ops U R) (i : Nat) : Out U (Ob U) (Cb U) Empty (W U R) where
  getEventLoop := eventLoop P
  getDebug := P.getDebug
  extractStack := P.extractStack
  callSoon l fn ctx := if i = P.me then P.callSoon l fn (some (.fut i)) ctx else onOther i (P.callSoon l fn (some (.fut i)) ctx)
  eq _ _ s := (s, .ok false)
  make := nofun

/-- `future_cancel` (`:861-881`), without the check of `Future.cancel`. -/
def futureCancel (P : Ops U R) (msg : Option (String ⊕ Nat)) : T U R Bool := do
  modFut fun f => { f with logTb := false }
  if (← get).fut.state ≠ .pending then return false
  modFut fun f => { f with state := .cancelled, cancelMsg := msg }
  schedule (P.out P.me)
  return true

/-- `future_set_exception` (`:652-718`) for an exception object. -/
def futureSetException (P : Ops U R) (e : Nat) : T U R Unit := do
  if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
  finish (P.out P.me) (.exn e)

/-! ### `_is_coroutine` (`:254-285`), `is_coroutine` (`:288-315`), `get_future_loop` (`:318-340`) -/

def askCoroutine (P : Ops U R) (coro : U) : T U R Bool := do
  if !(← P.isCoroutine coro) then return false
  fun s => ((if s.rest.coroTypes.length < 100 then
    { s with rest := { s.rest with coroTypes := insertNew (P.typeOf coro) s.rest.coroTypes } } else s), .ok ())
  return true

def isCoroutine (P : Ops U R) (coro : U) : T U R Bool := do
  if P.isCoro coro then return true
  if (← get).rest.coroTypes.contains (P.typeOf coro) then return true
  askCoroutine P coro

def loopOfFut (P : Ops U R) (i : Nat) (s : S U R) : Option U := if i = P.me then s.fut.loop else (s.rest.others i).loop

def futureLoop (P : Ops U R) (o : Ob U) : T U R (Option U) := do
  let exact := match o with
    | .fut i => if P.exact i then some i else none
    | .other _ => none
  match exact with
  | some i => return loopOfFut P i (← get)
  | none => do
    match ← P.getLoopAttr o with
    | some g => P.call0 g
    | none => P.loopAttr o

/-! ### The current task (`:2235-2295`) -/

def notRunning {α : Type} (P : Ops U R) (loop : Option U) : T U R α := do
  let r ← P.reprV (loop.map .other)
  raiseNew "RuntimeError" ("loop " ++ r ++ " is not the running loop")

def setCurrent (c : Option (Option (Ob U))) : T U R Unit := fun s => ({ s with rest := { s.rest with current := c } }, .ok ())

/-- `enter_task`, for this task. -/
def enter (P : Ops U R) : T U R Unit := do
  let s ← get
  if s.rest.loop ≠ s.fut.loop then notRunning P s.fut.loop
  else match s.rest.current with
    | some c => do
      let a ← P.reprV (some (.fut P.me))
      let b ← P.reprV c
      raiseNew "RuntimeError" ("Cannot enter into task " ++ a ++ " while another task " ++ b ++ " is being executed.")
    | none => setCurrent (some (some (.fut P.me)))

/-- `leave_task`, for this task. -/
def leave (P : Ops U R) : T U R Unit := do
  let s ← get
  if s.rest.loop ≠ s.fut.loop then notRunning P s.fut.loop
  else if s.rest.current ≠ some (some (.fut P.me)) then do
    let a ← P.reprV (some (.fut P.me))
    let b ← P.reprV (s.rest.current.getD none)
    raiseNew "RuntimeError" ("Invalid attempt to leave task " ++ a ++ " while task " ++ b ++ " is entered.")
  else setCurrent none

/-- `swap_current_task`: the task that was the current one, or `None`. -/
def swapCurrent (P : Ops U R) (t : Option (Ob U)) : T U R (Option (Ob U)) := do
  let s ← get
  if s.rest.loop ≠ s.fut.loop then notRunning P s.fut.loop
  else do
    setCurrent (t.map some)
    return s.rest.current.getD none

/-! ### `task_call_step_soon` (`:3009-3020`), `task_set_error_soon` (`:3022-3050`), `gen_status_from_result` (`:3052-3064`) -/

/-- The context that goes to `call_soon`: `task_context`. -/
def context (s : S U R) : Ctx := s.rest.tk.context.getD .none

def callStepSoon (P : Ops U R) (exc : Option Nat) : T U R Unit := do
  let s ← get
  P.callSoon s.fut.loop (.step P.me exc) none (context s)

/-- `text` makes the message, reprs and all. The answer `none` is `None`. -/
def setErrorSoon (P : Ops U R) (cls : String) (text : T U R String) : T U R (Option Bool) := do
  let msg ← text
  let e ← new { cls, args := [.inl msg] }
  callStepSoon P (some e)
  return none

/-- The outcome of a call as an answer of `PyIter_Send`: a `StopIteration` is a return with its value. -/
def genStatus (P : Ops U R) : S U R × Except Nat (Option (Ob U)) → S U R × Sent U
  | (s, .ok v) => (s, .next v)
  | (s, .error e) => if (exnOf s e).isStop then (s, .ret (P.stopValue (exnOf s e))) else (s, .err e)

/-! ### `task_step_handle_result_impl` (`:3197-3443`) -/

def differentLoop (P : Ops U R) (v : Ob U) : T U R (Option Bool) := setErrorSoon P "RuntimeError" do
  let a ← P.reprV (some (.fut P.me))
  let b ← P.reprV (some v)
  return "Task " ++ a ++ " got Future " ++ b ++ " attached to a different loop"
def yieldInstead (P : Ops U R) (v : Ob U) : T U R (Option Bool) := setErrorSoon P "RuntimeError" do
  let a ← P.reprV (some (.fut P.me))
  let b ← P.reprV (some v)
  return "yield was used instead of yield from in task " ++ a ++ " with " ++ b

/-- `task->task_fut_waiter = result`, and the cancel of it that a `cancel()` during the step left over (`:3252-3283`, `:3365-3396`). -/
def waitFor (P : Ops U R) (v : Ob U) : T U R (Option Bool) := do
  modTk fun t => { t with futWaiter := some v }
  let s ← get
  if s.rest.tk.mustCancel then
    if ← P.cancel v s.fut.cancelMsg then modTk fun t => { t with mustCancel := false }
  return none

/-- For an object that is no exact `Future` or `Task` (`:3297-3414`). -/
def handleDuck (P : Ops U R) (v : Ob U) : T U R (Option Bool) := do
  match ← P.blockingAttr v with
  | some o => do
    let blocking ← P.truth o
    let l ← futureLoop P v
    if l ≠ (← get).fut.loop then differentLoop P v
    else if !blocking then yieldInstead P v
    else do
      match v with
      | .fut i => on P i (awaitedAdd (fun j => on P i (P.hash j)) P.me)
      | .other _ => pure ()
      P.clearBlocking v
      P.addDone v (.wakeup P.me) (context (← get))
      waitFor P v
  | none => do
    if ← P.isGen v then setErrorSoon P "RuntimeError" do
      let a ← P.reprV (some (.fut P.me))
      let b ← P.reprV (some v)
      return "yield was used instead of yield from for generator in task " ++ a ++ " with " ++ b
    else setErrorSoon P "RuntimeError" do
      let b ← P.reprV (some v)
      return "Task got bad yield: " ++ b

def handleResult (P : Ops U R) (v : Option (Ob U)) : T U R (Option Bool) := do
  match v with
  | none => do
    callStepSoon P none
    return none
  | some (.other u) => handleDuck P (.other u)
  | some (.fut i) => do
    if i = P.me then setErrorSoon P "RuntimeError" do
      let a ← P.reprV (some (.fut P.me))
      return "Task cannot await on itself: " ++ a
    else if P.exact i then do
      let s ← get
      if (s.rest.others i).loop ≠ s.fut.loop then differentLoop P (.fut i)
      else if !(s.rest.others i).blocking then yieldInstead P (.fut i)
      else do
        onOther i (awaitedAdd (fun j => onOther i (P.hash j)) P.me)
        onOther i (modFut fun f => { f with blocking := false })
        let c := context (← get)
        onOther i (addCallback (P.out i) (.wakeup P.me) c)
        waitFor P (.fut i)
    else handleDuck P (.fut i)

/-! ### `task_step_impl` (`:3066-3194`), `task_step` (`:3445-3473`) -/

/-- The step of the coroutine (`:3118-3130`). -/
def resume (P : Ops U R) (coro : U) (exc : Option Nat) (s : S U R) : S U R × Sent U :=
  match exc with
  | none => P.send coro s
  | some e => genStatus P (P.throw coro e s)

/-- What is done with the answer (`:3132-3191`). The result is `None`, or the bool that `future_cancel` gives. -/
def afterStep (P : Ops U R) : Sent U → T U R (Option Bool)
  | .next v => handleResult P v
  | .ret v => do
    if (← get).rest.tk.mustCancel then
      modTk fun t => { t with mustCancel := false }
      let _ ← futureCancel P (← get).fut.cancelMsg
      return none
    setResult (P.out P.me) v
    return none
  | .err e => do
    if isCancelled (exnOf (← get) e) then
      modFut fun f => { f with cancelledExc := some e }
      return some (← futureCancel P none)
    futureSetException P e
    if isExit (exnOf (← get) e) then CVal.raise e
    return none

/-- The exception that the step throws into the coroutine (`:3086-3101`). -/
def pending (exc : Option Nat) : T U R (Option Nat) := do
  let s ← get
  if s.rest.tk.mustCancel then
    let made ← match exc with
      | some e => if isCancelled (exnOf s e) then (pure e : T U R Nat) else makeCancelled
      | none => makeCancelled
    modTk fun t => { t with mustCancel := false }
    return some made
  return exc

def stepImpl (P : Ops U R) (exc : Option Nat) : T U R (Option Bool) := do
  if (← get).fut.state ≠ .pending then
    let a ← P.reprV (some (.fut P.me))
    let b ← match exc with
      | some e => P.reprE e
      | none => P.reprV none
    raiseNew "InvalidStateError" ("__step(): already done: " ++ a ++ " " ++ b)
  let exc ← pending exc
  modTk fun t => { t with futWaiter := none }
  match (← get).rest.tk.coro with
  | none => raiseNew "RuntimeError" "uninitialized Task object"
  | some coro => fun s => afterStep P (resume P coro exc s).2 (resume P coro exc s).1

/-- `_PyErr_ChainExceptions1`: the exception of the step becomes the context of the one of `leave_task`. -/
def chain (e e' : Nat) : T U R Unit := modExn e' fun x => { x with ctx := some e }

def step (P : Ops U R) (exc : Option Nat) : T U R (Option Bool) := do
  enter P
  fun s => match stepImpl P exc s with
    | (s1, .error e) => match leave P s1 with
      | (s2, .ok _) => (s2, .error e)
      | (s2, .error e') => (do chain e e'; CVal.raise e') s2
    | (s1, .ok r) => (do leave P; return r) s1

/-! ### `task_wakeup_lock_held` (`:3535-3592`), `task_wakeup` (`:3594-3603`) -/

def wakeup (P : Ops U R) (o : Ob U) : T U R (Option Bool) := do
  match o with
  | .fut i => on P i (awaitedDiscard (fun j => on P i (P.hash j)) P.me)
  | .other _ => pure ()
  let exact := match o with
    | .fut i => if P.exact i then some i else none
    | .other _ => none
  match exact with
  | some i => fun s => match on P i getResult s with
    | (s1, .error e) => step P (some e) s1
    | (s1, .ok (.inl _)) => step P none s1
    | (s1, .ok (.inr e)) => step P (some e) s1
  | none => fun s => match P.resultOf o s with
    | (s1, .error e) => step P (some e) s1
    | (s1, .ok _) => step P none s1

/-! ### `cancel` (`:2592-2636`), `cancelling` (`:2648-2653`), `uncancel` (`:2668-2679`) -/

/-- The count is a C `int`; the model has any number. -/
def cancel (P : Ops U R) (msg : Option (String ⊕ Nat)) : T U R Bool := do
  modFut fun f => { f with logTb := false }
  if (← get).fut.state ≠ .pending then return false
  modTk fun t => { t with cancels := t.cancels + 1 }
  let late : T U R Bool := do
    modTk fun t => { t with mustCancel := true }
    modFut fun f => { f with cancelMsg := msg }
    return true
  match (← get).rest.tk.futWaiter with
  | some v => do
    if ← P.cancel v msg then return true
    late
  | none => late

def cancelling : T U R Int := do return (← get).rest.tk.cancels

def uncancel : T U R Int := do
  if (← get).rest.tk.cancels > 0 then
    modTk fun t => { t with cancels := t.cancels - 1 }
    if (← get).rest.tk.cancels = 0 then modTk fun t => { t with mustCancel := false }
  return (← get).rest.tk.cancels

/-! ### `task_eager_start` (`:3475-3533`), `Task.__init__` (`:2313-2400`) -/

/-- `register_task` (`:2190-2200`): at the end of the list, unless it is in one. -/
def register (P : Ops U R) : T U R Unit := fun s => ({ s with tasks := insertNew P.me s.tasks }, .ok ())

/-- The exception that is set after one more call: its own, else the one before. -/
def later {α : Type} (m : T U R α) (e : Option Nat) (s : S U R) : S U R × Option Nat :=
  match m s with
  | (s1, .ok _) => (s1, e)
  | (s1, .error e') => (s1, some e')

def eagerStart (P : Ops U R) : T U R Unit := do
  let prev ← swapCurrent P (some (.fut P.me))
  register P
  let c := context (← get)
  fun s => match P.ctxEnter c s with
    | (s1, .error e) => match later (swapCurrent P prev) (some e) { s1 with rest := { s1.rest with tk := { s1.rest.tk with logDestroy := false } } } with
      | (s2, e2) => ({ s2 with tasks := s2.tasks.erase P.me }, .error (e2.getD e))
    | (s1, .ok _) =>
      let (s2, e2) := later (stepImpl P none) none s1
      let (s3, e3) := later (swapCurrent P prev) e2 s2
      let (s4, e4) := later (fun s => P.ctxExit (context s) s) e3 s3
      let s5 := if s4.fut.state ≠ .pending then { s4 with rest := { s4.rest with tk := { s4.rest.tk with coro := none } } } else s4
      (s5, match e4 with
        | some e => .error e
        | none => .ok ())

/-- The argument `context`: `None`, a `contextvars.Context`, or something else. -/
inductive CtxArg (U : Type) where
  | none
  | ctx (c : Ctx)
  | other (u : U)

/-- The argument `name`: `None`, an exact `str`, or anything else. -/
inductive NameArg (U : Type) where
  | none
  | text (s : String)
  | other (o : Ob U)

def init (P : Ops U R) (coro : U) (loop : Option U) (name : NameArg U) (ctx : CtxArg U) (eager : Bool) : T U R Unit := do
  CVal.init (P.out P.me) loop
  if !(← isCoroutine P coro) then
    modTk fun t => { t with logDestroy := false }
    let r ← P.reprV (some (.other coro))
    raiseNew "TypeError" ("a coroutine was expected, got " ++ r)
  match ctx with
  | .none => do
    let c := (← get).cur
    modTk fun t => { t with context := some (.copy c) }
  | .other u => do
    modTk fun t => { t with logDestroy := false }
    raiseNew "TypeError" ("a contextvars.Context was expected, got " ++ P.typeName u)
  | .ctx c => modTk fun t => { t with context := some c }
  modTk fun t => { t with futWaiter := none, mustCancel := false, logDestroy := true, cancels := 0, coro := some coro }
  match name with
  | .none => do
    fun s => ({ s with rest := { s.rest with counter := s.rest.counter + 1 } }, .ok ())
    let n := (← get).rest.counter
    modTk fun t => { t with name := some (.num n) }
  | .text x => modTk fun t => { t with name := some (.text x) }
  | .other o => fun s => match P.str (some o) s with
    | (s1, .ok x) => modTk (fun t => { t with name := some x }) s1
    | (s1, .error e) => ({ s1 with rest := { s1.rest with tk := { s1.rest.tk with name := none } } }, .error e)
  if eager then
    if ← P.isRunning (← get).fut.loop then
      eagerStart P
      return
  callStepSoon P none
  register P

/-! ### Small methods -/

/-- `_log_destroy_pending` (`:2453-2482`), `_must_cancel`, `_coro`, `_fut_waiter`, `get_coro`, `get_context`, `cancelling`. -/
def logDestroyGet : T U R Bool := do return (← get).rest.tk.logDestroy
def logDestroySet (truth : T U R Bool) : T U R Unit := do
  let b ← truth
  modTk fun t => { t with logDestroy := b }
def mustCancelGet : T U R Bool := do return (← get).rest.tk.mustCancel
def coroGet : T U R (Option U) := do return (← get).rest.tk.coro
def futWaiterGet : T U R (Option (Ob U)) := do return (← get).rest.tk.futWaiter
def contextGet : T U R (Option Ctx) := do return (← get).rest.tk.context
/-- `get_name()` (`:2819-2835`): the text of a number is made at the first call and kept. -/
def nameGet : T U R (Option (Name U)) := do
  match (← get).rest.tk.name with
  | some (.num n) => do
    let x : Name U := .text ("Task-" ++ toString n)
    modTk fun t => { t with name := some x }
    return some x
  | o => return o
/-- `set_name(value)` (`:2845-2860`). -/
def nameSet (P : Ops U R) (v : NameArg U) : T U R Unit := do
  let x ← match v with
    | .text x => (pure (.text x) : T U R (Name U))
    | .none => P.str none
    | .other o => P.str (some o)
  modTk fun t => { t with name := some x }

end

end PyLean.AsyncioFut.CTask
