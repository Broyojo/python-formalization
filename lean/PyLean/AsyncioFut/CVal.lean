import PyLean.AsyncioFut.FutVal

/-!
# The C `Future` on actual values (`Modules/_asynciomodule.c:343-2059`)

One `FutureObj`, the exception objects, the current context and the rest of the program, of any type `R`, as in `FutVal.lean` for the Python
class. What the C code calls out to is `Out`: each is any function on the whole state, so it may raise and may call any method of the future
before it returns. `NULL` is `none`. The first callback has a slot of its own (`fut_callback0`, `fut_context0`), the others are in a list
(`fut_callbacks`), which may be `NULL`.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Other Obj M pure_run bind_run modify_last)

/-- `FutureObj` (`:33-57`). `V` are the results; the result `None` and no result, `NULL`, are both `none`: every reader of `fut_result` gives
`None` for `NULL`, or runs only in the state FINISHED. The `None` of `fut_cancel_msg` is `none` too (`:733`). -/
structure Fut (L V Fn : Type) where
  loop : Option L := none
  cb0 : Option (Fn × Ctx) := none
  cbs : Option (List (Fn × Ctx)) := none
  exception : Option Nat := none
  excTb : Option Nat := none
  result : Option V := none
  /-- `fut_source_tb`: the object that `extract_stack()` returned; `NULL` is `none`, `None` is `some none`. -/
  srcTb : Option (Option V) := none
  cancelMsg : Option (String ⊕ Nat) := none
  state : Status := .pending
  logTb : Bool := false
  blocking : Bool := false
  cancelledExc : Option Nat := none
  /-- `Task_Check`: which task this future is, if it is one. -/
  task : Option Nat := none
  /-- `fut_awaited_by`: `NULL`, one future, or a set of futures; and the flag `fut_awaited_by_is_set`. -/
  awBy : Option (Nat ⊕ List Nat) := none
  awSet : Bool := false

structure St (L V Fn R : Type) where
  fut : Fut L V Fn
  exns : List Exn
  /-- The value of the context variables now. -/
  cur : Int
  /-- The registered tasks of all threads, in the order of the linked lists (`asyncio_tasks_head`): a task that is in one is in it once. -/
  tasks : List Nat := []
  rest : R

/-- What the C code calls. `K` are the classes that `set_exception` may be given. -/
structure Out (L V Fn K R : Type) where
  /-- `get_event_loop(state)` (`:343-364`). -/
  getEventLoop : M (St L V Fn R) L
  /-- `loop.get_debug()` and its truth. -/
  getDebug : L → M (St L V Fn R) Bool
  /-- `traceback.extract_stack()`. -/
  extractStack : M (St L V Fn R) (Option V)
  /-- `call_soon(state, fut->fut_loop, fn, fut, ctx)` (`:367-398`). -/
  callSoon : Option L → Fn → Ctx → M (St L V Fn R) Unit
  /-- `callback == fn` and its truth, for two that are not the same object. -/
  eq : Fn → Fn → M (St L V Fn R) Bool
  /-- `PyObject_CallNoArgs(exc)`. -/
  make : K → M (St L V Fn R) Obj

/-- The argument of `set_exception`: an exception class (`PyExceptionClass_Check`), or anything else, other classes too. -/
inductive EArg (K : Type) where
  | inst (o : Obj)
  | cls (k : K)

section
variable {L V Fn K R : Type}

abbrev C (L V Fn R α : Type) := M (St L V Fn R) α

def get : C L V Fn R (St L V Fn R) := fun s => (s, .ok s)
def modFut (f : Fut L V Fn → Fut L V Fn) : C L V Fn R Unit := fun s => ({ s with fut := f s.fut }, .ok ())
def new (e : Exn) : C L V Fn R Nat := fun s => ({ s with exns := s.exns ++ [e] }, .ok s.exns.length)
def modExn (i : Nat) (f : Exn → Exn) : C L V Fn R Unit := fun s => ({ s with exns := s.exns.modify i f }, .ok ())
def raise {α : Type} (i : Nat) : C L V Fn R α := fun s => (s, .error i)
/-- `PyErr_SetString` and `return NULL`. -/
def raiseNew {α : Type} (cls text : String) : C L V Fn R α := do raise (← new { cls, args := [.inl text] })

/-- `future_ensure_alive` (`:409-417`) with `future_is_alive` (`:402-405`). -/
def ensureAlive : C L V Fn R Unit := do
  if (← get).fut.loop.isNone then raiseNew "RuntimeError" "Future object is not initialized."

/-- `%T` of an object of the class `_asyncio.Future` or `_asyncio.Task` itself. -/
def Fut.typeName (f : Fut L V Fn) : String := if f.task.isSome then "_asyncio.Task" else "_asyncio.Future"

/-- `future_init` (`:500-551`). `None` is `none`. -/
def init (P : Out L V Fn K R) (loop : Option L) : C L V Fn R Unit := do
  if (← get).fut.loop.isSome then raiseNew "RuntimeError" ((← get).fut.typeName ++ " object is already initialized")
  modFut fun f => { f with state := .pending, logTb := false, blocking := false, awSet := false }
  let l ← match loop with
    | none => P.getEventLoop
    | some l => (pure l : C L V Fn R L)
  modFut fun f => { f with loop := some l }
  if ← P.getDebug l then
    let tb ← P.extractStack
    modFut fun f => { f with srcTb := some tb }

/-- The loop of `future_schedule_callbacks` (`:475-494`) over the list that it took out of the future. -/
def callAll (P : Out L V Fn K R) : List (Fn × Ctx) → C L V Fn R Unit
  | [] => pure ()
  | (fn, ctx) :: cbs => do
    P.callSoon (← get).fut.loop fn ctx
    callAll P cbs

/-- `fut_callback0` is called with the slot already empty; if the call raises, the list is dropped (`:446-468`). -/
def callFirst (P : Out L V Fn K R) (fn : Fn) (ctx : Ctx) : C L V Fn R Unit := fun s =>
  match P.callSoon s.fut.loop fn ctx s with
  | (s1, .ok _) => (s1, .ok ())
  | (s1, .error e) => ({ s1 with fut := { s1.fut with cbs := none } }, .error e)

/-- `unregister_task` (`:2214-2233`): the task goes out of the list that has it; for one that is in none nothing happens. It cannot fail. -/
def unregister (t : Nat) : C L V Fn R Unit := fun s => ({ s with tasks := s.tasks.erase t }, .ok ())

/-- `future_schedule_callbacks` (`:431-496`). -/
def schedule (P : Out L V Fn K R) : C L V Fn R Unit := do
  match (← get).fut.task with
  | some t => unregister t
  | none => pure ()
  match (← get).fut.cb0 with
  | none => pure ()
  | some (fn, ctx) => do
    modFut fun f => { f with cb0 := none }
    callFirst P fn ctx
  match (← get).fut.cbs with
  | none => pure ()
  | some cbs => do
    modFut fun f => { f with cbs := none }
    callAll P cbs

/-- `future_set_result` (`:629-650`), and `_asyncio_Future_set_result_impl` (`:1054-1061`), which has the first test twice. -/
def setResult (P : Out L V Fn K R) (v : Option V) : C L V Fn R Unit := do
  ensureAlive
  if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
  modFut fun f => { f with result := v, state := .finished }
  schedule P

def isStop (s : St L V Fn R) (e : Nat) : Bool := (s.exns[e]?.map (·.isStop)).getD false

/-- `future_set_exception` (`:653-718`) after `_asyncio_Future_set_exception_impl` (`:1078-1085`). -/
def setException (P : Out L V Fn K R) (a : EArg K) : C L V Fn R Unit := do
  ensureAlive
  if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
  let o ← match a with
    | .cls k => do
      let o ← P.make k
      if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
      pure o
    | .inst o => (pure o : C L V Fn R Obj)
  match o with
  | .none | .other _ => raiseNew "TypeError" "invalid exception object"
  | .exn e => do
    let e ← if isStop (← get) e then do
        let n ← new { cls := "RuntimeError",
                      args := [.inl "StopIteration interacts badly with generators and cannot be raised into a Future"] }
        modExn n fun x => { x with cause := some e, suppress := true }
        modExn n fun x => { x with ctx := some e }
        pure n
      else (pure e : C L V Fn R Nat)
    modFut fun f => { f with exception := some e }
    let tb := ((← get).exns[e]?.map (·.tb)).getD none
    modFut fun f => { f with excTb := tb }
    modFut fun f => { f with state := .finished }
    schedule P
    modFut fun f => { f with logTb := true }

/-- `create_cancelled_error` (`:721-739`), and `_make_cancelled_error()` (`:1653-1658`). -/
def makeCancelled : C L V Fn R Nat := do
  match (← get).fut.cancelledExc with
  | some e => do modFut fun f => { f with cancelledExc := none }; return e
  | none => match (← get).fut.cancelMsg with
    | none => new { cls := "CancelledError" }
    | some m => new { cls := "CancelledError", args := [m] }

/-- `future_get_result` (`:755-786`) with `future_set_cancelled_error` (`:742-752`): `.inl` is the answer 0 with the result, `.inr` the answer
1 with the exception object. -/
def getResult : C L V Fn R (Option V ⊕ Nat) := do
  let s ← get
  if s.fut.state = .cancelled then raise (← makeCancelled)
  if s.fut.state ≠ .finished then raiseNew "InvalidStateError" "Result is not set."
  modFut fun f => { f with logTb := false }
  match s.fut.exception with
  | some e => do
    modExn e fun x => { x with tb := s.fut.excTb }
    modFut fun f => { f with excTb := none }
    return .inr e
  | none => return .inl s.fut.result

/-- `_asyncio_Future_result_impl` (`:963-990`). -/
def result : C L V Fn R (Option V) := do
  if (← get).fut.loop.isNone then raiseNew "InvalidStateError" "Future object is not initialized."
  match ← getResult with
  | .inl v => return v
  | .inr e => raise e

/-- `_asyncio_Future_exception_impl` (`:1008-1037`). -/
def exception : C L V Fn R (Option Nat) := do
  let s ← get
  if s.fut.loop.isNone then raiseNew "InvalidStateError" "Future object is not initialized."
  if s.fut.state = .cancelled then raise (← makeCancelled)
  if s.fut.state ≠ .finished then raiseNew "InvalidStateError" "Exception is not set."
  match s.fut.exception with
  | some e => do modFut fun f => { f with logTb := false }; return some e
  | none => return none

/-- `future_add_done_callback` (`:789-859`). -/
def addCallback (P : Out L V Fn K R) (fn : Fn) (ctx : Ctx) : C L V Fn R Unit := do
  let s ← get
  if s.fut.loop.isNone then raiseNew "RuntimeError" "uninitialized Future object"
  if s.fut.state ≠ .pending then P.callSoon s.fut.loop fn ctx
  else match s.fut.cbs, s.fut.cb0 with
    | none, none => modFut fun f => { f with cb0 := some (fn, ctx) }
    | some l, _ => modFut fun f => { f with cbs := some (l ++ [(fn, ctx)]) }
    | none, some _ => modFut fun f => { f with cbs := some [(fn, ctx)] }

/-- `_asyncio_Future_add_done_callback_impl` (`:1105-1120`): `context` left out is `none`, and `context=None` is `some .none`. -/
def addDone (P : Out L V Fn K R) (fn : Fn) (ctx : Option Ctx) : C L V Fn R Unit := do
  match ctx with
  | none => addCallback P fn (.copy (← get).cur)
  | some c => addCallback P fn c

/-- `PyObject_RichCompareBool(f, fn, Py_EQ)`: true at once for one object. -/
def same [DecidableEq Fn] (P : Out L V Fn K R) (f fn : Fn) : C L V Fn R Bool :=
  if f = fn then pure true else P.eq f fn

/-- The loop of `remove_done_callback` (`:1200-1219`): `fut_callbacks` is read again each time; the result is `newlist`. `none`: the fuel is
used up. -/
def scan [DecidableEq Fn] (P : Out L V Fn K R) (fn : Fn) : Nat → Nat → List (Fn × Ctx) → C L V Fn R (Option (List (Fn × Ctx)))
  | 0, _, _ => pure none
  | n + 1, i, acc => do
    match ((← get).fut.cbs.getD [])[i]? with
    | none => return some acc
    | some (f, ctx) =>
      if ← same P f fn then scan P fn n (i + 1) acc
      else scan P fn n (i + 1) (acc ++ [(f, ctx)])

/-- The end of `remove_done_callback` (`:1221-1239`); `len` is the length before the loop, `c0` is 1 if the first callback went. -/
def finishRemove (len : Nat) (c0 : Int) (kept : List (Fn × Ctx)) : C L V Fn R (Option Int) := do
  let now := (← get).fut.cbs
  if kept = [] ∨ now.isNone then
    modFut fun f => { f with cbs := none }
    return some (len + c0)
  if kept.length ≠ (now.getD []).length then modFut fun f => { f with cbs := some kept }
  return some ((now.getD []).length - kept.length + c0)

/-- `_asyncio_Future_remove_done_callback_impl` (`:1136-1244`) after the first callback was looked at. -/
def removeList [DecidableEq Fn] (P : Out L V Fn K R) (fuel : Nat) (fn : Fn) (c0 : Int) : C L V Fn R (Option Int) := do
  match (← get).fut.cbs with
  | none => return some c0
  | some [] => do
    modFut fun f => { f with cbs := none }
    return some c0
  | some [(f, _)] => do
    if ← same P f fn then
      modFut fun f => { f with cbs := none }
      return some (1 + c0)
    return some c0
  | some l => do
    match ← scan P fn fuel 0 [] with
    | none => return none
    | some kept => finishRemove l.length c0 kept

/-- `_asyncio_Future_remove_done_callback_impl` (`:1136-1244`). -/
def removeDone [DecidableEq Fn] (P : Out L V Fn K R) (fuel : Nat) (fn : Fn) : C L V Fn R (Option Int) := do
  ensureAlive
  match (← get).fut.cb0 with
  | none => removeList P fuel fn 0
  | some (f, _) => do
    if ← same P f fn then
      modFut fun f => { f with cb0 := none }
      removeList P fuel fn 1
    else removeList P fuel fn 0

/-- `future_cancel` (`:862-881`) after `_asyncio_Future_cancel_impl` (`:1262-1269`); the message `None` is `none`. -/
def cancel (P : Out L V Fn K R) (msg : Option (String ⊕ Nat)) : C L V Fn R Bool := do
  ensureAlive
  modFut fun f => { f with logTb := false }
  if (← get).fut.state ≠ .pending then return false
  modFut fun f => { f with state := .cancelled, cancelMsg := msg }
  schedule P
  return true

/-- What a step of the iterator gives: `PYGEN_NEXT` with the future itself, or `PYGEN_RETURN` with a value. -/
inductive Send (V : Type) where
  | next
  | ret (v : Option V)
  deriving DecidableEq

/-- `future_new_iter` (`:2041-2059`), `__iter__` and `__await__`: an iterator that holds the future (`true`). -/
def newIter : C L V Fn R Bool := do ensureAlive; return true

/-- `FutureIter_am_send` (`:1853-1877`) with `FutureIter_am_send_lock_held` (`:1825-1850`); `live`: the iterator still holds its future. -/
def amSend (live : Bool) : C L V Fn R (Send V) := do
  if !live then raise (← new { cls := "StopIteration", isStop := true })
  let f := (← get).fut
  if f.state = .pending then
    if !f.blocking then
      modFut fun f => { f with blocking := true }
      return .next
    raiseNew "RuntimeError" "await wasn't used with future"
  return .ret (← result)

/-- What `next(it)` gives: an item, or `StopIteration` with a value. -/
inductive Item (V : Type) where
  | item
  | stop (v : Option V)
  deriving DecidableEq

/-- `FutureIter_iternext` (`:1881-1896`), and `send` (`:1899-1905`), which does not look at its argument. -/
def iternext (live : Bool) : C L V Fn R (Item V) := do
  match ← amSend live with
  | .next => return .item
  | .ret v => return .stop v

/-- `FutureIter_close` (`:1985-1992`): the iterator holds no future after it (`false`). -/
def iterClose (_live : Bool) : C L V Fn R Bool := return false

/-! ### Getters and setters (`:1279-1329`, `:1370-1631`) -/

def cancelled : C L V Fn R Bool := do let f := (← get).fut; return f.loop.isSome && f.state == .cancelled
def done : C L V Fn R Bool := do let f := (← get).fut; return !(f.loop.isNone || f.state == .pending)
def getLoop : C L V Fn R (Option L) := do ensureAlive; return (← get).fut.loop
def blockingGet : C L V Fn R Bool := do let f := (← get).fut; return f.loop.isSome && f.blocking
/-- `truth` is `PyObject_IsTrue(value)`. -/
def blockingSet (truth : C L V Fn R Bool) : C L V Fn R Unit := do
  ensureAlive
  let b ← truth
  modFut fun f => { f with blocking := b }
def logTbGet : C L V Fn R Bool := do ensureAlive; return (← get).fut.logTb
def logTbSet (truth : C L V Fn R Bool) : C L V Fn R Unit := do
  if ← truth then raiseNew "ValueError" "_log_traceback can only be set to False"
  modFut fun f => { f with logTb := false }
def callbacksGet : C L V Fn R (Option (List (Fn × Ctx))) := do
  ensureAlive
  let f := (← get).fut
  if f.cb0.toList.length + (f.cbs.getD []).length = 0 then return none
  return some (f.cb0.toList ++ f.cbs.getD [])
def resultGet : C L V Fn R (Option V) := do ensureAlive; return (← get).fut.result
def exceptionGet : C L V Fn R (Option Nat) := do ensureAlive; return (← get).fut.exception
def stateGet : C L V Fn R String := do ensureAlive; return (← get).fut.state.text
/-- `_loop` (`:1454-1461`), `_cancel_message` (`:1577-1584`) and its setter (`:1593-1599`). -/
def loopAttr : C L V Fn R (Option L) := do
  if (← get).fut.loop.isNone then return none
  return (← get).fut.loop
def cancelMsgGet : C L V Fn R (Option (String ⊕ Nat)) := do return (← get).fut.cancelMsg
def cancelMsgSet (v : Option (String ⊕ Nat)) : C L V Fn R Unit := modFut fun f => { f with cancelMsg := v }
/-- `_source_traceback` (`:1561-1568`). -/
def srcTbGet : C L V Fn R (Option V) := do
  let f := (← get).fut
  if f.loop.isNone || f.srcTb.isNone then return none
  return f.srcTb.getD none

end

end PyLean.AsyncioFut.CVal
