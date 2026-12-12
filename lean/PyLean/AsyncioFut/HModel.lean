import PyLean.Core

/-!
# The rest of `Lib/asyncio/futures.py` (CPython 3.15.2): Future accessors and the module helpers

This file models the `futures.py` rows that `Model.lean` does not: `Future.__repr__`,
`__del__`, the `_log_traceback` property, `_asyncio_awaited_by`, `get_loop`,
`_make_cancelled_error`, `cancel`, `cancelled`, `done`, `exception`, and the module functions
`_get_loop`, `_set_result_unless_cancelled`, `_convert_future_exc`,
`_set_concurrent_future_state`, `_copy_future_state`, `_chain_future` (with its three nested
functions), `wrap_future`, `future_add_to_awaited_by` and `future_discard_from_awaited_by`.

**Objects.** A world `CW` holds pure-Python asyncio futures (`asyncio.futures._PyFuture`,
`CW.af`), `concurrent.futures.Future`s (`CW.cf`), event loops (`CW.lp`), exception objects
(`CW.ex`, so that an exception has an identity), sets (`CW.sets`), the running loop
(`events._get_running_loop()`), the calls made to user callables and a counter of messages
`concurrent.futures`' `LOGGER` emitted.

**Dispatch is a parameter.** Every place where the source calls a method or reads an attribute
of an argument (`fut.cancelled()`, `source._get_snapshot()`, `self._make_cancelled_error()`,
`loop.call_soon(...)`, `bool(x)`, `repr(x)`) goes through an `Ops` record: `Ops.meth o m args`
is `o.m(*args)` looked up on `type(o)`, `Ops.getA`/`Ops.setA` are attribute access, `Ops.truth`
is `bool(o)` (it may run `__bool__`), `Ops.callF` calls any callable, and so on. Each is a
fallible state transformer: it may raise, and it may change any part of the world (re-entrant
user code). The theorems quantify over every `Ops`. `ops0` is the concrete dispatch of the
classes above (the classes of CPython, with no user subclass overriding anything); it is used by
the concrete theorems and by the difftest. Type tests the source performs (`isinstance`,
`hasattr(obj.__class__, ...)`, `type(exc) is ...`) are fixed by the object's class: they run
no user code once classes are modelled by identity (no metaclass `__instancecheck__`).

**`ops0` loops.** A loop is a `BaseEventLoop` without debug: `call_soon` and
`call_soon_threadsafe` raise `RuntimeError('Event loop is closed')` on a closed loop and
otherwise append a handle `(callback, args, context)` to `_ready`
(`Lib/asyncio/base_events.py:847-860, 889-902, 547-549`); `create_future()` returns a
`_PyFuture` bound to it (the difftest's loop does that; `BaseEventLoop.create_future` returns the
C `Future`); `call_exception_handler` records its context.

**Scope.** One thread. Assertions are on (no `-O`). Tracebacks are only copied, never created:
`ExcR.tb` is what `__traceback__` holds. `asyncio.CancelledError` is the only modelled
`BaseException` that is not an `Exception`. `concurrent.futures.Future._waiters` is empty (no
`wait()`/`as_completed()` in progress), so its `waiter.add_*` loops do nothing; its
`threading.Condition` is uncontended. Message strings that embed an object's `repr` with an
address start with `~` and give the fixed prefix (the difftest compares prefixes).
-/

namespace PyLean.AsyncioFut.H

/-- Exception classes. `user n` is a user `Exception` subclass; `cancelled` is
`asyncio.CancelledError` (a `BaseException`, `Lib/asyncio/exceptions.py:10-11`); `cfCancelled`
and `cfInvalidState` are `concurrent.futures.CancelledError`/`InvalidStateError`
(`Lib/concurrent/futures/_base.py:43-51`). -/
inductive ECls where
  | cancelled
  | invalidState
  | runtime
  | valueE
  | attribute
  | typeE
  | assertion
  | indexE
  | cfCancelled
  | cfInvalidState
  /-- A user subclass of `concurrent.futures.CancelledError` (`class CancelledErrorSub(...)`). -/
  | cfCancelledSub
  | stopIteration
  | user (n : Nat)
  | modelFuel
  deriving Repr, DecidableEq, Inhabited

def ECls.name : ECls → String
  | .cancelled => "CancelledError"
  | .invalidState => "InvalidStateError"
  | .runtime => "RuntimeError"
  | .valueE => "ValueError"
  | .attribute => "AttributeError"
  | .typeE => "TypeError"
  | .assertion => "AssertionError"
  | .indexE => "IndexError"
  | .cfCancelled => "CancelledError"
  | .cfInvalidState => "InvalidStateError"
  | .cfCancelledSub => "CancelledErrorSub"
  | .stopIteration => "StopIteration"
  | .user n => s!"U{n}"
  | .modelFuel => "<model fuel exhausted>"

/-- The difftest's key for a class (the two `concurrent.futures` classes share their
`__name__` with the asyncio ones). -/
def ECls.key : ECls → String
  | .cfCancelled => "cf.CancelledError"
  | .cfInvalidState => "cf.InvalidStateError"
  | c => c.name

/-- `isinstance(e, Exception)`: every modelled class except `asyncio.CancelledError` (and the
model's fuel marker). -/
def ECls.isException : ECls → Bool
  | .cancelled | .modelFuel => false
  | _ => true

/-- Methods the source calls on its arguments. -/
inductive Meth where
  | cancelled
  | done
  | cancel
  | result
  | exception
  | setResult
  | setException
  | setRunningOrNotifyCancel
  | getSnapshot
  | addDoneCallback
  | getLoop
  | makeCancelledError
  /-- `self.__schedule_callbacks()`, i.e. `_Future__schedule_callbacks`. -/
  | scheduleCallbacks
  | callSoon
  | callSoonThreadsafe
  | isClosed
  | createFuture
  | callExceptionHandler
  | add
  | discard
  deriving Repr, DecidableEq, Inhabited

def Meth.pyName : Meth → String
  | .cancelled => "cancelled"
  | .done => "done"
  | .cancel => "cancel"
  | .result => "result"
  | .exception => "exception"
  | .setResult => "set_result"
  | .setException => "set_exception"
  | .setRunningOrNotifyCancel => "set_running_or_notify_cancel"
  | .getSnapshot => "_get_snapshot"
  | .addDoneCallback => "add_done_callback"
  | .getLoop => "get_loop"
  | .makeCancelledError => "_make_cancelled_error"
  | .scheduleCallbacks => "_Future__schedule_callbacks"
  | .callSoon => "call_soon"
  | .callSoonThreadsafe => "call_soon_threadsafe"
  | .isClosed => "is_closed"
  | .createFuture => "create_future"
  | .callExceptionHandler => "call_exception_handler"
  | .add => "add"
  | .discard => "discard"

/-- Attributes the source reads or writes on its arguments. -/
inductive Attr where
  | getLoop
  | loop
  | blocking
  | awaitedBy
  | cancel
  deriving Repr, DecidableEq, Inhabited

def Attr.pyName : Attr → String
  | .getLoop => "get_loop"
  | .loop => "_loop"
  | .blocking => "_asyncio_future_blocking"
  | .awaitedBy => "_Future__asyncio_awaited_by"
  | .cancel => "cancel"

/-- Python objects. Futures, loops, exceptions, sets and contexts are references into the world
(identity); `ucb k` is the user callable `CB(k)`; `duck k` an instance of a user class that
declares `_asyncio_future_blocking` (a duck-typed future); the closures of `_chain_future`
carry the variables they close over; `ehctx` is the dict `Future.__del__` builds. -/
inductive V where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | afut (i : Nat)
  | cfut (i : Nat)
  | loop (i : Nat)
  | exc (i : Nat)
  | set (i : Nat)
  | fset (i : Nat)
  | ctx (i : Nat)
  | ucb (k : Nat)
  | duck (k : Nat)
  /-- `_call_check_cancel` (`futures.py:394-399`), closing over `source` and `source_loop`. -/
  | checkCancel (src srcLoop : V)
  /-- `_call_set_state` (`futures.py:401-410`), closing over `destination` and `dest_loop`. -/
  | callSetState (dst dstLoop : V)
  /-- `_set_state` (`futures.py:388-392`), no free variables. -/
  | setStateFn
  /-- A bound method `o.m`. -/
  | bound (o : V) (m : Meth)
  | tup4 (a b c d : V)
  /-- `{'message': msg, 'exception': exc, 'future': fut[, 'source_traceback': tb]}`. -/
  | ehctx (msg : String) (exc fut : V) (tb : Option (List (String × Int)))
  deriving Repr, DecidableEq, Inhabited

/-- `_PENDING`, `_CANCELLED`, `_FINISHED` (`Lib/asyncio/base_futures.py:8-10`). -/
inductive FS where
  | pending
  | cancelled
  | finished
  deriving Repr, DecidableEq, Inhabited

def FS.name : FS → String
  | .pending => "PENDING"
  | .cancelled => "CANCELLED"
  | .finished => "FINISHED"

def FS.lower : FS → String
  | .pending => "pending"
  | .cancelled => "cancelled"
  | .finished => "finished"

/-- A `_PyFuture`'s attributes (`futures.py:50-73` class defaults, `:82-93` `__init__`).
`cbs = none` is a missing `_callbacks` (a future `__init__` never ran on); `srcTb` is
`_source_traceback` as `(filename, lineno)` frames (`None` and `[]` are both falsy). -/
structure AF where
  name : String := "Future"
  loop : V := .none
  st : FS := .pending
  result : V := .none
  exc : V := .none
  excTb : V := .none
  cancelMsg : V := .none
  cancelledExc : V := .none
  logTb : Bool := false
  cbs : Option (List (V × V)) := none
  srcTb : List (String × Int) := []
  blocking : V := .bool false
  awaitedBy : V := .none
  deriving Repr, Inhabited

/-- `concurrent.futures` states (`Lib/concurrent/futures/_base.py:20-26`). -/
inductive CSt where
  | pending
  | running
  | cancelled
  | notified
  | finished
  deriving Repr, DecidableEq, Inhabited

def CSt.name : CSt → String
  | .pending => "PENDING"
  | .running => "RUNNING"
  | .cancelled => "CANCELLED"
  | .notified => "CANCELLED_AND_NOTIFIED"
  | .finished => "FINISHED"

/-- A `concurrent.futures.Future` (`_base.py:323-330`). -/
structure CF where
  st : CSt := .pending
  result : V := .none
  exc : V := .none
  cbs : List V := []
  deriving Repr, Inhabited

/-- A handle in `_ready`: callback, positional arguments, context; `ts` for
`call_soon_threadsafe`. -/
structure Hd where
  fn : V
  args : List V
  ctx : V
  ts : Bool
  deriving Repr, DecidableEq, Inhabited

structure Loop where
  closed : Bool := false
  ready : List Hd := []
  handled : List V := []
  deriving Repr, Inhabited

/-- An exception object: class, `args`, `__traceback__`, `__cause__` (= `__context__` where the
source sets both), and the difftest's identity tag. -/
structure ExcR where
  cls : ECls
  args : List V := []
  tb : V := .none
  cause : V := .none
  tag : Option Nat := none
  deriving Repr, Inhabited

def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by
  simp [upd]
@[simp] theorem upd_ne {α : Type} (f : Nat → α) (i j : Nat) (x : α) (h : j ≠ i) :
    upd f i x j = f j := by simp [upd, h]

structure CW where
  af : Nat → AF := fun _ => {}
  naf : Nat := 0
  cf : Nat → CF := fun _ => {}
  ncf : Nat := 0
  lp : Nat → Loop := fun _ => {}
  nlp : Nat := 0
  ex : Nat → ExcR := fun _ => { cls := .runtime }
  nex : Nat := 0
  sets : Nat → List V := fun _ => []
  nset : Nat := 0
  nctx : Nat := 0
  /-- `events._get_running_loop()`. -/
  running : V := .none
  /-- Calls of user callables `CB(k)`: `(k, argument)`. -/
  calls : List (Nat × V) := []
  /-- `CB(k)` raises a fresh exception of this class when called. -/
  raisers : List (Nat × ECls) := []
  /-- Messages `concurrent.futures._base.LOGGER` emitted (`exception`/`critical`). -/
  logged : Nat := 0
  /-- `reprlib.recursive_repr`'s `repr_running` for `_future_repr` (future indices). -/
  reprOn : List Nat := []

instance : Inhabited CW := ⟨{}⟩

/-! ### The state-and-exception monad (an exception is the raised object) -/

def M (α : Type) := CW → CW × Except V α

instance : Monad M where
  pure a := fun w => (w, .ok a)
  bind m k := fun w => match m w with
    | (w', .ok a) => k a w'
    | (w', .error e) => (w', .error e)

@[simp] theorem M.pure_run {α} (a : α) (w : CW) : (pure a : M α) w = (w, .ok a) := rfl
@[simp] theorem M.bind_run {α β} (m : M α) (k : α → M β) (w : CW) :
    (m >>= k) w = match m w with
      | (w', .ok a) => k a w'
      | (w', .error e) => (w', .error e) := rfl

def raise {α} (e : V) : M α := fun w => (w, .error e)
@[simp] theorem raise_run {α} (e : V) (w : CW) : (raise e : M α) w = (w, .error e) := rfl

def getW : M CW := fun w => (w, .ok w)
@[simp] theorem getW_run (w : CW) : getW w = (w, .ok w) := rfl
def modW (f : CW → CW) : M Unit := fun w => (f w, .ok ())
@[simp] theorem modW_run (f : CW → CW) (w : CW) : modW f w = (f w, .ok ()) := rfl

def capture {α} (m : M α) : M (Except V α) := fun w => let (w', r) := m w; (w', .ok r)
def rethrow {α} : Except V α → M α
  | .ok a => pure a
  | .error e => raise e

/-- Allocate an exception object. -/
def newExc (r : ExcR) : M V := fun w =>
  ({ w with ex := upd w.ex w.nex r, nex := w.nex + 1 }, .ok (.exc w.nex))

/-- `raise C(msg)` for a builtin class. -/
def raiseNew {α} (c : ECls) (msg : String) : M α := do raise (← newExc { cls := c, args := [.str msg] })
/-- `raise C()` (no arguments). -/
def raiseNew0 {α} (c : ECls) : M α := do raise (← newExc { cls := c })

def fuel {α} : M α := raiseNew0 .modelFuel

def getAF (i : Nat) : M AF := fun w => (w, .ok (w.af i))
def modAF (i : Nat) (g : AF → AF) : M Unit := fun w => ({ w with af := upd w.af i (g (w.af i)) }, .ok ())
def getCF (j : Nat) : M CF := fun w => (w, .ok (w.cf j))
def modCF (j : Nat) (g : CF → CF) : M Unit := fun w => ({ w with cf := upd w.cf j (g (w.cf j)) }, .ok ())
def getLp (l : Nat) : M Loop := fun w => (w, .ok (w.lp l))
def modLp (l : Nat) (g : Loop → Loop) : M Unit :=
  fun w => ({ w with lp := upd w.lp l (g (w.lp l)) }, .ok ())

/-- `contextvars.copy_context()`: a fresh context. -/
def newCtx : M V := fun w => ({ w with nctx := w.nctx + 1 }, .ok (.ctx w.nctx))
/-- `set()`. -/
def newSet : M V := fun w => ({ w with sets := upd w.sets w.nset [], nset := w.nset + 1 }, .ok (.set w.nset))
/-- `frozenset(xs)` for an already iterated `xs`. -/
def newFset (xs : List V) : M V :=
  fun w => ({ w with sets := upd w.sets w.nset xs, nset := w.nset + 1 }, .ok (.fset w.nset))

/-- `type(o).__name__`. -/
def typeName (w : CW) : V → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | .afut i => (w.af i).name
  | .cfut _ => "Future"
  | .loop _ => "HLoop"
  | .exc i => (w.ex i).cls.name
  | .set _ => "set"
  | .fset _ => "frozenset"
  | .ctx _ => "Context"
  | .ucb _ => "CB"
  | .duck _ => "Duck"
  | .checkCancel .. | .callSetState .. | .setStateFn => "function"
  | .bound .. => "method"
  | .tup4 .. => "tuple"
  | .ehctx .. => "dict"

/-- The message of a failed attribute lookup. -/
def attrMsg (ty name : String) : String := s!"'{ty}' object has no attribute '{name}'"

/-- The `AttributeError` of a failed attribute lookup. -/
def attrErr {α} (o : V) (name : String) : M α := do
  let w ← getW
  raiseNew .attribute (attrMsg (typeName w o) name)

/-- `isinstance(e, AttributeError)`. -/
def isAttrErr (e : V) : M Bool := do
  let w ← getW
  match e with
  | .exc i => pure ((w.ex i).cls = .attribute)
  | _ => pure false

/-- `isinstance(e, Exception)` (`except Exception:`). -/
def isExceptionObj (e : V) : M Bool := do
  let w ← getW
  match e with
  | .exc i => pure (w.ex i).cls.isException
  | _ => pure true

/-- Method and attribute dispatch, `bool()`, calls, iteration, `repr()`. See the module
docstring. -/
structure Ops where
  meth : V → Meth → List V → M V
  getA : V → Attr → M V
  setA : V → Attr → V → M Unit
  truth : V → M Bool
  callF : V → List V → M V
  /-- `a, b, c, d = o` -/
  unpack4 : V → M (V × V × V × V)
  /-- `list(o)` (iteration). -/
  iterL : V → M (List V)
  /-- `repr(o)`. -/
  repr : V → M String
  /-- `reprlib.repr(o)`. -/
  rrepr : V → M String
  /-- `format_helpers._format_callback_source(o, ())` (`base_futures.py:30-31`). -/
  fmtCb : V → M String
  /-- `events.get_event_loop()`. -/
  getEventLoop : M V

/-- `raise o` (`raise self._make_cancelled_error()`): an object that is not an exception
raises `TypeError`. -/
def raiseObj {α} (o : V) : M α :=
  match o with
  | .exc _ => raise o
  | _ => raiseNew .typeE "exceptions must derive from BaseException"

/-! ## `Future` methods (`Lib/asyncio/futures.py`) -/

section Future
variable (P : Ops)

/-- One iteration of the `for` loop of `__schedule_callbacks` (`futures.py:182-183`):
`self._loop` is read again for every callback. -/
def schedEach (i : Nat) : List (V × V) → M Unit
  | [] => pure ()
  | (cb, ctx) :: rest => do
    let x ← getAF i
    let _ ← P.meth x.loop .callSoon [cb, .afut i, ctx]
    schedEach i rest

/-- **`Future.__schedule_callbacks`** (`futures.py:171-183`). -/
def afSchedule (i : Nat) : M V := do
  let x ← getAF i
  match x.cbs with
  | none => attrErr (.afut i) "_callbacks"
  | some callbacks =>
    if callbacks.isEmpty then pure .none
    else do
      modAF i fun y => { y with cbs := some [] }
      schedEach P i callbacks
      pure .none

/-- **`Future.cancel`** (`futures.py:156-169`). -/
def afCancel (i : Nat) (msg : V) : M V := do
  modAF i fun y => { y with logTb := false }
  let x ← getAF i
  if x.st ≠ .pending then pure (.bool false)
  else do
    modAF i fun y => { y with st := .cancelled }
    modAF i fun y => { y with cancelMsg := msg }
    let _ ← P.meth (.afut i) .scheduleCallbacks []
    pure (.bool true)

end Future

/-- **`Future.cancelled`** (`futures.py:185-187`). -/
def afCancelled (i : Nat) : M V := do
  let x ← getAF i
  pure (.bool (x.st = .cancelled))

/-- **`Future.done`** (`futures.py:191-197`). -/
def afDone (i : Nat) : M V := do
  let x ← getAF i
  pure (.bool (x.st ≠ .pending))

/-- **`Future.get_loop`** (`futures.py:132-137`). -/
def afGetLoop (i : Nat) : M V := do
  let x ← getAF i
  if x.loop = .none then raiseNew .runtime "Future object is not initialized."
  else pure x.loop

/-- **`Future._make_cancelled_error`** (`futures.py:139-154`). -/
def afMakeCancelledError (i : Nat) : M V := do
  let x ← getAF i
  if x.cancelledExc ≠ .none then do
    let exc := x.cancelledExc
    modAF i fun y => { y with cancelledExc := .none }
    pure exc
  else if x.cancelMsg = .none then newExc { cls := .cancelled }
  else newExc { cls := .cancelled, args := [x.cancelMsg] }

section Future2
variable (P : Ops)

/-- **`Future.exception`** (`futures.py:215-228`): `self._make_cancelled_error()` is looked up on
`type(self)` (`P.meth`). -/
def afException (i : Nat) : M V := do
  let x ← getAF i
  if x.st = .cancelled then raiseObj (← P.meth (.afut i) .makeCancelledError [])
  else if x.st ≠ .finished then raiseNew .invalidState "Exception is not set."
  else do
    modAF i fun y => { y with logTb := false }
    pure (← getAF i).exc

/-- `Future.result` (`futures.py:199-213`), for `ops0`. -/
def afResult (i : Nat) : M V := do
  let x ← getAF i
  if x.st = .cancelled then raiseObj (← P.meth (.afut i) .makeCancelledError [])
  else if x.st ≠ .finished then raiseNew .invalidState "Result is not ready."
  else do
    modAF i fun y => { y with logTb := false }
    let y ← getAF i
    match y.exc with
    | .none => pure y.result
    | .exc j => do
      modW fun w => { w with ex := upd w.ex j { w.ex j with tb := y.excTb } }
      raise (.exc j)
    | o => attrErr o "with_traceback"

/-- **`Future._log_traceback` setter** (`futures.py:120-124`). -/
def afSetLogTb (i : Nat) (val : V) : M V := do
  if ← P.truth val then raiseNew .valueE "_log_traceback can only be set to False"
  else do
    modAF i fun y => { y with logTb := false }
    pure .none

/-- **`Future.__del__`** (`futures.py:98-112`). -/
def afDel (i : Nat) : M V := do
  let x ← getAF i
  if !x.logTb then pure .none
  else do
    let exc := x.exc
    let ctx := V.ehctx s!"{x.name} exception was never retrieved" exc (.afut i)
      (if x.srcTb.isEmpty then none else some x.srcTb)
    let _ ← P.meth x.loop .callExceptionHandler [ctx]
    pure .none

/-- **`Future._asyncio_awaited_by`** (`futures.py:126-130`): the attribute is read again for
`frozenset(...)`. -/
def afAwaitedBy (i : Nat) : M V := do
  let x ← getAF i
  if x.awaitedBy = .none then pure .none
  else do
    let s := (← getAF i).awaitedBy
    newFset (← P.iterL s)

/-- `base_futures._format_callbacks` (`base_futures.py:24-41`), on the live `_callbacks` list
of future `i` (`cb[1]`/`cb[-1]` are read after the first `format_cb` call ran). -/
def formatCallbacks (i : Nat) (cb : List (V × V)) : M String := do
  let size := cb.length
  let idx (k : Nat) : M V := do
    let l := ((← getAF i).cbs).getD []
    if h : k < l.length then pure l[k].1 else raiseNew .indexE "list index out of range"
  let s ← if size = 0 then pure ""
    else if size = 1 then P.fmtCb (cb.headD (.none, .none)).1
    else if size = 2 then do
      let a ← P.fmtCb (cb.headD (.none, .none)).1
      let b ← P.fmtCb (← idx 1)
      pure s!"{a}, {b}"
    else do
      let a ← P.fmtCb (cb.headD (.none, .none)).1
      let l := ((← getAF i).cbs).getD []
      let b ← P.fmtCb (← idx (l.length - 1))
      pure s!"{a}, <{size - 2} more>, {b}"
  pure s!"cb=[{s}]"

/-- `base_futures._future_repr_info` (`base_futures.py:44-61`). -/
def reprInfo (i : Nat) : M (List String) := do
  let x ← getAF i
  let info := [x.st.lower]
  let info ← if x.st = .finished then
      if x.exc ≠ .none then do pure (info ++ [s!"exception={← P.repr x.exc}"])
      else do pure (info ++ [s!"result={← P.rrepr x.result}"])
    else pure info
  let y ← getAF i
  match y.cbs with
  | none => attrErr (.afut i) "_callbacks"
  | some cbs => do
    let info ← if cbs.isEmpty then pure info else do pure (info ++ [← formatCallbacks P i cbs])
    let z ← getAF i
    match z.srcTb.getLast? with
    | none => pure info
    | some fr => pure (info ++ [s!"created at {fr.1}:{fr.2}"])

/-- **`Future.__repr__`** (`futures.py:95-96`) = `base_futures._future_repr`
(`base_futures.py:64-67`) under `reprlib.recursive_repr()` (`Lib/reprlib.py:15-24`): a
re-entrant `repr` of the same future gives `'...'`; the key is removed in a `finally`. -/
def afRepr (i : Nat) : M String := do
  let w ← getW
  if i ∈ w.reprOn then pure "..."
  else do
    modW fun w => { w with reprOn := i :: w.reprOn }
    let r ← capture (do
      let info ← reprInfo P i
      let x ← getAF i
      pure s!"<{x.name} {" ".intercalate info}>")
    modW fun w => { w with reprOn := w.reprOn.erase i }
    rethrow r

/-- `Future.set_result` (`futures.py:261-271`), for `ops0`. -/
def afSetResult (i : Nat) (v : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let r ← P.repr (.afut i)
    raiseNew .invalidState s!"{x.st.name}: {r}"
  else do
    modAF i fun y => { y with result := v }
    modAF i fun y => { y with st := .finished }
    let _ ← P.meth (.afut i) .scheduleCallbacks []
    pure .none

/-- `Future.set_exception` (`futures.py:273-294`), for `ops0` (exception classes are not passed
in this world, so `:281-282` never fires). -/
def afSetException (i : Nat) (e : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let r ← P.repr (.afut i)
    raiseNew .invalidState s!"{x.st.name}: {r}"
  else do
    let w ← getW
    let e ← match e with
      | .exc j =>
        if (w.ex j).cls = .stopIteration then
          newExc { cls := .runtime, args := [.str ("StopIteration interacts badly with " ++
            "generators and cannot be raised into a Future")], cause := e }
        else pure e
      | _ => pure e
    modAF i fun y => { y with exc := e }
    let w ← getW
    match e with
    | .exc j => do
      modAF i fun y => { y with excTb := (w.ex j).tb }
      modAF i fun y => { y with st := .finished }
      let _ ← P.meth (.afut i) .scheduleCallbacks []
      modAF i fun y => { y with logTb := true }
      pure .none
    | o => attrErr o "__traceback__"

/-- `Future.add_done_callback` (`futures.py:230-242`) with `context=None`, for `ops0`. -/
def afAddDoneCallback (i : Nat) (fn : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let _ ← P.meth x.loop .callSoon [fn, .afut i, .none]
    pure .none
  else do
    let ctx ← newCtx
    match (← getAF i).cbs with
    | none => attrErr (.afut i) "_callbacks"
    | some l => do
      modAF i fun y => { y with cbs := some (l ++ [(fn, ctx)]) }
      pure .none

end Future2

/-! ## `concurrent.futures.Future` (`Lib/concurrent/futures/_base.py`), for `ops0` -/

section CFut
variable (P : Ops)

/-- `_invoke_callbacks` (`_base.py:332-337`): iterates the live list; an `Exception` from a
callback is logged, a `BaseException` propagates. -/
def cfInvokeLoop (j : Nat) : Nat → Nat → M Unit
  | 0, _ => fuel
  | n + 1, k => do
    let c ← getCF j
    if h : k < c.cbs.length then do
      match ← capture (P.callF c.cbs[k] [.cfut j]) with
      | .ok _ => pure ()
      | .error e =>
        if ← isExceptionObj e then modW fun w => { w with logged := w.logged + 1 }
        else raise e
      cfInvokeLoop j n (k + 1)
    else pure ()

def cfInvoke (j : Nat) : M Unit := do
  let c ← getCF j
  cfInvokeLoop P j (c.cbs.length + 1) 0

/-- `Future.cancel` (`_base.py:359-376`). -/
def cfCancel (j : Nat) : M V := do
  let c ← getCF j
  if c.st = .running ∨ c.st = .finished then pure (.bool false)
  else if c.st = .cancelled ∨ c.st = .notified then pure (.bool true)
  else do
    modCF j fun y => { y with st := .cancelled }
    cfInvoke P j
    pure (.bool true)

/-- `Future.set_result`/`set_exception` (`_base.py:536-564`): `isRes` picks the field. -/
def cfSet (j : Nat) (isRes : Bool) (v : V) : M V := do
  let c ← getCF j
  if c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished then
    raiseNew .cfInvalidState s!"~{c.st.name}: <Future at 0x"
  else do
    modCF j fun y => if isRes then { y with result := v } else { y with exc := v }
    modCF j fun y => { y with st := .finished }
    cfInvoke P j
    pure .none

/-- `Future.add_done_callback` (`_base.py:403-422`). -/
def cfAddDoneCallback (j : Nat) (fn : V) : M V := do
  let c ← getCF j
  if !(c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished) then do
    modCF j fun y => { y with cbs := y.cbs ++ [fn] }
    pure .none
  else do
    match ← capture (P.callF fn [.cfut j]) with
    | .ok _ => pure .none
    | .error e =>
      if ← isExceptionObj e then do modW fun w => { w with logged := w.logged + 1 }; pure .none
      else raise e

end CFut

/-- `Future.set_running_or_notify_cancel` (`_base.py:495-534`). -/
def cfSetRunning (j : Nat) : M V := do
  let c ← getCF j
  if c.st = .cancelled then do
    modCF j fun y => { y with st := .notified }
    pure (.bool false)
  else if c.st = .pending then do
    modCF j fun y => { y with st := .running }
    pure (.bool true)
  else do
    modW fun w => { w with logged := w.logged + 1 }
    raiseNew .runtime "Future in unexpected state"

/-- `Future.result()`/`exception()` with no timeout (`_base.py:424-459, 461-493`): a future that
is not done waits on its condition forever (one thread), shown as fuel exhaustion. -/
def cfResult (j : Nat) (isRes : Bool) : M V := do
  let c ← getCF j
  if c.st = .cancelled ∨ c.st = .notified then raiseNew0 .cfCancelled
  else if c.st = .finished then
    if !isRes then pure c.exc
    else if c.exc ≠ .none then raise c.exc
    else pure c.result
  else fuel

/-- `Future._get_snapshot` (`_base.py:566-591`). -/
def cfSnapshot (j : Nat) : M V := do
  let c ← getCF j
  -- the unlocked fast path (`:580-581`), then the same test under the lock (`:587-588`)
  if c.st = .finished then pure (.tup4 (.bool true) (.bool false) c.result c.exc)
  else if c.st = .finished then pure (.tup4 (.bool true) (.bool false) c.result c.exc)
  else if c.st = .cancelled ∨ c.st = .notified then pure (.tup4 (.bool true) (.bool true) .none .none)
  else pure (.tup4 (.bool false) (.bool false) .none .none)

/-! ## Module functions (`Lib/asyncio/futures.py:311-466`) -/

section Mod
variable (P : Ops)

/-- `base_futures.isfuture` (`base_futures.py:13-21`): the class attribute test runs no user
code (classes by identity); the instance attribute read does (`P.getA`). -/
def clsHasBlocking : V → Bool
  | .afut _ | .duck _ => true
  | _ => false

def isfuture (o : V) : M Bool := do
  if clsHasBlocking o then do
    let b ← P.getA o .blocking
    pure (b ≠ .none)
  else pure false

/-- `isinstance(o, concurrent.futures.Future)`. -/
def isCF : V → Bool
  | .cfut _ => true
  | _ => false

/-- `isinstance(o, _PyFuture)`. -/
def isPyFut : V → Bool
  | .afut _ => true
  | _ => false

/-- **`_get_loop`** (`futures.py:311-320`). -/
def getLoopH (fut : V) : M V := do
  match ← capture (P.getA fut .getLoop) with
  | .error e =>
    if ← isAttrErr e then P.getA fut .loop
    else raise e
  | .ok g => P.callF g []

/-- **`_set_result_unless_cancelled`** (`futures.py:323-327`). -/
def setResultUnlessCancelled (fut result : V) : M V := do
  if ← P.truth (← P.meth fut .cancelled []) then pure .none
  else do
    let _ ← P.meth fut .setResult [result]
    pure .none

end Mod

/-- **`_convert_future_exc`** (`futures.py:330-337`): `type(exc) is ...` is an exact class test;
`exceptions.X(*exc.args).with_traceback(exc.__traceback__)` is a fresh exception with the same
`args` and `__traceback__`. -/
def convertFutureExc (exc : V) : M V := do
  let w ← getW
  match exc with
  | .exc i =>
    let r := w.ex i
    if r.cls = .cfCancelled then newExc { cls := .cancelled, args := r.args, tb := r.tb }
    else if r.cls = .cfInvalidState then newExc { cls := .invalidState, args := r.args, tb := r.tb }
    else pure exc
  | _ => pure exc

section Mod2
variable (P : Ops)

/-- `assert c` with no message. -/
def assertT (c : Bool) : M Unit := if c then pure () else raiseNew0 .assertion

/-- **`_set_concurrent_future_state`** (`futures.py:340-352`). -/
def setConcurrentFutureState (conc source : V) : M V := do
  assertT (← P.truth (← P.meth source .done []))
  if ← P.truth (← P.meth source .cancelled []) then do
    let _ ← P.meth conc .cancel []
  if !(← P.truth (← P.meth conc .setRunningOrNotifyCancel [])) then pure .none
  else do
    let exception ← P.meth source .exception []
    if exception ≠ .none then do
      let _ ← P.meth conc .setException [← convertFutureExc exception]
      pure .none
    else do
      let result ← P.meth source .result []
      let _ ← P.meth conc .setResult [result]
      pure .none

/-- **`_copy_future_state`** (`futures.py:355-370`). -/
def copyFutureState (source dest : V) : M V := do
  if ← P.truth (← P.meth dest .cancelled []) then pure .none
  else do
    assertT (!(← P.truth (← P.meth dest .done [])))
    let (done, cancelled, result, exception) ← P.unpack4 (← P.meth source .getSnapshot [])
    assertT (← P.truth done)
    if ← P.truth cancelled then do
      let _ ← P.meth dest .cancel []
      pure .none
    else if exception ≠ .none then do
      let _ ← P.meth dest .setException [← convertFutureExc exception]
      pure .none
    else do
      let _ ← P.meth dest .setResult [result]
      pure .none

/-- `_set_state` (`futures.py:388-392`). -/
def setState (future other : V) : M V := do
  if ← isfuture P future then copyFutureState P other future
  else setConcurrentFutureState P future other

/-- `_call_check_cancel` (`futures.py:394-399`). -/
def callCheckCancel (source sourceLoop destination : V) : M V := do
  if ← P.truth (← P.meth destination .cancelled []) then do
    let w ← getW
    if sourceLoop = .none ∨ sourceLoop = w.running then do
      let _ ← P.meth source .cancel []
      pure .none
    else do
      let m ← P.getA source .cancel
      let _ ← P.meth sourceLoop .callSoonThreadsafe [m]
      pure .none
  else pure .none

/-- `_call_set_state` (`futures.py:401-410`). -/
def callSetState (destination destLoop source : V) : M V := do
  let stop ← do
    if ← P.truth (← P.meth destination .cancelled []) then
      if destLoop ≠ .none then P.truth (← P.meth destLoop .isClosed [])
      else pure false
    else pure false
  if stop then pure .none
  else do
    let w ← getW
    if destLoop = .none ∨ destLoop = w.running then do
      let _ ← setState P destination source
      pure .none
    else do
      if ← P.truth (← P.meth destLoop .isClosed []) then pure .none
      else do
        let _ ← P.meth destLoop .callSoonThreadsafe [.setStateFn, destination, source]
        pure .none

/-- **`_chain_future`** (`futures.py:372-413`). -/
def chainFuture (source destination : V) : M V := do
  if !(← isfuture P source) ∧ !isCF source then
    raiseNew .typeE "A future is required for source argument"
  else do
  if !(← isfuture P destination) ∧ !isCF destination then
    raiseNew .typeE "A future is required for destination argument"
  else do
    let sourceLoop ← if ← isfuture P source then getLoopH P source else pure .none
    let destLoop ← if ← isfuture P destination then getLoopH P destination else pure .none
    let _ ← P.meth destination .addDoneCallback [.checkCancel source sourceLoop]
    let _ ← P.meth source .addDoneCallback [.callSetState destination destLoop]
    pure .none

/-- **`wrap_future`** (`futures.py:416-426`). -/
def wrapFuture (future loop : V) : M V := do
  if ← isfuture P future then pure future
  else if !isCF future then do
    let r ← P.repr future
    raiseNew .assertion s!"concurrent.futures.Future is expected, got {r}"
  else do
    let loop ← if loop = .none then P.getEventLoop else pure loop
    let newFuture ← P.meth loop .createFuture []
    let _ ← chainFuture P future newFuture
    pure newFuture

/-- **`future_add_to_awaited_by`** (`futures.py:429-454`), the pure-Python function
(`_py_future_add_to_awaited_by`, `:469`). -/
def addToAwaitedBy (fut waiter : V) : M V := do
  if isPyFut fut ∧ isPyFut waiter then do
    if (← P.getA fut .awaitedBy) = .none then do
      let s ← newSet
      P.setA fut .awaitedBy s
    let s ← P.getA fut .awaitedBy
    let _ ← P.meth s .add [waiter]
    pure .none
  else pure .none

/-- **`future_discard_from_awaited_by`** (`futures.py:457-466`), the pure-Python function
(`_py_future_discard_from_awaited_by`, `:470`). -/
def discardFromAwaitedBy (fut waiter : V) : M V := do
  if isPyFut fut ∧ isPyFut waiter then do
    if (← P.getA fut .awaitedBy) ≠ .none then do
      let s ← P.getA fut .awaitedBy
      let _ ← P.meth s .discard [waiter]
      pure .none
    else pure .none
  else pure .none

end Mod2

end PyLean.AsyncioFut.H
