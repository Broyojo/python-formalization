import PyLean.CoreLibs.Operator.NameCut

/-!
# `_PyFuture` on actual values (`Lib/asyncio/futures.py:59-304`)

One future `self` of the class itself, the heap of exception objects, the current context, and
the rest of the program, of any type `R`. What the methods call is `Out`: the event loop, the `!=`
of a callback, the call of an exception class, the repr of the future. Each is any function on the
whole state, so it may raise and may call any method of the future (re-entrancy) before it returns.
The statements say what happens then; for calls that behave (`Quiet`) they give the whole new
state.
-/

namespace PyLean.AsyncioFut.Val

/-- `_state`. -/
inductive Status where
  | pending | cancelled | finished
  deriving DecidableEq, Repr

def Status.text : Status → String
  | .pending => "PENDING" | .cancelled => "CANCELLED" | .finished => "FINISHED"

/-- A context: `None`, an object that the caller gave, or a copy that the method made of the
context that was current then, whose variables had the values `v`. -/
inductive Ctx where
  | none
  | obj (i : Nat)
  | copy (v : Int)
  deriving DecidableEq, Repr

/-- An exception object. A traceback is a number that stands for the object, or `None`. -/
structure Exn where
  cls : String
  /-- `args`: at most one, a text or another value by its number. -/
  args : List (String ⊕ Nat) := []
  cause : Option Nat := none
  ctx : Option Nat := none
  /-- `__suppress_context__`, which the assignment of `__cause__` sets. -/
  suppress : Bool := false
  tb : Option Nat := none
  /-- `isinstance(e, StopIteration)`. -/
  isStop : Bool := false
  /-- The other built-in classes from which its class derives: `CancelledError`, `KeyboardInterrupt`, `SystemExit`. -/
  bases : List String := []
  deriving DecidableEq, Repr

/-- An object that is no exception and not `None`. -/
structure Other where
  /-- The `tp_name` of `type(x)`, or for a class its own: the `__name__` of a class made in Python, `types.SimpleNamespace` with its dot. -/
  tn : String
  isType : Bool := false
  /-- Its `__traceback__`, if it has such an attribute: `types.SimpleNamespace(__traceback__=None)`, or an exception class, whose
  attribute is the descriptor. -/
  tb : Option (Option Nat) := none
  deriving DecidableEq, Repr

/-- The text of the `AttributeError` for `x.attr`: Objects/object.c:1874-1876, and Objects/typeobject.c:6725-6727 for a class. The name is
cut after the last whole character within 100 bytes. -/
def Other.noAttr (x : Other) (attr : String) : String :=
  if x.isType then "type object '" ++ NameCut.cut100 x.tn ++ "' has no attribute '" ++ attr ++ "'"
  else "'" ++ NameCut.cut100 x.tn ++ "' object has no attribute '" ++ attr ++ "'"

/-- What `set_exception` is given or a class returns: an exception object by its number, or an
object of another kind; `None` is one of its own, because `_exception` is `None` for a
future without one. -/
inductive Obj where
  | exn (i : Nat)
  | none
  | other (x : Other)
  deriving DecidableEq, Repr

/-- What `_exception` has when this object is stored in it. -/
def Obj.slot : Obj → Option Obj
  | .none => Option.none
  | o => some o

/-- Not a class. -/
def Obj.notClass : Obj → Prop
  | .other x => x.isType = false
  | _ => True

/-- The argument of `set_exception`: an object that is no class (`Obj.notClass`), or a class. -/
inductive EArg (C : Type) where
  | inst (o : Obj)
  | cls (c : C)

/-- The attributes of the future; `L` are the loops, `V` the results, `Fn` the callbacks. -/
structure Fut (L V Fn : Type) where
  state : Status := .pending
  result : Option V := none
  exception : Option Obj := none
  excTb : Option Nat := none
  loop : Option L := none
  /-- `none` before `__init__` has set it. -/
  callbacks : Option (List (Fn × Ctx)) := none
  /-- `_source_traceback`: the stack of the caller, taken or not. -/
  srcTb : Bool := false
  cancelMsg : Option (String ⊕ Nat) := none
  cancelledExc : Option Nat := none
  blocking : Bool := false
  logTb : Bool := false

structure St (L V Fn R : Type) where
  fut : Fut L V Fn
  exns : List Exn
  /-- The value of the context variables now. -/
  cur : Int
  rest : R

abbrev M (σ α : Type) := σ → σ × Except Nat α

instance {σ : Type} : Monad (M σ) where
  pure a := fun s => (s, .ok a)
  bind m k := fun s => match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e)

/-- What the methods call. `L` has a default loop that `get_event_loop()` gives or refuses. -/
structure Out (L V Fn C R : Type) where
  getEventLoop : M (St L V Fn R) L
  /-- `loop.get_debug()` and its truth. -/
  getDebug : L → M (St L V Fn R) Bool
  /-- `loop.call_soon(fn, self, context=ctx)`. -/
  callSoon : Fn → Ctx → M (St L V Fn R) Unit
  /-- `f != fn` and its truth. -/
  ne : Fn → Fn → M (St L V Fn R) Bool
  /-- `exception()`. -/
  make : C → M (St L V Fn R) Obj
  /-- `f'{self!r}'`. -/
  repr : M (St L V Fn R) String

section
variable {L V Fn C R : Type}

abbrev F (L V Fn R α : Type) := M (St L V Fn R) α

def get : F L V Fn R (St L V Fn R) := fun s => (s, .ok s)
def modFut (f : Fut L V Fn → Fut L V Fn) : F L V Fn R Unit := fun s => ({ s with fut := f s.fut }, .ok ())
/-- A new exception object. -/
def new (e : Exn) : F L V Fn R Nat := fun s => ({ s with exns := s.exns ++ [e] }, .ok s.exns.length)
def modExn (i : Nat) (f : Exn → Exn) : F L V Fn R Unit := fun s => ({ s with exns := s.exns.modify i f }, .ok ())
def raise {α : Type} (i : Nat) : F L V Fn R α := fun s => (s, .error i)
def raiseNew {α : Type} (cls text : String) : F L V Fn R α := do raise (← new { cls, args := [.inl text] })

/-- `__init__` (`:75-93`). -/
def init (P : Out L V Fn C R) (loop : Option L) : F L V Fn R Unit := do
  if (← get).fut.loop.isSome then raiseNew "RuntimeError" "Future object is already initialized"
  match loop with
  | none => do
    let l ← P.getEventLoop
    modFut fun f => { f with loop := some l }
  | some l => modFut fun f => { f with loop := some l }
  modFut fun f => { f with callbacks := some [] }
  match (← get).fut.loop with
  | none => pure ()
  | some l => if ← P.getDebug l then modFut fun f => { f with srcTb := true }

/-- `__schedule_callbacks`, the loop (`:182-183`). A future that has callbacks has a loop: `__init__`
sets it first, and nothing takes it away. -/
def callAll (P : Out L V Fn C R) : List (Fn × Ctx) → F L V Fn R Unit
  | [] => pure ()
  | (fn, ctx) :: cbs => do P.callSoon fn ctx; callAll P cbs

/-- `__schedule_callbacks` (`:171-183`). -/
def schedule (P : Out L V Fn C R) : F L V Fn R Unit := do
  match (← get).fut.callbacks with
  | none => raiseNew "AttributeError" "'Future' object has no attribute '_callbacks'"
  | some [] => pure ()
  | some cbs => do
    modFut fun f => { f with callbacks := some [] }
    callAll P cbs

/-- `_make_cancelled_error` (`:139-154`). -/
def makeCancelled : F L V Fn R Nat := do
  match (← get).fut.cancelledExc with
  | some e => do modFut fun f => { f with cancelledExc := none }; return e
  | none => match (← get).fut.cancelMsg with
    | none => new { cls := "CancelledError" }
    | some m => new { cls := "CancelledError", args := [m] }

/-- `result` (`:199-213`); `None` is `none`. -/
def result : F L V Fn R (Option V) := do
  let s ← get
  if s.fut.state = .cancelled then raise (← makeCancelled)
  if s.fut.state ≠ .finished then raiseNew "InvalidStateError" "Result is not ready."
  modFut fun f => { f with logTb := false }
  match s.fut.exception with
  | some (.exn e) => do modExn e fun x => { x with tb := s.fut.excTb }; raise e
  | some (.other x) => raiseNew "AttributeError" (x.noAttr "with_traceback")
  | some .none | none => return s.fut.result

/-- `add_done_callback` (`:230-242`). -/
def addDone (P : Out L V Fn C R) (fn : Fn) (ctx : Ctx) : F L V Fn R Unit := do
  let s ← get
  if s.fut.state ≠ .pending then
    if s.fut.loop.isNone then raiseNew "AttributeError" "'NoneType' object has no attribute 'call_soon'"
    else P.callSoon fn ctx
  else
    let ctx := if ctx = .none then .copy s.cur else ctx
    match s.fut.callbacks with
    | none => raiseNew "AttributeError" "'Future' object has no attribute '_callbacks'"
    | some cbs => modFut fun f => { f with callbacks := some (cbs ++ [(fn, ctx)]) }

/-- The list comprehension of `remove_done_callback` (`:251-253`): the iterator of a list reads the
list again at each index. `none`: the fuel is used up. -/
def scan (P : Out L V Fn C R) (fn : Fn) : Nat → Nat → List (Fn × Ctx) → F L V Fn R (Option (List (Fn × Ctx)))
  | 0, _, _ => pure none
  | n + 1, i, acc => do
    match ((← get).fut.callbacks.getD [])[i]? with
    | none => return some acc
    | some (f, ctx) =>
      if ← P.ne f fn then scan P fn n (i + 1) (acc ++ [(f, ctx)])
      else scan P fn n (i + 1) acc

/-- `remove_done_callback` (`:246-257`). -/
def removeDone (P : Out L V Fn C R) (fuel : Nat) (fn : Fn) : F L V Fn R (Option Int) := do
  if (← get).fut.callbacks.isNone then
    raiseNew "AttributeError" "'Future' object has no attribute '_callbacks'"
  match ← scan P fn fuel 0 [] with
  | none => return none
  | some kept => do
    let removed : Int := (((← get).fut.callbacks.getD []).length : Int) - kept.length
    if removed ≠ 0 then modFut fun f => { f with callbacks := some kept }
    return some removed

/-- `f'{self._state}: {self!r}'`: the state is read before the repr runs. -/
def raiseState (P : Out L V Fn C R) {α : Type} : F L V Fn R α := do
  let st := (← get).fut.state
  let r ← P.repr
  raiseNew "InvalidStateError" (st.text ++ ": " ++ r)

/-- `set_result` (`:261-271`). -/
def setResult (P : Out L V Fn C R) (v : Option V) : F L V Fn R Unit := do
  if (← get).fut.state ≠ .pending then raiseState P
  modFut fun f => { f with result := v }
  modFut fun f => { f with state := .finished }
  schedule P

/-- The `StopIteration` branch (`:283-289`). -/
def noStop (o : Obj) : F L V Fn R Obj := do
  match o with
  | .none => return .none
  | .other x => return .other x
  | .exn e =>
    if ((← get).exns[e]?.map (·.isStop)).getD false then
      let n ← new { cls := "RuntimeError",
                    args := [.inl "StopIteration interacts badly with generators and cannot be raised into a Future"] }
      modExn n fun x => { x with cause := some e, suppress := true }
      modExn n fun x => { x with ctx := some e }
      return .exn n
    return .exn e

/-- The last four lines of `set_exception` (`:291-294`), with `exception.__traceback__` read. -/
def complete (P : Out L V Fn C R) (tb : Option Nat) : F L V Fn R Unit := do
  modFut fun f => { f with excTb := tb }
  modFut fun f => { f with state := .finished }
  schedule P
  modFut fun f => { f with logTb := true }

/-- `set_exception` (`:273-294`). -/
def setException (P : Out L V Fn C R) (a : EArg C) : F L V Fn R Unit := do
  if (← get).fut.state ≠ .pending then raiseState P
  let o ← match a with
    | .cls c => P.make c
    | .inst o => (pure o : F L V Fn R Obj)
  let o ← noStop o
  modFut fun f => { f with exception := o.slot }
  match o with
  | .none => raiseNew "AttributeError" "'NoneType' object has no attribute '__traceback__'"
  | .other x =>
    match x.tb with
    | none => raiseNew "AttributeError" (x.noAttr "__traceback__")
    | some tb => complete P tb
  | .exn e => do
    let tb := ((← get).exns[e]?.map (·.tb)).getD none
    complete P tb

/-- What a step of the generator of `__await__` gives: it yields `self`, or ends with a value. -/
inductive Step (V : Type) where
  | yieldSelf
  | done (v : Option V)
  deriving DecidableEq

/-- What the interpreter does with an exception that leaves a generator: a `StopIteration` becomes a
`RuntimeError` (PEP 479). -/
def leaveGen {α : Type} (m : F L V Fn R α) : F L V Fn R α := fun s =>
  match m s with
  | (s', .error e) => if ((s'.exns[e]?).map (·.isStop)).getD false then (do
      let n ← new { cls := "RuntimeError", args := [.inl "generator raised StopIteration"] }
      modExn n fun x => { x with cause := some e, ctx := some e, suppress := true }
      raise n : F L V Fn R α) s'
    else (s', .error e)
  | r => r

/-- `__await__` (`:296-302`) from its start. -/
def awaitStart : F L V Fn R (Step V) := leaveGen do
  if (← get).fut.state = .pending then
    modFut fun f => { f with blocking := true }
    return .yieldSelf
  return .done (← result)

/-- The same after the `yield`: `exc` is thrown in, or it is resumed. -/
def awaitResume (exc : Option Nat) : F L V Fn R (Step V) := leaveGen do
  match exc with
  | some e => raise e
  | none =>
    if (← get).fut.state = .pending then raiseNew "RuntimeError" "await wasn't used with future"
    return .done (← result)

/-! ## Specifications -/

/-- The world after `raise cls(text)` in the world `s`, with a new object. -/
def raised {α : Type} (s : St L V Fn R) (cls text : String) : St L V Fn R × Except Nat α :=
  ({ s with exns := s.exns ++ [{ cls, args := [.inl text] }] }, .error s.exns.length)

/-- **`Future(loop=...)`**: `RuntimeError` for a future that has a loop, with nothing changed. Else
the loop is the one given, or that of `get_event_loop()`, whose exception goes on with the future as
it was; `_callbacks` is a new empty list; and `_source_traceback` is taken exactly if
`loop.get_debug()`, which is asked after both were set, is true; its exception goes on. The other
attributes are not touched. -/
def InitSpec (F : Out L V Fn C R → Option L → St L V Fn R → St L V Fn R × Except Nat Unit) : Prop :=
  ∀ (P : Out L V Fn C R) (s : St L V Fn R) (loop : Option L),
    (s.fut.loop.isSome → F P loop s = raised s "RuntimeError" "Future object is already initialized") ∧
    (s.fut.loop = none →
      let rest (s1 : St L V Fn R) (l : L) (r : St L V Fn R × Except Nat Unit) : Prop :=
        let s2 := { s1 with fut := { s1.fut with loop := some l, callbacks := some [] } }
        (∀ s3, P.getDebug l s2 = (s3, .ok true) → r = ({ s3 with fut := { s3.fut with srcTb := true } }, .ok ())) ∧
        (∀ s3, P.getDebug l s2 = (s3, .ok false) → r = (s3, .ok ())) ∧
        (∀ s3 e, P.getDebug l s2 = (s3, .error e) → r = (s3, .error e))
      (∀ l, loop = some l → rest s l (F P loop s)) ∧
      (loop = none → (∀ s1 e, P.getEventLoop s = (s1, .error e) → F P loop s = (s1, .error e)) ∧
        ∀ s1 l, P.getEventLoop s = (s1, .ok l) → rest s1 l (F P loop s)))

/-- The exception that a cancelled future raises, and the state after it: the saved one, once; else
a new `CancelledError`, with the message of `cancel()` if there is one. -/
def Cancelled {α : Type} (s : St L V Fn R) (r : St L V Fn R × Except Nat α) : Prop :=
  match s.fut.cancelledExc with
  | some e => r = ({ s with fut := { s.fut with cancelledExc := none } }, .error e)
  | none => r = ({ s with exns := s.exns ++ [{ cls := "CancelledError", args := s.fut.cancelMsg.toList }] },
      .error s.exns.length)

/-- **`result()`**. For a finished future with an exception the object that was set is raised
itself, and its traceback is again the one that it had then, so that those of earlier calls do not
pile up. -/
def ResultSpec (F : St L V Fn R → St L V Fn R × Except Nat (Option V)) : Prop :=
  ∀ (s : St L V Fn R),
    (s.fut.state = .cancelled → Cancelled s (F s)) ∧
    (s.fut.state = .pending → F s = raised s "InvalidStateError" "Result is not ready.") ∧
    (s.fut.state = .finished →
      let s' := { s with fut := { s.fut with logTb := false } }
      (s.fut.exception = none → F s = (s', .ok s.fut.result)) ∧
      (∀ e, s.fut.exception = some (.exn e) →
        F s = ({ s' with exns := s.exns.modify e fun x => { x with tb := s.fut.excTb } }, .error e)) ∧
      (∀ x, s.fut.exception = some (.other x) → F s = raised s' "AttributeError" (x.noAttr "with_traceback")))

/-- **`add_done_callback(fn, context=ctx)`** (`AttributeError` for a future
that is done and has no loop): for one that is done, one `call_soon` at once, with
the context as it was given, and with its effects and its exception; for a pending one no call, and
`(fn, ctx)` at the end of `_callbacks`, with a copy, made now, of the current context for `None`. -/
def AddSpec (F : Out L V Fn C R → Fn → Ctx → St L V Fn R → St L V Fn R × Except Nat Unit) : Prop :=
  ∀ (P : Out L V Fn C R) (s : St L V Fn R) (fn : Fn) (ctx : Ctx),
    (s.fut.state ≠ .pending → s.fut.loop.isSome → F P fn ctx s = P.callSoon fn ctx s) ∧
    (s.fut.state ≠ .pending → s.fut.loop = none →
      F P fn ctx s = raised s "AttributeError" "'NoneType' object has no attribute 'call_soon'") ∧
    (s.fut.state = .pending → ∀ cbs, s.fut.callbacks = some cbs →
      (ctx = .none → F P fn ctx s =
        ({ s with fut := { s.fut with callbacks := some (cbs ++ [(fn, .copy s.cur)]) } }, .ok ())) ∧
      (ctx ≠ .none → F P fn ctx s =
        ({ s with fut := { s.fut with callbacks := some (cbs ++ [(fn, ctx)]) } }, .ok ())))

/-- The calls `f != fn` that the loop makes from the index `i` on, each on the list as it is then
(a comparison may change it), up to the end of the list or the first exception. -/
inductive Scan (P : Out L V Fn C R) (fn : Fn) :
    Nat → St L V Fn R → St L V Fn R → Except Nat (List (Fn × Ctx)) → Prop
  | stop {i s} : ((s.fut.callbacks.getD []).length ≤ i) → Scan P fn i s s (.ok [])
  | keep {i s s1 s2 f ctx kept} : (s.fut.callbacks.getD [])[i]? = some (f, ctx) → P.ne f fn s = (s1, .ok true) →
      Scan P fn (i + 1) s1 s2 (.ok kept) → Scan P fn i s s2 (.ok ((f, ctx) :: kept))
  | drop {i s s1 s2 f ctx kept} : (s.fut.callbacks.getD [])[i]? = some (f, ctx) → P.ne f fn s = (s1, .ok false) →
      Scan P fn (i + 1) s1 s2 (.ok kept) → Scan P fn i s s2 (.ok kept)
  | later {i s s1 s2 f ctx b e} : (s.fut.callbacks.getD [])[i]? = some (f, ctx) → P.ne f fn s = (s1, .ok b) →
      Scan P fn (i + 1) s1 s2 (.error e) → Scan P fn i s s2 (.error e)
  | raises {i s s1 f ctx e} : (s.fut.callbacks.getD [])[i]? = some (f, ctx) → P.ne f fn s = (s1, .error e) →
      Scan P fn i s s1 (.error e)

/-- **`remove_done_callback(fn)`**. For comparisons that change nothing (`b f` is the truth of
`f != fn`): the callbacks with a true `f != fn` stay, in their order and with their contexts, the
others go, all of them, and the result is how many went. For any comparisons: an exception goes on
and `_callbacks` is what the comparisons left; else the result is the length of the list after the
last comparison minus the number of those kept (so it is negative if a comparison emptied the
list), and if it is not 0, the list is now those kept, whatever the comparisons did to it. (`n` is
the fuel of the loop; comparisons that add callbacks for ever have no result.) -/
def RemoveSpec (F : Out L V Fn C R → Nat → Fn → St L V Fn R → St L V Fn R × Except Nat (Option Int)) : Prop :=
  ∀ (P : Out L V Fn C R) (s : St L V Fn R) (fn : Fn) (cbs : List (Fn × Ctx)), s.fut.callbacks = some cbs →
    (∀ (b : Fn → Bool) (n : Nat), cbs.length < n → (∀ c ∈ cbs, P.ne c.1 fn s = (s, .ok (b c.1))) →
      F P n fn s = ({ s with fut := { s.fut with callbacks := some (cbs.filter fun c => b c.1) } },
        .ok (some ((cbs.filter fun c => !b c.1).length : Int)))) ∧
    (∀ s' e, Scan P fn 0 s s' (.error e) → ∃ m, ∀ n, m ≤ n → F P n fn s = (s', .error e)) ∧
    (∀ s1 kept, Scan P fn 0 s s1 (.ok kept) → ∃ m, ∀ n, m ≤ n →
      let k : Int := ((s1.fut.callbacks.getD []).length : Int) - kept.length
      F P n fn s = (if k = 0 then s1 else { s1 with fut := { s1.fut with callbacks := some kept } }, .ok (some k)))

/-- The calls `call_soon(fn, self, context=ctx)` for the callbacks in their order, each in the state
that the one before left, up to the first that raises: those after it are not made. -/
inductive Calls (P : Out L V Fn C R) :
    List (Fn × Ctx) → St L V Fn R → St L V Fn R → Except Nat Unit → Prop
  | nil {s} : Calls P [] s s (.ok ())
  | cons {fn ctx cbs s s1 s2 r} : P.callSoon fn ctx s = (s1, .ok ()) → Calls P cbs s1 s2 r →
      Calls P ((fn, ctx) :: cbs) s s2 r
  | raises {fn ctx cbs s s1 e} : P.callSoon fn ctx s = (s1, .error e) → Calls P ((fn, ctx) :: cbs) s s1 (.error e)

/-- `InvalidStateError('<state>: <repr>')`; an exception of the repr goes on in its place. -/
def Refused {α : Type} (P : Out L V Fn C R) (s : St L V Fn R) (r : St L V Fn R × Except Nat α) : Prop :=
  (∀ s1 t, P.repr s = (s1, .ok t) → r = raised s1 "InvalidStateError" (s.fut.state.text ++ ": " ++ t)) ∧
  (∀ s1 e, P.repr s = (s1, .error e) → r = (s1, .error e))

/-- **`set_result(v)`**: refused if the future is done; else the result is `v` and the state FINISHED
before any callback is scheduled, `_callbacks` is empty then too, and the callbacks are scheduled in
their order, with their contexts. -/
def SetResultSpec (F : Out L V Fn C R → Option V → St L V Fn R → St L V Fn R × Except Nat Unit) : Prop :=
  ∀ (P : Out L V Fn C R) (s : St L V Fn R) (v : Option V) (cbs : List (Fn × Ctx)), s.fut.callbacks = some cbs →
    (s.fut.state ≠ .pending → Refused P s (F P v s)) ∧
    (s.fut.state = .pending →
      Calls P cbs { s with fut := { s.fut with result := v, state := .finished, callbacks := some [] } }
        (F P v s).1 (F P v s).2)

/-- The object that is stored for the exception object `e`: itself, or for a `StopIteration` a new
`RuntimeError` with it as cause and context. -/
def stored (s : St L V Fn R) (e : Nat) (x : Exn) : St L V Fn R × Nat :=
  if x.isStop then
    let text := "StopIteration interacts badly with generators and cannot be raised into a Future"
    let y : Exn := { cls := "RuntimeError", cause := some e, ctx := some e, suppress := true, args := [.inl text] }
    ({ s with exns := s.exns ++ [y] }, s.exns.length)
  else (s, e)

/-- From the state `s`, whose `_exception` is set: the traceback is stored, the state is FINISHED, `_callbacks` is empty, the callbacks are
scheduled, and only if all of them were the flag is set. -/
def Completes (P : Out L V Fn C R) (s : St L V Fn R) (tb : Option Nat) (cbs : List (Fn × Ctx)) (r : St L V Fn R × Except Nat Unit) : Prop :=
  ∃ s2 q, Calls P cbs { s with fut := { s.fut with state := .finished, excTb := tb, callbacks := some [] } } s2 q ∧
    (q = .ok () → r = ({ s2 with fut := { s2.fut with logTb := true } }, .ok ())) ∧
    (∀ e', q = .error e' → r = (s2, .error e'))

/-- The end of `set_exception`, for the object `o` in the state `s`. -/
def Stored (P : Out L V Fn C R) (s : St L V Fn R) (o : Obj) (r : St L V Fn R × Except Nat Unit) : Prop :=
  let set (s : St L V Fn R) (o : Option Obj) := { s with fut := { s.fut with exception := o } }
  (∀ e x cbs, o = .exn e → s.exns[e]? = some x → s.fut.callbacks = some cbs →
    let (s', n) := stored s e x
    Completes P (set s' (some (.exn n))) (if x.isStop then none else x.tb) cbs r) ∧
  (∀ x, o = .other x →
    (x.tb = none → r = raised (set s (some o)) "AttributeError" (x.noAttr "__traceback__")) ∧
    (∀ tb cbs, x.tb = some tb → s.fut.callbacks = some cbs → Completes P (set s (some o)) tb cbs r)) ∧
  (o = .none → r = raised (set s none) "AttributeError" "'NoneType' object has no attribute '__traceback__'")

/-- **`set_exception(a)`**: refused if the future is done. A class is called first, and its exception
goes on with nothing stored; the state is not looked at again after the call, so what the call
did to the future (even finished it) is overwritten. Then `Stored`: the exception object, or the
`RuntimeError` for a `StopIteration` (a subclass too), and its traceback are stored, the state is
FINISHED, the callbacks are scheduled in their order, and only if all of them were, the flag is set
that reports an exception which nobody asks for. Another object is stored too, and then its `__traceback__` is read: `None` and an object
without the attribute give `AttributeError` with the future still pending; one that has the attribute, such as
`SimpleNamespace(__traceback__=None)` or an exception class that the class call returned, finishes the future like an exception. -/
def SetExceptionSpec (F : Out L V Fn C R → EArg C → St L V Fn R → St L V Fn R × Except Nat Unit) : Prop :=
  ∀ (P : Out L V Fn C R) (s : St L V Fn R) (a : EArg C),
    (s.fut.state ≠ .pending → Refused P s (F P a s)) ∧
    (s.fut.state = .pending →
      (∀ o, a = .inst o → o.notClass → Stored P s o (F P a s)) ∧
      (∀ c, a = .cls c →
        (∀ s1 e, P.make c s = (s1, .error e) → F P a s = (s1, .error e)) ∧
        (∀ s1 o, P.make c s = (s1, .ok o) → Stored P s1 o (F P a s))))

/-- How `e` leaves a generator in the state `s`: as it is; but a `StopIteration` as a new
`RuntimeError` with it as cause and context. -/
def Leaves {α : Type} (s : St L V Fn R) (e : Nat) (r : St L V Fn R × Except Nat α) : Prop :=
  (((s.exns[e]?).map (·.isStop)).getD false = false → r = (s, .error e)) ∧
  (((s.exns[e]?).map (·.isStop)).getD false = true →
    let y : Exn := { cls := "RuntimeError", args := [.inl "generator raised StopIteration"], cause := some e,
                     ctx := some e, suppress := true }
    r = ({ s with exns := s.exns ++ [y] }, .error s.exns.length))

/-- **`await fut`**: a pending future sets `_asyncio_future_blocking` and yields itself; one that is
done yields nothing and is `result()`. After the `yield`: an exception that is thrown in goes on
with nothing changed; a future that is still pending gives `RuntimeError`; else it is `result()`.
An exception goes on as it leaves a generator. -/
def AwaitSpec (start : St L V Fn R → St L V Fn R × Except Nat (Step V))
    (resume : Option Nat → St L V Fn R → St L V Fn R × Except Nat (Step V)) : Prop :=
  ∀ (s : St L V Fn R),
    let isResult (r : St L V Fn R × Except Nat (Step V)) : Prop :=
      (∀ s' v, result s = (s', .ok v) → r = (s', .ok (.done v))) ∧ (∀ s' e, result s = (s', .error e) → Leaves s' e r)
    (s.fut.state = .pending → start s = ({ s with fut := { s.fut with blocking := true } }, .ok .yieldSelf)) ∧
    (s.fut.state ≠ .pending → isResult (start s)) ∧
    (∀ e, Leaves s e (resume (some e) s)) ∧
    (s.fut.state = .pending → resume none s = raised s "RuntimeError" "await wasn't used with future") ∧
    (s.fut.state ≠ .pending → isResult (resume none s))

end

section
variable {L V Fn C R : Type}

/-! ## Proofs -/

@[simp] theorem pure_run {σ α : Type} (a : α) (s : σ) : (pure a : M σ α) s = (s, .ok a) := rfl
theorem bind_run {σ α β : Type} (m : M σ α) (k : α → M σ β) (s : σ) : (m >>= k) s =
    match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e) := rfl
@[simp] theorem get_run (s : St L V Fn R) : get s = (s, .ok s) := rfl
@[simp] theorem modFut_run (f : Fut L V Fn → Fut L V Fn) (s : St L V Fn R) :
    modFut f s = ({ s with fut := f s.fut }, .ok ()) := rfl
@[simp] theorem new_run (e : Exn) (s : St L V Fn R) : new e s = ({ s with exns := s.exns ++ [e] }, .ok s.exns.length) := rfl
@[simp] theorem modExn_run (i : Nat) (f : Exn → Exn) (s : St L V Fn R) :
    modExn i f s = ({ s with exns := s.exns.modify i f }, .ok ()) := rfl
@[simp] theorem raise_run {α : Type} (i : Nat) (s : St L V Fn R) : (raise i : F L V Fn R α) s = (s, .error i) := rfl
@[simp] theorem raiseNew_run {α : Type} (c t : String) (s : St L V Fn R) :
    (raiseNew c t : F L V Fn R α) s = raised s c t := rfl

theorem init_spec : InitSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) init := by
  intro P s loop
  refine ⟨fun h => ?_, fun h => ⟨fun l hl => ?_, fun hl => ⟨fun s1 e he => ?_, fun s1 l he => ?_⟩⟩⟩
  · simp only [init, bind_run, get_run, h, ite_true, raiseNew_run, raised]
  · subst hl
    refine ⟨fun s3 hd => ?_, fun s3 hd => ?_, fun s3 e hd => ?_⟩ <;>
      simp [init, bind_run, h, hd]
  · subst hl; simp [init, bind_run, h, he]
  · subst hl
    refine ⟨fun s3 hd => ?_, fun s3 hd => ?_, fun s3 e hd => ?_⟩ <;>
      simp [init, bind_run, h, he, hd]

theorem result_spec : ResultSpec (L := L) (V := V) (Fn := Fn) (R := R) result := by
  intro s
  refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨fun h2 => ?_, fun e h2 => ?_, fun x h2 => ?_⟩⟩
  · unfold Cancelled
    cases hc : s.fut.cancelledExc with
    | some e => simp [result, makeCancelled, bind_run, h, hc]
    | none => cases hm : s.fut.cancelMsg <;> simp [result, makeCancelled, bind_run, h, hc, hm]
  · simp [result, bind_run, h, raised]
  · simp [result, bind_run, h, h2]
  · simp [result, bind_run, h, h2]
  · simp [result, bind_run, h, h2, raised]

theorem addDone_spec : AddSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) addDone := by
  intro P s fn ctx
  refine ⟨fun h hl => ?_, fun h hl => ?_, fun h cbs hc => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · have : s.fut.loop ≠ none := by intro hx; rw [hx] at hl; cases hl
    simp [addDone, bind_run, h, this]
  · simp [addDone, bind_run, h, hl, raised]
  · subst h2; simp [addDone, bind_run, h, hc]
  · simp [addDone, bind_run, h, hc, h2]

theorem callAll_calls (P : Out L V Fn C R) : ∀ (cbs : List (Fn × Ctx)) (s : St L V Fn R),
    Calls P cbs s (callAll P cbs s).1 (callAll P cbs s).2
  | [], _ => .nil
  | (fn, ctx) :: cbs, s => by
    unfold callAll
    rw [bind_run]
    cases h : P.callSoon fn ctx s with
    | mk s1 r => cases r with
      | ok u => exact .cons h (callAll_calls P cbs s1)
      | error e => exact .raises h

theorem calls_run {P : Out L V Fn C R} {cbs : List (Fn × Ctx)} {s s' : St L V Fn R} {r : Except Nat Unit}
    (h : Calls P cbs s s' r) : callAll P cbs s = (s', r) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp only [callAll, bind_run, h1]; exact ih
  | raises h1 => simp only [callAll, bind_run, h1]

theorem schedule_run (P : Out L V Fn C R) (s : St L V Fn R) (cbs : List (Fn × Ctx)) (h : s.fut.callbacks = some cbs) :
    schedule P s = callAll P cbs { s with fut := { s.fut with callbacks := some [] } } := by
  cases cbs with
  | nil =>
    simp only [schedule, bind_run, get_run, h, pure_run, callAll]
    rw [← h]
  | cons c cs => simp only [schedule, bind_run, get_run, h, modFut_run]

theorem raiseState_refused {α : Type} (P : Out L V Fn C R) (s : St L V Fn R) :
    Refused P s ((raiseState P : F L V Fn R α) s) := by
  refine ⟨fun s1 t h => ?_, fun s1 e h => ?_⟩ <;> simp [raiseState, bind_run, h]

theorem bind_error {σ α β : Type} (m : M σ α) (k : α → M σ β) (s : σ) (h : ∀ s' a, m s ≠ (s', .ok a)) :
    (m >>= k) s = match m s with
      | (s', .ok _) => (s', .error 0)
      | (s', .error e) => (s', .error e) := by
  rw [bind_run]
  cases hm : m s with
  | mk s' r => cases r with
    | ok a => exact absurd hm (h s' a)
    | error e => rfl

theorem raiseState_ne {α : Type} (P : Out L V Fn C R) (s s' : St L V Fn R) (a : α) :
    (raiseState P : F L V Fn R α) s ≠ (s', .ok a) := by
  simp only [raiseState, bind_run, get_run]
  cases P.repr s with
  | mk s1 r => cases r <;> simp [raised]

theorem setResult_spec : SetResultSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) setResult := by
  intro P s v cbs hc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := raiseState_refused (α := Unit) P s
    refine ⟨fun s1 t hr => ?_, fun s1 e hr => ?_⟩
    · have := a s1 t hr
      simp only [setResult, bind_run, get_run, h, ne_eq, not_false_eq_true, ite_true, this, raised]
    · have := b s1 e hr
      simp only [setResult, bind_run, get_run, h, ne_eq, not_false_eq_true, ite_true, this]
  · have e : setResult P v s = callAll P cbs
        { s with fut := { s.fut with result := v, state := .finished, callbacks := some [] } } := by
      simp only [setResult, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run, modFut_run]
      rw [schedule_run P _ cbs (by exact hc)]
    rw [e]; exact callAll_calls P cbs _

/-- What follows the class call in `set_exception`. -/
def finish (P : Out L V Fn C R) (o : Obj) : F L V Fn R Unit := do
  let o ← noStop o
  modFut fun f => { f with exception := o.slot }
  match o with
  | .none => raiseNew "AttributeError" "'NoneType' object has no attribute '__traceback__'"
  | .other x =>
    match x.tb with
    | none => raiseNew "AttributeError" (x.noAttr "__traceback__")
    | some tb => complete P tb
  | .exn e => do
    let tb := ((← get).exns[e]?.map (·.tb)).getD none
    complete P tb

theorem modify_last {α : Type} (l : List α) (a : α) (f : α → α) : (l ++ [a]).modify l.length f = l ++ [f a] := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [List.modify_succ_cons] using ih

theorem noStop_run (s : St L V Fn R) (e : Nat) (x : Exn) (hx : s.exns[e]? = some x) :
    noStop (.exn e) s = ((stored s e x).1, .ok (.exn (stored s e x).2)) := by
  unfold stored
  by_cases hs : x.isStop = true
  · simp only [noStop, bind_run, get_run, hx, Option.map_some, Option.getD_some, hs, ite_true, new_run,
      modExn_run, pure_run, modify_last]
  · simp only [noStop, bind_run, get_run, hx, Option.map_some, Option.getD_some, hs, Bool.false_eq_true, ite_false,
      pure_run]

theorem stored_tb (s : St L V Fn R) (e : Nat) (x : Exn) (hx : s.exns[e]? = some x) :
    ((stored s e x).1.exns[(stored s e x).2]?.map (·.tb)).getD none = if x.isStop then none else x.tb := by
  unfold stored
  by_cases hs : x.isStop = true
  · simp [hs]
  · simp [hs, hx]

theorem stored_cbs (s : St L V Fn R) (e : Nat) (x : Exn) : (stored s e x).1.fut = s.fut := by
  unfold stored; split <;> rfl

theorem complete_completes (P : Out L V Fn C R) (s : St L V Fn R) (tb : Option Nat) (cbs : List (Fn × Ctx))
    (hc : s.fut.callbacks = some cbs) : Completes P s tb cbs (complete P tb s) := by
  have key : complete P tb s = (callAll P cbs { s with fut := { s.fut with state := .finished, excTb := tb, callbacks := some [] } }
      |> fun r => match r with
        | (s2, .ok _) => ({ s2 with fut := { s2.fut with logTb := true } }, .ok ())
        | (s2, .error e) => (s2, .error e)) := by
    simp only [complete, bind_run, modFut_run]
    rw [schedule_run P _ cbs (by exact hc)]
    dsimp only
    generalize callAll P cbs _ = G
    rcases G with ⟨_, _ | _⟩ <;> rfl
  rw [key]
  refine ⟨_, _, callAll_calls P cbs _, fun hq => ?_, fun e' hq => ?_⟩ <;>
  · generalize callAll P cbs _ = G at hq ⊢
    rcases G with ⟨g1, g2⟩
    simp only at hq; subst hq; rfl

theorem finish_stored (P : Out L V Fn C R) (s : St L V Fn R) (o : Obj) : Stored P s o (finish P o s) := by
  refine ⟨fun e x cbs ho hx hc => ?_, fun x ho => ⟨fun ht => ?_, fun tb cbs ht hc => ?_⟩, fun ho => ?_⟩
  · subst ho
    have h1 := noStop_run s e x hx
    have h2 := stored_tb s e x hx
    have h3 := stored_cbs s e x
    generalize stored s e x = q at *
    rcases q with ⟨s', n⟩
    dsimp only at h1 h2 h3 ⊢
    have key : finish P (.exn e) s = complete P (if x.isStop then none else x.tb)
        { s' with fut := { s'.fut with exception := some (.exn n) } } := by
      simp only [finish, bind_run, h1, modFut_run, get_run, h2, Obj.slot]
    rw [key]
    exact complete_completes P _ _ cbs (by show s'.fut.callbacks = _; rw [h3]; exact hc)
  · subst ho
    simp [finish, noStop, bind_run, Obj.slot, ht]
  · subst ho
    have key : finish P (.other x) s = complete P tb { s with fut := { s.fut with exception := some (.other x) } } := by
      simp [finish, noStop, bind_run, Obj.slot, ht]
    rw [key]
    exact complete_completes P _ _ cbs hc
  · subst ho
    simp [finish, noStop, bind_run, Obj.slot]

theorem setException_spec : SetExceptionSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) setException := by
  intro P s a
  refine ⟨fun h => ?_, fun h => ⟨fun o ha _ => ?_, fun c ha => ⟨fun s1 e hm => ?_, fun s1 o hm => ?_⟩⟩⟩
  · obtain ⟨p, q⟩ := raiseState_refused (α := Unit) P s
    refine ⟨fun s1 t hr => ?_, fun s1 e hr => ?_⟩
    · have := p s1 t hr
      simp only [setException, bind_run, get_run, h, ne_eq, not_false_eq_true, ite_true, this, raised]
    · have := q s1 e hr
      simp only [setException, bind_run, get_run, h, ne_eq, not_false_eq_true, ite_true, this]
  · subst ha
    have e : setException P (.inst o) s = finish P o s := by
      simp only [setException, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run]; rfl
    rw [e]; exact finish_stored P s o
  · subst ha
    simp only [setException, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run, hm]
  · subst ha
    have e : setException P (.cls c) s = finish P o s1 := by
      simp only [setException, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, pure_run, hm]; rfl
    rw [e]; exact finish_stored P s1 o

theorem leaveGen_error {α : Type} (m : F L V Fn R α) (s s' : St L V Fn R) (e : Nat) (h : m s = (s', .error e)) :
    Leaves s' e (leaveGen m s) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · simp only [leaveGen, h, hs, Bool.false_eq_true, ite_false]
  · simp only [leaveGen, h, hs, ite_true, bind_run, new_run, modExn_run, raise_run, modify_last]

theorem leaveGen_ok {α : Type} (m : F L V Fn R α) (s s' : St L V Fn R) (a : α) (h : m s = (s', .ok a)) :
    leaveGen m s = (s', .ok a) := by simp only [leaveGen, h]

theorem await_spec : AwaitSpec (L := L) (V := V) (Fn := Fn) (R := R) awaitStart awaitResume := by
  intro s
  refine ⟨fun h => ?_, fun h => ⟨fun s' v hr => ?_, fun s' e hr => ?_⟩, fun e => ?_, fun h => ?_,
    fun h => ⟨fun s' v hr => ?_, fun s' e hr => ?_⟩⟩
  · exact leaveGen_ok _ _ _ _ (by simp only [bind_run, get_run, h, ite_true, modFut_run, pure_run])
  · exact leaveGen_ok _ _ _ _ (by simp only [bind_run, get_run, h, ite_false, pure_run, hr])
  · exact leaveGen_error _ _ _ _ (by simp only [bind_run, get_run, h, ite_false, pure_run, hr])
  · exact leaveGen_error _ _ _ _ rfl
  · refine (leaveGen_error _ _ _ _ (by simp only [bind_run, get_run, h, ite_true, raiseNew_run, raised])).1 ?_
    simp
  · exact leaveGen_ok _ _ _ _ (by simp only [bind_run, get_run, h, ite_false, pure_run, hr])
  · exact leaveGen_error _ _ _ _ (by simp only [bind_run, get_run, h, ite_false, pure_run, hr])

theorem scan_of (P : Out L V Fn C R) (fn : Fn) {i : Nat} {s s' : St L V Fn R} {r : Except Nat (List (Fn × Ctx))}
    (h : Scan P fn i s s' r) : ∃ m, ∀ n, m ≤ n → ∀ acc,
      scan P fn n i acc s = (s', r.map fun kept => some (acc ++ kept)) := by
  induction h with
  | stop h =>
    refine ⟨1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [scan, bind_run, get_run, List.getElem?_eq_none h, pure_run, Except.map, List.append_nil]
  | keep h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2, ite_true]
    rw [ih n (by omega)]; simp [Except.map]
  | drop h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2, Bool.false_eq_true, ite_false]
    rw [ih n (by omega)]
  | @later i s s1 s2 f ctx b e h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2]
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> rw [ih n (by omega)] <;> rfl
  | raises h1 h2 =>
    refine ⟨1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [scan, bind_run, get_run, h1, h2, Except.map]

theorem removeDone_scan (P : Out L V Fn C R) (s : St L V Fn R) (fn : Fn) (cbs : List (Fn × Ctx))
    (hc : s.fut.callbacks = some cbs) (n : Nat) (s1 : St L V Fn R) (kept : List (Fn × Ctx))
    (h : scan P fn n 0 [] s = (s1, .ok (some kept))) :
    let k : Int := ((s1.fut.callbacks.getD []).length : Int) - kept.length
    removeDone P n fn s = (if k = 0 then s1 else { s1 with fut := { s1.fut with callbacks := some kept } }, .ok (some k)) := by
  intro k
  simp only [removeDone, bind_run, get_run, hc, Option.isNone_some, Bool.false_eq_true, ite_false, pure_run, h]
  by_cases hk : k = 0
  · rw [if_pos hk, if_neg (by exact fun c => c hk)]; rfl
  · rw [if_neg hk, if_pos (by exact hk)]; rfl

theorem scan_quiet (P : Out L V Fn C R) (fn : Fn) (b : Fn → Bool) (s : St L V Fn R) (cbs : List (Fn × Ctx))
    (hc : s.fut.callbacks = some cbs) (hq : ∀ c ∈ cbs, P.ne c.1 fn s = (s, .ok (b c.1))) :
    ∀ (n i : Nat) (acc : List (Fn × Ctx)), cbs.length < n + i → i ≤ cbs.length →
      scan P fn n i acc s = (s, .ok (some (acc ++ (cbs.drop i).filter fun c => b c.1)))
  | 0, i, _, h, h2 => by omega
  | n + 1, i, acc, h, h2 => by
    by_cases hi : i < cbs.length
    · have hg : (s.fut.callbacks.getD [])[i]? = some cbs[i] := by rw [hc]; simp [hi]
      have ih := fun acc => scan_quiet P fn b s cbs hc hq n (i + 1) acc (by omega) hi
      have h1 := hq cbs[i] (List.getElem_mem hi)
      rw [List.drop_eq_getElem_cons hi]
      generalize cbs[i] = c at *
      rcases c with ⟨f, ctx⟩
      simp only at h1
      simp only [scan, bind_run, get_run, hg, h1]
      cases hb : b f with
      | true => simp only [ite_true]; rw [ih]; simp [hb]
      | false => simp only [Bool.false_eq_true, ite_false]; rw [ih]; simp [hb]
    · have hg : (s.fut.callbacks.getD [])[i]? = none := by rw [hc]; simp; omega
      simp only [scan, bind_run, get_run, hg, pure_run]
      rw [List.drop_eq_nil_of_le (by omega)]; simp

theorem removeDone_spec : RemoveSpec (L := L) (V := V) (Fn := Fn) (C := C) (R := R) removeDone := by
  intro P s fn cbs hc
  refine ⟨fun b n hn hq => ?_, fun s' e h => ?_, fun s1 kept h => ?_⟩
  · have h1 := scan_quiet P fn b s cbs hc hq n 0 [] (by omega) (Nat.zero_le _)
    rw [List.drop_zero, List.nil_append] at h1
    have h2 := removeDone_scan P s fn cbs hc n s _ h1
    dsimp only at h2
    rw [h2, hc, Option.getD_some]
    have hl : ∀ l : List (Fn × Ctx), l.length =
        (l.filter fun c => b c.1).length + (l.filter fun c => !b c.1).length := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih => cases hb : b c.1 <;> simp [hb, ih] <;> omega
    have hk : (cbs.length : Int) - (cbs.filter fun c => b c.1).length = (cbs.filter fun c => !b c.1).length := by
      have := hl cbs; omega
    rw [hk]
    by_cases h0 : ((cbs.filter fun c => !b c.1).length : Int) = 0
    · rw [if_pos h0]
      have : cbs.filter (fun c => b c.1) = cbs := by
        rw [List.filter_eq_self]
        have h3 : cbs.filter (fun c => !b c.1) = [] := List.eq_nil_of_length_eq_zero (by omega)
        intro c hm
        have := List.filter_eq_nil_iff.1 h3 c hm
        simpa using this
      rw [this, ← hc]
    · rw [if_neg h0]
  · obtain ⟨m, hm⟩ := scan_of P fn h
    refine ⟨m, fun n hn => ?_⟩
    simp only [removeDone, bind_run, get_run, hc, Option.isNone_some, Bool.false_eq_true, ite_false, pure_run,
      hm n hn []]
    rfl
  · obtain ⟨m, hm⟩ := scan_of P fn h
    refine ⟨m, fun n hn => ?_⟩
    exact removeDone_scan P s fn cbs hc n s1 kept (hm n hn [])

/-! ## A future that is done stays as it is -/

/-- `cancel(msg)` (`:156-169`). -/
def cancel (P : Out L V Fn C R) (msg : Option (String ⊕ Nat)) : F L V Fn R Bool := do
  modFut fun f => { f with logTb := false }
  if (← get).fut.state ≠ .pending then return false
  modFut fun f => { f with state := .cancelled }
  modFut fun f => { f with cancelMsg := msg }
  schedule P
  return true

/-- A call of a method. -/
inductive Call (V Fn C : Type) where
  | setResult (v : Option V)
  | setException (a : EArg C)
  | cancel (msg : Option (String ⊕ Nat))
  | result
  | add (fn : Fn) (ctx : Ctx)
  | remove (n : Nat) (fn : Fn)
  | awaitStart
  | awaitResume (exc : Option Nat)

/-- The state after a call; its result and its exception are left out. -/
def Call.run (P : Out L V Fn C R) : Call V Fn C → St L V Fn R → St L V Fn R
  | .setResult v, s => (Val.setResult P v s).1
  | .setException a, s => (Val.setException P a s).1
  | .cancel m, s => (Val.cancel P m s).1
  | .result, s => (Val.result s).1
  | .add fn ctx, s => (addDone P fn ctx s).1
  | .remove n fn, s => (removeDone P n fn s).1
  | .awaitStart, s => (Val.awaitStart s).1
  | .awaitResume e, s => (Val.awaitResume e s).1

/-- What `result()` and `exception()` tell: the state, the result, the exception object. -/
def outcome (s : St L V Fn R) : Status × Option V × Option Obj := (s.fut.state, s.fut.result, s.fut.exception)

/-- What is called from the methods does not itself change the outcome. -/
def Tame (P : Out L V Fn C R) : Prop :=
  (∀ fn ctx s, outcome (P.callSoon fn ctx s).1 = outcome s) ∧
  (∀ f fn s, outcome (P.ne f fn s).1 = outcome s) ∧
  (∀ s, outcome (P.repr s).1 = outcome s)

/-- **A future that is done never changes**: after any list of calls of its methods, whether they
return or raise, its state, its result and its exception object are the same. (With calls that
re-enter it is false: asynciofut-py-outcome-final.) -/
def DoneStays (run : Out L V Fn C R → Call V Fn C → St L V Fn R → St L V Fn R) : Prop :=
  ∀ (P : Out L V Fn C R), Tame P → ∀ (cs : List (Call V Fn C)) (s : St L V Fn R), s.fut.state ≠ .pending →
    outcome (cs.foldl (fun s c => run P c s) s) = outcome s

theorem raiseState_outcome {α : Type} (P : Out L V Fn C R) (h : Tame P) (s : St L V Fn R) :
    outcome ((raiseState P : F L V Fn R α) s).1 = outcome s := by
  simp only [raiseState, bind_run, get_run]
  have := h.2.2 s
  cases hr : P.repr s with
  | mk s1 r => rw [hr] at this; cases r <;> exact this

theorem scan_outcome (P : Out L V Fn C R) (h : Tame P) (fn : Fn) : ∀ (n i : Nat) (acc : List (Fn × Ctx)) (s : St L V Fn R),
    outcome (scan P fn n i acc s).1 = outcome s
  | 0, _, _, _ => rfl
  | n + 1, i, acc, s => by
    simp only [scan, bind_run, get_run]
    cases hg : (s.fut.callbacks.getD [])[i]? with
    | none => rfl
    | some c =>
      rcases c with ⟨f, ctx⟩
      have := h.2.1 f fn s
      dsimp only
      rw [bind_run]
      cases hr : P.ne f fn s with
      | mk s1 r =>
        rw [hr] at this
        cases r with
        | error e => exact this
        | ok b => cases b <;> exact (scan_outcome P h fn n _ _ s1).trans this

theorem result_outcome (s : St L V Fn R) : outcome (result s).1 = outcome s := by
  cases hs : s.fut.state with
  | pending => rw [(result_spec s).2.1 hs]; rfl
  | cancelled =>
    have := (result_spec s).1 hs
    unfold Cancelled at this
    split at this <;> rw [this] <;> rfl
  | finished =>
    obtain ⟨a, b, c⟩ := (result_spec s).2.2 hs
    cases he : s.fut.exception with
    | none => rw [a he]; rfl
    | some o => cases o with
      | none => simp [result, bind_run, hs, he, outcome]
      | exn e => rw [b e he]; rfl
      | other tn => rw [c tn he]; rfl

theorem leaves_outcome {α : Type} (s : St L V Fn R) (e : Nat) (r : St L V Fn R × Except Nat α) (h : Leaves s e r) :
    outcome r.1 = outcome s := by
  cases hb : ((s.exns[e]?).map (·.isStop)).getD false with
  | true => rw [h.2 hb]; rfl
  | false => rw [h.1 hb]

theorem awaitEnd_outcome (s : St L V Fn R) (r : St L V Fn R × Except Nat (Step V))
    (h : (∀ s' v, result s = (s', .ok v) → r = (s', .ok (.done v))) ∧
      (∀ s' e, result s = (s', .error e) → Leaves s' e r)) : outcome r.1 = outcome s := by
  have := result_outcome s
  cases hr : result s with
  | mk s' q =>
    rw [hr] at this
    cases q with
    | ok v => rw [h.1 s' v hr]; exact this
    | error e => exact (leaves_outcome s' e r (h.2 s' e hr)).trans this

theorem call_outcome (P : Out L V Fn C R) (h : Tame P) (c : Call V Fn C) (s : St L V Fn R)
    (hs : s.fut.state ≠ .pending) : outcome (c.run P s) = outcome s := by
  cases c with
  | setResult v =>
    have := raiseState_outcome (α := Unit) P h s
    simp only [Call.run, setResult, bind_run, get_run, hs, ne_eq, not_false_eq_true, ite_true]
    cases hr : (raiseState P : F L V Fn R Unit) s with
    | mk s1 r => cases r with
      | ok u => exact absurd hr (raiseState_ne P s s1 u)
      | error e => rw [hr] at this; exact this
  | setException a =>
    have := raiseState_outcome (α := Unit) P h s
    simp only [Call.run, setException, bind_run, get_run, hs, ne_eq, not_false_eq_true, ite_true]
    cases hr : (raiseState P : F L V Fn R Unit) s with
    | mk s1 r => cases r with
      | ok u => exact absurd hr (raiseState_ne P s s1 u)
      | error e => rw [hr] at this; exact this
  | cancel m =>
    simp only [Call.run, cancel, bind_run, get_run, modFut_run, hs, ne_eq, not_false_eq_true, ite_true, pure_run]; rfl
  | result => exact result_outcome s
  | add fn ctx =>
    cases hl : s.fut.loop with
    | none => simp only [Call.run, (addDone_spec P s fn ctx).2.1 hs hl]; rfl
    | some l => simp only [Call.run, (addDone_spec P s fn ctx).1 hs (by rw [hl]; rfl)]; exact h.1 fn ctx s
  | remove n fn =>
    have h1 := scan_outcome P h fn n 0 [] s
    simp only [Call.run, removeDone, bind_run, get_run]
    cases hc : s.fut.callbacks with
    | none => rfl
    | some cbs =>
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, bind_run]
      cases hr : scan P fn n 0 [] s with
      | mk s1 r =>
        rw [hr] at h1
        cases r with
        | error e => exact h1
        | ok o => cases o with
          | none => exact h1
          | some kept =>
            simp only [bind_run, get_run]
            split <;> exact h1
  | awaitStart => exact awaitEnd_outcome s _ ((await_spec s).2.1 hs)
  | awaitResume e =>
    cases e with
    | some e => exact leaves_outcome s e _ ((await_spec s).2.2.1 e)
    | none => exact awaitEnd_outcome s _ ((await_spec s).2.2.2.2 hs)

theorem doneStays : DoneStays (L := L) (V := V) (Fn := Fn) (C := C) (R := R) Call.run := by
  intro P h cs
  induction cs with
  | nil => intro s _; rfl
  | cons c cs ih =>
    intro s hs
    have h1 := call_outcome P h c s hs
    rw [List.foldl_cons, ih _ (by rw [show (c.run P s).fut.state = s.fut.state from congrArg (·.1) h1]; exact hs)]
    exact h1

end

end PyLean.AsyncioFut.Val
