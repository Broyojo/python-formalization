import PyLean.AsyncioFut.TaskG4Model

/-!
# `tasks.py` group 6 (CPython 3.15.2): `wait_for`, with `timeouts.Timeout`

`wait_for(fut, timeout)` (`tasks.py:449-495`) and the parts of `Lib/asyncio/timeouts.py` its
`async with timeouts.timeout(timeout)` runs: `timeout()` (`timeouts.py:144-161`), `Timeout.__init__`
(`:32-43`), `reschedule` (`:49-70`), `__aenter__` (`:84-94`), `__aexit__` (`:96-124`),
`_on_timeout` (`:126-131`) and `_insert_timeout_error` (`:133-141`), over the world of
`HModel.lean` and the frame model of `TaskG3Model.lean` (a body is a piece from the first line to
the first suspension, `…Start`, and one from each suspension point, `…Resume`).

**`Timeout` objects** are `V.tmo n`, attributes `CW.tos n` (`TO`), read again at every use (user
code reached from a method, e.g. `task.cancelling()` or `handler.cancel()`, may change them through
the bound method `_on_timeout` the loop holds). Methods are looked up on the class `Timeout`
(classes by identity: no user subclass, no monkey-patched class attribute); `timeouts.tasks.
current_task` is `Env.cur`, `events.get_running_loop` the C function (`getRunningLoop`).

**`async with`** (`LOAD_SPECIAL __aexit__`, `LOAD_SPECIAL __aenter__`, `CALL`, `GET_AWAITABLE`,
`SEND`; on leaving, `__aexit__(None, None, None)` and on an exception `e`
`__aexit__(type(e), e, e.__traceback__)` from `WITH_EXCEPT_START`, `Python/bytecodes.c`): the
special-method lookups on the class `Timeout` run no user code. `__aenter__` and `__aexit__` are
coroutines with no `await`: awaiting the coroutine object each call makes runs its whole body at
once, and its `StopIteration` value is the result; the model runs the bodies directly (scope: those
two coroutine objects are reachable by no user code). `__aexit__` always returns `None` (or
raises), whose truth is false, so the `with` never suppresses: an exception `e` is re-raised after
`__aexit__` returns.

**Arithmetic.** `loop.time() + delay` (`addV`) and `a <= b` (`leV`) are computed for the builtin
pairs whose result needs no user code (`float`/`float`, `float`/`int`, `float`/`bool`, `int`/`int`
for `+`; `int`/`int`, `float`/`float` for `<=`); every other pair goes through the whole binary or
rich-comparison protocol, `Meth.plus` / `Meth.le` (where a pair of builtins the model does not add
itself is an `Ops` instance like any other).

**Exceptions.** `raise TimeoutError from x` makes a new `TimeoutError()` with `__cause__` `x`
and, raised inside the handler of `x` (`except CancelledError as exc`, and `WITH_EXCEPT_START`,
which pushes the `with`'s exception as the one being handled), `__context__` `x` (`ExcR.ctx`;
`__suppress_context__` is true whenever `__cause__` is set). `isinstance(e, CancelledError)` /
`issubclass(type(e), CancelledError)` is `e`'s class being `asyncio.CancelledError` (no modelled
class derives from it); no modelled class is an `ExceptionGroup`.
-/

namespace PyLean.AsyncioFut.H

open PyLean.Binary64

def getTO (n : Nat) : M TO := fun w => (w, .ok (w.tos n))
def modTO (n : Nat) (g : TO → TO) : M Unit :=
  fun w => ({ w with tos := upd w.tos n (g (w.tos n)) }, .ok ())

/-- `Timeout(when)` (`timeouts.py:32-43`): a new object, `_state = _State.CREATED`,
`_timeout_handler = None`, `_task = None`, `_when = when`. -/
def newTO (when : V) : M Nat := fun w =>
  ({ w with tos := upd w.tos w.ntos { when := when }, ntos := w.ntos + 1 }, .ok w.ntos)

/-- `isinstance(e, asyncio.CancelledError)` in world `w`. -/
def isCancelledIn (w : CW) : V → Bool
  | .exc j => (w.ex j).cls = .cancelled
  | _ => false

/-- `e.__context__` (`none` for a value that is not an exception object). -/
def ctxOf (w : CW) : V → V
  | .exc j => (w.ex j).ctx
  | _ => .none

/-- `e.__context__ = c`. -/
def setCtx (e c : V) : M Unit :=
  match e with
  | .exc j => modW fun w => { w with ex := upd w.ex j { w.ex j with ctx := c } }
  | _ => pure ()

/-- An upper bound on the steps of `_insert_timeout_error`'s walk (a `__context__` chain that an
assignment made cyclic never ends in CPython; the model then exhausts its fuel). -/
def ctxFuel : Nat := 100000

/-- **`Timeout._insert_timeout_error(exc_val)`** (`timeouts.py:133-141`): walk the `__context__`
chain from `exc_val`; at the first link whose `__context__` is a `CancelledError` `c`, a new
`TimeoutError()` `te` gets `__context__ = __cause__ = c` and becomes that link's `__context__`,
and the walk stops; a link whose `__context__` is `None` ends it. -/
def insertTE : Nat → V → M Unit
  | 0, _ => fuel
  | k + 1, e => do
    let w ← getW
    if ctxOf w e = .none then pure ()
    else if isCancelledIn w (ctxOf w e) then do
      let c := ctxOf w e
      let te ← newExc { cls := .timeoutE, ctx := c, cause := c }
      setCtx e te
    else insertTE k (ctxOf w e)

/-- `raise TimeoutError from x` inside the handler of `x`. -/
def raiseTimeoutFrom {α} (x : V) : M α := do
  raise (← newExc { cls := .timeoutE, cause := x, ctx := x })

section
variable (P : Ops)

/-- `a + b` (`PyNumber_Add`): exact for `float + float`, `float + int` (`PyLong_AsDouble`, whose
`OverflowError` propagates), `float + bool` and `int + int`; the whole protocol of the operands'
classes otherwise (`Meth.plus`). -/
def addV (a b : V) : M V :=
  match a, b with
  | .flt x, .flt y => pure (.flt (x.add y))
  | .flt x, .int k => do pure (.flt (x.add (← pyR (PyLong_AsDouble k))))
  | .flt x, .bool c => pure (.flt (x.add (F64.ofInt (if c then 1 else 0))))
  | .int j, .int k => pure (.int (j + k))
  | a, b => P.meth a .plus [b]

/-- `a <= b` (`PyObject_RichCompare(a, b, Py_LE)`), the result an object: exact for `int`/`int`
and `float`/`float` (IEEE: a NaN is not `<=` anything); the whole protocol otherwise
(`Meth.le`). -/
def leV (a b : V) : M V :=
  match a, b with
  | .int j, .int k => pure (.bool (decide (j ≤ k)))
  | .flt x, .flt y => pure (.bool (x.le y))
  | a, b => P.meth a .le [b]

/-- **`timeouts.timeout(delay)`** (`timeouts.py:144-161`): `events.get_running_loop()`, then
`Timeout(loop.time() + delay if delay is not None else None)`. -/
def toNew (delay : V) : M Nat := do
  let loop ← getRunningLoop
  let when ← if delay ≠ .none then do addV P (← P.meth loop .time []) delay else pure .none
  newTO when

/-- **`Timeout.reschedule(when)`** (`timeouts.py:49-70`) of `Timeout` `n`: a state other than
`ENTERED` raises `RuntimeError('Timeout has not been entered')` for `CREATED`, else
`RuntimeError('Cannot change state of <state.value> Timeout')`; then `_when = when`; the current
handler (when not `None`) is cancelled; `when is None` clears the handler; otherwise
`events.get_running_loop()`, and `when <= loop.time()` (its truth) chooses
`loop.call_soon(self._on_timeout)` or `loop.call_at(when, self._on_timeout)`, whose result becomes
the handler. Returns `None`. -/
def toReschedule (n : Nat) (when : V) : M V := do
  if (← getTO n).st ≠ .entered then do
    if (← getTO n).st = .created then raiseNew .runtime "Timeout has not been entered"
    else raiseNew .runtime s!"Cannot change state of {(← getTO n).st.value} Timeout"
  else do
    modTO n fun t => { t with when := when }
    if (← getTO n).handler ≠ .none then do
      let _ ← P.meth (← getTO n).handler .cancel []
      pure ()
    else pure ()
    if when = .none then do
      modTO n fun t => { t with handler := .none }
      pure .none
    else do
      let loop ← getRunningLoop
      let t ← P.meth loop .time []
      if ← P.truth (← leV P when t) then do
        let h ← P.meth loop .callSoon [.bound (.tmo n) .onTimeout]
        modTO n fun t => { t with handler := h }
        pure .none
      else do
        let h ← P.meth loop .callAt [when, .bound (.tmo n) .onTimeout]
        modTO n fun t => { t with handler := h }
        pure .none

/-- **`Timeout.__aenter__()`** (`timeouts.py:84-94`) of `Timeout` `n`, run to its end: a state
other than `CREATED` raises `RuntimeError('Timeout has already been entered')`; `task =
tasks.current_task()` (`Env.cur`), `None` raising `RuntimeError('Timeout should be used inside a
task')`; then `_state = ENTERED`, `_task = task`, `_cancelling = self._task.cancelling()`,
`self.reschedule(self._when)`, and `self` is returned. -/
def toAenter (E : Env) (n : Nat) : M V := do
  if (← getTO n).st ≠ .created then raiseNew .runtime "Timeout has already been entered"
  else do
    let task ← E.cur
    if task = .none then raiseNew .runtime "Timeout should be used inside a task"
    else do
      modTO n fun t => { t with st := .entered }
      modTO n fun t => { t with task := task }
      let c ← P.meth (← getTO n).task .cancelling []
      modTO n fun t => { t with cancelling := some c }
      let _ ← toReschedule P n (← getTO n).when
      pure (.tmo n)

/-- **`Timeout._on_timeout()`** (`timeouts.py:126-131`): `assert self._state is _State.ENTERED`
(`AssertionError()`), `self._task.cancel()`, `_state = EXPIRING`, `_timeout_handler = None`.
Returns `None`. -/
def toOnTimeout (n : Nat) : M V := do
  if (← getTO n).st ≠ .entered then raiseNew0 .assertion
  else do
    let _ ← P.meth (← getTO n).task .cancel []
    modTO n fun t => { t with st := .expiring }
    modTO n fun t => { t with handler := .none }
    pure .none

/-- `self._cancelling` (missing before `__aenter__` set it). -/
def toCancelling (n : Nat) : M V := do
  match (← getTO n).cancelling with
  | some c => pure c
  | none => attrErr (.tmo n) "_cancelling"

/-- The `EXPIRING` branch of `__aexit__` after `_state = EXPIRED` (`timeouts.py:111-120`):
`self._task.uncancel() <= self._cancelling` (the `uncancel()` call first, then the attribute), its
truth, then `exc_type is not None`; when both hold, a `CancelledError` `exc_val` raises
`TimeoutError` from it, any other non-`None` `exc_val` gets `_insert_timeout_error(exc_val)` (no
modelled exception is an `ExceptionGroup`). -/
def toExpired (n : Nat) (exc : Option V) : M Unit := do
  let u ← P.meth (← getTO n).task .uncancel []
  let c ← toCancelling n
  if (← P.truth (← leV P u c)) && exc.isSome then
    match exc with
    | some e => do
      if isCancelledIn (← getW) e then raiseTimeoutFrom e
      else if e ≠ .none then insertTE ctxFuel e
      else pure ()
    | none => pure ()
  else pure ()

/-- **`Timeout.__aexit__(exc_type, exc_val, exc_tb)`** (`timeouts.py:96-124`) of `Timeout` `n`,
run to its end; `exc` is `none` for `(None, None, None)` and `some e` for the `with`'s exception
`e` (`exc_type = type(e)`, `exc_val = e`): `assert self._state in (ENTERED, EXPIRING)`
(`AssertionError()`); a handler that is not `None` is cancelled and cleared; then, the state read
again: `EXPIRING` becomes `EXPIRED` and `toExpired` runs; `ENTERED` becomes `EXITED`. Returns
`None`. -/
def toAexit (n : Nat) (exc : Option V) : M V := do
  let st := (← getTO n).st
  if ¬(st = .entered ∨ st = .expiring) then raiseNew0 .assertion
  else do
    if (← getTO n).handler ≠ .none then do
      let _ ← P.meth (← getTO n).handler .cancel []
      modTO n fun t => { t with handler := .none }
    else pure ()
    if (← getTO n).st = .expiring then do
      modTO n fun t => { t with st := .expired }
      toExpired P n exc
      pure .none
    else if (← getTO n).st = .entered then do
      modTO n fun t => { t with st := .exited }
      pure .none
    else pure .none

/-! ## `wait_for(fut, timeout)` (`tasks.py:449-495`) -/

/-- `try: return fut.result() except exceptions.CancelledError as exc: raise TimeoutError from exc`
(`tasks.py:489-492`). -/
def wfRes (f : V) : M Step := do
  match ← capture (P.meth f .result []) with
  | .ok v => pure (.ret v)
  | .error e => if isCancelledIn (← getW) e then raiseTimeoutFrom e else raise e

/-- `await _cancel_and_wait(fut)` (`tasks.py:488`) and what follows, from the outcome of the
`await`: suspended in it, finished (`wfRes`), or raised (propagates; the `try` starts after the
`await`). -/
def wfCawAfter (f : V) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.wfCaw it f))
  | .ok (_, .inr _) => wfRes P f
  | .error e => raise e

/-- `return await fut` inside `async with` (`tasks.py:494-495`), from the outcome of the `await`:
suspended in it; finished with `v` (`__aexit__(None, None, None)`, then `return v`); or raised `e`
(`__aexit__` with `e`, whose own exception replaces `e`, else `e` re-raised). -/
def wfAwAfter (E : Env) (n : Nat) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.wfAw it n))
  | .ok (_, .inr v) => do
    let _ ← toAexit P n none
    pure (.ret v)
  | .error e => do
    let _ ← toAexit P n (some e)
    raise e

/-- `timeout is not None and timeout <= 0` (`tasks.py:483`): the truth of `timeout <= 0` (`le0`),
evaluated only for a `timeout` that is not `None`. -/
def wfSmall (timeout : V) : M Bool :=
  if timeout ≠ .none then do P.truth (← le0 P timeout) else pure false

/-- **`wait_for(fut, timeout)`** from its first line (`tasks.py:483-495`). -/
def wfStart (E : Env) (fut timeout : V) : M Step := do
  if ← wfSmall P timeout then do
    let f ← ensureFuture P fut .none
    if ← P.truth (← P.meth f .done []) then do pure (.ret (← P.meth f .result []))
    else do
      let g ← newFrame (.cancelAndWait f)
      wfCawAfter P f (← capture (awaitFirst P g))
  else do
    let n ← toNew P timeout
    let _ ← toAenter P E n
    wfAwAfter P E n (← capture (awaitFirst P fut))

def wfResume (E : Env) (st : FrSt) (r : Res) : M Step :=
  match st with
  | .wfCaw it f => do wfCawAfter P f (← capture (awaitAgain P it r))
  | .wfAw it n => do wfAwAfter P E n (← capture (awaitAgain P it r))
  | _ => fuel

end

end PyLean.AsyncioFut.H
