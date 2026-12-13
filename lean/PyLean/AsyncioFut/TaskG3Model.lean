import PyLean.AsyncioFut.TaskG2Model

/-!
# `tasks.py` group 3, coroutines (CPython 3.15.2): the coroutine-frame model

`__sleep0` (`tasks.py:698-707`), `sleep` (`:710-727`) and `_cancel_and_wait` (`:545-564`), over the
world of `HModel.lean`.

**Frames.** Calling a coroutine function (or a generator function) makes an object `V.frame n g`
whose frame `CW.frames n` holds the function with its arguments (`CoFn`) and where it is (`FrSt`):
not started, running, finished, or suspended at one of its `yield`/`await` points together with the
locals still live there. A function body is written as two pieces: `…Start`, the code from the
first line to the first suspension, and `…Resume st r`, the code from suspension point `st` when
the frame is resumed with `r` (`send(v)` or `throw(e)`) to the next suspension. Each piece ends in
a `Step`: suspend yielding `y` at a new point, or return `v`; raising is the monad's error. A
`try/finally` is a continuation (`slAfter`, `cawAfter`) applied to the outcome of the `await` it
guards, on every path (yield, return, raise).

**`await x`** (`GET_AWAITABLE`, then `SEND` in a loop; `Python/bytecodes.c`) is: get the iterator
(`getAwaitable`: a coroutine or `@types.coroutine` generator is its own iterator, anything else is
`type(x).__await__(x)` with its checks, `Meth.await_`), then resume it (`subResume`): the first time
and on every `send(v)` of the outer frame with `it.send(v)`, on `throw(e)` with `it.throw(e)`
(`_gen_throw`, `Objects/genobject.c:625-716`: a frame suspended in `await` passes the exception to
the iterator). A value the iterator yields is yielded by the outer frame, which stays suspended at
the same point; a `StopIteration` it raises ends the `await` with its value; any other exception is
raised at the `await`. A task drives a frame exactly this way (`Task.__step` calls
`coro.send(None)`/`coro.throw(exc)`, `TaskModel.lean`), so `await future` inside a task yields the
future to the task's step machine (`handleResult`).

**The object protocol** (`frameResume`, `Objects/genobject.c:330-376, 625-728`): a frame that is
running refuses with `ValueError('… already executing')`; a finished coroutine with
`RuntimeError('cannot reuse already awaited coroutine')`, a finished generator returns `None` to
`send` and raises a thrown exception; `send` of a non-`None` value to a frame not started is a
`TypeError`; `throw` of a non-exception is a `TypeError` unless the frame passes it on to the
iterator it awaits; `throw` into a frame not started raises the exception there and finishes the
frame without running its body. A `return v` raises `StopIteration(v)` (`StopIteration()` for
`None`, `gen_set_stop_iteration`); a `StopIteration` escaping a started body becomes
`RuntimeError('… raised StopIteration')` with it as `__cause__` (PEP 479).

**Dispatch.** Every call the bodies make on an object goes through `Ops` (`Ops.meth`), so a
theorem over all `Ops` covers any loop, future and handle class, raising or re-entrant user code:
`loop.create_future()`, `loop.call_later(...)` (whose `TimerHandle` is whatever it returns),
`h.cancel()`, `fut.add_done_callback`, `fut.cancel()`, `fut.remove_done_callback`, the iterator's
`send`/`throw` (also for a frame: `opsG3` routes it to `frameResume`), `delay <= 0` for a `delay`
that is not an `int`, `bool` or `float` (`Meth.le`), `math.isnan`'s conversion of such a `delay`
(`Meth.asDouble`). `futures.future_add_to_awaited_by`, `future_discard_from_awaited_by` and
`current_task` are the module globals `tasks.py` sees (the C functions with `_asyncio`, the Python
ones without): an `Env`, and every theorem holds for every `Env`.

**Scope.** One thread. `close()` and `GeneratorExit` are not modelled; an iterator class without
a `throw` method (where `_gen_throw` raises in the outer frame instead) is out of scope; the
module globals `__sleep0`, `functools.partial`, `math.isnan` and `events.get_running_loop` are
the originals (`events.get_running_loop` is the C function, `getRunningLoop`). Implicit exception
chaining (`__context__`) and tracebacks are not modelled.
-/

namespace PyLean.AsyncioFut.H

open PyLean.Binary64

def getFrame (n : Nat) : M Frame := fun w => (w, .ok (w.frames n))
def setFrSt (n : Nat) (s : FrSt) : M Unit :=
  fun w => ({ w with frames := upd w.frames n { w.frames n with st := s } }, .ok ())

/-- Calling a coroutine or generator function: a new frame, not started. -/
def newFrame (f : CoFn) : M V := fun w =>
  ({ w with frames := upd w.frames w.nframe { fn := f }, nframe := w.nframe + 1 }, .ok (.frame w.nframe f.isGen))

/-- `functools.partial(_release_waiter, waiter)` (`partial_new`, `Modules/_functoolsmodule.c`:
no user code). -/
def newPartial (waiter : V) : M V := fun w => ({ w with npart := w.npart + 1 }, .ok (.partialRW waiter w.npart))

/-- How a frame is resumed. -/
inductive Res where
  | send (v : V)
  | throw (e : V)
  deriving Repr, Inhabited

/-- How a piece of a body ends: suspended at `s`, yielding `y`; or returning `v`. -/
inductive Step where
  | yld (y : V) (s : FrSt)
  | ret (v : V)
  deriving Repr, Inhabited

/-- The suspension points inside an `await` (`FRAME_SUSPENDED_YIELD_FROM`). -/
def FrSt.delegating : FrSt → Bool
  | .slZero .. | .slFut .. | .caw .. => true
  | _ => false

/-- The module globals `tasks.py` calls that are C functions with `_asyncio` and Python ones
without (`futures.py:478-486`, `tasks.py:1137-1146`). -/
structure Env where
  /-- `futures.future_add_to_awaited_by(fut, waiter)`. -/
  add : V → V → M V
  /-- `futures.future_discard_from_awaited_by(fut, waiter)`. -/
  disc : V → V → M V
  /-- `current_task()`. -/
  cur : M V

/-- The exception `return v` raises out of `send`/`throw` (`gen_set_stop_iteration`). -/
def stopExc (v : V) : ExcR :=
  if v = .none then { cls := .stopIteration } else { cls := .stopIteration, args := [v] }

section
variable (P : Ops)

/-- Resume the iterator an `await` delegates to: `inl y` when it yields `y`, `inr v` when it
raises `StopIteration` with value `v`; any other exception propagates. -/
def subResume (it : V) (r : Res) : M (Sum V V) := do
  let o ← capture (match r with
    | .send v => P.meth it .send [v]
    | .throw e => P.meth it .throw [e])
  match o with
  | .ok y => pure (.inl y)
  | .error e => do
    let w ← getW
    if excCls w e = some .stopIteration then pure (.inr (stopValue w e)) else raise e

/-- `GET_AWAITABLE` (`_PyEval_GetAwaitable`, `Python/ceval.c`; `_PyCoro_GetAwaitableIter`,
`Objects/genobject.c:1246-1284`): a coroutine is its own iterator (`RuntimeError` when it is
already suspended in an `await` of its own), and so is a `@types.coroutine` generator (`__sleep0`);
anything else is `type(x).__await__(x)` with its checks (`Meth.await_`). -/
def getAwaitable (x : V) : M V := do
  match x with
  | .frame n false => do
    if (← getFrame n).st.delegating then raiseNew .runtime "coroutine is being awaited already"
    else pure x
  | .frame n true => do
    if (← getFrame n).fn = .sleep0 then pure x else P.meth x .await_ []
  | x => P.meth x .await_ []

/-- `await x` up to its first suspension: the iterator and what resuming it the first time
gave. -/
def awaitFirst (x : V) : M (V × Sum V V) := do
  let it ← getAwaitable P x
  let s ← subResume P it (.send .none)
  pure (it, s)

/-- `await` resumed: the same iterator and what resuming it gave. -/
def awaitAgain (it : V) (r : Res) : M (V × Sum V V) := do
  let s ← subResume P it r
  pure (it, s)

/-! ## `__sleep0` (`tasks.py:698-707`) -/

/-- `yield`. -/
def sleep0Start : M Step := pure (.yld .none .s0Yield)

/-- After `yield`: the function ends (`send`), or the thrown exception is raised at the `yield`. -/
def sleep0Resume (r : Res) : M Step :=
  match r with
  | .send _ => pure (.ret .none)
  | .throw e => raise e

/-! ## `Future.__await__` (`futures.py:296-302`), the iterator of a `_PyFuture` -/

/-- `futures.py:300-302`. -/
def faTail (fut : V) : M Step := do
  if !(← P.truth (← P.meth fut .done [])) then raiseNew .runtime "await wasn't used with future"
  else do pure (.ret (← P.meth fut .result []))

/-- `futures.py:297-299`. -/
def faStart (fut : V) : M Step := do
  if !(← P.truth (← P.meth fut .done [])) then do
    P.setA fut .blocking (.bool true)
    pure (.yld fut (.faYield fut))
  else faTail P fut

def faResume (fut : V) (r : Res) : M Step :=
  match r with
  | .send _ => faTail P fut
  | .throw e => raise e

/-! ## `sleep(delay, result=None)` (`tasks.py:710-727`) -/

/-- `delay <= 0` (`PyObject_RichCompare`): exact for `int`, `bool` and `float` (`float_richcompare`
compares a `float` with an `int` exactly; a NaN is not `<=` anything); the rich-comparison
protocol of `type(delay)` otherwise (`Meth.le`). The result is an object. -/
def le0 (o : V) : M V :=
  match o with
  | .int k => pure (.bool (decide (k ≤ 0)))
  | .bool b => pure (.bool !b)
  | .flt x => pure (.bool (x.le (F64.zero false)))
  | o => P.meth o .le [.int 0]

/-- `math.isnan(o)` (`Modules/mathmodule.c`, argument converted by `PyFloat_AsDouble`): a `float`
is tested; an `int` is converted (`PyLong_AsDouble`, `OverflowError('int too large to convert to
float')` when it rounds past `DBL_MAX`) and is never a NaN; any other object goes through
`Meth.asDouble`, whose result is a `float` (scope: anything else there exhausts the model's
fuel). -/
def isnanV (o : V) : M Bool :=
  match o with
  | .flt x => pure x.isNaN
  | .bool _ => pure false
  | .int k => do
    let x ← pyR (PyLong_AsDouble k)
    pure x.isNaN
  | o => do
    match ← P.meth o .asDouble [] with
    | .flt x => pure x.isNaN
    | _ => fuel

/-- The `try: return await future / finally: h.cancel()` of `tasks.py:724-727`, from the outcome
of the `await`: suspended (the frame stays in the `try`), finished with `v` (`h.cancel()`, then
`return v`), or raised `e` (`h.cancel()`, whose own exception replaces `e`, then `e`). -/
def slAfter (h : V) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.slFut it h))
  | .ok (_, .inr v) => do
    let _ ← P.meth h .cancel []
    pure (.ret v)
  | .error e => do
    let _ ← P.meth h .cancel []
    raise e

/-- `await __sleep0()` then `return result` (`tasks.py:713-714`), from the outcome of resuming the
generator. -/
def slZeroAfter (g result : V) (s : Sum V V) : M Step :=
  match s with
  | .inl y => pure (.yld y (.slZero g result))
  | .inr _ => pure (.ret result)

/-- **`sleep(delay, result)`** from its first line (`tasks.py:712-725`). -/
def sleepStart (delay result : V) : M Step := do
  if ← P.truth (← le0 P delay) then do
    let g ← newFrame .sleep0
    slZeroAfter g result (← subResume P g (.send .none))
  else if ← isnanV P delay then raiseNew .valueE "Invalid delay: NaN (not a number)"
  else do
    let loop ← getRunningLoop
    let future ← P.meth loop .createFuture []
    let h ← P.meth loop .callLater [delay, .srUnlessFn, future, result]
    slAfter P h (← capture (awaitFirst P future))

def sleepResume (st : FrSt) (r : Res) : M Step :=
  match st with
  | .slZero g result => do slZeroAfter g result (← subResume P g r)
  | .slFut it h => do slAfter P h (← capture (awaitAgain P it r))
  | _ => fuel

/-! ## `_cancel_and_wait(fut)` (`tasks.py:545-564`) -/

/-- The `finally` of `tasks.py:562-564`. -/
def cawFinally (E : Env) (fut cb cur : V) : M Unit := do
  let _ ← P.meth fut .removeDoneCallback [cb]
  let _ ← E.disc fut cur
  pure ()

/-- The `try/finally` of `tasks.py:557-564` from the outcome of the `try` body up to its
suspension: suspended in `await waiter`, finished (the function returns `None`), or raised. -/
def cawAfter (E : Env) (fut cb cur : V) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.caw it fut cb cur))
  | .ok (_, .inr _) => do
    cawFinally P E fut cb cur
    pure (.ret .none)
  | .error e => do
    cawFinally P E fut cb cur
    raise e

/-- **`_cancel_and_wait(fut)`** from its first line (`tasks.py:548-561`). -/
def cawStart (E : Env) (fut : V) : M Step := do
  let loop ← getRunningLoop
  let waiter ← P.meth loop .createFuture []
  let cb ← newPartial waiter
  let _ ← P.meth fut .addDoneCallback [cb]
  let cur ← E.cur
  let _ ← E.add fut cur
  cawAfter P E fut cb cur (← capture (do
    let _ ← P.meth fut .cancel []
    awaitFirst P waiter))

def cawResume (E : Env) (st : FrSt) (r : Res) : M Step :=
  match st with
  | .caw it fut cb cur => do cawAfter P E fut cb cur (← capture (awaitAgain P it r))
  | _ => fuel

/-! ## The frame protocol -/

def bodyStart (E : Env) : CoFn → M Step
  | .sleep0 => sleep0Start
  | .futAwait f => faStart P f
  | .sleep d r => sleepStart P d r
  | .cancelAndWait f => cawStart P E f

def bodyResume (E : Env) (f : CoFn) (st : FrSt) (r : Res) : M Step :=
  match f with
  | .sleep0 => sleep0Resume r
  | .futAwait fut => faResume P fut r
  | .sleep .. => sleepResume P st r
  | .cancelAndWait _ => cawResume P E st r

/-- Run a piece of the body of frame `n` (marked running meanwhile) and turn its `Step` into what
`send`/`throw` give their caller. -/
def runBody (n : Nat) (kind : String) (b : M Step) : M V := do
  setFrSt n .running
  match ← capture b with
  | .ok (.yld y s) => do
    setFrSt n s
    pure y
  | .ok (.ret v) => do
    setFrSt n .done
    raise (← newExc (stopExc v))
  | .error e => do
    setFrSt n .done
    if excCls (← getW) e = some .stopIteration then
      raise (← newExc { cls := .runtime, args := [.str s!"{kind} raised StopIteration"], cause := e })
    else raise e

/-- `throw(e)`'s check of its argument (`gen_set_exception`, `Objects/genobject.c:560-602`). -/
def throwChk {α} (e : V) (k : M α) : M α := do
  match e with
  | .exc _ => k
  | e => do
    let w ← getW
    raiseNew .typeE s!"exceptions must be classes or instances deriving from BaseException, not {typeName w e}"

/-- **`gen.send(v)` / `gen.throw(e)`** of a modelled frame (`gen_send_ex`,
`Objects/genobject.c:330-376`; `_gen_throw`, `:625-728`). -/
def frameResume (E : Env) (n : Nat) (r : Res) : M V := do
  let fr ← getFrame n
  let g := fr.fn.isGen
  let kind := if g then "generator" else "coroutine"
  match r, fr.st with
  | .send v, .fresh =>
    if v ≠ .none then raiseNew .typeE s!"can't send non-None value to a just-started {kind}"
    else runBody n kind (bodyStart P E fr.fn)
  | _, .running => raiseNew .valueE s!"{kind} already executing"
  | .send _, .done =>
    if g then raise (← newExc (stopExc .none)) else raiseNew .runtime "cannot reuse already awaited coroutine"
  | .throw e, .done =>
    if g then throwChk e (raise e) else raiseNew .runtime "cannot reuse already awaited coroutine"
  | .throw e, .fresh => throwChk e (do
      setFrSt n .done
      raise e)
  | .throw e, st =>
    if st.delegating then runBody n kind (bodyResume P E fr.fn st (.throw e))
    else throwChk e (runBody n kind (bodyResume P E fr.fn st (.throw e)))
  | .send v, st => runBody n kind (bodyResume P E fr.fn st (.send v))

end

end PyLean.AsyncioFut.H
