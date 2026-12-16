import PyLean.CoreLibs.Misc.Contextlib.Model

/-!
`ContextDecorator.__call__`, Lib/contextlib.py:87-118, and `AsyncContextDecorator.__call__`, :129-164, CPython 3.15.2.

`__call__` picks one of four inner functions by `inspect.isasyncgenfunction`, `iscoroutinefunction` and
`isgeneratorfunction` of `func`, in that order, and returns it through `functools.wraps(func)`. A generator,
coroutine or async generator inner runs only when its caller drives it, so it is a *frame*: a function of the
requests its caller makes after starting it (`send`, `throw`, `close`, as the generator object passes them on, see
Objects/genobject.c), giving one response per request and how it ended, or that it is still suspended. The `with`
and `async with` blocks of the inner functions stay open across every suspension, and close only when the frame
ends.

Scope: an `await` on the context manager's `__aenter__`/`__aexit__`, on `__anext__` and on `aclose()` completes
without suspending (a suspension there would hand the caller's requests to that awaitable, which is outside the
model); the `await func(...)` of a coroutine inner is delegated with every request, like `yield from`. Requests made
while the frame is already running ("generator already executing") are not modelled.
-/

namespace PyLean.CoreLibs.Misc.Contextlib

variable {σ : Type}

/-! ### Frames -/

/-- A request to a suspended frame. `send none` is `next()`/`send(None)`. `throw e` raises the object `e` at the
suspension point (`gen_set_exception`, which does not chain it: at every suspension of these frames nothing is being
handled, Python/errors.c:746-761). `close hc` is `close()`/`aclose()`: `gen_close` makes the `GeneratorExit` with
`PyErr_SetNone`, chained to `hc`, the exception the caller is handling (Objects/genobject.c:493-497, :513-515). -/
inductive Req (I : Type) where
  | send (x : Option I)
  | throw (e : ExcId)
  | close (hc : Option ExcId)
  deriving Repr, DecidableEq

/-- The answer to one request: the frame yielded `v`, or the request failed without resuming the frame
(Objects/genobject.c:692-696: looking up `throw` on the delegate raised). -/
inductive Resp (V : Type) where
  | yld (v : V)
  | err (e : ExcId)
  deriving Repr, DecidableEq

/-- How a frame stopped: it returned `r` or raised `e` at the request after its last response, leaving `rest`
unread, or it is suspended with no request left. -/
inductive Fin (I R : Type) where
  | ret (r : R) (rest : List (Req I))
  | raise (e : ExcId) (rest : List (Req I))
  | susp
  deriving Repr, DecidableEq

/-- A frame run: the state, the responses, the end. -/
abbrev FRun (σ I V R : Type) := St σ × List (Resp V) × Fin I R

/-- A fallible step, then the rest of the frame. -/
def stepF {A I V R : Type} (m : St σ → St σ × Res A) (k : A → List (Req I) → St σ → FRun σ I V R)
    (qs : List (Req I)) (s : St σ) : FRun σ I V R :=
  match m s with
  | (s, .error e) => (s, [], .raise e qs)
  | (s, .ok a) => k a qs s

/-- A `with` or `async with` block around a frame body, as the compiler expands it: `__exit__` runs when the body
returns or raises, never while it is suspended. On an exception the truth of `__exit__`'s result decides: true
drops it and the block ends normally (`none`), false re-raises it. -/
def withF {W I V R : Type} (cm : CM σ W) (body : W → List (Req I) → St σ → FRun σ I V R)
    (qs : List (Req I)) (s : St σ) : FRun σ I V (Option R) :=
  match cm.enter s with
  | (s, .error e) => (s, [], .raise e qs)
  | (s, .ok w) =>
    match body w qs s with
    | (s, rs, .susp) => (s, rs, .susp)
    | (s, rs, .ret r rest) =>
      match cm.exit s none with
      | (s, .error e) => (s, rs, .raise e rest)
      | (s, .ok _) => (s, rs, .ret (some r) rest)
    | (s, rs, .raise e rest) =>
      match cm.exit s (some e) with
      | (s, .error e2) => (s, rs, .raise e2 rest)
      | (s, .ok true) => (s, rs, .ret none rest)
      | (s, .ok false) => (s, rs, .raise e rest)

/-! ### `yield from` and `await` -/

/-- One resumption of a delegate. -/
inductive Step (V R : Type) where
  | yld (v : V)
  | ret (r : R)
  | raise (e : ExcId)
  deriving Repr, DecidableEq

/-- `throw` on a delegate: it has no `throw` (the exception is raised in the frame), looking it up raised, or the
call yielded a value or raised. -/
inductive ThrowRes (V : Type) where
  | noMethod
  | lookupErr (e : ExcId)
  | yld (v : V)
  | raise (e : ExcId)
  deriving Repr, DecidableEq

/-- The delegate of `yield from` or `await`, as the frame and the generator object use it: `send` is `_SEND`,
Python/bytecodes.c:1676-1720 (a generator or coroutine resumed inline; `None` to a list or tuple, which 3.15 keeps
with an index, takes the next item; otherwise `_PyIter_Send`, which makes a `StopIteration` a return); `throw` is
the delegate part of `_gen_throw`, Objects/genobject.c:669-716; `closeIter` is `gen_close_iter`, :425-448, which
skips a missing `close`. -/
structure Sub (σ I V R : Type) where
  send : Option I → St σ → St σ × Step V R
  throw : ExcId → St σ → St σ × ThrowRes V
  closeIter : St σ → St σ × Res Unit

/-- What a request to a frame suspended in `yield from` does: Objects/genobject.c:464-522 (`gen_close`) and
:625-728 (`_gen_throw`). A `GeneratorExit` thrown closes the delegate first (:656-668); a failing close raises its
own exception in the frame instead (:665-667, :513-517). -/
inductive Fwd (V R : Type) where
  | noResume (e : ExcId)
  | step (st : Step V R)

/-- An exception entering the frame at the `yield from` while it is thrown into (`throwflag`) goes to
`CLEANUP_THROW`, Python/bytecodes.c:1960-1978: a `StopIteration` ends the `yield from` with its `value`
(`stopVal`), anything else propagates. -/
def cleanupThrow {V R : Type} (stopVal : St σ → ExcId → R) (s : St σ) (e : ExcId) : Step V R :=
  if s.h.isInst e "StopIteration" then .ret (stopVal s e) else .raise e

def yfForward {I V R : Type} (stopVal : St σ → ExcId → R) (sub : Sub σ I V R) : Req I → St σ → St σ × Fwd V R
  | .send x, s =>
    match sub.send x s with
    | (s, st) => (s, .step st)
  | .throw e, s =>
    if s.h.isInst e "GeneratorExit" then
      match sub.closeIter s with
      | (s, .error e2) => (s, .step (cleanupThrow stopVal s e2))
      | (s, .ok ()) => (s, .step (cleanupThrow stopVal s e))
    else
      match sub.throw e s with
      | (s, .noMethod) => (s, .step (cleanupThrow stopVal s e))
      | (s, .lookupErr e2) => (s, .noResume e2)
      | (s, .yld v) => (s, .step (.yld v))
      | (s, .raise e2) => (s, .step (cleanupThrow stopVal s e2))
  | .close hc, s =>
    match sub.closeIter s with
    | (s, .error e2) => (s, .step (cleanupThrow stopVal s e2))
    | (s, .ok ()) =>
      match s.raiseNew clsGenExit "" hc with
      | (s, ge) => (s, .step (cleanupThrow stopVal s ge))

/-- The frame suspended inside `yield from`: each request goes to the delegate. -/
def yfWait {I V R : Type} (stopVal : St σ → ExcId → R) (sub : Sub σ I V R) : List (Req I) → St σ → FRun σ I V R
  | [], s => (s, [], .susp)
  | q :: qs, s =>
    match yfForward stopVal sub q s with
    | (s, .noResume e) =>
      match yfWait stopVal sub qs s with
      | (s, rs, fin) => (s, .err e :: rs, fin)
    | (s, .step (.yld v)) =>
      match yfWait stopVal sub qs s with
      | (s, rs, fin) => (s, .yld v :: rs, fin)
    | (s, .step (.ret r)) => (s, [], .ret r qs)
    | (s, .step (.raise e)) => (s, [], .raise e qs)

/-- `yield from g` / `await g`: `get` is `GET_YIELD_FROM_ITER` or `GET_AWAITABLE`, which may raise; the first `SEND`
is `None`; the value of the expression is the delegate's return value. -/
def yieldFrom {G Y I V R : Type} (stopVal : St σ → ExcId → R) (get : G → St σ → St σ × Res Y)
    (sub : Y → Sub σ I V R) (g : G) (qs : List (Req I)) (s : St σ) : FRun σ I V R :=
  match get g s with
  | (s, .error e) => (s, [], .raise e qs)
  | (s, .ok y) =>
    match (sub y).send none s with
    | (s, .yld v) =>
      match yfWait stopVal (sub y) qs s with
      | (s, rs, fin) => (s, .yld v :: rs, fin)
    | (s, .ret r) => (s, [], .ret r qs)
    | (s, .raise e) => (s, [], .raise e qs)

/-! ### `for value in gen: yield value` and `async for value in gen: yield value` -/

/-- The loop suspended at `yield value`: `send` (its value dropped) fetches the next item with `next` (`FOR_ITER`,
`none` when `tp_iternext` ends without an exception; `__anext__` awaited, for `async for`), an exception of class
`stop` (`StopIteration`, `StopAsyncIteration` for `END_ASYNC_FOR`) ends the loop; `throw` and `close` raise at the
`yield`, and nothing reaches the iterator. -/
def forResume {A I V : Type} (stop : String) (next : A → St σ → St σ × Res (Option V)) (a : A) :
    List (Req I) → St σ → FRun σ I V Unit
  | [], s => (s, [], .susp)
  | q :: qs, s =>
    match q with
    | .throw e => (s, [], .raise e qs)
    | .close hc =>
      match s.raiseNew clsGenExit "" hc with
      | (s, ge) => (s, [], .raise ge qs)
    | .send _ =>
      match next a s with
      | (s, .error e) => if s.h.isInst e stop then (s, [], .ret () qs) else (s, [], .raise e qs)
      | (s, .ok none) => (s, [], .ret () qs)
      | (s, .ok (some v)) =>
        match forResume stop next a qs s with
        | (s, rs, fin) => (s, .yld v :: rs, fin)

/-- The whole loop: `GET_ITER`/`GET_AITER` (`getIter`, which may raise), then the first item is fetched as after a
`send`. -/
def forYield {G A I V : Type} (stop : String) (getIter : G → St σ → St σ × Res A)
    (next : A → St σ → St σ × Res (Option V)) (g : G) (qs : List (Req I)) (s : St σ) : FRun σ I V Unit :=
  match getIter g s with
  | (s, .error e) => (s, [], .raise e qs)
  | (s, .ok a) => forResume stop next a (.send none :: qs) s

/-! ### `closing` and `aclosing` as context managers -/

/-- `closing(thing)`, Lib/contextlib.py:404-426: `__enter__` is `thing` (:423-424), `__exit__` calls
`thing.close()` (:425-426), with the exception being handled, and never suppresses. -/
def closingCM {G : Type} (close : G → Option ExcId → St σ → St σ × Res Unit) (g : G) : CM σ G where
  enter := fun s => (s, .ok (closingEnter g))
  exit := fun s e => closingExit (close g e) s

/-- `aclosing(thing)`, Lib/contextlib.py:429-452: `await thing.aclose()` in an `async def` (:451-452). -/
def aclosingCM {G : Type} (aclose : G → Option ExcId → St σ → St σ × Res Unit) (g : G) : CM σ G where
  enter := fun s => (s, .ok (closingEnter g))
  exit := fun s e => aclosingExit (aclose g e) s

/-! ### `__call__` -/

/-- The inner function `__call__` returns. -/
inductive DecoKind where
  | asyncgen | coro | gen | plain
  deriving Repr, DecidableEq

/-- The dispatch of `ContextDecorator.__call__`, Lib/contextlib.py:89, :98, :105, :112, and of
`AsyncContextDecorator.__call__`, :131, :142, :149, :158: `_isasyncgenfunction(func)`, then
`_iscoroutinefunction(func)`, then `_isgeneratorfunction(func)` (Lib/inspect.py:290-344). Each reads attributes of
`func` and may raise. -/
def decoKind (isAG isCo isGen : St σ → St σ × Res Bool) (s : St σ) : St σ × Res DecoKind :=
  match isAG s with
  | (s, .error e) => (s, .error e)
  | (s, .ok true) => (s, .ok .asyncgen)
  | (s, .ok false) =>
    match isCo s with
    | (s, .error e) => (s, .error e)
    | (s, .ok true) => (s, .ok .coro)
    | (s, .ok false) =>
      match isGen s with
      | (s, .error e) => (s, .error e)
      | (s, .ok true) => (s, .ok .gen)
      | (s, .ok false) => (s, .ok .plain)

/-- `ContextDecorator.__call__`, Lib/contextlib.py:87-118: `wrapper = wraps(func)` (:88) makes a `partial` and
cannot fail; the dispatch; then `wrapper(inner)` (:97, :104, :111, :118) is `update_wrapper(inner, func)`, which
reads `func`'s attributes and may raise, and returns `inner` itself, the function of the kind returned. -/
def ContextDecorator.decorate (isAG isCo isGen : St σ → St σ × Res Bool)
    (wrap : DecoKind → St σ → St σ × Res Unit) (s : St σ) : St σ × Res DecoKind :=
  match decoKind isAG isCo isGen s with
  | (s, .error e) => (s, .error e)
  | (s, .ok k) =>
    match wrap k s with
    | (s, .error e) => (s, .error e)
    | (s, .ok ()) => (s, .ok k)

/-- `AsyncContextDecorator.__call__`, Lib/contextlib.py:129-164: the same dispatch and `wraps`, with other inner
functions. -/
def AsyncContextDecorator.decorate (isAG isCo isGen : St σ → St σ × Res Bool)
    (wrap : DecoKind → St σ → St σ × Res Unit) (s : St σ) : St σ × Res DecoKind :=
  match decoKind isAG isCo isGen s with
  | (s, .error e) => (s, .error e)
  | (s, .ok k) =>
    match wrap k s with
    | (s, .error e) => (s, .error e)
    | (s, .ok ()) => (s, .ok k)

/-! ### The inner functions. `recreate` is `self._recreate_cm()`, `toCM` the protocol of its result, `call` is
`func(*args, **kwds)`. -/

/-- `asyncgen_inner` of `ContextDecorator.__call__`, Lib/contextlib.py:91-95:
`with self._recreate_cm(): async with aclosing(func(*args, **kwds)) as gen: async for value in gen: yield value`.
`aiter` is `GET_AITER`, `anext` the awaited `__anext__()`, `aclose` the awaited `gen.aclose()`. -/
def ContextDecorator.asyncgenInner {C W G A I V : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (aclose : G → Option ExcId → St σ → St σ × Res Unit)
    (aiter : G → St σ → St σ × Res A) (anext : A → St σ → St σ × Res (Option V)) (qs : List (Req I)) (s : St σ) :
    FRun σ I V (Option (Option Unit)) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => withF (aclosingCM aclose g) (fun gen =>
      forYield "StopAsyncIteration" aiter anext gen)))) qs s

/-- `async_inner` of `ContextDecorator.__call__`, Lib/contextlib.py:100-102:
`with self._recreate_cm(): return await func(*args, **kwds)`. `getAw` is `GET_AWAITABLE`. -/
def ContextDecorator.asyncInner {C W G Y I V R : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (getAw : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R)
    (stopVal : St σ → ExcId → R) (qs : List (Req I)) (s : St σ) : FRun σ I V (Option R) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => yieldFrom stopVal getAw sub g))) qs s

/-- `gen_inner` of `ContextDecorator.__call__`, Lib/contextlib.py:107-109:
`with self._recreate_cm(), closing(func(*args, **kwds)) as gen: return (yield from gen)`. `getIter` is
`GET_YIELD_FROM_ITER`, `close` the call `gen.close()` in `closing.__exit__`. -/
def ContextDecorator.genInner {C W G Y I V R : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (close : G → Option ExcId → St σ → St σ × Res Unit)
    (getIter : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R) (stopVal : St σ → ExcId → R)
    (qs : List (Req I)) (s : St σ) : FRun σ I V (Option (Option R)) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => withF (closingCM close g) (fun gen => yieldFrom stopVal getIter sub gen)))) qs s

/-- `asyncgen_inner` of `AsyncContextDecorator.__call__`, Lib/contextlib.py:133-139:
`async with (self._recreate_cm(), aclosing(func(*args, **kwds)) as gen): async for value in gen: yield value`. -/
def AsyncContextDecorator.asyncgenInner {C W G A I V : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (aclose : G → Option ExcId → St σ → St σ × Res Unit)
    (aiter : G → St σ → St σ × Res A) (anext : A → St σ → St σ × Res (Option V)) (qs : List (Req I)) (s : St σ) :
    FRun σ I V (Option (Option Unit)) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => withF (aclosingCM aclose g) (fun gen =>
      forYield "StopAsyncIteration" aiter anext gen)))) qs s

/-- `async_inner` of `AsyncContextDecorator.__call__`, Lib/contextlib.py:144-146:
`async with self._recreate_cm(): return await func(*args, **kwds)`. -/
def AsyncContextDecorator.asyncInner {C W G Y I V R : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (getAw : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R)
    (stopVal : St σ → ExcId → R) (qs : List (Req I)) (s : St σ) : FRun σ I V (Option R) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => yieldFrom stopVal getAw sub g))) qs s

/-- `gen_inner` of `AsyncContextDecorator.__call__`, Lib/contextlib.py:151-155, an async generator:
`async with self._recreate_cm(): with closing(func(*args, **kwds)) as gen: for value in gen: yield value`. -/
def AsyncContextDecorator.genInner {C W G A I V : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (close : G → Option ExcId → St σ → St σ × Res Unit)
    (getIter : G → St σ → St σ × Res A) (next : A → St σ → St σ × Res (Option V)) (qs : List (Req I))
    (s : St σ) : FRun σ I V (Option (Option Unit)) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun g => withF (closingCM close g) (fun gen =>
      forYield "StopIteration" getIter next gen)))) qs s

/-- `inner` of `AsyncContextDecorator.__call__`, Lib/contextlib.py:160-162, a coroutine with no `await` but the
context manager's: `async with self._recreate_cm(): return func(*args, **kwds)`. -/
def AsyncContextDecorator.inner {C W R I V : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res R) (qs : List (Req I)) (s : St σ) : FRun σ I V (Option R) :=
  stepF recreate (fun c => withF (toCM c) (fun _ =>
    stepF call (fun r qs s => (s, [], .ret r qs)))) qs s

end PyLean.CoreLibs.Misc.Contextlib
