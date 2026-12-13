import PyLean.AsyncioFut.TaskOps

/-!
# `tasks.py` group 2, the synchronous functions (CPython 3.15.2)

`_release_waiter` (`tasks.py:444-446`), `ensure_future` (`:730-759`), `_GatheringFuture.__init__`
and `cancel` (`:770-788`) and `_discard_awaited_by` (`:791-793`), over the world of `HModel.lean`.

**Configuration.** `_GatheringFuture` subclasses `futures.Future` (`tasks.py:762`). The model takes
that base to be the pure-Python `Future` (`futures._PyFuture`, `futures.py:31-305, 308`): in the
configuration without `_asyncio` it is `futures.Future` itself (`futures.py:472-482` only rebinds
it when `_asyncio` imports); with `_asyncio` the base is the C `Future`, whose `__init__` is not
modelled in this world (stated scope limit; the difftest compiles `tasks.py`'s class body over
`_PyFuture`). `super().__init__` is therefore `afInit` (`TaskModel.lean`), static `super()`.

`futures.future_discard_from_awaited_by` (`futures.py:457-466, 470, 472-482`) is the C function with
`_asyncio` and the Python one without: `_discard_awaited_by` takes it as a parameter `disc`, and
its theorem holds for every `disc` (so for both); the instances are `discC` (the C function: it
does nothing unless both arguments are C `Future`s/`Task`s, `Modules/_asynciomodule.c:4189-4204`,
and this world has none) and `discardFromAwaitedBy P` (the Python one, `HModel.lean`).

**Lists.** `_children` is the object `__init__` received; `gather` passes a `list`
(`tasks.py:925-939`), a `V.lst` whose elements are `CW.lists`. A `for` loop over a list uses the
list iterator (`listiter_next`, `Objects/listobject.c:4088-4110`): each step re-reads the list's
current length and element, so code run by the loop body that changes the list is seen
(`listLoop`). Any other iterable is taken whole by `P.iterL` (scope: an iterable whose own
`__next__` interleaves with the loop body is not modelled; `tasks.py` passes only lists here).
-/

namespace PyLean.AsyncioFut.H

def getGF (i : Nat) : M GF := fun w => (w, .ok (w.gf i))
def modGF (i : Nat) (g : GF → GF) : M Unit := fun w => ({ w with gf := upd w.gf i (g (w.gf i)) }, .ok ())

/-- An upper bound on list-loop steps (a loop body that keeps appending to the list it walks
would never end; the model then exhausts its fuel, never a Python outcome). -/
def listFuel : Nat := 100000

/-- The steps of `for x in <list c>: body(x)` from index `i` (`listiter_next`,
`Objects/listobject.c:4088-4110`), threading the loop's locals `a`: if `i` is below the list's
current length, element `i` is read then and the body runs; otherwise the loop ends. -/
def listLoop {α} (c : Nat) (body : V → α → M α) : Nat → Nat → α → M α
  | i, 0, a => do
    let w ← getW
    match (w.lists c)[i]? with
    | some _ => fuel
    | none => pure a
  | i, n + 1, a => do
    let w ← getW
    match (w.lists c)[i]? with
    | some x => do
      let a ← body x a
      listLoop c body (i + 1) n a
    | none => pure a

/-- A `for` loop over the elements `P.iterL` produced. -/
def listFold {α} (body : V → α → M α) : List V → α → M α
  | [], a => pure a
  | x :: xs, a => do
    let a ← body x a
    listFold body xs a

section
variable (P : Ops)

/-- `for x in o: body(x)`: the list iterator for a `list`, else the elements `P.iterL` yields. -/
def forEach {α} (o : V) (a : α) (body : V → α → M α) : M α :=
  match o with
  | .lst c => listLoop c body 0 listFuel a
  | o => do
    let xs ← P.iterL o
    listFold body xs a

/-- **`_release_waiter(waiter, *args)`** (`tasks.py:444-446`): `waiter.done()` and the truth of
its result (`not`); if false, `waiter.set_result(None)`. The extra arguments are ignored. -/
def releaseWaiter (waiter : V) (_args : List V) : M V := do
  if !(← P.truth (← P.meth waiter .done [])) then do
    let _ ← P.meth waiter .setResult [.none]
    pure .none
  else pure .none

/-- `isinstance(e, RuntimeError)` (`except RuntimeError:`): no modelled class derives from
`RuntimeError` but itself. -/
def isRuntimeErr (w : CW) : V → Bool
  | .exc j => (w.ex j).cls == .runtime
  | _ => false

/-- `inspect.isawaitable(o)` (`Lib/inspect.py:373-378`) for a non-coroutine, non-future: a
generator object is awaitable only with `CO_ITERABLE_COROUTINE` (the difftest's `g()` has none);
otherwise `isinstance(o, collections.abc.Awaitable)` (a class that defines `__await__`:
`Aw(k)`, `Co(k)`, futures). -/
def isAwaitable : V → Bool
  | .awt _ | .coro _ | .wrapAw .. | .afut _ | .duck _ => true
  | _ => false

/-- `_wrap_awaitable(aw)`: calling an `async def` makes a new coroutine object and runs none of
its body. -/
def newWrapAw (aw : V) : M V := fun w => ({ w with nwrap := w.nwrap + 1 }, .ok (.wrapAw aw w.nwrap))

/-- **`ensure_future(coro_or_future, *, loop=None)`** (`tasks.py:730-759`). `loop is not
futures._get_loop(...)` is object identity (`pyIs`, read in the world after `_get_loop` ran);
`loop is None`, `loop = .none`, is identity with the singleton. -/
def ensureFuture (x loop : V) : M V := do
  if ← isfuture P x then do
    if loop ≠ .none then do
      let l ← getLoopH P x
      if !pyIs (← getW) loop l then
        raiseNew .valueE
          "The future belongs to a different loop than the one specified as the loop argument"
      else pure x
    else pure x
  else do
    let (coro, shouldClose) ← if !isCoroutine x then do
        if isAwaitable x then do
          let c ← newWrapAw x
          pure (c, false)
        else raiseNew .typeE "An asyncio.Future, a coroutine or an awaitable is required"
      else pure (x, true)
    let loop ← if loop = .none then P.getEventLoop else pure loop
    match ← capture (P.meth loop (.createTask []) [coro]) with
    | .ok t => pure t
    | .error e => do
      if isRuntimeErr (← getW) e then do
        if shouldClose then do
          let _ ← P.meth coro .close []
          pure ()
        else pure ()
        raise e
      else raise e

/-- **`_GatheringFuture.__init__(children, *, loop)`** (`tasks.py:770-774`): `assert loop is not
None` (`AssertionError()`), `super().__init__(loop=loop)` (`Future.__init__`, `afInit`), then the
two instance attributes. -/
def gfInit (i : Nat) (children loop : V) : M Unit := do
  assertT (loop ≠ .none)
  afInit P i loop
  modGF i fun g => { g with children := some children }
  modGF i fun g => { g with cancelReq := false }

/-- The body of `_GatheringFuture.cancel`'s loop (`tasks.py:780-782`): `if child.cancel(msg=msg):
ret = True`. -/
def gfChild (msg : V) (child : V) (ret : Bool) : M Bool := do
  if ← P.truth (← P.meth child .cancel [msg]) then pure true else pure ret

/-- **`_GatheringFuture.cancel(msg=None)`** (`tasks.py:776-788`): `self.done()` through
`type(self)`; then `child.cancel(msg=msg)` for each child of `self._children` (read once, when
the loop starts; `AttributeError` when `__init__` never set it), `ret` becoming true at the first true answer and staying so; if `ret`,
`_cancel_requested` is set; `ret` is returned. -/
def gfCancel (i : Nat) (msg : V) : M V := do
  if ← P.truth (← P.meth (.afut i) .done []) then pure (.bool false)
  else do
    match (← getGF i).children with
    | none => attrErr (.afut i) "_children"
    | some ch => do
      let ret ← forEach P ch false (gfChild P msg)
      if ret then modGF i fun g => { g with cancelReq := true } else pure ()
      pure (.bool ret)

/-- The body of `_discard_awaited_by`'s loop (`tasks.py:793`). -/
def discBody (disc : V → V → M V) (waiter : V) (fut : V) (_u : Unit) : M Unit := do
  let _ ← disc fut waiter
  pure ()

/-- **`_discard_awaited_by(children, waiter)`** (`tasks.py:791-793`), for the function `disc`
`futures.future_discard_from_awaited_by` is bound to. -/
def discardAwaitedBy (disc : V → V → M V) (children waiter : V) : M Unit :=
  forEach P children () (discBody disc waiter)

end

/-- `futures.future_discard_from_awaited_by` with `_asyncio`: the C function, which does nothing
for objects that are not C `Future`s/`Task`s (`Modules/_asynciomodule.c:4189-4204`); this world has
no C futures. -/
def discC (_fut _waiter : V) : M V := pure .none

end PyLean.AsyncioFut.H
