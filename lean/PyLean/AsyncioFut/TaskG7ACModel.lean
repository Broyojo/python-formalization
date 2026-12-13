import PyLean.AsyncioFut.TaskG6Model

/-!
# `tasks.py` group 7 (CPython 3.15.2): `as_completed` and `_AsCompletedIterator`

`as_completed(fs, *, timeout=None)` (`tasks.py:642-695`) and the class `_AsCompletedIterator`
(`:567-639`): `__init__`, `__anext__`, `__next__`, `_handle_timeout`, `_handle_completion`,
`_wait_for_one`, with the parts of `asyncio.Queue` (`Lib/asyncio/queues.py`) the iterator's queue
`_done` runs: `__init__` (`:47-57`, maxsize `0`), `_wakeup_next` (`:70-76`), `put_nowait`
(`:143-156`), `get` (`:177-201`), `get_nowait` (`:203-217`), `__repr__`/`_format` (`:78-96`),
`empty`/`full` (`:106-118`) and `_LoopBoundMixin._get_loop` (`Lib/asyncio/mixins.py:13-21`), over
the world of `HModel.lean` and the frame model of `TaskG3Model.lean` (`…Start` from the first line
to the first suspension, `…Resume` from a suspension point).

**The queue** is `AC.q` (`AQ`): it is private to the iterator (scope: no user code calls its
methods or rebinds its attributes), so its methods are run directly rather than through `Ops`:
`maxsize` is `0` (`full()` is false), `_is_shutdown` stays false, `_putters` stays empty. Its
`_getters` futures come from `loop.create_future()` and every call on them (`done`, `set_result`,
`cancel`, `cancelled`, `==`) goes through `Ops`; `self._getters.remove(getter)` is `deque.remove`
(`deque_remove_impl`, `Modules/_collectionsmodule.c:1461-1500`: `PyObject_RichCompareBool` with
each item in order, `IndexError('deque mutated during iteration')` when the deque's state changed
during a comparison, `ValueError('deque.remove(x): x not in deque')` when none is equal).

**Sets.** `set(aws)` is `setOf` (`TaskG4Model.lean`); the set comprehension
`{ensure_future(aw, loop=loop) for aw in set(aws)}` iterates that new set (unreachable by user code,
so in its stored order), calls `ensure_future` for each member and adds the result (`setAdd`:
hashing, `==` with the members of equal hash); the new set `todo` is stored in the order of its
first iteration (`CW.irank`, `iterOrder`). `todo` becomes reachable once bound to `self._todo`;
removals keep the order of the rest (a removed entry leaves a dummy slot). `for f in self._todo`
in `_handle_timeout` is the set iterator (`setiter_iternext`, `Objects/setobject.c:1046-1083`):
each step first compares the set's size with its size when the loop started and raises
`RuntimeError('Set changed size during iteration')` when they differ; a loop body that changes
the members but not the size is out of scope (model fuel). `self._todo.remove(f)` is `set_remove`
(`Objects/setobject.c:2654-2678`): hash, lookup, `KeyError(f)` when absent; a `set` argument is
looked up with the hash of the equal `frozenset`.

**The iterator object** `V.aci n` has the attributes `AC` (scope stated there). Its bound methods
`self._handle_completion`/`self._handle_timeout` are `V.bound (.aci n) .handleCompletion`/
`.handleTimeout`. `futures.future_add_to_awaited_by`, `future_discard_from_awaited_by` and
`current_task` are the `Env` (the C functions with `_asyncio`, the Python ones without);
`events.get_event_loop` is `Ops.getEventLoop`, `events._get_running_loop` the C function
(`CW.running`, no user code), `inspect.isawaitable` the original.

**Coroutines.** `__anext__`, `_wait_for_one` and `Queue.get` are coroutine functions: calling one
makes a frame (`CoFn.acAnext`, `.acWait`, `.qGet`) that runs nothing until resumed.
`raise exceptions.TimeoutError` raises a new `TimeoutError()`; `raise StopAsyncIteration` and
`raise StopIteration` new instances with no arguments; `assert` statements run (no `-O`).
-/

namespace PyLean.AsyncioFut.H

def getAC (n : Nat) : M AC := fun w => (w, .ok (w.acs n))
def modAC (n : Nat) (g : AC → AC) : M Unit :=
  fun w => ({ w with acs := upd w.acs n (g (w.acs n)) }, .ok ())
def modQ (n : Nat) (g : AQ → AQ) : M Unit := modAC n fun a => { a with q := g a.q }

/-- `_AsCompletedIterator.__new__` and the first two lines of `__init__` (`tasks.py:575-576`):
a new object whose `_done` is a new `Queue()` (`queues.py:47-57`: `_maxsize = 0`, empty
`_getters`/`_putters`/`_queue`, `_unfinished_tasks = 0`, the `Event` `_finished` set,
`_is_shutdown = False`; `_loop` the class default `None`) and `_timeout_handle = None`; no user
code runs. -/
def newAC : M Nat := fun w => ({ w with acs := upd w.acs w.nacs {}, nacs := w.nacs + 1 }, .ok w.nacs)

/-- `inspect.isawaitable(o)` (`Lib/inspect.py:373-378`): a coroutine; a generator whose code has
`CO_ITERABLE_COROUTINE` (`__sleep0`, made by `@types.coroutine`; not `Future.__await__` or the
difftest's `g()`); or an instance of `collections.abc.Awaitable` (`isAwaitable`, `TaskG2Model.lean`). -/
def isAwaitableIn (w : CW) : V → Bool
  | .frame _ false => true
  | .frame k true => decide ((w.frames k).fn = .sleep0)
  | x => isAwaitable x

/-- `KeyError(o)`. -/
def raiseKeyErr {α} (o : V) : M α := do raise (← newExc { cls := .keyE, args := [o] })

/-- `isinstance(e, ValueError)`: no modelled class derives from `ValueError` but itself. -/
def isValueErr (w : CW) : V → Bool
  | .exc j => (w.ex j).cls == .valueE
  | _ => false

section
variable (P : Ops)

/-! ## The queue -/

/-- **`Queue._wakeup_next(self._getters)`** (`queues.py:70-76`): while the deque is not empty,
`popleft()` its first future (read now) and test `waiter.done()`; the first not done gets
`waiter.set_result(None)` and the loop ends. (Each popped future is gone from the deque even when
a later call raises.) -/
def wakeupNext (n : Nat) : Nat → M Unit
  | 0 => fuel
  | k + 1 => do
    match (← getAC n).q.getters with
    | [] => pure ()
    | g :: rest => do
      modQ n fun q => { q with getters := rest, gst := q.gst + 1 }
      if !(← P.truth (← P.meth g .done [])) then do
        let _ ← P.meth g .setResult [.none]
        pure ()
      else wakeupNext n k

/-- **`Queue.put_nowait(item)`** (`queues.py:143-156`) on iterator `n`'s queue: not shut down, not
full (maxsize `0`); `_queue.append(item)`, `_unfinished_tasks += 1`, `_finished.clear()`, then
`_wakeup_next(self._getters)`. Returns `None`. -/
def qPutNowait (n : Nat) (item : V) : M Unit := do
  modQ n fun q => { q with items := q.items ++ [item] }
  modQ n fun q => { q with unf := q.unf + 1 }
  modQ n fun q => { q with finished := false }
  wakeupNext P n listFuel

/-- `repr(self)` of iterator `n`'s queue (`Queue.__repr__`/`_format`, `queues.py:78-96`):
`<Queue at 0x… maxsize=0` then ` _queue=[…]` (the `repr` of each item, in order) when there are
items, ` _getters[k]` when there are getters, ` tasks=k` when `_unfinished_tasks` is not `0`, and
`>`; the address is not rendered (`~`). -/
def qRepr (n : Nat) : M String := do
  let q := (← getAC n).q
  let items ← if q.items.isEmpty then pure "" else do
    let rs ← q.items.mapM P.repr
    pure s!" _queue=[{", ".intercalate rs}]"
  let q := (← getAC n).q
  let gs := if q.getters.isEmpty then "" else s!" _getters[{q.getters.length}]"
  let ts := if q.unf = 0 then "" else s!" tasks={q.unf}"
  pure s!"~<Queue at ~ maxsize=0{items}{gs}{ts}>"

/-- **`self._get_loop()`** (`mixins.py:13-21`) of iterator `n`'s queue: the running loop (`None`
when there is none); `_loop`, when `None`, becomes it; then a running loop that is not `_loop`
raises `RuntimeError(f'{self!r} is bound to a different event loop')`. -/
def qGetLoop (n : Nat) : M V := do
  let loop := (← getW).running
  if (← getAC n).q.loop = .none then modQ n fun q => { q with loop := loop } else pure ()
  if !pyIs (← getW) loop (← getAC n).q.loop then do
    let r ← qRepr P n
    raiseNew .runtime s!"{r} is bound to a different event loop"
  else pure loop

/-- **`self._getters.remove(getter)`** (`deque_remove_impl`): each item `x` of the deque in order,
`x == getter` (`PyObject_RichCompareBool`: identity, then `==` and its truth), its exception
propagating; a deque whose state changed meanwhile raises `IndexError('deque mutated during
iteration')`; the first equal item is deleted; none: `ValueError('deque.remove(x): x not in
deque')`. -/
def dqRemove (n : Nat) (v : V) (st : Nat) : Nat → List V → M Unit
  | _, [] => raiseNew .valueE "deque.remove(x): x not in deque"
  | i, x :: xs => do
    let c ← cmpBool P cmpFuel x v
    if (← getAC n).q.gst ≠ st then raiseNew .indexE "deque mutated during iteration"
    else if c then modQ n fun q => { q with getters := q.getters.eraseIdx i, gst := q.gst + 1 }
    else dqRemove n v st (i + 1) xs

/-- The `except:` of `Queue.get` (`queues.py:188-200`) for the exception `e` raised at
`await getter`: `getter.cancel()`; `self._getters.remove(getter)` with a `ValueError` ignored;
then, when the queue is not empty and `getter.cancelled()` is false, `_wakeup_next(self._getters)`;
then `e` is re-raised. -/
def qgFail (n : Nat) (getter e : V) : M Step := do
  let _ ← P.meth getter .cancel []
  let a ← getAC n
  match ← capture (dqRemove P n getter a.q.gst 0 a.q.getters) with
  | .ok _ => pure ()
  | .error x => if isValueErr (← getW) x then pure () else raise x
  if (← getAC n).q.items ≠ [] then do
    if !(← P.truth (← P.meth getter .cancelled [])) then wakeupNext P n listFuel else pure ()
  else pure ()
  raise e

/-- **`Queue.get_nowait()`** (`queues.py:203-217`) on a queue that is not empty: `popleft()`, then
`_wakeup_next(self._putters)` (empty: nothing); the item is returned. -/
def qGetNowait (n : Nat) : M V := do
  match (← getAC n).q.items with
  | x :: rest => do
    modQ n fun q => { q with items := rest }
    pure x
  | [] => raiseNew0 .modelFuel

/-- **`Queue.get()`** of iterator `n`'s queue from the top of its `while self.empty()` loop
(`queues.py:184-201`): not empty: `return self.get_nowait()`; empty (not shut down):
`self._get_loop().create_future()`, appended to `_getters`, then `await getter`: suspended there,
finished (back to the loop test), or raised (`qgFail`). -/
def qgLoop (n : Nat) : Nat → M Step
  | 0 => fuel
  | k + 1 => do
    if (← getAC n).q.items ≠ [] then do pure (.ret (← qGetNowait n))
    else do
      let loop ← qGetLoop P n
      let getter ← P.meth loop .createFuture []
      modQ n fun q => { q with getters := q.getters ++ [getter], gst := q.gst + 1 }
      match ← capture (awaitFirst P getter) with
      | .ok (it, .inl y) => pure (.yld y (.qgAw it getter n))
      | .ok (_, .inr _) => qgLoop n k
      | .error e => qgFail P n getter e

def qgResume (st : FrSt) (r : Res) : M Step :=
  match st with
  | .qgAw it getter n => do
    match ← capture (awaitAgain P it r) with
    | .ok (it, .inl y) => pure (.yld y (.qgAw it getter n))
    | .ok (_, .inr _) => qgLoop P n listFuel
    | .error e => qgFail P n getter e
  | _ => fuel

/-! ## `_AsCompletedIterator` -/

/-- `self._todo_left` (`AttributeError` while unbound). -/
def acLeft (n : Nat) : M Int := do
  match (← getAC n).left with
  | some l => pure l
  | none => attrErr (.aci n) "_todo_left"

/-- `self._todo` (`AttributeError` while unbound). -/
def acTodo (n : Nat) : M Nat := do
  match (← getAC n).todo with
  | some t => pure t
  | none => attrErr (.aci n) "_todo"

/-- The rest of `_wait_for_one` after `f = await self._done.get()` (`tasks.py:630-639`), from the
outcome of the `await`: suspended in it; finished with `f`: `None` raises `TimeoutError()`, else
`f.result()` when `resolve`, `f` itself otherwise; raised `e` (the bare `except:` catches every
exception): `self._todo_left += 1`, then `e` re-raised. -/
def acwAfter (n : Nat) (resolve : Bool) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.awAw it n resolve))
  | .ok (_, .inr f) => do
    if f = .none then raiseNew0 .timeoutE
    else if resolve then do pure (.ret (← P.meth f .result []))
    else pure (.ret f)
  | .error e => do
    let l ← acLeft n
    modAC n fun a => { a with left := some (l + 1) }
    raise e

/-- **`_wait_for_one(resolve)`** of iterator `n` from its first line (`tasks.py:627-632`):
`self._done.get()` (a new `Queue.get` coroutine) awaited inside the `try`. -/
def acwStart (n : Nat) (resolve : Bool) : M Step := do
  let g ← newFrame (.qGet n)
  acwAfter P n resolve (← capture (awaitFirst P g))

def acwResume (st : FrSt) (r : Res) : M Step :=
  match st with
  | .awAw it n resolve => do acwAfter P n resolve (← capture (awaitAgain P it r))
  | _ => fuel

/-- `return await self._wait_for_one()` (`tasks.py:602`), from the outcome of the `await`. -/
def anAfter (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.anAw it))
  | .ok (_, .inr v) => pure (.ret v)
  | .error e => raise e

/-- **`__anext__()`** of iterator `n` from its first line (`tasks.py:597-602`): `_todo_left`
(missing: `AttributeError`) of `0` raises `StopAsyncIteration()`; not `> 0` fails the `assert`;
else `self._todo_left -= 1`, and `self._wait_for_one()` (a new coroutine, `resolve=False`) is
awaited. -/
def anStart (n : Nat) : M Step := do
  let l ← acLeft n
  if l = 0 then raiseNew0 .stopAsyncIteration
  else if ¬(l > 0) then raiseNew0 .assertion
  else do
    modAC n fun a => { a with left := some (l - 1) }
    let g ← newFrame (.acWait n false)
    anAfter (← capture (awaitFirst P g))

def anResume (st : FrSt) (r : Res) : M Step :=
  match st with
  | .anAw it => do anAfter (← capture (awaitAgain P it r))
  | _ => fuel

/-- **`__next__()`** of iterator `n` (`tasks.py:604-609`): `_todo_left` of `0` raises
`StopIteration()`; not `> 0` fails the `assert`; else `self._todo_left -= 1`, and the new
coroutine object `self._wait_for_one(resolve=True)` is returned, not started. -/
def acNext (n : Nat) : M V := do
  let l ← acLeft n
  if l = 0 then raiseNew0 .stopIteration
  else if ¬(l > 0) then raiseNew0 .assertion
  else do
    modAC n fun a => { a with left := some (l - 1) }
    newFrame (.acWait n true)

/-- `self._todo.remove(f)` on the set object `t` (`set_remove`). -/
def setRemove (t : Nat) (f : V) : M Unit := do
  let w ← getW
  let h ← match f with
    | .set i => match setContentsHash w (w.sets i) with
      | .ok h => pure h
      | .error _ => fuel
    | _ => keyHash "set element" (qualTypeName w f) f
  let w ← getW
  match ← probe id true (cmpBool P cmpFuel) f (cands w .res id h (w.sets t)) with
  | some p => modW fun w => { w with sets := upd w.sets t ((w.sets t).eraseIdx p.1), lay := w.lay + 1 }
  | none => raiseKeyErr f

/-- **`_handle_completion(f)`** of iterator `n` (`tasks.py:618-625`): `self._todo` (missing:
`AttributeError`) empty returns at once; else `self._todo.remove(f)`,
`futures.future_discard_from_awaited_by(f, self._cur_task)`, `self._done.put_nowait(f)`, then,
when `_todo` is now empty and `_timeout_handle` is not `None`, `self._timeout_handle.cancel()`.
Returns `None`. -/
def acHandleCompletion (E : Env) (n : Nat) (f : V) : M V := do
  let t ← acTodo n
  if (← getW).sets t = [] then pure .none
  else do
    setRemove P t f
    let _ ← E.disc f (← getAC n).cur
    qPutNowait P n f
    if (← getW).sets t = [] ∧ (← getAC n).th ≠ .none then do
      let _ ← P.meth (← getAC n).th .cancel []
      pure .none
    else pure .none

/-- The steps of `for f in self._todo: …` over the set `t` whose members were `s0` when the loop
started (`setiter_iternext`), from position `i`: a size different from `s0`'s raises
`RuntimeError('Set changed size during iteration')`; other members of the same size are out of
scope; past the end the loop ends. -/
def setIterLoop (t : Nat) (s0 : List V) (body : V → M Unit) : Nat → Nat → M Unit
  | _, 0 => fuel
  | i, k + 1 => do
    let cur := (← getW).sets t
    if cur.length ≠ s0.length then raiseNew .runtime "Set changed size during iteration"
    else if cur ≠ s0 then fuel
    else match s0[i]? with
      | some f => do
        body f
        setIterLoop t s0 body (i + 1) k
      | none => pure ()

/-- The body of `_handle_timeout`'s loop (`tasks.py:613-615`):
`f.remove_done_callback(self._handle_completion)`,
`futures.future_discard_from_awaited_by(f, self._cur_task)`, `self._done.put_nowait(None)`. -/
def htBody (E : Env) (n : Nat) (f : V) : M Unit := do
  let _ ← P.meth f .removeDoneCallback [.bound (.aci n) .handleCompletion]
  let _ ← E.disc f (← getAC n).cur
  qPutNowait P n .none

/-- **`_handle_timeout()`** of iterator `n` (`tasks.py:611-616`): `self._todo` (missing:
`AttributeError`), the loop over it, then `self._todo.clear()`. Returns `None`. -/
def acHandleTimeout (E : Env) (n : Nat) : M V := do
  let t ← acTodo n
  let s0 := (← getW).sets t
  setIterLoop t s0 (htBody P E n) 0 (s0.length + 1)
  let t ← acTodo n
  modW fun w => { w with sets := upd w.sets t [], lay := w.lay + 1 }
  pure .none

/-- The set comprehension's loop (`tasks.py:580`): `ensure_future(aw, loop=loop)` for each member
in order and `todo.add(result)` (`setAdd`). -/
def acTodoL (loop : V) : List V → List V → M (List V)
  | acc, [] => pure acc
  | acc, aw :: rest => do
    let f ← ensureFuture P aw loop
    match ← setAdd P .res acc f with
    | some ys => do
      modW fun w => { w with lay := w.lay + 1 }
      acTodoL loop ys rest
    | none => acTodoL loop acc rest

/-- `for f in todo: f.add_done_callback(self._handle_completion);
futures.future_add_to_awaited_by(f, self._cur_task)` (`tasks.py:581-583`), `_cur_task` read at each
step. -/
def acAddEach (E : Env) (n : Nat) : List V → M Unit
  | [] => pure ()
  | f :: fs => do
    let _ ← P.meth f .addDoneCallback [.bound (.aci n) .handleCompletion]
    let _ ← E.add f (← getAC n).cur
    acAddEach E n fs

/-- **`_AsCompletedIterator.__init__(aws, timeout)`** of the new object `n` from its third line
(`tasks.py:578-589`): `events.get_event_loop()`, `self._cur_task = current_task()`, `set(aws)`,
the set comprehension (`acTodoL`) giving the new set `todo` (stored in the order of its first
iteration), the loop adding `self._handle_completion` and the awaited-by edge to each member, then,
when `todo` is not empty and `timeout is not None`,
`self._timeout_handle = loop.call_later(timeout, self._handle_timeout)`; then `self._todo = todo`
and `self._todo_left = len(todo)`. -/
def acInit (E : Env) (n : Nat) (aws timeout : V) : M Unit := do
  let loop ← P.getEventLoop
  let cur ← E.cur
  modAC n fun a => { a with cur := cur }
  let s ← setOf P aws
  let xs ← acTodoL P loop [] (← setElems s)
  let w ← getW
  let ys := iterOrder w w.nit xs
  modW fun w => { w with nit := w.nit + 1 }
  let todo ← newSetOf ys
  acAddEach P E n ys
  if ys ≠ [] ∧ timeout ≠ .none then do
    let h ← P.meth loop .callLater [timeout, .bound (.aci n) .handleTimeout]
    modAC n fun a => { a with th := h }
  else pure ()
  match todo with
  | .set t => modAC n fun a => { a with todo := some t }
  | _ => pure ()
  modAC n fun a => { a with left := some ys.length }

/-- **`as_completed(fs, *, timeout=None)`** (`tasks.py:642-695`): `inspect.isawaitable(fs)` raises
`TypeError(f"expects an iterable of awaitables, not {type(fs).__name__}")`; else
`_AsCompletedIterator(fs, timeout)` (a new object, `__init__`), returned. -/
def asCompleted (E : Env) (fs timeout : V) : M V := do
  if isAwaitableIn (← getW) fs then do
    let w ← getW
    raiseNew .typeE s!"expects an iterable of awaitables, not {typeName w fs}"
  else do
    let n ← newAC
    acInit P E n fs timeout
    pure (.aci n)

end

end PyLean.AsyncioFut.H
