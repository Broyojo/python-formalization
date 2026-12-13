import PyLean.AsyncioFut.TaskFrame

/-!
# `tasks.py` group 5 (CPython 3.15.2): `shield` and `gather`

`shield` (`tasks.py:942-1016`) with its closures `_clear_awaited_by_callback` (`:987-988`),
`_inner_done_callback` (`:990-1001`) and `_outer_done_callback` (`:1003-1008`); `gather`
(`:796-939`) with its closure `_done_callback` (`:838-897`), over the world of `HModel.lean`.
Both are plain functions (no frame): they return a future at once and do the rest in callbacks.

**Cells.** A name a nested function uses is a cell of the enclosing call (`LOAD_DEREF`/
`STORE_DEREF` in both), and a cell can be rebound from outside (`fn.__closure__[i].cell_contents =
x`), so every use reads the cell (`CW.scl`, `CW.gcl`). A parameter of a nested function shadows a
cell of the same name: `_inner_done_callback(inner)` and `_clear_awaited_by_callback(inner)` see
their argument, `_outer_done_callback(outer)` its argument. The cells are allocated at the first
`def` (no code runs between the `def`s, and no closure exists before them to see the cells).
`gather`'s `_done_callback(fut, cur_task=cur_task)` takes `cur_task` as a default argument, fixed at
the `def` (`GCl.cur`; scope: `__defaults__` is not rebound).

**3.15 changes** (vs `vendor/cpython-3.14`): `shield`'s `_outer_done_callback` no longer adds
`_log_on_exception` (removed with that function) but removes `_clear_awaited_by_callback` and
discards the awaited-by edge when `cur_task` is not `None` (`:1006-1008`); `gather`'s
`_done_callback` calls `_discard_awaited_by(children, cur_task)` before `outer.set_exception(exc)`
on both early-exception paths (`:857-858, 864`, gh-157213).

**Module globals.** `futures.future_add_to_awaited_by`, `future_discard_from_awaited_by`,
`current_task` are the `Env` (`TaskG3Model.lean`; `current_task(loop)` is `Env5.curL`);
`ensure_future`, `_discard_awaited_by`, `_GatheringFuture`, `events.get_event_loop`
(`Ops.getEventLoop`), `events._get_running_loop` (the C function: `CW.running`, no user code) and
`exceptions.CancelledError` are the originals. `_GatheringFuture(children, loop=loop)` allocates an
object of that class (`newGFObj`) and runs its `__init__` (`gfInit`, `TaskG2Model.lean`).

**`arg_to_fut`** is a `dict` local to the call (no other code can reach it), kept as its entries;
its lookups are those of `TaskHash.lean` in table `Tbl.gat n`: `arg not in arg_to_fut`
(`dict_contains`, `Objects/dictobject.c:5235-5245`), `arg_to_fut[arg] = fut` (hash and lookup
again; a found entry keeps its key and takes the value) and `arg_to_fut[arg]` (`KeyError(arg)` when
the lookup finds nothing), each hashing the key (`TypeError("cannot use '<type>' as a dict key
(...)")`) and running `__eq__` at every visited entry of equal hash.
-/

namespace PyLean.AsyncioFut.H

/-- The module globals of group 5: those of `Env`, and `current_task(loop)` with an explicit
loop. -/
structure Env5 extends Env where
  curL : V → M V

def getSCl (n : Nat) : M SCl := fun w => (w, .ok (w.scl n))
def modSCl (n : Nat) (g : SCl → SCl) : M Unit :=
  fun w => ({ w with scl := upd w.scl n (g (w.scl n)) }, .ok ())
/-- The closures of a `shield` call: new cells holding `inner`, `outer`, `cur_task` and the
function objects `_inner_done_callback`, `_clear_awaited_by_callback`; `n` returned. -/
def newSCl (inner outer cur : V) : M Nat := fun w =>
  let c : SCl := { inner := inner, outer := outer, cur := cur, innerCb := .shInner w.nscl,
                   clearCb := .shClear w.nscl }
  ({ w with scl := upd w.scl w.nscl c, nscl := w.nscl + 1 }, .ok w.nscl)

def getGCl (n : Nat) : M GCl := fun w => (w, .ok (w.gcl n))
def modGCl (n : Nat) (g : GCl → GCl) : M Unit :=
  fun w => ({ w with gcl := upd w.gcl n (g (w.gcl n)) }, .ok ())
def newGCl (c : GCl) : M Nat :=
  fun w => ({ w with gcl := upd w.gcl w.ngcl c, ngcl := w.ngcl + 1 }, .ok w.ngcl)

/-- `[]`, a new `list` object. -/
def newLst (xs : List V) : M V := fun w =>
  ({ w with lists := upd w.lists w.nlists xs, nlists := w.nlists + 1 }, .ok (.lst w.nlists))

/-- `l.append(x)` on a `list` object (`list_append`, no user code); scope: the cell `children`
holds a `list` (anything else exhausts the model's fuel). -/
def lstAppend (l x : V) : M Unit :=
  match l with
  | .lst c => modW fun w => { w with lists := upd w.lists c (w.lists c ++ [x]) }
  | _ => fuel

/-- `_GatheringFuture.__new__`: a new object of that class with the class defaults. -/
def allocGF : M Nat := fun w =>
  ({ w with af := upd w.af w.naf { name := "_GatheringFuture" }, gf := upd w.gf w.naf { isGF := true },
            naf := w.naf + 1 }, .ok w.naf)

section
variable (P : Ops)

/-! ## `shield(arg)` (`tasks.py:942-1016`) -/

/-- **`_clear_awaited_by_callback(inner)`** (`tasks.py:987-988`) of `shield` call `n`:
`futures.future_discard_from_awaited_by(inner, cur_task)`, `inner` its argument, `cur_task` the
cell. Returns `None`. -/
def shClearCb (E : Env5) (n : Nat) (inner : V) : M V := do
  let _ ← E.disc inner (← getSCl n).cur
  pure .none

/-- **`_inner_done_callback(inner)`** (`tasks.py:990-1001`) of `shield` call `n`, `inner` its
argument, `outer` the cell (read at each use): `outer.cancelled()` true returns at once; else
`inner.cancelled()` true gives `outer.cancel()`; else `exc = inner.exception()`, then
`outer.set_exception(exc)` when `exc is not None`, else `outer.set_result(inner.result())`.
Returns `None`. -/
def shInnerCb (n : Nat) (inner : V) : M V := do
  if ← P.truth (← P.meth (← getSCl n).outer .cancelled []) then pure .none
  else if ← P.truth (← P.meth inner .cancelled []) then do
    let _ ← P.meth (← getSCl n).outer .cancel []
    pure .none
  else do
    let exc ← P.meth inner .exception []
    if exc ≠ .none then do
      let _ ← P.meth (← getSCl n).outer .setException [exc]
      pure .none
    else do
      let o := (← getSCl n).outer
      let r ← P.meth inner .result []
      let _ ← P.meth o .setResult [r]
      pure .none

/-- **`_outer_done_callback(outer)`** (`tasks.py:1003-1008`) of `shield` call `n`, `outer` its
argument (unused), `inner`, `_inner_done_callback`, `cur_task` and `_clear_awaited_by_callback` the
cells: when `inner.done()` is false, `inner.remove_done_callback(_inner_done_callback)`, and, when
`cur_task is not None`, `inner.remove_done_callback(_clear_awaited_by_callback)` and
`futures.future_discard_from_awaited_by(inner, cur_task)`. Returns `None`. -/
def shOuterCb (E : Env5) (n : Nat) (_outer : V) : M V := do
  if !(← P.truth (← P.meth (← getSCl n).inner .done [])) then do
    let c ← getSCl n
    let _ ← P.meth c.inner .removeDoneCallback [(← getSCl n).innerCb]
    if (← getSCl n).cur ≠ .none then do
      let c ← getSCl n
      let _ ← P.meth c.inner .removeDoneCallback [(← getSCl n).clearCb]
      let c ← getSCl n
      let _ ← E.disc c.inner (← getSCl n).cur
      pure .none
    else pure .none
  else pure .none

/-- `if loop is not None and (cur_task := current_task(loop)) is not None:
futures.future_add_to_awaited_by(inner, cur_task)`, `else: cur_task = None` (`tasks.py:982-985`):
the value of `cur_task`. -/
def shCur (E : Env5) (inner loop : V) : M V :=
  if loop ≠ .none then do
    let c ← E.curL loop
    if c ≠ .none then do
      let _ ← E.add inner c
      pure c
    else pure .none
  else pure .none

/-- `if cur_task is not None: inner.add_done_callback(_clear_awaited_by_callback)`
(`tasks.py:1010-1011`), each name read from its cell. -/
def shAddClear (n : Nat) : M Unit := do
  if (← getSCl n).cur ≠ .none then do
    let c ← getSCl n
    let _ ← P.meth c.inner .addDoneCallback [(← getSCl n).clearCb]
    pure ()
  else pure ()

/-- **`shield(arg)`** (`tasks.py:942-1016`): `inner = ensure_future(arg)`; `inner.done()` true
returns `inner`; else `loop = futures._get_loop(inner)`, `outer = loop.create_future()`; when `loop
is not None` and `cur_task := current_task(loop)` is not `None`,
`futures.future_add_to_awaited_by(inner, cur_task)`, else `cur_task = None`; the three closures;
when `cur_task is not None`, `inner.add_done_callback(_clear_awaited_by_callback)`; then
`inner.add_done_callback(_inner_done_callback)`, `outer.add_done_callback(_outer_done_callback)`,
and `outer` is returned. Every name but `loop` and `_outer_done_callback` is a cell, read through
the cell after the `def`s. -/
def shieldF (E : Env5) (arg : V) : M V := do
  let inner ← ensureFuture P arg .none
  if ← P.truth (← P.meth inner .done []) then pure inner
  else do
    let loop ← getLoopH P inner
    let outer ← P.meth loop .createFuture []
    let cur ← shCur E inner loop
    let n ← newSCl inner outer cur
    shAddClear P n
    let c ← getSCl n
    let _ ← P.meth c.inner .addDoneCallback [(← getSCl n).innerCb]
    let _ ← P.meth (← getSCl n).outer .addDoneCallback [.shOuter n]
    pure (← getSCl n).outer

/-! ## `gather(*coros_or_futures, return_exceptions=False)` (`tasks.py:796-939`) -/

/-- The value of entry `i` of a `dict` held as its entries. -/
def entVal (es : List (V × V)) (i : Nat) : V :=
  match es[i]? with
  | some e => e.2
  | none => .none

/-- `arg in arg_to_fut` (`dict_contains`): hash, then the lookup (identity, then `__eq__`). -/
def gContains (n : Nat) (es : List (V × V)) (k : V) : M Bool := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w (.gat n) Prod.fst h es) with
  | some _ => pure true
  | none => pure false

/-- `arg_to_fut[arg] = fut` (`setitem_take2_lock_held`, `insertdict`): hash, look up; a found
entry keeps its key and takes the value, else the pair is appended (a new layout). -/
def gSet (n : Nat) (es : List (V × V)) (k v : V) : M (List (V × V)) := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w (.gat n) Prod.fst h es) with
  | some p => pure (es.set p.1 (p.2.1, v))
  | none => do
    modW fun w => { w with lay := w.lay + 1 }
    pure (es ++ [(k, v)])

/-- `arg_to_fut[arg]` (`_PyDict_Subscript`): hash, look up, `KeyError(arg)` when nothing is
found. -/
def gGet (n : Nat) (es : List (V × V)) (k : V) : M V := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w (.gat n) Prod.fst h es) with
  | some p => pure (entVal es p.1)
  | none => raise (← newExc { cls := .keyE, args := [k] })

/-- `'' if fut._cancel_message is None else fut._cancel_message` (`tasks.py:880-881`). -/
def gdMsgDoc : Unit := ()

/-- One step of the result loop of `_done_callback` (`tasks.py:873-888`), the loop variable `fut`
rebound to the child: `fut.cancelled()` true gives `CancelledError('' if fut._cancel_message is
None else fut._cancel_message)` (the attribute read for the test and, when not `None`, again); else `fut.exception()`, and `fut.result()` when that is `None`;
`results.append(res)` on the list object `results`. The locals threaded are `fut`. -/
def gdMsg (child : V) : M V := do
  if (← P.getA child .cancelMessage) = .none then pure (.str "") else P.getA child .cancelMessage

/-- `res = fut.exception(); if res is None: res = fut.result()` (`tasks.py:883-885`). -/
def gdVal (child : V) : M V := do
  let r ← P.meth child .exception []
  if r = .none then P.meth child .result [] else pure r

def gdRes (results : V) (child : V) (_fut : V) : M V := do
  if ← P.truth (← P.meth child .cancelled []) then do
    let m ← gdMsg P child
    let res ← newExc { cls := .cancelled, args := [m] }
    lstAppend results res
    pure child
  else do
    let res ← gdVal P child
    lstAppend results res
    pure child

/-- `exc = <e>; _discard_awaited_by(children, cur_task); outer.set_exception(exc); return`
(`tasks.py:856-860, 862-866`). -/
def gdFail (E : Env5) (n : Nat) (cur exc : V) : M V := do
  discardAwaitedBy P E.disc (← getGCl n).children cur
  let _ ← P.meth (← getGCl n).outer .setException [exc]
  pure .none

/-- `if cur_task is not None: futures.future_discard_from_awaited_by(fut, cur_task)`
(`tasks.py:842-843`). -/
def gdDisc (E : Env5) (fut cur : V) : M Unit :=
  if cur ≠ .none then do
    let _ ← E.disc fut cur
    pure ()
  else pure ()

/-- `outer is None or outer.done()` (`tasks.py:845`), the cell read for each operand. -/
def gdStop (n : Nat) : M Bool := do
  if (← getGCl n).outer = .none then pure true
  else P.truth (← P.meth (← getGCl n).outer .done [])

/-- `if not fut.cancelled(): fut.exception()` then `return` (`tasks.py:846-849`). -/
def gdRetrieve (fut : V) : M V := do
  if !(← P.truth (← P.meth fut .cancelled [])) then do
    let _ ← P.meth fut .exception []
    pure .none
  else pure .none

/-- The `if not return_exceptions:` block (`tasks.py:851-866`): true when it returned. -/
def gdEarly (E : Env5) (n : Nat) (cur fut : V) : M Bool := do
  if !(← P.truth (← getGCl n).rexc) then do
    if ← P.truth (← P.meth fut .cancelled []) then do
      let exc ← P.meth fut .makeCancelledError []
      let _ ← gdFail P E n cur exc
      pure true
    else do
      let exc ← P.meth fut .exception []
      if exc ≠ .none then do
        let _ ← gdFail P E n cur exc
        pure true
      else pure false
  else pure false

/-- `if nfinished == nfuts:` and its block (`tasks.py:868-897`). -/
def gdAll (n : Nat) (fut : V) : M V := do
  if (← getGCl n).nfinished = (← getGCl n).nfuts then do
    let results ← newLst []
    let fut ← forEach P (← getGCl n).children fut (gdRes P results)
    if ← P.truth (← P.getA (← getGCl n).outer .cancelRequested) then do
      let exc ← P.meth fut .makeCancelledError []
      let _ ← P.meth (← getGCl n).outer .setException [exc]
      pure .none
    else do
      let _ ← P.meth (← getGCl n).outer .setResult [results]
      pure .none
  else pure .none

/-- **`_done_callback(fut, cur_task=cur_task)`** (`tasks.py:838-897`) of `gather` call `n`, cells
`CW.gcl n` (read at each use): `nfinished += 1`; `futures.future_discard_from_awaited_by(fut,
cur_task)` when `cur_task` (the default argument) is not `None`; when `outer is None or
outer.done()`: `fut.exception()` (to mark it retrieved) unless `fut.cancelled()`, and return; when
`not return_exceptions`: a cancelled `fut` gives `exc = fut._make_cancelled_error()`, else `exc =
fut.exception()`, and a non-`None` `exc` is put on `outer` after `_discard_awaited_by(children,
cur_task)`; then, when `nfinished == nfuts`, a new list `results` filled by the loop over
`children` (`gdRes`), and `outer.set_exception(fut._make_cancelled_error())` (for the loop's last
`fut`) when `outer._cancel_requested` is true, else `outer.set_result(results)`. Returns `None`. -/
def gdCb (E : Env5) (n : Nat) (fut : V) : M V := do
  modGCl n fun c => { c with nfinished := c.nfinished + 1 }
  let cur := (← getGCl n).cur
  gdDisc E fut cur
  let stop ← gdStop P n
  if stop then gdRetrieve P fut
  else do
    let early ← gdEarly P E n cur fut
    if early then pure .none
    else gdAll P n fut

/-- The locals of `gather`'s argument loop: `loop`, the entries of `arg_to_fut`, `done_futs`. -/
structure GSt where
  loop : V
  es : List (V × V)
  dones : List V

/-- `if loop is None: loop = futures._get_loop(fut)` (`tasks.py:908-909`). -/
def gLoop (loop fut : V) : M V :=
  if loop = .none then getLoopH P fut else pure loop

/-- `if fut is not arg: fut._log_destroy_pending = False` (`tasks.py:910-915`). -/
def gNoLog (fut arg : V) : M Unit := do
  if !pyIs (← getW) fut arg then P.setA fut .logDestroy (.bool false) else pure ()

/-- `if cur_task is not None: futures.future_add_to_awaited_by(fut, cur_task)` (`tasks.py:921-922`). -/
def gAddAw (E : Env5) (fut cur : V) : M Unit :=
  if cur ≠ .none then do
    let _ ← E.add fut cur
    pure ()
  else pure ()

/-- `if cur_task is not None: futures.future_add_to_awaited_by(fut, cur_task)` then
`fut.add_done_callback(_done_callback)` (`tasks.py:921-923`). -/
def gWatch (E : Env5) (n : Nat) (cur fut : V) : M Unit := do
  gAddAw E fut cur
  let _ ← P.meth fut .addDoneCallback [.gDone n]
  pure ()

/-- `if fut.done(): done_futs.append(fut) else: …` (`tasks.py:918-923`): the new `done_futs`. -/
def gDoneOrWatch (E : Env5) (n : Nat) (cur fut : V) (dones : List V) : M (List V) := do
  if ← P.truth (← P.meth fut .done []) then pure (dones ++ [fut])
  else do
    gWatch P E n cur fut
    pure dones

/-- One iteration of `gather`'s argument loop (`tasks.py:905-929`) for gather call `n`
(`cur_task` the plain local `cur`). -/
def gArg (E : Env5) (n : Nat) (cur : V) (arg : V) (s : GSt) : M GSt := do
  if !(← gContains P n s.es arg) then do
    let fut ← ensureFuture P arg s.loop
    let loop ← gLoop P s.loop fut
    gNoLog P fut arg
    modGCl n fun c => { c with nfuts := c.nfuts + 1 }
    let es ← gSet P n s.es arg fut
    let dones ← gDoneOrWatch P E n cur fut s.dones
    lstAppend (← getGCl n).children fut
    pure { loop := loop, es := es, dones := dones }
  else do
    let fut ← gGet P n s.es arg
    lstAppend (← getGCl n).children fut
    pure s

/-- `for fut in done_futs: _done_callback(fut)` (`tasks.py:937-938`). -/
def gDones (E : Env5) (n : Nat) : List V → M Unit
  | [] => pure ()
  | f :: fs => do
    let _ ← gdCb P E n f
    gDones E n fs

/-- `cur_task = current_task(loop)` when `loop is not None`, else `None` (`tasks.py:832-836`). -/
def gCur (E : Env5) (loop : V) : M V :=
  if loop ≠ .none then E.curL loop else pure .none

/-- **`gather(*coros_or_futures, return_exceptions=False)`** (`tasks.py:796-939`): no arguments:
`events.get_event_loop()`, `loop.create_future()`, `outer.set_result([])` (a new list), `outer`
returned. Otherwise `loop = events._get_running_loop()`, `cur_task = current_task(loop)` when
`loop` is not `None`; the closure `_done_callback`; `arg_to_fut = {}`, `children = []`, `nfuts = 0`,
`nfinished = 0`, `done_futs = []`, `outer = None`; the argument loop (`gArg`) over the tuple; `outer
= _GatheringFuture(children, loop=loop)`; `_done_callback(fut)` for each of `done_futs`; `outer`
returned (read from its cell). -/
def gatherF (E : Env5) (args : List V) (rexc : V) : M V := do
  match args with
  | [] => do
    let loop ← P.getEventLoop
    let outer ← P.meth loop .createFuture []
    let _ ← P.meth outer .setResult [← newLst []]
    pure outer
  | args => do
    let loop := (← getW).running
    let cur ← gCur E loop
    let w ← getW
    let n := w.ngcl
    let ch ← newLst []
    let _ ← newGCl { nfinished := 0, nfuts := 0, outer := .none, children := ch, rexc := rexc, cur := cur }
    let s ← listFold (gArg P E n cur) args { loop := loop, es := [], dones := [] }
    let ch := (← getGCl n).children
    let i ← allocGF
    gfInit P i ch s.loop
    modGCl n fun c => { c with outer := .afut i }
    gDones P E n s.dones
    pure (← getGCl n).outer

end

end PyLean.AsyncioFut.H
