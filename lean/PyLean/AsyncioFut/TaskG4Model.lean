import PyLean.AsyncioFut.TaskG3Model

/-!
# `tasks.py` group 4, coroutines (CPython 3.15.2): `wait` and `_wait`

`wait` (`tasks.py:414-441`), `_wait` (`:497-542`) with its closure `_on_completion` (`:510-521`),
over the world of `HModel.lean` and the frame model of `TaskG3Model.lean` (a body is a piece from
the first line to the first suspension, `…Start`, and pieces from each suspension point,
`…Resume`; a `try/finally` is a continuation applied to every outcome of the `await` it guards).

**Sets.** `wait` builds `set(fs)` (`set_update_local`, `Objects/setobject.c:1258-1283`): from a
`set` or `frozenset` its entries are copied with their stored hashes and no user code
(`set_merge_lock_held`); from any other iterable each element, in iteration order, is hashed and
inserted (`set_add_key`, `setAdd`; for a `list` the list iterator re-reads the list at each step,
`forEach`). A set's iteration order is a world parameter (`CW.irank`, one rank per iteration,
`iterOrder`): the new set is stored in the order of its first iteration, and it is never changed
afterwards (no user code can reach it: it is a local of `wait` and `_wait`, and the closure does not
capture it), so every later iteration visits the members in that same stored order. `_wait`
takes a `set` object (its only caller passes this one) and iterates `CW.sets` in stored order; an
argument that is not a `set` object is out of scope (model fuel).

**Comparisons.** `return_when not in (FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED)` is
`tuple_contains` (`Objects/tupleobject.c:424-432`): `PyObject_RichCompareBool(item, return_when,
Py_EQ)` for each item in order, stopping at the first true one (`cmpBool`, `TaskHash.lean`: identity,
then `do_richcompare` with `str.__eq__` and the reflected `type(return_when).__eq__`, then the truth
of the result). `return_when == FIRST_COMPLETED` in `_on_completion` is `PyObject_RichCompare`
(`richCmp`, no identity shortcut), and the `if` takes the truth of its result (`Ops.truth`). The
three constants are the `str`s `'FIRST_COMPLETED'`, `'FIRST_EXCEPTION'`, `'ALL_COMPLETED'`
(`concurrent/futures/_base.py:14-16`, `tasks.py:409-411`).

**Scope.** `f'Invalid return_when value: {return_when}'` formats with `format(return_when, '')`,
which is `str(return_when)` unless the class defines its own `__format__` (out of scope: `pyStr`).
`futures.isfuture` is `base_futures.isfuture` (`isfuture`), `coroutines.iscoroutine` is
`isCoroutine`; `assert` statements run (no `-O`).
-/

namespace PyLean.AsyncioFut.H

def getWCl (n : Nat) : M WCl := fun w => (w, .ok (w.wcl n))
def modWCl (n : Nat) (g : WCl → WCl) : M Unit :=
  fun w => ({ w with wcl := upd w.wcl n (g (w.wcl n)) }, .ok ())

/-- Defining `_on_completion` (`MAKE_FUNCTION` with its closure cells): a new function object
`V.onCompl n`, `n` returned. -/
def newWCl (c : WCl) : M Nat :=
  fun w => ({ w with wcl := upd w.wcl w.nwcl c, nwcl := w.nwcl + 1 }, .ok w.nwcl)

/-- The members of a `set` object in iteration order (see the module docstring). -/
def setElems (fs : V) : M (List V) :=
  match fs with
  | .set s => fun w => (w, .ok (w.sets s))
  | _ => fuel

section
variable (P : Ops)

/-! ## `_wait(fs, timeout, return_when, loop)` (`tasks.py:497-542`) -/

/-- `if return_when == c` (`richCmp`, then the truth of the result). -/
def rwIs (rw : V) (c : String) : M Bool := do
  P.truth (← richCmp P (cmpBool P cmpFuel) rw (.str c))

/-- **`_on_completion(f)`** (`tasks.py:510-521`), the closure of `_wait` call `n`: `counter -= 1`
(the cell); then the condition in Python's order, `counter <= 0 or return_when == FIRST_COMPLETED
or return_when == FIRST_EXCEPTION and (not f.cancelled() and f.exception() is not None)`, each
operand evaluated only when the ones before it leave the answer open; if true,
`timeout_handle.cancel()` (when not `None`) and, if `not waiter.done()`, `waiter.set_result(None)`;
then `futures.future_discard_from_awaited_by(f, cur_task)` in every case. Every name of `_wait` is
read from its cell where the source names it (`LOAD_DEREF`). Returns `None`. `ocWake` is the part
after the condition (`tasks.py:517-521`). -/
def ocWake (E : Env) (n : Nat) (f : V) (fire : Bool) : M V := do
  if fire then do
    if (← getWCl n).h ≠ .none then do
      let _ ← P.meth (← getWCl n).h .cancel []
      pure ()
    else pure ()
    if !(← P.truth (← P.meth (← getWCl n).waiter .done [])) then do
      let _ ← P.meth (← getWCl n).waiter .setResult [.none]
      pure ()
    else pure ()
  else pure ()
  let _ ← E.disc f (← getWCl n).cur
  pure .none

/-- The condition of `tasks.py:513-516`, after `counter -= 1`. -/
def ocCond (n : Nat) (f : V) : M Bool := do
  if (← getWCl n).counter ≤ 0 then pure true
  else if ← rwIs P (← getWCl n).rw "FIRST_COMPLETED" then pure true
  else if ← rwIs P (← getWCl n).rw "FIRST_EXCEPTION" then do
    if ← P.truth (← P.meth f .cancelled []) then pure false
    else do
      let x ← P.meth f .exception []
      pure (x ≠ .none)
  else pure false

def onCompletion (E : Env) (n : Nat) (f : V) : M V := do
  modWCl n fun c => { c with counter := c.counter - 1 }
  ocWake P E n f (← ocCond P n f)

/-- `for f in fs: f.add_done_callback(_on_completion); futures.future_add_to_awaited_by(f,
cur_task)` (`tasks.py:523-525`), `cur_task` read from its cell at each step. -/
def wtAddEach (E : Env) (n : Nat) : List V → M Unit
  | [] => pure ()
  | f :: fs => do
    let _ ← P.meth f .addDoneCallback [.onCompl n]
    let _ ← E.add f (← getWCl n).cur
    wtAddEach E n fs

/-- `for f in fs: f.remove_done_callback(_on_completion);
futures.future_discard_from_awaited_by(f, cur_task)` (`tasks.py:532-534`). -/
def wtRemEach (E : Env) (n : Nat) : List V → M Unit
  | [] => pure ()
  | f :: fs => do
    let _ ← P.meth f .removeDoneCallback [.onCompl n]
    let _ ← E.disc f (← getWCl n).cur
    wtRemEach E n fs

/-- `s.add(f)` on the `set` object `s` (`setAdd`). -/
def setAddTo (s : Nat) (f : V) : M Unit := do
  match ← setAdd P .res ((← getW).sets s) f with
  | some xs => modW fun w => { w with sets := upd w.sets s xs, lay := w.lay + 1 }
  | none => pure ()

/-- `for f in fs: if f.done(): done.add(f) else: pending.add(f)` (`tasks.py:537-541`). -/
def wtPart (d p : Nat) : List V → M Unit
  | [] => pure ()
  | f :: fs => do
    if ← P.truth (← P.meth f .done []) then setAddTo P d f else setAddTo P p f
    wtPart d p fs

/-- The `finally` of `tasks.py:529-534`: `timeout_handle.cancel()` when not `None` (the cell read
for the test and again for the call), then the loop over `fs`. -/
def wtFinally (E : Env) (fs : V) (n : Nat) : M Unit := do
  if (← getWCl n).h ≠ .none then do
    let _ ← P.meth (← getWCl n).h .cancel []
    pure ()
  else pure ()
  wtRemEach P E n (← setElems fs)

/-- The `try: await waiter / finally: …` of `tasks.py:527-534` and what follows (`:536-542`), from
the outcome of the `await`: suspended (the frame stays in the `try`); finished (the `finally`, then
`done, pending = set(), set()`, the partition, `return done, pending`); or raised `e` (the
`finally`, whose own exception replaces `e`, then `e`). -/
def wtAfter (E : Env) (fs : V) (n : Nat) (r : Except V (V × Sum V V)) : M Step :=
  match r with
  | .ok (it, .inl y) => pure (.yld y (.wtWait it fs n))
  | .ok (_, .inr _) => do
    wtFinally P E fs n
    let d ← allocSet
    let p ← allocSet
    wtPart P d p (← setElems fs)
    pure (.ret (.tup2 (.set d) (.set p)))
  | .error e => do
    wtFinally P E fs n
    raise e

/-- **`_wait(fs, timeout, return_when, loop)`** from its first line (`tasks.py:502-528`):
`assert fs` (`AssertionError('Set of Futures is empty.')`), `loop.create_future()`,
`loop.call_later(timeout, _release_waiter, waiter)` when `timeout is not None`, `len(fs)`,
`current_task()`, the closure (`def`, after which `_wait`'s cell variables are read through the
cells), the loop adding it to every member, then `await waiter` inside the `try`. -/
def wtStart (E : Env) (fs timeout rw loop : V) : M Step := do
  if !(← P.truth fs) then raiseNew .assertion "Set of Futures is empty."
  else do
    let waiter ← P.meth loop .createFuture []
    let h ← if timeout ≠ .none then P.meth loop .callLater [timeout, .releaseWaiterFn, waiter]
      else pure .none
    let counter := (← setElems fs).length
    let cur ← E.cur
    let n ← newWCl { counter := counter, rw := rw, h := h, waiter := waiter, cur := cur }
    wtAddEach P E n (← setElems fs)
    wtAfter P E fs n (← capture (awaitFirst P (← getWCl n).waiter))

def wtResume (E : Env) (st : FrSt) (r : Res) : M Step :=
  match st with
  | .wtWait it fs n => do wtAfter P E fs n (← capture (awaitAgain P it r))
  | _ => fuel

/-! ## `wait(fs, *, timeout=None, return_when=ALL_COMPLETED)` (`tasks.py:414-441`) -/

/-- `x in (FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED)` (`tuple_contains`). -/
def inReturnWhens (rw : V) : M Bool := do
  if ← cmpBool P cmpFuel (.str "FIRST_COMPLETED") rw then pure true
  else if ← cmpBool P cmpFuel (.str "FIRST_EXCEPTION") rw then pure true
  else cmpBool P cmpFuel (.str "ALL_COMPLETED") rw

/-- The members `set(fs)` collects (see the module docstring), in the order they were added. -/
def setMem (fs : V) : M (List V) :=
  match fs with
  | .set j | .fset j => do pure ((← getW).sets j)
  | fs => forEach P fs [] fun x acc => do
    match ← setAdd P .res acc x with
    | some ys => do
      modW fun w => { w with lay := w.lay + 1 }
      pure ys
    | none => pure acc

/-- `set(fs)`: the members, then a new `set` stored in the order of its first iteration. -/
def setOf (fs : V) : M V := do
  let xs ← setMem P fs
  let w ← getW
  let ys := iterOrder w w.nit xs
  modW fun w => { w with nit := w.nit + 1 }
  newSetOf ys

/-- `return await _wait(...)` from the outcome of resuming the `_wait` coroutine. -/
def waitAfter (it : V) (s : Sum V V) : Step :=
  match s with
  | .inl y => .yld y (.wtAw it)
  | .inr v => .ret v

/-- **`wait(fs, timeout, return_when)`** from its first line (`tasks.py:427-441`). -/
def waitStart (fs timeout rw : V) : M Step := do
  if (← isfuture P fs) || isCoroutine fs then do
    let w ← getW
    raiseNew .typeE s!"expect a list of futures, not {typeName w fs}"
  else if !(← P.truth fs) then raiseNew .valueE "Set of Tasks/Futures is empty."
  else if !(← inReturnWhens P rw) then do
    let s ← pyStr P rw
    raiseNew .valueE s!"Invalid return_when value: {s}"
  else do
    let fs ← setOf P fs
    if (← setElems fs).any isCoroutine then
      raiseNew .typeE "Passing coroutines is forbidden, use tasks explicitly."
    else do
      let loop ← getRunningLoop
      let c ← newFrame (.waitI fs timeout rw loop)
      let (it, s) ← awaitFirst P c
      pure (waitAfter it s)

def waitResume (st : FrSt) (r : Res) : M Step :=
  match st with
  | .wtAw it => do
    let (it, s) ← awaitAgain P it r
    pure (waitAfter it s)
  | _ => fuel

end

end PyLean.AsyncioFut.H
