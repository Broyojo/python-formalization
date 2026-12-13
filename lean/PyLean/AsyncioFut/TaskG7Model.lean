import PyLean.AsyncioFut.TaskG6Model

/-!
# `tasks.py` group 7 (CPython 3.15.2): `run_coroutine_threadsafe`, `create_eager_task_factory`

`run_coroutine_threadsafe(coro, loop)` (`tasks.py:1019-1039`) with its closure `callback`
(`:1027-1035`), and `create_eager_task_factory(custom_task_constructor)` (`:1042-1066`) with its
closure `factory` (`:1062-1064`), over the world of `HModel.lean`.

**Cells.** `coro`, `loop` and `future` are cell variables of `run_coroutine_threadsafe` (the nested
`callback` uses them), so both functions read them through the cells (`LOAD_DEREF`), and a cell can
be rebound from outside (`callback.__closure__[i].cell_contents = x`): every use reads the cell
(`CW.rcl`). The cells exist from the call's start (`MAKE_CELL`), but no code can reach them before
`def callback`, so the model allocates them there. `factory` reads its one cell
`custom_task_constructor` (`CW.ecl`) at its call.

**`factory`'s argument binding** (`initialize_locals`, `Python/ceval.c:1738-1966`): the positional
arguments fill `loop`, `coro` in order (extra ones are dropped and reported later); then each
keyword argument, in order, binds the parameter of its name (`loop`, `coro`, `eager_start`;
`TypeError('create_eager_task_factory.<locals>.factory() got multiple values for argument
'<name>'')` when it is bound already) or goes into the `**kwargs` dict (`PyDict_SetItem`); then
more than two positional arguments raise `too_many_positional`'s `TypeError` (`:1616-1670`), fewer
than two with a parameter left unbound `missing_arguments`' (`:1577-1614`), and `eager_start`
defaults to `True` (`__kwdefaults__`). Scope: keyword names are `str`s (the call site checks
`**` mappings), `__kwdefaults__`, `__qualname__` and `__code__` are not rebound.

**The call** `custom_task_constructor(coro, loop=loop, eager_start=eager_start, **kwargs)`
(`CALL_FUNCTION_EX` over the dict `{'loop': loop, 'eager_start': eager_start}` merged with
`kwargs`; `kwargs` never holds `loop` or `eager_start`, which bind parameters, so `DICT_MERGE`
never fails) is `Meth.callKw` on the constructor: positional `coro`, then the keyword values in the
order `loop`, `eager_start`, then `kwargs`' entries in insertion order.

**Exceptions.** `except (SystemExit, KeyboardInterrupt)` is an exact class test (no modelled class
derives from them but themselves); `except BaseException` catches every other exception object.
The model's fuel marker is not a Python exception: it propagates through both handlers unchanged.
An exception raised in the handler (by `set_running_or_notify_cancel` or `set_exception`) replaces
the one being handled (its `__context__`, implicit chaining, is not modelled).
-/

namespace PyLean.AsyncioFut.H

def getRCl (n : Nat) : M RCl := fun w => (w, .ok (w.rcl n))
/-- `def callback` with its cells holding `c`: a new closure `V.rctsCb n`, `n` returned. -/
def newRCl (c : RCl) : M Nat :=
  fun w => ({ w with rcl := upd w.rcl w.nrcl c, nrcl := w.nrcl + 1 }, .ok w.nrcl)

def getECl (n : Nat) : M V := fun w => (w, .ok (w.ecl n))
/-- `def factory` with its cell holding `ctor`: a new closure `V.eagerFac n`, `n` returned. -/
def newECl (ctor : V) : M Nat :=
  fun w => ({ w with ecl := upd w.ecl w.necl ctor, necl := w.necl + 1 }, .ok w.necl)

/-- `concurrent.futures.Future()` (`concurrent/futures/_base.py:323-330`: a `threading.Condition`,
state `PENDING`, no result, no exception, no callbacks; no user code). -/
def newCFut : M V := fun w => ({ w with cf := upd w.cf w.ncf {}, ncf := w.ncf + 1 }, .ok (.cfut w.ncf))

/-- `isinstance(e, (SystemExit, KeyboardInterrupt))`, and the model's fuel marker (which no
`except` clause catches). -/
def passesThrough (w : CW) : V → Bool
  | .exc j => (w.ex j).cls = .systemExit || (w.ex j).cls = .keyboard || (w.ex j).cls = .modelFuel
  | _ => false

/-- `factory`'s `__qualname__`. -/
def facQual : String := "create_eager_task_factory.<locals>.factory"

/-- `d[k] = v` on the `**kwargs` dict, kept as its entries in insertion order: a new key is
appended; an existing key keeps its place and takes the value. -/
def kwSet (d : List (String × V)) (k : String) (v : V) : List (String × V) :=
  if d.any (fun e => e.1 == k) then d.map fun e => if e.1 == k then (k, v) else e else d ++ [(k, v)]

/-- The bound parameters while the keyword arguments are processed: `loop`, `coro`,
`eager_start` (`none` while unbound) and `**kwargs`. -/
structure FacArgs where
  loop : Option V
  coro : Option V
  eager : Option V
  kw : List (String × V)

/-- One keyword argument `k=v` (`ceval.c:1806-1900`). -/
def facKw (a : FacArgs) (kv : String × V) : M FacArgs :=
  let (k, v) := kv
  let dup {α} : M α := raiseNew .typeE s!"{facQual}() got multiple values for argument '{k}'"
  if k = "loop" then (match a.loop with | some _ => dup | none => pure { a with loop := some v })
  else if k = "coro" then (match a.coro with | some _ => dup | none => pure { a with coro := some v })
  else if k = "eager_start" then (match a.eager with | some _ => dup | none => pure { a with eager := some v })
  else pure { a with kw := kwSet a.kw k v }

def facKws : FacArgs → List (String × V) → M FacArgs
  | a, [] => pure a
  | a, kv :: rest => do facKws (← facKw a kv) rest

/-- **`factory`'s argument binding** (`initialize_locals`, `Python/ceval.c:1738-1966`): `(loop,
coro, eager_start, kwargs)`. -/
def facBind (pos : List V) (kws : List (String × V)) : M (V × V × V × List (String × V)) := do
  let a ← facKws { loop := pos[0]?, coro := pos[1]?, eager := none, kw := [] } kws
  if pos.length > 2 then
    let kwo := if a.eager.isSome then " positional arguments (and 1 keyword-only argument)" else ""
    raiseNew .typeE s!"{facQual}() takes 2 positional arguments but {pos.length}{kwo} were given"
  else
    match a.loop, a.coro with
    | some l, some c => pure (l, c, a.eager.getD (.bool true), a.kw)
    | none, none =>
      raiseNew .typeE s!"{facQual}() missing 2 required positional arguments: 'loop' and 'coro'"
    | none, some _ => raiseNew .typeE s!"{facQual}() missing 1 required positional argument: 'loop'"
    | some _, none => raiseNew .typeE s!"{facQual}() missing 1 required positional argument: 'coro'"

section
variable (P : Ops)

/-! ## `run_coroutine_threadsafe(coro, loop)` (`tasks.py:1019-1039`) -/

/-- **`callback()`** (`tasks.py:1027-1035`), the closure of `run_coroutine_threadsafe` call `n`:
`futures._chain_future(ensure_future(coro, loop=loop), future)` (the cells `coro` and `loop` read
for `ensure_future`, the cell `future` after it returns); on an exception `e` other than
`SystemExit`/`KeyboardInterrupt` (which propagate untouched), the truth of
`future.set_running_or_notify_cancel()` and, when true, `future.set_exception(e)` (the cell read for
each call), then `e` is re-raised (bare `raise`). Returns `None`. -/
def rctsCallback (n : Nat) : M V := do
  match ← capture (do
      let c ← getRCl n
      let t ← ensureFuture P c.coro c.loop
      chainFuture P t (← getRCl n).future) with
  | .ok _ => pure .none
  | .error e => do
    if passesThrough (← getW) e then raise e
    else do
      if ← P.truth (← P.meth (← getRCl n).future .setRunningOrNotifyCancel []) then do
        let _ ← P.meth (← getRCl n).future .setException [e]
        pure ()
      else pure ()
      raise e

/-- **`run_coroutine_threadsafe(coro, loop)`** (`tasks.py:1019-1039`): `coroutines.iscoroutine(coro)`
false raises `TypeError('A coroutine object is required')`; else `concurrent.futures.Future()`,
`def callback` (the cells), `loop.call_soon_threadsafe(callback)` (the cell `loop`), and the cell
`future` is returned. -/
def rcts (coro loop : V) : M V := do
  if !isCoroutine coro then raiseNew .typeE "A coroutine object is required"
  else do
    let fut ← newCFut
    let n ← newRCl { coro := coro, loop := loop, future := fut }
    let _ ← P.meth (← getRCl n).loop .callSoonThreadsafe [.rctsCb n]
    pure (← getRCl n).future

/-! ## `create_eager_task_factory(custom_task_constructor)` (`tasks.py:1042-1066`) -/

/-- **`create_eager_task_factory(custom_task_constructor)`** (`tasks.py:1042-1066`): `def factory`
(a new closure whose cell holds the argument), returned. -/
def eagerNew (ctor : V) : M V := do
  let n ← newECl ctor
  pure (.eagerFac n)

/-- **`factory(*pos, **kws)`** (`tasks.py:1062-1064`), the closure of call `n`: the argument
binding (`facBind`), then `custom_task_constructor(coro, loop=loop, eager_start=eager_start,
**kwargs)` with the cell read now; its result is returned. -/
def eagerCall (n : Nat) (pos : List V) (kws : List (String × V)) : M V := do
  let (loop, coro, eager, kw) ← facBind pos kws
  P.meth (← getECl n) (.callKw ("loop" :: "eager_start" :: kw.map Prod.fst))
    (coro :: loop :: eager :: kw.map Prod.snd)

end

end PyLean.AsyncioFut.H
