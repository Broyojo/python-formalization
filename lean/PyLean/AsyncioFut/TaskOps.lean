import PyLean.AsyncioFut.HOps
import PyLean.AsyncioFut.TaskModel

/-!
# `opsT`: the dispatch of the difftest's classes, tasks included

`ops0` (`HOps.lean`) extended with: the difftest's `Task` subclass `T` of `tasks._PyTask`, whose
only override is `__repr__` (`<T{i}>`, so that messages embedding a task are deterministic);
`Future.add_done_callback(fn, context=ctx)`; loop methods `call_soon(cb, context=ctx)` with no
positional argument, `is_running()` (the loop is the running loop), `get_debug()` (`False`) and
`create_task(coro, **kw)` (`T(coro, loop=self, **kw)`); the scripted coroutines `Co(k)`
(`CoStep`); `str()` of the difftest's values; the key class `K(k)`, whose `__eq__` records the
call in `CW.eqLog` and then does what `CW.keq k` says (`KEq`). Used by the difftest; the theorems quantify over
every `Ops`.
-/

namespace PyLean.AsyncioFut.H

section
variable (P : Ops)

/-- `Future.add_done_callback(fn, context=ctx)` (`futures.py:230-242`). -/
def afAddDoneCallbackCtx (i : Nat) (fn ctx : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let _ ← P.meth x.loop .callSoon [fn, .afut i, ctx]
    pure .none
  else do
    let ctx ← if ctx = .none then newCtx else pure ctx
    match (← getAF i).cbs with
    | none => attrErr (.afut i) "_callbacks"
    | some r => do
      modCbl r fun l => l ++ [(fn, ctx)]
      pure .none

/-- One step of `Co(k)`'s script; `thrown` is the exception `throw` passed. -/
def coRun (thrown : Option V) : CoStep → M V
  | .yld v => pure v
  | .yldBlk v => do
    P.setA v .blocking (.bool true)
    pure v
  | .ret v => do raise (← newExc { cls := .stopIteration, args := [v] })
  | .raiseC c => raiseNew0 c
  | .rethrow => match thrown with
    | some e => raise e
    | none => pure .none
  | .act o m args next => do
    let _ ← P.meth o m args
    coRun thrown next

/-- `Co(k).send(None)`/`throw(e)`: the next step of the script; an exhausted script raises
`StopIteration()`. -/
def coResume (k : Nat) (thrown : Option V) : M V := do
  let w ← getW
  match w.cos k with
  | [] => raiseNew0 .stopIteration
  | s :: rest => do
    modW fun w => { w with cos := upd w.cos k rest }
    coRun P thrown s

/-- Allocate a `T` object (class defaults) bound to nothing: `T.__new__(T)`. -/
def newTaskObj : M Nat := fun w =>
  ({ w with af := upd w.af w.naf { name := "T" }, tk := upd w.tk w.naf { isTask := true },
            naf := w.naf + 1 }, .ok w.naf)

/-- `T(coro, loop=loop, name=, context=, eager_start=)`. -/
def newTask (coro loop name context eager : V) : M V := do
  let i ← newTaskObj
  taskInit P i coro loop name context eager
  pure (.afut i)

def kwGet (kws : List String) (vals : List V) (k : String) (d : V) : V :=
  match (kws.zip vals).lookup k with
  | some v => v
  | none => d

/-- `str(o)` for the difftest's values (`type(o).__str__`). -/
def str0 (o : V) : M V := do
  let w ← getW
  match o with
  | .int k =>
    if intReprRaises w.maxStrDigits k then raiseNew .valueE (intLimitMsg w.maxStrDigits)
    else pure (.str (toString k))
  | .ucb k => match w.raisers.lookup k with
    | some c => raiseNew0 c
    | none => pure (.str s!"CB({k})")
  | .coro k => pure (.int k)
  | o => pure (.str (brepr w o))

def methT (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | _, .toStr, [] => str0 o
  | .afut i, .addDoneCallback, [fn, ctx] => afAddDoneCallbackCtx P i fn ctx
  | .afut i, m, args =>
    if (w.tk i).isTask then
      match m, args with
      | .cancel, [] => taskCancel P i .none
      | .cancel, [msg] => taskCancel P i msg
      | .uncancel, [] => taskUncancel i
      | .cancelling, [] => pure (.int (w.tk i).ncancel)
      | .setResult, [_] => taskSetResult
      | .setException, [_] => taskSetException
      | .step, [] => do taskStep P i .none; pure .none
      | .step, [e] => do taskStep P i e; pure .none
      | .wakeup, [f] => do taskWakeup P i f; pure .none
      | m, args => meth0 P (.afut i) m args
    else meth0 P (.afut i) m args
  | .coro k, .send, [_] => coResume P k none
  | .coro k, .throw, [e] => coResume P k (some e)
  | .loop l, .callSoon, [cb, ctx] => loopCallSoon l false cb [] ctx
  | .loop l, .isRunning, [] => pure (.bool (w.running = .loop l))
  | .loop _, .getDebug, [] => pure (.bool false)
  | .ukey k, .eq, [o] => do
    modW fun w => { w with eqLog := w.eqLog ++ [(k, o)] }
    match w.keq k with
    | .ret r => pure r
    | .raiseE c => raiseNew0 c
    | .ident => pure (.bool (o = .ukey k))
    | .seq rs =>
      let i := (w.eqLog.filter fun e => e.1 = k).length
      pure (rs.getD i (rs.getLastD (.bool false)))
    | .setCur v r => do
      if w.cur.any fun e => e.1 = .ukey k then curSet P (.ukey k) v else pure ()
      pure r
  | .loop l, .createTask kws, coro :: vals =>
    newTask P coro (.loop l) (kwGet kws vals "name" .none) (kwGet kws vals "context" .none)
      (kwGet kws vals "eager_start" (.bool false))
  | o, m, args => meth0 P o m args

def reprT (o : V) : M String := do
  let w ← getW
  match o with
  | .afut i => if (w.tk i).isTask then pure s!"<T{i}>" else repr0 P o
  | .coro k => pure s!"Co({k})"
  | .gen _ => pure "<generator object g at 0x?>"
  | .ctx _ => pure "<_contextvars.Context object at 0x?>"
  | .ukey k => pure s!"K({k})"
  | .notImpl => pure "NotImplemented"
  | o => repr0 P o

end

/-- `_format_callback_source(cb, ())` with the task's bound methods: a bound method is not a
function, so no source position is added; its `__qualname__` is the function's, `Task.__step` /
`Task.__wakeup` (`format_helpers.py:10-27, 51-67`). -/
def fmtCbT (v : V) : M String :=
  match v with
  | .bound (.afut _) .step => pure "Task.__step()"
  | .bound (.afut _) .wakeup => pure "Task.__wakeup()"
  | v => fmtCb0 v

def setAT (o : V) (a : Attr) (v : V) : M Unit := do
  match o, a with
  | .afut i, .blocking => modAF i fun y => { y with blocking := v }
  | .duck _, .blocking => pure ()
  | o, a => setA0 o a v

def opsTFuel : Ops := { opsFuel with setA := setAT, fmtCb := fmtCbT }

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsT : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methT (opsT n)
      getA := getA0
      setA := setAT
      truth := truth0
      callF := callF0 (opsT n)
      unpack4 := unpack0
      iterL := iterL0
      repr := reprT (opsT n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCbT
      getEventLoop := gel0 }

end PyLean.AsyncioFut.H
