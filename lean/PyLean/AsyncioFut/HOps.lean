import PyLean.AsyncioFut.HModel

/-!
# `ops0`: the dispatch of CPython's own classes

`ops0 n` resolves `o.m(...)` for `_PyFuture`s, `concurrent.futures.Future`s, the difftest's
event loops (a `BaseEventLoop` without debug, see `HModel.lean`) and sets, calls user callables
`CB(k)` and the closures of `_chain_future`, and renders `repr`/`reprlib.repr`/
`_format_callback_source` for the objects of this world. `n` bounds the nesting of calls (a
callback that completes a future that runs a callback ...); `PyExc`-style fuel exhaustion raises
`ECls.modelFuel`, never a Python outcome.
-/

namespace PyLean.AsyncioFut.H

/-- `reprlib`'s cut of an over-long string (`Lib/reprlib.py:200-204, 213-217`). -/
def trunc (maxn : Nat) (s : String) : String :=
  let l := s.toList
  if l.length > maxn then
    let i := (maxn - 3) / 2
    let j := maxn - 3 - i
    String.ofList (l.take i) ++ "..." ++ String.ofList (l.drop (l.length - j))
  else s

/-- `repr(s)` for a string of ASCII letters (the difftest's strings). -/
def reprStr (s : String) : String := "'" ++ s ++ "'"

/-- `reprlib.Repr.repr_str` with `maxstring=30` (`Lib/reprlib.py:174-181`). -/
def reprlibStr (x : String) : String :=
  let l := x.toList
  let s := reprStr (String.ofList (l.take 30))
  if s.length > 30 then
    let s := reprStr (String.ofList (l.take 13 ++ l.drop (l.length - 14)))
    let t := s.toList
    String.ofList (t.take 13) ++ "..." ++ String.ofList (t.drop (t.length - 14))
  else s

/-- `repr()` of an argument inside an exception's repr. -/
def brepr1 : V → String
  | .none => "None"
  | .bool b => if b then "True" else "False"
  | .int i => toString i
  | .str s => reprStr s
  | .ucb k => s!"CB({k})"
  | .loop _ => "<HLoop>"
  | _ => "~"

/-- `repr()` of the objects other than asyncio futures. -/
def brepr (w : CW) : V → String
  | .exc i => s!"{(w.ex i).cls.name}({", ".intercalate ((w.ex i).args.map brepr1)})"
  | v => brepr1 v

/-- `_format_callback_source(cb, ())` (`format_helpers.py:22-27, 51-68`): a function's
`__qualname__` and source position, else `repr(cb)`; `()` for the (non-debug) arguments. -/
def fmtCb0 (v : V) : M String :=
  match v with
  | .ucb k => pure s!"CB({k})()"
  | .checkCancel .. => pure "_chain_future.<locals>._call_check_cancel() at futures.py:394"
  | .callSetState .. => pure "_chain_future.<locals>._call_set_state() at futures.py:401"
  | .setStateFn => pure "_chain_future.<locals>._set_state() at futures.py:388"
  | v => do pure (brepr (← getW) v ++ "()")

def truth0 (v : V) : M Bool := do
  let w ← getW
  match v with
  | .none => pure false
  | .bool b => pure b
  | .int i => pure (i ≠ 0)
  | .str s => pure (s ≠ "")
  | .set s | .fset s => pure !(w.sets s).isEmpty
  | _ => pure true

def getA0 (o : V) (a : Attr) : M V := do
  match o, a with
  | .afut i, .getLoop => pure (.bound (.afut i) .getLoop)
  | .afut i, .cancel => pure (.bound (.afut i) .cancel)
  | .afut i, .loop => pure (← getAF i).loop
  | .afut i, .blocking => pure (← getAF i).blocking
  | .afut i, .awaitedBy => pure (← getAF i).awaitedBy
  | .cfut j, .cancel => pure (.bound (.cfut j) .cancel)
  | .duck _, .blocking => pure (.bool false)
  | o, a => attrErr o a.pyName

def setA0 (o : V) (a : Attr) (v : V) : M Unit := do
  match o, a with
  | .afut i, .awaitedBy => modAF i fun y => { y with awaitedBy := v }
  | o, a => attrErr o a.pyName

def unpack0 (v : V) : M (V × V × V × V) :=
  match v with
  | .tup4 a b c d => pure (a, b, c, d)
  | _ => raiseNew .typeE "~cannot unpack"

def iterL0 (v : V) : M (List V) := do
  let w ← getW
  match v with
  | .set s | .fset s => pure (w.sets s)
  | _ => raiseNew .typeE "~object is not iterable"

def gel0 : M V := do
  let w ← getW
  if w.running ≠ .none then pure w.running
  else raiseNew .runtime "~There is no current event loop in thread"

/-- `call_soon`/`call_soon_threadsafe` (`base_events.py:847-860, 889-902`; `_check_closed`,
`:547-549`). -/
def loopCallSoon (l : Nat) (ts : Bool) (fn : V) (args : List V) (ctx : V) : M V := do
  let x ← getLp l
  if x.closed then raiseNew .runtime "Event loop is closed"
  else do
    modLp l fun y => { y with ready := y.ready ++ [{ fn, args, ctx, ts }] }
    pure .none

def createFuture0 (l : Nat) : M V := fun w =>
  ({ w with af := upd w.af w.naf { loop := .loop l, cbs := some [] }, naf := w.naf + 1 },
   .ok (.afut w.naf))

section
variable (P : Ops)

def meth0 (o : V) (m : Meth) (args : List V) : M V :=
  match o, m, args with
  | .afut i, .cancelled, [] => afCancelled i
  | .afut i, .done, [] => afDone i
  | .afut i, .cancel, [] => afCancel P i .none
  | .afut i, .cancel, [msg] => afCancel P i msg
  | .afut i, .result, [] => afResult P i
  | .afut i, .exception, [] => afException P i
  | .afut i, .setResult, [v] => afSetResult P i v
  | .afut i, .setException, [v] => afSetException P i v
  | .afut i, .addDoneCallback, [fn] => afAddDoneCallback P i fn
  | .afut i, .getLoop, [] => afGetLoop i
  | .afut i, .makeCancelledError, [] => afMakeCancelledError i
  | .afut i, .scheduleCallbacks, [] => afSchedule P i
  | .cfut j, .cancel, [] => cfCancel P j
  | .cfut j, .cancelled, [] => do
    let c ← getCF j
    pure (.bool (c.st = .cancelled ∨ c.st = .notified))
  | .cfut j, .done, [] => do
    let c ← getCF j
    pure (.bool (c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished))
  | .cfut j, .setRunningOrNotifyCancel, [] => cfSetRunning j
  | .cfut j, .setResult, [v] => cfSet P j true v
  | .cfut j, .setException, [v] => cfSet P j false v
  | .cfut j, .getSnapshot, [] => cfSnapshot j
  | .cfut j, .result, [] => cfResult j true
  | .cfut j, .exception, [] => cfResult j false
  | .cfut j, .addDoneCallback, [fn] => cfAddDoneCallback P j fn
  | .loop l, .callSoon, [cb, arg, ctx] => loopCallSoon l false cb [arg] ctx
  | .loop l, .callSoonThreadsafe, cb :: args => loopCallSoon l true cb args .none
  | .loop l, .isClosed, [] => do pure (.bool (← getLp l).closed)
  | .loop l, .createFuture, [] => createFuture0 l
  | .loop l, .callExceptionHandler, [c] => do
    modLp l fun y => { y with handled := y.handled ++ [c] }
    pure .none
  | .set s, .add, [x] => do
    let w ← getW
    if x ∈ w.sets s then pure .none
    else do
      modW fun w => { w with sets := upd w.sets s (w.sets s ++ [x]) }
      pure .none
  | .set s, .discard, [x] => do
    modW fun w => { w with sets := upd w.sets s ((w.sets s).erase x) }
    pure .none
  | o, m, _ => attrErr o m.pyName

def callF0 (f : V) (args : List V) : M V := do
  match f, args with
  | .ucb k, [x] => do
    modW fun w => { w with calls := w.calls ++ [(k, x)] }
    let w ← getW
    match w.raisers.lookup k with
    | some c => raiseNew0 c
    | none => pure .none
  | .checkCancel s sl, [d] => callCheckCancel P s sl d
  | .callSetState d dl, [s] => callSetState P d dl s
  | .setStateFn, [f, o] => setState P f o
  | .bound o m, args => P.meth o m args
  | f, _ => do
    let w ← getW
    raiseNew .typeE s!"'{typeName w f}' object is not callable"

def repr0 (v : V) : M String := do
  match v with
  | .afut i => afRepr P i
  | v => pure (brepr (← getW) v)

/-- `reprlib.repr` (`Lib/reprlib.py:70-91`): `repr_int` (`maxlong=40`), `repr_str`
(`maxstring=30`), else `repr_instance` (`maxother=30`, an `Exception` from `repr` gives a
placeholder). -/
def rrepr0 (v : V) : M String := do
  match v with
  | .int i => pure (trunc 40 (toString i))
  | .str s => pure (reprlibStr s)
  | .afut _ => do
    match ← capture (P.repr v) with
    | .ok s => pure (trunc 30 s)
    | .error e =>
      if ← isExceptionObj e then pure "<Future instance at 0x?>" else raise e
  | v => pure (trunc 30 (brepr (← getW) v))

end

def opsFuel : Ops where
  meth _ _ _ := fuel
  getA := getA0
  setA := setA0
  truth := truth0
  callF _ _ := fuel
  unpack4 := unpack0
  iterL := iterL0
  repr _ := fuel
  rrepr _ := fuel
  fmtCb := fmtCb0
  getEventLoop := gel0

/-- The concrete dispatch with `n` levels of nested calls. -/
def ops0 : Nat → Ops
  | 0 => opsFuel
  | n + 1 =>
    { meth := meth0 (ops0 n)
      getA := getA0
      setA := setA0
      truth := truth0
      callF := callF0 (ops0 n)
      unpack4 := unpack0
      iterL := iterL0
      repr := repr0 (ops0 n)
      rrepr := rrepr0 (ops0 n)
      fmtCb := fmtCb0
      getEventLoop := gel0 }

end PyLean.AsyncioFut.H
