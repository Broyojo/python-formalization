import PyLean.AsyncioFut.TaskG2Diff
import PyLean.AsyncioFut.TaskG3Model

/-!
`opsG3`, the difftest's classes for `tasks.py` group 3, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g3"` (`difftest/asynciofut_diff.py --suite g3`).

`opsG3` is `opsG` (`TaskG2Diff.lean`) plus: frames (`send`/`throw` run `frameResume`), the
iterator of `_PyFuture.__await__` (a `futAwait` frame), `Future.remove_done_callback`
(`futures.py:246-257`), the loop's `call_later` (`BaseEventLoop.call_later`/`call_at`,
`base_events.py:780-818`, with `time()` the world's `CW.clock`), `TimerHandle.cancel`
(`events.py:190-193, 78-87`; `BaseEventLoop._timer_handle_cancelled`, `base_events.py:1985-1988`),
calls of `futures._set_result_unless_cancelled` and of `functools.partial(_release_waiter, w)`, and
CPython's `TypeError`s for `<=`, `__await__` and `PyFloat_AsDouble` on the difftest's other
objects. The module globals are the pure-Python helpers (`envPy`).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

/-- `float + o` for `self.time() + delay` (`float_add`, `Objects/floatobject.c`; an `int` is
converted with `PyLong_AsDouble`). -/
def fltAdd (c : F64) (o : V) : M V := do
  match o with
  | .flt x => pure (.flt (c.add x))
  | .int k => do pure (.flt (c.add (← pyR (PyLong_AsDouble k))))
  | .bool b => pure (.flt (c.add (F64.ofInt (if b then 1 else 0))))
  | o => do
    let w ← getW
    raiseNew .typeE s!"unsupported operand type(s) for +: 'float' and '{typeName w o}'"

/-- `BaseEventLoop.call_later(delay, callback, *args)` then `call_at` (`base_events.py:780-818`)
on loop `l` without debug: `TimerHandle(when, callback, args, loop, None)` takes a new context
(`events.py:38-40`) and is scheduled. -/
def loopCallLater (l : Nat) (delay fn : V) (args : List V) : M V := do
  if delay = .none then raiseNew .typeE "delay must not be None"
  else do
    let when ← fltAdd (← getW).clock delay
    if (← getLp l).closed then raiseNew .runtime "Event loop is closed"
    else do
      let ctx ← newCtx
      let tm : Timer := { when := when, fn := fn, args := some args, ctx := ctx, loop := .loop l, sched := true }
      fun w => ({ w with timers := upd w.timers w.ntimer tm, ntimer := w.ntimer + 1 }, .ok (.timer w.ntimer))

/-- `TimerHandle.cancel()` (`events.py:190-193`, `Handle.cancel` `:78-87` without debug). -/
def timerCancel (k : Nat) : M V := do
  let t := (← getW).timers k
  if !t.cancelled ∧ t.sched then
    match t.loop with
    | .loop l => modLp l fun y => { y with tcc := y.tcc + 1 }
    | _ => pure ()
  else pure ()
  if !t.cancelled then
    modW fun w => { w with timers := upd w.timers k { w.timers k with cancelled := true, fn := .none, args := none } }
  else pure ()
  pure .none

/-- `Future.remove_done_callback(fn)` (`futures.py:246-257`); `f != fn` is inequality of the
values (the difftest's callbacks compare by identity, bound methods by receiver and function). -/
def afRemoveDoneCallback (i : Nat) (fn : V) : M V := do
  match (← getAF i).cbs with
  | none => attrErr (.afut i) "_callbacks"
  | some r => do
    let cbs ← getCbl r
    let filtered := cbs.filter fun p => p.1 ≠ fn
    let removed := cbs.length - filtered.length
    if removed ≠ 0 then modCbl r fun _ => filtered else pure ()
    pure (.int removed)

/-- The pure-Python module globals (`_py_future_add_to_awaited_by`, `_py_future_discard_from_awaited_by`,
`_py_current_task`). -/
def envPy (P : Ops) : Env :=
  { add := addToAwaitedBy P, disc := discardFromAwaitedBy P, cur := currentTask P .none }

section
variable (P : Ops)

def methG3 (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | .frame n _, .send, [v] => frameResume P (envPy P) n (.send v)
  | .frame n _, .throw, [e] => frameResume P (envPy P) n (.throw e)
  | .afut i, .await_, [] => newFrame (.futAwait (.afut i))
  | .afut i, .removeDoneCallback, [fn] => afRemoveDoneCallback i fn
  | .loop l, .callLater, delay :: fn :: rest => loopCallLater l delay fn rest
  | .timer k, .cancel, [] => timerCancel k
  | o, .await_, [] => raiseNew .typeE s!"'{typeName w o}' object can't be awaited"
  | o, .le, [_] => raiseNew .typeE s!"'<=' not supported between instances of '{typeName w o}' and 'int'"
  | o, .asDouble, [] => raiseNew .typeE s!"must be real number, not {typeName w o}"
  | o, m, args => methG P o m args

def callG3 (f : V) (args : List V) : M V :=
  match f, args with
  | .srUnlessFn, [fut, res] => setResultUnlessCancelled P fut res
  | .partialRW wt _, args => releaseWaiter P wt args
  | f, args => callF0 P f args

end

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG3 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG3 (opsG3 n)
      getA := getA0
      setA := setAT
      truth := truth0
      callF := callG3 (opsG3 n)
      unpack4 := unpack0
      iterL := iterG
      repr := reprT (opsG3 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCbT
      getEventLoop := gel0 }

/-- An argument: a value of the earlier suites, or `{"frame": k}`, the `k`-th frame the case made. -/
inductive G3Arg where
  | t (a : TArg)
  | frameAt (k : Nat)

inductive G3Op where
  | g (op : GOp)
  | sleep (d r : G3Arg)
  | caw (f : G3Arg)
  | send (k : Nat) (v : G3Arg)
  | throw (k : Nat) (e : G3Arg)
  | fire (t : Nat)
  | tcancel (t : Nat)
  | clock (bits : Nat)
  | rdc (i : Nat) (fn : G3Arg)
  | task (coro loop : G3Arg)
  | callAf (i : Nat) (m : Meth) (args : List G3Arg)

/-- Values of this suite: `{"flt": bits}`, `{"frame": k}`, `{"timer": t}`, `"srUnless"`. -/
def getG3Arg (j : Json) : Except String G3Arg := do
  if let .ok b := j.getObjVal? "flt" then return .t (.v (.flt (F64.ofBits (← b.getNat?))))
  if let .ok k := j.getObjVal? "frame" then return .frameAt (← k.getNat?)
  if let .ok k := j.getObjVal? "timer" then return .t (.v (.timer (← k.getNat?)))
  if j == "srUnless" then return .t (.v .srUnlessFn)
  return .t (← getGArg j)

def evalG3 (tops : List Nat) : G3Arg → M V
  | .t a => evalTArg a
  | .frameAt k => do
    let n := tops.getD k 0
    pure (.frame n (← getFrame n).fn.isGen)

def getG3Op (j : Json) : Except String G3Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let g (i : Nat) : Except String G3Arg := getG3Arg (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "sleep" => return .sleep (← g 1) (← g 2)
  | "caw" => return .caw (← g 1)
  | "send" => return .send (← n 1) (← g 2)
  | "throw" => return .throw (← n 1) (← g 2)
  | "fire" => return .fire (← n 1)
  | "tcancel" => return .tcancel (← n 1)
  | "clock" => return .clock (← n 1)
  | "rdc" => return .rdc (← n 1) (← g 2)
  | "task" => return .task (← g 1) (← g 2)
  | "callAf" =>
    let args ← (← (a.getD 3 .null).getArr?).toList.mapM getG3Arg
    return .callAf (← n 1) (← methOfT (← (a.getD 2 .null).getStr?)) args
  | _ => return .g (← getGOp j)

/-- The frame objects the case made, in order (the harness names frames by this index). -/
def runG3 (P : Ops) (tops : List Nat) : G3Op → M (V × List Nat)
  | .g op => do pure (← runG P op, tops)
  | .sleep d r => do
    let d ← evalG3 tops d
    let r ← evalG3 tops r
    let f ← newFrame (.sleep d r)
    match f with
    | .frame k _ => pure (f, tops ++ [k])
    | _ => pure (f, tops)
  | .caw f => do
    let f ← evalG3 tops f
    let o ← newFrame (.cancelAndWait f)
    match o with
    | .frame k _ => pure (o, tops ++ [k])
    | _ => pure (o, tops)
  | .send k v => do
    let v ← evalG3 tops v
    let n := tops.getD k 0
    pure (← P.meth (.frame n ((← getFrame n).fn.isGen)) .send [v], tops)
  | .throw k e => do
    let e ← evalG3 tops e
    let n := tops.getD k 0
    pure (← P.meth (.frame n ((← getFrame n).fn.isGen)) .throw [e], tops)
  | .fire t => do
    if t ≥ (← getW).ntimer then return (.none, tops)
    modW fun w => { w with timers := upd w.timers t { w.timers t with sched := false } }
    let x := (← getW).timers t
    if x.cancelled then pure (.none, tops)
    else do pure (← P.callF x.fn (x.args.getD []), tops)
  | .tcancel t => do
    if t ≥ (← getW).ntimer then return (.none, tops)
    pure (← P.meth (.timer t) .cancel [], tops)
  | .clock b => do
    modW fun w => { w with clock := F64.ofBits b }
    pure (.none, tops)
  | .rdc i fn => do
    let fn ← evalG3 tops fn
    pure (← P.meth (.afut i) .removeDoneCallback [fn], tops)
  | .task c l => do
    let c ← evalG3 tops c
    let l ← evalG3 tops l
    pure (← newTask P c l .none .none (.bool false), tops)
  | .callAf i m args => do
    if i ≥ (← getW).naf then return (.none, tops)
    let args ← args.mapM (evalG3 tops)
    pure (← P.meth (.afut i) m args, tops)

/-- The suite's encoding: frames by their index among the case's frames (`"inner"` for the
generators the bodies make), partial objects by their waiter. -/
def encG3 (tops : List Nat) (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | _, .frame n _ => match tops.idxOf? n with
    | some i => Json.mkObj [("frame", toJson i)]
    | none => "inner"
  | d + 1, .partialRW a _ => Json.mkObj [("partial", Json.arr #[encG3 tops w d a])]
  | d + 1, .exc i =>
    let r := w.ex i
    Json.mkObj [("exc", Json.mkObj [("cls", toJson r.cls.key),
      ("args", Json.arr (r.args.map (encG3 tops w d)).toArray),
      ("tag", match r.tag with | some t => toJson t | none => .null),
      ("cause", match r.cause with
        | .exc c => toJson (w.ex c).cls.key
        | _ => .null)])]
  | d + 1, v => encT w (d + 1) v

def FrSt.pyName : FrSt → String
  | .fresh => "CREATED"
  | .running => "RUNNING"
  | .done => "CLOSED"
  | _ => "SUSPENDED"

def encFinalG3 (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG3 tops w 6
  let afs := (List.range w.naf).map fun i =>
    let x := w.af i
    let t := w.tk i
    let base := [toJson x.st.name, e x.result, e x.exc, e x.cancelMsg, e x.cancelledExc,
      toJson x.logTb,
      (match x.cbs with
       | none => .null
       | some r => Json.arr ((w.cbl r).map fun (f, c) => Json.arr #[e f, e c]).toArray),
      e x.loop, e x.blocking]
    let extra := if t.isTask then [e t.name, toJson t.ncancel, toJson t.mustCancel, e t.waiter,
      e t.coro, toJson t.logDestroy] else []
    Json.arr (base ++ extra).toArray
  let lps := (List.range w.nlp).map fun l =>
    let x := w.lp l
    Json.arr #[toJson x.closed,
      Json.arr (x.ready.map fun h => Json.arr #[e h.fn, Json.arr (h.args.map e).toArray, e h.ctx]).toArray,
      Json.arr (x.handled.map e).toArray, toJson x.tcc]
  let tms := (List.range w.ntimer).map fun k =>
    let t := w.timers k
    Json.arr #[e t.when, e t.fn, (match t.args with
      | none => .null
      | some l => Json.arr (l.map e).toArray), toJson t.cancelled, toJson t.sched, e t.loop]
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray),
    ("loops", Json.arr lps.toArray), ("timers", Json.arr tms.toArray),
    ("frames", Json.arr (tops.map fun n => toJson (w.frames n).st.pyName).toArray),
    ("cur", Json.arr (w.cur.map fun (a, b) => Json.arr #[e a, e b]).toArray)]

def runListG3 (P : Ops) : List G3Op → List Nat → CW → List Json → CW × List Nat × List Json
  | [], tops, w, log => (w, tops, log)
  | op :: ops, tops, w, log =>
    match runG3 P tops op w with
    | (w', .ok (v, tops')) => runListG3 P ops tops' w' (log ++ [Json.mkObj [("ok", encG3 tops' w' 6 v)]])
    | (w', .error x) => runListG3 P ops tops w' (log ++ [Json.mkObj [("err", encG3 tops w' 6 x)]])

def runCaseG3 (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getG3Op
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let w0 : CW := { cos := fun k => cos.getD k [], hb := hbT }
  let (w, tops, log) := runListG3 (opsG3 60) ops [] w0 []
  return Json.mkObj [("ok", encFinalG3 tops w log)]

end PyLean.AsyncioFut.H
