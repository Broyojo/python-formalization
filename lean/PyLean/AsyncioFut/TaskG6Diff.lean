import PyLean.AsyncioFut.TaskG5Diff

/-!
`opsG6`, the difftest's classes for `tasks.py` group 6, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g6"` (`difftest/asynciofut_diff.py --suite g6`).

`opsG6` is `opsG5` (`TaskG5Diff.lean`) plus: the loop's `time()` (the world's `CW.clock`),
`call_soon(callback)` without a context (`HLoop.call_soon` keeps `context=None`) and `call_at`
(`BaseEventLoop.call_at`, `base_events.py:804-820`, without debug: `TypeError('when cannot be
None')`, `_check_closed`, a `TimerHandle` with a new context, scheduled); the bound method
`Timeout._on_timeout`; and CPython's `TypeError`s for `+` and `<=` on the remaining pairs.
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

/-- `BaseEventLoop.call_at(when, callback, *args)` (`base_events.py:804-820`) on loop `l`
without debug. -/
def loopCallAt (l : Nat) (when fn : V) (args : List V) : M V := do
  if when = .none then raiseNew .typeE "when cannot be None"
  else if (← getLp l).closed then raiseNew .runtime "Event loop is closed"
  else do
    let ctx ← newCtx
    let tm : Timer := { when := when, fn := fn, args := some args, ctx := ctx, loop := .loop l, sched := true }
    fun w => ({ w with timers := upd w.timers w.ntimer tm, ntimer := w.ntimer + 1 }, .ok (.timer w.ntimer))

section
variable (P : Ops)

def methG6 (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | .loop _, .time, [] => pure (.flt w.clock)
  | .loop l, .callSoon, [cb] => loopCallSoon l false cb [] .none
  | .loop l, .callAt, when :: fn :: rest => loopCallAt l when fn rest
  | .tmo n, .onTimeout, [] => toOnTimeout P n
  | a, .plus, [b] =>
    raiseNew .typeE s!"unsupported operand type(s) for +: '{typeName w a}' and '{typeName w b}'"
  | a, .le, [b] =>
    raiseNew .typeE s!"'<=' not supported between instances of '{typeName w a}' and '{typeName w b}'"
  | o, m, args => methG3 P o m args

end

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG6 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG6 (opsG6 n)
      getA := getA5
      setA := setA5
      truth := truthG4
      callF := callG5 (opsG6 n)
      unpack4 := unpack0
      iterL := iterG4
      repr := reprT (opsG6 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCb5
      getEventLoop := gel0 }

inductive G6Op where
  | g5 (op : G5Op)
  | waitFor (f t : G3Arg)

def getG6Op (j : Json) : Except String G6Op := do
  let a ← j.getArr?
  let g (i : Nat) : Except String G3Arg := getG3Arg (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "waitFor" => return .waitFor (← g 1) (← g 2)
  | _ => return .g5 (← getG5Op j)

def runG6 (P : Ops) (tops : List Nat) : G6Op → M (V × List Nat)
  | .g5 op => runG5 P tops op
  | .waitFor f t => do
    let f ← evalG3 tops f
    let t ← evalG3 tops t
    let o ← newFrame (.waitFor f t)
    match o with
    | .frame k _ => pure (o, tops ++ [k])
    | _ => pure (o, tops)

/-- The suite's encoding: `encG5`, plus `Timeout` objects by index, the bound `_on_timeout`, and
a `TimeoutError`'s `__context__` class (the context this group sets; implicit chaining elsewhere
is not modelled, so other exceptions' contexts are not compared). -/
def encG6 (tops : List Nat) (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | _, .tmo n => Json.mkObj [("tmo", toJson n)]
  | _, .bound (.tmo n) m => Json.mkObj [("bound", Json.arr #[Json.mkObj [("tmo", toJson n)], toJson m.pyName])]
  | d + 1, .exc i =>
    let r := w.ex i
    Json.mkObj [("exc", Json.mkObj [("cls", toJson r.cls.key),
      ("args", Json.arr (r.args.map (encG6 tops w d)).toArray),
      ("tag", match r.tag with | some t => toJson t | none => .null),
      ("cause", match r.cause with
        | .exc c => toJson (w.ex c).cls.key
        | _ => .null),
      ("ctx", match r.ctx with
        | .exc c => if r.cls = .timeoutE then toJson (w.ex c).cls.key else .null
        | _ => .null)])]
  | d + 1, v => encG5 tops w (d + 1) v

def encFinalG6 (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG6 tops w 6
  let afs := (List.range w.naf).map fun i =>
    let x := w.af i
    let t := w.tk i
    let base := [toJson x.st.name, e x.result, e x.exc, e x.cancelMsg, e x.cancelledExc,
      toJson x.logTb,
      (match x.cbs with
       | none => .null
       | some r => Json.arr ((w.cbl r).map fun (f, c) => Json.arr #[e f, e c]).toArray),
      e x.loop, e x.blocking, e x.awaitedBy]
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
  let tos := (List.range w.ntos).map fun k =>
    let t := w.tos k
    Json.arr #[toJson t.st.value, e t.handler, e t.task, e t.when, (match t.cancelling with
      | some c => e c
      | none => "missing")]
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray),
    ("loops", Json.arr lps.toArray), ("timers", Json.arr tms.toArray), ("tmos", Json.arr tos.toArray),
    ("frames", Json.arr (tops.map fun n => toJson (w.frames n).st.pyName).toArray),
    ("cur", Json.arr (w.cur.map fun (a, b) => Json.arr #[e a, e b]).toArray)]

def runListG6 (P : Ops) : List G6Op → List Nat → CW → List Json → CW × List Nat × List Json
  | [], tops, w, log => (w, tops, log)
  | op :: ops, tops, w, log =>
    match runG6 P tops op w with
    | (w', .ok (v, tops')) => runListG6 P ops tops' w' (log ++ [Json.mkObj [("ok", encG6 tops' w' 6 v)]])
    | (w', .error x) => runListG6 P ops tops w' (log ++ [Json.mkObj [("err", encG6 tops w' 6 x)]])

def runCaseG6 (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getG6Op
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let w0 : CW := { cos := fun k => cos.getD k [], hb := hbT }
  let (w, tops, log) := runListG6 (opsG6 60) ops [] w0 []
  return Json.mkObj [("ok", encFinalG6 tops w log)]

end PyLean.AsyncioFut.H
