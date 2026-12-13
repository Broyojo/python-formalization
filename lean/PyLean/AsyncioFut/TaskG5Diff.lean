import PyLean.AsyncioFut.TaskG4Diff
import PyLean.AsyncioFut.TaskG5Model

/-!
`opsG5`, the difftest's classes for `tasks.py` group 5, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g5"` (`difftest/asynciofut_diff.py --suite g5`).

`opsG5` is `opsG4` (`TaskG4Diff.lean`) plus: calls of the closures of `shield` and `gather` (with
the pure-Python module helpers, `envPy5`), the attributes `_cancel_message` and `_cancel_requested`
of a `_PyFuture`/`_GatheringFuture`, and the assignment `fut._log_destroy_pending = False` (kept
for a `Task`, whose `__del__` reads it; an instance attribute nothing reads on another future).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

/-- The pure-Python module globals, with `current_task(loop)` (`_py_current_task`). -/
def envPy5 (P : Ops) : Env5 := { envPy P with curL := currentTask P }

section
variable (P : Ops)

def callG5 (f : V) (args : List V) : M V :=
  match f, args with
  | .shInner n, [x] => shInnerCb P n x
  | .shOuter n, [x] => shOuterCb P (envPy5 P) n x
  | .shClear n, [x] => shClearCb (envPy5 P) n x
  | .gDone n, [x] => gdCb P (envPy5 P) n x
  | f, args => callG4 P f args

end

/-- `o._cancel_message` (`futures.py:55`, an attribute of every `_PyFuture`) and
`o._cancel_requested` (set by `_GatheringFuture.__init__`, `tasks.py:774`; missing on any other
object). -/
def getA5 (o : V) (a : Attr) : M V := do
  match o, a with
  | .afut i, .cancelMessage => pure (← getAF i).cancelMsg
  | .afut i, .cancelRequested => do
    let g := (← getW).gf i
    if g.isGF ∧ g.children.isSome then pure (.bool g.cancelReq) else attrErr (.afut i) "_cancel_requested"
  | o, a => getA0 o a

def setA5 (o : V) (a : Attr) (v : V) : M Unit := do
  match o, a, v with
  | .afut i, .logDestroy, .bool b => modTK i fun t => { t with logDestroy := b }
  | o, a, v => setAT o a v

/-- `format_helpers._format_callback_source(fn, ())` of the closures (`co_firstlineno` of each
`def`; `~` stands for the install path, which the difftest does not compare). -/
def fmtCb5 (v : V) : M String :=
  match v with
  | .shClear _ => pure "shield.<locals>._clear_awaited_by_callback() at ~/asyncio/tasks.py:987"
  | .shInner _ => pure "shield.<locals>._inner_done_callback() at ~/asyncio/tasks.py:990"
  | .shOuter _ => pure "shield.<locals>._outer_done_callback() at ~/asyncio/tasks.py:1003"
  | .gDone _ => pure "gather.<locals>._done_callback() at ~/asyncio/tasks.py:838"
  | v => fmtCbT v

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG5 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG3 (opsG5 n)
      getA := getA5
      setA := setA5
      truth := truthG4
      callF := callG5 (opsG5 n)
      unpack4 := unpack0
      iterL := iterG4
      repr := reprT (opsG5 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCb5
      getEventLoop := gel0 }

inductive G5Op where
  | g4 (op : G4Op)
  | shield (a : G3Arg)
  | gather (args : List G3Arg) (rexc : G3Arg)

def getG5Op (j : Json) : Except String G5Op := do
  let a ← j.getArr?
  let g (i : Nat) : Except String G3Arg := getG3Arg (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "shield" => return .shield (← g 1)
  | "gather" => return .gather (← (← (a.getD 1 .null).getArr?).toList.mapM getG3Arg) (← g 2)
  | _ => return .g4 (← getG4Op j)

def runG5 (P : Ops) (tops : List Nat) : G5Op → M (V × List Nat)
  | .g4 op => runG4 P tops op
  | .shield a => do
    let a ← evalG3 tops a
    pure (← shieldF P (envPy5 P) a, tops)
  | .gather args r => do
    let args ← args.mapM (evalG3 tops)
    let r ← evalG3 tops r
    pure (← gatherF P (envPy5 P) args r, tops)

/-- The suite's encoding: `encG4`, plus lists by their contents and the closures by their cells. -/
def encG5 (tops : List Nat) (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | d + 1, .lst c => Json.mkObj [("list", Json.arr ((w.lists c).map (encG5 tops w d)).toArray)]
  | d + 1, .shInner n => Json.mkObj [("shInner", encG5 tops w d (w.scl n).outer)]
  | d + 1, .shOuter n => Json.mkObj [("shOuter", encG5 tops w d (w.scl n).inner)]
  | d + 1, .shClear n => Json.mkObj [("shClear", encG5 tops w d (w.scl n).cur)]
  | d + 1, .gDone n => Json.mkObj [("gDone", Json.arr #[encG5 tops w d (w.gcl n).outer,
      encG5 tops w d (w.gcl n).children])]
  | d + 1, .exc i =>
    let r := w.ex i
    Json.mkObj [("exc", Json.mkObj [("cls", toJson r.cls.key),
      ("args", Json.arr (r.args.map (encG5 tops w d)).toArray),
      ("tag", match r.tag with | some t => toJson t | none => .null),
      ("cause", match r.cause with
        | .exc c => toJson (w.ex c).cls.key
        | _ => .null)])]
  | d + 1, .set s => Json.mkObj [("set", Json.arr ((w.sets s).map (encG5 tops w d)).toArray)]
  | d + 1, v => encG4 tops w (d + 1) v

def encFinalG5 (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG5 tops w 6
  let afs := (List.range w.naf).map fun i =>
    let x := w.af i
    let t := w.tk i
    let g := w.gf i
    let base := [toJson x.st.name, e x.result, e x.exc, e x.cancelMsg, e x.cancelledExc,
      toJson x.logTb,
      (match x.cbs with
       | none => .null
       | some r => Json.arr ((w.cbl r).map fun (f, c) => Json.arr #[e f, e c]).toArray),
      e x.loop, e x.blocking, e x.awaitedBy]
    let extra := if t.isTask then [e t.name, toJson t.ncancel, toJson t.mustCancel, e t.waiter,
      e t.coro, toJson t.logDestroy] else []
    let extraG := if g.isGF then [(match g.children with
      | some c => e c
      | none => .null), toJson g.cancelReq] else []
    Json.arr (base ++ extra ++ extraG).toArray
  let lps := (List.range w.nlp).map fun l =>
    let x := w.lp l
    Json.arr #[toJson x.closed,
      Json.arr (x.ready.map fun h => Json.arr #[e h.fn, Json.arr (h.args.map e).toArray, e h.ctx]).toArray,
      Json.arr (x.handled.map e).toArray]
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray),
    ("loops", Json.arr lps.toArray),
    ("cur", Json.arr (w.cur.map fun (a, b) => Json.arr #[e a, e b]).toArray),
    ("closed", Json.arr (w.closed.map e).toArray)]

def runListG5 (P : Ops) : List G5Op → List Nat → CW → List Json → CW × List Nat × List Json
  | [], tops, w, log => (w, tops, log)
  | op :: ops, tops, w, log =>
    match runG5 P tops op w with
    | (w', .ok (v, tops')) => runListG5 P ops tops' w' (log ++ [Json.mkObj [("ok", encG5 tops' w' 6 v)]])
    | (w', .error x) => runListG5 P ops tops w' (log ++ [Json.mkObj [("err", encG5 tops w' 6 x)]])

def runCaseG5 (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getG5Op
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let w0 : CW := { cos := fun k => cos.getD k [], hb := hbT }
  let (w, tops, log) := runListG5 (opsG5 60) ops [] w0 []
  return Json.mkObj [("ok", encFinalG5 tops w log)]

end PyLean.AsyncioFut.H
