import PyLean.AsyncioFut.TaskG3Diff

/-!
`opsG4`, the difftest's classes for `tasks.py` group 4, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g4"` (`difftest/asynciofut_diff.py --suite g4`).

`opsG4` is `opsG3` (`TaskG3Diff.lean`) plus: calls of `tasks._release_waiter` and of the
`_on_completion` closures `_wait` makes (with the pure-Python module helpers, `envPy`), and the
truth of a `list` (`list_bool`: non-empty).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

section
variable (P : Ops)

def callG4 (f : V) (args : List V) : M V :=
  match f, args with
  | .releaseWaiterFn, wt :: rest => releaseWaiter P wt rest
  | .onCompl n, [x] => onCompletion P (envPy P) n x
  | f, args => callG3 P f args

end

def truthG4 (v : V) : M Bool := do
  match v with
  | .lst c => pure !((← getW).lists c).isEmpty
  | v => truth0 v

/-- Iteration: `opsG3`'s, plus a `str` (its characters, `unicode_iter`). -/
def iterG4 (v : V) : M (List V) :=
  match v with
  | .str s => pure (s.toList.map fun c => .str c.toString)
  | v => iterG v

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG4 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG3 (opsG4 n)
      getA := getA0
      setA := setAT
      truth := truthG4
      callF := callG4 (opsG4 n)
      unpack4 := unpack0
      iterL := iterG4
      repr := reprT (opsG4 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCbT
      getEventLoop := gel0 }

inductive G4Op where
  | g3 (op : G3Op)
  | wait (fs t rw : G3Arg)

def getG4Op (j : Json) : Except String G4Op := do
  let a ← j.getArr?
  let g (i : Nat) : Except String G3Arg := getG3Arg (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "wait" => return .wait (← g 1) (← g 2) (← g 3)
  | _ => return .g3 (← getG3Op j)

def runG4 (P : Ops) (tops : List Nat) : G4Op → M (V × List Nat)
  | .g3 op => runG3 P tops op
  | .wait fs t rw => do
    let fs ← evalG3 tops fs
    let t ← evalG3 tops t
    let rw ← evalG3 tops rw
    let f ← newFrame (.wait fs t rw)
    match f with
    | .frame k _ => pure (f, tops ++ [k])
    | _ => pure (f, tops)

/-- The suite's encoding: `encG3`, plus `_release_waiter`, 2-tuples, and an `_on_completion`
closure by its `waiter` cell. -/
def encG4 (tops : List Nat) (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | _, .releaseWaiterFn => "releaseWaiter"
  | d + 1, .tup2 a b => Json.mkObj [("tup", Json.arr #[encG4 tops w d a, encG4 tops w d b])]
  | d + 1, .onCompl n => Json.mkObj [("onCompl", encG4 tops w d (w.wcl n).waiter)]
  | d + 1, .set s => Json.mkObj [("set", Json.arr ((w.sets s).map (encG4 tops w d)).toArray)]
  | d + 1, .exc i =>
    let r := w.ex i
    Json.mkObj [("exc", Json.mkObj [("cls", toJson r.cls.key),
      ("args", Json.arr (r.args.map (encG4 tops w d)).toArray),
      ("tag", match r.tag with | some t => toJson t | none => .null),
      ("cause", match r.cause with
        | .exc c => toJson (w.ex c).cls.key
        | _ => .null)])]
  | d + 1, v => encG3 tops w (d + 1) v

def encFinalG4b (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG4 tops w 6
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

def encFinalG4 (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG4 tops w 6
  let base := encFinalG4b tops w log
  let afs := (List.range w.naf).map fun i =>
    let x := w.af i
    Json.arr #[e x.awaitedBy, (match x.cbs with
       | none => .null
       | some r => Json.arr ((w.cbl r).map fun (f, c) => Json.arr #[e f, e c]).toArray)]
  let lps := (List.range w.nlp).map fun l =>
    Json.arr ((w.lp l).ready.map fun h => Json.arr #[e h.fn, Json.arr (h.args.map e).toArray]).toArray
  base.mergeObj (Json.mkObj [("g4", Json.arr afs.toArray), ("ready4", Json.arr lps.toArray)])

def runListG4 (P : Ops) : List G4Op → List Nat → CW → List Json → CW × List Nat × List Json
  | [], tops, w, log => (w, tops, log)
  | op :: ops, tops, w, log =>
    match runG4 P tops op w with
    | (w', .ok (v, tops')) => runListG4 P ops tops' w' (log ++ [Json.mkObj [("ok", encG4 tops' w' 6 v)]])
    | (w', .error x) => runListG4 P ops tops w' (log ++ [Json.mkObj [("err", encG4 tops w' 6 x)]])

def runCaseG4 (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getG4Op
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let ords ← match j.getObjVal? "ords" with
    | .ok a => (← a.getArr?).toList.mapM fun f => do (← f.getArr?).toList.mapM getTArg.getTV
    | .error _ => pure []
  let w0 : CW := { cos := fun k => cos.getD k [], hb := hbT }
  let w0 : CW := { w0 with irank := fun n v => (ords.getD n []).idxOf v }
  let (w, tops, log) := runListG4 (opsG4 60) ops [] w0 []
  return Json.mkObj [("ok", encFinalG4 tops w log)]

end PyLean.AsyncioFut.H
