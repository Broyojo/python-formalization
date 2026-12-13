import PyLean.AsyncioFut.TaskG6Diff
import PyLean.AsyncioFut.TaskG7Model

/-!
`opsG7`, the difftest's classes for `tasks.py` group 7, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g7"` (`difftest/asynciofut_diff.py --suite g7`).

`opsG7` is `opsG6` (`TaskG6Diff.lean`) plus: calls of the closures `callback`
(`run_coroutine_threadsafe`) and `factory` (`create_eager_task_factory`), and the difftest's
constructor objects `CB(k)` called with keywords (`CtorCB.__call__(*a, **kw)`: raise when `k` is a
raiser, else return the new list `[*a, *kw, *kw.values()]`).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

/-- Split `args` of a keyword call into positional arguments and `(name, value)` pairs. -/
def kwSplit (kws : List String) (args : List V) : List V × List (String × V) :=
  let np := args.length - kws.length
  (args.take np, kws.zip (args.drop np))

section
variable (P : Ops)

def methG7 (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | .ucb k, .callKw kws, args =>
    match w.raisers.lookup k with
    | some c => raiseNew0 c
    | none =>
      let (pos, kv) := kwSplit kws args
      newLst (pos ++ kv.map (fun p => .str p.1) ++ kv.map Prod.snd)
  | .eagerFac n, .callKw kws, args =>
    let (pos, kv) := kwSplit kws args
    eagerCall P n pos kv
  | o, m, args => methG6 P o m args

def callG7 (f : V) (args : List V) : M V :=
  match f, args with
  | .rctsCb n, [] => rctsCallback P n
  | .eagerFac n, args => eagerCall P n args []
  | .bound (.aci n) .handleCompletion, [f] => acHandleCompletion P (envPy P) n f
  | .bound (.aci n) .handleTimeout, [] => acHandleTimeout P (envPy P) n
  | f, args => callG5 P f args

end

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG7 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG7 (opsG7 n)
      getA := getA5
      setA := setA5
      truth := truthG4
      callF := callG7 (opsG7 n)
      unpack4 := unpack0
      iterL := iterG4
      repr := reprT (opsG7 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCb5
      getEventLoop := gel0 }

inductive G7Op where
  | g6 (op : G6Op)
  | rcts (c l : G3Arg)
  | eagerNew (c : G3Arg)
  | eagerCall (k : Nat) (pos : List G3Arg) (kws : List (String × G3Arg))
  | newCF
  | cfCall (j : Nat) (m : Meth) (args : List G3Arg)
  | asc (fs t : G3Arg)
  | acNext (k : Nat)
  | acAnext (k : Nat)

def methOfG7 (s : String) : Except String Meth :=
  match [Meth.cancel, .setResult, .setException, .setRunningOrNotifyCancel, .done].find? (·.pyName == s) with
  | some m => .ok m
  | none => .error s!"bad method {s}"

def getG7Op (j : Json) : Except String G7Op := do
  let a ← j.getArr?
  let g (i : Nat) : Except String G3Arg := getG3Arg (a.getD i .null)
  let gl (i : Nat) : Except String (List G3Arg) := do (← (a.getD i .null).getArr?).toList.mapM getG3Arg
  match ← (a.getD 0 .null).getStr? with
  | "rcts" => return .rcts (← g 1) (← g 2)
  | "eagerNew" => return .eagerNew (← g 1)
  | "eagerCall" =>
    let kws ← (← (a.getD 3 .null).getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      pure ((← (q.getD 0 .null).getStr?), (← getG3Arg (q.getD 1 .null)))
    return .eagerCall (← (a.getD 1 .null).getNat?) (← gl 2) kws
  | "newCF" => return .newCF
  | "asc" => return .asc (← g 1) (← g 2)
  | "acNext" => return .acNext (← (a.getD 1 .null).getNat?)
  | "acAnext" => return .acAnext (← (a.getD 1 .null).getNat?)
  | "cfCall" => return .cfCall (← (a.getD 1 .null).getNat?) (← methOfG7 (← (a.getD 2 .null).getStr?)) (← gl 3)
  | _ => return .g6 (← getG6Op j)

def runG7 (P : Ops) (tops : List Nat) : G7Op → M (V × List Nat)
  | .g6 op@(.g5 (.g4 (.g3 (.send k _)))) | .g6 op@(.g5 (.g4 (.g3 (.throw k _)))) =>
    if k ≥ tops.length then pure (.none, tops) else runG6 P tops op
  | .g6 op@(.g5 (.g4 (.g3 (.task (.frameAt k) _)))) =>
    if k ≥ tops.length then pure (.none, tops) else runG6 P tops op
  | .g6 op => runG6 P tops op
  | .rcts c l => do
    let c ← evalG3 tops c
    let l ← evalG3 tops l
    pure (← rcts P c l, tops)
  | .eagerNew c => do
    let c ← evalG3 tops c
    pure (← eagerNew c, tops)
  | .eagerCall k pos kws => do
    if k ≥ (← getW).necl then return (.none, tops)
    let pos ← pos.mapM (evalG3 tops)
    let kws ← kws.mapM fun (s, a) => do pure (s, ← evalG3 tops a)
    pure (← eagerCall P k pos kws, tops)
  | .newCF => do pure (← newCFut, tops)
  | .cfCall j m args => do
    if j ≥ (← getW).ncf then return (.none, tops)
    let args ← args.mapM (evalG3 tops)
    pure (← P.meth (.cfut j) m args, tops)
  | .asc fs t => do
    let fs ← evalG3 tops fs
    let t ← evalG3 tops t
    pure (← asCompleted P (envPy P) fs t, tops)
  | .acNext k => do
    if k ≥ (← getW).nacs then return (.none, tops)
    let o ← acNext k
    match o with
    | .frame m _ => pure (o, tops ++ [m])
    | _ => pure (o, tops)
  | .acAnext k => do
    if k ≥ (← getW).nacs then return (.none, tops)
    let o ← newFrame (.acAnext k)
    match o with
    | .frame m _ => pure (o, tops ++ [m])
    | _ => pure (o, tops)

/-- The suite's encoding: `encG6`, plus the closures by their cells. -/
def encG7 (tops : List Nat) (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | d + 1, .rctsCb n => Json.mkObj [("rctsCb", Json.arr #[encG7 tops w d (w.rcl n).coro,
      encG7 tops w d (w.rcl n).future])]
  | d + 1, .eagerFac n => Json.mkObj [("eagerFac", encG7 tops w d (w.ecl n))]
  | d + 1, .lst c => Json.mkObj [("list", Json.arr ((w.lists c).map (encG7 tops w d)).toArray)]
  | d + 1, v => encG6 tops w (d + 1) v

def encFinalG7 (tops : List Nat) (w : CW) (log : List Json) : Json :=
  let e := encG7 tops w 6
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
  let cfs := (List.range w.ncf).map fun j =>
    let c := w.cf j
    Json.arr #[toJson c.st.name, e c.result, e c.exc, Json.arr (c.cbs.map e).toArray]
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
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray), ("cfs", Json.arr cfs.toArray),
    ("loops", Json.arr lps.toArray), ("timers", Json.arr tms.toArray),
    ("frames", Json.arr (tops.map fun n => toJson (w.frames n).st.pyName).toArray),
    ("cur", Json.arr (w.cur.map fun (a, b) => Json.arr #[e a, e b]).toArray),
    ("closed", Json.arr (w.closed.map e).toArray), ("logged", toJson w.logged)] |>.mergeObj
    (if w.nacs = 0 then Json.mkObj [] else Json.mkObj [("acis", Json.arr ((List.range w.nacs).map fun n =>
      let a := w.acs n
      Json.arr #[Json.arr (a.q.items.map e).toArray, Json.arr (a.q.getters.map e).toArray, toJson a.q.unf,
        toJson a.q.finished, e a.q.loop, e a.th, e a.cur,
        (match a.todo with
         | some t => Json.arr ((w.sets t).map e).toArray
         | none => "missing"),
        (match a.left with
         | some l => toJson l
         | none => "missing")]).toArray)])

def runListG7 (P : Ops) : List G7Op → List Nat → CW → List Json → CW × List Nat × List Json
  | [], tops, w, log => (w, tops, log)
  | op :: ops, tops, w, log =>
    match runG7 P tops op w with
    | (w', .ok (v, tops')) => runListG7 P ops tops' w' (log ++ [Json.mkObj [("ok", encG7 tops' w' 6 v)]])
    | (w', .error x) => runListG7 P ops tops w' (log ++ [Json.mkObj [("err", encG7 tops w' 6 x)]])

def runCaseG7 (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getG7Op
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let ords ← match j.getObjVal? "ords" with
    | .ok a => (← a.getArr?).toList.mapM fun f => do (← f.getArr?).toList.mapM fun x => do
        match ← getGArg x with
        | .v v => pure v
        | _ => throw "bad ords value"
    | .error _ => pure []
  let w0 : CW := { cos := fun k => cos.getD k [], hb := hbT }
  let w0 : CW := { w0 with irank := fun n v => (ords.getD n []).idxOf v }
  let (w, tops, log) := runListG7 (opsG7 60) ops [] w0 []
  return Json.mkObj [("ok", encFinalG7 tops w log)]

end PyLean.AsyncioFut.H
