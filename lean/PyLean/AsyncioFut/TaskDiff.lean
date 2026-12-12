import PyLean.AsyncioFut.HDiff
import PyLean.AsyncioFut.TaskOps

/-!
Differential-testing handler for `"mod": "asynciofut", "fn": "t"`: programs over pure-Python
tasks (`tasks._PyTask`, through the difftest's subclass `T`) run with `opsT`. See
`difftest/asynciofut_diff.py` (`--suite t`).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff

def eclsOfKeyT (s : String) : Except String ECls :=
  match s with
  | "KeyboardInterrupt" => .ok .keyboard
  | "SystemExit" => .ok .systemExit
  | s => eclsOfKey s

def methOfT (s : String) : Except String Meth :=
  match [Meth.cancelled, .done, .cancel, .result, .exception, .setResult, .setException,
      .addDoneCallback, .getLoop, .step, .wakeup, .uncancel, .cancelling].find? (·.pyName == s) with
  | some m => .ok m
  | none => .error s!"bad method {s}"

inductive TArg where
  | v (x : V)
  | newExc (c : ECls) (msg : Option V) (tag : Nat)
  | ctxOf (i : Nat)
  | newSet
  | newCtx

partial def getTArg (j : Json) : Except String TArg := do
  if let .ok k := j.getObjVal? "coro" then return .v (.coro (← k.getNat?))
  if let .ok k := j.getObjVal? "gen" then return .v (.gen (← k.getNat?))
  if let .ok k := j.getObjVal? "ctxOf" then return .ctxOf (← k.getNat?)
  if let .ok _ := j.getObjVal? "newSet" then return .newSet
  if let .ok _ := j.getObjVal? "newCtx" then return .newCtx
  if let .ok e := j.getObjVal? "newExc" then
    let a ← e.getArr?
    let c ← eclsOfKeyT (← (a.getD 0 .null).getStr?)
    let msg ← match a.getD 1 .null with
      | .null => pure none
      | .str m => pure (some (V.str m))
      | m => match ← getArg m with
        | .v x => pure (some x)
        | _ => .error "bad exception argument"
    return .newExc c msg (← (a.getD 2 .null).getNat?)
  match ← getArg j with
  | .v x => pure (.v x)
  | _ => .error s!"bad arg {j.compress}"

def evalTArg : TArg → M V
  | .v x => pure x
  | .newExc c msg tag => newExc { cls := c, args := msg.toList, tag := some tag }
  | .ctxOf i => do pure (← getTK i).ctx
  | .newSet => newSetOf []
  | .newCtx => H.newCtx

/-- A coroutine step; values only (no fresh exceptions). -/
partial def getStep (j : Json) : Except String CoStep := do
  let a ← j.getArr?
  let val (k : Nat) : Except String V := do
    match ← getTArg (a.getD k .null) with
    | .v x => pure x
    | _ => .error "bad step value"
  match ← (a.getD 0 .null).getStr? with
  | "y" => return .yld (← val 1)
  | "yb" => return .yldBlk (← val 1)
  | "r" => return .ret (← val 1)
  | "x" => return .raiseC (← eclsOfKeyT (← (a.getD 1 .null).getStr?))
  | "rt" => return .rethrow
  | "a" =>
    let args ← (← (a.getD 3 .null).getArr?).toList.mapM fun x => do
      match ← getTArg x with
      | .v v => pure v
      | _ => .error "bad step arg"
    return .act (← val 1) (← methOfT (← (a.getD 2 .null).getStr?)) args (← getStep (a.getD 4 .null))
  | s => .error s!"bad step {s}"

inductive TOp where
  | newLoop
  | setRunning (l : Option Nat)
  | closeLoop (l : Nat)
  | raiser (k : Nat) (c : ECls)
  | newAF (l : Nat)
  | newTask (coro loop name ctx eager : TArg)
  | call (i : Nat) (m : Meth) (args : List TArg)
  | setName (i : Nat) (a : TArg)
  | tdel (i : Nat)
  | runOne (l : Nat)
  | current (a : TArg)
  | all (a : TArg)
  | create (coro : TArg) (kws : List (String × TArg))
  | reg (k : String) (a : TArg)

def getTOp (j : Json) : Except String TOp := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let g (i : Nat) : Except String TArg := getTArg (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "newLoop" => return .newLoop
  | "setRunning" => return .setRunning (match a.getD 1 .null with
      | .null => none
      | x => x.getNat?.toOption)
  | "closeLoop" => return .closeLoop (← n 1)
  | "raiser" => return .raiser (← n 1) (← eclsOfKeyT (← (a.getD 2 .null).getStr?))
  | "newAF" => return .newAF (← n 1)
  | "newTask" => return .newTask (← g 1) (← g 2) (← g 3) (← g 4) (← g 5)
  | "call" =>
    let args ← (← (a.getD 3 .null).getArr?).toList.mapM getTArg
    return .call (← n 1) (← methOfT (← (a.getD 2 .null).getStr?)) args
  | "setName" => return .setName (← n 1) (← g 2)
  | "tdel" => return .tdel (← n 1)
  | "runOne" => return .runOne (← n 1)
  | "current" => return .current (← g 1)
  | "all" => return .all (← g 1)
  | "create" =>
    let kws ← (← (a.getD 2 .null).getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      pure ((← (q.getD 0 .null).getStr?), (← getTArg (q.getD 1 .null)))
    return .create (← g 1) kws
  | "reg" => return .reg (← (a.getD 1 .null).getStr?) (← g 2)
  | s => .error s!"unknown op {s}"

/-- Run the first handle of loop `l` with `l` running, inside its context (`ctx.run`). -/
def runOneT (P : Ops) (l : Nat) : M V := do
  let x ← getLp l
  match x.ready with
  | [] => pure .none
  | h :: rest => do
    modLp l fun y => { y with ready := rest }
    let prev := (← getW).running
    modW fun w => { w with running := .loop l }
    let r ← capture (if h.ctx = .none then P.callF h.fn h.args else ctxRun h.ctx (P.callF h.fn h.args))
    modW fun w => { w with running := prev }
    let _ ← rethrow r
    pure .none

def runT (P : Ops) : TOp → M V
  | .newLoop => fun w => ({ w with lp := upd w.lp w.nlp {}, nlp := w.nlp + 1 }, .ok (.loop w.nlp))
  | .setRunning l => do
    modW fun w => { w with running := match l with | some l => .loop l | none => .none }
    pure .none
  | .closeLoop l => do modLp l (fun y => { y with closed := true }); pure .none
  | .raiser k c => do modW (fun w => { w with raisers := (k, c) :: w.raisers }); pure .none
  | .newAF l => fun w =>
    ({ w with af := upd w.af w.naf { loop := .loop l, cbs := some w.ncbl }, naf := w.naf + 1,
              cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 },
     .ok (.afut w.naf))
  | .newTask c l nm cx e => do
    let c ← evalTArg c
    let l ← evalTArg l
    let nm ← evalTArg nm
    let cx ← evalTArg cx
    let e ← evalTArg e
    newTask P c l nm cx e
  | .call i m args => do P.meth (.afut i) m (← args.mapM evalTArg)
  | .setName i a => do taskSetName P i (← evalTArg a)
  | .tdel i => taskDel P i
  | .runOne l => runOneT P l
  | .current a => do currentTask (← evalTArg a)
  | .all a => do allTasks P (← evalTArg a)
  | .create c kws => do
    let c ← evalTArg c
    let kws ← kws.mapM fun (k, a) => do pure (k, ← evalTArg a)
    createTask P c kws
  | .reg k a => do
    let v ← evalTArg a
    match k with
    | "reg" => registerTask v
    | "unreg" => unregisterTask v
    | "regE" => registerEager v
    | _ => unregisterEager v
    pure .none

def encVT (w : CW) (v : V) : Json :=
  match v with
  | .set s => Json.mkObj [("set", toJson (((w.sets s).filterMap afIdx).mergeSort))]
  | v => encV w 6 v

def encRT (w : CW) (r : Except V V) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", encVT w v)]
  | .error e => Json.mkObj [("err", encV w 6 e)]

def encFinalT (w : CW) (log : List Json) : Json :=
  let e := encV w 6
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
      Json.arr (x.handled.map e).toArray]
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray),
    ("loops", Json.arr lps.toArray),
    ("cur", Json.arr (w.cur.map fun (a, b) => Json.arr #[e a, e b]).toArray),
    ("sched", Json.arr (w.sched.map e).toArray), ("eager", Json.arr (w.eager.map e).toArray),
    ("ctxOn", toJson w.ctxOn.length)]

def runListT (P : Ops) : List TOp → CW → List Json → CW × List Json
  | [], w, log => (w, log)
  | op :: ops, w, log =>
    let (w', r) := runT P op w
    runListT P ops w' (log ++ [encRT w' r])

def runCaseT (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getTOp
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let w0 : CW := { cos := fun k => cos.getD k [] }
  let (w, log) := runListT (opsT 60) ops w0 []
  return Json.mkObj [("ok", encFinalT w log)]

end PyLean.AsyncioFut.H
