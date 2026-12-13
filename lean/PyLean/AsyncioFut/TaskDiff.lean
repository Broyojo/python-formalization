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
  | "TimeoutError" => .ok .timeoutE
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
  /-- A new `set` holding these values. -/
  | setOf (xs : List V)

partial def getTArg (j : Json) : Except String TArg := do
  if let .ok k := j.getObjVal? "coro" then return .v (.coro (← k.getNat?))
  if let .ok k := j.getObjVal? "fs" then return .v (.fset (← k.getNat?))
  if let .ok k := j.getObjVal? "k" then return .v (.ukey (← k.getNat?))
  if let .ok _ := j.getObjVal? "ni" then return .v .notImpl
  if let .ok a := j.getObjVal? "tup" then
    let xs ← (← a.getArr?).toList.mapM getTV
    match xs with
    | [a, b, c, d] => return .v (.tup4 a b c d)
    | _ => .error "bad tuple"
  if let .ok a := j.getObjVal? "setOf" then
    return .setOf (← (← a.getArr?).toList.mapM getTV)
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
where
  getTV (j : Json) : Except String V := do
    match ← getTArg j with
    | .v x => pure x
    | _ => .error s!"bad value {j.compress}"

def evalTArg : TArg → M V
  | .v x => pure x
  | .newExc c msg tag => newExc { cls := c, args := msg.toList, tag := some tag }
  | .ctxOf i => do pure (← getTK i).ctx
  | .newSet => newSetOf []
  | .newCtx => H.newCtx
  | .setOf xs => newSetOf xs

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
  | curPut (k v : TArg)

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
  | "curPut" => return .curPut (← g 1) (← g 2)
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
  | .current a => do currentTask P (← evalTArg a)
  | .all a => do allTasks P (← evalTArg a)
  | .create c kws => do
    let c ← evalTArg c
    let kws ← kws.mapM fun (k, a) => do pure (k, ← evalTArg a)
    createTask P c kws
  | .reg k a => do
    let v ← evalTArg a
    match k with
    | "reg" => registerTask P v
    | "unreg" => unregisterTask P v
    | "regE" => registerEager P v
    | _ => unregisterEager P v
    pure .none
  | .curPut k v => do
    curSet P (← evalTArg k) (← evalTArg v)
    pure .none

/-- The suite's encoding: `set`s by their members (the harness sorts them), the `frozenset`
constants by index, `K(k)`, `NotImplemented`, tuples item by item; the rest as `encV`. -/
def encT (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | d + 1, .set s => Json.mkObj [("set", Json.arr ((w.sets s).map (encT w d)).toArray)]
  | _, .fset s => Json.mkObj [("fs", toJson s)]
  | _, .ukey k => Json.mkObj [("k", toJson k)]
  | _, .notImpl => "NI"
  | d + 1, .tup4 a b c e => Json.mkObj [("tup", Json.arr #[encT w d a, encT w d b, encT w d c, encT w d e])]
  | d + 1, v => encV w (d + 1) v

def encVT (w : CW) (v : V) : Json := encT w 6 v

def encRT (w : CW) (r : Except V V) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", encVT w v)]
  | .error e => Json.mkObj [("err", encT w 6 e)]

def encFinalT (w : CW) (log : List Json) : Json :=
  let e := encT w 6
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
    -- the final iteration orders of the two sets are the last two stamps
    ("sched", Json.arr ((iterOrder w (w.nit + 1) w.sched).map e).toArray),
    ("eager", Json.arr ((iterOrder w w.nit w.eager).map e).toArray),
    ("ctxOn", toJson w.ctxOn.length),
    ("eqlog", Json.arr (w.eqLog.map fun (k, x) => Json.arr #[toJson k, e x]).toArray)]

def runListT (P : Ops) : List TOp → CW → List Json → CW × List Json
  | [], w, log => (w, log)
  | op :: ops, w, log =>
    let (w', r) := runT P op w
    runListT P ops w' (log ++ [encRT w' r])

/-- The difftest's stand-in for `hash()` of a `str` and of an identity-hashed object: distinct
objects get distinct values far from the small `int`s the cases use (CPython's values differ, but
only which hashes are equal matters, and `K` objects that copy a hash use `UH.of`). -/
def hbT : V → Int
  | .str s => 2 ^ 70 + (s.toList.foldl (fun acc c => acc * 1114112 + c.toNat + 1) 0 : Nat)
  | .afut i => 2 ^ 80 + 16 * i + 1
  | .loop i => 2 ^ 80 + 16 * i + 2
  | .coro i => 2 ^ 80 + 16 * i + 3
  | .gen i => 2 ^ 80 + 16 * i + 4
  | .exc i => 2 ^ 80 + 16 * i + 5
  | .ucb i => 2 ^ 80 + 16 * i + 6
  | .ukey i => 2 ^ 80 + 16 * i + 7
  | _ => 2 ^ 90

def getUH (j : Json) : Except String UH := do
  match j with
  | .num _ => return .ok (← j.getInt?)
  | _ =>
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "raise" => return .err (← eclsOfKeyT (← (a.getD 1 .null).getStr?)) (← (a.getD 2 .null).getStr?)
    | "nonint" => return .nonInt
    | "of" => match ← getTArg (a.getD 1 .null) with
      | .v x => return .of x
      | _ => .error "bad hash spec"
    | s => .error s!"bad hash spec {s}"

def getKEq (j : Json) : Except String KEq := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "ret" => match ← getTArg (a.getD 1 .null) with
    | .v x => return .ret x
    | _ => .error "bad eq spec"
  | "raise" => return .raiseE (← eclsOfKeyT (← (a.getD 1 .null).getStr?))
  | "ident" => return .ident
  | "seq" => return .seq (← (← (a.getD 1 .null).getArr?).toList.mapM getTArg.getTV)
  | "setCur" => return .setCur (← getTArg.getTV (a.getD 1 .null)) (← getTArg.getTV (a.getD 2 .null))
  | s => .error s!"bad eq spec {s}"

def runCaseT (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getTOp
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let keys ← match j.getObjVal? "keys" with
    | .ok a => (← a.getArr?).toList.mapM fun k => do
      let q ← k.getArr?
      pure ((← getUH (q.getD 0 .null)), (← getKEq (q.getD 1 .null)))
    | .error _ => pure []
  let fsets ← match j.getObjVal? "fsets" with
    | .ok a => (← a.getArr?).toList.mapM fun f => do (← f.getArr?).toList.mapM getTArg.getTV
    | .error _ => pure []
  let ords ← match j.getObjVal? "ords" with
    | .ok a => (← a.getArr?).toList.mapM fun f => do (← f.getArr?).toList.mapM getTArg.getTV
    | .error _ => pure []
  let pord ← match j.getObjVal? "pord" with
    | .ok a => (← a.getArr?).toList.mapM fun f => do
      let q ← f.getArr?
      let t ← match ← (q.getD 0 .null).getStr? with
        | "cur" => pure Tbl.cur
        | "sched" => pure Tbl.sched
        | "eager" => pure Tbl.eager
        | s => throw s!"bad table {s}"
      let sq ← (← (q.getD 3 .null).getArr?).toList.mapM fun e => do
        let r ← e.getArr?
        pure ((← getTArg.getTV (r.getD 0 .null)), (← (r.getD 1 .null).getNat?))
      pure (t, (← (q.getD 1 .null).getNat?), (← getTArg.getTV (q.getD 2 .null)), sq)
    | .error _ => pure []
  let w0 : CW := { cos := fun k => cos.getD k [] }
  let w0 : CW := { w0 with hb := hbT }
  let w0 : CW := { w0 with uh := fun k => (keys.getD k (.ok 0, .ident)).1 }
  let w0 : CW := { w0 with keq := fun k => (keys.getD k (.ok 0, .ident)).2 }
  let w0 : CW := { w0 with sets := fun i => fsets.getD i [] }
  let w0 : CW := { w0 with nset := fsets.length }
  -- each observed sequence is keyed by a representative entry, whose hash the model computes
  let ps : Tbl → Nat → Int → List (V × Nat) := fun t l h =>
    match pord.find? (fun q => q.1 == t && q.2.1 == l &&
        (match phash w0 hashFuel q.2.2.1 with
         | .ok h' => h' == h
         | .error _ => false)) with
    | some q => q.2.2.2
    | none => []
  let w0 : CW := { w0 with pseq := ps }
  let w0 : CW := { w0 with irank := fun n v => (ords.getD n []).idxOf v }
  let (w, log) := runListT (opsT 60) ops w0 []
  return Json.mkObj [("ok", encFinalT w log)]

end PyLean.AsyncioFut.H
