import PyLean.AsyncioFut.CTaskDiff
import PyLean.DiffCore
import PyLean.AsyncioFut.Model
import PyLean.AsyncioFut.HDiff
import PyLean.AsyncioFut.TaskDiff
import PyLean.AsyncioFut.TaskG2Diff
import PyLean.AsyncioFut.TaskG4Diff
import PyLean.AsyncioFut.TaskG6Diff
import PyLean.AsyncioFut.TaskG7Diff
import PyLean.AsyncioFut.TaskG8Diff
import PyLean.AsyncioFut.FutValDiff
import PyLean.AsyncioFut.CValDiff
import PyLean.AsyncioFut.CRegDiff
import PyLean.AsyncioFut.CAllDiff
import PyLean.AsyncioFut.CEndDiff
import PyLean.AsyncioFut.CInitDiff
import PyLean.AsyncioFut.CThrowDiff

/-!
Differential-testing handler for `"mod": "asynciofut"`. A case gives the program (`ops`), the
hook script (`script`), each coroutine's answers (`coros`) and the `__eq__` groups of the
callback objects (`grp`: `CB(a) == CB(b)` by default iff `grp[a] == grp[b]`). The model runs the
program and reports the log, then probes every object with getters (`_state`, `_result`,
`_exception`, `_callbacks`, `_log_traceback`, `_asyncio_future_blocking`, `_cancel_message`,
and for tasks `cancelling()`, `_must_cancel`, `_fut_waiter`), the ready queues and the current
tasks. See `difftest/asynciofut_diff.py`.
-/

namespace PyLean.AsyncioFut

open Lean PyLean.Diff

def eclsOf (s : String) : Except String ECls :=
  match s with
  | "CancelledError" => .ok .cancelled
  | "InvalidStateError" => .ok .invalidState
  | "RuntimeError" => .ok .runtime
  | "TypeError" => .ok .typeErr
  | "AttributeError" => .ok .attribute
  | "KeyError" => .ok .keyErr
  | "StopIteration" => .ok .stopIteration
  | "ValueError" => .ok .valueErr
  | "KeyboardInterrupt" => .ok .keyboard
  | "IndexError" => .ok .indexErr
  | "int" => .ok .notExc
  | s =>
    if s.startsWith "U" then
      match (s.drop 1).toNat? with
      | some n => .ok (.user n)
      | none => .error s!"bad class {s}"
    else .error s!"bad class {s}"

def getExc (j : Json) : Except String PExc := do
  let cls ← eclsOf (← (← field j "cls").getStr?)
  let msg ← (← field j "msg").getStr?
  let tag := (j.getObjValD "tag").getNat?.toOption
  let cause ← match j.getObjValD "cause" with
    | .null => pure none
    | c => pure (some (← eclsOf (← c.getStr?)))
  pure { cls, msg, tag, cause }

partial def getObj (j : Json) : Except String Obj := do
  match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .num _ => pure (.int (← j.getInt?))
  | .str s => if s == "gen" then pure .gen else .error s!"bad obj {s}"
  | _ =>
    match j.getObjVal? "s" with
    | .ok s => return .str (← s.getStr?)
    | .error _ => pure ()
    match j.getObjVal? "cb" with
    | .ok k => return .cb (← k.getNat?)
    | .error _ => pure ()
    match j.getObjVal? "fut" with
    | .ok k => return .fut (← k.getNat?)
    | .error _ => pure ()
    match j.getObjVal? "exc" with
    | .ok e => return .exc (← getExc e)
    | .error _ => pure ()
    match j.getObjVal? "cls" with
    | .ok c => return .cls (← eclsOf (← c.getStr?))
    | .error _ => pure ()
    match j.getObjVal? "loop" with
    | .ok c => return .loop (← c.getNat?)
    | .error _ => .error s!"bad obj {j.compress}"

def getFl (j : Json) : Except String Flav := do
  match ← j.getStr? with
  | "c" => pure .c
  | "py" => pure .py
  | s => .error s!"bad flavour {s}"

partial def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let o (i : Nat) : Except String Obj := getObj (a.getD i .null)
  let fl (i : Nat) : Except String Flav := getFl (a.getD i .null)
  match ← (a.getD 0 .null).getStr? with
  | "new" => return .new (← fl 1) (← n 2)
  | "newUninit" => return .newUninit (← fl 1)
  | "init" => return .init (← n 1) (← n 2)
  | "result" => return .result (← n 1)
  | "exception" => return .exception (← n 1)
  | "setResult" => return .setResult (← n 1) (← o 2)
  | "setException" => return .setException (← n 1) (← o 2)
  | "cancel" => return .cancel (← n 1) (← o 2)
  | "cancelled" => return .cancelled (← n 1)
  | "done" => return .done (← n 1)
  | "addCb" => return .addCb (← n 1) (← n 2)
  | "removeCb" => return .removeCb (← n 1) (← n 2)
  | "getLoop" => return .getLoop (← n 1)
  | "makeCancelledError" => return .makeCancelledError (← n 1)
  | "getBlocking" => return .getBlocking (← n 1)
  | "setBlocking" => return .setBlocking (← n 1) (← o 2)
  | "getCallbacks" => return .getCallbacks (← n 1)
  | "getState" => return .getState (← n 1)
  | "getLogTb" => return .getLogTb (← n 1)
  | "setLogTb" => return .setLogTb (← n 1) (← o 2)
  | "getCancelMsg" => return .getCancelMsg (← n 1)
  | "setCancelMsg" => return .setCancelMsg (← n 1) (← o 2)
  | "getResultAttr" => return .getResultAttr (← n 1)
  | "getExcAttr" => return .getExcAttr (← n 1)
  | "iter" => return .iter (← n 1)
  | "iterNext" => return .iterNext (← n 1)
  | "iterThrow" => return .iterThrow (← n 1) (← getExc (a.getD 2 .null))
  | "iterClose" => return .iterClose (← n 1)
  | "runOne" => return .runOne (← n 1)
  | "newTask" => return .newTask (← fl 1) (← n 2) (← n 3)
  | "cancelling" => return .cancelling (← n 1)
  | "uncancel" => return .uncancel (← n 1)
  | "getMustCancel" => return .getMustCancel (← n 1)
  | "getFutWaiter" => return .getFutWaiter (← n 1)
  | "enterTask" => return .enterTask (← fl 1) (← n 2) (← o 3)
  | "leaveTask" => return .leaveTask (← fl 1) (← n 2) (← o 3)
  | "swapTask" => return .swapTask (← fl 1) (← n 2) (← o 3)
  | "currentTask" => return .currentTask (← fl 1) (← n 2)
  | s => .error s!"unknown op {s}"

def getOps (j : Json) : Except String (List Op) := do (← j.getArr?).toList.mapM getOp

def getAct (j : Json) : Except String Act := do
  let ops ← getOps (← field j "ops")
  let out ← match ← field j "out" with
    | .str "dflt" => pure Out.dflt
    | o => match o.getObjVal? "ret" with
      | .ok b => pure (.ret (← b.getBool?))
      | .error _ => pure (.raise (← getExc (← field o "raise")))
  pure { ops, out }

def getCoAct (j : Json) : Except String CoAct := do
  let ops ← getOps (← field j "ops")
  let r ← field j "resp"
  let resp ← match r.getObjVal? "yld" with
    | .ok o => pure (Resp.yld (← getObj o))
    | .error _ => match r.getObjVal? "ret" with
      | .ok o => pure (.ret (← getObj o))
      | .error _ => pure (.raise (← getExc (← field r "raise")))
  pure { ops, resp }

def encExc (e : PExc) : Json :=
  Json.mkObj [("cls", toJson e.cls.name), ("msg", toJson e.msg),
    ("tag", match e.tag with | some t => toJson t | none => .null),
    ("cause", match e.cause with | some c => toJson c.name | none => .null)]

partial def encObj : Obj → Json
  | .none => .null
  | .bool b => toJson b
  | .int i => toJson i
  | .str s => Json.mkObj [("s", toJson s)]
  | .cb k => Json.mkObj [("cb", toJson k)]
  | .fut f => Json.mkObj [("fut", toJson f)]
  | .exc e => Json.mkObj [("exc", encExc e)]
  | .cls c => Json.mkObj [("cls", toJson c.name)]
  | .it i => Json.mkObj [("it", toJson i)]
  | .loop l => Json.mkObj [("loop", toJson l)]
  | .gen => "gen"
  | .wakeup t => Json.mkObj [("wakeup", toJson t)]
  | .stopIter v => Json.mkObj [("stop", encObj v)]
  | .fnList l => Json.mkObj [("list", Json.arr (l.map fun (w, k) =>
      if w then Json.mkObj [("wakeup", toJson k)] else Json.mkObj [("cb", toJson k)]).toArray)]

def encR (r : Except PExc Obj) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", encObj v)]
  | .error e => Json.mkObj [("err", encExc e)]

def encEnt : Ent → Json
  | .op r => Json.mkObj [("op", encR r)]
  | .recv c e => Json.mkObj [("recv", Json.arr #[toJson c, match e with | some e => encExc e | none => .null])]
  | .handler e => Json.mkObj [("handler", encExc e)]

def encHandle : Nat × Handle → Json
  | (l, .cb (.wakeup t) f _) => Json.arr #[toJson l, "wakeup", toJson t, toJson f]
  | (l, .cb (.cb k) f _) => Json.arr #[toJson l, "cb", toJson k, toJson f]
  | (l, .cb _ f _) => Json.arr #[toJson l, "other", toJson f]
  | (l, .step t _) => Json.arr #[toJson l, "step", toJson t]

/-- Run a getter without hooks and encode its outcome. -/
def probe (w : World) (op : Op) : Json := encR (runOp 3 op w).2

def encFinal (w : World) : Json :=
  let objs := (List.range w.futs.length).map fun f =>
    let x := w.fut f
    let base := [Op.getState f, .getResultAttr f, .getExcAttr f, .getCallbacks f, .getLogTb f,
      .getBlocking f, .getCancelMsg f, .done f, .cancelled f]
    let extra := if x.task.isSome then [Op.cancelling f, .getMustCancel f, .getFutWaiter f] else []
    Json.arr ((base ++ extra).map (probe w)).toArray
  Json.mkObj [
    ("log", Json.arr (w.log.map encEnt).toArray),
    ("objs", Json.arr objs.toArray),
    ("ready", Json.arr (w.ready.map encHandle).toArray),
    ("cur", Json.arr #[probe w (.currentTask .c 0), probe w (.currentTask .py 0),
      probe w (.currentTask .py 1)])]

def runCase (j : Json) : Except String Json := do
  let ops ← getOps (← field j "ops")
  let script ← (← (← field j "script").getArr?).toList.mapM getAct
  let coros ← (← (← field j "coros").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getCoAct
  let grp ← (← (← field j "grp").getArr?).toList.mapM (·.getNat?)
  let w0 : World := { script, coros, eqv := fun a b => grp.getD a a == grp.getD b b }
  let w := runProg 400 ops w0
  return Json.mkObj [("ok", encFinal w)]

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | "h" => some (H.runCaseH j)
  | "t" => some (H.runCaseT j)
  | "g2" => some (H.runCaseG j)
  | "g3" => some (H.runCaseG3 j)
  | "g4" => some (H.runCaseG4 j)
  | "g5" => some (H.runCaseG5 j)
  | "g6" => some (H.runCaseG6 j)
  | "g7" => some (H.runCaseG7 j)
  | "g8" => some (H.runCaseG8 j)
  | "futval" => some (Val.Diff.futvalCase j)
  | "cfutval" => some (CVal.Diff.cfutvalCase j)
  | "ctask" => some (CTask.Diff.ctaskCase j)
  | "creg" => some (CReg.Diff.cregCase j)
  | "call" => some (CAll.Diff.callCase j)
  | "end" => some (CEnd.Diff.endCase j)
  | "clear" => some (CEnd.Diff.clearCase j)
  | "init" => some (CInit.Diff.initCase j)
  | "iterthrow" => some (CThrow.Diff.throwCase j)
  | _ => none

end PyLean.AsyncioFut
