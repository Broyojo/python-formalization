import PyLean.DiffCore
import PyLean.AsyncioLocks.Model

/-!
Differential-testing handler for `"mod": "asynciolocks"`. A case lists the primitives (`locks`
count, `events` count, `conds` as the index of each condition's lock, `sems` as
`[value, bounded]`, `queues` as `[kind, maxsize]`) and one program per task; the model runs the
FIFO loop to quiescence. The outcome is the operation log, each task's end state and the final
state of every primitive. See `difftest/asynciolocks_diff.py`.
-/

namespace PyLean.AsyncioLocks

open Lean PyLean.Diff

def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let z (i : Nat) : Except String Int := (a.getD i .null).getInt?
  match ← (a.getD 0 .null).getStr? with
  | "lAcq" => return .lAcq (← n 1)
  | "lRel" => return .lRel (← n 1)
  | "lLocked" => return .lLocked (← n 1)
  | "lEnter" => return .lEnter (← n 1)
  | "lExit" => return .lExit (← n 1)
  | "eWait" => return .eWait (← n 1)
  | "eSet" => return .eSet (← n 1)
  | "eClear" => return .eClear (← n 1)
  | "eIsSet" => return .eIsSet (← n 1)
  | "cWait" => return .cWait (← n 1)
  | "cNotify" => return .cNotify (← n 1) (← z 2)
  | "cNotifyAll" => return .cNotifyAll (← n 1)
  | "cAcq" => return .cAcq (← n 1)
  | "cRel" => return .cRel (← n 1)
  | "cLocked" => return .cLocked (← n 1)
  | "sAcq" => return .sAcq (← n 1)
  | "sRel" => return .sRel (← n 1)
  | "sLocked" => return .sLocked (← n 1)
  | "qPut" => return .qPut (← n 1) (← z 2)
  | "qGet" => return .qGet (← n 1)
  | "qPutNw" => return .qPutNw (← n 1) (← z 2)
  | "qGetNw" => return .qGetNw (← n 1)
  | "qDone" => return .qDone (← n 1)
  | "qJoin" => return .qJoin (← n 1)
  | "qShutdown" => return .qShutdown (← n 1) (← (a.getD 2 .null).getBool?)
  | "qSize" => return .qSize (← n 1)
  | "qFull" => return .qFull (← n 1)
  | "qEmpty" => return .qEmpty (← n 1)
  | "sleep0" => return .sleep0
  | "cancel" => return .cancel (← n 1)
  | s => throw s!"unknown op {s}"

def encVal : Val → Json
  | .none => .null
  | .bool b => toJson b
  | .int i => toJson i

def encOut : Except Exc Val → Json
  | .ok v => Json.mkObj [("ok", encVal v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def encTEnd : TEnd → Json
  | .pending => "pending"
  | .ok => "ok"
  | .cancelled => "cancelled"

def encWorld (w : World) : Json :=
  Json.mkObj [
    ("log", Json.arr (w.log.map fun (t, k, r) => Json.arr #[toJson t, toJson k, encOut r]).toArray),
    ("tasks", Json.arr (w.tasks.map (encTEnd ·.done)).toArray),
    ("locks", Json.arr (w.locks.map fun s => Json.arr #[toJson s.locked, toJson s.waiters.length]).toArray),
    ("events", Json.arr (w.events.map fun s => Json.arr #[toJson s.value, toJson s.waiters.length]).toArray),
    ("conds", Json.arr (w.conds.map fun s => toJson s.waiters.length).toArray),
    ("sems", Json.arr (w.sems.map fun s => Json.arr #[toJson s.value, toJson s.waiters.length]).toArray),
    ("queues", Json.arr (w.queues.map fun x => Json.arr #[toJson x.items, toJson x.getters.length,
      toJson x.putters.length, toJson x.unfinished, toJson x.isShutdown, toJson x.finished.value,
      toJson x.finished.waiters.length]).toArray)]

def getKind (s : String) : Except String QKind :=
  match s with
  | "fifo" => .ok .fifo
  | "lifo" => .ok .lifo
  | "prio" => .ok .prio
  | _ => .error s!"unknown queue kind {s}"

def runCase (j : Json) : Except String Json := do
  let nLocks ← getNat j "locks"
  let nEvents ← getNat j "events"
  let conds ← (← (← field j "conds").getArr?).toList.mapM (·.getNat?)
  let semsJ ← (← (← field j "sems").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← (a.getD 0 .null).getInt?, ← (a.getD 1 .null).getBool?)
  let queues ← (← (← field j "queues").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← getKind (← (a.getD 0 .null).getStr?), ← (a.getD 1 .null).getInt?)
  let progs ← (← (← field j "tasks").getArr?).toList.mapM fun p => do
    (← p.getArr?).toList.mapM getOp
  match semsJ.mapM fun (v, b) => semNew v b with
  | .error e => return encOut (.error e)
  | .ok sems =>
    match runLoop 100000 (initWorld progs nLocks nEvents conds sems queues) with
    | none => return encOut (.error .modelFuel)
    | some w => return Json.mkObj [("ok", encWorld w)]

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | _ => none

end PyLean.AsyncioLocks
