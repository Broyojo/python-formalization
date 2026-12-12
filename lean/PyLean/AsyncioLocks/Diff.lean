import PyLean.DiffCore
import PyLean.AsyncioLocks.Objects

/-!
Differential-testing handler for `"mod": "asynciolocks"`. A case lists the primitives (`locks`
count, `events` count, `conds` as the index of each condition's lock, `sems` as
`[value, bounded]`, `queues` as `[kind, maxsize]`) and one program per task; the model runs the
FIFO loop to quiescence. The outcome is the operation log, each task's end state and the final
state of every primitive. See `difftest/asynciolocks_diff.py`.
-/

namespace PyLean.AsyncioLocks

open Lean PyLean.Diff

def getPred (j : Json) : Except String Pred := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "evIsSet" => return .evIsSet (← (a.getD 1 .null).getNat?)
  | "qSize" => return .qSize (← (a.getD 1 .null).getNat?)
  | "boom" => return .boom
  | s => throw s!"unknown predicate {s}"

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
  | "cWaitFor" => return .cWaitFor (← n 1) (← getPred (a.getD 2 .null))
  | "bWait" => return .bWait (← n 1)
  | "bEnter" => return .bEnter (← n 1)
  | "bReset" => return .bReset (← n 1)
  | "bAbort" => return .bAbort (← n 1)
  | "bNWaiting" => return .bNWaiting (← n 1)
  | "bBroken" => return .bBroken (← n 1)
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

/-- `super().__repr__()` replaced by `<OBJ>` on both sides. -/
def objRes : List Char := "<OBJ>".toList

/-- The repr of every lock, event, condition and semaphore, in that order. -/
def reprs (w : World) : List Json :=
  w.locks.map (fun s => toJson (String.ofList (lockRepr objRes s))) ++
  w.events.map (fun s => toJson (String.ofList (evRepr objRes s))) ++
  w.conds.map (fun x => match condRepr objRes (.ok (w.locks.getD x.lock default).locked) x.waiters with
    | .ok r => toJson (String.ofList r)
    | .error _ => Json.null) ++
  (List.range w.sems.length).map (fun i => match (semRepr objRes i w).2 with
    | .ok r => toJson (String.ofList r)
    | .error _ => Json.null)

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
      toJson x.finished.waiters.length]).toArray),
    ("bars", Json.arr (w.bars.map fun x => Json.arr #[toJson (String.ofList x.state.value), toJson x.count]).toArray),
    ("reprs", Json.arr (reprs w).toArray)]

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
  let bars ← (← (← field j "bars").getArr?).toList.mapM (·.getInt?)
  match semsJ.mapM fun (v, b) => semNew v b with
  | .error e => return encOut (.error e)
  | .ok sems =>
    let w0 := bars.foldl (fun w p => match barNew (fun p : Int => .ok (decide (p < 1))) p w with
      | (w', .ok x) => { w' with bars := w'.bars ++ [x] }
      | (w', .error _) => w') (initWorld progs nLocks nEvents conds sems queues)
    match runLoop 100000 w0 with
    | none => return encOut (.error .modelFuel)
    | some w => return Json.mkObj [("ok", encWorld w)]

def getState (s : String) : Except String BState :=
  match s with
  | "filling" => .ok .filling
  | "draining" => .ok .draining
  | "resetting" => .ok .resetting
  | "broken" => .ok .broken
  | _ => .error s!"unknown state {s}"

/-- `Barrier(parties)` for an int, then (on success) the state and count set by hand, and the
repr, `n_waiting`, `broken` and the number of locks and conditions created. -/
def barrierCase (j : Json) : Except String Json := do
  let p ← getInt j "parties"
  let st ← getState (← (← field j "state").getStr?)
  let cnt ← getInt j "count"
  let w0 := initWorld [] 0 0 [] [] []
  match barNew (fun p : Int => .ok (decide (p < 1))) p w0 with
  | (_, .error e) => return encOut (.error e)
  | (w, .ok b) =>
    let b := { b with state := st, count := cnt }
    let r := match barRepr (fun p : Int => .ok (toString p).toList) objRes b with
      | .ok r => toJson (String.ofList r)
      | .error _ => Json.null
    return Json.mkObj [("ok", Json.mkObj [("repr", r), ("n_waiting", toJson (barNWaiting b)),
      ("broken", toJson (barBroken b)), ("parties", toJson b.parties),
      ("locks", toJson w.locks.length), ("conds", toJson w.conds.length),
      ("lock_locked", toJson (w.locks.getD (w.conds.getD b.cond default).lock default).locked)])]

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | "barrier" => some (barrierCase j)
  | _ => none

end PyLean.AsyncioLocks
