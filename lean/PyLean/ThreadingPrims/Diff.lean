import PyLean.DiffCore
import PyLean.ThreadingPrims.Model

/-!
Differential-testing handler for `"mod": "threadingprims"`. A case lists the objects (`locks`
count, `conds` as the lock index of each user condition, `sems` as `[value, bounded]`, `events`
count, `bars` as `[parties, action]`), one program per thread, and the schedule `choices`: at
step `i` the thread `enabled[choices[i % len] % len(enabled)]` runs. The outcome is the log,
each thread's end state, the number of steps and the final state of every object. See
`difftest/threadingprims_diff.py`.
-/

namespace PyLean.ThreadingPrims

open Lean PyLean.Diff

def fuel : Nat := 2000

def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let z (i : Nat) : Except String Int := (a.getD i .null).getInt?
  let b (i : Nat) : Except String Bool := (a.getD i .null).getBool?
  match ← (a.getD 0 .null).getStr? with
  | "cAcq" => return .cAcq (← n 1)
  | "cRel" => return .cRel (← n 1)
  | "cWait" => return .cWait (← n 1) (← b 2)
  | "cNotify" => return .cNotify (← n 1) (← z 2)
  | "cNotifyAll" => return .cNotifyAll (← n 1)
  | "sAcq" => return .sAcq (← n 1) (← b 2) (← b 3)
  | "sRel" => return .sRel (← n 1) (← z 2)
  | "eSet" => return .eSet (← n 1)
  | "eClear" => return .eClear (← n 1)
  | "eWait" => return .eWait (← n 1) (← b 2)
  | "eIsSet" => return .eIsSet (← n 1)
  | "bWait" => return .bWait (← n 1)
  | "bReset" => return .bReset (← n 1)
  | "bAbort" => return .bAbort (← n 1)
  | "bNWaiting" => return .bNWaiting (← n 1)
  | "bBroken" => return .bBroken (← n 1)
  | s => throw s!"unknown op {s}"

def getAct (s : String) : Except String Act :=
  match s with
  | "none" => .ok .none
  | "ok" => .ok .ok
  | "raise" => .ok .raise
  | _ => .error s!"unknown action {s}"

def encVal : Val → Json
  | .none => .null
  | .bool b => toJson b
  | .int i => toJson i

def encOut : Except Exc Val → Json
  | .ok v => Json.mkObj [("ok", encVal v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def thStatus (x : Th) : String :=
  match x.ctl with
  | .next => if x.rest.isEmpty then "done" else "blocked"
  | .park _ _ => "blocked"
  | .oos => "oos"

def encWorld (nL nC : Nat) (steps : Nat) (w : World) : Json :=
  let nw (c : Nat) : Json := toJson (w.cond c).waiters.length
  Json.mkObj [
    ("log", Json.arr (w.log.map fun (t, k, _, r) => Json.arr #[toJson t, toJson k, encOut r]).toArray),
    ("threads", Json.arr (w.ths.map (toJson ∘ thStatus)).toArray),
    ("steps", toJson steps),
    ("locks", Json.arr ((w.locks.take nL).map (toJson ·.locked)).toArray),
    ("conds", Json.arr ((List.range nC).map nw).toArray),
    ("sems", Json.arr (w.sems.map fun s => Json.arr #[toJson s.value, nw s.cond]).toArray),
    ("events", Json.arr (w.evs.map fun e => Json.arr #[toJson e.flag, nw e.cond]).toArray),
    ("bars", Json.arr (w.bars.map fun b =>
      Json.arr #[toJson b.state, toJson b.count, nw b.cond]).toArray)]

/-- `runSched`, also counting steps. -/
def runCount (choices : List Nat) : Nat → Nat → World → Option (Nat × World)
  | 0, _, _ => none
  | f + 1, i, w =>
    match enabled w with
    | [] => some (i, w)
    | en =>
      let c := choices.getD (i % (max choices.length 1)) 0
      match step w (en.getD (c % en.length) 0) with
      | some w' => runCount choices f (i + 1) w'
      | none => none

def runCase (j : Json) : Except String Json := do
  let nL ← getNat j "locks"
  let conds ← (← (← field j "conds").getArr?).toList.mapM (·.getNat?)
  let sems ← (← (← field j "sems").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← (a.getD 0 .null).getInt?, ← (a.getD 1 .null).getBool?)
  let nE ← getNat j "events"
  let bars ← (← (← field j "bars").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← (a.getD 0 .null).getInt?, ← getAct (← (a.getD 1 .null).getStr?))
  let progs ← (← (← field j "threads").getArr?).toList.mapM fun p => do
    (← p.getArr?).toList.mapM getOp
  let choices ← (← (← field j "choices").getArr?).toList.mapM (·.getNat?)
  match initWorld nL conds sems nE bars progs with
  | .error e => return encOut (.error e)
  | .ok w0 =>
    match runCount choices fuel 0 w0 with
    | none => return Json.mkObj [("exc", "<model fuel exhausted>"), ("msg", "")]
    | some (n, w) => return Json.mkObj [("ok", encWorld nL conds.length n w)]

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | _ => none

end PyLean.ThreadingPrims
