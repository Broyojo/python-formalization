import PyLean.DiffCore
import PyLean.AsyncioLocks.Mixin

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
  | "sEnter" => return .sEnter (← n 1)
  | "sExit" => return .sExit (← n 1)
  | "cEnter" => return .cEnter (← n 1)
  | "cExit" => return .cExit (← n 1)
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
    let w0 := bars.foldl (fun w p => match barNew intLt1 p w with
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
  match barNew intLt1 p w0 with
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

/-! ### `__aenter__`/`__aexit__` over a scripted receiver

The receiver's `acquire()`/`wait()` is a script: the call logs `call` and may raise
`LookupError(callErr)`; the coroutine it returns awaits `n` objects yielding `0 .. n-1`, catching
(and logging `caught <class>`) or not an exception thrown in at each, then logs `end` and returns
`final` (or raises it). `release()` logs `release` and returns or raises, or is an `async def`
(not run). The Python side builds the receiver as a subclass of `Lock`, `Semaphore`,
`BoundedSemaphore`, `Barrier` overriding the method, or a `Condition` with the instance attribute
replaced, and drives the coroutine by hand. -/

def valOfJson (j : Json) : Except String Val :=
  match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | _ => do return .int (← j.getInt?)

def excOfJson (j : Json) : Except String Exc := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "cancel" => return .cancelled
  | "raise" => return .raised "ValueError" (← (a.getD 1 .null).getStr?)
  | s => throw s!"unknown exception {s}"

def scriptLoop (n : Nat) (final : Except Exc Val) (j : Nat) (s : List String) :
    List String × Except Exc (Sum Val (Nat × Nat)) :=
  if j < n then (s, .ok (.inr (j, j + 1)))
  else match final with
    | .ok v => (s ++ ["end"], .ok (.inl v))
    | .error e => (s ++ ["end"], .error e)

def scriptAw (n : Nat) (catchIt : Bool) (final : Except Exc Val) (callErr : Option String) :
    Awaitable (List String) Exc Nat Val Nat where
  call s := match callErr with
    | some m => (s ++ ["call"], .error (.raised "LookupError" m))
    | none => (s ++ ["call"], .ok 0)
  step j x s :=
    if j = 0 then match x with
      | some e => (s, .error e)
      | none => scriptLoop n final 0 s
    else match x with
      | some e =>
        let s := s ++ ["caught " ++ e.className]
        if catchIt then scriptLoop n final j s else (s, .error e)
      | none => scriptLoop n final j s

def mixinCase (j : Json) : Except String Json := do
  let meth ← getStr j "meth"
  let sc ← field j "script"
  let n ← getNat sc "n"
  let catchIt ← getBool sc "catch"
  let fa ← (← field sc "final").getArr?
  let final ← match ← (fa.getD 0 .null).getStr? with
    | "ok" => do pure (Except.ok (← valOfJson (fa.getD 1 .null)))
    | _ => do pure (Except.error (Exc.raised "LookupError" (← (fa.getD 1 .null).getStr?)))
  let callErr ← match ← field sc "callErr" with
    | .null => pure none
    | m => do pure (some (← m.getStr?))
  let inputs ← (← (← field j "inputs").getArr?).toList.mapM fun x => match x with
    | .null => pure none
    | e => do pure (some (← excOfJson e))
  let A := scriptAw n catchIt final callErr
  let enc (ys : List Nat) (log : List String) (r : Option (Except Exc Val)) : Json :=
    Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("ys", toJson ys),
      ("out", match r with | none => Json.null | some r => encOut r)])]
  match meth with
  | "aenter" =>
    let (ys, log, r) := drive (mixinAEnter A Val.none) .start inputs []
    return enc ys log r
  | "baenter" =>
    let (ys, log, r) := drive (barAEnter A) .start inputs []
    return enc ys log r
  | "aexit" =>
    let ra ← (← field j "rel").getArr?
    let rel : List String → List String × Except Exc Val ← match ← (ra.getD 0 .null).getStr? with
      | "ok" => do let v ← valOfJson (ra.getD 1 .null); pure fun s => (s ++ ["release"], .ok v)
      | "raise" => do
        let m ← (ra.getD 1 .null).getStr?
        pure fun s => (s ++ ["release"], .error (.raised "LookupError" m))
      | _ => pure fun s => (s, .ok .none)
    let (log, r) := mixinAExit rel Val.none (inputs.headD none) []
    return enc [] log (some r)
  | m => throw s!"unknown method {m}"

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | "barrier" => some (barrierCase j)
  | "mixin" => some (mixinCase j)
  | _ => none

end PyLean.AsyncioLocks
