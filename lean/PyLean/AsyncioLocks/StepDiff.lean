import PyLean.DiffCore
import PyLean.AsyncioLocks.StepVal3

/-!
Handler for `"mod": "asynciolocks", "fn": "step"`: one lock, event, semaphore and queue in a state
that is set by hand, and a list of actions: a coroutine is started, or resumed with nothing or with
an exception; a method is called; a future is completed or cancelled, or gets a callback; the state
of an object is set again. After every action the whole world is compared: each future's state
and callbacks, the handles made ready, every field and every deque. See `difftest/asyncio_step_diff.py`.
-/

namespace PyLean.AsyncioLocks.StepDiff

open Lean PyLean.Diff

def vOf (j : Json) : Except String Val :=
  match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | _ => do return .int (← j.getInt?)

def eOf (j : Json) : Except String Exc := do
  let a ← j.getArr?
  let c ← (a.getD 0 .null).getStr?
  if c = "CancelledError" then return .cancelled
  return .raised c (← (a.getD 1 .null).getStr?)

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def ints (j : Json) : Except String (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)

def encV : Val → Json
  | .none => .null
  | .bool b => toJson b
  | .int i => toJson i

def encF (f : Fut) : Json :=
  Json.arr #[match f.st with
    | .pending => "pending"
    | .cancelled => "cancelled"
    | .result v => Json.arr #[encV v], toJson f.cbs]

def encH : Handle → Json
  | .wakeup t f => Json.arr #[toJson t, toJson f]
  | .step t _ => Json.arr #["step", toJson t]

def encW (w : World) : Json :=
  let l := w.lock 0; let e := w.event 0; let s := w.sem 0; let q := w.queue 0
  Json.arr #[Json.arr (w.futs.map encF).toArray, Json.arr (w.ready.map encH).toArray,
    Json.arr #[toJson l.locked, toJson l.waiters], Json.arr #[toJson e.value, toJson e.waiters],
    Json.arr #[toJson s.value, toJson s.waiters, toJson s.bound],
    Json.arr #[toJson q.maxsize, toJson q.items, toJson q.getters, toJson q.putters, toJson q.unfinished,
      toJson q.finished.value, toJson q.finished.waiters, toJson q.isShutdown]]

def encE (e : Exc) : Json := Json.arr #["exc", toJson e.className, toJson e.message]

def setSt (w : World) (j : Json) : Except String World := do
  let l ← (← field j "lock").getArr?
  let e ← (← field j "event").getArr?
  let s ← (← field j "sem").getArr?
  let q ← (← field j "queue").getArr?
  let g (a : Array Json) (i : Nat) := a.getD i .null
  let bound ← match g s 2 with | .null => pure none | b => do pure (some (← b.getInt?))
  let kind ← match ← (g q 0).getStr? with
    | "fifo" => pure QKind.fifo | "lifo" => pure .lifo | _ => pure .prio
  let lk : LockSt := { locked := (← (g l 0).getBool?), waiters := (← nats (g l 1)) }
  let ev : EvSt := { value := (← (g e 0).getBool?), waiters := (← nats (g e 1)) }
  let sm : SemSt := { value := (← (g s 0).getInt?), waiters := (← nats (g s 1)), bound := bound }
  let fin : EvSt := { value := (← (g q 6).getBool?), waiters := (← nats (g q 7)) }
  let qu : QSt := ⟨kind, ← (g q 1).getInt?, ← ints (g q 2), ← nats (g q 3), ← nats (g q 4),
    ← (g q 5).getInt?, fin, ← (g q 8).getBool?⟩
  return { w with locks := [lk], events := [ev], sems := [sm], queues := [qu] }

structure St where
  w : World
  /-- The coroutines that wait, by their number. -/
  fr : List (Nat × Frame)

def act (s : St) (j : Json) : Except String (St × Json) := do
  let a ← j.getArr?
  let g (i : Nat) := a.getD i .null
  let finish (k : Nat) (r : World × Except Exc Susp) : St × Json :=
    let fr := s.fr.filter (·.1 ≠ k)
    match r with
    | (w, .ok (.ret v)) => (⟨w, fr⟩, Json.arr #["ret", encV v])
    | (w, .ok (.wait f x)) => (⟨w, (k, x) :: fr⟩, Json.arr #["wait", toJson f])
    | (w, .ok .bare) => (⟨w, fr⟩, "bare")
    | (w, .error e) => (⟨w, fr⟩, encE e)
  let unit (m : M Unit) : St × Json := match m s.w with
    | (w, .ok _) => (⟨w, s.fr⟩, Json.arr #["ret", .null])
    | (w, .error e) => (⟨w, s.fr⟩, encE e)
  match ← (g 0).getStr? with
  | "start" =>
    let k ← (g 1).getNat?
    let op ← match ← (g 2).getStr? with
      | "lAcq" => pure (Op.lAcq 0)
      | "eWait" => pure (.eWait 0)
      | "sAcq" => pure (.sAcq 0)
      | "qPut" => pure (.qPut 0 (← (g 3).getInt?))
      | "qGet" => pure (.qGet 0)
      | "qJoin" => pure (.qJoin 0)
      | x => throw s!"unknown coroutine {x}"
    return finish k (opStart 0 op s.w)
  | "resume" =>
    let k ← (g 1).getNat?
    let exc ← match g 2 with | .null => pure none | e => do pure (some (← eOf e))
    match s.fr.lookup k with
    | none => return (s, "gone")
    | some fr => return finish k (resumeFrame fr exc s.w)
  | "call" => match ← (g 1).getStr? with
    | "put_nowait" => return unit (qPutNowait 0 (← (g 2).getInt?))
    | "get_nowait" => match qGetNowait 0 s.w with
      | (w, .ok v) => return (⟨w, s.fr⟩, Json.arr #["ret", toJson v])
      | (w, .error e) => return (⟨w, s.fr⟩, encE e)
    | "task_done" => return unit (qTaskDone 0)
    | "shutdown" => return unit (discard (qShutdown 0 (← (g 2).getBool?)))
    | "l_release" => return unit (lockRelease 0)
    | "e_set" => return unit (evSet (.ev 0))
    | "e_clear" => return unit (evClear (.ev 0))
    | "s_release" => return unit (semRelease 0)
    | "_wake_up_next" => match semWakeUpNext 0 s.w with
      | (w, .ok v) => return (⟨w, s.fr⟩, Json.arr #["ret", toJson v])
      | (w, .error e) => return (⟨w, s.fr⟩, encE e)
    | x => throw s!"unknown method {x}"
  | "fres" => return unit (do
      let f ← (pure ((g 1).getNat?.toOption.getD 0) : M Nat)
      if !(← getFut f).done then futSetResult f ((vOf (g 2)).toOption.getD .none))
  | "fcancel" => return unit (discard (futCancel (← (g 1).getNat?)))
  | "fcb" => return unit (futAddDoneCb (← (g 1).getNat?) (← (g 2).getNat?))
  | "set" => return (⟨← setSt s.w (g 1), s.fr⟩, .null)
  | x => throw s!"unknown action {x}"

def stepCase (j : Json) : Except String Json := do
  match (j.getObjVal? "binit").toOption with
  | some v =>
    let v ← v.getInt?
    let (o, r) := bsemInit v {}
    return Json.mkObj [("ok", Json.arr #[toJson o.boundValue, toJson o.value,
      match o.waiters with | none => "unset" | some none => .null | some (some l) => toJson l,
      match r with | .ok _ => .null | .error e => encE e])]
  | none =>
    let futs ← (← (← field j "futs").getArr?).toList.mapM fun f => do
      let a ← f.getArr?
      let st ← match a.getD 0 .null with
        | .str "pending" => pure FSt.pending
        | .str _ => pure .cancelled
        | r => do pure (.result (← vOf ((← r.getArr?).getD 0 .null)))
      pure ({ st, cbs := ← nats (a.getD 1 .null) } : Fut)
    let w ← setSt { futs } (← field j "state")
    let mut s : St := ⟨w, []⟩
    let mut out : Array Json := #[]
    for a in ← (← field j "acts").getArr? do
      let (s', r) ← act s a
      s := s'
      out := out.push (Json.arr #[r, encW s.w])
    return Json.mkObj [("ok", Json.arr out)]

end PyLean.AsyncioLocks.StepDiff
