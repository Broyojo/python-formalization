import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Misc.Queue.Model
import PyLean.CoreLibs.Misc.Sched.Diff

/-! `misc.queue` cases: `{"cls": "fifo" | "lifo" | "prio", "maxsize": n, "ops": [...]}` for `Queue`
and its subclasses, and `{"cls": "pysimple" | "csimple", "ops": [...]}` for the SimpleQueue twins.
Items are ints or strs, so `PriorityQueue` comparisons can raise. A blocking `put`/`get` carries
`block` (`true`, `false`, or `"raise"` for an object whose `__bool__` raises `ZeroDivisionError`), the
timeout (`null`, `{"int": n}` or `{"flt": bits}`) and its world: the clock readings as float bits and
the states the other threads leave at each wait. -/

namespace PyLean.CoreLibs.Misc.Queue

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc PyLean.Binary64
open PyLean.CoreLibs.Misc.Sched (TV tvLt tvJson parseTV)

def jTV : TV → Json := tvJson

def parseBlock (j : Json) : Except String (Py Bool) :=
  match j with
  | .str "raise" => .ok (.error (.named "ZeroDivisionError" "division by zero"))
  | v => do return .ok (← v.getBool?)

def parseTO (j : Json) : Except String (Option TO) :=
  match j with
  | .null => .ok none
  | v => match v.getObjVal? "int" with
    | .ok n => do return some (.int (← n.getInt?))
    | .error _ => do return some (.flt (F64.ofBits (← (← v.getObjVal? "flt").getNat?)))

def parseClock (j : Json) : Except String (List F64) := do
  (← jArr (← field j "clock")).mapM (fun b => do return F64.ofBits (← b.getNat?))

def parseQState {ρ : Type} (mk : List TV → ρ) (j : Json) : Except String (Q ρ) := do
  let items ← (← jArr (← field j "queue")).mapM parseTV
  return { maxsize := ← getInt j "maxsize", queue := mk items, unfinished := ← getInt j "unf",
           isShutdown := ← getBool j "sd" }

def parseQWorld {ρ : Type} (mk : List TV → ρ) (j : Json) : Except String (World (Q ρ)) := do
  return ⟨← parseClock j, ← (← jArr (← field j "wakes")).mapM (parseQState mk)⟩

def parseSQState (j : Json) : Except String (PySQ TV) := do
  return { queue := ← (← jArr (← field j "queue")).mapM parseTV, count := ← getInt j "count" }

def parseSQWorld (j : Json) : Except String (World (PySQ TV)) := do
  return ⟨← parseClock j, ← (← jArr (← field j "wakes")).mapM parseSQState⟩

def stepQ {ρ : Type} (I : Impl TV ρ) (mk : List TV → ρ) (qs : Q ρ) (op : Json) :
    Except String (Q ρ × Json) := do
  match ← jStrAt op 0 with
  | "put" =>
    let x ← parseTV (← jGetI op 1)
    let (q, r) := put I (← parseQWorld mk (← jGetI op 4)) qs x (← parseBlock (← jGetI op 2))
      (← parseTO (← jGetI op 3))
    return (q, encR jUnit r)
  | "get" =>
    let (q, r) := get I (← parseQWorld mk (← jGetI op 3)) qs (← parseBlock (← jGetI op 1))
      (← parseTO (← jGetI op 2))
    return (q, encR jTV r)
  | "put_nowait" =>
    let (q, r) := putNowait I qs (← parseTV (← jGetI op 1))
    return (q, encR jUnit r)
  | "get_nowait" =>
    let (q, r) := getNowait I qs
    return (q, encR jTV r)
  | "task_done" =>
    let (q, r) := taskDone qs
    return (q, encR jUnit r)
  | "join" => return (qs, encR jUnit (join qs))
  | "qsize" => return (qs, encR (fun (n : Nat) => toJson n) (.ok (qsize I qs)))
  | "empty" => return (qs, encR jBool (.ok (isEmpty I qs)))
  | "full" => return (qs, encR jBool (.ok (isFull I qs)))
  | "shutdown" =>
    let (q, r) := shutdown I qs (← jBoolAt op 1)
    return (q, encR jUnit r)
  | o => throw s!"unknown op {o}"

def runQ {ρ : Type} (I : Impl TV ρ) (mk : List TV → ρ) (dumpR : ρ → Json) (maxsize : Int)
    (ops : List Json) : Except String Json := do
  let mut q := init I maxsize
  let mut out : Array Json := #[]
  for op in ops do
    let (q', r) ← stepQ I mk q op
    q := q'
    out := out.push r
  let d := Json.arr #[dumpR q.queue, jInt q.maxsize, jInt q.unfinished, jBool q.isShutdown]
  return Json.mkObj [("ok", Json.arr (out.push d))]

def stepPy (s : PySQ TV) (op : Json) : Except String (PySQ TV × Json) := do
  match ← jStrAt op 0 with
  | "put" =>
    let (q, r) := s.put (← parseTV (← jGetI op 1)) (← parseBlock (← jGetI op 2)) (← parseTO (← jGetI op 3))
    return (q, encR jUnit r)
  | "get" =>
    let (q, r) := PySQ.get (← parseSQWorld (← jGetI op 3)) s (← parseBlock (← jGetI op 1))
      (← parseTO (← jGetI op 2))
    return (q, encR jTV r)
  | "put_nowait" =>
    let (q, r) := s.putNowait (← parseTV (← jGetI op 1))
    return (q, encR jUnit r)
  | "get_nowait" =>
    let (q, r) := s.getNowait
    return (q, encR jTV r)
  | "qsize" => return (s, encR (fun (n : Nat) => toJson n) (.ok s.qsize))
  | "empty" => return (s, encR jBool (.ok s.isEmpty))
  | "set" => return (← parseSQState (← jGetI op 1), encR jUnit (.ok ()))
  | o => throw s!"unknown op {o}"

/-- The C twin with no other thread: a blocking `get` on an empty queue is given no world. -/
def stepC (s : List TV) (op : Json) : Except String (List TV × Json) := do
  match ← jStrAt op 0 with
  | "put" =>
    let (q, r) := cPut s (← parseTV (← jGetI op 1)) (← parseBlock (← jGetI op 2))
    return (q, encR jUnit r)
  | "get" =>
    let (q, r) := cGet s (← parseBlock (← jGetI op 1)) (← parseTO (← jGetI op 2))
    return (q, encR jTV r)
  | "put_nowait" =>
    let (q, r) := cPutNowait s (← parseTV (← jGetI op 1))
    return (q, encR jUnit r)
  | "get_nowait" =>
    let (q, r) := cGetNowait s
    return (q, encR jTV r)
  | "qsize" => return (s, encR (fun (n : Nat) => toJson n) (.ok s.length))
  | "empty" => return (s, encR jBool (.ok s.isEmpty))
  | o => throw s!"unknown op {o}"

def runCase (j : Json) : Except String Json := do
  let cls ← getStr j "cls"
  let ops ← jArr (← field j "ops")
  match cls with
  | "fifo" => runQ fifo id (jList jTV) (← getInt j "maxsize") ops
  | "lifo" => runQ lifo id (jList jTV) (← getInt j "maxsize") ops
  | "prio" => runQ (prio tvLt) id (jList jTV) (← getInt j "maxsize") ops
  | "pysimple" =>
    let mut s : PySQ TV ← match (PySQ.init : Py (PySQ TV)) with
      | .ok s => pure s
      | .error _ => throw "init"
    let mut out : Array Json := #[]
    for op in ops do
      let (s', r) ← stepPy s op
      s := s'
      out := out.push r
    return Json.mkObj [("ok", Json.arr (out.push (Json.arr #[jList jTV s.queue, jInt s.count])))]
  | "csimple" =>
    let mut s : List TV := []
    let mut out : Array Json := #[]
    for op in ops do
      let (s', r) ← stepC s op
      s := s'
      out := out.push r
    return Json.mkObj [("ok", Json.arr (out.push (jList jTV s)))]
  | c => throw s!"unknown cls {c}"

end PyLean.CoreLibs.Misc.Queue
