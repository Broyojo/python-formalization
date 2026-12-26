import PyLean.CoreLibs.Misc.Graphlib.EffCycle
import PyLean.CoreLibs.Misc.Common

/-!
A concrete world for `Eff.lean`: every call of user code writes a line to a log and takes its outcome from a tape. The misc
area of difftest/corelibs_diff.py (`"k": "eff"`, difftest/corelibs_graphlib_eff.py) runs Lib/graphlib.py on objects with the
same scripts and compares outcomes, sorter and log; `EffWrong.lean` runs wrong functions in it.

The nodes `2v` and `2v + 1` are two objects with the hash `v`. A lookup calls `__hash__`, then `__eq__` of each key with the
same hash that is another object, in insertion order, until one says yes.
-/

namespace PyLean.CoreLibs.Misc.Graphlib.Eff.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref)

inductive Out where
  | ok
  /-- `False` of an `__eq__`; of the `add` of a subclass, that another function is returned, and of that one, that it does
  nothing. -/
  | no
  | exc (e : PyExc)
  deriving DecidableEq

structure TS where
  tape : List Out
  log : List String
  /-- The items of the graph that `__init__` goes through, and how many are gone. -/
  pairs : List (Ref × List Ref)
  pos : Nat
  /-- The class of `self` has its own `add`. -/
  sub : Bool
  deriving DecidableEq

/-- A call: its line, and the next outcome; `ok` when the tape is at its end. -/
def call (line : String) : TS → Out × TS := fun s =>
  match s.tape with
  | [] => (.ok, { s with log := line :: s.log })
  | x :: t => (x, { s with tape := t, log := line :: s.log })

/-- From position `i` on. -/
def scan (node : Ref) : List Ref → Nat → TS → Py (Option Nat) × TS
  | [], _, s => (.ok none, s)
  | k :: ks, i, s =>
    if k = node then (.ok (some i), s)
    else if k / 2 = node / 2 then
      match call s!"eq {k} {node}" s with
      | (.exc e, s) => (.error e, s)
      | (.ok, s) => (.ok (some i), s)
      | (.no, s) => scan node ks (i + 1) s
    else scan node ks (i + 1) s

def fin? (n : Nat) (i : Nat) : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none

def world : World TS where
  hash node s :=
    match call s!"hash {node}" s with
    | (.exc e, s) => (.error e, s)
    | (_, s) => (.ok (), s)
  find keys node s :=
    match scan node keys 0 s with
    | (.error e, s) => (.error e, s)
    | (.ok o, s) => (.ok (o.bind (fin? keys.length)), s)
  typeName _ := "corelibs_graphlib_eff.Node"
  repr node s :=
    match call s!"repr {node}" s with
    | (.exc e, s) => (.error e, s)
    | (_, s) => (.ok s!"<{node}>", s)

/-- A step of `__init__` with a line in the log. -/
def step {α : Type} (line : String) (f : TS → α × TS) : SM TS α := fun s =>
  match call line s.2 with
  | (.exc e, t) => (.error (.py e), (s.1, t))
  | (_, t) => (.ok (f t).1, (s.1, (f t).2))

def initWorld : InitWorld TS where
  items := step "items" fun s => ((), s)
  next := fun s =>
    match step "next" (fun s => if s.pos < s.pairs.length then (some s.pos, { s with pos := s.pos + 1 }) else (none, s)) s with
    | (.error (.py .stopIteration), s) => (.ok none, s)
    | r => r
  unpack i := step s!"unpack {i}" fun s => (((s.pairs.getD i (0, [])).1, i), s)
  getAdd := fun s =>
    if s.2.sub then
      match call "getadd" s.2 with
      | (.exc e, t) => (.error (.py e), (s.1, t))
      | (.ok, t) => (.ok none, (s.1, t))
      | (.no, t) => (.ok (some 1), (s.1, t))
    else (.ok none, s)
  star i := step s!"star {i}" fun s => ((s.pairs.getD i (0, [])).2, s)
  callAdd _ node preds := fun s =>
    match call s!"call {node}" s.2 with
    | (.exc e, t) => (.error (.py e), (s.1, t))
    | (.ok, t) => addE world node preds (s.1, t)
    | (.no, t) => (.ok (), (s.1, t))

/-! ### Difftest -/

open Lean PyLean.Diff PyLean.CoreLibs.Misc

def decOut (j : Json) : Except String Out := do
  if let .ok n := j.getNat? then return if n = 0 then .no else .ok
  let a ← j.getArr?
  let m ← (a.getD 1 .null).getStr?
  return .exc (match (← (a.getD 0 .null).getStr?) with
    | "ValueError" => .valueError m
    | "TypeError" => .typeError m
    | "StopIteration" => .stopIteration
    | c => .named c m)

def excJ : Exc → Json
  | .py e => toJson ["exc", e.className, e.message]
  | .keyError n => Json.arr #["key", toJson n]
  | .cycleError c => Json.arr #["cycle", toJson c]
  | .fuel => toJson ["fuel"]

def resJ {α : Type} (enc : α → Json) : Except Exc α → Json
  | .ok a => Json.arr #["ok", enc a]
  | .error e => excJ e

def sorterJ (S : Sorter) : Json :=
  Json.arr #[Json.arr (S.node2info.map fun e =>
      Json.arr #[toJson e.1, toJson e.2.node, toJson e.2.npredecessors, toJson e.2.successors]).toArray,
    toJson S.ready, toJson S.npassedout, toJson S.nfinished]

def refsAt (op : Json) (i : Nat) : Except String (List Ref) := do
  (← ((← op.getArr?).getD i .null).getArr?).toList.mapM (·.getNat?)

def bigFuel : Nat := 3000

structure Run where
  st : Sorter × TS
  gen : Gen
  last : List Ref

def runOp (r : Run) (op : Json) : Except String (Run × Json) := do
  let a ← op.getArr?
  let node := ((a.getD 1 .null).getNat?).toOption.getD 0
  let unit : Unit → Json := fun _ => .null
  let fin {α : Type} (enc : α → Json) (x : Except Exc α × (Sorter × TS)) : Except String (Run × Json) :=
    return ({ r with st := x.2 }, resJ enc x.1)
  match ← (a.getD 0 .null).getStr? with
  | "init" =>
    let g := a.getD 1 .null
    let pairs ← match g with
      | .null => pure []
      | _ => (← g.getArr?).toList.mapM fun p => do
        return ((← ((← p.getArr?).getD 0 .null).getNat?), (← refsAt p 1))
    let isNone := match g with | .null => true | _ => false
    fin unit (initE world initWorld bigFuel isNone (r.st.1, { r.st.2 with pairs, pos := 0 }))
  | "info" => fin toJson (getNodeinfo world node r.st)
  | "add" => fin unit (addE world node (← refsAt op 2) r.st)
  | "prepare" => fin unit (prepareE world bigFuel r.st)
  | "find" => fin toJson (out (findCycleE world bigFuel r.st.1.node2info) r.st)
  | "get_ready" =>
    let x := getReadyE world r.st
    return ({ r with st := x.2, last := match x.1 with | .ok l => l | .error _ => r.last }, resJ toJson x.1)
  | "done" => fin unit (doneE world (← refsAt op 1) r.st)
  | "done_last" => fin unit (doneE world r.last r.st)
  | "gen" => return ({ r with gen := .start }, .null)
  | "next" =>
    let x := staticNext world bigFuel r.gen r.st
    return ({ r with st := x.2.2, gen := x.2.1 }, resJ toJson x.1)
  | "close" =>
    let x := staticClose r.gen r.st
    return ({ r with st := x.2.2, gen := x.2.1 }, resJ unit x.1)
  | o => throw s!"unknown op {o}"

def runEff (j : Json) : Except String Json := do
  let tape ← (← jArr (← field j "tape")).mapM decOut
  let mut r : Run := ⟨(Sorter.new, ⟨tape, [], [], 0, ← getBool j "sub"⟩), .finished, []⟩
  let mut out : Array Json := #[]
  for op in ← jArr (← field j "ops") do
    let (r', o) ← runOp r op
    r := r'
    out := out.push (Json.arr #[o, sorterJ r.st.1])
  return Json.mkObj [("ok", Json.arr #[Json.arr out, toJson r.st.2.log.reverse])]

end PyLean.CoreLibs.Misc.Graphlib.Eff.Tape
