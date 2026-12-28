import PyLean.AsyncioFut.FutValDiff
import PyLean.AsyncioFut.CValIter
import PyLean.AsyncioFut.CValRemove
import PyLean.AsyncioFut.CAwait

/-!
Handler for `"mod": "asynciofut", "fn": "cfutval"`: an `_asyncio.Future` made by `__new__`, and a list of calls; what a method calls takes the
next script, as in `FutValDiff.lean`. After each call the attributes are read by their getters. See `difftest/asyncio_cfuture_diff.py`.
-/

namespace PyLean.AsyncioFut.CVal.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Ctx Exn Obj M)
open PyLean.AsyncioFut.Val.Diff (fld natO strO encO encArg encCtx objOf ctxOf)

/-- The set of futures that await one, in the order of their numbers. -/
def encAw : Option (List Nat) → Json
  | none => .null
  | some l => toJson (l.mergeSort (· ≤ ·))

structure Rest where
  scripts : List Json
  log : Array Json := #[]
  /-- The iterator, if there is one, and whether it holds the future. -/
  iter : Option Bool := none

abbrev S := St Nat Int Nat Rest
abbrev X := M S

def log (a : Array Json) : X Unit := fun s => ({ s with rest := { s.rest with log := s.rest.log.push (.arr a) } }, .ok ())
def pop : X (Option Json) := fun s => match s.rest.scripts with
  | [] => (s, .ok none)
  | j :: js => ({ s with rest := { s.rest with scripts := js } }, .ok (some j))

def callout {α : Type} (run : List Json → X Unit) (a : Array Json) (dflt : α) (val : Json → α) : X α := do
  log a
  match ← pop with
  | none => return dflt
  | some j => do
    run ((fld j "acts").getArr?.toOption.getD #[]).toList
    match natO (fld j "raise") with
    | some i => raise i
    | none => return val j

def truth (run : List Json → X Unit) : X Bool := callout run #["truth"] false fun j => (fld j "b") == .bool true

def mkOut (run : List Json → X Unit) : Out Nat Int Nat Nat Rest where
  getEventLoop := callout run #["loop"] 1 fun j => (natO (fld j "l")).getD 1
  getDebug l := callout run #["debug", toJson l] false fun j => (fld j "b") == .bool true
  extractStack := callout run #["stack"] none fun j => (fld j "v").getInt?.toOption
  callSoon l fn ctx := callout run #["soon", encO l, toJson fn, encCtx ctx] () fun _ => ()
  eq f fn := callout run #["eq", toJson f, toJson fn] (f == fn) fun j => match fld j "b" with
    | .bool b => b
    | _ => f == fn
  make c := callout run #["make", toJson c] (.exn 0) fun j => objOf (fld j "o")

/-- `hash()` of one of the futures that may await this one. -/
def hash (run : List Json → X Unit) (i : Nat) : X Unit := callout run #["hash", toJson i] () fun _ => ()

def logged {α : Type} (m : X α) (enc : α → Json) : X Unit := fun s =>
  match m s with
  | (s', .ok a) => log #["ret", enc a] s'
  | (s', .error e) => log #["exc", toJson e] s'

def setIter (b : Option Bool) : X Unit := fun s => ({ s with rest := { s.rest with iter := b } }, .ok ())

def withIter (k : Bool → X Unit) : X Unit := do
  match (← get).rest.iter with
  | none => log #["gone"]
  | some b => k b

def runCall (run : List Json → X Unit) (j : Json) : X Unit := do
  let P := mkOut run
  let a := j.getArr?.toOption.getD #[]
  let g (i : Nat) := a.getD i .null
  let unit : Unit → Json := fun _ => .null
  match strO (g 0) with
  | "init" => logged (init P (natO (g 1))) unit
  | "set_result" => logged (setResult P (g 1).getInt?.toOption) unit
  | "set_exception" => logged (setException P (.inst (objOf (g 1)))) unit
  | "set_class" => logged (setException P (.cls ((natO (g 1)).getD 0))) unit
  | "cancel" => logged (cancel P (match g 1 with | .null => none | t => some (.inl (strO t)))) fun b => toJson b
  | "result" => logged result encO
  | "exception" => logged exception encO
  | "make_cancelled" => logged makeCancelled toJson
  | "add" => logged (addDone P ((natO (g 1)).getD 0) (if g 2 == .str "no" then none else some (ctxOf (g 2)))) unit
  | "remove" => logged (removeDone P 1000 ((natO (g 1)).getD 0)) fun r => match r with
    | none => "fuel"
    | some k => toJson k
  | "iter" => logged (do setIter (some (← newIter))) unit
  | "next" => withIter fun b => logged (iternext b) fun r => match r with
    | .item => "yield"
    | .stop v => Json.arr #[encO v]
  | "amsend" => withIter fun b => if !b then log #["gone"] else logged (amSend b) fun r => match r with
    | .next => "yield"
    | .ret v => Json.arr #[encO v]
  | "close" => withIter fun b => logged (do setIter (some (← iterClose b))) unit
  | "set_blocking" => logged (blockingSet (truth run)) unit
  | "set_logtb" => logged (logTbSet (truth run)) unit
  | "set_msg" => logged (cancelMsgSet (match g 1 with | .null => none | t => some (.inl (strO t)))) unit
  | "aw_add" => logged (addToAwaitedBy (hash run) true (natO (g 1))) unit
  | "aw_dis" => logged (discardFromAwaitedBy (hash run) true (natO (g 1))) unit
  | "aw_get" => logged (awaitedGet (hash run)) encAw
  | "cur" => fun s => ({ s with cur := (g 1).getInt?.toOption.getD 0 }, .ok ())
  | "tb" => modExn ((natO (g 1)).getD 0) fun x => { x with tb := natO (g 2) }
  | _ => log #["unknown"]

def runCalls (run : List Json → X Unit) : List Json → X Unit
  | [] => pure ()
  | j :: js => do runCall run j; runCalls run js

/-- Calls inside of calls, to a depth of `n`; each level uses up a script. -/
def runN : Nat → List Json → X Unit
  | 0 => fun _ => log #["depth"]
  | n + 1 => runCalls (runN n)

/-- An attribute by its getter: its value, or class and text of the exception. -/
def attr {α : Type} (s : S) (m : X α) (enc : α → Json) : Json :=
  match m s with
  | (_, .ok a) => enc a
  | (s', .error e) => match s'.exns[e]? with
    | some x => Json.arr (#[Json.str "raises", Json.str x.cls] ++ (x.args.map encArg).toArray)
    | none => "?"

def dump (s : S) : Json :=
  let bool : Bool → Json := fun b => toJson b
  Json.arr #[Json.arr #[attr s stateGet toJson, attr s resultGet encO, attr s exceptionGet encO, attr s getLoop encO,
      attr s callbacksGet fun l => match l with
        | none => .null
        | some l => Json.arr (l.map fun c => Json.arr #[toJson c.1, encCtx c.2]).toArray,
      attr s srcTbGet encO, attr s (awaitedGet fun _ => pure ()) encAw, attr s cancelMsgGet fun m => match m with | none => .null | some m => encArg m, attr s blockingGet bool, attr s logTbGet bool,
      attr s done bool, attr s cancelled bool, attr s loopAttr encO],
    Json.arr (s.exns.map fun x => Json.arr #[toJson x.cls, Json.arr (x.args.map encArg).toArray, encO x.cause,
      encO x.ctx, toJson x.suppress, encO x.tb]).toArray,
    Json.arr s.rest.log]

def cfutvalCase (j : Json) : Except String Json := do
  let exns := ((← (← field j "exns").getArr?).toList).map fun e =>
    let a := e.getArr?.toOption.getD #[]
    let c := strO (a.getD 0 .null)
    ({ cls := c, args := match a.getD 1 .null with | .null => [] | t => [.inl (strO t)], tb := natO (a.getD 2 .null),
       isStop := c == "StopIteration" || c == "MyStop" } : Exn)
  let scripts := (← (← field j "scripts").getArr?).toList
  let mut s : S := { fut := {}, exns, cur := 0, rest := { scripts } }
  let mut out : Array Json := #[]
  for c in ← (← field j "calls").getArr? do
    s := (runCall (runN scripts.length) c s).1
    out := out.push (dump s)
    s := { s with rest := { s.rest with log := #[] } }
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.AsyncioFut.CVal.Diff
