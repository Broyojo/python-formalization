import PyLean.DiffCore
import PyLean.AsyncioFut.FutVal

/-!
Handler for `"mod": "asynciofut", "fn": "futval"`: a `_PyFuture` made by `__new__`, and a list of
calls. What a method calls (`get_event_loop`, `get_debug`, `call_soon`, `!=`, an exception class, the
repr) takes the next script of a list: it runs the calls in it, which may be of the same future, and
then returns what the script says or raises. See `difftest/asyncio_future_diff.py`.
-/

namespace PyLean.AsyncioFut.Val.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.Val

structure Rest where
  scripts : List Json
  log : Array Json := #[]
  /-- A generator of `__await__` waits at its `yield`. -/
  gen : Bool := false

abbrev S := St Nat Int Nat Rest
abbrev X := M S

def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def natO (j : Json) : Option Nat := j.getNat?.toOption
def strO (j : Json) : String := j.getStr?.toOption.getD ""

def encO {α : Type} [ToJson α] : Option α → Json
  | none => .null
  | some a => toJson a
def encArg : String ⊕ Nat → Json
  | .inl s => toJson s
  | .inr n => toJson n
def encCtx : Ctx → Json
  | .none => .null
  | .obj i => Json.arr #["obj", toJson i]
  | .copy v => Json.arr #["copy", toJson v]
def encObj : Obj → Json
  | .exn i => toJson i
  | .none => .null
  | .other x => Json.arr #[toJson x.tn, toJson x.isType, match x.tb with
      | none => "no"
      | some none => .null
      | some (some n) => toJson n]
def objOf (j : Json) : Obj := match natO j with
  | some i => .exn i
  | none => match j with
    | .arr a =>
      let isType := match a.getD 1 .null with | .bool b => b | _ => false
      let tb := match a.getD 2 .null with | .str _ => none | t => some (natO t)
      .other ⟨strO (a.getD 0 .null), isType, tb⟩
    | _ => .none
def ctxOf (j : Json) : Ctx := match natO j with
  | some i => .obj i
  | none => .none

def log (a : Array Json) : X Unit := fun s => ({ s with rest := { s.rest with log := s.rest.log.push (.arr a) } }, .ok ())
def pop : X (Option Json) := fun s => match s.rest.scripts with
  | [] => (s, .ok none)
  | j :: js => ({ s with rest := { s.rest with scripts := js } }, .ok (some j))

/-- One call out: it is logged, takes the next script, runs its calls, and raises or gives `val`. -/
def callout {α : Type} (run : List Json → X Unit) (a : Array Json) (dflt : α) (val : Json → α) : X α := do
  log a
  match ← pop with
  | none => return dflt
  | some j => do
    run ((fld j "acts").getArr?.toOption.getD #[]).toList
    match natO (fld j "raise") with
    | some i => raise i
    | none => return val j

def mkOut (run : List Json → X Unit) : Out Nat Int Nat Nat Rest where
  getEventLoop := callout run #["loop"] 1 fun j => (natO (fld j "l")).getD 1
  getDebug l := callout run #["debug", toJson l] false fun j => (fld j "b") == .bool true
  callSoon fn ctx := callout run #["soon", toJson fn, encCtx ctx] () fun _ => ()
  ne f fn := callout run #["ne", toJson f, toJson fn] (f != fn) fun j => match fld j "b" with
    | .bool b => b
    | _ => f != fn
  make c := callout run #["make", toJson c] (.exn 0) fun j => objOf (fld j "o")
  repr := callout run #["repr"] "<F>" fun j => strO (fld j "t")

/-- The call `m` with its result in the log. -/
def logged {α : Type} (m : X α) (enc : α → Json) : X Unit := fun s =>
  match m s with
  | (s', .ok a) => log #["ret", enc a] s'
  | (s', .error e) => log #["exc", toJson e] s'

def encStep : Step Int → Json
  | .yieldSelf => "yield"
  | .done v => Json.arr #[encO v]

def runCall (P : Out Nat Int Nat Nat Rest) (j : Json) : X Unit := do
  let a := j.getArr?.toOption.getD #[]
  let g (i : Nat) := a.getD i .null
  let gen (b : Bool) : X Unit := fun s => ({ s with rest := { s.rest with gen := b } }, .ok ())
  let unit : Unit → Json := fun _ => .null
  match strO (g 0) with
  | "init" => logged (init P (natO (g 1))) unit
  | "set_result" => logged (setResult P (g 1).getInt?.toOption) unit
  | "set_exception" => logged (setException P (.inst (objOf (g 1)))) unit
  | "set_class" => logged (setException P (.cls ((natO (g 1)).getD 0))) unit
  | "cancel" => logged (cancel P (match g 1 with | .null => none | t => some (.inl (strO t)))) fun b => toJson b
  | "result" => logged result encO
  | "add" => logged (addDone P ((natO (g 1)).getD 0) (ctxOf (g 2))) unit
  | "remove" => logged (removeDone P 1000 ((natO (g 1)).getD 0)) fun r => match r with
    | none => "fuel"
    | some k => toJson k
  | "await" => do
    logged (do
      let r ← awaitStart
      if r = .yieldSelf then gen true else pure ()
      return r) encStep
  | "resume" => do
    if (← get).rest.gen then do
      gen false
      logged (awaitResume (natO (g 1))) encStep
    else log #["gone"]
  | "cur" => fun s => ({ s with cur := (g 1).getInt?.toOption.getD 0 }, .ok ())
  | "tb" => modExn ((natO (g 1)).getD 0) fun x => { x with tb := natO (g 2) }
  | "saved" => modFut fun f => { f with cancelledExc := natO (g 1) }
  | _ => log #["unknown"]

def runCalls (P : Out Nat Int Nat Nat Rest) : List Json → X Unit
  | [] => pure ()
  | j :: js => do runCall P j; runCalls P js

/-- Calls inside of calls, to a depth of `n`; each level uses up a script. -/
def outN : Nat → Out Nat Int Nat Nat Rest
  | 0 => mkOut fun _ => log #["depth"]
  | n + 1 => mkOut (runCalls (outN n))

def dump (s : S) : Json :=
  let f := s.fut
  Json.arr #[Json.arr #[toJson f.state.text, encO f.result, match f.exception with | none => .null | some o => encObj o,
      encO f.excTb, encO f.loop, match f.callbacks with
        | none => .null
        | some l => Json.arr (l.map fun c => Json.arr #[toJson c.1, encCtx c.2]).toArray,
      toJson f.srcTb, match f.cancelMsg with | none => .null | some m => encArg m, encO f.cancelledExc,
      toJson f.blocking, toJson f.logTb],
    Json.arr (s.exns.map fun x => Json.arr #[toJson x.cls, Json.arr (x.args.map encArg).toArray, encO x.cause,
      encO x.ctx, toJson x.suppress, encO x.tb]).toArray,
    Json.arr s.rest.log]

def futvalCase (j : Json) : Except String Json := do
  let exns := ((← (← field j "exns").getArr?).toList).map fun e =>
    let a := e.getArr?.toOption.getD #[]
    let c := strO (a.getD 0 .null)
    ({ cls := c, args := match a.getD 1 .null with | .null => [] | t => [.inl (strO t)], tb := natO (a.getD 2 .null),
       isStop := c == "StopIteration" || c == "MyStop" } : Exn)
  let scripts := (← (← field j "scripts").getArr?).toList
  let mut s : S := { fut := {}, exns, cur := 0, rest := { scripts } }
  let mut out : Array Json := #[]
  for c in ← (← field j "calls").getArr? do
    s := (runCall (outN scripts.length) c s).1
    out := out.push (dump s)
    s := { s with rest := { s.rest with log := #[] } }
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.AsyncioFut.Val.Diff
