import PyLean.DiffCore
import PyLean.AsyncioFut.CReg

/-!
Handler for `"mod": "asynciofut", "fn": "creg"`: calls of the functions of `CReg.lean`, on objects by number: 0 is `None`, 1-3 are tasks, 4-6 plain
objects, 7 has a `__hash__` that raises, 8 is a list. A repr and the policy take the next script. See `difftest/asyncio_creg_diff.py`.
-/

namespace PyLean.AsyncioFut.CReg.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CReg

structure Rest where
  scripts : List Json
  log : Array Json := #[]
  weak : List Nat := []
  eager : List Nat := []
  /-- `_current_tasks` of tasks.py. -/
  cur : List (Nat × Nat) := []

abbrev X := M Nat Rest

def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def modR (f : Rest → Rest) : X Unit := fun s => ({ s with rest := f s.rest }, .ok ())
def log (a : Array Json) : X Unit := modR fun r => { r with log := r.log.push (.arr a) }

def callout {α : Type} (run : List Json → X Unit) (a : Array Json) (dflt : α) (val : Json → α) : X α := do
  log a
  match (← get).rest.scripts with
  | [] => return dflt
  | j :: js => do
    modR fun r => { r with scripts := js }
    run ((fld j "acts").getArr?.toOption.getD #[]).toList
    match (fld j "raise").getNat?.toOption with
    | some i => fun s => (s, .error (.user i))
    | none => return val j

def put (l : List Nat) (o : Nat) : List Nat := if o ∈ l then l else l ++ [o]
def noRef {α : Type} (o : Nat) : X α := raise "TypeError" ("cannot create weak reference to '" ++ (if o = 0 then "NoneType" else "list") ++ "' object")
def weak (o : Nat) (f : Rest → Rest) : X Unit :=
  if o = 0 ∨ o = 8 then noRef o else if o = 7 then fun s => (s, .error (.user 77)) else modR f
def eager (o : Nat) (f : Rest → Rest) : X Unit :=
  if o = 8 then raise "TypeError" "cannot use 'list' as a set element (unhashable type: 'list')"
  else if o = 7 then fun s => (s, .error (.user 77)) else modR f

def mkOps (run : List Json → X Unit) : Ops Nat Rest where
  pyNone := 0
  isTask o := decide (1 ≤ o ∧ o ≤ 3)
  repr o := if o = 0 then pure "None" else if o = 8 then pure "[]" else
    callout run #["repr", toJson o] ("<" ++ toString o ++ ">") fun j => (fld j "t").getStr?.toOption.getD ""
  weakAdd o := weak o fun r => { r with weak := put r.weak o }
  weakDiscard o := weak o fun r => { r with weak := r.weak.erase o }
  eagerAdd o := eager o fun r => { r with eager := put r.eager o }
  eagerDiscard o := eager o fun r => { r with eager := r.eager.erase o }
  policy := pure 99
  policyLoop _ := callout run #["policy"] 4 fun j => (fld j "l").getNat?.toOption.getD 4

def logged {α : Type} (m : X α) (enc : α → Json) : X Unit := fun s =>
  match m s with
  | (s', .ok a) => log #["ret", enc a] s'
  | (s', .error (.new c t)) => log #["exc", toJson c, toJson t] s'
  | (s', .error (.user i)) => log #["exc", toJson i] s'

/-- A call of a Python twin: the new dict, or the class of the exception. -/
def twin {α : Type} (m : (Nat → Option Nat) → Except String α) (loop : Nat) (dict : α → Nat → Option Nat) (enc : α → Json) : X Unit := do
  let cur := (← get).rest.cur
  match m (fun l => cur.lookup l) with
  | .error c => log #["exc", toJson c]
  | .ok a => do
    let rest := cur.filter fun p => p.1 != loop
    modR fun r => { r with cur := match dict a loop with | none => rest | some t => rest ++ [(loop, t)] }
    log #["ret", enc a]

def runCall (run : List Json → X Unit) (j : Json) : X Unit := do
  let P := mkOps run
  let a := j.getArr?.toOption.getD #[]
  let g (i : Nat) : Nat := (a.getD i .null).getNat?.toOption.getD 0
  let unit : Unit → Json := fun _ => .null
  let obj : Nat → Json := fun o => toJson o
  match (a.getD 0 .null).getStr?.toOption.getD "" with
  | "enter" => logged (enterTask P (g 1) (g 2)) unit
  | "leave" => logged (leaveTask P (g 1) (g 2)) unit
  | "swap" => logged (swapTask P (g 1) (g 2)) obj
  | "set_loop" => logged (setRunning P (g 1)) unit
  | "get_loop" => logged (getRunning P) obj
  | "running" => logged getRunningStrict obj
  | "event_loop" => logged (getEventLoop P) obj
  | "current" => logged (currentTask P (g 1)) obj
  | "reg" => logged (register P (g 1)) unit
  | "ereg" => logged (registerEager P (g 1)) unit
  | "unreg" => logged (unregister P (g 1)) unit
  | "eunreg" => logged (unregisterEager P (g 1)) unit
  | "py_enter" => twin (fun c => pyEnter 0 c (g 1) (g 2)) (g 1) id fun _ => .null
  | "py_leave" => twin (fun c => pyLeave 0 c (g 1) (g 2)) (g 1) id fun _ => .null
  | "py_swap" => twin (fun c => pySwap 0 c (g 1) (g 2)) (g 1) (·.2) fun r => obj r.1
  | _ => log #["unknown"]

def runN : Nat → List Json → X Unit
  | 0 => fun _ => log #["depth"]
  | n + 1 => fun js => js.forM (runCall (runN n))

def sorted (l : List Nat) : Json := toJson (l.mergeSort (· ≤ ·))

def cregCase (j : Json) : Except String Json := do
  let scripts := (← (← field j "scripts").getArr?).toList
  let th (t : Json) : Th Nat := let a := t.getArr?.toOption.getD #[]; ⟨(a.getD 0 .null).getNat?.toOption, (a.getD 1 .null).getNat?.toOption⟩
  let others := (← (← field j "others").getArr?).toList.map th
  let else_ := (← (← field j "elsewhere").getArr?).toList.filterMap (·.getNat?.toOption)
  let mut s : St Nat Rest := { others, linkedElse := else_, rest := { scripts } }
  let mut out : Array Json := #[]
  for c in ← (← field j "calls").getArr? do
    s := (runCall (runN scripts.length) c s).1
    out := out.push (Json.arr #[toJson s.me.loop, toJson s.me.task, sorted (s.linked ++ s.linkedElse), sorted s.rest.weak, sorted s.rest.eager,
      toJson ((s.rest.cur.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun p => [p.1, p.2]), Json.arr s.rest.log])
    s := { s with rest := { s.rest with log := #[] } }
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.AsyncioFut.CReg.Diff
