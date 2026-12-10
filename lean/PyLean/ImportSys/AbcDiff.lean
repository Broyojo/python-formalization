import PyLean.DiffCore
import PyLean.ImportSys.AbcGen

/-!
Differential-testing handlers for `ImportSys/AbcGen.lean` (`difftest/importsys_util.py`, fns
`agc`, `pst`, `areg`, `inv`, `iemr`).
-/

namespace PyLean.ImportSys.AbcGen

open Lean PyLean.Diff PyLean.ImportSys

def excJ (e : Exc) : Json := Json.mkObj [("exc", toJson e.cls)]
def excMJ (e : Exc) : Json := Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def gStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

def raiseOf : String → Exc
  | "mnf" => { cls := "ModuleNotFoundError", msg := "x" }
  | "val" => .valueError "x"
  | _ => .importError "x"

def runAgc (j : Json) : Except String Json := do
  let isExec ← (← j.getObjVal? "exec").getBool?
  let gs ← gStr j "gs"
  let gf ← gStr j "gf"
  let s2cMode ← gStr j "s2c"
  let name ← gStr j "name"
  let getSource : String → PyE (Option String) := fun _ => match gs with
    | "none" => .ok none
    | "good" => .ok (some "good")
    | "bad" => .ok (some "bad")
    | "default" => .error (.importError "")
    | k => .error (raiseOf k)
  let getFilename : String → PyE String := fun n => match gf with
    | "path" => .ok ("/p/" ++ n ++ ".py")
    | "default" => .error (.importError "")
    | k => .error (raiseOf k)
  let compile : CompileArgs String → PyE Json := fun a =>
    if a.data == "good" then .ok (Json.arr #["code", toJson a.path])
    else .error { cls := "SyntaxError", msg := "" }
  let s2c : String → String → String → PyE Json := fun d p f =>
    if s2cMode == "rec" then .ok (Json.arr #["rec", toJson (d == "good"), toJson p, toJson f])
    else sourceToCode compile d p (some f)
  let r := if isExec then execGetCode getSource getFilename s2c name
    else inspGetCode getSource s2c name
  return Json.mkObj [("ok", match r with
    | .ok none => Json.mkObj [("ok", Json.null)]
    | .ok (some v) => Json.mkObj [("ok", v)]
    | .error e => excJ e)]

/-- Values `path_stats(...)['mtime']` can take in the harness. -/
inductive PV | int (n : Int) | flt | str

def pvJ : PV → Json
  | .int n => toJson n
  | .flt => toJson "flt"
  | .str => toJson "x"

def deprec : Exc := { cls := "DeprecationWarning", msg := "" }

mutual
/-- `ld.path_mtime(path)`: an override, or the `abc.SourceLoader` body. -/
def mtimeImpl (ps pm : String) (werr : Bool) : Nat → PyE PV
  | 0 => .error Exc.fuel
  | n + 1 => match pm with
    | "int" => .ok (.int 3)
    | "raise" => .error (.valueError "x")
    | "static" => .ok (.int 1)
    | _ => (pathMtime (if werr then .error deprec else .ok ())
        { get := .ok (), func := fun _ => if ps == "static" then .error (.attrError "") else .ok ps,
          isDefault := (· == "default"), call := fun _ _ => statsImpl ps pm werr n }
        (fun (d : List (String × PV)) k => match d.lookup k with
          | some v => .ok v
          | none => .error (.keyError "'mtime'"))
        (fun v => match v with
          | .int i => .ok i
          | .flt => .ok 5
          | .str => .error (.valueError "")) "/x.py").map PV.int
/-- `ld.path_stats(path)`: an override, or the `abc.SourceLoader` body. -/
def statsImpl (ps pm : String) (werr : Bool) : Nat → PyE (List (String × PV))
  | 0 => .error Exc.fuel
  | n + 1 => match ps with
    | "float" => .ok [("mtime", .flt), ("size", .int 1)]
    | "nokey" => .ok [("size", .int 1)]
    | "str" => .ok [("mtime", .str)]
    | "raise" => .error (.valueError "x")
    | "static" => .ok [("mtime", .int 1)]
    | _ => pathStats
        { get := .ok (), func := fun _ => if pm == "static" then .error (.attrError "") else .ok pm,
          isDefault := (· == "default"), call := fun _ _ => mtimeImpl ps pm werr n } "/x.py"
end

def runPst (j : Json) : Except String Json := do
  let call ← gStr j "call"
  let ps ← gStr j "ps"
  let pm ← gStr j "pm"
  let werr ← (← j.getObjVal? "werr").getBool?
  let r : PyE Json := if call == "mtime" then (mtimeImpl ps pm werr 6).map fun v => pvJ v
    else (statsImpl ps pm werr 6).map fun d => Json.mkObj (d.map fun (k, v) => (k, pvJ v))
  return Json.mkObj [("ok", match r with
    | .ok v => Json.mkObj [("ok", v)]
    | .error e => excJ e)]

def strList (j : Json) (k : String) : Except String (List String) := do
  (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)

def runAreg (j : Json) : Except String Json := do
  let classes ← strList j "classes"
  let fz ← strList j "fz"
  let ext ← strList j "ext"
  let bad ← strList j "badreg"
  let fznone ← (← j.getObjVal? "fznone").getBool?
  let R : RegOps (List String) String :=
    { reg := fun c s => if bad.contains c then (s, .error (.valueError "reg")) else (s ++ [c], .ok ())
      name := fun c _ => .ok c
      getF := fun n _ => if fz.contains n then .ok (n ++ "_f") else .error (.attrError "")
      getE := fun n _ => if ext.contains n then .ok (n ++ "_e") else .error (.attrError "")
      frozenNone := fznone }
  let (regs, r) := register R classes []
  return Json.mkObj [("ok", Json.mkObj [("r", match r with
    | .ok () => Json.mkObj [("ok", Json.null)]
    | .error e => excJ e), ("regs", toJson regs)])]

def runInv (j : Json) : Except String Json := do
  let finders ← strList j "finders"
  let stop ← (← j.getObjVal? "stop").getInt?
  let I : InvOps (Nat × List Nat) Nat :=
    { next := fun (i, cs) => if (i : Int) == stop then ((i, cs), .error (.valueError "iter"))
        else if i < finders.length then ((i + 1, cs), .ok (some i)) else ((i, cs), .ok none)
      has := fun f s => match finders.getD f "" with
        | "has" | "raise" => (s, .ok true)
        | "hasraise" => (s, .error (.valueError "ga"))
        | _ => (s, .ok false)
      inv := fun f (i, cs) => match finders.getD f "" with
        | "raise" => ((i, cs), .error (.valueError "inv"))
        | _ => ((i, cs ++ [f]), .ok ()) }
  let ((_, calls), r) := invalidateCaches I (finders.length + 2) (0, [])
  return Json.mkObj [("ok", Json.mkObj [("r", match r with
    | .ok () => Json.mkObj [("ok", Json.null)]
    | .error e => excMJ e), ("calls", toJson calls)])]

def runIemr (j : Json) : Except String Json := do
  let mode ← gStr j "interp"
  let dc ← gStr j "dc"
  let ovr0 ← (← j.getObjVal? "ovr0").getInt?
  let ops ← strList j "ops"
  let truth : PyE Bool := match dc with
    | "t" | "s" => .ok true
    | "bad" => .error (.valueError "bool")
    | _ => .ok false
  match ctxInit truth with
  | .error e => return Json.mkObj [("ok", Json.mkObj [("init", excMJ e)])]
  | .ok c0 =>
    let i0 : Interp := ⟨mode == "main" || mode == "real", mode == "ft", ovr0⟩
    let step : (Ctx × Interp) × List Json → String → (Ctx × Interp) × List Json :=
      fun ((c, i), out) op =>
        -- `self` is object 7; the Python side reports `r is cm`.
        let (ci, rj) := if op == "enter" then
            let (ci, r) := ctxEnter (7 : Nat) c i
            (ci, match r with
              | .ok o => Json.mkObj [("ok", toJson (o == 7))]
              | .error e => excMJ e)
          else
            let (ci, r) := ctxExit c i
            (ci, match r with
              | .ok () => Json.mkObj [("ok", Json.null)]
              | .error e => excMJ e)
        let (c', i') := ci
        let sj := Json.mkObj [("old", match c'.old with | some o => toJson o | none => "absent"),
          ("ovr", toJson i'.ovr)]
        ((c', i'), out ++ [rj, sj])
    let (_, out) := ops.foldl step ((c0, i0), [])
    return Json.mkObj [("ok", Json.mkObj [("init", Json.mkObj [("dc", toJson c0.disableCheck),
      ("override", toJson (ctxOverride c0))]), ("ops", Json.arr out.toArray)])]

end PyLean.ImportSys.AbcGen
