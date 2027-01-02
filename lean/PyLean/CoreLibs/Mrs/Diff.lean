import PyLean.DiffCore
import PyLean.CoreLibs.Mrs.Model

/-! The cases of difftest/corelibs_mrs.py: one call with a config and the answers of the outside calls. -/

namespace PyLean.CoreLibs.Mrs.Diff
open Lean PyLean.Diff

def ev : Ev → String
  | .makePending => "makePending" | .isatty => "isatty" | .stderr t => "stderr " ++ t | .sysStderr t => "sysStderr " ++ t | .importModule n => "import " ++ n | .errClear => "errClear" | .errPrint => "errPrint"
  | .decref o => s!"decref {o}" | .handleExit => "handleExit" | .getItem d k => s!"getItem {d} {k}" | .runtimeError t => "RuntimeError " ++ t | .insert l i o => s!"insert {l} {i} {o}"
  | .fromLong v => s!"fromLong {v}" | .configSet n v => s!"configSet {n} {v}" | .fromWide s n => s!"fromWide {s} {n}" | .getImporter p => s!"getImporter {p}"
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let ints (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun x => x.getInt?
  let env ← ints "env"
  let config ← ints "config"
  let e (i : Nat) : Int := env.getD i 0
  let some? (i : Nat) : Option Nat := if e i = 0 then none else some (e i).toNat
  let c (i : Nat) : Int := config.getD i 0
  let x := (← (← j.getObjVal? "x").getInt?)
  let y := (← (← j.getObjVal? "y").getInt?).toNat
  let env : Env := {
    pending := e 0, isatty := e 1, version := ← (← j.getObjVal? "version").getStr?, platform := ← (← j.getObjVal? "platform").getStr?, module := fun n => if n = "readline" then some? 2 else some? 3
    exits := if e 4 = 0 then none else some (e 5), item := if e 6 = -1 then .raises else if e 6 = 0 then .missing else .found (e 6).toNat, insert := e 7, long := some? 8, configSet := e 9, wide := some? 10
    importer := if e 11 = 0 then .null else if e 11 = 1000 then .none 1000 else .object (e 11).toNat }
  let c : Config := ⟨(c 0).toNat, (c 1).toNat, (c 2).toNat, c 3, c 4, c 5, c 6, c 7, c 8⟩
  let out (r : String) (l : List Ev) : String := "; ".intercalate (r :: l.map ev)
  let bit (b : Bool) : String := if b then "1" else "0"
  let r ← (match ← (← j.getObjVal? "f").getStr? with
    | "signals" => let (r, l) := checkSignals env; pure (out s!"{r}" l)
    | "code" => pure (bit (runCode c))
    | "stdin" => let (r, l) := stdinInteractive env c; pure (out (bit r) l)
    | "print" => let (r, l) := errPrint env; pure (out s!"{r.1} {r.2.getD (-77)}" l)
    | "exit" => let (r, l) := exitErrPrint env; pure (out s!"{r}" l)
    | "importer" => let (r, l) := getImporter env x.toNat; pure (out s!"{r.1} {r.2.1.getD (-77)} {r.2.2.getD 77}" l)
    | "path" => let (r, l) := addPath0 env x.toNat y; pure (out s!"{r}" l)
    | "header" => pure (out "void" (header env c))
    | "readline" => let (r, l) := importReadline env c; pure (out s!"{r}" l)
    | "inspect" => pure (out "void" (setInspect env x))
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Mrs.Diff
