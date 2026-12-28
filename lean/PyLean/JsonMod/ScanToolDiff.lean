import PyLean.JsonMod.AnyDiff
import PyLean.JsonMod.ScanToolTape
import PyLean.JsonMod.ToolCmd

/-! The cases `any.` of difftest/json_any_diff.py. -/

namespace PyLean.JsonMod.Any

open Lean PyLean PyLean.JsonMod PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out)

def encEnded : Ended V → Json
  | .exc e => encExn e
  | .systemExit e => Json.mkObj [("exit", encExn e)]

def runAny (opts : Except String (ToolOpts × (PStr → EVal))) (fn : String) (j : Json) : Except String Json := do
  let st ← getSt j
  let lim ← getNat j "lim"
  match fn with
  | "any.scan" =>
    let string ← getV j "s"
    let idx ← getV j "idx"
    return outJson encV ((do
      let scan ← pyMakeScanner (scanTape lim) (.glob "_scan_once") (.ext 0)
      scan string idx : JM St V V) st)
  | "any.colorize" => return outJson encS (colorizeP (tape lim) (← getV j "theme") (← getS j "s") st)
  | "any.main" =>
    let (o, fl) ← opts
    let out ← match ← field j "outfile" with
      | .null => pure none
      | p => some <$> decS p
    let r := mainP (toolTape lim fl) { infile := ← getS j "infile", outfile := out, opts := o } st
    let v := match r.1 with
      | .ok _ => Json.mkObj [("ret", Json.null)]
      | .error e => encEnded e
    return Json.mkObj [("ok", Json.arr #[v, encLog r.2])]
  | "any.cmd" =>
    let (_, fl) ← opts
    let argv ← (← (← field j "argv").getArr?).toList.mapM decS
    let ints ← (← (← field j "ints").getArr?).toList.mapM fun p => do
      let p ← p.getArr?
      return (← decS (p.getD 0 .null), ← (← (p.getD 1 .null).getStr?).toInt?.elim (throw "int") pure)
    let r := ToolArgs.main (ToolArgs.shell argv ints) (toolTape lim fl) st
    let v := match r.1 with
      | .ok _ => Json.mkObj [("ret", Json.null)]
      | .error (.user (.exn e)) => encEnded e
      | .error (.exit n) => Json.mkObj [("status", toJson n)]
      | .error _ => Json.mkObj [("bad", Json.null)]
    return Json.mkObj [("ok", Json.arr #[v, encLog r.2])]
  | _ => throw s!"unknown fn {fn}"

end PyLean.JsonMod.Any
