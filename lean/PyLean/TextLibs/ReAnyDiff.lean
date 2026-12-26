import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.ReAnyTape

/-! The cases `reany.` of difftest/textlibs_re_any.py. -/

namespace PyLean.TextLibs.ReAny

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out)

def runAny (fn : String) (j : Json) : Except String Json := do
  let st ← getSt j
  let lim ← getNat j "lim"
  let me : V := .ext 0
  match fn with
  | "reany.error" =>
    return outJson (fun _ => Json.null) (peInitP (peTape lim) me (← getV j "msg") (← getV j "pattern") (← getV j "pos") st)
  | "reany.init" => return outJson (fun _ => Json.null) (scannerInitP (reTape lim) 50 me (← getV j "lexicon") (← getV j "flags") st)
  | "reany.scan" => return outJson encV (scanP (tape lim) 50 me (← getV j "s") st)
  | "reany.real" =>
    let phrases ← (← (← field j "phrases").getArr?).toList.mapM fun p => do
      match (← p.getArr?).toList with
      | [b, t, a] => return (← b.getBool?, ← decS t, ← decV a)
      | _ => throw "bad phrase"
    let (isStr, t) ← match ← getV j "s" with
      | .str t => pure (true, t)
      | .bytes t => pure (false, t)
      | _ => throw "bad text"
    return outJson encV (realScan phrases (← getNat j "flags") isStr t st)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.ReAny
