import PyLean.TextLibs.Fi.Demo
import PyLean.TextLibs.Tm.Diff

/-! Handler for the cases of difftest/textlibs_fileinput.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

def fop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "input", [] => return inputM ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩
  | "closeAll", [] => return closeAll ()
  | "via", [.str n] => return via (toS n)
  | "viaClose", [o] => return viaClose o
  | "exitM", [o, a, b, c] => return exitM (o, a, b, c)
  | "itself", [o] => return itself o
  | "closeM", [o] => return closeM o
  | "nameM", [o] => return nameM o
  | "fileLine", [o] => return fileLine o
  | "stdinM", [o] => return stdinM o
  | "lineM", [o] => return lineM o
  | "noMinus", [o] => return noMinus o
  | "firstLine", [o] => return firstLine o
  | "nextTurns", [o] => return total (loopM (turn true o) 400 ())
  | "readTurns", [o] => return total (loopM (turn false o) 400 ())
  | "nextfile", [o] => return nextfile o
  | "compressed", [f, m] => return compressed (f, m, x 0, x 1)
  | "encoded", [e] => return encoded (e, x 0)
  | "initM", [o] => return initM (← kindsOf j, o, ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩)
  | "readlineM", [o] => return readlineM o
  | "demo", [] => return total (demo (← kindsOf j) 400)
  | "hooked", [e, f, m] => return hooked ((e, x 0), f, m)
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← fop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
