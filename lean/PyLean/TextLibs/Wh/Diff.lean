import PyLean.TextLibs.Wh.Base
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_wsgiref.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

def kop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "absent", l => return absent l
  | "noSending", [o] => return noSending o
  | "simpleInit", [o, a, b, c, d] => return simpleInit ⟨o, a, b, c, d, x 0, x 1⟩
  | "getStdin", [o] => return getStdin o
  | "getStderr", [o] => return getStderr o
  | "cgiVars", [o] => return cgiVars o
  | "flushM", [o] => return flushM o
  | "cgiInit", [o] => return cgiInit o
  | "schemeM", [o] => return schemeM o
  | "lengthM", [o] => return lengthM o
  | "cleanM", [o] => return cleanM o
  | "finishContent", [o] => return finishContent o
  | "isFileM", [o] => return isFileM o
  | "modernM", [o] => return modernM o
  | "sendHeaders", [o] => return sendHeaders o
  | "runM", [o, a] => return runM (o, a)
  | "setupM", [o] => return setupM o
  | "writeM", [o, d] => return writeM (o, d)
  | "closeM", [o] => return closeM o
  | "logM", [o, e] => return logM (o, e)
  | "handleM", [o] => return handleM o
  | "errorOut", [o, e, f] => return errorOut (o, e, f)
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let script ← rl rans (← field j "script")
  let op ← kop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun _ => none }
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl []])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
