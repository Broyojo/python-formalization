import PyLean.TextLibs.Wh.Simple
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_wsgiref.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

/-- headers.py, util.py and types.py -/
def kopHead (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "formatM", [p] => return formatM (← kindsOf j, { param := p, value := x 0, quote := x 1 })
  | "headInit", [o] => return headInit (o, x 0)
  | "convertH", [o, v, n] => return convertH (o, v, n)
  | "hLen", [o] => return hLen o
  | "hItem", [o, n] => return hItem (o, n)
  | "hHas", [o, n] => return hHas (o, n)
  | "getAll", [o, n] => return getAll (o, n)
  | "hGet", [o, n] => return hGet (o, n, x 0)
  | "keysM", [o] => return column (·.1) o
  | "valuesM", [o] => return column (·.2) o
  | "itemsM", [o] => return itemsM o
  | "hRepr", [o] => return hRepr o
  | "hStr", [o] => return hStr (← kindsOf j, o)
  | "hBytes", [o] => return hBytes o
  | "hSet", [o, n, v] => return hSet (o, n, v)
  | "hDel", [o, n] => return hDel (o, n)
  | "hDefault", [o, n, v] => return hDefault (o, n, v)
  | "hAdd", o :: n :: v :: r => return hAdd (← kindsOf j, { self := o, name := n, value := v, params := r.filterMap fun p => match p with | .cons (.str k) (.cons v .nil) => some (k, v) | _ => none })
  | "wrapInit", [o, f] => return wrapInit (o, f, x 0)
  | "wrapIter", [o] => return Fi.itself o
  | "wrapNext", [o] => return wrapNext o
  | "guessM", [e] => return guessM e
  | "appUri", [e] => return appUri e
  | "reqUri", [e] => return reqUri (e, x 0)
  | "shiftM", [e] => return shiftM e
  | "setupTest", [e] => return setupTest e
  | "hopM", [v] => return hopM (← kindsOf j, v)
  | "stub", l => return stub l
  | "dateM", [v] => return dateM v
  | "readEnv", [.bool b] => return readEnv b
  | "shutLog", [o] => return shutLog o
  | "bindM", [o] => return bindM o
  | "baseEnv", [o] => return baseEnv o
  | "getApp", [o] => return getApp o
  | "setApp", [o, v] => return setApp (o, v)
  | "getEnviron", [o] => return getEnviron o
  | "sysStderr", [o] => return sysStderr o
  | "handleOne", [o] => return handleOne o
  | "demoApp", [e, f] => return demoApp (e, f)
  | "makeServer", [h, p, a] => return makeServer ⟨h, p, a, x 0, x 1⟩
  | "moduleGet", [n] => return moduleGet n
  | s, _ => throw s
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
  | "convertM", [o, v, .str t] => return convertM (o, v, t)
  | "validM", [o, .str t] => return validM (o, t)
  | "startM", [o, u, h, a] => return startM ⟨o, u, h, x 0, asX a⟩
  | "preambleM", [o] => return preambleM (o, ← kindsOf j)
  | "needsM", [.str t] => return needsM t
  | "iisInit", [o] => return iisInit o
  | "finishResponse", [o] => return total (finishResponse o 400)
  | "simpleWrite", [o, d] => match bytesIn d with | some t => return total (simpleWrite (o, t) 400) | none => throw "simpleWrite"
  | s, _ => kopHead j s args
def run (_ : String) (j : Json) : Except String Json := do
  let script ← rl rans (← field j "script")
  let op ← kop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun _ => none }
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl []])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
