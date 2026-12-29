import PyLean.TextLibs.Hs.Parse
import PyLean.TextLibs.Hs.Error
import PyLean.TextLibs.Sl.Diff

/-! Handler for the cases of difftest/textlibs_http_server.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

def hop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "respondOnly", [o, c] => return respondOnly (← kindsOf j, o, c, x 0)
  | "sendHeader", [o, k, v] => return sendHeader (o, k, v, x 0)
  | "endHeaders", [o] => return endHeaders o
  | "flushHeaders", [o] => return flushHeaders (← kindsOf j, o)
  | "respond", [o, c] => return respond (o, c, x 0)
  | "expect100", [o] => return expect100 o
  | "versionString", [o] => return versionString o
  | "dateString", [o] => return dateString (o, x 0)
  | "logError", [o, a] => return logError (o, a.members.getD [])
  | "logRequest", [o] => return logRequest (o, x 0, x 1)
  | "logDate", [o] => return logDate o
  | "address", [o] => return address o
  | "oneRequest", [o] => return oneRequest o
  | "handle", [o] => return total fun w s => loopM (handleStep o) 1000 false w s
  | "sendError", [o, c] => return sendError (o, c, x 0, x 1)
  | "parseRequest", [o] => return parseRequest (← kindsOf j, o)
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← hop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
