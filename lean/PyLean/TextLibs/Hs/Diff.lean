import PyLean.TextLibs.Hs.Parse
import PyLean.TextLibs.Hs.Error
import PyLean.TextLibs.Hs.Page
import PyLean.TextLibs.Hs.Serve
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
  | "colorize", [o, c, z, t] => return colorize (o, c, z, t)
  | "logMessage", [o, f, a] => return logMessage (← kindsOf j, o, f, a.members.getD [])
  | "simpleInit", [o, a, k] => return simpleInit (o, { args := a.members.getD [], directory := x 0, extra := x 1, kw := (namesOf k).getD [] })
  | "doGet", [o] => return doGet o
  | "doHead", [o] => return doHead o
  | "copyfile", [o, a, b] => return copyfile (o, a, b)
  | "sendExtra", [o] => return sendExtra (← kindsOf j, o)
  | "translatePath", [o, p] => return translatePath (o, p)
  | "guessType", [o, p] => return guessType (o, p)
  | "listDirectory", [o, p] => return listDirectory (o, p)
  | "sendHead", [o] => return sendHead o
  | "serverBind", [o] => return serverBind o
  | "httpsInit", [o, a, h, c] => return httpsInit (o, { addr := a, handler := h, certfile := c, bind := x 0, keyfile := x 1, password := x 2, alpn := x 3 })
  | "serverActivate", [o] => return serverActivate o
  | "createContext", [o] => return createContext o
  | "nobodyUid", [] => return nobodyUid ()
  | "executable", [p] => return executable p
  | "bestFamily", [a] => return bestFamily (a.members.getD [])
  | "makeServer", [] => return makeServer { handler := x 0, server := x 1, protocol := x 2, port := x 3, bind := x 4, cert := x 5, key := x 6, password := x 7, content := x 8 }
  | "testServer", [] => return testServer { handler := x 0, server := x 1, protocol := x 2, port := x 3, bind := x 4, content := x 5, cert := x 6, key := x 7, password := x 8 }
  | "httpMain", [] => return httpMain (x 0)
  | "mixinBind", [o] => return mixinBind o
  | "finishRequest", [a, o, r, c] => return finishRequest (a, o, r, c)
  | "moduleAttr", [n] => return moduleAttr n
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← hop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
