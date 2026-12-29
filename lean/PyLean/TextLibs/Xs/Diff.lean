import PyLean.TextLibs.Xr.Diff
import PyLean.TextLibs.Xs.Dispatch
import PyLean.TextLibs.Xs.DocWrong
import PyLean.TextLibs.Xs.Doc

/-! `xs.` difftest cases, see difftest/textlibs_xmlrpcserver.py; as Xr/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "resolve", [o, a], [d] => return resolve 60 o a (dflt d (.bool true))
  | "listPublic", [o], _ => return listPublic o
  | "dispInit", _, [a, e, b] => return dispInit (dflt a (.bool false)) (dflt e .none) (dflt b (.bool false))
  | "registerInstance", [i], [d] => return registerInstance i (dflt d (.bool false))
  | "registerFunction", _, [f, n] => return registerFunction (dflt f .none) (dflt n .none)
  | "registerIntrospection", _, _ => return registerIntrospection
  | "registerMulticall", _, _ => return registerMulticall
  | "marshaled", [d], [m, _] => return marshaled d (dflt m .none)
  | "listMethods", _, _ => return listMethods 60
  | "methodSignature", [n], _ => return methodSignature n
  | "methodHelp", [n], _ => return methodHelp 60 n
  | "multicall", [c], _ => return multicall 60 c
  | "dispatch", [n, p], _ => return dispatch 60 n p
  | "accept", _, _ => return acceptEncodings
  | "pathValid", _, _ => return pathValid
  | "report404", _, _ => return report404
  | "logRequest", _, [c, z] => return logRequest (dflt c (st "-")) (dflt z (st "-"))
  | "decodeContent", [d], _ => return decodeContent d
  | "doPost", _, _ => return doPost 60
  | "serverInit", [x], [h, l, a, e, b, u] => return serverInit x (dflt h (cls "SimpleXMLRPCRequestHandler")) (dflt l (.bool true)) (dflt a (.bool false)) (dflt e .none) (dflt b (.bool true)) (dflt u (.bool false))
  | "pathsInit", [x], [h, l, a, e, b, u] => return pathsInit x (dflt h (cls "SimpleXMLRPCRequestHandler")) (dflt l (.bool true)) (dflt a (.bool false)) (dflt e .none) (dflt b (.bool true)) (dflt u (.bool false))
  | "docServerInit", [x], [h, l, a, e, b, u] => return docServerInit x (dflt h (cls "DocXMLRPCRequestHandler")) (dflt l (.bool true)) (dflt a (.bool false)) (dflt e .none) (dflt b (.bool true)) (dflt u (.bool false))
  | "addDispatcher", [p, d], _ => return addDispatcher p d
  | "getDispatcher", [p], _ => return getDispatcher p
  | "pathsMarshaled", [d], [m, p] => return pathsMarshaled d (dflt m .none) (dflt p .none)
  | "cgiInit", _, [a, e, b] => return dispInit (dflt a (.bool false)) (dflt e .none) (dflt b (.bool false))
  | "handleXmlrpc", [t], _ => return handleXmlrpc t
  | "handleGet", _, _ => return handleGet
  | "handleRequest", _, [t] => return handleRequest (dflt t .none)
  | "generatorInit", _, _ => return generatorInit
  | "docCgiInit", _, _ => return docCgiInit
  | "docCgiGet", _, _ => return docCgiGet
  | "getCss", [u], _ => return getCss u
  | "doGet", _, _ => return doGet
  | "setTitle", [v], _ => return setTitle v
  | "setName", [v], _ => return setName v
  | "setDocs", [v], _ => return setDocs v
  | "getData", _, _ => return getData
  | "currentTime", _, _ => return currentTime
  | "htmlPage", [t, c], _ => return htmlPage t c
  | "docMarkup", [t], [e, f, c, m] => return markupDocA t e f c m
  | "docRoutine", [o, n], [_, f, c, m, cl] => return routine o n (dflt f noDict) (dflt c noDict) (dflt m noDict) (dflt cl .none)
  | "docServer", [n, d, m], _ => return docServer n d m
  | "generate", _, _ => return generate 60
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
