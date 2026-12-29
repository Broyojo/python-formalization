import PyLean.TextLibs.Os.Diff
import PyLean.TextLibs.Xr.Proxy

/-! `xr.` difftest cases, see difftest/textlibs_xmlrpc.py; as Os/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
def opOf : String → Option Op | "lt" => some .lt | "le" => some .le | "gt" => some .gt | "ge" => some .ge | "eq" => some .eq | _ => none
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "escape", [v] => return escape v
  | "protocolInit", [a, b, c, d] => return protocolInit a b c d
  | "protocolRepr", _ => return protocolRepr
  | "faultInit", [a, b] => return faultInit a b []
  | "faultRepr", _ => return faultRepr
  | "isoFormat", [v] => return isoFormat v
  | "strftime", [v] => return strftime v
  | "dateInit", _ => do match ← left j with | [v] => return dateInit (dflt v (.int 0)) | _ => throw s
  | "comparable", [v] => return comparable v
  | "compare", [.str o, v] => match opOf (String.ofList (o.map Char.ofNat)) with | some o => return compare o v | none => throw s
  | "timetuple", _ => return timetuple
  | "dateStr", _ => return dateStr
  | "dateRepr", _ => return dateRepr
  | "dateDecode", [v] => return dateDecode v
  | "dateEncode", [v] => return dateEncode v
  | "makeDate", [v] => return makeDate v
  | "dateType", [v] => return dateType v
  | "binaryInit", _ => do match ← left j with | [v] => return binaryInit (dflt v .none) | _ => throw s
  | "binaryStr", _ => return binaryStr
  | "binaryEq", [v] => return binaryEq v
  | "binaryDecode", [v] => return binaryDecode v
  | "binaryEncode", [v] => return binaryEncode v
  | "makeBinary", [v] => return makeBinary v
  | "expatInit", [v] => return expatInit v
  | "expatFeed", [v] => return expatFeed v
  | "expatClose", _ => return expatClose
  | "marshInit", _ => do match ← left j with | [a, b] => return marshInit (dflt a .none) (dflt b (.bool false)) | _ => throw s
  | "dumpNil", [_, W] => return dumpNil W
  | "dumpBool", [v, W] => return dumpBool v W
  | "dumpLong", [v, W] => return dumpLong v W
  | "dumpDouble", [v, W] => return dumpDouble v W
  | "dumpUnicode", [v, W] => do match ← left j with | [f] => return dumpUnicode v W f | _ => throw s
  | "dumpBytes", [v, W] => return dumpBytes v W
  | "dumpDatetime", [v, W] => return dumpDatetime v W
  | "dumpArray", [v, W] => return dumpArray (dumpM 60) 60 v W
  | "dumpStruct", [v, W] => do match ← left j with | [f] => return dumpStruct (dumpM 60) 60 v W f | _ => throw s
  | "dumpInstance", [v, W] => return dumpInstance (dumpM 60) 60 v W
  | "dump", [v, W] => return dumpM 60 v W
  | "dumps", [v] => return dumps 60 v
  | "initU", _ => do match ← left j with | [a, b] => return initU (dflt a (.bool false)) (dflt b (.bool false)) | _ => throw s
  | "closeU", _ => return closeU
  | "methodName", _ => return methodName
  | "xmlU", [e, _] => return putA "self._encoding" e
  | "startU", [.str t, a] => return startU t a
  | "dataU", [v] => return dataU v
  | "endU", [.str t] => return endU t
  | "endDispatch", [.str t, v] => return endDispatch t v
  | "getparser", _ => do match ← left j with | [a, b] => return getparser (dflt a (.bool false)) (dflt b (.bool false)) | _ => throw s
  | "dumpsG", [p] => do match ← left j with | [a, b, c, d] => return dumpsG p (dflt a .none) (dflt b .none) (dflt c .none) (dflt d (.bool false)) | _ => throw s
  | "loads", [v] => do match ← left j with | [a, b] => return loads v (dflt a (.bool false)) (dflt b (.bool false)) | _ => throw s
  | "gzipEncode", [v] => return gzipEncode v
  | "gzipDecode", [v] => do match ← left j with | [a] => return gzipDecode v (dflt a (.int 20971520)) | _ => throw s
  | "responseInit", [v] => return responseInit v
  | "responseClose", _ => return responseClose
  | "mmInit", [a, b] => return initTwo "self._MultiCallMethod__call_list" "self._MultiCallMethod__name" a b
  | "mmGetattr", [n] => return dotted "MultiCallMethod" "__call_list" n
  | "mmCall", a => return keepCall a
  | "iterInit", [a] => return putA "self.results" a
  | "iterItem", [i] => return resultAt i
  | "multiInit", [a] => return initTwo "self._MultiCall__server" "self._MultiCall__call_list" a .nil
  | "multiRepr", _ => return multiRepr
  | "multiGetattr", [n] => return multiAttr n
  | "multiCall", _ => return multiCall
  | "methodInit", [a, b] => return initTwo "self._Method__send" "self._Method__name" a b
  | "methodGetattr", [n] => return dotted "Method" "__send" n
  | "methodCall", a => return sendCall a
  | "tInit", _ => do match ← left j with | [a, b, c] => return transportInit (dflt a (.bool false)) (dflt b (.bool false)) (dflt c (Dt.tupleV [])) | _ => throw s
  | "tGetparser", _ => return getparserT
  | "tClose", _ => return closeT
  | "hostInfo", [h] => return getHostInfo h
  | "makeConnection", [h] => return makeConnection h
  | "safeConnection", [h] => return safeConnection h
  | "safeInit", _ => do match ← left j with | [a, b, c, d] => return safeInit (dflt a (.bool false)) (dflt b (.bool false)) (dflt c (Dt.tupleV [])) (dflt d .none) | _ => throw s
  | "sendRequest", [a, b, c, d] => return sendRequest a b c d
  | "sendHeaders", [a, b] => return sendHeaders 1000 a b
  | "sendContent", [a, b] => return sendContent a b
  | "request", [a, b, c] => do match ← left j with | [d] => return request a b c (dflt d (.bool false)) | _ => throw s
  | "singleRequest", [a, b, c] => do match ← left j with | [d] => return singleRequest a b c (dflt d (.bool false)) | _ => throw s
  | "parseResponse", [a] => return parseResponse 1000 a
  | "pInit", [u] => do match ← left j with
    | [t, e, v, n, d, b, h, c] => return proxyInit u (dflt t .none) (dflt e .none) (dflt v (.bool false)) (dflt n (.bool false)) (dflt d (.bool false)) (dflt b (.bool false)) (dflt h (Dt.tupleV [])) (dflt c .none)
    | _ => throw s
  | "pClose", _ => return proxyClose
  | "pRequest", [n, p] => return proxyRequest n p
  | "pRepr", _ => return proxyRepr
  | "pGetattr", [n] => return proxyAttr n
  | "pCall", [a] => return proxyCall a
  | "pEnter", _ => return proxyEnter
  | "pExit", a => return proxyExit a
  | _, _ => throw s
/-- An exception with the names of its class and all bases -/
def jxs (e : X) : Json := jl [toJson "exc", jl (e.mro.map jt), jt e.text]
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
