import PyLean.TextLibs.Dt.Diff
import PyLean.TextLibs.Pyd.Find

/-! `pyd.` difftest cases, see difftest/textlibs_pydoc.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "pathDirs", _ => return pathDirs
  | "docOf", [o] => return docOf o
  | "getDoc", [o] => return getDoc o
  | "splitDoc", [t] => return splitDoc t
  | "argSpec", [o] => return argSpec o
  | "className", [o, m] => return className o m
  | "parentName", [o, m] => return parentName o m
  | "replace", t :: l => return replaceM t l
  | "cram", [t, n] => return cram t n
  | "stripId", [t] => return stripId t
  | "isData", [o] => return isData o
  | "isBound", [o] => return isBound o
  | "allMethods", [o] => return allMethods o
  | "splitList", [l, p] => return splitList l p
  | "visible", [n] => do match ← left j with | [a, b] => return visibleNameA n a b | _ => throw s
  | "classify", [o] => return classify o
  | "sortAttrs", [a, o] => return sortAttrs a o
  | "isPackage", [p] => return isPackage p
  | "sourceSynopsis", [f] => return sourceSynopsis f
  | "synopsis", [f] => do match ← left j with | [c] => return synopsisA f c | _ => throw s
  | "importErr", [f, i] => return importErr f i
  | "importErrStr", _ => return importErrStr
  | "importFile", [p] => return importFile p
  | "safeImport", [.str p] => do match ← left j with | [f, c] => return safeImportA p f c | _ => throw s
  | "describe", [o] => return describe o
  | "locate", [p] => do match ← left j with | [f] => return locateA p f | _ => throw s
  | "resolve", [t] => do match ← left j with | [f] => return resolveA t f | _ => throw s
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd
