import PyLean.TextLibs.Dt.Diff
import PyLean.TextLibs.Pyd.Text

/-! `pyd.` difftest cases, see difftest/textlibs_pydoc.py; the calls of the outside are answered from a list as in Pdb/OutDiff.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (_ : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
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
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd
