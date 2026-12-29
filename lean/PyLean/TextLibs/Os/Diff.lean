import PyLean.TextLibs.Pyd.Diff
import PyLean.TextLibs.Os.Dirs

/-! `os.` difftest cases, see difftest/textlibs_os.py; as Pyd/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := match s, args with
  | "makedirs", [a] => do match ← left j with | [m, e, q] => return makedirsA 99 a m e q | _ => throw s
  | "removedirs", [a] => return removedirs 99 a
  | "renames", [a, b] => return renames 99 a b
  | _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
