import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Bw.Walk

/-! `bw.` difftest cases, see difftest/textlibs_pyclbr.py; as Gw/Diff.lean. The op is the name of the function in Lib/pyclbr.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "obj.__init__", [a, b, c, d, e, f], _ => return objInit a b c d e f
  | "fun.__init__", [a, b, c, d], [e, f, g] => return funInit a b c d e f g
  | "cls.__init__", [a, b, c, d, e], [f, g] => return clsInit a b c d e f g
  | "_nest_function", [a, b, c, d], [e] => return nestFun a b c d e
  | "_nest_class", [a, b, c, d], [e] => return nestCls a b c d e
  | "readmodule", [a], [b] => return readMod 5000 a b
  | "readmodule_ex", [a], [b] => return readModEx a b
  | "_readmodule", [a, b], [c] => return readIt a b c
  | "br.__init__", [a, b, c, d, e], _ => return brInit a b c d e
  | "visit_ClassDef", [a], _ => return visitClass 5000 a
  | "visit_FunctionDef", [a], [b] => return visitFun a b
  | "visit_AsyncFunctionDef", [a], _ => return visitAsync a
  | "visit_Import", [a], _ => return visitImport 5000 a
  | "visit_ImportFrom", [a], _ => return visitFrom 5000 a
  | "_create_tree", [a, b, c, d, e, f], _ => return createTree a b c d e f
  | "_main", _, _ => return mainB 5000
  | "lineno_key", [a], _ => return linenoKey a
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw
