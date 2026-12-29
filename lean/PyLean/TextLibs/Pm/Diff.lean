import PyLean.TextLibs.Sx.Diff
import PyLean.TextLibs.Pm.Names

/-! `pm.` difftest cases, see difftest/textlibs_platform.py; as Sx/Diff.lean. The op is the name of the function in Lib/platform.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "_comparable_version", [v], _ => return comparable v
  | "libc_ver", _, [e, l, v, c] => return libcVer 200 (dflt e .none) (dflt l (st "")) (dflt v (st "")) (dflt c (.int 16384))
  | "_norm_version", [v], [b] => return normVersion v (dflt b (st ""))
  | "system_alias", [a, r, v], _ => return alias a r v
  | "_node", _, [d] => return nodeOf (dflt d (st ""))
  | "_follow_symlinks", [p], _ => return follow 60 p
  | "_syscmd_file", [t], [d] => return syscmdFile t (dflt d (st ""))
  | "architecture", _, [e, b, l] => return architecture e (dflt b (st "")) (dflt l (st ""))
  | "_unknown_as_blank", [v], _ => return blankOf v
  | "invalidate_caches", _, _ => return forget
  | "win32_is_iot", _, _ => return isIot
  | "win32_edition", _, _ => return edition
  | "python_version_tuple", _, _ => return versionTuple
  | "python_build", _, _ => return buildOf
  | "__getattr__", [n], _ => return moduleGet n
  | "python_implementation", _, _ => return partOf 0
  | "python_version", _, _ => return partOf 1
  | "python_branch", _, _ => return partOf 2
  | "python_revision", _, _ => return partOf 3
  | "python_compiler", _, _ => return partOf 6
  | n, [], [] => if n ∈ ["system", "node", "release", "version", "machine", "processor"] then return field n else throw n
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
