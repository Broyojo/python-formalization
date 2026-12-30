import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Sc.Vars

/-! `sc.` difftest cases, see difftest/textlibs_sysconfig.py; as Pm/Diff.lean. The op is the name of the function in Lib/sysconfig/__init__.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "_get_implementation", _, _ => return implementation
  | "_getuserbase", _, _ => return userBase
  | "joinuser", l, _ => return joinUser l
  | "_safe_realpath", [p], _ => return safeReal p
  | "is_python_build", _, _ => return isBuild
  | "_subst_vars", [v, d], _ => return substVars v d
  | "_extend_dict", [a, b], _ => return extendDict 2000 a b
  | "_expand_vars", [a, b], _ => return expandVars a b
  | "_get_preferred_schemes", _, _ => return preferredSchemes
  | "get_preferred_scheme", [k], _ => return preferredScheme k
  | "get_default_scheme", _, _ => return defaultScheme
  | "get_makefile_filename", _, _ => return makefileName
  | "_import_from_directory", [p, n], _ => return importFrom p n
  | "_get_sysconfigdata_name", _, _ => return dataName
  | "_get_sysconfigdata", _, _ => return sysData
  | "_installation_is_relocated", _, _ => return relocated
  | "_init_posix", [d], _ => return initPosix d
  | "_init_non_posix", [d], _ => return initNonPosix d
  | "parse_config_h", [f], [d] => return parseH 2000 f d
  | "get_config_h_filename", _, _ => return configHName
  | "get_scheme_names", _, _ => return schemeNames
  | "get_path_names", _, _ => return pathNames
  | "get_paths", _, [a, b, c] => return getPaths a b c
  | "get_path", [n], [a, b, c] => return getPath n a b c
  | "_init_config_vars", _, _ => return initVars
  | "get_config_vars", l, _ => return configVars l
  | "get_config_var", [n], _ => return configVar n
  | "get_platform", _, _ => return platformName
  | "get_python_version", _, _ => return pythonVersion
  | "_get_python_version_abi", _, _ => return versionAbi
  | "expand_makefile_vars", [v, d], _ => return expandMake 2000 v d
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
