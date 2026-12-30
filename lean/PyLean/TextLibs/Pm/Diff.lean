import PyLean.TextLibs.Sx.Diff
import PyLean.TextLibs.Pm.Names
import PyLean.TextLibs.Pm.Sysv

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
  | "_syscmd_ver", _, [a, b, c, d] => return syscmdVer a b c d
  | "_wmi_query", t :: k, _ => return wmiQuery t k
  | "list(_wmi_query)", t :: k, _ => return wmiList t k
  | "_win32_ver", [a, b, c], _ => return win32VerIn a b c
  | "win32_ver", _, [a, b, c, d] => return win32Ver a b c d
  | "_mac_ver_xml", _, _ => return macXml
  | "mac_ver", _, [a, b, c] => return macVer a b c
  | "ios_ver", _, [a, b, c, d] => return iosVer 60 a b c d
  | "android_ver", _, [a, b, c, d, e, f] => return androidVer a b c d e f
  | "_platform", l, _ => return platformOf l
  | "_get_machine_win32", _, _ => return machine32 60
  | "_Processor.get", _, _ => return getProc
  | "_Processor.get_win32", _, _ => return getWin32
  | "_Processor.get_OpenVMS", _, _ => return getVMS
  | "_Processor.get_ios", _, _ => return getIos
  | "_Processor.from_subprocess", _, _ => return fromSub
  | "uname_result.processor", _, _ => return proc
  | "uname_result.__iter__", _, _ => return iterU
  | "uname_result.__len__", _, _ => return lenU
  | "uname_result.__reduce__", _, _ => return reduceU
  | "uname_result.__getitem__", [k], _ => return itemU k
  | "uname_result._make", [v], _ => return makeU 60 v
  | "uname", _, _ => return uname 60
  | "_sys_version", _, [v] => return sysVersion v
  | "platform", _, [a, t] => return platformM a t
  | "_parse_os_release", [l], _ => return parseRelease 60 l
  | "freedesktop_os_release", _, _ => return osRelease
  | "_parse_args", [a], _ => return parseArgs a
  | "_main", _, [a] => return mainP a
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
