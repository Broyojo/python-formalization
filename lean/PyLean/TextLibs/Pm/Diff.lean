import PyLean.TextLibs.Sx.Diff
import PyLean.TextLibs.Pm.Names
import PyLean.TextLibs.Pm.Sysv
import PyLean.TextLibs.Pm.Web2

/-! `pm.` difftest cases, see difftest/textlibs_platform.py and difftest/textlibs_webbrowser.py; as Sx/Diff.lean. The op is the name of the function in Lib/platform.py. -/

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
  | "_follow_symlinks", [p], _ => return follow 2000 p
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
  | "ios_ver", _, [a, b, c, d] => return iosVer 2000 a b c d
  | "android_ver", _, [a, b, c, d, e, f] => return androidVer a b c d e f
  | "_platform", l, _ => return platformOf l
  | "_get_machine_win32", _, _ => return machine32 2000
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
  | "uname_result._make", [v], _ => return makeU 2000 v
  | "uname", _, _ => return uname 2000
  | "_sys_version", _, [v] => return sysVersion v
  | "platform", _, [a, t] => return platformM a t
  | "_parse_os_release", [l], _ => return parseRelease 2000 l
  | "freedesktop_os_release", _, _ => return osRelease
  | "_parse_args", [a], _ => return parseArgs a
  | "_main", _, [a] => return mainP a
  | "python_implementation", _, _ => return partOf 0
  | "python_version", _, _ => return partOf 1
  | "python_branch", _, _ => return partOf 2
  | "python_revision", _, _ => return partOf 3
  | "python_compiler", _, _ => return partOf 6
  | "web.register", [n, k], [i, p] => return Wb.register n k i p
  | "web.get", _, [u] => return Wb.getB 2000 u
  | "web.open", [u], [n, a] => return Wb.openB 2000 u n a
  | "web.open_new", [u], _ => return Wb.openNew u
  | "web.open_new_tab", [u], _ => return Wb.openTab u
  | "web._synthesize", [b], [p] => return Wb.synthesize b p
  | "web.BaseBrowser.__init__", _, [n] => return Wb.baseInit n
  | "web.BaseBrowser.open", [u], [n, a] => return Wb.baseOpen u n a
  | "web.BaseBrowser.open_new", [u], _ => return Wb.baseNew u
  | "web.BaseBrowser.open_new_tab", [u], _ => return Wb.baseTab u
  | "web.BaseBrowser._check_url", [u], _ => return Wb.checkUrl u
  | "web.GenericBrowser.__init__", [n], _ => return Wb.genericInit n
  | "web.GenericBrowser.open", [u], [n, a] => return Wb.genericOpen 2000 u n a
  | "web.BackgroundBrowser.open", [u], [n, a] => return Wb.backgroundOpen 2000 u n a
  | "web.UnixBrowser._invoke", [a, r, b], [u] => return Wb.invoke a r b u
  | "web.UnixBrowser.open", [u], [n, a] => return Wb.unixOpen 2000 u n a
  | "web.Konqueror.open", [u], [n, a] => return Wb.konqOpen u n a
  | "web.register_X_browsers", _, _ => return Wb.xBrowsers
  | "web.register_standard_browsers", _, _ => return Wb.standard
  | "web.WindowsDefault.open", [u], [n, a] => return Wb.windowsOpen u n a
  | "web._macos_default_browser_bundle_id", _, _ => return Wb.bundleId 2000
  | "web.MacOS.open", [u], [n, a] => return Wb.macOpen u n a
  | "web.MacOSXOSAScript.__init__", _, [n] => return Wb.osaInit n
  | "web.MacOSXOSAScript.open", [u], [n, a] => return Wb.osaOpen u n a
  | "web.IOSBrowser.open", [u], [n, a] => return Wb.iosOpen u n a
  | "web.parse_args", [a], _ => return Wb.parseW a
  | "web.main", _, [a] => return Wb.mainW a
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
