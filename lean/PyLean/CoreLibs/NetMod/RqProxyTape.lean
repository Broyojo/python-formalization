import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqProxy

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqProxyIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "getproxies_environment" => pxEnv W fuel ()
  | "proxy_bypass_environment" => pxBypassEnv W fuel (x.v 0, x.o 1)
  | "_proxy_bypass_winreg_override" => pxWinreg W fuel (x.v 0, x.v 1)
  | "proxy_bypass_macosx_sysconf" => pxBypassMac W (x.v 0)
  | "getproxies_macosx_sysconf" => pxMac W ()
  | "proxy_bypass" => pxBypass W (x.v 0)
  | "getproxies" => pxGet W ()
  | _ => none
end PyLean.CoreLibs.NetMod
