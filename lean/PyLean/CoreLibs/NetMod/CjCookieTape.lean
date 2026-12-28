import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjCookie

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjCookieIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Cookie.__init__" => cookieInit W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6, x.v 7, x.v 8, x.v 9, x.v 10, x.v 11, x.v 12, x.v 13, x.v 14, x.v 15, x.v 16, x.o 17)
  | "Cookie.has_nonstandard_attr" => cookieHas W (x.v 0, x.v 1)
  | "Cookie.get_nonstandard_attr" => cookieGet W (x.v 0, x.v 1, x.o 2)
  | "Cookie.set_nonstandard_attr" => cookieSet W (x.v 0, x.v 1, x.v 2)
  | "Cookie.is_expired" => cookieIsExpired W (x.v 0, x.o 1)
  | "Cookie.__str__" => cookieStr W (x.v 0)
  | "Cookie.__repr__" => cookieRepr W fuel (x.v 0)
  | "CookiePolicy.set_ok" => policySetOk W (x.v 0, x.v 1, x.v 2)
  | "CookiePolicy.return_ok" => policyReturnOk W (x.v 0, x.v 1, x.v 2)
  | "CookiePolicy.domain_return_ok" => policyDomainReturnOk W (x.v 0, x.v 1, x.v 2)
  | "CookiePolicy.path_return_ok" => policyPathReturnOk W (x.v 0, x.v 1, x.v 2)
  | _ => none
end PyLean.CoreLibs.NetMod
