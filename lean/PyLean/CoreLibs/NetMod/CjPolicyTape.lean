import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjPolicy

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjPolicyIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "DefaultCookiePolicy.__init__" => dpInit W (x.v 0, x.o 1, x.o 2, x.o 3, x.o 4, x.o 5, x.o 6, x.o 7, x.o 8, x.o 9, x.o 10, x.o 11, x.o 12, x.o 13)
  | "DefaultCookiePolicy.blocked_domains" => dpBlocked W (x.v 0)
  | "DefaultCookiePolicy.set_blocked_domains" => dpSetBlocked W (x.v 0, x.v 1)
  | "DefaultCookiePolicy.is_blocked" => dpIsBlocked W fuel (x.v 0, x.v 1)
  | "DefaultCookiePolicy.allowed_domains" => dpAllowed W (x.v 0)
  | "DefaultCookiePolicy.set_allowed_domains" => dpSetAllowed W (x.v 0, x.v 1)
  | "DefaultCookiePolicy.is_not_allowed" => dpIsNotAllowed W fuel (x.v 0, x.v 1)
  | "DefaultCookiePolicy.set_ok" => dpSetOk W fuel (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_version" => dpSetOkVersion W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_verifiability" => dpSetOkVerif W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_name" => dpSetOkName W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_path" => dpSetOkPath W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_domain" => dpSetOkDomain W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.set_ok_port" => dpSetOkPort W fuel (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok" => dpReturnOk W fuel (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_version" => dpReturnOkVersion W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_verifiability" => dpReturnOkVerif W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_secure" => dpReturnOkSecure W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_expires" => dpReturnOkExpires W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_port" => dpReturnOkPort W fuel (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.return_ok_domain" => dpReturnOkDomain W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.domain_return_ok" => dpDomainReturnOk W (x.v 0, x.v 1, x.v 2)
  | "DefaultCookiePolicy.path_return_ok" => dpPathReturnOk W (x.v 0, x.v 1, x.v 2)
  | _ => none
end PyLean.CoreLibs.NetMod
