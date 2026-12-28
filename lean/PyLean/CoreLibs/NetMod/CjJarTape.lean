import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.CjJar

/-! Lib/http/cookiejar.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def cjJarIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "deepvalues" => deepvalues W fuel (x.v 0)
  | "CookieJar.__init__" => jarInit W (x.v 0, x.o 1)
  | "CookieJar.set_policy" => jarSetPolicy W (x.v 0, x.v 1)
  | "CookieJar._cookies_for_domain" => jarForDomain W fuel (x.v 0, x.v 1, x.v 2)
  | "CookieJar._cookies_for_request" => jarForRequest W fuel (x.v 0, x.v 1)
  | "CookieJar._cookie_attrs" => jarCookieAttrs W fuel (x.v 0, x.v 1)
  | "CookieJar.add_cookie_header" => jarAddHeader W fuel (x.v 0, x.v 1)
  | "CookieJar._normalized_cookie_tuples" => jarNormalized W fuel (x.v 0, x.v 1)
  | "CookieJar._cookie_from_cookie_tuple" => jarFromTuple W (x.v 0, x.v 1, x.v 2)
  | "CookieJar._cookies_from_attrs_set" => jarFromAttrs W fuel (x.v 0, x.v 1, x.v 2)
  | "CookieJar._process_rfc2109_cookies" => jarRfc2109 W fuel (x.v 0, x.v 1)
  | "CookieJar.make_cookies" => jarMake W fuel (x.v 0, x.v 1, x.v 2)
  | "CookieJar.set_cookie_if_ok" => jarSetIfOk W (x.v 0, x.v 1, x.v 2)
  | "CookieJar.set_cookie" => jarSet W (x.v 0, x.v 1)
  | "CookieJar.extract_cookies" => jarExtract W fuel (x.v 0, x.v 1, x.v 2)
  | "CookieJar.clear" => jarClear W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "CookieJar.clear_session_cookies" => jarClearSession W fuel (x.v 0)
  | "CookieJar.clear_expired_cookies" => jarClearExpired W fuel (x.v 0)
  | "CookieJar.__iter__" => jarIter W (x.v 0)
  | "CookieJar.__len__" => jarLen W fuel (x.v 0)
  | "CookieJar.__repr__" => jarRepr W fuel (x.v 0)
  | "CookieJar.__str__" => jarStr W fuel (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
