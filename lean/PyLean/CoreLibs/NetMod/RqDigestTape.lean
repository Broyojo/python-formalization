import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqDigest

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqDigestIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "AbstractDigestAuthHandler.__init__" => daInit W (x.v 0, x.o 1)
  | "AbstractDigestAuthHandler.reset_retry_count" => daReset W (x.v 0)
  | "AbstractDigestAuthHandler.http_error_auth_reqed" => daReqed W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "AbstractDigestAuthHandler.retry_http_digest_auth" => daRetry W (x.v 0, x.v 1, x.v 2)
  | "AbstractDigestAuthHandler.get_cnonce" => daCnonce W (x.v 0, x.v 1)
  | "AbstractDigestAuthHandler.get_authorization" => daAuthorization W (x.v 0, x.v 1, x.v 2)
  | "AbstractDigestAuthHandler.get_algorithm_impls" => daImpls W (x.v 0, x.v 1)
  | "AbstractDigestAuthHandler.get_entity_digest" => daEntity W (x.v 0, x.v 1, x.v 2)
  | "HTTPDigestAuthHandler.http_error_401" => hdError W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | "ProxyDigestAuthHandler.http_error_407" => pdError W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | _ => none
end PyLean.CoreLibs.NetMod
