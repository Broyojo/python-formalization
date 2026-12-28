import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqAuth

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqAuthIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "HTTPPasswordMgr.__init__" => pmInit W (x.v 0)
  | "HTTPPasswordMgr.add_password" => pmAdd W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "HTTPPasswordMgr.find_user_password" => pmFind W fuel (x.v 0, x.v 1, x.v 2)
  | "HTTPPasswordMgr.reduce_uri" => pmReduce W (x.v 0, x.v 1, x.o 2)
  | "HTTPPasswordMgr._reduce_uri_with_scheme" => pmReduceScheme W (x.v 0, x.v 1, x.o 2)
  | "HTTPPasswordMgr._is_suburi_with_scheme" => pmIsSubScheme W (x.v 0, x.v 1, x.v 2)
  | "HTTPPasswordMgr.is_suburi" => pmIsSub W (x.v 0, x.v 1, x.v 2)
  | "HTTPPasswordMgrWithDefaultRealm.find_user_password" => pdFind W (x.v 0, x.v 1, x.v 2)
  | "HTTPPasswordMgrWithPriorAuth.__init__" => ppInit W (x.v 0)
  | "HTTPPasswordMgrWithPriorAuth.add_password" => ppAdd W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.o 5)
  | "HTTPPasswordMgrWithPriorAuth.update_authenticated" => ppUpdate W fuel (x.v 0, x.v 1, x.o 2)
  | "HTTPPasswordMgrWithPriorAuth.is_authenticated" => ppIs W fuel (x.v 0, x.v 1)
  | "AbstractBasicAuthHandler.__init__" => baInit W (x.v 0, x.o 1)
  | "AbstractBasicAuthHandler._parse_realm" => baParseRealm W fuel (x.v 0, x.v 1)
  | "AbstractBasicAuthHandler.http_error_auth_reqed" => baReqed W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "AbstractBasicAuthHandler.retry_http_basic_auth" => baRetry W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "AbstractBasicAuthHandler.http_request" => baRequest W (x.v 0, x.v 1)
  | "AbstractBasicAuthHandler.http_response" => baResponse W (x.v 0, x.v 1, x.v 2)
  | "HTTPBasicAuthHandler.http_error_401" => hbError W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | "ProxyBasicAuthHandler.http_error_407" => pbError W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | _ => none
end PyLean.CoreLibs.NetMod
