import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqOpen

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqOpenIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "OpenerDirector.__init__" => odInit W (x.v 0)
  | "OpenerDirector.add_handler" => odAddHandler W fuel (x.v 0, x.v 1)
  | "OpenerDirector.close" => odClose W (x.v 0)
  | "OpenerDirector._call_chain" => odCallChain W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4)
  | "OpenerDirector.open" => odOpen W fuel (x.v 0, x.v 1, x.o 2, x.o 3)
  | "OpenerDirector._open" => odOpenInner W (x.v 0, x.v 1, x.o 2)
  | "OpenerDirector.error" => odError W (x.v 0, x.v 1, x.v 2)
  | "build_opener" => odBuild W fuel (x.v 0)
  | "BaseHandler.add_parent" => bhAddParent W (x.v 0, x.v 1)
  | "BaseHandler.close" => bhClose W (x.v 0)
  | "BaseHandler.__lt__" => bhLt W (x.v 0, x.v 1)
  | "HTTPErrorProcessor.http_response" => epResponse W (x.v 0, x.v 1, x.v 2)
  | "HTTPDefaultErrorHandler.http_error_default" => dhDefault W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | "HTTPRedirectHandler.redirect_request" => rhRequest W fuel (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5, x.v 6)
  | "HTTPRedirectHandler.http_error_302" => rhError302 W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | "_parse_proxy" => rqParseProxy W (x.v 0)
  | "ProxyHandler.__init__" => phInit W fuel (x.v 0, x.o 1)
  | "ProxyHandler.proxy_open" => phOpen W (x.v 0, x.v 1, x.v 2, x.v 3)
  | _ => none
end PyLean.CoreLibs.NetMod
