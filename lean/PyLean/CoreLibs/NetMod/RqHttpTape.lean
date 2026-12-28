import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqHttp

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqHttpIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "AbstractHTTPHandler.__init__" => hhInit W (x.v 0, x.o 1)
  | "AbstractHTTPHandler.set_http_debuglevel" => hhSetDebug W (x.v 0, x.v 1)
  | "AbstractHTTPHandler._get_content_length" => hhLength W (x.v 0, x.v 1)
  | "AbstractHTTPHandler.do_request_" => hhRequest W fuel (x.v 0, x.v 1)
  | "AbstractHTTPHandler.do_open" => hhOpen W fuel (x.v 0, x.v 1, x.v 2, x.v 3)
  | "HTTPHandler.http_open" => hhHttpOpen W (x.v 0, x.v 1)
  | "HTTPSHandler.__init__" => hsInit W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "HTTPSHandler.https_open" => hsOpen W (x.v 0, x.v 1)
  | "HTTPCookieProcessor.__init__" => cpInit W (x.v 0, x.o 1)
  | "HTTPCookieProcessor.http_request" => cpRequest W (x.v 0, x.v 1)
  | "HTTPCookieProcessor.http_response" => cpResponse W (x.v 0, x.v 1, x.v 2)
  | "UnknownHandler.unknown_open" => uhOpen W (x.v 0, x.v 1)
  | "parse_keqv_list" => rqKeqv W fuel (x.v 0)
  | "parse_http_list" => rqHttpList W fuel (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
