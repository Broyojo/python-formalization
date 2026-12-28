import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.UrlErr

/-! Lib/urllib/error.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def urlErrIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "URLError.__init__" => urlErrorInit W (x.v 0, x.v 1, x.o 2)
  | "URLError.__str__" => urlErrorStr W (x.v 0)
  | "HTTPError.__init__" => httpErrorInit W (x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, x.v 5)
  | "HTTPError.__str__" => httpErrorStr W (x.v 0)
  | "HTTPError.__repr__" => httpErrorRepr W (x.v 0)
  | "HTTPError.reason" => httpErrorReason W (x.v 0)
  | "HTTPError.headers" => httpErrorHeaders W (x.v 0)
  | "HTTPError.headers=" => httpErrorSetHeaders W (x.v 0, x.v 1)
  | "ContentTooShortError.__init__" => tooShortInit W (x.v 0, x.v 1, x.v 2)
  | _ => none
end PyLean.CoreLibs.NetMod
