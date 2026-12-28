import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.RqCore

/-! Lib/urllib/request.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def rqCoreIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "urlopen" => rqUrlopen W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "install_opener" => rqInstall W (x.v 0)
  | "urlretrieve" => rqRetrieve W fuel (x.v 0, x.o 1, x.o 2, x.o 3)
  | "urlcleanup" => rqCleanup W fuel ()
  | "request_host" => rqHost W (x.v 0)
  | "Request.__init__" => rqInit W fuel (x.v 0, x.v 1, x.o 2, x.o 3, x.o 4, x.o 5, x.o 6)
  | "Request.full_url" => rqFullUrl W (x.v 0)
  | "Request.full_url=" => rqSetFullUrl W (x.v 0, x.v 1)
  | "Request.full_url$" => rqDelFullUrl W (x.v 0)
  | "Request.data" => rqData W (x.v 0)
  | "Request.data=" => rqSetData W (x.v 0, x.v 1)
  | "Request.data$" => rqDelData W (x.v 0)
  | "Request._parse" => rqParse W (x.v 0)
  | "Request.get_method" => rqMethod W (x.v 0)
  | "Request.get_full_url" => rqGetFullUrl W (x.v 0)
  | "Request.set_proxy" => rqSetProxy W (x.v 0, x.v 1, x.v 2)
  | "Request.has_proxy" => rqHasProxy W (x.v 0)
  | "Request.add_header" => rqAddHeader W (x.v 0, x.v 1, x.v 2)
  | "Request.add_unredirected_header" => rqAddUnredirected W (x.v 0, x.v 1, x.v 2)
  | "Request.has_header" => rqHasHeader W (x.v 0, x.v 1)
  | "Request.get_header" => rqGetHeader W (x.v 0, x.v 1, x.o 2)
  | "Request.remove_header" => rqRemoveHeader W (x.v 0, x.v 1)
  | "Request.header_items" => rqHeaderItems W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
