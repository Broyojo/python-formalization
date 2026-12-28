import PyLean.CoreLibs.NetMod.Tape0
import PyLean.CoreLibs.NetMod.UrlResp

/-! Lib/urllib/response.py, CPython 3.15.2: the functions by their names, for the difftest -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

def urlRespIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "addbase.__init__" => addbaseInit W (x.v 0, x.v 1)
  | "addbase.__repr__" => addbaseRepr W (x.v 0)
  | "addbase.__enter__" => addbaseEnter W (x.v 0)
  | "addbase.__exit__" => addbaseExit W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "addclosehook.__init__" => addclosehookInit W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "addclosehook.close" => addclosehookClose W (x.v 0)
  | "addinfo.__init__" => addinfoInit W (x.v 0, x.v 1, x.v 2)
  | "addinfo.info" => addinfoInfo W (x.v 0)
  | "addinfourl.__init__" => addinfourlInit W (x.v 0, x.v 1, x.v 2, x.v 3, x.o 4)
  | "addinfourl.status" => addinfourlStatus W (x.v 0)
  | "addinfourl.getcode" => addinfourlGetcode W (x.v 0)
  | "addinfourl.geturl" => addinfourlGeturl W (x.v 0)
  | _ => none
end PyLean.CoreLibs.NetMod
