import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.SockServMod.ServersTape
import PyLean.CoreLibs.SockServMod.MixinsTape

/-! `sockserv.*` difftest cases, see difftest/corelibs_socketserver.py -/

namespace PyLean.CoreLibs.SockServMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := let fn := (fn.drop 3).toString; serversIn W fn l <|> mixinsIn W fn l
def handler : Handler := fun fn j => some (runWith (table sW) ("sv." ++ fn) j)
end PyLean.CoreLibs.SockServMod
