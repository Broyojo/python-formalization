import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.FutMod.WaitersTape
import PyLean.CoreLibs.FutMod.FutureTape
import PyLean.CoreLibs.FutMod.ExecsTape
import PyLean.CoreLibs.FutMod.PoolTape

/-! `futmod.*` difftest cases, see difftest/corelibs_futures.py -/

namespace PyLean.CoreLibs.FutMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := waitersIn W fn l <|> futureIn W fn l <|> execsIn W fn l <|> poolIn W fn l
def handler : Handler := fun fn j => some (runWith (table sW) ("ba." ++ fn) j)
end PyLean.CoreLibs.FutMod
