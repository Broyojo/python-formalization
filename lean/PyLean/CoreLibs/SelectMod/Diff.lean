import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.SelectMod.MapsTape
import PyLean.CoreLibs.SelectMod.PollsTape

/-! `selectmod.*` difftest cases, see difftest/corelibs_selectors.py -/

namespace PyLean.CoreLibs.SelectMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := let fn := (fn.drop 3).toString; mapsIn W fn l <|> pollsIn W fn l
def handler : Handler := fun fn j => some (runWith (table sW) ("se." ++ fn) j)
end PyLean.CoreLibs.SelectMod
