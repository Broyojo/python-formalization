import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.ThreadMod.LocksTape
import PyLean.CoreLibs.ThreadMod.SyncTape
import PyLean.CoreLibs.ThreadMod.ItersTape
import PyLean.CoreLibs.ThreadMod.ThreadsTape
import PyLean.CoreLibs.ThreadMod.WholeTape

/-! `threadmod.*` difftest cases, see difftest/corelibs_threading.py -/

namespace PyLean.CoreLibs.ThreadMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := locksIn W fn l <|> syncIn W fn l <|> itersIn W fn l <|> threadsIn W fn l <|> wholeIn W fn l
def handler : Handler := fun fn j => some (runWith (table sW) ("th." ++ fn) j)
end PyLean.CoreLibs.ThreadMod
