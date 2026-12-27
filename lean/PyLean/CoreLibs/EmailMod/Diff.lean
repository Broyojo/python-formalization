import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.EmailMod.PolicyTape
import PyLean.CoreLibs.EmailMod.MsgTape
import PyLean.CoreLibs.EmailMod.FeedTape
import PyLean.CoreLibs.EmailMod.GenTape

/-! `emailmod.*` difftest cases, see difftest/corelibs_email.py -/

namespace PyLean.CoreLibs.EmailMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := policyIn W fn l <|> msgIn W fn l <|> feedIn W fn l <|> genIn W fn l
/-- `runWith` takes three characters off the name. -/
def handler : Handler := fun fn j => some (runWith (table eW) ("em." ++ fn) j)
end PyLean.CoreLibs.EmailMod
