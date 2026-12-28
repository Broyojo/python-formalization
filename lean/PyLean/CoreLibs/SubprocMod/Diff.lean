import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.SubprocMod.RunTape
import PyLean.CoreLibs.SubprocMod.FlagsTape
import PyLean.CoreLibs.SubprocMod.PopenTape
import PyLean.CoreLibs.SubprocMod.PosixTape
import PyLean.CoreLibs.SubprocMod.StartTape
import PyLean.CoreLibs.SubprocMod.ExecDiff

/-! `subproc.*` difftest cases, see difftest/corelibs_subprocess.py -/

namespace PyLean.CoreLibs.SubprocMod

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def table (W : World St V) (fn : String) (l : List V) : Option (M St V V) := let fn := (fn.drop 3).toString; runIn W fn l <|> flagsIn W fn l <|> popenIn W fn l <|> posixIn W fn l <|> startIn W fn l
def handler : Handler := fun fn j => if fn == "exec" then some (Exec.run j) else some (runWith (table pW) ("sp." ++ fn) j)
end PyLean.CoreLibs.SubprocMod
