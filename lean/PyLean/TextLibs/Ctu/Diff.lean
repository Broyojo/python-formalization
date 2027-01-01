import PyLean.TextLibs.Ctu.Util
import PyLean.TextLibs.Pty.Diff

/-! Handler for the cases of difftest/textlibs_ctypesutil.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/ctypes/util.py -/
def kopUtil (_j : Json) (s : String) (args : List V) : Except String (M V) := do
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "ctuElf", [n] => go (ctuElf n)
  | "ctuGcc", [n] => go (ctuGcc n)
  | "ctuSoname", [f] => go (ctuSoname f)
  | "ctuConf", [n] => go (ctuConf n)
  | "ctuLd", [n] => go (ctuLd n)
  | "ctuFind", [n] => go (ctuFind n)
  | "ctuTest", [.bool b] => go (ctuTest b)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
