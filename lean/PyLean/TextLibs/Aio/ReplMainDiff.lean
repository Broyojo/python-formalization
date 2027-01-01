import PyLean.TextLibs.Aio.ReplMain
import PyLean.TextLibs.Aio.SslDiff

/-! Handler for the cases of difftest/textlibs_aiomain.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/asyncio/__main__.py -/
def kopRepl (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "armInit", [o, n, l] => go (rmInit (o, n, l))
  | "armCallback", [o, c, f] => go (rmCallback ⟨o, c, f⟩)
  | "armRun", [o, c] => go (rmRun (o, c))
  | "armThread", [o] => go (rmThread o)
  | "armBreak", [o] => go (rmBreak o)
  | _, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
