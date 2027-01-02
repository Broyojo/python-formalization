import PyLean.TextLibs.Ptm.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_ptymod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/pty.py; `x i` is the i-th argument that may be left out. -/
def kopPtm (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "PT." then throw s else
  match (s.drop 3).toString, args with
  | "open", [] => go (ptmOpen ())
  | "find", [] => go (ptmFind ())
  | "fork", [] => go (ptmFork ())
  | "read", [d] => go (ptmRead d)
  | "copy", [d] => go (ptmCopy ⟨d, x 0, x 1⟩)
  | "spawn", [a] => go (ptmSpawn ⟨a, x 0, x 1⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
