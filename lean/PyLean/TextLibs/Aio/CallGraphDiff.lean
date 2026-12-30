import PyLean.TextLibs.Aio.CallGraph
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiograph.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/graph.py; `x i` is the i-th argument that may be left out. -/
def kopGraph (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 6000 w s : Except String (M V))
  match s, args with
  | "agrBuild", [f] => go (builtG (f, x 0))
  | "agrCapture", [] => go (captured ⟨x 0, x 1, x 2⟩)
  | "agrFormat", [] => go (formatted ⟨x 0, x 1, x 2⟩)
  | "agrPrint", [] => go (printed (⟨x 0, x 1, x 2⟩, x 3))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
