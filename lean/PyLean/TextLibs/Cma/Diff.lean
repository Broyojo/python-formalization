import PyLean.TextLibs.Cma.Main
import PyLean.TextLibs.Dbm.Diff

/-! Handler for the cases of difftest/textlibs_compileall.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/compileall.py; `x i` is the i-th argument that may be left out. -/
def kopCompile (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "cmaWalk", [d, m] => go (cmaWalk ⟨d, m, x 0⟩)
  | "cmaDirs", [n] => go (cmaDirs ⟨n, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12⟩)
  | "cmaFile", [n] => go (cmaOneFile ⟨n, none, x 0, x 1, x 2, x 3, x 4, x 5, none, x 6, x 7, x 8, x 9, x 10⟩)
  | "cmaPaths", [] => go (cmaPaths ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩)
  | "cmaMain", [] => go (cmaMain ())
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
