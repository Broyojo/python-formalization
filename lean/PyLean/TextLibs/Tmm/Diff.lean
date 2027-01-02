import PyLean.TextLibs.Tmm.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of main() in difftest/textlibs_timeitmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/timeit.py, main() and its callback; `x i` is the i-th argument that may be left out. -/
def kopTmm (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "TM.main", [] => go (tmmMain (sixth o 0) (sixth o 1))
  | "TM.say", [h, r, .int v, .int n, x] => match fltOf x with | some x => go (tmmSay ⟨h, r, tmmPrec v⟩ n x) | none => throw s
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
