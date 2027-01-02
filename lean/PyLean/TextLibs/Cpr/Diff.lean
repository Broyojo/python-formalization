import PyLean.TextLibs.Cpr.Model
import PyLean.TextLibs.Cod.Diff

/-! Handler for the cases of difftest/textlibs_copyregmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/copyreg.py; `x i` is the i-th argument that may be left out. -/
def kopCpr (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "G." then throw s else
  match (s.drop 2).toString, args with
  | "pickle", [t, f] => go (cprPickle ⟨t, f, x 0⟩)
  | "cons", [f] => go (cprCons f)
  | "complex", [c] => go (cprComplex c)
  | "union", [c] => go (cprUnion c)
  | "super", [c] => go (cprSuper c)
  | "rebuild", [c, b, s] => go (cprRebuild (c, b, s))
  | "reduce", [o, p] => go (cprReduce (o, p))
  | "newobj", c :: l => go (cprNew c l)
  | "newobjEx", [c, a, k] => go (cprNewEx c a k)
  | "slots", [c] => go (cprSlotNames c)
  | "add", [m, n, c] => go (cprAdd (m, n, c))
  | "remove", [m, n, c] => go (cprRemove (m, n, c))
  | "clear", [] => go (cprClear ())
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
