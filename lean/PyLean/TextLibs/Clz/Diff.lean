import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_colorizemod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/_colorize.py; `x i` is the i-th argument that may be left out. -/
def kopClz (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "CZ." then throw s else
  match (s.drop 3).toString, args with
  | "init", [o] => go (clzInit o)
  | "copy", [o, k] => go (clzCopy o (ctpNames k))
  | "plain", [c] => go (clzPlain c)
  | "get", [o, k] => go (clzGet (o, k))
  | "len", [o] => go (clzLen o)
  | "iter", [o] => go (clzIter o)
  | "theme", [o] => go (clzTheme o ((List.range 14).map x))
  | "bare", [c] => go (clzBare c)
  | "colors", [] => go (clzColors (x 0) (x 1))
  | "decolor", [v] => go (clzDecolor id v)
  | "can", [on] => go (clzCan on (x 0))
  | "pick", [t] => go (clzPick t ⟨x 0, x 1, x 2⟩)
  | "take", [t] => go (clzTake t)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
