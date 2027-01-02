import PyLean.TextLibs.Pos.Model
import PyLean.TextLibs.Cpr.Diff

/-! Handler for the cases of difftest/textlibs_pathos.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/pathlib/_os.py; `x i` is the i-th argument that may be left out. -/
def kopPos (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "PO." then throw s else
  match (s.drop 3).toString, args with
  | "block", [d] => go (posBlock d)
  | "clone", [a, b] => go (posClone (a, b))
  | "range", [a, b] => go (posRange (a, b))
  | "send", [a, b] => go (posSend (a, b))
  | "copy", [a, b, .bool c, .bool m, .bool r, .bool s] => go (posCopy ⟨c, m, r, s⟩ (a, b))
  | "reader", [o] => go (posReader o)
  | "writer", [o, m] => go (posWriter (o, m))
  | "updater", [o, m] => go (posUpdater (o, m))
  | "path", [o] => go (posPath o)
  | "open", [o] => go (posOpen ⟨o, x 0, x 1, x 2, x 3, x 4⟩)
  | "distinct", [a, b] => go (posDistinct (a, b))
  | "different", [a, b] => go (posDifferent (a, b))
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
