import PyLean.TextLibs.Txp.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_textpadmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/curses/textpad.py; `x i` is the i-th argument that may be left out. -/
def kopTxp (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "TX." then throw s else
  match (s.drop 3).toString, args with
  | "frame", [q, a, b, c, d] => go (txpFrame ⟨q, a, b, c, d⟩)
  | "init", [o, q] => go (txpInit o q (x 0))
  | "max", [o] => go (txpMax o)
  | "decode", [o, c] => go (txpDecode o c)
  | "char", [o, l] => go (txpChar o ((itemsU l).getD []))
  | "cell", [o, l] => go (txpCell o ((itemsU l).getD []))
  | "shown", [o, c] => go (txpShown o c)
  | "key", [o, c] => go (txpKey o c)
  | "end", [o, c] => go (txpEnd (o, c))
  | "insert", [o, c] => go (txpInsert o c)
  | "command", [o, c] => go (txpCommand o c)
  | "gather", [o] => go (txpGather o)
  | "edit", [o] => go (txpEdit o (x 0))
  | "test", [c] => go (txpTest c)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
