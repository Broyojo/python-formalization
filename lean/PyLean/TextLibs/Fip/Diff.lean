import PyLean.TextLibs.Fip.Model
import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_interpool.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/concurrent/futures/interpreter.py; `x i` is the i-th argument that may be left out. -/
def kopFip (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "IE." then throw s else
  match (s.drop 3).toString, args with
  | "call", [q, f, a, k] => go (fipCall ⟨q, f, a, ((pairsIn k).bind clzKw).getD []⟩)
  | "prepare", [c, i, l] => go (fipPrepare ⟨c, i, l⟩)
  | "create", [c, i, l] => go (do let d ← fipInit i l; let a ← fipCreate (c, d); let b ← fipCreate (c, d); return V.list [a, b])
  | "task", [_, f, a, k] => go (fipTask f a k)
  | "make", [o, d] => go (fipMake o d)
  | "del", [o] => go (fipDel o)
  | "start", [o] => go (fipStart o)
  | "end", [o] => go (fipEnd o)
  | "run", [o, l] => go (fipRun (o, l))
  | "context", [_, i, a] => go (fipContext i a)
  | "pool", [o] => go (fipPool o ⟨x 0, x 1, x 2, x 3⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
