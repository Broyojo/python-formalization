import PyLean.TextLibs.Ciq.Model
import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_interqueues.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/concurrent/interpreters/_queues.py; `x i` is the i-th argument that may be left out. -/
def kopCiq (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "CQ." then throw s else
  match (s.drop 3).toString, args with
  | "flag", [v] => go (ciqFlag v)
  | "back", [f] => go (ciqBack f)
  | "create", [] => go (ciqCreate ⟨x 0, x 1⟩)
  | "list", [] => go (ciqList ())
  | "new", [c, v] => go (ciqNew c v)
  | "del", [o] => go (ciqDel o)
  | "repr", [o] => go (ciqRepr o)
  | "hash", [o] => go (ciqHash o)
  | "reduce", [o] => go (ciqReduce o)
  | "set", [o, p] => go (ciqSet o p (x 0))
  | "id", [o] => go (ciqIdOf o)
  | "unbound", [o] => go (ciqUnbound o)
  | "size", [o] => go (ciqSize o)
  | "empty", [o] => go (ciqEmpty o)
  | "full", [o] => go (ciqFull o)
  | "count", [o] => go (ciqCount o)
  | "put", [o, v] => go (ciqPut o v ⟨x 0, x 1, x 2, x 3⟩)
  | "now", [o, v] => go (ciqPutNow o v (x 0))
  | "get", [o] => go (ciqGet o ⟨x 0, x 1, x 2⟩)
  | "take", [o] => go (ciqGetNow o)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
