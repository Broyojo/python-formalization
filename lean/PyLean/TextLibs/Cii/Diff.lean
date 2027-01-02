import PyLean.TextLibs.Cii.Model
import PyLean.TextLibs.Clz.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_interps.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/concurrent/interpreters/__init__.py; `x i` is the i-th argument that may be left out. -/
def kopCii (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let kw := fun k => ((pairsIn k).bind clzKw).getD []
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "CN." then throw s else
  match (s.drop 3).toString, args with
  | "fail", [o, e] => go (ciiFail o e)
  | "str", [o] => go (ciiStr o)
  | "create", [] => go (ciiCreate ())
  | "list", [] => go (ciiList ())
  | "now", [] => go (ciiNow ())
  | "main", [] => go (ciiMain ())
  | "new", [c, i] => go (ciiNew ⟨c, i, x 0, x 1⟩)
  | "repr", [o] => go (ciiRepr o)
  | "hash", [o] => go (ciiHash o)
  | "del", [o] => go (ciiDel o)
  | "reduce", [o] => go (ciiReduce o)
  | "decref", [o] => go (ciiDecref o ⟨(x 0).map fun | .meth n => String.ofList (n.map Char.ofNat) | _ => "", x 1⟩)
  | "id", [o] => go (ciiIdOf o)
  | "word", [o] => go (ciiWord o)
  | "runs", [o] => go (ciiRuns o)
  | "close", [o] => go (ciiClose o)
  | "prepare", [o, k] => go (ciiPrepare o (x 0) (kw k))
  | "exec", [o, c] => go (ciiExec o c)
  | "callee", [o, f, a, k] => go (ciiCallee o (f, a, k))
  | "call", [o, f, a, k] => go (ciiCall ⟨o, f, a.members.getD [], kw k⟩)
  | "thread", [o, f, a, k] => go (ciiThread ⟨o, f, a.members.getD [], kw k⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
