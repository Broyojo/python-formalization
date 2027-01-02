import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Hsl.Diff

/-! Handler for the cases of difftest/textlibs_localmod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/_threading_local.py -/
def kopLcl (_j : Json) (s : String) (args : List V) : Except String (M V) := do
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let l := fun v : V => v.members.getD []
  match s, args with
  | "LO.init", [o] => go (lclInit o)
  | "LO.get", [o] => go (lclGet o)
  | "LO.gone", [r, k] => go (lclLocalGone (r, k))
  | "LO.ended", [r, i] => go (lclThreadGone (r, i))
  | "LO.create", [o] => go (lclCreate o)
  | "LO.later", [o, .bool b] => go (lclLater (o, b))
  | "LO.patch", [o, a] => go (lclWith o "body" (l a))
  | "LO.new", [c, a, k] => go (lclNew ⟨c, l a, ctpNames k⟩)
  | "LO.read", [o, n] => go (lclRead (o, n))
  | "LO.write", [o, n, v] => go (lclWrite (o, n, v))
  | "LO.delete", [o, n] => go (lclDelete (o, n))
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
