import PyLean.TextLibs.Rlc.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_rlcomplete.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/rlcompleter.py; `x i` is the i-th argument that may be left out. -/
def kopRlc (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "RL." then throw s else
  match (s.drop 3).toString, args with
  | "init", [o] => go (rlcInit o (x 0))
  | "complete", [o, t, i, r] => go (rlcComplete ⟨o, t, i, r == .bool true⟩)
  | "post", [_, v, t] => go (rlcPost v t)
  | "global", [o, t] => go (rlcGlobal o t)
  | "attr", [o, t] => go (rlcAttr ⟨o, t, id, fun _ => cs "AnObject"⟩)
  | "long", [o, t] => go (rlcAttr ⟨o, t, id, fun _ => cs "AnObject" ++ List.replicate 100 233⟩)
  | "members", [c] => go (rlcMembers c)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
