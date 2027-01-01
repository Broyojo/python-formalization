import PyLean.TextLibs.Pty.Types
import PyLean.TextLibs.Cma.Diff

/-! Handler for the cases of difftest/textlibs_pathtypes.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/pathlib/types.py; `x i` is the i-th argument that may be left out. -/
def kopTypes (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let k : Names := match x 0 with | some v => [(cs "a", v)] | none => []
  if s = "ptyJoin" then return ← go (ptyJoin (args.headD .none, args.tail))
  if let some b := ptyBodies.find? fun b => "ptyConst " ++ b.1 == s then return ← go (ptyConst b.2 (args.headD .none, args.tail))
  match s, args with
  | "ptyExplode", [p, f] => go (ptyExplode (p, f))
  | "ptyThere", [p] => go (ptyThere p)
  | "ptyScan", [p] => go (ptyScan p)
  | "ptyConcat", [p, t] => go (ptyConcat (p, t))
  | "ptyAnchor", [o] => go (ptyAnchor o)
  | "ptyName", [o] => go (ptyName o)
  | "ptySuffix", [o] => go (ptySuffix o)
  | "ptySuffixes", [o] => go (ptySuffixes o)
  | "ptyStem", [o] => go (ptyStem o)
  | "ptyWithName", [o, n] => go (ptyWithName (o, n))
  | "ptyWithStem", [o, n] => go (ptyWithStem (o, n))
  | "ptyWithSuffix", [o, n] => go (ptyWithSuffix (o, n))
  | s, args => match s, args with
    | "ptyPartsOf", [o] => go (ptyPartsOf o)
    | "ptyDiv", [o, k] => go (ptyDiv (o, k))
    | "ptyRDiv", [o, k] => go (ptyRDiv (o, k))
    | "ptyParent", [o] => go (ptyParent o)
    | "ptyParents", [o] => go (ptyParents o)
    | "ptyRel", [o, p] => go (ptyRel ⟨o, p, x 0, cs "AnObject"⟩)
    | "ptyWithin", [o, p] => go (ptyWithin (o, p))
    | "ptyMatch", [o, p] => go (ptyMatch (o, p))
    | "ptyReadB", [o] => go (ptyReadB o)
    | "ptyReadT", [o] => go (ptyReadT ⟨o, x 0, x 1, x 2⟩)
    | "ptyGlob", [o, p] => go (ptyGlob ⟨o, p, x 0⟩)
    | "ptyWalk", [o] => go (ptyWalk ⟨o, x 0, x 1, x 2⟩)
    | "ptyCopy", [o, t] => go (ptyCopy ⟨o, t, k⟩)
    | "ptyCopyInto", [o, t] => go (ptyCopyInto ⟨o, t, k⟩)
    | "ptyWriteB", [o, d] => go (ptyWriteB (o, d))
    | "ptyWriteT", [o, d] => go (ptyWriteT ⟨o, d, x 0, x 1, x 2, cs "AnObject"⟩)
    | "ptyCopyFrom", [o, q] => go (ptyCopyFrom (o, q, x 0))
    | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
