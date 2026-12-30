import PyLean.TextLibs.Aio.Runners
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aioscopes.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/timeouts.py, taskgroups.py and runners.py; `x i` is the i-th argument that may be left out. -/
def kopScopes (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "atmInit", [a, b] => go (tmInit (a, b))
  | "atmWhen", [a] => go (readOf "_when" a)
  | "atmMove", [a, b] => go (tmMove (a, b))
  | "atmExpired", [a] => go (tmExpired a)
  | "atmRepr", [a] => go (tmRepr a)
  | "atmEnter", [a, .bool b] => go (tmEnterC (a, b))
  | "atmExit", [a, b, c, d, .bool e] => go (tmExitC (⟨a, b, c, d⟩, e))
  | "atmFire", [a] => go (tmFire a)
  | "atmChain", [a] => go (tmChain a)
  | "atmAfter", [a] => go (tmAfter a)
  | "atmAt", [a] => go (tmAt a)
  | "atgInit", [a] => go (tgInit a)
  | "atgRepr", [a] => go (tgRepr a)
  | "atgEnter", [a, .bool b] => go (tgEnterC (a, b))
  | "atgLeave", [a, b, c, d, .bool e] => go (tgLeaveC (⟨a, b, c, d⟩, e))
  | "atgExit", [a, b, c, .bool e] => go (tgExitC (⟨a, b, c, .none⟩, e))
  | "atgCreate", [a, b, k] => match (pairsIn k).bind textKeys with | some k => go (tgCreate ⟨a, b, k⟩) | none => throw s
  | "atgIsBase", [a, b] => go (tgIsBase (a, b))
  | "atgStop", [a] => go (tgStop a)
  | "atgDone", [a, b] => go (tgDone (a, b))
  | "atgCancel", [a] => go (tgCancel a)
  | "arnInit", [a] => go (rnInit (a, x 0, x 1))
  | "arnEnter", [a] => go (rnEnter a)
  | "arnExit", [a, b, c, d] => go (rnExit ⟨a, b, c, d⟩)
  | "arnClose", [a] => go (rnClose a)
  | "arnLoop", [a] => go (rnLoop a)
  | "arnRun", [a, b] => go (rnRun ⟨a, b, x 0⟩)
  | "arnLazy", [a] => go (rnLazy a)
  | "arnSigint", [a, b, c, d] => go (rnSigint ⟨a, b, c, d⟩)
  | "arnLambda", [] => go (lamNone ())
  | "arnWrap", [a, .bool b] => go (wrapAw (a, b))
  | "arnMain", [a] => go (runMain (a, x 0, x 1))
  | "arnCancelAll", [a] => go (cancelAll a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
