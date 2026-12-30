import PyLean.TextLibs.Aio.Small
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiosmall.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- The small modules of Lib/asyncio; `x i` is the i-th argument that may be left out. -/
def kopSmall (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "afhSource", [f] => go (fnSource f)
  | "afhCb", [f, a] => go (cbSource (f, a, x 0))
  | "afhArgs", [a, k] => go (fmtArgs (a, k, x 0))
  | "afhShown", [f, a, k] => go (cbShown ⟨f, a, k, x 0, x 1⟩)
  | "afhStack", [] => go (extractStack (x 0, x 1))
  | "amxLoop", [a] => go (mixLoop a)
  | "athTo", [f, a, k, .bool b] => match a.members, (pairsIn k).bind textKeys with | some a, some k => go (toThreadC (⟨f, a, k⟩, b)) | _, _ => throw s
  | "acoDebug", [] => go (debugMode ())
  | "acoOld", [f] => go (oldIsCoro f)
  | "acoFn", [f] => go (isCoroFn f)
  | "acoIs", [f] => go (isCoro f)
  | "acoName", [f] => go (coName f)
  | "acoRuns", [f] => go (coRuns f)
  | "acoShown", [f] => go (coShown f)
  | "aexInc", [a, b, c] => go (incInit (a, b, c))
  | "aexIncR", [a] => go (incReduce a)
  | "aexLim", [a, b, c] => go (limInit (a, b, c))
  | "aexLimR", [a] => go (limReduce a)
  | "abfIs", [a] => go (isFuture a)
  | "abfCbs", [a] => go (cbsShown a)
  | "abfInfo", [a] => go (futInfo a)
  | "abfRepr", [a, .bool b] => go (shownObj "_future_repr_info" (a, b))
  | "abtInfo", [a] => go (taskInfo a)
  | "abtRepr", [a, .bool b] => go (shownObj "_task_repr_info" (a, b))
  | "abtStack", [a, b] => go (taskStack (a, b))
  | "abtPrint", [a, b, c] => go (taskPrint ⟨a, b, c⟩)
  | "aprMute", .str n :: a :: k :: _ =>
    match muteTable.find? (fun f => cs f.name = n), a.members, (pairsIn k).bind textKeys with
    | some f, some a, some k => if h : f.takes a k = true then go (mute f ⟨a, k, false, h⟩) else throw s!"{s}: arguments"
    | _, _, _ => throw s
  | "aprFeed", [a, b] => go (feedProto (a, b))
  | "ainAttr", [a] => go (modAttr a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
