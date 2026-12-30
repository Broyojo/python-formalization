import PyLean.TextLibs.Du.Model
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpdummy.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli Pr

/-- Lib/multiprocessing/dummy; `x i` is the i-th argument that may be left out. -/
def kopDummy (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "duInit", [a] => go (dummyInit ⟨a, x 0, x 1, x 2, x 3, x 4⟩)
  | "duStart", [a] => go (dummyStart a)
  | "duExit", [a] => go (dummyExit a)
  | "duKids", [] => go (liveKids ())
  | "duFreeze", [] => go (passes ())
  | "duShutdown", [] => go (passes ())
  | "duSpace", [a, k] => go (spaceInit (a, names' k))
  | "duSpaceRepr", [a] => go (spaceRepr a)
  | "duArray", [a, b] => go (arrayNew (a, b, x 0))
  | "duValue", [a, b, c] => go (valueInit (a, b, c, x 0))
  | "duValueGet", [a] => go (ownField "_value" a)
  | "duValueSet", [a, b] => go (valueSet (a, b))
  | "duValueRepr", [a] => go (valueRepr a)
  | "duManager", [] => go (theManager ())
  | "duPool", [] => go (threadPool (x 0, x 1, x 2))
  | "duListener", [a] => go (listInit (a, x 0, x 1, x 2))
  | "duAccept", [a] => go (acceptD a)
  | "duListClose", [a] => go (listClose a)
  | "duAddress", [a] => go (ownField "_backlog_queue" a)
  | "duListEnter", [a] => go (itself a)
  | "duConnEnter", [a] => go (itself a)
  | "duListLeave", [a, b, c, d] => go (leaves (a, b, c, d))
  | "duConnLeave", [a, b, c, d] => go (leaves (a, b, c, d))
  | "duClient", [a] => go (clientD a)
  | "duPipe", [] => go (pipeD (x 0))
  | "duConn", [a, b, c] => go (connInit (a, b, c))
  | "duPoll", [a] => go (pollD (a, x 0))
  | "duConnClose", [a] => go (mainClose a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du
