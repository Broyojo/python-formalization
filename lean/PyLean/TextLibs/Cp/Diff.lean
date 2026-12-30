import PyLean.TextLibs.Cp.Executor
import PyLean.TextLibs.Cn.Diff
import PyLean.TextLibs.Cs.Diff

/-! Handler for the cases of difftest/textlibs_cpprocess.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/concurrent/futures/process.py; `x i` is the i-th argument that may be left out. Far more turns are allowed than a case has. -/
def kopCp (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 2000 w s : Except String (M V))
  match s, args with
  | "wakeInit", [a] => go (wakeInit a)
  | "wakeClose", [a] => go (wakeClose a)
  | "wakeUp", [a] => go (wakeUp a)
  | "wakeClear", [a] => go (wakeClear a)
  | "pythonExit", [] => go (pythonExit ())
  | "remoteInit", [a, b] => go (remoteInit (a, b))
  | "remoteStr", [a] => go (remoteStr a)
  | "withTbInit", [a, b, c] => go (withTbInit (a, b, c))
  | "withTbReduce", [a] => go (withTbReduce a)
  | "rebuildExc", [a, b] => go (rebuildExc (a, b))
  | "workInit", [a, b, c, d, e] => go (workInit (a, b, c, d, e))
  | "resultInit", [a, b] => go (resultInit ⟨a, b, x 0, x 1, x 2⟩)
  | "callInit", [a, b, c, d, e] => go (callInit (a, b, c, d, e))
  | "safeInit", [a, c, p, u] => go (safeInit ⟨a, x 0, c, p, u⟩)
  | "safeError", [a, b, c] => go (safeError (a, b, c))
  | "processChunk", [a, b] => go (processChunk (a, b))
  | "sendBack", [a, b] => go (sendBack ⟨a, b, x 0, x 1, x 2⟩)
  | "processWorker", [a, b, c, d] => go (processWorker ⟨a, b, c, d, x 0⟩)
  | "spawnWorker", [a, b, c, d, e, f, g] => go (spawnWorker ⟨a, b, c, d, e, f, g⟩)
  | "managerInit", [a, b] => go (managerInit (a, b))
  | "weakrefCb", [a, b, c] => go (weakrefCb ⟨a, b, c, x 0, x 1⟩)
  | "managerRun", [a] => go (managerRun a)
  | "replaceDead", [a] => go (replaceDead a)
  | "addCallItem", [a] => go (addCallItem a)
  | "waitResult", [a] => go (waitResult a)
  | "processItem", [a, b] => go (processItem (a, b))
  | "shuttingDown", [a] => go (shuttingDown a)
  | "breakPool", [a, b] => go (breakPool ⟨a, b, x 0⟩)
  | "breakLocked", [a, b] => go (breakLocked ⟨a, b, x 0⟩)
  | "flagDown", [a] => go (flagDown a)
  | "stopWorkers", [a] => go (stopWorkers a)
  | "joinLocked", [a] => go (joinLocked a)
  | "joinInternals", [a] => go (joinInternals (a, x 0))
  | "childrenAlive", [a] => go (childrenAlive a)
  | "checkLimits", [] => go (checkLimits ())
  | "chainTake", [n, v] => match n with | .int n => go (chainTake n.toNat ⟨.start v, []⟩ []) | _ => throw s
  | "poolInit", [a] => go (poolInit ⟨a, x 0, x 1, x 2, x 3, x 4⟩)
  | "startManager", [a] => go (startManager a)
  | "adjustCount", [a] => go (adjustCount a)
  | "launchAll", [a] => go (launchAll a)
  | "spawnProcess", [a] => go (spawnProcess a)
  | "submitM", [a, f, l, k] => go (submitM ⟨a, f, l.members.getD [], names' k⟩)
  | "mapM", a :: f :: l => go (mapM ⟨a, f, l, x 0, x 1, x 2⟩)
  | "shutDown", [a] => go (shutDown ⟨a, x 0, x 1⟩)
  | "forceDown", [a, b] => go (forceDown (a, b))
  | "forceTerminate", [a] => go (forceBy "terminate" a)
  | "forceKill", [a] => go (forceBy "kill" a)
  | s, _ => do match ← Cs.kopCs j s args with | some r => return r | none => Cn.kopCn j s args
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
