import PyLean.TextLibs.Pf.Popen
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mppopen.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/popen_fork.py, popen_spawn_posix.py and popen_forkserver.py; `x i` is the i-th argument that may be left out. -/
def kopPf (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "poForkInit", [a, p] => go (forkInit (a, p))
  | "poForkDuplicate", [a, f] => go (forkDuplicate (a, f))
  | "poForkPoll", [a] => go (forkPoll (a, x 0))
  | "poForkWait", [a] => go (forkWait (a, x 0))
  | "poSendSignal", [a, n] => go (sendSignal (a, n))
  | "poInterrupt", [a] => go (forkInterrupt a)
  | "poTerminate", [a] => go (forkTerminate a)
  | "poKill", [a] => go (forkKill a)
  | "poForkLaunch", [a, p] => go (forkLaunch (a, p))
  | "poClose", [a] => go (forkClose a)
  | "poSpawnFdInit", [a, f] => go (spawnFdInit (a, f))
  | "poSpawnFdDetach", [a] => go (spawnFdDetach a)
  | "poSpawnInit", [a, p] => go (spawnInit (a, p))
  | "poSpawnDuplicate", [a, f] => go (spawnDuplicate (a, f))
  | "poSpawnLaunch", [a, p] => go (spawnLaunch (a, p))
  | "poServerFdInit", [a, f] => go (serverFdInit (a, f))
  | "poServerFdDetach", [a] => go (serverFdDetach a)
  | "poServerInit", [a, p] => go (spawnInit (a, p))
  | "poServerDuplicate", [a, f] => go (serverDuplicate (a, f))
  | "poServerLaunch", [a, p] => go (serverLaunch (a, p))
  | "poServerPoll", [a] => go (serverPoll (a, x 0))
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf
