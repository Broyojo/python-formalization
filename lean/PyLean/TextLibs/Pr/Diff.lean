import PyLean.TextLibs.Pr.Boot
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpprocess.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/process.py; `x i` is the i-th argument that may be left out. -/
def kopProcess (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "prCurrentProcess", [] => go (ownGlobal "_current_process" ())
  | "prParentProcess", [] => go (ownGlobal "_parent_process" ())
  | "prActiveKids", [] => go (activeKids ())
  | "prCleanupP", [] => go (cleanup ())
  | "prNoPopen", [a] => go (noPopen a)
  | "prProcInit", [a] => go (procInit ⟨a, x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | "prCheckOpen", [a] => go (checkOpen a)
  | "prRunM", [a] => go (runM a)
  | "prStartM", [a] => go (startM a)
  | "prInterruptM", [a] => go (tellPopen "interrupt" a)
  | "prTerminateM", [a] => go (tellPopen "terminate" a)
  | "prKillM", [a] => go (tellPopen "kill" a)
  | "prJoinM", [a] => go (joinM (a, x 0))
  | "prIsAlive", [a] => go (isAlive a)
  | "prCloseM", [a] => go (closeM a)
  | "prNameGet", [a] => go (ownField "_name" a)
  | "prNameSet", [a, b] => go (nameSet (a, b))
  | "prDaemonGet", [a] => go (daemonGet a)
  | "prDaemonSet", [a, b] => go (daemonSet (a, b))
  | "prKeyGet", [a] => go (keyGet a)
  | "prKeySet", [a, b] => go (keySet (a, b))
  | "prExitGet", [a] => go (exitGet a)
  | "prIdentGet", [a] => go (identGet a)
  | "prSentinelGet", [a] => go (sentinelGet a)
  | "prReprM", [a] => go (reprM a)
  | "prBoot", [a] => go (boot (a, x 0))
  | "prForked", [] => go (forked ())
  | "prKeyReduce", [b] => match rawIn b with | some t => go (keyReduce t) | none => throw s
  | "prParentInit", [a, b, c, d] => go (parentInit (a, b, c, d))
  | "prParentAlive", [a] => go (parentAlive a)
  | "prParentIdent", [a] => go (ownField "_pid" a)
  | "prParentJoin", [a] => go (parentJoin (a, x 0))
  | "prMainInit", [a] => go (mainInit a)
  | "prMainClose", [a] => go (mainClose a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr
