import PyLean.TextLibs.Cx.Start
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpcontext.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/context.py; `x i` is the i-th argument that may be left out. -/
def kopContext (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "cpuCount", [a] => go (cpuCount a)
  | "managerM", [a] => go (managerM a)
  | "pipeC", [a] => go (pipeC (a, x 0))
  | "lockM", [a] => go (bare "synchronize" "Lock" a)
  | "rlockM", [a] => go (bare "synchronize" "RLock" a)
  | "eventM", [a] => go (bare "synchronize" "Event" a)
  | "simpleQueueM", [a] => go (bare "queues" "SimpleQueue" a)
  | "conditionM", [a] => go (withOne "synchronize" "Condition" .none (a, x 0))
  | "semaphoreM", [a] => go (withOne "synchronize" "Semaphore" (.int 1) (a, x 0))
  | "boundedM", [a] => go (withOne "synchronize" "BoundedSemaphore" (.int 1) (a, x 0))
  | "queueM", [a] => go (withOne "queues" "Queue" (.int 0) (a, x 0))
  | "joinableM", [a] => go (withOne "queues" "JoinableQueue" (.int 0) (a, x 0))
  | "barrierM", [a, p] => go (barrierM (a, p, x 0, x 1))
  | "poolM", [a] => go (poolM ⟨a, x 0, x 1, x 2, x 3⟩)
  | "rawValue", [a, t, l] => go (rawValue (a, t, l.members.getD []))
  | "rawArray", [a, t, n] => go (rawArray (a, t, n))
  | "valueM", [a, t, l] => go (valueM (a, t, l.members.getD [], x 0))
  | "arrayM", [a, t, n] => go (arrayM (a, t, n, x 0))
  | "freezeM", [a] => go (freezeM a)
  | "getLog", [a] => go (getLog a)
  | "logErr", [a] => go (logErr (a, x 0))
  | "allowPickling", [a] => go (allowPickling a)
  | "setExe", [a, e] => go (setExe (a, e))
  | "setPreload", [a, l] => go (setPreload (a, l, x 0))
  | "getCtx", [a, .bool win] => go (getCtx win (a, x 0))
  | "getName", [a] => go (getName (a, x 0))
  | "setFixed", [a, m] => go (setFixed (a, m, x 0))
  | "reducerGet", [a] => go (reducerGet a)
  | "reducerSet", [a, v] => go (reducerSet (a, v))
  | "baseThere", [a] => go (nothing a)
  | "spawnFork", [.bool win] => go (nothing win)
  | "procPopen", [a] => go (ofDefault "_Popen" [a])
  | "procFork", [] => go (ofDefault "_after_fork" [])
  | "defaultInit", [a] => go (defaultInit (a, x 0))
  | "platformCtx", [a] => go (platformCtx a)
  | "getDefault", [a, .bool win] => go (getDefault win (a, x 0))
  | "setDefault", [a, m] => go (setDefault (a, m, x 0))
  | "startName", [a] => go (startName (a, x 0))
  | "allNames", [a, .bool win] => go (allNames win a)
  | "forkPopen", [a] => go (popenOf "popen_fork" a)
  | "spawnPopen", [a] => go (popenOf "popen_spawn_posix" a)
  | "winPopen", [a] => go (popenOf "popen_spawn_win32" a)
  | "serverPopen", [a] => go (popenOf "popen_forkserver" a)
  | "forkserverThere", [a] => go (forkserverThere a)
  | "platformDefault", [] => go (platformDefault ())
  | "windowsDefault", [] => go (windowsDefault ())
  | "forceStart", [m, .bool win] => go (forceStart win m)
  | "getPopen", [] => go (getPopen ())
  | "setPopen", [p] => go (setPopen p)
  | "mustSpawn", [a] => go (mustSpawn a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
