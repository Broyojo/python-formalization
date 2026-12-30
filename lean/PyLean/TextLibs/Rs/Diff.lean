import PyLean.TextLibs.Rs.Main
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mptracker.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- (name, function) for each resource type -/
def tableOf (v : V) : List (Bd.T × V) := (v.members.getD []).filterMap fun p => match p with | .cons (.str t) (.cons f .nil) => some (t, f) | _ => none

/-- Lib/multiprocessing/resource_tracker.py; `x i` is the i-th argument that may be left out. -/
def kopRs (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "trCleanupNoop", [a] => go (cleanupNoop a)
  | "trInit", [a] => go (trackerInit a)
  | "trReentrant", [a] => go (reentrantError a)
  | "trDel", [a] => go (trackerDel a)
  | "trAfterFork", [a] => go (afterFork a)
  | "trStop", [a] => go (stopP (a, x 0, x 1))
  | "trStopLocked", [a] => go (stopLocked ⟨a, x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩)
  | "trGetfd", [a] => go (getfd a)
  | "trEnsure", [a] => go (ensureRunning a)
  | "trTeardown", [a] => go (teardown a)
  | "trLaunch", [a, .bool m] => go (launch (m, a))
  | "trProbe", [a] => go (probe a)
  | "trEnsureWrite", [a] => go (ensureWrite (a, x 0))
  | "trAlive", [a] => go (checkAlive a)
  | "trRegister", [a, n, t] => go (register (a, n, t))
  | "trUnregister", [a, n, t] => go (unregister (a, n, t))
  | "trWrite", [a, m] => go (writeP (a, m))
  | "trSend", [a, c, n, t] => go (sendP (a, c, n, t))
  | "trDecode", [a] => go (decodeMessage a)
  | "trMain", [a, .bool m, t] => go (mainP ⟨m, tableOf t, a⟩)
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs
