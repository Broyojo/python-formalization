import PyLean.TextLibs.Sn.Spawn
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpspawn.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/spawn.py; `x i` is the i-th argument that may be left out. -/
def kopSn (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "snSetExecutable", [e] => go (setExecutable e)
  | "snGetExecutable", [] => go (getExecutable ())
  | "snIsForking", [a] => go (isForking a)
  | "snFreeze", [] => go (freezeSupport ())
  | "snCommandLine", [.dict (.dict l)] | "snCommandLine", [.dict l] => match (l.members.getD []).mapM fun p => match p.members with | some [.str n, v] => some (n, v) | _ => none with | some k => go (getCommandLine k) | none => throw "keywords"
  | "snCheck", [] => go (checkMain ())
  | "snData", [n] => go (getPreparationData n)
  | "snPrepare", [d] => go (prepare d)
  | "snFixName", [n] => go (fixupName n)
  | "snFixPath", [p] => go (fixupPath p)
  | "snImport", [p] => go (importMain p)
  | "snMain", [f, p] => go (mainF (f, p))
  | "snSpawnMain", [p] => go (spawnMain (p, x 0, x 1))
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn
