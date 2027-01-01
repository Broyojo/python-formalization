import PyLean.TextLibs.Dbm.Which
import PyLean.TextLibs.Tls.Diff

/-! Handler for the cases of difftest/textlibs_dbm.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/dbm/; `x i` is the i-th argument that may be left out. -/
def kopDbm (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if s = "dbmExit" then return ← go (dmbExit (args.headD .none, args.tail))
  if s = "dbsExit" then return ← go (dmsExit (args.headD .none, args.tail))
  if s = "dbsExec" then return ← go (dmsExec ⟨args.headD .none, args.tail, match x 0 with | some v => [(cs "a", v)] | none => []⟩)
  match s, args with
  | "dbmMake", [o, b, m] => go (dmbMake ⟨o, b, m, x 0⟩)
  | "dbmCreate", [o, f] => go (dmbCreate (o, f))
  | "dbmUpdate", [o, f] => go (dmbUpdate (o, f))
  | "dbmCommit", [o] => go (dmbCommit o)
  | "dbmVerify", [o] => go (dmbVerify o)
  | "dbmGet", [o, k] => go (dmbGet (o, k))
  | "dbmAppend", [o, v] => go (dmbAppend (o, v))
  | "dbmPut", [o, p, v] => go (dmbPut (o, p, v))
  | "dbmAddKey", [o, k, p] => go (dmbAddKey (o, k, p))
  | "dbmSet", [o, k, v] => go (dmbSet (o, k, v))
  | "dbmDel", [o, k] => go (dmbDel (o, k))
  | "dbmKeys", [o] => go (dmbKeys o)
  | "dbmItems", [o] => go (dmbItems o)
  | "dbmHas", [o, k] => go (dmbHas (o, k))
  | "dbmIter", [o] => go (dmbIter o)
  | "dbmLen", [o] => go (dmbLen o)
  | "dbmClose", [o] => go (dmbClose o)
  | "dbmChmod", [o, p] => go (dmbChmod (o, p))
  | "dbmEnter", [o] => go (dmbEnter o)
  | "dbmPlace", [o, k] => go (dmbPlace (o, k))
  | "dbmPack", [o] => go (dmbPack o)
  | "dbmOpen", [f] => go (dmbOpen ⟨f, x 0, x 1⟩)
  | s, args => match s, args with
    | "dbsUri", [p] => go (dmsUri p)
    | "dbsMake", [o, p, f, m] => go (dmsMake ⟨o, p, f, m⟩)
    | "dbsLen", [o] => go (dmsLen o)
    | "dbsGet", [o, k] => go (dmsGet (o, k))
    | "dbsSet", [o, k, v] => go (dmsSet (o, k, v))
    | "dbsDel", [o, k] => go (dmsDel (o, k))
    | "dbsIter", [o] => go (dmsIter o)
    | "dbsClose", [o] => go (dmsClose o)
    | "dbsKeys", [o] => go (dmsKeys o)
    | "dbsEnter", [o] => go (dmsEnter o)
    | "dbsPack", [o] => go (dmsPack o)
    | "dbsOpen", [f] => go (dmsOpen (f, x 0, x 1))
    | "dbwOpen", [f] => go (dmwOpen ⟨f, x 0, x 1⟩)
    | "dbwWhich", [f] => go (dmwWhich f)
    | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
