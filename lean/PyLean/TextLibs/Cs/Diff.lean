import PyLean.TextLibs.Cs.Manager
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpserver.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- The members and the names of a call with `*args, **kwds` -/
def argsOf (v : V) : List V := v.members.getD []
def namesOf (v : V) : Names := ((pairsIn v).bind textKeys).getD []

/-- Lib/multiprocessing/managers.py; `x i` is the i-th argument that may be left out. -/
def kopCs (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "serverInit", [a, b, c, d, e] => go (serverInit (a, b, c, d, e))
  | "serveForever", [a] => go (serveForever a)
  | "accepter", [a] => go (accepter a)
  | "handleInner", [a, b] => go (handleInner (a, b))
  | "handleOuter", [a, b] => go (handleOuter (a, b))
  | "serveClient", [a, b] => go (serveClient (a, b))
  | "fallbackValue", [a, b, c, d] => go (fallbackValue (a, b, c, d))
  | "fallbackStr", [a, b, c, d] => go (fallbackStr (a, b, c, d))
  | "fallbackRepr", [a, b, c, d] => go (fallbackRepr (a, b, c, d))
  | "dummyS", [a, b] => go (dummyS (a, b))
  | "debugInfo", [a, b] => go (debugInfo (a, b))
  | "numberOfObjects", [a, b] => go (numberOfObjects (a, b))
  | "shutdownS", [a, b] => go (shutdownS (a, b))
  | "createS", [a, b, c, p, k] => go (createS ⟨a, b, c, argsOf p, namesOf k⟩)
  | "getMethods", [a, b, c] => go (getMethods (a, b, c))
  | "acceptConnection", [a, b, c] => go (acceptConnection (a, b, c))
  | "increfS", [a, b, c] => go (increfS (a, b, c))
  | "decrefS", [a, b, c] => go (decrefS (a, b, c))
  | "mgrInit", [a] => go (mgrInit ⟨a, x 0, x 1, x 2, x 3, x 4⟩)
  | "getServer", [a] => go (getServer a)
  | "connectM", [a] => go (connectM a)
  | "startM", [a] => go (startM (a, x 0, x 1))
  | "runServer", [a, b, c, d, e, f] => go (runServer ⟨a, b, c, d, e, f, x 0, x 1⟩)
  | "createM", [a, b, p, k] => go (createM ⟨a, b, argsOf p, namesOf k⟩)
  | "joinMgr", [a] => go (joinMgr (a, x 0))
  | "infoMgr", [a] => go (askServer "debug_info" a)
  | "numberMgr", [a] => go (askServer "number_of_objects" a)
  | "enterMgr", [a] => go (enterMgr a)
  | "exitMgr", [a, b, c, d] => go (exitMgr (a, b, c, d))
  | "finalizeM", [a, b, c, d, e, f] => go (finalizeM ⟨a, b, c, d, e, f⟩)
  | "addressP", [a] => go (addressP a)
  | "registerM", [a, b] => go (registerM ⟨a, b, x 0, x 1, x 2, x 3, x 4⟩)
  | "tempF", [a, t, q, p, k] => go (tempF t q ⟨a, t, argsOf p, namesOf k⟩)
  | "localSetInit", [a] => go (localSetInit a)
  | "clearL", [a] => go (clearL a)
  | "localSetReduce", [a] => go (localSetReduce a)
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
