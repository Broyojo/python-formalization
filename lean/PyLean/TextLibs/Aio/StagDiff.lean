import PyLean.TextLibs.Aio.Stagger
import PyLean.TextLibs.Aio.TrSock
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiostag.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- A variable that a call has deleted comes as this word. -/
def deletes (w : World) : World := { w with run := fun c s => let r := w.run c s; (r.1, fun n => if r.2 n = some (.meth (cs "DELETED")) then none else r.2 n) }
/-- Lib/asyncio/staggered.py and trsock.py; `x i` is the i-th argument that may be left out. -/
def kopStag (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 (deletes w) s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF n id (fun _ : Unit => p) ((), b))
  match s, args with
  | "stgDone", [t] => go (srDone t)
  | "stgOne", [.bool b, k, p] => co "staggered_race.<locals>.run_one_coro" b (srOne (k, p))
  | "stgRace", [.bool b, f, d] => co "staggered_race" b (srRace ⟨f, d, x 0⟩)
  | "trsInit", [o, k] => go (tsInit (o, k))
  | "trsShut", [o, k] => go (tsShut (o, k))
  | "trsGetOpt", [o, a, k] => go (tsGetOpt ⟨o, a.members.getD [], names' k⟩)
  | "trsSetOpt", [o, a, k] => go (tsSetOpt ⟨o, a.members.getD [], names' k⟩)
  | "trsState", [o] => go (tsState o)
  | "trsGetTime", [o] => go (tsGetTime o)
  | "trsSetTime", [o, k] => go (tsSetTime (o, k))
  | "trsBlock", [o, k] => go (tsBlock (o, k))
  | "trsRepr", [o] => go (tsRepr o)
  | s, [o] => if s.startsWith "trsRead" then go (tsRead (s.drop 7).toString o) else if s.startsWith "trsAsk" then go (tsAsk (s.drop 6).toString o) else throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
