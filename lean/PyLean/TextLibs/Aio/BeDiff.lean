import PyLean.TextLibs.Aio.BeSched
import PyLean.TextLibs.Aio.BeState
import PyLean.TextLibs.Aio.BeTasks
import PyLean.TextLibs.Aio.BeRounds
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiobase.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def actIn (v : V) : TextLibs.Aio.Rounds.Act := match v.members.getD [] with
  | [.int 0, .int k] => .soon k.toNat | [.int 1, .int t, .int k] => .at_ t k.toNat | [.int 2, .int h] => .cancel h.toNat | [.int 3] => .stop | _ => .fail
def mems (v : V) : List V := v.members.getD []
def natsV (l : List Nat) : V := (V.list (l.map fun n : Nat => .int n))
/-- The rounds of a loop, one for each (time, resolution), and what stands in the loop after each -/
def roundsOut (prog : Nat → List TextLibs.Aio.Rounds.Act) : List V → TextLibs.Aio.Rounds.Loop → List V
  | [], _ => []
  | c :: r, l => match c.members.getD [] with
    | [.int now, .int res] => let o := TextLibs.Aio.Rounds.round prog now res l
      (V.list [natsV o.1.ran, natsV o.1.ready, (V.list (o.1.heap.map fun x => (V.list [.int x.1, .int x.2]))), .int o.1.count, .bool o.1.stopping]) :: roundsOut prog r o.1
    | _ => []
/-- Lib/asyncio/base_events.py, the class BaseEventLoop without its connections; `x i` is the i-th argument that may be left out. -/
def kopBase (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "abeClosed", [a] => go (beClosed a)
  | "abeCallback", [a, b, c] => go (beCallback (a, b, c))
  | "abeThread", [a] => go (beThread a)
  | "abePut", [a, b, c, d] => go (bePut ⟨a, b, c, d⟩)
  | "abeSoon", [a, b, c] => go (beSoon ⟨a, b, c.members.getD [], x 0⟩)
  | "abeSafe", [a, b, c] => go (beSafe ⟨a, b, c.members.getD [], x 0⟩)
  | "abeAt", [a, t, b, c] => go (beAt (t, ⟨a, b, c.members.getD [], x 0⟩))
  | "abeLater", [a, t, b, c] => go (beLater (t, ⟨a, b, c.members.getD [], x 0⟩))
  | "abeAdd", [a, b] => go (beAdd (a, b))
  | "abeAddSig", [a, b] => go (beAddSig (a, b))
  | "abeTimerGone", [a, b] => go (beTimerGone (a, b))
  | "abeTime", [a] => go (beTime a)
  | "abeOnce", [a] => go (beOnce a)
  | "abeMake", [a] => go (beMake a)
  | "abeShow", [a] => go (beShow a)
  | "abeExecutor", [a] => go (beExecutor a)
  | "abeRunning", [a] => go (beRunning a)
  | "abeStop", [a] => go (beStop a)
  | "abeIsRunning", [a] => go (beIsRunning a)
  | "abeIsClosed", [a] => go (readOf "_closed" a)
  | "abeGetDebug", [a] => go (readOf "_debug" a)
  | "abeGetFactory", [a] => go (readOf "_task_factory" a)
  | "abeGetHandler", [a] => go (readOf "_exception_handler" a)
  | "abeSetDebug", [a, b] => go (beSetDebug (a, b))
  | "abeOrigin", [a, b] => go (beOrigin (a, b))
  | "abeSetup", [a] => go (beSetup a)
  | "abeCleanup", [a] => go (beCleanup a)
  | "abeForever", [a] => go (beForever a)
  | "abeComplete", [a, b] => go (beComplete (a, b))
  | "abeClose", [a] => go (beClose a)
  | "abeDel", [a] => go (beDel (a, x 0))
  | "abeFuture", [a] => go (beFuture a)
  | "abeTask", [a, b, k] => match (pairsIn k).bind textKeys with | some k => go (beTask ⟨a, b, k⟩) | none => throw s
  | "abeSetFactory", [a, b] => go (beSetFactory (a, b))
  | "abeFinal", [a, b] => go (beFinal (a, b))
  | "abeFirst", [a, b] => go (beFirst (a, b))
  | "abeGens", [a, .bool b] => go (coF "BaseEventLoop.shutdown_asyncgens" id beGens (a, b))
  | "abeEndExec", [a, .bool b] => go (coF "BaseEventLoop.shutdown_default_executor" id beEndExec ((a, x 0), b))
  | "abeDoShut", [a, b] => go (beDoShut (a, b))
  | "abeRunIn", [a, b, c, d] => go (beRunIn ⟨a, b, c, d.members.getD []⟩)
  | "abeSetExec", [a, b] => go (beSetExec (a, b))
  | "abeSetHandler", [a, b] => go (beSetHandler (a, b))
  | "abeDefault", [a, b] => go (beDefault (a, b))
  | "abeRounds", [p, a, c] => go (return (V.list (roundsOut (fun k => (mems ((mems p).getD k .none)).map actIn) (mems c) (TextLibs.Aio.Rounds.acts {} ((mems a).map actIn)))))
  | "abeTell", [a, b] => go (beTell (a, b))
  | "abeStub", [n, a, k, .bool b] => match beStubs.find? (fun f => n = st f.name), (pairsIn k).bind textKeys with
    | some f, some k => if h : f.takes (a.members.getD []) k = true then go (stub f ⟨a.members.getD [], k, b, h⟩) else throw s
    | _, _ => throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
