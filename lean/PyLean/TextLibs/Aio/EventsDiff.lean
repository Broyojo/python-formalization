import PyLean.TextLibs.Aio.Handle
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aioevents.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/events.py; `x i` is the i-th argument that may be left out. -/
def kopEvents (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "aevStub", .str n :: .bool b :: a :: k :: _ =>
    match stubTable.find? (fun f => cs f.name = n), a.members, (pairsIn k).bind textKeys with
    | some f, some a, some k => if h : f.takes a k = true then go (stub f ⟨a, k, b, h⟩) else throw s!"{s}: arguments"
    | _, _, _ => throw s!"{s}: name"
  | "aevEnter", [a, .bool b] => go (enterS (a, b))
  | "aevExit", [a, .bool b, l] => go (exitS (a, l.members.getD [], b))
  | "aevCallSoon", [a, c, l] => go (callSoon ⟨a, c, l.members.getD [], x 0⟩)
  | "aevPolicyInit", [a] => go (policyInit a)
  | "aevPolicyGet", [a] => go (policyGet a)
  | "aevPolicySet", [a, b] => go (policySet (a, b))
  | "aevPolicyNew", [a] => go (policyNew a)
  | "aevRunningLoop", [] => go (runningLoop ())
  | "aevGetRunning", [] => go (getRunning ())
  | "aevSetRunning", [a] => go (setRunning a)
  | "aevInitPolicy", [] => go (initPolicy ())
  | "aevGetPolicy", [] => go (getPolicy ())
  | "aevGetPolicyOld", [] => go (getPolicyOld ())
  | "aevSetPolicy", [a] => go (setPolicy a)
  | "aevSetPolicyOld", [a] => go (setPolicyOld a)
  | "aevGetLoop", [] => go (getLoop ())
  | "aevSetLoop", [a] => go (setLoop a)
  | "aevNewLoop", [] => go (newLoop ())
  | "aevOnFork", [] => go (onFork ())
  | "aevHandleInit", [a, b, c, d] => go (handleInit ⟨a, b, c, d, x 0⟩)
  | "aevHandleInfo", [a] => go (handleInfo a)
  | "aevHandleRepr", [a] => go (handleRepr a)
  | "aevHandleContext", [a] => go (readOf "_context" a)
  | "aevHandleCancel", [a] => go (handleCancel a)
  | "aevHandleCancelled", [a] => go (readOf "_cancelled" a)
  | "aevHandleRun", [a] => go (handleRun a)
  | "aevSafeInit", [a, b, c, d] => go (safeInitH ⟨a, b, c, d, x 0⟩)
  | "aevSafeCancel", [a] => go (lockedH handleCancel a)
  | "aevSafeCancelled", [a] => go (lockedH (readOf "_cancelled") a)
  | "aevSafeRun", [a] => go (lockedH runLocked a)
  | "aevTimerInit", [a, t, b, c, d] => go (timerInit (t, ⟨a, b, c, d, x 0⟩))
  | "aevTimerInfo", [a] => go (timerInfo a)
  | "aevTimerHash", [a] => go (timerHash a)
  | "aevTimerLt", [a, b] => go (timerOrd false (a, b))
  | "aevTimerLe", [a, b] => go (timerOrdEq false (a, b))
  | "aevTimerGt", [a, b] => go (timerOrd true (a, b))
  | "aevTimerGe", [a, b] => go (timerOrdEq true (a, b))
  | "aevTimerEq", [a, b] => go (timerEq (a, b))
  | "aevTimerCancel", [a] => go (timerCancel a)
  | "aevTimerWhen", [a] => go (readOf "_when" a)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
