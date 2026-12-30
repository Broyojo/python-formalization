import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/taskgroups.py: wrong functions that the law of _aexit() refuses -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- tk: does the set have members, one look after the other; er: the list of the errors; be: the first base exception; pc: the parent was cancelled by the group; n: what uncancel() and cancelling() give; aw: how the wait ends -/
def gxW (tk : List A := [no]) (er : A := .ok (listV [])) (be : A := nn) (pc : A := no) (n : A := int 0) (aw : A := ok) (sub : A := no) (ab : A := no) (base : A := no) : World :=
  mW [("_is_base_error", [base]), ("uncancel", [n]), ("cancelling", [n]), ("cancel", [ok]), ("_abort", [ok]), ("append", [ok]), ("create_future", [o 8])]
    [("_tasks", o 4), ("_errors", er), ("_base_error", be), ("_parent_cancel_requested", pc), ("_parent_task", o 5), ("_loop", o 3), ("_on_completed_fut", o 8), ("_aborting", ab)]
    [("bool", tk), ("await", [aw]), ("issubclass", [sub]), ("BaseExceptionGroup", [.ok (excObj ⟨[cs "ExceptionGroup", cs "BaseExceptionGroup", cs "Exception", cs "BaseException", cs "object"], cs "g"⟩)])]
def oneE : A := .ok (listV [oseV])
def plainE : ExitArgs × Bool := (⟨me1, .none, .none, .none⟩, true)
def cancE : ExitArgs × Bool := (⟨me1, cls "CancelledError", cancV, .none⟩, true)
theorem tgExit_wrong1 : ¬Law TgExitC (fun a => ns "_exiting" (tgExitC a)) := refutedBy tgExitC_iff plainE gxW
/-- The children are not waited for. -/
theorem tgExit_wrong2 : ¬Law TgExitC (fun a => sk "await" (tgExitC a)) := refutedBy tgExitC_iff plainE (gxW (tk := [yes, no, no]))
/-- The errors of the children are dropped. -/
theorem tgExit_wrong3 : ¬Law TgExitC (fun a => seeA "_errors" (.ok (listV [])) (tgExitC a)) := refutedBy tgExitC_iff plainE (gxW (er := oneE))
/-- A cancellation from outside is swallowed. -/
theorem tgExit_wrong4 : ¬Law TgExitC (fun a => passL "CancelledError" (tgExitC a)) := refutedBy tgExitC_iff cancE (gxW (sub := yes))
/-- ... also one that comes while the group waits -/
theorem tgExit_wrong5 : ¬Law TgExitC (fun a => hear "await" ok (tgExitC a)) := refutedBy tgExitC_iff plainE (gxW (tk := [yes, no, no]) (aw := canc))
/-- A KeyboardInterrupt of a child comes in a group like the others. -/
theorem tgExit_wrong6 : ¬Law TgExitC (fun a => seeA "_base_error" nn (tgExitC a)) := refutedBy tgExitC_iff plainE (gxW (er := oneE) (be := .ok (excObj kiX)))
/-- The exception of the block is not among the errors. -/
theorem tgExit_wrong7 : ¬Law TgExitC (fun a => sk "append" (tgExitC a)) := refutedBy tgExitC_iff oseE gxW
/-- The children go on after an exception of the block. -/
theorem tgExit_wrong8 : ¬Law TgExitC (fun a => sk "_abort" (tgExitC a)) := refutedBy tgExitC_iff oseE gxW
/-- The own cancellation of the parent stays counted. -/
theorem tgExit_wrong9 : ¬Law TgExitC (fun a => sk "uncancel" (tgExitC a)) := refutedBy tgExitC_iff cancE (gxW (sub := yes) (pc := yes))
theorem tgExit_wrong10 : ¬Law TgExitC (fun a => argF "BaseExceptionGroup" (fun l => [.str (cs "errors in a TaskGroup"), nthV l 1]) (tgExitC a)) := refutedBy tgExitC_iff plainE (gxW (er := oneE))
/-- None for True -/
theorem tgExit_wrong11 : ¬Law TgExitC (fun a => andV .none (tgExitC a)) := refutedBy tgExitC_iff plainE gxW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
