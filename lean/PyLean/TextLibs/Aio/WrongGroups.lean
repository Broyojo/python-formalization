import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/taskgroups.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### TaskGroup -/
def giW : World := slW [] [("set", [o 4])]
theorem tgInit_wrong1 : ¬Law TgInitAt (fun a => setTo "_entered" (.bool true) (tgInit a)) := refutedBy tgInit_iff me1 giW
theorem tgInit_wrong2 : ¬Law TgInitAt (fun a => ns "_cancel_on_enter" (tgInit a)) := refutedBy tgInit_iff me1 giW
theorem tgInit_wrong3 : ¬Law TgInitAt (fun a => setTo "_errors" .none (tgInit a)) := refutedBy tgInit_iff me1 giW
theorem tgInit_wrong4 : ¬Law TgInitAt (fun a => ns "_parent_cancel_requested" (tgInit a)) := refutedBy tgInit_iff me1 giW
def grpW (ab : A := no) (en : A := yes) : World := slW [("_tasks", tuple [.none, .none]), ("_errors", tuple [.none]), ("_aborting", ab), ("_entered", en)]
theorem tgRepr_wrong1 : ¬Law TgReprAt (fun a => asA "_tasks" "_errors" (tgRepr a)) := refutedBy tgRepr_iff me1 grpW
/-- entered goes before cancelling. -/
theorem tgRepr_wrong2 : ¬Law TgReprAt (fun a => seeA "_aborting" no (tgRepr a)) := refutedBy tgRepr_iff me1 (grpW yes)
theorem tgRepr_wrong3 : ¬Law TgReprAt (fun a => seeA "_entered" yes (tgRepr a)) := refutedBy tgRepr_iff me1 (grpW no no)
def geW (en : A := no) (l : A := nn) (t : A := o 5) (c : A := no) (k : A := ok) : World := mW [("cancel", [k])] [("_entered", en), ("_loop", l), ("_parent_task", t), ("_cancel_on_enter", c)] [("events.get_running_loop", [o 3]), ("tasks.current_task", [t]), ("repr", [.ok (st "g")])]
theorem tgEnter_wrong1 : ¬Law TgEnterC (fun a => seeA "_entered" no (tgEnterC a)) := refutedBy tgEnterC_iff (me1, true) (geW yes)
theorem tgEnter_wrong2 : ¬Law TgEnterC (fun a => seeA "_parent_task" (o 5) (tgEnterC a)) := refutedBy tgEnterC_iff (me1, true) (geW (t := nn))
/-- A cancel() from before is forgotten. -/
theorem tgEnter_wrong3 : ¬Law TgEnterC (fun a => seeA "_cancel_on_enter" no (tgEnterC a)) := refutedBy tgEnterC_iff (me1, true) (geW (c := yes))
theorem tgEnter_wrong4 : ¬Law TgEnterC (fun a => ns "_entered" (tgEnterC a)) := refutedBy tgEnterC_iff (me1, true) geW
theorem tgEnter_wrong5 : ¬Law TgEnterC (fun a => tgEnterC (a.1, true)) := refutedBy tgEnterC_iff (me1, false) geW
theorem tgEnter_wrong6 : ¬Law TgEnterC (fun a => passL "OSError" (tgEnterC a)) := refutedBy tgEnterC_iff (me1, true) (geW (c := yes) (k := ose))
def lvW (r : A := yes) : World := mW [("_aexit", [o 7])] [] [("await", [r])]
/-- The names are not given up after an exception. -/
theorem tgLeave_wrong1 : ¬Law TgLeaveC (fun a => if a.2 = true then do let c ← me a.1.self "_aexit" [a.1.et, a.1.ev]; let v ← awaitL c; let _ ← tgClear a.1.self; return v else tgLeaveC a) := refutedBy tgLeaveC_iff exT (lvW canc)
theorem tgLeave_wrong2 : ¬Law TgLeaveC (fun a => andV .none (tgLeaveC a)) := refutedBy tgLeaveC_iff exT lvW
theorem tgLeave_wrong3 : ¬Law TgLeaveC (fun a => argM "_aexit" (fun l => [nthV l 0, .none]) (tgLeaveC a)) := refutedBy tgLeaveC_iff exT lvW
theorem tgLeave_wrong4 : ¬Law TgLeaveC (fun a => passL "CancelledError" (tgLeaveC a)) := refutedBy tgLeaveC_iff exT (lvW canc)
theorem tgLeave_wrong5 : ¬Law TgLeaveC (fun a => ns "_errors" (tgLeaveC a)) := refutedBy tgLeaveC_iff exT lvW
def gcW (en : A := yes) (ex : A := no) (ab : A := no) (t : A := yes) (dn : A := no) (cr : A := o 6) : World :=
  mW [("create_task", [cr]), ("add", [ok]), ("add_done_callback", [ok]), ("done", [dn]), ("cancel", [ok]), ("close", [ok])] [("_entered", en), ("_exiting", ex), ("_aborting", ab), ("_tasks", o 14), ("_loop", o 3), ("_parent_task", o 5)] [("repr", [.ok (st "g")]), ("bool", [t])]
def adA : AddArgs := ⟨me1, .obj 7, [(cs "name", .str (cs "n"))]⟩
theorem tgCreate_wrong1 : ¬Law TgCreateAt (fun a => seeA "_entered" yes (tgCreate a)) := refutedBy tgCreate_iff adA (gcW no)
/-- A group that ends takes tasks, though none is left. -/
theorem tgCreate_wrong2 : ¬Law TgCreateAt (fun a => seeA "_exiting" no (tgCreate a)) := refutedBy tgCreate_iff adA (gcW (ex := yes) (t := no))
/-- ... or takes none at all -/
theorem tgCreate_wrong3 : ¬Law TgCreateAt (fun a => do if (← flagL a.self "_exiting") = true then tgRefuse a " is finished" else tgCreate a) := refutedBy tgCreate_iff adA (gcW (ex := yes))
theorem tgCreate_wrong4 : ¬Law TgCreateAt (fun a => seeA "_aborting" no (tgCreate a)) := refutedBy tgCreate_iff adA (gcW (ab := yes))
/-- The coroutine that is refused is not closed. -/
theorem tgCreate_wrong5 : ¬Law TgCreateAt (fun a => sk "close" (tgCreate a)) := refutedBy tgCreate_iff adA (gcW no)
theorem tgCreate_wrong6 : ¬Law TgCreateAt (fun a => nk "create_task" (tgCreate a)) := refutedBy tgCreate_iff adA gcW
theorem tgCreate_wrong7 : ¬Law TgCreateAt (fun a => sk "add_done_callback" (tgCreate a)) := refutedBy tgCreate_iff adA gcW
theorem tgCreate_wrong8 : ¬Law TgCreateAt (fun a => andV .none (tgCreate a)) := refutedBy tgCreate_iff adA gcW
theorem tgCreate_wrong9 : ¬Law TgCreateAt (fun a => passL "OSError" (tgCreate a)) := refutedBy tgCreate_iff adA (gcW (cr := ose))
def ibW (a : A) (b : A) : World := slW [] [("isinstance", [a, b])]
theorem tgIsBase_wrong1 : ¬Law TgIsBaseAt (fun a => argF "isinstance" (fun l => if nthV l 1 = cls "BaseException" then l else [nthV l 0, cls "KeyboardInterrupt"]) (tgIsBase a)) := refutedBy tgIsBase_iff (me1, oseV) (ibW yes no)
theorem tgIsBase_wrong2 : ¬Law TgIsBaseAt (fun a => andV (.bool true) (tgIsBase a)) := refutedBy tgIsBase_iff (me1, oseV) (ibW yes no)
theorem tgIsBase_wrong3 : ¬Law TgIsBaseAt (fun a => passL "AssertionError" (tgIsBase a)) := refutedBy tgIsBase_iff (me1, oseV) (ibW no no)
def spW (d : A := no) : World := mW [("done", [d]), ("cancel", [ok])] [("_tasks", tuple [.obj 5, .obj 6])]
theorem tgStop_wrong1 : ¬Law TgStopAt (fun a => ns "_aborting" (tgStop a)) := refutedBy tgStop_iff me1 spW
theorem tgStop_wrong2 : ¬Law TgStopAt (fun a => sk "cancel" (tgStop a)) := refutedBy tgStop_iff me1 spW
theorem tgStop_wrong3 : ¬Law TgStopAt (fun a => hear "done" no (tgStop a)) := refutedBy tgStop_iff me1 (spW yes)
def gkW (en : A := yes) (ex : A := no) (tk : A := yes) (ab : A := no) (pc : A := no) (k : A := ok) : World := mW [("_abort", [k]), ("cancel", [ok])] [("_entered", en), ("_exiting", ex), ("_tasks", tk), ("_aborting", ab), ("_parent_task", o 5), ("_parent_cancel_requested", pc)]
theorem tgCancel_wrong1 : ¬Law TgCancelAt (fun a => ns "_cancel_on_enter" (tgCancel a)) := refutedBy tgCancel_iff me1 (gkW no)
/-- A group that has ended is cancelled too. -/
theorem tgCancel_wrong2 : ¬Law TgCancelAt (fun a => seeA "_exiting" no (tgCancel a)) := refutedBy tgCancel_iff me1 (gkW (ex := yes) (tk := no))
theorem tgCancel_wrong3 : ¬Law TgCancelAt (fun a => seeA "_aborting" no (tgCancel a)) := refutedBy tgCancel_iff me1 (gkW (ab := yes))
theorem tgCancel_wrong4 : ¬Law TgCancelAt (fun a => sk "cancel" (tgCancel a)) := refutedBy tgCancel_iff me1 gkW
theorem tgCancel_wrong5 : ¬Law TgCancelAt (fun a => ns "_parent_cancel_requested" (tgCancel a)) := refutedBy tgCancel_iff me1 gkW
theorem tgCancel_wrong6 : ¬Law TgCancelAt (fun a => passL "OSError" (tgCancel a)) := refutedBy tgCancel_iff me1 (gkW (k := ose))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
