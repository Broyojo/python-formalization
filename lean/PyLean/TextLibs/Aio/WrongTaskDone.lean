import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/taskgroups.py: wrong functions that the law of _on_task_done() refuses -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- cn: the task was cancelled; ex: its exception; pd: the parent is done; more: tasks are left; fd: the future is done -/
def gdW (cn : A := no) (ex : A := .ok oseV) (pd : A := no) (ab : A := no) (pc : A := no) (more : A := no) (base : A := no) (fd : A := no) : World :=
  mW [("discard", [ok]), ("append", [ok]), ("cancelled", [cn]), ("exception", [ex]), ("done", [fd, pd]), ("set_result", [ok]), ("_is_base_error", [base]), ("_abort", [ok]), ("cancel", [ok]), ("call_exception_handler", [ok])]
    [("_tasks", o 14), ("_errors", o 4), ("_parent_task", o 5), ("_on_completed_fut", o 8), ("_aborting", ab), ("_parent_cancel_requested", pc), ("_loop", o 3), ("_base_error", nn)] [("repr", [.ok (st "t")]), ("format", [.ok (st "p")]), ("bool", [more])]
/-- A task that was cancelled is asked for its exception. -/
theorem tgDone_wrong1 : ¬Law TgDoneAt (fun a => hear "cancelled" no (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) (gdW (cn := yes))
/-- The parent is not cancelled. -/
theorem tgDone_wrong2 : ¬Law TgDoneAt (fun a => sk "cancel" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) gdW
/-- The parent is cancelled once more. -/
theorem tgDone_wrong3 : ¬Law TgDoneAt (fun a => seeA "_parent_cancel_requested" no (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) (gdW (pc := yes))
/-- The first base exception is not kept. -/
theorem tgDone_wrong4 : ¬Law TgDoneAt (fun a => ns "_base_error" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) (gdW (base := yes))
/-- The one that waits is not told. -/
theorem tgDone_wrong5 : ¬Law TgDoneAt (fun a => sk "set_result" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) gdW
theorem tgDone_wrong6 : ¬Law TgDoneAt (fun a => sk "append" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) gdW
theorem tgDone_wrong7 : ¬Law TgDoneAt (fun a => sk "discard" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) gdW
/-- An error after the end of the parent is not told. -/
theorem tgDone_wrong8 : ¬Law TgDoneAt (fun a => sk "call_exception_handler" (tgDone a)) := refutedBy tgDone_iff (me1, .obj 6) (gdW (pd := yes))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
