import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/runners.py: wrong functions that the laws of Runner.run(), run() and _cancel_all_tasks() refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- r: is there a running loop; co, aw: a coroutine, an awaitable; e: how the task ends; n: the count of Ctrl-C; u: what uncancel() gives; mt: the main thread; g: the handlers of SIGINT that are found -/
def ruW (r : A := nn) (co : A := yes) (aw : A := yes) (e : A := o 9) (n : A := int 0) (u : A := int 0) (mt : A := o 11) (g : List A := [.ok sigDef, o 12]) : World :=
  mW [("_lazy_init", [ok]), ("create_task", [o 5]), ("run_until_complete", [e]), ("uncancel", [u])] [("_loop", o 3), ("_context", o 7), ("_interrupt_count", n), ("_on_sigint", o 10)]
    [("events._get_running_loop", [r]), ("coroutines.iscoroutine", [co]), ("inspect.isawaitable", [aw]), ("threading.current_thread", [o 11]), ("threading.main_thread", [mt]), ("signal.getsignal", g), ("functools.partial", [o 12])]
def ruA : RunArgs := ⟨me1, .obj 4, none⟩
theorem rnRun_wrong1 : ¬Law RnRunAt (fun a => hear "events._get_running_loop" nn (rnRun a)) := refutedBy rnRun_iff ruA (ruW (r := o 3))
/-- An awaitable that is no coroutine is not wrapped. -/
theorem rnRun_wrong2 : ¬Law RnRunAt (fun a => hear "coroutines.iscoroutine" yes (rnRun a)) := refutedBy rnRun_iff ruA (ruW (co := no))
theorem rnRun_wrong3 : ¬Law RnRunAt (fun a => hear "inspect.isawaitable" yes (rnRun a)) := refutedBy rnRun_iff ruA (ruW (co := no) (aw := no))
/-- The context that is given is dropped. -/
theorem rnRun_wrong4 : ¬Law RnRunAt (fun a => rnRun { a with context := none }) := refutedBy rnRun_iff ⟨me1, .obj 4, some (.obj 8)⟩ ruW
/-- Ctrl-C ends in a CancelledError. -/
theorem rnRun_wrong5 : ¬Law RnRunAt (fun a => seeA "_interrupt_count" (int 0) (rnRun a)) := refutedBy rnRun_iff ruA (ruW (e := canc) (n := int 1))
/-- Each cancellation after a Ctrl-C is a KeyboardInterrupt. -/
theorem rnRun_wrong6 : ¬Law RnRunAt (fun a => hear "uncancel" (int 0) (rnRun a)) := refutedBy rnRun_iff ruA (ruW (e := canc) (n := int 1) (u := int 1))
/-- The handler of SIGINT is set in any thread. -/
theorem rnRun_wrong7 : ¬Law RnRunAt (fun a => hear "threading.main_thread" (o 11) (rnRun a)) := refutedBy rnRun_iff ruA (ruW (mt := o 13))
/-- The old handler is not put back. -/
theorem rnRun_wrong8 : ¬Law RnRunAt (fun a => argF "signal.signal" (fun l => [nthV l 0, .obj 12]) (rnRun a)) := refutedBy rnRun_iff ruA ruW
/-- A handler that the program has set is replaced. -/
theorem rnRun_wrong9 : ¬Law RnRunAt (fun a => hear "signal.getsignal" (.ok sigDef) (rnRun a)) := refutedBy rnRun_iff ruA (ruW (g := [o 13]))
theorem rnRun_wrong10 : ¬Law RnRunAt (fun a => passL "CancelledError" (rnRun a)) := refutedBy rnRun_iff ruA (ruW (e := canc))
def maW (r : A := nn) (e : A := o 9) (x : A := no) : World := mW [("run", [e])] [] [("events._get_running_loop", [r]), ("Runner", [o 4]), ("with", [o 5]), ("with end", [x])]
theorem runMain_wrong1 : ¬Law RunMainAt (fun a => hear "events._get_running_loop" nn (runMain a)) := refutedBy runMain_iff (.obj 2, none, none) (maW (o 3))
theorem runMain_wrong2 : ¬Law RunMainAt (fun a => runMain (a.1, none, a.2.2)) := refutedBy runMain_iff (.obj 2, some (.bool true), none) maW
theorem runMain_wrong3 : ¬Law RunMainAt (fun a => sk "with end" (runMain a)) := refutedBy runMain_iff (.obj 2, none, none) (maW (e := ose))
theorem runMain_wrong4 : ¬Law RunMainAt (fun a => andV .none (runMain a)) := refutedBy runMain_iff (.obj 2, none, none) maW
theorem runMain_wrong5 : ¬Law RunMainAt (fun a => runMain (a.1, a.2.1, none)) := refutedBy runMain_iff (.obj 2, none, some (.obj 8)) maW
def caW (q : A := tuple [.obj 5, .obj 6]) (cn : A := no) (ex : A := .ok oseV) : World := mW [("cancel", [ok]), ("run_until_complete", [ok]), ("cancelled", [cn]), ("exception", [ex]), ("call_exception_handler", [ok])] [] [("tasks.all_tasks", [q]), ("tasks.gather", [o 9])]
theorem cancelAll_wrong1 : ¬Law CancelAllAt (fun a => sk "cancel" (cancelAll a)) := refutedBy cancelAll_iff (.obj 3) caW
theorem cancelAll_wrong2 : ¬Law CancelAllAt (fun a => nk "tasks.gather" (cancelAll a)) := refutedBy cancelAll_iff (.obj 3) caW
theorem cancelAll_wrong3 : ¬Law CancelAllAt (fun a => sk "call_exception_handler" (cancelAll a)) := refutedBy cancelAll_iff (.obj 3) caW
/-- A cancelled task is asked for its exception. -/
theorem cancelAll_wrong4 : ¬Law CancelAllAt (fun a => hear "cancelled" no (cancelAll a)) := refutedBy cancelAll_iff (.obj 3) (caW (cn := yes))
/-- gather() is called without a task. -/
theorem cancelAll_wrong5 : ¬Law CancelAllAt (fun a => do let _ ← fn "tasks.all_tasks" [a]; let f ← rd a "run_until_complete"; let g ← fn "tasks.gather" [] [(cs "return_exceptions", .bool true)]; let _ ← app f [g]; return .none) := refutedBy cancelAll_iff (.obj 3) (caW (tuple []))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
