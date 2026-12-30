import PyLean.TextLibs.Aio.BeState
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeState.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def zbMakeW : World := mW [("set_debug", [ok])] [("resolution", int 1)] [("collections.deque", [o 2]), ("time.get_clock_info", [o 3]), ("coroutines._is_debug_mode", [no]), ("weakref.WeakSet", [o 4])]
theorem beMake_wrong1 : ¬Law BeMake (fun a => setTo "slow_callback_duration" (.int 1) (beMake a)) := refutedBy beMake_iff me1 zbMakeW
theorem beMake_wrong2 : ¬Law BeMake (fun a => setTo "_closed" (.bool true) (beMake a)) := refutedBy beMake_iff me1 zbMakeW
theorem beMake_wrong3 : ¬Law BeMake (fun a => sk "set_debug" (beMake a)) := refutedBy beMake_iff me1 zbMakeW
theorem beMake_wrong4 : ¬Law BeMake (fun a => setTo "_ready" (.obj 9) (beMake a)) := refutedBy beMake_iff me1 zbMakeW
/-- The clock is another one than that of time(). -/
theorem beMake_wrong5 : ¬Law BeMake (fun a => argF "time.get_clock_info" (fun _ => [st "time"]) (beMake a)) := refutedBy beMake_iff me1 zbMakeW
theorem beMake_wrong6 : ¬Law BeMake (fun a => ns "_executor_shutdown_called" (beMake a)) := refutedBy beMake_iff me1 zbMakeW
theorem beMake_wrong7 : ¬Law BeMake (fun a => passL "OSError" (beMake a)) := refutedBy beMake_iff me1 (mW [("set_debug", [ose])] [("resolution", int 1)] [("time.get_clock_info", [o 3])])
def zbShowW (r : A := yes) : World := mW [("is_running", [r]), ("is_closed", [no]), ("get_debug", [no])] [("__class__", o 2), ("__name__", .ok (st "Loop"))]
theorem beShow_wrong1 : ¬Law BeShow (fun a => hear "is_running" no (beShow a)) := refutedBy beShow_iff me1 zbShowW
theorem beShow_wrong2 : ¬Law BeShow (fun a => asA "is_closed" "get_debug" (beShow a)) := refutedBy beShow_iff me1 zbShowW
theorem beShow_wrong3 : ¬Law BeShow (fun a => andV (st "<Loop running=True closed=False>") (beShow a)) := refutedBy beShow_iff me1 zbShowW
theorem beShow_wrong4 : ¬Law BeShow (fun a => passL "OSError" (beShow a)) := refutedBy beShow_iff me1 (zbShowW ose)
def zbRunW (r : A := no) (l : A := nn) : World := mW [("is_running", [r]), ("call_soon_threadsafe", [ok])] [("_executor_shutdown_called", yes), ("_thread_id", int 0), ("_set_coroutine_origin_tracking", o 8), ("_closed", no), ("_debug", yes), ("_task_factory", o 5), ("_exception_handler", o 6)] [("events._get_running_loop", [l])]
theorem beExecutor_wrong1 : ¬Law BeExecutor (fun a => seeA "_executor_shutdown_called" no (beExecutor a)) := refutedBy beExecutor_iff me1 zbRunW
theorem beExecutor_wrong2 : ¬Law BeExecutor (fun a => passL "RuntimeError" (beExecutor a)) := refutedBy beExecutor_iff me1 zbRunW
theorem beExecutor_wrong3 : ¬Law BeExecutor (fun a => asA "_executor_shutdown_called" "_closed" (beExecutor a)) := refutedBy beExecutor_iff me1 zbRunW
theorem beRunning_wrong1 : ¬Law BeRunning (fun a => hear "is_running" no (beRunning a)) := refutedBy beRunning_iff me1 (zbRunW yes)
/-- Another loop that runs in this thread is not seen. -/
theorem beRunning_wrong2 : ¬Law BeRunning (fun a => hear "events._get_running_loop" nn (beRunning a)) := refutedBy beRunning_iff me1 (zbRunW no (o 3))
theorem beRunning_wrong3 : ¬Law BeRunning (fun a => passL "RuntimeError" (beRunning a)) := refutedBy beRunning_iff me1 (zbRunW yes)
theorem beStop_wrong1 : ¬Law BeStop (fun a => setTo "_stopping" (.bool false) (beStop a)) := refutedBy beStop_iff me1 zbRunW
theorem beStop_wrong2 : ¬Law BeStop (fun a => ns "_stopping" (beStop a)) := refutedBy beStop_iff me1 zbRunW
theorem beStop_wrong3 : ¬Law BeStop (fun a => do let _ ← (beStop a); let _ ← me a "_write_to_self"; return .none) := refutedBy beStop_iff me1 zbRunW
theorem beStop_wrong4 : ¬Law BeStop (fun a => andV (.bool true) (beStop a)) := refutedBy beStop_iff me1 zbRunW
/-- The number 0 of a thread is taken for none. -/
theorem beIsRunning_wrong1 : ¬Law BeIsRunning (fun a => do let b ← flagL a "_thread_id"; return .bool b) := refutedBy beIsRunning_iff me1 zbRunW
theorem beIsRunning_wrong2 : ¬Law BeIsRunning (fun a => andV (.bool false) (beIsRunning a)) := refutedBy beIsRunning_iff me1 zbRunW
theorem beIsRunning_wrong3 : ¬Law BeIsRunning (fun a => asA "_thread_id" "_task_factory" (beIsRunning a)) := refutedBy beIsRunning_iff me1 (slW [("_thread_id", int 1), ("_task_factory", nn)])
theorem beSetDebug_wrong1 : ¬Law BeSetDebug (fun a => ns "_debug" (beSetDebug a)) := refutedBy beSetDebug_iff (me1, .bool true) (zbRunW yes)
theorem beSetDebug_wrong2 : ¬Law BeSetDebug (fun a => setTo "_debug" (.bool false) (beSetDebug a)) := refutedBy beSetDebug_iff (me1, .bool true) (zbRunW yes)
theorem beSetDebug_wrong3 : ¬Law BeSetDebug (fun a => hear "is_running" no (beSetDebug a)) := refutedBy beSetDebug_iff (me1, .bool true) (zbRunW yes)
theorem beSetDebug_wrong4 : ¬Law BeSetDebug (fun a => asA "call_soon_threadsafe" "call_soon" (beSetDebug a)) := refutedBy beSetDebug_iff (me1, .bool true) (zbRunW yes)
theorem beSetDebug_wrong5 : ¬Law BeSetDebug (fun a => beSetDebug (a.1, .bool false)) := refutedBy beSetDebug_iff (me1, .bool true) (zbRunW yes)
def zbOrW (e : A := no) : World := slW [("_coroutine_origin_tracking_enabled", e), ("_coroutine_origin_tracking_saved_depth", int 4)] [("sys.get_coroutine_origin_tracking_depth", [int 3])]
/-- Another depth -/
theorem beOrigin_wrong1 : ¬Law BeOrigin (fun a => argF "sys.set_coroutine_origin_tracking_depth" (fun _ => [.int 1]) (beOrigin a)) := refutedBy beOrigin_iff (me1, .bool true) zbOrW
theorem beOrigin_wrong2 : ¬Law BeOrigin (fun a => ns "_coroutine_origin_tracking_saved_depth" (beOrigin a)) := refutedBy beOrigin_iff (me1, .bool true) zbOrW
theorem beOrigin_wrong3 : ¬Law BeOrigin (fun a => ns "_coroutine_origin_tracking_enabled" (beOrigin a)) := refutedBy beOrigin_iff (me1, .bool true) zbOrW
/-- The depth of before does not come back. -/
theorem beOrigin_wrong4 : ¬Law BeOrigin (fun a => argF "sys.set_coroutine_origin_tracking_depth" (fun _ => [.int 0]) (beOrigin a)) := refutedBy beOrigin_iff (me1, .bool false) (zbOrW yes)
/-- A second call saves the depth of the loop itself. -/
theorem beOrigin_wrong5 : ¬Law BeOrigin (fun a => seeA "_coroutine_origin_tracking_enabled" no (beOrigin a)) := refutedBy beOrigin_iff (me1, .bool true) (zbOrW yes)
def zbSetW (e : A := ok) : World := mW [("_check_closed", [ok]), ("_check_running", [e]), ("_set_coroutine_origin_tracking", [ok])] [("_debug", yes), ("_asyncgen_firstiter_hook", o 4), ("_asyncgen_finalizer_hook", o 5), ("_old_agen_hooks", tuple [.obj 7, .obj 8])] [("sys.get_asyncgen_hooks", [o 6]), ("threading.get_ident", [int 9])]
theorem beSetup_wrong1 : ¬Law BeSetup (fun a => sk "_check_running" (beSetup a)) := refutedBy beSetup_iff me1 zbSetW
theorem beSetup_wrong2 : ¬Law BeSetup (fun a => ns "_old_agen_hooks" (beSetup a)) := refutedBy beSetup_iff me1 zbSetW
theorem beSetup_wrong3 : ¬Law BeSetup (fun a => asA "_asyncgen_firstiter_hook" "_asyncgen_finalizer_hook" (beSetup a)) := refutedBy beSetup_iff me1 zbSetW
theorem beSetup_wrong4 : ¬Law BeSetup (fun a => argF "events._set_running_loop" (fun _ => [.none]) (beSetup a)) := refutedBy beSetup_iff me1 zbSetW
theorem beSetup_wrong5 : ¬Law BeSetup (fun a => ns "_thread_id" (beSetup a)) := refutedBy beSetup_iff me1 zbSetW
theorem beSetup_wrong6 : ¬Law BeSetup (fun a => passL "OSError" (beSetup a)) := refutedBy beSetup_iff me1 (zbSetW ose)
/-- The loop stops at once when it is run again. -/
theorem beCleanup_wrong1 : ¬Law BeCleanup (fun a => ns "_stopping" (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
/-- The hooks of before are lost. -/
theorem beCleanup_wrong2 : ¬Law BeCleanup (fun a => argF "sys.set_asyncgen_hooks" (fun _ => [.none, .none]) (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
theorem beCleanup_wrong3 : ¬Law BeCleanup (fun a => sk "events._set_running_loop" (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
theorem beCleanup_wrong4 : ¬Law BeCleanup (fun a => setTo "_thread_id" (.int 9) (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
theorem beCleanup_wrong5 : ¬Law BeCleanup (fun a => ns "_old_agen_hooks" (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
theorem beCleanup_wrong6 : ¬Law BeCleanup (fun a => argM "_set_coroutine_origin_tracking" (fun _ => [.bool true]) (beCleanup a)) := refutedBy beCleanup_iff me1 zbSetW
def zbFvW (r : A := ok) (c : A := ok) : World := mW [("_run_forever_setup", [ok]), ("_run_once", [r]), ("_run_forever_cleanup", [c])] [("_stopping", yes)]
/-- stop() before the start: no round at all -/
theorem beForever_wrong1 : ¬Law BeForever (fun a => do let _ ← me a "_run_forever_setup"; let _ ← me a "_run_forever_cleanup"; return .none) := refutedBy beForever_iff me1 zbFvW
theorem beForever_wrong2 : ¬Law BeForever (fun a => sk "_run_forever_cleanup" (beForever a)) := refutedBy beForever_iff me1 zbFvW
/-- There is no clean-up behind an exception. -/
theorem beForever_wrong3 : ¬Law BeForever (fun a => do let _ ← me a "_run_forever_setup"; let _ ← rounds a; let _ ← me a "_run_forever_cleanup"; return .none) := refutedBy beForever_iff me1 (zbFvW ose)
theorem beForever_wrong4 : ¬Law BeForever (fun a => passL "OSError" (beForever a)) := refutedBy beForever_iff me1 (zbFvW ose)
/-- Two rounds at least -/
theorem beForever_wrong5 : ¬Law BeForever (fun a => do let _ ← me a "_run_forever_setup"; let _ ← me a "_run_once"; let _ ← rounds a; let _ ← me a "_run_forever_cleanup"; return .none) := refutedBy beForever_iff me1 zbFvW
def zbCpW (isf : A := no) (done : A := yes) (run : A := ok) (canc : A := no) : World := mW [("_check_closed", [ok]), ("_check_running", [ok]), ("run_forever", [run]), ("add_done_callback", [ok]), ("remove_done_callback", [ok]), ("done", [done]), ("cancelled", [canc]), ("exception", [o 6]), ("result", [o 7])] [] [("futures.isfuture", [isf]), ("tasks.ensure_future", [o 5])]
theorem beComplete_wrong1 : ¬Law BeComplete (fun a => ns "_log_destroy_pending" (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) zbCpW
/-- The flag of a future of the caller is changed. -/
theorem beComplete_wrong2 : ¬Law BeComplete (fun a => hear "futures.isfuture" no (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) (zbCpW yes)
theorem beComplete_wrong3 : ¬Law BeComplete (fun a => sk "add_done_callback" (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) zbCpW
theorem beComplete_wrong4 : ¬Law BeComplete (fun a => sk "remove_done_callback" (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) zbCpW
/-- A loop that was stopped before gives a result. -/
theorem beComplete_wrong5 : ¬Law BeComplete (fun a => hear "done" yes (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) (zbCpW no no)
/-- The exception of the new task is told a second time. -/
theorem beComplete_wrong6 : ¬Law BeComplete (fun a => sk "exception" (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) (zbCpW no yes ose)
theorem beComplete_wrong7 : ¬Law BeComplete (fun a => hear "cancelled" no (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) (zbCpW no yes ose yes)
theorem beComplete_wrong8 : ¬Law BeComplete (fun a => passL "OSError" (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) (zbCpW no yes ose)
theorem beComplete_wrong9 : ¬Law BeComplete (fun a => andV .none (beComplete a)) := refutedBy beComplete_iff (me1, .obj 2) zbCpW
def zbClW (r : A := no) (c : A := no) (x : A := o 4) (d : A := yes) : World := mW [("is_running", [r]), ("clear", [ok]), ("shutdown", [ok])] [("_closed", c), ("_debug", d), ("_ready", o 2), ("_scheduled", o 3), ("_default_executor", x)]
/-- A loop that runs is closed. -/
theorem beClose_wrong1 : ¬Law BeClose (fun a => hear "is_running" no (beClose a)) := refutedBy beClose_iff me1 (zbClW yes)
theorem beClose_wrong2 : ¬Law BeClose (fun a => seeA "_closed" no (beClose a)) := refutedBy beClose_iff me1 (zbClW no yes)
theorem beClose_wrong3 : ¬Law BeClose (fun a => asA "_scheduled" "_ready" (beClose a)) := refutedBy beClose_iff me1 zbClW
/-- It waits for the executor. -/
theorem beClose_wrong4 : ¬Law BeClose (fun a => argK "shutdown" (fun _ => [(cs "wait", .bool true)]) (beClose a)) := refutedBy beClose_iff me1 zbClW
theorem beClose_wrong5 : ¬Law BeClose (fun a => ns "_executor_shutdown_called" (beClose a)) := refutedBy beClose_iff me1 zbClW
theorem beClose_wrong6 : ¬Law BeClose (fun a => ns "_default_executor" (beClose a)) := refutedBy beClose_iff me1 zbClW
theorem beClose_wrong7 : ¬Law BeClose (fun a => sk "logger.debug" (beClose a)) := refutedBy beClose_iff me1 zbClW
theorem beClose_wrong8 : ¬Law BeClose (fun a => passL "RuntimeError" (beClose a)) := refutedBy beClose_iff me1 (zbClW yes)
def zbDlW (c : A := no) (r : A := no) : World := mW [("is_closed", [c]), ("is_running", [r]), ("close", [ok])] [] [("repr", [.ok (st "<L>")])]
theorem beDel_wrong1 : ¬Law BeDel (fun a => sk "warnings.warn" (beDel a)) := refutedBy beDel_iff (me1, none) zbDlW
/-- Another default -/
theorem beDel_wrong2 : ¬Law BeDel (fun a => beDel (a.1, some (dflt a.2 (.obj 5)))) := refutedBy beDel_iff (me1, none) zbDlW
theorem beDel_wrong3 : ¬Law BeDel (fun a => hear "is_running" no (beDel a)) := refutedBy beDel_iff (me1, none) (zbDlW no yes)
theorem beDel_wrong4 : ¬Law BeDel (fun a => hear "is_closed" no (beDel a)) := refutedBy beDel_iff (me1, none) (zbDlW yes)
theorem beDel_wrong5 : ¬Law BeDel (fun a => sk "close" (beDel a)) := refutedBy beDel_iff (me1, none) zbDlW
/-- _warn is not used. -/
theorem beDel_wrong6 : ¬Law BeDel (fun a => beDel (a.1, none)) := refutedBy beDel_iff (me1, some (.obj 5)) zbDlW
theorem beDel_wrong7 : ¬Law BeDel (fun a => nk "warnings.warn" (beDel a)) := refutedBy beDel_iff (me1, none) zbDlW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
