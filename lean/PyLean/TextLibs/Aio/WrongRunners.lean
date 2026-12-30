import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/runners.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Runner -/
theorem rnInit_wrong1 : ¬Law RnInitAt (fun a => setTo "_state" (stT "INITIALIZED") (rnInit a)) := refutedBy rnInit_iff (me1, none, none) w0
/-- debug is False when it is left out. -/
theorem rnInit_wrong2 : ¬Law RnInitAt (fun a => rnInit (a.1, some (dflt a.2.1 (.bool false)), a.2.2)) := refutedBy rnInit_iff (me1, none, none) w0
theorem rnInit_wrong3 : ¬Law RnInitAt (fun a => setTo "_loop_factory" .none (rnInit a)) := refutedBy rnInit_iff (me1, none, some (.obj 4)) w0
theorem rnInit_wrong4 : ¬Law RnInitAt (fun a => setTo "_interrupt_count" (.int 1) (rnInit a)) := refutedBy rnInit_iff (me1, none, none) w0
def eeW (r : A := ok) : World := mW [("_lazy_init", [r]), ("close", [r])] [("_loop", o 3)]
theorem rnEnter_wrong1 : ¬Law RnEnterAt (fun a => sk "_lazy_init" (rnEnter a)) := refutedBy rnEnter_iff me1 eeW
theorem rnEnter_wrong2 : ¬Law RnEnterAt (fun a => andV .none (rnEnter a)) := refutedBy rnEnter_iff me1 eeW
theorem rnEnter_wrong3 : ¬Law RnEnterAt (fun a => passL "OSError" (rnEnter a)) := refutedBy rnEnter_iff me1 (eeW ose)
theorem rnExit_wrong1 : ¬Law RnExitAt (fun a => sk "close" (rnExit a)) := refutedBy rnExit_iff oseE.1 eeW
/-- An exception of the block is swallowed. -/
theorem rnExit_wrong2 : ¬Law RnExitAt (fun a => andV (.bool true) (rnExit a)) := refutedBy rnExit_iff oseE.1 eeW
theorem rnExit_wrong3 : ¬Law RnExitAt (fun a => passL "OSError" (rnExit a)) := refutedBy rnExit_iff oseE.1 (eeW ose)
theorem rnLoop_wrong1 : ¬Law RnLoopAt (fun a => sk "_lazy_init" (rnLoop a)) := refutedBy rnLoop_iff me1 eeW
theorem rnLoop_wrong2 : ¬Law RnLoopAt (fun a => andV .none (rnLoop a)) := refutedBy rnLoop_iff me1 eeW
theorem rnLoop_wrong3 : ¬Law RnLoopAt (fun a => passL "OSError" (rnLoop a)) := refutedBy rnLoop_iff me1 (eeW ose)
def clW (st : A := sA "INITIALIZED") (se : A := yes) (c : A := ok) : World := mW [("run_until_complete", [ok]), ("shutdown_asyncgens", [o 6]), ("shutdown_default_executor", [o 7]), ("close", [ok])] [("_state", st), ("_loop", o 3), ("_set_event_loop", se)] [("_cancel_all_tasks", [c])]
/-- The loop stays open after an exception. -/
theorem rnClose_wrong1 : ¬Law RnCloseAt (fun a => do if (← rd a "_state") = stT "INITIALIZED" then do let l ← rd a "_loop"; let _ ← rnEnd l; let _ ← rnGone a l []; return .none else return .none) := refutedBy rnClose_iff me1 (clW (c := ose))
theorem rnClose_wrong2 : ¬Law RnCloseAt (fun a => seeA "_state" (sA "INITIALIZED") (rnClose a)) := refutedBy rnClose_iff me1 (clW (sA "CREATED"))
/-- The loop of the thread is taken away also when it is not the runner's. -/
theorem rnClose_wrong3 : ¬Law RnCloseAt (fun a => seeA "_set_event_loop" yes (rnClose a)) := refutedBy rnClose_iff me1 (clW (se := no))
theorem rnClose_wrong4 : ¬Law RnCloseAt (fun a => argM "shutdown_default_executor" (fun _ => []) (rnClose a)) := refutedBy rnClose_iff me1 clW
theorem rnClose_wrong5 : ¬Law RnCloseAt (fun a => ns "_state" (rnClose a)) := refutedBy rnClose_iff me1 clW
theorem rnClose_wrong6 : ¬Law RnCloseAt (fun a => passL "OSError" (rnClose a)) := refutedBy rnClose_iff me1 (clW (c := ose))
theorem rnClose_wrong7 : ¬Law RnCloseAt (fun a => sk "_cancel_all_tasks" (rnClose a)) := refutedBy rnClose_iff me1 clW
def lzW (st : A := sA "CREATED") (d : A := nn) (f : A := nn) (se : A := no) : World := mW [("_loop_factory", [o 9]), ("set_debug", [ok])] [("_state", st), ("_debug", d), ("_set_event_loop", se), ("_loop", o 3)] [("events.new_event_loop", [o 3]), ("contextvars.copy_context", [o 7])]
  |> fun w => ⟨fun c s => if c.fn = cs "getattr" ∧ nthV c.args 1 = .str (cs "_loop_factory") then (f, s.attrs) else w.run c s, w.2⟩
theorem rnLazy_wrong1 : ¬Law RnLazyAt (fun a => seeA "_state" (sA "CREATED") (rnLazy a)) := refutedBy rnLazy_iff me1 (lzW (sA "CLOSED"))
/-- A second call makes a second loop. -/
theorem rnLazy_wrong2 : ¬Law RnLazyAt (fun a => seeA "_state" (sA "CREATED") (rnLazy a)) := refutedBy rnLazy_iff me1 (lzW (sA "INITIALIZED"))
theorem rnLazy_wrong3 : ¬Law RnLazyAt (fun a => sk "events.set_event_loop" (rnLazy a)) := refutedBy rnLazy_iff me1 lzW
/-- debug=False leaves the loop as it is. -/
theorem rnLazy_wrong4 : ¬Law RnLazyAt (fun a => sk "set_debug" (rnLazy a)) := refutedBy rnLazy_iff me1 (lzW (d := .ok (.bool false)))
theorem rnLazy_wrong5 : ¬Law RnLazyAt (fun a => seeA "_loop_factory" nn (rnLazy a)) := refutedBy rnLazy_iff me1 (lzW (f := .ok (mth "_loop_factory")))
theorem rnLazy_wrong6 : ¬Law RnLazyAt (fun a => ns "_context" (rnLazy a)) := refutedBy rnLazy_iff me1 lzW
def siW (n : A := int 1) (d : A := no) : World := mW [("done", [d]), ("cancel", [ok]), ("call_soon_threadsafe", [ok])] [("_interrupt_count", n), ("_loop", o 3)]
def siA : SigArgs := ⟨me1, .int 2, .none, .obj 5⟩
/-- The second Ctrl-C cancels too. -/
theorem rnSigint_wrong1 : ¬Law RnSigintAt (fun a => seeA "_interrupt_count" (int 1) (rnSigint a)) := refutedBy rnSigint_iff siA (siW (int 2))
theorem rnSigint_wrong2 : ¬Law RnSigintAt (fun a => hear "done" no (rnSigint a)) := refutedBy rnSigint_iff siA (siW (d := yes))
/-- The loop is not woken. -/
theorem rnSigint_wrong3 : ¬Law RnSigintAt (fun a => sk "call_soon_threadsafe" (rnSigint a)) := refutedBy rnSigint_iff siA siW
theorem rnSigint_wrong4 : ¬Law RnSigintAt (fun a => passL "KeyboardInterrupt" (rnSigint a)) := refutedBy rnSigint_iff siA (siW (int 2))
theorem rnSigint_wrong5 : ¬Law RnSigintAt (fun a => ns "_interrupt_count" (rnSigint a)) := refutedBy rnSigint_iff siA siW
theorem lamNone_wrong1 : ¬Law LamNoneAt (fun _ => return .bool true) := refutedBy lamNone_iff () w0
theorem lamNone_wrong2 : ¬Law LamNoneAt (fun _ => fail kiX) := refutedBy lamNone_iff () w0
theorem lamNone_wrong3 : ¬Law LamNoneAt (fun _ => do let _ ← fn "events.get_running_loop"; return .none) := refutedBy lamNone_iff () w0
def awW (r : A := o 9) : World := slW [] [("await", [r])]
theorem wrapAw_wrong1 : ¬Law WrapAwAt (fun a => andV .none (wrapAw a)) := refutedBy wrapAw_iff (.obj 5, true) awW
theorem wrapAw_wrong2 : ¬Law WrapAwAt (fun a => wrapAw (a.1, true)) := refutedBy wrapAw_iff (.obj 5, false) awW
theorem wrapAw_wrong3 : ¬Law WrapAwAt (fun a => passL "CancelledError" (wrapAw a)) := refutedBy wrapAw_iff (.obj 5, true) (awW canc)
theorem wrapAw_wrong4 : ¬Law WrapAwAt (fun a => if a.2 = true then return a.1 else wrapAw a) := refutedBy wrapAw_iff (.obj 5, true) awW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
