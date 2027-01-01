import PyLean.TextLibs.Aio.Stagger
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/staggered.py: wrong functions that the laws of Aio/Stagger.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def sgN : List String := ["loop", "delay", "parent_task", "enum_coro_fns", "winner_result", "winner_index", "unhandled_exceptions", "exceptions", "running_tasks", "on_completed_fut"]
/-- A set is gone through in the order in which its members came in. With an await that ends well the variables ch get new values. -/
def sgW (b : World) (ch : Names) : World := ⟨fun c s => if c.fn = cs "the order of a set" then (.ok (c.args.headD .none), s.attrs) else
  match b.run c s with | (.ok v, t) => if c.fn = cs "await" then (.ok v, (S.put ⟨t, []⟩ ch).attrs) else (.ok v, t) | r => r, fun _ _ => ([], none)⟩
def sgM : List (String × List A) := [("create_task", [o 20]), ("add_done_callback", [ok]), ("set", [ok]), ("create_future", [o 30]), ("cancel", [ok]), ("wait", [o 31]), ("done", [no]), ("set_result", [ok]), ("cancelled", [no]), ("exception", [.ok oseV])]
def sgF : List (String × List A) := [("locks.Event", [o 40, o 41]), ("futures.future_add_to_awaited_by", [ok]), ("futures.future_discard_from_awaited_by", [ok]), ("events.get_running_loop", [o 9]), ("tasks.current_task", [o 7]), ("tasks.wait_for", [o 32]), ("exc.args", [.ok (V.list [st "x"])]), ("ExceptionGroup", [.ok (excObj (builtinX "ExceptionGroup" [] (cs "x")))])]
def sgL (k : Int) (l : List V) : V := .dict (V.list [.int 0, .int k, V.list l])
/-- Two functions; while staggered_race() waits, the second one wins, and the tasks end. -/
def raceD : Names := [(cs "running_tasks", .nil), (cs "winner_index", .int 1), (cs "winner_result", .obj 77), (cs "exceptions", sgL 1 [oseV, .none])]
def raceW (aw : List A := [ok]) (ch : Names := raceD) (ms : List (String × List A) := []) : World := sgW (mW (ms ++ sgM) [] (("await", aw) :: sgF)) ch
def raceA : RaceBy := ⟨V.list [.obj 11, .obj 12], .none, some me1⟩

/-! ### staggered_race() -/
/-- The running loop is not asked for. -/
theorem srRace_wrong1 : ¬Law SrRace (fun a => srRace { a with loop := some (dflt a.loop (.obj 8)) }) := no_lawG srRace_iff sgN 60 ({ raceA with loop := none }) raceW s0 (by decide +kernel)
/-- None as the delay is 0. -/
theorem srRace_wrong2 : ¬Law SrRace (fun a => srRace { a with delay := .int 0 }) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- The functions are not kept. -/
theorem srRace_wrong3 : ¬Law SrRace (fun a => srRace { a with fns := V.nil }) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- The first coroutine waits for another one. -/
theorem srRace_wrong4 : ¬Law SrRace (fun a => argM "create_task" (fun _ => [oneCoro (.obj 40) (.obj 41)]) (srRace a)) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
theorem srRace_wrong5 : ¬Law SrRace (fun a => sk "futures.future_add_to_awaited_by" (srRace a)) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
theorem srRace_wrong6 : ¬Law SrRace (fun a => sk "add_done_callback" (srRace a)) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
theorem srRace_wrong7 : ¬Law SrRace (fun a => sk "set" (srRace a)) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- A cancellation from outside is dropped. -/
theorem srRace_wrong8 : ¬Law SrRace (fun a => passL "CancelledError" (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [canc, ok]) s0 (by decide +kernel)
/-- The message of cancel() is lost. -/
theorem srRace_wrong9 : ¬Law SrRace (fun a => argM "cancel" (fun _ => []) (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [canc, ok]) s0 (by decide +kernel)
/-- The tasks go on when staggered_race() is cancelled. -/
theorem srRace_wrong10 : ¬Law SrRace (fun a => sk "cancel" (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [canc, ok]) s0 (by decide +kernel)
/-- An error of run_one_coro() is not told. -/
theorem srRace_wrong11 : ¬Law SrRace (fun a => passL "ExceptionGroup" (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [ok] [(cs "running_tasks", .nil), (cs "unhandled_exceptions", sgL 2 [oseV])]) s0 (by decide +kernel)
theorem srRace_wrong12 : ¬Law SrRace (fun a => argF "ExceptionGroup" (fun l => st "race failed" :: l.drop 1) (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [ok] [(cs "running_tasks", .nil), (cs "unhandled_exceptions", sgL 2 [oseV])]) s0 (by decide +kernel)
/-- The index comes first. -/
theorem srRace_wrong13 : ¬Law SrRace (fun a => do let r ← (srRace a); let l := r.members.getD []; return V.list [nthV l 1, nthV l 0, nthV l 2]) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- The exceptions are left out. -/
theorem srRace_wrong14 : ¬Law SrRace (fun a => do let r ← (srRace a); let l := r.members.getD []; return V.list [nthV l 0, nthV l 1, V.nil]) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- A copy of the list -/
theorem srRace_wrong15 : ¬Law SrRace (fun a => do let r ← (srRace a); let n ← lift (newOf [oseV, .none]); let l := r.members.getD []; return V.list [nthV l 0, nthV l 1, n]) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
/-- The variables are not deleted. -/
theorem srRace_wrong16 : ¬Law SrRace (fun a => do let r ← (srRace a); let _ ← lift (putVars [(cs "parent_task", .obj 7)]); return r) := no_lawG srRace_iff sgN 60 raceA raceW s0 (by decide +kernel)
theorem srRace_wrong17 : ¬Law SrRace (fun a => passL "KeyboardInterrupt" (srRace a)) := no_lawG srRace_iff sgN 60 raceA (raceW [brk]) s0 (by decide +kernel)
/-- A cancelled race that waits no longer for its tasks -/
theorem srRace_wrong18 : ¬Law SrRace (fun a => do let p := a.loop.getD .none; match ← tryL (srRace a) ["CancelledError"] with | .inl e => let _ ← me p "create_future" [] []; fail e | .inr v => return v) := no_lawG srRace_iff sgN 60 raceA (raceW [canc, ok]) s0 (by decide +kernel)

/-! ### run_one_coro() -/
/-- One function is left, and another task runs. -/
def oneS (e : Names := []) : S := (have_ [("loop", me1), ("delay", .int 5), ("parent_task", .obj 7), ("enum_coro_fns", enumV 1 (.inl [.obj 11])), ("winner_result", .none), ("winner_index", .none), ("unhandled_exceptions", sgL 2 []), ("exceptions", sgL 1 [oseV]), ("running_tasks", V.list [.obj 21, .obj 7]), ("on_completed_fut", .none)]).put e
def oneW (aw : List A := [ok, ok, o 60]) : World := sgW (mW sgM [] (("", [o 50]) :: ("await", aw) :: sgF)) []
def oneA : V × V := (.obj 2, .obj 3)
theorem srOne_wrong1 : ¬Law SrOne (fun a => sk "wait" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- The delay is not waited for. -/
theorem srOne_wrong2 : ¬Law SrOne (fun a => srOne (a.1, .none)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- Another delay -/
theorem srOne_wrong3 : ¬Law SrOne (fun a => argF "tasks.wait_for" (fun l => l.take 1 ++ [.none]) (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- Any error of the wait is dropped. -/
theorem srOne_wrong4 : ¬Law SrOne (fun a => passL "OSError" (srOne a)) := no_lawG srOne_iff sgN 60 oneA (oneW [ok, ose]) oneS (by decide +kernel)
/-- The end of the delay is an error. -/
theorem srOne_wrong5 : ¬Law SrOne (fun a => do let _ ← (srOne a); fail (builtinX "TimeoutError" ["OSError"] [])) := no_lawG srOne_iff sgN 60 oneA (oneW [ok, oops "TimeoutError" ["OSError"], ok]) oneS (by decide +kernel)
/-- The next one does not wait for this one. -/
theorem srOne_wrong6 : ¬Law SrOne (fun a => argM "create_task" (fun _ => [oneCoro (.obj 41) .none]) (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
theorem srOne_wrong7 : ¬Law SrOne (fun a => sk "futures.future_add_to_awaited_by" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
theorem srOne_wrong8 : ¬Law SrOne (fun a => sk "add_done_callback" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
theorem srOne_wrong9 : ¬Law SrOne (fun a => sk "set" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- SystemExit is taken for a failure. -/
theorem srOne_wrong10 : ¬Law SrOne (fun a => passL "SystemExit" (srOne a)) := no_lawG srOne_iff sgN 60 oneA (oneW [ok, ok, oops "SystemExit"]) oneS (by decide +kernel)
/-- The exception of a coroutine is not kept. -/
theorem srOne_wrong11 : ¬Law SrOne (fun a => do let r ← (srOne a); let _ ← lift (putCell "exceptions" [oseV, .none]); return r) := no_lawG srOne_iff sgN 60 oneA (oneW [ok, ok, ose]) oneS (by decide +kernel)
/-- The index is that of the failed ones. -/
theorem srOne_wrong12 : ¬Law SrOne (fun a => do let r ← (srOne a); let _ ← lift (putVars [(cs "winner_index", .int 0)]); return r) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
theorem srOne_wrong13 : ¬Law SrOne (fun a => do let r ← (srOne a); let _ ← lift (putVars [(cs "winner_result", .none)]); return r) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- The others go on. -/
theorem srOne_wrong14 : ¬Law SrOne (fun a => sk "cancel" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- The winner cancels itself too. -/
theorem srOne_wrong15 : ¬Law SrOne (fun a => hear "tasks.current_task" ok (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW oneS (by decide +kernel)
/-- A second winner is taken as well. -/
theorem srOne_wrong16 : ¬Law SrOne (fun a => passL "AssertionError" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW (oneS [(cs "winner_index", .int 0)]) (by decide +kernel)
/-- A coroutine that runs on after the end of the race is silent. -/
theorem srOne_wrong17 : ¬Law SrOne (fun a => passL "NameError" (srOne a)) := no_lawG srOne_iff sgN 60 oneA oneW (S.without oneS ["exceptions", "unhandled_exceptions", "parent_task"]) (by decide +kernel)

/-! ### task_done() -/
def doneS (l : List V := [.obj 20]) (e : Names := []) : S := (oneS ([(cs "running_tasks", V.list l), (cs "on_completed_fut", .obj 30)] ++ e))
def doneW (c : A := no) (d : A := no) (x : A := .ok oseV) : World := sgW (mW ([("cancelled", [c]), ("done", [d]), ("exception", [x])] ++ sgM) [] sgF) []
theorem srDone_wrong1 : ¬Law SrDone (fun a => sk "futures.future_discard_from_awaited_by" (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW doneS (by decide +kernel)
/-- Nobody wakes staggered_race(). -/
theorem srDone_wrong2 : ¬Law SrDone (fun a => sk "set_result" (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW doneS (by decide +kernel)
theorem srDone_wrong3 : ¬Law SrDone (fun a => argM "set_result" (fun _ => [.bool true]) (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW doneS (by decide +kernel)
/-- A future that is done gets a result again. -/
theorem srDone_wrong4 : ¬Law SrDone (fun a => hear "done" no (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) (doneW no yes) doneS (by decide +kernel)
/-- It is woken while another task runs. -/
theorem srDone_wrong5 : ¬Law SrDone (fun a => do let r ← (srDone a); let _ ← me (.obj 30) "set_result" [.none] []; return r) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW (doneS [.obj 20, .obj 21]) (by decide +kernel)
/-- The task stays in the set. -/
theorem srDone_wrong6 : ¬Law SrDone (fun a => do let r ← (srDone a); let _ ← lift (putVars [(cs "running_tasks", V.list [.obj 20])]); return r) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW doneS (by decide +kernel)
/-- The exception of the task is dropped. -/
theorem srDone_wrong7 : ¬Law SrDone (fun a => do let r ← (srDone a); let _ ← lift (putCell "unhandled_exceptions" []); return r) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW doneS (by decide +kernel)
/-- A cancelled task is asked for its exception. -/
theorem srDone_wrong8 : ¬Law SrDone (fun a => hear "cancelled" no (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) (doneW yes) doneS (by decide +kernel)
theorem srDone_wrong9 : ¬Law SrDone (fun a => passL "NameError" (srDone a)) := no_lawG srDone_iff sgN 60 (V.obj 20) doneW (S.without doneS ["exceptions", "unhandled_exceptions", "parent_task"]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
