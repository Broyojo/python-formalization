import PyLean.TextLibs.Cp.Wrong

/-! Lib/concurrent/futures/process.py: wrong functions that the laws of Cp/Executor.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _check_system_limits -/
def G3 : List String := ["process._system_limits_checked", "process._system_limited"]
def clW (n : A := int 5) (imp : A := ok) : World := slW [] [("import", [imp]), ("os.sysconf", [n])]
/-- The answer is not kept for the next call. -/
theorem checkLimits_wrong1 : ¬Law CheckLimitsAt (fun _ => do
    let n ← fn "os.sysconf" [st "SC_SEM_NSEMS_MAX"]; if (← lift (leastI n 256)) = true then return .none else fail (noImplX (cs "system provides too few semaphores (5 available, 256 necessary)"))) :=
  no_lawG checkLimits_iff G3 40 () clW gS (by decide +kernel)
/-- An unlimited number, -1, is too few. -/
theorem checkLimits_wrong2 : ¬Law CheckLimitsAt (fun a => hear "os.sysconf" (int (-2)) (checkLimits a)) := no_lawG checkLimits_iff G3 40 () (clW (int (-1))) gS (by decide +kernel)
/-- 256 is too few. -/
theorem checkLimits_wrong3 : ¬Law CheckLimitsAt (fun a => hear "os.sysconf" (int 255) (checkLimits a)) := no_lawG checkLimits_iff G3 40 () (clW (int 256)) gS (by decide +kernel)
/-- The second call does not refuse. -/
theorem checkLimits_wrong4 : ¬Law CheckLimitsAt (fun a => do if (← is (← lift (gP "_system_limits_checked"))) = true then return .none else checkLimits a) := no_lawG checkLimits_iff G3 40 () clW (gS false true (st "few")) (by decide +kernel)
theorem checkLimits_wrong5 : ¬Law CheckLimitsAt (fun a => passL "NotImplementedError" (checkLimits a)) := no_lawG checkLimits_iff G3 40 () (clW (imp := err "ImportError")) gS (by decide +kernel)
theorem checkLimits_wrong6 : ¬Law CheckLimitsAt (fun a => hear "os.sysconf" (err "OSError") (checkLimits a)) := no_lawG checkLimits_iff G3 40 () (clW (err "ValueError")) gS (by decide +kernel)

/-! ### _chain_from_iterable_of_lists: one next() of it -/
deriving instance DecidableEq for Place, Gen, Out
def lists : Gen := ⟨.start (V.list [listV [], listV [.int 1, .int 2], listV [.int 3]]), []⟩
/-- What next() does behind the empty list: 1, and the second list has only its last member. -/
example : ((chainNext lists).run 9 w0 s0).map (·.1) = some (.ok (.gave (.int 1), ⟨.at (.inl [listV [.int 3]]) (some (.inl [.int 2])), [[], [.int 2]]⟩)) := by decide +kernel
/-- The members of a list come from the last on. -/
theorem chainNext_wrong1 : ¬Law ChainNextAt (fun _ => return (.gave (.int 2), ⟨.at (.inl [listV [.int 3]]) (some (.inl [.int 1])), [[], [.int 1]]⟩)) := refutedBy chainNext_iff lists w0
/-- An empty list is the end. -/
theorem chainNext_wrong2 : ¬Law ChainNextAt (fun _ => return (.ended, ⟨.over, [[]]⟩)) := refutedBy chainNext_iff lists w0
/-- The lists themselves are given. -/
theorem chainNext_wrong3 : ¬Law ChainNextAt (fun _ => return (.gave (listV [.int 1, .int 2]), ⟨.at (.inl [listV [.int 3]]) none, [[], [.int 1, .int 2]]⟩)) := refutedBy chainNext_iff lists w0
/-- After the end it begins again. -/
theorem chainNext_wrong4 : ¬Law ChainNextAt (fun g => match g.place with | .over => chainNext lists | _ => chainNext g) := refutedBy chainNext_iff ⟨.over, []⟩ w0
def badTurn : World := slW [] [("iter", [o 6]), ("next", [o 7]), ("reverse", [err "StopIteration"])]
/-- A StopIteration of the inside is the end. -/
theorem chainNext_wrong5 : ¬Law ChainNextAt (fun g => do let r ← chainNext g; match r.1 with | .raised _ => return (.ended, r.2) | _ => return r) := refutedBy chainNext_iff ⟨.start (.obj 5), []⟩ badTurn
/-- The lists stay as they were. -/
theorem chainNext_wrong6 : ¬Law ChainNextAt (fun g => do let r ← chainNext g; return (r.1, { r.2 with lists := [[], [.int 1, .int 2]] })) := refutedBy chainNext_iff lists w0
/-- Behind an exception it goes on with the next element. -/
theorem chainNext_wrong7 : ¬Law ChainNextAt (fun g => do let r ← chainNext g; match r.1 with | .raised _ => return (r.1, ⟨.at (.inr (.obj 6)) none, r.2.lists⟩) | _ => return r) := refutedBy chainNext_iff ⟨.start (.obj 5), []⟩ badTurn

/-! ### ProcessPoolExecutor.__init__ -/
def piA (n : Option V := none) (i : Option V := none) (m : Option V := none) (c : Option V := none) : PoolArgs := ⟨me1, n, c, i, none, m⟩
def ppW (cpu : A := int 4) (plat : String := "linux") (start : String := "spawn") (call : A := yes) (n : A := int 4) : World :=
  slW [("platform", txt plat), ("_max_workers", n)] [("os.process_cpu_count", [cpu]), ("mp.get_context", [o 20]), ("get_start_method", [txt start]), ("callable", [call]), ("_ThreadWakeup", [o 21]), ("_SafeQueue", [o 22]), ("SimpleQueue", [o 23]), ("queue.Queue", [o 24]), ("threading.Lock", [o 25]), ("threading.Semaphore", [o 26])]
theorem poolInit_wrong1 : ¬Law PoolInitAt (fun a => sk "_check_system_limits" (poolInit a)) := refutedBy poolInit_iff piA ppW
theorem poolInit_wrong2 : ¬Law PoolInitAt (fun a => poolInit { a with maxWorkers := some (dflt a.maxWorkers (.int 1)) }) := refutedBy poolInit_iff piA ppW
/-- 61 is refused on Windows, or 62 is not; no text of the message is another. -/
theorem poolInit_wrong3 : ¬Law PoolInitAt (fun a => seeA "platform" (txt "linux") (poolInit a)) := refutedBy poolInit_iff (piA (some (.int 62))) (ppW (plat := "win32"))
theorem poolInit_wrong4 : ¬Law PoolInitAt (fun a => poolInit { a with maxWorkers := a.maxWorkers.map fun _ => .int 1 }) := refutedBy poolInit_iff (piA (some (.int 0))) ppW
/-- Without the number of processors there are no workers. -/
theorem poolInit_wrong5 : ¬Law PoolInitAt (fun a => setTo "_max_workers" .none (poolInit a)) := refutedBy poolInit_iff piA (ppW (cpu := ok))
/-- With max_tasks_per_child the context of the platform is taken, which may fork. -/
theorem poolInit_wrong6 : ¬Law PoolInitAt (fun a => argF "mp.get_context" (fun _ => []) (poolInit a)) := refutedBy poolInit_iff (piA none none (some (.int 3))) ppW
theorem poolInit_wrong7 : ¬Law PoolInitAt (fun a => hear "callable" yes (poolInit a)) := refutedBy poolInit_iff (piA none (some (.int 3))) (ppW (call := no))
theorem poolInit_wrong8 : ¬Law PoolInitAt (fun a => hear "get_start_method" (txt "spawn") (poolInit a)) := refutedBy poolInit_iff (piA none none (some (.int 3)) (some (.obj 9))) (ppW (start := "fork"))
/-- max_tasks_per_child 0 is None. -/
theorem poolInit_wrong9 : ¬Law PoolInitAt (fun a => poolInit { a with maxTasks := if a.maxTasks = some (.int 0) then none else a.maxTasks }) := refutedBy poolInit_iff (piA none none (some (.int 0)) (some (.obj 9))) ppW
/-- The queue has no room for one call more than there are workers. -/
theorem poolInit_wrong10 : ¬Law PoolInitAt (fun a => argK "_SafeQueue" (fun l => l.map fun p => if p.1 = cs "max_size" then (p.1, .int 4) else p) (poolInit a)) := refutedBy poolInit_iff piA ppW
theorem poolInit_wrong11 : ¬Law PoolInitAt (fun a => setTo "_initargs" .none (poolInit a)) := refutedBy poolInit_iff piA ppW
theorem poolInit_wrong12 : ¬Law PoolInitAt (fun a => ns "_ignore_epipe" (poolInit a)) := refutedBy poolInit_iff piA ppW

/-! ### The start of the thread and of the workers -/
def smW (t : A := ok) (safe : A := yes) : World := ⟨fun c s => (if isAttr "_executor_manager_thread" c = true then (if (s.log.any fun d => decide (d.fn = cs "setattr")) = true then o 9 else t) else ((slW [("_safe_to_dynamically_spawn_children", safe)] [("_ExecutorManagerThread", [o 9])]).run c s).1, s.attrs), fun _ _ => ([], none)⟩
/-- A second submit() starts a second thread. -/
theorem startManager_wrong1 : ¬Law StartManagerAt (fun o => do let t ← fn "_ExecutorManagerThread" [o]; let _ ← sets o "_executor_manager_thread" t; let _ ← me t "start"; return .none) := refutedBy startManager_iff me1 (smW (o 8))
/-- The workers are started behind the thread. -/
theorem startManager_wrong2 : ¬Law StartManagerAt (fun a => sk "_launch_processes" (startManager a)) := refutedBy startManager_iff me1 (smW ok no)
/-- The end of the interpreter does not know the thread. -/
theorem startManager_wrong3 : ¬Law StartManagerAt (fun a => sk "[]=" (startManager a)) := refutedBy startManager_iff me1 smW
theorem startManager_wrong4 : ¬Law StartManagerAt (fun a => sk "start" (startManager a)) := refutedBy startManager_iff me1 smW
def ajW (procs : A := o 12) (n : A := int 1) (idle : A := no) (safe : A := yes) (t : A := ok) (force : A := no) : World :=
  slW [("_processes", procs), ("_max_workers", int 2), ("_safe_to_dynamically_spawn_children", safe), ("_executor_manager_thread", t), ("_force_shutting_down", force)] [("acquire", [idle]), ("len", [n])]
/-- A worker without work is not used. -/
theorem adjustCount_wrong1 : ¬Law AdjustCountAt (fun a => hear "acquire" no (adjustCount a)) := refutedBy adjustCount_iff me1 (ajW (idle := yes))
theorem adjustCount_wrong2 : ¬Law AdjustCountAt (fun a => seeA "_max_workers" (int 3) (adjustCount a)) := refutedBy adjustCount_iff me1 (ajW (n := int 2))
/-- It would wait for a worker. -/
theorem adjustCount_wrong3 : ¬Law AdjustCountAt (fun a => nk "acquire" (adjustCount a)) := refutedBy adjustCount_iff me1 ajW
theorem adjustCount_wrong4 : ¬Law AdjustCountAt (fun a => seeA "_safe_to_dynamically_spawn_children" yes (adjustCount a)) := refutedBy adjustCount_iff me1 (ajW (safe := no) (t := o 5))
theorem adjustCount_wrong5 : ¬Law AdjustCountAt (fun a => seeA "_force_shutting_down" no (adjustCount a)) := refutedBy adjustCount_iff me1 (ajW (force := yes))
/-- After shutdown() it is a TypeError. -/
theorem adjustCount_wrong6 : ¬Law AdjustCountAt (fun a => seeA "_processes" (o 12) (adjustCount a)) := refutedBy adjustCount_iff me1 (ajW (procs := ok))
def laW (t : A := ok) (n : A := int 1) (m : A := int 3) : World := slW [("_executor_manager_thread", t), ("_processes", o 12), ("_max_workers", m)] [("len", [n])]
/-- The workers that there are do not count. -/
theorem launchAll_wrong1 : ¬Law LaunchAllAt (fun a => hear "len" (int 0) (launchAll a)) := refutedBy launchAll_iff me1 laW
theorem launchAll_wrong2 : ¬Law LaunchAllAt (fun a => seeA "_max_workers" (int 4) (launchAll a)) := refutedBy launchAll_iff me1 laW
theorem launchAll_wrong3 : ¬Law LaunchAllAt (fun a => seeA "_executor_manager_thread" ok (launchAll a)) := refutedBy launchAll_iff me1 (laW (o 5))
theorem launchAll_wrong4 : ¬Law LaunchAllAt (fun a => sk "_spawn_process" (launchAll a)) := refutedBy launchAll_iff me1 laW
theorem spawnProcess_wrong1 : ¬Law SpawnProcessAt (fun a => argF "_spawn_worker" (·.take 5) (spawnProcess a)) := refutedBy spawnProcess_iff me1 w0
theorem spawnProcess_wrong2 : ¬Law SpawnProcessAt (fun a => asA "_call_queue" "_result_queue" (spawnProcess a)) := refutedBy spawnProcess_iff me1 w0
theorem spawnProcess_wrong3 : ¬Law SpawnProcessAt (fun a => sk "_spawn_worker" (spawnProcess a)) := refutedBy spawnProcess_iff me1 w0
theorem spawnProcess_wrong4 : ¬Law SpawnProcessAt (fun a => passL "OSError" (spawnProcess a)) := refutedBy spawnProcess_iff me1 (slW [] [("_spawn_worker", [ose])])

/-! ### submit and map -/
def suA : SubmitArgs := ⟨me1, .obj 2, [.int 7], [(cs "k", .int 8)]⟩
def suW (broken : A := no) (down : A := no) (safe : A := no) : World := slW [("_broken", broken), ("_shutdown_thread", down), ("_queue_count", int 3), ("_pending_work_items", o 10), ("_safe_to_dynamically_spawn_children", safe)] [("_base.Future", [o 5]), ("_WorkItem", [o 6])]
macro "badS" i:term:max w:term:max : term => `(no_lawG $i [] 40 suA $w gS (by decide +kernel))
theorem submit_wrong1 : ¬Law SubmitAt (fun a => submitM { a with kwargs := [] }) := badS submitM_iff suW
theorem submit_wrong2 : ¬Law SubmitAt (fun a => seeA "_broken" no (submitM a)) := badS submitM_iff (suW (txt "x broke"))
/-- After shutdown() items are still taken. -/
theorem submit_wrong3 : ¬Law SubmitAt (fun a => seeA "_shutdown_thread" no (submitM a)) := badS submitM_iff (suW no yes)
theorem submit_wrong4 : ¬Law SubmitAt (fun a => sk "wakeup" (submitM a)) := badS submitM_iff suW
/-- The number of the next item is the same. -/
theorem submit_wrong5 : ¬Law SubmitAt (fun a => ns "_queue_count" (submitM a)) := badS submitM_iff suW
/-- The item is given, not the future. -/
theorem submit_wrong6 : ¬Law SubmitAt (fun a => andV (.obj 6) (submitM a)) := badS submitM_iff suW
theorem submit_wrong7 : ¬Law SubmitAt (fun a => sk "_adjust_process_count" (submitM a)) := badS submitM_iff (suW no no yes)
theorem submit_wrong8 : ¬Law SubmitAt (fun a => sk "with" (submitM a)) := badS submitM_iff suW
/-- The end of the interpreter is not looked at. -/
theorem submit_wrong9 : ¬Law SubmitAt (fun a => ⟨fun n w s => (submitM a).run n w (s.put [(cs "process._global_shutdown", .bool false)]), fun l h => (submitM a).mono l h⟩) := no_lawG submitM_iff [] 40 suA suW (gS true) (by decide +kernel)
def maA (c : Option V := none) (t : Option V := none) : MapArgs := ⟨me1, .obj 2, [.obj 3, .obj 4], t, c, none⟩
def maW : World := slW [] [("partial", [o 11]), ("zip", [o 12]), ("itertools.batched", [o 13]), ("super().map", [o 14]), ("_chain_from_iterable_of_lists", [o 15])]
theorem map_wrong1 : ¬Law MapAt (fun a => mapM { a with chunksize := some (dflt a.chunksize (.int 0)) }) := refutedBy mapM_iff maA maW
theorem map_wrong2 : ¬Law MapAt (fun a => mapM { a with chunksize := a.chunksize.map fun v => if v = .int 0 then .int 1 else v }) := refutedBy mapM_iff (maA (some (.int 0))) maW
theorem map_wrong3 : ¬Law MapAt (fun a => mapM { a with timeout := none }) := refutedBy mapM_iff (maA none (some (.int 9))) maW
theorem map_wrong4 : ¬Law MapAt (fun a => mapM { a with iterables := a.iterables.take 1 }) := refutedBy mapM_iff maA maW
/-- The chunks are given, not their members. -/
theorem map_wrong5 : ¬Law MapAt (fun a => sk "_chain_from_iterable_of_lists" (andV (.obj 14) (mapM a))) := refutedBy mapM_iff maA maW
theorem map_wrong6 : ¬Law MapAt (fun a => argK "super().map" (fun l => l.take 1) (mapM a)) := refutedBy mapM_iff maA maW

/-! ### shutdown, _force_shutdown, terminate_workers, kill_workers -/
def dnA (t : Option V := none) (c : Option V := none) : DownArgs := ⟨me1, t, c⟩
theorem shutDown_wrong1 : ¬Law ShutDownAt (fun a => shutDown { a with wait := some (dflt a.wait (.bool false)) }) := refutedBy shutDown_iff dnA w0
theorem shutDown_wrong2 : ¬Law ShutDownAt (fun a => shutDown { a with cancel := none }) := refutedBy shutDown_iff (dnA none (some (.bool true))) w0
/-- wait=False waits. -/
theorem shutDown_wrong3 : ¬Law ShutDownAt (fun a => shutDown { a with wait := none }) := refutedBy shutDown_iff (dnA (some (.bool false))) w0
theorem shutDown_wrong4 : ¬Law ShutDownAt (fun a => sk "wakeup" (shutDown a)) := refutedBy shutDown_iff dnA w0
theorem shutDown_wrong5 : ¬Law ShutDownAt (fun a => ns "_processes" (shutDown a)) := refutedBy shutDown_iff dnA w0
theorem shutDown_wrong6 : ¬Law ShutDownAt (fun a => sk "close" (shutDown a)) := refutedBy shutDown_iff dnA w0
/-- A second shutdown() uses None. -/
theorem shutDown_wrong7 : ¬Law ShutDownAt (fun a => seeA "_executor_manager_thread_wakeup" (o 9) (shutDown a)) := refutedBy shutDown_iff dnA (slW [("_executor_manager_thread_wakeup", ok)])
def foW (alive : List A := [yes, no]) (e : A := ok) : World := slW [] [("copy", [o 12]), ("values", [tuple [.obj 41, .obj 42]]), ("is_alive", alive), ("terminate", [e]), ("kill", [e])]
def T1 : V × V := (me1, st "terminate")
theorem forceDown_wrong1 : ¬Law ForceDownAt (fun a => forceDown (a.1, st "kill")) := refutedBy forceDown_iff T1 foW
/-- Another operation does nothing. -/
theorem forceDown_wrong2 : ¬Law ForceDownAt (fun a => passL "ValueError" (forceDown a)) := refutedBy forceDown_iff (me1, st "stop") foW
/-- A worker that has ended meanwhile is an error. -/
theorem forceDown_wrong3 : ¬Law ForceDownAt (fun a => hear "terminate" (err "OSError") (forceDown a)) := refutedBy forceDown_iff T1 (foW [yes] (err "ProcessLookupError"))
theorem forceDown_wrong4 : ¬Law ForceDownAt (fun a => hear "is_alive" yes (forceDown a)) := refutedBy forceDown_iff T1 foW
theorem forceDown_wrong5 : ¬Law ForceDownAt (fun a => ns "_force_shutting_down" (forceDown a)) := refutedBy forceDown_iff T1 foW
/-- It waits, and the items are not cancelled. -/
theorem forceDown_wrong6 : ¬Law ForceDownAt (fun a => nk "shutdown" (forceDown a)) := refutedBy forceDown_iff T1 foW
/-- The dict is not copied, and shutdown() sets it to None. -/
theorem forceDown_wrong7 : ¬Law ForceDownAt (fun a => sk "copy" (forceDown a)) := refutedBy forceDown_iff T1 foW
/-- terminate_workers() -/
theorem forceTerminate_wrong1 : ¬Law (ForceByAt "terminate") (fun o => forceBy "kill" o) := refutedBy forceBy_iff me1 w0
theorem forceTerminate_wrong2 : ¬Law (ForceByAt "terminate") (fun o => nk "_force_shutdown" (forceBy "terminate" o)) := refutedBy forceBy_iff me1 w0
theorem forceTerminate_wrong3 : ¬Law (ForceByAt "terminate") (fun o => andV .none (forceBy "terminate" o)) := refutedBy forceBy_iff me1 (slW [] [("_force_shutdown", [o 5])])
/-- kill_workers() -/
theorem forceKill_wrong1 : ¬Law (ForceByAt "kill") (fun o => forceBy "terminate" o) := refutedBy forceBy_iff me1 w0
theorem forceKill_wrong2 : ¬Law (ForceByAt "kill") (fun o => nk "_force_shutdown" (forceBy "kill" o)) := refutedBy forceBy_iff me1 w0
theorem forceKill_wrong3 : ¬Law (ForceByAt "kill") (fun o => passL "OSError" (forceBy "kill" o)) := refutedBy forceBy_iff me1 (slW [] [("_force_shutdown", [ose])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
