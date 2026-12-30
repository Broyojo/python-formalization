import PyLean.TextLibs.Cp.Wrong

/-! Lib/concurrent/futures/process.py: wrong functions that the laws of Cp/Manager.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### _ExecutorManagerThread.__init__, weakref_cb and run -/
def miA : V × V := (me1, .obj 2)
theorem managerInit_wrong1 : ¬Law ManagerInitAt (fun a => ns "max_workers" (managerInit a)) := refutedBy managerInit_iff miA w0
/-- The thread holds the executor itself, which is then never collected. -/
theorem managerInit_wrong2 : ¬Law ManagerInitAt (fun a => setTo "executor_reference" a.2 (managerInit a)) := refutedBy managerInit_iff miA w0
/-- The reference has no callback: the thread is not woken up. -/
theorem managerInit_wrong3 : ¬Law ManagerInitAt (fun a => argF "weakref.ref" (·.take 1) (managerInit a)) := refutedBy managerInit_iff miA w0
theorem managerInit_wrong4 : ¬Law ManagerInitAt (fun a => sk "super().__init__" (managerInit a)) := refutedBy managerInit_iff miA w0
theorem managerInit_wrong5 : ¬Law ManagerInitAt (fun a => asA "_call_queue" "_result_queue" (managerInit a)) := refutedBy managerInit_iff miA w0
def cbA (t : Option V := none) : CbArgs := ⟨.obj 2, mth "debug", .none, t, none⟩
theorem weakrefCb_wrong1 : ¬Law WeakrefCbAt (fun a => sk "wakeup" (weakrefCb a)) := refutedBy weakrefCb_iff cbA w0
theorem weakrefCb_wrong2 : ¬Law WeakrefCbAt (fun a => weakrefCb { a with threadWakeup := none }) := refutedBy weakrefCb_iff (cbA (some (.obj 5))) w0
theorem weakrefCb_wrong3 : ¬Law WeakrefCbAt (fun a => argM "debug" (fun _ => [st "Executor collected"]) (weakrefCb a)) := refutedBy weakrefCb_iff cbA w0
theorem weakrefCb_wrong4 : ¬Law WeakrefCbAt (fun a => do let _ ← me (dflt a.threadWakeup a.wake) "wakeup"; let _ ← app (dflt a.mpUtilDebug a.debug) [st "Executor collected: triggering callback for QueueManager wakeup"]; return .none) := refutedBy weakrefCb_iff cbA w0
def tri (a b c : V) : A := tuple [a, b, c]
/-- r: what wait_result_broken_or_wakeup() gives; then the end comes when is_shutting_down() is true and no item is left. -/
def mrW (r : List A) (pid : A := .ok .none) (dead : A := ok) (down : List A := [yes]) (left : A := no) (add : List A := [ok]) (e : A := o 8) : World :=
  slW [("exit_pid", pid), ("pending_work_items", left)] [("wait_result_broken_or_wakeup", r), ("_replace_dead_worker", [dead]), ("is_shutting_down", down), ("add_call_item_to_queue", add), ("executor_reference", [e]), ("pop", [o 7])]
def none3 : A := tri .none (.bool false) .none
def got3 : A := tri (.obj 5) (.bool false) .none
theorem managerRun_wrong1 : ¬Law ManagerRunAt (fun a => sk "process_result_item" (managerRun a)) := refutedBy managerRun_iff me1 (mrW [got3])
/-- A broken pool is not ended, and the thread waits again. -/
theorem managerRun_wrong2 : ¬Law ManagerRunAt (fun a => argM "terminate_broken" (fun _ => []) (managerRun a)) := refutedBy managerRun_iff me1 (mrW [tri .none (.bool true) (.obj 9)])
/-- The worker that ended is not joined. -/
theorem managerRun_wrong3 : ¬Law ManagerRunAt (fun a => sk "join" (managerRun a)) := refutedBy managerRun_iff me1 (mrW [got3] (int 9))
/-- What _replace_dead_worker() says is left out. -/
theorem managerRun_wrong4 : ¬Law ManagerRunAt (fun a => hear "_replace_dead_worker" ok (managerRun a)) := refutedBy managerRun_iff me1 (mrW [got3] (int 9) (tuple [.none, st "m"]))
/-- The idle worker is not counted. -/
theorem managerRun_wrong5 : ¬Law ManagerRunAt (fun a => sk "release" (managerRun a)) := refutedBy managerRun_iff me1 (mrW [got3])
/-- The thread ends although items are left. -/
theorem managerRun_wrong6 : ¬Law ManagerRunAt (fun a => seeA "pending_work_items" no (managerRun a)) := refutedBy managerRun_iff me1 (mrW [none3, none3, tri .none (.bool true) (.obj 9)] (left := yes))
theorem managerRun_wrong7 : ¬Law ManagerRunAt (fun a => hear "add_call_item_to_queue" ok (managerRun a)) := refutedBy managerRun_iff me1 (mrW [none3] (add := [err "OSError"]))
/-- The dead worker is replaced without the lock. -/
theorem managerRun_wrong8 : ¬Law ManagerRunAt (fun a => sk "with" (managerRun a)) := refutedBy managerRun_iff me1 (mrW [got3] (int 9))

/-! ### _replace_dead_worker and add_call_item_to_queue -/
def rdW (locked : A := yes) (e : A := o 8) (force : A := no) (left : A := yes) (down : A := no) (n : A := int 1) (sp : A := ok) (procs : A := o 12) : World :=
  slW [("_force_shutting_down", force), ("pending_work_items", left), ("max_workers", int 2), ("processes", procs)] [("locked", [locked]), ("executor_reference", [e]), ("is_shutting_down", [down]), ("len", [n]), ("_spawn_worker", [sp]), ("format_exception", [o 9])]
/-- Without the lock it goes on. -/
theorem replaceDead_wrong1 : ¬Law ReplaceDeadAt (fun a => hear "locked" yes (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW no)
/-- One worker more than max_workers -/
theorem replaceDead_wrong2 : ¬Law ReplaceDeadAt (fun a => seeA "max_workers" (int 3) (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (n := int 2))
/-- While the pool is ended by force a new worker is made. -/
theorem replaceDead_wrong3 : ¬Law ReplaceDeadAt (fun a => seeA "_force_shutting_down" no (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (force := yes))
theorem replaceDead_wrong4 : ¬Law ReplaceDeadAt (fun a => hear "is_shutting_down" no (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (left := no) (down := yes))
/-- An executor that is gone and items that are left: nothing is said. -/
theorem replaceDead_wrong5 : ¬Law ReplaceDeadAt (fun a => andV .none (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (e := ok) (procs := no))
theorem replaceDead_wrong6 : ¬Law ReplaceDeadAt (fun a => hear "_spawn_worker" ok (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (sp := err "OSError") (procs := .ok (.dict .nil)))
/-- An exception that is no Exception is told like the others. -/
theorem replaceDead_wrong7 : ¬Law ReplaceDeadAt (fun a => hear "_spawn_worker" (err "OSError") (replaceDead a)) := refutedBy replaceDead_iff me1 (rdW (sp := brk))
def acW (full : List A := [no, yes]) (g : List A := [int 3]) (run : A := yes) : World := slW [("pending_work_items", o 10), ("fn", o 21), ("args", o 22), ("kwargs", o 23)] [("[]", [o 17]), ("full", full), ("get", g), ("set_running_or_notify_cancel", [run]), ("_CallItem", [o 9])]
theorem addCallItem_wrong1 : ¬Law AddCallItemAt (fun a => hear "set_running_or_notify_cancel" yes (addCallItem a)) := refutedBy addCallItem_iff me1 (acW (run := no))
/-- A cancelled item stays in the dict. -/
theorem addCallItem_wrong2 : ¬Law AddCallItemAt (fun a => sk "del []" (addCallItem a)) := refutedBy addCallItem_iff me1 (acW (run := no))
theorem addCallItem_wrong3 : ¬Law AddCallItemAt (fun a => argF "_CallItem" (·.drop 1) (addCallItem a)) := refutedBy addCallItem_iff me1 acW
/-- One item at a time -/
theorem addCallItem_wrong4 : ¬Law AddCallItemAt (fun o => do match ← addTurn o () with | .inl _ => return .none | .inr v => return v) := refutedBy addCallItem_iff me1 (acW [no, no, yes])
theorem addCallItem_wrong5 : ¬Law AddCallItemAt (fun a => nk "get" (addCallItem a)) := refutedBy addCallItem_iff me1 acW
/-- No id at hand is an error. -/
theorem addCallItem_wrong6 : ¬Law AddCallItemAt (fun a => hear "get" (err "OSError") (addCallItem a)) := refutedBy addCallItem_iff me1 (acW [no] [oops "Empty" ["Exception"]])

/-! ### wait_result_broken_or_wakeup, process_result_item, is_shutting_down -/
/-- The reader of the results is object 31, that of the wake-up pipe 32; both are read as _reader. -/
def wrW (ready : A) (recv : A := o 5) (closed : A := no) : World := ⟨fun c s => (if isAttr "_reader" c = true then (if c.args.take 1 = [mth "result_queue"] then o 31 else o 32) else ((slW [("_closed", closed)] [("mp.connection.wait", [ready]), ("recv", [recv]), ("values", [tuple [.obj 41]]), ("format_exception", [o 9]), ("==", [no])]).run c s).1, s.attrs), fun _ _ => ([], none)⟩
theorem waitResult_wrong1 : ¬Law WaitResultAt (fun a => sk "clear" (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 32]))
/-- A pipe that cannot be read is no broken pool. -/
theorem waitResult_wrong2 : ¬Law WaitResultAt (fun a => hear "recv" ok (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 31]) (err "EOFError"))
/-- A worker that has ended is taken for a call to wake up. -/
theorem waitResult_wrong3 : ¬Law WaitResultAt (fun a => andV (V.list [.none, .bool false, .none]) (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 41]))
/-- The ends of the workers are not waited for. -/
theorem waitResult_wrong4 : ¬Law WaitResultAt (fun a => hear "values" (tuple []) (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 32]))
theorem waitResult_wrong5 : ¬Law WaitResultAt (fun a => seeA "_closed" no (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 32]) (closed := yes))
/-- The pipe to wake up is looked at before the results. -/
theorem waitResult_wrong6 : ¬Law WaitResultAt (fun a => hear "mp.connection.wait" (tuple [.obj 32]) (waitResult a)) := refutedBy waitResult_iff me1 (wrW (tuple [.obj 31, .obj 32]))
def piW (x : A := o 7) (e : A := .ok .none) : World := slW [("exception", e), ("result", int 5), ("work_id", int 3)] [("pop", [x])]
theorem processItem_wrong1 : ¬Law ProcessItemAt (fun a => seeA "exception" ok (processItem a)) := refutedBy processItem_iff miA (piW (o 7) (o 9))
theorem processItem_wrong2 : ¬Law ProcessItemAt (fun a => argM "pop" (·.take 1) (processItem a)) := refutedBy processItem_iff miA piW
/-- An item that is gone is used. -/
theorem processItem_wrong3 : ¬Law ProcessItemAt (fun a => hear "pop" (o 7) (processItem a)) := refutedBy processItem_iff miA (piW ok)
theorem processItem_wrong4 : ¬Law ProcessItemAt (fun a => argM "set_result" (fun _ => [.none]) (processItem a)) := refutedBy processItem_iff miA piW
def sdW (e : A) : World := slW [("_shutdown_thread", no)] [("executor_reference", [e])]
theorem shuttingDown_wrong1 : ¬Law ShuttingDownAt (fun o => do let e ← me o "executor_reference"; if e = .none then return .bool true else do let v ← rd e "_shutdown_thread"; return v) :=
  no_lawG shuttingDown_iff [] 40 me1 (sdW (o 8)) (gS true) (by decide +kernel)
theorem shuttingDown_wrong2 : ¬Law ShuttingDownAt (fun a => andV (.bool false) (shuttingDown a)) := no_lawG shuttingDown_iff [] 40 me1 (sdW ok) gS (by decide +kernel)
theorem shuttingDown_wrong3 : ¬Law ShuttingDownAt (fun a => andV (.bool true) (shuttingDown a)) := no_lawG shuttingDown_iff [] 40 me1 (sdW (o 8)) gS (by decide +kernel)
theorem shuttingDown_wrong4 : ¬Law ShuttingDownAt (fun a => asA "_shutdown_thread" "_force_shutting_down" (shuttingDown a)) := no_lawG shuttingDown_iff [] 40 me1 (sdW (o 8)) gS (by decide +kernel)

/-! ### _terminate_broken and terminate_broken -/
def tbW (e : A := o 8) (code : A := int (-9)) (st : A := ok) (items : List V := [V.list [.int 0, .obj 51], V.list [.int 1, .obj 52]]) : World :=
  slW [("exitcode", code), ("pid", int 77)] [("executor_reference", [e]), ("values", [tuple [.obj 41]]), ("items", [tuple items]), ("BrokenProcessPool", [o 61, o 62]), ("_RemoteTraceback", [o 71]), ("set_exception", [st])]
def tbA (c : V := .none) (m : Option V := none) : BreakArgs := ⟨me1, c, m⟩
theorem breakPool_wrong1 : ¬Law BreakPoolAt (fun a => breakPool { a with message := none }) := refutedBy breakPool_iff (tbA .none (some (st "m"))) tbW
/-- The exit codes are not told. -/
theorem breakPool_wrong2 : ¬Law BreakPoolAt (fun a => ns "__cause__" (breakPool a)) := refutedBy breakPool_iff tbA tbW
/-- A worker that ended well is told too. -/
theorem breakPool_wrong3 : ¬Law BreakPoolAt (fun a => seeA "exitcode" (int 1) (breakPool a)) := refutedBy breakPool_iff tbA (tbW (code := int 0))
/-- The cause is not told. -/
theorem breakPool_wrong4 : ¬Law BreakPoolAt (fun a => breakPool { a with cause := .none }) := refutedBy breakPool_iff (tbA (V.list [st "a"])) tbW
theorem breakPool_wrong5 : ¬Law BreakPoolAt (fun a => sk "terminate" (breakPool a)) := refutedBy breakPool_iff tbA tbW
theorem breakPool_wrong6 : ¬Law BreakPoolAt (fun a => ns "_broken" (breakPool a)) := refutedBy breakPool_iff tbA tbW
theorem breakPool_wrong7 : ¬Law BreakPoolAt (fun a => nk "_join_executor_internals" (breakPool a)) := refutedBy breakPool_iff tbA tbW
/-- One exception for all futures -/
theorem breakPool_wrong8 : ¬Law BreakPoolAt (fun a => hear "BrokenProcessPool" (o 61) (breakPool a)) := refutedBy breakPool_iff tbA tbW
/-- A future that has its outcome already stops the others. -/
theorem breakPool_wrong9 : ¬Law BreakPoolAt (fun a => hear "set_exception" (err "OSError") (breakPool a)) := refutedBy breakPool_iff tbA (tbW (st := err "InvalidStateError"))
theorem breakPool_wrong10 : ¬Law BreakPoolAt (fun a => sk "clear" (breakPool a)) := refutedBy breakPool_iff tbA tbW
theorem breakLocked_wrong1 : ¬Law BreakLockedAt (fun a => sk "with" (breakLocked a)) := refutedBy breakLocked_iff tbA w0
theorem breakLocked_wrong2 : ¬Law BreakLockedAt (fun a => breakLocked { a with message := none }) := refutedBy breakLocked_iff (tbA .none (some (st "m"))) w0
theorem breakLocked_wrong3 : ¬Law BreakLockedAt (fun a => breakLocked { a with cause := .none }) := refutedBy breakLocked_iff (tbA (.obj 5)) w0
theorem breakLocked_wrong4 : ¬Law BreakLockedAt (fun a => passL "RuntimeError" (breakLocked a)) := refutedBy breakLocked_iff tbA (slW [] [("_terminate_broken", [err "RuntimeError"])])

/-! ### The end: flag_executor_shutting_down, shutdown_workers, _join_executor_internals, get_n_children_alive -/
def fdW (c : A := yes) (k : List A := [no, yes]) : World := slW [("_cancel_pending_futures", c)] [("executor_reference", [o 8]), ("items", [tuple [V.list [.int 0, .obj 51], V.list [.int 1, .obj 52]]]), ("cancel", k), ("get_nowait", [int 0, oops "Empty" ["Exception"]])]
/-- No item is kept. -/
theorem flagDown_wrong1 : ¬Law FlagDownAt (fun a => hear "cancel" yes (flagDown a)) := refutedBy flagDown_iff me1 fdW
theorem flagDown_wrong2 : ¬Law FlagDownAt (fun a => ns "_shutdown_thread" (flagDown a)) := refutedBy flagDown_iff me1 fdW
/-- The futures are cancelled without being asked for. -/
theorem flagDown_wrong3 : ¬Law FlagDownAt (fun a => seeA "_cancel_pending_futures" yes (flagDown a)) := refutedBy flagDown_iff me1 (fdW no)
/-- The futures would be cancelled again and again. -/
theorem flagDown_wrong4 : ¬Law FlagDownAt (fun a => ns "_cancel_pending_futures" (flagDown a)) := refutedBy flagDown_iff me1 fdW
theorem flagDown_wrong5 : ¬Law FlagDownAt (fun a => sk "get_nowait" (flagDown a)) := refutedBy flagDown_iff me1 fdW
def swW (n : List A := [int 2]) (p : List A := [ok]) : World := slW [] [("get_n_children_alive", n), ("put_nowait", p)]
/-- One None for all workers -/
theorem stopWorkers_wrong1 : ¬Law StopWorkersAt (fun a => hear "get_n_children_alive" (int 1) (stopWorkers a)) := refutedBy stopWorkers_iff me1 swW
/-- A full queue ends it with an exception. -/
theorem stopWorkers_wrong2 : ¬Law StopWorkersAt (fun a => hear "put_nowait" (err "OSError") (stopWorkers a)) := refutedBy stopWorkers_iff me1 (swW [int 2] [oops "Full" ["Exception"], ok])
theorem stopWorkers_wrong3 : ¬Law StopWorkersAt (fun a => argM "put_nowait" (fun _ => [.int 0]) (stopWorkers a)) := refutedBy stopWorkers_iff me1 swW
/-- It goes on when no worker is alive any more. -/
theorem stopWorkers_wrong4 : ¬Law StopWorkersAt (fun a => hear "get_n_children_alive" (int 2) (stopWorkers a)) := refutedBy stopWorkers_iff me1 (swW [int 2, int 0])
theorem joinLocked_wrong1 : ¬Law JoinLockedAt (fun a => sk "with" (joinLocked a)) := refutedBy joinLocked_iff me1 w0
theorem joinLocked_wrong2 : ¬Law JoinLockedAt (fun a => sk "_join_executor_internals" (joinLocked a)) := refutedBy joinLocked_iff me1 w0
theorem joinLocked_wrong3 : ¬Law JoinLockedAt (fun a => argK "_join_executor_internals" (fun _ => [(cs "broken", .bool true)]) (joinLocked a)) := refutedBy joinLocked_iff me1 w0
theorem joinLocked_wrong4 : ¬Law JoinLockedAt (fun a => passL "OSError" (joinLocked a)) := refutedBy joinLocked_iff me1 (slW [] [("_join_executor_internals", [ose])])
def jiW : World := slW [] [("values", [tuple [.obj 41, .obj 42]])]
theorem joinInternals_wrong1 : ¬Law JoinInternalsAt (fun a => joinInternals (a.1, some (dflt a.2 (.bool true)))) := refutedBy joinInternals_iff (me1, none) jiW
theorem joinInternals_wrong2 : ¬Law JoinInternalsAt (fun a => sk "terminate" (joinInternals a)) := refutedBy joinInternals_iff (me1, some (.bool true)) jiW
theorem joinInternals_wrong3 : ¬Law JoinInternalsAt (fun a => sk "join_thread" (joinInternals a)) := refutedBy joinInternals_iff (me1, none) jiW
theorem joinInternals_wrong4 : ¬Law JoinInternalsAt (fun a => sk "join" (joinInternals a)) := refutedBy joinInternals_iff (me1, none) jiW
theorem joinInternals_wrong5 : ¬Law JoinInternalsAt (fun a => asA "thread_wakeup" "call_queue" (joinInternals a)) := refutedBy joinInternals_iff (me1, none) jiW
def caW (l : List A := [yes, no, yes]) : World := slW [] [("values", [tuple [.obj 41, .obj 42, .obj 43]]), ("is_alive", l)]
/-- All workers are counted. -/
theorem childrenAlive_wrong1 : ¬Law ChildrenAliveAt (fun a => andV (.int 3) (childrenAlive a)) := refutedBy childrenAlive_iff me1 caW
theorem childrenAlive_wrong2 : ¬Law ChildrenAliveAt (fun a => andV (.bool true) (childrenAlive a)) := refutedBy childrenAlive_iff me1 caW
theorem childrenAlive_wrong3 : ¬Law ChildrenAliveAt (fun o => do
    let n ← forL (← me (← rd o "processes") "values") (.int 0) fun n p => do let b ← me p "is_alive"; let n ← lift (plusM "+" n b); return n
    return n) := refutedBy childrenAlive_iff me1 (caW [err "StopIteration"])
/-- Floats are added without what rounding loses: 1e16 + 1.0 - 1e16 is 0.0. -/
theorem childrenAlive_wrong5 : ¬Law ChildrenAliveAt (fun o => do
    let n ← forL (← me (← rd o "processes") "values") (.int 0) fun n p => do let b ← me p "is_alive"; let n ← lift (plusM "+" n b); return n
    return n) := refutedBy childrenAlive_iff me1 (caW [.ok (fltV (F64.ofInt (10 ^ 16))), .ok (fltV (F64.ofInt 1)), .ok (fltV (F64.ofInt (-10 ^ 16)))])
theorem childrenAlive_wrong4 : ¬Law ChildrenAliveAt (fun a => asA "is_alive" "exitcode" (childrenAlive a)) := refutedBy childrenAlive_iff me1 caW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
