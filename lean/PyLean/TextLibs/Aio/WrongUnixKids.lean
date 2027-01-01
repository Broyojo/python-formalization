import PyLean.TextLibs.Aio.UnixKids
import PyLean.TextLibs.Aio.WrongUnixSig

/-! Lib/asyncio/unix_events.py, child processes: wrong functions that the laws of Aio/UnixKids.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The process 4242 has ended with the code 3; the loop is the object 14 and the new transport 80. -/
def ukW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := usW (ms ++ [("create_future", [o 61]), ("get_pid", [.ok (.int 4242)]), ("_wait", [o 62]), ("is_closed", [no]), ("get_debug", [yes]), ("_reap", [.ok (V.list [.int 4242, .int 3])]), ("detach", [.ok (.int 11)]), ("values", [.ok (V.list [.obj 81, .obj 82])]), ("is_alive", [yes, no])])
  (x ++ [("_watcher", o 46), ("_pid_counter", o 64), ("_threads", o 65), ("_proc", o 66), ("si_code", .ok (.int 1)), ("platform", .ok (st "linux"))]) (fs ++ [("_UnixSubprocessTransport", [o 80]), ("subprocess.Popen", [o 66]), ("socket.socketpair", [.ok (V.list [.obj 67, .obj 68])]), ("open", [o 69]), ("events.get_running_loop", [o 14]), ("os.waitpid", [.ok (V.list [.int 4242, .int 768])]), ("os.waitid", [o 70]),
  ("itertools.count", [o 64]), ("next", [.ok (.int 0)]), ("format", [.ok (st "0")]), ("threading.Thread", [o 71]), ("tasks.shield", [o 72]), ("await", [nn])])
def reapedX : A := oops "ChildProcessError" ["OSError"]
def ukA : KidBy := ⟨me1, .obj 16, st "ls", .bool true, .int (-1), .int (-1), .none, .int 0, none, [(cs "cwd", st "/")]⟩
theorem ukMake_wrong1 : ¬Law UkMake (fun a => ukMake { a with kw := [] }) := refutedBy ukMake_iff ukA ukW
theorem ukMake_wrong2 : ¬Law UkMake (fun a => ukMake { a with extra := none }) := refutedBy ukMake_iff ({ ukA with extra := some (.obj 19) }) ukW
/-- The end of the process is never told. -/
theorem ukMake_wrong3 : ¬Law UkMake (fun a => sk "add_child_handler" (ukMake a)) := refutedBy ukMake_iff ukA ukW
theorem ukMake_wrong4 : ¬Law UkMake (fun a => sk "close" (ukMake a)) := refutedBy ukMake_iff ukA (ukW [] [] [("await", [oops "CancelledError"])])
/-- A zombie is left after a cancellation. -/
theorem ukMake_wrong5 : ¬Law UkMake (fun a => sk "tasks.shield" (ukMake a)) := refutedBy ukMake_iff ukA (ukW [] [] [("await", [oops "CancelledError"])])
theorem ukMake_wrong6 : ¬Law UkMake (fun a => passL "CancelledError" (ukMake a)) := refutedBy ukMake_iff ukA (ukW [] [] [("await", [oops "CancelledError"])])
theorem ukMake_wrong7 : ¬Law UkMake (fun a => andV .none (ukMake a)) := refutedBy ukMake_iff ukA ukW
theorem ukMake_wrong8 : ¬Law UkMake (fun a => do match ← tryL (ukMake a) ["TypeError"] with | .inl _ => return .none | .inr v => return v) := refutedBy ukMake_iff ({ ukA with kw := [(cs "waiter", .none)] }) ukW
theorem ukTell_wrong1 : ¬Law UkTell (fun a => sk "_process_exited" (ukTell a)) := refutedBy ukTell_iff (me1, V.int 4242, V.int 3, V.obj 80) ukW
/-- The number of the process for its code -/
theorem ukTell_wrong2 : ¬Law UkTell (fun a => argM "_process_exited" (fun _ => [.int 4242]) (ukTell a)) := refutedBy ukTell_iff (me1, V.int 4242, V.int 3, V.obj 80) ukW
theorem ukTell_wrong3 : ¬Law UkTell (fun a => argM "_process_exited" (fun _ => [.int 0]) (ukTell a)) := refutedBy ukTell_iff (me1, V.int 4242, V.int 3, V.obj 80) ukW
theorem ukStart_wrong1 : ¬Law UkStart (fun a => argK "subprocess.Popen" (fun l => l.take 4) (ukStart a)) := refutedBy ukStart_iff ukA ukW
theorem ukStart_wrong2 : ¬Law UkStart (fun a => ukStart { a with shell := .bool false }) := refutedBy ukStart_iff ukA ukW
theorem ukStart_wrong3 : ¬Law UkStart (fun a => ukStart { a with stderr := .int (-1) }) := refutedBy ukStart_iff ukA ukW
theorem ukStart_wrong4 : ¬Law UkStart (fun a => ukStart { a with kw := [] }) := refutedBy ukStart_iff ukA ukW
theorem ukStart_wrong5 : ¬Law UkStart (fun a => ns "_proc" (ukStart a)) := refutedBy ukStart_iff ukA ukW
/-- Socket pairs on each platform -/
theorem ukStart_wrong6 : ¬Law UkStart (fun a => seeA "platform" (.ok (st "aix")) (ukStart a)) := refutedBy ukStart_iff ukA ukW
theorem ukStart_wrong7 : ¬Law UkStart (fun a => seeA "platform" (.ok (st "linux")) (ukStart a)) := refutedBy ukStart_iff ukA (ukW [] [("platform", .ok (st "aix7"))])
/-- Both sockets stay open when the process does not start. -/
theorem ukStart_wrong8 : ¬Law UkStart (fun a => sk "close" (ukStart a)) := refutedBy ukStart_iff ukA (ukW [] [("platform", .ok (st "aix"))] [("subprocess.Popen", [ose])])
theorem ukStart_wrong9 : ¬Law UkStart (fun a => passL "OSError" (ukStart a)) := refutedBy ukStart_iff ukA (ukW [] [] [("subprocess.Popen", [ose])])
theorem ukAdd_wrong1 : ¬Law UkAdd (fun a => sk "_add_reader" (ukAdd a)) := refutedBy ukAdd_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
theorem ukAdd_wrong2 : ¬Law UkAdd (fun a => ukAdd { a with args := [] }) := refutedBy ukAdd_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
/-- The number of the process for a descriptor -/
theorem ukAdd_wrong3 : ¬Law UkAdd (fun a => hear "os.pidfd_open" (.ok (.int 4242)) (ukAdd a)) := refutedBy ukAdd_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
/-- The loop turns for ever. -/
theorem ukWait_wrong1 : ¬Law UkWait (fun a => sk "_remove_reader" (ukWait a)) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) ukW
/-- The descriptor stays open. -/
theorem ukWait_wrong2 : ¬Law UkWait (fun a => sk "os.close" (ukWait a)) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) ukW
theorem ukWait_wrong3 : ¬Law UkWait (fun a => ukWait { a with args := .nil }) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) ukW
/-- The status is given for the code. -/
theorem ukWait_wrong4 : ¬Law UkWait (fun a => hear "os.waitstatus_to_exitcode" (.ok (.int 768)) (ukWait a)) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) ukW
theorem ukWait_wrong5 : ¬Law UkWait (fun a => sk "logger.warning" (ukWait a)) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) (ukW [] [] [("os.waitpid", [reapedX])])
theorem ukWait_wrong6 : ¬Law UkWait (fun a => passL "KeyboardInterrupt" (ukWait a)) := refutedBy ukWait_iff (⟨me1, .int 4242, .int 8, .obj 90, V.list [.obj 80]⟩ : WaitBy) (ukW [] [] [("os.waitpid", [brk])])
theorem ukInit_wrong1 : ¬Law UkInit (fun a => argF "itertools.count" (fun _ => [.int 1]) (ukInit a)) := refutedBy ukInit_iff me1 ukW
theorem ukInit_wrong2 : ¬Law UkInit (fun a => ns "_threads" (ukInit a)) := refutedBy ukInit_iff me1 ukW
theorem ukInit_wrong3 : ¬Law UkInit (fun a => ns "_pid_counter" (ukInit a)) := refutedBy ukInit_iff me1 ukW
theorem ukDel_wrong1 : ¬Law UkDel (fun a => sk "warnings.warn" (ukDel a)) := refutedBy ukDel_iff (me1, none) ukW
theorem ukDel_wrong2 : ¬Law UkDel (fun a => nk "warnings.warn" (ukDel a)) := refutedBy ukDel_iff (me1, none) ukW
theorem ukDel_wrong3 : ¬Law UkDel (fun a => hear "is_alive" yes (ukDel a)) := refutedBy ukDel_iff (me1, none) (ukW [("is_alive", [no])])
theorem ukDel_wrong4 : ¬Law UkDel (fun a => ukDel (a.1, none)) := refutedBy ukDel_iff (me1, some (V.obj 9)) ukW
theorem ukThread_wrong1 : ¬Law UkThread (fun a => sk "start" (ukThread a)) := refutedBy ukThread_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
theorem ukThread_wrong2 : ¬Law UkThread (fun a => sk "[]=" (ukThread a)) := refutedBy ukThread_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
/-- A thread that keeps the program from ending -/
theorem ukThread_wrong3 : ¬Law UkThread (fun a => argK "threading.Thread" (fun l => l.take 3) (ukThread a)) := refutedBy ukThread_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
theorem ukThread_wrong4 : ¬Law UkThread (fun a => ukThread { a with args := [] }) := refutedBy ukThread_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
theorem ukThread_wrong5 : ¬Law UkThread (fun a => argK "threading.Thread" (fun l => l.take 1 ++ l.drop 2) (ukThread a)) := refutedBy ukThread_iff (⟨me1, .int 4242, .obj 90, [.obj 80]⟩ : UxWatchBy) ukW
def ukR : ReapBy := ⟨me1, .obj 14, .int 4242, .obj 90, V.list [.obj 80]⟩
/-- The loop is told before the process has ended. -/
theorem ukRun_wrong1 : ¬Law UkRun (fun a => sk "os.waitid" (ukRun a)) := refutedBy ukRun_iff ukR ukW
/-- The process is reaped in the thread, and its number may be that of another one when a signal is sent. -/
theorem ukRun_wrong2 : ¬Law UkRun (fun a => argF "os.waitid" (fun l => l.take 2 ++ [.int 4]) (ukRun a)) := refutedBy ukRun_iff ukR ukW
theorem ukRun_wrong3 : ¬Law UkRun (fun a => sk "call_soon_threadsafe" (ukRun a)) := refutedBy ukRun_iff ukR ukW
theorem ukRun_wrong4 : ¬Law UkRun (fun a => sk "pop" (ukRun a)) := refutedBy ukRun_iff ukR ukW
theorem ukRun_wrong5 : ¬Law UkRun (fun a => hear "is_closed" no (ukRun a)) := refutedBy ukRun_iff ukR (ukW [("is_closed", [yes])])
/-- A zombie is left. -/
theorem ukRun_wrong6 : ¬Law UkRun (fun a => sk "_reap" (ukRun a)) := refutedBy ukRun_iff ukR (ukW [("is_closed", [yes])])
theorem ukRun_wrong7 : ¬Law UkRun (fun a => passL "RuntimeError" (ukRun a)) := refutedBy ukRun_iff ukR (ukW [("call_soon_threadsafe", [oops "RuntimeError"]), ("_reap", [oops "RuntimeError"])])
theorem ukRun_wrong8 : ¬Law UkRun (fun a => sk "logger.warning" (ukRun a)) := refutedBy ukRun_iff ukR (ukW [("call_soon_threadsafe", [oops "RuntimeError"])])
theorem ukRun_wrong9 : ¬Law UkRun (fun a => hear "hasattr" yes (ukRun a)) := refutedBy ukRun_iff ukR (ukW [] [] [("hasattr", [no])])
theorem ukRun_wrong10 : ¬Law UkRun (fun a => passL "AssertionError" (ukRun a)) := refutedBy ukRun_iff ({ ukR with pid := .int 0 }) ukW
theorem ukRun_wrong11 : ¬Law UkRun (fun a => passL "OSError" (ukRun a)) := refutedBy ukRun_iff ukR (ukW [] [] [("os.waitid", [ose])])
theorem ukRun_wrong12 : ¬Law UkRun (fun a => sk "pop" (ukRun a)) := refutedBy ukRun_iff ukR (ukW [] [] [("os.waitid", [reapedX])])
theorem ukNotify_wrong1 : ¬Law UkNotify (fun a => sk "_reap" (ukNotify a)) := refutedBy ukNotify_iff ukR ukW
theorem ukNotify_wrong2 : ¬Law UkNotify (fun a => ukNotify { a with args := .nil }) := refutedBy ukNotify_iff ukR ukW
theorem ukNotify_wrong3 : ¬Law UkNotify (fun a => ukNotify { a with callback := .obj 91 }) := refutedBy ukNotify_iff ukR ukW
/-- The thread does not wait. -/
theorem ukReap_wrong1 : ¬Law UkReap (fun a => argF "os.waitpid" (fun l => l.take 1 ++ [.int 1]) (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) ukW
theorem ukReap_wrong2 : ¬Law UkReap (fun a => sk "logger.debug" (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) ukW
theorem ukReap_wrong3 : ¬Law UkReap (fun a => andV (V.list [.int 4242, .int 0]) (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) ukW
theorem ukReap_wrong4 : ¬Law UkReap (fun a => sk "logger.warning" (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) (ukW [] [] [("os.waitpid", [reapedX])])
/-- A process that someone else has reaped ended well. -/
theorem ukReap_wrong5 : ¬Law UkReap (fun a => andV (V.list [.int 4242, .int 0]) (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) (ukW [] [] [("os.waitpid", [reapedX])])
theorem ukReap_wrong6 : ¬Law UkReap (fun a => passL "KeyboardInterrupt" (ukReap a)) := refutedBy ukReap_iff (me1, V.obj 14, V.int 4242) (ukW [] [] [("os.waitpid", [brk])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
