import PyLean.TextLibs.Pf.Popen
import PyLean.TextLibs.Rd.Rows

/-! The statements of the entries for Lib/multiprocessing/popen_fork.py, popen_spawn_posix.py and popen_forkserver.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

def ForkLaws : Prop := Law ForkInitAt forkInit ∧ Law ForkDuplicateAt forkDuplicate ∧ Law ForkPollAt forkPoll ∧ Law ForkWaitAt forkWait ∧ Law SendSignalAt sendSignal ∧ Law ForkInterruptAt forkInterrupt ∧ Law ForkTerminateAt forkTerminate ∧ Law ForkKillAt forkKill ∧ Law ForkCloseAt forkClose
theorem forkLaws : ForkLaws := ⟨fun _ _ _ _ => forkInit_iff, fun _ _ _ _ => forkDuplicate_iff, fun _ _ _ _ => forkPoll_iff, fun _ _ _ _ => forkWait_iff, fun _ _ _ _ => sendSignal_iff, fun _ _ _ _ => forkInterrupt_iff, fun _ _ _ _ => forkTerminate_iff, fun _ _ _ _ => forkKill_iff, fun _ _ _ _ => forkClose_iff⟩
def ForkLaunchLaw : Prop := Law ForkLaunchAt forkLaunch
theorem forkLaunchLaw : ForkLaunchLaw := fun _ _ _ _ => forkLaunch_iff
def SpawnLaws : Prop := Law SpawnFdInitAt spawnFdInit ∧ Law SpawnFdDetachAt spawnFdDetach ∧ Law SpawnInitAt spawnInit ∧ Law SpawnDuplicateAt spawnDuplicate ∧ Law SpawnLaunchAt spawnLaunch
theorem spawnLaws : SpawnLaws := ⟨fun _ _ _ _ => spawnFdInit_iff, fun _ _ _ _ => spawnFdDetach_iff, fun _ _ _ _ => spawnInit_iff, fun _ _ _ _ => spawnDuplicate_iff, fun _ _ _ _ => spawnLaunch_iff⟩
def ServerLaws : Prop := Law ServerFdInitAt serverFdInit ∧ Law ServerFdDetachAt serverFdDetach ∧ Law SpawnInitAt spawnInit ∧ Law ServerDuplicateAt serverDuplicate ∧ Law ServerLaunchAt serverLaunch ∧ Law ServerPollAt serverPoll
theorem serverLaws : ServerLaws := ⟨fun _ _ _ _ => serverFdInit_iff, fun _ _ _ _ => serverFdDetach_iff, fun _ _ _ _ => spawnInit_iff, fun _ _ _ _ => serverDuplicate_iff, fun _ _ _ _ => serverLaunch_iff, fun _ _ _ _ => serverPoll_iff⟩

/-! ### popen_fork.py -/
def pj : V × V := (.obj 1, .obj 2)
theorem forkInit_wrong1 : ¬Law ForkInitAt (fun a => sk "util._flush_std_streams" (forkInit a)) := refutedBy forkInit_iff pj (slW [])
theorem forkInit_wrong2 : ¬Law ForkInitAt (fun a => setTo "returncode" (.int 0) (forkInit a)) := refutedBy forkInit_iff pj (slW [])
theorem forkInit_wrong3 : ¬Law ForkInitAt (fun a => sk "_launch" (forkInit a)) := refutedBy forkInit_iff pj (slW [])
theorem forkDuplicate_wrong1 : ¬Law ForkDuplicateAt (fun a => fn "os.dup" [a.2]) := refutedBy forkDuplicate_iff (.obj 1, .int 5) (slW [])
theorem forkDuplicate_wrong2 : ¬Law ForkDuplicateAt (fun _ => return .none) := refutedBy forkDuplicate_iff (.obj 1, .int 5) (slW [])
theorem forkDuplicate_wrong3 : ¬Law ForkDuplicateAt spawnDuplicate := refutedBy forkDuplicate_iff (.obj 1, .int 5) (slW [])
def plW (q : A := tuple [.int 77, .int 256]) (c : A := .ok .none) (w : A := no) (p : A := int 77) : World := slW [("returncode", c), ("pid", p), ("sentinel", int 5)] [("os.waitpid", [q]), ("os.waitstatus_to_exitcode", [int 1]), ("wait", [w]), ("poll", [int 3]), ("forkserver.read_signed", [q])]
def a1 (f : Option V := none) : V × Option V := (.obj 1, f)
/-- The poll waits. -/
theorem forkPoll_wrong1 : ¬Law ForkPollAt (fun a => forkPoll (a.1, some (a.2.getD (.int 0)))) := refutedBy forkPoll_iff a1 plW
theorem forkPoll_wrong2 : ¬Law ForkPollAt (fun a => forkPoll (a.1, none)) := refutedBy forkPoll_iff (a1 (some (.int 0))) plW
/-- An OSError goes on. -/
theorem forkPoll_wrong3 : ¬Law ForkPollAt (fun a => do let _ ← forkPoll a; fail (builtinX "OSError" [] (cs "x"))) := refutedBy forkPoll_iff a1 (plW ose)
/-- The status itself is the code. -/
theorem forkPoll_wrong4 : ¬Law ForkPollAt (fun a => setTo "returncode" (.int 256) (forkPoll a)) := refutedBy forkPoll_iff a1 plW
/-- A child that still runs has a code. -/
theorem forkPoll_wrong5 : ¬Law ForkPollAt (fun a => hear "os.waitpid" (tuple [.int 77, .int 0]) (forkPoll a)) := refutedBy forkPoll_iff a1 (plW (tuple [.int 0, .int 0]))
/-- A child that has ended is asked for again. -/
theorem forkPoll_wrong6 : ¬Law ForkPollAt (fun a => seeA "returncode" (.ok .none) (forkPoll a)) := refutedBy forkPoll_iff a1 (plW (c := int 0))
theorem forkWait_wrong1 : ¬Law ForkWaitAt (fun a => forkWait (a.1, none)) := refutedBy forkWait_iff (a1 (some (.int 5))) plW
/-- The time is over and poll() is asked all the same. -/
theorem forkWait_wrong2 : ¬Law ForkWaitAt (fun a => hear "wait" yes (forkWait a)) := refutedBy forkWait_iff (a1 (some (.int 5))) plW
/-- poll() waits for the timeout 0, too. -/
theorem forkWait_wrong3 : ¬Law ForkWaitAt (fun a => argM "poll" (fun _ => [.int 0]) (forkWait a)) := refutedBy forkWait_iff (a1 (some (.int 0))) (plW (w := yes))
/-- poll() does not wait without a timeout. -/
theorem forkWait_wrong4 : ¬Law ForkWaitAt (fun a => argM "poll" (fun _ => [.int 1]) (forkWait a)) := refutedBy forkWait_iff a1 plW
theorem forkWait_wrong5 : ¬Law ForkWaitAt (fun a => seeA "returncode" (.ok .none) (forkWait a)) := refutedBy forkWait_iff a1 (plW (c := int 0))
def ssW (e : A := ok) (r : A := .ok .none) (c : A := .ok .none) : World := slW [("returncode", c), ("pid", int 77)] [("os.kill", [e]), ("wait", [r])]
def ssA : V × V := (.obj 1, .int 15)
def noProc : A := oops "ProcessLookupError" ["OSError"]
/-- A process that has ended gets a signal: its number may be that of another one now. -/
theorem sendSignal_wrong1 : ¬Law SendSignalAt (fun a => seeA "returncode" (.ok .none) (sendSignal a)) := refutedBy sendSignal_iff ssA (ssW (c := int 0))
/-- An OSError is dropped, also when the process still runs. -/
theorem sendSignal_wrong2 : ¬Law SendSignalAt (fun a => passL "OSError" (sendSignal a)) := refutedBy sendSignal_iff ssA (ssW ose)
/-- An OSError goes on, also when the process has ended meanwhile. -/
theorem sendSignal_wrong3 : ¬Law SendSignalAt (fun a => hear "wait" (.ok .none) (sendSignal a)) := refutedBy sendSignal_iff ssA (ssW ose (int 0))
/-- ProcessLookupError is as any other OSError. -/
theorem sendSignal_wrong4 : ¬Law SendSignalAt (fun a => hear "os.kill" ose (sendSignal a)) := refutedBy sendSignal_iff ssA (ssW noProc)
theorem sendSignal_wrong5 : ¬Law SendSignalAt (fun a => sendSignal (a.1, .int 9)) := refutedBy sendSignal_iff ssA ssW
theorem forkInterrupt_wrong1 : ¬Law ForkInterruptAt forkTerminate := refutedBy forkInterrupt_iff me1 ssW
theorem forkInterrupt_wrong2 : ¬Law ForkInterruptAt (fun a => me a "_send_signal" [cls "signal.SIGINT"]) := refutedBy forkInterrupt_iff me1 (slW [] [("_send_signal", [int 1])])
theorem forkInterrupt_wrong3 : ¬Law ForkInterruptAt (fun a => passL "OSError" (forkInterrupt a)) := refutedBy forkInterrupt_iff me1 (slW [] [("_send_signal", [ose])])
theorem forkTerminate_wrong1 : ¬Law ForkTerminateAt forkKill := refutedBy forkTerminate_iff me1 ssW
theorem forkTerminate_wrong2 : ¬Law ForkTerminateAt (fun a => me a "_send_signal" [cls "signal.SIGTERM"]) := refutedBy forkTerminate_iff me1 (slW [] [("_send_signal", [int 1])])
theorem forkTerminate_wrong3 : ¬Law ForkTerminateAt (fun a => passL "OSError" (forkTerminate a)) := refutedBy forkTerminate_iff me1 (slW [] [("_send_signal", [ose])])
theorem forkKill_wrong1 : ¬Law ForkKillAt forkTerminate := refutedBy forkKill_iff me1 ssW
theorem forkKill_wrong2 : ¬Law ForkKillAt (fun a => me a "_send_signal" [cls "signal.SIGKILL"]) := refutedBy forkKill_iff me1 (slW [] [("_send_signal", [int 1])])
theorem forkKill_wrong3 : ¬Law ForkKillAt (fun a => passL "OSError" (forkKill a)) := refutedBy forkKill_iff me1 (slW [] [("_send_signal", [ose])])
theorem forkClose_wrong1 : ¬Law ForkCloseAt (fun a => sk "finalizer" (forkClose a)) := refutedBy forkClose_iff me1 (slW [("finalizer", o 5)])
/-- None is called. -/
theorem forkClose_wrong2 : ¬Law ForkCloseAt (fun a => do let _ ← me a "finalizer"; return .none) := refutedBy forkClose_iff me1 (slW [("finalizer", .ok .none)])
theorem forkClose_wrong3 : ¬Law ForkCloseAt (fun a => do let r ← forkClose a; let _ ← sets a "finalizer" .none; return r) := refutedBy forkClose_iff me1 (slW [("finalizer", o 5)])

/-- p: what fork() gives, and self.pid; b: what the child's _bootstrap() does -/
def flW (p : A := int 77) (b : A := int 0) (pid : A := p) : World := slW [("pid", pid)] [("os.pipe", [tuple [.int 3, .int 4], tuple [.int 5, .int 6]]), ("os.fork", [p]), ("_bootstrap", [b]), ("util.Finalize", [o 9])]
/-- The mark for the tracker is left behind. -/
theorem forkLaunch_wrong1 : ¬Law ForkLaunchAt (fun a => setTo "preserve_fd" (.bool true) (forkLaunch a)) := refutedBy forkLaunch_iff pj flW
/-- The parent keeps the ends of the child. -/
theorem forkLaunch_wrong2 : ¬Law ForkLaunchAt (fun a => sk "os.close" (forkLaunch a)) := refutedBy forkLaunch_iff pj flW
/-- The sentinel is the end that is written to. -/
theorem forkLaunch_wrong3 : ¬Law ForkLaunchAt (fun a => setTo "sentinel" (.int 6) (forkLaunch a)) := refutedBy forkLaunch_iff pj flW
theorem forkLaunch_wrong4 : ¬Law ForkLaunchAt (fun a => ns "finalizer" (forkLaunch a)) := refutedBy forkLaunch_iff pj flW
/-- The child ends with code 0 when _bootstrap() raised. -/
theorem forkLaunch_wrong5 : ¬Law ForkLaunchAt (fun a => argF "os._exit" (fun _ => [.int 0]) (forkLaunch a)) := refutedBy forkLaunch_iff pj (flW (int 0) brk)
/-- The child does not end. -/
theorem forkLaunch_wrong6 : ¬Law ForkLaunchAt (fun a => sk "os._exit" (forkLaunch a)) := refutedBy forkLaunch_iff pj (flW (int 0))
/-- The functions of atexit of the parent are called in the child. -/
theorem forkLaunch_wrong7 : ¬Law ForkLaunchAt (fun a => sk "atexit._clear" (forkLaunch a)) := refutedBy forkLaunch_iff pj (flW (int 0))

/-! ### popen_spawn_posix.py -/
def fdA : V × V := (.obj 1, .int 5)
theorem spawnFdInit_wrong1 : ¬Law SpawnFdInitAt serverFdInit := refutedBy spawnFdInit_iff fdA (slW [])
theorem spawnFdInit_wrong2 : ¬Law SpawnFdInitAt (fun a => ns "fd" (spawnFdInit a)) := refutedBy spawnFdInit_iff fdA (slW [])
theorem spawnFdInit_wrong3 : ¬Law SpawnFdInitAt (fun a => setTo "fd" .none (spawnFdInit a)) := refutedBy spawnFdInit_iff fdA (slW [])
theorem spawnFdDetach_wrong1 : ¬Law SpawnFdDetachAt (fun a => asA "fd" "ind" (spawnFdDetach a)) := refutedBy spawnFdDetach_iff me1 (slW [("fd", int 5)])
theorem spawnFdDetach_wrong2 : ¬Law SpawnFdDetachAt (fun a => andV .none (spawnFdDetach a)) := refutedBy spawnFdDetach_iff me1 (slW [("fd", int 5)])
theorem spawnFdDetach_wrong3 : ¬Law SpawnFdDetachAt (fun a => do let v ← spawnFdDetach a; let _ ← sets a "fd" .none; return v) := refutedBy spawnFdDetach_iff me1 (slW [("fd", int 5)])
/-- A list that all objects share -/
theorem spawnInit_wrong1 : ¬Law SpawnInitAt (fun a => setTo "_fds" (V.list []) (spawnInit a)) := refutedBy spawnInit_iff pj (slW [])
theorem spawnInit_wrong2 : ¬Law SpawnInitAt (fun a => sk "super().__init__" (spawnInit a)) := refutedBy spawnInit_iff pj (slW [])
/-- _fds is made behind super().__init__(), whose _launch() needs it. -/
theorem spawnInit_wrong3 : ¬Law SpawnInitAt (fun a => do let _ ← fn "super().__init__" [a.2]; let l ← lift (newM 0 (V.list [])); let _ ← sets a.1 "_fds" l; return .none) := refutedBy spawnInit_iff pj (slW [])
theorem spawnDuplicate_wrong1 : ¬Law SpawnDuplicateAt forkDuplicate := refutedBy spawnDuplicate_iff fdA (slW [("_fds", o 5)])
theorem spawnDuplicate_wrong2 : ¬Law SpawnDuplicateAt (fun a => andV .none (spawnDuplicate a)) := refutedBy spawnDuplicate_iff fdA (slW [("_fds", o 5)])
theorem spawnDuplicate_wrong3 : ¬Law SpawnDuplicateAt serverDuplicate := refutedBy spawnDuplicate_iff fdA (slW [("_fds", o 5)] [("len", [int 1])])
def slV (p : A := int 77) (d : A := ok) (c : List A := [ok]) (g : A := ok) : World := slW [("_fds", o 5), ("_name", txt "P")] [("resource_tracker.getfd", [int 8]), ("io.BytesIO", [o 6]), ("os.pipe", [tuple [.int 3, .int 4], tuple [.int 5, .int 6]]), ("reduction.dump", [d]), ("util.spawnv_passfds", [p]), ("os.close", c), ("open", [o 7]), ("with", [o 7]), ("write", [g]), ("util.Finalize", [o 9]), ("spawn.get_command_line", [o 10]), ("spawn.get_executable", [txt "py"])]
/-- The descriptor of the tracker is not passed on. -/
theorem spawnLaunch_wrong1 : ¬Law SpawnLaunchAt (fun a => sk "append" (spawnLaunch a)) := refutedBy spawnLaunch_iff pj slV
/-- self stays the Popen that is in the making when a dump raises. -/
theorem spawnLaunch_wrong2 : ¬Law SpawnLaunchAt (fun a => argF "set_spawning_popen" (fun _ => [a.1]) (spawnLaunch a)) := refutedBy spawnLaunch_iff pj (slV (d := err "TypeError"))
/-- The ends of the child stay open when the process cannot be started. -/
theorem spawnLaunch_wrong3 : ¬Law SpawnLaunchAt (fun a => sk "os.close" (spawnLaunch a)) := refutedBy spawnLaunch_iff pj (slV ose)
/-- There is no finalizer when the process cannot be started. -/
theorem spawnLaunch_wrong4 : ¬Law SpawnLaunchAt (fun a => sk "util.Finalize" (spawnLaunch a)) := refutedBy spawnLaunch_iff pj (slV ose)
/-- The process object goes out before the data for the preparation. -/
theorem spawnLaunch_wrong5 : ¬Law SpawnLaunchAt (fun a => argF "reduction.dump" (fun l => if nthV l 0 = a.2 then [.none, nthV l 1] else [a.2, nthV l 1]) (spawnLaunch a)) := refutedBy spawnLaunch_iff pj slV
/-- The file closes parent_w, which the finalizer closes too. -/
theorem spawnLaunch_wrong6 : ¬Law SpawnLaunchAt (fun a => post (noKw "open") (spawnLaunch a)) := refutedBy spawnLaunch_iff pj slV
/-- An error of the write is dropped. -/
theorem spawnLaunch_wrong7 : ¬Law SpawnLaunchAt (fun a => passL "OSError" (spawnLaunch a)) := refutedBy spawnLaunch_iff pj (slV (g := ose))
/-- When the first close() raises, child_r is still closed again under finally: it is not None yet. -/
theorem spawnLaunch_wrong8 : ¬Law SpawnLaunchAt (fun a => hear "os.close" ok (spawnLaunch a)) := refutedBy spawnLaunch_iff pj (slV (c := [ose, ok]))

/-! ### popen_forkserver.py -/
theorem serverFdInit_wrong1 : ¬Law ServerFdInitAt spawnFdInit := refutedBy serverFdInit_iff fdA (slW [])
theorem serverFdInit_wrong2 : ¬Law ServerFdInitAt (fun a => ns "ind" (serverFdInit a)) := refutedBy serverFdInit_iff fdA (slW [])
theorem serverFdInit_wrong3 : ¬Law ServerFdInitAt (fun a => setTo "ind" .none (serverFdInit a)) := refutedBy serverFdInit_iff fdA (slW [])
def ihW (i : A := int 1) : World := slW [("ind", i)] [("forkserver.get_inherited_fds", [tuple [.int 7, .int 8, .int 9]])]
/-- The number itself is the descriptor. -/
theorem serverFdDetach_wrong1 : ¬Law ServerFdDetachAt (fun a => andV (.int 1) (serverFdDetach a)) := refutedBy serverFdDetach_iff me1 ihW
/-- Counted from 1 -/
theorem serverFdDetach_wrong2 : ¬Law ServerFdDetachAt (fun a => andV (.int 7) (serverFdDetach a)) := refutedBy serverFdDetach_iff me1 ihW
theorem serverFdDetach_wrong3 : ¬Law ServerFdDetachAt (fun a => passL "IndexError" (serverFdDetach a)) := refutedBy serverFdDetach_iff me1 (ihW (int 3))
def sdW : World := slW [("_fds", o 5)] [("len", [int 3])]
/-- The number of the descriptors, not the place of the last one -/
theorem serverDuplicate_wrong1 : ¬Law ServerDuplicateAt (fun a => andV (.int 3) (serverDuplicate a)) := refutedBy serverDuplicate_iff fdA sdW
theorem serverDuplicate_wrong2 : ¬Law ServerDuplicateAt spawnDuplicate := refutedBy serverDuplicate_iff fdA sdW
theorem serverDuplicate_wrong3 : ¬Law ServerDuplicateAt (fun a => sk "append" (serverDuplicate a)) := refutedBy serverDuplicate_iff fdA sdW
def seW (d : A := ok) (r : A := int 77) (g : A := ok) : World := slW [("_fds", o 5), ("_name", txt "P"), ("sentinel", int 3)] [("io.BytesIO", [o 6]), ("reduction.dump", [d]), ("forkserver.connect_to_new_process", [tuple [.int 3, .int 4]]), ("os.dup", [int 9]), ("open", [o 7]), ("with", [o 7]), ("write", [g]), ("util.Finalize", [o 8]), ("forkserver.read_signed", [r])]
theorem serverLaunch_wrong1 : ¬Law ServerLaunchAt (fun a => ns "pid" (serverLaunch a)) := refutedBy serverLaunch_iff pj seW
/-- The end that is written to is no sentinel for the child: it is closed with the file. -/
theorem serverLaunch_wrong2 : ¬Law ServerLaunchAt (fun a => hear "os.dup" (int 4) (serverLaunch a)) := refutedBy serverLaunch_iff pj seW
theorem serverLaunch_wrong3 : ¬Law ServerLaunchAt (fun a => argF "set_spawning_popen" (fun _ => [a.1]) (serverLaunch a)) := refutedBy serverLaunch_iff pj (seW (err "TypeError"))
/-- The server is told nothing about the descriptors to pass. -/
theorem serverLaunch_wrong4 : ¬Law ServerLaunchAt (fun a => argF "forkserver.connect_to_new_process" (fun _ => [V.list []]) (serverLaunch a)) := refutedBy serverLaunch_iff pj seW
/-- An end of the stream in the place of the pid is no error. -/
theorem serverLaunch_wrong5 : ¬Law ServerLaunchAt (fun a => passL "EOFError" (serverLaunch a)) := refutedBy serverLaunch_iff pj (seW (r := err "EOFError"))
/-- The poll waits by default. -/
theorem serverPoll_wrong1 : ¬Law ServerPollAt (fun a => serverPoll (a.1, some (a.2.getD (.int 0)))) := refutedBy serverPoll_iff a1 plW
theorem serverPoll_wrong2 : ¬Law ServerPollAt (fun a => serverPoll (a.1, none)) := refutedBy serverPoll_iff (a1 (some (.int 0))) plW
/-- The code is 1, not 255, when the server is gone. -/
theorem serverPoll_wrong3 : ¬Law ServerPollAt (fun a => setTo "returncode" (.int 1) (serverPoll a)) := refutedBy serverPoll_iff a1 (plW (err "EOFError") (w := yes))
theorem serverPoll_wrong4 : ¬Law ServerPollAt (fun a => hear "wait" yes (serverPoll a)) := refutedBy serverPoll_iff a1 plW
theorem serverPoll_wrong5 : ¬Law ServerPollAt forkPoll := refutedBy serverPoll_iff a1 (plW (w := yes))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf
