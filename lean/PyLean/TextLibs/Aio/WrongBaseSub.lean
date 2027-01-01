import PyLean.TextLibs.Aio.BaseSub
import PyLean.TextLibs.Aio.WrongSubproc

/-! Lib/asyncio/base_subprocess.py: wrong functions that the laws of Aio/BaseSub.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The process is the object 41 and runs, with the pipes 20 to 22 connected; the loop is 14, the protocol 16. -/
def syS (x : List (String × A) := []) : List (String × A) := x ++ [("_closed", no), ("_proc", o 41), ("_pid", .ok (.int 42)), ("_returncode", nn), ("_pipes", o 42), ("_loop", o 14), ("_protocol", o 16), ("_exit_waiters", .ok (V.list [.obj 51, .obj 52])), ("_pending_calls", .ok (V.list [V.list [.obj 61, V.list [.int 1, .int 2]]])), ("_finished", no), ("_extra", o 43), ("pid", .ok (.int 42)), ("returncode", nn), ("disconnected", yes), ("__class__", o 18), ("__name__", .ok (st "P")), ("stdin", o 31), ("stdout", o 32), ("stderr", nn), ("pipe", o 70), ("proc", o 2), ("fd", .ok (.int 1))]
def syW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := mW (ms ++ [("get_debug", [yes]), ("is_closed", [no]), ("values", [.ok (V.list [.obj 20, .obj 21, .none])]), ("get", [o 20, o 21, nn]), ("poll", [nn]), ("done", [no]), ("cancelled", [no]), ("create_future", [o 53]), ("connect_write_pipe", [o 81]), ("connect_read_pipe", [o 82])]) (syS x) (fs ++ [("repr", [.ok (st "<r>")]), ("format", [.ok (st "f")]), ("await", [.ok (V.list [.obj 90, .obj 91])]), ("isinstance", [yes]), ("bool", [yes])])
def iniA : SubBy := ⟨me1, .obj 14, .obj 16, st "ls", .bool true, .int (-1), .int (-1), .none, .int 0, some (.obj 53), none, [(cs "cwd", st "/")]⟩
/-- The waiter is lost. -/
theorem bsInit_wrong1 : ¬Law BsInit (fun a => bsInit { a with waiter := none }) := refutedBy bsInit_iff iniA syW
/-- There is no pipe for stdin. -/
theorem bsInit_wrong2 : ¬Law BsInit (fun a => bsInit { a with stdin := .none }) := refutedBy bsInit_iff iniA syW
theorem bsInit_wrong3 : ¬Law BsInit (fun a => bsInit { a with kw := [] }) := refutedBy bsInit_iff iniA syW
theorem bsInit_wrong4 : ¬Law BsInit (fun a => bsInit { a with extra := some (.obj 43) }) := refutedBy bsInit_iff iniA syW
theorem bsInit_wrong5 : ¬Law BsInit (fun a => ns "_pid" (bsInit a)) := refutedBy bsInit_iff iniA syW
/-- The pipes are not connected. -/
theorem bsInit_wrong6 : ¬Law BsInit (fun a => sk "create_task" (bsInit a)) := refutedBy bsInit_iff iniA syW
/-- A failed start leaves the transport open. -/
theorem bsInit_wrong7 : ¬Law BsInit (fun a => sk "close" (bsInit a)) := refutedBy bsInit_iff iniA (syW [("_start", [ose])])
theorem bsInit_wrong8 : ¬Law BsInit (fun a => passL "OSError" (bsInit a)) := refutedBy bsInit_iff iniA (syW [("_start", [ose])])
theorem bsInit_wrong9 : ¬Law BsInit (fun a => sk "logger.debug" (bsInit a)) := refutedBy bsInit_iff iniA syW
theorem bsInit_wrong10 : ¬Law BsInit (fun a => setTo "_returncode" (.int 0) (bsInit a)) := refutedBy bsInit_iff iniA syW
theorem bsRepr_wrong1 : ¬Law BsRepr (fun a => seeA "_closed" yes (bsRepr a)) := refutedBy bsRepr_iff me1 syW
/-- not started -/
theorem bsRepr_wrong2 : ¬Law BsRepr (fun a => seeA "_pid" nn (bsRepr a)) := refutedBy bsRepr_iff me1 syW
theorem bsRepr_wrong3 : ¬Law BsRepr (fun a => seeA "_returncode" (.ok (.int 0)) (bsRepr a)) := refutedBy bsRepr_iff me1 syW
theorem bsRepr_wrong4 : ¬Law BsRepr (fun a => argM "get" (fun _ => [.int 0]) (bsRepr a)) := refutedBy bsRepr_iff me1 syW
/-- The pipes are not shown. -/
theorem bsRepr_wrong5 : ¬Law BsRepr (fun a => hear "get" nn (bsRepr a)) := refutedBy bsRepr_iff me1 syW
/-- stderr that goes to stdout is shown as one of its own. -/
theorem bsRepr_wrong6 : ¬Law BsRepr (fun a => andV (st "<P pid=42 running stdin=f stdout=f stderr=f>") (bsRepr a)) := refutedBy bsRepr_iff me1 (syW [("get", [o 20, o 21, o 21])])
theorem bsStart_wrong1 : ¬Law BsStart (fun a => return .none) := refutedBy bsStart_iff iniA syW
theorem bsStart_wrong2 : ¬Law BsStart (fun a => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "_start"))) := refutedBy bsStart_iff iniA syW
theorem bsStart_wrong3 : ¬Law BsStart (fun a => return cls "NotImplemented") := refutedBy bsStart_iff iniA syW
theorem bsSetProto_wrong1 : ¬Law BsSetProto (fun a => ns "_protocol" (bsSetProto a)) := refutedBy bsSetProto_iff (me1, V.obj 5) syW
theorem bsSetProto_wrong2 : ¬Law BsSetProto (fun a => setTo "_protocol" .none (bsSetProto a)) := refutedBy bsSetProto_iff (me1, V.obj 5) syW
theorem bsSetProto_wrong3 : ¬Law BsSetProto (fun a => andV a.2 (bsSetProto a)) := refutedBy bsSetProto_iff (me1, V.obj 5) syW
/-- A second close() closes again. -/
theorem bsClose_wrong1 : ¬Law BsClose (fun a => seeA "_closed" no (bsClose a)) := refutedBy bsClose_iff me1 (syW [] [("_closed", yes)])
theorem bsClose_wrong2 : ¬Law BsClose (fun a => ns "_closed" (bsClose a)) := refutedBy bsClose_iff me1 syW
/-- The pipes stay open. -/
theorem bsClose_wrong3 : ¬Law BsClose (fun a => sk "close" (bsClose a)) := refutedBy bsClose_iff me1 syW
/-- The process goes on. -/
theorem bsClose_wrong4 : ¬Law BsClose (fun a => sk "kill" (bsClose a)) := refutedBy bsClose_iff me1 syW
/-- A process that has ended is killed. -/
theorem bsClose_wrong5 : ¬Law BsClose (fun a => seeA "_returncode" nn (bsClose a)) := refutedBy bsClose_iff me1 (syW [] [("_returncode", .ok (.int 0))])
theorem bsClose_wrong6 : ¬Law BsClose (fun a => hear "poll" nn (bsClose a)) := refutedBy bsClose_iff me1 (syW [("poll", [.ok (.int 0)])])
/-- The pipes are closed though the loop is. -/
theorem bsClose_wrong7 : ¬Law BsClose (fun a => hear "is_closed" no (bsClose a)) := refutedBy bsClose_iff me1 (syW [("is_closed", [yes])])
theorem bsClose_wrong8 : ¬Law BsClose (fun a => sk "logger.warning" (bsClose a)) := refutedBy bsClose_iff me1 syW
/-- Any OSError of kill() is dropped. -/
theorem bsClose_wrong9 : ¬Law BsClose (fun a => passL "OSError" (bsClose a)) := refutedBy bsClose_iff me1 (syW [("kill", [ose])])
theorem bsClose_wrong10 : ¬Law BsClose (fun a => do let r ← (bsClose a); fail (builtinX "ProcessLookupError" ["OSError"] (cs "x"))) := refutedBy bsClose_iff me1 (syW [("kill", [oops "ProcessLookupError" ["OSError"]])])
theorem bsClose_wrong11 : ¬Law BsClose (fun a => passL "OSError" (bsClose a)) := refutedBy bsClose_iff me1 (syW [("close", [ose])])
theorem bsDel_wrong1 : ¬Law BsDel (fun a => sk "close" (bsDel a)) := refutedBy bsDel_iff (me1, none) syW
theorem bsDel_wrong2 : ¬Law BsDel (fun a => sk "warnings.warn" (bsDel a)) := refutedBy bsDel_iff (me1, none) syW
/-- The source is not told. -/
theorem bsDel_wrong3 : ¬Law BsDel (fun a => nk "warnings.warn" (bsDel a)) := refutedBy bsDel_iff (me1, none) syW
theorem bsDel_wrong4 : ¬Law BsDel (fun a => seeA "_closed" no (bsDel a)) := refutedBy bsDel_iff (me1, none) (syW [] [("_closed", yes)])
theorem bsDel_wrong5 : ¬Law BsDel (fun a => argF "warnings.warn" (fun l => l.take 1 ++ [cls "DeprecationWarning"]) (bsDel a)) := refutedBy bsDel_iff (me1, none) syW
/-- Another default -/
theorem bsDel_wrong6 : ¬Law BsDel (fun a => bsDel (a.1, some (dflt a.2 (.obj 9)))) := refutedBy bsDel_iff (me1, none) syW
/-- _warn is not looked at. -/
theorem bsDel_wrong7 : ¬Law BsDel (fun a => bsDel (a.1, none)) := refutedBy bsDel_iff (me1, some (V.obj 9)) syW
theorem bsPipeT_wrong1 : ¬Law BsPipeT (fun a => andV .none (bsPipeT a)) := refutedBy bsPipeT_iff (me1, V.int 1) (syW [] [] [("in", [yes]), ("[]", [o 21])])
theorem bsPipeT_wrong2 : ¬Law BsPipeT (fun a => bsPipeT (a.1, .int 0)) := refutedBy bsPipeT_iff (me1, V.int 1) (syW [] [] [("in", [yes]), ("[]", [o 21])])
theorem bsPipeT_wrong3 : ¬Law BsPipeT (fun a => passL "KeyError" (bsPipeT a)) := refutedBy bsPipeT_iff (me1, V.int 1) (syW [] [] [("in", [yes]), ("[]", [oops "KeyError" ["LookupError"]])])
/-- A KeyError for a pipe that is not there -/
theorem bsPipeT_wrong4 : ¬Law BsPipeT (fun a => hear "in" yes (bsPipeT a)) := refutedBy bsPipeT_iff (me1, V.int 1) (syW [] [] [("in", [no]), ("[]", [o 21])])
theorem bsCheck_wrong1 : ¬Law BsCheck (fun a => passL "ProcessLookupError" (bsCheck a)) := refutedBy bsCheck_iff me1 (syW [] [("_proc", nn)])
theorem bsCheck_wrong2 : ¬Law BsCheck (fun a => fail (builtinX "ProcessLookupError" ["OSError"] (cs "no process"))) := refutedBy bsCheck_iff me1 (syW [] [("_proc", nn)])
theorem bsCheck_wrong3 : ¬Law BsCheck (fun a => seeA "_proc" nn (bsCheck a)) := refutedBy bsCheck_iff me1 syW
theorem bsSignal_wrong1 : ¬Law BsSignal (fun a => sk "os.kill" (bsSignal a)) := refutedBy bsSignal_iff (me1, V.int 2) syW
theorem bsSignal_wrong2 : ¬Law BsSignal (fun a => argF "os.kill" (fun l => l.take 1 ++ [.int 9]) (bsSignal a)) := refutedBy bsSignal_iff (me1, V.int 2) syW
theorem bsSignal_wrong3 : ¬Law BsSignal (fun a => sk "_check_proc" (bsSignal a)) := refutedBy bsSignal_iff (me1, V.int 2) syW
/-- A signal goes to a process that has ended, whose number another one may have by now. -/
theorem bsSignal_wrong4 : ¬Law BsSignal (fun a => seeA "_returncode" nn (bsSignal a)) := refutedBy bsSignal_iff (me1, V.int 2) (syW [] [("_returncode", .ok (.int 0))])
theorem bsSignal_wrong5 : ¬Law BsSignal (fun a => passL "OSError" (bsSignal a)) := refutedBy bsSignal_iff (me1, V.int 2) (syW [] [] [("os.kill", [oops "PermissionError" ["OSError"]])])
theorem bsSignal_wrong6 : ¬Law BsSignal (fun a => do let _ ← (bsSignal a); fail noProcX) := refutedBy bsSignal_iff (me1, V.int 2) (syW [] [] [("os.kill", [oops "ProcessLookupError" ["OSError"]])])

/-! ### _connect_pipes() -/
/-- Nobody is told. -/
theorem bsPipes_wrong1 : ¬Law BsPipes (fun a => bsPipes (a.1, .none)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
theorem bsPipes_wrong2 : ¬Law BsPipes (fun a => sk "call_soon" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
/-- The calls come a second time. -/
theorem bsPipes_wrong3 : ¬Law BsPipes (fun a => ns "_pending_calls" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
theorem bsPipes_wrong4 : ¬Law BsPipes (fun a => sk "connect_write_pipe" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
theorem bsPipes_wrong5 : ¬Law BsPipes (fun a => argM "connect_read_pipe" (fun l => l.drop 1) (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
theorem bsPipes_wrong6 : ¬Law BsPipes (fun a => sk "set_result" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) syW
/-- A cancelled waiter gets a result. -/
theorem bsPipes_wrong7 : ¬Law BsPipes (fun a => hear "cancelled" no (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [("cancelled", [yes])])
/-- The pipes stay open after a cancellation. -/
theorem bsPipes_wrong8 : ¬Law BsPipes (fun a => sk "close" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [] [] [("await", [canc])])
/-- The waiter waits for ever. -/
theorem bsPipes_wrong9 : ¬Law BsPipes (fun a => sk "set_exception" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [] [] [("await", [ose])])
/-- The exception goes on too. -/
theorem bsPipes_wrong10 : ¬Law BsPipes (fun a => do let r ← (bsPipes a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [] [] [("await", [ose])])
theorem bsPipes_wrong11 : ¬Law BsPipes (fun a => passL "KeyboardInterrupt" (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [] [] [("await", [brk])])
theorem bsPipes_wrong12 : ¬Law BsPipes (fun a => argM "set_exception" (fun _ => [cancV]) (bsPipes a)) := refutedBy bsPipes_iff (me1, V.obj 53) (syW [] [] [("await", [ose])])
theorem bsProto_wrong1 : ¬Law BsProto (fun a => bsProto ("WriteSubprocessPipeProto", a.2)) := refutedBy bsProto_iff ("ReadSubprocessPipeProto", me1, 2) syW
theorem bsProto_wrong2 : ¬Law BsProto (fun a => bsProto (a.1, a.2.1, 1)) := refutedBy bsProto_iff ("ReadSubprocessPipeProto", me1, 2) syW
theorem bsProto_wrong3 : ¬Law BsProto (fun a => andV .none (bsProto a)) := refutedBy bsProto_iff ("ReadSubprocessPipeProto", me1, 2) (syW [] [] [("ReadSubprocessPipeProto", [o 5])])

/-! ### What the pipes and the process tell -/
theorem bsCall_wrong1 : ¬Law BsCall (fun a => sk "append" (bsCall a)) := refutedBy bsCall_iff (me1, V.obj 61, [V.int 1]) syW
/-- The protocol is told of data before connection_made(). -/
theorem bsCall_wrong2 : ¬Law BsCall (fun a => seeA "_pending_calls" nn (bsCall a)) := refutedBy bsCall_iff (me1, V.obj 61, [V.int 1]) syW
theorem bsCall_wrong3 : ¬Law BsCall (fun a => bsCall (a.1, a.2.1, [])) := refutedBy bsCall_iff (me1, V.obj 61, [V.int 1]) syW
/-- The call is put off for ever. -/
theorem bsCall_wrong4 : ¬Law BsCall (fun a => seeA "_pending_calls" (o 5) (bsCall a)) := refutedBy bsCall_iff (me1, V.obj 61, [V.int 1]) (syW [] [("_pending_calls", nn)])
theorem bsLost_wrong1 : ¬Law BsLost (fun a => sk "_try_finish" (bsLost a)) := refutedBy bsLost_iff (me1, V.int 1, V.none) syW
theorem bsLost_wrong2 : ¬Law BsLost (fun a => bsLost (a.1, a.2.1, .none)) := refutedBy bsLost_iff (me1, V.int 1, oseV) syW
theorem bsLost_wrong3 : ¬Law BsLost (fun a => asA "pipe_connection_lost" "connection_lost" (bsLost a)) := refutedBy bsLost_iff (me1, V.int 1, V.none) syW
theorem bsLost_wrong4 : ¬Law BsLost (fun a => sk "_call" (bsLost a)) := refutedBy bsLost_iff (me1, V.int 1, V.none) syW
theorem bsData_wrong1 : ¬Law BsData (fun a => sk "_call" (bsData a)) := refutedBy bsData_iff (me1, V.int 1, V.obj 5) syW
theorem bsData_wrong2 : ¬Law BsData (fun a => bsData (a.1, .int 2, a.2.2)) := refutedBy bsData_iff (me1, V.int 1, V.obj 5) syW
theorem bsData_wrong3 : ¬Law BsData (fun a => asA "pipe_data_received" "data_received" (bsData a)) := refutedBy bsData_iff (me1, V.int 1, V.obj 5) syW
theorem bsData_wrong4 : ¬Law BsData (fun a => do let r ← (bsData a); let _ ← me a.1 "_try_finish" [] []; return r) := refutedBy bsData_iff (me1, V.int 1, V.obj 5) syW
theorem bsExited_wrong1 : ¬Law BsExited (fun a => passL "AssertionError" (bsExited a)) := refutedBy bsExited_iff (me1, V.none) syW
theorem bsExited_wrong2 : ¬Law BsExited (fun a => passL "AssertionError" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) (syW [] [("_returncode", .ok (.int 0))])
theorem bsExited_wrong3 : ¬Law BsExited (fun a => ns "_returncode" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
/-- Popen does not learn the status. -/
theorem bsExited_wrong4 : ¬Law BsExited (fun a => ns "returncode" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
theorem bsExited_wrong5 : ¬Law BsExited (fun a => sk "_try_finish" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
/-- wait() waits for ever. -/
theorem bsExited_wrong6 : ¬Law BsExited (fun a => sk "set_result" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
theorem bsExited_wrong7 : ¬Law BsExited (fun a => argM "set_result" (fun _ => [.none]) (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
/-- A waiter that is done gets a result again. -/
theorem bsExited_wrong8 : ¬Law BsExited (fun a => hear "done" no (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) (syW [("done", [yes])])
theorem bsExited_wrong9 : ¬Law BsExited (fun a => ns "_exit_waiters" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
theorem bsExited_wrong10 : ¬Law BsExited (fun a => sk "logger.info" (bsExited a)) := refutedBy bsExited_iff (me1, V.int 3) syW
theorem bsWait_wrong1 : ¬Law BsWait (fun a => andV .none (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_exit_waiters", o 54)] [("await", [.ok (.int 3)])])
theorem bsWait_wrong2 : ¬Law BsWait (fun a => sk "add" (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_exit_waiters", o 54)] [("await", [.ok (.int 3)])])
/-- A waiter that is done stays in the set. -/
theorem bsWait_wrong3 : ¬Law BsWait (fun a => sk "discard" (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_exit_waiters", o 54)] [("await", [.ok (.int 3)])])
theorem bsWait_wrong4 : ¬Law BsWait (fun a => sk "discard" (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_exit_waiters", o 54)] [("await", [canc])])
/-- wait() after the end waits for ever. -/
theorem bsWait_wrong5 : ¬Law BsWait (fun a => seeA "_returncode" nn (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_returncode", .ok (.int 0)), ("_exit_waiters", o 54)] [("await", [.ok (.int 3)])])
theorem bsWait_wrong6 : ¬Law BsWait (fun a => passL "CancelledError" (bsWait a)) := refutedBy bsWait_iff me1 (syW [] [("_exit_waiters", o 54)] [("await", [canc])])
def finW (d : A := yes) (r : A := .ok (.int 0)) (f : A := no) (l : List V := [.obj 20, .obj 21]) : World := syW [("values", [.ok (V.list l)])] [("disconnected", d), ("_returncode", r), ("_finished", f)]
theorem bsFinish_wrong1 : ¬Law BsFinish (fun a => passL "AssertionError" (bsFinish a)) := refutedBy bsFinish_iff me1 (finW yes (.ok (.int 0)) yes)
theorem bsFinish_wrong2 : ¬Law BsFinish (fun a => ns "_finished" (bsFinish a)) := refutedBy bsFinish_iff me1 finW
/-- connection_lost() is never called. -/
theorem bsFinish_wrong3 : ¬Law BsFinish (fun a => sk "_call" (bsFinish a)) := refutedBy bsFinish_iff me1 finW
/-- Data that come later are lost. -/
theorem bsFinish_wrong4 : ¬Law BsFinish (fun a => seeA "disconnected" yes (bsFinish a)) := refutedBy bsFinish_iff me1 (finW no)
theorem bsFinish_wrong5 : ¬Law BsFinish (fun a => seeA "_returncode" (.ok (.int 0)) (bsFinish a)) := refutedBy bsFinish_iff me1 (finW yes nn)
/-- A pipe that is not connected yet does not count. -/
theorem bsFinish_wrong6 : ¬Law BsFinish (fun a => hear "values" (.ok .nil) (bsFinish a)) := refutedBy bsFinish_iff me1 (finW yes (.ok (.int 0)) no [.none])
theorem bsGone_wrong1 : ¬Law BsGone (fun a => sk "connection_lost" (bsGone a)) := refutedBy bsGone_iff (me1, V.none) syW
theorem bsGone_wrong2 : ¬Law BsGone (fun a => bsGone (a.1, .none)) := refutedBy bsGone_iff (me1, oseV) syW
theorem bsGone_wrong3 : ¬Law BsGone (fun a => ns "_loop" (bsGone a)) := refutedBy bsGone_iff (me1, V.none) syW
/-- The references stay when the protocol raises. -/
theorem bsGone_wrong4 : ¬Law BsGone (fun a => ns "_proc" (bsGone a)) := refutedBy bsGone_iff (me1, V.none) (syW [("connection_lost", [ose])])
theorem bsGone_wrong5 : ¬Law BsGone (fun a => passL "OSError" (bsGone a)) := refutedBy bsGone_iff (me1, V.none) (syW [("connection_lost", [ose])])

/-! ### The protocols of the pipes -/
theorem wpInit_wrong1 : ¬Law WpInit (fun a => ns "proc" (wpInit a)) := refutedBy wpInit_iff (me1, V.obj 2, V.int 0) syW
theorem wpInit_wrong2 : ¬Law WpInit (fun a => ns "pipe" (wpInit a)) := refutedBy wpInit_iff (me1, V.obj 2, V.int 0) syW
theorem wpInit_wrong3 : ¬Law WpInit (fun a => setTo "disconnected" (.bool true) (wpInit a)) := refutedBy wpInit_iff (me1, V.obj 2, V.int 0) syW
theorem wpInit_wrong4 : ¬Law WpInit (fun a => wpInit (a.1, a.2.1, .int 1)) := refutedBy wpInit_iff (me1, V.obj 2, V.int 0) syW
theorem wpMade_wrong1 : ¬Law WpMade (fun a => ns "pipe" (wpMade a)) := refutedBy wpMade_iff (me1, V.obj 5) syW
theorem wpMade_wrong2 : ¬Law WpMade (fun a => setTo "pipe" .none (wpMade a)) := refutedBy wpMade_iff (me1, V.obj 5) syW
theorem wpMade_wrong3 : ¬Law WpMade (fun a => andV a.2 (wpMade a)) := refutedBy wpMade_iff (me1, V.obj 5) syW
theorem wpRepr_wrong1 : ¬Law WpRepr (fun a => andV (st "<P fd=1 pipe=f>") (wpRepr a)) := refutedBy wpRepr_iff me1 syW
theorem wpRepr_wrong2 : ¬Law WpRepr (fun a => asA "fd" "pid" (wpRepr a)) := refutedBy wpRepr_iff me1 syW
theorem wpRepr_wrong3 : ¬Law WpRepr (fun a => hear "repr" (.ok (st "<WriteTransport>")) (wpRepr a)) := refutedBy wpRepr_iff me1 syW
theorem wpLost_wrong1 : ¬Law WpLost (fun a => ns "disconnected" (wpLost a)) := refutedBy wpLost_iff (me1, V.none) syW
theorem wpLost_wrong2 : ¬Law WpLost (fun a => ns "proc" (wpLost a)) := refutedBy wpLost_iff (me1, V.none) syW
theorem wpLost_wrong3 : ¬Law WpLost (fun a => sk "_pipe_connection_lost" (wpLost a)) := refutedBy wpLost_iff (me1, V.none) syW
theorem wpLost_wrong4 : ¬Law WpLost (fun a => wpLost (a.1, .none)) := refutedBy wpLost_iff (me1, oseV) syW
/-- proc is given up after an exception too. -/
theorem wpLost_wrong5 : ¬Law WpLost (fun a => do match ← tryL (wpLost a) ["OSError"] with | .inl e => let _ ← sets a.1 "proc" .none; fail e | .inr v => return v) := refutedBy wpLost_iff (me1, V.none) (syW [("_pipe_connection_lost", [ose])])
theorem rpData_wrong1 : ¬Law RpData (fun a => sk "_pipe_data_received" (rpData a)) := refutedBy rpData_iff (me1, V.obj 5) syW
theorem rpData_wrong2 : ¬Law RpData (fun a => rpData (a.1, .none)) := refutedBy rpData_iff (me1, V.obj 5) syW
theorem rpData_wrong3 : ¬Law RpData (fun a => asA "fd" "pipe" (rpData a)) := refutedBy rpData_iff (me1, V.obj 5) syW
/-! Shared bodies: the methods that give one field, that send a signal and that stop the protocol -/
theorem bsField_wrong1 : ¬Law (BsField "_protocol") (fun a => andV (.int 7) (bsField "_protocol" a)) := refutedBy bsField_iff me1 syW
theorem bsField_wrong2 : ¬Law (BsField "_protocol") (fun a => bsField "_closed" a) := refutedBy bsField_iff me1 syW
theorem bsField_wrong3 : ¬Law (BsField "_protocol") (fun a => passL "AttributeError" (bsField "_protocol" a)) := refutedBy bsField_iff me1 (syW [] [("_protocol", err "AttributeError")])
theorem bsField_wrong4 : ¬Law (BsField "_closed") (fun a => andV (.int 7) (bsField "_closed" a)) := refutedBy bsField_iff me1 syW
theorem bsField_wrong5 : ¬Law (BsField "_closed") (fun a => bsField "_pid" a) := refutedBy bsField_iff me1 syW
theorem bsField_wrong6 : ¬Law (BsField "_closed") (fun a => passL "AttributeError" (bsField "_closed" a)) := refutedBy bsField_iff me1 (syW [] [("_closed", err "AttributeError")])
theorem bsField_wrong7 : ¬Law (BsField "_pid") (fun a => andV (.int 7) (bsField "_pid" a)) := refutedBy bsField_iff me1 syW
theorem bsField_wrong8 : ¬Law (BsField "_pid") (fun a => bsField "_returncode" a) := refutedBy bsField_iff me1 syW
theorem bsField_wrong9 : ¬Law (BsField "_pid") (fun a => passL "AttributeError" (bsField "_pid" a)) := refutedBy bsField_iff me1 (syW [] [("_pid", err "AttributeError")])
theorem bsField_wrong10 : ¬Law (BsField "_returncode") (fun a => andV (.int 7) (bsField "_returncode" a)) := refutedBy bsField_iff me1 syW
theorem bsField_wrong11 : ¬Law (BsField "_returncode") (fun a => bsField "_protocol" a) := refutedBy bsField_iff me1 syW
theorem bsField_wrong12 : ¬Law (BsField "_returncode") (fun a => passL "AttributeError" (bsField "_returncode" a)) := refutedBy bsField_iff me1 (syW [] [("_returncode", err "AttributeError")])
theorem bsSend_wrong1 : ¬Law (BsSend 15) (fun a => bsSend 9 a) := refutedBy bsSend_iff me1 syW
theorem bsSend_wrong2 : ¬Law (BsSend 15) (fun a => sk "send_signal" (bsSend 15 a)) := refutedBy bsSend_iff me1 syW
theorem bsSend_wrong3 : ¬Law (BsSend 15) (fun a => passL "OSError" (bsSend 15 a)) := refutedBy bsSend_iff me1 (syW [("send_signal", [ose])])
theorem bsSend_wrong4 : ¬Law (BsSend 9) (fun a => bsSend 15 a) := refutedBy bsSend_iff me1 syW
theorem bsSend_wrong5 : ¬Law (BsSend 9) (fun a => sk "send_signal" (bsSend 9 a)) := refutedBy bsSend_iff me1 syW
theorem bsSend_wrong6 : ¬Law (BsSend 9) (fun a => passL "OSError" (bsSend 9 a)) := refutedBy bsSend_iff me1 (syW [("send_signal", [ose])])
theorem wpFlow_wrong1 : ¬Law (WpFlow "pause_writing") (fun a => wpFlow "resume_writing" a) := refutedBy wpFlow_iff me1 syW
theorem wpFlow_wrong2 : ¬Law (WpFlow "pause_writing") (fun a => sk "pause_writing" (wpFlow "pause_writing" a)) := refutedBy wpFlow_iff me1 syW
theorem wpFlow_wrong3 : ¬Law (WpFlow "pause_writing") (fun a => passL "OSError" (wpFlow "pause_writing" a)) := refutedBy wpFlow_iff me1 (syW [("pause_writing", [ose])])
theorem wpFlow_wrong4 : ¬Law (WpFlow "resume_writing") (fun a => wpFlow "pause_writing" a) := refutedBy wpFlow_iff me1 syW
theorem wpFlow_wrong5 : ¬Law (WpFlow "resume_writing") (fun a => sk "resume_writing" (wpFlow "resume_writing" a)) := refutedBy wpFlow_iff me1 syW
theorem wpFlow_wrong6 : ¬Law (WpFlow "resume_writing") (fun a => passL "OSError" (wpFlow "resume_writing" a)) := refutedBy wpFlow_iff me1 (syW [("resume_writing", [ose])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
