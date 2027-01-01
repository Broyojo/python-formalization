import PyLean.TextLibs.Aio.Subproc
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/subprocess.py: wrong functions that the laws of Aio/Subproc.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def pipeX : A := oops "BrokenPipeError" ["ConnectionError", "OSError"]
/-- The three streams are the objects 11, 12 and 13, the loop is 14, the transport 15 and the protocol 16. -/
def quS (i : A := o 11) (u : A := o 12) (e : A := o 13) (x : List (String × A) := []) : List (String × A) := x ++ [("stdin", i), ("stdout", u), ("stderr", e), ("_loop", o 14), ("_transport", o 15), ("_protocol", o 16), ("__class__", o 18), ("__name__", .ok (st "P")), ("pid", .ok (.int 42)), ("_process_exited", yes), ("_pipe_fds", .ok .nil), ("_stdin_closed", o 17), ("_limit", .ok (.int 9))]
def quW (ms : List (String × List A) := []) (at_ : List (String × A) := quS) (fs : List (String × List A) := []) : World := mW (ms ++ [("get_debug", [yes])]) at_ (fs ++ [("repr", [.ok (st "<r>")])])

/-! ### SubprocessStreamProtocol -/
theorem spInit_wrong1 : ¬Law SpInit (fun a => ns "_limit" (spInit a)) := refutedBy spInit_iff (me1, V.int 9, V.obj 14) quW
theorem spInit_wrong2 : ¬Law SpInit (fun a => ns "stdin" (spInit a)) := refutedBy spInit_iff (me1, V.int 9, V.obj 14) quW
theorem spInit_wrong3 : ¬Law SpInit (fun a => ns "_stdin_closed" (spInit a)) := refutedBy spInit_iff (me1, V.int 9, V.obj 14) quW
theorem spInit_wrong4 : ¬Law SpInit (fun a => setTo "_process_exited" (.bool true) (spInit a)) := refutedBy spInit_iff (me1, V.int 9, V.obj 14) quW
/-- The running loop is asked for, and not the one that is given. -/
theorem spInit_wrong5 : ¬Law SpInit (fun a => spInit (a.1, a.2.1, .none)) := refutedBy spInit_iff (me1, V.int 9, V.obj 14) quW
theorem spRepr_wrong1 : ¬Law SpRepr (fun a => asA "stderr" "stdout" (spRepr a)) := refutedBy spRepr_iff me1 quW
/-- stdin is not shown. -/
theorem spRepr_wrong2 : ¬Law SpRepr (fun a => seeA "stdin" nn (spRepr a)) := refutedBy spRepr_iff me1 quW
theorem spRepr_wrong3 : ¬Law SpRepr (fun a => andV (st "<P stdin='<r>'>") (spRepr a)) := refutedBy spRepr_iff me1 quW
/-- The pipes that are open are not noted down. -/
theorem spMade_wrong1 : ¬Law SpMade (fun a => sk "append" (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
/-- The limit is lost. -/
theorem spMade_wrong2 : ¬Law SpMade (fun a => nk "streams.StreamReader" (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
theorem spMade_wrong3 : ¬Law SpMade (fun a => nk "streams.StreamWriter" (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
theorem spMade_wrong4 : ¬Law SpMade (fun a => sk "set_transport" (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
/-- There is no pipe. -/
theorem spMade_wrong5 : ¬Law SpMade (fun a => hear "get_pipe_transport" ok (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
theorem spMade_wrong6 : ¬Law SpMade (fun a => argM "get_pipe_transport" (fun _ => [.int 0]) (spMade a)) := refutedBy spMade_iff (me1, V.obj 15) (quW [("get_pipe_transport", [o 21, o 22, o 20])])
theorem spData_wrong1 : ¬Law SpData (fun a => sk "feed_data" (spData a)) := refutedBy spData_iff (me1, V.int 1, V.obj 5) quW
theorem spData_wrong2 : ¬Law SpData (fun a => argM "feed_data" (fun _ => [bytesV []]) (spData a)) := refutedBy spData_iff (me1, V.int 1, V.obj 5) quW
/-- The data of stdout go to stderr. -/
theorem spData_wrong3 : ¬Law SpData (fun a => spData (a.1, .int 2, a.2.2)) := refutedBy spData_iff (me1, V.int 1, V.obj 5) quW
/-- The data of any other number go to stdin. -/
theorem spData_wrong4 : ¬Law SpData (fun a => do let r ← (spData a); let i ← rd a.1 "stdin"; let _ ← me i "feed_data" [a.2.2] []; return r) := refutedBy spData_iff (me1, V.int 3, V.obj 5) quW
/-- The writer stays open. -/
theorem spLost_wrong1 : ¬Law SpLost (fun a => sk "close" (spLost a)) := refutedBy spLost_iff (me1, V.int 0, V.none) quW
theorem spLost_wrong2 : ¬Law SpLost (fun a => sk "connection_lost" (spLost a)) := refutedBy spLost_iff (me1, V.int 0, V.none) quW
theorem spLost_wrong3 : ¬Law SpLost (fun a => sk "set_result" (spLost a)) := refutedBy spLost_iff (me1, V.int 0, V.none) quW
/-- The exception is not told. -/
theorem spLost_wrong4 : ¬Law SpLost (fun a => spLost (a.1, a.2.1, .none)) := refutedBy spLost_iff (me1, V.int 0, oseV) quW
theorem spLost_wrong5 : ¬Law SpLost (fun a => ns "_log_traceback" (spLost a)) := refutedBy spLost_iff (me1, V.int 0, oseV) quW
theorem spLost_wrong6 : ¬Law SpLost (fun a => sk "feed_eof" (spLost a)) := refutedBy spLost_iff (me1, V.int 1, V.none) quW
theorem spLost_wrong7 : ¬Law SpLost (fun a => sk "set_exception" (spLost a)) := refutedBy spLost_iff (me1, V.int 2, oseV) quW
/-- The pipe is still thought to be open. -/
theorem spLost_wrong8 : ¬Law SpLost (fun a => sk "remove" (spLost a)) := refutedBy spLost_iff (me1, V.int 2, V.none) (quW [] (quS (o 11) (o 12) (o 13) [("_pipe_fds", o 19)]) [("in", [yes])])
theorem spLost_wrong9 : ¬Law SpLost (fun a => sk "_maybe_close_transport" (spLost a)) := refutedBy spLost_iff (me1, V.int 2, V.none) quW
theorem spLost_wrong10 : ¬Law SpLost (fun a => passL "OSError" (spLost a)) := refutedBy spLost_iff (me1, V.int 0, V.none) (quW [("close", [ose])])
theorem spExited_wrong1 : ¬Law SpExited (fun a => ns "_process_exited" (spExited a)) := refutedBy spExited_iff me1 quW
theorem spExited_wrong2 : ¬Law SpExited (fun a => setTo "_process_exited" (.bool false) (spExited a)) := refutedBy spExited_iff me1 quW
theorem spExited_wrong3 : ¬Law SpExited (fun a => sk "_maybe_close_transport" (spExited a)) := refutedBy spExited_iff me1 quW
theorem spMaybe_wrong1 : ¬Law SpMaybe (fun a => sk "close" (spMaybe a)) := refutedBy spMaybe_iff me1 quW
theorem spMaybe_wrong2 : ¬Law SpMaybe (fun a => ns "_transport" (spMaybe a)) := refutedBy spMaybe_iff me1 quW
/-- The transport is closed while the process runs. -/
theorem spMaybe_wrong3 : ¬Law SpMaybe (fun a => seeA "_process_exited" yes (spMaybe a)) := refutedBy spMaybe_iff me1 (quW [] (quS (o 11) (o 12) (o 13) [("_process_exited", no)]))
/-- It is closed while a pipe is open. -/
theorem spMaybe_wrong4 : ¬Law SpMaybe (fun a => seeA "_pipe_fds" (.ok .nil) (spMaybe a)) := refutedBy spMaybe_iff me1 (quW [] (quS (o 11) (o 12) (o 13) [("_pipe_fds", .ok (V.list [.int 1]))]))
theorem spWaiter_wrong1 : ¬Law SpWaiter (fun a => andV .none (spWaiter a)) := refutedBy spWaiter_iff (me1, V.obj 11) quW
theorem spWaiter_wrong2 : ¬Law SpWaiter (fun a => do let f ← rd a.1 "_stdin_closed"; return f) := refutedBy spWaiter_iff (me1, V.obj 11) quW
/-- Each stream has this waiter. -/
theorem spWaiter_wrong3 : ¬Law SpWaiter (fun a => do let f ← rd a.1 "_stdin_closed"; return f) := refutedBy spWaiter_iff (me1, V.obj 12) quW
theorem spWaiter_wrong4 : ¬Law SpWaiter (fun a => asA "stdin" "stdout" (spWaiter a)) := refutedBy spWaiter_iff (me1, V.obj 12) quW

/-! ### Process -/
theorem prInit_wrong1 : ¬Law PrInit (fun a => ns "_loop" (prInit a)) := refutedBy prInit_iff (me1, V.obj 15, V.obj 16, V.obj 14) quW
theorem prInit_wrong2 : ¬Law PrInit (fun a => ns "stdin" (prInit a)) := refutedBy prInit_iff (me1, V.obj 15, V.obj 16, V.obj 14) quW
theorem prInit_wrong3 : ¬Law PrInit (fun a => ns "pid" (prInit a)) := refutedBy prInit_iff (me1, V.obj 15, V.obj 16, V.obj 14) quW
/-- stderr is stdout. -/
theorem prInit_wrong4 : ¬Law PrInit (fun a => asA "stderr" "stdout" (prInit a)) := refutedBy prInit_iff (me1, V.obj 15, V.obj 16, V.obj 14) quW
theorem prInit_wrong5 : ¬Law PrInit (fun a => asA "get_pid" "get_returncode" (prInit a)) := refutedBy prInit_iff (me1, V.obj 15, V.obj 16, V.obj 14) quW
theorem prRepr_wrong1 : ¬Law PrRepr (fun a => andV (st "<Process 42>") (prRepr a)) := refutedBy prRepr_iff me1 quW
theorem prRepr_wrong2 : ¬Law PrRepr (fun a => asA "pid" "_pid" (prRepr a)) := refutedBy prRepr_iff me1 quW
theorem prRepr_wrong3 : ¬Law PrRepr (fun a => do let r ← prRepr a; let _ ← me a "_wait" [] []; return r) := refutedBy prRepr_iff me1 quW
theorem prCode_wrong1 : ¬Law PrCode (fun a => andV .none (prCode a)) := refutedBy prCode_iff me1 (quW [("get_returncode", [.ok (.int 3)])])
theorem prCode_wrong2 : ¬Law PrCode (fun a => asA "get_returncode" "get_pid" (prCode a)) := refutedBy prCode_iff me1 (quW [("get_returncode", [.ok (.int 3)])])
theorem prCode_wrong3 : ¬Law PrCode (fun a => asA "_transport" "_protocol" (prCode a)) := refutedBy prCode_iff me1 (quW [("get_returncode", [.ok (.int 3)])])
theorem prWait_wrong1 : ¬Law PrWait (fun a => andV .none (prWait a)) := refutedBy prWait_iff me1 (quW [("_wait", [o 31])] quS [("await", [.ok (.int 3)])])
theorem prWait_wrong2 : ¬Law PrWait (fun a => asA "_wait" "wait" (prWait a)) := refutedBy prWait_iff me1 (quW [("_wait", [o 31])] quS [("await", [.ok (.int 3)])])
/-- The coroutine is given as it is. -/
theorem prWait_wrong3 : ¬Law PrWait (fun a => sk "await" (prWait a)) := refutedBy prWait_iff me1 (quW [("_wait", [o 31])] quS [("await", [.ok (.int 3)])])
theorem prWait_wrong4 : ¬Law PrWait (fun a => passL "CancelledError" (prWait a)) := refutedBy prWait_iff me1 (quW [("_wait", [o 31])] quS [("await", [canc])])
theorem prSignal_wrong1 : ¬Law PrSignal (fun a => sk "send_signal" (prSignal a)) := refutedBy prSignal_iff (me1, V.int 2) quW
theorem prSignal_wrong2 : ¬Law PrSignal (fun a => argM "send_signal" (fun _ => [.int 9]) (prSignal a)) := refutedBy prSignal_iff (me1, V.int 2) quW
theorem prSignal_wrong3 : ¬Law PrSignal (fun a => passL "OSError" (prSignal a)) := refutedBy prSignal_iff (me1, V.int 2) (quW [("send_signal", [ose])])
theorem prSignal_wrong4 : ¬Law PrSignal (fun a => do let t ← rd a.1 "_transport"; me t "send_signal" [a.2] [] >>= fun r => return r) := refutedBy prSignal_iff (me1, V.int 2) (quW [("send_signal", [o 5])])
theorem prTerm_wrong1 : ¬Law PrTerm (fun a => sk "terminate" (prTerm a)) := refutedBy prTerm_iff me1 quW
theorem prTerm_wrong2 : ¬Law PrTerm (fun a => asA "terminate" "kill" (prTerm a)) := refutedBy prTerm_iff me1 quW
theorem prTerm_wrong3 : ¬Law PrTerm (fun a => passL "OSError" (prTerm a)) := refutedBy prTerm_iff me1 (quW [("terminate", [ose])])
theorem prKill_wrong1 : ¬Law PrKill (fun a => sk "kill" (prKill a)) := refutedBy prKill_iff me1 quW
theorem prKill_wrong2 : ¬Law PrKill (fun a => asA "kill" "terminate" (prKill a)) := refutedBy prKill_iff me1 quW
theorem prKill_wrong3 : ¬Law PrKill (fun a => passL "OSError" (prKill a)) := refutedBy prKill_iff me1 (quW [("kill", [ose])])
/-- The pipe takes the input; n is what write() does, and c how the await ends. -/
def feedW (n : A := ok) (c : A := ok) : World := quW [("write", [n]), ("drain", [o 31])] quS [("await", [c])]
theorem prFeed_wrong1 : ¬Law PrFeed (fun a => sk "write" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) feedW
theorem prFeed_wrong2 : ¬Law PrFeed (fun a => sk "drain" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) feedW
/-- The process waits for more. -/
theorem prFeed_wrong3 : ¬Law PrFeed (fun a => sk "close" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) feedW
theorem prFeed_wrong4 : ¬Law PrFeed (fun a => sk "logger.debug" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) feedW
theorem prFeed_wrong5 : ¬Law PrFeed (fun a => argM "write" (fun _ => [bytesV []]) (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) feedW
/-- Any OSError is dropped. -/
theorem prFeed_wrong6 : ¬Law PrFeed (fun a => passL "OSError" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) (feedW ose)
theorem prFeed_wrong7 : ¬Law PrFeed (fun a => passL "CancelledError" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) (feedW ok canc)
/-- A process that has gone is an error. -/
theorem prFeed_wrong8 : ¬Law PrFeed (fun a => do let r ← (prFeed a); fail (builtinX "BrokenPipeError" ["ConnectionError", "OSError"] [])) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) (feedW pipeX)
/-- stdin stays open when the process has gone. -/
theorem prFeed_wrong9 : ¬Law PrFeed (fun a => sk "close" (prFeed a)) := refutedBy prFeed_iff (me1, bytesV (cs "ab")) (feedW pipeX)
/-- An empty input is none. -/
theorem prFeed_wrong10 : ¬Law PrFeed (fun a => prFeed (a.1, if a.2 = bytesV [] then .none else a.2)) := refutedBy prFeed_iff (me1, bytesV []) feedW
theorem prNoop_wrong1 : ¬Law PrNoop (fun a => return .bool false) := refutedBy prNoop_iff me1 quW
theorem prNoop_wrong2 : ¬Law PrNoop (fun a => fail notImplX) := refutedBy prNoop_iff me1 quW
theorem prNoop_wrong3 : ¬Law PrNoop (fun a => do let _ ← me a "_wait" [] []; return .none) := refutedBy prNoop_iff me1 quW
/-- The output is lost. -/
theorem prRead_wrong1 : ¬Law PrRead (fun a => andV .none (prRead a)) := refutedBy prRead_iff (me1, V.int 1) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
theorem prRead_wrong2 : ¬Law PrRead (fun a => sk "close" (prRead a)) := refutedBy prRead_iff (me1, V.int 1) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
theorem prRead_wrong3 : ¬Law PrRead (fun a => sk "logger.debug" (prRead a)) := refutedBy prRead_iff (me1, V.int 1) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
/-- Always stdout -/
theorem prRead_wrong4 : ¬Law PrRead (fun a => prRead (a.1, .int 1)) := refutedBy prRead_iff (me1, V.int 2) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
theorem prRead_wrong5 : ¬Law PrRead (fun a => argM "get_pipe_transport" (fun _ => [.int 2]) (prRead a)) := refutedBy prRead_iff (me1, V.int 1) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
theorem prRead_wrong6 : ¬Law PrRead (fun a => passL "AssertionError" (prRead a)) := refutedBy prRead_iff (me1, V.int 3) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [.ok (bytesV (cs "x"))])])
theorem prRead_wrong7 : ¬Law PrRead (fun a => passL "CancelledError" (prRead a)) := refutedBy prRead_iff (me1, V.int 1) (quW [("get_pipe_transport", [o 21]), ("read", [o 31])] quS [("await", [canc])])
/-- The input is not passed on. -/
theorem prComm_wrong1 : ¬Law PrComm (fun a => prComm (a.1, none)) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
/-- stderr comes first. -/
theorem prComm_wrong2 : ¬Law PrComm (fun a => do let r ← (prComm a); let l := r.members.getD []; return V.list [nthV l 1, nthV l 0]) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
theorem prComm_wrong3 : ¬Law PrComm (fun a => do let r ← (prComm a); let l := r.members.getD []; return V.list [.int 1, nthV l 0, nthV l 1]) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
/-- The end of the process is not waited for. -/
theorem prComm_wrong4 : ¬Law PrComm (fun a => sk "wait" (prComm a)) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
theorem prComm_wrong5 : ¬Law PrComm (fun a => argF "tasks.gather" (fun l => l.reverse) (prComm a)) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
/-- stdout is read twice. -/
theorem prComm_wrong6 : ¬Law PrComm (fun a => argM "_read_stream" (fun _ => [.int 1]) (prComm a)) := refutedBy prComm_iff (me1, some (bytesV (cs "ab"))) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])
theorem prComm_wrong7 : ¬Law PrComm (fun a => prComm (a.1, some (dflt a.2 (bytesV [])))) := refutedBy prComm_iff (me1, none) (quW [("_feed_stdin", [o 31]), ("_read_stream", [o 32, o 33]), ("wait", [o 34])] quS [("tasks.gather", [o 35]), ("await", [.ok (V.list [.int 1, .int 2, .int 3]), .ok (.int 0)])])

/-! ### create_subprocess_shell() and create_subprocess_exec() -/
theorem spMake_wrong1 : ¬Law SpMake (fun a => spMake (a.2, a.1)) := refutedBy spMake_iff (V.int 9, V.obj 14) quW
theorem spMake_wrong2 : ¬Law SpMake (fun a => nk "SubprocessStreamProtocol" (spMake a)) := refutedBy spMake_iff (V.int 9, V.obj 14) quW
theorem spMake_wrong3 : ¬Law SpMake (fun a => andV .none (spMake a)) := refutedBy spMake_iff (V.int 9, V.obj 14) (quW [] quS [("SubprocessStreamProtocol", [o 5])])
def chanW : World := quW [("subprocess_shell", [o 31]), ("subprocess_exec", [o 31])] quS [("events.get_running_loop", [o 14]), ("await", [.ok (V.list [.obj 15, .obj 16])]), ("Process", [o 5])]
def chA : ChildBy := ⟨[st "ls", st "-l"], none, some (.int (-1)), none, none, [(cs "cwd", st "/")]⟩
/-! Both methods of the loop -/
theorem spChild_wrong1 : ¬Law (SpChild "subprocess_shell") (fun a => spChild "subprocess_shell" { a with limit := some (dflt a.limit (.int 0)) }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong2 : ¬Law (SpChild "subprocess_shell") (fun a => spChild "subprocess_shell" { a with stdin := some (dflt a.stdin (.int (-1))) }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong3 : ¬Law (SpChild "subprocess_shell") (fun a => spChild "subprocess_shell" { a with cmd := a.cmd.take 1 }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong4 : ¬Law (SpChild "subprocess_shell") (fun a => spChild "subprocess_shell" { a with kw := [] }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong5 : ¬Law (SpChild "subprocess_shell") (fun a => spChild "subprocess_shell" { a with stderr := a.stdout }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong6 : ¬Law (SpChild "subprocess_shell") (fun a => andV .none (spChild "subprocess_shell" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong7 : ¬Law (SpChild "subprocess_shell") (fun a => argF "Process" (fun l => [nthV l 1, nthV l 0, nthV l 2]) (spChild "subprocess_shell" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong8 : ¬Law (SpChild "subprocess_shell") (fun a => asA "subprocess_shell" "subprocess_exec" (spChild "subprocess_shell" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong9 : ¬Law (SpChild "subprocess_shell") (fun a => do let r ← tryL (spChild "subprocess_shell" a) ["OSError"]; return .none) := refutedBy spChild_iff chA chanW
theorem spChild_wrong10 : ¬Law (SpChild "subprocess_exec") (fun a => spChild "subprocess_exec" { a with limit := some (dflt a.limit (.int 0)) }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong11 : ¬Law (SpChild "subprocess_exec") (fun a => spChild "subprocess_exec" { a with stdin := some (dflt a.stdin (.int (-1))) }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong12 : ¬Law (SpChild "subprocess_exec") (fun a => spChild "subprocess_exec" { a with cmd := a.cmd.take 1 }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong13 : ¬Law (SpChild "subprocess_exec") (fun a => spChild "subprocess_exec" { a with kw := [] }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong14 : ¬Law (SpChild "subprocess_exec") (fun a => spChild "subprocess_exec" { a with stderr := a.stdout }) := refutedBy spChild_iff chA chanW
theorem spChild_wrong15 : ¬Law (SpChild "subprocess_exec") (fun a => andV .none (spChild "subprocess_exec" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong16 : ¬Law (SpChild "subprocess_exec") (fun a => argF "Process" (fun l => [nthV l 1, nthV l 0, nthV l 2]) (spChild "subprocess_exec" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong17 : ¬Law (SpChild "subprocess_exec") (fun a => asA "subprocess_exec" "subprocess_shell" (spChild "subprocess_exec" a)) := refutedBy spChild_iff chA chanW
theorem spChild_wrong18 : ¬Law (SpChild "subprocess_exec") (fun a => do let r ← tryL (spChild "subprocess_exec" a) ["OSError"]; return .none) := refutedBy spChild_iff chA chanW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
