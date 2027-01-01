import PyLean.TextLibs.Aio.UnixSig
import PyLean.TextLibs.Aio.WrongSelWire

/-! Lib/asyncio/unix_events.py, signals: wrong functions that the laws of Aio/UnixSig.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _signal_handlers is the object 45, which is true and has the handle 33 for each signal; the number of each OSError is 22, EINVAL. -/
def usW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := elW (ms ++ [("get", [o 33])])
  (x ++ [("_signal_handlers", o 45), ("_csock", o 22)]) (fs ++ [("hasattr", [yes]), ("os.getpid", [.ok (.int 7)]), ("os.pidfd_open", [.ok (.int 8)]), ("coroutines.iscoroutine", [no]), ("coroutines._iscoroutinefunction", [no]), ("sys.is_finalizing", [no]), ("os.waitstatus_to_exitcode", [.ok (.int 3)]), ("_PidfdChildWatcher", [o 46]), ("_ThreadedChildWatcher", [o 47]), ("errno", [.ok (.int 22)]), ("in", [yes]), ("signal.valid_signals", [o 48]), ("iter", [o 49]), ("next", [.ok (.int 10), oops "StopIteration"]), ("_UnixReadPipeTransport", [o 50]), ("_UnixWritePipeTransport", [o 51])])
/-- The same, and no handler is left. -/
def lastW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := usW ms x (fs ++ [("bool", [no])])
theorem usgNoop_wrong1 : ¬Law UsgNoop (fun a => return a.1) := refutedBy usgNoop_iff (V.int 10, V.none) usW
theorem usgNoop_wrong2 : ¬Law UsgNoop (fun a => return .bool true) := refutedBy usgNoop_iff (V.int 10, V.none) usW
theorem usgNoop_wrong3 : ¬Law UsgNoop (fun a => fail notImplX) := refutedBy usgNoop_iff (V.int 10, V.none) usW
/-- The status is given back as it is. -/
theorem usgCode_wrong1 : ¬Law UsgCode (fun a => return a) := refutedBy usgCode_iff (V.int 768) usW
theorem usgCode_wrong2 : ¬Law UsgCode (fun a => andV (.int 0) (usgCode a)) := refutedBy usgCode_iff (V.int 768) usW
/-- None for a status that is not understood -/
theorem usgCode_wrong3 : ¬Law UsgCode (fun a => do let r ← (usgCode a); if r = a then return .none else return r) := refutedBy usgCode_iff (V.int 768) (usW [] [] [("os.waitstatus_to_exitcode", [oops "ValueError"])])
theorem usgCode_wrong4 : ¬Law UsgCode (fun a => do match ← tryL (usgCode a) ["TypeError"] with | .inl _ => return a | .inr v => return v) := refutedBy usgCode_iff (V.int 768) (usW [] [] [("os.waitstatus_to_exitcode", [oops "TypeError"])])
/-- The descriptor stays open. -/
theorem usgCan_wrong1 : ¬Law UsgCan (fun a => sk "os.close" (usgCan a)) := refutedBy usgCan_iff () usW
theorem usgCan_wrong2 : ¬Law UsgCan (fun a => andV (.bool true) (usgCan a)) := refutedBy usgCan_iff () (usW [] [] [("os.pidfd_open", [ose])])
theorem usgCan_wrong3 : ¬Law UsgCan (fun a => hear "hasattr" yes (usgCan a)) := refutedBy usgCan_iff () (usW [] [] [("hasattr", [no])])
theorem usgCan_wrong4 : ¬Law UsgCan (fun a => argF "os.pidfd_open" (fun _ => [.int 7]) (usgCan a)) := refutedBy usgCan_iff () usW
theorem usgCan_wrong5 : ¬Law UsgCan (fun a => do let _ ← (usgCan a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy usgCan_iff () (usW [] [] [("os.pidfd_open", [ose])])
theorem usgInit_wrong1 : ¬Law UsgInit (fun a => ns "_signal_handlers" (usgInit a)) := refutedBy usgInit_iff (me1, none) usW
theorem usgInit_wrong2 : ¬Law UsgInit (fun a => ns "_unix_server_sockets" (usgInit a)) := refutedBy usgInit_iff (me1, none) usW
theorem usgInit_wrong3 : ¬Law UsgInit (fun a => ns "_watcher" (usgInit a)) := refutedBy usgInit_iff (me1, none) usW
/-- The threads are used in each case. -/
theorem usgInit_wrong4 : ¬Law UsgInit (fun a => hear "hasattr" no (usgInit a)) := refutedBy usgInit_iff (me1, none) usW
theorem usgInit_wrong5 : ¬Law UsgInit (fun a => hear "hasattr" yes (usgInit a)) := refutedBy usgInit_iff (me1, none) (usW [] [] [("hasattr", [no])])
theorem usgInit_wrong6 : ¬Law UsgInit (fun a => usgInit (a.1, none)) := refutedBy usgInit_iff (me1, some (V.obj 29)) usW
theorem usgClose_wrong1 : ¬Law UsgClose (fun a => sk "remove_signal_handler" (usgClose a)) := refutedBy usgClose_iff me1 usW
theorem usgClose_wrong2 : ¬Law UsgClose (fun a => hear "sys.is_finalizing" no (usgClose a)) := refutedBy usgClose_iff me1 (usW [] [] [("sys.is_finalizing", [yes])])
theorem usgClose_wrong3 : ¬Law UsgClose (fun a => sk "warnings.warn" (usgClose a)) := refutedBy usgClose_iff me1 (usW [] [] [("sys.is_finalizing", [yes])])
theorem usgClose_wrong4 : ¬Law UsgClose (fun a => sk "clear" (usgClose a)) := refutedBy usgClose_iff me1 (usW [] [] [("sys.is_finalizing", [yes])])
theorem usgClose_wrong5 : ¬Law UsgClose (fun a => sk "_close_self_pipe" (usgClose a)) := refutedBy usgClose_iff me1 usW
/-- The handlers of a loop that is closed already stay. -/
theorem usgClose_wrong6 : ¬Law UsgClose (fun a => do if (← askB a "is_closed" [] []) = true then return .none else usgClose a) := refutedBy usgClose_iff me1 (usW [("is_closed", [yes])])
theorem usgClose_wrong7 : ¬Law UsgClose (fun a => passL "RuntimeError" (usgClose a)) := refutedBy usgClose_iff me1 (usW [("is_running", [yes])])
theorem usgData_wrong1 : ¬Law UsgData (fun a => sk "_handle_signal" (usgData a)) := refutedBy usgData_iff (me1, bytesV [0, 10]) usW
theorem usgData_wrong2 : ¬Law UsgData (fun a => argM "_handle_signal" (fun _ => [.int 0]) (usgData a)) := refutedBy usgData_iff (me1, bytesV [0, 10]) usW
/-- The bytes of _write_to_self() are signals. -/
theorem usgData_wrong3 : ¬Law UsgData (fun a => do let _ ← forL a.2 () fun _ n => (do let _ ← me a.1 "_handle_signal" [n] []; return () : L Unit); return .none) := refutedBy usgData_iff (me1, bytesV [0, 10]) usW
theorem usgData_wrong4 : ¬Law UsgData (fun a => passL "RuntimeError" (usgData a)) := refutedBy usgData_iff (me1, bytesV [0, 10]) (usW [("_handle_signal", [oops "RuntimeError"])])
theorem usgCheck_wrong1 : ¬Law UsgCheck (fun a => hear "in" yes (usgCheck a)) := refutedBy usgCheck_iff (me1, V.int 10) (usW [] [] [("in", [no])])
theorem usgCheck_wrong2 : ¬Law UsgCheck (fun a => andV (.int 10) (usgCheck a)) := refutedBy usgCheck_iff (me1, V.int 10) usW
theorem usgCheck_wrong3 : ¬Law UsgCheck (fun a => passL "TypeError" (usgCheck a)) := refutedBy usgCheck_iff (me1, st "SIGINT") usW
theorem usgCheck_wrong4 : ¬Law UsgCheck (fun a => do match ← tryL (usgCheck a) ["ValueError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "invalid signal number")) | .inr v => return v) := refutedBy usgCheck_iff (me1, V.int 10) (usW [] [] [("in", [no])])
theorem usgCheck_wrong5 : ¬Law UsgCheck (fun a => do match ← tryL (usgCheck a) ["TypeError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "sig must be an int, not None")) | .inr v => return v) := refutedBy usgCheck_iff (me1, V.none) usW
theorem usgAdd_wrong1 : ¬Law UsgAdd (fun a => hear "coroutines.iscoroutine" no (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("coroutines.iscoroutine", [yes])])
theorem usgAdd_wrong2 : ¬Law UsgAdd (fun a => hear "coroutines._iscoroutinefunction" no (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("coroutines._iscoroutinefunction", [yes])])
theorem usgAdd_wrong3 : ¬Law UsgAdd (fun a => sk "_check_signal" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
theorem usgAdd_wrong4 : ¬Law UsgAdd (fun a => sk "_check_closed" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
/-- The loop is not woken by a signal. -/
theorem usgAdd_wrong5 : ¬Law UsgAdd (fun a => sk "signal.set_wakeup_fd" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
theorem usgAdd_wrong6 : ¬Law UsgAdd (fun a => sk "signal.siginterrupt" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
theorem usgAdd_wrong7 : ¬Law UsgAdd (fun a => argF "signal.siginterrupt" (fun _ => [.int 10, .bool true]) (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
/-- The process ends with the signal. -/
theorem usgAdd_wrong8 : ¬Law UsgAdd (fun a => argF "signal.signal" (fun _ => [.int 10, .int 0]) (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
theorem usgAdd_wrong9 : ¬Law UsgAdd (fun a => usgAdd { a with args := [] }) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
theorem usgAdd_wrong10 : ¬Law UsgAdd (fun a => sk "[]=" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ usW
/-- The handler of a signal that cannot be caught stays. -/
theorem usgAdd_wrong11 : ¬Law UsgAdd (fun a => sk "del []" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("signal.signal", [ose])])
theorem usgAdd_wrong12 : ¬Law UsgAdd (fun a => hear "errno" (.ok (.int 22)) (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("signal.signal", [ose]), ("errno", [.ok (.int 13)])])
theorem usgAdd_wrong13 : ¬Law UsgAdd (fun a => do match ← tryL (usgAdd a) ["RuntimeError"] with | .inl _ => fail (builtinX "OSError" [] (cs "x")) | .inr v => return v) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("signal.signal", [ose])])
theorem usgAdd_wrong14 : ¬Law UsgAdd (fun a => sk "signal.set_wakeup_fd" (usgAdd a)) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (lastW [] [] [("signal.signal", [ose])])
/-- What another thread gets -/
theorem usgAdd_wrong15 : ¬Law UsgAdd (fun a => do match ← tryL (usgAdd a) ["RuntimeError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "x")) | .inr v => return v) := refutedBy usgAdd_iff ⟨me1, .int 10, .obj 50, [.int 7]⟩ (usW [] [] [("signal.set_wakeup_fd", [oops "ValueError"])])
theorem usgHandle_wrong1 : ¬Law UsgHandle (fun a => sk "_add_callback_signalsafe" (usgHandle a)) := refutedBy usgHandle_iff (me1, V.int 10) usW
/-- The loop sleeps on. -/
theorem usgHandle_wrong2 : ¬Law UsgHandle (fun a => asA "_add_callback_signalsafe" "_add_callback" (usgHandle a)) := refutedBy usgHandle_iff (me1, V.int 10) usW
theorem usgHandle_wrong3 : ¬Law UsgHandle (fun a => seeA "_cancelled" no (usgHandle a)) := refutedBy usgHandle_iff (me1, V.int 10) (usW [] [("_cancelled", yes)])
theorem usgHandle_wrong4 : ¬Law UsgHandle (fun a => hear "get" (o 33) (usgHandle a)) := refutedBy usgHandle_iff (me1, V.int 10) (usW [("get", [nn])])
theorem usgRemove_wrong1 : ¬Law UsgRemove (fun a => andV (.bool false) (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) usW
theorem usgRemove_wrong2 : ¬Law UsgRemove (fun a => argF "signal.signal" (fun _ => [.int 10, cls "_sighandler_noop"]) (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) usW
/-- Ctrl-C ends the process without a KeyboardInterrupt. -/
theorem usgRemove_wrong3 : ¬Law UsgRemove (fun a => argF "signal.signal" (fun _ => [.int 2, .int 0]) (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 2) usW
theorem usgRemove_wrong4 : ¬Law UsgRemove (fun a => andV (.bool true) (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) (usW [] [] [("del []", [oops "KeyError" ["LookupError"]])])
theorem usgRemove_wrong5 : ¬Law UsgRemove (fun a => do let _ ← (usgRemove a); fail (builtinX "KeyError" ["LookupError"] (cs "x"))) := refutedBy usgRemove_iff (me1, V.int 10) (usW [] [] [("del []", [oops "KeyError" ["LookupError"]])])
theorem usgRemove_wrong6 : ¬Law UsgRemove (fun a => sk "signal.set_wakeup_fd" (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) lastW
theorem usgRemove_wrong7 : ¬Law UsgRemove (fun a => sk "logger.info" (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) (lastW [] [] [("signal.set_wakeup_fd", [ose])])
theorem usgRemove_wrong8 : ¬Law UsgRemove (fun a => passL "RuntimeError" (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) (usW [] [] [("signal.signal", [ose])])
theorem usgRemove_wrong9 : ¬Law UsgRemove (fun a => sk "_check_signal" (usgRemove a)) := refutedBy usgRemove_iff (me1, V.int 10) usW
theorem usgPipe_wrong1 : ¬Law (UsgPipe "_UnixReadPipeTransport") (fun a => usgPipe "_UnixWritePipeTransport" a) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong2 : ¬Law (UsgPipe "_UnixReadPipeTransport") (fun a => usgPipe "_UnixReadPipeTransport" { a with waiter := none }) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong3 : ¬Law (UsgPipe "_UnixReadPipeTransport") (fun a => usgPipe "_UnixReadPipeTransport" { a with extra := some (.dict .nil) }) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong4 : ¬Law (UsgPipe "_UnixReadPipeTransport") (fun a => andV .none (usgPipe "_UnixReadPipeTransport" a)) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong5 : ¬Law (UsgPipe "_UnixWritePipeTransport") (fun a => usgPipe "_UnixReadPipeTransport" a) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong6 : ¬Law (UsgPipe "_UnixWritePipeTransport") (fun a => usgPipe "_UnixWritePipeTransport" { a with waiter := none }) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong7 : ¬Law (UsgPipe "_UnixWritePipeTransport") (fun a => usgPipe "_UnixWritePipeTransport" { a with extra := some (.dict .nil) }) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
theorem usgPipe_wrong8 : ¬Law (UsgPipe "_UnixWritePipeTransport") (fun a => andV .none (usgPipe "_UnixWritePipeTransport" a)) := refutedBy usgPipe_iff ⟨me1, .obj 21, .obj 16, some (.obj 88), none⟩ usW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
