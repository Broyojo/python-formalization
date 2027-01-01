import PyLean.TextLibs.Aio.ProWrite
import PyLean.TextLibs.Aio.WrongProRead

/-! Lib/asyncio/proactor_events.py, the transports that write, those of pipes and that of a socket: wrong functions that the laws of Aio/ProWrite.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def pwD : ProWriteBy := ⟨me1, bytesV [1, 2], cs "C"⟩
def pwS : ProWriteBy := ⟨me1, st "ab", cs "C"⟩
/-- The future 71 of the write is done and nothing waits; what the proactor gives next is not done. -/
def pqwW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW ms (x ++ [("_pending_write", .ok (.int 0)), ("_write_fut", o 71)]) fs
/-- The buffer is the object 80. -/
def pwB (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqwW ms (x ++ [("_buffer", o 80)]) fs
/-- W, in which _empty_waiter is None when it is read first, and the future 82 later -/
def laterP (W : World) : World := ⟨fun c s => if isAttr "_empty_waiter" c && s.log.any (isAttr "_empty_waiter") then (o 82, s.attrs) else W.run c s, W.lines⟩
def rstA : A := oops "ConnectionResetError" ["ConnectionError", "OSError"]
/-- The data is not handed over. -/
theorem qwWrite_wrong1 : ¬Law QwWrite (fun a => argK "" (fun _ => []) (qwWrite a)) := refutedBy qwWrite_iff pwD pbI
theorem qwWrite_wrong2 : ¬Law QwWrite (fun a => sk "_loop_writing" (qwWrite a)) := refutedBy qwWrite_iff pwD pbI
/-- A second write beside the first -/
theorem qwWrite_wrong3 : ¬Law QwWrite (fun a => seeA "_write_fut" nn (qwWrite a)) := refutedBy qwWrite_iff pwD pqW
/-- What is written during a write is lost. -/
theorem qwWrite_wrong4 : ¬Law QwWrite (fun a => ns "_buffer" (qwWrite a)) := refutedBy qwWrite_iff pwD pqW
theorem qwWrite_wrong5 : ¬Law QwWrite (fun a => sk "_maybe_pause_protocol" (qwWrite a)) := refutedBy qwWrite_iff pwD pqW
theorem qwWrite_wrong6 : ¬Law QwWrite (fun a => sk "extend" (qwWrite a)) := refutedBy qwWrite_iff pwD pwB
theorem qwWrite_wrong7 : ¬Law QwWrite (fun a => sk "_maybe_pause_protocol" (qwWrite a)) := refutedBy qwWrite_iff pwD pwB
theorem qwWrite_wrong8 : ¬Law QwWrite (fun a => seeA "_conn_lost" no (qwWrite a)) := refutedBy qwWrite_iff pwD (pqW [] [("_conn_lost", .ok (.int 1))])
theorem qwWrite_wrong9 : ¬Law QwWrite (fun a => ns "_conn_lost" (qwWrite a)) := refutedBy qwWrite_iff pwD (pqW [] [("_conn_lost", .ok (.int 1))])
theorem qwWrite_wrong10 : ¬Law QwWrite (fun a => sk "logger.warning" (qwWrite a)) := refutedBy qwWrite_iff pwD (pqW [] [("_conn_lost", .ok (.int 5))])
theorem qwWrite_wrong11 : ¬Law QwWrite (fun a => seeA "_eof_written" no (qwWrite a)) := refutedBy qwWrite_iff pwD (pbI [] [("_eof_written", yes)])
theorem qwWrite_wrong12 : ¬Law QwWrite (fun a => seeA "_empty_waiter" nn (qwWrite a)) := refutedBy qwWrite_iff pwD (pbI [] [("_empty_waiter", o 82)])
/-- A str is written. -/
theorem qwWrite_wrong13 : ¬Law QwWrite (fun a => hear "isinstance" yes (qwWrite a)) := refutedBy qwWrite_iff pwS (pbI [] [] [("isinstance", [no])])
/-- Nothing is written as something. -/
theorem qwWrite_wrong14 : ¬Law QwWrite (fun a => qwWrite { a with data := bytesV [1] }) := refutedBy qwWrite_iff ({ pwD with data := bytesV [] }) pbI
/-- A paused protocol never writes again. -/
theorem qwLoop_wrong1 : ¬Law QwLoop (fun a => sk "_maybe_resume_protocol" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pqwW
theorem qwLoop_wrong2 : ¬Law QwLoop (fun a => ns "_write_fut" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pqwW
theorem qwLoop_wrong3 : ¬Law QwLoop (fun a => setTo "_pending_write" (.int 1) (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pqwW
/-- A closed transport does not end. -/
theorem qwLoop_wrong4 : ¬Law QwLoop (fun a => sk "call_soon" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [] [("_closing", yes)])
theorem qwLoop_wrong5 : ¬Law QwLoop (fun a => sk "shutdown" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [] [("_eof_written", yes)])
theorem qwLoop_wrong6 : ¬Law QwLoop (fun a => argM "shutdown" (fun _ => [.int 2]) (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [] [("_eof_written", yes)])
/-- The buffer is not written. -/
theorem qwLoop_wrong7 : ¬Law QwLoop (fun a => sk "send" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pwB
/-- It is written again and again. -/
theorem qwLoop_wrong8 : ¬Law QwLoop (fun a => ns "_buffer" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pwB
theorem qwLoop_wrong9 : ¬Law QwLoop (fun a => sk "add_done_callback" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pwB
theorem qwLoop_wrong10 : ¬Law QwLoop (fun a => sk "_maybe_pause_protocol" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pwB
/-- What is being written is not counted. -/
theorem qwLoop_wrong11 : ¬Law QwLoop (fun a => setTo "_pending_write" (.int 0) (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pwB
theorem qwLoop_wrong12 : ¬Law QwLoop (fun a => qwLoop (a.1, a.2.1, none)) := refutedBy qwLoop_iff (me1, none, some (bytesV [1])) pbI
/-- An error of the write is never seen. -/
theorem qwLoop_wrong13 : ¬Law QwLoop (fun a => sk "result" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) pqwW
theorem qwLoop_wrong14 : ¬Law QwLoop (fun a => sk "_force_close" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [rstA])])
/-- A reset is in the log as an error. -/
theorem qwLoop_wrong15 : ¬Law QwLoop (fun a => asA "_force_close" "_fatal_error" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [rstA])])
theorem qwLoop_wrong16 : ¬Law QwLoop (fun a => sk "_fatal_error" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [ose])])
theorem qwLoop_wrong17 : ¬Law QwLoop (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "Fatal write error on socket transport"]) (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [ose])])
theorem qwLoop_wrong18 : ¬Law QwLoop (fun a => nk "_fatal_error" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [ose])])
theorem qwLoop_wrong19 : ¬Law QwLoop (fun a => passL "CancelledError" (qwLoop a)) := refutedBy qwLoop_iff (me1, some (V.obj 71), none) (pqwW [("result", [oops "CancelledError"])])
theorem qwLoop_wrong20 : ¬Law QwLoop (fun a => sk "set_result" (qwLoop a)) := refutedBy qwLoop_iff (me1, none, none) (pbI [] [("_empty_waiter", o 82)])
theorem qwTrue_wrong1 : ¬Law QwTrue (fun a => return .bool false) := refutedBy qwTrue_iff me1 pqW
theorem qwTrue_wrong2 : ¬Law QwTrue (fun a => return .none) := refutedBy qwTrue_iff me1 pqW
theorem qwTrue_wrong3 : ¬Law QwTrue (fun a => do let e ← rd a "_eof_written"; let _ := e; return .bool true) := refutedBy qwTrue_iff me1 pqW
theorem qwClose_wrong1 : ¬Law QwClose (fun a => return .none) := refutedBy qwClose_iff me1 pqW
/-- What is in the buffer is lost. -/
theorem qwClose_wrong2 : ¬Law QwClose (fun a => do let _ ← me a "_force_close" [.none]; return .none) := refutedBy qwClose_iff me1 pqW
theorem qwClose_wrong3 : ¬Law QwClose (fun a => do let _ ← me a "close"; let _ ← sets a "_eof_written" (.bool true); return .none) := refutedBy qwClose_iff me1 pqW
theorem qwAbort_wrong1 : ¬Law QwAbort (fun a => return .none) := refutedBy qwAbort_iff me1 pqW
theorem qwAbort_wrong2 : ¬Law QwAbort (fun a => do let _ ← me a "close"; return .none) := refutedBy qwAbort_iff me1 pqW
theorem qwAbort_wrong3 : ¬Law QwAbort (fun a => argM "_force_close" (fun _ => []) (qwAbort a)) := refutedBy qwAbort_iff me1 pqW
theorem qwAbort_wrong4 : ¬Law QwAbort (fun a => argM "_force_close" (fun _ => [oseV]) (qwAbort a)) := refutedBy qwAbort_iff me1 pqW
theorem qwMake_wrong1 : ¬Law QwMake (fun a => ns "_empty_waiter" (qwMake a)) := refutedBy qwMake_iff me1 (pqW [("create_future", [o 82])])
theorem qwMake_wrong2 : ¬Law QwMake (fun a => andV .none (qwMake a)) := refutedBy qwMake_iff me1 (laterP (pqW []))
/-- It does not wait for the write. -/
theorem qwMake_wrong3 : ¬Law QwMake (fun a => do let r ← (qwMake a); let _ ← me r "set_result" [.none]; return r) := refutedBy qwMake_iff me1 (pqW [("create_future", [o 82])])
/-- It waits although nothing is being written. -/
theorem qwMake_wrong4 : ¬Law QwMake (fun a => sk "set_result" (qwMake a)) := refutedBy qwMake_iff me1 (laterP (pbI []))
theorem qwMake_wrong5 : ¬Law QwMake (fun a => seeA "_empty_waiter" nn (qwMake a)) := refutedBy qwMake_iff me1 (pqW [] [("_empty_waiter", o 82)])
theorem qwReset_wrong1 : ¬Law QwReset (fun a => return .none) := refutedBy qwReset_iff me1 pqW
theorem qwReset_wrong2 : ¬Law QwReset (fun a => setTo "_empty_waiter" (.bool false) (qwReset a)) := refutedBy qwReset_iff me1 pqW
theorem qwReset_wrong3 : ¬Law QwReset (fun a => do let q ← rd a "_empty_waiter"; let _ ← me q "cancel"; let _ ← sets a "_empty_waiter" .none; return .none) := refutedBy qwReset_iff me1 pqW
theorem qwInit_wrong1 : ¬Law QwInit (fun a => argM "recv" (fun l => [l.headD .none, .int 65536]) (qwInit a)) := refutedBy qwInit_iff pbA pqW
/-- It is never seen that the other side has gone. -/
theorem qwInit_wrong2 : ¬Law QwInit (fun a => sk "recv" (qwInit a)) := refutedBy qwInit_iff pbA pqW
theorem qwInit_wrong3 : ¬Law QwInit (fun a => ns "_read_fut" (qwInit a)) := refutedBy qwInit_iff pbA pqW
theorem qwInit_wrong4 : ¬Law QwInit (fun a => sk "add_done_callback" (qwInit a)) := refutedBy qwInit_iff pbA pqW
theorem qwInit_wrong5 : ¬Law QwInit (fun a => seeA "_pipe_closed" (o 76) (qwInit a)) := refutedBy qwInit_iff pbA pqW
theorem qwInit_wrong6 : ¬Law QwInit (fun a => qwInit { a with waiter := none }) := refutedBy qwInit_iff ({ pbA with waiter := some (.obj 20) }) pqW
theorem qwClosed_wrong1 : ¬Law QwClosed (fun a => sk "close" (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("result", [.ok (bytesV [])])] [("_read_fut", o 70)])
theorem qwClosed_wrong2 : ¬Law QwClosed (fun a => ns "_read_fut" (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("result", [.ok (bytesV [])])] [("_read_fut", o 70)])
/-- A write that is under way is waited for. -/
theorem qwClosed_wrong3 : ¬Law QwClosed (fun a => seeA "_write_fut" nn (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pqW [("result", [.ok (bytesV [])])])
theorem qwClosed_wrong4 : ¬Law QwClosed (fun a => argM "_force_close" (fun _ => [.none]) (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pqW [("result", [.ok (bytesV [])])])
theorem qwClosed_wrong5 : ¬Law QwClosed (fun a => argM "_force_close" (fun _ => [excObj (wireX "")]) (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pqW [("result", [.ok (bytesV [])])])
/-- Data from a pipe that is only written to is passed over. -/
theorem qwClosed_wrong6 : ¬Law QwClosed (fun a => hear "result" (.ok (bytesV [])) (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("result", [.ok (bytesV [1])])] [("_read_fut", o 70)])
theorem qwClosed_wrong7 : ¬Law QwClosed (fun a => hear "cancelled" no (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("cancelled", [yes]), ("result", [.ok (bytesV [])])] [("_read_fut", o 70)])
theorem qwClosed_wrong8 : ¬Law QwClosed (fun a => seeA "_closing" no (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("result", [.ok (bytesV [])])] [("_closing", yes)])
theorem qwClosed_wrong9 : ¬Law QwClosed (fun a => passL "AssertionError" (qwClosed a)) := refutedBy qwClosed_iff (me1, V.obj 70) (pbI [("result", [.ok (bytesV [])])] [("_read_fut", o 72)])
theorem qsFalse_wrong1 : ¬Law QsFalse (fun a => return .bool true) := refutedBy qsFalse_iff me1 pqW
theorem qsFalse_wrong2 : ¬Law QsFalse (fun a => return .none) := refutedBy qsFalse_iff me1 pqW
theorem qsFalse_wrong3 : ¬Law QsFalse (fun a => do let e ← rd a "_eof_written"; let _ := e; return .bool false) := refutedBy qsFalse_iff me1 pqW
theorem qsNever_wrong1 : ¬Law QsNever (fun a => return .none) := refutedBy qsNever_iff me1 pqW
theorem qsNever_wrong2 : ¬Law QsNever (fun a => fail (builtinX "RuntimeError" [] [])) := refutedBy qsNever_iff me1 pqW
theorem qsNever_wrong3 : ¬Law QsNever (fun a => do let _ ← me a "close"; return .none) := refutedBy qsNever_iff me1 pqW
theorem qsNever_wrong4 : ¬Law QsNever (fun a => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "write_eof"))) := refutedBy qsNever_iff me1 pqW
theorem qsInit_wrong1 : ¬Law QsInit (fun a => sk "base_events._set_nodelay" (qsInit a)) := refutedBy qsInit_iff pbA pqW
theorem qsInit_wrong2 : ¬Law QsInit (fun a => sk "call_soon" (qsInit a)) := refutedBy qsInit_iff pbA pqW
theorem qsInit_wrong3 : ¬Law QsInit (fun a => qsInit { a with server := none }) := refutedBy qsInit_iff ({ pbA with server := some (.obj 17) }) pqW
theorem qsInit_wrong4 : ¬Law QsInit (fun a => qsInit { a with waiter := none }) := refutedBy qsInit_iff ({ pbA with waiter := some (.obj 20) }) pqW
theorem qsInit_wrong5 : ¬Law QsInit (fun a => argF "bytearray" (fun _ => [.int 262144]) (qsInit a)) := refutedBy qsInit_iff pbA pqW
theorem qsInit_wrong6 : ¬Law QsInit (fun a => passL "OSError" (qsInit a)) := refutedBy qsInit_iff pbA (pqW [] [] [("base_events._set_nodelay", [ose])])
theorem qsExtra_wrong1 : ¬Law QsExtra (fun a => return .none) := refutedBy qsExtra_iff (me1, V.obj 60) pqW
theorem qsExtra_wrong2 : ¬Law QsExtra (fun a => sk "getpeername" (qsExtra a)) := refutedBy qsExtra_iff (me1, V.obj 60) pqW
theorem qsExtra_wrong3 : ¬Law QsExtra (fun a => do let _ ← qbPipe a; return .none) := refutedBy qsExtra_iff (me1, V.obj 60) pqW
theorem qsExtra_wrong4 : ¬Law QsExtra (fun a => andV a.2 (qsExtra a)) := refutedBy qsExtra_iff (me1, V.obj 60) pqW
theorem qsEof_wrong1 : ¬Law QsEof (fun a => sk "shutdown" (qsEof a)) := refutedBy qsEof_iff me1 pbI
theorem qsEof_wrong2 : ¬Law QsEof (fun a => ns "_eof_written" (qsEof a)) := refutedBy qsEof_iff me1 pbI
/-- The other side sees the end before the last data. -/
theorem qsEof_wrong3 : ¬Law QsEof (fun a => seeA "_write_fut" nn (qsEof a)) := refutedBy qsEof_iff me1 pqW
theorem qsEof_wrong4 : ¬Law QsEof (fun a => seeA "_closing" no (qsEof a)) := refutedBy qsEof_iff me1 (pbI [] [("_closing", yes)])
theorem qsEof_wrong5 : ¬Law QsEof (fun a => seeA "_eof_written" no (qsEof a)) := refutedBy qsEof_iff me1 (pbI [] [("_eof_written", yes)])
theorem qsEof_wrong6 : ¬Law QsEof (fun a => argM "shutdown" (fun _ => [.int 2]) (qsEof a)) := refutedBy qsEof_iff me1 pbI
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
