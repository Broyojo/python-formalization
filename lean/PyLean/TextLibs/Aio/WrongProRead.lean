import PyLean.TextLibs.Aio.ProRead
import PyLean.TextLibs.Aio.WrongProBase

/-! Lib/asyncio/proactor_events.py, _ProactorReadPipeTransport: wrong functions that the laws of Aio/ProRead.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Reading is paused. -/
def prP (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW ms (x ++ [("_paused", yes)]) fs
/-- The future 70 of the read has given two bytes, and the protocol is no BufferedProtocol. -/
def prW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW (ms ++ [("done", [yes])]) x (fs ++ [("isinstance", [no])])
def prA : ProReadBy := ⟨pbA, none⟩
def prD : ProDataBy := ⟨me1, bytesV [1, 2], .int 2⟩
theorem qrInit_wrong1 : ¬Law QrInit (fun a => qrInit { a with room := some (dflt a.room (.int 262144)) }) := refutedBy qrInit_iff prA pqW
theorem qrInit_wrong2 : ¬Law QrInit (fun a => qrInit { a with room := none }) := refutedBy qrInit_iff ({ prA with room := some (.int 5) }) pqW
theorem qrInit_wrong3 : ¬Law QrInit (fun a => qrInit { a with waiter := none }) := refutedBy qrInit_iff ({ prA with waiter := some (.obj 20) }) pqW
theorem qrInit_wrong4 : ¬Law QrInit (fun a => qrInit { a with server := none }) := refutedBy qrInit_iff ({ prA with server := some (.obj 17) }) pqW
/-- resume_reading() gives out data that never came. -/
theorem qrInit_wrong5 : ¬Law QrInit (fun a => setTo "_pending_data_length" (.int 0) (qrInit a)) := refutedBy qrInit_iff prA pqW
theorem qrInit_wrong6 : ¬Law QrInit (fun a => ns "_paused" (qrInit a)) := refutedBy qrInit_iff prA pqW
theorem qrInit_wrong7 : ¬Law QrInit (fun a => ns "_data" (qrInit a)) := refutedBy qrInit_iff prA pqW
/-- Reading never begins. -/
theorem qrInit_wrong8 : ¬Law QrInit (fun a => sk "call_soon" (qrInit a)) := refutedBy qrInit_iff prA pqW
theorem qrReading_wrong1 : ¬Law QrReading (fun a => return .bool false) := refutedBy qrReading_iff me1 pqW
theorem qrReading_wrong2 : ¬Law QrReading (fun a => return .bool true) := refutedBy qrReading_iff me1 prP
theorem qrReading_wrong3 : ¬Law QrReading (fun a => seeA "_closing" no (qrReading a)) := refutedBy qrReading_iff me1 (pqW [] [("_closing", yes)])
theorem qrReading_wrong4 : ¬Law QrReading (fun a => seeA "_paused" no (qrReading a)) := refutedBy qrReading_iff me1 prP
theorem qrPause_wrong1 : ¬Law QrPause (fun a => ns "_paused" (qrPause a)) := refutedBy qrPause_iff me1 pqW
theorem qrPause_wrong2 : ¬Law QrPause (fun a => sk "logger.debug" (qrPause a)) := refutedBy qrPause_iff me1 pqW
theorem qrPause_wrong3 : ¬Law QrPause (fun a => seeA "_closing" no (qrPause a)) := refutedBy qrPause_iff me1 (pqW [] [("_closing", yes)])
/-- A second pause is in the log once more. -/
theorem qrPause_wrong4 : ¬Law QrPause (fun a => seeA "_paused" no (qrPause a)) := refutedBy qrPause_iff me1 prP
/-- The read is given up. -/
theorem qrPause_wrong5 : ¬Law QrPause (fun a => do let _ ← (qrPause a); qbStop "_read_fut" a) := refutedBy qrPause_iff me1 pqW
theorem qrResume_wrong1 : ¬Law QrResume (fun a => ns "_paused" (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_read_fut", nn)])
theorem qrResume_wrong2 : ¬Law QrResume (fun a => sk "call_soon" (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_read_fut", nn)])
theorem qrResume_wrong3 : ¬Law QrResume (fun a => argM "call_soon" (fun l => l.take 1) (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_read_fut", nn)])
/-- A second read beside the first -/
theorem qrResume_wrong4 : ¬Law QrResume (fun a => seeA "_read_fut" nn (qrResume a)) := refutedBy qrResume_iff me1 prP
/-- What came during the pause is lost. -/
theorem qrResume_wrong5 : ¬Law QrResume (fun a => sk "call_soon" (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_pending_data_length", .ok (.int 2))])
/-- The end of the file is lost. -/
theorem qrResume_wrong6 : ¬Law QrResume (fun a => seeA "_pending_data_length" (.ok (.int (-1))) (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_pending_data_length", .ok (.int 0))])
/-- It is given out twice. -/
theorem qrResume_wrong7 : ¬Law QrResume (fun a => ns "_pending_data_length" (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_pending_data_length", .ok (.int 2))])
theorem qrResume_wrong8 : ¬Law QrResume (fun a => seeA "_data_received" (o 76) (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_pending_data_length", .ok (.int 2))])
theorem qrResume_wrong9 : ¬Law QrResume (fun a => argF "[]" (fun l => l.take 1) (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_pending_data_length", .ok (.int 2))])
theorem qrResume_wrong10 : ¬Law QrResume (fun a => seeA "_closing" no (qrResume a)) := refutedBy qrResume_iff me1 (prP [] [("_closing", yes), ("_read_fut", nn)])
theorem qrEof_wrong1 : ¬Law QrEof (fun a => sk "close" (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [nn])])
theorem qrEof_wrong2 : ¬Law QrEof (fun a => sk "close" (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [no])])
/-- A half-open connection is closed. -/
theorem qrEof_wrong3 : ¬Law QrEof (fun a => do let _ ← (qrEof a); let _ ← me a "close"; return .none) := refutedBy qrEof_iff me1 (pqW [("eof_received", [yes])])
theorem qrEof_wrong4 : ¬Law QrEof (fun a => passL "OSError" (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [oops "OSError"]), ("_fatal_error", [oops "OSError"])])
theorem qrEof_wrong5 : ¬Law QrEof (fun a => sk "_fatal_error" (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [oops "RuntimeError"])])
theorem qrEof_wrong6 : ¬Law QrEof (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "Fatal error: protocol.data_received() call failed."]) (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [oops "RuntimeError"])])
theorem qrEof_wrong7 : ¬Law QrEof (fun a => sk "logger.debug" (qrEof a)) := refutedBy qrEof_iff me1 (pqW [("eof_received", [nn])])
theorem qrData_wrong1 : ¬Law QrData (fun a => argM "data_received" (fun _ => [.none]) (qrData a)) := refutedBy qrData_iff prD prW
theorem qrData_wrong2 : ¬Law QrData (fun a => sk "data_received" (qrData a)) := refutedBy qrData_iff prD prW
/-- The end of the file is given to the protocol as data. -/
theorem qrData_wrong3 : ¬Law QrData (fun a => qrData { a with length := .int 1 }) := refutedBy qrData_iff ({ prD with length := .int 0 }) prW
/-- A paused protocol gets the data. -/
theorem qrData_wrong4 : ¬Law QrData (fun a => seeA "_paused" no (qrData a)) := refutedBy qrData_iff prD prP
/-- What comes during the pause is lost. -/
theorem qrData_wrong5 : ¬Law QrData (fun a => ns "_pending_data_length" (qrData a)) := refutedBy qrData_iff prD prP
theorem qrData_wrong6 : ¬Law QrData (fun a => qrData { a with length := .int 0 }) := refutedBy qrData_iff prD prP
/-- Data that waits is written over. -/
theorem qrData_wrong7 : ¬Law QrData (fun a => seeA "_pending_data_length" (.ok (.int (-1))) (qrData a)) := refutedBy qrData_iff prD (prP [] [("_pending_data_length", .ok (.int 2))])
theorem qrData_wrong8 : ¬Law QrData (fun a => hear "isinstance" no (qrData a)) := refutedBy qrData_iff prD (pqW [] [] [("isinstance", [yes])])
theorem qrData_wrong9 : ¬Law QrData (fun a => sk "_fatal_error" (qrData a)) := refutedBy qrData_iff prD (pqW [] [] [("isinstance", [yes]), ("protocols._feed_data_to_buffered_proto", [oops "RuntimeError"])])
theorem qrData_wrong10 : ¬Law QrData (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "Fatal error: protocol.data_received() call failed."]) (qrData a)) := refutedBy qrData_iff prD (pqW [] [] [("isinstance", [yes]), ("protocols._feed_data_to_buffered_proto", [oops "RuntimeError"])])
/-- An error of data_received() is kept back. -/
theorem qrData_wrong11 : ¬Law QrData (fun a => passL "RuntimeError" (qrData a)) := refutedBy qrData_iff prD (prW [("data_received", [oops "RuntimeError"])])
theorem qrLoop_wrong1 : ¬Law QrLoop (fun a => sk "_data_received" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
/-- Nothing more is read. -/
theorem qrLoop_wrong2 : ¬Law QrLoop (fun a => sk "recv_into" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
theorem qrLoop_wrong3 : ¬Law QrLoop (fun a => ns "_read_fut" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
/-- What comes next is never seen. -/
theorem qrLoop_wrong4 : ¬Law QrLoop (fun a => sk "add_done_callback" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
theorem qrLoop_wrong5 : ¬Law QrLoop (fun a => argF "()" (fun l => match l with | [f, d, _] => [f, d, .int 1] | l => l) (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
theorem qrLoop_wrong6 : ¬Law QrLoop (fun a => sk "memoryview" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
/-- The result is not looked at. -/
theorem qrLoop_wrong7 : ¬Law QrLoop (fun a => qrLoop (a.1, none)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) prW
theorem qrLoop_wrong8 : ¬Law QrLoop (fun a => hear "result" (.ok (.int 2)) (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [.ok (.int 0)])])
theorem qrLoop_wrong9 : ¬Law QrLoop (fun a => sk "recv_into" (qrLoop a)) := refutedBy qrLoop_iff (me1, none) (prW [] [("_paused", no)])
/-- A paused transport reads on. -/
theorem qrLoop_wrong10 : ¬Law QrLoop (fun a => seeA "_paused" no (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (pqW [("done", [yes])] [("_paused", yes)])
theorem qrLoop_wrong11 : ¬Law QrLoop (fun a => seeA "_closing" no (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [] [("_closing", yes)])
theorem qrLoop_wrong12 : ¬Law QrLoop (fun a => hear "done" yes (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (pqW [("done", [no])])
theorem qrLoop_wrong13 : ¬Law QrLoop (fun a => sk "cancel" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (pqW [("done", [no])])
theorem qrLoop_wrong14 : ¬Law QrLoop (fun a => sk "_force_close" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [oops "ConnectionResetError" ["ConnectionError", "OSError"]])])
theorem qrLoop_wrong15 : ¬Law QrLoop (fun a => sk "_fatal_error" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [ose])])
theorem qrLoop_wrong16 : ¬Law QrLoop (fun a => argM "_fatal_error" (fun l => l.take 1) (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [ose])])
theorem qrLoop_wrong17 : ¬Law QrLoop (fun a => sk "logger.debug" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [oops "ConnectionAbortedError" ["ConnectionError", "OSError"]])] [("_closing", yes)])
theorem qrLoop_wrong18 : ¬Law QrLoop (fun a => asA "_fatal_error" "_force_close" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [oops "ConnectionAbortedError" ["ConnectionError", "OSError"]])])
/-- A cancellation from outside is kept back. -/
theorem qrLoop_wrong19 : ¬Law QrLoop (fun a => passL "CancelledError" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [oops "CancelledError"])])
/-- What came before the next read failed is lost. -/
theorem qrLoop_wrong20 : ¬Law QrLoop (fun a => sk "_data_received" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("recv_into", [oops "ConnectionResetError" ["ConnectionError", "OSError"]])])
theorem qrLoop_wrong21 : ¬Law QrLoop (fun a => nk "_fatal_error" (qrLoop a)) := refutedBy qrLoop_iff (me1, some (V.obj 70)) (prW [("result", [ose])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
