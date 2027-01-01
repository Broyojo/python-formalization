import PyLean.TextLibs.Aio.ProGram
import PyLean.TextLibs.Aio.WrongProWrite

/-! Lib/asyncio/proactor_events.py, _ProactorDatagramTransport: wrong functions that the laws of Aio/ProGram.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def pgA : ProGramBy := ⟨me1, .obj 14, .obj 60, .obj 16, none, none, none⟩
def pgD : ProSendBy := ⟨me1, bytesV [1, 2], some peer, cs "<class 'C'>"⟩
/-- The deque is the object 80, and two bytes for the peer are in it. -/
def pqgW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW (ms ++ [("popleft", [.ok (V.list [bytesV [1, 2], peer])]), ("result", [.ok (V.list [bytesV [7], peer])])]) (x ++ [("_buffer", o 80), ("_buffer_size", .ok (.int 2)), ("max_size", .ok (.int 9))]) (fs ++ [("collections.deque", [o 80])])
/-- A CancelledError, which is no Exception -/
def proCanc : A := .error ⟨[cs "CancelledError", cs "BaseException", cs "object"], []⟩
/-- The deque is empty. -/
def pgE (ms : List (String × List A) := []) (x : List (String × A) := []) : World := pqgW ms x [("bool", [no])]
theorem qgInit_wrong1 : ¬Law QgInit (fun a => qgInit { a with address := none }) := refutedBy qgInit_iff ({ pgA with address := some peer }) pqgW
theorem qgInit_wrong2 : ¬Law QgInit (fun a => qgInit { a with waiter := none }) := refutedBy qgInit_iff ({ pgA with waiter := some (.obj 20) }) pqgW
theorem qgInit_wrong3 : ¬Law QgInit (fun a => qgInit { a with extra := none }) := refutedBy qgInit_iff ({ pgA with extra := some (.obj 21) }) pqgW
theorem qgInit_wrong4 : ¬Law QgInit (fun a => ns "_buffer_size" (qgInit a)) := refutedBy qgInit_iff pgA pqgW
theorem qgInit_wrong5 : ¬Law QgInit (fun a => ns "_buffer" (qgInit a)) := refutedBy qgInit_iff pgA pqgW
theorem qgInit_wrong6 : ¬Law QgInit (fun a => sk "call_soon" (qgInit a)) := refutedBy qgInit_iff pgA pqgW
theorem qgInit_wrong7 : ¬Law QgInit (fun a => seeA "_loop_reading" (o 77) (qgInit a)) := refutedBy qgInit_iff pgA pqgW
theorem qgForce_wrong1 : ¬Law QgForce (fun a => ns "_buffer_size" (qgForce a)) := refutedBy qgForce_iff (me1, oseV) pqgW
theorem qgForce_wrong2 : ¬Law QgForce (fun a => qgForce (a.1, .none)) := refutedBy qgForce_iff (me1, oseV) pqgW
theorem qgForce_wrong3 : ¬Law QgForce (fun a => sk "call_soon" (qgForce a)) := refutedBy qgForce_iff (me1, oseV) pqgW
theorem qgForce_wrong4 : ¬Law QgForce (fun a => sk "cancel" (qgForce a)) := refutedBy qgForce_iff (me1, oseV) pqgW
theorem qgSend_wrong1 : ¬Law QgSend (fun a => sk "append" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_write_fut", nn)])
/-- The address is lost. -/
theorem qgSend_wrong2 : ¬Law QgSend (fun a => argM "append" (fun _ => [V.list [bytesV [1, 2], .none]]) (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_write_fut", nn)])
theorem qgSend_wrong3 : ¬Law QgSend (fun a => sk "_loop_writing" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_write_fut", nn)])
theorem qgSend_wrong4 : ¬Law QgSend (fun a => sk "_loop_writing" (qgSend a)) := refutedBy qgSend_iff ({ pgD with addr := none }) (pqgW [] [("_write_fut", nn), ("_address", nn)])
theorem qgSend_wrong5 : ¬Law QgSend (fun a => seeA "_write_fut" nn (qgSend a)) := refutedBy qgSend_iff pgD pqgW
theorem qgSend_wrong6 : ¬Law QgSend (fun a => sk "_maybe_pause_protocol" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_write_fut", nn)])
theorem qgSend_wrong7 : ¬Law QgSend (fun a => ns "_buffer_size" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_write_fut", nn)])
/-- Another address is not refused. -/
theorem qgSend_wrong8 : ¬Law QgSend (fun a => qgSend { a with addr := none }) := refutedBy qgSend_iff pgD (pqgW [] [("_address", .ok (V.list [st "h", .int 81]))])
theorem qgSend_wrong9 : ¬Law QgSend (fun a => sk "logger.warning" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_address", .ok peer), ("_conn_lost", .ok (.int 5))])
theorem qgSend_wrong10 : ¬Law QgSend (fun a => argF "logger.warning" (fun _ => [st "socket.send() raised exception."]) (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_address", .ok peer), ("_conn_lost", .ok (.int 5))])
theorem qgSend_wrong11 : ¬Law QgSend (fun a => ns "_conn_lost" (qgSend a)) := refutedBy qgSend_iff pgD (pqgW [] [("_address", .ok peer), ("_conn_lost", .ok (.int 1))])
theorem qgSend_wrong12 : ¬Law QgSend (fun a => hear "isinstance" yes (qgSend a)) := refutedBy qgSend_iff ({ pgD with data := st "ab" }) (pqgW [] [] [("isinstance", [no])])
theorem qgSend_wrong13 : ¬Law QgSend (fun a => qgSend { a with kind := cs "<class 'D'>" }) := refutedBy qgSend_iff ({ pgD with data := .obj 7 }) (pqgW [] [] [("isinstance", [no])])
theorem qgWrite_wrong1 : ¬Law QgWrite (fun a => sk "sendto" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong2 : ¬Law QgWrite (fun a => argK "sendto" (fun _ => []) (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong3 : ¬Law QgWrite (fun a => ns "_buffer_size" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong4 : ¬Law QgWrite (fun a => ns "_write_fut" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong5 : ¬Law QgWrite (fun a => sk "add_done_callback" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong6 : ¬Law QgWrite (fun a => sk "_maybe_resume_protocol" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) pqgW
theorem qgWrite_wrong7 : ¬Law QgWrite (fun a => asA "send" "sendto" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [] [("_address", .ok peer)])
theorem qgWrite_wrong8 : ¬Law QgWrite (fun a => seeA "_address" nn (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [] [("_address", .ok peer)])
theorem qgWrite_wrong9 : ¬Law QgWrite (fun a => sk "call_soon" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pgE [] [("_closing", yes)])
theorem qgWrite_wrong10 : ¬Law QgWrite (fun a => seeA "_conn_lost" no (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [] [("_conn_lost", .ok (.int 1))])
theorem qgWrite_wrong11 : ¬Law QgWrite (fun a => sk "error_received" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [ose])])
/-- After an error nothing more is sent. -/
theorem qgWrite_wrong12 : ¬Law QgWrite (fun a => sk "call_soon" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [ose])])
theorem qgWrite_wrong13 : ¬Law QgWrite (fun a => argM "call_soon" (fun _ => [V.obj 77]) (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [ose])])
/-- After the last error the protocol stays paused. -/
theorem qgWrite_wrong14 : ¬Law QgWrite (fun a => sk "_maybe_resume_protocol" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [ose])] [] [("bool", [yes, no])])
theorem qgWrite_wrong15 : ¬Law QgWrite (fun a => sk "_fatal_error" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [oops "RuntimeError"])])
theorem qgWrite_wrong16 : ¬Law QgWrite (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "Fatal write error on socket transport"]) (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [oops "RuntimeError"])])
theorem qgWrite_wrong17 : ¬Law QgWrite (fun a => passL "CancelledError" (qgWrite a)) := refutedBy qgWrite_iff (me1, some (V.obj 71)) (pqgW [("result", [proCanc])])
theorem qgNext_wrong1 : ¬Law QgNext (fun a => return .none) := refutedBy qgNext_iff me1 (pqgW [] [("_write_fut", nn)])
/-- A second write beside the first -/
theorem qgNext_wrong2 : ¬Law QgNext (fun a => do let _ ← me a "_loop_writing"; return .none) := refutedBy qgNext_iff me1 pqgW
theorem qgNext_wrong3 : ¬Law QgNext (fun a => argF "()" (fun l => l ++ [.none]) (qgNext a)) := refutedBy qgNext_iff me1 (pqgW [] [("_write_fut", nn)])
theorem qgNext_wrong4 : ¬Law QgNext (fun a => andV a (qgNext a)) := refutedBy qgNext_iff me1 (pqgW [] [("_write_fut", nn)])
theorem qgLoop_wrong1 : ¬Law QgLoop (fun a => sk "datagram_received" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong2 : ¬Law QgLoop (fun a => argM "datagram_received" (fun l => l.take 1) (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong3 : ¬Law QgLoop (fun a => sk "recvfrom" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong4 : ¬Law QgLoop (fun a => argM "recvfrom" (fun l => l.take 1) (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong5 : ¬Law QgLoop (fun a => asA "recvfrom" "recv" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong6 : ¬Law QgLoop (fun a => seeA "_address" nn (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [.ok (bytesV [7])])] [("_address", .ok peer)])
theorem qgLoop_wrong7 : ¬Law QgLoop (fun a => sk "add_done_callback" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong8 : ¬Law QgLoop (fun a => ns "_read_fut" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) pqgW
theorem qgLoop_wrong9 : ¬Law QgLoop (fun a => seeA "_closing" no (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [] [("_closing", yes)])
theorem qgLoop_wrong10 : ¬Law QgLoop (fun a => sk "error_received" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [ose])])
theorem qgLoop_wrong11 : ¬Law QgLoop (fun a => sk "error_received" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [rstA])])
/-- After an ICMP message nothing more is read. -/
theorem qgLoop_wrong12 : ¬Law QgLoop (fun a => sk "call_soon" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [rstA])])
/-- After each error it reads on. -/
theorem qgLoop_wrong13 : ¬Law QgLoop (fun a => do let r ← (qgLoop a); let _ ← qrPlan a.1 []; return r) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [ose])])
/-- A datagram that came is lost when the next read fails. -/
theorem qgLoop_wrong14 : ¬Law QgLoop (fun a => sk "datagram_received" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("recvfrom", [ose])])
theorem qgLoop_wrong15 : ¬Law QgLoop (fun a => passL "CancelledError" (qgLoop a)) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [proCanc])])
/-- An empty datagram is given to the protocol. -/
theorem qgLoop_wrong16 : ¬Law QgLoop (fun a => do let r ← (qgLoop a); let p ← rd a.1 "_protocol"; let _ ← me p "datagram_received" [bytesV [], peer]; return r) := refutedBy qgLoop_iff (me1, some (V.obj 70)) (pqgW [("result", [.ok (V.list [bytesV [], peer])])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
