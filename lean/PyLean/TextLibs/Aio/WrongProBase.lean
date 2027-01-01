import PyLean.TextLibs.Aio.ProBase
import PyLean.TextLibs.Aio.WrongSslState

/-! Lib/asyncio/proactor_events.py, _set_socket_extra() and _ProactorBasePipeTransport: wrong functions that the laws of Aio/ProBase.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The loop is the object 14, the socket 60, the protocol 16 and the server 17; the futures of the read and of the write are 70 and 71, and there is no buffer. -/
def pqW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := swW (ms ++ [("done", [no]), ("result", [.ok (.int 2)]), ("call_soon", [o 41]), ("recv_into", [o 72]), ("send", [o 73]), ("recv", [o 72]), ("recvfrom", [o 72]), ("sendto", [o 73])])
  (x ++ [("_buffer", nn), ("_read_fut", o 70), ("_write_fut", o 71), ("_pending_write", .ok (.int 3)), ("_called_connection_lost", no), ("_eof_written", no), ("_pending_data_length", .ok (.int (-1))), ("_data", o 74), ("_proactor", o 75), ("_loop_reading", o 76), ("_loop_writing", o 77), ("_data_received", o 78), ("_pipe_closed", o 79)]) (fs ++ [("hasattr", [yes]), ("bytearray", [o 74])])
/-- Nothing is being read or written. -/
def pbI (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := pqW ms (x ++ [("_read_fut", nn), ("_write_fut", nn)]) fs
def pbA : ProInitBy := ⟨me1, .obj 14, .obj 60, .obj 16, none, none, none⟩
/-- The name of the other side is not asked for. -/
theorem qbExtra_wrong1 : ¬Law QbExtra (fun a => sk "getpeername" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) pqW
/-- A socket without a name of its own has no peer. -/
theorem qbExtra_wrong2 : ¬Law QbExtra (fun a => sk "getpeername" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [("getsockname", [ose])])
theorem qbExtra_wrong3 : ¬Law QbExtra (fun a => sk "trsock.TransportSocket" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) pqW
theorem qbExtra_wrong4 : ¬Law QbExtra (fun a => sk "logger.warning" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [("getsockname", [ose])])
theorem qbExtra_wrong5 : ¬Law QbExtra (fun a => argF "logger.warning" (fun _ => [st "getpeername() failed on %r", .obj 60]) (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [("getsockname", [ose])])
/-- The traceback is not in the log. -/
theorem qbExtra_wrong6 : ¬Law QbExtra (fun a => nk "logger.warning" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [("getsockname", [ose])])
/-- A peername that was given is overwritten. -/
theorem qbExtra_wrong7 : ¬Law QbExtra (fun a => hear "in" no (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [] [] [("in", [yes])])
theorem qbExtra_wrong8 : ¬Law QbExtra (fun a => passL "ValueError" (qbExtra a)) := refutedBy qbExtra_iff (me1, V.obj 60) (pqW [("getsockname", [oops "ValueError"])])
/-- The server does not know of the connection. -/
theorem qbInit_wrong1 : ¬Law QbInit (fun a => qbInit { a with server := none }) := refutedBy qbInit_iff ({ pbA with server := some (.obj 17) }) pqW
/-- The waiter is never told. -/
theorem qbInit_wrong2 : ¬Law QbInit (fun a => qbInit { a with waiter := none }) := refutedBy qbInit_iff ({ pbA with waiter := some (.obj 20) }) pqW
theorem qbInit_wrong3 : ¬Law QbInit (fun a => qbInit { a with extra := none }) := refutedBy qbInit_iff ({ pbA with extra := some (.obj 21) }) pqW
theorem qbInit_wrong4 : ¬Law QbInit (fun a => sk "_set_extra" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong5 : ¬Law QbInit (fun a => ns "_sock" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong6 : ¬Law QbInit (fun a => ns "_read_fut" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong7 : ¬Law QbInit (fun a => ns "_write_fut" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong8 : ¬Law QbInit (fun a => ns "_empty_waiter" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong9 : ¬Law QbInit (fun a => setTo "_pending_write" (.int 1) (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong10 : ¬Law QbInit (fun a => setTo "_closing" (.bool true) (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbInit_wrong11 : ¬Law QbInit (fun a => setTo "_buffer" (V.list []) (qbInit a)) := refutedBy qbInit_iff pbA pqW
/-- connection_made() is not called. -/
theorem qbInit_wrong12 : ¬Law QbInit (fun a => sk "call_soon" (qbInit a)) := refutedBy qbInit_iff pbA pqW
theorem qbRepr_wrong1 : ¬Law QbRepr (fun a => seeA "_sock" nn (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbRepr_wrong2 : ¬Law QbRepr (fun a => seeA "_closing" yes (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbRepr_wrong3 : ¬Law QbRepr (fun a => seeA "_read_fut" nn (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbRepr_wrong4 : ¬Law QbRepr (fun a => seeA "_write_fut" nn (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbRepr_wrong5 : ¬Law QbRepr (fun a => seeA "_read_fut" (o 71) (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbRepr_wrong6 : ¬Law QbRepr (fun a => seeA "_buffer" nn (qbRepr a)) := refutedBy qbRepr_iff me1 (pqW [] [("_buffer", o 80)])
theorem qbRepr_wrong7 : ¬Law QbRepr (fun a => seeA "_eof_written" no (qbRepr a)) := refutedBy qbRepr_iff me1 (pqW [] [("_eof_written", yes)])
theorem qbRepr_wrong8 : ¬Law QbRepr (fun a => andV (st "<P fd=5>") (qbRepr a)) := refutedBy qbRepr_iff me1 pqW
theorem qbPipe_wrong1 : ¬Law QbPipe (fun a => qbPipe (a.1, .none)) := refutedBy qbPipe_iff (me1, V.obj 60) pqW
theorem qbPipe_wrong2 : ¬Law QbPipe (fun a => return .none) := refutedBy qbPipe_iff (me1, V.obj 60) pqW
theorem qbPipe_wrong3 : ¬Law QbPipe (fun a => andV a.2 (qbPipe a)) := refutedBy qbPipe_iff (me1, V.obj 60) pqW
theorem qbSetProto_wrong1 : ¬Law QbSetProto (fun a => ns "_protocol" (qbSetProto a)) := refutedBy qbSetProto_iff (me1, V.obj 5) pqW
theorem qbSetProto_wrong2 : ¬Law QbSetProto (fun a => andV a.2 (qbSetProto a)) := refutedBy qbSetProto_iff (me1, V.obj 5) pqW
theorem qbSetProto_wrong3 : ¬Law QbSetProto (fun a => qbSetProto (a.1, .none)) := refutedBy qbSetProto_iff (me1, V.obj 5) pqW
theorem qbField_wrong1 : ¬Law (QbField "_protocol") (fun a => qbField "_sock" a) := refutedBy (qbField_iff (n := "_protocol")) me1 pqW
theorem qbField_wrong2 : ¬Law (QbField "_protocol") (fun a => return .none) := refutedBy (qbField_iff (n := "_protocol")) me1 pqW
theorem qbField_wrong3 : ¬Law (QbField "_protocol") (fun a => andV a (qbField "_protocol" a)) := refutedBy (qbField_iff (n := "_protocol")) me1 pqW
theorem qbField_wrong4 : ¬Law (QbField "_closing") (fun a => return .bool false) := refutedBy (qbField_iff (n := "_closing")) me1 (pqW [] [("_closing", yes)])
theorem qbField_wrong5 : ¬Law (QbField "_closing") (fun a => qbField "_called_connection_lost" a) := refutedBy (qbField_iff (n := "_closing")) me1 (pqW [] [("_closing", yes)])
theorem qbField_wrong6 : ¬Law (QbField "_closing") (fun a => do let b ← flagL a "_closing"; return .bool b) := refutedBy (qbField_iff (n := "_closing")) me1 (pqW [] [("_closing", o 5)])
theorem qbField_wrong7 : ¬Law (QbField "_buffer_size") (fun a => qbField "_pending_write" a) := refutedBy (qbField_iff (n := "_buffer_size")) me1 pqW
theorem qbField_wrong8 : ¬Law (QbField "_buffer_size") (fun a => qbSize a) := refutedBy (qbField_iff (n := "_buffer_size")) me1 pqW
theorem qbField_wrong9 : ¬Law (QbField "_buffer_size") (fun a => return .int 0) := refutedBy (qbField_iff (n := "_buffer_size")) me1 (pqW [] [("_buffer_size", .ok (.int 7))])
/-- connection_lost() is not called. -/
theorem qbClose_wrong1 : ¬Law QbClose (fun a => sk "call_soon" (qbClose a)) := refutedBy qbClose_iff me1 pbI
theorem qbClose_wrong2 : ¬Law QbClose (fun a => ns "_closing" (qbClose a)) := refutedBy qbClose_iff me1 pbI
/-- The read goes on. -/
theorem qbClose_wrong3 : ¬Law QbClose (fun a => sk "cancel" (qbClose a)) := refutedBy qbClose_iff me1 pqW
theorem qbClose_wrong4 : ¬Law QbClose (fun a => ns "_read_fut" (qbClose a)) := refutedBy qbClose_iff me1 pqW
/-- A write that is under way is not waited for. -/
theorem qbClose_wrong5 : ¬Law QbClose (fun a => seeA "_write_fut" nn (qbClose a)) := refutedBy qbClose_iff me1 pqW
/-- What is in the buffer is lost. -/
theorem qbClose_wrong6 : ¬Law QbClose (fun a => seeA "_buffer" nn (qbClose a)) := refutedBy qbClose_iff me1 (pbI [] [("_buffer", o 80)])
/-- A second close() plans a second connection_lost(). -/
theorem qbClose_wrong7 : ¬Law QbClose (fun a => seeA "_closing" no (qbClose a)) := refutedBy qbClose_iff me1 (pbI [] [("_closing", yes)])
theorem qbClose_wrong8 : ¬Law QbClose (fun a => qbForce (a, .none)) := refutedBy qbClose_iff me1 pqW
theorem qbDel_wrong1 : ¬Law QbDel (fun a => sk "close" (qbDel a)) := refutedBy qbDel_iff (me1, none) pqW
theorem qbDel_wrong2 : ¬Law QbDel (fun a => sk "warnings.warn" (qbDel a)) := refutedBy qbDel_iff (me1, none) pqW
theorem qbDel_wrong3 : ¬Law QbDel (fun a => nk "warnings.warn" (qbDel a)) := refutedBy qbDel_iff (me1, none) pqW
theorem qbDel_wrong4 : ¬Law QbDel (fun a => argF "warnings.warn" (fun l => [l.headD .none]) (qbDel a)) := refutedBy qbDel_iff (me1, none) pqW
theorem qbDel_wrong5 : ¬Law QbDel (fun a => seeA "_sock" (o 60) (qbDel a)) := refutedBy qbDel_iff (me1, none) (pqW [] [("_sock", nn)])
theorem qbDel_wrong6 : ¬Law QbDel (fun a => qbDel (a.1, none)) := refutedBy qbDel_iff (me1, some (V.obj 29)) pqW
theorem qbFatal_wrong1 : ¬Law QbFatal (fun a => sk "_force_close" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) pqW
theorem qbFatal_wrong2 : ¬Law QbFatal (fun a => qbFatal (a.1, a.2.1, some (dflt a.2.2 (st "Fatal error on transport")))) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) pqW
theorem qbFatal_wrong3 : ¬Law QbFatal (fun a => qbFatal (a.1, a.2.1, none)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), some (st "m")) pqW
/-- The protocol does not hear of the error. -/
theorem qbFatal_wrong4 : ¬Law QbFatal (fun a => argM "_force_close" (fun _ => [.none]) (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) pqW
theorem qbFatal_wrong5 : ¬Law QbFatal (fun a => sk "call_exception_handler" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) pqW
theorem qbFatal_wrong6 : ¬Law QbFatal (fun a => sk "logger.debug" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) pqW
/-- A handler that fails leaves the transport open. -/
theorem qbFatal_wrong7 : ¬Law QbFatal (fun a => sk "_force_close" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) (pqW [("call_exception_handler", [oops "RuntimeError"])])
theorem qbFatal_wrong8 : ¬Law QbFatal (fun a => passL "RuntimeError" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) (pqW [("call_exception_handler", [oops "RuntimeError"])])
theorem qbFatal_wrong9 : ¬Law QbFatal (fun a => nk "_force_close" (qbFatal a)) := refutedBy qbFatal_iff (me1, builtinX "RuntimeError" [] (cs "x"), none) (pqW [("call_exception_handler", [oops "RuntimeError"])])
/-- sendfile() waits for ever. -/
theorem qbForce_wrong1 : ¬Law QbForce (fun a => sk "set_exception" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) (pqW [] [("_empty_waiter", o 82)])
theorem qbForce_wrong2 : ¬Law QbForce (fun a => asA "set_exception" "set_result" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) (pqW [] [("_empty_waiter", o 82)])
theorem qbForce_wrong3 : ¬Law QbForce (fun a => asA "set_result" "set_exception" (qbForce a)) := refutedBy qbForce_iff (me1, V.none) (pqW [] [("_empty_waiter", o 82)])
theorem qbForce_wrong4 : ¬Law QbForce (fun a => hear "done" no (qbForce a)) := refutedBy qbForce_iff (me1, oseV) (pqW [("done", [yes])] [("_empty_waiter", o 82)])
theorem qbForce_wrong5 : ¬Law QbForce (fun a => qbForce (a.1, .none)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong6 : ¬Law QbForce (fun a => ns "_closing" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong7 : ¬Law QbForce (fun a => ns "_buffer" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong8 : ¬Law QbForce (fun a => ns "_pending_write" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong9 : ¬Law QbForce (fun a => sk "cancel" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong10 : ¬Law QbForce (fun a => seeA "_write_fut" nn (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong11 : ¬Law QbForce (fun a => seeA "_read_fut" nn (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong12 : ¬Law QbForce (fun a => sk "call_soon" (qbForce a)) := refutedBy qbForce_iff (me1, oseV) pqW
theorem qbForce_wrong13 : ¬Law QbForce (fun a => seeA "_called_connection_lost" no (qbForce a)) := refutedBy qbForce_iff (me1, oseV) (pqW [] [("_closing", yes), ("_called_connection_lost", yes)])
/-- After close() a failure is not told at once. -/
theorem qbForce_wrong14 : ¬Law QbForce (fun a => seeA "_called_connection_lost" yes (qbForce a)) := refutedBy qbForce_iff (me1, oseV) (pqW [] [("_closing", yes)])
theorem qbLost_wrong1 : ¬Law QbLost (fun a => sk "connection_lost" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong2 : ¬Law QbLost (fun a => argM "connection_lost" (fun _ => []) (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong3 : ¬Law QbLost (fun a => argM "shutdown" (fun _ => [.int 1]) (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong4 : ¬Law QbLost (fun a => sk "shutdown" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong5 : ¬Law QbLost (fun a => hear "fileno" (.ok (.int 5)) (qbLost a)) := refutedBy qbLost_iff (me1, V.none) (pqW [("fileno", [.ok (.int (-1))])])
theorem qbLost_wrong6 : ¬Law QbLost (fun a => hear "hasattr" yes (qbLost a)) := refutedBy qbLost_iff (me1, V.none) (pqW [] [] [("hasattr", [no])])
theorem qbLost_wrong7 : ¬Law QbLost (fun a => sk "close" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong8 : ¬Law QbLost (fun a => ns "_sock" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
/-- Server.wait_closed() never comes back. -/
theorem qbLost_wrong9 : ¬Law QbLost (fun a => sk "_detach" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong10 : ¬Law QbLost (fun a => ns "_server" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong11 : ¬Law QbLost (fun a => ns "_called_connection_lost" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) pqW
theorem qbLost_wrong12 : ¬Law QbLost (fun a => seeA "_called_connection_lost" no (qbLost a)) := refutedBy qbLost_iff (me1, V.none) (pqW [] [("_called_connection_lost", yes)])
/-- The socket stays open when the protocol fails. -/
theorem qbLost_wrong13 : ¬Law QbLost (fun a => sk "close" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) (pqW [("connection_lost", [oops "RuntimeError"])])
theorem qbLost_wrong14 : ¬Law QbLost (fun a => passL "RuntimeError" (qbLost a)) := refutedBy qbLost_iff (me1, V.none) (pqW [("connection_lost", [oops "RuntimeError"])])
/-- What is in the buffer is not counted. -/
theorem qbSize_wrong1 : ¬Law QbSize (fun a => rd a "_pending_write") := refutedBy qbSize_iff me1 (pqW [] [("_buffer", o 80)])
theorem qbSize_wrong2 : ¬Law QbSize (fun a => do let q ← rd a "_buffer"; let k ← lift (lenZ q); return .int k) := refutedBy qbSize_iff me1 (pqW [] [("_buffer", o 80)])
theorem qbSize_wrong3 : ¬Law QbSize (fun a => andV (.int 0) (qbSize a)) := refutedBy qbSize_iff me1 pqW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
