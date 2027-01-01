import PyLean.TextLibs.Aio.SelTrans
import PyLean.TextLibs.Aio.WrongSelSock

/-! Lib/asyncio/selector_events.py, _SelectorTransport: wrong functions that the laws of Aio/SelTrans.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The loop is the object 14, the socket 60, the protocol 16 and the server 17; there is nothing in the buffer. -/
def wtW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := eqW (ms ++ [("get_debug", [yes]), ("is_reading", [yes]), ("get_write_buffer_size", [.ok (.int 0)]), ("getsockname", [.ok peer]), ("getpeername", [.ok peer]), ("call_soon", [o 41])])
  (x ++ [("_loop", o 14), ("_sock", o 60), ("_protocol", o 16), ("_server", o 17), ("_buffer", .ok .nil), ("_buffer_size", .ok (.int 0)), ("_conn_lost", .ok (.int 0)), ("_closing", no), ("_paused", no), ("_protocol_connected", yes), ("_context", o 18), ("_extra", o 19)]) (fs ++ [("format", [.ok (st "5")]), ("trsock.TransportSocket", [o 48]), ("in", [no])])
def wtA : SelWireBy := ⟨me1, .obj 14, .obj 60, .obj 16, none, some (.obj 17), some (.obj 18)⟩
/-- The server does not know of the connection. -/
theorem stInit_wrong1 : ¬Law StInit (fun a => stInit { a with server := none }) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong2 : ¬Law StInit (fun a => stInit { a with context := none }) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong3 : ¬Law StInit (fun a => sk "_attach" (stInit a)) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong4 : ¬Law StInit (fun a => sk "getpeername" (stInit a)) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong5 : ¬Law StInit (fun a => argM "set_protocol" (fun _ => [.none]) (stInit a)) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong6 : ¬Law StInit (fun a => setTo "_closing" (.bool true) (stInit a)) := refutedBy stInit_iff wtA wtW
theorem stInit_wrong7 : ¬Law StInit (fun a => passL "OSError" (stInit a)) := refutedBy stInit_iff wtA (wtW [("fileno", [ose])])
/-- A socket without a name is an error. -/
theorem stInit_wrong8 : ¬Law StInit (fun a => do let _ ← (stInit a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy stInit_iff wtA (wtW [("getsockname", [ose])])
theorem stRepr_wrong1 : ¬Law StRepr (fun a => seeA "_sock" nn (stRepr a)) := refutedBy stRepr_iff me1 wtW
theorem stRepr_wrong2 : ¬Law StRepr (fun a => seeA "_closing" yes (stRepr a)) := refutedBy stRepr_iff me1 wtW
theorem stRepr_wrong3 : ¬Law StRepr (fun a => seeA "_loop" nn (stRepr a)) := refutedBy stRepr_iff me1 wtW
theorem stRepr_wrong4 : ¬Law StRepr (fun a => hear "get_write_buffer_size" (.ok (.int 7)) (argF "format" (fun _ => [.int 0]) (stRepr a))) := refutedBy stRepr_iff me1 wtW
theorem stRepr_wrong5 : ¬Law StRepr (fun a => andV (st "<P fd=5 read=idle write=<idle, bufsize=5>>") (stRepr a)) := refutedBy stRepr_iff me1 wtW
theorem stAbort_wrong1 : ¬Law StAbort (fun a => sk "_force_close" (stAbort a)) := refutedBy stAbort_iff me1 wtW
theorem stAbort_wrong2 : ¬Law StAbort (fun a => argM "_force_close" (fun _ => [oseV]) (stAbort a)) := refutedBy stAbort_iff me1 wtW
/-- What is in the buffer is sent first. -/
theorem stAbort_wrong3 : ¬Law StAbort (fun a => asA "_force_close" "close" (stAbort a)) := refutedBy stAbort_iff me1 wtW
theorem stSetProto_wrong1 : ¬Law StSetProto (fun a => ns "_protocol" (stSetProto a)) := refutedBy stSetProto_iff (me1, V.obj 5) wtW
theorem stSetProto_wrong2 : ¬Law StSetProto (fun a => ns "_protocol_connected" (stSetProto a)) := refutedBy stSetProto_iff (me1, V.obj 5) wtW
theorem stSetProto_wrong3 : ¬Law StSetProto (fun a => andV a.2 (stSetProto a)) := refutedBy stSetProto_iff (me1, V.obj 5) wtW
theorem stReading_wrong1 : ¬Law StReading (fun a => andV (.bool false) (stReading a)) := refutedBy stReading_iff me1 wtW
theorem stReading_wrong2 : ¬Law StReading (fun a => seeA "_paused" no (stReading a)) := refutedBy stReading_iff me1 (wtW [] [("_paused", yes)])
theorem stReading_wrong3 : ¬Law StReading (fun a => hear "is_closing" no (stReading a)) := refutedBy stReading_iff me1 (wtW [("is_closing", [yes])])
theorem stPause_wrong1 : ¬Law StPause (fun a => ns "_paused" (stPause a)) := refutedBy stPause_iff me1 wtW
theorem stPause_wrong2 : ¬Law StPause (fun a => sk "_remove_reader" (stPause a)) := refutedBy stPause_iff me1 wtW
theorem stPause_wrong3 : ¬Law StPause (fun a => sk "logger.debug" (stPause a)) := refutedBy stPause_iff me1 wtW
theorem stPause_wrong4 : ¬Law StPause (fun a => hear "is_reading" yes (stPause a)) := refutedBy stPause_iff me1 (wtW [("is_reading", [no])])
theorem stResume_wrong1 : ¬Law StResume (fun a => ns "_paused" (stResume a)) := refutedBy stResume_iff me1 (wtW [] [("_paused", yes)])
theorem stResume_wrong2 : ¬Law StResume (fun a => sk "_add_reader" (stResume a)) := refutedBy stResume_iff me1 (wtW [] [("_paused", yes)])
theorem stResume_wrong3 : ¬Law StResume (fun a => seeA "_closing" no (stResume a)) := refutedBy stResume_iff me1 (wtW [] [("_paused", yes), ("_closing", yes)])
/-- A transport that reads gets its reader again. -/
theorem stResume_wrong4 : ¬Law StResume (fun a => seeA "_paused" yes (stResume a)) := refutedBy stResume_iff me1 wtW
theorem stResume_wrong5 : ¬Law StResume (fun a => sk "logger.debug" (stResume a)) := refutedBy stResume_iff me1 (wtW [] [("_paused", yes)])
/-- connection_lost() is called twice. -/
theorem stClose_wrong1 : ¬Law StClose (fun a => seeA "_closing" no (stClose a)) := refutedBy stClose_iff me1 (wtW [] [("_closing", yes)])
theorem stClose_wrong2 : ¬Law StClose (fun a => ns "_closing" (stClose a)) := refutedBy stClose_iff me1 wtW
theorem stClose_wrong3 : ¬Law StClose (fun a => sk "_remove_reader" (stClose a)) := refutedBy stClose_iff me1 wtW
theorem stClose_wrong4 : ¬Law StClose (fun a => sk "_call_soon" (stClose a)) := refutedBy stClose_iff me1 wtW
theorem stClose_wrong5 : ¬Law StClose (fun a => argM "_call_soon" (fun l => l.take 1) (stClose a)) := refutedBy stClose_iff me1 wtW
theorem stClose_wrong6 : ¬Law StClose (fun a => ns "_conn_lost" (stClose a)) := refutedBy stClose_iff me1 wtW
/-- What is in the buffer is lost. -/
theorem stClose_wrong7 : ¬Law StClose (fun a => seeA "_buffer" (.ok .nil) (stClose a)) := refutedBy stClose_iff me1 (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stDel_wrong1 : ¬Law StDel (fun a => sk "close" (stDel a)) := refutedBy stDel_iff (me1, none) wtW
theorem stDel_wrong2 : ¬Law StDel (fun a => sk "_detach" (stDel a)) := refutedBy stDel_iff (me1, none) wtW
theorem stDel_wrong3 : ¬Law StDel (fun a => nk "warnings.warn" (stDel a)) := refutedBy stDel_iff (me1, none) wtW
theorem stDel_wrong4 : ¬Law StDel (fun a => stDel (a.1, some (dflt a.2 (.obj 9)))) := refutedBy stDel_iff (me1, none) wtW
theorem stDel_wrong5 : ¬Law StDel (fun a => stDel (a.1, none)) := refutedBy stDel_iff (me1, some (V.obj 9)) wtW
theorem stDel_wrong6 : ¬Law StDel (fun a => seeA "_sock" (o 60) (stDel a)) := refutedBy stDel_iff (me1, none) (wtW [] [("_sock", nn)])
theorem stFatal_wrong1 : ¬Law StFatal (fun a => stFatal (a.1, a.2.1, some (dflt a.2.2 (st "Fatal error")))) := refutedBy stFatal_iff (me1, builtinX "ValueError" [] (cs "m"), none) wtW
theorem stFatal_wrong2 : ¬Law StFatal (fun a => sk "call_exception_handler" (stFatal a)) := refutedBy stFatal_iff (me1, builtinX "ValueError" [] (cs "m"), none) wtW
theorem stFatal_wrong3 : ¬Law StFatal (fun a => sk "_force_close" (stFatal a)) := refutedBy stFatal_iff (me1, builtinX "ValueError" [] (cs "m"), none) wtW
/-- The protocol does not learn why. -/
theorem stFatal_wrong4 : ¬Law StFatal (fun a => argM "_force_close" (fun _ => [.none]) (stFatal a)) := refutedBy stFatal_iff (me1, builtinX "ValueError" [] (cs "m"), none) wtW
theorem stFatal_wrong5 : ¬Law StFatal (fun a => stFatal (a.1, a.2.1, none)) := refutedBy stFatal_iff (me1, builtinX "ValueError" [] (cs "m"), some (st "M")) wtW
theorem stFatal_wrong6 : ¬Law StFatal (fun a => sk "logger.debug" (stFatal a)) := refutedBy stFatal_iff (me1, builtinX "OSError" [] (cs "m"), none) wtW
theorem stFatal_wrong7 : ¬Law StFatal (fun a => nk "logger.debug" (stFatal a)) := refutedBy stFatal_iff (me1, builtinX "OSError" [] (cs "m"), none) wtW
theorem stForce_wrong1 : ¬Law StForce (fun a => seeA "_conn_lost" (.ok (.int 0)) (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_conn_lost", .ok (.int 1))])
theorem stForce_wrong2 : ¬Law StForce (fun a => sk "_remove_writer" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong3 : ¬Law StForce (fun a => ns "_buffer_size" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong4 : ¬Law StForce (fun a => ns "_closing" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong5 : ¬Law StForce (fun a => sk "_remove_reader" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong6 : ¬Law StForce (fun a => stForce (a.1, .none)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong7 : ¬Law StForce (fun a => ns "_conn_lost" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stForce_wrong8 : ¬Law StForce (fun a => sk "_call_soon" (stForce a)) := refutedBy stForce_iff (me1, oseV) (wtW [] [("_buffer", .ok (V.list [.int 1]))])
theorem stGone_wrong1 : ¬Law StGone (fun a => sk "connection_lost" (stGone a)) := refutedBy stGone_iff (me1, V.none) wtW
/-- The socket stays open. -/
theorem stGone_wrong2 : ¬Law StGone (fun a => sk "close" (stGone a)) := refutedBy stGone_iff (me1, V.none) wtW
theorem stGone_wrong3 : ¬Law StGone (fun a => sk "_detach" (stGone a)) := refutedBy stGone_iff (me1, V.none) wtW
theorem stGone_wrong4 : ¬Law StGone (fun a => ns "_sock" (stGone a)) := refutedBy stGone_iff (me1, V.none) wtW
theorem stGone_wrong5 : ¬Law StGone (fun a => ns "_server" (stGone a)) := refutedBy stGone_iff (me1, V.none) wtW
theorem stGone_wrong6 : ¬Law StGone (fun a => stGone (a.1, .none)) := refutedBy stGone_iff (me1, oseV) wtW
theorem stGone_wrong7 : ¬Law StGone (fun a => seeA "_protocol_connected" yes (stGone a)) := refutedBy stGone_iff (me1, V.none) (wtW [] [("_protocol_connected", no)])
theorem stGone_wrong8 : ¬Law StGone (fun a => passL "OSError" (stGone a)) := refutedBy stGone_iff (me1, V.none) (wtW [("connection_lost", [ose])])
/-- An exception of the protocol leaves the socket open. -/
theorem stGone_wrong9 : ¬Law StGone (fun a => sk "close" (stGone a)) := refutedBy stGone_iff (me1, V.none) (wtW [("connection_lost", [ose])])
def soA : SelSoonBy := ⟨me1, .int 5, .obj 50, [.int 7]⟩
theorem stAddRead_wrong1 : ¬Law StAddRead (fun a => sk "_add_reader" (stAddRead a)) := refutedBy stAddRead_iff soA wtW
/-- The context is lost. -/
theorem stAddRead_wrong2 : ¬Law StAddRead (fun a => nk "_add_reader" (stAddRead a)) := refutedBy stAddRead_iff soA wtW
theorem stAddRead_wrong3 : ¬Law StAddRead (fun a => stAddRead { a with args := [] }) := refutedBy stAddRead_iff soA wtW
theorem stAddRead_wrong4 : ¬Law StAddRead (fun a => hear "is_reading" yes (stAddRead a)) := refutedBy stAddRead_iff soA (wtW [("is_reading", [no])])
theorem stAddWrite_wrong1 : ¬Law StAddWrite (fun a => sk "_add_writer" (stAddWrite a)) := refutedBy stAddWrite_iff soA wtW
theorem stAddWrite_wrong2 : ¬Law StAddWrite (fun a => nk "_add_writer" (stAddWrite a)) := refutedBy stAddWrite_iff soA wtW
theorem stAddWrite_wrong3 : ¬Law StAddWrite (fun a => stAddWrite { a with args := [] }) := refutedBy stAddWrite_iff soA wtW
theorem stAddWrite_wrong4 : ¬Law StAddWrite (fun a => stWatch true a) := refutedBy stAddWrite_iff soA wtW
theorem stSoon_wrong1 : ¬Law StSoon (fun a => sk "call_soon" (stSoon a)) := refutedBy stSoon_iff (me1, V.obj 50, [V.int 7]) wtW
theorem stSoon_wrong2 : ¬Law StSoon (fun a => nk "call_soon" (stSoon a)) := refutedBy stSoon_iff (me1, V.obj 50, [V.int 7]) wtW
theorem stSoon_wrong3 : ¬Law StSoon (fun a => stSoon (a.1, a.2.1, [])) := refutedBy stSoon_iff (me1, V.obj 50, [V.int 7]) wtW
/-! The three methods that give one field -/
theorem stField_wrong1 : ¬Law (StField "_protocol") (fun a => andV (.int 7) (stField "_protocol" a)) := refutedBy stField_iff me1 wtW
theorem stField_wrong2 : ¬Law (StField "_protocol") (fun a => stField "_closing" a) := refutedBy stField_iff me1 wtW
theorem stField_wrong3 : ¬Law (StField "_protocol") (fun a => passL "AttributeError" (stField "_protocol" a)) := refutedBy stField_iff me1 (wtW [] [("_protocol", err "AttributeError")])
theorem stField_wrong4 : ¬Law (StField "_closing") (fun a => andV (.int 7) (stField "_closing" a)) := refutedBy stField_iff me1 wtW
theorem stField_wrong5 : ¬Law (StField "_closing") (fun a => stField "_buffer_size" a) := refutedBy stField_iff me1 wtW
theorem stField_wrong6 : ¬Law (StField "_closing") (fun a => passL "AttributeError" (stField "_closing" a)) := refutedBy stField_iff me1 (wtW [] [("_closing", err "AttributeError")])
theorem stField_wrong7 : ¬Law (StField "_buffer_size") (fun a => andV (.int 7) (stField "_buffer_size" a)) := refutedBy stField_iff me1 wtW
theorem stField_wrong8 : ¬Law (StField "_buffer_size") (fun a => stField "_protocol" a) := refutedBy stField_iff me1 wtW
theorem stField_wrong9 : ¬Law (StField "_buffer_size") (fun a => passL "AttributeError" (stField "_buffer_size" a)) := refutedBy stField_iff me1 (wtW [] [("_buffer_size", err "AttributeError")])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
