import PyLean.TextLibs.Aio.SslState
import PyLean.TextLibs.Aio.WrongSslWrap

/-! Lib/asyncio/sslproto.py, the state of SSLProtocol: wrong functions that the laws of Aio/SslState.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The protocol is in the state v. -/
def zsW (v : V) (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := ztW (ms ++ [("is_closing", [o 82]), ("get_extra_info", [o 81]), ("wrap_bio", [o 90]), ("cancelled", [no])])
  (x ++ [("_state", .ok v), ("_app_state", .ok zaMade), ("max_size", .ok (.int 262144)), ("_ssl_buffer", o 91), ("_ssl_buffer_view", o 92), ("_sslcontext", o 85), ("_incoming", o 93), ("_outgoing", o 94), ("_server_side", no), ("_server_hostname", .ok (st "h")), ("_waiter", o 95), ("_app_transport", o 96), ("_app_transport_created", no), ("_transport", o 97), ("_extra", o 98), ("_loop", o 99), ("pending", .ok (.int 40)), ("_app_writing_paused", no), ("_ssl_reading_paused", no), ("_ssl_writing_paused", no)])
  (fs ++ [("bytearray", [o 91]), ("memoryview", [o 92]), ("ssl.MemoryBIO", [o 93, o 94]), ("collections.deque", [o 89]), ("hasattr", [yes]), ("len", [.ok (.int 262144)]), ("in", [yes]), ("[]", [o 88]), ("_SSLProtocolTransport", [o 96])])
/-- Reading is paused by the application. -/
def zsStopped (v : V) : World := zsW v [] [("_app_reading_paused", yes)]
/-- Each step is allowed. -/
theorem zsSet_wrong1 : ¬Law ZsSet (fun a => sets a.1 "_state" a.2 >>= fun _ => return .none) := refutedBy zsSet_iff (me1, zsWrap) (zsW zsFree)
theorem zsSet_wrong2 : ¬Law ZsSet (fun a => sets a.1 "_state" a.2 >>= fun _ => return .none) := refutedBy zsSet_iff (me1, zsWrap) (zsW zsShut)
/-- The flushing is left out. -/
theorem zsSet_wrong3 : ¬Law ZsSet (fun a => sets a.1 "_state" a.2 >>= fun _ => return .none) := refutedBy zsSet_iff (me1, zsShut) (zsW zsWrap)
/-- A step to the same state -/
theorem zsSet_wrong4 : ¬Law ZsSet (fun a => sets a.1 "_state" a.2 >>= fun _ => return .none) := refutedBy zsSet_iff (me1, zsWrap) (zsW zsWrap)
theorem zsSet_wrong5 : ¬Law ZsSet (fun a => passL "RuntimeError" (zsSet a)) := refutedBy zsSet_iff (me1, zsWrap) (zsW zsFlush)
theorem zsSet_wrong6 : ¬Law ZsSet (fun a => ns "_state" (zsSet a)) := refutedBy zsSet_iff (me1, zsShake) (zsW zsFree)
theorem zsSet_wrong7 : ¬Law ZsSet (fun a => ns "_state" (zsSet a)) := refutedBy zsSet_iff (me1, zsFree) (zsW zsShut)
theorem zsSet_wrong8 : ¬Law ZsSet (fun a => do if a.2 = zsFree then fail (builtinX "RuntimeError" [] (cs "cannot switch state from SSLProtocolState.SHUTDOWN to SSLProtocolState.UNWRAPPED")) else (zsSet a)) := refutedBy zsSet_iff (me1, zsFree) (zsW zsShut)
/-- The text has the values of the members. -/
theorem zsSet_wrong9 : ¬Law ZsSet (fun a => do match ← tryL (zsSet a) ["RuntimeError"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "cannot switch state from WRAPPED to SHUTDOWN")) | .inr v => return v) := refutedBy zsSet_iff (me1, zsShut) (zsW zsWrap)
theorem zpInit_wrong1 : ¬Law ZpInit (fun a => zpInit { a with has := true }) := refutedBy zpInit_iff (⟨false, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, none, none, none, none⟩ : ZpInitBy) (zsW zsFree)
/-- An int for the float 60.0 -/
theorem zpInit_wrong2 : ¬Law ZpInit (fun a => setTo "_ssl_handshake_timeout" (.int 60) (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong3 : ¬Law ZpInit (fun a => setTo "_ssl_shutdown_timeout" shakeV (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
/-- 0 is taken for a time. -/
theorem zpInit_wrong4 : ¬Law ZpInit (fun a => zpInit { a with shake := some (.int 1) }) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, none, none, some (.int 0), none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong5 : ¬Law ZpInit (fun a => zpInit { a with shut := none }) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, none, none, none, some (.int (-1))⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong6 : ¬Law ZpInit (fun a => ns "_server_hostname" (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
/-- A server keeps the name. -/
theorem zpInit_wrong7 : ¬Law ZpInit (fun a => setTo "_server_hostname" (st "h") (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, some (.bool true), some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong8 : ¬Law ZpInit (fun a => setTo "_server_hostname" (st "") (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st ""), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong9 : ¬Law ZpInit (fun a => setTo "_app_state" zaMade (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong10 : ¬Law ZpInit (fun a => setTo "_app_state" zaInit (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, none, some (.bool false), none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong11 : ¬Law ZpInit (fun a => setTo "_state" zsShake (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong12 : ¬Law ZpInit (fun a => sk "ssl.create_default_context" (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .none, .obj 95, none, none, none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong13 : ¬Law ZpInit (fun a => argM "wrap_bio" List.reverse (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong14 : ¬Law ZpInit (fun a => argK "wrap_bio" (fun _ => []) (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong15 : ¬Law ZpInit (fun a => sk "_set_read_buffer_limits" (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong16 : ¬Law ZpInit (fun a => sk "_get_app_transport" (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong17 : ¬Law ZpInit (fun a => argF "bytearray" (fun _ => [.int 65536]) (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpInit_wrong18 : ¬Law ZpInit (fun a => ns "_eof_received" (zpInit a)) := refutedBy zpInit_iff (⟨true, me1, .obj 99, .obj 83, .obj 85, .obj 95, none, some (st "h"), none, none, none⟩ : ZpInitBy) (zsW zsFree)
theorem zpSetApp_wrong1 : ¬Law ZpSetApp (fun a => hear "hasattr" no (zpSetApp a)) := refutedBy zpSetApp_iff (me1, V.obj 83) (zsW zsFree)
/-- Each protocol with a get_buffer() counts. -/
theorem zpSetApp_wrong2 : ¬Law ZpSetApp (fun a => hear "isinstance" yes (zpSetApp a)) := refutedBy zpSetApp_iff (me1, V.obj 83) (zsW zsFree [] [] [("isinstance", [no])])
theorem zpSetApp_wrong3 : ¬Law ZpSetApp (fun a => ns "_app_protocol_buffer_updated" (zpSetApp a)) := refutedBy zpSetApp_iff (me1, V.obj 83) (zsW zsFree)
theorem zpSetApp_wrong4 : ¬Law ZpSetApp (fun a => ns "_app_protocol_is_buffer" (zpSetApp a)) := refutedBy zpSetApp_iff (me1, V.obj 83) (zsW zsFree [] [] [("hasattr", [no])])
theorem zpSetApp_wrong5 : ¬Law ZpSetApp (fun a => asA "get_buffer" "buffer_updated" (zpSetApp a)) := refutedBy zpSetApp_iff (me1, V.obj 83) (zsW zsFree)
/-- The waiter gets its result twice. -/
theorem zpWake_wrong1 : ¬Law ZpWake (fun a => ns "_waiter" (zpWake a)) := refutedBy zpWake_iff (me1, none) (zsW zsFree)
theorem zpWake_wrong2 : ¬Law ZpWake (fun a => hear "cancelled" no (zpWake a)) := refutedBy zpWake_iff (me1, none) (zsW zsFree [("cancelled", [yes])])
theorem zpWake_wrong3 : ¬Law ZpWake (fun a => zpWake (a.1, none)) := refutedBy zpWake_iff (me1, some oseV) (zsW zsFree)
theorem zpWake_wrong4 : ¬Law ZpWake (fun a => argM "set_result" (fun _ => [.bool true]) (zpWake a)) := refutedBy zpWake_iff (me1, none) (zsW zsFree)
theorem zpWake_wrong5 : ¬Law ZpWake (fun a => sk "set_exception" (zpWake a)) := refutedBy zpWake_iff (me1, some oseV) (zsW zsFree)
theorem zpWake_wrong6 : ¬Law ZpWake (fun a => seeA "_waiter" (o 95) (zpWake a)) := refutedBy zpWake_iff (me1, none) (zsW zsFree [] [("_waiter", nn)])
theorem zpApp_wrong1 : ¬Law ZpApp (fun a => ns "_app_transport_created" (zpApp a)) := refutedBy zpApp_iff me1 (zsW zsFree [] [("_app_transport", nn)])
/-- A second transport is made. -/
theorem zpApp_wrong2 : ¬Law ZpApp (fun a => seeA "_app_transport_created" no (zpApp a)) := refutedBy zpApp_iff me1 (zsW zsFree [] [("_app_transport", nn), ("_app_transport_created", yes)])
theorem zpApp_wrong3 : ¬Law ZpApp (fun a => seeA "_app_transport" nn (zpApp a)) := refutedBy zpApp_iff me1 (zsW zsFree)
theorem zpApp_wrong4 : ¬Law ZpApp (fun a => fn "_SSLProtocolTransport" [.obj 99, a] []) := refutedBy zpApp_iff me1 (zsW zsFree [] [("_app_transport", nn)])
theorem zpApp_wrong5 : ¬Law ZpApp (fun a => passL "RuntimeError" (zpApp a)) := refutedBy zpApp_iff me1 (zsW zsFree [] [("_app_transport", nn), ("_app_transport_created", yes)])
theorem zpClosing_wrong1 : ¬Law ZpClosing (fun a => return .bool false) := refutedBy zpClosing_iff me1 (zsW zsFree)
theorem zpClosing_wrong2 : ¬Law ZpClosing (fun a => do let b ← lift (truthM (← (zpClosing a))); return .bool b) := refutedBy zpClosing_iff me1 (zsW zsFree)
theorem zpClosing_wrong3 : ¬Law ZpClosing (fun a => return .bool true) := refutedBy zpClosing_iff me1 (zsW zsFree [] [("_transport", nn)])
theorem zpClosing_wrong4 : ¬Law ZpClosing (fun a => return .none) := refutedBy zpClosing_iff me1 (zsW zsFree [] [("_transport", nn)])
theorem zpGetBuffer_wrong1 : ¬Law ZpGetBuffer (fun a => rd a.1 "_ssl_buffer") := refutedBy zpGetBuffer_iff (me1, V.int 5) (zsW zsFree)
/-- The buffer does not grow. -/
theorem zpGetBuffer_wrong2 : ¬Law ZpGetBuffer (fun a => rd a.1 "_ssl_buffer_view") := refutedBy zpGetBuffer_iff (me1, V.int 5) (zsW zsFree [] [] [("len", [.ok (.int 3)])])
theorem zpGetBuffer_wrong3 : ¬Law ZpGetBuffer (fun a => zpGetBuffer (a.1, .int 5)) := refutedBy zpGetBuffer_iff (me1, V.int (-1)) (zsW zsFree [] [] [("len", [.ok (.int 3)])])
theorem zpGetBuffer_wrong4 : ¬Law ZpGetBuffer (fun a => zpGetBuffer (a.1, .int 262144)) := refutedBy zpGetBuffer_iff (me1, V.int 5) (zsW zsFree [] [] [("len", [.ok (.int 3)])])
/-- More than max_size -/
theorem zpGetBuffer_wrong5 : ¬Law ZpGetBuffer (fun a => do let _ ← zpBuffer a.1 a.2; rd a.1 "_ssl_buffer_view") := refutedBy zpGetBuffer_iff (me1, V.int 300000) (zsW zsFree [] [] [("len", [.ok (.int 3)])])
theorem zpExtra_wrong1 : ¬Law ZpExtra (fun a => hear "in" no (zpExtra a)) := refutedBy zpExtra_iff (me1, st "x", none) (zsW zsFree)
theorem zpExtra_wrong2 : ¬Law ZpExtra (fun a => sk "in" (zpExtra a)) := refutedBy zpExtra_iff (me1, st "x", none) (zsW zsFree)
theorem zpExtra_wrong3 : ¬Law ZpExtra (fun a => do let t ← rd a.1 "_transport"; me t "get_extra_info" [a.2.1, dflt a.2.2 .none]) := refutedBy zpExtra_iff (me1, st "x", none) (zsW zsFree [] [] [("in", [no])])
theorem zpExtra_wrong4 : ¬Law ZpExtra (fun a => argM "get_extra_info" (fun l => l.take 1) (zpExtra a)) := refutedBy zpExtra_iff (me1, st "x", none) (zsW zsFree [] [] [("in", [no])])
theorem zpExtra_wrong5 : ¬Law ZpExtra (fun a => zpExtra (a.1, a.2.1, none)) := refutedBy zpExtra_iff (me1, st "x", some (V.int 5)) (zsW zsFree [] [("_transport", nn)] [("in", [no])])
theorem zpOutSize_wrong1 : ¬Law ZpOutSize (fun a => do let q ← rd a "_outgoing"; rd q "pending") := refutedBy zpOutSize_iff me1 (zsW zsFree)
theorem zpOutSize_wrong2 : ¬Law ZpOutSize (fun a => rd a "_write_buffer_size") := refutedBy zpOutSize_iff me1 (zsW zsFree)
theorem zpOutSize_wrong3 : ¬Law ZpOutSize (fun a => seeA "_outgoing" (o 93) (zpOutSize a)) := refutedBy zpOutSize_iff me1 (zsW zsFree)
theorem zpOutSize_wrong4 : ¬Law ZpOutSize (fun a => andV (.int 0) (zpOutSize a)) := refutedBy zpOutSize_iff me1 (zsW zsFree)
theorem zpInSize_wrong1 : ¬Law ZpInSize (fun a => zpOutSize a) := refutedBy zpInSize_iff me1 (zsW zsFree)
theorem zpInSize_wrong2 : ¬Law ZpInSize (fun a => do let q ← rd a "_outgoing"; rd q "pending") := refutedBy zpInSize_iff me1 (zsW zsFree)
theorem zpInSize_wrong3 : ¬Law ZpInSize (fun a => andV (.int 0) (zpInSize a)) := refutedBy zpInSize_iff me1 (zsW zsFree)
theorem zpLimits_wrong1 : ¬Law (ZpLimits "_outgoing_high_water" "_outgoing_low_water" 512) (fun a => zpLimits "_outgoing_high_water" "_outgoing_low_water" 256 a) := refutedBy (zpLimits_iff (hi := "_outgoing_high_water") (lo := "_outgoing_low_water") (kb := 512)) (me1, none, none) (zsW zsFree)
theorem zpLimits_wrong2 : ¬Law (ZpLimits "_outgoing_high_water" "_outgoing_low_water" 512) (fun a => zpLimits "_outgoing_low_water" "_outgoing_high_water" 512 a) := refutedBy (zpLimits_iff (hi := "_outgoing_high_water") (lo := "_outgoing_low_water") (kb := 512)) (me1, none, none) (zsW zsFree)
theorem zpLimits_wrong3 : ¬Law (ZpLimits "_outgoing_high_water" "_outgoing_low_water" 512) (fun a => zpLimits "_outgoing_high_water" "_outgoing_low_water" 512 (a.1, a.2.1, none)) := refutedBy (zpLimits_iff (hi := "_outgoing_high_water") (lo := "_outgoing_low_water") (kb := 512)) (me1, some (V.int 9), some (V.int 1)) (zsW zsFree)
theorem zpLimits_wrong4 : ¬Law (ZpLimits "_outgoing_high_water" "_outgoing_low_water" 512) (fun a => passL "ValueError" (zpLimits "_outgoing_high_water" "_outgoing_low_water" 512 a)) := refutedBy (zpLimits_iff (hi := "_outgoing_high_water") (lo := "_outgoing_low_water") (kb := 512)) (me1, some (V.int 1), some (V.int 9)) (zsW zsFree)
theorem zpLimits_wrong5 : ¬Law (ZpLimits "_outgoing_high_water" "_outgoing_low_water" 512) (fun a => ns "_outgoing_low_water" (zpLimits "_outgoing_high_water" "_outgoing_low_water" 512 a)) := refutedBy (zpLimits_iff (hi := "_outgoing_high_water") (lo := "_outgoing_low_water") (kb := 512)) (me1, none, none) (zsW zsFree)
theorem zpLimits_wrong6 : ¬Law (ZpLimits "_incoming_high_water" "_incoming_low_water" 256) (fun a => zpLimits "_incoming_high_water" "_incoming_low_water" 512 a) := refutedBy (zpLimits_iff (hi := "_incoming_high_water") (lo := "_incoming_low_water") (kb := 256)) (me1, none, none) (zsW zsFree)
theorem zpLimits_wrong7 : ¬Law (ZpLimits "_incoming_high_water" "_incoming_low_water" 256) (fun a => zpLimits "_outgoing_high_water" "_outgoing_low_water" 256 a) := refutedBy (zpLimits_iff (hi := "_incoming_high_water") (lo := "_incoming_low_water") (kb := 256)) (me1, none, none) (zsW zsFree)
theorem zpLimits_wrong8 : ¬Law (ZpLimits "_incoming_high_water" "_incoming_low_water" 256) (fun a => ns "_incoming_high_water" (zpLimits "_incoming_high_water" "_incoming_low_water" 256 a)) := refutedBy (zpLimits_iff (hi := "_incoming_high_water") (lo := "_incoming_low_water") (kb := 256)) (me1, none, none) (zsW zsFree)
theorem zpPauseApp_wrong1 : ¬Law ZpPauseApp (fun a => return .none) := refutedBy zpPauseApp_iff me1 (zsW zsWrap)
theorem zpPauseApp_wrong2 : ¬Law ZpPauseApp (fun a => sets a "_app_reading_paused" (.bool false) >>= fun _ => return .none) := refutedBy zpPauseApp_iff me1 (zsW zsWrap)
theorem zpPauseApp_wrong3 : ¬Law ZpPauseApp (fun a => zpPauseApp a >>= fun _ => me a "_process_outgoing") := refutedBy zpPauseApp_iff me1 (zsW zsWrap)
theorem zpPauseApp_wrong4 : ¬Law ZpPauseApp (fun a => sets a "_ssl_reading_paused" (.bool true) >>= fun _ => return .none) := refutedBy zpPauseApp_iff me1 (zsW zsWrap)
/-- What has come is not read. -/
theorem zpResumeApp_wrong1 : ¬Law ZpResumeApp (fun a => sk "call_soon" (zpResumeApp a)) := refutedBy zpResumeApp_iff me1 (zsStopped zsWrap)
theorem zpResumeApp_wrong2 : ¬Law ZpResumeApp (fun a => ns "_app_reading_paused" (zpResumeApp a)) := refutedBy zpResumeApp_iff me1 (zsStopped zsWrap)
theorem zpResumeApp_wrong3 : ¬Law ZpResumeApp (fun a => do let _ ← (zpResumeApp a); me a "_do_read") := refutedBy zpResumeApp_iff me1 (zsStopped zsWrap)
theorem zpResumeApp_wrong4 : ¬Law ZpResumeApp (fun a => seeA "_app_reading_paused" yes (zpResumeApp a)) := refutedBy zpResumeApp_iff me1 (zsW zsWrap)
/-- Each state is taken for WRAPPED. -/
theorem zpResumed_wrong1 : ¬Law ZpResumed (fun a => me a "_do_read" >>= fun _ => return .none) := refutedBy zpResumed_iff me1 (zsW zsFlush)
theorem zpResumed_wrong2 : ¬Law ZpResumed (fun a => me a "_do_read" >>= fun _ => return .none) := refutedBy zpResumed_iff me1 (zsW zsFree)
theorem zpResumed_wrong3 : ¬Law ZpResumed (fun a => sk "_do_flush" (zpResumed a)) := refutedBy zpResumed_iff me1 (zsW zsFlush)
theorem zpResumed_wrong4 : ¬Law ZpResumed (fun a => sk "_do_shutdown" (zpResumed a)) := refutedBy zpResumed_iff me1 (zsW zsShut)
theorem zpResumed_wrong5 : ¬Law ZpResumed (fun a => andV (.bool true) (zpResumed a)) := refutedBy zpResumed_iff me1 (zsW zsFlush)
theorem zpAppFlow_wrong1 : ¬Law ZpAppFlow (fun a => ns "_app_writing_paused" (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)])])
/-- The limit itself does not count. -/
theorem zpAppFlow_wrong2 : ¬Law ZpAppFlow (fun a => return .none) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)])])
theorem zpAppFlow_wrong3 : ¬Law ZpAppFlow (fun a => passL "ValueError" (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)]), ("pause_writing", [oops "ValueError"]), ("call_exception_handler", [oops "ValueError"])])
theorem zpAppFlow_wrong4 : ¬Law ZpAppFlow (fun a => argM "call_exception_handler" (fun _ => []) (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)]), ("pause_writing", [oops "ValueError"])])
theorem zpAppFlow_wrong5 : ¬Law ZpAppFlow (fun a => nk "call_exception_handler" (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)]), ("pause_writing", [oops "ValueError"])])
theorem zpAppFlow_wrong6 : ¬Law ZpAppFlow (fun a => passL "KeyboardInterrupt" (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)]), ("pause_writing", [brk])])
theorem zpAppFlow_wrong7 : ¬Law ZpAppFlow (fun a => seeA "_app_writing_paused" no (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 100)])] [("_app_writing_paused", yes)])
theorem zpAppFlow_wrong8 : ¬Law ZpAppFlow (fun a => sk "resume_writing" (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 25)])] [("_app_writing_paused", yes)])
theorem zpAppFlow_wrong9 : ¬Law ZpAppFlow (fun a => seeA "_outgoing_low_water" (.ok (.int 24)) (zpAppFlow a)) := refutedBy zpAppFlow_iff me1 (zsW zsWrap [("_get_write_buffer_size", [.ok (.int 25)])] [("_app_writing_paused", yes)])
theorem zpWireFlow_wrong1 : ¬Law ZpWireFlow (fun a => return .none) := refutedBy zpWireFlow_iff me1 (zsW zsWrap [("_get_read_buffer_size", [.ok (.int 50)])])
theorem zpWireFlow_wrong2 : ¬Law ZpWireFlow (fun a => ns "_ssl_reading_paused" (zpWireFlow a)) := refutedBy zpWireFlow_iff me1 (zsW zsWrap [("_get_read_buffer_size", [.ok (.int 50)])])
theorem zpWireFlow_wrong3 : ¬Law ZpWireFlow (fun a => sk "pause_reading" (zpWireFlow a)) := refutedBy zpWireFlow_iff me1 (zsW zsWrap [("_get_read_buffer_size", [.ok (.int 50)])])
theorem zpWireFlow_wrong4 : ¬Law ZpWireFlow (fun a => sk "resume_reading" (zpWireFlow a)) := refutedBy zpWireFlow_iff me1 (zsW zsWrap [("_get_read_buffer_size", [.ok (.int 12)])] [("_ssl_reading_paused", yes)])
theorem zpWireFlow_wrong5 : ¬Law ZpWireFlow (fun a => seeA "_ssl_reading_paused" no (zpWireFlow a)) := refutedBy zpWireFlow_iff me1 (zsW zsWrap [("_get_read_buffer_size", [.ok (.int 50)])] [("_ssl_reading_paused", yes)])
theorem zpPauseWire_wrong1 : ¬Law ZpPauseWire (fun a => ns "_ssl_writing_paused" (zpPauseWire a)) := refutedBy zpPauseWire_iff me1 (zsW zsWrap)
/-- It may be paused twice. -/
theorem zpPauseWire_wrong2 : ¬Law ZpPauseWire (fun a => seeA "_ssl_writing_paused" no (zpPauseWire a)) := refutedBy zpPauseWire_iff me1 (zsW zsWrap [] [("_ssl_writing_paused", yes)])
theorem zpPauseWire_wrong3 : ¬Law ZpPauseWire (fun a => passL "AssertionError" (zpPauseWire a)) := refutedBy zpPauseWire_iff me1 (zsW zsWrap [] [("_ssl_writing_paused", yes)])
theorem zpResumeWire_wrong1 : ¬Law ZpResumeWire (fun a => ns "_ssl_writing_paused" (zpResumeWire a)) := refutedBy zpResumeWire_iff me1 (zsW zsWrap [] [("_ssl_writing_paused", yes)])
/-- What waits is not written. -/
theorem zpResumeWire_wrong2 : ¬Law ZpResumeWire (fun a => sk "_process_outgoing" (zpResumeWire a)) := refutedBy zpResumeWire_iff me1 (zsW zsWrap [] [("_ssl_writing_paused", yes)])
theorem zpResumeWire_wrong3 : ¬Law ZpResumeWire (fun a => passL "AssertionError" (zpResumeWire a)) := refutedBy zpResumeWire_iff me1 (zsW zsWrap)
theorem zpResumeWire_wrong4 : ¬Law ZpResumeWire (fun a => seeA "_ssl_writing_paused" yes (zpResumeWire a)) := refutedBy zpResumeWire_iff me1 (zsW zsWrap)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
