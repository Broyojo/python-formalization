import PyLean.TextLibs.Aio.SslWrap
import PyLean.TextLibs.Aio.WrongUnixSig

/-! Lib/asyncio/sslproto.py, the functions of the module and _SSLProtocolTransport: wrong functions that the laws of Aio/SslWrap.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _ssl_protocol is the object 80, whose methods give what they are asked for; the transport is open. -/
def ztW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := usW (ms ++ [("_get_extra_info", [o 81]), ("_is_transport_closing", [o 82]), ("_get_write_buffer_size", [.ok (.int 7)]), ("_get_read_buffer_size", [.ok (.int 8)])])
  (x ++ [("_ssl_protocol", o 80), ("_closed", no), ("_app_reading_paused", no), ("_app_protocol", o 83), ("_app_writing_paused", o 84), ("_outgoing_high_water", .ok (.int 100)), ("_outgoing_low_water", .ok (.int 25)), ("_incoming_high_water", .ok (.int 50)), ("_incoming_low_water", .ok (.int 12)), ("_write_buffer_size", .ok (.int 3))])
  (fs ++ [("ssl.create_default_context", [o 85]), ("isinstance", [yes])])
theorem ztContext_wrong1 : ¬Law ZtContext (fun a => ns "check_hostname" (ztContext a)) := refutedBy ztContext_iff (V.bool false, V.none) ztW
theorem ztContext_wrong2 : ¬Law ZtContext (fun a => setTo "check_hostname" (.bool true) (ztContext a)) := refutedBy ztContext_iff (V.bool false, V.none) ztW
/-- The name of the server is not checked when it is given. -/
theorem ztContext_wrong3 : ¬Law ZtContext (fun a => do let c ← (ztContext a); let _ ← sets c "check_hostname" (.bool false); return c) := refutedBy ztContext_iff (V.bool false, st "h") ztW
/-- A server gets the context of a client. -/
theorem ztContext_wrong4 : ¬Law ZtContext (fun a => ztContext (.bool false, a.2)) := refutedBy ztContext_iff (V.bool true, V.none) ztW
theorem ztContext_wrong5 : ¬Law ZtContext (fun a => andV .none (ztContext a)) := refutedBy ztContext_iff (V.bool false, V.none) ztW
/-- The limit is counted in bytes. -/
theorem ztFlow_wrong1 : ¬Law ZtFlow (fun a => ztFlow { a with kb := a.kb / 1024 }) := refutedBy ztFlow_iff ⟨.none, .none, 512⟩ ztW
theorem ztFlow_wrong2 : ¬Law ZtFlow (fun a => ztFlow { a with low := .int 0 }) := refutedBy ztFlow_iff ⟨.none, .none, 512⟩ ztW
theorem ztFlow_wrong3 : ¬Law ZtFlow (fun a => ztFlow { a with low := .none }) := refutedBy ztFlow_iff ⟨.int 100, .int 30, 512⟩ ztW
theorem ztFlow_wrong4 : ¬Law ZtFlow (fun a => ztFlow { a with high := .none }) := refutedBy ztFlow_iff ⟨.int 100, .int 30, 512⟩ ztW
/-- A low limit above the high one is let through. -/
theorem ztFlow_wrong5 : ¬Law ZtFlow (fun a => do match ← tryL (ztFlow a) ["ValueError"] with | .inl _ => return V.list [a.high, a.low] | .inr v => return v) := refutedBy ztFlow_iff ⟨.int 10, .int 30, 512⟩ ztW
theorem ztFlow_wrong6 : ¬Law ZtFlow (fun a => do match ← tryL (ztFlow a) ["ValueError"] with | .inl _ => return V.list [a.high, .int 0] | .inr v => return v) := refutedBy ztFlow_iff ⟨.int 10, .int (-1), 512⟩ ztW
/-- low comes first. -/
theorem ztFlow_wrong7 : ¬Law ZtFlow (fun a => do let v ← (ztFlow a); return V.list (v.members.getD []).reverse) := refutedBy ztFlow_iff ⟨.none, .none, 512⟩ ztW
theorem ztFlow_wrong8 : ¬Law ZtFlow (fun a => if a.high = .none then ztFlow { a with low := .none } else (ztFlow a)) := refutedBy ztFlow_iff ⟨.none, .int 30, 512⟩ ztW
theorem ztInit_wrong1 : ¬Law ZtInit (fun a => ns "_loop" (ztInit a)) := refutedBy ztInit_iff (me1, V.obj 20, V.obj 80) ztW
theorem ztInit_wrong2 : ¬Law ZtInit (fun a => ns "_closed" (ztInit a)) := refutedBy ztInit_iff (me1, V.obj 20, V.obj 80) ztW
theorem ztInit_wrong3 : ¬Law ZtInit (fun a => setTo "_closed" (.bool true) (ztInit a)) := refutedBy ztInit_iff (me1, V.obj 20, V.obj 80) ztW
theorem ztInit_wrong4 : ¬Law ZtInit (fun a => ztInit (a.1, a.2.2, a.2.1)) := refutedBy ztInit_iff (me1, V.obj 20, V.obj 80) ztW
/-! ### One method of the protocol -/
/-- The default is dropped. -/
theorem ztExtra_wrong1 : ¬Law ZtExtra (fun a => ztExtra (a.1, a.2.1, none)) := refutedBy ztExtra_iff (me1, st "peername", some (V.int 5)) ztW
theorem ztExtra_wrong2 : ¬Law ZtExtra (fun a => ztExtra (a.1, a.2.1, some (.bool false))) := refutedBy ztExtra_iff (me1, st "peername", none) ztW
theorem ztExtra_wrong3 : ¬Law ZtExtra (fun a => andV .none (ztExtra a)) := refutedBy ztExtra_iff (me1, st "peername", some (V.int 5)) ztW
theorem ztExtra_wrong4 : ¬Law ZtExtra (fun a => asA "_ssl_protocol" "_loop" (ztExtra a)) := refutedBy ztExtra_iff (me1, st "peername", some (V.int 5)) ztW
theorem ztSetProto_wrong1 : ¬Law ZtSetProto (fun a => sk "_set_app_protocol" (ztSetProto a)) := refutedBy ztSetProto_iff (me1, V.obj 20) ztW
theorem ztSetProto_wrong2 : ¬Law ZtSetProto (fun a => argM "_set_app_protocol" (fun _ => []) (ztSetProto a)) := refutedBy ztSetProto_iff (me1, V.obj 20) ztW
theorem ztSetProto_wrong3 : ¬Law ZtSetProto (fun a => andV (.obj 20) (ztSetProto a)) := refutedBy ztSetProto_iff (me1, V.obj 20) ztW
theorem ztField_wrong1 : ¬Law (ZtField "_app_protocol") (fun a => andV .none (ztField "_app_protocol" a)) := refutedBy (ztField_iff (n := "_app_protocol")) me1 ztW
theorem ztField_wrong2 : ¬Law (ZtField "_app_protocol") (fun a => ztField "_app_writing_paused" a) := refutedBy (ztField_iff (n := "_app_protocol")) me1 ztW
/-- The transport holds the protocol itself. -/
theorem ztField_wrong3 : ¬Law (ZtField "_app_protocol") (fun a => rd a "_protocol") := refutedBy (ztField_iff (n := "_app_protocol")) me1 ztW
theorem ztField_wrong4 : ¬Law (ZtField "_app_writing_paused") (fun a => ztField "_app_protocol" a) := refutedBy (ztField_iff (n := "_app_writing_paused")) me1 ztW
/-- A bool is made of it. -/
theorem ztField_wrong5 : ¬Law (ZtField "_app_writing_paused") (fun a => do let b ← lift (truthM (← (ztField "_app_writing_paused" a))); return .bool b) := refutedBy (ztField_iff (n := "_app_writing_paused")) me1 ztW
theorem ztField_wrong6 : ¬Law (ZtField "_app_writing_paused") (fun a => ztField "_app_reading_paused" a) := refutedBy (ztField_iff (n := "_app_writing_paused")) me1 ztW
/-- The transport below is not asked. -/
theorem ztClosing_wrong1 : ¬Law ZtClosing (fun a => rd a "_closed") := refutedBy ztClosing_iff me1 ztW
theorem ztClosing_wrong2 : ¬Law ZtClosing (fun a => do let b ← lift (truthM (← (ztClosing a))); return .bool b) := refutedBy ztClosing_iff me1 ztW
theorem ztClosing_wrong3 : ¬Law ZtClosing (fun a => ztAsk "_is_transport_closing" a []) := refutedBy ztClosing_iff me1 (ztW [] [("_closed", yes)])
theorem ztClosing_wrong4 : ¬Law ZtClosing (fun a => andV (.bool false) (ztClosing a)) := refutedBy ztClosing_iff me1 ztW
theorem ztClose_wrong1 : ¬Law ZtClose (fun a => sk "_start_shutdown" (ztClose a)) := refutedBy ztClose_iff me1 ztW
theorem ztClose_wrong2 : ¬Law ZtClose (fun a => ns "_closed" (ztClose a)) := refutedBy ztClose_iff me1 ztW
/-- The shutdown starts a second time. -/
theorem ztClose_wrong3 : ¬Law ZtClose (fun a => do let _ ← sets a "_closed" (.bool true); ztTell "_start_shutdown" a []) := refutedBy ztClose_iff me1 (ztW [] [("_closed", yes)])
theorem ztClose_wrong4 : ¬Law ZtClose (fun a => ns "_ssl_protocol" (ztClose a)) := refutedBy ztClose_iff me1 (ztW [] [("_closed", yes)])
theorem ztDel_wrong1 : ¬Law ZtDel (fun a => sk "warnings.warn" (ztDel a)) := refutedBy ztDel_iff (me1, none) ztW
/-- A UserWarning -/
theorem ztDel_wrong2 : ¬Law ZtDel (fun a => argF "warnings.warn" (fun l => l.take 1) (ztDel a)) := refutedBy ztDel_iff (me1, none) ztW
theorem ztDel_wrong3 : ¬Law ZtDel (fun a => argF "warnings.warn" (fun l => st "unclosed transport" :: l.drop 1) (ztDel a)) := refutedBy ztDel_iff (me1, none) ztW
theorem ztDel_wrong4 : ¬Law ZtDel (fun a => ns "_closed" (ztDel a)) := refutedBy ztDel_iff (me1, none) ztW
theorem ztDel_wrong5 : ¬Law ZtDel (fun a => ztDel (a.1, none)) := refutedBy ztDel_iff (me1, some (V.obj 20)) ztW
theorem ztDel_wrong6 : ¬Law ZtDel (fun a => hear "bool" no (ztDel a)) := refutedBy ztDel_iff (me1, none) (ztW [] [("_closed", o 20)])
theorem ztReading_wrong1 : ¬Law ZtReading (fun a => do let p ← rd a "_ssl_protocol"; rd p "_app_reading_paused") := refutedBy ztReading_iff me1 ztW
theorem ztReading_wrong2 : ¬Law ZtReading (fun a => return .bool true) := refutedBy ztReading_iff me1 (ztW [] [("_app_reading_paused", yes)])
theorem ztReading_wrong3 : ¬Law ZtReading (fun a => andV .none (ztReading a)) := refutedBy ztReading_iff me1 ztW
theorem ztPause_wrong1 : ¬Law ZtPause (fun a => ztResume a) := refutedBy ztPause_iff me1 ztW
theorem ztPause_wrong2 : ¬Law ZtPause (fun a => sk "_pause_reading" (ztPause a)) := refutedBy ztPause_iff me1 ztW
theorem ztPause_wrong3 : ¬Law ZtPause (fun a => passL "RuntimeError" (ztPause a)) := refutedBy ztPause_iff me1 (ztW [("_pause_reading", [oops "RuntimeError"])])
theorem ztResume_wrong1 : ¬Law ZtResume (fun a => ztPause a) := refutedBy ztResume_iff me1 ztW
theorem ztResume_wrong2 : ¬Law ZtResume (fun a => sk "_resume_reading" (ztResume a)) := refutedBy ztResume_iff me1 ztW
theorem ztResume_wrong3 : ¬Law ZtResume (fun a => passL "RuntimeError" (ztResume a)) := refutedBy ztResume_iff me1 (ztW [("_resume_reading", [oops "RuntimeError"])])
/-- The protocol is not paused by the new limits. -/
theorem ztLimits_wrong1 : ¬Law (ZtLimits "_set_write_buffer_limits" "_control_app_writing") (fun a => sk "_control_app_writing" (ztLimits "_set_write_buffer_limits" "_control_app_writing" a)) := refutedBy (ztLimits_iff (n := "_set_write_buffer_limits") (m := "_control_app_writing")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong2 : ¬Law (ZtLimits "_set_write_buffer_limits" "_control_app_writing") (fun a => ztLimits "_set_write_buffer_limits" "_control_app_writing" (a.1, a.2.2, a.2.1)) := refutedBy (ztLimits_iff (n := "_set_write_buffer_limits") (m := "_control_app_writing")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong3 : ¬Law (ZtLimits "_set_write_buffer_limits" "_control_app_writing") (fun a => ztLimits "_set_write_buffer_limits" "_control_app_writing" (a.1, a.2.1, some (.int 0))) := refutedBy (ztLimits_iff (n := "_set_write_buffer_limits") (m := "_control_app_writing")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong4 : ¬Law (ZtLimits "_set_write_buffer_limits" "_control_app_writing") (fun a => ztLimits "_set_read_buffer_limits" "_control_ssl_reading" a) := refutedBy (ztLimits_iff (n := "_set_write_buffer_limits") (m := "_control_app_writing")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong5 : ¬Law (ZtLimits "_set_read_buffer_limits" "_control_ssl_reading") (fun a => sk "_control_ssl_reading" (ztLimits "_set_read_buffer_limits" "_control_ssl_reading" a)) := refutedBy (ztLimits_iff (n := "_set_read_buffer_limits") (m := "_control_ssl_reading")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong6 : ¬Law (ZtLimits "_set_read_buffer_limits" "_control_ssl_reading") (fun a => ztLimits "_set_read_buffer_limits" "_control_app_writing" a) := refutedBy (ztLimits_iff (n := "_set_read_buffer_limits") (m := "_control_ssl_reading")) (me1, some (V.int 9), none) ztW
theorem ztLimits_wrong7 : ¬Law (ZtLimits "_set_read_buffer_limits" "_control_ssl_reading") (fun a => ztLimits "_set_read_buffer_limits" "_control_ssl_reading" (a.1, none, none)) := refutedBy (ztLimits_iff (n := "_set_read_buffer_limits") (m := "_control_ssl_reading")) (me1, some (V.int 9), none) ztW
theorem ztPair_wrong1 : ¬Law (ZtPair "_outgoing_low_water" "_outgoing_high_water") (fun a => ztPair "_outgoing_high_water" "_outgoing_low_water" a) := refutedBy (ztPair_iff (n := "_outgoing_low_water") (m := "_outgoing_high_water")) me1 ztW
theorem ztPair_wrong2 : ¬Law (ZtPair "_outgoing_low_water" "_outgoing_high_water") (fun a => ztPair "_incoming_low_water" "_incoming_high_water" a) := refutedBy (ztPair_iff (n := "_outgoing_low_water") (m := "_outgoing_high_water")) me1 ztW
theorem ztPair_wrong3 : ¬Law (ZtPair "_outgoing_low_water" "_outgoing_high_water") (fun a => rd a "_outgoing_low_water") := refutedBy (ztPair_iff (n := "_outgoing_low_water") (m := "_outgoing_high_water")) me1 ztW
theorem ztPair_wrong4 : ¬Law (ZtPair "_incoming_low_water" "_incoming_high_water") (fun a => ztPair "_incoming_high_water" "_incoming_low_water" a) := refutedBy (ztPair_iff (n := "_incoming_low_water") (m := "_incoming_high_water")) me1 ztW
theorem ztPair_wrong5 : ¬Law (ZtPair "_incoming_low_water" "_incoming_high_water") (fun a => ztPair "_outgoing_low_water" "_outgoing_high_water" a) := refutedBy (ztPair_iff (n := "_incoming_low_water") (m := "_incoming_high_water")) me1 ztW
theorem ztPair_wrong6 : ¬Law (ZtPair "_incoming_low_water" "_incoming_high_water") (fun a => andV .none (ztPair "_incoming_low_water" "_incoming_high_water" a)) := refutedBy (ztPair_iff (n := "_incoming_low_water") (m := "_incoming_high_water")) me1 ztW
theorem ztSize_wrong1 : ¬Law (ZtSize "_get_write_buffer_size") (fun a => ztSize "_get_read_buffer_size" a) := refutedBy (ztSize_iff (n := "_get_write_buffer_size")) me1 ztW
theorem ztSize_wrong2 : ¬Law (ZtSize "_get_write_buffer_size") (fun a => andV (.int 0) (ztSize "_get_write_buffer_size" a)) := refutedBy (ztSize_iff (n := "_get_write_buffer_size")) me1 ztW
/-- What the MemoryBIO holds is not counted. -/
theorem ztSize_wrong3 : ¬Law (ZtSize "_get_write_buffer_size") (fun a => ztField "_write_buffer_size" a) := refutedBy (ztSize_iff (n := "_get_write_buffer_size")) me1 ztW
theorem ztSize_wrong4 : ¬Law (ZtSize "_get_read_buffer_size") (fun a => ztSize "_get_write_buffer_size" a) := refutedBy (ztSize_iff (n := "_get_read_buffer_size")) me1 ztW
theorem ztSize_wrong5 : ¬Law (ZtSize "_get_read_buffer_size") (fun a => andV (.int 0) (ztSize "_get_read_buffer_size" a)) := refutedBy (ztSize_iff (n := "_get_read_buffer_size")) me1 ztW
theorem ztSize_wrong6 : ¬Law (ZtSize "_get_read_buffer_size") (fun a => return .int 8) := refutedBy (ztSize_iff (n := "_get_read_buffer_size")) me1 (ztW [("_get_read_buffer_size", [oops "RuntimeError"])])
/-- The bytes are taken for a list of pieces. -/
theorem ztWrite_wrong1 : ¬Law ZtWrite (fun a => ztTell "_write_appdata" a.self [a.data]) := refutedBy ztWrite_iff (⟨me1, bytesV (cs "ab"), cs "C"⟩ : ZtDataBy) ztW
theorem ztWrite_wrong2 : ¬Law ZtWrite (fun a => andV (.int 2) (ztWrite a)) := refutedBy ztWrite_iff (⟨me1, bytesV (cs "ab"), cs "C"⟩ : ZtDataBy) ztW
/-- An empty piece goes on. -/
theorem ztWrite_wrong3 : ¬Law ZtWrite (fun a => do let _ ← askF "isinstance" [a.data, bytesLike] []; ztTell "_write_appdata" a.self [V.list [a.data]]) := refutedBy ztWrite_iff (⟨me1, bytesV [], cs "C"⟩ : ZtDataBy) ztW
theorem ztWrite_wrong4 : ¬Law ZtWrite (fun a => ztWrite { a with kind := cs "D" }) := refutedBy ztWrite_iff (⟨me1, .obj 20, cs "C"⟩ : ZtDataBy) (ztW [] [] [("isinstance", [no])])
theorem ztWrite_wrong5 : ¬Law ZtWrite (fun a => passL "TypeError" (ztWrite a)) := refutedBy ztWrite_iff (⟨me1, st "ab", cs "C"⟩ : ZtDataBy) (ztW [] [] [("isinstance", [no])])
theorem ztLines_wrong1 : ¬Law ZtLines (fun a => ztTell "_write_appdata" a.1 [V.list [a.2]]) := refutedBy ztLines_iff (me1, V.list [bytesV (cs "a"), bytesV (cs "b")]) ztW
theorem ztLines_wrong2 : ¬Law ZtLines (fun a => argM "_write_appdata" (fun _ => []) (ztLines a)) := refutedBy ztLines_iff (me1, V.list [bytesV (cs "a"), bytesV (cs "b")]) ztW
theorem ztLines_wrong3 : ¬Law ZtLines (fun a => sk "_write_appdata" (ztLines a)) := refutedBy ztLines_iff (me1, V.list [bytesV (cs "a"), bytesV (cs "b")]) ztW
/-! ### The constant bodies -/
theorem ztEof_wrong1 : ¬Law ZtEof (fun a => return .none) := refutedBy ztEof_iff me1 ztW
theorem ztEof_wrong2 : ¬Law ZtEof (fun a => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "x"))) := refutedBy ztEof_iff me1 ztW
theorem ztEof_wrong3 : ¬Law ZtEof (fun a => ztTell "_start_shutdown" a []) := refutedBy ztEof_iff me1 ztW
theorem ztCanEof_wrong1 : ¬Law ZtCanEof (fun a => return .bool true) := refutedBy ztCanEof_iff me1 ztW
theorem ztCanEof_wrong2 : ¬Law ZtCanEof (fun a => return .none) := refutedBy ztCanEof_iff me1 ztW
theorem ztCanEof_wrong3 : ¬Law ZtCanEof (fun a => fail notImplX) := refutedBy ztCanEof_iff me1 ztW
theorem ztAbort_wrong1 : ¬Law ZtAbort (fun a => argM "_force_close" (fun _ => [oseV]) (ztAbort a)) := refutedBy ztAbort_iff me1 ztW
/-- A subclass with a _force_close() of its own is not asked. -/
theorem ztAbort_wrong2 : ¬Law ZtAbort (fun a => ztForce (a, .none)) := refutedBy ztAbort_iff me1 ztW
theorem ztAbort_wrong3 : ¬Law ZtAbort (fun a => sk "_force_close" (ztAbort a)) := refutedBy ztAbort_iff me1 ztW
theorem ztForce_wrong1 : ¬Law ZtForce (fun a => ns "_closed" (ztForce a)) := refutedBy ztForce_iff (me1, V.obj 20) ztW
/-- The exception is dropped. -/
theorem ztForce_wrong2 : ¬Law ZtForce (fun a => argM "_abort" (fun _ => [.none]) (ztForce a)) := refutedBy ztForce_iff (me1, V.obj 20) ztW
theorem ztForce_wrong3 : ¬Law ZtForce (fun a => sk "_abort" (ztForce a)) := refutedBy ztForce_iff (me1, V.obj 20) ztW
/-- After a second close() there is no protocol left. -/
theorem ztForce_wrong4 : ¬Law ZtForce (fun a => do let _ ← sets a.1 "_closed" (.bool true); ztTell "_abort" a.1 [a.2]) := refutedBy ztForce_iff (me1, V.obj 20) (ztW [] [("_ssl_protocol", nn)])
theorem ztBacklog_wrong1 : ¬Law ZtBacklog (fun a => ns "_write_buffer_size" (ztBacklog a)) := refutedBy ztBacklog_iff (me1, bytesV (cs "ab")) ztW
theorem ztBacklog_wrong2 : ¬Law ZtBacklog (fun a => setTo "_write_buffer_size" (.int 2) (ztBacklog a)) := refutedBy ztBacklog_iff (me1, bytesV (cs "ab")) ztW
theorem ztBacklog_wrong3 : ¬Law ZtBacklog (fun a => sk "append" (ztBacklog a)) := refutedBy ztBacklog_iff (me1, bytesV (cs "ab")) ztW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
