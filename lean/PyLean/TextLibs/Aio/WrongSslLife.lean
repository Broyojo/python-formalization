import PyLean.TextLibs.Aio.SslLife
import PyLean.TextLibs.Aio.WrongSslState

/-! Lib/asyncio/sslproto.py, the connection, the handshake, the shutdown and the two flows of SSLProtocol: wrong functions that the laws of Aio/SslLife.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def againA : A := oops "SSLWantReadError" ["SSLError", "OSError"]
def sslA : A := oops "SSLError" ["OSError"]
def sslE : X := builtinX "SSLError" ["OSError"] (cs "x")
def certE : X := builtinX "SSLCertVerificationError" ["SSLError", "OSError", "ValueError"] (cs "x")
/-- The protocol is in the state v; the loop is the object 99, in debug mode no; the SSLObject is 90, the two handles are 86 and 87. -/
def zlW (v : V) (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := zsW v (ms ++ [("get_debug", [no]), ("time", [.ok (.int 7)]), ("call_later", [o 86]), ("read", [.ok (bytesV (cs "ab")), .ok (bytesV (cs "c")), againA]), ("write", [.ok (.int 1), .ok (.int 2)]), ("getpeercert", [o 71]), ("cipher", [o 72]), ("compression", [nn]), ("eof_received", [nn]), ("_get_app_transport", [o 96])])
  (x ++ [("_eof_received", no), ("_conn_lost", .ok (.int 0)), ("_write_backlog", o 89), ("_sslobj", o 90), ("_shutdown_timeout_handle", o 86), ("_handshake_timeout_handle", o 87), ("_handshake_start_time", .ok (.int 5)), ("_ssl_handshake_timeout", .ok (.int 60)), ("_ssl_shutdown_timeout", .ok (.int 30)), ("_app_protocol_is_buffer", no)]) fs
/-- In debug mode -/
def zlD (v : V) (ms : List (String × List A) := []) (x : List (String × A) := []) : World := zlW v (("get_debug", [yes]) :: ms) x
theorem zcMade_wrong1 : ¬Law ZcMade (fun a => ns "_transport" (zcMade a)) := refutedBy zcMade_iff (me1, V.obj 97) (zlW zsFree)
theorem zcMade_wrong2 : ¬Law ZcMade (fun a => sk "_start_handshake" (zcMade a)) := refutedBy zcMade_iff (me1, V.obj 97) (zlW zsFree)
/-- The handshake starts without a transport. -/
theorem zcMade_wrong3 : ¬Law ZcMade (fun a => do let _ ← me a.1 "_start_handshake"; sets a.1 "_transport" a.2) := refutedBy zcMade_iff (me1, V.obj 97) (zlW zsFree)
/-- Data that waits is kept. -/
theorem zcLost_wrong1 : ¬Law ZcLost (fun a => sk "clear" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong2 : ¬Law ZcLost (fun a => ns "_conn_lost" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong3 : ¬Law ZcLost (fun a => ns "_closed" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong4 : ¬Law ZcLost (fun a => sk "call_soon" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
/-- After eof_received() the protocol is not told. -/
theorem zcLost_wrong5 : ¬Law ZcLost (fun a => sk "call_soon" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap [] [("_app_state", .ok zaEof)])
/-- The protocol is told although the handshake is not complete. -/
theorem zcLost_wrong6 : ¬Law ZcLost (fun a => seeA "_state" (.ok zsWrap) (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsShake)
/-- It is told twice. -/
theorem zcLost_wrong7 : ¬Law ZcLost (fun a => seeA "_app_state" (.ok zaMade) (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap [] [("_app_state", .ok zaLost)])
theorem zcLost_wrong8 : ¬Law ZcLost (fun a => ns "_app_state" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong9 : ¬Law ZcLost (fun a => ns "_app_protocol" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong10 : ¬Law ZcLost (fun a => argM "call_soon" (fun l => l.take 1) (zcLost a)) := refutedBy zcLost_iff (me1, oseV) (zlW zsWrap)
theorem zcLost_wrong11 : ¬Law ZcLost (fun a => sk "_wakeup_waiter" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong12 : ¬Law ZcLost (fun a => sk "_set_state" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcLost_wrong13 : ¬Law ZcLost (fun a => ns "_shutdown_timeout_handle" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
/-- The timeouts go on. -/
theorem zcLost_wrong14 : ¬Law ZcLost (fun a => sk "cancel" (zcLost a)) := refutedBy zcLost_iff (me1, V.none) (zlW zsWrap)
theorem zcUpdated_wrong1 : ¬Law ZcUpdated (fun a => sk "[]" (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsWrap)
/-- The bytes behind the new ones -/
theorem zcUpdated_wrong2 : ¬Law ZcUpdated (fun a => argF "[]" (fun l => [l.headD .none, restOf (.int 3)]) (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsWrap)
theorem zcUpdated_wrong3 : ¬Law ZcUpdated (fun a => sk "_do_read" (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsWrap)
theorem zcUpdated_wrong4 : ¬Law ZcUpdated (fun a => me a.1 "_do_handshake" >>= fun _ => return .none) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsShake)
theorem zcUpdated_wrong5 : ¬Law ZcUpdated (fun a => sk "_do_flush" (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsFlush)
theorem zcUpdated_wrong6 : ¬Law ZcUpdated (fun a => sk "_do_shutdown" (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsShut)
theorem zcUpdated_wrong7 : ¬Law ZcUpdated (fun a => seeA "_state" (.ok zsWrap) (zcUpdated a)) := refutedBy zcUpdated_iff (me1, V.int 3) (zlW zsFree)
theorem zcGotEof_wrong1 : ¬Law ZcGotEof (fun a => ns "_eof_received" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap)
/-- The transport stays open. -/
theorem zcGotEof_wrong2 : ¬Law ZcGotEof (fun a => andV (.bool true) (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap)
theorem zcGotEof_wrong3 : ¬Law ZcGotEof (fun a => seeA "_app_reading_paused" no (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap [] [("_app_reading_paused", yes)])
theorem zcGotEof_wrong4 : ¬Law ZcGotEof (fun a => sk "_do_flush" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap)
/-- The handshake counts as complete. -/
theorem zcGotEof_wrong5 : ¬Law ZcGotEof (fun a => argM "_on_handshake_complete" (fun _ => [.none]) (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsShake)
/-- What waits is not written. -/
theorem zcGotEof_wrong6 : ¬Law ZcGotEof (fun a => sk "_do_write" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsFlush)
theorem zcGotEof_wrong7 : ¬Law ZcGotEof (fun a => sk "_set_state" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsFlush)
theorem zcGotEof_wrong8 : ¬Law ZcGotEof (fun a => sk "_do_shutdown" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsShut)
theorem zcGotEof_wrong9 : ¬Law ZcGotEof (fun a => sk "close" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap [("_do_flush", [oops "RuntimeError"])])
theorem zcGotEof_wrong10 : ¬Law ZcGotEof (fun a => passL "RuntimeError" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlW zsWrap [("_do_flush", [oops "RuntimeError"])])
theorem zcGotEof_wrong11 : ¬Law ZcGotEof (fun a => do match ← tryL (zcGotEof a) ["KeyboardInterrupt"] with | .inl e => do let t ← rd a "_transport"; let _ ← me t "close" [] (handling e); fail e | .inr v => return v) := refutedBy zcGotEof_iff me1 (zlW zsWrap [("_do_flush", [brk])])
theorem zcGotEof_wrong12 : ¬Law ZcGotEof (fun a => sk "logger.debug" (zcGotEof a)) := refutedBy zcGotEof_iff me1 (zlD zsWrap)
/-! ### The handshake -/
/-- No timeout -/
theorem zhStart_wrong1 : ¬Law ZhStart (fun a => sk "call_later" (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong2 : ¬Law ZhStart (fun a => seeA "_ssl_handshake_timeout" (.ok (.int 30)) (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong3 : ¬Law ZhStart (fun a => seeA "_check_handshake_timeout" (.ok (.obj 5)) (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong4 : ¬Law ZhStart (fun a => ns "_handshake_timeout_handle" (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong5 : ¬Law ZhStart (fun a => sk "_set_state" (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong6 : ¬Law ZhStart (fun a => sk "_do_handshake" (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong7 : ¬Law ZhStart (fun a => setTo "_handshake_start_time" (.int 7) (zhStart a)) := refutedBy zhStart_iff me1 (zlW zsFree)
theorem zhStart_wrong8 : ¬Law ZhStart (fun a => ns "_handshake_start_time" (zhStart a)) := refutedBy zhStart_iff me1 (zlD zsFree)
theorem zhStart_wrong9 : ¬Law ZhStart (fun a => sk "logger.debug" (zhStart a)) := refutedBy zhStart_iff me1 (zlD zsFree)
/-- A connection that is in use is aborted. -/
theorem zhLate_wrong1 : ¬Law ZhLate (fun a => seeA "_state" (.ok zsShake) (zhLate a)) := refutedBy zhLate_iff me1 (zlW zsWrap)
theorem zhLate_wrong2 : ¬Law ZhLate (fun a => sk "_fatal_error" (zhLate a)) := refutedBy zhLate_iff me1 (zlW zsShake)
theorem zhLate_wrong3 : ¬Law ZhLate (fun a => argM "_fatal_error" (fun _ => [excObj (builtinX "TimeoutError" ["OSError"] [])]) (zhLate a)) := refutedBy zhLate_iff me1 (zlW zsShake)
theorem zhLate_wrong4 : ¬Law ZhLate (fun a => argM "_fatal_error" (fun _ => [excObj (builtinX "ConnectionAbortedError" ["ConnectionError", "OSError"] (cs "SSL handshake is taking longer than 60.0 seconds: aborting the connection"))]) (zhLate a)) := refutedBy zhLate_iff me1 (zlW zsShake)
theorem zhDo_wrong1 : ¬Law ZhDo (fun a => sk "_on_handshake_complete" (zhDo a)) := refutedBy zhDo_iff me1 (zlW zsShake)
/-- The first message is never sent. -/
theorem zhDo_wrong2 : ¬Law ZhDo (fun a => sk "_process_outgoing" (zhDo a)) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [againA])])
/-- Each error of ssl waits for more bytes. -/
theorem zhDo_wrong3 : ¬Law ZhDo (fun a => do match ← tryL (do let q ← rd a "_sslobj"; me q "do_handshake") ["SSLError"] with | .inl e => (do let _ ← me a "_process_outgoing" [] (handling e); return V.none) | .inr _ => (do let _ ← me a "_on_handshake_complete" [.none]; return V.none)) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [sslA])])
/-- A failure counts as success. -/
theorem zhDo_wrong4 : ¬Law ZhDo (fun a => argM "_on_handshake_complete" (fun _ => [.none]) (zhDo a)) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [sslA])])
theorem zhDo_wrong5 : ¬Law ZhDo (fun a => nk "_on_handshake_complete" (zhDo a)) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [sslA])])
theorem zhDo_wrong6 : ¬Law ZhDo (fun a => passL "ValueError" (zhDo a)) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [oops "ValueError"])])
theorem zhDo_wrong7 : ¬Law ZhDo (fun a => do match ← tryL (zhDo a) ["SSLWantWriteError"] with | .inl _ => return .none | .inr v => return v) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [oops "SSLWantWriteError" ["SSLError", "OSError"]]), ("_on_handshake_complete", [oops "SSLWantWriteError" ["SSLError", "OSError"]])])
theorem zhDo_wrong8 : ¬Law ZhDo (fun a => do let q ← rd a "_sslobj"; let _ ← me q "do_handshake"; let _ ← me a "_on_handshake_complete" [.none]; return .none) := refutedBy zhDo_iff me1 (zlW zsShake [("do_handshake", [oops "SSLSyscallError" ["SSLError", "OSError"]])])
theorem zhComplete_wrong1 : ¬Law (ZhComplete me1) (fun a => sk "cancel" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong2 : ¬Law (ZhComplete me1) (fun a => ns "_handshake_timeout_handle" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong3 : ¬Law (ZhComplete me1) (fun a => zhComplete me1 .fine) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
theorem zhComplete_wrong4 : ¬Law (ZhComplete me1) (fun a => zhComplete me1 .fine) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.reset (zlW zsShake)
theorem zhComplete_wrong5 : ¬Law (ZhComplete me1) (fun a => argM "_fatal_error" (fun l => l.take 1) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
/-- A bad certificate has no text of its own. -/
theorem zhComplete_wrong6 : ¬Law (ZhComplete me1) (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "SSL handshake failed"]) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt certE) (zlW zsShake)
theorem zhComplete_wrong7 : ¬Law (ZhComplete me1) (fun a => argM "_fatal_error" (fun l => [l.headD .none, st "SSL handshake failed on verifying the certificate"]) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
/-- The caller waits for ever. -/
theorem zhComplete_wrong8 : ¬Law (ZhComplete me1) (fun a => sk "_wakeup_waiter" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
theorem zhComplete_wrong9 : ¬Law (ZhComplete me1) (fun a => argM "_wakeup_waiter" (fun _ => []) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
theorem zhComplete_wrong10 : ¬Law (ZhComplete me1) (fun a => sk "_set_state" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) (ShakeEnd.hurt sslE) (zlW zsShake)
theorem zhComplete_wrong11 : ¬Law (ZhComplete me1) (fun a => passL "SSLError" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake [("getpeercert", [sslA]), ("_fatal_error", [sslA])])
/-- There is no peercert. -/
theorem zhComplete_wrong12 : ¬Law (ZhComplete me1) (fun a => argK "update" (fun l => l.drop 1) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong13 : ¬Law (ZhComplete me1) (fun a => argK "update" (fun l => l.take 3) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong14 : ¬Law (ZhComplete me1) (fun a => sk "connection_made" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake [] [("_app_state", .ok zaInit)])
/-- start_tls(): connection_made() is called once more. -/
theorem zhComplete_wrong15 : ¬Law (ZhComplete me1) (fun a => seeA "_app_state" (.ok zaInit) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong16 : ¬Law (ZhComplete me1) (fun a => ns "_app_state" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake [] [("_app_state", .ok zaInit)])
/-- Data that came with the end of the handshake is not read. -/
theorem zhComplete_wrong17 : ¬Law (ZhComplete me1) (fun a => sk "_do_read" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlW zsShake)
theorem zhComplete_wrong18 : ¬Law (ZhComplete me1) (fun a => sk "logger.debug" (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlD zsShake)
/-- Seconds for milliseconds -/
theorem zhComplete_wrong19 : ¬Law (ZhComplete me1) (fun a => argF "logger.debug" (fun l => l.take 2 ++ [.int 2]) (zhComplete me1 a)) := refutedBy (zhComplete_iff (o := me1)) ShakeEnd.fine (zlD zsShake)
/-! ### The shutdown -/
theorem zdStart_wrong1 : ¬Law ZdStart (fun a => ns "_closed" (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsWrap)
theorem zdStart_wrong2 : ¬Law ZdStart (fun a => sk "call_later" (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsWrap)
theorem zdStart_wrong3 : ¬Law ZdStart (fun a => seeA "_ssl_shutdown_timeout" (.ok (.int 60)) (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsWrap)
theorem zdStart_wrong4 : ¬Law ZdStart (fun a => ns "_shutdown_timeout_handle" (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsWrap)
theorem zdStart_wrong5 : ¬Law ZdStart (fun a => sk "_do_flush" (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsWrap)
/-- The handshake is not aborted. -/
theorem zdStart_wrong6 : ¬Law ZdStart (fun a => seeA "_state" (.ok zsWrap) (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsShake)
theorem zdStart_wrong7 : ¬Law ZdStart (fun a => seeA "_state" (.ok zsWrap) (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsFlush)
theorem zdStart_wrong8 : ¬Law ZdStart (fun a => seeA "_state" (.ok zsWrap) (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsFree)
theorem zdStart_wrong9 : ¬Law ZdStart (fun a => argM "_abort" (fun _ => []) (zdStart a)) := refutedBy zdStart_iff me1 (zlW zsShake)
theorem zdLate_wrong1 : ¬Law ZdLate (fun a => return .none) := refutedBy zdLate_iff me1 (zlW zsShut)
theorem zdLate_wrong2 : ¬Law ZdLate (fun a => return .none) := refutedBy zdLate_iff me1 (zlW zsFlush)
theorem zdLate_wrong3 : ¬Law ZdLate (fun a => seeA "_state" (.ok zsShut) (zdLate a)) := refutedBy zdLate_iff me1 (zlW zsFree)
/-- The protocol does not hear of the timeout. -/
theorem zdLate_wrong4 : ¬Law ZdLate (fun a => argM "_force_close" (fun _ => [.none]) (zdLate a)) := refutedBy zdLate_iff me1 (zlW zsShut)
theorem zdLate_wrong5 : ¬Law ZdLate (fun a => argM "_force_close" (fun _ => [excObj (builtinX "TimeoutError" ["OSError"] [])]) (zdLate a)) := refutedBy zdLate_iff me1 (zlW zsShut)
theorem zdFlush_wrong1 : ¬Law ZdFlush (fun a => sk "_do_read" (zdFlush a)) := refutedBy zdFlush_iff me1 (zlW zsFlush)
theorem zdFlush_wrong2 : ¬Law ZdFlush (fun a => sk "_set_state" (zdFlush a)) := refutedBy zdFlush_iff me1 (zlW zsFlush)
theorem zdFlush_wrong3 : ¬Law ZdFlush (fun a => sk "_do_shutdown" (zdFlush a)) := refutedBy zdFlush_iff me1 (zlW zsFlush)
theorem zdFlush_wrong4 : ¬Law ZdFlush (fun a => argM "_set_state" (fun _ => [zsFree]) (zdFlush a)) := refutedBy zdFlush_iff me1 (zlW zsFlush)
theorem zdDo_wrong1 : ¬Law ZdDo (fun a => sk "unwrap" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut)
/-- unwrap() waits for an answer that cannot come. -/
theorem zdDo_wrong2 : ¬Law ZdDo (fun a => seeA "_eof_received" no (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut [] [("_eof_received", yes)])
theorem zdDo_wrong3 : ¬Law ZdDo (fun a => sk "_process_outgoing" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut [("unwrap", [againA])])
/-- close_notify is not sent. -/
theorem zdDo_wrong4 : ¬Law ZdDo (fun a => sk "_process_outgoing" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut)
theorem zdDo_wrong5 : ¬Law ZdDo (fun a => sk "_call_eof_received" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut)
theorem zdDo_wrong6 : ¬Law ZdDo (fun a => argM "_on_shutdown_complete" (fun _ => [.none]) (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut [("unwrap", [sslA])])
theorem zdDo_wrong7 : ¬Law ZdDo (fun a => passL "ValueError" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut [("unwrap", [oops "ValueError"])])
theorem zdDo_wrong8 : ¬Law ZdDo (fun a => nk "_on_shutdown_complete" (zdDo a)) := refutedBy zdDo_iff me1 (zlW zsShut [("unwrap", [sslA])])
theorem zdDone_wrong1 : ¬Law ZdDone (fun a => sk "call_soon" (zdDone a)) := refutedBy zdDone_iff (me1, V.none) (zlW zsShut)
/-- The transport is closed at once. -/
theorem zdDone_wrong2 : ¬Law ZdDone (fun a => do let t ← rd a.1 "_transport"; let _ ← me t "close"; return .none) := refutedBy zdDone_iff (me1, V.none) (zlW zsShut)
/-- The body of 3.14 -/
theorem zdDone_wrong3 : ¬Law ZdDone (fun a => do let h ← rd a.1 "_shutdown_timeout_handle"; let _ ← whenL (decide (h ≠ .none)) (do let h ← rd a.1 "_shutdown_timeout_handle"; let _ ← me h "cancel" [] []; let _ ← sets a.1 "_shutdown_timeout_handle" .none; return ()); let b ← lift (truthM a.2); if b = true then do let _ ← me a.1 "_fatal_error" [a.2] []; return .none else do let l ← rd a.1 "_loop"; let f ← rd l "call_soon"; let t ← rd a.1 "_transport"; let g ← rd t "close"; let _ ← app f [g] []; return .none) := refutedBy zdDone_iff (me1, V.none) (zlW zsShut)
/-- No timeout when the other side began -/
theorem zdDone_wrong4 : ¬Law ZdDone (fun a => sk "call_later" (zdDone a)) := refutedBy zdDone_iff (me1, V.none) (zlW zsShut [] [("_shutdown_timeout_handle", nn)])
theorem zdDone_wrong5 : ¬Law ZdDone (fun a => sk "cancel" (zdDone a)) := refutedBy zdDone_iff (me1, oseV) (zlW zsShut)
theorem zdDone_wrong6 : ¬Law ZdDone (fun a => ns "_shutdown_timeout_handle" (zdDone a)) := refutedBy zdDone_iff (me1, oseV) (zlW zsShut)
theorem zdDone_wrong7 : ¬Law ZdDone (fun a => sk "_fatal_error" (zdDone a)) := refutedBy zdDone_iff (me1, oseV) (zlW zsShut)
theorem zdAbort_wrong1 : ¬Law ZdAbort (fun a => sk "_set_state" (zdAbort a)) := refutedBy zdAbort_iff (me1, oseV) (zlW zsWrap)
theorem zdAbort_wrong2 : ¬Law ZdAbort (fun a => argM "_force_close" (fun _ => [.none]) (zdAbort a)) := refutedBy zdAbort_iff (me1, oseV) (zlW zsWrap)
theorem zdAbort_wrong3 : ¬Law ZdAbort (fun a => sk "_force_close" (zdAbort a)) := refutedBy zdAbort_iff (me1, oseV) (zlW zsWrap)
theorem zdAbort_wrong4 : ¬Law ZdAbort (fun a => do let _ ← me a.1 "_set_state" [zsFree]; let t ← rd a.1 "_transport"; let _ ← me t "_force_close" [a.2]; return .none) := refutedBy zdAbort_iff (me1, oseV) (zlW zsWrap [] [("_transport", nn)])
/-! ### What goes out -/
theorem zwApp_wrong1 : ¬Law ZwApp (fun a => sk "append" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsWrap)
theorem zwApp_wrong2 : ¬Law ZwApp (fun a => ns "_write_buffer_size" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsWrap)
theorem zwApp_wrong3 : ¬Law ZwApp (fun a => sk "_do_write" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsWrap)
/-- Data is enciphered before the handshake is complete. -/
theorem zwApp_wrong4 : ¬Law ZwApp (fun a => seeA "_state" (.ok zsWrap) (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsShake)
theorem zwApp_wrong5 : ¬Law ZwApp (fun a => seeA "_state" (.ok zsWrap) (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsFlush)
theorem zwApp_wrong6 : ¬Law ZwApp (fun a => sk "logger.warning" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsFree [] [("_conn_lost", .ok (.int 5))])
theorem zwApp_wrong7 : ¬Law ZwApp (fun a => do let _ ← fn "logger.warning" [st "SSL connection is closed"] []; (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsFree [] [("_conn_lost", .ok (.int 4))])
theorem zwApp_wrong8 : ¬Law ZwApp (fun a => ns "_conn_lost" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsFree)
theorem zwApp_wrong9 : ¬Law ZwApp (fun a => passL "ValueError" (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsWrap [("_do_write", [oops "ValueError"]), ("_fatal_error", [oops "ValueError"])])
theorem zwApp_wrong10 : ¬Law ZwApp (fun a => argM "_fatal_error" (fun l => l.take 1) (zwApp a)) := refutedBy zwApp_iff (me1, V.list [bytesV (cs "ab"), bytesV (cs "c")]) (zlW zsWrap [("_do_write", [oops "ValueError"])])
/-- _write_backlog is true twice and then empty; the first piece is abc, of which 1 byte is taken, and then ab, which is taken whole. -/
def zwW (ms : List (String × List A) := []) : World := zlW zsWrap ms [] [("bool", [yes, yes, no]), ("[]", [.ok (bytesV (cs "abc")), .ok (bytesV (cs "ab"))])]
/-- The piece is sent once more from its start. -/
theorem zwDo_wrong1 : ¬Law ZwDo (fun a => sk "[]=" (zwDo a)) := refutedBy zwDo_iff me1 zwW
theorem zwDo_wrong2 : ¬Law ZwDo (fun a => argF "[]=" (fun l => l.take 2 ++ [bytesV (cs "abc")]) (zwDo a)) := refutedBy zwDo_iff me1 zwW
theorem zwDo_wrong3 : ¬Law ZwDo (fun a => sk "del []" (zwDo a)) := refutedBy zwDo_iff me1 zwW
theorem zwDo_wrong4 : ¬Law ZwDo (fun a => setTo "_write_buffer_size" (.int 0) (zwDo a)) := refutedBy zwDo_iff me1 zwW
theorem zwDo_wrong5 : ¬Law ZwDo (fun a => sk "_process_outgoing" (zwDo a)) := refutedBy zwDo_iff me1 zwW
theorem zwDo_wrong6 : ¬Law ZwDo (fun a => sk "_process_outgoing" (zwDo a)) := refutedBy zwDo_iff me1 (zwW [("write", [againA])])
/-- SSLWantReadError goes on. -/
theorem zwDo_wrong7 : ¬Law ZwDo (fun a => do let _ ← loop (zwTurn a) (); let _ ← me a "_process_outgoing"; return .none) := refutedBy zwDo_iff me1 (zwW [("write", [againA])])
theorem zwDo_wrong8 : ¬Law ZwDo (fun a => passL "SSLError" (zwDo a)) := refutedBy zwDo_iff me1 (zwW [("write", [sslA])])
/-- One piece only -/
theorem zwDo_wrong9 : ¬Law ZwDo (fun a => do let _ ← zwTurn a (); let _ ← me a "_process_outgoing"; return .none) := refutedBy zwDo_iff me1 zwW
theorem zwOut_wrong1 : ¬Law ZwOut (fun a => sk "write" (zwOut a)) := refutedBy zwOut_iff me1 (zlW zsWrap)
theorem zwOut_wrong2 : ¬Law ZwOut (fun a => seeA "_ssl_writing_paused" no (zwOut a)) := refutedBy zwOut_iff me1 (zlW zsWrap [] [("_ssl_writing_paused", yes)])
/-- An empty write -/
theorem zwOut_wrong3 : ¬Law ZwOut (fun a => do let q ← rd a "_outgoing"; let d ← me q "read"; let t ← rd a "_transport"; let _ ← me t "write" [d]; let _ ← me a "_control_app_writing"; return .none) := refutedBy zwOut_iff me1 (zlW zsWrap [("read", [.ok (bytesV [])])])
theorem zwOut_wrong4 : ¬Law ZwOut (fun a => sk "_control_app_writing" (zwOut a)) := refutedBy zwOut_iff me1 (zlW zsWrap)
/-! ### What comes in -/
theorem zrDo_wrong1 : ¬Law ZrDo (fun a => me a "_do_read__buffered" >>= fun _ => return .none) := refutedBy zrDo_iff me1 (zlW zsWrap)
theorem zrDo_wrong2 : ¬Law ZrDo (fun a => asA "_do_read__buffered" "_do_read__copied" (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap [] [("_app_protocol_is_buffer", yes)])
theorem zrDo_wrong3 : ¬Law ZrDo (fun a => seeA "_state" (.ok zsWrap) (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsShut)
theorem zrDo_wrong4 : ¬Law ZrDo (fun a => seeA "_app_reading_paused" no (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap [] [("_app_reading_paused", yes)])
theorem zrDo_wrong5 : ¬Law ZrDo (fun a => sk "_control_ssl_reading" (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap)
theorem zrDo_wrong6 : ¬Law ZrDo (fun a => sk "_do_write" (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap)
theorem zrDo_wrong7 : ¬Law ZrDo (fun a => sk "_process_outgoing" (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap [] [] [("bool", [no])])
theorem zrDo_wrong8 : ¬Law ZrDo (fun a => sk "_fatal_error" (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap [("_do_read__copied", [sslA])])
theorem zrDo_wrong9 : ¬Law ZrDo (fun a => argM "_fatal_error" (fun l => l.take 1) (zrDo a)) := refutedBy zrDo_iff me1 (zlW zsWrap [("_do_read__copied", [sslA])])
/-- The buffer of the protocol is the object 70, with room for 5 bytes; read() gives n. -/
def zrW (n : List A) (ms : List (String × List A) := []) : World := zlW zsWrap ([("read", n), ("_app_protocol_get_buffer", [o 70])] ++ ms) [] [("len", [.ok (.int 5)]), ("[]", [o 69])]
/-- The last count for the sum -/
theorem zrBuffered_wrong1 : ¬Law ZrBuffered (fun a => argM "_app_protocol_buffer_updated" (fun _ => [.int 1]) (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 1), againA])
theorem zrBuffered_wrong2 : ¬Law ZrBuffered (fun a => sk "_app_protocol_buffer_updated" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 1), againA])
/-- Each read starts at the beginning of the buffer. -/
theorem zrBuffered_wrong3 : ¬Law ZrBuffered (fun a => sk "[]" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 1), againA])
theorem zrBuffered_wrong4 : ¬Law ZrBuffered (fun a => argM "read" (fun l => .int 5 :: l.drop 1) (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 1), againA])
/-- The buffer is full, and the rest waits for the next bytes of the other side. -/
theorem zrBuffered_wrong5 : ¬Law ZrBuffered (fun a => sk "call_soon" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 5)])
theorem zrBuffered_wrong6 : ¬Law ZrBuffered (fun a => sk "_start_shutdown" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 0)])
theorem zrBuffered_wrong7 : ¬Law ZrBuffered (fun a => sk "_call_eof_received" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 0)])
/-- Nothing to read is taken for the end. -/
theorem zrBuffered_wrong8 : ¬Law ZrBuffered (fun a => do let _ ← (zrBuffered a); let _ ← me a "_call_eof_received"; let _ ← me a "_start_shutdown"; return .none) := refutedBy zrBuffered_iff me1 (zrW [againA])
theorem zrBuffered_wrong9 : ¬Law ZrBuffered (fun a => passL "SSLError" (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [sslA])
theorem zrBuffered_wrong10 : ¬Law ZrBuffered (fun a => argM "_app_protocol_get_buffer" (fun _ => [.int (-1)]) (zrBuffered a)) := refutedBy zrBuffered_iff me1 (zrW [.ok (.int 2), .ok (.int 1), againA])
/-- The first piece only -/
theorem zrCopied_wrong1 : ¬Law ZrCopied (fun a => argM "data_received" (fun _ => [bytesV (cs "ab")]) (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap)
theorem zrCopied_wrong2 : ¬Law ZrCopied (fun a => argM "data_received" (fun _ => [bytesV (cs "c")]) (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap)
theorem zrCopied_wrong3 : ¬Law ZrCopied (fun a => argM "data_received" (fun _ => [bytesV (cs "cab")]) (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap)
theorem zrCopied_wrong4 : ¬Law ZrCopied (fun a => sk "data_received" (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap)
theorem zrCopied_wrong5 : ¬Law ZrCopied (fun a => do let _ ← (zrCopied a); let p ← rd a "_app_protocol"; let _ ← me p "data_received" [bytesV []]; return .none) := refutedBy zrCopied_iff me1 (zlW zsWrap [("read", [againA])])
theorem zrCopied_wrong6 : ¬Law ZrCopied (fun a => sk "_start_shutdown" (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap [("read", [.ok (bytesV (cs "ab")), .ok (bytesV [])])])
theorem zrCopied_wrong7 : ¬Law ZrCopied (fun a => sk "_call_eof_received" (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap [("read", [.ok (bytesV [])])])
theorem zrCopied_wrong8 : ¬Law ZrCopied (fun a => passL "SSLError" (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap [("read", [.ok (bytesV (cs "ab")), sslA])])
theorem zrCopied_wrong9 : ¬Law ZrCopied (fun a => seeA "max_size" (.ok (.int 65536)) (zrCopied a)) := refutedBy zrCopied_iff me1 (zlW zsWrap)
theorem zrEof_wrong1 : ¬Law ZrEof (fun a => ns "_app_state" (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap)
/-- eof_received() is called twice. -/
theorem zrEof_wrong2 : ¬Law ZrEof (fun a => seeA "_app_state" (.ok zaMade) (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap [] [("_app_state", .ok zaEof)])
theorem zrEof_wrong3 : ¬Law ZrEof (fun a => sk "logger.warning" (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap [("eof_received", [yes])])
theorem zrEof_wrong4 : ¬Law ZrEof (fun a => sk "_fatal_error" (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap [("eof_received", [oops "ValueError"])])
theorem zrEof_wrong5 : ¬Law ZrEof (fun a => argM "_fatal_error" (fun l => l.take 1) (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap [("eof_received", [oops "ValueError"])])
theorem zrEof_wrong6 : ¬Law ZrEof (fun a => passL "KeyboardInterrupt" (zrEof a)) := refutedBy zrEof_iff me1 (zlW zsWrap [("eof_received", [brk])])
theorem zeFatal_wrong1 : ¬Law ZeFatal (fun a => sk "_force_close" (zeFatal a)) := refutedBy zeFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) (zlW zsWrap)
theorem zeFatal_wrong2 : ¬Law ZeFatal (fun a => argM "_force_close" (fun _ => [.none]) (zeFatal a)) := refutedBy zeFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) (zlW zsWrap)
theorem zeFatal_wrong3 : ¬Law ZeFatal (fun a => zeFatal (a.1, a.2.1, none)) := refutedBy zeFatal_iff (me1, builtinX "ValueError" [] (cs "x"), some (st "m")) (zlW zsWrap)
theorem zeFatal_wrong4 : ¬Law ZeFatal (fun a => sk "call_exception_handler" (zeFatal a)) := refutedBy zeFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) (zlW zsWrap)
theorem zeFatal_wrong5 : ¬Law ZeFatal (fun a => zeFatal (a.1, a.2.1, some (st "Fatal error on SSL protocol"))) := refutedBy zeFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) (zlW zsWrap)
/-- A lost connection is reported. -/
theorem zeFatal_wrong6 : ¬Law ZeFatal (fun a => do let l ← rd a.1 "_loop"; let f ← rd l "call_exception_handler"; let _ ← app f [excObj a.2.1] []; return .none) := refutedBy zeFatal_iff (me1, sslE, none) (zlW zsWrap)
theorem zeFatal_wrong7 : ¬Law ZeFatal (fun a => sk "logger.debug" (zeFatal a)) := refutedBy zeFatal_iff (me1, sslE, none) (zlD zsWrap)
theorem zeFatal_wrong8 : ¬Law ZeFatal (fun a => nk "logger.debug" (zeFatal a)) := refutedBy zeFatal_iff (me1, sslE, none) (zlD zsWrap)
theorem zeFatal_wrong9 : ¬Law ZeFatal (fun a => zeFatal (a.1, builtinX "ValueError" [] (cs "x"), none)) := refutedBy zeFatal_iff (me1, builtinX "CancelledError" [] [], none) (zlW zsWrap)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
