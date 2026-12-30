import PyLean.TextLibs.Aio.BeServe
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of _SendfileFallbackProtocol and Server in Aio/BeServe.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### _SendfileFallbackProtocol -/
def zsSfW (f : A := o 5) (c : A := no) (r : A := yes) (p : A := yes) (i : A := yes) (e : A := ok) : World := mW [("get_protocol", [o 3]), ("is_reading", [r]), ("pause_reading", [e]), ("resume_reading", [e]), ("set_protocol", [ok]), ("create_future", [o 6]), ("is_closing", [c]), ("set_exception", [ok]), ("connection_lost", [e]), ("set_result", [ok]), ("cancel", [yes]), ("resume_writing", [ok])]
  [("_transport", o 2), ("_protocol_paused", p), ("_should_resume_reading", r), ("_should_resume_writing", p), ("_loop", o 4), ("_write_ready_fut", f), ("_proto", o 3)] [("isinstance", [i]), ("await", [e])]
theorem sfMake_wrong1 : ¬Law SfMake (fun a => hear "isinstance" yes (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) (zsSfW (i := no))
theorem sfMake_wrong2 : ¬Law SfMake (fun a => sk "pause_reading" (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) zsSfW
/-- The protocol of before is lost. -/
theorem sfMake_wrong3 : ¬Law SfMake (fun a => ns "_proto" (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) zsSfW
theorem sfMake_wrong4 : ¬Law SfMake (fun a => seeA "_should_resume_writing" no (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) zsSfW
theorem sfMake_wrong5 : ¬Law SfMake (fun a => sk "set_protocol" (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) zsSfW
theorem sfMake_wrong6 : ¬Law SfMake (fun a => passL "OSError" (sfMake a)) := refutedBy sfMake_iff (me1, .obj 2) (zsSfW (e := ose))
theorem sfDrain_wrong1 : ¬Law SfDrain (fun a => sk "await" (sfDrain a)) := refutedBy sfDrain_iff me1 zsSfW
/-- The data for a closed transport are given up without a word. -/
theorem sfDrain_wrong2 : ¬Law SfDrain (fun a => hear "is_closing" no (sfDrain a)) := refutedBy sfDrain_iff me1 (zsSfW (c := yes))
theorem sfDrain_wrong3 : ¬Law SfDrain (fun a => passL "OSError" (sfDrain a)) := refutedBy sfDrain_iff me1 (zsSfW (e := ose))
theorem sfMade_wrong1 : ¬Law SfMade (fun a => return .none) := refutedBy sfMade_iff (me1, .obj 2) zsSfW
theorem sfMade_wrong2 : ¬Law SfMade (fun a => passL "RuntimeError" (sfMade a)) := refutedBy sfMade_iff (me1, .obj 2) zsSfW
theorem sfMade_wrong3 : ¬Law SfMade (fun a => fail (rtX (cs "Invalid state: reading should be paused"))) := refutedBy sfMade_iff (me1, .obj 2) zsSfW
theorem sfData_wrong1 : ¬Law SfData (fun a => return .none) := refutedBy sfData_iff (me1, some (.obj 2)) zsSfW
theorem sfData_wrong2 : ¬Law SfData (fun a => passL "RuntimeError" (sfData a)) := refutedBy sfData_iff (me1, some (.obj 2)) zsSfW
/-- eof_received() does nothing. -/
theorem sfData_wrong3 : ¬Law SfData (fun a => if a.2 = none then return .none else (sfData a)) := refutedBy sfData_iff (me1, none) zsSfW
/-- drain() waits without end. -/
theorem sfLost_wrong1 : ¬Law SfLost (fun a => sk "set_exception" (sfLost a)) := refutedBy sfLost_iff (me1, .none) zsSfW
theorem sfLost_wrong2 : ¬Law SfLost (fun a => sk "connection_lost" (sfLost a)) := refutedBy sfLost_iff (me1, .none) zsSfW
theorem sfLost_wrong3 : ¬Law SfLost (fun a => argM "connection_lost" (fun _ => [excObj (goneX "Connection is closed by peer")]) (sfLost a)) := refutedBy sfLost_iff (me1, .none) zsSfW
theorem sfLost_wrong4 : ¬Law SfLost (fun a => sfLost (a.1, .none)) := refutedBy sfLost_iff (me1, .obj 7) zsSfW
theorem sfLost_wrong5 : ¬Law SfLost (fun a => argM "set_exception" (fun _ => [.none]) (sfLost a)) := refutedBy sfLost_iff (me1, .none) zsSfW
theorem sfLost_wrong6 : ¬Law SfLost (fun a => passL "OSError" (sfLost a)) := refutedBy sfLost_iff (me1, .none) (zsSfW (e := ose))
theorem sfPause_wrong1 : ¬Law SfPause (fun a => ns "_write_ready_fut" (sfPause a)) := refutedBy sfPause_iff me1 (zsSfW nn)
/-- A second future; the first is never done. -/
theorem sfPause_wrong2 : ¬Law SfPause (fun a => seeA "_write_ready_fut" nn (sfPause a)) := refutedBy sfPause_iff me1 zsSfW
theorem sfPause_wrong3 : ¬Law SfPause (fun a => sk "create_future" (sfPause a)) := refutedBy sfPause_iff me1 (zsSfW nn)
theorem sfResume_wrong1 : ¬Law SfResume (fun a => ns "_write_ready_fut" (sfResume a)) := refutedBy sfResume_iff me1 zsSfW
theorem sfResume_wrong2 : ¬Law SfResume (fun a => sk "set_result" (sfResume a)) := refutedBy sfResume_iff me1 zsSfW
theorem sfResume_wrong3 : ¬Law SfResume (fun a => argM "set_result" (fun _ => [.none]) (sfResume a)) := refutedBy sfResume_iff me1 zsSfW
theorem sfResume_wrong4 : ¬Law SfResume (fun a => seeA "_write_ready_fut" (o 5) (sfResume a)) := refutedBy sfResume_iff me1 (zsSfW nn)
theorem sfRestore_wrong1 : ¬Law SfRestore (fun a => sk "set_protocol" (sfRestore a)) := refutedBy sfRestore_iff me1 zsSfW
theorem sfRestore_wrong2 : ¬Law SfRestore (fun a => sk "resume_reading" (sfRestore a)) := refutedBy sfRestore_iff me1 zsSfW
/-- Reading is taken up although it was paused before. -/
theorem sfRestore_wrong3 : ¬Law SfRestore (fun a => seeA "_should_resume_reading" yes (sfRestore a)) := refutedBy sfRestore_iff me1 (zsSfW (r := no))
theorem sfRestore_wrong4 : ¬Law SfRestore (fun a => sk "cancel" (sfRestore a)) := refutedBy sfRestore_iff me1 zsSfW
theorem sfRestore_wrong5 : ¬Law SfRestore (fun a => sk "resume_writing" (sfRestore a)) := refutedBy sfRestore_iff me1 zsSfW
theorem sfRestore_wrong6 : ¬Law SfRestore (fun a => passL "OSError" (sfRestore a)) := refutedBy sfRestore_iff me1 (zsSfW (e := ose))

/-! ### Server -/
def zsTwo : A := .ok (newV s0 0 (V.list [.obj 11, .obj 12]))
def zsSrW (sv : A := no) (k : A := zsTwo) (f : A := nn) (n : A := int 0) (d : A := no) (e : A := ok) (aw : A := ok) (wt : A := zsTwo) (l : A := ok) : World :=
  mW [("add", [ok]), ("discard", [ok]), ("_wakeup", [ok]), ("done", [d]), ("set_result", [ok]), ("listen", [l]), ("_start_serving", [ok]), ("_stop_serving", [ok]), ("cancel", [yes]), ("copy", [zsTwo]), ("close", [e]), ("abort", [e]), ("close_clients", [ok]), ("wait_closed", [o 9]), ("create_future", [o 6]), ("append", [ok])]
    [("_sockets", k), ("sockets", k), ("_clients", o 3), ("_waiters", wt), ("_serving", sv), ("_backlog", int 100), ("_loop", o 4), ("_protocol_factory", o 21), ("_ssl_context", o 22), ("_ssl_handshake_timeout", int 60), ("_ssl_shutdown_timeout", int 30), ("_context", o 25), ("_serving_forever_fut", f), ("__class__", o 13), ("__name__", .ok (st "Server"))]
    [("len", [n]), ("weakref.WeakSet", [o 3]), ("contextvars.copy_context", [o 25]), ("repr", [.ok (st "<S>")]), ("trsock.TransportSocket", [o 31, o 32]), ("tasks.sleep", [o 8]), ("await", [aw, ok])]
def zsSv1 : SrvBy := ⟨me1, .obj 4, .obj 5, .obj 21, .obj 22, .int 100, .int 60, none⟩
/-- Another default -/
theorem svMake_wrong1 : ¬Law SvMake (fun a => svMake { a with shutdown := some (dflt a.shutdown (.int 30)) }) := refutedBy svMake_iff zsSv1 zsSrW
theorem svMake_wrong2 : ¬Law SvMake (fun a => svMake { a with sockets := .none }) := refutedBy svMake_iff zsSv1 zsSrW
theorem svMake_wrong3 : ¬Law SvMake (fun a => svMake { a with handshake := .none }) := refutedBy svMake_iff zsSv1 zsSrW
theorem svMake_wrong4 : ¬Law SvMake (fun a => setTo "_serving" (.bool true) (svMake a)) := refutedBy svMake_iff zsSv1 zsSrW
/-- wait_closed() does not wait. -/
theorem svMake_wrong5 : ¬Law SvMake (fun a => setTo "_waiters" .none (svMake a)) := refutedBy svMake_iff zsSv1 zsSrW
theorem svMake_wrong6 : ¬Law SvMake (fun a => ns "_context" (svMake a)) := refutedBy svMake_iff zsSv1 zsSrW
/-- The sockets themselves are shown, not those for the user. -/
theorem svShow_wrong1 : ¬Law SvShow (fun a => asA "sockets" "_sockets" (svShow a)) := refutedBy svShow_iff me1 zsSrW
theorem svShow_wrong2 : ¬Law SvShow (fun a => andV (st "<Server>") (svShow a)) := refutedBy svShow_iff me1 zsSrW
theorem svShow_wrong3 : ¬Law SvShow (fun a => passL "AttributeError" (svShow a)) := refutedBy svShow_iff me1 (zsSrW (k := err "AttributeError"))
theorem svAttach_wrong1 : ¬Law SvAttach (fun a => sk "add" (svAttach a)) := refutedBy svAttach_iff (me1, .obj 2) zsSrW
/-- A connection for a closed server is taken. -/
theorem svAttach_wrong2 : ¬Law SvAttach (fun a => seeA "_sockets" zsTwo (svAttach a)) := refutedBy svAttach_iff (me1, .obj 2) (zsSrW (k := nn))
theorem svAttach_wrong3 : ¬Law SvAttach (fun a => passL "AssertionError" (svAttach a)) := refutedBy svAttach_iff (me1, .obj 2) (zsSrW (k := nn))
theorem svAttach_wrong4 : ¬Law SvAttach (fun a => asA "add" "discard" (svAttach a)) := refutedBy svAttach_iff (me1, .obj 2) zsSrW
/-- wait_closed() waits without end. -/
theorem svDetach_wrong1 : ¬Law SvDetach (fun a => sk "_wakeup" (svDetach a)) := refutedBy svDetach_iff (me1, .obj 2) (zsSrW (k := nn))
theorem svDetach_wrong2 : ¬Law SvDetach (fun a => sk "discard" (svDetach a)) := refutedBy svDetach_iff (me1, .obj 2) (zsSrW (k := nn))
/-- The waiters are woken up while the server is open. -/
theorem svDetach_wrong3 : ¬Law SvDetach (fun a => seeA "_sockets" nn (svDetach a)) := refutedBy svDetach_iff (me1, .obj 2) zsSrW
/-- ... and while there are clients. -/
theorem svDetach_wrong4 : ¬Law SvDetach (fun a => hear "len" (int 0) (svDetach a)) := refutedBy svDetach_iff (me1, .obj 2) (zsSrW (k := nn) (n := int 1))
/-- wait_closed() waits behind the end. -/
theorem svWake_wrong1 : ¬Law SvWake (fun a => ns "_waiters" (svWake a)) := refutedBy svWake_iff me1 zsSrW
theorem svWake_wrong2 : ¬Law SvWake (fun a => sk "set_result" (svWake a)) := refutedBy svWake_iff me1 zsSrW
theorem svWake_wrong3 : ¬Law SvWake (fun a => hear "done" no (svWake a)) := refutedBy svWake_iff me1 (zsSrW (d := yes))
theorem svWake_wrong4 : ¬Law SvWake (fun a => argM "set_result" (fun _ => [.bool true]) (svWake a)) := refutedBy svWake_iff me1 zsSrW
theorem svStart_wrong1 : ¬Law SvStart (fun a => seeA "_serving" no (svStart a)) := refutedBy svStart_iff me1 (zsSrW (sv := yes))
theorem svStart_wrong2 : ¬Law SvStart (fun a => ns "_serving" (svStart a)) := refutedBy svStart_iff me1 zsSrW
theorem svStart_wrong3 : ¬Law SvStart (fun a => seeA "_backlog" (int 5) (svStart a)) := refutedBy svStart_iff me1 zsSrW
theorem svStart_wrong4 : ¬Law SvStart (fun a => sk "listen" (svStart a)) := refutedBy svStart_iff me1 zsSrW
/-- The context of 3.15.2 is not handed on. -/
theorem svStart_wrong5 : ¬Law SvStart (fun a => nk "_start_serving" (svStart a)) := refutedBy svStart_iff me1 zsSrW
theorem svStart_wrong6 : ¬Law SvStart (fun a => asA "_ssl_shutdown_timeout" "_ssl_handshake_timeout" (svStart a)) := refutedBy svStart_iff me1 zsSrW
theorem svStart_wrong7 : ¬Law SvStart (fun a => passL "OSError" (svStart a)) := refutedBy svStart_iff me1 (zsSrW (l := ose))
theorem svSocks_wrong1 : ¬Law SvSocks (fun a => seeA "_sockets" nn (svSocks a)) := refutedBy svSocks_iff me1 zsSrW
/-- The sockets themselves -/
theorem svSocks_wrong2 : ¬Law SvSocks (fun a => rd a "_sockets") := refutedBy svSocks_iff me1 zsSrW
theorem svSocks_wrong3 : ¬Law SvSocks (fun a => hear "trsock.TransportSocket" (o 31) (svSocks a)) := refutedBy svSocks_iff me1 zsSrW
theorem svSocks_wrong4 : ¬Law SvSocks (fun a => passL "TypeError" (svSocks a)) := refutedBy svSocks_iff me1 (zsSrW (k := int 5))
theorem svClose_wrong1 : ¬Law SvClose (fun a => sk "_stop_serving" (svClose a)) := refutedBy svClose_iff me1 (zsSrW (sv := yes) (f := o 7))
theorem svClose_wrong2 : ¬Law SvClose (fun a => ns "_sockets" (svClose a)) := refutedBy svClose_iff me1 (zsSrW (sv := yes) (f := o 7))
theorem svClose_wrong3 : ¬Law SvClose (fun a => ns "_serving" (svClose a)) := refutedBy svClose_iff me1 (zsSrW (sv := yes) (f := o 7))
/-- serve_forever() goes on. -/
theorem svClose_wrong4 : ¬Law SvClose (fun a => sk "cancel" (svClose a)) := refutedBy svClose_iff me1 (zsSrW (sv := yes) (f := o 7))
theorem svClose_wrong5 : ¬Law SvClose (fun a => sk "_wakeup" (svClose a)) := refutedBy svClose_iff me1 (zsSrW (sv := yes) (f := o 7))
/-- wait_closed() ends while there are clients. -/
theorem svClose_wrong6 : ¬Law SvClose (fun a => hear "len" (int 0) (svClose a)) := refutedBy svClose_iff me1 (zsSrW (n := int 1))
theorem svClose_wrong7 : ¬Law SvClose (fun a => hear "done" no (svClose a)) := refutedBy svClose_iff me1 (zsSrW (f := o 7) (d := yes))
theorem svClose_wrong8 : ¬Law SvClose (fun a => seeA "_sockets" zsTwo (svClose a)) := refutedBy svClose_iff me1 (zsSrW (k := nn))
theorem svCloseAll_wrong1 : ¬Law SvCloseAll (fun a => svAbortAll a) := refutedBy svCloseAll_iff me1 zsSrW
theorem svCloseAll_wrong2 : ¬Law SvCloseAll (fun a => sk "copy" (svCloseAll a)) := refutedBy svCloseAll_iff me1 zsSrW
theorem svCloseAll_wrong3 : ¬Law SvCloseAll (fun a => passL "OSError" (svCloseAll a)) := refutedBy svCloseAll_iff me1 (zsSrW (e := ose))
theorem svCloseAll_wrong4 : ¬Law SvCloseAll (fun a => sk "close" (svCloseAll a)) := refutedBy svCloseAll_iff me1 zsSrW
theorem svAbortAll_wrong1 : ¬Law SvAbortAll (fun a => svCloseAll a) := refutedBy svAbortAll_iff me1 zsSrW
theorem svAbortAll_wrong2 : ¬Law SvAbortAll (fun a => sk "copy" (svAbortAll a)) := refutedBy svAbortAll_iff me1 zsSrW
theorem svAbortAll_wrong3 : ¬Law SvAbortAll (fun a => passL "OSError" (svAbortAll a)) := refutedBy svAbortAll_iff me1 (zsSrW (e := ose))
theorem svAbortAll_wrong4 : ¬Law SvAbortAll (fun a => sk "abort" (svAbortAll a)) := refutedBy svAbortAll_iff me1 zsSrW
theorem svBegin_wrong1 : ¬Law SvBegin (fun a => sk "_start_serving" (svBegin a)) := refutedBy svBegin_iff me1 zsSrW
theorem svBegin_wrong2 : ¬Law SvBegin (fun a => sk "await" (svBegin a)) := refutedBy svBegin_iff me1 zsSrW
theorem svBegin_wrong3 : ¬Law SvBegin (fun a => argF "tasks.sleep" (fun _ => [.int 1]) (svBegin a)) := refutedBy svBegin_iff me1 zsSrW
/-- The future of serve_forever() is o 7 once it has been made. -/
def zsFv (aw : A := canc) (e : A := ok) : World := ⟨fun c s => if c.fn = cs "getattr" ∧ c.args.drop 1 = [st "_serving_forever_fut"] ∧ 1 < s.log.length then (o 7, s.attrs) else (zsSrW (aw := aw) (e := e)).run c s, (zsSrW).lines⟩
/-- The cancellation is swallowed. -/
theorem svForever_wrong1 : ¬Law SvForever (fun a => passL "CancelledError" (svForever a)) := refutedBy svForever_iff me1 zsFv
theorem svForever_wrong2 : ¬Law SvForever (fun a => sk "close" (svForever a)) := refutedBy svForever_iff me1 zsFv
theorem svForever_wrong3 : ¬Law SvForever (fun a => sk "close_clients" (svForever a)) := refutedBy svForever_iff me1 zsFv
theorem svForever_wrong4 : ¬Law SvForever (fun a => sk "wait_closed" (svForever a)) := refutedBy svForever_iff me1 zsFv
theorem svForever_wrong5 : ¬Law SvForever (fun a => ns "_serving_forever_fut" (svForever a)) := refutedBy svForever_iff me1 zsFv
/-- It is awaited twice. -/
theorem svForever_wrong6 : ¬Law SvForever (fun a => seeA "_serving_forever_fut" nn (svForever a)) := refutedBy svForever_iff me1 (zsSrW (f := o 7))
theorem svForever_wrong7 : ¬Law SvForever (fun a => seeA "_sockets" zsTwo (svForever a)) := refutedBy svForever_iff me1 (zsSrW (k := nn))
theorem svForever_wrong8 : ¬Law SvForever (fun a => sk "_start_serving" (svForever a)) := refutedBy svForever_iff me1 zsFv
theorem svForever_wrong9 : ¬Law SvForever (fun a => passL "OSError" (svForever a)) := refutedBy svForever_iff me1 (zsFv canc ose)
theorem svWait_wrong1 : ¬Law SvWait (fun a => sk "await" (svWait a)) := refutedBy svWait_iff me1 zsSrW
/-- It never waits. -/
theorem svWait_wrong2 : ¬Law SvWait (fun a => seeA "_waiters" nn (svWait a)) := refutedBy svWait_iff me1 zsSrW
/-- It waits also when all is over. -/
theorem svWait_wrong3 : ¬Law SvWait (fun a => seeA "_waiters" zsTwo (svWait a)) := refutedBy svWait_iff me1 (zsSrW (wt := nn))
/-- Nobody can wake it up. -/
theorem svWait_wrong4 : ¬Law SvWait (fun a => sk "append" (svWait a)) := refutedBy svWait_iff me1 zsSrW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
