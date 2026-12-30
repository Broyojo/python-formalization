import PyLean.TextLibs.Aio.Flow
import PyLean.TextLibs.Aio.WrongEvents

/-! Lib/asyncio/streams.py: wrong functions that the laws of Aio/Flow.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### FlowControlMixin -/
def fiWS : World := slW [] [("events.get_event_loop", [o 5]), ("collections.deque", [o 6])]
/-- The loop that is given is dropped. -/
theorem flowMix_wrong1 : ¬Law FlowMixAt (fun a => flowMix (a.1, none)) := refutedBy flowMix_iff (me1, some (.obj 2)) fiWS
/-- None is kept. -/
theorem flowMix_wrong2 : ¬Law FlowMixAt (fun a => flowSet a.1 (dflt a.2 .none) (return .none)) := refutedBy flowMix_iff (me1, none) fiWS
/-- It begins paused. -/
theorem flowMix_wrong3 : ¬Law FlowMixAt (fun a => setTo "_paused" (.bool true) (flowMix a)) := refutedBy flowMix_iff (me1, none) fiWS
theorem flowMix_wrong4 : ¬Law FlowMixAt (fun a => ns "_connection_lost" (flowMix a)) := refutedBy flowMix_iff (me1, none) fiWS
def flWS (p : A) (l : List (String × A) := []) (d : A := no) : World := mW [("get_debug", [d]), ("done", [no]), ("set_result", [ok]), ("set_exception", [ok])] ([("_paused", p), ("_loop", o 2), ("_drain_waiters", o 6)] ++ l) [("iter", [o 7]), ("next", [o 8, o 9, err "StopIteration"])]
/-- A second pause is taken. -/
theorem pauseW_wrong1 : ¬Law PauseWAt (fun o => passL "AssertionError" (pauseW o)) := refutedBy pauseW_iff me1 (flWS yes)
/-- The text of the other method -/
theorem pauseW_wrong2 : ¬Law PauseWAt (fun o => argF "logger.debug" (fun l => st "%r resumes writing" :: l.drop 1) (pauseW o)) := refutedBy pauseW_iff me1 (flWS no [] yes)
theorem pauseW_wrong3 : ¬Law PauseWAt (fun o => ns "_paused" (pauseW o)) := refutedBy pauseW_iff me1 (flWS no)
/-- The log is written without a debug run. -/
theorem pauseW_wrong4 : ¬Law PauseWAt (fun o => hear "get_debug" yes (pauseW o)) := refutedBy pauseW_iff me1 (flWS no)
theorem resumeW_wrong1 : ¬Law ResumeWAt (fun o => passL "AssertionError" (resumeW o)) := refutedBy resumeW_iff me1 (flWS no)
/-- Nobody is woken. -/
theorem resumeW_wrong2 : ¬Law ResumeWAt (fun o => sk "set_result" (resumeW o)) := refutedBy resumeW_iff me1 (flWS yes)
/-- One that is done is told too. -/
theorem resumeW_wrong3 : ¬Law ResumeWAt (fun o => sk "done" (resumeW o)) := refutedBy resumeW_iff me1 (flWS yes)
/-- Only the first one is woken. -/
theorem resumeW_wrong4 : ¬Law ResumeWAt (fun o => do let _ ← sets o "_paused" (.bool false); let _ ← sayFlow "%r resumes writing" o; let q ← rd o "_drain_waiters"; let i ← fn "iter" [q]; let f ← fn "next" [i]; let _ ← tellOne "set_result" .none f; return .none) := refutedBy resumeW_iff me1 (flWS yes)
/-- They are woken also when nobody waits. -/
theorem flowLost_wrong1 : ¬Law FlowLostAt (fun a => seeA "_paused" yes (flowLostA a)) := refutedBy flowLostA_iff (me1, .none) (flWS no)
/-- The exception is dropped. -/
theorem flowLost_wrong2 : ¬Law FlowLostAt (fun a => flowLostA (a.1, .none)) := refutedBy flowLostA_iff (me1, .obj 4) (flWS yes)
theorem flowLost_wrong3 : ¬Law FlowLostAt (fun a => ns "_connection_lost" (flowLostA a)) := refutedBy flowLostA_iff (me1, .none) (flWS no)
/-- None as the exception -/
theorem flowLost_wrong4 : ¬Law FlowLostAt (fun a => do let _ ← sets a.1 "_connection_lost" (.bool true); if (← is (← rd a.1 "_paused")) = true then tellAll a.1 "set_exception" a.2 else return .none) := refutedBy flowLostA_iff (me1, .none) (flWS yes)
def dhWS (l p : A) (r : A := ok) : World := mW [("create_future", [o 8]), ("append", [ok]), ("remove", [ok])] [("_connection_lost", l), ("_paused", p), ("_loop", o 2), ("_drain_waiters", o 6)] [("await", [r])]
/-- A lost connection is no error. -/
theorem drainHelp_wrong1 : ¬Law DrainHelpAt (fun o => passL "ConnectionResetError" (drainHelp o)) := refutedBy drainHelp_iff me1 (dhWS yes no)
/-- The waiter stays when its await fails. -/
theorem drainHelp_wrong2 : ¬Law DrainHelpAt (fun o => sk "remove" (drainHelp o)) := refutedBy drainHelp_iff me1 (dhWS no yes ose)
theorem drainHelp_wrong3 : ¬Law DrainHelpAt (fun o => sk "await" (drainHelp o)) := refutedBy drainHelp_iff me1 (dhWS no yes)
/-- It waits also when nothing is paused. -/
theorem drainHelp_wrong4 : ¬Law DrainHelpAt (fun o => seeA "_paused" yes (drainHelp o)) := refutedBy drainHelp_iff me1 (dhWS no no)
/-- The error of the waiter is dropped. -/
theorem drainHelp_wrong5 : ¬Law DrainHelpAt (fun o => passL "OSError" (drainHelp o)) := refutedBy drainHelp_iff me1 (dhWS no yes ose)
theorem noWaiter_wrong1 : ¬Law NoWaiterAt (fun _ => return .none) := refutedBy noWaiter_iff (me1, .obj 2) w0
theorem noWaiter_wrong2 : ¬Law NoWaiterAt closeW := refutedBy noWaiter_iff (me1, .obj 2) w0
theorem noWaiter_wrong3 : ¬Law NoWaiterAt (fun _ => return cls "NotImplemented") := refutedBy noWaiter_iff (me1, .obj 2) w0

/-! ### StreamReaderProtocol -/
def piAS : ProtoArgs := ⟨me1, .obj 3, some (.obj 4), some (.obj 2)⟩
def piWS : World := mW [("create_future", [o 8])] [("_loop", o 2), ("_source_traceback", o 7)] [("weakref.ref", [o 5])]
/-- The reader is held strongly without a callback too. -/
theorem protoInit_wrong1 : ¬Law ProtoInitAt (fun a => do let r ← protoInit a; let _ ← sets a.self "_strong_reader" a.reader; return r) := refutedBy protoInit_iff { piAS with cb := none } piWS
/-- The reader itself, not a weak reference -/
theorem protoInit_wrong2 : ¬Law ProtoInitAt (fun a => hear "weakref.ref" (.ok a.reader) (protoInit a)) := refutedBy protoInit_iff piAS piWS
theorem protoInit_wrong3 : ¬Law ProtoInitAt (fun a => protoInit { a with cb := none }) := refutedBy protoInit_iff piAS piWS
theorem protoInit_wrong4 : ¬Law ProtoInitAt (fun a => protoInit { a with loop := none }) := refutedBy protoInit_iff piAS piWS
theorem protoInit_wrong5 : ¬Law ProtoInitAt (fun a => ns "_closed" (protoInit a)) := refutedBy protoInit_iff piAS piWS
def trWS (r : A) : World := slW [("_stream_reader_wr", r)] [("()", [o 9])]
/-- The weak reference itself -/
theorem theReader_wrong1 : ¬Law TheReaderAt (readOf "_stream_reader_wr") := refutedBy theReader_iff me1 (slW [("_stream_reader_wr", .ok (mth "wr"))] [("wr", [o 3])])
theorem theReader_wrong2 : ¬Law TheReaderAt (fun o => do let r ← me o "_stream_reader_wr"; return r) := refutedBy theReader_iff me1 (trWS ok)
theorem theReader_wrong3 : ¬Law TheReaderAt (fun _ => return .none) := refutedBy theReader_iff me1 (slW [("_stream_reader_wr", .ok (mth "wr"))] [("wr", [o 3])])
def ntWS (x : A := o 5) (r : A := o 3) : World := mW [("get_extra_info", [x]), ("_replace_transport", [ok])] [("_stream_reader", r)]
theorem newTransP_wrong1 : ¬Law NewTransPAt (fun a => argM "get_extra_info" (fun _ => [st "ssl_object"]) (newTransP a)) := refutedBy newTransP_iff (me1, .obj 2) ntWS
/-- An sslcontext that is false is none. -/
theorem newTransP_wrong2 : ¬Law NewTransPAt (fun a => setTo "_over_ssl" (.bool false) (newTransP a)) := refutedBy newTransP_iff (me1, .obj 2) (ntWS (int 0))
/-- The reader keeps the old one. -/
theorem newTransP_wrong3 : ¬Law NewTransPAt (fun a => sk "_replace_transport" (newTransP a)) := refutedBy newTransP_iff (me1, .obj 2) ntWS
theorem newTransP_wrong4 : ¬Law NewTransPAt (fun a => seeA "_stream_reader" (o 3) (newTransP a)) := refutedBy newTransP_iff (me1, .obj 2) (ntWS ok ok)
def cmWS (j : A := no) (cb : A := .ok (mth "cb")) (v : A := o 11) (c : A := yes) (b : A := ok) : World :=
  mW [("call_exception_handler", [ok]), ("abort", [ok]), ("close", [ok]), ("set_transport", [ok]), ("get_extra_info", [ok]), ("create_task", [o 12]), ("add_done_callback", [ok])]
    [("_reject_connection", j), ("_source_traceback", b), ("_stream_reader", o 3), ("_loop", o 2), ("_client_connected_cb", cb), ("_task", o 12)] [("cb", [v]), ("StreamWriter", [o 10]), ("coroutines.iscoroutine", [c])]
def cmAS : V × V := (me1, .obj 4)
/-- A stream that is gone is served. -/
theorem connMade_wrong1 : ¬Law ConnMadeAt (fun a => seeA "_reject_connection" no (connMade a)) := refutedBy connMade_iff cmAS (cmWS yes)
/-- close() in the place of abort() -/
theorem connMade_wrong2 : ¬Law ConnMadeAt (fun a => asA "abort" "close" (connMade a)) := refutedBy connMade_iff cmAS (cmWS yes)
/-- The traceback is not told. -/
theorem connMade_wrong3 : ¬Law ConnMadeAt (fun a => seeA "_source_traceback" ok (connMade a)) := refutedBy connMade_iff cmAS (cmWS yes ok ok yes (o 7))
/-- The writer and the reader the other way round -/
theorem connMade_wrong4 : ¬Law ConnMadeAt (fun a => argM "cb" List.reverse (connMade a)) := refutedBy connMade_iff cmAS cmWS
/-- A coroutine is not run. -/
theorem connMade_wrong5 : ¬Law ConnMadeAt (fun a => hear "coroutines.iscoroutine" no (connMade a)) := refutedBy connMade_iff cmAS cmWS
/-- An exception of the callback goes on. -/
theorem connMade_wrong6 : ¬Law ConnMadeAt (fun a => do let r ← connMade a; fail (builtinX "OSError" [] (match r with | .none => cs "x" | _ => []))) := refutedBy connMade_iff cmAS (cmWS no (.ok (mth "cb")) ose)
/-- The transport stays open behind it. -/
theorem connMade_wrong7 : ¬Law ConnMadeAt (fun a => sk "close" (connMade a)) := refutedBy connMade_iff cmAS (cmWS no (.ok (mth "cb")) ose)
/-- A KeyboardInterrupt of the callback is told to the loop only. -/
theorem connMade_wrong8 : ¬Law ConnMadeAt (fun a => passL "KeyboardInterrupt" (connMade a)) := refutedBy connMade_iff cmAS (cmWS no (.ok (mth "cb")) (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩))
/-- The reader is held strongly for good. -/
theorem connMade_wrong9 : ¬Law ConnMadeAt (fun a => ns "_strong_reader" (connMade a)) := refutedBy connMade_iff cmAS cmWS
/-- The task is not watched. -/
theorem connMade_wrong10 : ¬Law ConnMadeAt (fun a => sk "add_done_callback" (connMade a)) := refutedBy connMade_iff cmAS cmWS
def dcWS (c : A := no) (e : A := o 5) : World := mW [("cancelled", [c]), ("exception", [e]), ("close", [ok]), ("call_exception_handler", [ok])] [("_loop", o 2)]
def dcAS : V × V × V := (me1, .obj 4, .obj 12)
/-- A task that was cancelled leaves the transport open. -/
theorem doneCb_wrong1 : ¬Law DoneCbAt (fun a => sk "close" (doneCb a)) := refutedBy doneCb_iff dcAS (dcWS yes)
/-- The exception of a cancelled one is asked. -/
theorem doneCb_wrong2 : ¬Law DoneCbAt (fun a => hear "cancelled" no (doneCb a)) := refutedBy doneCb_iff dcAS (dcWS yes)
/-- The transport is always closed. -/
theorem doneCb_wrong3 : ¬Law DoneCbAt (fun a => do let r ← doneCb a; let _ ← me a.2.1 "close"; return r) := refutedBy doneCb_iff dcAS (dcWS no ok)
/-- The exception is not told. -/
theorem doneCb_wrong4 : ¬Law DoneCbAt (fun a => sk "call_exception_handler" (doneCb a)) := refutedBy doneCb_iff dcAS dcWS
def clWS (d : A := no) : World := mW [("feed_eof", [ok]), ("set_exception", [ok]), ("set_result", [ok]), ("done", [d])] [("_stream_reader", o 3), ("_closed", o 8), ("_paused", no)]
theorem connLost_wrong1 : ¬Law ConnLostAt (fun a => connLost (a.1, .none)) := refutedBy connLost_iff (me1, .obj 5) clWS
/-- A future that is done is set once more. -/
theorem connLost_wrong2 : ¬Law ConnLostAt (fun a => hear "done" no (connLost a)) := refutedBy connLost_iff (me1, .none) (clWS yes)
/-- The method of FlowControlMixin is not run. -/
theorem connLost_wrong3 : ¬Law ConnLostAt (fun a => ns "_connection_lost" (connLost a)) := refutedBy connLost_iff (me1, .none) clWS
theorem connLost_wrong4 : ¬Law ConnLostAt (fun a => ns "_transport" (connLost a)) := refutedBy connLost_iff (me1, .none) clWS
/-- The reader is not told. -/
theorem connLost_wrong5 : ¬Law ConnLostAt (fun a => sk "feed_eof" (connLost a)) := refutedBy connLost_iff (me1, .none) clWS
def prWS (r : A := o 3) (s : A := no) : World := mW [("feed_eof", [ok]), ("feed_data", [int 7])] [("_stream_reader", r), ("_over_ssl", s)]
theorem dataIn_wrong1 : ¬Law DataInAt (fun a => sk "feed_data" (dataIn a)) := refutedBy dataIn_iff (me1, .obj 2) prWS
theorem dataIn_wrong2 : ¬Law DataInAt (fun a => do let r ← rd a.1 "_stream_reader"; let v ← me r "feed_data" [a.2]; return v) := refutedBy dataIn_iff (me1, .obj 2) prWS
/-- Without a reader it is an error. -/
theorem dataIn_wrong3 : ¬Law DataInAt (fun a => do let r ← rd a.1 "_stream_reader"; let _ ← me r "feed_data" [a.2]; return .none) := refutedBy dataIn_iff (me1, .obj 2) (prWS ok)
/-- None: the transport is closed. -/
theorem eofIn_wrong1 : ¬Law EofInAt (fun o => andV .none (eofIn o)) := refutedBy eofIn_iff me1 prWS
/-- True over TLS too -/
theorem eofIn_wrong2 : ¬Law EofInAt (fun o => andV (.bool true) (eofIn o)) := refutedBy eofIn_iff me1 (prWS (o 3) yes)
theorem eofIn_wrong3 : ¬Law EofInAt (fun o => sk "feed_eof" (eofIn o)) := refutedBy eofIn_iff me1 prWS
/-- Without a reader False -/
theorem eofIn_wrong4 : ¬Law EofInAt (fun o => do let v ← eofIn o; if (← rd o "_stream_reader") = .none then return .bool false else return v) := refutedBy eofIn_iff me1 (prWS ok)
theorem closeW_wrong1 : ¬Law CloseWAt noWaiter := refutedBy closeW_iff (me1, .obj 2) w0
theorem closeW_wrong2 : ¬Law CloseWAt (fun a => readOf "_closed" a.2) := refutedBy closeW_iff (me1, .obj 2) w0
theorem closeW_wrong3 : ¬Law CloseWAt (fun a => do let f ← rd a.1 "_closed"; let v ← awaitL f; return v) := refutedBy closeW_iff (me1, .obj 2) (slW [("_closed", o 8)])
def dpWS (f : A := o 8) (d : A := yes) (c : A := no) : World := mW [("done", [d]), ("cancelled", [c]), ("exception", [ok])] [("_closed", f)]
/-- A protocol that was not made whole is an error. -/
theorem delP_wrong1 : ¬Law DelPAt (fun o => do let _ ← rd o "_closed"; delP o) := refutedBy delP_iff me1 (dpWS (err "AttributeError"))
/-- exception() of a cancelled one is asked. -/
theorem delP_wrong2 : ¬Law DelPAt (fun o => hear "cancelled" no (delP o)) := refutedBy delP_iff me1 (dpWS (.ok (.obj 8)) yes yes)
/-- And that of one that still runs -/
theorem delP_wrong3 : ¬Law DelPAt (fun o => hear "done" yes (delP o)) := refutedBy delP_iff me1 (dpWS (.ok (.obj 8)) no)
theorem delP_wrong4 : ¬Law DelPAt (fun o => sk "exception" (delP o)) := refutedBy delP_iff me1 dpWS

/-! ### StreamWriter -/
def wiAS : WriterArgs := ⟨me1, .obj 4, .obj 5, .obj 3, .obj 2⟩
def wiWS (b : A := yes) : World := mW [("create_future", [o 8]), ("set_result", [ok])] [("_loop", o 2), ("_complete_fut", o 8)] [("isinstance", [b])]
theorem writerInit_wrong1 : ¬Law WriterInitAt (fun a => hear "isinstance" yes (writerInit a)) := refutedBy writerInit_iff wiAS (wiWS no)
/-- None is no reader. -/
theorem writerInit_wrong2 : ¬Law WriterInitAt (fun a => if a.reader = .none then fail assertN else writerInit a) := refutedBy writerInit_iff { wiAS with reader := .none } wiWS
/-- The future is left open. -/
theorem writerInit_wrong3 : ¬Law WriterInitAt (fun a => sk "set_result" (writerInit a)) := refutedBy writerInit_iff wiAS wiWS
theorem writerInit_wrong4 : ¬Law WriterInitAt (fun a => setTo "_protocol" .none (writerInit a)) := refutedBy writerInit_iff wiAS wiWS
def wrWS (r : A) : World := slW [("__class__", o 6), ("__name__", .ok (st "MyWriter")), ("_transport", int 4), ("_reader", r)]
/-- The name of the class is fixed. -/
theorem writerRepr_wrong1 : ¬Law WriterReprAt (fun o => seeA "__name__" (.ok (st "StreamWriter")) (writerRepr o)) := refutedBy writerRepr_iff me1 (wrWS ok)
/-- A reader that is None is written. -/
theorem writerRepr_wrong2 : ¬Law WriterReprAt (fun o => andV (st "<MyWriter transport=4 reader=None>") (writerRepr o)) := refutedBy writerRepr_iff me1 (wrWS ok)
/-- The reader is left out. -/
theorem writerRepr_wrong3 : ¬Law WriterReprAt (fun o => andV (st "<MyWriter transport=4>") (writerRepr o)) := refutedBy writerRepr_iff me1 (wrWS (int 3))
def wtWS : World := mW [("write", [int 3]), ("writelines", [int 3]), ("write_eof", [int 3]), ("can_write_eof", [int 3]), ("close", [int 3]), ("is_closing", [int 3]), ("get_extra_info", [int 3])] [("_transport", o 4)]
theorem transportW_wrong1 : ¬Law (ReadOfAt "_transport") (readOf "_protocol") := refutedBy readOf_iff me1 wtWS
theorem transportW_wrong2 : ¬Law (ReadOfAt "_transport") (fun _ => return .none) := refutedBy readOf_iff me1 wtWS
theorem transportW_wrong3 : ¬Law (ReadOfAt "_transport") (fun o => do let r ← me o "_transport"; return r) := refutedBy readOf_iff me1 wtWS
/-- What write() gives is given. -/
theorem writeT_wrong1 : ¬Law (WriteTAt "write") (fun a => askT "write" [a.2] a.1) := refutedBy writeT_iff (me1, .obj 2) wtWS
theorem writeT_wrong2 : ¬Law (WriteTAt "write") (writeT "writelines") := refutedBy writeT_iff (me1, .obj 2) wtWS
/-- Nothing is written for data that is false. -/
theorem writeT_wrong3 : ¬Law (WriteTAt "write") (fun a => if a.2 = bytesV [] then return .none else writeT "write" a) := refutedBy writeT_iff (me1, bytesV []) wtWS
theorem writelinesT_wrong1 : ¬Law (WriteTAt "writelines") (writeT "write") := refutedBy writeT_iff (me1, .obj 2) wtWS
theorem writelinesT_wrong2 : ¬Law (WriteTAt "writelines") (fun a => askT "writelines" [a.2] a.1) := refutedBy writeT_iff (me1, .obj 2) wtWS
/-- The members are read before. -/
theorem writelinesT_wrong3 : ¬Law (WriteTAt "writelines") (fun a => do let _ ← fn "iter" [a.2]; writeT "writelines" a) := refutedBy writeT_iff (me1, .obj 2) wtWS
theorem writeEof_wrong1 : ¬Law (AskT "write_eof" []) (fun o => andV .none (askT "write_eof" [] o)) := refutedBy askT_iff me1 wtWS
theorem writeEof_wrong2 : ¬Law (AskT "write_eof" []) (askT "close" []) := refutedBy askT_iff me1 wtWS
/-- Only a transport that can is asked. -/
theorem writeEof_wrong3 : ¬Law (AskT "write_eof" []) (fun o => do let _ ← askT "can_write_eof" [] o; askT "write_eof" [] o) := refutedBy askT_iff me1 wtWS
theorem canWriteEof_wrong1 : ¬Law (AskT "can_write_eof" []) (askT "write_eof" []) := refutedBy askT_iff me1 wtWS
theorem canWriteEof_wrong2 : ¬Law (AskT "can_write_eof" []) (fun _ => return .bool true) := refutedBy askT_iff me1 wtWS
/-- True or False is made of the answer. -/
theorem canWriteEof_wrong3 : ¬Law (AskT "can_write_eof" []) (fun o => do let v ← askT "can_write_eof" [] o; let b ← is v; return .bool b) := refutedBy askT_iff me1 wtWS
theorem closeT_wrong1 : ¬Law (AskT "close" []) (askT "abort" []) := refutedBy askT_iff me1 wtWS
theorem closeT_wrong2 : ¬Law (AskT "close" []) (fun o => andV .none (askT "close" [] o)) := refutedBy askT_iff me1 wtWS
/-- A second close() does nothing. -/
theorem closeT_wrong3 : ¬Law (AskT "close" []) (fun o => do if (← is (← askT "is_closing" [] o)) = true then return .none else askT "close" [] o) := refutedBy askT_iff me1 wtWS
theorem isClosingT_wrong1 : ¬Law (AskT "is_closing" []) (fun _ => return .bool false) := refutedBy askT_iff me1 wtWS
theorem isClosingT_wrong2 : ¬Law (AskT "is_closing" []) (askT "close" []) := refutedBy askT_iff me1 wtWS
theorem isClosingT_wrong3 : ¬Law (AskT "is_closing" []) (fun o => do let v ← askT "is_closing" [] o; let b ← is v; return .bool b) := refutedBy askT_iff me1 wtWS
/-- The default is dropped. -/
theorem extraW_wrong1 : ¬Law ExtraWAt (fun a => extraW (a.1, a.2.1, none)) := refutedBy extraW_iff (me1, st "x", some (.int 5)) wtWS
/-- It is not passed when it is left out. -/
theorem extraW_wrong2 : ¬Law ExtraWAt (fun a => if a.2.2 = none then askT "get_extra_info" [a.2.1] a.1 else extraW a) := refutedBy extraW_iff (me1, st "x", none) wtWS
theorem extraW_wrong3 : ¬Law ExtraWAt (fun a => andV .none (extraW a)) := refutedBy extraW_iff (me1, st "x", none) wtWS
def wcWS (r : A := int 5) : World := mW [("_get_close_waiter", [o 8])] [("_protocol", o 5)] [("await", [r])]
theorem waitClosed_wrong1 : ¬Law WaitClosedAt (fun o => sk "await" (waitClosed o)) := refutedBy waitClosed_iff me1 wcWS
theorem waitClosed_wrong2 : ¬Law WaitClosedAt (fun o => andV (.int 5) (waitClosed o)) := refutedBy waitClosed_iff me1 wcWS
/-- The error of the connection is dropped. -/
theorem waitClosed_wrong3 : ¬Law WaitClosedAt (fun o => passL "OSError" (waitClosed o)) := refutedBy waitClosed_iff me1 (wcWS ose)
theorem waitClosed_wrong4 : ¬Law WaitClosedAt (fun o => argM "_get_close_waiter" (fun _ => []) (waitClosed o)) := refutedBy waitClosed_iff me1 wcWS
def drWS (e : A := ok) (c : A := no) (r : A := ok) : World := mW [("exception", [e]), ("is_closing", [c]), ("_drain_helper", [o 9])] [("_reader", o 3), ("_transport", o 4), ("_protocol", o 5)] [("sleep", [o 8]), ("await", [r])]
/-- The exception of the reader is not raised. -/
theorem drainW_wrong1 : ¬Law DrainWAt (fun o => hear "exception" ok (drainW o)) := refutedBy drainW_iff me1 (drWS (.ok (excObj (builtinX "OSError" []))))
/-- No turn of the loop while the transport closes -/
theorem drainW_wrong2 : ¬Law DrainWAt (fun o => hear "is_closing" no (drainW o)) := refutedBy drainW_iff me1 (drWS ok yes)
theorem drainW_wrong3 : ¬Law DrainWAt (fun o => sk "_drain_helper" (drainW o)) := refutedBy drainW_iff me1 drWS
theorem drainW_wrong4 : ¬Law DrainWAt (fun o => argF "sleep" (fun _ => [.int 1]) (drainW o)) := refutedBy drainW_iff me1 (drWS ok yes)
theorem drainW_wrong5 : ¬Law DrainWAt (fun o => passL "OSError" (drainW o)) := refutedBy drainW_iff me1 (drWS ok no ose)
def tlAS : TlsArgs := ⟨me1, .obj 7, some (st "h"), some (.int 5), none⟩
def tlWS (c : A := ok) : World := mW [("drain", [o 8]), ("start_tls", [o 9]), ("_replace_transport", [ok])] [("_protocol", o 5), ("_client_connected_cb", c), ("_loop", o 2), ("_transport", o 4)] [("await", [ok, o 10])]
/-- Always the side of the client -/
theorem startTls_wrong1 : ¬Law StartTlsAt (fun a => seeA "_client_connected_cb" ok (startTls a)) := refutedBy startTls_iff tlAS (tlWS (o 6))
theorem startTls_wrong2 : ¬Law StartTlsAt (fun a => startTls { a with host := none }) := refutedBy startTls_iff tlAS tlWS
theorem startTls_wrong3 : ¬Law StartTlsAt (fun a => startTls { a with shake := a.shut, shut := a.shake }) := refutedBy startTls_iff tlAS tlWS
theorem startTls_wrong4 : ¬Law StartTlsAt (fun a => sk "drain" (startTls a)) := refutedBy startTls_iff tlAS tlWS
/-- The writer keeps the old transport. -/
theorem startTls_wrong5 : ¬Law StartTlsAt (fun a => ns "_transport" (startTls a)) := refutedBy startTls_iff tlAS tlWS
/-- The protocol keeps it. -/
theorem startTls_wrong6 : ¬Law StartTlsAt (fun a => sk "_replace_transport" (startTls a)) := refutedBy startTls_iff tlAS tlWS
def dwWS (c : A := no) (d : A := no) : World := mW [("is_closing", [c]), ("is_closed", [d]), ("close", [ok]), ("warn", [ok])] [("_transport", o 4), ("_loop", o 2)] [("repr", [.ok (st "<w>")])]
/-- The transport stays open. -/
theorem delW_wrong1 : ¬Law DelWAt (fun a => sk "close" (delW a)) := refutedBy delW_iff (me1, none) dwWS
/-- close() with a loop that is closed -/
theorem delW_wrong2 : ¬Law DelWAt (fun a => hear "is_closed" no (delW a)) := refutedBy delW_iff (me1, none) (dwWS no yes)
/-- A warning for one that is closed -/
theorem delW_wrong3 : ¬Law DelWAt (fun a => hear "is_closing" no (delW a)) := refutedBy delW_iff (me1, none) (dwWS yes)
/-- The argument is dropped. -/
theorem delW_wrong4 : ¬Law DelWAt (fun a => delW (a.1, none)) := refutedBy delW_iff (me1, some (.obj 6)) dwWS
theorem delW_wrong5 : ¬Law DelWAt (fun a => argM "warn" (fun l => l.take 1) (delW a)) := refutedBy delW_iff (me1, none) dwWS

/-! ### The openers -/
def opWS : World := mW [("create_connection", [o 8]), ("create_unix_connection", [o 8]), ("create_server", [o 8]), ("create_unix_server", [o 8])] [] [("events.get_running_loop", [o 2]), ("StreamReader", [o 3]), ("StreamReaderProtocol", [o 5]), ("await", [tuple [.obj 4, .obj 6]]), ("StreamWriter", [o 10])]
def ocAS : Option V × Option V × Option V × Names := (some (st "h"), some (.int 80), some (.int 9), [(cs "ssl", .bool true)])
/-- (writer, reader) -/
theorem openConn_wrong1 : ¬Law OpenConnAt (fun a => andV (V.list [.obj 10, .obj 3]) (openConn a)) := refutedBy openConn_iff ocAS opWS
/-- The limit is dropped. -/
theorem openConn_wrong2 : ¬Law OpenConnAt (fun a => openConn (a.1, a.2.1, none, a.2.2.2)) := refutedBy openConn_iff ocAS opWS
theorem openConn_wrong3 : ¬Law OpenConnAt (fun a => openConn (a.1, a.2.1, a.2.2.1, [])) := refutedBy openConn_iff ocAS opWS
/-- The limit 2 ** 15 when it is left out -/
theorem openConn_wrong4 : ¬Law OpenConnAt (fun a => openConn (a.1, a.2.1, some (dflt a.2.2.1 (.int 32768)), a.2.2.2)) := refutedBy openConn_iff (none, none, none, []) opWS
/-- 'localhost' when it is left out -/
theorem openConn_wrong5 : ¬Law OpenConnAt (fun a => openConn (some (dflt a.1 (st "localhost")), a.2)) := refutedBy openConn_iff (none, none, none, []) opWS
/-- The protocol of the loop, the second of the pair, is taken. -/
theorem openConn_wrong6 : ¬Law OpenConnAt (fun a => argF "StreamWriter" (fun l => [l.getD 0 .none, .obj 6] ++ l.drop 2) (openConn a)) := refutedBy openConn_iff ocAS opWS
def ouAS : Option V × Option V × Names := (some (st "/s"), some (.int 9), [(cs "ssl", .bool true)])
theorem openUnix_wrong1 : ¬Law OpenUnixAt (fun a => openBy "create_connection" ⟨[dflt a.1 .none], a.2.1, a.2.2⟩) := refutedBy openUnix_iff ouAS opWS
theorem openUnix_wrong2 : ¬Law OpenUnixAt (fun a => openUnix (a.1, none, a.2.2)) := refutedBy openUnix_iff ouAS opWS
theorem openUnix_wrong3 : ¬Law OpenUnixAt (fun a => openUnix (none, a.2)) := refutedBy openUnix_iff ouAS opWS
theorem openUnix_wrong4 : ¬Law OpenUnixAt (fun a => openUnix (a.1, a.2.1, [])) := refutedBy openUnix_iff ouAS opWS
theorem lamP_wrong1 : ¬Law LamPAt (fun _ => return .none) := refutedBy lamP_iff (.obj 5) opWS
/-- A new protocol for each call -/
theorem lamP_wrong2 : ¬Law LamPAt (fun _ => do let p ← fn "StreamReaderProtocol"; return p) := refutedBy lamP_iff (.obj 5) opWS
theorem lamP_wrong3 : ¬Law LamPAt (fun p => do let r ← app p []; return r) := refutedBy lamP_iff (.obj 5) opWS
def ssAS : V × Option V × Option V × Option V × Names := (.obj 7, some (st "h"), some (.int 80), some (.int 9), [(cs "ssl", .bool true)])
/-- The callback is dropped. -/
theorem startServer_wrong1 : ¬Law StartServerAt (fun a => startServer (.none, a.2)) := refutedBy startServer_iff ssAS opWS
theorem startServer_wrong2 : ¬Law StartServerAt (fun a => startServer (a.1, a.2.1, a.2.2.1, none, a.2.2.2.2)) := refutedBy startServer_iff ssAS opWS
/-- The server is not awaited. -/
theorem startServer_wrong3 : ¬Law StartServerAt (fun a => sk "await" (startServer a)) := refutedBy startServer_iff ssAS opWS
/-- The server is not given. -/
theorem startServer_wrong4 : ¬Law StartServerAt (fun a => andV .none (startServer a)) := refutedBy startServer_iff ssAS opWS
def suAS : V × Option V × Option V × Names := (.obj 7, some (st "/s"), some (.int 9), [(cs "backlog", .int 5)])
theorem startUnix_wrong1 : ¬Law StartUnixAt (fun a => startBy "create_server" a.1 ⟨[dflt a.2.1 .none], a.2.2.1, a.2.2.2⟩) := refutedBy startUnix_iff suAS opWS
theorem startUnix_wrong2 : ¬Law StartUnixAt (fun a => startUnix (a.1, a.2.1, a.2.2.1, [])) := refutedBy startUnix_iff suAS opWS
theorem startUnix_wrong3 : ¬Law StartUnixAt (fun a => startUnix (a.1, none, a.2.2)) := refutedBy startUnix_iff suAS opWS
theorem startUnix_wrong4 : ¬Law StartUnixAt (fun a => startUnix (a.1, a.2.1, some (dflt a.2.2.1 .none), a.2.2.2)) := refutedBy startUnix_iff (.obj 7, none, none, []) opWS
/-- The protocol gets no callback. -/
theorem factoryP_wrong1 : ¬Law FactoryPAt (fun a => argF "StreamReaderProtocol" (fun l => l.take 1) (factoryP a)) := refutedBy factoryP_iff (.obj 7, .int 9, .obj 2) opWS
theorem factoryP_wrong2 : ¬Law FactoryPAt (fun a => factoryP (a.1, .int 65536, a.2.2)) := refutedBy factoryP_iff (.obj 7, .int 9, .obj 2) opWS
/-- The reader is given. -/
theorem factoryP_wrong3 : ¬Law FactoryPAt (fun a => andV (.obj 3) (factoryP a)) := refutedBy factoryP_iff (.obj 7, .int 9, .obj 2) opWS
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
