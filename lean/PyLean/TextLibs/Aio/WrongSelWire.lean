import PyLean.TextLibs.Aio.SelGram
import PyLean.TextLibs.Aio.WrongSelTrans

/-! Lib/asyncio/selector_events.py, the transports of sockets and datagrams: wrong functions that the laws of Aio/SelWire.lean and Aio/SelGram.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The buffer is the object 80; send() and sendmsg() take 1 byte; nobody waits for an empty buffer. -/
def swW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := wtW (ms ++ [("send", [.ok (.int 1)]), ("sendmsg", [.ok (.int 1)]), ("sendto", [.ok (.int 2)]), ("popleft", [.ok (bytesV [1, 2])]), ("recv", [.ok (bytesV [7])]), ("recv_into", [.ok (.int 1)]), ("recvfrom", [.ok (V.list [bytesV [7], peer])]), ("get_buffer", [o 81]), ("eof_received", [nn]), ("create_future", [o 82])])
  (x ++ [("_buffer", o 80), ("_eof", no), ("_empty_waiter", nn), ("max_size", .ok (.int 9)), ("_header_size", .ok (.int 8)), ("_address", nn), ("_extra", o 19), ("_write_ready", o 83), ("_read_ready_cb", o 84)]) (fs ++ [("isinstance", [yes]), ("bool", [yes]), ("len", [.ok (.int 2)]), ("memoryview", [o 85]), ("[]", [o 86]), ("itertools.islice", [o 87]), ("bytes", [.ok (bytesV [1])])])
/-- The same with nothing in the buffer -/
def emW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := swW ms (x ++ [("_buffer", .ok .nil)]) fs
/-- There is something in the buffer, and after the sending there is nothing. -/
def onceW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := swW ms x (fs ++ [("bool", [yes, no])])
/-- The same; _empty_waiter is None when it is read first, and the future 82 later. -/
def laterW : World := match emW [] [("_empty_waiter", nn)] with
  | ⟨f, g⟩ => ⟨fun c s => if c.fn = cs "getattr" && (match c.args with | [_, .str n] => decide (n = cs "_empty_waiter") | _ => false) && s.log.any (fun d => d.fn = cs "getattr" && (match d.args with | [_, .str n] => decide (n = cs "_empty_waiter") | _ => false)) then (o 82, s.attrs) else f c s, g⟩
theorem swInit_wrong1 : ¬Law SwInit (fun a => sk "base_events._set_nodelay" (swInit a)) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
/-- Nobody learns that the connection is made. -/
theorem swInit_wrong2 : ¬Law SwInit (fun a => swInit { a with waiter := none }) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swInit_wrong3 : ¬Law SwInit (fun a => swInit { a with server := some (.obj 17) }) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swInit_wrong4 : ¬Law SwInit (fun a => ns "_eof" (swInit a)) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swInit_wrong5 : ¬Law SwInit (fun a => ns "_empty_waiter" (swInit a)) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swInit_wrong6 : ¬Law SwInit (fun a => asA "_write_sendmsg" "_write_send" (swInit a)) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swInit_wrong7 : ¬Law SwInit (fun a => andV (.int 1) (swInit a)) := refutedBy swInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, some (V.obj 88), none, none, none⟩ swW
theorem swSetProto_wrong1 : ¬Law SwSetProto (fun a => ns "_read_ready_cb" (swSetProto a)) := refutedBy swSetProto_iff (me1, V.obj 16) swW
theorem swSetProto_wrong2 : ¬Law SwSetProto (fun a => ns "_protocol" (swSetProto a)) := refutedBy swSetProto_iff (me1, V.obj 16) swW
theorem swSetProto_wrong3 : ¬Law SwSetProto (fun a => asA "_read_ready__get_buffer" "_read_ready__data_received" (swSetProto a)) := refutedBy swSetProto_iff (me1, V.obj 16) swW
theorem swSetProto_wrong4 : ¬Law SwSetProto (fun a => hear "isinstance" yes (swSetProto a)) := refutedBy swSetProto_iff (me1, V.obj 16) (swW [] [] [("isinstance", [no])])
theorem swReady_wrong1 : ¬Law SwReady (fun a => sk "_read_ready_cb" (swReady a)) := refutedBy swReady_iff me1 swW
theorem swReady_wrong2 : ¬Law SwReady (fun a => andV (.int 1) (swReady a)) := refutedBy swReady_iff me1 swW
theorem swReady_wrong3 : ¬Law SwReady (fun a => asA "_read_ready_cb" "_read_ready" (swReady a)) := refutedBy swReady_iff me1 swW
theorem swInto_wrong1 : ¬Law SwInto (fun a => sk "buffer_updated" (swInto a)) := refutedBy swInto_iff me1 swW
/-- The size of the buffer and not the number of bytes -/
theorem swInto_wrong2 : ¬Law SwInto (fun a => argM "buffer_updated" (fun _ => [.int 2]) (swInto a)) := refutedBy swInto_iff me1 swW
theorem swInto_wrong3 : ¬Law SwInto (fun a => argM "get_buffer" (fun _ => []) (swInto a)) := refutedBy swInto_iff me1 swW
theorem swInto_wrong4 : ¬Law SwInto (fun a => sk "_read_ready__on_eof" (swInto a)) := refutedBy swInto_iff me1 (swW [("recv_into", [.ok (.int 0)])])
theorem swInto_wrong5 : ¬Law SwInto (fun a => sk "_fatal_error" (swInto a)) := refutedBy swInto_iff me1 (swW [("recv_into", [ose])])
theorem swInto_wrong6 : ¬Law SwInto (fun a => seeA "_conn_lost" (.ok (.int 0)) (swInto a)) := refutedBy swInto_iff me1 (swW [] [("_conn_lost", .ok (.int 1))])
/-- An empty buffer is the end of the connection. -/
theorem swInto_wrong7 : ¬Law SwInto (fun a => sk "_fatal_error" (swInto a)) := refutedBy swInto_iff me1 (swW [] [] [("len", [.ok (.int 0)])])
theorem swInto_wrong8 : ¬Law SwInto (fun a => passL "KeyboardInterrupt" (swInto a)) := refutedBy swInto_iff me1 (swW [("get_buffer", [brk])])
theorem swRead_wrong1 : ¬Law SwRead (fun a => sk "data_received" (swRead a)) := refutedBy swRead_iff me1 swW
theorem swRead_wrong2 : ¬Law SwRead (fun a => argM "recv" (fun _ => [.int 1]) (swRead a)) := refutedBy swRead_iff me1 swW
theorem swRead_wrong3 : ¬Law SwRead (fun a => sk "_read_ready__on_eof" (swRead a)) := refutedBy swRead_iff me1 (swW [("recv", [.ok (bytesV [])])])
/-- The fault of a protocol is silent. -/
theorem swRead_wrong4 : ¬Law SwRead (fun a => sk "_fatal_error" (swRead a)) := refutedBy swRead_iff me1 (swW [("data_received", [ose])])
theorem swRead_wrong5 : ¬Law SwRead (fun a => seeA "_conn_lost" (.ok (.int 0)) (swRead a)) := refutedBy swRead_iff me1 (swW [] [("_conn_lost", .ok (.int 1))])
theorem swRead_wrong6 : ¬Law SwRead (fun a => do let _ ← (swRead a); return .int 1) := refutedBy swRead_iff me1 swW
theorem swEof_wrong1 : ¬Law SwEof (fun a => sk "close" (swEof a)) := refutedBy swEof_iff me1 swW
theorem swEof_wrong2 : ¬Law SwEof (fun a => sk "_remove_reader" (swEof a)) := refutedBy swEof_iff me1 (swW [("eof_received", [yes])])
/-- A protocol cannot keep the connection. -/
theorem swEof_wrong3 : ¬Law SwEof (fun a => hear "eof_received" nn (swEof a)) := refutedBy swEof_iff me1 (swW [("eof_received", [yes])])
theorem swEof_wrong4 : ¬Law SwEof (fun a => sk "logger.debug" (swEof a)) := refutedBy swEof_iff me1 swW
theorem swEof_wrong5 : ¬Law SwEof (fun a => sk "_fatal_error" (swEof a)) := refutedBy swEof_iff me1 (swW [("eof_received", [ose])])
theorem swWrite_wrong1 : ¬Law (SwWrite (cs "C")) (fun a => sk "send" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
theorem swWrite_wrong2 : ¬Law (SwWrite (cs "C")) (fun a => sk "_add_writer" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
/-- What was not sent is lost. -/
theorem swWrite_wrong3 : ¬Law (SwWrite (cs "C")) (fun a => sk "append" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
/-- The first byte is sent twice. -/
theorem swWrite_wrong4 : ¬Law (SwWrite (cs "C")) (fun a => argM "append" (fun _ => [bytesV [1, 2]]) (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
theorem swWrite_wrong5 : ¬Law (SwWrite (cs "C")) (fun a => ns "_buffer_size" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
theorem swWrite_wrong6 : ¬Law (SwWrite (cs "C")) (fun a => sk "_maybe_pause_protocol" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) emW
theorem swWrite_wrong7 : ¬Law (SwWrite (cs "C")) (fun a => seeA "_eof" no (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) (emW [] [("_eof", yes)])
theorem swWrite_wrong8 : ¬Law (SwWrite (cs "C")) (fun a => seeA "_empty_waiter" nn (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) (emW [] [("_empty_waiter", o 82)])
/-- It overtakes what waits in the buffer. -/
theorem swWrite_wrong9 : ¬Law (SwWrite (cs "C")) (fun a => seeA "_buffer" (.ok .nil) (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) swW
theorem swWrite_wrong10 : ¬Law (SwWrite (cs "C")) (fun a => sk "logger.warning" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) (emW [] [("_conn_lost", .ok (.int 5))])
theorem swWrite_wrong11 : ¬Law (SwWrite (cs "C")) (fun a => passL "TypeError" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, V.str (cs "a")) (emW [] [] [("isinstance", [no])])
theorem swWrite_wrong12 : ¬Law (SwWrite (cs "C")) (fun a => sk "_fatal_error" (swWrite (cs "C") a)) := refutedBy swWrite_iff (me1, bytesV [1, 2]) (emW [("send", [ose])])
theorem swParts_wrong1 : ¬Law SwParts (fun a => argF "itertools.islice" (fun l => l.take 1 ++ [.int 16]) (swParts a)) := refutedBy swParts_iff me1 swW
theorem swParts_wrong2 : ¬Law SwParts (fun a => sk "itertools.islice" (swParts a)) := refutedBy swParts_iff me1 swW
theorem swParts_wrong3 : ¬Law SwParts (fun a => andV (.obj 80) (swParts a)) := refutedBy swParts_iff me1 swW
theorem swSendMsg_wrong1 : ¬Law SwSendMsg (fun a => sk "sendmsg" (swSendMsg a)) := refutedBy swSendMsg_iff me1 onceW
theorem swSendMsg_wrong2 : ¬Law SwSendMsg (fun a => sk "_adjust_leftover_buffer" (swSendMsg a)) := refutedBy swSendMsg_iff me1 onceW
/-- A protocol that waits never goes on. -/
theorem swSendMsg_wrong3 : ¬Law SwSendMsg (fun a => sk "_maybe_resume_protocol" (swSendMsg a)) := refutedBy swSendMsg_iff me1 onceW
/-- The loop calls for ever. -/
theorem swSendMsg_wrong4 : ¬Law SwSendMsg (fun a => sk "_remove_writer" (swSendMsg a)) := refutedBy swSendMsg_iff me1 onceW
theorem swSendMsg_wrong5 : ¬Law SwSendMsg (fun a => sk "set_result" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [] [("_empty_waiter", o 82)])
theorem swSendMsg_wrong6 : ¬Law SwSendMsg (fun a => sk "_call_connection_lost" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [] [("_closing", yes)])
theorem swSendMsg_wrong7 : ¬Law SwSendMsg (fun a => sk "shutdown" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [] [("_eof", yes)])
theorem swSendMsg_wrong8 : ¬Law SwSendMsg (fun a => sk "_fatal_error" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [("sendmsg", [ose])])
theorem swSendMsg_wrong9 : ¬Law SwSendMsg (fun a => sk "set_exception" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [("sendmsg", [ose])] [("_empty_waiter", o 82)])
theorem swSendMsg_wrong10 : ¬Law SwSendMsg (fun a => sk "clear" (swSendMsg a)) := refutedBy swSendMsg_iff me1 (onceW [("sendmsg", [ose])])
theorem swSendMsg_wrong11 : ¬Law SwSendMsg (fun a => do match ← tryL (swSendMsg a) ["AssertionError"] with | .inl _ => return .none | .inr v => return v) := refutedBy swSendMsg_iff me1 emW
theorem swTrim_wrong1 : ¬Law SwTrim (fun a => swTrim (a.1, .int 2)) := refutedBy swTrim_iff (me1, V.int 3) swW
theorem swTrim_wrong2 : ¬Law SwTrim (fun a => ns "_buffer_size" (swTrim a)) := refutedBy swTrim_iff (me1, V.int 3) swW
theorem swTrim_wrong3 : ¬Law SwTrim (fun a => sk "appendleft" (swTrim a)) := refutedBy swTrim_iff (me1, V.int 3) swW
/-- Bytes are sent twice. -/
theorem swTrim_wrong4 : ¬Law SwTrim (fun a => argM "appendleft" (fun _ => [bytesV [1, 2]]) (swTrim a)) := refutedBy swTrim_iff (me1, V.int 3) swW
theorem swTrim_wrong5 : ¬Law SwTrim (fun a => sk "popleft" (swTrim a)) := refutedBy swTrim_iff (me1, V.int 2) swW
theorem swTrim_wrong6 : ¬Law SwTrim (fun a => andV (.int 1) (swTrim a)) := refutedBy swTrim_iff (me1, V.int 3) swW
theorem swSend_wrong1 : ¬Law SwSend (fun a => sk "send" (swSend a)) := refutedBy swSend_iff me1 onceW
/-- The rest of the part is lost. -/
theorem swSend_wrong2 : ¬Law SwSend (fun a => sk "appendleft" (swSend a)) := refutedBy swSend_iff me1 onceW
theorem swSend_wrong3 : ¬Law SwSend (fun a => argM "appendleft" (fun _ => [bytesV [1, 2]]) (swSend a)) := refutedBy swSend_iff me1 onceW
theorem swSend_wrong4 : ¬Law SwSend (fun a => ns "_buffer_size" (swSend a)) := refutedBy swSend_iff me1 onceW
theorem swSend_wrong5 : ¬Law SwSend (fun a => sk "_maybe_resume_protocol" (swSend a)) := refutedBy swSend_iff me1 onceW
/-- A part is lost when the socket would block. -/
theorem swSend_wrong6 : ¬Law SwSend (fun a => sk "appendleft" (swSend a)) := refutedBy swSend_iff me1 (onceW [("send", [blk])])
theorem swSend_wrong7 : ¬Law SwSend (fun a => sk "_fatal_error" (swSend a)) := refutedBy swSend_iff me1 (onceW [("send", [ose])])
theorem swSend_wrong8 : ¬Law SwSend (fun a => sk "_call_connection_lost" (swSend a)) := refutedBy swSend_iff me1 (onceW [] [("_closing", yes)])
theorem swSend_wrong9 : ¬Law SwSend (fun a => sk "shutdown" (swSend a)) := refutedBy swSend_iff me1 (onceW [] [("_eof", yes)])
theorem swWriteEof_wrong1 : ¬Law SwWriteEof (fun a => sk "shutdown" (swWriteEof a)) := refutedBy swWriteEof_iff me1 emW
theorem swWriteEof_wrong2 : ¬Law SwWriteEof (fun a => ns "_eof" (swWriteEof a)) := refutedBy swWriteEof_iff me1 emW
/-- The end is sent before the data. -/
theorem swWriteEof_wrong3 : ¬Law SwWriteEof (fun a => seeA "_buffer" (.ok .nil) (swWriteEof a)) := refutedBy swWriteEof_iff me1 swW
theorem swWriteEof_wrong4 : ¬Law SwWriteEof (fun a => seeA "_eof" no (swWriteEof a)) := refutedBy swWriteEof_iff me1 (emW [] [("_eof", yes)])
theorem swWriteEof_wrong5 : ¬Law SwWriteEof (fun a => argM "shutdown" (fun _ => [.int 2]) (swWriteEof a)) := refutedBy swWriteEof_iff me1 emW
theorem swLines_wrong1 : ¬Law SwLines (fun a => swLines (a.1, V.list [bytesV [1, 2]])) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong2 : ¬Law SwLines (fun a => sk "append" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong3 : ¬Law SwLines (fun a => sk "_write_ready" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong4 : ¬Law SwLines (fun a => sk "_add_writer" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong5 : ¬Law SwLines (fun a => sk "_maybe_pause_protocol" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong6 : ¬Law SwLines (fun a => ns "_buffer_size" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
/-- An empty part goes into the buffer too. -/
theorem swLines_wrong7 : ¬Law SwLines (fun a => swLines (a.1, V.list [bytesV [1, 2], bytesV [3], bytesV [3]])) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) swW
theorem swLines_wrong8 : ¬Law SwLines (fun a => seeA "_empty_waiter" nn (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) (swW [] [("_empty_waiter", o 82)])
theorem swLines_wrong9 : ¬Law SwLines (fun a => sk "logger.warning" (swLines a)) := refutedBy swLines_iff (me1, V.list [bytesV [1, 2], bytesV [], bytesV [3]]) (swW [] [("_conn_lost", .ok (.int 5))])
theorem swCan_wrong1 : ¬Law SwCan (fun a => return .bool false) := refutedBy swCan_iff me1 swW
theorem swCan_wrong2 : ¬Law SwCan (fun a => return .none) := refutedBy swCan_iff me1 swW
theorem swCan_wrong3 : ¬Law SwCan (fun a => do let b ← flagL a "_eof"; return .bool b) := refutedBy swCan_iff me1 swW
theorem swCan_wrong4 : ¬Law SwCan (fun a => me a "can_write_eof" [] []) := refutedBy swCan_iff me1 swW
/-- sendfile() waits for ever. -/
theorem swGone_wrong1 : ¬Law SwGone (fun a => sk "set_exception" (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [] [("_empty_waiter", o 82)])
theorem swGone_wrong2 : ¬Law SwGone (fun a => ns "_write_ready" (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [] [("_empty_waiter", o 82)])
theorem swGone_wrong3 : ¬Law SwGone (fun a => ns "_read_ready_cb" (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [] [("_empty_waiter", o 82)])
theorem swGone_wrong4 : ¬Law SwGone (fun a => argM "set_exception" (fun _ => [.none]) (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [] [("_empty_waiter", o 82)])
theorem swGone_wrong5 : ¬Law SwGone (fun a => sk "connection_lost" (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [] [("_empty_waiter", o 82)])
theorem swGone_wrong6 : ¬Law SwGone (fun a => sk "set_exception" (swGone a)) := refutedBy swGone_iff (me1, V.none) (swW [("connection_lost", [ose])] [("_empty_waiter", o 82)])
theorem swMakeWaiter_wrong1 : ¬Law SwMakeWaiter (fun a => sk "create_future" (swMakeWaiter a)) := refutedBy swMakeWaiter_iff me1 laterW
theorem swMakeWaiter_wrong2 : ¬Law SwMakeWaiter (fun a => ns "_empty_waiter" (swMakeWaiter a)) := refutedBy swMakeWaiter_iff me1 laterW
theorem swMakeWaiter_wrong3 : ¬Law SwMakeWaiter (fun a => sk "set_result" (swMakeWaiter a)) := refutedBy swMakeWaiter_iff me1 laterW
theorem swMakeWaiter_wrong4 : ¬Law SwMakeWaiter (fun a => andV .none (swMakeWaiter a)) := refutedBy swMakeWaiter_iff me1 laterW
theorem swMakeWaiter_wrong5 : ¬Law SwMakeWaiter (fun a => do match ← tryL (swMakeWaiter a) ["RuntimeError"] with | .inl _ => return .obj 82 | .inr v => return v) := refutedBy swMakeWaiter_iff me1 (emW [] [("_empty_waiter", o 82)])
theorem swReset_wrong1 : ¬Law SwReset (fun a => ns "_empty_waiter" (swReset a)) := refutedBy swReset_iff me1 swW
theorem swReset_wrong2 : ¬Law SwReset (fun a => setTo "_empty_waiter" (.bool false) (swReset a)) := refutedBy swReset_iff me1 swW
theorem swReset_wrong3 : ¬Law SwReset (fun a => andV (.int 1) (swReset a)) := refutedBy swReset_iff me1 swW
theorem swClose_wrong1 : ¬Law SwClose (fun a => ns "_read_ready_cb" (swClose a)) := refutedBy swClose_iff me1 emW
theorem swClose_wrong2 : ¬Law SwClose (fun a => ns "_closing" (swClose a)) := refutedBy swClose_iff me1 emW
theorem swClose_wrong3 : ¬Law SwClose (fun a => sk "_remove_reader" (swClose a)) := refutedBy swClose_iff me1 emW
theorem swClose_wrong4 : ¬Law SwClose (fun a => sk "_call_soon" (swClose a)) := refutedBy swClose_iff me1 emW
theorem swClose_wrong5 : ¬Law SwClose (fun a => seeA "_closing" no (swClose a)) := refutedBy swClose_iff me1 (emW [] [("_closing", yes)])
theorem sgInit_wrong1 : ¬Law SgInit (fun a => sgInit { a with waiter := none }) := refutedBy sgInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, none, some (V.obj 88), none⟩ swW
theorem sgInit_wrong2 : ¬Law SgInit (fun a => sgInit { a with address := some (dflt a.address peer) }) := refutedBy sgInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, none, some (V.obj 88), none⟩ swW
theorem sgInit_wrong3 : ¬Law SgInit (fun a => ns "_address" (sgInit a)) := refutedBy sgInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, none, some (V.obj 88), none⟩ swW
theorem sgInit_wrong4 : ¬Law SgInit (fun a => sk "getpeername" (sgInit a)) := refutedBy sgInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, none, some (V.obj 88), none⟩ swW
theorem sgInit_wrong5 : ¬Law SgInit (fun a => andV (.int 1) (sgInit a)) := refutedBy sgInit_iff ⟨me1, V.obj 14, V.obj 60, V.obj 16, none, some (V.obj 88), none⟩ swW
theorem sgRead_wrong1 : ¬Law SgRead (fun a => sk "datagram_received" (sgRead a)) := refutedBy sgRead_iff me1 swW
theorem sgRead_wrong2 : ¬Law SgRead (fun a => argM "datagram_received" (fun l => l.take 1) (sgRead a)) := refutedBy sgRead_iff me1 swW
theorem sgRead_wrong3 : ¬Law SgRead (fun a => sk "error_received" (sgRead a)) := refutedBy sgRead_iff me1 (swW [("recvfrom", [ose])])
theorem sgRead_wrong4 : ¬Law SgRead (fun a => sk "_fatal_error" (sgRead a)) := refutedBy sgRead_iff me1 (swW [("recvfrom", [oops "ValueError"])])
/-- An empty datagram is the end. -/
theorem sgRead_wrong5 : ¬Law SgRead (fun a => do let _ ← (sgRead a); me a "close" [] []) := refutedBy sgRead_iff me1 (swW [("recvfrom", [.ok (V.list [bytesV [], peer])])])
theorem sgRead_wrong6 : ¬Law SgRead (fun a => seeA "_conn_lost" (.ok (.int 0)) (sgRead a)) := refutedBy sgRead_iff me1 (swW [] [("_conn_lost", .ok (.int 1))])
theorem sgSend_wrong1 : ¬Law (SgSend (cs "C")) (fun a => sk "send" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [] [("_address", nn)])
theorem sgSend_wrong2 : ¬Law (SgSend (cs "C")) (fun a => sgSend (cs "C") (a.1, a.2.1, none)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [] [("_address", nn)] [("bool", [no])])
theorem sgSend_wrong3 : ¬Law (SgSend (cs "C")) (fun a => sgSend (cs "C") (a.1, a.2.1, some (dflt a.2.2 peer))) := refutedBy sgSend_iff (me1, bytesV [1, 2], none) (emW [] [("_address", nn)] [("bool", [no])])
/-- The datagram is lost when the socket would block. -/
theorem sgSend_wrong4 : ¬Law (SgSend (cs "C")) (fun a => sk "append" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [("send", [blk])] [("_address", nn)])
theorem sgSend_wrong5 : ¬Law (SgSend (cs "C")) (fun a => sk "_add_writer" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [("send", [blk])] [("_address", nn)])
theorem sgSend_wrong6 : ¬Law (SgSend (cs "C")) (fun a => sk "error_received" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [("send", [ose])] [("_address", nn)])
theorem sgSend_wrong7 : ¬Law (SgSend (cs "C")) (fun a => passL "ValueError" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [] [("_address", .ok (V.list [st "h", .int 81]))])
theorem sgSend_wrong8 : ¬Law (SgSend (cs "C")) (fun a => argM "append" (fun _ => [V.list [bytesV [1, 2], .none]]) (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (swW [] [("_address", nn)])
theorem sgSend_wrong9 : ¬Law (SgSend (cs "C")) (fun a => ns "_buffer_size" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (swW [] [("_address", nn)])
theorem sgSend_wrong10 : ¬Law (SgSend (cs "C")) (fun a => sk "_fatal_error" (sgSend (cs "C") a)) := refutedBy sgSend_iff (me1, bytesV [1, 2], some peer) (emW [("send", [oops "ValueError"])] [("_address", nn)])
theorem sgNext_wrong1 : ¬Law SgNext (fun a => sk "sendto" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])])])
theorem sgNext_wrong2 : ¬Law SgNext (fun a => ns "_buffer_size" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])])])
theorem sgNext_wrong3 : ¬Law SgNext (fun a => sk "_maybe_resume_protocol" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])])])
theorem sgNext_wrong4 : ¬Law SgNext (fun a => sk "_remove_writer" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])])])
theorem sgNext_wrong5 : ¬Law SgNext (fun a => sk "appendleft" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])]), ("sendto", [blk])])
theorem sgNext_wrong6 : ¬Law SgNext (fun a => sk "error_received" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])]), ("sendto", [ose])])
theorem sgNext_wrong7 : ¬Law SgNext (fun a => sk "_call_connection_lost" (sgNext a)) := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])])] [("_closing", yes)])
/-- The body, but for the exception that is handled when `_buffer_size += ...` is asked of an object -/
def sgTurnOld (o : V) (_ : Unit) : L (Unit ⊕ Bool) := do let b ← flagL o "_buffer"; if b = true then do let q ← rd o "_buffer"; let p ← me q "popleft" [] []; let l ← lift (unpackS 2 p); let _ ← sgSize "-=" [] o (nthV l 0); match ← tryL (α := V) (sgPut o (nthV l 0) (nthV l 1) >>= fun r => return r) ["BaseException"] with | .inl e => (do if blocksX e = true then do let q ← rd o "_buffer"; let _ ← me q "appendleft" [V.list [nthV l 0, nthV l 1]] (handling e); let _ ← sgSize "+=" [] o (nthV l 0); return .inr true else do if e.is "OSError" = true then do let _ ← sgLost o e; return .inr false else do let _ ← swFatal "Fatal write error on datagram transport" o e; return .inr false) | .inr _v => (return .inl ()) else return .inr true
def sgNextOld (o : V) : L V := do let r ← loop (sgTurnOld o) (); if r = true then do let _ ← me o "_maybe_resume_protocol" [] []; let b ← flagL o "_buffer"; if b = true then return .none else do let _ ← stQuiet "_remove_writer" o; let c ← flagL o "_closing"; if c = true then do let _ ← me o "_call_connection_lost" [.none] []; return .none else return .none else return .none
theorem sgNext_wrong8 : ¬Law SgNext sgNextOld := refutedBy sgNext_iff me1 (onceW [("popleft", [.ok (V.list [bytesV [1, 2], peer])]), ("sendto", [blk]), ("-=", [o 71]), ("+=", [o 72])] [("_buffer_size", o 70)])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
