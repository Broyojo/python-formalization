import PyLean.TextLibs.Aio.UnixWrite
import PyLean.TextLibs.Aio.WrongUnixSig

/-! Lib/asyncio/unix_events.py, the transports of pipes: wrong functions that the laws of Aio/UnixRead.lean and Aio/UnixWrite.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The loop is the object 14, the pipe 60, the protocol 16 and the buffer 65, which is empty; the pipe is a FIFO. -/
def upW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := usW (ms ++ [("get_debug", [yes]), ("is_reading", [yes]), ("get_write_buffer_size", [.ok (.int 0)]), ("fileno", [.ok (.int 5)])])
  (x ++ [("_loop", o 14), ("_pipe", o 60), ("_protocol", o 16), ("_fileno", .ok (.int 5)), ("_buffer", o 65), ("_conn_lost", .ok (.int 0)), ("_closing", no), ("_paused", no), ("_extra", o 19), ("_selector", o 18), ("st_mode", .ok (.int 4480)), ("st_nlink", .ok (.int 1)), ("events", .ok (.int 1)), ("max_size", .ok (.int 262144)), ("platform", .ok (st "linux"))])
  (fs ++ [("format", [.ok (st "5")]), ("stat.S_ISFIFO", [yes]), ("stat.S_ISSOCK", [no]), ("stat.S_ISCHR", [no]), ("os.fstat", [o 66]), ("bytearray", [o 65]), ("bool", [no]), ("os.read", [.ok (bytesV (cs "ab"))]), ("os.write", [.ok (.int 2)]), ("len", [.ok (.int 2)]), ("isinstance", [yes, no]), ("memoryview", [o 67]), ("[]", [o 68]), ("+=", [o 65])])
/-- The same with something in the buffer -/
def upF (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := upW ms x (fs ++ [("bool", [yes])])
def upA : PipeInitBy := ⟨me1, .obj 14, .obj 60, .obj 16, some (.obj 17), none⟩
/-- The loop stops in os.read(). -/
theorem urInit_wrong1 : ¬Law UrInit (fun a => sk "os.set_blocking" (urInit a)) := refutedBy urInit_iff upA upW
theorem urInit_wrong2 : ¬Law UrInit (fun a => argF "os.set_blocking" (fun _ => [.int 5, .bool true]) (urInit a)) := refutedBy urInit_iff upA upW
theorem urInit_wrong3 : ¬Law UrInit (fun a => urInit { a with waiter := none }) := refutedBy urInit_iff upA upW
theorem urInit_wrong4 : ¬Law UrInit (fun a => urInit { a with extra := none }) := refutedBy urInit_iff ({ upA with extra := some (.obj 19) }) upW
theorem urInit_wrong5 : ¬Law UrInit (fun a => passL "ValueError" (urInit a)) := refutedBy urInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no])])
/-- A pipe that is refused is closed by __del__(). -/
theorem urInit_wrong6 : ¬Law UrInit (fun a => ns "_pipe" (urInit a)) := refutedBy urInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no])])
/-- A terminal is refused. -/
theorem urInit_wrong7 : ¬Law UrInit (fun a => hear "stat.S_ISCHR" no (urInit a)) := refutedBy urInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no]), ("stat.S_ISCHR", [yes])])
theorem urInit_wrong8 : ¬Law UrInit (fun a => ns "_paused" (urInit a)) := refutedBy urInit_iff upA upW
theorem urAdd_wrong1 : ¬Law UrAdd (fun a => sk "_add_reader" (urAdd a)) := refutedBy urAdd_iff (me1, V.int 5, V.obj 23) upW
theorem urAdd_wrong2 : ¬Law UrAdd (fun a => hear "is_reading" yes (urAdd a)) := refutedBy urAdd_iff (me1, V.int 5, V.obj 23) (upW [("is_reading", [no])])
theorem urAdd_wrong3 : ¬Law UrAdd (fun a => urAdd (a.1, .int 6, a.2.2)) := refutedBy urAdd_iff (me1, V.int 5, V.obj 23) upW
theorem urReading_wrong1 : ¬Law UrReading (fun a => seeA "_paused" no (urReading a)) := refutedBy urReading_iff me1 (upW [] [("_paused", yes)])
theorem urReading_wrong2 : ¬Law UrReading (fun a => seeA "_closing" no (urReading a)) := refutedBy urReading_iff me1 (upW [] [("_closing", yes)])
theorem urReading_wrong3 : ¬Law UrReading (fun a => andV (.bool false) (urReading a)) := refutedBy urReading_iff me1 upW
theorem urRepr_wrong1 : ¬Law UrRepr (fun a => seeA "_pipe" nn (urRepr a)) := refutedBy urRepr_iff me1 upW
theorem urRepr_wrong2 : ¬Law UrRepr (fun a => seeA "_closing" yes (urRepr a)) := refutedBy urRepr_iff me1 upW
theorem urRepr_wrong3 : ¬Law UrRepr (fun a => seeA "_selector" nn (urRepr a)) := refutedBy urRepr_iff me1 upW
theorem urRepr_wrong4 : ¬Law UrRepr (fun a => seeA "events" (.ok (.int 0)) (urRepr a)) := refutedBy urRepr_iff me1 (upW [] [("events", .ok (.int 1))] [("bool", [yes])])
theorem urReady_wrong1 : ¬Law UrReady (fun a => sk "data_received" (urReady a)) := refutedBy urReady_iff me1 upW
theorem urReady_wrong2 : ¬Law UrReady (fun a => argM "data_received" (fun _ => [bytesV []]) (urReady a)) := refutedBy urReady_iff me1 upW
theorem urReady_wrong3 : ¬Law UrReady (fun a => argF "os.read" (fun l => l.take 1 ++ [.int 100]) (urReady a)) := refutedBy urReady_iff me1 upW
theorem urReady_wrong4 : ¬Law UrReady (fun a => sk "_fatal_error" (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [ose])])
theorem urReady_wrong5 : ¬Law UrReady (fun a => argM "_fatal_error" (fun l => l.take 1) (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [ose])])
/-- Nothing to read is an error. -/
theorem urReady_wrong6 : ¬Law UrReady (fun a => do match ← tryL (urReady a) ["X"] with | .inl _ => return .none | .inr v => do let _ ← me a "_fatal_error" [oseV] []; return v) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [oops "BlockingIOError" ["OSError"]])])
theorem urReady_wrong7 : ¬Law UrReady (fun a => ns "_closing" (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [.ok (bytesV [])])])
/-- The loop turns for ever at the end of the file. -/
theorem urReady_wrong8 : ¬Law UrReady (fun a => sk "_remove_reader" (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [.ok (bytesV [])])])
theorem urReady_wrong9 : ¬Law UrReady (fun a => asA "eof_received" "connection_lost" (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [.ok (bytesV [])])])
theorem urReady_wrong10 : ¬Law UrReady (fun a => sk "logger.info" (urReady a)) := refutedBy urReady_iff me1 (upW [] [] [("os.read", [.ok (bytesV [])]), ("bool", [yes])])
theorem urPause_wrong1 : ¬Law UrPause (fun a => ns "_paused" (urPause a)) := refutedBy urPause_iff me1 upW
theorem urPause_wrong2 : ¬Law UrPause (fun a => sk "_remove_reader" (urPause a)) := refutedBy urPause_iff me1 upW
theorem urPause_wrong3 : ¬Law UrPause (fun a => hear "is_reading" yes (urPause a)) := refutedBy urPause_iff me1 (upW [("is_reading", [no])])
theorem urResume_wrong1 : ¬Law UrResume (fun a => ns "_paused" (urResume a)) := refutedBy urResume_iff me1 (upW [] [("_paused", yes)])
theorem urResume_wrong2 : ¬Law UrResume (fun a => sk "_add_reader" (urResume a)) := refutedBy urResume_iff me1 (upW [] [("_paused", yes)])
theorem urResume_wrong3 : ¬Law UrResume (fun a => seeA "_closing" no (urResume a)) := refutedBy urResume_iff me1 (upW [] [("_paused", yes), ("_closing", yes)])
theorem urResume_wrong4 : ¬Law UrResume (fun a => seeA "_paused" yes (urResume a)) := refutedBy urResume_iff me1 upW
theorem urSetProto_wrong1 : ¬Law UrSetProto (fun a => ns "_protocol" (urSetProto a)) := refutedBy urSetProto_iff (me1, V.obj 5) upW
theorem urSetProto_wrong2 : ¬Law UrSetProto (fun a => urSetProto (a.1, .none)) := refutedBy urSetProto_iff (me1, V.obj 5) upW
theorem urSetProto_wrong3 : ¬Law UrSetProto (fun a => andV a.2 (urSetProto a)) := refutedBy urSetProto_iff (me1, V.obj 5) upW
theorem urClose_wrong1 : ¬Law UrClose (fun a => sk "_close" (urClose a)) := refutedBy urClose_iff me1 upW
theorem urClose_wrong2 : ¬Law UrClose (fun a => seeA "_closing" no (urClose a)) := refutedBy urClose_iff me1 (upW [] [("_closing", yes)])
theorem urClose_wrong3 : ¬Law UrClose (fun a => argM "_close" (fun _ => []) (urClose a)) := refutedBy urClose_iff me1 upW
theorem urDel_wrong1 : ¬Law UrDel (fun a => sk "warnings.warn" (urDel a)) := refutedBy urDel_iff (me1, none) upW
/-- The descriptor stays open. -/
theorem urDel_wrong2 : ¬Law UrDel (fun a => sk "close" (urDel a)) := refutedBy urDel_iff (me1, none) upW
theorem urDel_wrong3 : ¬Law UrDel (fun a => seeA "_pipe" (o 60) (urDel a)) := refutedBy urDel_iff (me1, none) (upW [] [("_pipe", nn)])
theorem urDel_wrong4 : ¬Law UrDel (fun a => urDel (a.1, none)) := refutedBy urDel_iff (me1, some (V.obj 9)) upW
theorem urDel_wrong5 : ¬Law UrDel (fun a => nk "warnings.warn" (urDel a)) := refutedBy urDel_iff (me1, none) upW
theorem urFatal_wrong1 : ¬Law UrFatal (fun a => hear "errno" (.ok (.int 5)) (urFatal a)) := refutedBy urFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upW
theorem urFatal_wrong2 : ¬Law UrFatal (fun a => sk "call_exception_handler" (urFatal a)) := refutedBy urFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upW
theorem urFatal_wrong3 : ¬Law UrFatal (fun a => sk "_close" (urFatal a)) := refutedBy urFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upW
theorem urFatal_wrong4 : ¬Law UrFatal (fun a => urFatal (a.1, a.2.1, some (st "Fatal error on transport"))) := refutedBy urFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upW
theorem urFatal_wrong5 : ¬Law UrFatal (fun a => sk "call_exception_handler" (urFatal a)) := refutedBy urFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) upW
theorem urShut_wrong1 : ¬Law UrShut (fun a => ns "_closing" (urShut a)) := refutedBy urShut_iff (me1, V.none) upW
theorem urShut_wrong2 : ¬Law UrShut (fun a => sk "_remove_reader" (urShut a)) := refutedBy urShut_iff (me1, V.none) upW
theorem urShut_wrong3 : ¬Law UrShut (fun a => sk "call_soon" (urShut a)) := refutedBy urShut_iff (me1, V.none) upW
theorem urShut_wrong4 : ¬Law UrShut (fun a => urShut (a.1, oseV)) := refutedBy urShut_iff (me1, V.none) upW
theorem urGone_wrong1 : ¬Law UrGone (fun a => sk "connection_lost" (urGone a)) := refutedBy urGone_iff (me1, V.none) upW
/-- A protocol that raises leaves the pipe open. -/
theorem urGone_wrong2 : ¬Law UrGone (fun a => sk "close" (urGone a)) := refutedBy urGone_iff (me1, V.none) (upW [("connection_lost", [oops "ValueError"])])
theorem urGone_wrong3 : ¬Law UrGone (fun a => ns "_loop" (urGone a)) := refutedBy urGone_iff (me1, V.none) upW
theorem urGone_wrong4 : ¬Law UrGone (fun a => passL "ValueError" (urGone a)) := refutedBy urGone_iff (me1, V.none) (upW [("connection_lost", [oops "ValueError"])])
theorem urGone_wrong5 : ¬Law UrGone (fun a => urGone (a.1, .none)) := refutedBy urGone_iff (me1, oseV) upW
theorem uwInit_wrong1 : ¬Law UwInit (fun a => sk "os.set_blocking" (uwInit a)) := refutedBy uwInit_iff upA upW
theorem uwInit_wrong2 : ¬Law UwInit (fun a => uwInit { a with waiter := none }) := refutedBy uwInit_iff upA upW
theorem uwInit_wrong3 : ¬Law UwInit (fun a => passL "ValueError" (uwInit a)) := refutedBy uwInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no])])
/-- The text of the other transport -/
theorem uwInit_wrong4 : ¬Law UwInit (fun a => do match ← tryL (uwInit a) ["ValueError"] with | .inl _ => fail (valueE "Pipe transport is for pipes/sockets only.") | .inr v => return v) := refutedBy uwInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no])])
/-- No reader: the end of the other side is not seen. -/
theorem uwInit_wrong5 : ¬Law UwInit (fun a => seeA "platform" (.ok (st "aix")) (uwInit a)) := refutedBy uwInit_iff upA upW
/-- A named FIFO of macOS gets a reader. -/
theorem uwInit_wrong6 : ¬Law UwInit (fun a => seeA "platform" (.ok (st "linux")) (uwInit a)) := refutedBy uwInit_iff upA (upW [] [("platform", .ok (st "darwin"))])
theorem uwInit_wrong7 : ¬Law UwInit (fun a => seeA "st_nlink" (.ok (.int 1)) (uwInit a)) := refutedBy uwInit_iff upA (upW [] [("platform", .ok (st "darwin")), ("st_nlink", .ok (.int 0))])
/-- A terminal gets a reader. -/
theorem uwInit_wrong8 : ¬Law UwInit (fun a => hear "stat.S_ISFIFO" yes (uwInit a)) := refutedBy uwInit_iff upA (upW [] [] [("stat.S_ISFIFO", [no]), ("stat.S_ISCHR", [yes])])
theorem uwRepr_wrong1 : ¬Law UwRepr (fun a => seeA "_pipe" nn (uwRepr a)) := refutedBy uwRepr_iff me1 upW
theorem uwRepr_wrong2 : ¬Law UwRepr (fun a => hear "get_write_buffer_size" (.ok (.int 7)) (argF "format" (fun _ => [.int 0]) (uwRepr a))) := refutedBy uwRepr_iff me1 upW
theorem uwRepr_wrong3 : ¬Law UwRepr (fun a => seeA "_selector" nn (uwRepr a)) := refutedBy uwRepr_iff me1 upW
theorem uwRepr_wrong4 : ¬Law UwRepr (fun a => urRepr a) := refutedBy uwRepr_iff me1 upW
theorem uwSize_wrong1 : ¬Law UwSize (fun a => andV (.int 0) (uwSize a)) := refutedBy uwSize_iff me1 upW
theorem uwSize_wrong2 : ¬Law UwSize (fun a => seeA "_buffer" (.ok (V.list [])) (uwSize a)) := refutedBy uwSize_iff me1 upW
theorem uwSize_wrong3 : ¬Law UwSize (fun a => uwSize (.obj 2)) := refutedBy uwSize_iff me1 upW
theorem uwReady_wrong1 : ¬Law UwReady (fun a => sk "_close" (uwReady a)) := refutedBy uwReady_iff me1 upW
theorem uwReady_wrong2 : ¬Law UwReady (fun a => hear "bool" no (uwReady a)) := refutedBy uwReady_iff me1 upF
/-- What is lost is not told. -/
theorem uwReady_wrong3 : ¬Law UwReady (fun a => argM "_close" (fun _ => []) (uwReady a)) := refutedBy uwReady_iff me1 upF
theorem uwReady_wrong4 : ¬Law UwReady (fun a => sk "logger.info" (uwReady a)) := refutedBy uwReady_iff me1 upF
theorem uwWrite_wrong1 : ¬Law UwWrite (fun a => sk "os.write" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) upW
theorem uwWrite_wrong2 : ¬Law UwWrite (fun a => uwWrite (a.1, bytesV [])) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) upW
theorem uwWrite_wrong3 : ¬Law UwWrite (fun a => passL "AssertionError" (uwWrite a)) := refutedBy uwWrite_iff (me1, st "ab") (upW [] [] [("isinstance", [no])])
/-- Bytes are wrapped too. -/
theorem uwWrite_wrong4 : ¬Law UwWrite (fun a => hear "isinstance" yes (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) upW
theorem uwWrite_wrong5 : ¬Law UwWrite (fun a => sk "logger.warning" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [("_conn_lost", .ok (.int 5))])
theorem uwWrite_wrong6 : ¬Law UwWrite (fun a => seeA "_conn_lost" (.ok (.int 5)) (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [("_conn_lost", .ok (.int 4))])
theorem uwWrite_wrong7 : ¬Law UwWrite (fun a => ns "_conn_lost" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [("_conn_lost", .ok (.int 1))])
theorem uwWrite_wrong8 : ¬Law UwWrite (fun a => seeA "_closing" no (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [("_closing", yes)])
/-- What is written overtakes the buffer. -/
theorem uwWrite_wrong9 : ¬Law UwWrite (fun a => hear "bool" no (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) upF
/-- The rest is never sent. -/
theorem uwWrite_wrong10 : ¬Law UwWrite (fun a => sk "_add_writer" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [.ok (.int 1)])])
/-- All is sent again. -/
theorem uwWrite_wrong11 : ¬Law UwWrite (fun a => argF "[]" (fun l => [l.headD .none, restOf (.int 0)]) (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [.ok (.int 1)])])
theorem uwWrite_wrong12 : ¬Law UwWrite (fun a => sk "_maybe_pause_protocol" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [.ok (.int 1)])])
theorem uwWrite_wrong13 : ¬Law UwWrite (fun a => sk "_fatal_error" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [ose])])
theorem uwWrite_wrong14 : ¬Law UwWrite (fun a => passL "KeyboardInterrupt" (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [brk])])
theorem uwWrite_wrong15 : ¬Law UwWrite (fun a => hear "os.write" (.ok (.int 2)) (uwWrite a)) := refutedBy uwWrite_iff (me1, bytesV (cs "ab")) (upW [] [] [("os.write", [oops "BlockingIOError" ["OSError"]])])
/-- What is sent is sent again. -/
theorem uwNext_wrong1 : ¬Law UwNext (fun a => sk "clear" (uwNext a)) := refutedBy uwNext_iff me1 upF
theorem uwNext_wrong2 : ¬Law UwNext (fun a => sk "_remove_writer" (uwNext a)) := refutedBy uwNext_iff me1 upF
theorem uwNext_wrong3 : ¬Law UwNext (fun a => sk "_maybe_resume_protocol" (uwNext a)) := refutedBy uwNext_iff me1 upF
theorem uwNext_wrong4 : ¬Law UwNext (fun a => sk "del []" (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [] [("os.write", [.ok (.int 1)])])
theorem uwNext_wrong5 : ¬Law UwNext (fun a => seeA "_closing" no (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [("_closing", yes)])
theorem uwNext_wrong6 : ¬Law UwNext (fun a => sk "_call_connection_lost" (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [("_closing", yes)])
theorem uwNext_wrong7 : ¬Law UwNext (fun a => passL "AssertionError" (uwNext a)) := refutedBy uwNext_iff me1 upW
theorem uwNext_wrong8 : ¬Law UwNext (fun a => sk "_remove_writer" (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [] [("os.write", [ose])])
theorem uwNext_wrong9 : ¬Law UwNext (fun a => ns "_conn_lost" (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [] [("os.write", [ose])])
theorem uwNext_wrong10 : ¬Law UwNext (fun a => sk "_fatal_error" (uwNext a)) := refutedBy uwNext_iff me1 (upF [] [] [("os.write", [ose])])
theorem uwCan_wrong1 : ¬Law UwCan (fun a => return .bool false) := refutedBy uwCan_iff me1 upW
theorem uwCan_wrong2 : ¬Law UwCan (fun a => return .none) := refutedBy uwCan_iff me1 upW
theorem uwCan_wrong3 : ¬Law UwCan (fun a => fail notImplX) := refutedBy uwCan_iff me1 upW
theorem uwEof_wrong1 : ¬Law UwEof (fun a => ns "_closing" (uwEof a)) := refutedBy uwEof_iff me1 (upW [] [] [("bool", [yes, no])])
theorem uwEof_wrong2 : ¬Law UwEof (fun a => sk "call_soon" (uwEof a)) := refutedBy uwEof_iff me1 (upW [] [] [("bool", [yes, no])])
/-- The end is planned while there is something in the buffer. -/
theorem uwEof_wrong3 : ¬Law UwEof (fun a => do let v ← (uwEof a); let _ ← urLeave a .none; return v) := refutedBy uwEof_iff me1 upF
theorem uwEof_wrong4 : ¬Law UwEof (fun a => seeA "_closing" no (uwEof a)) := refutedBy uwEof_iff me1 (upW [] [("_closing", yes)])
theorem uwEof_wrong5 : ¬Law UwEof (fun a => passL "AssertionError" (uwEof a)) := refutedBy uwEof_iff me1 (upW [] [("_pipe", nn)])
theorem uwClose_wrong1 : ¬Law UwClose (fun a => sk "write_eof" (uwClose a)) := refutedBy uwClose_iff me1 upW
theorem uwClose_wrong2 : ¬Law UwClose (fun a => seeA "_pipe" (o 60) (uwClose a)) := refutedBy uwClose_iff me1 (upW [] [("_pipe", nn)])
theorem uwClose_wrong3 : ¬Law UwClose (fun a => seeA "_closing" no (uwClose a)) := refutedBy uwClose_iff me1 (upW [] [("_closing", yes)])
/-- What is in the buffer is lost. -/
theorem uwClose_wrong4 : ¬Law UwClose (fun a => asA "write_eof" "abort" (uwClose a)) := refutedBy uwClose_iff me1 upW
theorem uwAbort_wrong1 : ¬Law UwAbort (fun a => sk "_close" (uwAbort a)) := refutedBy uwAbort_iff me1 upW
theorem uwAbort_wrong2 : ¬Law UwAbort (fun a => argM "_close" (fun _ => []) (uwAbort a)) := refutedBy uwAbort_iff me1 upW
/-- What is in the buffer is sent first. -/
theorem uwAbort_wrong3 : ¬Law UwAbort (fun a => asA "_close" "close" (uwAbort a)) := refutedBy uwAbort_iff me1 upW
theorem uwFatal_wrong1 : ¬Law UwFatal (fun a => sk "_close" (uwFatal a)) := refutedBy uwFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upF
/-- Each OSError but EIO goes to the exception handler. -/
theorem uwFatal_wrong2 : ¬Law UwFatal (fun a => urFatal a) := refutedBy uwFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upF
theorem uwFatal_wrong3 : ¬Law UwFatal (fun a => sk "logger.debug" (uwFatal a)) := refutedBy uwFatal_iff (me1, builtinX "OSError" [] (cs "x"), none) upF
theorem uwFatal_wrong4 : ¬Law UwFatal (fun a => sk "call_exception_handler" (uwFatal a)) := refutedBy uwFatal_iff (me1, builtinX "ValueError" [] (cs "x"), none) upF
theorem uwShut_wrong1 : ¬Law UwShut (fun a => ns "_closing" (uwShut a)) := refutedBy uwShut_iff (me1, none) upF
theorem uwShut_wrong2 : ¬Law UwShut (fun a => sk "_remove_writer" (uwShut a)) := refutedBy uwShut_iff (me1, none) upF
theorem uwShut_wrong3 : ¬Law UwShut (fun a => sk "clear" (uwShut a)) := refutedBy uwShut_iff (me1, none) upF
theorem uwShut_wrong4 : ¬Law UwShut (fun a => sk "_remove_reader" (uwShut a)) := refutedBy uwShut_iff (me1, none) upF
theorem uwShut_wrong5 : ¬Law UwShut (fun a => uwShut (a.1, none)) := refutedBy uwShut_iff (me1, some oseV) upF
theorem uwShut_wrong6 : ¬Law UwShut (fun a => sk "call_soon" (uwShut a)) := refutedBy uwShut_iff (me1, none) upF
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
