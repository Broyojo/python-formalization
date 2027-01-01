import PyLean.TextLibs.Aio.SelLoop
import PyLean.TextLibs.Aio.WrongBaseSub

/-! Lib/asyncio/selector_events.py, the event loop: wrong functions that the laws of Aio/SelLoop.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The selector is the object 20 and has a key for the number, with the reader 31 and the writer 32; the two ends of the self-pipe are 21 and 22. -/
def elW (ms : List (String × List A) := []) (x : List (String × A) := []) (fs : List (String × List A) := []) : World := mW (ms ++ [("get_map", [o 23]), ("get", [o 24]), ("get_key", [o 24]), ("is_closed", [no]), ("is_running", [no]), ("is_closing", [no]), ("fileno", [.ok (.int 5)]), ("_add_reader", [o 41]), ("_add_writer", [o 42]), ("_remove_reader", [yes]), ("_remove_writer", [yes])])
  (x ++ [("_selector", o 20), ("_transports", o 25), ("events", .ok (.int 3)), ("data", .ok (V.list [.obj 31, .obj 32])), ("fileobj", .ok (.int 5)), ("_cancelled", no), ("_ssock", o 21), ("_csock", o 22), ("_internal_fds", .ok (.int 1)), ("_debug", yes), ("_closed", no), ("_ready", o 26), ("_scheduled", o 27), ("_default_executor", nn), ("__class__", o 18), ("__name__", .ok (st "P")), ("_read_from_self", o 43), ("resolution", .ok (.int 1))])
  (fs ++ [("time.get_clock_info", [o 3]), ("events.Handle", [o 33]), ("repr", [.ok (st "<r>")]), ("isinstance", [no]), ("bool", [yes]), ("socket.socketpair", [.ok (V.list [.obj 21, .obj 22])]), ("selectors.DefaultSelector", [o 20]), ("weakref.WeakValueDictionary", [o 25]), ("collections.deque", [o 26])])
def blk : A := oops "BlockingIOError" ["OSError"]
def intr : A := oops "InterruptedError" ["OSError"]
theorem slTest_wrong1 : ¬Law SlTest (fun a => andV (.bool false) (slTest a)) := refutedBy slTest_iff (V.obj 20, V.int 5, V.int 1) elW
theorem slTest_wrong2 : ¬Law SlTest (fun a => slTest (a.1, a.2.1, .int 4)) := refutedBy slTest_iff (V.obj 20, V.int 5, V.int 1) elW
theorem slTest_wrong3 : ¬Law SlTest (fun a => do let _ ← (slTest a); fail (builtinX "KeyError" ["LookupError"] (cs "x"))) := refutedBy slTest_iff (V.obj 20, V.int 5, V.int 1) (elW [("get_key", [oops "KeyError" ["LookupError"]])])
theorem slTest_wrong4 : ¬Law SlTest (fun a => do let _ ← (slTest a); return .int 1) := refutedBy slTest_iff (V.obj 20, V.int 5, V.int 1) elW
/-- Two users of one socket -/
theorem slEnsure_wrong1 : ¬Law SlEnsure (fun a => passL "RuntimeError" (slEnsure a)) := refutedBy slEnsure_iff (me1, V.int 5) (elW [("get", [o 30])])
/-- A transport that is closing is in the way. -/
theorem slEnsure_wrong2 : ¬Law SlEnsure (fun a => hear "is_closing" no (slEnsure a)) := refutedBy slEnsure_iff (me1, V.int 5) (elW [("get", [o 30]), ("is_closing", [yes])])
theorem slEnsure_wrong3 : ¬Law SlEnsure (fun a => hear "get" nn (slEnsure a)) := refutedBy slEnsure_iff (me1, V.int 5) (elW [("get", [o 30])])
theorem slEnsure_wrong4 : ¬Law SlEnsure (fun a => slEnsure (a.1, .int 0)) := refutedBy slEnsure_iff (me1, V.int 5) (elW [("get", [nn])])
theorem slEnsure_wrong5 : ¬Law SlEnsure (fun a => do match ← tryL (slEnsure a) ["ValueError"] with | .inl _ => fail (typeX (cs "x")) | .inr v => return v) := refutedBy slEnsure_iff (me1, V.none) elW
theorem slEvents_wrong1 : ¬Law SlEvents (fun a => sk "_add_callback" (slEvents a)) := refutedBy slEvents_iff (me1, V.list [V.list [V.obj 24, V.int 3]]) elW
theorem slEvents_wrong2 : ¬Law SlEvents (fun a => slEvents (a.1, .nil)) := refutedBy slEvents_iff (me1, V.list [V.list [V.obj 24, V.int 3]]) elW
/-- The writer is forgotten. -/
theorem slEvents_wrong3 : ¬Law SlEvents (fun a => seeA "events" (.ok (.int 0)) (slEvents (a.1, V.list [V.list [.obj 24, .int 1]]))) := refutedBy slEvents_iff (me1, V.list [V.list [V.obj 24, V.int 3]]) elW
/-- A handle that is cancelled is called. -/
theorem slEvents_wrong4 : ¬Law SlEvents (fun a => seeA "_cancelled" no (slEvents a)) := refutedBy slEvents_iff (me1, V.list [V.list [V.obj 24, V.int 3]]) (elW [] [("_cancelled", yes)])
theorem slEvents_wrong5 : ¬Law SlEvents (fun a => sk "_remove_reader" (slEvents a)) := refutedBy slEvents_iff (me1, V.list [V.list [V.obj 24, V.int 3]]) (elW [] [("_cancelled", yes)])
theorem slStop_wrong1 : ¬Law SlStop (fun a => sk "close" (slStop a)) := refutedBy slStop_iff (me1, V.obj 21) elW
theorem slStop_wrong2 : ¬Law SlStop (fun a => sk "_remove_reader" (slStop a)) := refutedBy slStop_iff (me1, V.obj 21) elW
theorem slStop_wrong3 : ¬Law SlStop (fun a => asA "_remove_reader" "_remove_writer" (slStop a)) := refutedBy slStop_iff (me1, V.obj 21) elW
theorem slStop_wrong4 : ¬Law SlStop (fun a => passL "OSError" (slStop a)) := refutedBy slStop_iff (me1, V.obj 21) (elW [("close", [ose])])
theorem slInit_wrong1 : ¬Law SlInit (fun a => sk "_make_self_pipe" (slInit a)) := refutedBy slInit_iff (me1, none) elW
theorem slInit_wrong2 : ¬Law SlInit (fun a => slInit (a.1, some (dflt a.2 (.obj 9)))) := refutedBy slInit_iff (me1, none) elW
/-- The selector that is given is not used. -/
theorem slInit_wrong3 : ¬Law SlInit (fun a => slInit (a.1, none)) := refutedBy slInit_iff (me1, some (V.obj 29)) elW
theorem slInit_wrong4 : ¬Law SlInit (fun a => ns "_transports" (slInit a)) := refutedBy slInit_iff (me1, none) elW
theorem slInit_wrong5 : ¬Law SlInit (fun a => sk "logger.debug" (slInit a)) := refutedBy slInit_iff (me1, none) elW
theorem slClose_wrong1 : ¬Law SlClose (fun a => passL "RuntimeError" (slClose a)) := refutedBy slClose_iff me1 (elW [("is_running", [yes])])
/-- A second close() closes again. -/
theorem slClose_wrong2 : ¬Law SlClose (fun a => hear "is_closed" no (slClose a)) := refutedBy slClose_iff me1 (elW [("is_closed", [yes])])
theorem slClose_wrong3 : ¬Law SlClose (fun a => sk "_close_self_pipe" (slClose a)) := refutedBy slClose_iff me1 elW
/-- The selector stays open. -/
theorem slClose_wrong4 : ¬Law SlClose (fun a => sk "close" (slClose a)) := refutedBy slClose_iff me1 elW
theorem slClose_wrong5 : ¬Law SlClose (fun a => ns "_selector" (slClose a)) := refutedBy slClose_iff me1 elW
theorem slClose_wrong6 : ¬Law SlClose (fun a => seeA "_selector" nn (slClose a)) := refutedBy slClose_iff me1 elW
theorem slPipeEnd_wrong1 : ¬Law SlPipeEnd (fun a => sk "_remove_reader" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 elW
theorem slPipeEnd_wrong2 : ¬Law SlPipeEnd (fun a => sk "close" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 elW
/-- _write_to_self() of another thread would use the closed socket. -/
theorem slPipeEnd_wrong3 : ¬Law SlPipeEnd (fun a => ns "_csock" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 elW
theorem slPipeEnd_wrong4 : ¬Law SlPipeEnd (fun a => ns "_ssock" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 elW
theorem slPipeEnd_wrong5 : ¬Law SlPipeEnd (fun a => ns "_internal_fds" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 elW
theorem slPipeEnd_wrong6 : ¬Law SlPipeEnd (fun a => passL "OSError" (slPipeEnd a)) := refutedBy slPipeEnd_iff me1 (elW [("close", [ose])])
/-- A read would block the loop. -/
theorem slPipe_wrong1 : ¬Law SlPipe (fun a => sk "setblocking" (slPipe a)) := refutedBy slPipe_iff me1 elW
theorem slPipe_wrong2 : ¬Law SlPipe (fun a => argM "setblocking" (fun _ => [.bool true]) (slPipe a)) := refutedBy slPipe_iff me1 elW
theorem slPipe_wrong3 : ¬Law SlPipe (fun a => sk "_add_reader" (slPipe a)) := refutedBy slPipe_iff me1 elW
theorem slPipe_wrong4 : ¬Law SlPipe (fun a => asA "_add_reader" "_add_writer" (slPipe a)) := refutedBy slPipe_iff me1 elW
theorem slPipe_wrong5 : ¬Law SlPipe (fun a => ns "_internal_fds" (slPipe a)) := refutedBy slPipe_iff me1 elW
theorem slPipe_wrong6 : ¬Law SlPipe (fun a => passL "OSError" (slPipe a)) := refutedBy slPipe_iff me1 (elW [] [] [("socket.socketpair", [ose])])
theorem slData_wrong1 : ¬Law SlData (fun a => return a.2) := refutedBy slData_iff (me1, V.obj 5) elW
theorem slData_wrong2 : ¬Law SlData (fun a => fail notImplX) := refutedBy slData_iff (me1, V.obj 5) elW
theorem slData_wrong3 : ¬Law SlData (fun a => do let _ ← me a.1 "_add_callback" [a.2] []; return .none) := refutedBy slData_iff (me1, V.obj 5) elW
theorem slReadAll_wrong1 : ¬Law SlReadAll (fun _ => return .none) := refutedBy slReadAll_iff me1 (elW [("recv", [.ok (bytesV [0]), blk])])
theorem slReadAll_wrong2 : ¬Law SlReadAll (fun a => passL "OSError" (slReadAll a)) := refutedBy slReadAll_iff me1 (elW [("recv", [ose])])
theorem slReadAll_wrong3 : ¬Law SlReadAll (fun a => argM "recv" (fun _ => [.int 1]) (slReadAll a)) := refutedBy slReadAll_iff me1 (elW [("recv", [.ok (bytesV [0]), blk])])
theorem slReadAll_wrong4 : ¬Law SlReadAll (fun a => sk "_process_self_data" (slReadAll a)) := refutedBy slReadAll_iff me1 (elW [("recv", [.ok (bytesV [0]), blk])])
/-- After a signal the rest is not read. -/
theorem slReadAll_wrong5 : ¬Law SlReadAll (fun a => do match ← slRead a () with | .inl _ => return .none | .inr v => return v) := refutedBy slReadAll_iff me1 (elW [("recv", [intr, blk])])
/-- The loop is not woken. -/
theorem slWrite_wrong1 : ¬Law SlWrite (fun a => sk "send" (slWrite a)) := refutedBy slWrite_iff me1 elW
theorem slWrite_wrong2 : ¬Law SlWrite (fun a => argM "send" (fun _ => [bytesV []]) (slWrite a)) := refutedBy slWrite_iff me1 elW
theorem slWrite_wrong3 : ¬Law SlWrite (fun a => do match ← tryL (slWrite a) [] with | .inl e => fail e | .inr v => let _ ← fn "logger.debug" [] []; return v) := refutedBy slWrite_iff me1 elW
theorem slWrite_wrong4 : ¬Law SlWrite (fun a => sk "logger.debug" (slWrite a)) := refutedBy slWrite_iff me1 (elW [("send", [ose])])
/-- After _close_self_pipe() -/
theorem slWrite_wrong5 : ¬Law SlWrite (fun a => seeA "_csock" (o 22) (slWrite a)) := refutedBy slWrite_iff me1 (elW [] [("_csock", nn)])
theorem slWrite_wrong6 : ¬Law SlWrite (fun a => do let _ ← (slWrite a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy slWrite_iff me1 (elW [("send", [ose])])
theorem slWrite_wrong7 : ¬Law SlWrite (fun a => seeA "_debug" yes (slWrite a)) := refutedBy slWrite_iff me1 (elW [("send", [ose])] [("_debug", no)])
def wbA : WatchBy := ⟨me1, .int 5, .obj 50, [.int 7], some (.obj 51)⟩
/-! Shared bodies, for the reader and for the writer -/
theorem slAdd_wrong1 : ¬Law (SlAdd true) (fun a => sk "cancel" (slAdd true a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong2 : ¬Law (SlAdd true) (fun a => slAdd false a) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong3 : ¬Law (SlAdd true) (fun a => slAdd false a) := refutedBy slAdd_iff wbA (elW [("get", [nn])])
theorem slAdd_wrong4 : ¬Law (SlAdd true) (fun a => slAdd true { a with context := none }) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong5 : ¬Law (SlAdd true) (fun a => slAdd true { a with args := [] }) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong6 : ¬Law (SlAdd true) (fun a => sk "register" (slAdd true a)) := refutedBy slAdd_iff wbA (elW [("get", [nn])])
theorem slAdd_wrong7 : ¬Law (SlAdd true) (fun a => sk "_check_closed" (slAdd true a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong8 : ¬Law (SlAdd true) (fun a => andV .none (slAdd true a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong9 : ¬Law (SlAdd true) (fun a => seeA "events" (.ok (.int 0)) (slAdd true a)) := refutedBy slAdd_iff wbA elW
theorem slRemove_wrong10 : ¬Law (SlRemove true) (fun a => sk "cancel" (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong11 : ¬Law (SlRemove true) (fun a => slRemove false a) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong12 : ¬Law (SlRemove true) (fun a => sk "unregister" (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [] [("events", .ok (.int 1))])
theorem slRemove_wrong13 : ¬Law (SlRemove true) (fun a => sk "modify" (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong14 : ¬Law (SlRemove true) (fun a => andV .none (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong15 : ¬Law (SlRemove true) (fun a => andV (.bool true) (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [("get", [nn])])
theorem slRemove_wrong16 : ¬Law (SlRemove true) (fun a => hear "is_closed" no (slRemove true a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [("is_closed", [yes])])
theorem slAddPub_wrong17 : ¬Law (SlAddPub true) (fun a => sk "_ensure_fd_no_transport" (slAddPub true a)) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong18 : ¬Law (SlAddPub true) (fun a => slAddPub false a) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong19 : ¬Law (SlAddPub true) (fun a => slAddPub true { a with args := [] }) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong20 : ¬Law (SlAddPub true) (fun a => andV (.obj 41) (slAddPub true a)) := refutedBy slAddPub_iff wbA elW
theorem slRemovePub_wrong21 : ¬Law (SlRemovePub true) (fun a => sk "_ensure_fd_no_transport" (slRemovePub true a)) := refutedBy slRemovePub_iff (me1, V.int 5) elW
theorem slRemovePub_wrong22 : ¬Law (SlRemovePub true) (fun a => slRemovePub false a) := refutedBy slRemovePub_iff (me1, V.int 5) elW
theorem slRemovePub_wrong23 : ¬Law (SlRemovePub true) (fun a => andV .none (slRemovePub true a)) := refutedBy slRemovePub_iff (me1, V.int 5) elW
theorem slAdd_wrong24 : ¬Law (SlAdd false) (fun a => sk "cancel" (slAdd false a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong25 : ¬Law (SlAdd false) (fun a => slAdd true a) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong26 : ¬Law (SlAdd false) (fun a => slAdd true a) := refutedBy slAdd_iff wbA (elW [("get", [nn])])
theorem slAdd_wrong27 : ¬Law (SlAdd false) (fun a => slAdd false { a with context := none }) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong28 : ¬Law (SlAdd false) (fun a => slAdd false { a with args := [] }) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong29 : ¬Law (SlAdd false) (fun a => sk "register" (slAdd false a)) := refutedBy slAdd_iff wbA (elW [("get", [nn])])
theorem slAdd_wrong30 : ¬Law (SlAdd false) (fun a => sk "_check_closed" (slAdd false a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong31 : ¬Law (SlAdd false) (fun a => andV .none (slAdd false a)) := refutedBy slAdd_iff wbA elW
theorem slAdd_wrong32 : ¬Law (SlAdd false) (fun a => seeA "events" (.ok (.int 0)) (slAdd false a)) := refutedBy slAdd_iff wbA elW
theorem slRemove_wrong33 : ¬Law (SlRemove false) (fun a => sk "cancel" (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong34 : ¬Law (SlRemove false) (fun a => slRemove true a) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong35 : ¬Law (SlRemove false) (fun a => sk "unregister" (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [] [("events", .ok (.int 2))])
theorem slRemove_wrong36 : ¬Law (SlRemove false) (fun a => sk "modify" (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong37 : ¬Law (SlRemove false) (fun a => andV .none (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) elW
theorem slRemove_wrong38 : ¬Law (SlRemove false) (fun a => andV (.bool true) (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [("get", [nn])])
theorem slRemove_wrong39 : ¬Law (SlRemove false) (fun a => hear "is_closed" no (slRemove false a)) := refutedBy slRemove_iff (me1, V.int 5) (elW [("is_closed", [yes])])
theorem slAddPub_wrong40 : ¬Law (SlAddPub false) (fun a => sk "_ensure_fd_no_transport" (slAddPub false a)) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong41 : ¬Law (SlAddPub false) (fun a => slAddPub true a) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong42 : ¬Law (SlAddPub false) (fun a => slAddPub false { a with args := [] }) := refutedBy slAddPub_iff wbA elW
theorem slAddPub_wrong43 : ¬Law (SlAddPub false) (fun a => andV (.obj 41) (slAddPub false a)) := refutedBy slAddPub_iff wbA elW
theorem slRemovePub_wrong44 : ¬Law (SlRemovePub false) (fun a => sk "_ensure_fd_no_transport" (slRemovePub false a)) := refutedBy slRemovePub_iff (me1, V.int 5) elW
theorem slRemovePub_wrong45 : ¬Law (SlRemovePub false) (fun a => slRemovePub true a) := refutedBy slRemovePub_iff (me1, V.int 5) elW
theorem slRemovePub_wrong46 : ¬Law (SlRemovePub false) (fun a => andV .none (slRemovePub false a)) := refutedBy slRemovePub_iff (me1, V.int 5) elW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
