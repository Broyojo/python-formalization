import PyLean.TextLibs.Mq.Wrong

/-! Lib/multiprocessing/queues.py: wrong functions that the laws of Mq/More.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The thread and its finalizers -/
def StartThreadL (p : V → M V) : Prop := Obeys StartThreadAt p
def stW (cancelled : A := no) (start : A := ok) : World := slW [("_joincancelled", cancelled)] [("threading.Thread", [o 5]), ("start", [start]), ("Finalize", [o 6]), ("weakref.ref", [o 7])]
/-- The thread keeps the process alive; or it feeds without the arguments. -/
theorem startThread_wrong1 : ¬StartThreadL (fun a => kwNow "threading.Thread" (List.take 3) (startThread a)) := wr startThread_iff me1 stW (by decide +kernel)
theorem startThread_wrong2 : ¬StartThreadL (fun a => kwNow "threading.Thread" (fun l => l.take 1 ++ l.drop 2) (startThread a)) := wr startThread_iff me1 stW (by decide +kernel)
/-- After a failure of start() the thread that never ran stays. -/
theorem startThread_wrong3 : ¬StartThreadL (fun a => altered (fun c => if c.fn = cs "setattr" ∧ c.args.drop 1 = [st "_thread", .none] then { c with args := c.args.take 2 ++ [.obj 5] } else c) (startThread a)) := wr startThread_iff me1 (stW (start := exc "RuntimeError")) (by decide +kernel)
theorem startThread_wrong4 : ¬StartThreadL (fun a => passes "RuntimeError" (startThread a)) := wr startThread_iff me1 (stW (start := exc "RuntimeError")) (by decide +kernel)
/-- cancel_join_thread() before the first put() has no effect. -/
theorem startThread_wrong5 : ¬StartThreadL (fun a => seenAs "_joincancelled" no (startThread a)) := wr startThread_iff me1 (stW yes) (by decide +kernel)
/-- The two finalizers have one priority: the thread is waited for before it is told to end. -/
theorem startThread_wrong6 : ¬StartThreadL (fun a => kwNow "Finalize" (fun _ => [(cs "exitpriority", .int 10)]) (startThread a)) := wr startThread_iff me1 stW (by decide +kernel)
theorem startThread_wrong7 : ¬StartThreadL (fun a => skip "clear" (startThread a)) := wr startThread_iff me1 stW (by decide +kernel)
def FinalizeJoinL (p : V → M V) : Prop := Obeys FinalizeJoinAt p
def fjW (t : A := o 5) (j : A := ok) : World := slW [] [("", [t]), ("join", [j])]
theorem finalizeJoin_wrong1 : ¬FinalizeJoinL (fun a => skip "join" (finalizeJoin a)) := wr finalizeJoin_iff (.obj 3) fjW (by decide +kernel)
theorem finalizeJoin_wrong2 : ¬FinalizeJoinL (fun a => do let _ ← call "debug" [st "joining queue thread"]; let _ ← meth (← callV a) "join"; return .none) := wr finalizeJoin_iff (.obj 3) (fjW (.ok .none)) (by decide +kernel)
theorem finalizeJoin_wrong3 : ¬FinalizeJoinL (fun a => passes "RuntimeError" (finalizeJoin a)) := wr finalizeJoin_iff (.obj 3) (fjW (j := exc "RuntimeError")) (by decide +kernel)
def FinalizeCloseL (p : V × V → M V) : Prop := Obeys FinalizeCloseAt p
theorem finalizeClose_wrong1 : ¬FinalizeCloseL (fun a => skip "notify" (finalizeClose a)) := wr finalizeClose_iff (.obj 1, .obj 2) (slW []) (by decide +kernel)
/-- None is the mark of the end: it could be an object of the user. -/
theorem finalizeClose_wrong2 : ¬FinalizeCloseL (fun a => giving "append" (fun _ => [.none]) (finalizeClose a)) := wr finalizeClose_iff (.obj 1, .obj 2) (slW []) (by decide +kernel)
theorem finalizeClose_wrong3 : ¬FinalizeCloseL (fun a => do let _ ← call "debug" [st "telling queue thread to quit"]; let _ ← meth a.1 "append" [cls "_sentinel"]; let _ ← meth a.2 "notify"; return .none) := wr finalizeClose_iff (.obj 1, .obj 2) (slW []) (by decide +kernel)
def FeederErrorL (p : Option X × V × V → M V) : Prop := Obeys FeederErrorAt p
theorem feederError_wrong1 : ¬FeederErrorL (fun _ => return .none) := wr feederError_iff (some (builtinX "ValueError" [] (cs "x")), .obj 1, .obj 2) (slW []) (by decide +kernel)
theorem feederError_wrong2 : ¬FeederErrorL (fun a => reArg "traceback.print_exc" (fun _ => [a.2.1]) (feederError a)) := wr feederError_iff (some (builtinX "ValueError" [] (cs "x")), .obj 1, .obj 2) (slW []) (by decide +kernel)
theorem feederError_wrong3 : ¬FeederErrorL (fun a => passes "ImportError" (feederError a)) := wr feederError_iff (some (builtinX "ValueError" [] (cs "x")), .obj 1, .obj 2) (slW [] [("import", [exc "ImportError"])]) (by decide +kernel)
/-- print_exc() runs with nothing being handled, or inside of a try statement of its own that handles another exception. -/
theorem feederError_wrong4 : ¬FeederErrorL (fun a => feederError (none, a.2)) := wr feederError_iff (some (builtinX "ValueError" [] (cs "x")), .obj 1, .obj 2) (slW []) (by decide +kernel)
theorem feederError_wrong5 : ¬FeederErrorL (fun a => do let _ ← call "import" [st "traceback"] (handledNow a.1); let _ ← call "traceback.print_exc" [] (handling (builtinX "RuntimeError" [])); return .none) := wr feederError_iff (some (builtinX "ValueError" [] (cs "x")), .obj 1, .obj 2) (slW []) (by decide +kernel)

/-! ### JoinableQueue -/
def JoinInitL (p : QArgs → M V) : Prop := Obeys JoinInitAt p
theorem joinInit_wrong1 : ¬JoinInitL (fun a => giving "Semaphore" (fun _ => [.int 1]) (joinInit a)) := wr joinInit_iff qiA qiW (by decide +kernel)
theorem joinInit_wrong2 : ¬JoinInitL (fun a => joinInit { a with maxsize := none }) := wr joinInit_iff (qiA (some (.int 3))) qiW (by decide +kernel)
theorem joinInit_wrong3 : ¬JoinInitL (fun a => queueInit a) := wr joinInit_iff qiA qiW (by decide +kernel)
theorem joinInit_wrong4 : ¬JoinInitL (fun a => passes "ImportError" (joinInit a)) := wr joinInit_iff qiA (qiW (imp := exc "ImportError")) (by decide +kernel)
def JoinGetstateL (p : V → M V) : Prop := Obeys JoinGetstateAt p
theorem joinGetstate_wrong1 : ¬JoinGetstateL queueGetstate := wr joinGetstate_iff me1 (slW []) (by decide +kernel)
theorem joinGetstate_wrong2 : ¬JoinGetstateL (fun a => do let _ ← call "context.assert_spawning" [a]; let l ← readAll a stateNames; let m ← readAll a ["_unfinished_tasks", "_cond"]; return V.list (l ++ m)) := wr joinGetstate_iff me1 (slW []) (by decide +kernel)
theorem joinGetstate_wrong3 : ¬JoinGetstateL (fun a => skip "context.assert_spawning" (joinGetstate a)) := wr joinGetstate_iff me1 (slW []) (by decide +kernel)
def JoinSetstateL (p : V × V → M V) : Prop := Obeys JoinSetstateAt p
theorem joinSetstate_wrong1 : ¬JoinSetstateL queueSetstate := wr joinSetstate_iff (me1, st8 10) (slW []) (by decide +kernel)
theorem joinSetstate_wrong2 : ¬JoinSetstateL (fun a => noSet "_unfinished_tasks" (joinSetstate a)) := wr joinSetstate_iff (me1, st8 10) (slW []) (by decide +kernel)
theorem joinSetstate_wrong3 : ¬JoinSetstateL (fun a => setAs "_cond" (.obj 19) (joinSetstate a)) := wr joinSetstate_iff (me1, st8 10) (slW []) (by decide +kernel)
theorem joinSetstate_wrong4 : ¬JoinSetstateL (fun a => passes "ValueError" (joinSetstate a)) := wr joinSetstate_iff (me1, st8 9) (slW []) (by decide +kernel)
def JoinPutL (p : PutArgs → M V) : Prop := Obeys JoinPutAt p
/-- The put() of Queue: nothing counts the task. -/
theorem joinPut_wrong1 : ¬JoinPutL queuePut := wr joinPut_iff puA puW (by decide +kernel)
theorem joinPut_wrong2 : ¬JoinPutL (fun a => skip "release" (joinPut a)) := wr joinPut_iff puA puW (by decide +kernel)
/-- The lock of the count is not taken. -/
theorem joinPut_wrong3 : ¬JoinPutL (fun a => withRoom a do let _ ← withW (← readP a.self "_notempty") (joinPutIn a.self a.obj); return .none) := wr joinPut_iff puA puW (by decide +kernel)
theorem joinPut_wrong4 : ¬JoinPutL (fun a => joinPut { a with block := some (dflt a.block (.bool false)) }) := wr joinPut_iff puA puW (by decide +kernel)
theorem joinPut_wrong5 : ¬JoinPutL (fun a => joinPut { a with timeout := none }) := wr joinPut_iff { puA with timeout := some (.int 5) } puW (by decide +kernel)
theorem joinPut_wrong6 : ¬JoinPutL (fun a => passes "Full" (joinPut a)) := wr joinPut_iff puA (puW (room := no)) (by decide +kernel)
def TaskDoneL (p : V → M V) : Prop := Obeys TaskDoneAt p
def tdW (got : A := yes) (zero : A := yes) : World := slW [] [("acquire", [got]), ("_is_zero", [zero])]
/-- One call too many is not told. -/
theorem taskDone_wrong1 : ¬TaskDoneL (fun a => passes "ValueError" (taskDone a)) := wr taskDone_iff me1 (tdW no) (by decide +kernel)
theorem taskDone_wrong2 : ¬TaskDoneL (fun a => nowMeth [("notify_all", "notify")] (taskDone a)) := wr taskDone_iff me1 tdW (by decide +kernel)
theorem taskDone_wrong3 : ¬TaskDoneL (fun a => giving "acquire" (fun _ => []) (taskDone a)) := wr taskDone_iff me1 tdW (by decide +kernel)
/-- Those who wait are told after each task. -/
theorem taskDone_wrong4 : ¬TaskDoneL (fun a => heard "_is_zero" yes (taskDone a)) := wr taskDone_iff me1 (tdW (zero := no)) (by decide +kernel)
theorem taskDone_wrong5 : ¬TaskDoneL taskIn := wr taskDone_iff me1 tdW (by decide +kernel)
def JoinQL (p : V → M V) : Prop := Obeys JoinQAt p
theorem joinQ_wrong1 : ¬JoinQL (fun a => heard "_is_zero" no (joinQ a)) := wr joinQ_iff me1 tdW (by decide +kernel)
theorem joinQ_wrong2 : ¬JoinQL (fun a => skip "wait" (joinQ a)) := wr joinQ_iff me1 (tdW (zero := no)) (by decide +kernel)
theorem joinQ_wrong3 : ¬JoinQL waitIn := wr joinQ_iff me1 tdW (by decide +kernel)

/-! ### SimpleQueue -/
def SimpleInitL (p : V × V → M V) : Prop := Obeys SimpleInitAt p
theorem simpleInit_wrong1 : ¬SimpleInitL (fun a => noKw "connection.Pipe" (simpleInit a)) := wr simpleInit_iff (me1, .obj 2) qiW (by decide +kernel)
theorem simpleInit_wrong2 : ¬SimpleInitL (fun a => seenAs "platform" (txt "linux") (simpleInit a)) := wr simpleInit_iff (me1, .obj 2) (qiW "win32") (by decide +kernel)
theorem simpleInit_wrong3 : ¬SimpleInitL (fun a => noSet "_poll" (simpleInit a)) := wr simpleInit_iff (me1, .obj 2) qiW (by decide +kernel)
theorem simpleInit_wrong4 : ¬SimpleInitL (fun a => heard "connection.Pipe" (tuple [.obj 4, .obj 3]) (simpleInit a)) := wr simpleInit_iff (me1, .obj 2) qiW (by decide +kernel)
def SimpleCloseL (p : V → M V) : Prop := Obeys SimpleCloseAt p
theorem simpleClose_wrong1 : ¬SimpleCloseL (fun a => do let _ ← meth (← readP a "_reader") "close"; return .none) := wr simpleClose_iff me1 (slW []) (by decide +kernel)
theorem simpleClose_wrong2 : ¬SimpleCloseL (fun a => do let _ ← meth (← readP a "_writer") "close"; let _ ← meth (← readP a "_reader") "close"; return .none) := wr simpleClose_iff me1 (slW []) (by decide +kernel)
theorem simpleClose_wrong3 : ¬SimpleCloseL (fun a => passes "OSError" (simpleClose a)) := wr simpleClose_iff me1 (slW [] [("close", [exc "OSError"])]) (by decide +kernel)
theorem simpleEmpty_wrong1 : ¬EmptyL (fun a => do return .bool (!(← truthM (← meth (← readP a "_reader") "poll")))) := wr empty_iff me1 emW (by decide +kernel)
def SimpleGetstateL (p : V → M V) : Prop := Obeys SimpleGetstateAt p
theorem simpleGetstate_wrong1 : ¬SimpleGetstateL (fun a => skip "context.assert_spawning" (simpleGetstate a)) := wr simpleGetstate_iff me1 (slW []) (by decide +kernel)
theorem simpleGetstate_wrong2 : ¬SimpleGetstateL (fun a => do let _ ← call "context.assert_spawning" [a]; let l ← readAll a ["_reader", "_writer", "_rlock"]; return V.list l) := wr simpleGetstate_iff me1 (slW []) (by decide +kernel)
theorem simpleGetstate_wrong3 : ¬SimpleGetstateL (fun a => do let _ ← call "context.assert_spawning" [a]; let l ← readAll a ["_reader", "_writer", "_wlock", "_rlock"]; return V.list l) := wr simpleGetstate_iff me1 (slW []) (by decide +kernel)
def SimpleSetstateL (p : V × V → M V) : Prop := Obeys SimpleSetstateAt p
theorem simpleSetstate_wrong1 : ¬SimpleSetstateL (fun a => noSet "_poll" (simpleSetstate a)) := wr simpleSetstate_iff (me1, st8 4) (slW []) (by decide +kernel)
theorem simpleSetstate_wrong2 : ¬SimpleSetstateL (fun a => simpleSetstate (a.1, V.list (((itemsU a.2).getD []).take 4))) := wr simpleSetstate_iff (me1, st8 5) (slW []) (by decide +kernel)
theorem simpleSetstate_wrong3 : ¬SimpleSetstateL (fun a => simpleSetstate (a.1, V.list ((itemsU a.2).getD []).reverse)) := wr simpleSetstate_iff (me1, st8 4) (slW []) (by decide +kernel)
def SimpleGetL (p : V → M V) : Prop := Obeys SimpleGetAt p
def sgW (r : A := o 8) : World := slW [] [("recv_bytes", [r]), ("_ForkingPickler.loads", [o 9])]
theorem simpleGet_wrong1 : ¬SimpleGetL (fun a => do call "_ForkingPickler.loads" [← recvIn a]) := wr simpleGet_iff me1 sgW (by decide +kernel)
/-- The object is made while the lock is held. -/
theorem simpleGet_wrong2 : ¬SimpleGetL (fun a => do withW (← readP a "_rlock") (do call "_ForkingPickler.loads" [← recvIn a])) := wr simpleGet_iff me1 sgW (by decide +kernel)
theorem simpleGet_wrong3 : ¬SimpleGetL (fun a => do withW (← readP a "_rlock") (recvIn a)) := wr simpleGet_iff me1 sgW (by decide +kernel)
theorem simpleGet_wrong4 : ¬SimpleGetL (fun a => lacking (isFn "with end") (simpleGet a)) := wr simpleGet_iff me1 (sgW (exc "EOFError")) (by decide +kernel)
def SimplePutL (p : V × V → M V) : Prop := Obeys SimplePutAt p
def spuW (l : A := o 5) : World := slW [("_wlock", l)] [("_ForkingPickler.dumps", [o 8])]
theorem simplePut_wrong1 : ¬SimplePutL (fun a => giving "send_bytes" (fun _ => [a.2]) (simplePut a)) := wr simplePut_iff (me1, .obj 7) spuW (by decide +kernel)
/-- Windows has no write lock: TypeError -/
theorem simplePut_wrong2 : ¬SimplePutL (fun a => do let x ← call "_ForkingPickler.dumps" [a.2]; let _ ← readP a.1 "_wlock"; withW (← readP a.1 "_wlock") (sendIn a.1 x)) := wr simplePut_iff (me1, .obj 7) (spuW (.ok .none)) (by decide +kernel)
/-- The pickle is made while the lock is held. -/
theorem simplePut_wrong3 : ¬SimplePutL (fun a => do let _ ← readP a.1 "_wlock"; withW (← readP a.1 "_wlock") (do sendIn a.1 (← call "_ForkingPickler.dumps" [a.2]))) := wr simplePut_iff (me1, .obj 7) spuW (by decide +kernel)
theorem simplePut_wrong4 : ¬SimplePutL (fun a => do let x ← call "_ForkingPickler.dumps" [a.2]; sendIn a.1 x) := wr simplePut_iff (me1, .obj 7) spuW (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
