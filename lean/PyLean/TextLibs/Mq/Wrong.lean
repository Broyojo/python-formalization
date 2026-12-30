import PyLean.TextLibs.Mq.More

/-! Lib/multiprocessing/queues.py: wrong functions that the laws of Mq/Base.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- After an exception the calls of the method n are missing. -/
def lostAfter (n : String) (m : M V) : M V := fun w s => match m w s with | (.error e, t) => (.error e, { t with log := t.log.filter fun c => decide (target c ≠ cs n) }) | r => r
def kwNow (n : String) (g : List (T × V) → List (T × V)) (m : M V) : M V := altered (fun c => if target c = cs n then { c with kw := g c.kw } else c) m

/-! ### Queue.__init__ -/
def QueueInitL (p : QArgs → M V) : Prop := Obeys QueueInitAt p
def qiW (plat : String := "linux") (imp : A := int 99) : World := slW [("platform", txt plat)] [("connection.Pipe", [tuple [.obj 3, .obj 4]]), ("import", [imp]), ("os.getpid", [int 5])]
def qiA (m : Option V := none) : QArgs := ⟨me1, m, .obj 2⟩
/-- maxsize 0 is a queue without room; or 1 is the default. -/
theorem queueInit_wrong1 : ¬QueueInitL (fun a => initRest (a.self, a.ctx) (dflt a.maxsize (.int 0))) := wr queueInit_iff qiA qiW (by decide +kernel)
theorem queueInit_wrong2 : ¬QueueInitL (fun a => queueInit { a with maxsize := some (dflt a.maxsize (.int 1)) }) := wr queueInit_iff qiA qiW (by decide +kernel)
theorem queueInit_wrong3 : ¬QueueInitL (fun a => noKw "connection.Pipe" (queueInit a)) := wr queueInit_iff qiA qiW (by decide +kernel)
/-- Windows has a write lock and forks. -/
theorem queueInit_wrong4 : ¬QueueInitL (fun a => seenAs "platform" (txt "linux") (queueInit a)) := wr queueInit_iff qiA (qiW "win32") (by decide +kernel)
theorem queueInit_wrong5 : ¬QueueInitL (fun a => skip "register_after_fork" (queueInit a)) := wr queueInit_iff qiA qiW (by decide +kernel)
theorem queueInit_wrong6 : ¬QueueInitL (fun a => skip "_reset" (queueInit a)) := wr queueInit_iff qiA qiW (by decide +kernel)
/-- The two ends change places. -/
theorem queueInit_wrong7 : ¬QueueInitL (fun a => heard "connection.Pipe" (tuple [.obj 4, .obj 3]) (queueInit a)) := wr queueInit_iff qiA qiW (by decide +kernel)
theorem queueInit_wrong8 : ¬QueueInitL (fun a => passes "ImportError" (queueInit a)) := wr queueInit_iff qiA (qiW (imp := exc "ImportError")) (by decide +kernel)
/-- The size that is given is not used. -/
theorem queueInit_wrong9 : ¬QueueInitL (fun a => queueInit { a with maxsize := none }) := wr queueInit_iff (qiA (some (.int 3))) qiW (by decide +kernel)

/-! ### __getstate__, __setstate__, _after_fork, _reset -/
def QueueGetstateL (p : V → M V) : Prop := Obeys QueueGetstateAt p
theorem queueGetstate_wrong1 : ¬QueueGetstateL (fun a => skip "context.assert_spawning" (queueGetstate a)) := wr queueGetstate_iff me1 (slW []) (by decide +kernel)
theorem queueGetstate_wrong2 : ¬QueueGetstateL (fun a => do let _ ← call "context.assert_spawning" [a]; let l ← readAll a (stateNames.take 7); return V.list l) := wr queueGetstate_iff me1 (slW []) (by decide +kernel)
theorem queueGetstate_wrong3 : ¬QueueGetstateL (fun a => do let _ ← call "context.assert_spawning" [a]; let l ← readAll a ["_ignore_epipe", "_maxsize", "_writer", "_reader", "_rlock", "_wlock", "_sem", "_opid"]; return V.list l) := wr queueGetstate_iff me1 (slW []) (by decide +kernel)
theorem queueGetstate_wrong4 : ¬QueueGetstateL (fun a => passes "RuntimeError" (queueGetstate a)) := wr queueGetstate_iff me1 (slW [] [("context.assert_spawning", [exc "RuntimeError"])]) (by decide +kernel)
def QueueSetstateL (p : V × V → M V) : Prop := Obeys QueueSetstateAt p
def st8 (n : Nat := 8) : V := V.list ((List.range n).map fun i : Nat => V.obj (i + 10))
theorem queueSetstate_wrong1 : ¬QueueSetstateL (fun a => skip "_reset" (queueSetstate a)) := wr queueSetstate_iff (me1, st8) (slW []) (by decide +kernel)
/-- A state of another length is taken. -/
theorem queueSetstate_wrong2 : ¬QueueSetstateL (fun a => do let l ← iterM a.2; let _ ← setAll a.1 (stateNames.zip l); let _ ← meth a.1 "_reset"; return .none) := wr queueSetstate_iff (me1, st8 7) (slW []) (by decide +kernel)
theorem queueSetstate_wrong3 : ¬QueueSetstateL (fun a => noSet "_opid" (queueSetstate a)) := wr queueSetstate_iff (me1, st8) (slW []) (by decide +kernel)
theorem queueSetstate_wrong4 : ¬QueueSetstateL (fun a => do let l ← unpackZ 8 a.2; let _ ← meth a.1 "_reset"; let _ ← setAll a.1 (stateNames.zip l); return .none) := wr queueSetstate_iff (me1, st8) (slW []) (by decide +kernel)
def AfterForkL (p : V → M V) : Prop := Obeys AfterForkAt p
theorem afterFork_wrong1 : ¬AfterForkL (fun a => noKw "_reset" (afterFork a)) := wr afterFork_iff me1 (slW []) (by decide +kernel)
theorem afterFork_wrong2 : ¬AfterForkL (fun a => skip "debug" (afterFork a)) := wr afterFork_iff me1 (slW []) (by decide +kernel)
theorem afterFork_wrong3 : ¬AfterForkL (fun a => passes "RuntimeError" (afterFork a)) := wr afterFork_iff me1 (slW [] [("_reset", [exc "RuntimeError"])]) (by decide +kernel)
def QueueResetL (p : V × Option V → M V) : Prop := Obeys QueueResetAt p
theorem queueReset_wrong1 : ¬QueueResetL (fun a => queueReset (a.1, some (dflt a.2 (.bool true)))) := wr queueReset_iff (me1, none) (slW []) (by decide +kernel)
/-- After a fork there is a new condition: the parts that know the old one would wait for ever. -/
theorem queueReset_wrong2 : ¬QueueResetL (fun a => queueReset (a.1, none)) := wr queueReset_iff (me1, some (.bool true)) (slW []) (by decide +kernel)
theorem queueReset_wrong3 : ¬QueueResetL (fun a => noSet "_closed" (queueReset a)) := wr queueReset_iff (me1, none) (slW []) (by decide +kernel)
theorem queueReset_wrong4 : ¬QueueResetL (fun a => noSet "_buffer" (queueReset a)) := wr queueReset_iff (me1, some (.bool true)) (slW []) (by decide +kernel)
theorem queueReset_wrong5 : ¬QueueResetL (fun a => attrAs "_writer" "_reader" (queueReset a)) := wr queueReset_iff (me1, none) (slW []) (by decide +kernel)

/-! ### put, get and their short forms -/
def QueuePutL (p : PutArgs → M V) : Prop := Obeys QueuePutAt p
def puW (closed : A := no) (room : A := yes) (th : A := .ok .none) (app : A := ok) : World := slW [("_closed", closed), ("_thread", th)] [("acquire", [room]), ("append", [app]), ("repr", [txt "<q>"])]
def puA : PutArgs := ⟨me1, .obj 7, none, none⟩
theorem queuePut_wrong1 : ¬QueuePutL (fun a => queuePut { a with block := some (dflt a.block (.bool false)) }) := wr queuePut_iff puA puW (by decide +kernel)
theorem queuePut_wrong2 : ¬QueuePutL (fun a => queuePut { a with timeout := none }) := wr queuePut_iff { puA with timeout := some (.int 5) } puW (by decide +kernel)
theorem queuePut_wrong3 : ¬QueuePutL (fun a => seenAs "_closed" no (queuePut a)) := wr queuePut_iff puA (puW yes) (by decide +kernel)
/-- A full queue is not told. -/
theorem queuePut_wrong4 : ¬QueuePutL (fun a => passes "Full" (queuePut a)) := wr queuePut_iff puA (puW (room := no)) (by decide +kernel)
theorem queuePut_wrong5 : ¬QueuePutL (fun a => skip "notify" (queuePut a)) := wr queuePut_iff puA puW (by decide +kernel)
theorem queuePut_wrong6 : ¬QueuePutL (fun a => skip "_start_thread" (queuePut a)) := wr queuePut_iff puA puW (by decide +kernel)
/-- A second thread is started. -/
theorem queuePut_wrong7 : ¬QueuePutL (fun a => seenAs "_thread" (.ok .none) (queuePut a)) := wr queuePut_iff puA (puW (th := o 8)) (by decide +kernel)
/-- After an exception the condition stays locked. -/
theorem queuePut_wrong8 : ¬QueuePutL (fun a => lacking (isFn "with end") (queuePut a)) := wr queuePut_iff puA (puW (app := exc "MemoryError")) (by decide +kernel)
def QueueGetL (p : GetArgs → M V) : Prop := Obeys QueueGetAt p
def geW (closed : A := no) (got : A := yes) (poll : A := yes) : World := slW [("_closed", closed)] [("acquire", [got]), ("_poll", [poll]), ("_recv_bytes", [o 8]), ("_ForkingPickler.loads", [o 9]), ("time.monotonic", [int 10, int 12]), ("repr", [txt "<q>"])]
def geA (b t : Option V := none) : GetArgs := ⟨me1, b, t⟩
theorem queueGet_wrong1 : ¬QueueGetL (fun a => queueGet { a with block := some (dflt a.block (.bool false)) }) := wr queueGet_iff geA geW (by decide +kernel)
/-- The time that the lock took is not taken off. -/
theorem queueGet_wrong2 : ¬QueueGetL (fun a => giving "_poll" (fun _ => [dflt a.timeout .none]) (queueGet a)) := wr queueGet_iff (geA (t := some (.int 5))) geW (by decide +kernel)
/-- An empty queue keeps the lock. -/
theorem queueGet_wrong3 : ¬QueueGetL (fun a => lostAfter "release" (queueGet a)) := wr queueGet_iff (geA (some (.bool false))) (geW (poll := no)) (by decide +kernel)
/-- The room of what was taken is not given back. -/
theorem queueGet_wrong4 : ¬QueueGetL (fun a => skip "release" (queueGet a)) := wr queueGet_iff geA geW (by decide +kernel)
/-- The bytes are given as they are. -/
theorem queueGet_wrong5 : ¬QueueGetL (fun a => lacking (isFn "_ForkingPickler.loads") (queueGet a)) := wr queueGet_iff geA geW (by decide +kernel)
theorem queueGet_wrong6 : ¬QueueGetL (fun a => seenAs "_closed" no (queueGet a)) := wr queueGet_iff geA (geW yes) (by decide +kernel)
/-- An empty queue gives None. -/
theorem queueGet_wrong7 : ¬QueueGetL (fun a => passes "Empty" (queueGet a)) := wr queueGet_iff (geA (some (.bool false))) (geW (poll := no)) (by decide +kernel)
theorem queueGet_wrong8 : ¬QueueGetL (fun a => queueGet { a with timeout := none }) := wr queueGet_iff (geA (t := some (.int 5))) geW (by decide +kernel)
/-- `if timeout` in the place of `timeout is None`: 0 waits for ever. -/
theorem queueGet_wrong9 : ¬QueueGetL (fun a => queueGet { a with timeout := if a.timeout = some (.int 0) then none else a.timeout }) := wr queueGet_iff (geA (t := some (.int 0))) geW (by decide +kernel)
def QsizeL (p : V → M V) : Prop := Obeys QsizeAt p
def qsW (v : A := int 3) : World := slW [("_maxsize", int 5)] [("get_value", [v])]
theorem qsize_wrong1 : ¬QsizeL (fun a => do meth (← readP a "_sem") "get_value") := wr qsize_iff me1 qsW (by decide +kernel)
theorem qsize_wrong2 : ¬QsizeL (fun a => do let v ← qsizeM a; subM (.int 0) v) := wr qsize_iff me1 qsW (by decide +kernel)
/-- Where the number is not known the answer is 0. -/
theorem qsize_wrong3 : ¬QsizeL (fun a => turned "NotImplementedError" (.int 0) (qsizeM a)) := wr qsize_iff me1 (qsW (exc "NotImplementedError")) (by decide +kernel)
def EmptyL (p : V → M V) : Prop := Obeys EmptyAt p
def emW (v : A := yes) : World := slW [] [("_poll", [v])]
theorem empty_wrong1 : ¬EmptyL (fun a => meth a "_poll") := wr empty_iff me1 emW (by decide +kernel)
theorem empty_wrong2 : ¬EmptyL (fun a => giving "_poll" (fun _ => [.none]) (emptyM a)) := wr empty_iff me1 emW (by decide +kernel)
theorem empty_wrong3 : ¬EmptyL (fun a => turned "OSError" (.bool true) (emptyM a)) := wr empty_iff me1 (emW (exc "OSError")) (by decide +kernel)
def FullL (p : V → M V) : Prop := Obeys FullAt p
def fuW (v : A := yes) : World := slW [] [("_is_zero", [v])]
theorem full_wrong1 : ¬FullL (fun a => onAnswer (fun v => .bool !v.tru) (fullM a)) := wr full_iff me1 fuW (by decide +kernel)
theorem full_wrong2 : ¬FullL (fun a => attrAs "_sem" "_rlock" (fullM a)) := wr full_iff me1 fuW (by decide +kernel)
theorem full_wrong3 : ¬FullL (fun a => turned "OSError" (.bool false) (fullM a)) := wr full_iff me1 (fuW (exc "OSError")) (by decide +kernel)
def GetNowaitL (p : V → M V) : Prop := Obeys GetNowaitAt p
def nwW (v : A := o 5) : World := slW [] [("get", [v]), ("put", [v])]
theorem getNowait_wrong1 : ¬GetNowaitL (fun a => meth a "get") := wr getNowait_iff me1 nwW (by decide +kernel)
theorem getNowait_wrong2 : ¬GetNowaitL (fun a => meth a "get" [.bool true, .int 0]) := wr getNowait_iff me1 nwW (by decide +kernel)
theorem getNowait_wrong3 : ¬GetNowaitL (fun a => passes "Empty" (getNowait a)) := wr getNowait_iff me1 (nwW (exc "Empty")) (by decide +kernel)
def PutNowaitL (p : V × V → M V) : Prop := Obeys PutNowaitAt p
theorem putNowait_wrong1 : ¬PutNowaitL (fun a => meth a.1 "put" [a.2]) := wr putNowait_iff (me1, .obj 7) nwW (by decide +kernel)
theorem putNowait_wrong2 : ¬PutNowaitL (fun a => putNowait (a.1, .none)) := wr putNowait_iff (me1, .obj 7) nwW (by decide +kernel)
theorem putNowait_wrong3 : ¬PutNowaitL (fun a => passes "Full" (putNowait a)) := wr putNowait_iff (me1, .obj 7) (nwW (exc "Full")) (by decide +kernel)

/-! ### The end of a queue -/
def CloseQL (p : V → M V) : Prop := Obeys CloseQAt p
theorem closeQ_wrong1 : ¬CloseQL (fun a => noSet "_close" (closeQ a)) := wr closeQ_iff me1 (slW []) (by decide +kernel)
theorem closeQ_wrong2 : ¬CloseQL (fun a => noSet "_closed" (closeQ a)) := wr closeQ_iff me1 (slW []) (by decide +kernel)
theorem closeQ_wrong3 : ¬CloseQL (fun a => lacking (isFn "()") (closeQ a)) := wr closeQ_iff me1 (slW []) (by decide +kernel)
/-- A queue without a thread has nothing to close: TypeError -/
theorem closeQ_wrong4 : ¬CloseQL (fun a => do let _ ← setV a "_closed" (.bool true); let c ← readP a "_close"; let _ ← setV a "_close" .none; let _ ← callV c; return .none) := wr closeQ_iff me1 (slW [("_close", .ok .none)]) (by decide +kernel)
def JoinThreadL (p : V → M V) : Prop := Obeys JoinThreadAt p
def jtW (closed : A := yes) (j : A := .ok (mth "_jointhread")) : World := slW [("_closed", closed), ("_jointhread", j)] [("repr", [txt "<q>"])]
/-- A queue that is open is waited for. -/
theorem joinThread_wrong1 : ¬JoinThreadL (fun a => seenAs "_closed" yes (joinThread a)) := wr joinThread_iff me1 (jtW no) (by decide +kernel)
theorem joinThread_wrong2 : ¬JoinThreadL (fun a => do let _ ← call "debug" [st "Queue.join_thread()"]; let _ ← readP a "_closed"; let _ ← meth a "_jointhread"; return .none) := wr joinThread_iff me1 (jtW (j := .ok .none)) (by decide +kernel)
theorem joinThread_wrong3 : ¬JoinThreadL (fun a => lacking (isFn "()") (joinThread a)) := wr joinThread_iff me1 jtW (by decide +kernel)
theorem joinThread_wrong4 : ¬JoinThreadL (fun a => do match ← tryE (joinThread a) ["AssertionError"] with | .inl _ => raise (builtinX "AssertionError" []) | .inr v => return v) := wr joinThread_iff me1 (jtW no) (by decide +kernel)
def CancelJoinL (p : V → M V) : Prop := Obeys CancelJoinAt p
def cjW (r : A := ok) : World := slW [] [("cancel", [r])]
theorem cancelJoin_wrong1 : ¬CancelJoinL (fun a => noSet "_joincancelled" (cancelJoin a)) := wr cancelJoin_iff me1 cjW (by decide +kernel)
/-- Without a thread there is an AttributeError. -/
theorem cancelJoin_wrong2 : ¬CancelJoinL (fun a => do let _ ← call "debug" [st "Queue.cancel_join_thread()"]; let _ ← setV a "_joincancelled" (.bool true); let _ ← meth (← readP a "_jointhread") "cancel"; return .none) := wr cancelJoin_iff me1 (slW [("_jointhread", .ok .none)]) (by decide +kernel)
theorem cancelJoin_wrong3 : ¬CancelJoinL (fun a => skip "cancel" (cancelJoin a)) := wr cancelJoin_iff me1 cjW (by decide +kernel)
theorem cancelJoin_wrong4 : ¬CancelJoinL (fun a => passes "RuntimeError" (cancelJoin a)) := wr cancelJoin_iff me1 (cjW (exc "RuntimeError")) (by decide +kernel)
def TerminateBrokenL (p : V → M V) : Prop := Obeys TerminateBrokenAt p
def tbW (p : String := "linux") (c : A := ok) : World := slW [("platform", txt p)] [("close", [c])]
theorem terminateBroken_wrong1 : ¬TerminateBrokenL (fun a => seenAs "platform" (txt "win32") (terminateBroken a)) := wr terminateBroken_iff me1 tbW (by decide +kernel)
theorem terminateBroken_wrong2 : ¬TerminateBrokenL (fun a => seenAs "platform" (txt "linux") (terminateBroken a)) := wr terminateBroken_iff me1 (tbW "win32") (by decide +kernel)
theorem terminateBroken_wrong3 : ¬TerminateBrokenL (fun a => skip "join_thread" (terminateBroken a)) := wr terminateBroken_iff me1 tbW (by decide +kernel)
theorem terminateBroken_wrong4 : ¬TerminateBrokenL (fun a => passes "OSError" (terminateBroken a)) := wr terminateBroken_iff me1 (tbW (c := exc "OSError")) (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
