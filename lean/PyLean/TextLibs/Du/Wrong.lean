import PyLean.TextLibs.Du.Model
import PyLean.TextLibs.Pr.WrongProc

/-! Lib/multiprocessing/dummy: wrong functions that the laws of Du/Model.lean refuse, and what poll(None) should not do -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The current process is the parent; kids is its _children, r what Thread.start() gives. -/
def stW (kids : A := o 6) (r : A := ok) : World := slW [("_parent", o 5), ("_children", kids)] [("current_process", [o 5]), ("threading.Thread.start", [r])]
def stW' : World := slW [("_parent", o 5)] [("current_process", [o 7]), ("repr", [txt "<p>", txt "<c>"])]
def tpW : World := slW [] [("import", [.ok (V.list [st "make"])])]
def exW (alive : A) (started : A := yes) : World := slW [("_start_called", started)] [("is_alive", [alive])]
/-- One child -/
def chW (alive : A) : World := slW [("_children", o 6)] [("current_process", [o 5]), ("iter", [o 94]), ("next", [o 8, err "StopIteration"]), ("is_alive", [alive])]
def spW (l : V := V.list [V.list [st "b", .int 2], V.list [st "_c", .int 3], V.list [st "a", .int 1]]) : World := slW [("__dict__", o 5), ("__class__", o 6), ("__name__", txt "N")] [("items", [.ok l])]
def vrW (n : A := txt "Value") : World := slW [("__name__", n), ("_typecode", txt "i"), ("_value", int 7)] [("type", [o 5])]
def acW : World := slW [("_backlog_queue", o 5)] [("get", [tuple [.obj 7, .obj 8]])]
def quW : World := slW [] [("Queue", [o 7, o 8]), ("Connection", [o 9, o 10])]
def poW (n : List A := [int 0]) : World := slW [("_in", o 5), ("not_empty", o 6)] [("qsize", n)]
/-- The target is dropped. -/
theorem init_wrong1 : ¬Law DummyInitAt (fun a => dummyInit { a with target := none }) := no_lawG dummyInit_iff [] 60 ⟨me1, none, some (.obj 3), some (st "n"), some (V.list [.int 1]), some (.obj 4)⟩ w0 s0 (by decide +kernel)
/-- The name is dropped. -/
theorem init_wrong2 : ¬Law DummyInitAt (fun a => dummyInit { a with name := none }) := no_lawG dummyInit_iff [] 60 ⟨me1, none, some (.obj 3), some (st "n"), some (V.list [.int 1]), some (.obj 4)⟩ w0 s0 (by decide +kernel)
/-- args are dropped. -/
theorem init_wrong3 : ¬Law DummyInitAt (fun a => dummyInit { a with args := none }) := no_lawG dummyInit_iff [] 60 ⟨me1, none, some (.obj 3), some (st "n"), some (V.list [.int 1]), some (.obj 4)⟩ w0 s0 (by decide +kernel)
/-- kwargs are dropped. -/
theorem init_wrong4 : ¬Law DummyInitAt (fun a => dummyInit { a with kwargs := none }) := no_lawG dummyInit_iff [] 60 ⟨me1, none, some (.obj 3), some (st "n"), some (V.list [.int 1]), some (.obj 4)⟩ w0 s0 (by decide +kernel)
/-- args is None when it is left out. -/
theorem init_wrong5 : ¬Law DummyInitAt (fun a => dummyInit { a with args := some (dflt a.args .none) }) := no_lawG dummyInit_iff [] 60 ⟨me1, none, none, none, none, none⟩ w0 s0 (by decide +kernel)
/-- It begins as started. -/
theorem init_wrong6 : ¬Law DummyInitAt (fun a => setTo "_start_called" (.bool true) (dummyInit a)) := no_lawG dummyInit_iff [] 60 ⟨me1, none, none, none, none, none⟩ w0 s0 (by decide +kernel)
/-- The children are a dict of its own. -/
theorem init_wrong7 : ¬Law DummyInitAt (fun a => sk "weakref.WeakKeyDictionary" (dummyInit a)) := no_lawG dummyInit_iff [] 60 ⟨me1, none, none, none, none, none⟩ w0 s0 (by decide +kernel)
/-- _pid is not set. -/
theorem init_wrong8 : ¬Law DummyInitAt (fun a => ns "_pid" (dummyInit a)) := no_lawG dummyInit_iff [] 60 ⟨me1, none, none, none, none, none⟩ w0 s0 (by decide +kernel)
/-- Any thread may start it. -/
theorem start_wrong1 : ¬Law DummyStartAt (fun a => do let p ← rd a "_parent"; let _ ← fn "current_process"; let _ ← rd a "_parent"; let _ ← fn "threading.Thread.start" [a]; return p) := no_lawG dummyStart_iff [] 60 me1 stW' s0 (by decide +kernel)
/-- The parent does not learn of it. -/
theorem start_wrong2 : ¬Law DummyStartAt (fun a => sk "[]=" (dummyStart a)) := no_lawG dummyStart_iff [] 60 me1 stW s0 (by decide +kernel)
/-- A parent without _children is an error (bpo-14881). -/
theorem start_wrong3 : ¬Law DummyStartAt (fun a => do let p ← rd a "_parent"; let c ← fn "current_process"; if p = c then do let _ ← sets a "_start_called" (.bool true); let d ← rd (← rd a "_parent") "_children"; let _ ← lift (itemSet d a .none); let _ ← fn "threading.Thread.start" [a]; return .none else dummyStart a) := no_lawG dummyStart_iff [] 60 me1 (stW (kids := err "AttributeError")) s0 (by decide +kernel)
/-- _start_called is not set. -/
theorem start_wrong4 : ¬Law DummyStartAt (fun a => ns "_start_called" (dummyStart a)) := no_lawG dummyStart_iff [] 60 me1 stW s0 (by decide +kernel)
/-- An error of the start is not reported. -/
theorem start_wrong5 : ¬Law DummyStartAt (fun a => passL "RuntimeError" (dummyStart a)) := no_lawG dummyStart_iff [] 60 me1 (stW (r := err "RuntimeError")) s0 (by decide +kernel)
/-- 0 while it runs -/
theorem exitcode_wrong1 : ¬Law DummyExitAt (fun a => hear "is_alive" no (dummyExit a)) := no_lawG dummyExit_iff [] 60 me1 (exW yes) s0 (by decide +kernel)
/-- 0 before the start -/
theorem exitcode_wrong2 : ¬Law DummyExitAt (fun a => seeA "_start_called" yes (dummyExit a)) := no_lawG dummyExit_iff [] 60 me1 (exW no (started := no)) s0 (by decide +kernel)
/-- None for one that has ended -/
theorem exitcode_wrong3 : ¬Law DummyExitAt (fun a => andV .none (dummyExit a)) := no_lawG dummyExit_iff [] 60 me1 (exW no) s0 (by decide +kernel)
/-- 1 -/
theorem exitcode_wrong4 : ¬Law DummyExitAt (fun a => do let v ← dummyExit a; if v = .int 0 then return .int 1 else return v) := no_lawG dummyExit_iff [] 60 me1 (exW no) s0 (by decide +kernel)
/-- Those that have ended stay. -/
theorem children_wrong1 : ¬Law LiveKidsAt (fun a => sk "pop" (liveKids a)) := no_lawG liveKids_iff [] 60 () (chW no) s0 (by decide +kernel)
/-- Those that run are taken out. -/
theorem children_wrong2 : ¬Law LiveKidsAt (fun a => hear "is_alive" no (liveKids a)) := no_lawG liveKids_iff [] 60 () (chW yes) s0 (by decide +kernel)
/-- The dict itself -/
theorem children_wrong3 : ¬Law LiveKidsAt (fun a => do let _ ← liveKids a; return .obj 6) := no_lawG liveKids_iff [] 60 () (chW no) s0 (by decide +kernel)
/-- pop() without a default -/
theorem children_wrong4 : ¬Law LiveKidsAt (fun a => argM "pop" (fun l => l.take 1) (liveKids a)) := no_lawG liveKids_iff [] 60 () (chW no) s0 (by decide +kernel)
/-- It is not there. -/
theorem passes_wrong1 : ¬Law PassesAt (fun _ => fail (builtinX "NotImplementedError" ["RuntimeError"] [])) := no_lawG passes_iff [] 60 () w0 s0 (by decide +kernel)
/-- It asks the context. -/
theorem passes_wrong2 : ¬Law PassesAt (fun _ => do let v ← fn "context.freeze_support"; return v) := no_lawG passes_iff [] 60 () w0 s0 (by decide +kernel)
/-- True -/
theorem passes_wrong3 : ¬Law PassesAt (fun _ => return .bool true) := no_lawG passes_iff [] 60 () w0 s0 (by decide +kernel)
/-- Hidden names are dropped. -/
theorem space_wrong1 : ¬Law SpaceInitAt (fun a => spaceInit (a.1, a.2.filter fun p => p.1.head? ≠ some 95)) := no_lawG spaceInit_iff [] 60 ((me1, [(cs "a", .int 1), (cs "_b", .int 2)])) w0 s0 (by decide +kernel)
/-- Nothing is stored. -/
theorem space_wrong2 : ¬Law SpaceInitAt (fun a => sk "update" (spaceInit a)) := no_lawG spaceInit_iff [] 60 ((me1, [(cs "a", .int 1), (cs "_b", .int 2)])) w0 s0 (by decide +kernel)
/-- An error is not reported. -/
theorem space_wrong3 : ¬Law SpaceInitAt (fun a => passL "OSError" (spaceInit a)) := no_lawG spaceInit_iff [] 60 ((me1, [(cs "a", .int 1), (cs "_b", .int 2)])) (slW [] [("update", [ose])]) s0 (by decide +kernel)
/-- Hidden names are shown. -/
theorem spaceRepr_wrong1 : ¬Law SpaceReprAt (fun a => do let v ← spaceRepr a; if v = st "N(a=1, b=2)" then return st "N(_c=3, a=1, b=2)" else return v) := no_lawG spaceRepr_iff [] 60 me1 spW s0 (by decide +kernel)
/-- They are not sorted. -/
theorem spaceRepr_wrong2 : ¬Law SpaceReprAt (fun a => do let v ← spaceRepr a; if v = st "N(a=1, b=2)" then return st "N(b=2, a=1)" else return v) := no_lawG spaceRepr_iff [] 60 me1 spW s0 (by decide +kernel)
/-- Without a blank -/
theorem spaceRepr_wrong3 : ¬Law SpaceReprAt (fun a => do let v ← spaceRepr a; if v = st "N(a=1, b=2)" then return st "N(a=1,b=2)" else return v) := no_lawG spaceRepr_iff [] 60 me1 spW s0 (by decide +kernel)
/-- Always 'Namespace' -/
theorem spaceRepr_wrong4 : ¬Law SpaceReprAt (fun a => do let v ← spaceRepr a; if v = st "N(a=1, b=2)" then return st "Namespace(a=1, b=2)" else return v) := no_lawG spaceRepr_iff [] 60 me1 spW s0 (by decide +kernel)
/-- %s and not %r -/
theorem spaceRepr_wrong5 : ¬Law SpaceReprAt (fun a => do let v ← spaceRepr a; if v = st "N(a='x')" then return st "N(a=x)" else return v) := no_lawG spaceRepr_iff [] 60 me1 (spW (V.list [V.list [st "a", st "x"]])) s0 (by decide +kernel)
/-- A name that is no text is left out. -/
theorem spaceRepr_wrong6 : ¬Law SpaceReprAt (fun a => passL "AttributeError" (spaceRepr a)) := no_lawG spaceRepr_iff [] 60 me1 (spW (V.list [V.list [.int 5, .int 1]])) s0 (by decide +kernel)
/-- The lock is given too. -/
theorem array_wrong1 : ¬Law ArrayNewAt (fun a => do let v ← fn "array.array" [a.1, a.2.1, dflt a.2.2 (.bool true)]; return v) := no_lawG arrayNew_iff [] 60 ((st "i", .obj 3, none)) w0 s0 (by decide +kernel)
/-- The content is dropped. -/
theorem array_wrong2 : ¬Law ArrayNewAt (fun a => argF "array.array" (fun l => l.take 1) (arrayNew a)) := no_lawG arrayNew_iff [] 60 ((st "i", .obj 3, none)) w0 s0 (by decide +kernel)
/-- lock=True is refused. -/
theorem array_wrong3 : ¬Law ArrayNewAt (fun a => do if a.2.2 = some (.bool true) then fail (typeX (cs "lock")) else arrayNew a) := no_lawG arrayNew_iff [] 60 ((st "i", .obj 3, some (.bool true))) w0 s0 (by decide +kernel)
/-- The sequence itself -/
theorem array_wrong4 : ¬Law ArrayNewAt (fun a => andV a.2.1 (arrayNew a)) := no_lawG arrayNew_iff [] 60 ((st "i", .obj 3, none)) w0 s0 (by decide +kernel)
/-- typecode and value change places. -/
theorem value_wrong1 : ¬Law ValueInitAt (fun a => valueInit (a.1, a.2.2.1, a.2.1, a.2.2.2)) := no_lawG valueInit_iff [] 60 ((me1, st "i", .int 7, none)) w0 s0 (by decide +kernel)
/-- The value is not stored. -/
theorem value_wrong2 : ¬Law ValueInitAt (fun a => ns "_value" (valueInit a)) := no_lawG valueInit_iff [] 60 ((me1, st "i", .int 7, none)) w0 s0 (by decide +kernel)
/-- The lock is stored. -/
theorem value_wrong3 : ¬Law ValueInitAt (fun a => do let v ← valueInit a; let _ ← sets a.1 "_lock" (dflt a.2.2.2 (.bool true)); return v) := no_lawG valueInit_iff [] 60 ((me1, st "i", .int 7, none)) w0 s0 (by decide +kernel)
/-- The typecode is not stored. -/
theorem value_wrong4 : ¬Law ValueInitAt (fun a => ns "_typecode" (valueInit a)) := no_lawG valueInit_iff [] 60 ((me1, st "i", .int 7, none)) w0 s0 (by decide +kernel)
/-- The typecode -/
theorem valueGet_wrong1 : ¬Law (OwnFieldAt "_value") (ownField "_typecode") := no_lawG ownField_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- A missing one is None. -/
theorem valueGet_wrong2 : ¬Law (OwnFieldAt "_value") (fun a => passL "AttributeError" (ownField "_value" a)) := no_lawG ownField_iff [] 60 me1 (slW [("_value", err "AttributeError")] []) s0 (by decide +kernel)
/-- 0 -/
theorem valueGet_wrong3 : ¬Law (OwnFieldAt "_value") (fun a => andV (.int 0) (ownField "_value" a)) := no_lawG ownField_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- Nothing is stored. -/
theorem valueSet_wrong1 : ¬Law ValueSetAt (fun a => ns "_value" (valueSet a)) := no_lawG valueSet_iff [] 60 ((me1, .int 5)) w0 s0 (by decide +kernel)
/-- The value is given. -/
theorem valueSet_wrong2 : ¬Law ValueSetAt (fun a => andV a.2 (valueSet a)) := no_lawG valueSet_iff [] 60 ((me1, .int 5)) w0 s0 (by decide +kernel)
/-- The typecode too -/
theorem valueSet_wrong3 : ¬Law ValueSetAt (fun a => do let v ← valueSet a; let _ ← sets a.1 "_typecode" (← fn "type" [a.2]); return v) := no_lawG valueSet_iff [] 60 ((me1, .int 5)) w0 s0 (by decide +kernel)
/-- %s for the typecode -/
theorem valueRepr_wrong1 : ¬Law ValueReprAt (fun a => do let v ← valueRepr a; if v = st "<Value('i', 7)>" then return st "<Value(i, 7)>" else return v) := no_lawG valueRepr_iff [] 60 me1 vrW s0 (by decide +kernel)
/-- Without the typecode -/
theorem valueRepr_wrong2 : ¬Law ValueReprAt (fun a => do let v ← valueRepr a; if v = st "<Value('i', 7)>" then return st "<Value(7)>" else return v) := no_lawG valueRepr_iff [] 60 me1 vrW s0 (by decide +kernel)
/-- Without the angles -/
theorem valueRepr_wrong3 : ¬Law ValueReprAt (fun a => do let v ← valueRepr a; if v = st "<Value('i', 7)>" then return st "Value('i', 7)" else return v) := no_lawG valueRepr_iff [] 60 me1 vrW s0 (by decide +kernel)
/-- Always 'Value' -/
theorem valueRepr_wrong4 : ¬Law ValueReprAt (fun a => do let v ← valueRepr a; if v = st "<V2('i', 7)>" then return st "<Value('i', 7)>" else return v) := no_lawG valueRepr_iff [] 60 me1 (vrW (txt "V2")) s0 (by decide +kernel)
/-- Another module -/
theorem manager_wrong1 : ¬Law TheManagerAt (fun _ => do let v ← lift (itemGet (← rd (cls "sys") "modules") (st "multiprocessing")); return v) := no_lawG theManager_iff [] 60 () w0 s0 (by decide +kernel)
/-- A new object -/
theorem manager_wrong2 : ¬Law TheManagerAt (fun _ => fn "SyncManager") := no_lawG theManager_iff [] 60 () w0 s0 (by decide +kernel)
/-- A missing module is None. -/
theorem manager_wrong3 : ¬Law TheManagerAt (fun a => passL "KeyError" (theManager a)) := no_lawG theManager_iff [] 60 () (slW [] [("[]", [err "KeyError"])]) s0 (by decide +kernel)
/-- The number is dropped. -/
theorem pool_wrong1 : ¬Law ThreadPoolAt (fun a => threadPool (none, a.2)) := no_lawG threadPool_iff [] 60 ((some (.int 4), some (.obj 3), some (V.list [.int 1]))) tpW s0 (by decide +kernel)
/-- The initializer is dropped. -/
theorem pool_wrong2 : ¬Law ThreadPoolAt (fun a => threadPool (a.1, none, a.2.2)) := no_lawG threadPool_iff [] 60 ((some (.int 4), some (.obj 3), some (V.list [.int 1]))) tpW s0 (by decide +kernel)
/-- initargs are dropped. -/
theorem pool_wrong3 : ¬Law ThreadPoolAt (fun a => threadPool (a.1, a.2.1, none)) := no_lawG threadPool_iff [] 60 ((some (.int 4), some (.obj 3), some (V.list [.int 1]))) tpW s0 (by decide +kernel)
/-- initargs is None when it is left out. -/
theorem pool_wrong4 : ¬Law ThreadPoolAt (fun a => threadPool (a.1, a.2.1, some (dflt a.2.2 .none))) := no_lawG threadPool_iff [] 60 ((none, none, none)) tpW s0 (by decide +kernel)
/-- One thread when the number is left out -/
theorem pool_wrong5 : ¬Law ThreadPoolAt (fun a => threadPool (some (dflt a.1 (.int 1)), a.2)) := no_lawG threadPool_iff [] 60 ((none, none, none)) tpW s0 (by decide +kernel)
/-- A backlog of 0 when it is left out -/
theorem listener_wrong1 : ¬Law ListInitAt (fun a => listInit (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (.int 0)))) := no_lawG listInit_iff [] 60 ((me1, none, none, none)) w0 s0 (by decide +kernel)
/-- The backlog is dropped. -/
theorem listener_wrong2 : ¬Law ListInitAt (fun a => listInit (a.1, a.2.1, a.2.2.1, none)) := no_lawG listInit_iff [] 60 ((me1, some (st "a"), some .none, some (.int 5))) w0 s0 (by decide +kernel)
/-- The queue is not kept. -/
theorem listener_wrong3 : ¬Law ListInitAt (fun a => ns "_backlog_queue" (listInit a)) := no_lawG listInit_iff [] 60 ((me1, none, none, none)) w0 s0 (by decide +kernel)
/-- The address is kept. -/
theorem listener_wrong4 : ¬Law ListInitAt (fun a => do let v ← listInit a; let _ ← sets a.1 "_address" (dflt a.2.1 .none); return v) := no_lawG listInit_iff [] 60 ((me1, some (st "a"), some .none, some (.int 5))) w0 s0 (by decide +kernel)
/-- The two queues change places. -/
theorem accept_wrong1 : ¬Law AcceptDAt (fun a => argF "Connection" List.reverse (acceptD a)) := no_lawG acceptD_iff [] 60 me1 acW s0 (by decide +kernel)
/-- The pair is one argument. -/
theorem accept_wrong2 : ¬Law AcceptDAt (fun a => argF "Connection" (fun l => [V.list l]) (acceptD a)) := no_lawG acceptD_iff [] 60 me1 acW s0 (by decide +kernel)
/-- It does not wait. -/
theorem accept_wrong3 : ¬Law AcceptDAt (fun a => argM "get" (fun _ => [.bool false]) (acceptD a)) := no_lawG acceptD_iff [] 60 me1 acW s0 (by decide +kernel)
/-- The pair itself -/
theorem accept_wrong4 : ¬Law AcceptDAt (fun a => do let v ← me (← rd a "_backlog_queue") "get"; return v) := no_lawG acceptD_iff [] 60 me1 acW s0 (by decide +kernel)
/-- Nothing -/
theorem listClose_wrong1 : ¬Law ListCloseAt (fun _ => return .none) := no_lawG listClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- The queue is shut down. -/
theorem listClose_wrong2 : ¬Law ListCloseAt (fun a => do let _ ← me (← rd a "_backlog_queue") "shutdown"; listClose a) := no_lawG listClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- False and not None -/
theorem listClose_wrong3 : ¬Law ListCloseAt (fun a => setTo "_backlog_queue" (.bool false) (listClose a)) := no_lawG listClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- None -/
theorem address_wrong1 : ¬Law (OwnFieldAt "_backlog_queue") (fun a => andV .none (ownField "_backlog_queue" a)) := no_lawG ownField_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- Another attribute -/
theorem address_wrong2 : ¬Law (OwnFieldAt "_backlog_queue") (ownField "_address") := no_lawG ownField_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- A missing one is None. -/
theorem address_wrong3 : ¬Law (OwnFieldAt "_backlog_queue") (fun a => passL "AttributeError" (ownField "_backlog_queue" a)) := no_lawG ownField_iff [] 60 me1 (slW [("_backlog_queue", err "AttributeError")] []) s0 (by decide +kernel)
/-- None -/
theorem enter_wrong1 : ¬Law ItselfAt (fun _ => return .none) := no_lawG itself_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- A new connection -/
theorem enter_wrong2 : ¬Law ItselfAt (fun _ => fn "Connection") := no_lawG itself_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- Its queue -/
theorem enter_wrong3 : ¬Law ItselfAt (ownField "_backlog_queue") := no_lawG itself_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- It is not closed. -/
theorem leave_wrong1 : ¬Law LeavesAt (fun _ => return .none) := no_lawG leaves_iff [] 60 ((me1, .none, .none, .none)) w0 s0 (by decide +kernel)
/-- The answer of close() is given, so that an exception is lost. -/
theorem leave_wrong2 : ¬Law LeavesAt (fun a => do let v ← me a.1 "close"; return v) := no_lawG leaves_iff [] 60 ((me1, .none, .none, .none)) (slW [] [("close", [yes])]) s0 (by decide +kernel)
/-- After an exception it is not closed. -/
theorem leave_wrong3 : ¬Law LeavesAt (fun a => do if a.2.1 = .none then leaves a else return .none) := no_lawG leaves_iff [] 60 ((me1, .obj 3, .obj 4, .none)) w0 s0 (by decide +kernel)
/-- An error of close() is not reported. -/
theorem leave_wrong4 : ¬Law LeavesAt (fun a => passL "OSError" (leaves a)) := no_lawG leaves_iff [] 60 ((me1, .none, .none, .none)) (slW [] [("close", [ose])]) s0 (by decide +kernel)
/-- Both sides have the same ends. -/
theorem client_wrong1 : ¬Law ClientDAt (fun a => argF "Connection" List.reverse (clientD a)) := no_lawG clientD_iff [] 60 (.obj 3) quW s0 (by decide +kernel)
/-- The listener does not learn of it. -/
theorem client_wrong2 : ¬Law ClientDAt (fun a => sk "put" (clientD a)) := no_lawG clientD_iff [] 60 (.obj 3) quW s0 (by decide +kernel)
/-- One queue for both directions -/
theorem client_wrong3 : ¬Law ClientDAt (fun a => do let q ← fn "Queue"; let _ ← me a "put" [V.list [q, q]]; let v ← fn "Connection" [q, q]; return v) := no_lawG clientD_iff [] 60 (.obj 3) quW s0 (by decide +kernel)
/-- Both ends are alike. -/
theorem pipe_wrong1 : ¬Law PipeDAt (fun _ => do let a ← fn "Queue"; let b ← fn "Queue"; let c ← fn "Connection" [a, b]; let d ← fn "Connection" [a, b]; return V.list [c, d]) := no_lawG pipeD_iff [] 60 none quW s0 (by decide +kernel)
/-- One queue -/
theorem pipe_wrong2 : ¬Law PipeDAt (fun _ => do let a ← fn "Queue"; let c ← fn "Connection" [a, a]; let d ← fn "Connection" [a, a]; return V.list [c, d]) := no_lawG pipeD_iff [] 60 none quW s0 (by decide +kernel)
/-- duplex=False is refused. -/
theorem pipe_wrong3 : ¬Law PipeDAt (fun a => do if a = some (.bool false) then fail (typeX (cs "duplex")) else pipeD a) := no_lawG pipeD_iff [] 60 (some (.bool false)) quW s0 (by decide +kernel)
/-- One end -/
theorem pipe_wrong4 : ¬Law PipeDAt (fun a => do let v ← pipeD a; return nthV (v.members.getD []) 0) := no_lawG pipeD_iff [] 60 none quW s0 (by decide +kernel)
/-- The queues change places. -/
theorem conn_wrong1 : ¬Law ConnInitAt (fun a => connInit (a.1, a.2.2, a.2.1)) := no_lawG connInit_iff [] 60 ((me1, .obj 3, .obj 4)) w0 s0 (by decide +kernel)
/-- send_bytes is missing. -/
theorem conn_wrong2 : ¬Law ConnInitAt (fun a => ns "send_bytes" (connInit a)) := no_lawG connInit_iff [] 60 ((me1, .obj 3, .obj 4)) w0 s0 (by decide +kernel)
/-- recv does not wait. -/
theorem conn_wrong3 : ¬Law ConnInitAt (fun a => asA "get" "get_nowait" (connInit a)) := no_lawG connInit_iff [] 60 ((me1, .obj 3, .obj 4)) w0 s0 (by decide +kernel)
/-- recv_bytes is missing. -/
theorem conn_wrong4 : ¬Law ConnInitAt (fun a => ns "recv_bytes" (connInit a)) := no_lawG connInit_iff [] 60 ((me1, .obj 3, .obj 4)) w0 s0 (by decide +kernel)
/-- The time limit is dropped. -/
theorem poll_wrong1 : ¬Law PollDAt (fun a => pollD (a.1, none)) := no_lawG pollD_iff [] 60 ((me1, some (.int 3))) poW s0 (by decide +kernel)
/-- It waits when no limit is given. -/
theorem poll_wrong2 : ¬Law PollDAt (fun a => pollD (a.1, some (dflt a.2 (.int 1)))) := no_lawG pollD_iff [] 60 ((me1, none)) poW s0 (by decide +kernel)
/-- False when the time is over, without a second look -/
theorem poll_wrong3 : ¬Law PollDAt (fun a => andV (.bool false) (pollD a)) := no_lawG pollD_iff [] 60 ((me1, some (.int 3))) (poW [int 0, int 1]) s0 (by decide +kernel)
/-- One object is not enough. -/
theorem poll_wrong4 : ¬Law PollDAt (fun a => do let n ← me (← rd a.1 "_in") "qsize"; let v ← lift (gtM n (.int 1)); if (← is v) = true then return .bool true else return .bool false) := no_lawG pollD_iff [] 60 ((me1, none)) (poW [int 1]) s0 (by decide +kernel)
/-- The condition is not locked. -/
theorem poll_wrong5 : ¬Law PollDAt (fun a => sk "with" (pollD a)) := no_lawG pollD_iff [] 60 ((me1, some (.int 3))) poW s0 (by decide +kernel)
/-- None is no limit, as the documentation has it. -/
theorem poll_wrong6 : ¬Law PollDAt (fun a => do let r ← moreIn a.1; if (← is r) = true then return .bool true else do if a.2 = some .none then return .bool false else pollD a) := no_lawG pollD_iff [] 60 ((me1, some .none)) poW s0 (by decide +kernel)
/-- The queue is shut down. -/
theorem connClose_wrong1 : ¬Law MainCloseAt (fun a => do let _ ← me (← rd a "_in") "shutdown"; return .none) := no_lawG mainClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- _in is None then. -/
theorem connClose_wrong2 : ¬Law MainCloseAt (fun a => do let _ ← sets a "_in" .none; return .none) := no_lawG mainClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- A second close() is an error. -/
theorem connClose_wrong3 : ¬Law MainCloseAt (fun _ => fail (osErr "handle is closed")) := no_lawG mainClose_iff [] 60 me1 w0 s0 (by decide +kernel)
/-- When every call of the outside gives an answer, poll(None) does not end with the TypeError of a comparison of None with 0.0. -/
def PollForever : Prop := ∀ (o : V) (w : World) (s : S) (y : R V), (∀ c s, ∃ v, (w.run c s).1 = .ok v) → Gives (pollD (o, some .none)) w s y → y.1 ≠ .error (builtinX "TypeError" [] (cs "'<=' not supported between instances of 'NoneType' and 'float'"))
/-- _in is the object 5, and its qsize() gives 0. -/
def emptyW : World := ⟨fun c s => (.ok (if c.fn = cs "()" then .int 0 else .obj 5), s.attrs), fun _ _ => ([], none)⟩
theorem pollForever_refuted : ¬PollForever := fun L => by
  have h : (((pollD (me1, some .none)).run 60 emptyW s0).map (·.1)) = some (.error (builtinX "TypeError" [] (cs "'<=' not supported between instances of 'NoneType' and 'float'"))) := by decide +kernel
  cases q : (pollD (me1, some .none)).run 60 emptyW s0 with
  | none => rw [q] at h; cases h
  | some y => rw [q] at h; exact L me1 emptyW s0 y (fun _ _ => ⟨_, rfl⟩) ⟨60, q⟩ (Option.some.inj h)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du
