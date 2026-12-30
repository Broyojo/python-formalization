import PyLean.TextLibs.Pr.Proc
import PyLean.TextLibs.Sy.WrongSem

/-! Lib/multiprocessing/process.py: wrong functions that the laws of Pr/Proc.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def GP : List String := ["process._current_process", "process._parent_process", "process._process_counter", "process._children"]
/-- The globals; cur is the current process. -/
def gW (cur : V := .obj 90) : S := have_ [("process._current_process", cur), ("process._parent_process", .obj 91), ("process._process_counter", .obj 92), ("process._children", .obj 93)]
/-- self is the current process. -/
def gMe : S := gW me1
def stopIt : A := err "StopIteration"
/-- One child, whose poll() gives r -/
def kiW (r : A := ok) : World := slW [("_popen", o 6)] [("iter", [o 94]), ("next", [o 5, stopIt]), ("poll", [r])]
def piW : World := slW [("_identity", tuple [.int 1]), ("name", txt "Main"), ("__name__", txt "Process")] [("next", [int 7]), ("copy", [o 8]), ("os.getpid", [int 100]), ("dict", [o 9]), ("type", [o 5])]
def clW (r : A) : World := slW [("_closed", r)] []
def ruW (r : A := o 9) : World := slW [("_target", .ok (V.list [st "job"])), ("_args", tuple [.int 1, .int 2]), ("_kwargs", .ok (newV (have_ []) 0 (.dict (V.list [V.list [st "a", .int 1]]))))] [("job", [r])]
/-- _popen gives first until it is stored, and then the object 7; pid is what os.getpid() gives. -/
def srW (first : A := ok) (pid : Int := 100) (daemon : A := no) : World :=
  let w := slW [("_parent_pid", int 100)] [("os.getpid", [int pid]), ("get", [daemon]), ("_Popen", [o 7])]
  { w with run := fun c s => if isAttr "_popen" c = true then (if (s.log.any fun d => decide (d.fn = cs "setattr")) = true then o 7 else first, s.attrs) else w.run c s }
def joW (r : A := int 0) (pid : Int := 100) (p : A := o 7) : World := slW [("_popen", p), ("_parent_pid", int 100), ("pid", int 9)] [("os.getpid", [int pid]), ("wait", [r]), ("poll", [r])]
/-- No _popen -/
def npW : World := slW [("_popen", ok), ("_config", o 6)] []
/-- The parent -/
theorem current_wrong1 : ¬Law (OwnGlobalAt "_current_process") (ownGlobal "_parent_process") := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- Always None -/
theorem current_wrong2 : ¬Law (OwnGlobalAt "_current_process") (fun _ => return .none) := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- A new object -/
theorem current_wrong3 : ¬Law (OwnGlobalAt "_current_process") (fun _ => fn "BaseProcess") := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- The process itself -/
theorem parent_wrong1 : ¬Law (OwnGlobalAt "_parent_process") (ownGlobal "_current_process") := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- Always None -/
theorem parent_wrong2 : ¬Law (OwnGlobalAt "_parent_process") (fun _ => return .none) := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- A new object -/
theorem parent_wrong3 : ¬Law (OwnGlobalAt "_parent_process") (fun _ => fn "_ParentProcess") := no_lawG ownGlobal_iff GP 60 () w0 gW (by decide +kernel)
/-- Those that have ended are not taken out before. -/
theorem activeKids_wrong1 : ¬Law ActiveKidsAt (fun a => sk "_cleanup" (activeKids a)) := no_lawG activeKids_iff GP 60 () kiW gW (by decide +kernel)
/-- The set itself -/
theorem activeKids_wrong2 : ¬Law ActiveKidsAt (fun _ => do let _ ← fn "_cleanup"; let v ← lift (gP "_children"); return v) := no_lawG activeKids_iff GP 60 () kiW gW (by decide +kernel)
/-- A tuple -/
theorem activeKids_wrong3 : ¬Law ActiveKidsAt (fun _ => do let _ ← fn "_cleanup"; let l ← listL (← lift (gP "_children")); return V.list l) := no_lawG activeKids_iff GP 60 () kiW gW (by decide +kernel)
/-- None of them -/
theorem activeKids_wrong4 : ¬Law ActiveKidsAt (fun a => do let _ ← activeKids a; let v ← lift (newOf []); return v) := no_lawG activeKids_iff GP 60 () kiW gW (by decide +kernel)
/-- An ended one stays. -/
theorem cleanup_wrong1 : ¬Law CleanupAt (fun a => sk "discard" (cleanup a)) := no_lawG cleanup_iff GP 60 () (kiW (int 0)) gW (by decide +kernel)
/-- One that runs is taken out. -/
theorem cleanup_wrong2 : ¬Law CleanupAt (fun a => hear "poll" (int 0) (cleanup a)) := no_lawG cleanup_iff GP 60 () (kiW ok) gW (by decide +kernel)
/-- An exit code of 0 is taken for None. -/
theorem cleanup_wrong3 : ¬Law CleanupAt (fun _ => do let l ← listL (← lift (gP "_children")); let p := l.headD .none; let c ← rd p "_popen"; if (← is c) = true then do let r ← me c "poll"; if (← is r) = true then dropKid p .none else return .none else return .none) := no_lawG cleanup_iff GP 60 () (kiW (int 0)) gW (by decide +kernel)
/-- An error of poll() is not reported. -/
theorem cleanup_wrong4 : ¬Law CleanupAt (fun a => passL "OSError" (cleanup a)) := no_lawG cleanup_iff GP 60 () (kiW ose) gW (by decide +kernel)
/-- None -/
theorem noPopen_wrong1 : ¬Law NoPopenAt (fun _ => return .none) := no_lawG noPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- With a text -/
theorem noPopen_wrong2 : ¬Law NoPopenAt (fun _ => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "_Popen"))) := no_lawG noPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A TypeError -/
theorem noPopen_wrong3 : ¬Law NoPopenAt (fun _ => fail (typeX [])) := no_lawG noPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A group is not refused. -/
theorem init_wrong1 : ¬Law ProcInitAt (fun a => procInit { a with group := none }) := no_lawG procInit_iff GP 60 ⟨me1, some (.obj 2), none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- The target is dropped. -/
theorem init_wrong2 : ¬Law ProcInitAt (fun a => procInit { a with target := none }) := no_lawG procInit_iff GP 60 ⟨me1, none, some (.obj 3), none, some (V.list [.int 1]), some (.obj 4), none⟩ piW gW (by decide +kernel)
/-- args are dropped. -/
theorem init_wrong3 : ¬Law ProcInitAt (fun a => procInit { a with args := none }) := no_lawG procInit_iff GP 60 ⟨me1, none, some (.obj 3), none, some (V.list [.int 1]), some (.obj 4), none⟩ piW gW (by decide +kernel)
/-- kwargs are dropped. -/
theorem init_wrong4 : ¬Law ProcInitAt (fun a => procInit { a with kwargs := none }) := no_lawG procInit_iff GP 60 ⟨me1, none, some (.obj 3), none, some (V.list [.int 1]), some (.obj 4), none⟩ piW gW (by decide +kernel)
/-- The name is dropped. -/
theorem init_wrong5 : ¬Law ProcInitAt (fun a => procInit { a with name := none }) := no_lawG procInit_iff GP 60 ⟨me1, none, none, some (st "n"), none, none, none⟩ piW gW (by decide +kernel)
/-- daemon=False is not set. -/
theorem init_wrong6 : ¬Law ProcInitAt (fun a => procInit { a with daemon := none }) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, some (.bool false)⟩ piW gW (by decide +kernel)
/-- daemon is always set. -/
theorem init_wrong7 : ¬Law ProcInitAt (fun a => procInit { a with daemon := some (dflt a.daemon (.bool false)) }) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- The configuration is shared with the current process. -/
theorem init_wrong8 : ¬Law ProcInitAt (fun a => hear "copy" (o 77) (procInit a)) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- It is not counted among the processes. -/
theorem init_wrong9 : ¬Law ProcInitAt (fun a => sk "add" (procInit a)) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- The number is not taken from the counter. -/
theorem init_wrong10 : ¬Law ProcInitAt (fun a => hear "next" (int 1) (procInit a)) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- The name of the parent is not kept. -/
theorem init_wrong11 : ¬Law ProcInitAt (fun a => ns "_parent_name" (procInit a)) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- It begins as closed. -/
theorem init_wrong12 : ¬Law ProcInitAt (fun a => setTo "_closed" (.bool true) (procInit a)) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- '_' in the name -/
theorem init_wrong13 : ¬Law ProcInitAt (fun a => do let v ← procInit a; let _ ← sets a.self "_name" (st "Process_7"); return v) := no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ piW gW (by decide +kernel)
/-- A StopIteration of iter(self._identity) becomes a RuntimeError too. -/
theorem init_wrong14 : ¬Law ProcInitAt (fun a => do match ← tryL (procInit a) ["StopIteration"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration")) | .inr v => return v) :=
  no_lawG procInit_iff GP 60 ⟨me1, none, none, none, none, none, none⟩ (slW [("_identity", o 94), ("name", txt "Main"), ("__name__", txt "Process")] [("next", [int 7]), ("+", [o 94]), ("iter", [stopIt]), ("copy", [o 8]), ("os.getpid", [int 100]), ("dict", [o 9]), ("type", [o 5])]) gW (by decide +kernel)
/-- Never an error -/
theorem checkOpen_wrong1 : ¬Law CheckOpenAt (fun _ => return .none) := no_lawG checkOpen_iff GP 60 me1 (clW yes) gW (by decide +kernel)
/-- The wrong way round -/
theorem checkOpen_wrong2 : ¬Law CheckOpenAt (fun a => do if (← is (← rd a "_closed")) = true then return .none else fail (builtinX "ValueError" [] (cs "process object is closed"))) := no_lawG checkOpen_iff GP 60 me1 (clW no) gW (by decide +kernel)
/-- A RuntimeError -/
theorem checkOpen_wrong3 : ¬Law CheckOpenAt (fun a => do if (← is (← rd a "_closed")) = true then fail (builtinX "RuntimeError" [] (cs "process object is closed")) else return .none) := no_lawG checkOpen_iff GP 60 me1 (clW yes) gW (by decide +kernel)
/-- The target is not called. -/
theorem run_wrong1 : ¬Law RunAt (fun _ => return .none) := no_lawG runM_iff GP 60 me1 ruW gW (by decide +kernel)
/-- Its answer is given. -/
theorem run_wrong2 : ¬Law RunAt (fun a => do let f ← rd a "_target"; let _ ← is f; let f ← rd a "_target"; let x ← rd a "_args"; let k ← rd a "_kwargs"; let v ← lift (starCall f x k); return v) := no_lawG runM_iff GP 60 me1 ruW gW (by decide +kernel)
/-- The named arguments are dropped. -/
theorem run_wrong3 : ¬Law RunAt (fun a => nk "job" (runM a)) := no_lawG runM_iff GP 60 me1 ruW gW (by decide +kernel)
/-- args is one argument. -/
theorem run_wrong4 : ¬Law RunAt (fun a => argM "job" (fun l => [V.list l]) (runM a)) := no_lawG runM_iff GP 60 me1 ruW gW (by decide +kernel)
/-- Its error is not reported. -/
theorem run_wrong5 : ¬Law RunAt (fun a => passL "OSError" (runM a)) := no_lawG runM_iff GP 60 me1 (ruW ose) gW (by decide +kernel)
/-- It is started twice. -/
theorem start_wrong1 : ¬Law StartAt (fun a => seeA "_popen" ok (startM a)) := no_lawG startM_iff GP 60 me1 (srW (first := o 7)) gW (by decide +kernel)
/-- Another process may start it. -/
theorem start_wrong2 : ¬Law StartAt (fun a => hear "os.getpid" (int 100) (startM a)) := no_lawG startM_iff GP 60 me1 (srW (pid := 5)) gW (by decide +kernel)
/-- A daemon may have children. -/
theorem start_wrong3 : ¬Law StartAt (fun a => hear "get" no (startM a)) := no_lawG startM_iff GP 60 me1 (srW (daemon := yes)) gW (by decide +kernel)
/-- A closed one is started. -/
theorem start_wrong4 : ¬Law StartAt (fun a => sk "_check_closed" (startM a)) := no_lawG startM_iff GP 60 me1 srW gW (by decide +kernel)
/-- The others are not cleaned up. -/
theorem start_wrong5 : ¬Law StartAt (fun a => sk "_cleanup" (startM a)) := no_lawG startM_iff GP 60 me1 srW gW (by decide +kernel)
/-- It is not among the children. -/
theorem start_wrong6 : ¬Law StartAt (fun a => sk "add" (startM a)) := no_lawG startM_iff GP 60 me1 srW gW (by decide +kernel)
/-- The target is kept (bpo-30775). -/
theorem start_wrong7 : ¬Law StartAt (fun a => sk "delattr" (startM a)) := no_lawG startM_iff GP 60 me1 srW gW (by decide +kernel)
/-- The sentinel is not kept. -/
theorem start_wrong8 : ¬Law StartAt (fun a => ns "_sentinel" (startM a)) := no_lawG startM_iff GP 60 me1 srW gW (by decide +kernel)
/-- The parent is asked for its daemon, and not the process that starts it. -/
theorem start_wrong9 : ¬Law StartAt (fun a => hear "get" (ok) (startM a)) := no_lawG startM_iff GP 60 me1 (srW (daemon := yes)) gW (by decide +kernel)
/-- Another signal -/
theorem interrupt_wrong1 : ¬Law (TellPopenAt "interrupt") (tellPopen "terminate") := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem interrupt_wrong2 : ¬Law (TellPopenAt "interrupt") (fun a => sk "_check_closed" (tellPopen "interrupt" a)) := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- An error is not reported. -/
theorem interrupt_wrong3 : ¬Law (TellPopenAt "interrupt") (fun a => passL "OSError" (tellPopen "interrupt" a)) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("interrupt", [ose])]) gW (by decide +kernel)
/-- The answer is given. -/
theorem interrupt_wrong4 : ¬Law (TellPopenAt "interrupt") (fun a => do let _ ← me a "_check_closed"; let v ← me (← rd a "_popen") "interrupt"; return v) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("interrupt", [o 5])]) gW (by decide +kernel)
/-- Another signal -/
theorem terminate_wrong1 : ¬Law (TellPopenAt "terminate") (tellPopen "kill") := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem terminate_wrong2 : ¬Law (TellPopenAt "terminate") (fun a => sk "_check_closed" (tellPopen "terminate" a)) := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- An error is not reported. -/
theorem terminate_wrong3 : ¬Law (TellPopenAt "terminate") (fun a => passL "OSError" (tellPopen "terminate" a)) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("terminate", [ose])]) gW (by decide +kernel)
/-- The answer is given. -/
theorem terminate_wrong4 : ¬Law (TellPopenAt "terminate") (fun a => do let _ ← me a "_check_closed"; let v ← me (← rd a "_popen") "terminate"; return v) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("terminate", [o 5])]) gW (by decide +kernel)
/-- Another signal -/
theorem kill_wrong1 : ¬Law (TellPopenAt "kill") (tellPopen "terminate") := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem kill_wrong2 : ¬Law (TellPopenAt "kill") (fun a => sk "_check_closed" (tellPopen "kill" a)) := no_lawG tellPopen_iff GP 60 me1 w0 gW (by decide +kernel)
/-- An error is not reported. -/
theorem kill_wrong3 : ¬Law (TellPopenAt "kill") (fun a => passL "OSError" (tellPopen "kill" a)) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("kill", [ose])]) gW (by decide +kernel)
/-- The answer is given. -/
theorem kill_wrong4 : ¬Law (TellPopenAt "kill") (fun a => do let _ ← me a "_check_closed"; let v ← me (← rd a "_popen") "kill"; return v) := no_lawG tellPopen_iff GP 60 me1 (slW [] [("kill", [o 5])]) gW (by decide +kernel)
/-- The time limit is dropped. -/
theorem join_wrong1 : ¬Law JoinMAt (fun a => joinM (a.1, none)) := no_lawG joinM_iff GP 60 ((me1, some (.int 3))) joW gW (by decide +kernel)
/-- Another process may join it. -/
theorem join_wrong2 : ¬Law JoinMAt (fun a => hear "os.getpid" (int 100) (joinM a)) := no_lawG joinM_iff GP 60 ((me1, none)) (joW (pid := 5)) gW (by decide +kernel)
/-- One that has not ended is taken out. -/
theorem join_wrong3 : ¬Law JoinMAt (fun a => hear "wait" (int 0) (joinM a)) := no_lawG joinM_iff GP 60 ((me1, none)) (joW ok) gW (by decide +kernel)
/-- One that has ended stays. -/
theorem join_wrong4 : ¬Law JoinMAt (fun a => sk "discard" (joinM a)) := no_lawG joinM_iff GP 60 ((me1, none)) joW gW (by decide +kernel)
/-- The exit code is given. -/
theorem join_wrong5 : ¬Law JoinMAt (fun a => andV (.int 0) (joinM a)) := no_lawG joinM_iff GP 60 ((me1, none)) joW gW (by decide +kernel)
/-- One that is not started is no error. -/
theorem join_wrong6 : ¬Law JoinMAt (fun a => passL "AssertionError" (joinM a)) := no_lawG joinM_iff GP 60 ((me1, none)) (joW (p := ok)) gW (by decide +kernel)
/-- The current process is asked too. -/
theorem isAlive_wrong1 : ¬Law IsAliveAt (fun a => do let _ ← me a "_check_closed"; ownChild a "can only test a child process" (do let r ← me (← rd a "_popen") "poll"; if r = .none then return .bool true else return .bool false)) := no_lawG isAlive_iff GP 60 me1 joW gMe (by decide +kernel)
/-- An exit code of 0 is taken for None. -/
theorem isAlive_wrong2 : ¬Law IsAliveAt (fun a => andV (.bool true) (isAlive a)) := no_lawG isAlive_iff GP 60 me1 joW gW (by decide +kernel)
/-- One that has ended stays. -/
theorem isAlive_wrong3 : ¬Law IsAliveAt (fun a => sk "discard" (isAlive a)) := no_lawG isAlive_iff GP 60 me1 joW gW (by decide +kernel)
/-- One that is not started is an error. -/
theorem isAlive_wrong4 : ¬Law IsAliveAt (fun a => do let p ← rd a "_popen"; if p = .none then fail (builtinX "AssertionError" [] (cs "can only test a started process")) else isAlive a) := no_lawG isAlive_iff GP 60 me1 (joW (p := ok)) gW (by decide +kernel)
/-- Another process may ask. -/
theorem isAlive_wrong5 : ¬Law IsAliveAt (fun a => hear "os.getpid" (int 100) (isAlive a)) := no_lawG isAlive_iff GP 60 me1 (joW (pid := 5)) gW (by decide +kernel)
/-- One that runs is closed. -/
theorem close_wrong1 : ¬Law CloseAt (fun a => hear "poll" (int 0) (closeM a)) := no_lawG closeM_iff GP 60 me1 (joW ok) gW (by decide +kernel)
/-- The object below is not closed. -/
theorem close_wrong2 : ¬Law CloseAt (fun a => sk "close" (closeM a)) := no_lawG closeM_iff GP 60 me1 joW gW (by decide +kernel)
/-- _closed is not set. -/
theorem close_wrong3 : ¬Law CloseAt (fun a => ns "_closed" (closeM a)) := no_lawG closeM_iff GP 60 me1 joW gW (by decide +kernel)
/-- The sentinel stays. -/
theorem close_wrong4 : ¬Law CloseAt (fun a => sk "delattr" (closeM a)) := no_lawG closeM_iff GP 60 me1 joW gW (by decide +kernel)
/-- It stays among the children. -/
theorem close_wrong5 : ¬Law CloseAt (fun a => sk "discard" (closeM a)) := no_lawG closeM_iff GP 60 me1 joW gW (by decide +kernel)
/-- One that is not started is not closed. -/
theorem close_wrong6 : ¬Law CloseAt (fun a => do if (← rd a "_popen") = .none then return .none else closeM a) := no_lawG closeM_iff GP 60 me1 (joW (p := ok)) gW (by decide +kernel)
/-- Another attribute -/
theorem nameGet_wrong1 : ¬Law (OwnFieldAt "_name") (ownField "_parent_name") := no_lawG ownField_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A name is made. -/
theorem nameGet_wrong2 : ¬Law (OwnFieldAt "_name") (fun a => do let v ← rd (← fn "type" [a]) "__name__"; return v) := no_lawG ownField_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A missing one is None. -/
theorem nameGet_wrong3 : ¬Law (OwnFieldAt "_name") (fun a => passL "AttributeError" (ownField "_name" a)) := no_lawG ownField_iff GP 60 me1 (slW [("_name", err "AttributeError")] []) gW (by decide +kernel)
/-- Each value is taken. -/
theorem nameSet_wrong1 : ¬Law NameSetAt (fun a => do let _ ← sets a.1 "_name" a.2; return .none) := no_lawG nameSet_iff GP 60 ((me1, .int 5)) w0 gW (by decide +kernel)
/-- Nothing is stored. -/
theorem nameSet_wrong2 : ¬Law NameSetAt (fun a => ns "_name" (nameSet a)) := no_lawG nameSet_iff GP 60 ((me1, st "n")) w0 gW (by decide +kernel)
/-- A TypeError -/
theorem nameSet_wrong3 : ¬Law NameSetAt (fun a => match a.2 with | .str _ => nameSet a | _ => fail (typeX (cs "name must be a string"))) := no_lawG nameSet_iff GP 60 ((me1, .none)) w0 gW (by decide +kernel)
/-- Always False -/
theorem daemonGet_wrong1 : ¬Law DaemonGetAt (fun a => andV (.bool false) (daemonGet a)) := no_lawG daemonGet_iff GP 60 me1 (slW [] [("get", [yes])]) gW (by decide +kernel)
/-- Without a default -/
theorem daemonGet_wrong2 : ¬Law DaemonGetAt (fun a => argM "get" (fun l => l.take 1) (daemonGet a)) := no_lawG daemonGet_iff GP 60 me1 w0 gW (by decide +kernel)
/-- A KeyError for a missing one -/
theorem daemonGet_wrong3 : ¬Law DaemonGetAt (fun a => do let c ← rd a "_config"; let v ← lift (itemGet c (st "daemon")); return v) := no_lawG daemonGet_iff GP 60 me1 w0 gW (by decide +kernel)
/-- Also after the start -/
theorem daemonSet_wrong1 : ¬Law DaemonSetAt (fun a => seeA "_popen" ok (daemonSet a)) := no_lawG daemonSet_iff GP 60 ((me1, .bool true)) w0 gW (by decide +kernel)
/-- Always True -/
theorem daemonSet_wrong2 : ¬Law DaemonSetAt (fun a => daemonSet (a.1, .bool true)) := no_lawG daemonSet_iff GP 60 ((me1, .bool false)) npW gW (by decide +kernel)
/-- Nothing is stored. -/
theorem daemonSet_wrong3 : ¬Law DaemonSetAt (fun a => sk "[]=" (daemonSet a)) := no_lawG daemonSet_iff GP 60 ((me1, .bool true)) npW gW (by decide +kernel)
/-- None for a missing one -/
theorem keyGet_wrong1 : ¬Law KeyGetAt (fun a => passL "KeyError" (keyGet a)) := no_lawG keyGet_iff GP 60 me1 (slW [] [("[]", [err "KeyError"])]) gW (by decide +kernel)
/-- Another key -/
theorem keyGet_wrong2 : ¬Law KeyGetAt (fun a => do let c ← rd a "_config"; let v ← lift (itemGet c (st "semprefix")); return v) := no_lawG keyGet_iff GP 60 me1 w0 gW (by decide +kernel)
/-- It is not given. -/
theorem keyGet_wrong3 : ¬Law KeyGetAt (fun a => andV .none (keyGet a)) := no_lawG keyGet_iff GP 60 me1 (slW [] [("[]", [o 5])]) gW (by decide +kernel)
/-- The plain bytes are stored. -/
theorem keySet_wrong1 : ¬Law KeySetAt (fun a => do let c ← rd a.1 "_config"; let _ ← lift (itemSet c (st "authkey") a.2); return .none) := no_lawG keySet_iff GP 60 ((me1, .obj 3)) w0 gW (by decide +kernel)
/-- Nothing is stored. -/
theorem keySet_wrong2 : ¬Law KeySetAt (fun a => sk "[]=" (keySet a)) := no_lawG keySet_iff GP 60 ((me1, .obj 3)) w0 gW (by decide +kernel)
/-- An error is not reported. -/
theorem keySet_wrong3 : ¬Law KeySetAt (fun a => passL "OSError" (keySet a)) := no_lawG keySet_iff GP 60 ((me1, .obj 3)) (slW [] [("AuthenticationString", [ose])]) gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem exitGet_wrong1 : ¬Law ExitGetAt (fun a => sk "_check_closed" (exitGet a)) := no_lawG exitGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- 0 for one that is not started -/
theorem exitGet_wrong2 : ¬Law ExitGetAt (fun a => do let v ← exitGet a; if v = .none then return .int 0 else return v) := no_lawG exitGet_iff GP 60 me1 (joW (p := ok)) gW (by decide +kernel)
/-- It is not given. -/
theorem exitGet_wrong3 : ¬Law ExitGetAt (fun a => andV .none (exitGet a)) := no_lawG exitGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- It is waited for. -/
theorem exitGet_wrong4 : ¬Law ExitGetAt (fun a => do let _ ← me a "_check_closed"; let v ← me (← rd a "_popen") "wait"; return v) := no_lawG exitGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- The current process has none. -/
theorem identGet_wrong1 : ¬Law IdentGetAt (fun a => do let _ ← me a "_check_closed"; let p ← rd a "_popen"; if (← is p) = true then do let v ← rd p "pid"; return v else return p) := no_lawG identGet_iff GP 60 me1 joW gMe (by decide +kernel)
/-- Always os.getpid() -/
theorem identGet_wrong2 : ¬Law IdentGetAt (fun a => do let _ ← me a "_check_closed"; let v ← fn "os.getpid"; return v) := no_lawG identGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- The pid of the parent -/
theorem identGet_wrong3 : ¬Law IdentGetAt (fun a => asA "pid" "_parent_pid" (identGet a)) := no_lawG identGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem identGet_wrong4 : ¬Law IdentGetAt (fun a => sk "_check_closed" (identGet a)) := no_lawG identGet_iff GP 60 me1 joW gW (by decide +kernel)
/-- The AttributeError goes on. -/
theorem sentinelGet_wrong1 : ¬Law SentinelGetAt (fun a => do let _ ← me a "_check_closed"; let v ← rd a "_sentinel"; return v) := no_lawG sentinelGet_iff GP 60 me1 (slW [("_sentinel", err "AttributeError")] []) gW (by decide +kernel)
/-- None for one that is not started -/
theorem sentinelGet_wrong2 : ¬Law SentinelGetAt (fun a => passL "ValueError" (sentinelGet a)) := no_lawG sentinelGet_iff GP 60 me1 (slW [("_sentinel", err "AttributeError")] []) gW (by decide +kernel)
/-- A closed one is not refused. -/
theorem sentinelGet_wrong3 : ¬Law SentinelGetAt (fun a => sk "_check_closed" (sentinelGet a)) := no_lawG sentinelGet_iff GP 60 me1 w0 gW (by decide +kernel)
/-- Every error is caught. -/
theorem sentinelGet_wrong4 : ¬Law SentinelGetAt (fun a => do match ← tryL (sentinelGet a) ["OSError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "process not started")) | .inr v => return v) := no_lawG sentinelGet_iff GP 60 me1 (slW [("_sentinel", ose)] []) gW (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr
