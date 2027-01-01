import PyLean.TextLibs.Aio.UnixWrite
import PyLean.TextLibs.Aio.BeServe

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: child processes (:198-221, 847-1010), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Is there an argument with the name n in kw? -/
def hasKw (n : String) (kw : Names) : Bool := kw.any fun p => decide (p.1 = cs n)
/-- f() gets the argument n by its name already: kw has it not, or a TypeError. -/
def ukOnce (f n : String) (kw : Names) : L Unit := do if hasKw n kw = true then fail (typeX (cs (f ++ "() got multiple values for keyword argument '" ++ n ++ "'"))) else return ()
def UkOnce (f n : String) (kw : Names) (_ : World) (s : S) (y : R Unit) : Prop := (hasKw n kw = true → y = (.error (typeX (cs (f ++ "() got multiple values for keyword argument '" ++ n ++ "'"))), s)) ∧ (¬(hasKw n kw = true) → y = (.ok (()), s))
theorem ukOnce_iff {f n kw w s y} : UkOnce f n kw w s y ↔ Gives (ukOnce f n kw) w s y := by
  unfold UkOnce ukOnce; exact gives_if (gives_raise) (gives_pure)
structure KidBy where
  self : V
  protocol : V
  args : V
  shell : V
  stdin : V
  stdout : V
  stderr : V
  bufsize : V
  extra : Option V
  kw : Names
/-- The wait ended with e: the transport is closed and the end of the process is waited for (:211-216). -/
def ukDrop (t : V) (e : X) : L V := do if exitsX e = true then fail e else do let _ ← me t "close" [] (handling e); let c ← me t "_wait" [] (handling e); let c ← fn "tasks.shield" [c] (handling e); let _ ← awaitIn c e; fail e
def UkDrop (t : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → MethK t "close" [] (handling e) w s y fun _ s => MethK t "_wait" [] (handling e) w s y fun c s => On (w.ask "tasks.shield" [c] s (handling e)) y fun c s => Behind (AwaitIn c e w s) y fun _ s => y = (.error e, s))
theorem ukDrop_iff {t e w s y} : UkDrop t e w s y ↔ Gives (ukDrop t e) w s y := by
  unfold UkDrop ukDrop; exact gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => awaitIn_iff) fun _ _ => gives_raise)
/-- _make_subprocess_transport(protocol, args, shell, stdin, stdout, stderr, bufsize, extra=None, **kwargs) (:198-218) -/
def ukMake (a : KidBy) : L V := do let x := dflt a.extra .none; let g ← rd a.self "_watcher"; let aw ← me a.self "create_future" [] []; let _ ← ukOnce "asyncio.unix_events._UnixSubprocessTransport" "waiter" a.kw; let t ← fn "_UnixSubprocessTransport" [a.self,a.protocol,a.args,a.shell,a.stdin,a.stdout,a.stderr,a.bufsize] ((cs "waiter",aw)::(cs "extra",x)::a.kw); let f ← rd g "add_child_handler"; let p ← me t "get_pid" [] []; let c ← rd a.self "_child_watcher_callback"; let _ ← app f [p,c,t] []; match ← tryL (α := V) (awaitL aw >>= fun v => return v) ["BaseException"] with | .inl e => (ukDrop t e) | .inr _v => (return t)
def UkMake (a : KidBy) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.extra .none x → ReadP a.self "_watcher" w s y fun g s => MethK a.self "create_future" [] [] w s y fun aw s => Behind (UkOnce "asyncio.unix_events._UnixSubprocessTransport" "waiter" a.kw w s) y fun _ s => On (w.ask "_UnixSubprocessTransport" [a.self,a.protocol,a.args,a.shell,a.stdin,a.stdout,a.stderr,a.bufsize] s ((cs "waiter",aw)::(cs "extra",x)::a.kw)) y fun t s => ReadP g "add_child_handler" w s y fun f s => MethK t "get_pid" [] [] w s y fun p s => ReadP a.self "_child_watcher_callback" w s y fun c s => Called f [p,c,t] [] w s y fun _ s => Caught (fun z' : R V => Awaited aw w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => UkDrop t e w s y) (fun _v s => y = (.ok (t), s))
theorem ukMake_iff {a w s y} : UkMake a w s y ↔ Gives (ukMake a) w s y := by
  unfold UkMake ukMake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => ukOnce_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => ukDrop_iff) (fun _ _ => gives_pure))
/-- _child_watcher_callback(pid, returncode, transp) (:220-221); a is self, pid, returncode and transp. -/
def ukTell (a : V × V × V × V) : L V := do let _ ← me a.2.2.2 "_process_exited" [a.2.2.1] []; return .none
def UkTell (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.2.2.2 "_process_exited" [a.2.2.1] [] w s y fun _ s => y = (.ok (.none), s)
theorem ukTell_iff {a w s y} : UkTell a w s y ↔ Gives (ukTell a) w s y := by
  unfold UkTell ukTell; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `self._proc = subprocess.Popen(...)` with the stdin i (:858-860) -/
def ukPopen (a : KidBy) (i : V) : L V := do let _ ← ukOnce "subprocess.Popen" "universal_newlines" a.kw; let p ← fn "subprocess.Popen" [a.args] ((cs "shell",a.shell)::(cs "stdin",i)::(cs "stdout",a.stdout)::(cs "stderr",a.stderr)::(cs "universal_newlines",.bool false)::(cs "bufsize",a.bufsize)::a.kw); let _ ← sets a.self "_proc" p; return .none
def UkPopen (a : KidBy) (i : V) (w : World) (s : S) (y : R V) : Prop := Behind (UkOnce "subprocess.Popen" "universal_newlines" a.kw w s) y fun _ s => On (w.ask "subprocess.Popen" [a.args] s ((cs "shell",a.shell)::(cs "stdin",i)::(cs "stdout",a.stdout)::(cs "stderr",a.stderr)::(cs "universal_newlines",.bool false)::(cs "bufsize",a.bufsize)::a.kw)) y fun p s => Put a.self "_proc" p w s y fun s => y = (.ok (.none), s)
theorem ukPopen_iff {a i w s y} : UkPopen a i w s y ↔ Gives (ukPopen a i) w s y := by
  unfold UkPopen ukPopen; exact behind_iff (fun _ => ukOnce_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- On AIX the process gets the socket i, and the writing end of stdin is a file over the socket j (:857-868). -/
def ukPair (a : KidBy) (i j : V) : L V := do match ← tryL (α := V) (do let _ ← ukPopen a i; let _ ← me i "close" [] []; let n ← me j "detach" [] []; let f ← fn "open" [n,st "wb"] [(cs "buffering",a.bufsize)]; let p ← rd a.self "_proc"; let _ ← sets p "stdin" f; return .none) ["BaseException"] with | .inl e => (do let _ ← me i "close" [] (handling e); let _ ← me j "close" [] (handling e); fail e) | .inr _v => (return .none)
def UkPair (a : KidBy) (i j : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (UkPopen a i w s) z' fun _ s => MethK i "close" [] [] w s z' fun _ s => MethK j "detach" [] [] w s z' fun n s => On (w.ask "open" [n,st "wb"] s [(cs "buffering",a.bufsize)]) z' fun f s => ReadP a.self "_proc" w s z' fun p s => Put p "stdin" f w s z' fun s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => MethK i "close" [] (handling e) w s y fun _ s => MethK j "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun _v s => y = (.ok (.none), s))
theorem ukPair_iff {a i j w s y} : UkPair a i j w s y ↔ Gives (ukPair a i j) w s y := by
  unfold UkPair ukPair; exact caught_iff (fun _ => behind_iff (fun _ => ukPopen_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- `stdin == subprocess.PIPE and sys.platform.startswith('aix')`; PIPE is -1. -/
def ukOnAix (i : V) : L Bool := do let b ← lift (eqNum i (-1)); let b ← lift (truthM b); if b = true then do let p ← rd (cls "sys") "platform"; let t ← textL p; return starts (cs "aix") t else return false
def UkOnAix (i : V) (w : World) (s : S) (y : R Bool) : Prop := EqNum i (-1) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP (cls "sys") "platform" w s y fun p s => Behind (TextL p w s) y fun t s => y = (.ok (starts (cs "aix") t), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem ukOnAix_iff {i w s y} : UkOnAix i w s y ↔ Gives (ukOnAix i) w s y := by
  unfold UkOnAix ukOnAix; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => textL_iff) fun _ _ => gives_pure) (gives_pure)
/-- _start(args, shell, stdin, stdout, stderr, bufsize, **kwargs) (:849-868), for which protocol and extra are not looked at -/
def ukStart (a : KidBy) : L V := do let b ← ukOnAix a.stdin; if b = true then do let p ← fn "socket.socketpair" [] []; let p ← lift (unpackS 2 p); ukPair a (nthV p 0) (nthV p 1) else ukPopen a a.stdin
def UkStart (a : KidBy) (w : World) (s : S) (y : R V) : Prop := Behind (UkOnAix a.stdin w s) y fun b s => (b = true → On (w.ask "socket.socketpair" [] s []) y fun p s => UnpackS 2 p w s y fun p s => UkPair a (nthV p 0) (nthV p 1) w s y) ∧ (¬b = true → UkPopen a a.stdin w s y)
theorem ukStart_iff {a w s y} : UkStart a w s y ↔ Gives (ukStart a) w s y := by
  unfold UkStart ukStart; exact behind_iff (fun _ => ukOnAix_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => ukPair_iff) (ukPopen_iff)
structure UxWatchBy where
  self : V
  pid : V
  callback : V
  args : List V
/-- _PidfdChildWatcher.add_child_handler(pid, callback, *args) (:883-886) -/
def ukAdd (a : UxWatchBy) : L V := do let l ← fn "events.get_running_loop" [] []; let d ← fn "os.pidfd_open" [a.pid] []; let f ← rd l "_add_reader"; let g ← rd a.self "_do_wait"; let _ ← app f [d,g,a.pid,d,a.callback,V.list a.args] []; return .none
def UkAdd (a : UxWatchBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.get_running_loop" [] s []) y fun l s => On (w.ask "os.pidfd_open" [a.pid] s []) y fun d s => ReadP l "_add_reader" w s y fun f s => ReadP a.self "_do_wait" w s y fun g s => Called f [d,g,a.pid,d,a.callback,V.list a.args] [] w s y fun _ s => y = (.ok (.none), s)
theorem ukAdd_iff {a w s y} : UkAdd a w s y ↔ Gives (ukAdd a) w s y := by
  unfold UkAdd ukAdd; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- os.waitpid(p, 0) as an exit code; 255 and a line of the log when the child is gone already (:891-902) -/
def ukStatus (p : V) (t : String) : L V := do match ← tryL (α := V) (do let r ← fn "os.waitpid" [p,.int 0] []; let r ← lift (unpackS 2 r); return nthV r 1) ["ChildProcessError"] with | .inl e => (do let _ ← fn "logger.warning" [st t,p] (handling e); return .int 255) | .inr s' => (usgCode s' >>= fun r => return r)
def UkStatus (p : V) (t : String) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.waitpid" [p,.int 0] s []) z' fun r s => UnpackS 2 r w s z' fun r s => z' = (.ok (nthV r 1), s)) ["ChildProcessError"] y (fun e s => On (w.ask "logger.warning" [st t,p] s (handling e)) y fun _ s => y = (.ok (.int 255), s)) (fun s' s => Behind (UsgCode s' w s) y fun r s => y = (.ok (r), s))
theorem ukStatus_iff {p t w s y} : UkStatus p t w s y ↔ Gives (ukStatus p t) w s y := by
  unfold UkStatus ukStatus; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => usgCode_iff) fun _ _ => gives_pure)
/-- `callback(pid, returncode, *args)` -/
def ukReport (c p r args : V) : L V := do let l ← starL args; let _ ← app c (p::r::l) []; return .none
def UkReport (c p r args : V) (w : World) (s : S) (y : R V) : Prop := Behind (StarL args w s) y fun l s => Called c (p::r::l) [] w s y fun _ s => y = (.ok (.none), s)
theorem ukReport_iff {c p r args w s y} : UkReport c p r args w s y ↔ Gives (ukReport c p r args) w s y := by
  unfold UkReport ukReport; exact behind_iff (fun _ => starL_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
structure WaitBy where
  self : V
  pid : V
  pidfd : V
  callback : V
  args : V
/-- _PidfdChildWatcher._do_wait(pid, pidfd, callback, args) (:888-905) -/
def ukWait (a : WaitBy) : L V := do let l ← fn "events.get_running_loop" [] []; let _ ← me l "_remove_reader" [a.pidfd] []; match ← tryL (α := V) (ukStatus a.pid "child process pid %d exit status already read:  will report returncode 255" >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← fn "os.close" [a.pidfd] (handling e); fail e) | .inr r => (do let _ ← fn "os.close" [a.pidfd] []; ukReport a.callback a.pid r a.args)
def UkWait (a : WaitBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.get_running_loop" [] s []) y fun l s => MethK l "_remove_reader" [a.pidfd] [] w s y fun _ s => Caught (fun z' : R V => Behind (UkStatus a.pid "child process pid %d exit status already read:  will report returncode 255" w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => On (w.ask "os.close" [a.pidfd] s (handling e)) y fun _ s => y = (.error e, s)) (fun r s => On (w.ask "os.close" [a.pidfd] s []) y fun _ s => UkReport a.callback a.pid r a.args w s y)
theorem ukWait_iff {a w s y} : UkWait a w s y ↔ Gives (ukWait a) w s y := by
  unfold UkWait ukWait; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => ukStatus_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => ukReport_iff)
/-- _ThreadedChildWatcher.__init__() (:920-922) -/
def ukInit (o : V) : L V := do let c ← fn "itertools.count" [.int 0] []; let _ ← sets o "_pid_counter" c; let d ← lift (newM 0 (.dict .nil)); let _ ← sets o "_threads" d; return .none
def UkInit (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "itertools.count" [.int 0] s []) y fun c s => Put o "_pid_counter" c w s y fun s => NewD (.dict .nil) s y fun d s => Put o "_threads" d w s y fun s => y = (.ok (.none), s)
theorem ukInit_iff {o w s y} : UkInit o w s y ↔ Gives (ukInit o) w s y := by
  unfold UkInit ukInit; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The threads that run (:925-926) -/
def ukAlive (o : V) : L (List V) := do let d ← rd o "_threads"; let v ← me d "values" [] []; let l ← listL v; (forL (V.list l) [] fun r t => (do let b ← askB t "is_alive" [] []; return if b = true then r ++ [t] else r)) >>= fun r => return r
def UkAlive (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_threads" w s y fun d s => MethK d "values" [] [] w s y fun v s => ListOf v w s y fun l s => For (V.list l) [] (fun r t s z' => Behind (AskB t "is_alive" [] [] w s) z' fun b s => z' = (.ok (if b = true then r ++ [t] else r), s)) w s y fun r s => y = (.ok (r), s)
theorem ukAlive_iff {o w s y} : UkAlive o w s y ↔ Gives (ukAlive o) w s y := by
  unfold UkAlive ukAlive; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => listOf_iff fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _ThreadedChildWatcher.__del__(_warn=warnings.warn) (:924-930) -/
def ukDel (a : V × Option V) : L V := do let l ← ukAlive a.1; if l = [] then return .none else do let c ← rd a.1 "__class__"; let t ← lift (fmtA c); let _ ← warnBy a.2 [.str (t ++ cs " has registered but not finished child processes"),cls "ResourceWarning"] [(cs "source",a.1)]; return .none
def UkDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := Behind (UkAlive a.1 w s) y fun l s => (l = [] → y = (.ok (.none), s)) ∧ (¬(l = []) → ReadP a.1 "__class__" w s y fun c s => FmtA c w s y fun t s => Behind (WarnBy a.2 [.str (t ++ cs " has registered but not finished child processes"),cls "ResourceWarning"] [(cs "source",a.1)] w s) y fun _ s => y = (.ok (.none), s))
theorem ukDel_iff {a w s y} : UkDel a w s y ↔ Gives (ukDel a) w s y := by
  unfold UkDel ukDel; exact behind_iff (fun _ => ukAlive_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => warnBy_iff) fun _ _ => gives_pure)
/-- _ThreadedChildWatcher.add_child_handler(pid, callback, *args) (:932-939) -/
def ukThread (a : UxWatchBy) : L V := do let l ← fn "events.get_running_loop" [] []; let f ← rd a.self "_do_waitpid"; let c ← rd a.self "_pid_counter"; let n ← fn "next" [c] []; let n ← lift (fmtA n); let t ← fn "threading.Thread" [] [(cs "target",f),(cs "name",.str (cs "asyncio-waitpid-" ++ n)),(cs "args",V.list [l, a.pid, a.callback, V.list a.args]),(cs "daemon",.bool true)]; let d ← rd a.self "_threads"; let _ ← lift (itemSet d a.pid t); let _ ← me t "start" [] []; return .none
def UkThread (a : UxWatchBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "events.get_running_loop" [] s []) y fun l s => ReadP a.self "_do_waitpid" w s y fun f s => ReadP a.self "_pid_counter" w s y fun c s => On (w.ask "next" [c] s []) y fun n s => FmtA n w s y fun n s => On (w.ask "threading.Thread" [] s [(cs "target",f),(cs "name",.str (cs "asyncio-waitpid-" ++ n)),(cs "args",V.list [l, a.pid, a.callback, V.list a.args]),(cs "daemon",.bool true)]) y fun t s => ReadP a.self "_threads" w s y fun d s => ItemSet d a.pid t w s y fun s => MethK t "start" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem ukThread_iff {a w s y} : UkThread a w s y ↔ Gives (ukThread a) w s y := by
  unfold UkThread ukThread; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- One turn of the wait (:950-959): P_PID is 1, WEXITED | WNOWAIT 16777220, WSTOPPED | WNOHANG 3 and CLD_STOPPED 5. -/
def ukTurn (p : V) (_ : Unit) : L (Unit ⊕ V) := do let r ← fn "os.waitid" [.int 1,p,.int 16777220] []; let c ← rd r "si_code"; let b ← lift (eqNum c 5); let b ← lift (truthM b); if b = true then do let _ ← fn "os.waitid" [.int 1,p,.int 3] []; return .inl () else return .inr .none
def UkTurn (p : V) (w : World) (_ : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := On (w.ask "os.waitid" [.int 1,p,.int 16777220] s []) y fun r s => ReadP r "si_code" w s y fun c s => EqNum c 5 w s y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "os.waitid" [.int 1,p,.int 3] s []) y fun _ s => y = (.ok (.inl ()), s)) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem ukTurn_iff {p w u s y} : UkTurn p w u s y ↔ Gives (ukTurn p u) w s y := by
  unfold UkTurn ukTurn; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The wait for the end of the process, which leaves it to be reaped (:949-962) -/
def ukEnded (p : V) : L V := do match ← tryL (α := V) (loop (ukTurn p) () >>= fun r => return r) ["ChildProcessError"] with | .inl _e => (return .none) | .inr _v => (return .none)
def UkEnded (p : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (Runs (UkTurn p w) () s) z' fun r s => z' = (.ok (r), s)) ["ChildProcessError"] y (fun _e s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s))
theorem ukEnded_iff {p w s y} : UkEnded p w s y ↔ Gives (ukEnded p) w s y := by
  unfold UkEnded ukEnded; exact caught_iff (fun _ => behind_iff (fun _ => gives_loop (At := UkTurn _ w) (step := ukTurn _) fun _ _ _ => ukTurn_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure ReapBy where
  self : V
  loop : V
  pid : V
  callback : V
  args : V
/-- `pid, returncode = self._reap(loop, expected_pid)` -/
def ukReaps (a : ReapBy) (k : Names) : L (V × V) := do let r ← me a.self "_reap" [a.loop,a.pid] k; let r ← lift (unpackS 2 r); return (nthV r 0, nthV r 1)
def UkReaps (a : ReapBy) (k : Names) (w : World) (s : S) (y : R (V × V)) : Prop := MethK a.self "_reap" [a.loop,a.pid] k w s y fun r s => UnpackS 2 r w s y fun r s => y = (.ok ((nthV r 0, nthV r 1)), s)
theorem ukReaps_iff {a k w s y} : UkReaps a k w s y ↔ Gives (ukReaps a k) w s y := by
  unfold UkReaps ukReaps; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure
/-- The line of the log for a loop that is closed -/
def ukClosed (a : ReapBy) (p : V) (k : Names) : L V := do let _ ← fn "logger.warning" [st "Loop %r that handles pid %r is closed",a.loop,p] k; return .none
def UkClosed (a : ReapBy) (p : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "logger.warning" [st "Loop %r that handles pid %r is closed",a.loop,p] s k) y fun _ s => y = (.ok (.none), s)
theorem ukClosed_iff {a p k w s y} : UkClosed a p k w s y ↔ Gives (ukClosed a p k) w s y := by
  unfold UkClosed ukClosed; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The loop is closed: the process is reaped in this thread (:964-967, :973-977). -/
def ukLate (a : ReapBy) (k : Names) : L V := do let r ← ukReaps a k; ukClosed a r.1 k
def UkLate (a : ReapBy) (k : Names) (w : World) (s : S) (y : R V) : Prop := Behind (UkReaps a k w s) y fun r s => UkClosed a r.1 k w s y
theorem ukLate_iff {a k w s y} : UkLate a k w s y ↔ Gives (ukLate a k) w s y := by
  unfold UkLate ukLate; exact behind_iff (fun _ => ukReaps_iff) fun _ _ => ukClosed_iff
/-- The loop is told that the process has ended (:969-977). -/
def ukHand (a : ReapBy) : L V := do match ← tryL (α := V) (do let f ← rd a.loop "call_soon_threadsafe"; let g ← rd a.self "_reap_and_notify"; let _ ← app f [g,a.loop,a.pid,a.callback,a.args] []; return .none) ["RuntimeError"] with | .inl e => (ukLate a (handling e)) | .inr _v => (return .none)
def UkHand (a : ReapBy) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.loop "call_soon_threadsafe" w s z' fun f s => ReadP a.self "_reap_and_notify" w s z' fun g s => Called f [g,a.loop,a.pid,a.callback,a.args] [] w s z' fun _ s => z' = (.ok (.none), s)) ["RuntimeError"] y (fun e s => UkLate a (handling e) w s y) (fun _v s => y = (.ok (.none), s))
theorem ukHand_iff {a w s y} : UkHand a w s y ↔ Gives (ukHand a) w s y := by
  unfold UkHand ukHand; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => ukLate_iff) (fun _ _ => gives_pure)
/-- Without os.waitid() (:978-986) -/
def ukOld (a : ReapBy) : L V := do let r ← ukReaps a []; let c ← askB a.loop "is_closed" [] []; if c = true then ukClosed a r.1 [] else do let f ← rd a.loop "call_soon_threadsafe"; let l ← starL a.args; let _ ← app f (a.callback::r.1::r.2::l) []; return .none
def UkOld (a : ReapBy) (w : World) (s : S) (y : R V) : Prop := Behind (UkReaps a [] w s) y fun r s => Behind (AskB a.loop "is_closed" [] [] w s) y fun c s => (c = true → UkClosed a r.1 [] w s y) ∧ (¬c = true → ReadP a.loop "call_soon_threadsafe" w s y fun f s => Behind (StarL a.args w s) y fun l s => Called f (a.callback::r.1::r.2::l) [] w s y fun _ s => y = (.ok (.none), s))
theorem ukOld_iff {a w s y} : UkOld a w s y ↔ Gives (ukOld a) w s y := by
  unfold UkOld ukOld; exact behind_iff (fun _ => ukReaps_iff) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (ukClosed_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => starL_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- The body of the thread behind the assertion (:944-986) -/
def ukNews (a : ReapBy) : L V := do let h ← askF "hasattr" [cls "os", st "waitid"] []; if h = true then do let _ ← ukEnded a.pid; let c ← askB a.loop "is_closed" [] []; if c = true then ukLate a [] else ukHand a else ukOld a
def UkNews (a : ReapBy) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [cls "os", st "waitid"] [] w s) y fun h s => (h = true → Behind (UkEnded a.pid w s) y fun _ s => Behind (AskB a.loop "is_closed" [] [] w s) y fun c s => (c = true → UkLate a [] w s y) ∧ (¬c = true → UkHand a w s y)) ∧ (¬h = true → UkOld a w s y)
theorem ukNews_iff {a w s y} : UkNews a w s y ↔ Gives (ukNews a) w s y := by
  unfold UkNews ukNews; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => ukEnded_iff) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (ukLate_iff) (ukHand_iff)) (ukOld_iff)
/-- _do_waitpid(loop, expected_pid, callback, args) (:941-988) -/
def ukRun (a : ReapBy) : L V := do let b ← lift (gtZ a.pid (.int 0)); let b ← lift (truthM b); if b = true then do let _ ← ukNews a; let d ← rd a.self "_threads"; let _ ← me d "pop" [a.pid] []; return .none else fail (assertX "")
def UkRun (a : ReapBy) (w : World) (s : S) (y : R V) : Prop := GtZ a.pid (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (UkNews a w s) y fun _ s => ReadP a.self "_threads" w s y fun d s => MethK d "pop" [a.pid] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (assertX ""), s))
theorem ukRun_iff {a w s y} : UkRun a w s y ↔ Gives (ukRun a) w s y := by
  unfold UkRun ukRun; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ukNews_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)
/-- _reap_and_notify(loop, expected_pid, callback, args) (:990-992) -/
def ukNotify (a : ReapBy) : L V := do let r ← ukReaps a []; ukReport a.callback r.1 r.2 a.args
def UkNotify (a : ReapBy) (w : World) (s : S) (y : R V) : Prop := Behind (UkReaps a [] w s) y fun r s => UkReport a.callback r.1 r.2 a.args w s y
theorem ukNotify_iff {a w s y} : UkNotify a w s y ↔ Gives (ukNotify a) w s y := by
  unfold UkNotify ukNotify; exact behind_iff (fun _ => ukReaps_iff) fun _ _ => ukReport_iff
/-- _reap(loop, expected_pid) (:994-1010); a is self, loop and expected_pid. -/
def ukReap (a : V × V × V) : L V := do match ← tryL (α := (V × V)) (do let r ← fn "os.waitpid" [a.2.2,.int 0] []; let r ← lift (unpackS 2 r); return (nthV r 0, nthV r 1)) ["ChildProcessError"] with | .inl e => (do let _ ← fn "logger.warning" [st "Unknown child process pid %d, will report returncode 255",a.2.2] (handling e); return V.list [a.2.2, .int 255]) | .inr r => (do let c ← usgCode r.2; let d ← askB a.2.1 "get_debug" [] []; let _ ← whenL d (do let _ ← fn "logger.debug" [st "process %s exited with returncode %s",a.2.2,c] []; return ()); return V.list [r.1, c])
def UkReap (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R (V × V) => On (w.ask "os.waitpid" [a.2.2,.int 0] s []) z' fun r s => UnpackS 2 r w s z' fun r s => z' = (.ok ((nthV r 0, nthV r 1)), s)) ["ChildProcessError"] y (fun e s => On (w.ask "logger.warning" [st "Unknown child process pid %d, will report returncode 255",a.2.2] s (handling e)) y fun _ s => y = (.ok (V.list [a.2.2, .int 255]), s)) (fun r s => Behind (UsgCode r.2 w s) y fun c s => Behind (AskB a.2.1 "get_debug" [] [] w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "process %s exited with returncode %s",a.2.2,c] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (V.list [r.1, c]), s))
theorem ukReap_iff {a w s y} : UkReap a w s y ↔ Gives (ukReap a) w s y := by
  unfold UkReap ukReap; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => usgCode_iff) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

