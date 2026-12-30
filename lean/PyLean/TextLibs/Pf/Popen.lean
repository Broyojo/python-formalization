import PyLean.TextLibs.Pf.Base

/-! Lib/multiprocessing/popen_fork.py:16-100, popen_spawn_posix.py:17-76 and popen_forkserver.py:20-74, CPython 3.15.2: the three classes Popen over the outside: os, atexit, util, spawn, the pickler, wait() and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- popen_fork.Popen.__init__ (:16-20); a is self and process_obj. -/
def forkInit (a : V × V) : L V := do let _ ← fn "util._flush_std_streams" [] []; let _ ← sets a.1 "returncode" .none; let _ ← sets a.1 "finalizer" .none; let _ ← me a.1 "_launch" [a.2] []; return V.none
def ForkInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util._flush_std_streams" [] s []) y fun _ s => Put a.1 "returncode" .none w s y fun s => Put a.1 "finalizer" .none w s y fun s => MethK a.1 "_launch" [a.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem forkInit_iff {a w s y} : ForkInitAt a w s y ↔ Gives (forkInit a) w s y := by unfold ForkInitAt forkInit; cz

/-- popen_fork.Popen.duplicate_for_child (:22-23): self is not looked at. -/
def forkDuplicate (a : V × V) : L V := do return a.2
def ForkDuplicateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := y = (.ok a.2, s)
theorem forkDuplicate_iff {a w s y} : ForkDuplicateAt a w s y ↔ Gives (forkDuplicate a) w s y := gives_pure

/-- popen_fork.Popen.poll (:25-35); a is self and flag, os.WNOHANG when it is left out. -/
def forkPoll (a : V × Option V) : L V := do let g := dflt a.2 (.int 1); let o := a.1; let c ← rd o "returncode"; if c = V.none then do match ← tryL (do let p ← rd o "pid"; let q ← fn "os.waitpid" [p, g] []; let l ← unpackL 2 q; return (l.getD 0 V.none, l.getD 1 V.none)) ["OSError"] with | .inl _e => (return V.none) | .inr q => (do let p ← rd o "pid"; let z := if isObj q.1 = false ∧ isObj p = true then (p, q.1) else (q.1, p); let b ← lift (eqM z.1 z.2); do if (← is b) = true then do let x ← fn "os.waitstatus_to_exitcode" [q.2] []; let _ ← sets o "returncode" x; let c ← rd o "returncode"; return c else do let c ← rd o "returncode"; return c) else do let c ← rd o "returncode"; return c
def ForkPollAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.2 (.int 1) g → let o := a.1; ReadP o "returncode" w s y fun c s => (c = V.none → Caught (fun z1 : R (V × V) => ReadP o "pid" w s z1 fun p s => On (w.ask "os.waitpid" [p, g] s []) z1 fun q s => Unpacks 2 q w s z1 fun l s => z1 = (.ok (l.getD 0 V.none, l.getD 1 V.none), s)) ["OSError"] y (fun _e s => y = (.ok V.none, s)) fun q s => ReadP o "pid" w s y fun p s => let z := if isObj q.1 = false ∧ isObj p = true then (p, q.1) else (q.1, p); Compared z.1 z.2 w s y fun b s => Truth b w s y fun b0 s => (b0 = true → On (w.ask "os.waitstatus_to_exitcode" [q.2] s []) y fun x s => Put o "returncode" x w s y fun s => ReadP o "returncode" w s y fun c s => y = (.ok c, s)) ∧ (¬b0 = true → ReadP o "returncode" w s y fun c s => y = (.ok c, s))) ∧ (¬(c = V.none) → ReadP o "returncode" w s y fun c s => y = (.ok c, s))
theorem forkPoll_iff {a w s y} : ForkPollAt a w s y ↔ Gives (forkPoll a) w s y := by unfold ForkPollAt forkPoll; rw [one_iff fun _ => arg_iff]; cz

/-- The answer of poll() at the end of wait() (:44) -/
def pollNow (a : V × V) : L V := do let f ← rd a.1 "poll"; if isObj a.2 = true then do let b ← fn "==" [a.2, fltV (F64.ofBits 0)] []; do if (← is b) = true then do let v ← app f [.int 1] []; return v else do let v ← app f [.int 0] []; return v else if numOf a.2 = some 0 ∨ (fltOf a.2).any (·.isZero) = true then do let v ← app f [.int 1] []; return v else do let v ← app f [.int 0] []; return v
def PollNowAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "poll" w s y fun f s => (isObj a.2 = true → On (w.ask "==" [a.2, fltV (F64.ofBits 0)] s []) y fun b s => Truth b w s y fun b2 s => (b2 = true → Called f [.int 1] [] w s y fun v s => y = (.ok v, s)) ∧ (¬b2 = true → Called f [.int 0] [] w s y fun v s => y = (.ok v, s))) ∧ (¬(isObj a.2 = true) → (numOf a.2 = some 0 ∨ (fltOf a.2).any (·.isZero) = true → Called f [.int 1] [] w s y fun v s => y = (.ok v, s)) ∧ (¬(numOf a.2 = some 0 ∨ (fltOf a.2).any (·.isZero) = true) → Called f [.int 0] [] w s y fun v s => y = (.ok v, s)))
theorem pollNow_iff {a w s y} : PollNowAt a w s y ↔ Gives (pollNow a) w s y := by unfold PollNowAt pollNow; cz

/-- popen_fork.Popen.wait (:37-45); a is self and timeout. -/
def forkWait (a : V × Option V) : L V := do let t := dflt a.2 .none; let o := a.1; let c ← rd o "returncode"; if c = V.none then if t = V.none then pollNow (o, t) else do let h ← rd o "sentinel"; let l ← lift (newM 0 (V.list [h])); let b ← fn "wait" [l, t] []; do if (← is b) = true then pollNow (o, t) else return V.none else do let c ← rd o "returncode"; return c
def ForkWaitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → let o := a.1; ReadP o "returncode" w s y fun c s => (c = V.none → (t = V.none → PollNowAt (o, t) w s y) ∧ (¬(t = V.none) → ReadP o "sentinel" w s y fun h s => NewIs (V.list [h]) s y fun l s => On (w.ask "wait" [l, t] s []) y fun b s => Truth b w s y fun b3 s => (b3 = true → PollNowAt (o, t) w s y) ∧ (¬b3 = true → y = (.ok V.none, s)))) ∧ (¬(c = V.none) → ReadP o "returncode" w s y fun c s => y = (.ok c, s))
theorem forkWait_iff {a w s y} : ForkWaitAt a w s y ↔ Gives (forkWait a) w s y := by unfold ForkWaitAt forkWait; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact pollNow_iff | refine behind_iff (fun _ => pollNow_iff) fun _ _ => ?_)

/-- popen_fork.Popen._send_signal (:47-55); a is self and sig. -/
def sendSignal (a : V × V) : L V := do let o := a.1; let c ← rd o "returncode"; if c = V.none then do match ← tryL (do match ← tryL (do let p ← rd o "pid"; let _ ← fn "os.kill" [p, a.2] []; return ()) ["ProcessLookupError"] with | .inl _e => (return ()) | .inr _u => (return ())) ["OSError"] with | .inl e => (do let v ← me o "wait" [] ([(cs "timeout", fltV tenth)] ++ handling e); if v = V.none then fail (e) else return V.none) | .inr _u => (return V.none) else return V.none
def SendSignalAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; ReadP o "returncode" w s y fun c s => (c = V.none → Caught (fun z5 : R Unit => Caught (fun z4 : R Unit => ReadP o "pid" w s z4 fun p s => On (w.ask "os.kill" [p, a.2] s []) z4 fun _ s => z4 = (.ok (), s)) ["ProcessLookupError"] z5 (fun _e s => z5 = (.ok (), s)) fun _u s => z5 = (.ok (), s)) ["OSError"] y (fun e s => MethK o "wait" [] ([(cs "timeout", fltV tenth)] ++ handling e) w s y fun v s => (v = V.none → y = (.error (e), s)) ∧ (¬(v = V.none) → y = (.ok V.none, s))) fun _u s => y = (.ok V.none, s)) ∧ (¬(c = V.none) → y = (.ok V.none, s))
theorem sendSignal_iff {a w s y} : SendSignalAt a w s y ↔ Gives (sendSignal a) w s y := by unfold SendSignalAt sendSignal; cz

/-- popen_fork.Popen.interrupt (:57-58) -/
def forkInterrupt (o : V) : L V := do let _ ← me o "_send_signal" [cls "signal.SIGINT"] []; return V.none
def ForkInterruptAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_send_signal" [cls "signal.SIGINT"] [] w s y fun _ s => y = (.ok V.none, s)
theorem forkInterrupt_iff {o w s y} : ForkInterruptAt o w s y ↔ Gives (forkInterrupt o) w s y := by unfold ForkInterruptAt forkInterrupt; cz

/-- popen_fork.Popen.terminate (:60-61) -/
def forkTerminate (o : V) : L V := do let _ ← me o "_send_signal" [cls "signal.SIGTERM"] []; return V.none
def ForkTerminateAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_send_signal" [cls "signal.SIGTERM"] [] w s y fun _ s => y = (.ok V.none, s)
theorem forkTerminate_iff {o w s y} : ForkTerminateAt o w s y ↔ Gives (forkTerminate o) w s y := by unfold ForkTerminateAt forkTerminate; cz

/-- popen_fork.Popen.kill (:63-64) -/
def forkKill (o : V) : L V := do let _ ← me o "_send_signal" [cls "signal.SIGKILL"] []; return V.none
def ForkKillAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_send_signal" [cls "signal.SIGKILL"] [] w s y fun _ s => y = (.ok V.none, s)
theorem forkKill_iff {o w s y} : ForkKillAt o w s y ↔ Gives (forkKill o) w s y := by unfold ForkKillAt forkKill; cz

/-- What the child does (:80-88) -/
def childRun (p pr pw cr : V) : L V := do match ← tryL (do let _ ← fn "atexit._clear" [] []; let _ ← fn "atexit.register" [cls "util._exit_function"] []; let _ ← fn "os.close" [pr] []; let _ ← fn "os.close" [pw] []; let c ← me p "_bootstrap" [] [(cs "parent_sentinel", cr)]; return c) ["BaseException"] with | .inl e => (do let _ ← fn "atexit._run_exitfuncs" [] (handling e); let _ ← fn "os._exit" [.int 1] (handling e); fail (e)) | .inr c => (do let _ ← fn "atexit._run_exitfuncs" [] []; let _ ← fn "os._exit" [c] []; return V.none)
def ChildRunAt (p pr pw cr : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z6 : R V => On (w.ask "atexit._clear" [] s []) z6 fun _ s => On (w.ask "atexit.register" [cls "util._exit_function"] s []) z6 fun _ s => On (w.ask "os.close" [pr] s []) z6 fun _ s => On (w.ask "os.close" [pw] s []) z6 fun _ s => MethK p "_bootstrap" [] [(cs "parent_sentinel", cr)] w s z6 fun c s => z6 = (.ok c, s)) ["BaseException"] y (fun e s => On (w.ask "atexit._run_exitfuncs" [] s (handling e)) y fun _ s => On (w.ask "os._exit" [.int 1] s (handling e)) y fun _ s => y = (.error (e), s)) fun c s => On (w.ask "atexit._run_exitfuncs" [] s []) y fun _ s => On (w.ask "os._exit" [c] s []) y fun _ s => y = (.ok V.none, s)
theorem childRun_iff {p pr pw cr w s y} : ChildRunAt p pr pw cr w s y ↔ Gives (childRun p pr pw cr) w s y := by unfold ChildRunAt childRun; cz

/-- The fork, with the mark for the resource tracker (:73-79) -/
def forkIt (o : V) : L Unit := do let _ ← sets (cls "_fork_intent") "preserve_fd" (.bool true); do match ← tryL (do let p ← fn "os.fork" [] []; let _ ← sets o "pid" p; return ()) ["BaseException"] with | .inl e => (do let _ ← sets (cls "_fork_intent") "preserve_fd" (.bool false); fail (e)) | .inr _u => (do let _ ← sets (cls "_fork_intent") "preserve_fd" (.bool false); return ())
def ForkItAt (o : V) (w : World) (s : S) (y : R Unit) : Prop := Put (cls "_fork_intent") "preserve_fd" (.bool true) w s y fun s => Caught (fun z7 : R Unit => On (w.ask "os.fork" [] s []) z7 fun p s => Put o "pid" p w s z7 fun s => z7 = (.ok (), s)) ["BaseException"] y (fun e s => Put (cls "_fork_intent") "preserve_fd" (.bool false) w s y fun s => y = (.error (e), s)) fun _u s => Put (cls "_fork_intent") "preserve_fd" (.bool false) w s y fun s => y = (.ok (), s)
theorem forkIt_iff {o w s y} : ForkItAt o w s y ↔ Gives (forkIt o) w s y := by unfold ForkItAt forkIt; cz

/-- popen_fork.Popen._launch (:66-96); a is self and process_obj. -/
def forkLaunch (a : V × V) : L V := do let o := a.1; let p ← fn "os.pipe" [] []; let p ← unpackL 2 p; let q ← fn "os.pipe" [] []; let q ← unpackL 2 q; let _ ← forkIt o; let n ← rd o "pid"; let b ← lift (eqM n (.int 0)); do if (← is b) = true then childRun a.2 (p.getD 0 .none) (q.getD 1 .none) (q.getD 0 .none) else do let _ ← fn "os.close" [p.getD 1 .none] []; let _ ← fn "os.close" [q.getD 0 .none] []; let f ← fn "util.Finalize" [o, cls "util.close_fds", V.list [p.getD 0 .none, q.getD 1 .none]] []; let _ ← sets o "finalizer" f; let _ ← sets o "sentinel" (p.getD 0 .none); return V.none
def ForkLaunchAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; On (w.ask "os.pipe" [] s []) y fun p s => Unpacks 2 p w s y fun p s => On (w.ask "os.pipe" [] s []) y fun q s => Unpacks 2 q w s y fun q s => Behind (ForkItAt o w s) y fun _ s => ReadP o "pid" w s y fun n s => Compared n (.int 0) w s y fun b s => Truth b w s y fun b8 s => (b8 = true → ChildRunAt a.2 (p.getD 0 .none) (q.getD 1 .none) (q.getD 0 .none) w s y) ∧ (¬b8 = true → On (w.ask "os.close" [p.getD 1 .none] s []) y fun _ s => On (w.ask "os.close" [q.getD 0 .none] s []) y fun _ s => On (w.ask "util.Finalize" [o, cls "util.close_fds", V.list [p.getD 0 .none, q.getD 1 .none]] s []) y fun f s => Put o "finalizer" f w s y fun s => Put o "sentinel" (p.getD 0 .none) w s y fun s => y = (.ok V.none, s))
theorem forkLaunch_iff {a w s y} : ForkLaunchAt a w s y ↔ Gives (forkLaunch a) w s y := by unfold ForkLaunchAt forkLaunch; repeat' (first | cz1 | exact forkIt_iff | exact childRun_iff | refine behind_iff (fun _ => forkIt_iff) fun _ _ => ?_ | refine behind_iff (fun _ => childRun_iff) fun _ _ => ?_)

/-- popen_fork.Popen.close (:98-100) -/
def forkClose (o : V) : L V := do let f ← rd o "finalizer"; if f = V.none then return V.none else do let _ ← me o "finalizer" [] []; return V.none
def ForkCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "finalizer" w s y fun f s => (f = V.none → y = (.ok V.none, s)) ∧ (¬(f = V.none) → MethK o "finalizer" [] [] w s y fun _ s => y = (.ok V.none, s))
theorem forkClose_iff {o w s y} : ForkCloseAt o w s y ↔ Gives (forkClose o) w s y := by unfold ForkCloseAt forkClose; cz

/-! ### popen_spawn_posix.py -/
/-- popen_spawn_posix._DupFd.__init__ (:17-18); a is self and fd. -/
def spawnFdInit (a : V × V) : L V := do let _ ← sets a.1 "fd" a.2; return V.none
def SpawnFdInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "fd" a.2 w s y fun s => y = (.ok V.none, s)
theorem spawnFdInit_iff {a w s y} : SpawnFdInitAt a w s y ↔ Gives (spawnFdInit a) w s y := by unfold SpawnFdInitAt spawnFdInit; cz

/-- popen_spawn_posix._DupFd.detach (:19-20) -/
def spawnFdDetach (o : V) : L V := do let v ← rd o "fd"; return v
def SpawnFdDetachAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "fd" w s y fun v s => y = (.ok v, s)
theorem spawnFdDetach_iff {o w s y} : SpawnFdDetachAt o w s y ↔ Gives (spawnFdDetach o) w s y := by unfold SpawnFdDetachAt spawnFdDetach; cz

/-- Popen.__init__ of popen_spawn_posix.py (:30-32) and popen_forkserver.py (:33-35); a is self and process_obj. -/
def spawnInit (a : V × V) : L V := do let l ← lift (newM 0 (V.list [])); let _ ← sets a.1 "_fds" l; let _ ← fn "super().__init__" [a.2] []; return V.none
def SpawnInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := NewIs (V.list []) s y fun l s => Put a.1 "_fds" l w s y fun s => On (w.ask "super().__init__" [a.2] s []) y fun _ s => y = (.ok V.none, s)
theorem spawnInit_iff {a w s y} : SpawnInitAt a w s y ↔ Gives (spawnInit a) w s y := by unfold SpawnInitAt spawnInit; cz

/-- popen_spawn_posix.Popen.duplicate_for_child (:34-36); a is self and fd. -/
def spawnDuplicate (a : V × V) : L V := do let l ← rd a.1 "_fds"; let _ ← me l "append" [a.2] []; return a.2
def SpawnDuplicateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_fds" w s y fun l s => MethK l "append" [a.2] [] w s y fun _ s => y = (.ok a.2, s)
theorem spawnDuplicate_iff {a w s y} : SpawnDuplicateAt a w s y ↔ Gives (spawnDuplicate a) w s y := by unfold SpawnDuplicateAt spawnDuplicate; cz

/-- The two dumps, while self is the Popen that is in the making (popen_spawn_posix.py:44-49, popen_forkserver.py:44-49) -/
def dumpBoth (o p d b : V) : L Unit := do let _ ← fn "set_spawning_popen" [o] []; do match ← tryL (do let _ ← fn "reduction.dump" [d, b] []; let _ ← fn "reduction.dump" [p, b] []; return ()) ["BaseException"] with | .inl e => (do let _ ← fn "set_spawning_popen" [.none] (handling e); fail (e)) | .inr _u => (do let _ ← fn "set_spawning_popen" [.none] []; return ())
def DumpBothAt (o p d b : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "set_spawning_popen" [o] s []) y fun _ s => Caught (fun z9 : R Unit => On (w.ask "reduction.dump" [d, b] s []) z9 fun _ s => On (w.ask "reduction.dump" [p, b] s []) z9 fun _ s => z9 = (.ok (), s)) ["BaseException"] y (fun e s => On (w.ask "set_spawning_popen" [.none] s (handling e)) y fun _ s => y = (.error (e), s)) fun _u s => On (w.ask "set_spawning_popen" [.none] s []) y fun _ s => y = (.ok (), s)
theorem dumpBoth_iff {o p d b w s y} : DumpBothAt o p d b w s y ↔ Gives (dumpBoth o p d b) w s y := by unfold DumpBothAt dumpBoth; cz

/-- From the command line to the close of child_r (:55-60) -/
def spawnGo (o t cr cw : V) : L Unit := do let c ← fn "spawn.get_command_line" [] [(cs "tracker_fd", t), (cs "pipe_handle", cr)]; let l ← rd o "_fds"; let g ← rd l "extend"; let x ← lift (newM 0 (V.list [cr, cw])); let _ ← app g [x] []; let exe ← fn "spawn.get_executable" [] []; let l ← rd o "_fds"; let p ← fn "util.spawnv_passfds" [exe, c, l] []; let _ ← sets o "pid" p; let _ ← fn "os.close" [cr] []; return ()
def SpawnGoAt (o t cr cw : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "spawn.get_command_line" [] s [(cs "tracker_fd", t), (cs "pipe_handle", cr)]) y fun c s => ReadP o "_fds" w s y fun l s => ReadP l "extend" w s y fun g s => NewIs (V.list [cr, cw]) s y fun x s => Called g [x] [] w s y fun _ s => On (w.ask "spawn.get_executable" [] s []) y fun exe s => ReadP o "_fds" w s y fun l s => On (w.ask "util.spawnv_passfds" [exe, c, l] s []) y fun p s => Put o "pid" p w s y fun s => On (w.ask "os.close" [cr] s []) y fun _ s => y = (.ok (), s)
theorem spawnGo_iff {o t cr cw w s y} : SpawnGoAt o t cr cw w s y ↔ Gives (spawnGo o t cr cw) w s y := by unfold SpawnGoAt spawnGo; cz

/-- The data are written (:64-66). -/
def spawnWrite (o pr pw b : V) : L V := do let _ ← sets o "sentinel" pr; let f ← fn "open" [pw, st "wb"] [(cs "closefd", V.bool false)]; withA f (fun x => do let g ← rd x "write"; let v ← me b "getbuffer" [] []; let _ ← app g [v] []; return V.none)
def SpawnWriteAt (o pr pw b : V) (w : World) (s : S) (y : R V) : Prop := Put o "sentinel" pr w s y fun s => On (w.ask "open" [pw, st "wb"] s [(cs "closefd", V.bool false)]) y fun f s => WithA f (fun x s (z10 : R V) => ReadP x "write" w s z10 fun g s => MethK b "getbuffer" [] [] w s z10 fun v s => Called g [v] [] w s z10 fun _ s => z10 = (.ok V.none, s)) w s y
theorem spawnWrite_iff {o pr pw b w s y} : SpawnWriteAt o pr pw b w s y ↔ Gives (spawnWrite o pr pw b) w s y := by unfold SpawnWriteAt spawnWrite; cz

/-- The block under try (:52-66): what parent_r, child_w, child_r and parent_w are at its end, and the exception that left it -/
def spawnTry (o t b : V) : L ((V × V × V × V) × Option X) := do match ← tryL (do let p ← fn "os.pipe" [] []; let p ← unpackL 2 p; return p) ["BaseException"] with | .inl e => (return ((V.none, V.none, V.none, V.none), some e)) | .inr p => (do match ← tryL (do let q ← fn "os.pipe" [] []; let q ← unpackL 2 q; return q) ["BaseException"] with | .inl e => (return ((p.getD 0 V.none, p.getD 1 V.none, V.none, V.none), some e)) | .inr q => (do match ← tryL (spawnGo o t (q.getD 0 .none) (p.getD 1 .none)) ["BaseException"] with | .inl e => (return ((p.getD 0 V.none, p.getD 1 V.none, q.getD 0 V.none, q.getD 1 V.none), some e)) | .inr _u => (do match ← tryL (do let _ ← fn "os.close" [p.getD 1 .none] []; return ()) ["BaseException"] with | .inl e => (return ((p.getD 0 V.none, p.getD 1 V.none, V.none, q.getD 1 V.none), some e)) | .inr _u => (do match ← tryL (spawnWrite o (p.getD 0 .none) (q.getD 1 .none) b) ["BaseException"] with | .inl e => (return ((p.getD 0 V.none, V.none, V.none, q.getD 1 V.none), some e)) | .inr _v => (return ((p.getD 0 V.none, V.none, V.none, q.getD 1 V.none), none))))))
def SpawnTryAt (o t b : V) (w : World) (s : S) (y : R ((V × V × V × V) × Option X)) : Prop := Caught (fun z15 : R (List V) => On (w.ask "os.pipe" [] s []) z15 fun p s => Unpacks 2 p w s z15 fun p s => z15 = (.ok p, s)) ["BaseException"] y (fun e s => y = (.ok ((V.none, V.none, V.none, V.none), some e), s)) fun p s => Caught (fun z14 : R (List V) => On (w.ask "os.pipe" [] s []) z14 fun q s => Unpacks 2 q w s z14 fun q s => z14 = (.ok q, s)) ["BaseException"] y (fun e s => y = (.ok ((p.getD 0 V.none, p.getD 1 V.none, V.none, V.none), some e), s)) fun q s => Caught (fun z13 : R Unit => SpawnGoAt o t (q.getD 0 .none) (p.getD 1 .none) w s z13) ["BaseException"] y (fun e s => y = (.ok ((p.getD 0 V.none, p.getD 1 V.none, q.getD 0 V.none, q.getD 1 V.none), some e), s)) fun _u s => Caught (fun z12 : R Unit => On (w.ask "os.close" [p.getD 1 .none] s []) z12 fun _ s => z12 = (.ok (), s)) ["BaseException"] y (fun e s => y = (.ok ((p.getD 0 V.none, p.getD 1 V.none, V.none, q.getD 1 V.none), some e), s)) fun _u s => Caught (fun z11 : R V => SpawnWriteAt o (p.getD 0 .none) (q.getD 1 .none) b w s z11) ["BaseException"] y (fun e s => y = (.ok ((p.getD 0 V.none, V.none, V.none, q.getD 1 V.none), some e), s)) fun _v s => y = (.ok ((p.getD 0 V.none, V.none, V.none, q.getD 1 V.none), none), s)
theorem spawnTry_iff {o t b w s y} : SpawnTryAt o t b w s y ↔ Gives (spawnTry o t b) w s y := by unfold SpawnTryAt spawnTry; repeat' (first | cz1 | exact spawnGo_iff | exact spawnWrite_iff | refine behind_iff (fun _ => spawnGo_iff) fun _ _ => ?_ | refine behind_iff (fun _ => spawnWrite_iff) fun _ _ => ?_)

/-- A descriptor that is not None is closed. -/
def closeIf (v : V) (h : Names) : L Unit := do if v = V.none then return () else do let _ ← fn "os.close" [v] h; return ()
def CloseIfAt (v : V) (h : Names) (w : World) (s : S) (y : R Unit) : Prop := (v = V.none → y = (.ok (), s)) ∧ (¬(v = V.none) → On (w.ask "os.close" [v] s h) y fun _ s => y = (.ok (), s))
theorem closeIf_iff {v h w s y} : CloseIfAt v h w s y ↔ Gives (closeIf v h) w s y := by unfold CloseIfAt closeIf; cz

/-- The block under finally (:67-76), and the exception from before -/
def spawnEnd (o : V) (r : (V × V × V × V) × Option X) : L V := do let l ← lift (newM 0 (V.list ([r.1.1, r.1.2.2.2].filter fun v => v ≠ V.none))); let f ← fn "util.Finalize" [o, cls "util.close_fds", l] (on r.2); let _ ← sets o "finalizer" f; let _ ← closeIf r.1.2.2.1 (on r.2); let _ ← closeIf r.1.2.1 (on r.2); match r.2 with | some e => (fail (e)) | none => (return V.none)
def SpawnEndAt (o : V) (r : (V × V × V × V) × Option X) (w : World) (s : S) (y : R V) : Prop := NewIs (V.list ([r.1.1, r.1.2.2.2].filter fun v => v ≠ V.none)) s y fun l s => On (w.ask "util.Finalize" [o, cls "util.close_fds", l] s (on r.2)) y fun f s => Put o "finalizer" f w s y fun s => Behind (CloseIfAt r.1.2.2.1 (on r.2) w s) y fun _ s => Behind (CloseIfAt r.1.2.1 (on r.2) w s) y fun _ s => (∀ e, r.2 = some e → y = (.error (e), s)) ∧ (r.2 = none → y = (.ok V.none, s))
theorem spawnEnd_iff {o r w s y} : SpawnEndAt o r w s y ↔ Gives (spawnEnd o r) w s y := by
  unfold SpawnEndAt spawnEnd; cz1; cz1; cz1; refine behind_iff (fun _ => closeIf_iff) fun _ _ => ?_; refine behind_iff (fun _ => closeIf_iff) fun _ _ => ?_
  cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (by cz)
  | some e => exact Iff.trans ⟨fun g => g.1 e rfl, fun g => ⟨fun _ q => (by cases q; exact g), nofun⟩⟩ (by cz)

/-- popen_spawn_posix.Popen._launch (:38-76); a is self and process_obj. -/
def spawnLaunch (a : V × V) : L V := do let o := a.1; let t ← fn "resource_tracker.getfd" [] []; let l ← rd o "_fds"; let _ ← me l "append" [t] []; let n ← rd a.2 "_name"; let d ← fn "spawn.get_preparation_data" [n] []; let b ← fn "io.BytesIO" [] []; let _ ← dumpBoth o a.2 d b; let r ← spawnTry o t b; spawnEnd o r
def SpawnLaunchAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; On (w.ask "resource_tracker.getfd" [] s []) y fun t s => ReadP o "_fds" w s y fun l s => MethK l "append" [t] [] w s y fun _ s => ReadP a.2 "_name" w s y fun n s => On (w.ask "spawn.get_preparation_data" [n] s []) y fun d s => On (w.ask "io.BytesIO" [] s []) y fun b s => Behind (DumpBothAt o a.2 d b w s) y fun _ s => Behind (SpawnTryAt o t b w s) y fun r s => SpawnEndAt o r w s y
theorem spawnLaunch_iff {a w s y} : SpawnLaunchAt a w s y ↔ Gives (spawnLaunch a) w s y := by unfold SpawnLaunchAt spawnLaunch; repeat' (first | cz1 | exact dumpBoth_iff | exact spawnTry_iff | exact spawnEnd_iff | refine behind_iff (fun _ => dumpBoth_iff) fun _ _ => ?_ | refine behind_iff (fun _ => spawnTry_iff) fun _ _ => ?_ | refine behind_iff (fun _ => spawnEnd_iff) fun _ _ => ?_)

/-! ### popen_forkserver.py -/
/-- popen_forkserver._DupFd.__init__ (:20-21); a is self and ind. -/
def serverFdInit (a : V × V) : L V := do let _ ← sets a.1 "ind" a.2; return V.none
def ServerFdInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "ind" a.2 w s y fun s => y = (.ok V.none, s)
theorem serverFdInit_iff {a w s y} : ServerFdInitAt a w s y ↔ Gives (serverFdInit a) w s y := by unfold ServerFdInitAt serverFdInit; cz

/-- popen_forkserver._DupFd.detach (:22-23) -/
def serverFdDetach (o : V) : L V := do let l ← fn "forkserver.get_inherited_fds" [] []; let i ← rd o "ind"; let v ← lift (memberM l i); return v
def ServerFdDetachAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "forkserver.get_inherited_fds" [] s []) y fun l s => ReadP o "ind" w s y fun i s => MemberV l i w s y fun v s => y = (.ok v, s)
theorem serverFdDetach_iff {o w s y} : ServerFdDetachAt o w s y ↔ Gives (serverFdDetach o) w s y := by unfold ServerFdDetachAt serverFdDetach; cz

/-- popen_forkserver.Popen.duplicate_for_child (:37-39); a is self and fd. -/
def serverDuplicate (a : V × V) : L V := do let l ← rd a.1 "_fds"; let _ ← me l "append" [a.2] []; let l ← rd a.1 "_fds"; let n ← lift (lenZ l); return (V.int (n - 1))
def ServerDuplicateAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_fds" w s y fun l s => MethK l "append" [a.2] [] w s y fun _ s => ReadP a.1 "_fds" w s y fun l s => LenZ l w s y fun n s => y = (.ok (V.int (n - 1)), s)
theorem serverDuplicate_iff {a w s y} : ServerDuplicateAt a w s y ↔ Gives (serverDuplicate a) w s y := by unfold ServerDuplicateAt serverDuplicate; cz

/-- popen_forkserver.Popen._launch (:41-59); a is self and process_obj. -/
def serverLaunch (a : V × V) : L V := do let o := a.1; let n ← rd a.2 "_name"; let d ← fn "spawn.get_preparation_data" [n] []; let b ← fn "io.BytesIO" [] []; let _ ← dumpBoth o a.2 d b; let l ← rd o "_fds"; let q ← fn "forkserver.connect_to_new_process" [l] []; let q ← unpackL 2 q; let _ ← sets o "sentinel" (q.getD 0 .none); let p ← fn "os.dup" [q.getD 1 .none] []; let h ← rd o "sentinel"; let f ← fn "util.Finalize" [o, cls "util.close_fds", V.list [p, h]] []; let _ ← sets o "finalizer" f; let f ← fn "open" [q.getD 1 .none, st "wb"] [(cs "closefd", V.bool true)]; let _v ← withB f V.none (fun x => do let g ← rd x "write"; let v ← me b "getbuffer" [] []; let _ ← app g [v] []; return V.none); let h ← rd o "sentinel"; let p ← fn "forkserver.read_signed" [h] []; let _ ← sets o "pid" p; return V.none
def ServerLaunchAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; ReadP a.2 "_name" w s y fun n s => On (w.ask "spawn.get_preparation_data" [n] s []) y fun d s => On (w.ask "io.BytesIO" [] s []) y fun b s => Behind (DumpBothAt o a.2 d b w s) y fun _ s => ReadP o "_fds" w s y fun l s => On (w.ask "forkserver.connect_to_new_process" [l] s []) y fun q s => Unpacks 2 q w s y fun q s => Put o "sentinel" (q.getD 0 .none) w s y fun s => On (w.ask "os.dup" [q.getD 1 .none] s []) y fun p s => ReadP o "sentinel" w s y fun h s => On (w.ask "util.Finalize" [o, cls "util.close_fds", V.list [p, h]] s []) y fun f s => Put o "finalizer" f w s y fun s => On (w.ask "open" [q.getD 1 .none, st "wb"] s [(cs "closefd", V.bool true)]) y fun f s => WithB f V.none (fun x s (z16 : R V) => ReadP x "write" w s z16 fun g s => MethK b "getbuffer" [] [] w s z16 fun v s => Called g [v] [] w s z16 fun _ s => z16 = (.ok V.none, s)) w s y fun _v s => ReadP o "sentinel" w s y fun h s => On (w.ask "forkserver.read_signed" [h] s []) y fun p s => Put o "pid" p w s y fun s => y = (.ok V.none, s)
theorem serverLaunch_iff {a w s y} : ServerLaunchAt a w s y ↔ Gives (serverLaunch a) w s y := by unfold ServerLaunchAt serverLaunch; repeat' (first | cz1 | exact dumpBoth_iff | refine behind_iff (fun _ => dumpBoth_iff) fun _ _ => ?_)

/-- The return code comes from the server (:67-74). -/
def serverRead (o : V) : L V := do match ← tryL (do let h ← rd o "sentinel"; let c ← fn "forkserver.read_signed" [h] []; let _ ← sets o "returncode" c; return ()) ["OSError", "EOFError"] with | .inl _e => (do let _ ← sets o "returncode" (.int 255); let c ← rd o "returncode"; return c) | .inr _u => (do let c ← rd o "returncode"; return c)
def ServerReadAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z17 : R Unit => ReadP o "sentinel" w s z17 fun h s => On (w.ask "forkserver.read_signed" [h] s []) z17 fun c s => Put o "returncode" c w s z17 fun s => z17 = (.ok (), s)) ["OSError", "EOFError"] y (fun _e s => Put o "returncode" (.int 255) w s y fun s => ReadP o "returncode" w s y fun c s => y = (.ok c, s)) fun _u s => ReadP o "returncode" w s y fun c s => y = (.ok c, s)
theorem serverRead_iff {o w s y} : ServerReadAt o w s y ↔ Gives (serverRead o) w s y := by unfold ServerReadAt serverRead; cz

/-- wait() is asked whether the sentinel is ready (:63-66). -/
def serverAsk (o t : V) : L V := do let h ← rd o "sentinel"; let l ← lift (newM 0 (V.list [h])); let b ← fn "wait" [l, t] []; do if (← is b) = true then serverRead o else return V.none
def ServerAskAt (o t : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "sentinel" w s y fun h s => NewIs (V.list [h]) s y fun l s => On (w.ask "wait" [l, t] s []) y fun b s => Truth b w s y fun b19 s => (b19 = true → ServerReadAt o w s y) ∧ (¬b19 = true → y = (.ok V.none, s))
theorem serverAsk_iff {o t w s y} : ServerAskAt o t w s y ↔ Gives (serverAsk o t) w s y := by unfold ServerAskAt serverAsk; repeat' (first | cz1 | exact serverRead_iff | refine behind_iff (fun _ => serverRead_iff) fun _ _ => ?_)

/-- popen_forkserver.Popen.poll (:61-74); a is self and flag. -/
def serverPoll (a : V × Option V) : L V := do let g := dflt a.2 (.int 1); let o := a.1; let c ← rd o "returncode"; if c = V.none then do let b ← lift (eqM g (.int 1)); do if (← is b) = true then serverAsk o (.int 0) else serverAsk o .none else do let c ← rd o "returncode"; return c
def ServerPollAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.2 (.int 1) g → let o := a.1; ReadP o "returncode" w s y fun c s => (c = V.none → Compared g (.int 1) w s y fun b s => Truth b w s y fun b18 s => (b18 = true → ServerAskAt o (.int 0) w s y) ∧ (¬b18 = true → ServerAskAt o .none w s y)) ∧ (¬(c = V.none) → ReadP o "returncode" w s y fun c s => y = (.ok c, s))
theorem serverPoll_iff {a w s y} : ServerPollAt a w s y ↔ Gives (serverPoll a) w s y := by unfold ServerPollAt serverPoll; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact serverAsk_iff | refine behind_iff (fun _ => serverAsk_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf
