import PyLean.TextLibs.Rs.Base

/-! Lib/multiprocessing/resource_tracker.py:37-376, CPython 3.15.2: class ResourceTracker over the outside: its lock, os, signal, time, warnings, spawn, util and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs

open PyLean PyLean.CoreLibs.Cli Cn Ct
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- cleanup_noop (:37-38): the name is not looked at. -/
def cleanupNoop (_ : V) : L V := do fail (builtinX "RuntimeError" [] (cs "noop should never be registered or cleaned up"))
def CleanupNoopAt (_ : V) (w : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "RuntimeError" [] (cs "noop should never be registered or cleaned up")), s)
theorem cleanupNoop_iff {a w s y} : CleanupNoopAt a w s y ↔ Gives (cleanupNoop a) w s y := gives_raise

/-- ResourceTracker.__init__ (:65-81) -/
def trackerInit (o : V) : L V := do let l ← fn "threading.RLock" [] []; let _ ← sets o "_lock" l; let _ ← sets o "_fd" .none; let _ ← sets o "_pid" .none; let _ ← sets o "_exitcode" .none; let d ← fn "deque" [] []; let _ ← sets o "_reentrant_messages" d; let _ ← sets o "_use_simple_format" (.bool false); let _ ← sets o "_waitpid_timed_out" (.bool false); return V.none
def TrackerInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "threading.RLock" [] s []) y fun l s => Put o "_lock" l w s y fun s => Put o "_fd" .none w s y fun s => Put o "_pid" .none w s y fun s => Put o "_exitcode" .none w s y fun s => On (w.ask "deque" [] s []) y fun d s => Put o "_reentrant_messages" d w s y fun s => Put o "_use_simple_format" (.bool false) w s y fun s => Put o "_waitpid_timed_out" (.bool false) w s y fun s => y = (.ok V.none, s)
theorem trackerInit_iff {o w s y} : TrackerInitAt o w s y ↔ Gives (trackerInit o) w s y := by unfold TrackerInitAt trackerInit; cz

/-- _reentrant_call_error (:83-89): self is not looked at. -/
def reentrantError (_ : V) : L V := do fail (builtinX "ReentrantCallError" ["RuntimeError"] (cs "Reentrant call into the multiprocessing resource tracker"))
def ReentrantErrorAt (_ : V) (w : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "ReentrantCallError" ["RuntimeError"] (cs "Reentrant call into the multiprocessing resource tracker")), s)
theorem reentrantError_iff {a w s y} : ReentrantErrorAt a w s y ↔ Gives (reentrantError a) w s y := gives_raise

/-- __del__ (:91-97) -/
def trackerDel (o : V) : L V := do let _ ← me o "_stop" [] [(cs "use_blocking_lock", .bool false), (cs "wait_timeout", fltV (F64.ofInt 1))]; return V.none
def TrackerDelAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_stop" [] [(cs "use_blocking_lock", .bool false), (cs "wait_timeout", fltV (F64.ofInt 1))] w s y fun _ s => y = (.ok V.none, s)
theorem trackerDel_iff {o w s y} : TrackerDelAt o w s y ↔ Gives (trackerDel o) w s y := by unfold TrackerDelAt trackerDel; cz

/-- _after_fork_in_child (:99-130) -/
def afterFork (o : V) : L V := do let l ← rd o "_lock"; let _ ← me l "_at_fork_reinit" [] []; let d ← rd o "_reentrant_messages"; let _ ← me d "clear" [] []; let _ ← sets o "_pid" .none; let _ ← sets o "_exitcode" .none; let f ← rd o "_fd"; if f = V.none then return V.none else do let k ← lift (getOr (cls "_fork_intent") "preserve_fd" (.bool false)); do if (← is k) = true then return V.none else do let f ← rd o "_fd"; let _ ← sets o "_fd" .none; do match ← tryL (do let _ ← fn "os.close" [f] []; return V.none) ["OSError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def AfterForkAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => MethK l "_at_fork_reinit" [] [] w s y fun _ s => ReadP o "_reentrant_messages" w s y fun d s => MethK d "clear" [] [] w s y fun _ s => Put o "_pid" .none w s y fun s => Put o "_exitcode" .none w s y fun s => ReadP o "_fd" w s y fun f s => (f = V.none → y = (.ok V.none, s)) ∧ (¬(f = V.none) → GetOr (cls "_fork_intent") "preserve_fd" (.bool false) w s y fun k s => Truth k w s y fun b1 s => (b1 = true → y = (.ok V.none, s)) ∧ (¬b1 = true → ReadP o "_fd" w s y fun f s => Put o "_fd" .none w s y fun s => Caught (fun z0 : R V => On (w.ask "os.close" [f] s []) z0 fun _ s => z0 = (.ok V.none, s)) ["OSError"] y (fun _e s => y = (.ok V.none, s)) fun _v s => y = (.ok V.none, s)))
theorem afterFork_iff {o w s y} : AfterForkAt o w s y ↔ Gives (afterFork o) w s y := by unfold AfterForkAt afterFork; cz

/-- _stop (:132-142); a is self, use_blocking_lock and wait_timeout. -/
def stopP (a : V × Option V × Option V) : L V := do let b := dflt a.2.1 (.bool true); let t := dflt a.2.2 .none; let o := a.1; do if (← is b) = true then do let l ← rd o "_lock"; withA l (fun _ => do let _ ← me o "_stop_locked" [] [(cs "wait_timeout", t)]; return V.none) else do let l ← rd o "_lock"; let q ← me l "acquire" [] [(cs "blocking", .bool false)]; do match ← tryL (do let _ ← me o "_stop_locked" [] [(cs "wait_timeout", t)]; return V.none) ["BaseException"] with | .inl e => (do if (← is q) = true then do let l ← rd o "_lock"; let _ ← me l "release" [] (handling e); fail (e) else fail (e)) | .inr _v => (do if (← is q) = true then do let l ← rd o "_lock"; let _ ← me l "release" [] []; return V.none else return V.none)
def StopPAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2.1 (.bool true) b → ∀ t, Arg a.2.2 .none t → let o := a.1; Truth b w s y fun b6 s => (b6 = true → ReadP o "_lock" w s y fun l s => WithA l (fun _ s (z2 : R V) => MethK o "_stop_locked" [] [(cs "wait_timeout", t)] w s z2 fun _ s => z2 = (.ok V.none, s)) w s y) ∧ (¬b6 = true → ReadP o "_lock" w s y fun l s => MethK l "acquire" [] [(cs "blocking", .bool false)] w s y fun q s => Caught (fun z5 : R V => MethK o "_stop_locked" [] [(cs "wait_timeout", t)] w s z5 fun _ s => z5 = (.ok V.none, s)) ["BaseException"] y (fun e s => Truth q w s y fun b3 s => (b3 = true → ReadP o "_lock" w s y fun l s => MethK l "release" [] (handling e) w s y fun _ s => y = (.error (e), s)) ∧ (¬b3 = true → y = (.error (e), s))) fun _v s => Truth q w s y fun b4 s => (b4 = true → ReadP o "_lock" w s y fun l s => MethK l "release" [] [] w s y fun _ s => y = (.ok V.none, s)) ∧ (¬b4 = true → y = (.ok V.none, s)))
theorem stopP_iff {a w s y} : StopPAt a w s y ↔ Gives (stopP a) w s y := by unfold StopPAt stopP; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cz

theorem moreI_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MoreI v n w s y K ↔ y = Then (moreI v n w s) k := Sk.cmpP_iff h
structure StopArgs where
  self : V
  close : Option V := none
  waitpid : Option V := none
  toExit : Option V := none
  monotonic : Option V := none
  sleep : Option V := none
  nohang : Option V := none
  timeout : Option V := none
/-- 0.001 and 0.1 -/
def milli : F64 := F64.ofBits 0x3f50624dd2f1a9fc
def tenth : F64 := F64.ofBits 0x3fb999999999999a
theorem milli_is : milli = F64.ofRat (1 / 1000) := by decide +kernel
theorem tenth_is : tenth = F64.ofRat (1 / 10) := by decide +kernel
/-- A float, or an int as a float -/
def fltOr (v : V) : Option F64 := match fltOf v with | some x => some x | none => (numOf v).map F64.ofInt
/-- `min(d * 2, v, 0.1)` for a number v above 0. An int is at least 1 then and is never the least. -/
def pauseM (d : F64) (v : V) : M F64 := match fltOr v with
  | none => raise badShape
  | some r => let x := F64.mul d (F64.ofInt 2); let x := if F64.lt r x = true then r else x; return if F64.lt tenth x = true then tenth else x
def Pause {β : Type} (d : F64) (v : V) (s : S) (y : R β) (K : F64 → S → Prop) : Prop := (fltOr v = none → y = (.error badShape, s)) ∧ ∀ r, fltOr v = some r →
  (F64.lt r (F64.mul d (F64.ofInt 2)) = true → (F64.lt tenth r = true → K tenth s) ∧ (¬F64.lt tenth r = true → K r s)) ∧
  (¬F64.lt r (F64.mul d (F64.ofInt 2)) = true → (F64.lt tenth (F64.mul d (F64.ofInt 2)) = true → K tenth s) ∧ (¬F64.lt tenth (F64.mul d (F64.ofInt 2)) = true → K (F64.mul d (F64.ofInt 2)) s))
theorem pause_iff {β : Type} {d v} {w : World} {s} {y : R β} {K} {k : F64 → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Pause d v s y K ↔ y = Then (pauseM d v w s) k := by
  unfold Pause pauseM; cases fltOr v with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
  | some r =>
    refine Iff.trans ⟨fun g => g.2 r rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    simp only [h]
    by_cases h1 : F64.lt r (F64.mul d (F64.ofInt 2)) = true
    · rw [if_pos h1]; by_cases h2 : F64.lt tenth r = true
      · rw [if_pos h2]; exact ⟨fun g => (g.1 h1).1 h2, fun g => ⟨fun _ => ⟨fun _ => g, fun n => absurd h2 n⟩, fun n => absurd h1 n⟩⟩
      · rw [if_neg h2]; exact ⟨fun g => (g.1 h1).2 h2, fun g => ⟨fun _ => ⟨fun n => absurd n h2, fun _ => g⟩, fun n => absurd h1 n⟩⟩
    · rw [if_neg h1]; by_cases h2 : F64.lt tenth (F64.mul d (F64.ofInt 2)) = true
      · rw [if_pos h2]; exact ⟨fun g => (g.2 h1).1 h2, fun g => ⟨fun n => absurd n h1, fun _ => ⟨fun _ => g, fun n => absurd h2 n⟩⟩⟩
      · rw [if_neg h2]; exact ⟨fun g => (g.2 h1).2 h2, fun g => ⟨fun n => absurd n h1, fun _ => ⟨fun n => absurd n h2, fun _ => g⟩⟩⟩
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine withA_iff fun _ _ _ => ?_
  | with_reducible refine step_iff (fun _ h => pause_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => moreI_iff h) fun _ _ => ?_)

/-- One turn of `while True` (:177-192); d is delay. The end is the status, or none when the time is over. -/
def pollTurn (o wp mono sl nh dl : V) (d : F64) : L (F64 ⊕ Option V) := do let p ← rd o "_pid"; let q ← app wp [p, nh] []; let l ← unpackL 2 q; let b ← lift (Ut.neM (l.getD 0 .none) (.int 0)); do if (← is b) = true then return (.inr (some (l.getD 1 V.none))) else do let n ← app mono [] []; let r ← lift (subM dl n); let z ← lift (leZero r); if z = true then do let _ ← sets o "_pid" .none; let _ ← sets o "_exitcode" .none; let _ ← sets o "_waitpid_timed_out" (.bool true); return (.inr none) else do let d ← lift (pauseM d r); let _ ← app sl [fltV d] []; return (.inl d)
def PollTurnAt (o wp mono sl nh dl : V) (d : F64) (w : World) (s : S) (y : R (F64 ⊕ Option V)) : Prop := ReadP o "_pid" w s y fun p s => Called wp [p, nh] [] w s y fun q s => Unpacks 2 q w s y fun l s => NotSame (l.getD 0 .none) (.int 0) w s y fun b s => Truth b w s y fun b7 s => (b7 = true → y = (.ok (.inr (some (l.getD 1 V.none))), s)) ∧ (¬b7 = true → Called mono [] [] w s y fun n s => SubAt dl n w s y fun r s => LeZero r w s y fun z s => (z = true → Put o "_pid" .none w s y fun s => Put o "_exitcode" .none w s y fun s => Put o "_waitpid_timed_out" (.bool true) w s y fun s => y = (.ok (.inr none), s)) ∧ (¬(z = true) → Pause d r s y fun d s => Called sl [fltV d] [] w s y fun _ s => y = (.ok (.inl d), s)))
theorem pollTurn_iff {o wp mono sl nh dl d w s y} : PollTurnAt o wp mono sl nh dl d w s y ↔ Gives (pollTurn o wp mono sl nh dl d) w s y := by unfold PollTurnAt pollTurn; cz

theorem polls_iff {o wp mono sl nh dl : V} {d : F64} {w s y} : Runs (fun u s r => PollTurnAt o wp mono sl nh dl u w s r) d s y ↔ Gives (loop (pollTurn o wp mono sl nh dl) d) w s y := gives_loop (At := fun u s r => PollTurnAt o wp mono sl nh dl u w s r) (step := pollTurn o wp mono sl nh dl) fun d s y => @pollTurn_iff o wp mono sl nh dl d w s y

/-- The try part (:169-192) -/
def waitIt (o wp mono sl nh t : V) : L (Option V) := do if t = V.none then do let p ← rd o "_pid"; let q ← app wp [p, .int 0] []; let l ← unpackL 2 q; return (some (l.getD 1 V.none)) else do let n ← app mono [] []; let dl ← lift (plusM "+" n t); loop (pollTurn o wp mono sl nh dl) milli
def WaitItAt (o wp mono sl nh t : V) (w : World) (s : S) (y : R (Option V)) : Prop := (t = V.none → ReadP o "_pid" w s y fun p s => Called wp [p, .int 0] [] w s y fun q s => Unpacks 2 q w s y fun l s => y = (.ok (some (l.getD 1 V.none)), s)) ∧ (¬(t = V.none) → Called mono [] [] w s y fun n s => PlusAt "+" n t w s y fun dl s => Runs (fun u s r => PollTurnAt o wp mono sl nh dl u w s r) milli s y)
theorem waitIt_iff {o wp mono sl nh t w s y} : WaitItAt o wp mono sl nh t w s y ↔ Gives (waitIt o wp mono sl nh t) w s y := by unfold WaitItAt waitIt; cz; exact polls_iff

/-- _stop_locked (:144-204) -/
def stopLocked (a : StopArgs) : L V := do let cl := dflt a.close (cls "os.close"); let wp := dflt a.waitpid (cls "os.waitpid"); let te := dflt a.toExit (cls "os.waitstatus_to_exitcode"); let mono := dflt a.monotonic (cls "time.monotonic"); let sl := dflt a.sleep (cls "time.sleep"); let nh := dflt a.nohang (.int 1); let t := dflt a.timeout .none; let o := a.self; let l ← rd o "_lock"; let n ← me l "_recursion_count" [] []; let b ← lift (moreI n 1); if b = true then do let _ ← me o "_reentrant_call_error" [] []; fail (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")) else do let f ← rd o "_fd"; if f = V.none then return V.none else do let p ← rd o "_pid"; if p = V.none then return V.none else do let f ← rd o "_fd"; let _ ← app cl [f] []; let _ ← sets o "_fd" .none; do match ← tryL (waitIt o wp mono sl nh t) ["ChildProcessError"] with | .inl _e => (do let _ ← sets o "_pid" .none; let _ ← sets o "_exitcode" .none; return V.none) | .inr q => (if q = none then return V.none else do let _ ← sets o "_pid" .none; do match ← tryL (do let c ← app te [q.getD .none] []; let _ ← sets o "_exitcode" c; return V.none) ["ValueError"] with | .inl _e => (do let _ ← sets o "_exitcode" .none; return V.none) | .inr _v => (return V.none))
def StopLockedAt (a : StopArgs) (w : World) (s : S) (y : R V) : Prop := ∀ cl, Arg a.close (cls "os.close") cl → ∀ wp, Arg a.waitpid (cls "os.waitpid") wp → ∀ te, Arg a.toExit (cls "os.waitstatus_to_exitcode") te → ∀ mono, Arg a.monotonic (cls "time.monotonic") mono → ∀ sl, Arg a.sleep (cls "time.sleep") sl → ∀ nh, Arg a.nohang (.int 1) nh → ∀ t, Arg a.timeout .none t → let o := a.self; ReadP o "_lock" w s y fun l s => MethK l "_recursion_count" [] [] w s y fun n s => MoreI n 1 w s y fun b s => (b = true → MethK o "_reentrant_call_error" [] [] w s y fun _ s => y = (.error (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")), s)) ∧ (¬(b = true) → ReadP o "_fd" w s y fun f s => (f = V.none → y = (.ok V.none, s)) ∧ (¬(f = V.none) → ReadP o "_pid" w s y fun p s => (p = V.none → y = (.ok V.none, s)) ∧ (¬(p = V.none) → ReadP o "_fd" w s y fun f s => Called cl [f] [] w s y fun _ s => Put o "_fd" .none w s y fun s => Caught (fun z9 : R (Option V) => WaitItAt o wp mono sl nh t w s z9) ["ChildProcessError"] y (fun _e s => Put o "_pid" .none w s y fun s => Put o "_exitcode" .none w s y fun s => y = (.ok V.none, s)) fun q s => (q = none → y = (.ok V.none, s)) ∧ (¬(q = none) → Put o "_pid" .none w s y fun s => Caught (fun z8 : R V => Called te [q.getD .none] [] w s z8 fun c s => Put o "_exitcode" c w s z8 fun s => z8 = (.ok V.none, s)) ["ValueError"] y (fun _e s => Put o "_exitcode" .none w s y fun s => y = (.ok V.none, s)) fun _v s => y = (.ok V.none, s)))))
theorem stopLocked_iff {a w s y} : StopLockedAt a w s y ↔ Gives (stopLocked a) w s y := by unfold StopLockedAt stopLocked; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact waitIt_iff | refine behind_iff (fun _ => waitIt_iff) fun _ _ => ?_)

/-- getfd (:206-208) -/
def getfd (o : V) : L V := do let _ ← me o "ensure_running" [] []; let f ← rd o "_fd"; return f
def GetfdAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "ensure_running" [] [] w s y fun _ s => ReadP o "_fd" w s y fun f s => y = (.ok f, s)
theorem getfd_iff {o w s y} : GetfdAt o w s y ↔ Gives (getfd o) w s y := by unfold GetfdAt getfd; cz

/-- ensure_running (:210-215) -/
def ensureRunning (o : V) : L V := do let v ← me o "_ensure_running_and_write" [] []; return v
def EnsureRunningAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_ensure_running_and_write" [] [] w s y fun v s => y = (.ok v, s)
theorem ensureRunning_iff {o w s y} : EnsureRunningAt o w s y ↔ Gives (ensureRunning o) w s y := by unfold EnsureRunningAt ensureRunning; cz

/-- The try part of _teardown_dead_process (:221-228) -/
def reapDead (o : V) : L V := do match ← tryL (do let p ← rd o "_pid"; if p = V.none then return V.none else do let p ← rd o "_pid"; let _ ← fn "os.waitpid" [p, .int 0] []; return V.none) ["ChildProcessError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def ReapDeadAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z11 : R V => ReadP o "_pid" w s z11 fun p s => (p = V.none → z11 = (.ok V.none, s)) ∧ (¬(p = V.none) → ReadP o "_pid" w s z11 fun p s => On (w.ask "os.waitpid" [p, .int 0] s []) z11 fun _ s => z11 = (.ok V.none, s))) ["ChildProcessError"] y (fun _e s => y = (.ok V.none, s)) fun _v s => y = (.ok V.none, s)
theorem reapDead_iff {o w s y} : ReapDeadAt o w s y ↔ Gives (reapDead o) w s y := by unfold ReapDeadAt reapDead; cz

/-- _teardown_dead_process (:217-234) -/
def teardown (o : V) : L V := do let f ← rd o "_fd"; let _ ← fn "os.close" [f] []; let _ ← reapDead o; let _ ← sets o "_fd" .none; let _ ← sets o "_pid" .none; let _ ← sets o "_exitcode" .none; let _ ← fn "warnings.warn" [(.str (cs "resource_tracker: process died unexpectedly, relaunching.  Some resources might leak."))] []; return V.none
def TeardownAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fd" w s y fun f s => On (w.ask "os.close" [f] s []) y fun _ s => Behind (ReapDeadAt o w s) y fun _ s => Put o "_fd" .none w s y fun s => Put o "_pid" .none w s y fun s => Put o "_exitcode" .none w s y fun s => On (w.ask "warnings.warn" [(.str (cs "resource_tracker: process died unexpectedly, relaunching.  Some resources might leak."))] s []) y fun _ s => y = (.ok V.none, s)
theorem teardown_iff {o w s y} : TeardownAt o w s y ↔ Gives (teardown o) w s y := by unfold TeardownAt teardown; repeat' (first | cz1 | exact reapDead_iff | refine behind_iff (fun _ => reapDead_iff) fun _ _ => ?_)

/-- The process, and the signal mask k put back behind it when there is one (:263-266) -/
def spawnUnder (k exe args fds : V) : L V := do match ← tryL (do let p ← fn "util.spawnv_passfds" [exe, args, fds] []; return p) ["BaseException"] with | .inl e => (if k = V.none then fail (e) else do let _ ← fn "signal.pthread_sigmask" [cls "signal.SIG_SETMASK", k] (handling e); fail (e)) | .inr p => (if k = V.none then return p else do let _ ← fn "signal.pthread_sigmask" [cls "signal.SIG_SETMASK", k] []; return p)
def SpawnUnderAt (k exe args fds : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z12 : R V => On (w.ask "util.spawnv_passfds" [exe, args, fds] s []) z12 fun p s => z12 = (.ok p, s)) ["BaseException"] y (fun e s => (k = V.none → y = (.error (e), s)) ∧ (¬(k = V.none) → On (w.ask "signal.pthread_sigmask" [cls "signal.SIG_SETMASK", k] s (handling e)) y fun _ s => y = (.error (e), s))) fun p s => (k = V.none → y = (.ok p, s)) ∧ (¬(k = V.none) → On (w.ask "signal.pthread_sigmask" [cls "signal.SIG_SETMASK", k] s []) y fun _ s => y = (.ok p, s))
theorem spawnUnder_iff {k exe args fds w s y} : SpawnUnderAt k exe args fds w s y ↔ Gives (spawnUnder k exe args fds) w s y := by unfold SpawnUnderAt spawnUnder; cz

/-- What _launch does between os.pipe() and the end of the inner try (:244-266): the process -/
def launchIt (have_ : Bool) (r : V) (fds : List V) : L V := do let exe ← fn "spawn.get_executable" [] []; let g ← fn "util._args_from_interpreter_flags" [] []; let l ← spreadH g; let t ← lift (fmtA r); let args := V.list (exe :: (l ++ [st "-c", .str (cs "from multiprocessing.resource_tracker import main;main(" ++ (t ++ cs ")"))])); if have_ = true then do let k ← fn "signal.pthread_sigmask" [cls "signal.SIG_BLOCK", V.list [cls "signal.SIGINT", cls "signal.SIGTERM"]] []; spawnUnder k exe args (V.list (fds ++ [r])) else spawnUnder .none exe args (V.list (fds ++ [r]))
def LaunchItAt (have_ : Bool) (r : V) (fds : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "spawn.get_executable" [] s []) y fun exe s => On (w.ask "util._args_from_interpreter_flags" [] s []) y fun g s => Behind (SpreadHAt g w s) y fun l s => FmtA r w s y fun t s => let args := V.list (exe :: (l ++ [st "-c", .str (cs "from multiprocessing.resource_tracker import main;main(" ++ (t ++ cs ")"))])); (have_ = true → On (w.ask "signal.pthread_sigmask" [cls "signal.SIG_BLOCK", V.list [cls "signal.SIGINT", cls "signal.SIGTERM"]] s []) y fun k s => SpawnUnderAt k exe args (V.list (fds ++ [r])) w s y) ∧ (¬(have_ = true) → SpawnUnderAt .none exe args (V.list (fds ++ [r])) w s y)
theorem launchIt_iff {have_ r fds w s y} : LaunchItAt have_ r fds w s y ↔ Gives (launchIt have_ r fds) w s y := by unfold LaunchItAt launchIt; repeat' (first | cz1 | exact spreadH_iff | exact spawnUnder_iff | refine behind_iff (fun _ => spreadH_iff) fun _ _ => ?_ | refine behind_iff (fun _ => spawnUnder_iff) fun _ _ => ?_)

/-- The descriptor of sys.stderr when it has one (:237-241) -/
def stderrFd (_ : Unit) : L (List V) := do match ← tryL (do let e ← rd sysV "stderr"; let n ← me e "fileno" [] []; return [n]) ["Exception"] with | .inl _e => (return ([] : List V)) | .inr l => (return l)
def StderrFdAt (_ : Unit) (w : World) (s : S) (y : R (List V)) : Prop := Caught (fun z14 : R (List V) => ReadP sysV "stderr" w s z14 fun e s => MethK e "fileno" [] [] w s z14 fun n s => z14 = (.ok [n], s)) ["Exception"] y (fun _e s => y = (.ok ([] : List V), s)) fun l s => y = (.ok l, s)
theorem stderrFd_iff { w s y} : StderrFdAt () w s y ↔ Gives (stderrFd ()) w s y := by unfold StderrFdAt stderrFd; cz

/-- _launch (:236-274); a is _HAVE_SIGMASK and self. -/
def launch (a : Bool × V) : L V := do let f ← stderrFd (); let p ← fn "os.pipe" [] []; let q ← unpackL 2 p; let r := q.getD 0 .none; let wr := q.getD 1 .none; do match ← tryL (do match ← tryL (launchIt a.1 r f) ["BaseException"] with | .inl e => (do let _ ← fn "os.close" [wr] (handling e); fail (e)) | .inr p => (do let _ ← sets a.2 "_fd" wr; let _ ← sets a.2 "_pid" p; return V.none)) ["BaseException"] with | .inl e => (do let _ ← fn "os.close" [r] (handling e); fail (e)) | .inr _v => (do let _ ← fn "os.close" [r] []; return V.none)
def LaunchAt (a : Bool × V) (w : World) (s : S) (y : R V) : Prop := Behind (StderrFdAt () w s) y fun f s => On (w.ask "os.pipe" [] s []) y fun p s => Unpacks 2 p w s y fun q s => let r := q.getD 0 .none; let wr := q.getD 1 .none; Caught (fun z16 : R V => Caught (fun z15 : R V => LaunchItAt a.1 r f w s z15) ["BaseException"] z16 (fun e s => On (w.ask "os.close" [wr] s (handling e)) z16 fun _ s => z16 = (.error (e), s)) fun p s => Put a.2 "_fd" wr w s z16 fun s => Put a.2 "_pid" p w s z16 fun s => z16 = (.ok V.none, s)) ["BaseException"] y (fun e s => On (w.ask "os.close" [r] s (handling e)) y fun _ s => y = (.error (e), s)) fun _v s => On (w.ask "os.close" [r] s []) y fun _ s => y = (.ok V.none, s)
theorem launch_iff {a w s y} : LaunchAt a w s y ↔ Gives (launch a) w s y := by unfold LaunchAt launch; refine behind_iff (fun _ => stderrFd_iff) fun _ _ => ?_; cz; exact launchIt_iff

/-- _make_probe_message (:276-287) -/
def probe (o : V) : L V := do let b ← rd o "_use_simple_format"; do if (← is b) = true then return (bytesV (cs "PROBE:0:noop\n")) else return (bytesV (cs "{\"cmd\":\"PROBE\",\"rtype\":\"noop\"}\n"))
def ProbeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_use_simple_format" w s y fun b s => Truth b w s y fun b17 s => (b17 = true → y = (.ok (bytesV (cs "PROBE:0:noop\n")), s)) ∧ (¬b17 = true → y = (.ok (bytesV (cs "{\"cmd\":\"PROBE\",\"rtype\":\"noop\"}\n")), s))
theorem probe_iff {o w s y} : ProbeAt o w s y ↔ Gives (probe o) w s y := by unfold ProbeAt probe; cz

/-- The first write to a tracker that was started before (:299-307) -/
def sendProbe (o m : V) : L V := do if m = V.none then do let m ← me o "_make_probe_message" [] []; do match ← tryL (do let _ ← me o "_write" [m] []; return V.none) ["OSError"] with | .inl e => (do let _ ← me o "_teardown_dead_process" [] (handling e); let _ ← me o "_launch" [] (handling e); return V.none) | .inr _v => (return V.none) else do match ← tryL (do let _ ← me o "_write" [m] []; return V.none) ["OSError"] with | .inl e => (do let _ ← me o "_teardown_dead_process" [] (handling e); let _ ← me o "_launch" [] (handling e); return V.none) | .inr _v => (return V.none)
def SendProbeAt (o m : V) (w : World) (s : S) (y : R V) : Prop := (m = V.none → MethK o "_make_probe_message" [] [] w s y fun m s => Caught (fun z19 : R V => MethK o "_write" [m] [] w s z19 fun _ s => z19 = (.ok V.none, s)) ["OSError"] y (fun e s => MethK o "_teardown_dead_process" [] (handling e) w s y fun _ s => MethK o "_launch" [] (handling e) w s y fun _ s => y = (.ok V.none, s)) fun _v s => y = (.ok V.none, s)) ∧ (¬(m = V.none) → Caught (fun z20 : R V => MethK o "_write" [m] [] w s z20 fun _ s => z20 = (.ok V.none, s)) ["OSError"] y (fun e s => MethK o "_teardown_dead_process" [] (handling e) w s y fun _ s => MethK o "_launch" [] (handling e) w s y fun _ s => y = (.ok V.none, s)) fun _v s => y = (.ok V.none, s))
theorem sendProbe_iff {o m w s y} : SendProbeAt o m w s y ↔ Gives (sendProbe o m) w s y := by unfold SendProbeAt sendProbe; cz

/-- One turn of the loop over the messages that came in between (:313-318) -/
def popTurn (o : V) (_ : Unit) : L (Unit ⊕ Unit) := do match ← tryL (do let d ← rd o "_reentrant_messages"; let m ← me d "popleft" [] []; return m) ["IndexError"] with | .inl _e => (return (.inr ())) | .inr m => (do let _ ← me o "_write" [m] []; return (.inl ()))
def PopTurnAt (o : V) (_ : Unit) (w : World) (s : S) (y : R (Unit ⊕ Unit)) : Prop := Caught (fun z21 : R V => ReadP o "_reentrant_messages" w s z21 fun d s => MethK d "popleft" [] [] w s z21 fun m s => z21 = (.ok m, s)) ["IndexError"] y (fun _e s => y = (.ok (.inr ()), s)) fun m s => MethK o "_write" [m] [] w s y fun _ s => y = (.ok (.inl ()), s)
theorem popTurn_iff {o w s y} : PopTurnAt o () w s y ↔ Gives (popTurn o ()) w s y := by unfold PopTurnAt popTurn; cz

/-- What is behind the with statement: nothing when the block gave an answer. -/
def ensureEnd (o : V) : V ⊕ V → L V
  | .inl v => return v
  | .inr m => do let _ ← loop (popTurn o) (); if m = V.none then return V.none else do let _ ← me o "_write" [m]; return V.none
def EnsureEndAt (o : V) (q : V ⊕ V) (w : World) (s : S) (y : R V) : Prop := (∀ v, q = .inl v → y = (.ok v, s)) ∧ ∀ m, q = .inr m → Behind (Runs (fun u s r => PopTurnAt o u w s r) () s) y fun _ s => (m = V.none → y = (.ok V.none, s)) ∧ (¬m = V.none → MethK o "_write" [m] [] w s y fun _ s => y = (.ok V.none, s))
theorem ensureEnd_iff {o q w s y} : EnsureEndAt o q w s y ↔ Gives (ensureEnd o q) w s y := by
  unfold EnsureEndAt ensureEnd; cases q with
  | inl v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ gives_pure
  | inr m => exact Iff.trans ⟨fun g => g.2 m rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ (behind_iff (fun _ => gives_loop fun _ _ _ => popTurn_iff) fun _ _ => by cz)

/-- _ensure_running_and_write (:289-320); a is self and msg. -/
def ensureWrite (a : V × Option V) : L V := do let m := dflt a.2 .none; let o := a.1; let l ← rd o "_lock"; let q ← withX l (.inr m) (do let l ← rd o "_lock"; let n ← me l "_recursion_count" [] []; let b ← lift (moreI n 1); if b = true then if m = V.none then do let _ ← me o "_reentrant_call_error" [] []; fail (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")) else do let d ← rd o "_reentrant_messages"; let v ← me d "append" [m] []; return (.inl v) else do let f ← rd o "_fd"; if f = V.none then do let _ ← me o "_launch" [] []; return (.inr m) else do let _ ← sendProbe o m; return (.inr V.none)); ensureEnd o q
def EnsureWriteAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → let o := a.1; ReadP o "_lock" w s y fun l s => WithX l (.inr m) (fun s (z22 : R (V ⊕ V)) => ReadP o "_lock" w s z22 fun l s => MethK l "_recursion_count" [] [] w s z22 fun n s => MoreI n 1 w s z22 fun b s => (b = true → (m = V.none → MethK o "_reentrant_call_error" [] [] w s z22 fun _ s => z22 = (.error (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")), s)) ∧ (¬(m = V.none) → ReadP o "_reentrant_messages" w s z22 fun d s => MethK d "append" [m] [] w s z22 fun v s => z22 = (.ok (.inl v), s))) ∧ (¬(b = true) → ReadP o "_fd" w s z22 fun f s => (f = V.none → MethK o "_launch" [] [] w s z22 fun _ s => z22 = (.ok (.inr m), s)) ∧ (¬(f = V.none) → Behind (SendProbeAt o m w s) z22 fun _ s => z22 = (.ok (.inr V.none), s)))) w s y fun q s => EnsureEndAt o q w s y
theorem ensureWrite_iff {a w s y} : EnsureWriteAt a w s y ↔ Gives (ensureWrite a) w s y := by unfold EnsureWriteAt ensureWrite; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact sendProbe_iff | exact ensureEnd_iff | refine behind_iff (fun _ => sendProbe_iff) fun _ _ => ?_ | refine behind_iff (fun _ => ensureEnd_iff) fun _ _ => ?_)

/-- _check_alive (:322-331) -/
def checkAlive (o : V) : L V := do match ← tryL (do let f ← rd o "_fd"; let m ← me o "_make_probe_message" [] []; let _ ← fn "os.write" [f, m] []; return V.none) ["OSError"] with | .inl _e => (return (V.bool false)) | .inr _v => (return (V.bool true))
def CheckAliveAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z23 : R V => ReadP o "_fd" w s z23 fun f s => MethK o "_make_probe_message" [] [] w s z23 fun m s => On (w.ask "os.write" [f, m] s []) z23 fun _ s => z23 = (.ok V.none, s)) ["OSError"] y (fun _e s => y = (.ok (V.bool false), s)) fun _v s => y = (.ok (V.bool true), s)
theorem checkAlive_iff {o w s y} : CheckAliveAt o w s y ↔ Gives (checkAlive o) w s y := by unfold CheckAliveAt checkAlive; cz

/-- register (:333-335); a is self, name and rtype. -/
def register (a : V × V × V) : L V := do let _ ← me a.1 "_send" [(.str (cs "REGISTER")), a.2.1, a.2.2] []; return V.none
def RegisterAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_send" [(.str (cs "REGISTER")), a.2.1, a.2.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem register_iff {a w s y} : RegisterAt a w s y ↔ Gives (register a) w s y := by unfold RegisterAt register; cz

/-- unregister (:337-339) -/
def unregister (a : V × V × V) : L V := do let _ ← me a.1 "_send" [(.str (cs "UNREGISTER")), a.2.1, a.2.2] []; return V.none
def UnregisterAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_send" [(.str (cs "UNREGISTER")), a.2.1, a.2.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem unregister_iff {a w s y} : UnregisterAt a w s y ↔ Gives (unregister a) w s y := by unfold UnregisterAt unregister; cz

/-- _write (:341-343); a is self and msg. -/
def writeP (a : V × V) : L V := do let f ← rd a.1 "_fd"; let n ← fn "os.write" [f, a.2] []; let k ← lift (lenZ a.2); let b ← lift (eqM n (.int k)); do if (← is b) = true then return V.none else do let t ← lift (repA n); let k ← lift (lenZ a.2); let u ← lift (repA (.int k)); fail (builtinX "AssertionError" [] (cs "nbytes=" ++ (t ++ (cs " != len(msg)=" ++ (u)))))
def WritePAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_fd" w s y fun f s => On (w.ask "os.write" [f, a.2] s []) y fun n s => LenZ a.2 w s y fun k s => Compared n (.int k) w s y fun b s => Truth b w s y fun b24 s => (b24 = true → y = (.ok V.none, s)) ∧ (¬b24 = true → RepW w y .whole n s fun t s => LenZ a.2 w s y fun k s => RepW w y .whole (.int k) s fun u s => y = (.error (builtinX "AssertionError" [] (cs "nbytes=" ++ (t ++ (cs " != len(msg)=" ++ (u))))), s))
theorem writeP_iff {a w s y} : WritePAt a w s y ↔ Gives (writeP a) w s y := by unfold WritePAt writeP; cz

def noEncodeX (n : V) : X := builtinX "AttributeError" [] (cs "'" ++ (kindName n ++ cs "' object has no attribute 'encode'"))
/-- `name.encode('utf-8', 'surrogateescape')`: of a text; another value has no such method, and an object is asked for it. -/
def nameM (n : V) : L T := match n with
  | .str t => lift (out (escapes t))
  | n => if isObj n = true then do let _ ← me n "encode" [st "utf-8", st "surrogateescape"]; fail badShape else fail (noEncodeX n)
def NameAt (n : V) (w : World) (s : S) (y : R T) : Prop := (∀ t, n = .str t → ∀ x, Escapes t x → y = (x, s)) ∧ ((∀ t, n ≠ .str t) → (isObj n = true → MethK n "encode" [.str (cs "utf-8"), .str (cs "surrogateescape")] [] w s y fun _ s => y = (.error badShape, s)) ∧
  (¬isObj n = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName n ++ cs "' object has no attribute 'encode'"))), s)))
theorem name_iff {n w s y} : NameAt n w s y ↔ Gives (nameM n) w s y := by
  have big : ∀ n : V, (∀ t, n ≠ .str t) → (nameM n = if isObj n = true then do let _ ← me n "encode" [st "utf-8", st "surrogateescape"]; fail badShape else fail (noEncodeX n)) → (NameAt n w s y ↔ Gives (nameM n) w s y) := by
    intro n h e; unfold NameAt; rw [e]; exact Iff.trans ⟨fun g => g.2 h, fun g => ⟨fun t q => absurd q (h t), fun _ => g⟩⟩ (by cz; exact gives_raise)
  cases n with
  | str t => unfold NameAt nameM; refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun q => absurd rfl (q t)⟩⟩ ?_; rw [one_iff fun _ => escapes_iff]; exact gives_lift (m := out (escapes t))
  | _ => exact big _ nofun rfl

/-- The simple format (:347-353): `cmd:name:rtype` and a line end -/
def sendSimple (a : V × V × V × V) : L V := do let c ← lift (fmtA a.2.1); let n ← lift (fmtA a.2.2.1); let r ← lift (fmtA a.2.2.2); let m ← lift (out (Sl.encodeBy "ascii" "ordinal not in range(128)" (· < 128) id (c ++ (58 :: (n ++ (58 :: (r ++ [10]))))))); if 512 < m.length then fail (builtinX "ValueError" [] (cs "msg too long")) else do let _ ← me a.1 "_ensure_running_and_write" [bytesV m] []; return V.none
def SendSimpleAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := FmtA a.2.1 w s y fun c s => FmtA a.2.2.1 w s y fun n s => FmtA a.2.2.2 w s y fun r s => Out (Sl.EncodeBy "ascii" "ordinal not in range(128)" (· < 128) id (c ++ (58 :: (n ++ (58 :: (r ++ [10])))))) s y fun m s => (512 < m.length → y = (.error (builtinX "ValueError" [] (cs "msg too long")), s)) ∧ (¬(512 < m.length) → MethK a.1 "_ensure_running_and_write" [bytesV m] [] w s y fun _ s => y = (.ok V.none, s))
theorem sendSimple_iff {a w s y} : SendSimpleAt a w s y ↔ Gives (sendSimple a) w s y := by unfold SendSimpleAt sendSimple; cz

/-- The JSON format (:364-376) -/
def sendJson (a : V × V × V × V) : L V := do let b ← nameM a.2.2.1; if 255 < b.length then fail (builtinX "ValueError" [] (cs "shared memory name too long (max 255 bytes)")) else do let c ← lift (jsonA a.2.1); let r ← lift (jsonA a.2.2.2); let m := (cs "{\"cmd\":" ++ (c ++ (cs ",\"rtype\":" ++ (r ++ (cs ",\"base64_name\":\"" ++ (b64u b ++ cs "\"}\n")))))); if 512 < m.length then fail (builtinX "AssertionError" [] (cs "internal error: message too long (" ++ (Bd.num m.length ++ (cs " bytes)")))) else do let _ ← me a.1 "_ensure_running_and_write" [bytesV m] []; return V.none
def SendJsonAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (NameAt a.2.2.1 w s) y fun b s => (255 < b.length → y = (.error (builtinX "ValueError" [] (cs "shared memory name too long (max 255 bytes)")), s)) ∧ (¬(255 < b.length) → JsonA a.2.1 w s y fun c s => JsonA a.2.2.2 w s y fun r s => let m := (cs "{\"cmd\":" ++ (c ++ (cs ",\"rtype\":" ++ (r ++ (cs ",\"base64_name\":\"" ++ (b64u b ++ cs "\"}\n")))))); (512 < m.length → y = (.error (builtinX "AssertionError" [] (cs "internal error: message too long (" ++ (Bd.num m.length ++ (cs " bytes)")))), s)) ∧ (¬(512 < m.length) → MethK a.1 "_ensure_running_and_write" [bytesV m] [] w s y fun _ s => y = (.ok V.none, s)))
theorem sendJson_iff {a w s y} : SendJsonAt a w s y ↔ Gives (sendJson a) w s y := by unfold SendJsonAt sendJson; repeat' (first | cz1 | exact name_iff | refine behind_iff (fun _ => name_iff) fun _ _ => ?_)

/-- _send (:345-376); a is self, cmd, name and rtype. -/
def sendP (a : V × V × V × V) : L V := do let b ← rd a.1 "_use_simple_format"; do if (← is b) = true then if (rawIn a.2.2.1).isSome = true then fail (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'str'")) else if (fltOf a.2.2.1).isSome = true then fail (builtinX "TypeError" [] (cs "argument of type 'float' is not a container or iterable")) else do let i ← lift (inN (.str [10]) a.2.2.1); if i = true then sendJson a else sendSimple a else sendJson a
def SendPAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_use_simple_format" w s y fun b s => Truth b w s y fun b25 s => (b25 = true → ((rawIn a.2.2.1).isSome = true → y = (.error (builtinX "TypeError" [] (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬((rawIn a.2.2.1).isSome = true) → ((fltOf a.2.2.1).isSome = true → y = (.error (builtinX "TypeError" [] (cs "argument of type 'float' is not a container or iterable")), s)) ∧ (¬((fltOf a.2.2.1).isSome = true) → InN (.str [10]) a.2.2.1 w s y fun i s => (i = true → SendJsonAt a w s y) ∧ (¬(i = true) → SendSimpleAt a w s y)))) ∧ (¬b25 = true → SendJsonAt a w s y)
theorem sendP_iff {a w s y} : SendPAt a w s y ↔ Gives (sendP a) w s y := by unfold SendPAt sendP; repeat' (first | cz1 | exact sendJson_iff | exact sendSimple_iff | refine behind_iff (fun _ => sendJson_iff) fun _ _ => ?_ | refine behind_iff (fun _ => sendSimple_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rs
