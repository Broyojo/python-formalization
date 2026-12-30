import PyLean.TextLibs.Sy.Sem

/-! Lib/multiprocessing/synchronize.py, CPython 3.15.2: Condition, Event and Barrier (:224-411), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Condition (:224-329) -/
/-- The members of an iterator i for m names, of which those in l are there: one after the other, and then the end, which must come. -/
def takeS (m : Nat) (i : V) : Nat → List V → M (List V)
  | 0, l => tryX (do let _ ← call "next" [i]; return none) ["StopIteration"] (fun _ => return some l) >>= fun o => match o with | some l => return l | none => raise (builtinX "ValueError" [] (cs "too many values to unpack (expected " ++ (Bd.num m ++ cs ")")))
  | k + 1, l => tryX (do return some (← call "next" [i])) ["StopIteration"] (fun _ => return none) >>= fun o => match o with
    | some x => takeS m i k (l ++ [x]) | none => raise (builtinX "ValueError" [] (cs "not enough values to unpack (expected " ++ (Bd.num m ++ (cs ", got " ++ (Bd.num l.length ++ cs ")")))))
def TakeS {β : Type} (m : Nat) (i : V) (w : World) (y : R β) (K : List V → S → Prop) : Nat → List V → S → Prop
  | 0, l, s => Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => K l s) fun _ s => y = (.error (builtinX "ValueError" [] (cs "too many values to unpack (expected " ++ (Bd.num m ++ cs ")"))), s)
  | k + 1, l, s => Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => y = (.error (builtinX "ValueError" [] (cs "not enough values to unpack (expected " ++ (Bd.num m ++ (cs ", got " ++ (Bd.num l.length ++ cs ")"))))), s)) fun x s => TakeS m i w y K k (l ++ [x]) s
theorem takeS_iff {β : Type} {m i w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {n l s}, TakeS m i w y K n l s ↔ y = Then (takeS m i n l w s) k
  | 0, l, s => by
    unfold TakeS takeS; rw [bind_run, then_then, try_run, then_else, bind_run]
    exact (or_iff (fun _ s => h l s) fun _ _ => Iff.rfl).trans (by show _ ↔ y = Else (Then (w.ask "next" [i] s) _) _ _ _; rcases w.ask "next" [i] s with ⟨_ | _, _⟩ <;> exact Iff.rfl)
  | n + 1, l, s => by
    unfold TakeS takeS; rw [bind_run, then_then, try_run, then_else, bind_run]
    refine (or_iff (fun _ _ => Iff.rfl) fun x s => takeS_iff h (n := n) (l := l ++ [x]) (s := s)).trans (by show _ ↔ y = Else (Then (w.ask "next" [i] s) _) _ _ _; rcases w.ask "next" [i] s with ⟨_ | _, _⟩ <;> exact Iff.rfl)
/-- `a, b, ... = v` for m names: an object is asked for its members one after the other. -/
def unpackS (m : Nat) (v : V) : M (List V) := if isObj v = true then do let i ← call "iter" [v]; takeS m i m [] else unpackZ m v
def UnpackS {β : Type} (m : Nat) (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (isObj v = true → On (w.ask "iter" [v] s) y fun i s => TakeS m i w y K m [] s) ∧ (¬isObj v = true → UnpackZ m v w s y K)
theorem unpackS_iff {β : Type} {m v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : UnpackS m v w s y K ↔ y = Then (unpackS m v w s) k := by
  unfold UnpackS unpackS; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff (on_iff fun _ _ => takeS_iff h) (unpackZ_iff h)
/-- `self.n = c.Semaphore(0)` -/
def newSem (o c : V) (n : String) : L V := do let v ← me c "Semaphore" [.int 0]; let _ ← sets o n v; return .none
def NewSem (o c : V) (n : String) (w : World) (s : S) (y : R V) : Prop := MethK c "Semaphore" [.int 0] [] w s y fun v s => Put o n v w s y fun s => y = (.ok .none, s)
theorem newSem_iff {o c n w s y} : NewSem o c n w s y ↔ Gives (newSem o c n) w s y := by unfold NewSem newSem; ck
/-- l is the lock. -/
def condWith (o l c : V) : L V := do
  let _ ← sets o "_lock" l; let _ ← newSem o c "_sleeping_count"; let _ ← newSem o c "_woken_count"; let _ ← newSem o c "_wait_semaphore"; let _ ← me o "_make_methods"; return .none
def CondWith (o l c : V) (w : World) (s : S) (y : R V) : Prop := Put o "_lock" l w s y fun s => Behind (NewSem o c "_sleeping_count" w s) y fun _ s => Behind (NewSem o c "_woken_count" w s) y fun _ s => Behind (NewSem o c "_wait_semaphore" w s) y fun _ s =>
  MethK o "_make_methods" [] [] w s y fun _ s => y = (.ok .none, s)
theorem condWith_iff {o l c w s y} : CondWith o l c w s y ↔ Gives (condWith o l c) w s y := by
  unfold CondWith condWith; ck; exact behind_iff (fun _ => newSem_iff) fun _ _ => behind_iff (fun _ => newSem_iff) fun _ _ => behind_iff (fun _ => newSem_iff) fun _ _ => by ck
/-- a is self, lock and ctx. -/
def condInit (a : V × Option V × V) : L V := do if (← is (dflt a.2.1 .none)) = true then condWith a.1 (dflt a.2.1 .none) a.2.2 else do let l ← me a.2.2 "RLock"; condWith a.1 l a.2.2
def CondInitAt (a : V × Option V × V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2.1 .none l → Truth l w s y fun b s => (b = true → CondWith a.1 l a.2.2 w s y) ∧ (¬b = true → MethK a.2.2 "RLock" [] [] w s y fun l s => CondWith a.1 l a.2.2 w s y)
theorem condInit_iff {a w s y} : CondInitAt a w s y ↔ Gives (condInit a) w s y := by unfold CondInitAt condInit; rw [one_iff fun _ => arg_iff]; ck <;> exact condWith_iff
def condState (o : V) : L V := do
  let _ ← fn "context.assert_spawning" [o]; let a ← rd o "_lock"; let b ← rd o "_sleeping_count"; let c ← rd o "_woken_count"; let d ← rd o "_wait_semaphore"; return V.list [a, b, c, d]
def CondStateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.assert_spawning" [o] s) y fun _ s => ReadP o "_lock" w s y fun a s => ReadP o "_sleeping_count" w s y fun b s => ReadP o "_woken_count" w s y fun c s =>
  ReadP o "_wait_semaphore" w s y fun d s => y = (.ok (V.list [a, b, c, d]), s)
theorem condState_iff {o w s y} : CondStateAt o w s y ↔ Gives (condState o) w s y := by unfold CondStateAt condState; ck
/-- a is self and state. -/
def condBack (a : V × V) : L V := do
  let l ← lift (unpackS 4 a.2); let _ ← sets a.1 "_lock" (nthV l 0); let _ ← sets a.1 "_sleeping_count" (nthV l 1); let _ ← sets a.1 "_woken_count" (nthV l 2); let _ ← sets a.1 "_wait_semaphore" (nthV l 3); let _ ← me a.1 "_make_methods"; return .none
def CondBackAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackS 4 a.2 w s y fun l s => Put a.1 "_lock" (nthV l 0) w s y fun s => Put a.1 "_sleeping_count" (nthV l 1) w s y fun s => Put a.1 "_woken_count" (nthV l 2) w s y fun s =>
  Put a.1 "_wait_semaphore" (nthV l 3) w s y fun s => MethK a.1 "_make_methods" [] [] w s y fun _ s => y = (.ok .none, s)
theorem condBack_iff {a w s y} : CondBackAt a w s y ↔ Gives (condBack a) w s y := by unfold CondBackAt condBack; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => by ck
def waiters (o : V) : L V := do
  match ← tryL (do let a ← me (← rd o "_sleeping_count") "get_value"; let b ← me (← rd o "_woken_count") "get_value"; let v ← lift (subM a b); return v) ["Exception"] with | .inl _ => return .str (cs "unknown") | .inr v => return v
def Waiters (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_sleeping_count" w s r fun a s => MethK a "get_value" [] [] w s r fun a s => ReadP o "_woken_count" w s r fun b s => MethK b "get_value" [] [] w s r fun b s =>
  SubAt a b w s r fun v s => r = (.ok v, s)) ["Exception"] y (fun _ s => y = (.ok (.str (cs "unknown")), s)) fun v s => y = (.ok v, s)
theorem waiters_iff {o w s y} : Waiters o w s y ↔ Gives (waiters o) w s y := by unfold Waiters waiters; ck; exact last_iff (subAt_iff fun _ _ => Iff.rfl)
def condRepr (o : V) : L V := do
  let v ← waiters o; let c ← rd (← rd o "__class__") "__name__"; let t ← lift (strA c); let l ← rd o "_lock"; let u ← lift (strA l); let x ← lift (strA v); return .str (cs "<" ++ (t ++ (cs "(" ++ (u ++ (cs ", " ++ (x ++ cs ")>"))))))
def CondReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (Waiters o w s) y fun v s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => StrA c w s y fun t s => ReadP o "_lock" w s y fun l s => StrA l w s y fun u s => StrA v w s y fun x s =>
  y = (.ok (.str (cs "<" ++ (t ++ (cs "(" ++ (u ++ (cs ", " ++ (x ++ cs ")>"))))))), s)
theorem condRepr_iff {o w s y} : CondReprAt o w s y ↔ Gives (condRepr o) w s y := behind_iff (fun _ => waiters_iff) fun _ _ => by ck
/-- `self.n.m()`, k times; h says which exception is handled at the time. -/
def times (o : V) (n m : String) (h : Names) : Nat → L V | 0 => return .none | k + 1 => do let _ ← me (← rd o n) m [] h; times o n m h k
def Times (o : V) (n m : String) (h : Names) (w : World) (y : R V) : Nat → S → Prop | 0, s => y = (.ok .none, s) | k + 1, s => ReadP o n w s y fun l s => MethK l m [] h w s y fun _ s => Times o n m h w y k s
theorem times_iff {o n m h w y} : ∀ {k s}, Times o n m h w y k s ↔ Gives (times o n m h k) w s y
  | 0, _ => gives_pure
  | _ + 1, _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => times_iff
/-- `assert self._lock._semlock._is_mine(), t` -/
def mustOwn (o : V) (t : String) : L V := do if (← is (← me (← rd (← rd o "_lock") "_semlock") "_is_mine")) = true then return .none else fail (builtinX "AssertionError" [] (cs t))
def MustOwn (o : V) (t : String) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => ReadP l "_semlock" w s y fun l s => MethK l "_is_mine" [] [] w s y fun m s => Truth m w s y fun b s =>
  (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs t)), s))
theorem mustOwn_iff {o t w s y} : MustOwn o t w s y ↔ Gives (mustOwn o t) w s y := by unfold MustOwn mustOwn; ck
/-- The finally clause of wait() -/
def awake (o c : V) (h : Names) : L V := do let _ ← me (← rd o "_woken_count") "release" [] h; let k ← lift (turnsM 0 c); times o "_lock" "acquire" h k
def Awake (o c : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_woken_count" w s y fun l s => MethK l "release" [] h w s y fun _ s => Turns 0 c w s y fun k s => Times o "_lock" "acquire" h w y k s
theorem awake_iff {o c h w s y} : Awake o c h w s y ↔ Gives (awake o c h) w s y := by unfold Awake awake; ck; exact times_iff
/-- The try statement of wait() -/
def sleep (o t c : V) : L V := do
  match ← tryL (do let v ← me (← rd o "_wait_semaphore") "acquire" [.bool true, t]; return v) ["BaseException"] with | .inl e => do let _ ← awake o c (handling e); fail e | .inr v => do let _ ← awake o c []; return v
def Sleep (o t c : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_wait_semaphore" w s r fun l s => MethK l "acquire" [.bool true, t] [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y
  (fun e s => Behind (Awake o c (handling e) w s) y fun _ s => y = (.error e, s)) fun v s => Behind (Awake o c [] w s) y fun _ s => y = (.ok v, s)
theorem sleep_iff {o t c w s y} : Sleep o t c w s y ↔ Gives (sleep o t c) w s y := by unfold Sleep sleep; ck <;> exact behind_iff (fun _ => awake_iff) fun _ _ => by ck
/-- a is self and timeout. -/
def condWait (a : V × Option V) : L V := do
  let _ ← mustOwn a.1 "must acquire() condition before using wait()"; let _ ← me (← rd a.1 "_sleeping_count") "release"; let c ← me (← rd (← rd a.1 "_lock") "_semlock") "_count"; let k ← lift (turnsM 0 c)
  let _ ← times a.1 "_lock" "release" [] k; sleep a.1 (dflt a.2 .none) c
def CondWaitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → Behind (MustOwn a.1 "must acquire() condition before using wait()" w s) y fun _ s => ReadP a.1 "_sleeping_count" w s y fun l s => MethK l "release" [] [] w s y fun _ s =>
  ReadP a.1 "_lock" w s y fun l s => ReadP l "_semlock" w s y fun l s => MethK l "_count" [] [] w s y fun c s => Turns 0 c w s y fun k s => Behind (fun r => Times a.1 "_lock" "release" [] w r k s) y fun _ s => Sleep a.1 t c w s y
theorem condWait_iff {a w s y} : CondWaitAt a w s y ↔ Gives (condWait a) w s y := by
  unfold CondWaitAt condWait; rw [one_iff fun _ => arg_iff]; refine behind_iff (fun _ => mustOwn_iff) fun _ _ => ?_; ck; exact behind_iff (fun _ => times_iff) fun _ _ => sleep_iff
/-- One turn of the loop that takes the sleepers away whose time was over -/
def lateTurn (o : V) (u : Unit) : L (Unit ⊕ V) := do
  if (← is (← me (← rd o "_woken_count") "acquire" [.bool false])) = true then do
    let r ← me (← rd o "_sleeping_count") "acquire" [.bool false]; if (← is r) = true then return .inl u else fail (builtinX "AssertionError" [] (cs "notify: Bug in sleeping_count.acquire- res should not be False"))
  else return .inr .none
def LateTurn (o : V) (w : World) (u : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := ReadP o "_woken_count" w s y fun l s => MethK l "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → ReadP o "_sleeping_count" w s y fun l s => MethK l "acquire" [.bool false] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.inl u), s)) ∧
    (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "notify: Bug in sleeping_count.acquire- res should not be False")), s))) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem lateTurn_iff {o w} (u s y) : LateTurn o w u s y ↔ Gives (lateTurn o u) w s y := by unfold LateTurn lateTurn; ck
/-- One turn of the loop that wakes sleepers up; k is how many so far. -/
def wakeTurn (o n : V) (k : Nat) : L (Nat ⊕ Nat) := do
  if (← lift (below k n)) = true then do
    if (← is (← me (← rd o "_sleeping_count") "acquire" [.bool false])) = true then do let _ ← me (← rd o "_wait_semaphore") "release"; return .inl (k + 1) else return .inr k
  else return .inr k
def WakeTurn (o n : V) (w : World) (k : Nat) (s : S) (y : R (Nat ⊕ Nat)) : Prop := Below k n w s y fun b s => (b = true → ReadP o "_sleeping_count" w s y fun l s => MethK l "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → ReadP o "_wait_semaphore" w s y fun l s => MethK l "release" [] [] w s y fun _ s => y = (.ok (.inl (k + 1)), s)) ∧ (¬b = true → y = (.ok (.inr k), s))) ∧ (¬b = true → y = (.ok (.inr k), s))
theorem wakeTurn_iff {o n w} (k s y) : WakeTurn o n w k s y ↔ Gives (wakeTurn o n k) w s y := by unfold WakeTurn wakeTurn; ck
/-- One turn of `while self._wait_semaphore.acquire(False): pass` -/
def drainTurn (o : V) (u : Unit) : L (Unit ⊕ V) := do if (← is (← me (← rd o "_wait_semaphore") "acquire" [.bool false])) = true then return .inl u else return .inr .none
def DrainTurn (o : V) (w : World) (u : Unit) (s : S) (y : R (Unit ⊕ V)) : Prop := ReadP o "_wait_semaphore" w s y fun l s => MethK l "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s => (b = true → y = (.ok (.inl u), s)) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem drainTurn_iff {o w} (u s y) : DrainTurn o w u s y ↔ Gives (drainTurn o u) w s y := by unfold DrainTurn drainTurn; ck
/-- What follows the first assert statement of notify() -/
def notifyIn (o n : V) : L V := do
  if (← is (← me (← rd o "_wait_semaphore") "acquire" [.bool false])) = true then fail (builtinX "AssertionError" [] (cs "notify: Should not have been able to acquire _wait_semaphore")) else do
    let _ ← loop (lateTurn o) (); let k ← loop (wakeTurn o n) 0
    if k = 0 then return .none else do let _ ← times o "_woken_count" "acquire" [] k; loop (drainTurn o) ()
def NotifyIn (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_wait_semaphore" w s y fun l s => MethK l "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → y = (.error (builtinX "AssertionError" [] (cs "notify: Should not have been able to acquire _wait_semaphore")), s)) ∧ (¬b = true → Behind (Runs (LateTurn o w) () s) y fun _ s => Behind (Runs (WakeTurn o n w) 0 s) y fun k s =>
    (k = 0 → y = (.ok .none, s)) ∧ (¬k = 0 → Behind (fun r => Times o "_woken_count" "acquire" [] w r k s) y fun _ s => Runs (DrainTurn o w) () s y))
theorem notifyIn_iff {o n w s y} : NotifyIn o n w s y ↔ Gives (notifyIn o n) w s y := by
  unfold NotifyIn notifyIn; ck
  exact behind_iff (fun _ => gives_loop lateTurn_iff) fun _ _ => behind_iff (fun _ => gives_loop wakeTurn_iff) fun _ _ => gives_if gives_pure (behind_iff (fun _ => times_iff) fun _ _ => gives_loop drainTurn_iff)
/-- a is self and n. -/
def condNotify (a : V × Option V) : L V := do let _ ← mustOwn a.1 "lock is not owned"; notifyIn a.1 (dflt a.2 (.int 1))
def CondNotifyAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int 1) n → Behind (MustOwn a.1 "lock is not owned" w s) y fun _ s => NotifyIn a.1 n w s y
theorem condNotify_iff {a w s y} : CondNotifyAt a w s y ↔ Gives (condNotify a) w s y := by unfold CondNotifyAt condNotify; rw [one_iff fun _ => arg_iff]; exact behind_iff (fun _ => mustOwn_iff) fun _ _ => notifyIn_iff
def notifyAll (o : V) : L V := do let f ← rd o "notify"; let m ← rd (cls "sys") "maxsize"; let _ ← app f [] [(cs "n", m)]; return .none
def NotifyAllAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "notify" w s y fun f s => ReadP (.meth (cs "sys")) "maxsize" w s y fun m s => Called f [] [(cs "n", m)] w s y fun _ s => y = (.ok .none, s)
theorem notifyAll_iff {o w s y} : NotifyAllAt o w s y ↔ Gives (notifyAll o) w s y := by unfold NotifyAllAt notifyAll; ck
/-- `self.wait(t)` and `result = predicate()` -/
def waitAsk (o p t : V) : L (V ⊕ V) := do let _ ← me o "wait" [t]; let r ← app p; return .inl r
def WaitAsk (o p t : V) (w : World) (s : S) (y : R (V ⊕ V)) : Prop := MethK o "wait" [t] [] w s y fun _ s => Called p [] [] w s y fun r s => y = (.ok (.inl r), s)
theorem waitAsk_iff {o p t w s y} : WaitAsk o p t w s y ↔ Gives (waitAsk o p t) w s y := by unfold WaitAsk waitAsk; ck
def unboundX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'waittime' where it is not associated with a value")
/-- One turn of the loop of wait_for(): r is result, d is endtime; free says that timeout was None, so that waittime has a value when endtime is None. -/
def forTurnC (o p d : V) (free : Bool) (r : V) : L (V ⊕ V) := do
  if (← is r) = true then return .inr r else do
    if d = .none then do if free = true then waitAsk o p .none else do let _ ← rd o "wait"; fail unboundX
    else do let n ← fn "time.monotonic"; let t ← lift (subM d n); if (← lift (leZero t)) = true then return .inr r else waitAsk o p t
def ForTurnC (o p d : V) (free : Bool) (w : World) (r : V) (s : S) (y : R (V ⊕ V)) : Prop := Truth r w s y fun b s => (b = true → y = (.ok (.inr r), s)) ∧ (¬b = true →
  (d = .none → (free = true → WaitAsk o p .none w s y) ∧ (¬free = true → ReadP o "wait" w s y fun _ s => y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'waittime' where it is not associated with a value")), s))) ∧
  (¬d = .none → On (w.ask "time.monotonic" [] s) y fun n s => SubAt d n w s y fun t s => LeZero t w s y fun b s => (b = true → y = (.ok (.inr r), s)) ∧ (¬b = true → WaitAsk o p t w s y)))
theorem forTurnC_iff {o p d free w} (r s y) : ForTurnC o p d free w r s y ↔ Gives (forTurnC o p d free r) w s y := by unfold ForTurnC forTurnC; ck <;> exact waitAsk_iff
/-- a is self, predicate and timeout. -/
def waitFor (a : V × V × Option V) : L V := do
  let r ← app a.2.1
  if (← is r) = true then return r else do
    if dflt a.2.2 .none = .none then loop (forTurnC a.1 a.2.1 .none true) r else do let n ← fn "time.monotonic"; let d ← lift (plusM "+" n (dflt a.2.2 .none)); loop (forTurnC a.1 a.2.1 d false) r
def WaitForAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2 .none t → Called a.2.1 [] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok r, s)) ∧ (¬b = true →
  (t = .none → Runs (ForTurnC a.1 a.2.1 .none true w) r s y) ∧ (¬t = .none → On (w.ask "time.monotonic" [] s) y fun n s => PlusAt "+" n t w s y fun d s => Runs (ForTurnC a.1 a.2.1 d false w) r s y))
theorem waitFor_iff {a w s y} : WaitForAt a w s y ↔ Gives (waitFor a) w s y := by unfold WaitForAt waitFor; rw [one_iff fun _ => arg_iff]; ck <;> exact gives_loop forTurnC_iff

/-! ### Event (:335-372) -/
/-- a is self and ctx. -/
def eventInit (a : V × V) : L V := do let f ← rd a.2 "Condition"; let l ← me a.2 "Lock"; let c ← app f [l]; let _ ← sets a.1 "_cond" c; let v ← me a.2 "Semaphore" [.int 0]; let _ ← sets a.1 "_flag" v; return .none
def EventInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2 "Condition" w s y fun f s => MethK a.2 "Lock" [] [] w s y fun l s => Called f [l] [] w s y fun c s => Put a.1 "_cond" c w s y fun s =>
  MethK a.2 "Semaphore" [.int 0] [] w s y fun v s => Put a.1 "_flag" v w s y fun s => y = (.ok .none, s)
theorem eventInit_iff {a w s y} : EventInitAt a w s y ↔ Gives (eventInit a) w s y := by unfold EventInitAt eventInit; ck
/-- `if self._flag.acquire(False): self._flag.release(); return True` and `return False` -/
def flagUp (o : V) : L V := do if (← is (← me (← rd o "_flag") "acquire" [.bool false])) = true then do let _ ← me (← rd o "_flag") "release"; return .bool true else return .bool false
def FlagUp (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_flag" w s y fun f s => MethK f "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → ReadP o "_flag" w s y fun f s => MethK f "release" [] [] w s y fun _ s => y = (.ok (.bool true), s)) ∧ (¬b = true → y = (.ok (.bool false), s))
theorem flagUp_iff {o w s y} : FlagUp o w s y ↔ Gives (flagUp o) w s y := by unfold FlagUp flagUp; ck
def isSet (o : V) : L V := do let c ← rd o "_cond"; withA c fun _ => flagUp o
def IsSetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cond" w s y fun c s => WithA c (fun _ s r => FlagUp o w s r) w s y
theorem isSet_iff {o w s y} : IsSetAt o w s y ↔ Gives (isSet o) w s y := by unfold IsSetAt isSet; ck; exact flagUp_iff
def eventSet (o : V) : L V := do
  let c ← rd o "_cond"; withA c fun _ => do let _ ← me (← rd o "_flag") "acquire" [.bool false]; let _ ← me (← rd o "_flag") "release"; let _ ← me (← rd o "_cond") "notify_all"; return .none
def EventSetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cond" w s y fun c s => WithA c (fun _ s r => ReadP o "_flag" w s r fun f s => MethK f "acquire" [.bool false] [] w s r fun _ s => ReadP o "_flag" w s r fun f s => MethK f "release" [] [] w s r fun _ s =>
  ReadP o "_cond" w s r fun c s => MethK c "notify_all" [] [] w s r fun _ s => r = (.ok .none, s)) w s y
theorem eventSet_iff {o w s y} : EventSetAt o w s y ↔ Gives (eventSet o) w s y := by unfold EventSetAt eventSet; ck
def eventClear (o : V) : L V := do let c ← rd o "_cond"; withA c fun _ => do let _ ← me (← rd o "_flag") "acquire" [.bool false]; return .none
def EventClearAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_cond" w s y fun c s => WithA c (fun _ s r => ReadP o "_flag" w s r fun f s => MethK f "acquire" [.bool false] [] w s r fun _ s => r = (.ok .none, s)) w s y
theorem eventClear_iff {o w s y} : EventClearAt o w s y ↔ Gives (eventClear o) w s y := by unfold EventClearAt eventClear; ck
def eventWaitIn (o t : V) : L V := do
  if (← is (← me (← rd o "_flag") "acquire" [.bool false])) = true then do let _ ← me (← rd o "_flag") "release"; flagUp o else do let _ ← me (← rd o "_cond") "wait" [t]; flagUp o
def EventWaitIn (o t : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_flag" w s y fun f s => MethK f "acquire" [.bool false] [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → ReadP o "_flag" w s y fun f s => MethK f "release" [] [] w s y fun _ s => FlagUp o w s y) ∧ (¬b = true → ReadP o "_cond" w s y fun c s => MethK c "wait" [t] [] w s y fun _ s => FlagUp o w s y)
theorem eventWaitIn_iff {o t w s y} : EventWaitIn o t w s y ↔ Gives (eventWaitIn o t) w s y := by unfold EventWaitIn eventWaitIn; ck <;> exact flagUp_iff
/-- a is self and timeout. -/
def eventWait (a : V × Option V) : L V := do let c ← rd a.1 "_cond"; withA c fun _ => eventWaitIn a.1 (dflt a.2 .none)
def EventWaitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → ReadP a.1 "_cond" w s y fun c s => WithA c (fun _ s r => EventWaitIn a.1 t w s r) w s y
theorem eventWait_iff {a w s y} : EventWaitAt a w s y ↔ Gives (eventWait a) w s y := by unfold EventWaitAt eventWait; rw [one_iff fun _ => arg_iff]; ck; exact eventWaitIn_iff
/-- `f'{i:#x}'` -/
def hexT (i : Int) : T := cs (if i < 0 then "-0x" else "0x") ++ (Nat.toDigits 16 i.natAbs).map Char.toNat
def eventRepr (o : V) : L V := do
  let b ← is (← me o "is_set"); let q ← rd (← fn "type" [o]) "__qualname__"; let t ← lift (fmtA q); let i ← lift (intL (← fn "id" [o]))
  return .str (cs "<" ++ (t ++ (cs " at " ++ (hexT i ++ (cs (if b = true then " set" else " unset") ++ cs ">")))))
def EventReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "is_set" [] [] w s y fun r s => Truth r w s y fun b s => On (w.ask "type" [o] s) y fun c s => ReadP c "__qualname__" w s y fun q s => FmtA q w s y fun t s => On (w.ask "id" [o] s) y fun i s =>
  IntIs i s y fun i s => y = (.ok (.str (cs "<" ++ (t ++ (cs " at " ++ (cs (if i < 0 then "-0x" else "0x") ++ (Nat.toDigits 16 i.natAbs).map Char.toNat ++ (cs (if b = true then " set" else " unset") ++ cs ">")))))), s)
theorem eventRepr_iff {o w s y} : EventReprAt o w s y ↔ Gives (eventRepr o) w s y := by unfold EventReprAt eventRepr; ck

/-! ### Barrier (:377-411) -/
structure BarrierArgs where
  self : V
  parties : V
  action : Option V := none
  timeout : Option V := none
  ctx : V
def barrierInit (a : BarrierArgs) : L V := do
  let m ← fn "import" [.str (cs "struct")]; let b ← fn "import" [.str (cs "heap"), V.list [.str (cs "BufferWrapper")]]; let n ← lift (intL (← me m "calcsize" [.str (cs "i")])); let b ← app b [.int (n * 2)]; let c ← me a.ctx "Condition"
  let _ ← me a.self "__setstate__" [V.list [a.parties, dflt a.action .none, dflt a.timeout .none, c, b]]; let _ ← sets a.self "_state" (.int 0); let _ ← sets a.self "_count" (.int 0); return .none
def BarrierInitAt (a : BarrierArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.action .none f → ∀ t, Arg a.timeout .none t → On (w.ask "import" [.str (cs "struct")] s) y fun m s => On (w.ask "import" [.str (cs "heap"), V.list [.str (cs "BufferWrapper")]] s) y fun b s =>
  MethK m "calcsize" [.str (cs "i")] [] w s y fun n s => IntIs n s y fun n s => Called b [.int (n * 2)] [] w s y fun b s => MethK a.ctx "Condition" [] [] w s y fun c s => MethK a.self "__setstate__" [V.list [a.parties, f, t, c, b]] [] w s y fun _ s =>
  Put a.self "_state" (.int 0) w s y fun s => Put a.self "_count" (.int 0) w s y fun s => y = (.ok .none, s)
theorem barrierInit_iff {a w s y} : BarrierInitAt a w s y ↔ Gives (barrierInit a) w s y := by unfold BarrierInitAt barrierInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; ck
/-- a is self and state. -/
def barrierBack (a : V × V) : L V := do
  let l ← lift (unpackS 5 a.2); let _ ← sets a.1 "_parties" (nthV l 0); let _ ← sets a.1 "_action" (nthV l 1); let _ ← sets a.1 "_timeout" (nthV l 2); let _ ← sets a.1 "_cond" (nthV l 3); let _ ← sets a.1 "_wrapper" (nthV l 4)
  let v ← me (← me (← rd a.1 "_wrapper") "create_memoryview") "cast" [.str (cs "i")]; let _ ← sets a.1 "_array" v; return .none
def BarrierBackAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := UnpackS 5 a.2 w s y fun l s => Put a.1 "_parties" (nthV l 0) w s y fun s => Put a.1 "_action" (nthV l 1) w s y fun s => Put a.1 "_timeout" (nthV l 2) w s y fun s => Put a.1 "_cond" (nthV l 3) w s y fun s =>
  Put a.1 "_wrapper" (nthV l 4) w s y fun s => ReadP a.1 "_wrapper" w s y fun b s => MethK b "create_memoryview" [] [] w s y fun m s => MethK m "cast" [.str (cs "i")] [] w s y fun v s => Put a.1 "_array" v w s y fun s => y = (.ok .none, s)
theorem barrierBack_iff {a w s y} : BarrierBackAt a w s y ↔ Gives (barrierBack a) w s y := by unfold BarrierBackAt barrierBack; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => by ck
def barrierState (o : V) : L V := do let a ← rd o "_parties"; let b ← rd o "_action"; let c ← rd o "_timeout"; let d ← rd o "_cond"; let e ← rd o "_wrapper"; return V.list [a, b, c, d, e]
def BarrierStateAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_parties" w s y fun a s => ReadP o "_action" w s y fun b s => ReadP o "_timeout" w s y fun c s => ReadP o "_cond" w s y fun d s => ReadP o "_wrapper" w s y fun e s => y = (.ok (V.list [a, b, c, d, e]), s)
theorem barrierState_iff {o w s y} : BarrierStateAt o w s y ↔ Gives (barrierState o) w s y := by unfold BarrierStateAt barrierState; ck
/-- `return self._array[i]`: _state for i = 0, _count for i = 1 -/
def cellGet (i : Nat) (o : V) : L V := do let a ← rd o "_array"; let v ← lift (itemAt a i); return v
def CellGetAt (i : Nat) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_array" w s y fun a s => ItemAt a i w s y fun v s => y = (.ok v, s)
theorem cellGet_iff {i o w s y} : CellGetAt i o w s y ↔ Gives (cellGet i o) w s y := by unfold CellGetAt cellGet; ck; exact last_iff (itemAt_iff fun _ _ => Iff.rfl)
/-- `m[i] = v` for an m that is asked, or that has no item assignment; a list or a dict there is no memoryview. -/
def cellPut (m : V) (i : Int) (v : V) : M V := if isObj m = true then call "[]=" [m, .int i, v] else if kindName m = cs "list" ∨ kindName m = cs "dict" ∨ kindName m = cs "bytearray" then raise badShape else
  raise (typeX (cs "'" ++ (kindName m ++ cs "' object does not support item assignment")))
def CellPut {β : Type} (m : V) (i : Int) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (isObj m = true → On (w.ask "[]=" [m, .int i, v] s) y fun _ s => K s) ∧ (¬isObj m = true →
  (kindName m = cs "list" ∨ kindName m = cs "dict" ∨ kindName m = cs "bytearray" → y = (.error badShape, s)) ∧
  (¬(kindName m = cs "list" ∨ kindName m = cs "dict" ∨ kindName m = cs "bytearray") → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName m ++ cs "' object does not support item assignment"))), s)))
theorem cellPut_iff {β : Type} {m i v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : CellPut m i v w s y K ↔ y = Then (cellPut m i v w s) k := by
  unfold CellPut cellPut; simp only [ite_run, then_ite]; exact if_iff (on_iff h) (if_iff Iff.rfl Iff.rfl)
/-- `self._array[i] = value`; a is self and value. -/
def cellSet (i : Int) (a : V × V) : L V := do let m ← rd a.1 "_array"; let _ ← lift (cellPut m i a.2); return .none
def CellSetAt (i : Int) (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_array" w s y fun m s => CellPut m i a.2 w s y fun s => y = (.ok .none, s)
theorem cellSet_iff {i a w s y} : CellSetAt i a w s y ↔ Gives (cellSet i a) w s y := by unfold CellSetAt cellSet; ck; exact step_iff (fun _ h => cellPut_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy
