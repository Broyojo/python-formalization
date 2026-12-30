import PyLean.TextLibs.Mq.WrongMore

/-! Lib/multiprocessing/queues.py: Queue._feed, the body of the thread (:230-290), with its law and wrong functions -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The nine arguments, and errno.EPIPE -/
structure FeedArgs where
  buffer : V
  notempty : V
  send : V
  writelock : V
  readerClose : V
  writerClose : V
  ignoreEpipe : V
  onerror : V
  sem : V
  epipe : Int := 32
/-- The methods that are looked up once, before the loops; wacq is None on Windows, where wrel is not set. -/
structure Tools where
  acq : V
  rel : V
  wait : V
  pop : V
  wacq : V
  wrel : V
def toolsM (a : FeedArgs) : M Tools := do
  let _ ← call "debug" [st "starting thread to feed data to pipe"]
  let q ← readP a.notempty "acquire"; let r ← readP a.notempty "release"; let u ← readP a.notempty "wait"; let p ← readP a.buffer "popleft"
  if (← notWin) = true then do let x ← readP a.writelock "acquire"; let z ← readP a.writelock "release"; return ⟨q, r, u, p, x, z⟩ else return ⟨q, r, u, p, .none, .none⟩
def ToolsAt {β : Type} (a : FeedArgs) (w : World) (s : S) (y : R β) (K : Tools → S → Prop) : Prop := On (w.ask "debug" [.str (cs "starting thread to feed data to pipe")] s) y fun _ s =>
  ReadP a.notempty "acquire" w s y fun q s => ReadP a.notempty "release" w s y fun r s => ReadP a.notempty "wait" w s y fun u s => ReadP a.buffer "popleft" w s y fun p s => NotWin w s y fun b s =>
  (b = true → ReadP a.writelock "acquire" w s y fun x s => ReadP a.writelock "release" w s y fun z s => K ⟨q, r, u, p, x, z⟩ s) ∧ (¬b = true → K ⟨q, r, u, p, .none, .none⟩ s)
theorem tools_iff {β : Type} {a w s} {y : R β} {K} {k : Tools → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ToolsAt a w s y K ↔ y = Then (toolsM a w s) k := by
  unfold ToolsAt toolsM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => notWin_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => h _ _) (h _ _)

/-- Where the thread is: in the inner loop or before a turn of the outer one, and what the name obj holds, if it holds anything. -/
abbrev Place := Bool × Option V
/-- One turn gives the next place, or the end of the thread with its answer. -/
abbrev Turn := Place ⊕ V
def unboundObj : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'obj' where it is not associated with a value")
/-- `except Exception as e:`, for the exception e; is_exiting(), info(), release() and onerror() are called while it is being handled. -/
def feedErr (a : FeedArgs) (e : X) (obj : Option V) : M Turn := do
  let quiet ← (do if (← truthM a.ignoreEpipe) = true then do let n ← call "getattr" [excObj e, st "errno", .int 0]; truthM (← eqM n (.int a.epipe)) else return false : M Bool)
  if quiet = true then return .inr .none else do
    if (← truthM (← call "is_exiting" [] (handling e))) = true then do let _ ← call "info" [st "error in queue thread: %s", excObj e] (handling e); return .inr .none
    else do
      let _ ← methK a.sem "release" [] (handling e)
      match obj with | none => raise unboundObj | some x => do let _ ← callV a.onerror [excObj e, x] (handling e); return .inl (false, some x)
def FeedErr (a : FeedArgs) (e : X) (obj : Option V) (w : World) (s : S) (y : R Turn) : Prop :=
  let Loud : S → Prop := fun s => On (w.ask "is_exiting" [] s [(cs "sys.exception()", excObj e)]) y fun x s => Truth x w s y fun x s =>
    (x = true → On (w.ask "info" [.str (cs "error in queue thread: %s"), excObj e] s [(cs "sys.exception()", excObj e)]) y fun _ s => y = (.ok (.inr .none), s)) ∧
    (¬x = true → MethK a.sem "release" [] [(cs "sys.exception()", excObj e)] w s y fun _ s => (obj = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'obj' where it is not associated with a value")), s)) ∧
      ∀ x, obj = some x → Called a.onerror [excObj e, x] [(cs "sys.exception()", excObj e)] w s y fun _ s => y = (.ok (.inl (false, some x)), s))
  Truth a.ignoreEpipe w s y fun b s => (b = true → On (w.ask "getattr" [excObj e, .str (cs "errno"), .int 0] s) y fun n s => Compared n (.int a.epipe) w s y fun q s => Truth q w s y fun q s =>
    (q = true → y = (.ok (.inr .none), s)) ∧ (¬q = true → Loud s)) ∧ (¬b = true → Loud s)
theorem feedErr_iff {a e obj w s y} : FeedErr a e obj w s y ↔ y = feedErr a e obj w s := by
  unfold FeedErr feedErr; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have loud : ∀ s, (On (w.ask "is_exiting" [] s [(cs "sys.exception()", excObj e)]) y fun x s => Truth x w s y fun x s =>
      (x = true → On (w.ask "info" [.str (cs "error in queue thread: %s"), excObj e] s [(cs "sys.exception()", excObj e)]) y fun _ s => y = (.ok (.inr .none), s)) ∧
      (¬x = true → MethK a.sem "release" [] [(cs "sys.exception()", excObj e)] w s y fun _ s => (obj = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'obj' where it is not associated with a value")), s)) ∧
        ∀ x, obj = some x → Called a.onerror [excObj e, x] [(cs "sys.exception()", excObj e)] w s y fun _ s => y = (.ok (.inl (false, some x)), s))) ↔
      y = (Then (call "is_exiting" [] (handling e) w s) fun x s => Then (truthM x w s) fun x s => if x = true then Then (call "info" [st "error in queue thread: %s", excObj e] (handling e) w s) fun _ s => (.ok (.inr .none), s)
        else Then (methK a.sem "release" [] (handling e) w s) fun _ s => (match obj with | none => raise unboundObj | some x => do let _ ← callV a.onerror [excObj e, x] (handling e); return .inl (false, some x) : M Turn) w s) := fun s => by
    refine on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (methK_iff' fun _ s => ?_)
    cases obj with
    | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ q => by cases q⟩⟩
    | some x => exact Iff.trans ⟨fun g => g.2 x rfl, fun g => ⟨fun q => (by cases q), fun _ q => by cases q; exact g⟩⟩ (by dsimp only; rw [bind_run]; exact called_iff fun _ _ => Iff.rfl)
  refine truth_iff fun _ _ => if_iff (on_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun q s => ?_) (by simpa using loud _)
  cases q
  · simpa using loud s
  · simp
/-- An exception inside of the inner loop: an IndexError ends that loop, whoever raised it; an Exception goes to the handler. -/
def innerErr (a : FeedArgs) (e : X) (obj : Option V) : M Turn := if e.is "IndexError" = true then return .inl (false, obj) else if e.is "Exception" = true then feedErr a e obj else raise e
def InnerErr (a : FeedArgs) (e : X) (obj : Option V) (w : World) (s : S) (y : R Turn) : Prop := (e.is "IndexError" = true → y = (.ok (.inl (false, obj)), s)) ∧ (¬e.is "IndexError" = true → (e.is "Exception" = true → FeedErr a e obj w s y) ∧ (¬e.is "Exception" = true → y = (.error e, s)))
theorem innerErr_iff {a e obj w s y} : InnerErr a e obj w s y ↔ y = innerErr a e obj w s := by unfold InnerErr innerErr; simp only [ite_run]; exact if_iff Iff.rfl (if_iff feedErr_iff Iff.rfl)
/-- `send_bytes(obj)`, under the lock where there is one -/
def sendOne (a : FeedArgs) (t : Tools) (x : V) : M V := if t.wacq = .none then callV a.send [x] else do let _ ← callV t.wacq; finalM (callV a.send [x]) (callV t.wrel)
def SendOne (a : FeedArgs) (t : Tools) (x : V) (w : World) (s : S) (y : R V) : Prop := (t.wacq = .none → Called a.send [x] [] w s y fun v s => y = (.ok v, s)) ∧
  (¬t.wacq = .none → Called t.wacq [] [] w s y fun _ s => Final (fun r => Called a.send [x] [] w s r fun v s => r = (.ok v, s)) y fun s K => Called t.wrel [] [] w s y fun _ s => K s)
theorem sendOne_iff {a t x w s y} : SendOne a t x w s y ↔ y = sendOne a t x w s := by
  unfold SendOne sendOne; simp only [ite_run, bind_run]
  exact if_iff called_end (called_iff fun _ _ => final_iff (fun _ => called_end) fun _ _ => called_iff fun _ _ => Iff.rfl)
def endThread (a : FeedArgs) : M V := do let _ ← call "debug" [st "feeder thread got sentinel -- exiting"]; let _ ← callV a.readerClose; let _ ← callV a.writerClose; return .none
def EndThread (a : FeedArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "debug" [.str (cs "feeder thread got sentinel -- exiting")] s) y fun _ s => Called a.readerClose [] [] w s y fun _ s => Called a.writerClose [] [] w s y fun _ s => y = (.ok .none, s)
theorem endThread_iff {a w s y} : EndThread a w s y ↔ y = endThread a w s := by unfold EndThread endThread; mq
def waitOne (a : FeedArgs) (t : Tools) : M V := do
  let _ ← callV t.acq
  finalM (do if (← truthM a.buffer) = true then return .none else callV t.wait) (callV t.rel)
def WaitOne (a : FeedArgs) (t : Tools) (w : World) (s : S) (y : R V) : Prop := Called t.acq [] [] w s y fun _ s =>
  Final (fun r => Truth a.buffer w s r fun b s => (b = true → r = (.ok .none, s)) ∧ (¬b = true → Called t.wait [] [] w s r fun v s => r = (.ok v, s))) y fun s K => Called t.rel [] [] w s y fun _ s => K s
theorem waitOne_iff {a t w s y} : WaitOne a t w s y ↔ y = waitOne a t w s := by
  unfold WaitOne waitOne; rw [bind_run]
  exact called_iff fun _ _ => final_iff (fun _ => by simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff Iff.rfl called_end) fun _ _ => called_iff fun _ _ => Iff.rfl
/-- One turn: of the outer loop the part before the inner one, or a turn of the inner loop. -/
def feedTurn (a : FeedArgs) (t : Tools) (p : Place) : M Turn :=
  if p.1 = false then do
    match ← tryE (waitOne a t) ["BaseException"] with
    | .inl e => if e.is "Exception" = true then feedErr a e p.2 else raise e
    | .inr _ => return .inl (true, p.2)
  else do
    match ← tryE (callV t.pop) ["BaseException"] with
    | .inl e => innerErr a e p.2
    | .inr x =>
      if x = cls "_sentinel" then do match ← tryE (endThread a) ["BaseException"] with | .inl e => innerErr a e (some x) | .inr v => return .inr v
      else do
        match ← tryE (call "_ForkingPickler.dumps" [x]) ["BaseException"] with
        | .inl e => innerErr a e (some x)
        | .inr d => do match ← tryE (sendOne a t d) ["BaseException"] with | .inl e => innerErr a e (some d) | .inr _ => return .inl (true, some d)
def FeedTurn (a : FeedArgs) (t : Tools) (w : World) (p : Place) (s : S) (y : R Turn) : Prop :=
  (p.1 = false → Attempt (WaitOne a t w s) ["BaseException"] y (fun e s => (e.is "Exception" = true → FeedErr a e p.2 w s y) ∧ (¬e.is "Exception" = true → y = (.error e, s))) fun _ s => y = (.ok (.inl (true, p.2)), s)) ∧
  (¬p.1 = false → Attempt (fun r => Called t.pop [] [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => InnerErr a e p.2 w s y) fun x s =>
    (x = .meth (cs "_sentinel") → Attempt (EndThread a w s) ["BaseException"] y (fun e s => InnerErr a e (some x) w s y) fun v s => y = (.ok (.inr v), s)) ∧
    (¬x = .meth (cs "_sentinel") → Or (w.ask "_ForkingPickler.dumps" [x] s) ["BaseException"] y (fun e s => InnerErr a e (some x) w s y) fun d s =>
      Attempt (SendOne a t d w s) ["BaseException"] y (fun e s => InnerErr a e (some d) w s y) fun _ s => y = (.ok (.inl (true, some d)), s)))
theorem feedTurn_iff {a t w p s y} : FeedTurn a t w p s y ↔ y = feedTurn a t p w s := by
  unfold FeedTurn feedTurn; rw [ite_run]; refine if_iff ?_ ?_
  · rw [bind_run, tryE_run]; exact attempt_iff (fun _ => waitOne_iff) (fun _ _ => by dsimp only; rw [ite_run]; exact if_iff feedErr_iff Iff.rfl) fun _ _ => Iff.rfl
  · rw [bind_run, tryE_run]; refine attempt_iff (fun _ => called_end) (fun _ _ => innerErr_iff) fun x s => ?_
    dsimp only; rw [ite_run]; refine if_iff ?_ ?_
    · rw [bind_run, tryE_run]; exact attempt_iff (fun _ => endThread_iff) (fun _ _ => innerErr_iff) fun _ _ => Iff.rfl
    · rw [bind_run, tryE_run]; refine or_iff (fun _ _ => innerErr_iff) fun d s => ?_
      dsimp only; rw [bind_run, tryE_run]; exact attempt_iff (fun _ => sendOne_iff) (fun _ _ => innerErr_iff) fun _ _ => Iff.rfl
/-- The thread with at most n turns; without an end in them there is no answer. -/
def feedM (n : Nat) (a : FeedArgs) (w : World) (s : S) : Option (R V) := match toolsM a w s with | (.error e, s) => some (.error e, s) | (.ok t, s) => loopM (feedTurn a t) n (false, none) w s
/-- y is what the thread gives when it ends: the tools are taken, then the turns follow each other from the outer loop on, with obj not set. -/
def FeedAt (a : FeedArgs) (w : World) (s : S) (y : R V) : Prop := ToolsAt a w s y fun t s => Runs (FeedTurn a t w) (false, none) s y
def FeedLaw (p : Nat → FeedArgs → World → S → Option (R V)) : Prop := ∀ a w s y, (∀ n, p n a w s = some y → FeedAt a w s y) ∧ (FeedAt a w s y → ∃ n, p n a w s = some y)
theorem feed_law : FeedLaw feedM := fun a w s y => by
  classical
  obtain ⟨z, hz⟩ : ∃ z : R V, z ≠ y := by
    by_cases h : y.1 = .ok .none
    · exact ⟨(.ok (.int 0), y.2), fun e => by rw [← e] at h; cases h⟩
    · exact ⟨(.ok .none, y.2), fun e => h (by rw [← e])⟩
  have g := tools_iff (a := a) (w := w) (s := s) (y := y) (K := fun t s => Runs (FeedTurn a t w) (false, none) s y) (k := fun t s => if Runs (FeedTurn a t w) (false, none) s y then y else z) fun t s => by
    by_cases h : Runs (FeedTurn a t w) (false, none) s y
    · simp [h]
    · simp only [h, if_false, false_iff]; exact fun e => hz e.symm
  unfold FeedAt feedM; rw [g]
  rcases toolsM a w s with ⟨e | t, s'⟩
  · dsimp only [Then]; exact ⟨fun _ q => (by cases q; rfl), fun q => ⟨0, by rw [q]⟩⟩
  · dsimp only [Then]
    have l := loop_law (At := fun w p s y => FeedTurn a t w p s y) (step := feedTurn a t) (fun _ _ _ _ => feedTurn_iff) w (false, none) s' y
    by_cases h : Runs (FeedTurn a t w) (false, none) s' y
    · simp only [h, if_true]; exact ⟨fun _ _ => trivial, fun _ => l.2 h⟩
    · simp only [h, if_false]; exact ⟨fun n q => absurd (l.1 n q) h, fun q => absurd q.symm hz⟩

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
