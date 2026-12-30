import PyLean.TextLibs.Mq.Feed

/-! Lib/multiprocessing/queues.py: wrong functions that the law of Queue._feed refuses, and a law that it does not have -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

theorem feed_wrong {p : Nat → FeedArgs → World → S → Option (R V)} (n a w) (d : (seen [] (p n a w s0)).isSome = true ∧ (seen [] (feedM n a w s0)).isSome = true ∧ seen [] (p n a w s0) ≠ seen [] (feedM n a w s0)) : ¬FeedLaw p := fun L => by
  obtain ⟨h1, h2, h3⟩ := d
  cases hp : p n a w s0 with
  | none => rw [hp] at h1; cases h1
  | some y => cases hm : feedM n a w s0 with
    | none => rw [hm] at h2; cases h2
    | some z =>
      obtain ⟨m, hq⟩ := (feed_law a w s0 y).2 ((L a w s0 y).1 n hp)
      apply h3; rw [hp, hm]; refine congrArg (seen []) (congrArg some ?_)
      unfold feedM at hq hm; rcases ht : toolsM a w s0 with ⟨e | t, s'⟩ <;> rw [ht] at hq hm <;> dsimp only at hq hm
      · cases hq; cases hm; rfl
      · have l := fun y => loop_law (At := fun w p s y => FeedTurn a t w p s y) (step := feedTurn a t) (fun _ _ _ _ => feedTurn_iff) w (false, none) s' y
        exact runs_one (At := fun p s y => FeedTurn a t w p s y) (fun _ _ _ _ h g => (feedTurn_iff.1 h).trans (feedTurn_iff.1 g).symm) ((l y).1 m hq) ((l z).1 n hm)
/-- The thread with changed turns -/
def feedWith (g : M Turn → M Turn) (n : Nat) (a : FeedArgs) (w : World) (s : S) : Option (R V) := match toolsM a w s with | (.error e, s) => some (.error e, s) | (.ok t, s) => loopM (fun p => g (feedTurn a t p)) n (false, none) w s
/-- The calls f have the answer v. -/
def seeing (f : Call → Bool) (v : A) (w : World) : World := { w with run := fun c s => if f c then (v, s.attrs) else w.run c s }
def hide (f : Call → Bool) (m : M Turn) : M Turn := fun w s => match m w s with | (r, s') => (r, { s' with log := s'.log.filter fun c => !f c })
def fdA (quiet : Bool := false) : FeedArgs := ⟨.obj 1, .obj 2, mth "send", .obj 3, mth "rclose", mth "wclose", .bool quiet, mth "onerror", .obj 4, 32⟩
/-- One object is taken from the buffer, then the sentinel. -/
def fdW (r : List (String × List A) := []) : World := slW [("platform", txt "linux")] ([("popleft", [o 7, .ok (cls "_sentinel")]), ("is_exiting", [no])] ++ r)
def dumped (c : String) : World := fdW [("_ForkingPickler.dumps", [exc c, o 8])]
/-- An object that cannot be pickled keeps its room; or nobody is told. -/
theorem feed_wrong1 : ¬FeedLaw (feedWith (hide fun c => decide (c.args = [.obj 4, st "release"]))) := feed_wrong 9 fdA (dumped "ValueError") (by decide +kernel)
theorem feed_wrong2 : ¬FeedLaw (feedWith (skip "onerror")) := feed_wrong 9 fdA (dumped "ValueError") (by decide +kernel)
/-- The writing end stays open: the readers do not see the end. -/
theorem feed_wrong3 : ¬FeedLaw (feedWith (skip "wclose")) := feed_wrong 9 fdA fdW (by decide +kernel)
/-- The object itself is sent. -/
theorem feed_wrong4 : ¬FeedLaw (feedWith (altered fun c => if target c = cs "send" then { c with args := c.args.take 1 ++ [.obj 7] } else c)) := feed_wrong 9 fdA (fdW [("_ForkingPickler.dumps", [o 8])]) (by decide +kernel)
/-- The write lock is not taken. -/
theorem feed_wrong5 : ¬FeedLaw (fun n a w s => feedM n a (seeing (isAttr "platform") (txt "win32") w) s) := feed_wrong 9 fdA fdW (by decide +kernel)
/-- ignore_epipe is not looked at; or any OSError ends the thread. -/
theorem feed_wrong6 : ¬FeedLaw (fun n a => feedM n { a with ignoreEpipe := .bool false }) := feed_wrong 9 (fdA true) (fdW [("send", [exc "BrokenPipeError", ok])]) (by decide +kernel)
theorem feed_wrong7 : ¬FeedLaw (fun n a w s => feedM n a (seeing (fun c => decide (c.fn = cs "getattr" ∧ c.args.drop 1 = [st "errno", .int 0])) (int 32) w) s) := feed_wrong 9 (fdA true) (fdW [("send", [exc "OSError", ok])]) (by decide +kernel)
/-- An error while the process ends is told like any other. -/
theorem feed_wrong8 : ¬FeedLaw (fun n a w s => feedM n a (seeing (isFn "is_exiting") no w) s) := feed_wrong 9 fdA (slW [("platform", txt "linux")] [("popleft", [o 7, .ok (cls "_sentinel")]), ("is_exiting", [yes]), ("_ForkingPickler.dumps", [exc "ValueError"])]) (by decide +kernel)
/-- An error ends the thread. -/
theorem feed_wrong9 : ¬FeedLaw (feedWith fun m => do match ← m with | .inl (false, _) => return .inr .none | r => return r) := feed_wrong 9 fdA (dumped "ValueError") (by decide +kernel)
/-- With an empty buffer the thread does not wait, but turns. -/
theorem feed_wrong10 : ¬FeedLaw (feedWith (skip "wait")) := feed_wrong 9 fdA (fdW [("bool", [no])]) (by decide +kernel)
/-- onerror() is called behind the except clause, where nothing is being handled; or it gets another exception than the one that is handled. -/
theorem feed_wrong11 : ¬FeedLaw (feedWith (altered fun c => if target c = cs "onerror" then { c with kw := [] } else c)) := feed_wrong 9 fdA (dumped "ValueError") (by decide +kernel)
theorem feed_wrong12 : ¬FeedLaw (feedWith (altered fun c => if target c = cs "onerror" then { c with kw := handling (builtinX "RuntimeError" []) } else c)) := feed_wrong 9 fdA (dumped "ValueError") (by decide +kernel)

/-! ### An IndexError of pickle -/
/-- When an object of the buffer cannot be pickled, the process does not end and EPIPE is not looked for, its room is given back: queue_sem.release is asked for. -/
def RoomBack : Prop := ∀ (a : FeedArgs) (t : Tools) (obj : Option V) (w : World) (s : S) (x : V) (e : X), a.ignoreEpipe = .bool false → (∀ s, (w.ask "is_exiting" [] s (handling e)).1 = .ok (.bool false)) → (callV t.pop [] [] w s).1 = .ok x → x ≠ cls "_sentinel" →
  (∀ s, (w.ask "_ForkingPickler.dumps" [x] s).1 = .error e) → e.is "Exception" = true → ∃ c ∈ (feedTurn a t (true, obj) w s).2.log, c.fn = cs "getattr" ∧ c.args = [a.sem, st "release"]
def ixW : World := ⟨fun c s => (if c.fn = cs "_ForkingPickler.dumps" then exc "IndexError" else if c.fn = cs "is_exiting" then no else if c.fn = cs "()" then o 7 else ok, s.attrs), fun _ _ => ([], none)⟩
def ixT : Tools := ⟨.obj 11, .obj 12, .obj 13, .obj 14, .obj 15, .obj 16⟩
theorem roomBack_refuted : ¬RoomBack := fun L => by
  have h := L fdA ixT none ixW s0 (.obj 7) (builtinX "IndexError" ["Exception"] (cs "x")) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by decide +kernel)
  have k : ¬∃ c ∈ (feedTurn fdA ixT (true, none) ixW s0).2.log, c.fn = cs "getattr" ∧ c.args = [fdA.sem, st "release"] := by decide +kernel
  exact k h

/-! ### put() when the thread cannot start -/
/-- When a queue that is not closed has room and no thread, and self._start_thread() raises, while every other call gives an answer, put() gives the room back that it has taken: release() of self._sem is asked for. -/
def PutBack : Prop := ∀ (a : PutArgs) (w : World) (s : S) (m g : V) (e : X), isObj a.self = true → isObj m = true → isObj g = true → (∀ s, (w.ask "getattr" [a.self, st "_closed"] s).1 = .ok (.bool false)) → (∀ s, (w.ask "getattr" [a.self, st "_sem"] s).1 = .ok m) →
  (∀ s, (w.ask "getattr" [a.self, st "_thread"] s).1 = .ok .none) → (∀ s, (w.ask "getattr" [a.self, st "_start_thread"] s).1 = .ok g) → (∀ f b t s, (w.ask "()" [f, b, t] s).1 = .ok (.bool true)) → (∀ s, (w.ask "()" [g] s).1 = .error e) →
  (∀ c s, c.args ≠ [g] → ∃ v, (w.run c s).1 = .ok v) → ∃ c ∈ (queuePut a w s).2.log, c.fn = cs "getattr" ∧ c.args = [m, st "release"]
def cannotX : X := builtinX "RuntimeError" [] (cs "can't start new thread")
def pbW : World := ⟨fun c s => ((if c.args = [.obj 5] then .error cannotX else .ok (if c.fn = cs "getattr" then (if c.args.drop 1 = [st "_closed"] then .bool false else if c.args.drop 1 = [st "_thread"] then .none else if c.args.drop 1 = [st "_start_thread"] then .obj 5 else .obj 4)
  else if c.fn = cs "()" then .bool true else .none)), s.attrs), fun _ _ => ([], none)⟩
theorem putBack_refuted : ¬PutBack := fun L => by
  have h := L ⟨.obj 1, .obj 7, none, none⟩ pbW s0 (.obj 4) (.obj 5) cannotX (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun f b t _ => by show (if [f, b, t] = [V.obj 5] then _ else _) = _; rw [if_neg (by simp)]; rfl) (fun _ => rfl)
    (fun c _ q => ⟨_, if_neg q⟩)
  have k : ¬∃ c ∈ (queuePut ⟨.obj 1, .obj 7, none, none⟩ pbW s0).2.log, c.fn = cs "getattr" ∧ c.args = [.obj 4, st "release"] := by decide +kernel
  exact k h

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq
