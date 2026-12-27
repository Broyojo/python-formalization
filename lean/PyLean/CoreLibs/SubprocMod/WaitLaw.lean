import PyLean.CoreLibs.SubprocMod.WaitWorld

/-! `returncode` is set once, and nothing is sent to the process after that. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise finallyX Tries)

variable {X : Type} {E : Thr X} {n : Nat}
/-- The calls that set `returncode`, take or give the lock, or send a signal -/
def loud : List String := ["_._handle_exitstatus(_)", "_._wait(timeout=_)", "_._internal_poll()", "_.poll()", "_.send_signal(_)"] ++ special
/-- In this world everything is quiet but the calls of the list. -/
structure Nice (E : Thr X) (W : World (TS X) Val) : Prop where
  call : ∀ m, m ∉ loud → ∀ a, Via (Quiet E) (W.call m a)
  attr : ∀ m o, Via (Quiet E) (W.attr m o)
  test : ∀ m a, Via (Quiet E) (W.test m a)
  set : ∀ m, m ≠ "returncode" → ∀ o v, Via (Quiet E) (W.setattr m o v)
  truth : ∀ o, Via (Quiet E) (W.truth o)
  pair : ∀ o, Via (Quiet E) (W.pair o)
theorem nice0 : Nice E E.W0 := ⟨fun m h => call_quiet fun h' => h (List.mem_append_right _ h'), attr_quiet, test_quiet, fun _ h => set_quiet h, truth_quiet, pair_quiet⟩
theorem Nice.tie {W : World (TS X) Val} (H : Nice E W) {m : String} {f : List Val → M (TS X) Val Val} (h : m ∈ loud ∨ ∀ a, Via (Quiet E) (f a)) : Nice E (tie W m f) := by
  refine ⟨fun k hk a => ?_, H.attr, H.test, H.set, H.truth, H.pair⟩
  show Via _ (if k = m then f a else W.call k a)
  split
  · rename_i e; exact h.elim (fun h => absurd (e ▸ h) hk) fun h => h a
  · exact H.call k hk a
macro "quiet " H:ident : tactic => `(tactic| repeat' first
  | exact Via.pure _ | exact Via.raise _ | exact Nice.call $H _ (by decide) _ | exact Nice.attr $H _ _ | exact Nice.test $H _ _ | exact Nice.truth $H _ | exact Nice.pair $H _ | exact Nice.set $H _ (by decide) _ _
  | assumption
  | refine Via.bind ?_ fun _ => ?_ | refine Via.tryOn ?_ fun _ => ?_ | refine Via.fin ?_ ?_ | refine Via.loop (fun _ => ?_) _ _ | refine Via.ite ?_ ?_)
section
variable {W : World (TS X) Val} (H : Nice E W)
include H
theorem q_remaining (a : Val) : Via (Quiet E) (deadlineRemaining W a) := by unfold deadlineRemaining; quiet H
theorem q_tryWait (a : Val × Val) : Via (Quiet E) (tryWait W a) := by unfold tryWait; quiet H
theorem q_expired (a b : Val) : Via (Quiet E) (expired W a b) := by unfold expired; quiet H
theorem q_timeUp (a : Val) : Via (Quiet E) (timeUp W a) := by unfold timeUp; quiet H
theorem q_slice (a : Val) : Via (Quiet E) (slice W a) := by unfold slice; quiet H
theorem q_pollPid (a b c : Val) : Via (Quiet E) (pollPid W n a b c) := by
  have h1 := q_expired H a b; have h2 := q_timeUp H; have h3 := q_slice H
  unfold pollPid do_; quiet H
theorem q_waitPidfd (a : Val × Val) : Via (Quiet E) (waitPidfd W n a) := by
  have h1 := fun b => q_pollPid (n := n) H a.1 a.2 b
  unfold waitPidfd do_; quiet H
theorem q_askQueue (a b c : Val) : Via (Quiet E) (askQueue W a b c) := by unfold askQueue; quiet H
theorem q_queuePid (a b c : Val) : Via (Quiet E) (queuePid W n a b c) := by
  have h1 := q_expired H a b; have h2 := q_timeUp H; have h3 := q_askQueue H
  unfold queuePid; quiet H
theorem q_waitKqueue (a : Val × Val) : Via (Quiet E) (waitKqueue W n a) := by
  have h1 := fun b => q_queuePid (n := n) H a.1 a.2 b
  unfold waitKqueue do_; quiet H
theorem q_gone (a b : Val) : Via (Quiet E) (gone W a b) := by unfold gone; quiet H
theorem q_endOf (a : Val) : Via (Quiet E) (endOf W a) := by unfold endOf; quiet H
end
theorem niceR : Nice E E.WR := nice0.tie (Or.inr fun a => q_remaining nice0 _)
theorem nice1 : Nice E (E.W1 n) := (((niceR.tie (Or.inl (by decide))).tie (Or.inr fun a => q_tryWait nice0 _)).tie (Or.inr fun a => q_waitPidfd niceR _)).tie (Or.inr fun a => q_waitKqueue niceR _)
theorem nice2 : Nice E (E.W2 n) := (nice1.tie (Or.inl (by decide))).tie (Or.inl (by decide))
theorem nice3 : Nice E (E.W3 n) := nice2.tie (Or.inl (by decide))
theorem nice4 : Nice E (E.W4 n) := nice3.tie (Or.inl (by decide))

/-! ### With the lock -/

/-- The lock is held, and `returncode` is None. -/
def Und (s : TS X) : Prop := s.held = true ∧ s.rc.isNone = true
theorem Und.quiet {s s' : TS X} (h : Und s) (q : Quiet E s s') : Und s' := ⟨q.1.2.trans h.1, by rw [q.2.1 h.1]; exact h.2⟩
section
theorem assoc {α β γ : Type} (m : M (TS X) Val α) (f : α → M (TS X) Val β) (g : β → M (TS X) Val γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
variable {α β : Type} {s : TS X}
theorem at_bind {m : M (TS X) Val α} {f : α → M (TS X) Val β} (h : Calm E s (m s).2) (h' : ∀ a, Via (Calm E) (f a)) : Calm E s ((m >>= f) s).2 := by
  rw [bind_run]; rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at h
  · exact h
  · exact Pre.trans h (h' a s1)
theorem at_step {m : M (TS X) Val α} {f : α → M (TS X) Val β} (h : Via (Quiet E) m) (u : Und s) (h' : ∀ a s', Und s' → Calm E s' (f a s').2) : Calm E s ((m >>= f) s).2 := by
  have := h s
  rw [bind_run]; rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at this
  · exact this.1
  · exact Pre.trans this.1 (h' a s1 (u.quiet this))
theorem at_rc {W : World (TS X) Val} (hW : W.attr = E.W0.attr) {f : Val → M (TS X) Val β} {o : Val} (l : s.held = true) (h : Calm E s (f s.rc s).2) : Calm E s ((W.attr "returncode" o >>= f) s).2 := by
  have : W.attr "returncode" o s = (.ok s.rc, s) := by
    rw [hW]; show (Except.ok s.rc, E.other s) = _
    unfold Thr.other; rw [ite_eq_right (by rw [l]; rintro ⟨h, -⟩; cases h)]
  rw [bind_run, this]; exact h
/-- `_handle_exitstatus`: after an exception `returncode` is still None. -/
theorem handle_und (a : Val × Val × Option Val) (u : Und s) : Tries (handleExit E.W0 a s) (fun _ s' => Calm E s s') fun _ s' => Quiet E s s' := by
  have H := nice0 (E := E)
  have key : ∀ (m : M (TS X) Val Val) (s1 : TS X), Via (Quiet E) m → Quiet E s s1 → Tries ((do let g ← m; E.W0.setattr "returncode" a.1 g; return () : M (TS X) Val Unit) s1) (fun _ s' => Calm E s s') fun _ s' => Quiet E s s' := by
    intro m s1 hm q
    have := hm s1
    rw [tries_bind]; rcases e : m s1 with ⟨x | g, s2⟩ <;> rw [e] at this
    · rw [PyLean.CoreLibs.Cli.tries_error]; exact Pre.trans q this
    · rw [PyLean.CoreLibs.Cli.tries_ok, tries_bind]
      have q2 := Pre.trans q this
      have : E.W0.setattr "returncode" a.1 g s2 = (.ok (), s2.put g) := rfl
      rw [this, PyLean.CoreLibs.Cli.tries_ok, tries_pure]
      exact Pre.trans q2.1 (put_mono (u.quiet q2).2 g)
  unfold handleExit
  have h1 := H.call "_.WIFSTOPPED(_)" (by decide) [a.2.2.getD (E.W0.glob "_del_safe"), a.2.1] s
  rw [tries_bind]; rcases e : E.W0.call "_.WIFSTOPPED(_)" [a.2.2.getD (E.W0.glob "_del_safe"), a.2.1] s with ⟨x | g, s1⟩ <;> rw [e] at h1
  · rw [PyLean.CoreLibs.Cli.tries_error]; exact h1
  · rw [PyLean.CoreLibs.Cli.tries_ok, tries_bind]
    rw [show E.W0.truth g s1 = (.ok g.truth, s1) from rfl, PyLean.CoreLibs.Cli.tries_ok]
    split
    · have := key (do let g ← E.W0.call "_.WSTOPSIG(_)" [a.2.2.getD (E.W0.glob "_del_safe"), a.2.1]; E.W0.call "-_" [g]) s1 (by quiet H) h1
      rw [assoc] at this
      exact this
    · exact key _ s1 (by quiet H) h1
theorem calm_of {m : M (TS X) Val α} (h : Tries (m s) (fun _ s' => Calm E s s') fun _ s' => Calm E s s') : Calm E s (m s).2 := by
  rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at h
  · rw [PyLean.CoreLibs.Cli.tries_error] at h; exact h
  · rw [PyLean.CoreLibs.Cli.tries_ok] at h; exact h
theorem tries_imp {r : Res (TS X) Val α} {k k' : α → TS X → Prop} {h h' : Val → TS X → Prop} (a : ∀ x s, k x s → k' x s) (b : ∀ x s, h x s → h' x s) (t : Tries r k h) : Tries r k' h' := by
  rcases r with ⟨x | y, s1⟩
  · rw [PyLean.CoreLibs.Cli.tries_error] at t ⊢; exact b _ _ t
  · rw [PyLean.CoreLibs.Cli.tries_ok] at t ⊢; exact a _ _ t
theorem quiet_tries {m : M (TS X) Val α} (q : Via (Quiet E) m) {k : α → TS X → Prop} {h : Val → TS X → Prop} (hk : ∀ a s', Quiet E s s' → k a s') (hh : ∀ e s', Quiet E s s' → h e s') : Tries (m s) k h := by
  have := q s
  rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at this
  · rw [PyLean.CoreLibs.Cli.tries_error]; exact hh _ _ this
  · rw [PyLean.CoreLibs.Cli.tries_ok]; exact hk _ _ this
/-- The call of `_handle_exitstatus` in the tied world -/
theorem handle_call (o t : Val) (u : Und s) : Tries ((E.W1 n).call "_._handle_exitstatus(_)" [o, t] s) (fun _ s' => Calm E s s') fun _ s' => Quiet E s s' := by
  show Tries (unit (handleExit E.W0 (o, t, none)) s) _ _
  unfold unit; rw [tries_bind]; simp only [tries_pure]
  exact handle_und _ u
theorem handle_calm (o t : Val) (u : Und s) : Calm E s ((E.W1 n).call "_._handle_exitstatus(_)" [o, t] s).2 := calm_of (tries_imp (fun _ _ h => h) (fun _ _ h => h.1) (handle_call o t u))
theorem reap_calm (a b : Val) (c : Bool) (u : Und s) : Calm E s (reap (E.W1 n) a b c s).2 := by
  have H := nice1 (E := E) (n := n)
  unfold reap do_
  refine at_step (by quiet H) u fun r s u => at_step (by quiet H) u fun r s u => ?_
  split
  · refine at_step (by quiet H) u fun p s u => at_step (by quiet H) u fun b s u => at_step (by quiet H) u fun ok s u => ?_
    split
    · exact Pre.refl s
    · refine at_step (by quiet H) u fun p s u => at_step (by quiet H) u fun b s u => ?_
      split
      · exact Pre.refl s
      · exact at_bind (at_bind (handle_calm _ _ u) fun _ => Via.pure _) fun _ => Via.pure _
  · refine at_step (by quiet H) u fun p s u => at_step (by quiet H) u fun b s u => ?_
    split
    · exact Pre.refl s
    · exact at_bind (at_bind (handle_calm _ _ u) fun _ => Via.pure _) fun _ => Via.pure _
theorem askChild_calm (a b c : Val) (l : s.held = true) : Calm E s (askChild (E.W1 n) a b c s).2 := by
  have H := nice1 (E := E) (n := n)
  have hrc : (E.W1 n).attr "returncode" a s = (.ok s.rc, s) := by
    show (Except.ok s.rc, E.other s) = _
    unfold Thr.other; rw [ite_eq_right (by rw [l]; rintro ⟨h, -⟩; cases h)]
  have body : ∀ (g : Val → M (TS X) Val (Option Val)), (∀ s', Und s' → Calm E s s' → ∀ e, Calm E s (g e s').2) →
      Calm E s (tryX (do
        let r ← (E.W1 n).attr "returncode" a
        if (E.W1 n).isNone r = false then do
          let r ← (E.W1 n).attr "returncode" a
          return some r
        else do
          let p ← (E.W1 n).attr "pid" a
          let w ← (E.W1 n).attr "WNOHANG" c
          let p ← (E.W1 n).call "_.waitpid(_, _)" [c, p, w]
          let p ← (E.W1 n).pair p
          let q ← (E.W1 n).attr "pid" a
          let b ← (E.W1 n).test "_ == _" [p.1, q]
          if b = true then do
            do_ (E.W1 n) "_._handle_exitstatus(_)" [a, p.2]
            return none
          else do
            return none) (on (E.W1 n) "OSError" g) s).2 := by
    intro g hg
    have T : ∀ (m : M (TS X) Val (Option Val)), (Tries (m s) (fun _ s' => Calm E s s') fun _ s' => Calm E s s' ∧ Und s') → Calm E s (tryX m (on (E.W1 n) "OSError" g) s).2 := by
      intro m t
      unfold tryX on; rcases e : m s with ⟨x | y, s1⟩ <;> rw [e] at t
      · rw [PyLean.CoreLibs.Cli.tries_error] at t
        dsimp only; by_cases c : (E.W1 n).isExc "OSError" x = true
        · rw [ite_eq_left c]; exact hg s1 t.2 t.1 x
        · rw [ite_eq_right c]; exact t.1
      · rw [PyLean.CoreLibs.Cli.tries_ok] at t; exact t
    by_cases z : s.rc.isNone = false
    · refine T _ ?_
      have z' : (E.W1 n).isNone s.rc = false := z
      rw [tries_bind, hrc, PyLean.CoreLibs.Cli.tries_ok, ite_eq_left z', tries_bind, hrc, PyLean.CoreLibs.Cli.tries_ok, tries_pure]
      exact Pre.refl s
    · refine T _ ?_
      have u : Und s := ⟨l, by simpa using z⟩
      have z' : ¬(E.W1 n).isNone s.rc = false := z
      rw [tries_bind, hrc, PyLean.CoreLibs.Cli.tries_ok, ite_eq_right z']
      have err : ∀ {s'} (e : Val), Quiet E s s' → Calm E s s' ∧ Und s' := fun e q => ⟨q.1, u.quiet q⟩
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun p s1 q1 => ?_) fun e _ q => err e q
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun w s2 q2 => ?_) fun e _ q => err e (Pre.trans q1 q)
      have q2 := Pre.trans q1 q2
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun p s3 q3 => ?_) fun e _ q => err e (Pre.trans q2 q)
      have q3 := Pre.trans q2 q3
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun p s4 q4 => ?_) fun e _ q => err e (Pre.trans q3 q)
      have q4 := Pre.trans q3 q4
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun p' s5 q5 => ?_) fun e _ q => err e (Pre.trans q4 q)
      have q5 := Pre.trans q4 q5
      rw [tries_bind]; refine quiet_tries (by quiet H) (fun b' s6 q6 => ?_) fun e _ q => err e (Pre.trans q5 q)
      have q6 := Pre.trans q5 q6
      split
      · unfold do_; rw [assoc, tries_bind]
        refine tries_imp (fun _ s' h => ?_) (fun e s' h => err e (Pre.trans q6 h)) (handle_call _ _ (u.quiet q6))
        rw [tries_bind, tries_pure, tries_pure]; exact Pre.trans q6.1 h
      · rw [tries_pure]; exact q6.1
  unfold askChild
  refine body _ fun s1 u1 c1 e => ?_
  split
  · refine Pre.trans c1 ?_
    exact at_bind (s := s1) (m := (E.W1 n).setattr "returncode" a b) (put_mono u1.2 _) fun _ => Via.pure _
  · refine Pre.trans c1 ?_
    refine at_step (by quiet H) u1 fun x s2 u2 => at_step (by quiet H) u2 fun y s3 u3 => at_step (by quiet H) u3 fun b s4 u4 => ?_
    split
    · exact at_bind (s := s4) (m := (E.W1 n).setattr "returncode" a ((E.W1 n).int 0)) (put_mono u4.2 (.int 0)) fun _ => Via.pure _
    · exact Pre.refl _

/-- `with self._waitpid_lock:` round a body that is right with the lock -/
theorem withE_calm {body : Val → M (TS X) Val α} (h : ∀ a s, s.held = true → Calm E s (body a s).2) (l : Val) : Via (Calm E) (withE (E.W1 n) l body) := fun s => by
  unfold withE
  have en : (E.W1 n).call "_.__enter__()" [l] = E.enter := rfl
  have ex : ∀ a s, do_ (E.W1 n) "_.__exit__(_)" [l, a] s = (.ok (), { s with held := false }) := fun a s => rfl
  rw [bind_run, en]; unfold Thr.enter
  by_cases c : s.held = true
  · rw [ite_eq_left c]; exact Pre.refl s
  · rw [ite_eq_right c]; dsimp only
    have o := other_mono (E := E) s
    have q := h .none { E.other s with held := true } rfl
    have m1 : Mono E s { E.other s with held := true } := ⟨fun g => ⟨(o.1.1.good g).one, (o.1.1.good g).end_⟩, o.1.1.rc, o.1.1.log⟩
    have fin : ∀ s2, Calm E { E.other s with held := true } s2 → Calm E s { s2 with held := false } := fun s2 q => by
      have m2 := m1.trans q.1
      exact ⟨⟨fun g => ⟨(m2.good g).one, (m2.good g).end_⟩, m2.rc, m2.log⟩, by simpa using c⟩
    unfold leaving
    rcases e : body .none { E.other s with held := true } with ⟨x | a, s2⟩ <;> rw [e] at q <;> dsimp only <;> rw [bind_run, ex] <;> exact fin s2 q
/-- `acquire(False)`, and then, with the lock, a body and the release -/
theorem acquire_calm {body : M (TS X) Val α} {no : M (TS X) Val β} {rest : α → M (TS X) Val β} (h : ∀ s, s.held = true → Calm E s (body s).2) (hn : Via (Calm E) no) (hr : ∀ a, Via (Calm E) (rest a)) (l b o : Val) :
    Via (Calm E) (do
      let g ← (E.W1 n).call "_.acquire(_)" [l, b]
      let b ← (E.W1 n).truth g
      if b = false then no else do
        let x ← finallyX body (do
          let l ← (E.W1 n).attr "_waitpid_lock" o
          do_ (E.W1 n) "_.release()" [l]
          return ())
        rest x) := fun s => by
  have en : (E.W1 n).call "_.acquire(_)" [l, b] = E.acquire "_.acquire(_)" [l, b] := rfl
  have tr : ∀ v s, (E.W1 n).truth v s = (.ok v.truth, s) := fun _ _ => rfl
  have ex : ∀ s : TS X, (do
          let l ← (E.W1 n).attr "_waitpid_lock" o
          do_ (E.W1 n) "_.release()" [l]
          return () : M (TS X) Val Unit) s = (.ok (), { E.other s with held := false }) := fun s => rfl
  rw [bind_run, en]; unfold Thr.acquire
  by_cases c : s.held = true
  · rw [ite_eq_left c]; dsimp only; rw [bind_run, tr]; exact hn s
  · rw [ite_eq_right c]
    rcases E.ans "_.acquire(_)" [l, b] s with ⟨e | v, x⟩
    · exact (Pre.trans (x_quiet s x) (other_mono _)).1
    · dsimp only; rw [bind_run, tr]; dsimp only
      have o1 : Quiet E s (E.other { s with x := x }) := Pre.trans (x_quiet s x) (other_mono _)
      by_cases t : v.truth = true
      · rw [t]; simp only [ite_true, show (Val.bool true).truth = true from rfl, show (Bool.true = Bool.false) = False by simp, ite_false]
        generalize E.other { s with x := x } = s0 at o1
        have m1 : Mono E s { s0 with held := true } := ⟨fun g => ⟨(o1.1.1.good g).one, (o1.1.1.good g).end_⟩, o1.1.1.rc, o1.1.1.log⟩
        have q := h { s0 with held := true } rfl
        have fin : ∀ s2, Calm E { s0 with held := true } s2 → Calm E s { E.other s2 with held := false } := fun s2 q => by
          have m2 := (m1.trans q.1).trans (other_mono (E := E) s2).1.1
          exact ⟨⟨fun g => ⟨(m2.good g).one, (m2.good g).end_⟩, m2.rc, m2.log⟩, by simpa using c⟩
        have z : Calm E s (finallyX body (do
          let l ← (E.W1 n).attr "_waitpid_lock" o
          do_ (E.W1 n) "_.release()" [l]
          return ()) { s0 with held := true }).2 := by
          unfold finallyX
          rcases e : body { s0 with held := true } with ⟨r, s2⟩; rw [e] at q
          dsimp only; rw [ex]; exact fin s2 q
        rw [bind_run]
        rcases e : finallyX body (do
          let l ← (E.W1 n).attr "_waitpid_lock" o
          do_ (E.W1 n) "_.release()" [l]
          return ()) { s0 with held := true } with ⟨y | y, s2⟩ <;> rw [e] at z
        · exact z
        · exact Pre.trans z (hr y s2)
      · have t' : v.truth = false := by simpa using t
        rw [t']; simp only [show (Val.bool false).truth = false from rfl, ite_true, show (Bool.false = Bool.true) = False by simp, ite_false]
        exact Pre.trans o1.1 (hn _)
end

/-! ### The methods -/

theorem internalPoll_calm (a : Val × Option Val × Option Val) : Via (Calm E) (PyLean.CoreLibs.SubprocMod.internalPoll (E.W1 n) a) := by
  have H := nice1 (E := E) (n := n)
  unfold PyLean.CoreLibs.SubprocMod.internalPoll
  refine Via.bind (H.attr _ _).calm fun r => Via.ite (H.attr _ _).calm (Via.bind (H.attr _ _).calm fun l => ?_)
  exact acquire_calm (rest := fun x => if x.isSome = true then return (x.getD (E.W1 n).none) else (E.W1 n).attr "returncode" a.1) (fun s h => askChild_calm _ _ _ h) (Via.pure _) (fun x => Via.ite (Via.pure _) (H.attr _ _).calm) l _ _
theorem ite_calm {α : Type} {s : TS X} {c : Prop} [Decidable c] {a b : M (TS X) Val α} (h : c → Calm E s (a s).2) (h' : ¬c → Calm E s (b s).2) : Calm E s ((if c then a else b) s).2 := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem at_tryOn {α : Type} {s : TS X} {W : World (TS X) Val} {c : String} {g : Val → M (TS X) Val α} {m : M (TS X) Val α} (h : Calm E s (m s).2) (h' : ∀ e, Via (Calm E) (g e)) : Calm E s (tryX m (on W c g) s).2 := by
  unfold tryX on; rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at h
  · dsimp only; by_cases c : W.isExc c x = true
    · rw [ite_eq_left c]; exact Pre.trans h (h' x s1)
    · rw [ite_eq_right c]; exact h
  · exact h
theorem lockedTry_calm (a : Val) : Via (Calm E) (lockedTry (E.W1 n) a) := by
  have H := nice1 (E := E) (n := n)
  have hb : ∀ s : TS X, s.held = true → Calm E s ((do
      let r ← (E.W1 n).attr "returncode" a
      if (E.W1 n).isNone r = false then return true
      else reap (E.W1 n) a ((E.W1 n).glob "os.WNOHANG") true : M (TS X) Val Bool) s).2 := fun s h =>
    at_rc (o := a) rfl h (ite_calm (fun _ => Pre.refl s) fun c => reap_calm _ _ _ ⟨h, by have : ¬s.rc.isNone = false := c; simpa using this⟩)
  have := fun l => acquire_calm (E := E) (n := n) (no := return false) (rest := fun x => return x) hb (Via.pure _) (fun x => Via.pure _) l (.bool false) a
  unfold lockedTry
  refine Via.bind (H.attr _ _).calm fun l s => ?_
  have t := this l s
  have fm : ∀ m : M (TS X) Val Bool, (m >>= fun x => return x) = m := fun m => by funext s; rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
  rw [fm] at t; exact t
theorem afterGone_calm (a b c : Val) : Via (Calm E) (afterGone (E.W1 n) a b c) := by
  have H := nice1 (E := E) (n := n)
  unfold afterGone
  refine Via.bind (H.attr _ _).calm fun l => withE_calm (fun x s h => ?_) l
  refine at_rc (o := a) rfl h (ite_calm (fun _ => ?_) fun c => ?_)
  · exact (Via.bind (H.attr _ _).calm fun _ => Via.pure _ : Via (Calm E) _) s
  · refine at_bind (reap_calm _ _ _ ⟨h, by have : ¬s.rc.isNone = false := c; simpa using this⟩) fun b => ?_
    have : Via (Quiet E) (if b = true then do let r ← (E.W1 n).attr "returncode" a; return (r, true) else do
        let t ← (E.W1 n).call "_time()" []
        let d ← (E.W1 n).call "_ - _" [t, ‹_›]
        let d ← (E.W1 n).call "_ -= _" [‹_›, d]
        return (d, false) : M (TS X) Val (Val × Bool)) := by quiet H
    refine Via.ite (Via.bind (H.attr _ _).calm fun _ => Via.pure _) (Via.calm ?_)
    quiet H
theorem busy_calm (a b c : Val) : Via (Calm E) (busy (E.W1 n) n a b c) := by
  have H := nice1 (E := E) (n := n)
  unfold busy do_
  refine Via.bind (Via.loop (fun d => Via.bind (lockedTry_calm a) fun b' => Via.ite (Via.pure _) (Via.calm ?_)) _ _) fun _ => Via.pure _
  have := q_expired H a b
  quiet H
theorem forever_calm (a : Val) : Via (Calm E) (forever (E.W1 n) n a) := by
  have H := nice1 (E := E) (n := n)
  unfold forever
  refine Via.bind (Via.loop (fun d => Via.bind (H.attr _ _).calm fun r => Via.ite (Via.pure _) (Via.bind (H.attr _ _).calm fun l => Via.bind (withE_calm (fun x s h => ?_) l) fun b => Via.ite (Via.pure _) (Via.pure _))) _ _) fun _ => Via.pure _
  exact at_rc (o := a) rfl h (ite_calm (fun _ => Pre.refl s) fun c => at_bind (reap_calm _ _ _ ⟨h, by have : ¬s.rc.isNone = false := c; simpa using this⟩) fun _ => Via.pure _)
theorem waitInner_calm (a : Val × Val) : Via (Calm E) (waitInner (E.W1 n) n a) := by
  have H := nice1 (E := E) (n := n)
  have h1 := (q_expired H a.1 a.2).calm
  unfold waitInner
  refine Via.bind (H.attr _ _).calm fun r => Via.ite (H.attr _ _).calm (Via.ite (Via.bind (forever_calm _) fun _ => (H.attr _ _).calm) ?_)
  refine Via.bind (H.test _ _).calm fun b => Via.ite (Via.bind h1 fun _ => Via.pure _) ?_
  refine Via.bind (H.call _ (by decide) _).calm fun t => Via.bind (H.call _ (by decide) _).calm fun e2 => Via.bind (q_gone H _ _).calm fun b => ?_
  refine Via.bind (Via.ite (Via.pure _) (afterGone_calm _ _ _)) fun x => Via.ite (Via.pure _) (Via.bind (busy_calm _ _ _) fun _ => (H.attr _ _).calm)
/-- `poll()`, in a world in which `_internal_poll` is right -/
theorem poll_call (a : List Val) : Via (Calm E) ((E.W3 n).call "_.poll()" a) := by
  show Via (Calm E) (PyLean.CoreLibs.SubprocMod.internalPoll (E.W1 n) (arg [arg a 0] 0, none, none))
  exact internalPoll_calm _
theorem kill_calm {s : TS X} (h : E.Alone → s.rc.isNone = true) (a : List Val) : Calm E s ((E.W3 n).call "os.kill(_, _)" a s).2 := by
  show Calm E s (E.ask "os.kill(_, _)" a { s with log := .kill (a.getD 1 .none) :: s.log }).2
  refine Pre.trans (b := { s with log := .kill (a.getD 1 .none) :: s.log }) ⟨⟨fun g => ⟨by have := g.one; simpa [Ev.isSet] using this, fun x y => ?_⟩, fun _ => rfl, List.suffix_cons _ _⟩, rfl⟩ (ask_quiet _ _ _).1
  have := h x; dsimp only at y; rw [y] at this; cases this
theorem sendSignal_calm (a : Val × Val) : Via (Calm E) (sendSignal (E.W3 n) a) := by
  have H := nice3 (E := E) (n := n)
  unfold sendSignal do_
  refine Via.bind (Via.bind (poll_call _) fun _ => Via.pure _) fun _ s => ?_
  have rc : (E.W3 n).attr "returncode" a.1 s = (.ok s.rc, E.other s) := rfl
  rw [bind_run, rc]; dsimp only
  have o := other_mono (E := E) s
  refine Pre.trans o.1 (ite_calm (fun _ => Pre.refl _) fun c => ?_)
  have c' : s.rc.isNone = true := by have : ¬s.rc.isNone = false := c; simpa using this
  have al : E.Alone → (E.other s).rc.isNone = true := fun h => by rw [o.2.2 h]; exact c'
  generalize E.other s = s1 at al
  refine at_tryOn ?_ fun _ => Via.pure _
  have q := H.attr "pid" a.1 s1
  rw [bind_run]; rcases e : (E.W3 n).attr "pid" a.1 s1 with ⟨x | p, s2⟩ <;> rw [e] at q
  · exact q.1
  · exact Pre.trans q.1 (at_bind (at_bind (kill_calm (n := n) (fun h => by have := q.2.2 h; dsimp only at this; rw [this]; exact al h) _) fun _ => Via.pure _) fun _ => Via.pure _)
theorem unit_calm {m : M (TS X) Val Unit} (h : Via (Calm E) m) : Via (Calm E) (unit m) := Via.bind h fun _ => Via.pure _
theorem popenWait_calm (a : Val × Option Val) : Via (Calm E) (popenWait (E.W2 n) a) := by
  have H := nice2 (E := E) (n := n)
  have hw : ∀ a, Via (Calm E) ((E.W2 n).call "_._wait(timeout=_)" a) := fun a => waitInner_calm (n := n) (arg a 0, arg a 1)
  unfold popenWait interrupted do_
  refine Via.bind (q_endOf H _).calm fun t => Via.tryOn (hw _) fun e => Via.bind ?_ fun _ => Via.raise _
  refine Via.bind (H.attr _ _).calm fun x => Via.bind (Via.calm ?_) fun t => Via.bind (H.set _ (by decide) _ _).calm fun _ => Via.tryOn (Via.bind (Via.bind (hw _) fun _ => Via.pure _) fun _ => Via.pure _) fun _ => Via.pure _
  quiet H
theorem send_call (a : List Val) : Via (Calm E) ((E.W4 n).call "_.send_signal(_)" a) := by
  show Via (Calm E) (unit (sendSignal (E.W3 n) (arg a 0, arg a 1)))
  exact unit_calm (sendSignal_calm _)
theorem terminate_calm (a : Val) : Via (Calm E) (PyLean.CoreLibs.SubprocMod.terminate (E.W4 n) a) := by
  unfold PyLean.CoreLibs.SubprocMod.terminate do_
  exact Via.bind (Via.bind (send_call _) fun _ => Via.pure _) fun _ => Via.pure _
theorem killIt_calm (a : Val) : Via (Calm E) (killIt (E.W4 n) a) := by
  unfold killIt do_
  exact Via.bind (Via.bind (send_call _) fun _ => Via.pure _) fun _ => Via.pure _
theorem popenPoll_calm (a : Val) : Via (Calm E) (popenPoll (E.W2 n) a) := by
  unfold popenPoll
  show Via (Calm E) (PyLean.CoreLibs.SubprocMod.internalPoll (E.W1 n) (arg [a] 0, none, none))
  exact internalPoll_calm _
theorem op_calm (self : Val) (o : Op) : Via (Calm E) (o.run E n self) := by
  unfold Op.run
  cases o with
  | poll => exact popenPoll_calm _
  | internalPoll d f => exact internalPoll_calm _
  | wait t => exact popenWait_calm _
  | send g => exact unit_calm (sendSignal_calm _)
  | terminate => exact unit_calm (terminate_calm _)
  | kill => exact unit_calm (killIt_calm _)
theorem ops_calm (self : Val) (l : List Op) : ∀ s, Calm E s (runOps E n self l s) := by
  induction l with
  | nil => exact fun s => Pre.refl s
  | cons o l ih => exact fun s => Pre.trans (op_calm self o s) (ih _)

/-! ### The law -/

def kills (l : List Ev) : Nat := (l.filter fun e => !e.isSet).length
def sets (l : List Ev) : Nat := (l.filter Ev.isSet).length
/-- The object after `__init__` -/
def fresh_ (x : X) : TS X := ⟨.none, false, [], x⟩
/-- Any calls `l` of the methods on a new object, and any more calls `l'` after them, each one also when the one before raised: `returncode` is set at most once in all, by this thread or by another one, and if it is not None after `l`, it is the same after `l'`. If there is no other thread that sets it, `os.kill` is
not called any more from then on. `runs` is what the calls do. -/
def ReturncodeLaw (runs : ∀ {X : Type}, Thr X → Nat → Val → List Op → TS X → TS X) : Prop := ∀ {X : Type} (E : Thr X) (n : Nat) (self : Val) (l l' : List Op) (x : X),
  let a := runs E n self l (fresh_ x); let b := runs E n self l' a
  sets b.log ≤ 1 ∧ (a.rc.isNone = false → b.rc = a.rc) ∧ (E.Alone → a.rc.isNone = false → kills b.log = kills a.log)
def ReturncodeOnce : Prop := ReturncodeLaw fun E n => runOps E n
theorem returncodeLaw_proven : ReturncodeOnce := by
  intro X E n self l l' x
  dsimp only
  have A := ops_calm (E := E) (n := n) self l (fresh_ x)
  have B := ops_calm (E := E) (n := n) self l' (runOps E n self l (fresh_ x))
  have g0 : Good E (fresh_ x) := ⟨rfl, fun _ h => by cases h⟩
  have ga := A.1.good g0
  have gb := B.1.good ga
  generalize runOps E n self l (fresh_ x) = a at *
  generalize runOps E n self l' a = b at *
  refine ⟨by have := gb.one; unfold sets; rw [this]; split <;> decide, B.1.rc, fun al h => ?_⟩
  obtain ⟨v, t, ea⟩ := ga.end_ al h
  obtain ⟨w, u, eb⟩ := gb.end_ al (by rw [B.1.rc h]; exact h)
  obtain ⟨p, ep⟩ := B.1.log
  have ob := gb.one
  rw [B.1.rc h, h] at ob
  rw [ea, eb] at ep
  cases p with
  | nil => rw [ea, eb]; exact congrArg kills ep.symm
  | cons q p =>
    exfalso
    injection ep with e1 e2
    rw [eb, ← e2] at ob
    simp [List.filter, Ev.isSet, List.filter_append] at ob

/-- `_internal_poll` that does not look at `returncode` again when it has the lock -/
def pollRace (W : World (TS X) Val) (self : Val) : M (TS X) Val Val := do
  let r ← W.attr "returncode" self
  if W.isNone r = false then W.attr "returncode" self
  else do
    let l ← W.attr "_waitpid_lock" self
    let g ← W.call "_.acquire(_)" [l, W.bool false]
    let b ← W.truth g
    if b = false then return W.none
    else do
      let p ← W.attr "pid" self
      let p ← W.call "_.waitpid(_, _)" [W.glob "_del_safe", p, W.none]
      let p ← W.pair p
      do_ W "_._handle_exitstatus(_)" [self, p.2]
      do_ W "_.release()" [l]
      W.attr "returncode" self
/-- `send_signal` that does not look at `returncode` -/
def sendBlind (W : World (TS X) Val) (self sig : Val) : M (TS X) Val Unit := do
  do_ W "_.poll()" [self]
  let p ← W.attr "pid" self
  do_ W "os.kill(_, _)" [p, sig]
def runsRace (E : Thr X) (n : Nat) (self : Val) (l : List Op) (s : TS X) : TS X := l.foldl (fun s o => ((match o with | .poll => pollRace (E.W1 n) self | o => o.run E n self : M (TS X) Val Val) s).2) s
def runsBlind (E : Thr X) (n : Nat) (self : Val) (l : List Op) (s : TS X) : TS X := l.foldl (fun s o => ((match o with | .send g => unit (sendBlind (E.W3 n) self g) | o => o.run E n self : M (TS X) Val Val) s).2) s
/-- The child has ended with 3; another thread sets `returncode` as soon as it can if `t` is true. -/
def ended3 (t : Bool) : Thr Unit where
  ans m _ _ := (.ok (if m = "_.acquire(_)" then .bool true else if m = "_.waitpid(_, _)" then .tup [.int 1, .int 768] else if m = "_.waitstatus_to_exitcode(_)" then .int 3 else .none), ())
  yes _ _ _ := (.ok true, ())
  isA _ _ := false
  J _ := if t = true then some (.int 3) else none
theorem returncodeLaw_wrong1 : ¬ReturncodeLaw fun E n => runsRace E n := by
  intro h
  exact absurd (h (ended3 true) 5 .none [.poll] [] ()).1 (by decide +kernel)
theorem returncodeLaw_wrong2 : ¬ReturncodeLaw fun E n => runsBlind E n := by
  intro h
  exact absurd ((h (ended3 false) 5 .none [.poll] [.send .none] ()).2.2 (fun _ => rfl) (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.SubprocMod
