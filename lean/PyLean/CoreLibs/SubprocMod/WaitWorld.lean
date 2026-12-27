import PyLean.CoreLibs.SubprocMod.Posix
import PyLean.CoreLibs.SubprocMod.Popen
import PyLean.CoreLibs.SubprocMod.Run
import PyLean.CoreLibs.EmailMod.LawWorld

/-!
The world for the law of `returncode`: one `Popen` object whose child has been started, with its lock, and other threads. Every answer of the system, of a comparison and of an attribute that is not `returncode` or the lock is arbitrary, and so is each exception. At each step while this thread does not hold the lock another one can set `returncode`, if it is None. The methods that call each other run their mirrored bodies.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise finallyX)

/-- `returncode` gets a value that is not None, or `os.kill` is called. -/
inductive Ev where
  | set (v : Val)
  | kill (sig : Val)
def Ev.isSet : Ev → Bool | .set _ => true | _ => false
/-- `log` has the newest event first. -/
structure TS (X : Type) where
  rc : Val
  held : Bool
  log : List Ev
  x : X
variable {X : Type}
/-- The outside: `ans` gives the value or exception of a step, `yes` that of a comparison, `isA` says which `except` an exception fits, and `J` is what another thread sets. -/
structure Thr (X : Type) where
  ans : String → List Val → TS X → Except Val Val × X
  yes : String → List Val → TS X → Except Val Bool × X
  isA : String → Val → Bool
  J : TS X → Option Val
def TS.put (s : TS X) (v : Val) : TS X := if v.isNone = true then { s with rc := v } else { s with rc := v, log := .set v :: s.log }
/-- What another thread does between two steps -/
def Thr.other (E : Thr X) (s : TS X) : TS X := if s.held = false ∧ s.rc.isNone = true then match E.J s with | some v => s.put v | none => s else s
/-- There is no other thread that sets it. -/
def Thr.Alone (E : Thr X) : Prop := ∀ s, E.J s = none
def Thr.ask (E : Thr X) (n : String) (a : List Val) : M (TS X) Val Val := fun s => let r := E.ans n a s; (r.1, E.other { s with x := r.2 })
/-- The lock: `acquire(False)` gives False if this thread has it, and else what `ans` says; `with` waits until it is free, and for ever if this thread has it. -/
def Thr.acquire (E : Thr X) (n : String) (a : List Val) : M (TS X) Val Val := fun s => if s.held = true then (.ok (.bool false), s) else match E.ans n a s with
    | (.ok v, x) => (.ok (.bool v.truth), if v.truth = true then { E.other { s with x } with held := true } else E.other { s with x })
    | (.error e, x) => (.error e, E.other { s with x })
def release : M (TS X) Val Val := fun s => (.ok .none, { s with held := false })
def Thr.enter (E : Thr X) : M (TS X) Val Val := fun s => if s.held = true then (.error (.exc "hang" []), s) else (.ok .none, { E.other s with held := true })
def Thr.killed (E : Thr X) (n : String) (a : List Val) : M (TS X) Val Val := fun s => E.ask n a { s with log := .kill (a.getD 1 .none) :: s.log }
def Thr.call (E : Thr X) (n : String) (a : List Val) : M (TS X) Val Val :=
  if n = "_.acquire(_)" then E.acquire n a
  else if n = "_.release()" ∨ n = "_.__exit__(_)" then release
  else if n = "_.__enter__()" then E.enter
  else if n = "os.kill(_, _)" then E.killed n a
  else E.ask n a
def Thr.see (E : Thr X) (f : TS X → Val) : M (TS X) Val Val := fun s => (.ok (f s), E.other s)
def Thr.attr (E : Thr X) (n : String) (o : Val) : M (TS X) Val Val :=
  if n = "returncode" then E.see (·.rc) else if n = "_waitpid_lock" then E.see (fun _ => .obj "lock") else E.ask n [o]
def putM (v : Val) : M (TS X) Val Unit := fun s => (.ok (), s.put v)
def Thr.W0 (E : Thr X) : World (TS X) Val where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob := .obj
  clo := .clo
  exc := .exc
  isNone := Val.isNone
  isNone_none := rfl
  same _ _ := false
  isExc := E.isA
  attr := E.attr
  setattr n o v := if n = "returncode" then putM v else do let _ ← E.ask n [o, v]
  call := E.call
  num _ _ := raise (.exc "TypeError" [])
  test n a := fun s => let r := E.yes n a s; (r.1, E.other { s with x := r.2 })
  callKw _ _ _ := raise (.exc "TypeError" [])
  truth o := pure o.truth
  text _ := raise (.exc "TypeError" [])
  repr _ := raise (.exc "TypeError" [])
  items _ := raise (.exc "TypeError" [])
  pair o := match o with | .tup [a, b] => pure (a, b) | _ => raise (.exc "ValueError" [])
  triple _ := raise (.exc "ValueError" [])
  next _ := raise (.exc "TypeError" [])
  out := .exc "out of fuel" []
/-- A world in which one more call runs a body -/
def tie {U : Type} (W : World U Val) (n : String) (f : List Val → M U Val Val) : World U Val := { W with call := fun m a => if m = n then f a else W.call m a }
def arg (a : List Val) (i : Nat) : Val := a.getD i .none
def unit (m : M (TS X) Val Unit) : M (TS X) Val Val := do m; return .none
variable (E : Thr X) (n : Nat)
/-- With `_deadline_remaining`, `_handle_exitstatus`, `_try_wait`, `_wait_pidfd` and `_wait_kqueue` -/
def Thr.WR : World (TS X) Val := tie E.W0 "_deadline_remaining(_)" fun a => deadlineRemaining E.W0 (arg a 0)
def Thr.W1 : World (TS X) Val := tie (tie (tie (tie E.WR "_._handle_exitstatus(_)" fun a => unit (handleExit E.W0 (arg a 0, arg a 1, none))) "_._try_wait(_)" fun a => tryWait E.W0 (arg a 0, arg a 1))
  "_._wait_pidfd(_)" fun a => waitPidfd E.WR n (arg a 0, arg a 1)) "_._wait_kqueue(_)" fun a => waitKqueue E.WR n (arg a 0, arg a 1)
/-- With `_wait` and `_internal_poll` -/
def Thr.W2 : World (TS X) Val := tie (tie (E.W1 n) "_._wait(timeout=_)" fun a => waitInner (E.W1 n) n (arg a 0, arg a 1)) "_._internal_poll()" fun a => internalPoll (E.W1 n) (arg a 0, none, none)
def Thr.W3 : World (TS X) Val := tie (E.W2 n) "_.poll()" fun a => popenPoll (E.W2 n) (arg a 0)
def Thr.W4 : World (TS X) Val := tie (E.W3 n) "_.send_signal(_)" fun a => unit (sendSignal (E.W3 n) (arg a 0, arg a 1))
/-- What a program can call; `_internal_poll` with a `_deadstate` is what `__del__` and `_cleanup` do. -/
inductive Op where
  | poll
  | internalPoll (dead safe : Option Val)
  | wait (timeout : Option Val)
  | send (sig : Val)
  | terminate
  | kill
def Op.run (o : Op) (self : Val) : M (TS X) Val Val := match o with
  | .poll => popenPoll (E.W2 n) self
  | .internalPoll d f => PyLean.CoreLibs.SubprocMod.internalPoll (E.W1 n) (self, d, f)
  | .wait t => popenWait (E.W2 n) (self, t)
  | .send g => unit (sendSignal (E.W3 n) (self, g))
  | .terminate => unit (PyLean.CoreLibs.SubprocMod.terminate (E.W4 n) self)
  | .kill => unit (killIt (E.W4 n) self)
/-- One call after the other, also after an exception -/
def runOps (self : Val) (l : List Op) (s : TS X) : TS X := l.foldl (fun s o => (o.run E n self s).2) s

/-! ### Relations between the state before and after -/

structure Good (s : TS X) : Prop where
  one : (s.log.filter Ev.isSet).length = if s.rc.isNone = true then 0 else 1
  end_ : E.Alone → s.rc.isNone = false → ∃ v t, s.log = .set v :: t
structure Mono (s s' : TS X) : Prop where
  good : Good E s → Good E s'
  rc : s.rc.isNone = false → s'.rc = s.rc
  log : s.log <:+ s'.log
/-- What a body does -/
def Calm (s s' : TS X) : Prop := Mono E s s' ∧ s'.held = s.held
/-- What everything does that does not set `returncode` itself -/
def Quiet (s s' : TS X) : Prop := Calm E s s' ∧ (s.held = true → s'.rc = s.rc) ∧ (E.Alone → s'.rc = s.rc)
class Pre (R : TS X → TS X → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c
variable {E} {n}
theorem Mono.refl (s : TS X) : Mono E s s := ⟨id, fun _ => rfl, List.suffix_refl _⟩
theorem Mono.trans {a b c : TS X} (h : Mono E a b) (h' : Mono E b c) : Mono E a c := ⟨fun g => h'.good (h.good g), fun e => (h'.rc (by rw [h.rc e]; exact e)).trans (h.rc e), h.log.trans h'.log⟩
instance : Pre (Calm E) := ⟨fun s => ⟨.refl s, rfl⟩, fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩
instance : Pre (Quiet E) := ⟨fun s => ⟨Pre.refl s, fun _ => rfl, fun _ => rfl⟩, fun h h' => ⟨Pre.trans h.1 h'.1, fun e => (h'.2.1 (h.1.2.trans e)).trans (h.2.1 e), fun e => (h'.2.2 e).trans (h.2.2 e)⟩⟩
theorem put_mono {s : TS X} (h : s.rc.isNone = true) (v : Val) : Calm E s (s.put v) := by
  unfold TS.put; split
  · rename_i e
    exact ⟨⟨fun g => ⟨by have := g.one; rw [h] at this; dsimp only; rw [e]; exact this, fun _ x => by dsimp only at x; rw [e] at x; cases x⟩, fun x => absurd x (by rw [h]; decide), List.suffix_refl _⟩, rfl⟩
  · rename_i e
    refine ⟨⟨fun g => ⟨?_, fun _ _ => ⟨v, s.log, rfl⟩⟩, fun x => absurd x (by rw [h]; decide), List.suffix_cons _ _⟩, rfl⟩
    have := g.one
    rw [h] at this; simp only [ite_true] at this
    simp [List.filter, Ev.isSet, e, this]
theorem other_mono (s : TS X) : Quiet E s (E.other s) := by
  unfold Thr.other; split
  · rename_i h
    split
    · rename_i v e
      exact ⟨put_mono h.2 v, fun x => (by rw [h.1] at x; cases x), fun a => by rw [a s] at e; cases e⟩
    · exact Pre.refl s
  · exact Pre.refl s
theorem x_quiet (s : TS X) (x : X) : Quiet E s { s with x := x } := ⟨⟨⟨fun g => ⟨g.one, g.end_⟩, fun _ => rfl, List.suffix_refl _⟩, rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- In each outcome the state after `m` is in the relation to that before. -/
def Via (R : TS X → TS X → Prop) {α : Type} (m : M (TS X) Val α) : Prop := ∀ s, R s (m s).2
section
variable {R : TS X → TS X → Prop} [P : Pre R] {α β γ : Type}
theorem Via.pure (a : α) : Via R (pure a : M (TS X) Val α) := fun s => P.refl s
theorem Via.raise (e : Val) : Via R (raise e : M (TS X) Val α) := fun s => P.refl s
theorem Via.bind {m : M (TS X) Val α} {f : α → M (TS X) Val β} (h : Via R m) (h' : ∀ a, Via R (f a)) : Via R (m >>= f) := fun s => by
  have := h s
  rw [bind_run]; rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at this
  · exact this
  · exact P.trans this (h' a s1)
theorem Via.ite {c : Prop} [Decidable c] {a b : M (TS X) Val α} (h : Via R a) (h' : Via R b) : Via R (if c then a else b) := by split <;> assumption
theorem Via.tryOn {W : World (TS X) Val} {c : String} {g : Val → M (TS X) Val α} {m : M (TS X) Val α} (h : Via R m) (h' : ∀ e, Via R (g e)) : Via R (tryX m (on W c g)) := fun s => by
  have := h s
  unfold tryX on; rcases e : m s with ⟨x | a, s1⟩ <;> rw [e] at this
  · dsimp only; by_cases c : W.isExc c x = true
    · rw [ite_eq_left c]; exact P.trans this (h' x s1)
    · rw [ite_eq_right c]; exact this
  · exact this
theorem Via.fin {m : M (TS X) Val α} {c : M (TS X) Val Unit} (h : Via R m) (h' : Via R c) : Via R (finallyX m c) := fun s => by
  have := h s
  unfold finallyX; rcases e : m s with ⟨r, s1⟩; rw [e] at this
  have q := h' s1
  dsimp only; rcases e' : c s1 with ⟨x | a, s2⟩ <;> rw [e'] at q <;> exact P.trans this q
theorem Via.loop {W : World (TS X) Val} {body : β → M (TS X) Val (β ⊕ γ)} (h : ∀ b, Via R (body b)) : ∀ n b, Via R (whileX W body n b)
  | 0, b => Via.raise _
  | n + 1, b => by
    unfold whileX
    refine Via.bind (h b) fun r => ?_
    cases r with
    | inl b => exact Via.loop h n b
    | inr c => exact Via.pure c
end
theorem Via.calm {α : Type} {m : M (TS X) Val α} (h : Via (Quiet E) m) : Via (Calm E) m := fun s => (h s).1
theorem ask_quiet (m : String) (a : List Val) : Via (Quiet E) (E.ask m a) := fun s => Pre.trans (x_quiet s _) (other_mono _)
theorem attr_quiet (m : String) (o : Val) : Via (Quiet E) (E.attr m o) := by
  unfold Thr.attr; split
  · exact fun s => other_mono s
  · split
    · exact fun s => other_mono s
    · exact ask_quiet m _
theorem test_quiet (m : String) (a : List Val) : Via (Quiet E) (E.W0.test m a) := fun s => Pre.trans (x_quiet s _) (other_mono _)
theorem set_quiet {m : String} (h : m ≠ "returncode") (o v : Val) : Via (Quiet E) (E.W0.setattr m o v) := by
  show Via _ (if m = "returncode" then _ else _); rw [ite_eq_right h]
  exact Via.bind (ask_quiet _ _) fun _ => Via.pure _
theorem truth_quiet (o : Val) : Via (Quiet E) (E.W0.truth o) := Via.pure _
theorem pair_quiet (o : Val) : Via (Quiet E) (E.W0.pair o) := by
  show Via _ (match o with | .tup [a, b] => pure (a, b) | _ => raise _); split
  · exact Via.pure _
  · exact Via.raise _
/-- The names of the calls that do something to the lock or to the log -/
def special : List String := ["_.acquire(_)", "_.release()", "_.__exit__(_)", "_.__enter__()", "os.kill(_, _)"]
theorem call_plain {m : String} (h : m ∉ special) (a : List Val) : E.call m a = E.ask m a := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold Thr.call
  rw [ite_eq_right h.1, ite_eq_right (by rintro (x | x); exact h.2.1 x; exact h.2.2.1 x), ite_eq_right h.2.2.2.1, ite_eq_right h.2.2.2.2]
theorem call_quiet {m : String} (h : m ∉ special) (a : List Val) : Via (Quiet E) (E.W0.call m a) := by
  show Via _ (E.call m a); rw [call_plain h]; exact ask_quiet m a
end PyLean.CoreLibs.SubprocMod
