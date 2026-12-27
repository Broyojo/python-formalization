import PyLean.TextLibs.Lg.Fmt
import PyLean.TextLibs.Lg.Hand
import PyLean.TextLibs.Lg.Logger
import PyLean.TextLibs.Lg.Conf

/-!
Every lock that a function of Lib/logging/__init__.py takes is given back, in each outcome. `cnt W` is the outside `W` with a count: `with lock:` adds one when `__enter__` succeeds and takes one away when `__exit__` is called; `acquire()` adds one and
`release()` takes one away when they are called. Any other step, a handler or a filter that runs included, is taken to give back what it takes itself.
-/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over fmt join oneOf)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

section
variable {U O α β γ : Type}
def weight (n : String) (ok : Bool) : Int := if n = "_.__enter__()" then (if ok then 1 else 0) else if n = "_.__exit__()" then -1 else if n = "_.acquire()" then 1 else if n = "_.release()" then -1 else 0
def cnt (W : World U O) : World (U × Int) O := { W.with Int with
  call := fun n a s => let r := W.call n a s.1; (r.1, (r.2, s.2 + weight n (match r.1 with | .ok _ => true | .error _ => false))) }
/-- The count is the same after `m`, in each outcome. -/
def Bal (m : M (U × Int) O α) : Prop := ∀ s, (m s).2.2 = s.2
theorem bal_pure (a : α) : Bal (pure a : M (U × Int) O α) := fun _ => rfl
theorem bal_raise (e : O) : Bal (raise e : M (U × Int) O α) := fun _ => rfl
theorem bal_low (m : M U O α) : Bal (low m : M (U × Int) O α) := fun _ => rfl
/-- The count is `d` more after `m`, in each outcome. -/
def By (d : Int) (m : M (U × Int) O α) : Prop := ∀ s, (m s).2.2 = s.2 + d
theorem by_bal {m : M (U × Int) O α} : By 0 m ↔ Bal m := ⟨fun h s => (h s).trans (Int.add_zero _), fun h s => (h s).trans (Int.add_zero _).symm⟩
theorem by_bind {d : Int} {m : M (U × Int) O α} {f : α → M (U × Int) O β} (h : By d m) (h' : ∀ a, Bal (f a)) : By d (m >>= f) := fun s => by
  rw [bind_run]; have := h s; revert this; rcases m s with ⟨e | a, s1⟩ <;> intro this
  · exact this
  · exact (h' a s1).trans this
theorem bal_bind {m : M (U × Int) O α} {f : α → M (U × Int) O β} (h : Bal m) (h' : ∀ a, Bal (f a)) : Bal (m >>= f) := by_bal.1 (by_bind (by_bal.2 h) h')
theorem bal_ite {c : Prop} [Decidable c] {a b : M (U × Int) O α} (h : Bal a) (h' : Bal b) : Bal (if c then a else b) := by split; exact h; exact h'
theorem by_tryX {d : Int} {m : M (U × Int) O α} {g : O → Option (M (U × Int) O α)} (h : By d m) (h' : ∀ e x, g e = some x → Bal x) : By d (tryX m g) := fun s => by
  unfold tryX; have := h s; revert this; rcases m s with ⟨e | a, s1⟩ <;> intro this
  · dsimp only; cases hg : g e with
    | none => exact this
    | some x => exact (h' e x hg s1).trans this
  · exact this
theorem bal_tryX {m : M (U × Int) O α} {g : O → Option (M (U × Int) O α)} (h : Bal m) (h' : ∀ e x, g e = some x → Bal x) : Bal (tryX m g) := by_bal.1 (by_tryX (by_bal.2 h) h')
theorem by_finally {d d' : Int} {m : M (U × Int) O α} {c : M (U × Int) O Unit} (h : By d m) (h' : By d' c) : By (d + d') (finallyX m c) := fun s => by
  have := h s; unfold finallyX; revert this; rcases m s with ⟨e | a, s1⟩ <;> intro this <;> dsimp only at this ⊢ <;> have k := h' s1 <;> revert k <;> rcases c s1 with ⟨e' | x, s2⟩ <;> intro k <;> dsimp only at k ⊢ <;> omega
theorem bal_finally {m : M (U × Int) O α} {c : M (U × Int) O Unit} (h : Bal m) (h' : Bal c) : Bal (finallyX m c) := by_bal.1 (by_finally (d := 0) (d' := 0) (by_bal.2 h) (by_bal.2 h'))
variable (W : World U O)
theorem by_do {n : String} {a : List O} {d : Int} (h : ∀ b, weight n b = d) : By d (do_ (cnt W) n a) := by
  unfold do_; exact by_bind (fun s => by show s.2 + weight n _ = _; rw [h]) fun _ => bal_pure _
theorem bal_call {n : String} {a : List O} (h : ∀ b, weight n b = 0) : Bal ((cnt W).call n a) := fun s => by show s.2 + weight n _ = s.2; rw [h, Int.add_zero]
theorem bal_with {m : O} {body : O → M (U × Int) O α} (h : ∀ f, Bal (body f)) : Bal (withX (cnt W) m body) := fun s => by
  unfold withX; rw [bind_run]
  have e : (cnt W).call "_.__enter__()" [m] s = (match W.call "_.__enter__()" [m] s.1 with | (.ok f, s1) => (.ok f, (s1, s.2 + 1)) | (.error e, s1) => (.error e, (s1, s.2 + 0))) := by
    show (let r := W.call "_.__enter__()" [m] s.1; (_, _) : _ × _) = _
    rcases W.call "_.__enter__()" [m] s.1 with ⟨e | f, s1⟩ <;> rfl
  rw [e]; rcases W.call "_.__enter__()" [m] s.1 with ⟨e | f, s1⟩
  · exact Int.add_zero _
  · have := by_finally (by_bal.2 (h f)) (by_do W (n := "_.__exit__()") (a := [m]) (d := -1) (by decide)) (s1, s.2 + 1)
    dsimp only at this ⊢; rw [this]; omega
theorem bal_while {body : β → M (U × Int) O (β ⊕ γ)} (h : ∀ b, Bal (body b)) : ∀ n b, Bal (whileX (cnt W) body n b)
  | 0, _ => bal_raise _
  | n + 1, b => by unfold whileX; exact bal_bind (h b) fun x => by cases x; exact bal_while h n _; exact bal_pure _
theorem bal_seek {body : β → γ → M (U × Int) O (β ⊕ α)} (h : ∀ b x, Bal (body b x)) : ∀ l b, Bal (seekX body l b)
  | [], _ => bal_pure _
  | x :: r, b => by unfold seekX; exact bal_bind (h b x) fun y => by cases y; exact bal_seek h r _; exact bal_pure _
theorem bal_over {n : Nat} {o : O} {b : β} {body : β → O → M (U × Int) O β} (h : ∀ b x, Bal (body b x)) : Bal (over (cnt W) n o b body) := by
  unfold over forX; exact bal_bind (bal_call W (by decide)) fun it => bal_while W (fun b => bal_bind (bal_low _) fun x => by cases x; exact bal_pure _; exact bal_bind (h b _) fun _ => bal_pure _) n b
theorem bal_on {c : String} {g : O → M (U × Int) O α} (h : ∀ e, Bal (g e)) : ∀ e x, on (cnt W) c g e = some x → Bal x := fun e x hx => by unfold on at hx; split at hx; cases hx; exact h e; cases hx
theorem bal_onAny {l : List String} {g : O → M (U × Int) O α} (h : ∀ e, Bal (g e)) : ∀ e x, onAny (cnt W) l g e = some x → Bal x := fun e x hx => by unfold onAny at hx; split at hx; cases hx; exact h e; cases hx
theorem bal_onAll {g : O → M (U × Int) O α} (h : ∀ e, Bal (g e)) : ∀ e x, onAll g e = some x → Bal x := fun e x hx => by cases hx; exact h e
end
/-- Goes through a body. -/
macro "bal" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [locked, do_, asks, putLevel, now, nowIs, andM, orM, orV, fail, failF, fmt, join, className, oneOf, $l,*]
  repeat' (first
    | exact bal_pure _ | exact bal_raise _ | exact bal_low _ | exact bal_call _ (by decide)
    | (refine bal_with _ fun _ => ?_) | (refine bal_over _ fun _ _ => ?_) | (refine bal_while _ (fun _ => ?_) _ _) | (refine bal_seek (fun _ _ => ?_) _ _)
    | (refine bal_tryX ?_ (bal_on _ fun _ => ?_)) | (refine bal_tryX ?_ (bal_onAny _ fun _ => ?_)) | (refine bal_tryX ?_ (bal_onAll fun _ => ?_)) | (refine bal_finally ?_ ?_)
    | (refine bal_bind ?_ fun _ => ?_) | (refine bal_ite ?_ ?_) | split)))
section
variable {U O : Type} (W : World U O)
theorem bal_addLevelName (a) : Bal (addLevelName (cnt W) a) := by unfold addLevelName; bal []
theorem bal_registerFork (a) : Bal (registerFork (cnt W) a) := by unfold registerFork; bal []
theorem bal_removeRef (a) : Bal (removeRef (cnt W) a) := by unfold removeRef; bal []
theorem bal_addRef (a) : Bal (addRef (cnt W) a) := by unfold addRef; bal []
theorem bal_setName (a) : Bal (setName (cnt W) a) := by unfold setName; bal []
theorem bal_handle (a) : Bal (handlerHandle (cnt W) a) := by unfold handlerHandle; bal []
theorem bal_close (a) : Bal (handlerClose (cnt W) a) := by unfold handlerClose; bal []
theorem bal_flush (a) : Bal (streamFlush (cnt W) a) := by unfold streamFlush; bal []
theorem bal_setStream (a) : Bal (setStream (cnt W) a) := by unfold setStream; bal []
theorem bal_fileClose (a) : Bal (fileClose (cnt W) a) := by unfold fileClose; bal [dropStream]
theorem bal_getLogger (a) : Bal (getLogger_ (cnt W) a) := by unfold getLogger_; bal [newLogger]
theorem bal_clearCache (n a) : Bal (clearCache (cnt W) n a) := by unfold clearCache; bal []
theorem bal_addHandler (a) : Bal (addHandler (cnt W) a) := by unfold addHandler; bal []
theorem bal_removeHandler (a) : Bal (removeHandler (cnt W) a) := by unfold removeHandler; bal []
theorem bal_enabled (a) : Bal (isEnabledFor (cnt W) a) := by unfold isEnabledFor; bal []
theorem bal_children (n a) : Bal (getChildren (cnt W) n a) := by unfold getChildren; bal [isChild, hierLevel]
theorem bal_findCaller (n a) : Bal (findCaller (cnt W) n a) := by unfold findCaller; bal [callerFrame, stackText]
theorem bal_clash (k h) : Bal (clash (cnt W) k h) := by unfold clash; bal [given]
theorem bal_makeHandler (k e r) : Bal (makeHandler (cnt W) k e r) := by unfold makeHandler; bal [pop]
theorem bal_makeFormatter (k) : Bal (makeFormatter (cnt W) k) := by unfold makeFormatter; bal [pop, given]
theorem bal_hang (f x) : Bal (hang (cnt W) f x) := by unfold hang; bal []
theorem bal_dropAll (n) : Bal (dropAll (cnt W) n) := by unfold dropAll; bal []
theorem bal_configure (n k e r) : Bal (configure (cnt W) n k e r) := by
  unfold configure
  have rest : Bal (do
      let level ← pop (cnt W) k "level" (cnt W).none
      if (cnt W).isNone level = false then do_ (cnt W) "_.setLevel(_)" [(cnt W).glob "root", level]
      if (← (cnt W).truth k) = true then failF (cnt W) "ValueError" "Unrecognised argument(s): %s" (← join (cnt W) ", " (← (cnt W).call "_.keys()" [k])) : M (U × Int) O Unit) := by bal [pop]
  refine bal_bind (by bal [pop]) fun l => bal_bind (bal_clash W _ _) fun _ => bal_ite ?_ ?_
  · exact bal_bind (bal_makeHandler W _ _ _) fun _ => bal_bind (bal_makeFormatter W _) fun _ => bal_bind (bal_hang W _ _) fun _ => rest
  · exact bal_bind (bal_makeFormatter W _) fun _ => bal_bind (bal_over W fun _ _ => bal_hang W _ _) fun _ => rest
theorem bal_config (n a) : Bal (basicConfig (cnt W) n a) := by
  have conf : ∀ E R, Bal (do if (← bare (cnt W)) = true then configure (cnt W) n a E R : M (U × Int) O Unit) := fun E R => bal_bind (by bal [bare]) fun _ => bal_ite (bal_configure W _ _ _ _) (bal_pure _)
  unfold basicConfig locked
  exact bal_with W fun _ => bal_bind (by bal [pop]) fun _ => bal_bind (by bal [pop]) fun _ => bal_bind (by bal [pop]) fun _ => bal_bind (bal_low _) fun _ =>
    bal_ite (bal_bind (bal_dropAll W _) fun _ => conf _ _) (conf _ _)
/-- One handler of `shutdown`: `release` is called once for the one call of `acquire`, also when that raises. -/
theorem bal_shutOne (x : O) : Bal (shutOne (cnt W) x) := by
  have rest : Bal (do
      if (← asks (cnt W) "getattr(_, 'flushOnClose', True)" [x]) = true then do_ (cnt W) "_.flush()" [x]
      do_ (cnt W) "_.close()" [x] : M (U × Int) O Unit) := by bal []
  have all := by_finally (by_tryX (by_bind (by_do W (n := "_.acquire()") (a := [x]) (d := 1) (by decide)) fun _ => rest) (bal_onAny W (l := ["OSError", "ValueError"]) (g := fun _ => pure ()) fun _ => bal_pure _))
    (by_do W (n := "_.release()") (a := [x]) (d := -1) (by decide))
  exact by_bal.1 all
/-- `_prepareFork` keeps the lock when it returns, and has given it back when it raises; `_afterFork` gives it back. -/
theorem by_prepare (s : U × Int) : (prepareFork (cnt W) () s).2.2 = s.2 + (match (prepareFork (cnt W) () s).1 with | .ok _ => 1 | .error _ => 0) := by
  unfold prepareFork tryX onAll
  have a := by_do W (n := "_.acquire()") (a := [(cnt W).glob "_lock"]) (d := 1) (by decide) s; revert a
  rcases do_ (cnt W) "_.acquire()" [(cnt W).glob "_lock"] s with ⟨e | a, s1⟩ <;> intro a
  · dsimp only at a ⊢; rw [bind_run]
    have b := by_do W (n := "_.release()") (a := [(cnt W).glob "_lock"]) (d := -1) (by decide) s1; revert b
    rcases do_ (cnt W) "_.release()" [(cnt W).glob "_lock"] s1 with ⟨e | b, s2⟩ <;> intro b
    · dsimp only at b ⊢; omega
    · show s2.2 = s.2 + 0; dsimp only at b; omega
  · exact a
theorem by_after : By (-1) (afterFork (cnt W) ()) := by unfold afterFork; exact by_do W (by decide)
theorem bal_shutdown (n a) : Bal (shutdown (cnt W) n a) := by
  unfold shutdown; refine bal_bind (bal_call W (by decide)) fun _ => bal_bind (bal_call W (by decide)) fun _ => bal_over W fun _ _ => bal_tryX ?_ (bal_onAll fun _ => ?_)
  · refine bal_bind (bal_call W (by decide)) fun _ => bal_bind (bal_low _) fun _ => bal_ite (bal_shutOne W _) (bal_pure _)
  · bal []
end
/-- For every outside, and in each outcome: the lock that is taken is given back. For `shutdown`, `release` is called once for each call of `acquire`. `_prepareFork` alone returns with the lock, for `_afterFork` to give back; when it raises it has given it back. -/
def LockLaw : Prop := ∀ {U O : Type} (W : World U O), (∀ a, Bal (addLevelName (cnt W) a)) ∧ (∀ a, Bal (registerFork (cnt W) a)) ∧ (∀ a, Bal (removeRef (cnt W) a)) ∧ (∀ a, Bal (addRef (cnt W) a)) ∧ (∀ a, Bal (setName (cnt W) a)) ∧
  (∀ a, Bal (handlerHandle (cnt W) a)) ∧ (∀ a, Bal (handlerClose (cnt W) a)) ∧ (∀ a, Bal (streamFlush (cnt W) a)) ∧ (∀ a, Bal (setStream (cnt W) a)) ∧ (∀ a, Bal (fileClose (cnt W) a)) ∧ (∀ a, Bal (getLogger_ (cnt W) a)) ∧
  (∀ n a, Bal (clearCache (cnt W) n a)) ∧ (∀ a, Bal (addHandler (cnt W) a)) ∧ (∀ a, Bal (removeHandler (cnt W) a)) ∧ (∀ a, Bal (isEnabledFor (cnt W) a)) ∧ (∀ n a, Bal (getChildren (cnt W) n a)) ∧ (∀ n a, Bal (findCaller (cnt W) n a)) ∧
  (∀ n a, Bal (basicConfig (cnt W) n a)) ∧ (∀ n a, Bal (shutdown (cnt W) n a)) ∧
  (∀ s, (prepareFork (cnt W) () s).2.2 = s.2 + (match (prepareFork (cnt W) () s).1 with | .ok _ => 1 | .error _ => 0)) ∧ By (-1) (afterFork (cnt W) ())
theorem lockLaw_proven : LockLaw := fun W => ⟨bal_addLevelName W, bal_registerFork W, bal_removeRef W, bal_addRef W, bal_setName W, bal_handle W, bal_close W, bal_flush W, bal_setStream W, bal_fileClose W, bal_getLogger W, bal_clearCache W,
  bal_addHandler W, bal_removeHandler W, bal_enabled W, bal_children W, bal_findCaller W, bal_config W, bal_shutdown W, by_prepare W, by_after W⟩
end PyLean.TextLibs.Lg
