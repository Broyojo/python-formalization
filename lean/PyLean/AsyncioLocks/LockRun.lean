import PyLean.AsyncioLocks.Step

/-!
Run equations for `Lock` (`locks.py:90-155`) and its invariant `LockOK`.
-/

namespace PyLean.AsyncioLocks

/-- `all(w.cancelled() for w in ws)`. -/
def allCanc (w : World) (ws : List Nat) : Bool := ws.all fun f => (w.fut f).isCancelled

/-- `Lock.acquire`'s slow path up to the `await`: a new future appended to `_waiters`. -/
def acqSlowW (w : World) (l : Nat) : World :=
  { w with futs := w.futs ++ [{ owner := .lock l }],
           locks := w.locks.set l { (w.lock l) with waiters := (w.lock l).waiters ++ [w.futs.length] } }

def acqFastW (w : World) (l : Nat) : World :=
  { w with locks := w.locks.set l { (w.lock l) with locked := true, acqOk := (w.lock l).acqOk + 1 } }

theorem lockAcquire0_run (l : Nat) (w : World) :
    lockAcquire0 l w = if (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true
      then (acqFastW w l, .ok none) else (acqSlowW w l, .ok (some w.futs.length)) := by
  unfold lockAcquire0
  simp only [M.bind_run, getL_run, allCancelled, read_run, M.pure_run, M.ite_run, allCanc, World.fut]
  by_cases hc : (!(w.lock l).locked && (w.lock l).waiters.all fun f => (w.futs.getD f default).isCancelled) = true
  · simp only [hc, ite_true, M.bind_run, setL_run, M.pure_run]; rfl
  · simp only [hc, Bool.false_eq_true, ite_false, M.bind_run, newFut_run, getL_run, setL_run, M.pure_run]
    rfl

/-- `_wake_up_first`'s effect. -/
def wakeW (w : World) (l : Nat) : World :=
  match (w.lock l).waiters with
  | [] => w
  | f :: _ => if (w.fut f).st = .pending then resolveW w f (.result (.bool true)) else w

theorem lockWakeUpFirst_run (l : Nat) (w : World)
    (hl : ∀ f ∈ (w.lock l).waiters, f < w.futs.length) : lockWakeUpFirst l w = (wakeW w l, .ok ()) := by
  unfold lockWakeUpFirst wakeW
  simp only [M.bind_run, getL_run]
  cases hw : (w.lock l).waiters with
  | nil => rfl
  | cons f r =>
    simp only [getFut_run, M.bind_run]
    by_cases hp : (w.fut f).st = .pending
    · have : (!(w.fut f).done) = true := by simp [hp]
      simp only [this, ite_true, hp]
      exact futSetResult_run f _ w hp (hl f (by simp [hw]))
    · have : (!(w.fut f).done) = false := by simp [hp]
      simp only [this, Bool.false_eq_true, ite_false, hp, M.pure_run]

def relW (w : World) (l : Nat) : World :=
  { w with locks := w.locks.set l { (w.lock l) with locked := false, relOk := (w.lock l).relOk + 1 } }

theorem lockRelease_run (l : Nat) (w : World)
    (hl : ∀ f ∈ (w.lock l).waiters, f < w.futs.length) (hL : l < w.locks.length) :
    lockRelease l w = if (w.lock l).locked = true then (wakeW (relW w l) l, .ok ())
      else (w, .error (.runtimeError "Lock is not acquired.")) := by
  unfold lockRelease
  simp only [M.bind_run, getL_run, M.ite_run]
  by_cases hk : (w.lock l).locked = true
  · simp only [hk, ite_true, setL_run, M.bind_run]
    apply lockWakeUpFirst_run
    intro f hf
    have : (relW w l).lock l = { (w.lock l) with locked := false, relOk := (w.lock l).relOk + 1 } := by
      show (w.locks.set l _).getD l default = _; rw [getD_set, if_pos ⟨rfl, hL⟩]
    have hf' : f ∈ ((relW w l).lock l).waiters := hf
    rw [this] at hf'
    exact hl f hf'
  · simp only [hk, Bool.false_eq_true, ite_false]; rfl

/-! ### Lookups -/

theorem lock_set (w : World) (l l' : Nat) (s : LockSt) (hL : l < w.locks.length) :
    (w.locks.set l s).getD l' default = if l = l' then s else w.lock l' := by
  rw [getD_set]; by_cases e : l = l'
  · subst e; simp [hL]
  · simp [e, World.lock]

@[simp] theorem lock_futs (w : World) (X : List Fut) (l : Nat) :
    ({ w with futs := X } : World).lock l = w.lock l := rfl
@[simp] theorem lock_tasks (w : World) (X : List Task) (l : Nat) :
    ({ w with tasks := X } : World).lock l = w.lock l := rfl
@[simp] theorem resolveW_lock (w : World) (f : Nat) (s : FSt) (l : Nat) :
    (resolveW w f s).lock l = w.lock l := rfl
@[simp] theorem resolveW_len (w : World) (f : Nat) (s : FSt) :
    (resolveW w f s).futs.length = w.futs.length := by simp [resolveW]
@[simp] theorem resolveW_locks (w : World) (f : Nat) (s : FSt) :
    (resolveW w f s).locks = w.locks := rfl

/-! ### The invariant -/

/-- What `Lock` keeps true between steps, for lock `l`:
* `count`: successful `acquire()`s minus successful `release()`s is 1 while locked, else 0;
* `head`: an unlocked lock with waiters has already woken the first one (`locks.py:116-120`);
* `res`: a waiter handed the lock (result set) is the first waiter, and the lock is free;
* `nodup`, `own`: each waiter future is a distinct future this lock created. -/
structure LockOK (w : World) (l : Nat) : Prop where
  count : (w.lock l).acqOk = (w.lock l).relOk + (if (w.lock l).locked then 1 else 0)
  head : (w.lock l).locked = false → ∀ f, (w.lock l).waiters.head? = some f → (w.fut f).st ≠ .pending
  res : ∀ f ∈ (w.lock l).waiters, (∃ v, (w.fut f).st = .result v) →
    (w.lock l).locked = false ∧ (w.lock l).waiters.head? = some f
  nodup : (w.lock l).waiters.Nodup
  own : ∀ f ∈ (w.lock l).waiters, f < w.futs.length ∧ (w.fut f).owner = .lock l

def LockInv (nL : Nat) (w : World) : Prop := w.locks.length = nL ∧ ∀ l < nL, LockOK w l

/-- `LockOK` survives a change of futures that keeps lengths and owners, completes no future
in this lock's waiter list except by cancellation, and leaves lock `l` alone. -/
theorem LockOK.mono {w w' : World} {l : Nat} (h : LockOK w l) (hl : w'.lock l = w.lock l)
    (hlen : w'.futs.length = w.futs.length) (hown : ∀ g, (w'.fut g).owner = (w.fut g).owner)
    (hst : ∀ g ∈ (w.lock l).waiters, (w'.fut g).st = (w.fut g).st ∨
      ((w.fut g).st = .pending ∧ (w'.fut g).st = .cancelled)) : LockOK w' l := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; exact h.count
  · intro hk f hf
    rw [hl] at hk hf
    have hm : f ∈ (w.lock l).waiters := by
      cases e : (w.lock l).waiters with
      | nil => rw [e] at hf; cases hf
      | cons a r => rw [e] at hf; cases hf; simp
    rcases hst f hm with e | ⟨_, e⟩
    · rw [e]; exact h.head hk f hf
    · rw [e]; simp
  · intro f hf hr
    rw [hl] at hf ⊢
    obtain ⟨v, hv⟩ := hr
    rcases hst f hf with e | ⟨_, e⟩
    · exact h.res f hf ⟨v, e ▸ hv⟩
    · rw [e] at hv; cases hv
  · rw [hl]; exact h.nodup
  · intro f hf; rw [hl] at hf; rw [hlen, hown]; exact h.own f hf

theorem Robust.lockInv (nL : Nat) : Robust (LockInv nL) := by
  intro w w' ⟨hn, h⟩ ⟨hlen, hf⟩ hp
  refine ⟨hp.1 ▸ hn, fun l hl => (h l hl).mono ?_ hlen (fun g => (hf g).1) (fun g _ => (hf g).2)⟩
  show w'.locks.getD l default = w.locks.getD l default; rw [hp.1]

end PyLean.AsyncioLocks
