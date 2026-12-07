import PyLean.AsyncioLocks.LockStep

/-!
# `asyncio.Lock` over every schedule

`Lib/asyncio/locks.py:90-155` (`Lock.acquire`, `Lock.release`, `Lock._wake_up_first`,
`Lock.locked`) and `locks.py:13-21` (`_ContextManagerMixin.__aenter__/__aexit__`).

Programs are lists of `Lock` operations, `asyncio.sleep(0)` and `Task.cancel()`; tasks are
created in order with `loop.create_task`. `Reach` follows *any* ready handle at every loop step,
so the theorems hold for every interleaving the event loop, other code scheduling callbacks, or
`Task.cancel` at any point can produce, not only the FIFO order CPython's loop uses.
-/

namespace PyLean.AsyncioLocks

/-- Worlds the loop can reach from `w0`, running any ready handle at each step. -/
inductive Reach (w0 : World) : World → Prop
  | refl : Reach w0 w0
  | step {w w' : World} : Reach w0 w → Sched w w' → Reach w0 w'

section Init
variable (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
  (qs : List (QKind × Int))

theorem init_task (t : Nat) :
    (initWorld progs nL nE cl ss qs).task t = { rest := progs.getD t [] } := by
  show (progs.map fun p => ({ rest := p } : Task)).getD t default = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases progs[t]? <;> rfl

theorem init_fut (f : Nat) : (initWorld progs nL nE cl ss qs).fut f = default := by
  show ([] : List Fut).getD f default = _; rfl

theorem init_wf : WF (initWorld progs nL nE cl ss qs) := by
  have hT := init_task progs nL nE cl ss qs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    simp only [initWorld, List.mem_map, List.mem_range] at hh
    obtain ⟨t, _, rfl⟩ := hh
    exact ⟨rfl, .inl (by rw [hT]), by rw [hT]⟩
  · simp only [initWorld, List.map_map]
    have : (Handle.task ∘ fun x => Handle.step x none) = id := rfl
    rw [this, List.map_id]; exact List.nodup_range
  · intro f t ht; rw [init_fut] at ht; cases ht
  · intro t f hw; rw [hT] at hw; cases hw
  · intro h hh
    simp only [initWorld, List.mem_map, List.mem_range] at hh
    obtain ⟨t, ht, rfl⟩ := hh
    simpa [initWorld, Handle.task] using ht
  · intro f t ht; rw [init_fut] at ht; cases ht

theorem init_shape (hp : ∀ p ∈ progs, ∀ op ∈ p, LockOp nL op) :
    Shape (LockOp nL) (LockFrame nL) (initWorld progs nL nE cl ss qs) := by
  intro t
  rw [init_task]
  refine ⟨trivial, fun op hop => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at hop
  cases e : progs[t]? with
  | none => rw [e] at hop; cases hop
  | some p => rw [e] at hop; exact hp p (List.mem_of_getElem? e) op hop

theorem init_inv : LockInv nL (initWorld progs nL nE cl ss qs) := by
  refine ⟨by simp [initWorld], fun l hl => ?_⟩
  have hk : (initWorld progs nL nE cl ss qs).lock l = {} := by
    show (List.replicate nL ({} : LockSt)).getD l default = _
    simp [List.getD_eq_getElem?_getD, hl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hk]

end Init

theorem lock_reach {progs : List (List Op)} {nL nE : Nat} {cl : List Nat} {ss : List SemSt}
    {qs : List (QKind × Int)} (hp : ∀ p ∈ progs, ∀ op ∈ p, LockOp nL op) {w : World}
    (hr : Reach (initWorld progs nL nE cl ss qs) w) :
    WF w ∧ Shape (LockOp nL) (LockFrame nL) w ∧ LockInv nL w := by
  induction hr with
  | refl => exact ⟨init_wf .., init_shape _ _ _ _ _ _ hp, init_inv ..⟩
  | step _ hs ih =>
    obtain ⟨i, _, rfl⟩ := hs
    exact lock_step nL i ih.1 ih.2.1 ih.2.2

/-- **Lock: mutual exclusion, FIFO hand-off, no lost wakeup, over every schedule.**

For every program of `Lock` operations (`acquire`, `release`, `locked`, `async with`),
`asyncio.sleep(0)` and `Task.cancel()` on any task at any point, every world any schedule
reaches, and every lock `l` (`l < nL`: a program can only name existing locks):

1. *Mutual exclusion.* The number of `acquire()` calls that returned `True` (or `__aenter__`
   calls that returned) minus the number of `release()` calls that returned is exactly 1 while
   `locked()` and 0 otherwise. So at most one acquisition is outstanding, and a cancelled
   `acquire()` never leaks the lock: a waiter cancelled after being handed the lock does not
   count as a holder, and the lock stays free.
2. *No lost wakeup.* An unlocked lock never has its first waiter still asleep: the first
   waiter's future is already done (`locks.py:116-120, :140, :144-155`).
3. *FIFO hand-off.* A waiter that has been handed the lock (its future has a result) is the
   first in `_waiters`, and the lock is free then (the `# assert self._locked is False` of
   `locks.py:122`).

The function-level clauses pin the bodies (so a lock that never succeeds, or always does, or
releases silently, fails this):

4. `acquire()` returns at once with the lock taken exactly when it is unlocked and every
   waiter is cancelled (`locks.py:98-102`); otherwise it appends one fresh pending future at the
   end of `_waiters` (`locks.py:104-106`).
5. `release()` of a locked lock unlocks it and returns `None`; of an unlocked lock it raises
   `RuntimeError('Lock is not acquired.')` and changes nothing (`locks.py:127-142`). -/
def LockMutex : Prop :=
  ∀ (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, LockOp nL op) → Reach (initWorld progs nL nE cl ss qs) w →
    ∀ l < nL,
      (w.lock l).acqOk = (w.lock l).relOk + (if (w.lock l).locked then 1 else 0) ∧
      ((w.lock l).locked = false →
        ∀ f, (w.lock l).waiters.head? = some f → (w.fut f).st ≠ .pending) ∧
      (∀ f ∈ (w.lock l).waiters, (∃ v, (w.fut f).st = .result v) →
        (w.lock l).locked = false ∧ (w.lock l).waiters.head? = some f) ∧
      (((w.lock l).locked = false ∧ ∀ f ∈ (w.lock l).waiters, (w.fut f).st = .cancelled) →
        (lockAcquire0 l w).2 = .ok none ∧ ((lockAcquire0 l w).1.lock l).locked = true) ∧
      (¬((w.lock l).locked = false ∧ ∀ f ∈ (w.lock l).waiters, (w.fut f).st = .cancelled) →
        (lockAcquire0 l w).2 = .ok (some w.futs.length) ∧
        ((lockAcquire0 l w).1.lock l).waiters = (w.lock l).waiters ++ [w.futs.length] ∧
        ((lockAcquire0 l w).1.lock l).locked = (w.lock l).locked ∧
        ((lockAcquire0 l w).1.fut w.futs.length).st = .pending) ∧
      ((w.lock l).locked = true →
        (lockRelease l w).2 = .ok () ∧ ((lockRelease l w).1.lock l).locked = false) ∧
      ((w.lock l).locked = false →
        lockRelease l w = (w, .error (.runtimeError "Lock is not acquired.")))

theorem wakeW_lock (w : World) (l l' : Nat) : (wakeW w l).lock l' = w.lock l' := by
  show (wakeW w l).locks.getD l' default = _; rw [wakeW_locks]; rfl

theorem allCanc_iff (w : World) (ws : List Nat) :
    allCanc w ws = true ↔ ∀ f ∈ ws, (w.fut f).st = .cancelled := by
  simp [allCanc, Fut.isCancelled]

theorem lockMutex_proven : LockMutex := by
  intro progs nL nE cl ss qs w hp hr l hl
  obtain ⟨_, _, hi⟩ := lock_reach hp hr
  have hok := hi.2 l hl
  have hL : l < w.locks.length := hi.1 ▸ hl
  have hown : ∀ f ∈ (w.lock l).waiters, f < w.futs.length := fun f hf => (hok.own f hf).1
  refine ⟨hok.count, hok.head, hok.res, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hk, hc⟩
    have hc' : (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true := by
      simp [hk, (allCanc_iff w _).2 hc]
    rw [lockAcquire0_run, if_pos hc']
    refine ⟨rfl, ?_⟩
    unfold acqFastW; rw [lock_upd w l l _ hL, if_pos rfl]
  · intro hn
    have hc' : ¬ (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true := by
      intro e; apply hn
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at e
      exact ⟨e.1, (allCanc_iff w _).1 e.2⟩
    rw [lockAcquire0_run, if_neg hc']
    have hlk : (acqSlowW w l).lock l = { (w.lock l) with waiters := (w.lock l).waiters ++ [w.futs.length] } := by
      show (w.locks.set l _).getD l default = _
      rw [getD_set, if_pos ⟨rfl, hL⟩]
    refine ⟨rfl, by rw [hlk], by rw [hlk], ?_⟩
    rw [acqSlowW_fut, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · intro hk
    rw [lockRelease_run l w hown hL, if_pos hk]
    refine ⟨rfl, ?_⟩
    rw [wakeW_lock, relW_lock w l hL]
  · intro hk
    rw [lockRelease_run l w hown hL, if_neg (by simp [hk])]

end PyLean.AsyncioLocks
