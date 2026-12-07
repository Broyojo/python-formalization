import PyLean.ThreadingPrims.SemRel

/-!
# Registry statements for `Semaphore` and `BoundedSemaphore`

Both quantify over every case the model builds (`initWorld`: any user locks and conditions,
semaphores of any initial value, events, barriers, any programs) and every schedule (`Reach`).
The hypotheses `s < w.sems.length` and `L < w.locks.length` only say the semaphore and its lock
exist.
-/

namespace PyLean.ThreadingPrims

/-- **`Semaphore`: the counter never goes below zero, and permits are conserved, under every
schedule** (`threading.py:454-538`). The class docstring (`:455-460`): the counter is "the
number of release() calls minus the number of acquire() calls, plus an initial value", and
`acquire()` "blocks if necessary until it can return without making the counter negative".
So, in every reachable world, for every semaphore: `_value >= 0`, and `_value` + the acquire
calls that reached `rc = True` = the initial value + the sum of `n` over `release(n)` calls
that reached `self._value += n` (hence never more successful acquires than initial value plus
releases). And one critical section of `acquire` (`:505-520`) returns `True` and takes one
permit when it starts with `_value > 0`, returns `False` and changes nothing when it starts
with `_value == 0` and `blocking=False`; one of `release(n)` (`:533-535`) adds `n`. -/
def SemConserve : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    (∀ s, 0 ≤ (w.sem s).value ∧
      (w.sem s).value + (w.sem s).acqOk = (w.sem s).init + (w.sem s).relSum) ∧
    (∀ t L s b tmo w', (w.th t).ctl = .park (.acq L) [.semEntered s b tmo, .withExit L] →
      s < w.sems.length → L < w.locks.length → step w t = some w' →
      (0 < (w.sem s).value → (w'.sem s).value = (w.sem s).value - 1 ∧
        w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op, .ok (.bool true))]) ∧
      ((w.sem s).value = 0 → b = false → w'.sem s = w.sem s ∧
        w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op, .ok (.bool false))])) ∧
    (∀ t L s n w', (w.th t).ctl = .park (.acq L) [.semRelEntered s n, .withExit L] →
      s < w.sems.length → (w.sem s).bounded = false → step w t = some w' →
      (w'.sem s).value = (w.sem s).value + n)

theorem semConserve_proven : SemConserve := by
  intro nL cl ss nE bs progs w0 w h0 hr
  have hi := semInv_reach (semInv_init h0) hr
  refine ⟨fun s => ⟨(hi s).1, (hi s).2.2.2⟩, ?_, ?_⟩
  · intro t L s b tmo w' hc hs hl hst
    exact semAcq_step hc hs hl hst
  · intro t L s n w' hc hs hb hst
    rw [semRel_step hc hs hb hst]; rfl

/-- **`BoundedSemaphore` never exceeds its initial value, under every schedule**
(`threading.py:541-583`). The class docstring (`:542-545`): "A bounded semaphore checks to make
sure its current value doesn't exceed its initial value. If it does, ValueError is raised."
In every reachable world every `BoundedSemaphore` has `_value <= _initial_value`, and one
critical section of `release(n)` raises `ValueError('Semaphore released too many times')` and
changes nothing exactly when `_value + n > _initial_value`, and otherwise adds `n`. This
includes `release()` racing with a woken waiter: a woken waiter holds no permit until it
re-tests `_value` under the lock (`:506-519`), unlike asyncio's version (refuted entry
`asynciolocks-boundedsemaphore-bound`). -/
def BSemBounded : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    (∀ s, (w.sem s).bounded = true → (w.sem s).value ≤ (w.sem s).init) ∧
    (∀ t L s n w', (w.th t).ctl = .park (.acq L) [.semRelEntered s n, .withExit L] →
      s < w.sems.length → L < w.locks.length → (w.sem s).bounded = true → step w t = some w' →
      ((w.sem s).value + n > (w.sem s).init → w'.sem s = w.sem s ∧
        w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op,
          .error (.valueError "Semaphore released too many times"))]) ∧
      (¬ (w.sem s).value + n > (w.sem s).init →
        (w'.sem s).value = (w.sem s).value + n))

theorem bSemBounded_proven : BSemBounded := by
  intro nL cl ss nE bs progs w0 w h0 hr
  have hi := semInv_reach (semInv_init h0) hr
  refine ⟨fun s hb => (hi s).2.2.1 hb, ?_⟩
  intro t L s n w' hc hs hl hb hst
  have := bsemRel_step hc hs hl hb hst
  exact ⟨this.1, fun h => by rw [this.2 h]; rfl⟩


/-- **`Semaphore(value)` and `BoundedSemaphore(value)` store the argument**
(`threading.py:466-470`, `:558-560`). For every world, value and class: a negative value raises
`ValueError('semaphore initial value must be >= 0')` and creates nothing (`:467-468`; for a
`BoundedSemaphore` this is `super().__init__(value)`, before `_initial_value` is set); otherwise
the new semaphore is appended after the existing ones with `_value = value` (`:470`),
`_initial_value = value` (`:560`, the ghost for a plain `Semaphore`), the class asked for, no
acquire or release counted yet, and `_cond` a fresh `Condition(Lock())` on a fresh unlocked
lock with no waiters (`:469`); the semaphores already there are unchanged. With `SemConserve`
and `BSemBounded` this ties every later `_value` to the constructor's argument. -/
def SemInit : Prop :=
  ∀ (v : Int) (b : Bool) (w : World),
    (v < 0 → newSem v b w = (w, .error (.valueError "semaphore initial value must be >= 0"))) ∧
    (0 ≤ v →
      (newSem v b w).2 = .ok () ∧
      (newSem v b w).1.sems.length = w.sems.length + 1 ∧
      (∀ s < w.sems.length, (newSem v b w).1.sem s = w.sem s) ∧
      (newSem v b w).1.sem w.sems.length =
        { cond := w.conds.length, value := v, init := v, bounded := b, acqOk := 0, relSum := 0 } ∧
      (newSem v b w).1.cond w.conds.length = { lock := w.locks.length, waiters := [] } ∧
      (newSem v b w).1.lock w.locks.length = { locked := false, holder := none })

theorem newSem_run (v : Int) (b : Bool) (w : World) (h : 0 ≤ v) :
    newSem v b w = ({ w with locks := w.locks ++ [default], conds := w.conds ++ [({ lock := w.locks.length } : CondSt)], sems := w.sems ++ [({ cond := w.conds.length, value := v, init := v, bounded := b } : SemSt)] }, .ok ()) := by
  unfold newSem
  split
  · omega
  · rfl

theorem semInit_proven : SemInit := by
  intro v b w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold newSem
    split
    · rfl
    · omega
  · rw [newSem_run v b w h]
    refine ⟨rfl, by simp, fun s hs => ?_, ?_, ?_, ?_⟩
    · simp [World.sem, List.getD_eq_getElem?_getD, List.getElem?_append_left hs]
    · simp [World.sem, List.getD_eq_getElem?_getD]
    · simp [World.cond, List.getD_eq_getElem?_getD]
    · simp [World.lock, List.getD_eq_getElem?_getD]; rfl

/-- **`Condition._acquire_restore` blocks on the condition's lock, then takes it for the waiting
thread** (`threading.py:319-320`, `self._lock.acquire()`, called from `wait` at `:373` inside
`finally`). For a thread parked there after its waiter returned (`gotit` and the pending result
`pend` from `:362-371`): while the lock is held the thread cannot run; when it runs, the lock was
free, it now holds it, then `wait`'s `finally` removes its waiter from `_waiters` exactly when
`gotit` is false (`:374-378`), and `wait` returns `pend`. The hypotheses only say the condition
and its lock exist. -/
def AcquireRestore : Prop :=
  ∀ (w w' : World) (t c wl : Nat) (gotit : Bool) (pend : Except Exc Val),
    (w.th t).ctl = .park (.acq (w.cond c).lock) [.wRestored c wl gotit pend] →
    c < w.conds.length → (w.cond c).lock < w.locks.length →
    ((w.lock (w.cond c).lock).locked = true → step w t = none) ∧
    (step w t = some w' →
      (w.lock (w.cond c).lock).locked = false ∧
      w'.lock (w.cond c).lock = { locked := true, holder := some t } ∧
      (w'.cond c).waiters = (if gotit then (w.cond c).waiters else (w.cond c).waiters.erase wl) ∧
      w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op, pend)] ∧
      (w'.th t).ctl = .next)

theorem th_lt_of_park {w : World} {t : Nat} {p : Park} {k : List Pt} (hc : (w.th t).ctl = .park p k) :
    t < w.ths.length := by
  rcases Nat.lt_or_ge t w.ths.length with h | h
  · exact h
  · rw [World.th, List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hc
    cases hc

theorem setTh_th_self (t : Nat) (x : Th) (W : World) (h : t < W.ths.length) : (setTh t x W).th t = x := by
  simp [setTh, World.th, List.getD_eq_getElem?_getD, h]

theorem acquireRestore_proven : AcquireRestore := by
  intro w w' t c wl gotit pend hc hcl hll
  have ht := th_lt_of_park hc
  refine ⟨fun hL => ?_, fun hst => ?_⟩
  · simp only [step, hc]
    split
    · rfl
    · rename_i h; exact absurd hL (by simpa [World.lock] using h)
  · obtain ⟨hfree, rfl⟩ := step_acq hc hst
    refine ⟨hfree, ?_⟩
    generalize hL : (w.cond c).lock = L at hll hfree
    generalize hW : ({ w with cur := t, locks := w.locks.set L { locked := true, holder := some t } } : World) = W
    have hWl : W.lock L = { locked := true, holder := some t } := by
      rw [← hW]; exact lock_set_self { w with cur := t } L _ hll
    have hWc : W.cond c = w.cond c := by rw [← hW]; rfl
    have hWt : W.ths = w.ths := by rw [← hW]
    have hWg : W.log = w.log := by rw [← hW]
    have hWcs : W.conds = w.conds := by rw [← hW]
    have hWth : W.th t = w.th t := by simp [World.th, hWt]
    cases gotit with
    | true =>
      have hr : ret [.wRestored c wl true pend] (.ok (.bool true)) W = (W, .ok (.ret pend)) := by
        simp [ret, seg, resume, rethrow]
      rw [seg_ok hr, finish_ret]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [setTh, World.lock] using hWl
      · simp [setTh, World.cond] at hWc ⊢; rw [hWc]
      · simp [setTh, hWg, hWth]
      · rw [setTh_th_self _ _ _ (by simp [hWt, ht])]
    | false =>
      let W2 : World := { W with conds := W.conds.set c { W.cond c with waiters := (W.cond c).waiters.erase wl } }
      have hr : ret [.wRestored c wl false pend] (.ok (.bool true)) W = (W2, .ok (.ret pend)) := by
        simp [ret, seg, resume, rethrow, removeWaiter, getC, setC, read, modify', W2]
      rw [seg_ok hr, finish_ret]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [W2, setTh, World.lock] using hWl
      · simp [W2, setTh, World.cond, List.getD_eq_getElem?_getD, hWcs, hcl]
      · simp [W2, setTh, hWg, World.th, hWt]
      · rw [setTh_th_self _ _ _ (by simp [W2, hWt, ht])]

end PyLean.ThreadingPrims
