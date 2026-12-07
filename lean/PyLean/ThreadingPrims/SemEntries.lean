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

end PyLean.ThreadingPrims
