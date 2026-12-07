import PyLean.AsyncioLocks.Lock

/-!
# `asyncio.BoundedSemaphore` can exceed its bound

`BoundedSemaphore.release` (`Lib/asyncio/locks.py:462-465`) refuses a release only when
`_value >= _bound_value`. A permit `Semaphore._wake_up_next` (`locks.py:437-448`) has handed to
a waiter is no longer in `_value`, so an extra `release()` is accepted while it is in flight;
if the woken waiter is then cancelled before it runs, `Semaphore.acquire` gives the permit back
(`locks.py:412-417`, `self._value += 1`) and `_value` ends above the bound.
-/

namespace PyLean.AsyncioLocks

theorem runLoop_reach : ∀ (n : Nat) (w0 w w' : World), Reach w0 w → runLoop n w = some w' → Reach w0 w'
  | 0, _, _, _, _, h => by simp [runLoop] at h
  | n + 1, w0, w, w', hr, h => by
    unfold runLoop at h
    split at h
    · cases h; exact hr
    · rename_i hne
      have h0 : 0 < w.ready.length := by
        cases e : w.ready with
        | nil => rw [e] at hne; exact absurd rfl hne
        | cons _ _ => simp
      exact runLoop_reach n w0 _ w' (.step hr ⟨0, h0, rfl⟩) h

/-- **A `BoundedSemaphore` never holds more than its initial value**, under every schedule of
every program (`semNew v true` is `BoundedSemaphore(v)`, `locks.py:457-460`). The class
docstring (`locks.py:452-455`) and the library reference say `release()` raises `ValueError`
if it would increase the value above the initial value; `Semaphore.locked`/`acquire`
(`locks.py:380-403`) grant as many immediate acquisitions as `_value`, so a value above the
bound admits more concurrent holders than the bound. -/
def BSemBounded : Prop :=
  ∀ (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) (w : World),
    (∀ x ∈ ss, ∃ v, semNew v true = .ok x) → Reach (initWorld progs nL nE cl ss qs) w →
    ∀ s b, (w.sem s).bound = some b → (w.sem s).value ≤ b

/-- Task 0 takes the only permit and yields; task 1 waits; task 0 releases (the permit goes
to task 1's future), releases again (accepted: `_value` is 0), and cancels task 1 before it
runs. Task 1's `acquire` puts the permit back: `_value` is 2 with bound 1. -/
def bsemProgs : List (List Op) :=
  [[.sAcq 0, .sleep0, .sRel 0, .sRel 0, .cancel 1], [.sAcq 0]]

def bsemW0 : World := initWorld bsemProgs 0 0 [] [{ value := 1, bound := some 1 }] []

theorem bsem_final :
    (runLoop 50 bsemW0).map (fun w => ((w.sem 0).bound, (w.sem 0).value)) = some (some 1, 2) := by
  decide +kernel

theorem bSemBounded_refuted : ¬ BSemBounded := by
  intro h
  have hf := bsem_final
  cases e : runLoop 50 bsemW0 with
  | none => rw [e] at hf; cases hf
  | some w =>
    rw [e] at hf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
    have hr := runLoop_reach 50 bsemW0 bsemW0 w .refl e
    have := h bsemProgs 0 0 [] [{ value := 1, bound := some 1 }] [] w
      (by intro x hx; simp at hx; subst hx; exact ⟨1, rfl⟩) hr 0 1 hf.1
    rw [hf.2] at this
    exact absurd this (by decide)

end PyLean.AsyncioLocks
