import PyLean.AsyncioLocks.Barrier
import PyLean.AsyncioLocks.BoundedSem

/-!
# `asyncio.Barrier.wait` can hand two tasks of one round the same index

`Barrier.wait` (`Lib/asyncio/locks.py:511-532`) takes `index = self._count` and then
`self._count += 1` (`:521-522`). A waiter cancelled while the barrier is filling runs the
`finally` at `:529-532` and does `self._count -= 1`, but the indices that later waiters already
hold are not renumbered. The next arrival is given `index = self._count`, which is an index a
waiter still in the round already holds.
-/

namespace PyLean.AsyncioLocks

/-- The world `Barrier(p)` builds on top of `initWorld progs` (`locks.py:485-494`, `barNew`). -/
def barWorld (progs : List (List Op)) (p : Int) : World :=
  match barNew (fun q : Int => .ok (decide (q < 1))) p (initWorld progs 0 0 [] [] []) with
  | (w, .ok x) => { w with bars := [x] }
  | (w, .error _) => w

/-- The `int` results logged so far. Programs below only use `bWait 0`, `sleep0` and `cancel`,
so these are exactly the indices that `Barrier.wait()` returned. -/
def intResults (w : World) : List Int :=
  w.log.filterMap fun e => match e.2.2 with
    | .ok (.int i) => some i
    | _ => none

/-- **Indices are unique within a round** (docstring `locks.py:516`: "Returns an unique and
individual index number from 0 to 'parties-1'"). This applies to every program whose tasks only
call `Barrier(p).wait()`, yield, and cancel each other, and to every schedule. If no more than
`p` calls of `wait()` have returned normally, which is at most one round, then their indices are
pairwise distinct. -/
def BarIndexUnique : Prop :=
  ∀ (progs : List (List Op)) (p : Int) (w : World),
    (∀ prog ∈ progs, ∀ o ∈ prog, o = .bWait 0 ∨ o = .sleep0 ∨ ∃ t, o = .cancel t) →
    Reach (barWorld progs p) w →
    (intResults w).length ≤ p.toNat → (intResults w).Nodup

/-- `Barrier(3)`. Tasks 0 and 1 wait; task 2 cancels task 0, yields twice, then waits; task 3
waits last. Task 0's `finally` drops `_count` from 2 to 1, so task 2 takes index 1, which task 1
already holds. Task 3 then completes the round with index 2. -/
def barIdxProgs : List (List Op) :=
  [[.bWait 0], [.bWait 0], [.cancel 0, .sleep0, .sleep0, .bWait 0],
   [.sleep0, .sleep0, .sleep0, .sleep0, .bWait 0]]

theorem barIdx_final :
    (runLoop 300 (barWorld barIdxProgs 3)).map intResults = some [2, 1, 1] := by
  decide +kernel

theorem barIndexUnique_refuted : ¬ BarIndexUnique := by
  intro h
  have hf := barIdx_final
  cases e : runLoop 300 (barWorld barIdxProgs 3) with
  | none => rw [e] at hf; cases hf
  | some w =>
    rw [e] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    have hr := runLoop_reach 300 _ _ w .refl e
    have hops : ∀ prog ∈ barIdxProgs, ∀ o ∈ prog,
        o = .bWait 0 ∨ o = .sleep0 ∨ ∃ t, o = .cancel t := by
      intro prog hp o ho
      simp only [barIdxProgs, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho <;>
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp
    have := h barIdxProgs 3 w hops hr (by rw [hf]; decide)
    rw [hf] at this
    exact absurd this (by decide)

end PyLean.AsyncioLocks
