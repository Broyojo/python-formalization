/-!
`_has_deadlocked`, `Lib/importlib/_bootstrap.py:183-223`, CPython 3.15.2: the deadlock detector of
the module locks. It searches the "blocking on" graph: thread `tid` waits for the locks
`blocking_on[tid]`, and each lock leads to its `owner` (a thread id, or `None` for a free lock).

The model is exact for a `blocking_on` mapping thread ids (`Nat`) to lists of locks given by their
owners, and a `seen_ids` set; Python's recursion limit is not modelled (it needs a chain of about
a thousand waiting threads). `seen_ids` is one mutable set shared by every level of the
recursion, so each call returns the set as it left it.
-/

namespace PyLean.ImportSys.Deadlock

/-- `blocking_on`: each thread's list of lock owners, a dict with one entry per thread id. -/
abbrev Graph := List (Nat × List (Option Nat))

/-- `blocking_on.get(tid)`; no key is `None`, so a free lock's `None` owner has no entry. -/
def Graph.get (g : Graph) : Option Nat → Option (List (Option Nat))
  | some n => g.lookup n
  | none => none

/-- The `for tid in candidate_ids` loop, `:205-221`; `rec` is the recursive call. `seen` is
`seen_ids` (membership is all that matters). -/
def loop (g : Graph)
    (rec : List (Option Nat) → List (Option Nat) → Option (Bool × List (Option Nat))) :
    List (Option Nat) → List (Option Nat) → Option (Bool × List (Option Nat))
  | seen, [] => some (false, seen)
  | seen, tid :: rest =>
    match g.get tid with
    -- `if not (candidate_blocking_on := blocking_on.get(tid)): continue` (:206-208)
    | none => loop g rec seen rest
    | some [] => loop g rec seen rest
    | some es =>
      -- bpo 38091 (:209-214)
      if seen.contains tid then some (false, seen)
      else
        -- `seen_ids.add(tid)`, then follow the edges (:215-221)
        match rec (seen ++ [tid]) es with
        | none => none
        | some (true, s) => some (true, s)
        | some (false, s) => loop g rec s rest

/-- `_has_deadlocked(target_id, seen_ids=seen, candidate_ids=cands, blocking_on=g)`,
`:183-223`: `some (result, seen_ids afterwards)`; `none` only when `fuel` (the recursion depth)
runs out. -/
def hasDeadlocked (g : Graph) (target : Nat) : Nat → List (Option Nat) → List (Option Nat) →
    Option (Bool × List (Option Nat))
  | 0, _, _ => none
  | f + 1, seen, cands =>
    -- `if target_id in candidate_ids: return True` (:200-203)
    if cands.contains (some target) then some (true, seen)
    else loop g (hasDeadlocked g target f) seen cands

/-- `target` is reachable from thread `x` along the edges of `g`. -/
inductive Reach (g : Graph) (t : Nat) : Option Nat → Prop
  | here : Reach g t (some t)
  | step (x : Option Nat) (es : List (Option Nat)) (y : Option Nat) :
      g.get x = some es → y ∈ es → Reach g t y → Reach g t x

theorem loop_sound (g : Graph) (t : Nat)
    (rec : List (Option Nat) → List (Option Nat) → Option (Bool × List (Option Nat)))
    (hrec : ∀ seen cands s, rec seen cands = some (true, s) → ∃ c ∈ cands, Reach g t c) :
    ∀ (cands seen : List (Option Nat)) (s : List (Option Nat)),
      loop g rec seen cands = some (true, s) → ∃ c ∈ cands, Reach g t c := by
  intro cands
  induction cands with
  | nil => intro seen s h; simp [loop] at h
  | cons tid rest ih =>
    intro seen s h
    cases hg : g.get tid with
    | none =>
      simp only [loop, hg] at h
      obtain ⟨c, hc, hr⟩ := ih seen s h; exact ⟨c, by simp [hc], hr⟩
    | some es =>
      cases es with
      | nil =>
        simp only [loop, hg] at h
        obtain ⟨c, hc, hr⟩ := ih seen s h; exact ⟨c, by simp [hc], hr⟩
      | cons e es' =>
        simp only [loop, hg] at h
        split at h
        · simp at h
        · cases hr : rec (seen ++ [tid]) (e :: es') with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨b, s'⟩
            cases b
            · simp only [hr] at h
              obtain ⟨c, hc, hr'⟩ := ih s' s h; exact ⟨c, by simp [hc], hr'⟩
            · obtain ⟨c, hc, hr'⟩ := hrec _ _ _ hr
              exact ⟨tid, by simp, .step tid (e :: es') c hg hc hr'⟩

theorem hasDeadlocked_sound (g : Graph) (t : Nat) : ∀ (f : Nat) (seen cands s : List (Option Nat)),
    hasDeadlocked g t f seen cands = some (true, s) → ∃ c ∈ cands, Reach g t c := by
  intro f
  induction f with
  | zero => intro seen cands s h; simp [hasDeadlocked] at h
  | succ f ih =>
    intro seen cands s h
    simp only [hasDeadlocked] at h
    split at h
    · rename_i hc
      exact ⟨some t, by simpa using hc, .here⟩
    · exact loop_sound g t _ (fun seen cands s h => ih seen cands s h) cands seen s h

/-- A path from `x` to `target` of `n` steps along which every thread waits for at most one lock
(the case without re-entrant imports), visiting no thread of `seen` and none twice. -/
inductive ChainPath (g : Graph) (t : Nat) : Nat → List (Option Nat) → Option Nat → Prop
  | here (seen : List (Option Nat)) : ChainPath g t 0 seen (some t)
  | step (n : Nat) (seen : List (Option Nat)) (x y : Option Nat) :
      g.get x = some [y] → seen.contains x = false → ChainPath g t n (seen ++ [x]) y →
      ChainPath g t (n + 1) seen x

theorem hasDeadlocked_chain (g : Graph) (t : Nat) :
    ∀ (n : Nat) (seen : List (Option Nat)) (x : Option Nat), ChainPath g t n seen x →
      ∀ f, n < f → ∃ s, hasDeadlocked g t f seen [x] = some (true, s) := by
  intro n seen x hp
  induction hp with
  | here seen =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact ⟨seen, by simp [hasDeadlocked]⟩
  | step n seen x y hx hs _ ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨s, hsr⟩ := ih f (by omega)
    by_cases hxt : x = some t
    · exact ⟨seen, by simp [hasDeadlocked, hxt]⟩
    · refine ⟨s, ?_⟩
      have hc : ([x].contains (some t)) = false := by
        simp only [List.contains_cons, List.contains_nil, Bool.or_false]
        exact beq_eq_false_iff_ne.mpr (Ne.symm hxt)
      simp only [hasDeadlocked, hc, Bool.false_eq_true, if_false, loop, hx, hs]
      rw [hsr]

/-- `_ModuleLock.has_deadlock` asks `_has_deadlocked(target_id=me, seen_ids=set(),
candidate_ids=[self.owner], blocking_on=_blocking_on)`, `:288-302`, before waiting for a lock
owned by another thread; the docstring of `_has_deadlocked` says it checks "if 'target_id' is
holding the same lock as another thread(s)", that is, whether waiting would close a cycle.
Proven here, for every `blocking_on` graph, `seen_ids` and candidate list: a `True` answer is
always right (the target is reachable from a candidate), and when every thread on the way waits
for one lock, a reachable target is always found (given recursion depth beyond the path length).
The general completeness, `DeadlockComplete`, is refuted. -/
def DeadlockDetection : Prop :=
  ∀ (g : Graph) (t : Nat),
    (∀ f seen cands s, hasDeadlocked g t f seen cands = some (true, s) →
      ∃ c ∈ cands, Reach g t c) ∧
    (∀ n seen x, ChainPath g t n seen x → ∀ f, n < f →
      ∃ s, hasDeadlocked g t f seen [x] = some (true, s))

theorem deadlockDetection_proven : DeadlockDetection := fun g t =>
  ⟨hasDeadlocked_sound g t, hasDeadlocked_chain g t⟩

/-- Completeness of `has_deadlock`: starting from the lock owner with no thread seen, whenever the
target is reachable (`_has_deadlocked` terminates within `|g| + 1` levels: each level adds a new
waiting thread to `seen_ids`), the answer is `True`. -/
def DeadlockComplete : Prop :=
  ∀ (g : Graph) (t : Nat) (owner : Option Nat), Reach g t owner →
    ∃ s, hasDeadlocked g t (g.length + 2) [] [owner] = some (true, s)

/-- Thread 1 holds the lock thread 0 wants. Thread 1 waits, in a re-entrant import, for a lock
it owns itself and for a lock of thread 2; thread 2 waits for a lock of thread 0. The cycle
0 -> 1 -> 2 -> 0 is missed: at the level `[1, 2]`, thread 1 is already in `seen_ids` and the
`return False` of :209-214 ends the loop before thread 2 is looked at. -/
def cycleGraph : Graph := [(1, [some 1, some 2]), (2, [some 0])]

theorem deadlockComplete_refuted : ¬ DeadlockComplete := by
  intro h
  have hr : Reach cycleGraph 0 (some 1) :=
    .step (some 1) [some 1, some 2] (some 2) rfl (by simp)
      (.step (some 2) [some 0] (some 0) rfl (by simp) .here)
  obtain ⟨s, hs⟩ := h cycleGraph 0 (some 1) hr
  have hv : hasDeadlocked cycleGraph 0 (cycleGraph.length + 2) [] [some 1] =
      some (false, [some 1]) := by decide
  rw [hv] at hs
  simp at hs

end PyLean.ImportSys.Deadlock
