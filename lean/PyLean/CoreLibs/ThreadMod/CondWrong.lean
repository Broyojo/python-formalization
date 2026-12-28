import PyLean.CoreLibs.ThreadMod.CondClients

/-! Wrong bodies of `Condition`, for which the laws of its clients are false -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

/-! ### Wrong bodies of `Condition` -/

theorem lawC_at {D C : Type} {X : Client D C} {B : CBodies} {d : D} {Q : GC D C → Prop} {A : Type} (law : ∀ g, ReachC X B d g → Q g) (l : List (Nat × Act C)) (view : GC D C → A) {a : A} (h : (runC X B l { d := d }).map view = some a) : ∃ g, Q g ∧ view g = a := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨g, law g ⟨l, hg⟩, rfl⟩
def sleepsB {D C : Type} (X : Client D C) (B : CBodies) (g : GC D C) (t i : Nat) : Bool := g.c.held i && decide (nextQ X B g t = some (.call "_.acquire()" [wV i]))
theorem sleeps_of {D C : Type} {X : Client D C} {B : CBodies} {g : GC D C} {t i : Nat} (h : sleepsB X B g t i = true) : Sleeps X B g t := by
  unfold sleepsB at h; rw [Bool.and_eq_true] at h; exact ⟨i, [], h.1, _, .inl rfl, of_decide_eq_true h.2⟩
/-- `wait` that frees the lock before its own is in the deque: `set` comes in between, wakes nobody, and the thread sleeps on though the flag is True. -/
theorem cond_w1_refuted : ¬ EventBodiesOf { wait := fun W => conditionWait_w1 W } (fun W => eventSet W) fun W => eventWait W := fun law => by
  obtain ⟨g, ⟨_, h, _⟩, v⟩ := lawC_at (law fun _ => 0) ([(0, .start (.wait none))] ++ goes 0 11 ++ [(1, .start .set)] ++ goes 1 14 ++ goes 0 2)
    (fun g => (decide (g.c.lock = none ∧ g.d.value = boolV true), sleepsB (eclient (fun W => eventSet W) fun W => eventWait W) { wait := fun W => conditionWait_w1 W } g 0 0)) (a := (true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at v; have := of_decide_eq_true v.1
  exact h this.1 this.2 0 (sleeps_of v.2)
/-- `notify_all` that wakes one: the other of two threads sleeps on. -/
theorem cond_w2_refuted : ¬ EventBodiesOf { notifyAll := fun W => conditionNotifyAll_w1 W } (fun W => eventSet W) fun W => eventWait W := fun law => by
  obtain ⟨g, ⟨_, h, _⟩, v⟩ := lawC_at (law fun _ => 0) ([(0, .start (.wait none))] ++ goes 0 13 ++ [(1, .start (.wait none))] ++ goes 1 13 ++ [(2, .start .set)] ++ goes 2 16)
    (fun g => (decide (g.c.lock = none ∧ g.d.value = boolV true), sleepsB (eclient (fun W => eventSet W) fun W => eventWait W) { notifyAll := fun W => conditionNotifyAll_w1 W } g 1 1)) (a := (true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at v; have := of_decide_eq_true v.1
  exact h this.1 this.2 1 (sleeps_of v.2)
theorem runC_other {D C : Type} {X : Client D C} {B : CBodies} {t : Nat} : ∀ {l : List (Nat × Act C)} {g0 g : GC D C}, runC X B l g0 = some g → t ∉ l.map (·.1) → g.run t = g0.run t
  | [], g0, g, h, _ => by cases h; rfl
  | (u, a) :: l, g0, g, h, n => by
    simp only [List.map_cons, List.mem_cons, not_or] at n
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [runC_other h2 n.2]; unfold stepC at h1
    repeat' split at h1
    all_goals first | cases h1 | skip
    all_goals first | rfl | exact upd_other _ n.1 _
/-- `wait` that says True after its time has ended: nobody has called `set`. -/
theorem cond_w3_refuted : ¬ EventBodiesOf { wait := fun W => conditionWait_w4 W } (fun W => eventSet W) fun W => eventWait W := fun law => by
  let l : List (Nat × Act ECall) := [(0, .start (.wait (some 5)))] ++ goes 0 19
  have h : ((runC (eclient (fun W => eventSet W) fun W => eventWait W) { wait := fun W => conditionWait_w4 W } l { d := { value := boolV false, init := noneV, times := fun _ => 0 } }).map fun g => decide (g.log = [(0, .wait (some 5), .ok (boolV true))] ∧ (g.run 0).isNone = true)) = some true := by decide +kernel
  obtain ⟨g, hg, v⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v, r⟩ := of_decide_eq_true v
  have := (law (fun _ => 0) g ⟨l, hg⟩).2.2 (by rw [v]; simp) (fun t h' e => by
    by_cases ht : t = 0
    · subst ht; rw [e] at r; cases r
    · rw [runC_other hg (by simp [l, goes, ht])] at e; cases e) _ (by rw [v]; exact List.mem_cons_self) _ rfl
  exact absurd this (by decide)
/-- The same as the first for `Semaphore`: a permit is there, and the thread sleeps on. -/
theorem cond_w4_refuted : ¬ SemBodiesOf false { wait := fun W => conditionWait_w1 W } (fun k W => semaphoreAcquire W k) fun W => semaphoreRelease W := fun law => by
  let X := sclient (fun k W => semaphoreAcquire W k) fun W => semaphoreRelease W
  let l : List (Nat × Act SCall) := [(0, .start (.acquire .forever))] ++ goes 0 12 ++ [(1, .start (.release 1))] ++ goes 1 13 ++ goes 0 1
  have h : ((runC X { wait := fun W => conditionWait_w1 W } l { d := { value := .int 0, init := .int 0, times := fun _ => 0 } }).map fun g => decide (g.c.lock = none ∧ g.d.value = .int 1 ∧ (g.run 1).isNone = true ∧ sleepsB X { wait := fun W => conditionWait_w1 W } g 0 0 = true)) = some true := by decide +kernel
  obtain ⟨g, hg, v⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v1, v2, v3, v4⟩ := of_decide_eq_true v
  obtain ⟨i, e, _, _, _, _, z, _⟩ := law 0 (fun _ => 0) g (by omega) ⟨l, hg⟩
  have := z v1 (fun t => by
    by_cases ht : t = 0
    · subst ht; exact .inr (sleeps_of v4)
    by_cases ht' : t = 1
    · subst ht'; exact .inl (by simpa using v3)
    · exact .inl (by rw [runC_other hg (by simp [l, goes, ht, ht'])])) ⟨0, sleeps_of v4⟩
  subst this; rw [v2] at e; cases e
/-- The same for `BoundedSemaphore`, from the value 1. -/
theorem cond_w5_refuted : ¬ SemBodiesOf true { wait := fun W => conditionWait_w1 W } (fun k W => semaphoreAcquire W k) fun W => boundedSemaphoreRelease W := fun law => by
  let X := sclient (fun k W => semaphoreAcquire W k) fun W => boundedSemaphoreRelease W
  let l : List (Nat × Act SCall) := [(2, .start (.acquire .forever))] ++ goes 2 9 ++ [(0, .start (.acquire .forever))] ++ goes 0 12 ++ [(1, .start (.release 1))] ++ goes 1 15 ++ goes 0 1
  have h : ((runC X { wait := fun W => conditionWait_w1 W } l { d := { value := .int 1, init := .int 1, times := fun _ => 0 } }).map fun g => decide (g.c.lock = none ∧ g.d.value = .int 1 ∧ (g.run 1).isNone = true ∧ (g.run 2).isNone = true ∧ sleepsB X { wait := fun W => conditionWait_w1 W } g 0 0 = true)) = some true := by decide +kernel
  obtain ⟨g, hg, v⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v1, v2, v3, v5, v4⟩ := of_decide_eq_true v
  obtain ⟨i, e, _, _, _, _, z, _⟩ := law 1 (fun _ => 0) g (by omega) ⟨l, hg⟩
  have := z v1 (fun t => by
    by_cases ht : t = 0
    · subst ht; exact .inr (sleeps_of v4)
    by_cases ht' : t = 1
    · subst ht'; exact .inl (by simpa using v3)
    by_cases h2 : t = 2
    · subst h2; exact .inl (by simpa using v5)
    · exact .inl (by rw [runC_other hg (by simp [l, goes, ht, ht', h2])])) ⟨0, sleeps_of v4⟩
  subst this; rw [v2] at e; cases e
end PyLean.CoreLibs.ThreadMod
