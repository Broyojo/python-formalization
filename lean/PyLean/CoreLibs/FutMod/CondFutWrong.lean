import PyLean.CoreLibs.FutMod.CondFut

/-! Wrong bodies of `Condition`, for which the law of `Future` is false -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

/-- `notify_all` that wakes one: the second of two threads in `result()` sleeps on after `cancel()`. -/
theorem condFut_w1_refuted : ¬ FutureBodiesOf { notifyAll := fun W => conditionNotifyAll_w1 W } {} := fun law => by
  obtain ⟨g, ⟨_, _, h⟩, v⟩ := lawC_at law ([(0, .start (.result none))] ++ goes 0 14 ++ [(1, .start (.result none))] ++ goes 1 14 ++ [(2, .start .cancel)] ++ goes 2 19)
    (fun g => (decide (g.c.lock = none ∧ finD g.d ≠ none), sleepsB (fclient {}) { notifyAll := fun W => conditionNotifyAll_w1 W } g 1 1)) (a := (true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at v; have := of_decide_eq_true v.1
  exact h this.1 this.2 1 (sleeps_of v.2)
/-- `wait` that frees the lock before its own is in the deque: `cancel()` comes in between. -/
theorem condFut_w2_refuted : ¬ FutureBodiesOf { wait := fun W => conditionWait_w1 W } {} := fun law => by
  obtain ⟨g, ⟨_, _, h⟩, v⟩ := lawC_at law ([(0, .start (.result none))] ++ goes 0 12 ++ [(2, .start .cancel)] ++ goes 2 17 ++ goes 0 2)
    (fun g => (decide (g.c.lock = none ∧ finD g.d ≠ none), sleepsB (fclient {}) { wait := fun W => conditionWait_w1 W } g 0 0)) (a := (true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at v; have := of_decide_eq_true v.1
  exact h this.1 this.2 0 (sleeps_of v.2)
end PyLean.CoreLibs.FutMod
