import PyLean.CoreLibs.FutMod.FutLaw

/-! The law of `Future` for all schedules: wrong bodies for which it is false -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

/-! ### Wrong bodies -/

def S (B : Bodies) (l : List (Nat × Act FCall)) : Option (G FS FCall) := runG (fsys B) l { s := {} }
/-- The law at the end of one schedule, as far as `view` shows it -/
theorem at_end {B : Bodies} {A : Type} (law : FutureLawOf B) (l : List (Nat × Act FCall)) (view : G FS FCall → A) {a : A} (h : (S B l).map view = some a) :
    ∃ g : G FS FCall, ((∀ x ∈ g.log, Fits (finOf g.s) x.2.1 x.2.2) ∧ (wins g.log).length ≤ 1 ∧ (g.s.lock = none → finOf g.s ≠ none → g.s.q = [])) ∧ view g = a :=
  law_at law l view h
/-- `set_result` that does not refuse a finished future: the second call takes the place of the first. -/
theorem future_w1_refuted : ¬ FutureLawOf { res := fun n W => futureSetResult_w1 W n } := fun law => by
  obtain ⟨g, ⟨_, h, _⟩, v⟩ := at_end law ([(0, .start (.set false (.int 1)))] ++ goes 0 12 ++ [(0, .start (.set false (.int 2)))] ++ goes 0 12) (fun g => (wins g.log).length) (a := 2) (by decide +kernel)
  rw [v] at h; exact absurd h (by decide)
/-- `set_exception` that does not refuse a finished future: `result()` has given 1, and the future says that it has raised. -/
theorem future_w2_refuted : ¬ FutureLawOf { exc := fun n W => futureSetException_w1 W n } := fun law => by
  obtain ⟨g, ⟨_, h, _⟩, v⟩ := at_end law ([(0, .start (.set false (.int 1)))] ++ goes 0 12 ++ [(0, .start (.set true (.int 2)))] ++ goes 0 12) (fun g => (wins g.log).length) (a := 2) (by decide +kernel)
  rw [v] at h; exact absurd h (by decide)
/-- `result` that gives None after the timeout: the future is still pending. -/
theorem future_w3_refuted : ¬ FutureLawOf { result := fun W => futureResult_w1 W } := fun law => by
  obtain ⟨g, ⟨h, _, _⟩, v⟩ := at_end law ([(0, .start (.result (some 5)))] ++ goes 0 11) (fun g => decide (g.log = [(0, .result (some 5), .ok noneV)] ∧ finOf g.s = none)) (a := true) (by decide +kernel)
  have v := of_decide_eq_true v; rw [v.1, v.2] at h
  have := h _ List.mem_cons_self; simp [Fits] at this
/-- `cancel` that wakes one thread and not all: the second sleeps on. -/
theorem future_w4_refuted : ¬ FutureLawOf { cancel := fun W => futureCancel_w3 W } := fun law => by
  obtain ⟨g, ⟨_, _, h⟩, v⟩ := at_end law ([(0, .start (.result none))] ++ goes 0 6 ++ [(1, .start (.result none))] ++ goes 1 6 ++ [(2, .start .cancel)] ++ goes 2 9) (fun g => decide (g.s.lock = none ∧ finOf g.s ≠ none ∧ g.s.q = [1])) (a := true) (by decide +kernel)
  have v := of_decide_eq_true v; have := h v.1 v.2.1; rw [v.2.2] at this; simp at this
end PyLean.CoreLibs.FutMod
