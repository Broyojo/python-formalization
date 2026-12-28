import PyLean.CoreLibs.FutMod.CbLaw

/-! Wrong bodies, for which `CallbackLaw` is false -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

theorem apart_of {g : G BS BCall} {t i : Nat} {o : Ans} {c : FCall} {u : Nat} {o' : Ans} (r : ∀ t, g.run t = none) (l : g.log = [(t, .add i, o), (u, .fut c, o')] ∨ g.log = [(u, .fut c, o'), (t, .add i, o)]) : Apart g := by
  refine ⟨fun t u i h h' e => by simp [r] at e, fun t i h x e => by simp [r] at e, ?_⟩
  rcases l with l | l <;> rw [l] <;> simp
/-- `add_done_callback` that looks only at FINISHED (`futureAddDoneCallback_w1`): added after `cancel()`, the callback is never called. -/
theorem cb_w1_refuted : ¬ CallbackLawOf { add := fun W => futureAddDoneCallback_w1 W } := fun law => by
  let l : List (Nat × Act BCall) := [(0, .start (.fut .cancel))] ++ goes 0 12 ++ [(0, .start (.add 7))] ++ goes 0 7
  have h : ((runG (bsys { add := fun W => futureAddDoneCallback_w1 W } []) l { s := {} }).map fun g => decide (g.log = [(0, .add 7, .ok noneV), (0, .fut .cancel, .ok (boolV true))] ∧ (g.run 0).isNone = true ∧ g.s.did = [] ∧ finOf g.s.f ≠ none)) = some true := by decide +kernel
  obtain ⟨g, hg, v⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v1, v2, v3, v4⟩ := of_decide_eq_true v
  have r : ∀ t, g.run t = none := fun t => by
    by_cases ht : t = 0
    · subst ht; simpa using v2
    · rw [run_other hg (by simp [l, goes, ht])]
  have := (law [] g (by simp) ⟨l, hg⟩ (apart_of r (.inl v1))).2.2.2.2 r v4 _ (by rw [v1]; exact List.mem_cons_self) 7 rfl
  rw [v3] at this; cases this
/-- `add_done_callback` that calls the callback at once too when the future is not done (`futureAddDoneCallback_w2`) -/
theorem cb_w2_refuted : ¬ CallbackLawOf { add := fun W => futureAddDoneCallback_w2 W } := fun law => by
  let l : List (Nat × Act BCall) := [(0, .start (.add 7))] ++ goes 0 8
  have h : ((runG (bsys { add := fun W => futureAddDoneCallback_w2 W } []) l { s := {} }).map fun g => decide (g.log = [(0, .add 7, .ok noneV)] ∧ (g.run 0).isNone = true ∧ g.s.did = [7] ∧ finOf g.s.f = none)) = some true := by decide +kernel
  obtain ⟨g, hg, v⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v1, v2, v3, v4⟩ := of_decide_eq_true v
  have r : ∀ t, g.run t = none := fun t => by
    by_cases ht : t = 0
    · subst ht; simpa using v2
    · rw [run_other hg (by simp [l, goes, ht])]
  have a : Apart g := ⟨fun t u i h h' e => by simp [r] at e, fun t i h x e => by simp [r] at e, by rw [v1]; simp⟩
  exact (law [] g (by simp) ⟨l, hg⟩ a).2.1 (by rw [v3]; simp) v4
end PyLean.CoreLibs.FutMod
