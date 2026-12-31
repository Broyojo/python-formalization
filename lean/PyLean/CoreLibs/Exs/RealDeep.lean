import PyLean.CoreLibs.Exs.Deep
import PyLean.CoreLibs.Exs.Real

/-! The hypotheses of Exs/Deep.lean hold for ordinary exceptions in the world of the difftest. -/

namespace PyLean.CoreLibs.Exs.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs

variable {C : Array Cls} {R : Array Act}
/-- `raise ValueError`, also when an exception is handled: what Deep.raises asks of the class, of its call and of the new exception -/
theorem value_error (s : T) : (world C R).isExcClass (.c 5) s = true ∧ ∃ e s1, (world C R).callNoArgs (.c 5) (s.set none) = (.ok e, s1) ∧ (world C R).isExc e s1 = true ∧ (world C R).tb e s1 = none ∧ s1.top = s.top ∧ s1.below = s.below ∧ s1.ctx = s.ctx ∧
    ∀ f : V → Option V, (world C R).tb e { s1 with ctx := f } = none ∧ (world C R).isExc e { s1 with ctx := f } = true := by
  have get {α : Type} (a : Array α) (x d : α) : (a.push x).getD a.size d = x := by simp [Array.getD]
  have h5 : isCls C (.c 5) = true := by simp [isCls, sub, under, cls, builtins]
  refine ⟨h5, .e s.out.excs.size, { s with cur := none, out := { s.out with excs := s.out.excs.push ⟨5, [], .none, [], false⟩ } }, ?_, ?_, ?_, rfl, rfl, rfl, fun f => ⟨?_, ?_⟩⟩
  · simp [world, callC, cls, builtins, checked, thn, newExc, St.set]
  · show isCls C (.c (exOf s.out.excs.size _).cls) = true; unfold exOf; dsimp only; rw [get]; exact h5
  · show (exOf s.out.excs.size _).tb = none; unfold exOf; dsimp only; rw [get]
  · show (exOf s.out.excs.size _).tb = none; unfold exOf; dsimp only; rw [get]
  · show isCls C (.c (exOf s.out.excs.size _).cls) = true; unfold exOf; dsimp only; rw [get]; exact h5
/-- An exception takes the traceback that it has: what Deep.back asks. -/
theorem traceback_again (n k : Nat) (s : T) (h : (world C R).tb (.e n) s = some (.tb k)) : (world C R).setTb (.e n) (.tb k) s = (.ok (), s) := by
  have h : (exOf n s).tb = some (.tb k) := h
  show (Except.ok (), setExc n (fun x => { x with tb := some (.tb k) }) s) = _
  have : s.out.excs.modify n (fun x => { x with tb := some (.tb k) }) = s.out.excs := by
    apply Array.ext
    · simp
    · intro i h1 h2
      rw [Array.getElem_modify]
      split
      · next e =>
        subst e
        have : exOf n s = s.out.excs[n] := by simp [exOf, Array.getD, h2]
        rw [this] at h; generalize s.out.excs[n] = a at h ⊢; cases a; cases h; rfl
      · rfl
  unfold setExc; rw [this]
/-- (LookupError, (ValueError, KeyError)) has one level of tuples in it, and the depth of the calls is no limit: what Deep.leaves asks -/
theorem two_levels : ∃ s : T, ∃ x, Flat (world C R) s 2 x ∧ (world C R).isTuple x s = true ∧ ∀ k < 2, (world C R).reached (0 + k) s = false := by
  refine ⟨{ out := { seqs := #[[.c 5, .c 2], [.c 6, .t 0]] } }, .t 1, fun _ i hi => ?_, rfl, fun k h => ?_⟩
  · have : i = .c 6 ∨ i = .t 0 := by simpa [world, itemsOf] using hi
    rcases this with rfl | rfl
    · exact fun h => by cases h
    · intro _ j hj
      have : j = .c 5 ∨ j = .c 2 := by simpa [world, itemsOf] using hj
      rcases this with rfl | rfl <;> rfl
  · show decide (40 < 0 + k) = false; simp; omega
end PyLean.CoreLibs.Exs.Real
