import PyLean.Registry

/-!
A loop that need not end: `step` gives the next state, or the result. `turns` runs it with fuel, as the models do; `Runs` says what the result is, without fuel.
-/

namespace PyLean.CoreLibs.Loop
variable {σ ρ : Type}

/-- The loop with at most n turns; `none` when that is too few -/
def turns (step : σ → σ ⊕ ρ) : Nat → σ → Option ρ
  | 0, _ => none
  | n + 1, s => match step s with
    | .inr r => some r
    | .inl t => turns step n t
/-- The loop that starts with s ends with r. -/
inductive Runs (step : σ → σ ⊕ ρ) : σ → ρ → Prop
  | stop {s r} : step s = .inr r → Runs step s r
  | again {s t r} : step s = .inl t → Runs step t r → Runs step s r

theorem turns_iff (step : σ → σ ⊕ ρ) (s : σ) (r : ρ) : (∃ n, turns step n s = some r) ↔ Runs step s r := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => simp [turns] at h
    | succ n ih =>
      unfold turns at h
      cases e : step s with
      | inl t => rw [e] at h; exact .again e (ih t h)
      | inr q => rw [e] at h; exact .stop (by rw [e]; simpa using h)
  · intro h
    induction h with
    | stop e => exact ⟨1, by simp [turns, e]⟩
    | again e _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by simp [turns, e, h]⟩
theorem runs_det {step : σ → σ ⊕ ρ} {s : σ} {a b : ρ} (x : Runs step s a) (y : Runs step s b) : a = b := by
  induction x with
  | stop e => cases y with
    | stop f => rw [e] at f; simpa using f
    | again f _ => rw [e] at f; simp at f
  | again e _ ih => cases y with
    | stop f => rw [e] at f; simp at f
    | again f y => rw [e] at f; exact ih (by simp at f; exact f ▸ y)
theorem map_iff {τ : Type} (step : σ → σ ⊕ ρ) (s : σ) (g : ρ → τ) (r : τ) : (∃ n, (turns step n s).map g = some r) ↔ ∃ q, Runs step s q ∧ r = g q := by
  constructor
  · rintro ⟨n, h⟩
    cases e : turns step n s with
    | none => rw [e] at h; simp at h
    | some q => rw [e] at h; exact ⟨q, (turns_iff step s q).1 ⟨n, e⟩, by simpa using h.symm⟩
  · rintro ⟨q, h, rfl⟩
    obtain ⟨n, e⟩ := (turns_iff step s q).2 h
    exact ⟨n, by simp [e]⟩
/-- Two loops with the same turns, but for what is made of the result -/
theorem turns_map {τ : Type} {step : σ → σ ⊕ ρ} {step' : σ → σ ⊕ τ} {g : ρ → τ} (h : ∀ s, step' s = (step s).map id g) (n : Nat) (s : σ) : turns step' n s = (turns step n s).map g := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold turns
    rw [h s]
    cases step s with
    | inl t => exact ih t
    | inr r => rfl
/-- A function with fuel has one result at most when its results are those of a loop. -/
theorem only {τ : Type} {step : σ → σ ⊕ ρ} {s : σ} {g : ρ → τ} {F : Nat → Option τ} (h : ∀ r, (∃ n, F n = some r) ↔ ∃ q, Runs step s q ∧ r = g q) {n k : Nat} {a b : τ} (x : F n = some a) (y : (turns step k s).map g = some b) : a = b := by
  obtain ⟨p, hp, rfl⟩ := (h a).1 ⟨n, x⟩
  obtain ⟨q, hq, rfl⟩ := (map_iff step s g b).1 ⟨k, y⟩
  rw [runs_det hp hq]

end PyLean.CoreLibs.Loop
