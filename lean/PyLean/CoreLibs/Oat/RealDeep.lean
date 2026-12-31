import PyLean.CoreLibs.Oat.Deep
import PyLean.CoreLibs.Oat.Real

/-! The objects of the difftest that have a dict of their own are what the law of Deep is about. -/

namespace PyLean.CoreLibs.Oat.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Oat

theorem at_put (l : List (V × V)) (k v : V) (n : List Nat) : at_ (put l k v) n = if n = key k then some v else at_ l n := by
  have h1 : ∀ l : List (V × V), at_ (l.map fun p => if key p.1 = key k then (p.1, v) else p) n = if n = key k then (at_ l n).map fun _ => v else at_ l n := by
    intro l
    induction l with
    | nil => simp [at_]
    | cons p l ih =>
      unfold at_ at ih ⊢
      by_cases a : key p.1 = n
      · by_cases b : n = key k <;> simp [a, b]
      · by_cases c : key p.1 = key k
        · have a' : ¬n = key k := fun h => a (c.trans h.symm)
          have a2 : ¬key k = n := fun h => a' h.symm
          simp only [if_neg a'] at ih ⊢
          simpa [c, a2] using ih
        · simpa [a, c] using ih
  have h2 : ∀ l : List (V × V), at_ (l ++ [(k, v)]) n = (at_ l n).or (if n = key k then some v else none) := by
    intro l
    unfold at_
    rw [List.find?_append]
    cases l.find? fun p => decide (key p.1 = n) with
    | some p => simp
    | none => by_cases b : key k = n <;> simp [b, eq_comm]
  unfold put
  split
  · next h =>
    rw [h1]; split
    · next e => subst e; obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 h; rw [h]; rfl
    · rfl
  · next h =>
    rw [h2]; split
    · next e => subst e; simp at h; rw [h]; rfl
    · simp
theorem at_drop (l : List (V × V)) (k n : List Nat) : at_ (l.filter fun p => key p.1 ≠ k) n = if n = k then none else at_ l n := by
  induction l with
  | nil => simp [at_]
  | cons p l ih =>
    unfold at_ at ih ⊢
    by_cases a : key p.1 = k
    · by_cases b : n = k
      · simp_all
      · have : key p.1 ≠ n := fun h => b (h.symm.trans a)
        simp_all
    · by_cases b : key p.1 = n <;> simp_all

def has (s : St) (v : V) (n : List Nat) : Option V := match v with | .o k => at_ (s.dicts.getD (s.of.getD k 0) []) n | _ => none
/-- An object of the case whose class keeps the values in the object -/
def Own (C : Array Ob) (s : St) (v : V) : Prop := ∃ n, v = .o n ∧ (C.getD n {}).place = .inline ∧ s.of.getD n 0 < s.dicts.size
theorem plain (C : Array Ob) (hook : Act) : Plain (world C hook) has (Own C) where
  usual := by
    rintro s _ ⟨n, rfl, p, _⟩
    exact ⟨rfl, by show decide ((C.getD n {}).place = .inline) = true; rw [p]; rfl⟩
  store := by
    rintro s _ name x ⟨n, rfl, p, b⟩
    refine ⟨_, rfl, ⟨n, rfl, p, by simpa using b⟩, fun m => ?_⟩
    show at_ ((s.dicts.setIfInBounds (s.of.getD n 0) (put (s.dicts.getD (s.of.getD n 0) []) name x)).getD (s.of.getD n 0) []) m = _
    rw [show (s.dicts.setIfInBounds (s.of.getD n 0) (put (s.dicts.getD (s.of.getD n 0) []) name x)).getD (s.of.getD n 0) [] = put (s.dicts.getD (s.of.getD n 0) []) name x by simp only [Array.getD, Array.size_setIfInBounds, b]; simp]
    exact at_put _ _ _ _
  drop := by
    rintro s _ name x ⟨n, rfl, p, b⟩ g
    have g : at_ (s.dicts.getD (s.of.getD n 0) []) (key name) = some x := g
    refine ⟨{ s with dicts := s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name) }, ?_, ⟨n, rfl, p, by simpa using b⟩, fun m => ?_⟩
    · show dictGo (s.of.getD n 0) name none s = _
      simp only [dictGo, g]; rfl
    · show at_ ((s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name)).getD (s.of.getD n 0) []) m = _
      rw [show (s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name)).getD (s.of.getD n 0) [] = (s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name by simp only [Array.getD, Array.size_setIfInBounds, b]; simp]
      exact at_drop _ _ _
  absent := by
    rintro s _ name ⟨n, rfl, p, b⟩ g
    have g : at_ (s.dicts.getD (s.of.getD n 0) []) (key name) = none := g
    refine ⟨s.excs.size, (newEx "KeyError" (key name) s).2, ?_, ?_, fun _ => rfl⟩
    · show dictGo (s.of.getD n 0) name none s = _
      simp only [dictGo, g]; rfl
    · show isKE (newEx "KeyError" (key name) s).2 s.excs.size = true
      simp [isKE, newEx]
end PyLean.CoreLibs.Oat.Real
