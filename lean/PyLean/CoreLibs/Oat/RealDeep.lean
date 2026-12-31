import PyLean.CoreLibs.Oat.Deep
import PyLean.CoreLibs.Oat.Real

/-! The objects of the difftest that have a dict of their own are what the law of Deep is about. -/

namespace PyLean.CoreLibs.Oat.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Oat
open PyLean.CoreLibs.Cll (cut)
open PyLean.CoreLibs.Osv (codes)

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
theorem modify_push {α : Type} (a : Array α) (x : α) (f : α → α) : (a.push x).modify a.size f = a.push (f x) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have h3 : i < a.size + 1 := by simpa using h2
    rw [Array.getElem_modify, Array.getElem_push, Array.getElem_push]
    split <;> split <;> first | rfl | omega
/-- The AttributeError of _PyObject_StoreInstanceAttribute() is the one that _PyObject_GenericSetAttrWithDict() makes elsewhere. -/
theorem missing_own (C : Array Ob) (hook : Act) (n : Nat) (l : List Nat) (s : St) : MissingAt (β := Unit) (world C hook) ((world C hook).typeOf (.o n) s) (.o n) (.s l) "'" s
    (.error (.out s.excs.size), (noAttr (codes "'" ++ codes (cut 100 (tpName C (.k n))) ++ codes "' object has no attribute '" ++ l ++ codes "'") (.o n) (.s l) s).2) := by
  intro e s1 h
  cases h
  refine ⟨fun q => ?_, fun _ _ _ => ?_⟩
  · simp [world, w1, w0, isAE, newEx] at q
  · show Try (setErr hook s.excs.size "name" (.s l) _) _ _
    simp [setErr, newEx, Try, world, w1, w0, noAttr, codes, typeOf, modify_push, key]
theorem plain (C : Array Ob) (hook : Act) : Plain (world C hook) has (Own C) where
  usual := by
    rintro s _ ⟨n, rfl, p, _⟩
    exact ⟨rfl, by show decide ((C.getD n {}).place = .inline) = true; rw [p]; rfl⟩
  store := by
    rintro s _ name x ⟨n, rfl, p, b⟩
    have go : ∃ o, (world C hook).storeInline (.o n) name (some x) s = (.ok (), { s with own := o, dicts := s.dicts.setIfInBounds (s.of.getD n 0) (put (s.dicts.getD (s.of.getD n 0) []) name x) }) := by
      show ∃ o, inlineGo _ n name (some x) s = _
      cases name with
      | s l => exact ⟨s.own, by simp [inlineGo, dictGo]⟩
      | _ => exact ⟨n :: s.own, rfl⟩
    obtain ⟨o, go⟩ := go
    refine ⟨_, go, ⟨n, rfl, p, by simpa using b⟩, fun m => ?_⟩
    show at_ ((s.dicts.setIfInBounds (s.of.getD n 0) (put (s.dicts.getD (s.of.getD n 0) []) name x)).getD (s.of.getD n 0) []) m = _
    rw [show (s.dicts.setIfInBounds (s.of.getD n 0) (put (s.dicts.getD (s.of.getD n 0) []) name x)).getD (s.of.getD n 0) [] = put (s.dicts.getD (s.of.getD n 0) []) name x by simp only [Array.getD, Array.size_setIfInBounds, b]; simp]
    exact at_put _ _ _ _
  drop := by
    rintro s _ name x ⟨n, rfl, p, b⟩ g
    have g : at_ (s.dicts.getD (s.of.getD n 0) []) (key name) = some x := g
    refine ⟨{ s with dicts := s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name) }, ?_, ⟨n, rfl, p, by simpa using b⟩, fun m => ?_⟩
    · show inlineGo _ n name none s = _
      cases name with
      | s l => simp only [inlineGo, g, dictGo]; simp
      | _ => simp only [inlineGo, dictGo, g]; rfl
    · show at_ ((s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name)).getD (s.of.getD n 0) []) m = _
      rw [show (s.dicts.setIfInBounds (s.of.getD n 0) ((s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name)).getD (s.of.getD n 0) [] = (s.dicts.getD (s.of.getD n 0) []).filter fun p => key p.1 ≠ key name by simp only [Array.getD, Array.size_setIfInBounds, b]; simp]
      exact at_drop _ _ _
  absent := by
    rintro s _ name ⟨n, rfl, p, b⟩ g
    have g : at_ (s.dicts.getD (s.of.getD n 0) []) (key name) = none := g
    by_cases q : (∃ l, name = .s l) ∧ s.own.contains n = false
    · obtain ⟨⟨l, rfl⟩, w⟩ := q
      let msg := codes "'" ++ codes (cut 100 (tpName C (.k n))) ++ codes "' object has no attribute '" ++ l ++ codes "'"
      refine ⟨s.excs.size, (noAttr msg (.o n) (.s l) s).2, ?_, fun _ => rfl, .inr ⟨?_, ?_⟩⟩
      · show inlineGo msg n (.s l) none s = _
        simp only [inlineGo, w, g]; rfl
      · show isKE (noAttr msg (.o n) (.s l) s).2 s.excs.size = false
        simp [isKE, noAttr]
      · exact missing_own C hook n l s
    · refine ⟨s.excs.size, (newEx "KeyError" (key name) s).2, ?_, fun _ => rfl, .inl ?_⟩
      · show inlineGo _ n name none s = _
        cases name with
        | s l =>
          have w : s.own.contains n = true := (Bool.not_eq_false _).mp fun w => q ⟨⟨l, rfl⟩, w⟩
          simp only [inlineGo, w, dictGo, g]; rfl
        | _ => simp only [inlineGo, dictGo, g]; rfl
      · show isKE (newEx "KeyError" (key name) s).2 s.excs.size = true
        simp [isKE, newEx]
end PyLean.CoreLibs.Oat.Real
