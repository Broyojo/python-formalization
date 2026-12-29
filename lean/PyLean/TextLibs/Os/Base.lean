import PyLean.TextLibs.Pyd.Cli
import PyLean.TextLibs.Pyd.CliWrong

/-! Lib/os.py in the frame of Pdb/Out.lean: truth and equality of objects, and what more turns of a loop change -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `if v: a else: b`: an object is asked for its truth. -/
def ifM {β : Type} (v : V) (a b : M β) : M β := match v with
  | .obj n => do let t ← call "bool" [.obj n]; if t.truth = true then a else b
  | v => if v.truth = true then a else b
/-- v is true and A holds, or it is not and B holds; an object is asked, which can raise. -/
def IsTrue {β : Type} (v : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop :=
  (∀ n, v = .obj n → On (w.ask "bool" [v] s) y fun t s => (t.truth = true → A s) ∧ (¬t.truth = true → B s)) ∧ ((∀ n, v ≠ .obj n) → (v.truth = true → A s) ∧ (¬v.truth = true → B s))
theorem ifM_iff {β : Type} {v w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IsTrue v w s y A B ↔ y = ifM v a b w s := by
  unfold IsTrue
  by_cases h : ∃ n, v = .obj n
  · obtain ⟨n, rfl⟩ := h
    have : y = ifM (.obj n) a b w s ↔ On (w.ask "bool" [.obj n] s) y fun t s => (t.truth = true → A s) ∧ (¬t.truth = true → B s) := by
      unfold ifM; simp only [bind_run, ite_run]; exact (on_iff fun _ _ => if_iff (h1 _) (h2 _)).symm
    rw [this]; exact ⟨fun l => l.1 n rfl, fun l => ⟨fun _ _ => l, fun q => absurd rfl (q n)⟩⟩
  · have e : ifM v a b = if v.truth = true then a else b := by cases v <;> first | rfl | exact absurd ⟨_, rfl⟩ h
    rw [e, ite_run, ← if_iff (h1 s) (h2 s)]
    exact ⟨fun l => l.2 fun n q => h ⟨n, q⟩, fun l => ⟨fun n q => absurd ⟨n, q⟩ h, fun _ => l⟩⟩
/-- True is 1 and False is 0. -/
def num : V → V | .bool b => .int (if b then 1 else 0) | v => v
def isObj : V → Bool | .obj _ => true | _ => false
/-- `if a == b: x else: y` -/
def sameM {β : Type} (a b : V) (x y : M β) : M β := if isObj a = true ∨ isObj b = true then do ifM (← call "==" [a, b]) x y else if num a = num b then x else y
def Same {β : Type} (a b : V) (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop :=
  (isObj a = true ∨ isObj b = true → On (w.ask "==" [a, b] s) y fun t s => IsTrue t w s y A B) ∧ (¬(isObj a = true ∨ isObj b = true) → (num a = num b → A s) ∧ (¬num a = num b → B s))
theorem sameM_iff {β : Type} {a b w s} {y : R β} {A B : S → Prop} {x z : M β} (h1 : ∀ s, A s ↔ y = x w s) (h2 : ∀ s, B s ↔ y = z w s) : Same a b w s y A B ↔ y = sameM a b x z w s := by
  unfold sameM; simp only [ite_run, bind_run]; exact if_iff (on_iff fun _ _ => ifM_iff h1 h2) (if_iff (h1 _) (h2 _))

/-- A global name of os.py: the state has it under the name os.n. -/
def nameM (n : String) : M V := fun _ s => match s.attrs (cs ("os." ++ n)) with | some v => (.ok v, s) | none => (.error (noName n), s)
def OfName {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs ("os." ++ n)) = none → y = (.error (noName n), s)) ∧ ∀ v, s.attrs (cs ("os." ++ n)) = some v → K v
theorem ofName_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : OfName s n y K ↔ y = Then (nameM n w s) k := by
  unfold OfName nameM
  cases s.attrs (cs ("os." ++ n)) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some a => exact ⟨fun l => (h a).1 (l.2 a rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h a).2 l⟩⟩

/-! ### A number of turns or of nested calls -/
/-- What a reaches with its turns, b reaches too. -/
def Le {β : Type} (a b : M β) : Prop := ∀ w s, (a w s).1 ≠ .error fuelX → b w s = a w s
/-- When n turns are enough for a result, more turns change nothing. -/
def Settled {β : Type} (p : Nat → M β) : Prop := ∀ n m, n ≤ m → Le (p n) (p m)
theorem le_refl {β : Type} (m : M β) : Le m m := fun _ _ _ => rfl
theorem le_none {β : Type} (m : M β) : Le (raise fuelX) m := fun _ _ h => absurd rfl h
theorem le_bind {α β : Type} {p p' : M α} {q q' : α → M β} (h1 : Le p p') (h2 : ∀ a, Le (q a) (q' a)) : Le (p >>= q) (p' >>= q') := by
  intro w s h
  simp only [bind_run] at h ⊢
  rcases e : p w s with ⟨x | a, s'⟩
  · rw [e] at h; rw [h1 w s (by rw [e]; intro q; cases q; exact h rfl), e]; rfl
  · rw [e] at h; rw [h1 w s (by rw [e]; intro q; cases q), e]; exact h2 a w s' h
theorem le_ite {β : Type} {c : Prop} [Decidable c] {p q p' q' : M β} (h1 : Le p p') (h2 : Le q q') : Le (if c then p else q) (if c then p' else q') := by by_cases h : c <;> simp only [h, if_true, if_false] <;> assumption
theorem le_ifM {β : Type} {v} {p q p' q' : M β} (h1 : Le p p') (h2 : Le q q') : Le (ifM v p q) (ifM v p' q') := by
  unfold ifM; cases v <;> first | exact le_ite h1 h2 | exact le_bind (le_refl _) fun _ => le_ite h1 h2
theorem le_same {β : Type} {a b} {p q p' q' : M β} (h1 : Le p p') (h2 : Le q q') : Le (sameM a b p q) (sameM a b p' q') := by
  unfold sameM; exact le_ite (le_bind (le_refl _) fun _ => le_ifM h1 h2) (le_ite h1 h2)
theorem le_try {β : Type} {p p' : M β} {c} {h h' : X → M β} (hc : ¬c.any fuelX.is = true) (h1 : Le p p') (h2 : ∀ e, Le (h e) (h' e)) : Le (tryX p c h) (tryX p' c h') := by
  intro w s q
  simp only [try_else, Else] at q ⊢
  rcases e : p w s with ⟨x | a, s'⟩
  · by_cases z : x = fuelX
    · subst z; rw [e] at q; simp only [if_neg hc] at q; exact absurd rfl q
    · rw [h1 w s (by rw [e]; intro q; cases q; exact z rfl), e]
      rw [e] at q; simp only at q ⊢
      split
      · rename_i k; rw [if_pos k] at q; exact h2 x w s' q
      · rfl
  · rw [h1 w s (by rw [e]; intro q; cases q), e]
theorem settled {β : Type} {p : Nat → M β} (h : ∀ n, Le (p n) (p (n + 1))) : Settled p := by
  intro n m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact le_refl _
  | succ k ih => intro w s q; rw [← Nat.add_assoc, h _ w s (by rw [ih (by omega) w s q]; exact q), ih (by omega) w s q]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
