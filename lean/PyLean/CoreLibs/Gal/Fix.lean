import PyLean.CoreLibs.Uni.Proofs

/-!
A C function that calls itself. The program of its body gets the function that it calls (`B p a`); `fix B a` is the call with a, for as many levels as it takes. A call that never ends gives nothing.
-/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {A O E S α β : Type}

def stuck : L E S α := ⟨fun _ _ => none, fun _ h => h⟩
/-- n levels of calls; a call below them does not end. -/
def levels (B : (A → L E S α) → A → L E S α) : Nat → A → L E S α
  | 0, _ => stuck
  | n + 1, a => B (levels B n) a
/-- q gives what p gives, when p gives something. -/
def Le (p q : L E S α) : Prop := ∀ n s y, p.run n s = some y → q.run n s = some y
/-- The body only calls the function: with one that gives more it gives more. -/
def Grow (B : (A → L E S α) → A → L E S α) : Prop := ∀ p q, (∀ a, Le (p a) (q a)) → ∀ a, Le (B p a) (B q a)
theorem Le.refl {p : L E S α} : Le p p := fun _ _ _ h => h
theorem Le.bind {p q : L E S α} {k l : α → L E S β} (h : Le p q) (g : ∀ a, Le (k a) (l a)) : Le (p >>= k) (q >>= l) := by
  intro n s y e
  have e : bindR (p.run n s) (fun a s => (k a).run n s) = some y := e
  show bindR (q.run n s) (fun a s => (l a).run n s) = some y
  rcases hp : p.run n s with _ | ⟨x | a, s'⟩ <;> rw [hp] at e
  · cases e
  · rw [h n s _ hp]; exact e
  · rw [h n s _ hp]; exact g a n s' y e
theorem Le.withS {f g : S → L E S α} (h : ∀ s, Le (f s) (g s)) : Le (withS f) (withS g) := fun n s y e => h s n s y e
theorem Le.ite {c : Prop} [Decidable c] {p q r t : L E S α} (h : Le p r) (g : Le q t) : Le (if c then p else q) (if c then r else t) := by
  by_cases x : c
  · rw [ite_eq_left x, ite_eq_left x]; exact h
  · rw [ite_eq_right x, ite_eq_right x]; exact g
theorem levels_le {B : (A → L E S α) → A → L E S α} (g : Grow B) : ∀ {n m : Nat}, n ≤ m → ∀ a, Le (levels B n a) (levels B m a)
  | 0, _, _, _ => fun _ _ _ h => by cases h
  | n + 1, 0, l, _ => by cases l
  | n + 1, m + 1, l, a => g _ _ (levels_le g (Nat.le_of_succ_le_succ l)) a
def fix (B : (A → L E S α) → A → L E S α) (g : Grow B) (a : A) : L E S α :=
  ⟨fun n s => (levels B n a).run n s, fun {_ _ _ _} l h => levels_le g l a _ _ _ ((levels B _ a).mono l h)⟩
/-- The law of a function that calls itself: P says what a call gives, with R for what the calls inside give; Rec P holds when it does for some depth of calls. -/
def Lv (P : (A → S → Res E S α → Prop) → A → S → Res E S α → Prop) : Nat → A → S → Res E S α → Prop
  | 0, _, _, _ => False
  | n + 1, a, s, y => P (Lv P n) a s y
def Rec (P : (A → S → Res E S α → Prop) → A → S → Res E S α → Prop) (a : A) (s : S) (y : Res E S α) : Prop := ∃ n, Lv P n a s y
theorem lv_iff {P : (A → S → Res E S α → Prop) → A → S → Res E S α → Prop} {B : (A → L E S α) → A → L E S α}
    (h : ∀ R p, (∀ a s y, R a s y ↔ Gives (p a) s y) → ∀ a s y, P R a s y ↔ Gives (B p a) s y) : ∀ n a s y, Lv P n a s y ↔ Gives (levels B n a) s y
  | 0, _, _, _ => ⟨fun g => g.elim, fun ⟨_, g⟩ => by cases g⟩
  | n + 1, a, s, y => h _ _ (lv_iff h n) a s y
theorem gives_level {B : (A → L E S α) → A → L E S α} {g : Grow B} {a s y} : (∃ n, Gives (levels B n a) s y) ↔ Gives (fix B g a) s y := by
  constructor
  · rintro ⟨n, m, h⟩
    exact ⟨max n m, levels_le g (Nat.le_max_left n m) a _ _ _ ((levels B n a).mono (Nat.le_max_right n m) h)⟩
  · rintro ⟨n, h⟩; exact ⟨n, n, h⟩
theorem rec_iff {P : (A → S → Res E S α → Prop) → A → S → Res E S α → Prop} {B : (A → L E S α) → A → L E S α} {g : Grow B}
    (h : ∀ R p, (∀ a s y, R a s y ↔ Gives (p a) s y) → ∀ a s y, P R a s y ↔ Gives (B p a) s y) {a s y} : Rec P a s y ↔ Gives (fix B g a) s y :=
  (exists_congr fun n => lv_iff h n a s y).trans gives_level
end PyLean.CoreLibs.Gal
