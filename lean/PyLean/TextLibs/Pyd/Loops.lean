import PyLean.TextLibs.Pyd.Server

/-! Loops without a bound: a number of turns for the mirror, and an end for the law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Turns until one gives a false value; the result is None. -/
def loopOf (turn : M V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => fun w s => match turn w s with
    | (.error e, s) => (.error e, s)
    | (.ok v, s) => if v.truth = true then loopOf turn n w s else (.ok .none, s)
/-- y is what comes when turns follow each other: P holds of a state and what one turn makes of it. -/
inductive Turns (P : S → R V → Prop) (y : R V) : S → Prop
  | error {s e s'} : P s (.error e, s') → y = (.error e, s') → Turns P y s
  | stop {s v s'} : P s (.ok v, s') → ¬v.truth = true → y = (.ok .none, s') → Turns P y s
  | next {s v s'} : P s (.ok v, s') → v.truth = true → Turns P y s' → Turns P y s
/-- When there is an end, enough turns reach it; and what a number of turns has reached is the end. -/
def LoopLaw (At : World → S → R V → Prop) (p : Nat → M V) : Prop := (∀ w s y, At w s y → ∃ n, ∀ m, n ≤ m → p m w s = y) ∧ ∀ n w s, (p n w s).1 ≠ .error fuelX → At w s (p n w s)
theorem loop_base {P : World → S → R V → Prop} {turn : M V} (h : ∀ w s z, P w s z ↔ z = turn w s) : LoopLaw (fun w s y => Turns (P w) y s) (loopOf turn) := by
  constructor
  · intro w s y t
    have now : ∀ {s : S}, (∀ n, loopOf turn (n + 1) w s = y) → ∃ n, ∀ m, n ≤ m → loopOf turn m w s = y := fun k => ⟨1, fun m hm => by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Nat.add_comm]; exact k j⟩
    induction t with
    | error p e => refine now fun n => ?_; unfold loopOf; rw [← (h _ _ _).1 p]; exact e.symm
    | stop p c e => refine now fun n => ?_; unfold loopOf; rw [← (h _ _ _).1 p]; simp only [if_neg c]; exact e.symm
    | next p c _ ih =>
      obtain ⟨n, k⟩ := ih
      refine ⟨n + 1, fun m hm => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show n + 1 + j = (n + j) + 1 by omega]; unfold loopOf; rw [← (h _ _ _).1 p]; simp only [if_pos c]; exact k _ (by omega)
  · intro n
    induction n with
    | zero => intro w s q; exact absurd rfl q
    | succ n ih =>
      intro w s q
      unfold loopOf at q ⊢
      rcases g : turn w s with ⟨e | v, s'⟩
      · exact .error ((h _ _ _).2 g.symm) rfl
      · rw [g] at q; simp only at q ⊢
        by_cases c : v.truth = true
        · simp only [if_pos c] at q ⊢; exact .next ((h _ _ _).2 g.symm) c (ih _ _ q)
        · simp only [if_neg c]; exact .stop ((h _ _ _).2 g.symm) c rfl
theorem cond_fun2 {α : Type} (y : R V) (K : α → S → Prop) : ∃ k : α → S → R V, ∀ a s, K a s ↔ y = k a s := by
  obtain ⟨k, h⟩ : ∃ k : α → S → R V, ∀ a, ∀ s, K a s ↔ y = k a s := ⟨fun a => (cond_fun y (K a)).choose, fun a => (cond_fun y (K a)).choose_spec⟩
  exact ⟨k, h⟩
/-- What stands before a loop -/
theorem loop_pre {α : Type} {Pre : World → S → R V → (α → S → Prop) → Prop} {pre : M α} {At : α → World → S → R V → Prop} {p : α → Nat → M V}
    (hp : ∀ w s y K k, (∀ a s, K a s ↔ y = k a s) → (Pre w s y K ↔ y = Then (pre w s) k)) (h : ∀ a, LoopLaw (At a) (p a)) : LoopLaw (fun w s y => Pre w s y fun a s => At a w s y) (fun n => do let a ← pre; p a n) := by
  have on : ∀ w s y, (Pre w s y fun a s => At a w s y) ↔ On (pre w s) y fun a s => At a w s y := fun w s y => by
    obtain ⟨k, e⟩ := cond_fun2 y fun a s => At a w s y
    exact (hp _ _ _ _ _ e).trans (on_iff e).symm
  constructor
  · intro w s y t
    have t := (on _ _ _).1 t
    rcases g : pre w s with ⟨e | a, s'⟩
    · exact ⟨0, fun m _ => by show (pre >>= fun a => p a m) w s = y; rw [bind_run, g]; exact (t.1 _ _ g).symm⟩
    · obtain ⟨n, k⟩ := (h a).1 _ _ _ (t.2 _ _ g)
      exact ⟨n, fun m hm => by show (pre >>= fun a => p a m) w s = y; rw [bind_run, g]; exact k m hm⟩
  · intro n w s q
    refine (on _ _ _).2 ?_
    show On (pre w s) ((pre >>= fun a => p a n) w s) _
    replace q : ((pre >>= fun a => p a n) w s).1 ≠ .error fuelX := q
    rw [bind_run] at q ⊢
    rcases g : pre w s with ⟨e | a, s'⟩
    · exact ⟨fun _ _ r => (by cases r; rfl), fun _ _ r => by cases r⟩
    · rw [g] at q; have t := (h a).2 _ _ _ q
      refine ⟨fun _ _ r => (by cases r), fun _ _ r => ?_⟩
      cases r
      have e : ((fun n => do let a ← pre; p a n) n : M V) w s = p a n w s' := by show (pre >>= fun a => p a n) w s = _; rw [bind_run, g]; rfl
      rw [e]; exact t
/-- What is no loop -/
theorem loop_none {P : World → S → R V → Prop} {m : M V} (h : ∀ w s y, P w s y ↔ y = m w s) : LoopLaw P (fun _ => m) := ⟨fun _ _ _ t => ⟨0, fun _ _ => ((h _ _ _).1 t).symm⟩, fun _ _ _ _ => (h _ _ _).2 rfl⟩
theorem loop_if {c : Prop} [Decidable c] {A B : World → S → R V → Prop} {p q : Nat → M V} (h1 : LoopLaw A p) (h2 : LoopLaw B q) : LoopLaw (fun w s y => (c → A w s y) ∧ (¬c → B w s y)) (fun n => if c then p n else q n) := by
  by_cases h : c
  · simp only [h, if_true, true_implies, not_true_eq_false, false_implies, and_true]; exact h1
  · simp only [h, if_false, false_implies, not_false_eq_true, true_implies, true_and]; exact h2
/-- The mirror has no more turns. -/
def spent (r : R V) : Bool := match r.1 with | .error e => decide (e = fuelX) | .ok _ => false
theorem spent_iff {r : R V} : spent r = true ↔ r.1 = .error fuelX := by rcases r with ⟨e | v, s⟩ <;> simp [spent]
/-- What is done behind a loop that has come to an end, with an exception too -/
theorem loop_post {At : World → S → R V → Prop} {p : Nat → M V} {Post : World → R V → R V → Prop} {post : World → R V → R V} (h : LoopLaw At p) (hq : ∀ w r y, Post w r y ↔ y = post w r) :
    LoopLaw (fun w s y => ∃ r, At w s r ∧ r.1 ≠ .error fuelX ∧ Post w r y) (fun n w s => if spent (p n w s) = true then p n w s else post w (p n w s)) := by
  constructor
  · rintro w s y ⟨r, a, f, q⟩
    obtain ⟨n, k⟩ := h.1 _ _ _ a
    exact ⟨n, fun m hm => by simp only [k m hm, if_neg fun c => f (spent_iff.1 c)]; exact ((hq _ _ _).1 q).symm⟩
  · intro n w s q
    by_cases c : spent (p n w s) = true
    · simp only [if_pos c] at q; exact absurd (spent_iff.1 c) q
    · have f : (p n w s).1 ≠ .error fuelX := fun e => c (spent_iff.2 e)
      simp only [if_neg c]; exact ⟨_, h.2 _ _ _ f, f, (hq _ _ _).2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
