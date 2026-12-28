import PyLean.CoreLibs.ValMod.Big

/-! Loops of a body in any world, with a property that each pass keeps -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

section
variable {S β γ : Type}
/-- What holds after a pass: the loop goes on with `J`, or it has ended with `P`. -/
def After (J : β → S → Prop) (P : Except V γ → S → Prop) : Except V (β ⊕ γ) → S → Prop
  | .ok (.inl b), s => J b s
  | .ok (.inr c), s => P (.ok c) s
  | .error e, s => P (.error e) s
theorem while_rel (W : World S V) (f : β → M S V (β ⊕ γ)) (J : β → S → Prop) (m : β → S → Nat) (P : Except V γ → S → Prop)
    (hb : ∀ b s, J b s → After (fun b' s' => J b' s' ∧ m b' s' < m b s) P (f b s).1 (f b s).2) :
    ∀ n b s, J b s → m b s < n → P (whileX W f n b s).1 (whileX W f n b s).2 := by
  intro n
  induction n with
  | zero => intro b s _ h; omega
  | succ n ih =>
    intro b s hj hm
    unfold whileX
    rw [bind_run]
    have h := hb b s hj
    rcases hf : f b s with ⟨(e | (b' | c)), s'⟩ <;> rw [hf] at h
    · exact h
    · exact ih b' s' h.1 (Nat.lt_of_lt_of_le h.2 (by omega))
    · exact h
/-- `for` over the items of `o`: the state is the items that are left (`left`) and the rest; `J l b g` before each pass. -/
theorem for_rel {G : Type} (W : World S V) (o it : V) (s0 : S) (left : List V → G → S) (xs : List V) (g0 : G)
    (hi : W.call "iter(_)" [o] s0 = (.ok it, left xs g0)) (hn : ∀ x r g, W.next it (left (x :: r) g) = (.ok (some x), left r g)) (he : ∀ g, W.next it (left [] g) = (.ok none, left [] g))
    (body : β → V → M S V (β ⊕ γ)) (fin : β → γ) (J : List V → β → G → Prop) (P : Except V γ → S → Prop)
    (hb : ∀ b g x r, J (x :: r) b g → After (fun b' s' => ∃ g', s' = left r g' ∧ J r b' g') P (body b x (left r g)).1 (body b x (left r g)).2)
    (hf : ∀ b g, J [] b g → P (.ok (fin b)) (left [] g)) (n : Nat) (hl : xs.length < n) (b : β) (h0 : J xs b g0) :
    P (overE W n o b body fin s0).1 (overE W n o b body fin s0).2 := by
  unfold overE
  rw [bind_run, hi]
  dsimp only
  have key : ∀ (f : β → M S V (β ⊕ γ)), (∀ b s0 x s', W.next it s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', W.next it s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) →
      ∀ (n : Nat) (xs : List V) (b : β) (g : G), J xs b g → xs.length < n → P (whileX W f n b (left xs g)).1 (whileX W f n b (left xs g)).2 := by
    intro f f1 f2 n
    induction n with
    | zero => intro xs b g _ h; omega
    | succ n ih =>
      intro xs b g hj hl
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil => rw [f2 b _ _ (he _)]; exact hf b g hj
      | cons x r =>
        rw [f1 b _ x _ (hn _ _ _)]
        have h := hb b g x r hj
        rcases hr : body b x (left r g) with ⟨(e | (b' | c)), s'⟩ <;> rw [hr] at h
        · exact h
        · obtain ⟨g', rfl, h⟩ := h
          exact ih r b' g' h (by simp at hl; omega)
        · exact h
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs b g0 h0 hl
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl
/-- A run whose outcome has a property, taken as a run with an outcome -/
theorem run_ex {α : Type} {r : Except V α × S} {P : Except V α → S → Prop} (h : P r.1 r.2) : ∃ a s', r = (a, s') ∧ P a s' := ⟨r.1, r.2, rfl, h⟩
end
end PyLean.CoreLibs.ValMod
