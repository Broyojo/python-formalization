import PyLean.CoreLibs.EmailMod.LawWorld

/-! Loops in the worlds of the laws whose passes change the state -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run)

variable {S : Type} (E : Out' S) {β γ : Type}

/-- A loop whose passes give a value and change the state, while `P` holds of value and state, and leave no iterator behind: the fold over the items -/
theorem over_inv (P : β × S → Prop) {n : Nat} {o : Val} {l : List Val} {body : β → Val → LM S β} {f : β × S → Val → β × S} (hb : ∀ b x s i, x ∈ l → P (b, s) → body b x ⟨s, i⟩ = (.ok (f (b, s) x).1, ⟨(f (b, s) x).2, i⟩) ∧ P (f (b, s) x)) (hn : l.length < n) {s : S}
    {b : List (List Val)} (ho : E.W.call "iter(_)" [o] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩)) (v : β) (hP : P (v, s)) :
    over E.W n o v body ⟨s, b⟩ = (.ok (l.foldl f (v, s)).1, ⟨(l.foldl f (v, s)).2, b ++ [[]]⟩) := by
  have key : ∀ (l : List Val) (n : Nat) (v : β) (s : S), l.length < n → P (v, s) → (∀ b x s i, x ∈ l → P (b, s) → body b x ⟨s, i⟩ = (.ok (f (b, s) x).1, ⟨(f (b, s) x).2, i⟩) ∧ P (f (b, s) x)) →
      forX E.W body (.iter b.length) n v ⟨s, b ++ [l]⟩ = (.ok (l.foldl f (v, s)).1, ⟨(l.foldl f (v, s)).2, b ++ [[]]⟩) := by
    intro l; induction l with
    | nil =>
      intro n v s hn _ _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [forX, whileX, bind_run, next_nil]; rfl
    | cons x r ih =>
      intro n v s hn hp hb; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      have := ih n (f (v, s) x).1 (f (v, s) x).2 (by simp at hn; omega) (hb v x s [] (List.mem_cons_self ..) hp).2 fun b y s i hy => hb b y s i (List.mem_cons_of_mem _ hy)
      unfold forX at this ⊢
      unfold whileX
      simp only [bind_run, next_cons, (hb v x _ _ (List.mem_cons_self ..) hp).1, pure_run]
      exact this
  unfold over
  simp only [bind_run, ho]
  exact key l n v s hn hP hb
theorem over_state {n : Nat} {o : Val} {l : List Val} {body : β → Val → LM S β} {f : β × S → Val → β × S} (hb : ∀ b x s i, x ∈ l → body b x ⟨s, i⟩ = (.ok (f (b, s) x).1, ⟨(f (b, s) x).2, i⟩)) (hn : l.length < n) {s : S}
    {b : List (List Val)} (ho : E.W.call "iter(_)" [o] ⟨s, b⟩ = (.ok (.iter b.length), ⟨s, b ++ [l]⟩)) (v : β) :
    over E.W n o v body ⟨s, b⟩ = (.ok (l.foldl f (v, s)).1, ⟨(l.foldl f (v, s)).2, b ++ [[]]⟩) :=
  over_inv E (fun _ => True) (fun b x s i h _ => ⟨hb b x s i h, trivial⟩) hn ho v trivial
end PyLean.CoreLibs.EmailRest
