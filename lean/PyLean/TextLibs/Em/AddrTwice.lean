import PyLean.TextLibs.Em.AddrLaw

/-! A comment between the local part and the `@` is in the display name twice. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck

def Letters (t : PStr) : Prop := t ≠ [] ∧ ∀ c ∈ t, 97 ≤ c ∧ c ≤ 122

def result (F n : Nat) (t : PStr) : Option V := match (addresses F n t).1 with | .ok v => some v | .error _ => none

/-- A comment is the display name wherever it stands in `local@domain`: `a(c)@d` and `a@d (c)` are read alike, for words `a`, `c`, `d` of letters. -/
def CommentOnce : Prop := ∀ a c d : PStr, Letters a → Letters c → Letters d → ∀ F n, 100 ≤ F → 1000 ≤ n → a.length + c.length + d.length < 40 →
  result F n (a ++ [40] ++ c ++ [41, 64] ++ d) = result F n (a ++ [64] ++ d ++ [32, 40] ++ c ++ [41])

theorem commentTwice : result 100 1000 (cs "a(c)@d") = some (.list (.chain [.tup (.chain [.str (cs "c c"), .str (cs "a@d")])])) := by decide +kernel
theorem commentAfter : result 100 1000 (cs "a@d (c)") = some (.list (.chain [.tup (.chain [.str (cs "c"), .str (cs "a@d")])])) := by decide +kernel

theorem commentOnce_refuted : ¬CommentOnce := by
  intro h
  have l (c : Nat) (h : 97 ≤ c ∧ c ≤ 122) : Letters [c] := ⟨by simp, by intro d hd; rw [List.mem_singleton.1 hd]; exact h⟩
  have := h [97] [99] [100] (l _ (by decide)) (l _ (by decide)) (l _ (by decide)) 100 1000 (Nat.le_refl _) (Nat.le_refl _) (by decide)
  rw [show ([97] ++ [40] ++ [99] ++ [41, 64] ++ [100] : PStr) = cs "a(c)@d" by decide, show ([97] ++ [64] ++ [100] ++ [32, 40] ++ [99] ++ [41] : PStr) = cs "a@d (c)" by decide,
    commentTwice, commentAfter] at this
  exact absurd this (by decide)

end PyLean.TextLibs.Em
