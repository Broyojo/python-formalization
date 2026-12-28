import PyLean.TextLibs.TomlStr

/-! `is_unicode_scalar_value`, Lib/tomllib/_parser.py:754-755, CPython 3.15.2. -/

namespace PyLean.TextLibs.Toml.Mend

open PyLean PyLean.TextLibs.Toml

/-- Every code point but the surrogates, and nothing past U+10FFFF. -/
def ScalarOf (f : Nat → Bool) : Prop :=
  ∀ c : Nat, f c = true ↔ c < 0x110000 ∧ ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)

def Scalar : Prop := ScalarOf isScalar

theorem scalar_proven : Scalar := by
  intro c
  simp only [isScalar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- True for everything (the review's). -/
theorem always_wrong : ¬ ScalarOf (fun _ => true) := fun h => absurd ((h 0xD800).1 rfl) (by decide)
/-- Surrogates accepted. -/
theorem surrogates_wrong : ¬ ScalarOf (fun c => decide (c ≤ 0x10FFFF)) := fun h => absurd ((h 0xDFFF).1 rfl) (by decide)
/-- Only the BMP. -/
theorem bmp_wrong : ¬ ScalarOf (fun c => decide (c ≤ 0xD7FF) || (decide (0xE000 ≤ c) && decide (c ≤ 0xFFFF))) :=
  fun h => absurd ((h 0x1F600).2 (by decide)) (by decide)
/-- `<` for `<=` at U+D7FF. -/
theorem bound_wrong : ¬ ScalarOf (fun c => decide (c < 0xD7FF) || (decide (0xE000 ≤ c) && decide (c ≤ 0x10FFFF))) :=
  fun h => absurd ((h 0xD7FF).2 (by decide)) (by decide)

end PyLean.TextLibs.Toml.Mend
