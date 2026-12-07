import PyLean.Binary64.OpenProps

/-!
`B2dSpec` has no hypothesis that the limbs are 32-bit. `b2d` shifts and ORs the top three limbs into
the two words of a double, and a limb at or above `2^32` carries into the exponent field. The
counterexample is the limb list `[0, 2^42, 1]`: `b2d` gives biased exponent 2047, not 1023.
This is a statement-level gap in the model (a `Bigint` holds `Nat` limbs), not a CPython bug; in C a
limb is a `ULong`. The corrected statement needs `Limbs32` on the top three limbs.
-/

namespace PyLean.Binary64

open PyLean PyLean.Binary64 PyLean.Binary64.Bigint

/-- `B2dSpec` as first stated, without 32-bit limbs. `B2dSpec` now carries them. -/
def B2dSpecUnrestricted : Prop :=
  ∀ a : Bigint, a.val ≠ 0 → (b2d a).1.bexp = 1023 ∧ (b2d a).2 = 32 - hi0bits a.top

theorem b2dSpec_wide_limbs_refuted : ¬ B2dSpecUnrestricted := by
  intro h
  have := h { sign := false, x := [0, 2 ^ 42, 1] } (by decide +kernel)
  revert this
  decide +kernel

end PyLean.Binary64
