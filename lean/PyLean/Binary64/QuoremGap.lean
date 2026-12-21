import PyLean.Binary64.D2bProof

/-!
# `QuoremSpec` (Binary64 row `dtoa-quorem`) was false as first stated

The statement has no hypothesis that `b` is trimmed (top limb nonzero). `quorem` compares by
limb count first (`cmp`, dtoa.c:821-848), so an untrimmed `b` with more limbs than `S` looks
bigger, and `quorem` subtracts `S` from a smaller number and wraps. The callers in dtoa.c and
strtod keep `b` trimmed (`multadd` and `quorem` itself trim), so the row needs that hypothesis,
and `QuoremSpec` now carries it (with 32-bit limbs); `QuoremProof.lean` proves it. This file keeps
the counterexample against the first statement, `QuoremSpecUnrestricted`.
-/

namespace PyLean.Binary64
open PyLean PyLean.Binary64

/-- `b = 5` written with a high zero limb, `S = 2^27`: `quorem` returns digit 1 and a remainder
above `S`, so neither conclusion of `QuoremSpec` holds. -/
def QuoremSpecUnrestricted : Prop :=
  ∀ b S : Bigint, S.val ≠ 0 → b.val < 10 * S.val → 2 ^ 27 ≤ S.top → S.top < 2 ^ 28 →
    let r := quorem b S
    b.val = r.1 * S.val + r.2.val ∧ r.2.val < S.val

theorem quoremSpec_untrimmed_refuted : ¬ QuoremSpecUnrestricted := by
  intro h
  have := h { x := [5, 0] } { x := [2 ^ 27] } (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel
