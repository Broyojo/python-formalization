import PyLean.Binary64.B2dProof

/-!
`RatioBound` has no hypothesis on the size difference of its arguments. `ratio` (dtoa.c:1087-1103)
adds `k * Exp_msk1` to the high word of one double, with `k = 32 * (a.wds - b.wds) + ...`, and
for `a` many limbs longer than `b` that addition leaves the exponent field (it wraps into the sign
bit), so the result is nowhere near `a / b`. The counterexample is `a = 2^1280`, `b = 1`.
C computes the same garbage for these operands, but no Python input reaches it: `ratio` is static,
and its one caller (dtoa.c:1978, the correction loop of `_Py_dg_strtod`) passes `delta` and `bs`,
which that loop means to keep close in size (dtoa.c:1746-1757); that it does is not proven. So there
is no CPython reproducer, `RatioBound` cannot be a refuted registry entry, and the entry
`dtoa-ratio` stays open. `RatioBoundNear` (`OpenPropsProofs`) proves the bound when `|k| <= 1000`.
-/

namespace PyLean.Binary64

open PyLean PyLean.Binary64 PyLean.Binary64.Bigint

theorem ratioBound_far_sizes_refuted : ¬ RatioBound := by
  intro h
  have := h { sign := false, x := List.replicate 40 0 ++ [1] } { sign := false, x := [1] }
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

end PyLean.Binary64
