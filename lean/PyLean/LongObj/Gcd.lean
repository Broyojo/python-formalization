import PyLean.LongObj.Digits

/-!
# `_PyLong_GCD`, longobject.c:5746-5951, with its digit loop

`MathInt.pyLongGCD` mirrors the two-digit shortcut, the absolute values and the swap, the
`size_b == 0` exit, the extraction of the top 60 bits, Lehmer's inner loop (every `int64_t`
intermediate checked) and the Euclidean step, but replaces the digit loop at :5875-5899 by the
value it should compute. Here the digit loop is mirrored as written: two signed `stwodigits`
carries, the products with the cofactors, the masked digit stores and the arithmetic right
shifts, every intermediate checked to fit `int64_t`. The rest of the body is reused from
`MathInt` (`gcdSimple`, `lehmerInner`, `lehmerShift`).
-/

namespace PyLean.LongObj.Gcd

open PyLean PyLean.MathInt PyLean.LongObj

/-- A `stwodigits` (`int64_t`) intermediate: overflow is undefined behaviour. -/
def s64 (v : Int) : Py Int := if inI64 v then .ok v else .error ubError

/-- `(digit)(carry & PyLong_MASK)`: the low 30 bits of the two's-complement carry. -/
def lowDigit (c : Int) : Nat := (c % 2 ^ 30).toNat

/-- `carry >>= PyLong_SHIFT` on a signed `stwodigits`: an arithmetic shift (what gcc, clang and
MSVC do for a negative operand, and what CPython relies on), i.e. floor division. -/
def sar30 (c : Int) : Int := c / 2 ^ 30

/-- The second loop, longobject.c:5890-5897, over the digits of `a` past the end of `b`:
`c_carry += A * *a_digit; d_carry -= C * *a_digit++;`, store the low digits, shift. -/
def carryTail (A C : Int) : List Nat → Int → Int → Py (List Nat × List Nat)
  | [], _, _ => .ok ([], [])
  | a :: as, cc, dc => do
    let ta ← s64 (A * a)
    let cc ← s64 (cc + ta)
    let tc ← s64 (C * a)
    let dc ← s64 (dc - tc)
    let (cs, ds) ← carryTail A C as (sar30 cc) (sar30 dc)
    return (lowDigit cc :: cs, lowDigit dc :: ds)

/-- The first loop, longobject.c:5882-5889, while `b_digit < b_end`:
`c_carry += (A * *a_digit) - (B * *b_digit); d_carry += (D * *b_digit++) - (C * *a_digit++);`,
then the second loop. The case of `b` longer than `a` cannot occur (`size_b <= size_a`, the
assertion at :5787, holds since `b <= a`). -/
def carryLoop (A B C D : Int) : List Nat → List Nat → Int → Int → Py (List Nat × List Nat)
  | as, [], cc, dc => carryTail A C as cc dc
  | [], _ :: _, _, _ => .ok ([], [])
  | a :: as, b :: bs, cc, dc => do
    let ta ← s64 (A * a)
    let tb ← s64 (B * b)
    let u ← s64 (ta - tb)
    let cc ← s64 (cc + u)
    let td ← s64 (D * b)
    let tc ← s64 (C * a)
    let w ← s64 (td - tc)
    let dc ← s64 (dc + w)
    let (cs, ds) ← carryLoop A B C D as bs (sar30 cc) (sar30 dc)
    return (lowDigit cc :: cs, lowDigit dc :: ds)

/-- After `k >= 1` accepted steps, longobject.c:5838-5906: the sign swap for odd `k`
(:5838-5841: `T = -A; A = -B; B = T; T = -C; C = -D; D = T;`), the digit loop from zero carries
(:5880-5897) over the `size_a` digits of `a` and `size_b` digits of `b`, and `long_normalize`
of `c` and `d` (:5905-5906). `c` and `d` may share storage with `a` and `b` (:5842-5871); each
iteration reads `a[i]` and `b[i]` before it writes index `i`, so the values are the same. -/
def lehmerNewD (st : LehmerState) (a b : Nat) : Py (Nat × Nat) := do
  let (A, B, C, D) :=
    if st.k % 2 = 1 then (-st.B, -st.A, -st.D, -st.C) else (st.A, st.B, st.C, st.D)
  let (cs, ds) ← carryLoop A B C D (digitsOf a) (digitsOf b) 0 0
  return (val (normalize cs), val (normalize ds))

/-- One pass of the outer loop, longobject.c:5782-5907, on `0 <= b <= a` (`MathInt.lehmerOuterStep`
with the digit loop above): `inl g` when the loop ends with `g`, `inr (a', b')` for the next
pair. `l_mod` on nonnegative operands is `a % b`. -/
def outerStepD (a b : Nat) : Py (Nat ⊕ (Nat × Nat)) :=
  if digitCount a ≤ 2 then .ok (.inl (gcdSimple a b))
  else if digitCount b = 0 then .ok (.inl a)
  else
    match lehmerInner lehmerInnerFuel
        ⟨(a >>> lehmerShift a : Nat), (b >>> lehmerShift a : Nat), 1, 0, 0, 1, 0⟩ with
    | .error e => .error e
    | .ok st =>
      if st.k = 0 then .ok (.inr (b, a % b))
      else match lehmerNewD st a b with
        | .error e => .error e
        | .ok p => .ok (.inr p)

/-- The outer loop, longobject.c:5782-5907. -/
def outerD : Nat → Nat → Nat → Py Nat
  | 0, _, _ => .error .modelFuel
  | fuel + 1, a, b =>
    match outerStepD a b with
    | .error e => .error e
    | .ok (.inl g) => .ok g
    | .ok (.inr (c, d)) => outerD fuel c d

/-- `_PyLong_GCD(a, b)`, longobject.c:5746-5951: the two-digit shortcut (:5756-5760), `long_abs`
of both and the swap so that `b <= a` (:5763-5775), then the outer loop. -/
def pyLongGCDD (a b : Int) : Py Nat :=
  if digitCount a.natAbs ≤ 2 ∧ digitCount b.natAbs ≤ 2 then .ok (gcdSimple a b)
  else
    let a' := a.natAbs
    let b' := b.natAbs
    let (a', b') := if a' < b' then (b', a') else (a', b')
    outerD (a' + 1) a' b'

end PyLean.LongObj.Gcd
