import PyLean.LongObj.LongFloat
import PyLean.Binary64.Exact

/-!
`_PyLong_Frexp`, `PyLong_AsDouble`, `long_float` and `PyLong_FromDouble`
(Objects/longobject.c, CPython 3.15.2) on the exact binary64 model `Binary64.F64`.

Every C `double` operation in these bodies is an `F64` operation: the conversions `(double)d`
are `F64.ofInt`, `dx * PyLong_BASE + d` is `F64.add (F64.mul ..)`, `ldexp`, `frexp`, the
comparisons and the truncating casts are the `F64` ones. Nothing here assumes that a step is
exact: the proofs in `FloatConvProof.lean` show it.

`LongFloat.lean` keeps the older mirrors on `Cplx.Dbl`, which `Datetime` uses for
`long_true_divide`; the entries for the functions here now point at this file.
-/

namespace PyLean.LongObj.FloatConv

open PyLean PyLean.MathInt PyLean.Binary64 PyLean.LongObj

/-- A C integer converted to `double`: rounds to nearest, ties to even (C11 6.3.1.4). -/
def cdbl (n : Int) : F64 := F64.ofInt n

/-- `PyLong_BASE` as the `double` it is promoted to in `dx * PyLong_BASE`. -/
def baseD : F64 := cdbl (2 ^ 30)

/-- `dx = x_digits[--x_size]; while (x_size > 0) dx = dx * PyLong_BASE + x_digits[--x_size];`
(longobject.c:3547-3549). `xs` is least significant digit first, as in memory. -/
def digitsToDouble (xs : List Nat) : F64 :=
  match xs.reverse with
  | [] => F64.zero false
  | top :: lower => lower.foldl (fun (dx : F64) (d : Nat) => F64.add (F64.mul dx baseD) (cdbl d)) (cdbl top)

/-- The `double` literal `4.0`. -/
def lit4 : F64 := F64.ofBits 0x4010000000000000
/-- `EXP2_DBL_MANT_DIG`, the literal `9007199254740992.0` (longobject.c:3461-3462). -/
def exp2MantDig : F64 := F64.ofBits 0x4340000000000000
/-- The literal `0.5`. -/
def litHalf : F64 := F64.ofBits 0x3fe0000000000000

/-- The left shift of `_PyLong_Frexp`, longobject.c:3515-3523: `shift_digits` zero digits,
`v_lshift` of `a` by `shift_bits`, then the carry `rem` on top. -/
def frexpLeft (ds : List Nat) (sd sb : Nat) : List Nat :=
  let (r, rem) := vLshiftGo sb ds 0
  List.replicate sd 0 ++ r ++ [rem]

/-- The right shift of `_PyLong_Frexp`, longobject.c:3524-3542: `v_rshift` of the digits from
`shift_digits` on by `shift_bits`, and the sticky bit: `x_digits[0] |= 1` when `rem` is
non-zero or, failing that, when a digit below `shift_digits` is. -/
def frexpRight (ds : List Nat) (sd sb : Nat) : List Nat :=
  let (z, rem) := vRshiftGo sb (ds.drop sd)
  let sticky := rem ≠ 0 ∨ stickyOf (ds.take sd) 0 ≠ 0
  match z with
  | d :: t => (if sticky then d ||| 1 else d) :: t
  | [] => []

/-- Lines 3515-3542 of `_PyLong_Frexp`: the first `DBL_MANT_DIG + 2` bits of `a` in
`x_digits[0:x_size]`, `shift_digits` and `shift_bits` computed as at :3516-3517 and
:3525-3526. -/
def frexpDigits (ds : List Nat) (aBits : Nat) : List Nat :=
  if aBits ≤ frexpBits then frexpLeft ds ((frexpBits - aBits) / 30) ((frexpBits - aBits) % 30)
  else frexpRight ds ((aBits - frexpBits) / 30) ((aBits - frexpBits) % 30)

/-- `x_digits[0] += half_even_correction[x_digits[0] & 7];` (longobject.c:3546). -/
def frexpRound : List Nat → List Nat
  | d :: t => (((d : Int) + halfEvenCorrection (d &&& 7)).toNat) :: t
  | [] => []

/-- `_PyLong_Frexp(a, &e)`, longobject.c:3468-3561: the significand and the exponent. -/
def frexp (a : Long) : F64 × Nat :=
  if a.ds.length = 0 then (F64.zero false, 0)
  else
    let aBits := numBits a
    let dx := digitsToDouble (frexpRound (frexpDigits a.ds aBits))
    let dx := F64.div dx (F64.mul lit4 exp2MantDig)
    let (dx, aBits) := if F64.eq dx F64.one then (litHalf, aBits + 1) else (dx, aBits)
    (if a.neg then F64.neg dx else dx, aBits)

/-- The argument of `PyLong_AsDouble`: `NULL`, an object that is not an int, or an int (an int
subclass, `bool` included, has the same digits). -/
inductive Arg where
  | null
  | notInt
  | int (v : Long)

/-- `PyErr_BadInternalCall()` at longobject.c:3573 (`v == NULL`, :3572). -/
def badCall : PyExc := .named "SystemError" "Objects/longobject.c:3573: bad argument to internal function"

/-- `PyLong_AsDouble(v)`, longobject.c:3567-3596. -/
def asDouble : Arg → Py F64
  | .null => .error badCall
  | .notInt => .error (.typeError "an integer is required")
  | .int v =>
    if v.isCompact then .ok (cdbl v.medium)
    else
      let (x, exponent) := frexp v
      if exponent > 1024 then .error (.overflowError "int too large to convert to float")
      else .ok (F64.ldexp x exponent)

/-- `long_float(v)`, longobject.c:5954-5961: an error from `PyLong_AsDouble` (the `-1.0 &&
PyErr_Occurred()` test) propagates; any other result, `-1.0` included, becomes the float. -/
def longFloat (v : Long) : Py F64 :=
  match asDouble (.int v) with
  | .error e => .error e
  | .ok r => .ok r

/-- `(unsigned long)LONG_MAX + 1` converted to `double` (longobject.c:481). -/
def intMax : F64 := cdbl (2 ^ 63)

/-- The digit loop of `PyLong_FromDouble`, longobject.c:511-516, for `k` digits left: `bits =
(digit)frac; ob_digit[i] = bits; frac = frac - (double)bits; frac = ldexp(frac, PyLong_SHIFT)`.
Returns the digits stored at indices `0 .. k-1`, least significant first. -/
def fdLoop : Nat → F64 → List Nat
  | 0, _ => []
  | k + 1, frac =>
    let bits := u32 frac.truncInt.toNat
    let frac' := F64.ldexp (F64.sub frac (cdbl bits)) 30
    fdLoop k frac' ++ [bits]

/-- Lines 504-516 of `PyLong_FromDouble`, for the non-negative `dval` left after :500-503:
`frexp` (:504), `ndig` (:506), `long_alloc(ndig)` (:507-509), the first `ldexp` (:510) and the
digit loop (:511-516). -/
def fromDoubleMag (dval : F64) : Py Long :=
  let (frac, expo) := F64.frexp dval
  let ndig := ((expo - 1) / 30 + 1).toNat
  match longAlloc ndig with
  | .error e => .error e
  | .ok () =>
    let frac := F64.ldexp frac ((expo - 1) % 30 + 1)
    .ok ⟨false, fdLoop ndig frac⟩

/-- `PyLong_FromDouble(dval)`, longobject.c:469-521: the `long` fast path (:481-484), the
infinity and NaN checks (:490-499), the sign (:500-503), the digits, and `_PyLong_FlipSign`
(:517-519). -/
def fromDouble (dval : F64) : Py Long :=
  if F64.lt (F64.neg intMax) dval && F64.lt dval intMax then
    .ok (fromCInt dval.truncInt)
  else if dval.isInf then .error (.overflowError "cannot convert float infinity to integer")
  else if dval.isNaN then .error (.valueError "cannot convert float NaN to integer")
  else
    let (neg, dval) := if F64.lt dval (F64.zero false) then (true, F64.neg dval) else (false, dval)
    match fromDoubleMag dval with
    | .error e => .error e
    | .ok v => .ok (if neg then v.flip else v)

end PyLean.LongObj.FloatConv
