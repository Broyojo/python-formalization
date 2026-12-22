import PyLean.LongObj.LongFloat
import PyLean.LongObj.Binop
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

/-! ## `long_true_divide` -/

/-- Step 2 of `long_true_divide`, longobject.c:4760-4801: `x = a << -shift` (:4763-4786, with the
intermediate-overflow check and `long_alloc`) or `x = a >> shift` with `inexact` set when a bit
shifted out is non-zero (:4787-4800); then `long_normalize(x)`. -/
def tdShift (as : List Nat) (shift : Int) : Py (List Nat × Bool) :=
  if shift ≤ 0 then
    let n := (-shift).toNat
    let sd := n / 30
    if (as.length : Int) ≥ ssizeMax - 1 - sd then
      .error (.overflowError "intermediate overflow during division")
    else
      match longAlloc (as.length + sd + 1) with
      | .error e => .error e
      | .ok _ =>
        let (r, rem) := vLshiftGo (n % 30) as 0
        .ok (normalize (List.replicate sd 0 ++ r ++ [rem]), false)
  else
    let n := shift.toNat
    let sd := n / 30
    match longAlloc (as.length - sd) with
    | .error e => .error e
    | .ok _ =>
      let (z, rem) := vRshiftGo (n % 30) (as.drop sd)
      .ok (normalize z, rem ≠ 0 ∨ stickyOf (as.take sd) 0 ≠ 0)

/-- Steps 2 to 5 of `long_true_divide`, longobject.c:4760-4851, from the chosen `shift` on: the
shift (:4760-4802), `x //= b` with the inexact flag (:4804-4822), `x_bits` (:4823-4825),
`extra_bits` (:4827-4829), the rounding of the low digit (:4831-4836), the exact conversion
(:4838-4842), the overflow test (:4844-4847), `ldexp` (:4848) and the sign (:4851). -/
def trueDivSlowF (as bs : List Nat) (negate : Bool) (shift : Int) : Py F64 :=
  match tdShift as shift with
  | .error e => .error e
  | .ok (x, inexact) =>
    match xDivB x bs inexact with
    | .error e => .error e
    | .ok (x, inexact) =>
      let xBits := numBits ⟨false, x⟩
      let extra := (max (xBits : Int) (-1021 - shift) - 53).toNat
      let x := match x with
        | d :: t => roundLow (d ||| (if inexact then 1 else 0)) extra :: t
        | [] => []
      let dx := digitsToDouble x
      if shift + xBits ≥ 1024 ∧ (shift + xBits > 1024 ∨ F64.eq dx (F64.ldexp F64.one xBits))
      then .error divOverflow
      else
        let result := F64.ldexp dx shift
        .ok (if negate then F64.neg result else result)

/-- `long_true_divide(v, w)`, longobject.c:4607-4861, for two ints, on `Binary64.F64`. -/
def trueDivideF (a b : Long) : Py F64 :=
  let negate := a.neg != b.neg
  if b.ds.length = 0 then .error (.zeroDivisionError "division by zero")
  else if a.ds.length = 0 then .ok (F64.zero negate)
  else if isSmallForDouble a.ds ∧ isSmallForDouble b.ds then
    let result := F64.div (digitsToDouble a.ds) (digitsToDouble b.ds)
    .ok (if negate then F64.neg result else result)
  else
    let diff0 : Int := (a.ds.length : Int) - b.ds.length
    if diff0 > ssizeMax / 30 - 1 then .error divOverflow
    else if diff0 < 1 - ssizeMax / 30 then .ok (F64.zero negate)
    else
      -- `bit_length_digit` (:966-973) is `_Py_bit_length`, `bitLength` here
      let diff : Int := diff0 * 30 + bitLength (a.ds.getD (a.ds.length - 1) 0)
        - bitLength (b.ds.getD (b.ds.length - 1) 0)
      if diff > 1024 then .error divOverflow
      else if diff < -1021 - 53 - 1 then .ok (F64.zero negate)
      else
        trueDivSlowF a.ds b.ds negate (max diff (-1021) - 53 - 2)

/-- What `long_true_divide` promises ("PyLong/PyLong -> float, with correctly rounded result",
longobject.c:4601), as a specification independent of the digit code: `ZeroDivisionError` for `b == 0`, the zero of the quotient's sign for
`a == 0`, `OverflowError` exactly when `a / b` rounds to an infinity, otherwise `a / b`
correctly rounded to binary64 (nearest, ties to even, subnormals included). -/
def trueDivSpec (a b : Int) : Py F64 :=
  if b = 0 then .error (.zeroDivisionError "division by zero")
  else if a = 0 then .ok (F64.zero (decide (b < 0)))
  else if (F64.ofRat ((a : Rat) / (b : Rat))).isInf then
    .error (.overflowError "integer division result too large for a float")
  else .ok (F64.ofRat ((a : Rat) / (b : Rat)))

/-- The slot: `CHECK_BINOP` (:4615), `none` being `NotImplemented`. -/
def trueDivideObj {α : Type} : Obj α → Obj α → Py (Option F64) := checkBinop trueDivideF


end PyLean.LongObj.FloatConv
