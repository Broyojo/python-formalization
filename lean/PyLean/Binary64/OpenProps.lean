import PyLean.Binary64.Dtoa
import PyLean.Binary64.Lemmas

/-!
Statements that were stated and difftested before they were proven. The registry (`Binary64.lean`)
gives the status of each, and for an `open` one what is missing.
-/

namespace PyLean.Binary64

open F64

/-- `hash(x)` follows the numeric rule of `Doc/builtins/stdtypes.rst`: for a finite `x` with
value `±m / n`, it is `±(m * n⁻¹ mod P)`, so `hash(x) == hash(int(x))` and
`hash(x) == hash(Fraction(x))`. The value `-1` becomes `-2`. -/
def FloatHashNumericTower : Prop :=
  ∀ x : F64, x.isFinite = true → ∃ h : Int, float_hash x = some h ∧ h ≠ -1 ∧
    ((h.natAbs * x.toRat.den) % hashModulus = x.toRat.num.natAbs % hashModulus ∨ (h = -2 ∧
      x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus))

/-- `float.fromhex(x.hex()) == x` for every finite `x`, sign of zero included. -/
def HexRoundTrip : Prop :=
  ∀ x : F64, x.isFinite = true →
    float_fromhex ((float_hex x).toList.map Char.toNat) = .ok x

/-- `float(repr(x)) == x` for every finite `x`, sign of zero included. -/
def ReprRoundTrip : Prop :=
  ∀ x : F64, x.isFinite = true → ∃ r, float_repr x = some r ∧ PyFloat_FromString (.bytes r) = .ok x

/-- The number a parse denotes: `n * 10 ^ e`, with `n` the digits of the significand. -/
def parsedValue (s : List Nat) (p : Parsed) : Rat :=
  let n := (List.range p.nd).foldl (fun acc i => 10 * acc + sigDig s p.s0 p.nd0 i) 0
  if 0 ≤ p.e then ((n * 10 ^ p.e.toNat : Nat) : Rat) else mkRat n (10 ^ (-p.e).toNat)

/-- The number `_Py_dg_strtod` compares with the overflow threshold. With more than
`STRTOD_DIGLIM = 40` significant digits (trailing zeros aside, dtoa.c:1524-1538) the correction
loop sees only the first 18 (dtoa.c:1698-1726); `ovfl:` is reached from the initial approximation
(dtoa.c:1629, :1639) or from the loop. -/
def headValue (s : List Nat) (p : Parsed) : Rat :=
  if stripZeros s p.s0 p.nd0 p.nd ≤ STRTOD_DIGLIM then parsedValue s p
  else (((List.range 18).foldl (fun acc i => 10 * acc + sigDig s p.s0 p.nd0 i) 0 : Nat) : Rat) *
    (10 : Rat) ^ (p.e + p.nd - 18)

/-- The numeric half of `_Py_dg_strtod` is correctly rounded, for every digit string the parser
accepts: the result is the double nearest the exact decimal value, ties to even, over the whole
range (`F64.ofRat`: subnormals, zero below `2 ** -1075`, infinity from `2 ** 1024 - 2 ** 970` up).
The model's fuel never runs out. `errno` is `ERANGE` exactly when `headValue` is past the overflow
threshold. So it is set for every infinite result except those whose value is the threshold itself, or
whose digits after the 18th carry it to or over the threshold. `pickle.loads(b'F' + s + b'\n.')`, which
turns `ERANGE` into `OverflowError`, shows it: `s = b'1.7976931348623158079373e308'` raises, and the
309 digits of `2 ** 1024 - 2 ** 970` give `inf`. -/
def StrtodCorrectlyRounded : Prop :=
  ∀ (s : List Nat) (start : Nat) (p : Parsed), strtodParse s start = some p →
    strtodAbs s p = some (ofRat (parsedValue s p), decide (overflowLimit < headValue s p))

/-- The decimal value `0.d₁d₂… * 10 ^ decpt` of a digit string. -/
def digitsValue (out : DtoaOut) : Rat :=
  let n := out.digits.foldl (fun acc d => 10 * acc + (d - 48)) 0
  let e := out.decpt - out.digits.length
  if 0 ≤ e then ((n * 10 ^ e.toNat : Nat) : Rat) else mkRat n (10 ^ (-e).toNat)

/-- The returned string does not end in `0`: "trailing zeros are suppressed from the returned
string" (dtoa.c:2201-2203; the strips at :2484-2485, :2533-2535, :2785-2786). An empty string
(the `no_digits` exit of modes 3 and 5) passes. -/
def NoTrailZero (out : DtoaOut) : Prop := out.digits.getLast? ≠ some 48

/-- `M` is `q` rounded to an integer, half to even. -/
def IsRoundHalfEven (q : Rat) (M : Int) : Prop :=
  Rat.abs (q - M) ≤ 1 / 2 ∧ (Rat.abs (q - M) = 1 / 2 → M % 2 = 0)

/-- The value part of `DtoaFixedCorrect` (`DtoaLead.lean`, which adds the leading digit and
`decpt`): mode 3 of `_Py_dg_dtoa` is the exact value rounded half to even at `10 ^ -ndigits`,
for every finite `x` of either sign and `ndigits` in the range `double_round` passes: the
call returns `*sign` equal to the sign bit of `x` (dtoa.c:2251-2258), its characters are the
ASCII digits `0`-`9`, and they read `M * 10 ^ -ndigits` with `M` the integer nearest
`|x| * 10 ^ ndigits`, ties to even (dtoa works on `|x|`); for `x != 0` the last digit is not `0`
(`NoTrailZero`). This alone does not fix the leading digit or `decpt` (`'05'` with `decpt` one
too large reads the same value as `'5'`). -/
def DtoaFixedValue : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -308 ≤ ndigits → ndigits ≤ 323 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out)

/-- The last character is an even digit (ASCII `0` is 48, so a digit and its code have the same
parity). -/
def LastDigitEven (out : DtoaOut) : Prop := ∀ c, out.digits.getLast? = some c → c % 2 = 0

/-- Which string `_Py_dg_dtoa` picks when several of the same length are acceptable (`I` says
which values are): the one closest to `y`, and of two equally close ones the one whose last
digit is even (dtoa.c:2691-2733). For every value `M * 10 ^ e` with at most as many digits as
`out` that is acceptable, `out` reads a value strictly closer to `y`, or that same value, or an
equally close one, and then its last digit is even. The closest string of that length overall
may be unacceptable: `2 ** -44` lies halfway between 5.684341886080801e-14 and
5.684341886080802e-14, and only the second reads back, since the gap below a power of two is
half the gap above. -/
def ClosestAccepted (y : Rat) (I : Rat → Prop) (out : DtoaOut) : Prop :=
  ∀ (M : Nat) (e : Int), M < 10 ^ out.digits.length → I ((M : Rat) * (10 : Rat) ^ e) →
    Rat.abs (digitsValue out - y) < Rat.abs ((M : Rat) * (10 : Rat) ^ e - y) ∨
    digitsValue out = (M : Rat) * (10 : Rat) ^ e ∨
    (Rat.abs (digitsValue out - y) = Rat.abs ((M : Rat) * (10 : Rat) ^ e - y) ∧ LastDigitEven out)

/-- The result of mode 0 for a finite nonzero `x`: the sign of `x` (dtoa.c:2251-2258); ASCII
digits that read back as `|x|` under correct rounding (nearest, ties to even); no string of
fewer digits does: no `M * 10 ^ e` with `M < 10 ^ (len - 1)` rounds to `|x|`; and of the strings
of that length that do, it is the one closest to `|x|`, a tie going to the even last digit
(`ClosestAccepted`). These fix `(digits, decpt, sign)` completely (`dtoaDetermined_proven`,
DtoaUnique.lean). -/
def ShortestResult (x : F64) (out : DtoaOut) : Prop :=
  out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧ ofRat (digitsValue out) = x.abs ∧
    (∀ (M : Nat) (e : Int), M < 10 ^ (out.digits.length - 1) → ofRat ((M : Rat) * (10 : Rat) ^ e) ≠ x.abs) ∧
    ClosestAccepted x.abs.toRat (fun v => ofRat v = x.abs) out

/-- Mode 0 of `_Py_dg_dtoa` (what `repr(float)` uses), and every mode outside 0-9, which
dtoa.c:2350-2351 turns into it, returns `ShortestResult` for every finite nonzero `x` of either
sign and every `ndigits`, which it ignores (dtoa.c:2366). -/
def DtoaShortestRoundTrip : Prop :=
  ∀ (x : F64) (mode nd : Int), x.isFinite = true → x.isZero = false → mode ≤ 0 ∨ 9 < mode →
    ∃ out, _Py_dg_dtoa x mode nd = some out ∧ ShortestResult x out

/-- `round(x)` and `round(x, None)`, for every double (floatobject.c:1031-1039): the int nearest a
finite `x`, of any size, and the even one of the two when `x` is half-way between them; for an
infinity and a NaN the errors of `PyLong_FromDouble` (longobject.c:490-499). -/
def FloatRoundHalfEven : Prop :=
  ∀ x : F64,
    (x.isFinite = true → ∃ n : Int, float_round_int x = .ok n ∧
      Rat.abs (x.toRat - n) ≤ 1 / 2 ∧ (Rat.abs (x.toRat - n) = 1 / 2 → n % 2 = 0)) ∧
    (x.isInf = true → float_round_int x = .error (.overflowError "cannot convert float infinity to integer")) ∧
    (x.isNaN = true → float_round_int x = .error (.valueError "cannot convert float NaN to integer"))

/-- `struct.pack('e', struct.unpack('e', b))` gives back every one of the 65536 half
precision patterns, NaN payloads included, in both byte orders. -/
def Pack2RoundTrip : Prop :=
  ∀ b, b < 65536 → ∀ le : Bool,
    PyFloat_Pack2 (PyFloat_Unpack2 (layout 2 b le) le) le = .ok (layout 2 b le)

end PyLean.Binary64
