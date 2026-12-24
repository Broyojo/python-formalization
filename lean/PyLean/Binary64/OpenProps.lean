import PyLean.Binary64.Dtoa
import PyLean.Binary64.Round

/-!
Statements stated and difftested but not yet settled. Each has a registry entry with
status `open`, and a note there says what is missing.
-/

namespace PyLean.Binary64

open F64

/-- `hash(x)` follows the numeric rule of `Doc/library/stdtypes.rst`: for a finite `x` with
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

/-- `_Py_dg_strtod` is correctly rounded, for every digit string it accepts. -/
def StrtodCorrectlyRounded : Prop :=
  ∀ (s : List Nat) (start : Nat) (p : Parsed), strtodParse s start = some p →
    (strtodAbs s p).map Prod.fst = some (ofRat (parsedValue s p))

/-- The decimal value `0.d₁d₂… * 10 ^ decpt` of a digit string. -/
def digitsValue (out : DtoaOut) : Rat :=
  let n := out.digits.foldl (fun acc d => 10 * acc + (d - 48)) 0
  let e := out.decpt - out.digits.length
  if 0 ≤ e then ((n * 10 ^ e.toNat : Nat) : Rat) else mkRat n (10 ^ (-e).toNat)

/-- `M` is `q` rounded to an integer, half to even. -/
def IsRoundHalfEven (q : Rat) (M : Int) : Prop :=
  Rat.abs (q - M) ≤ 1 / 2 ∧ (Rat.abs (q - M) = 1 / 2 → M % 2 = 0)

/-- Mode 3 of `_Py_dg_dtoa` is the exact value rounded half to even at `10 ^ -ndigits`,
for every finite `x` of either sign and `ndigits` in the range `double_round` passes: the
call returns `*sign` equal to the sign bit of `x` (dtoa.c:2251-2257), its characters are the
ASCII digits `0`-`9`, and they read `M * 10 ^ -ndigits` with `M` the integer nearest
`|x| * 10 ^ ndigits`, ties to even (dtoa works on `|x|`). -/
def DtoaFixedCorrect : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -308 ≤ ndigits → ndigits ≤ 323 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M

/-- Mode 0 of `_Py_dg_dtoa` (what `repr(float)` uses) returns, for every finite nonzero `x`
of either sign, the sign of `x` (dtoa.c:2251-2258) and ASCII digits that read back as `|x|`
under correct rounding (nearest, ties to even), and no string of fewer digits does: no
`M * 10 ^ e` with `M < 10 ^ (len - 1)` rounds to `|x|`. -/
def DtoaShortestRoundTrip : Prop :=
  ∀ x : F64, x.isFinite = true → x.isZero = false →
    ∃ out, _Py_dg_dtoa x 0 0 = some out ∧ out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
      ofRat (digitsValue out) = x.abs ∧
      ∀ (M : Nat) (e : Int), M < 10 ^ (out.digits.length - 1) → ofRat ((M : Rat) * (10 : Rat) ^ e) ≠ x.abs

/-- Modes 4 and 5 of `_Py_dg_dtoa` (dtoa.c:2220-2225: "similar to 2 and 3, respectively, but
with the tests of mode 0 to possibly return a shorter string that rounds to d"), which
CPython never calls. For every finite nonzero `x`, mode 4 returns `sign(x)` and at most
`max(1, ndigits)` ASCII digits that are either mode 2's correctly rounded value or a string
that reads back as `|x|`; mode 5 likewise returns mode 3's rounding at `10 ** -ndigits` or a
string that reads back as `|x|`. -/
def DtoaMode45 : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.isZero = false → -(2 : Int) ^ 31 ≤ nd → nd < 2 ^ 31 →
    (∃ out, _Py_dg_dtoa x 4 nd = some out ∧ out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
      (out.digits.length : Int) ≤ max nd 1 ∧
      ((∃ E M : Int, (10 : Rat) ^ E ≤ Rat.abs x.toRat ∧ Rat.abs x.toRat < (10 : Rat) ^ (E + 1) ∧
          IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
          digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1)) ∨
        ofRat (digitsValue out) = x.abs)) ∧
    (∃ out, _Py_dg_dtoa x 5 nd = some out ∧ out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
      ((∃ M : Int, IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ nd) M ∧
          digitsValue out = (M : Rat) * (10 : Rat) ^ (-nd)) ∨
        ofRat (digitsValue out) = x.abs))

/-- `round(x)` is the nearest int, with ties to even. -/
def FloatRoundHalfEven : Prop :=
  ∀ x : F64, x.isFinite = true → ∃ n : Int, float_round_int x = .ok n ∧
    Rat.abs (x.toRat - n) ≤ 1 / 2 ∧ (Rat.abs (x.toRat - n) = 1 / 2 → n % 2 = 0)

/-- `struct.pack('e', struct.unpack('e', b))` gives back every one of the 65536 half
precision patterns, NaN payloads included, in both byte orders. -/
def Pack2RoundTrip : Prop :=
  ∀ b, b < 65536 → ∀ le : Bool,
    PyFloat_Pack2 (PyFloat_Unpack2 (layout 2 b le) le) le = .ok (layout 2 b le)

end PyLean.Binary64
