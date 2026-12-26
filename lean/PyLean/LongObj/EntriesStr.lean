import PyLean.Registry
import PyLean.LongObj.PylongDsi
import PyLean.LongObj.PylongDiv
import PyLean.LongObj.StrLimit

/-! Registry entries for `int`/`str` conversion and `Lib/_pylong.py`. -/

namespace PyLean.LongObj

open PyLean PyLean.Registry PyLean.MathInt

/-- `hex`, `oct`, `bin` and their prefixes: sign, prefix, and the digits of the magnitude.
Hypotheses: `IsDigits`, `Normal`, no negative zero (type invariants of an object), and the
allocation bound. -/
def FormatBinaryExact : Prop :=
  ∀ (x : Long) (base : Nat) (alt : Bool), (base = 2 ∨ base = 8 ∨ base = 16) → IsDigits x.ds →
    Normal x.ds → (x.neg = true → x.ds ≠ []) → x.ds.length ≤ maxLongDigits →
    longFormatBinary x base alt = .ok ((if x.neg then ['-'] else []) ++
      (if alt then ['0', if base = 16 then 'x' else if base = 8 then 'o' else 'b'] else []) ++
      Nat.toDigits base (val x.ds))

theorem formatBinaryExact_proven : FormatBinaryExact :=
  fun x base alt h1 h2 h3 h4 h5 => longFormatBinary_spec x base alt h1 h2 h3 h4 h5

/-- `_pylong.int_to_decimal_string` gives the decimal expansion, for any leaf `str` that is
correct below its 1001-digit cut. -/
def PylongDecimalExact : Prop :=
  ∀ (strf : Int → Py (List Char)), (∀ n : Nat, n < 10 ^ 1001 → strf n = .ok (Nat.toDigits 10 n)) →
    ∀ n : Int, intToDecimalString strf n = .ok (decStr n)

theorem pylongDecimalExact_proven : PylongDecimalExact := fun _ h n => intToDecimalString_spec h n

/-- `_pylong.compute_powers` holds exactly the powers it promises, and all its internal
assertions hold. -/
def ComputePowersExact : Prop :=
  ∀ (w base M : Nat) (needHi : Bool),
    ∃ d, computePowersNat w base M needHi = .ok d ∧
      (∀ k v, dGet k d = some v → v = base ^ k) ∧
      ∀ k, (dGet k d).isSome ↔ ∃ x, Reach M w x ∧ M < x ∧ k = whichOf needHi x

theorem computePowersExact_proven : ComputePowersExact := computePowersNat_spec

/-- `_pylong._divmod_pos` is exact division. This discharges the assumption of
`mathint-divmod-floor` about the `_pylong` branch of `l_divmod`. -/
def PylongDivmodExact : Prop :=
  ∀ a b : Nat, 0 < b → divmodPos a b = .ok (a / b, a % b)

theorem pylongDivmodExact_proven : PylongDivmodExact := divmodPos_spec

def entriesStr : List Entry := [
  { id := "longobj-int-bytes-grammar", pyFile := "Objects/longobject.c"
    pyFns := ["_PyLong_FromBytes", "PyLong_FromString", "long_from_string_base", "long_from_binary_base",
      "long_from_non_binary_base", "pylong_int_from_string"]
    statement := "Below two million characters, int(bytes, base) accepts exactly the literals of the documented grammar, with their value, and raises the 4300-digit-limit ValueError exactly where it applies."
    source := "int() docs; sys.set_int_max_str_digits docs", status := .proven
    prop := ``IntBytesGrammar, thm := some ``intBytesGrammar_proven
    notes := "The two-million bound is on input length, stated in the property; the digit loops are proven at every size below it." },
  { id := "longobj-int-str-grammar", pyFile := "Objects/longobject.c", pyFns := ["PyLong_FromUnicodeObject"]
    statement := "int(str, base) is the same after _PyUnicode_TransformDecimalAndSpaceToASCII."
    source := "int() docs", status := .proven
    prop := ``IntStrGrammar, thm := some ``intStrGrammar_proven },
  { id := "longobj-str-round-trip", pyFile := "Objects/longobject.c"
    pyFns := ["long_to_decimal_string_internal", "long_to_decimal_string", "pylong_int_to_decimal_string"]
    statement := "int(str(n)) == n for every n within the digit limit, below two million digits."
    source := "invariant: round trip", status := .proven
    prop := ``RoundTripDecimal, thm := some ``roundTripDecimal_proven },
  { id := "longobj-str-exact", pyFile := "Objects/longobject.c"
    pyFns := ["long_to_decimal_string_internal", "long_to_decimal_string", "pylong_int_to_decimal_string"]
    statement := "For every int and every accepted limit, str(int) either raises the limit ValueError with its exact message (below 1001 digits of 2**30 exactly when the digit count exceeds a non-zero limit, above that exactly when the pre-check fires) or returns the canonical decimal string: an optional '-', then digits with no leading zero, no '+' and no '_'."
    source := "str() docs; sys.set_int_max_str_digits docs; invariant: canonical output", status := .proven
    prop := ``StrIntExact, thm := some ``strIntExact_proven
    notes := "This is longToDecimalString_eq with decStr_canonical. It shows the limit bypass of longobj-str-digit-limit on the _pylong path." },
  { id := "longobj-pylong-to-decimal-paths", pyFile := "Objects/longobject.c"
    pyFns := ["pylong_int_to_decimal_string"]
    statement := "pylong_int_to_decimal_string passes an import failure and an exception from _pylong.int_to_decimal_string through, raises 'TypeError: _pylong.int_to_decimal_string did not return a str' for a non-str result, and otherwise returns that str's characters, for an arbitrary (replaced) _pylong."
    source := "longobject.c:2033-2045", status := .proven
    prop := ``PylongToDecimalPaths, thm := some ``pylongToDecimalPaths_proven
    notes := "Smoke-tested on 3.15.2 by replacing _pylong.int_to_decimal_string and by sys.modules['_pylong'] = None. A str subclass result is returned as that object (PyUnicode_Check accepts it); the model keeps its characters. Writer MemoryError is out of scope." },
  { id := "longobj-str-digit-limit", pyFile := "Objects/longobject.c"
    pyFns := ["long_to_decimal_string_internal", "long_to_decimal_string", "pylong_int_to_decimal_string"]
    statement := "For every limit >= 640, str(int) raises ValueError exactly when the decimal digit count (without the sign) exceeds the limit, and otherwise returns the digits."
    source := "Doc/builtins/stdtypes.rst:6820-6824 (\"When an operation would exceed the limit, a ValueError is raised\")", status := .refuted
    prop := ``StrDigitLimitExact, thm := some ``strDigitLimitExact_refuted
    bug := some "longobj-str-digits-limit-pylong-path"
    notes := "Counterexample: limit 10000, str(10**10050) returns 10051 digits. Above 1000 digits of 2**30 the code switches to _pylong right after the rough pre-check, and the exact check at :2207-2217 is never reached. Holds for every limit below 9000: longobj-str-digit-limit-below-9000." },
  { id := "longobj-str-digit-limit-below-9000", pyFile := "Objects/longobject.c"
    pyFns := ["long_to_decimal_string_internal", "long_to_decimal_string", "pylong_int_to_decimal_string"]
    statement := "For every limit from 640 to 8999, str(int) raises the limit ValueError exactly when the decimal digit count exceeds the limit, and otherwise returns the digits."
    source := "Doc/builtins/stdtypes.rst:6820-6824, narrowed to where it holds", status := .proven
    prop := ``StrDigitLimitBelow9000, thm := some ``strDigitLimitBelow9000_proven
    notes := "The default limit 4300 is in this range. Below 9000, limit // 90 <= 99, so the pre-check fires on every value of more than 1000 digits of 2**30." },
  { id := "longobj-radix-round-trip", pyFile := "Objects/longobject.c"
    pyFns := []
    statement := "int(format(n, 'b'/'o'/'x'), base) == n, and the same through bin, oct and hex with base the radix or 0; power-of-two bases are free of the limit."
    source := "invariant: round trip", status := .proven
    prop := ``RoundTripRadix, thm := some ``roundTripRadix_proven },
  { id := "longobj-format-binary", pyFile := "Objects/longobject.c", pyFns := ["long_format_binary"]
    statement := "hex, oct and bin return the sign, the prefix and the digits of the magnitude."
    source := "bin(), oct(), hex() docs", status := .proven
    prop := ``FormatBinaryExact, thm := some ``formatBinaryExact_proven },
  { id := "longobj-pylong-decimal", pyFile := "Lib/_pylong.py"
    pyFns := ["int_to_decimal_string"]
    statement := "With the C _decimal, _pylong.int_to_decimal_string gives the decimal expansion of every int, for a str that is correct and does not raise below 10**1001."
    source := "int_to_decimal_string docstring; twin of long_to_decimal_string", status := .proven
    prop := ``PylongDecimalExact, thm := some ``pylongDecimalExact_proven
    notes := "Above 450000 bits the conversion goes through int_to_decimal and str of the Decimal; both are mirrored (longobj-pylong-int-to-decimal, Dec.toSciStr). Limits: the build has the C _decimal, and str does not raise, so the digit limit is 0 or at least 1001; longobj-pylong-decimal-any and longobj-pylong-decimal-limit have neither." },
  { id := "longobj-pylong-powers", pyFile := "Lib/_pylong.py", pyFns := ["compute_powers"]
    statement := "compute_powers on ints returns a dict of base**k for exactly the exponents k that the callers' recursion asks for: x >> 1, or x - (x >> 1) with need_hi, for every width x > more_than that halving reaches from w."
    source := "Lib/_pylong.py:22-56 (comment above the function)", status := .proven
    prop := ``ComputePowersExact, thm := some ``computePowersExact_proven
    notes := "show is not modelled here; longobj-pylong-powers-any has it, and any kind of base." },
  { id := "longobj-pylong-from-string", pyFile := "Lib/_pylong.py"
    pyFns := ["_str_to_int_inner"]
    statement := "The path of int(str) through _pylong gives the same value as the grammar, up to the two-million bound."
    source := "twin of long_from_non_binary_base", status := .proven
    prop := ``IntStrGrammar, thm := some ``intStrGrammar_proven },
  { id := "longobj-pylong-int-to-decimal", pyFile := "Lib/_pylong.py", pyFns := ["int_to_decimal"]
    statement := "For every int n, _pylong.int_to_decimal(n) returns Decimal(n) exactly: sign n < 0, coefficient |n|, exponent 0."
    source := "int_to_decimal docstring (\"conversion of an 'int' to Decimal\")", status := .proven
    prop := ``IntToDecimalExact, thm := some ``intToDecimalExact_proven
    notes := "Decimal arithmetic is modelled from libmpdec's rules (Pylong.lean module doc): +, * and ** of finite operands are exact at MAX_PREC, unary minus of a nonzero value flips the sign. Checked on 3.15.2 with C _decimal by the difftest (fn itd, as_tuple compared). Wrong functions rejected on 3.15.2: no negation (n = -7), leaf D(n) * D('1.0') (exponent -1 at 2**300 + 12345), low mask dropping bit 0 (2**300 + 1)." },
  { id := "longobj-pylong-dec-str-to-int", pyFile := "Lib/_pylong.py", pyFns := ["_dec_str_to_int_inner"]
    statement := "For every string of ASCII digits s and every GUARD, _dec_str_to_int_inner(s, GUARD=GUARD) with int(str(.)) at any valid digit limit and with or without a trapped Rounded in _pylong's context: raises AssertionError for GUARD <= 0, the 'cannot convert string of len' ValueError when the byte estimate needs 46 bits, InvalidOperation (or with that trap off the ValueError of int('NaN')) for s == ''; otherwise, when GUARD + 3w <= MAX_PREC, raises decimal.Rounded when that trap is set, w > 100000 and GUARD <= 100001, and else returns int(s) unless a leaf exceeds the digit limit (impossible when int(s) is within it; exactly the limit error of int(str(int(s))) for a single leaf), with every _spread key 0 or 1 when GUARD >= 3."
    source := "invariant: the comments at _pylong.py:312-331 (hi is a lower bound, at most one correction for GUARD >= 3) and the size estimate at :343-358", status := .proven
    prop := ``DecStrToIntExact, thm := some ``decStrToIntExact_proven
    notes := "Decimal semantics assumed from libmpdec (Pylong.lean module doc): ROUND_DOWN finalization truncates to prec digits and signals Rounded exactly when digits are dropped; adjusted() is digits - 1; to_integral_value() truncates. The binary64 estimate of w is computed exactly (rne53) and proven to give 10**len(s) <= 256**w. The str(hi) of the leaf is assumed to be plain digits (exponent <= 0 of to_integral_value); the difftest covers GUARD 1..8. The _spread keys are pinned only as 0 or 1, not which. Wrong functions rejected on 3.15.2: Inexact left trapped ('7' * 300000), GUARD 0 allowed ('1', GUARD=0), byte estimate truncated to int(log_ub) ('99999'). Dropping the exact divmod correction was not caught by 40 random inputs at GUARD 1." },
  { id := "longobj-pylong-int-from-string", pyFile := "Lib/_pylong.py", pyFns := ["int_from_string"]
    statement := "For every string s of digits and underscores followed by whitespace (what PyLong_FromString passes), with t = s.rstrip().replace('_', ''), at any valid digit limit, with or without _decimal, and with any inherited traps: '' raises the ValueError of int(''); below two million digits or without _decimal the result is int(t) or a limit ValueError on a slice of at most 2048 digits, exactly int(t) when min(len(t), 2048) is within the limit and exactly int(t)'s limit error for a single slice; from two million digits with _decimal the result is the 46-bit ValueError, decimal.Rounded when that trap is set, and otherwise int(t) (exactly, when int(t) is within the limit)."
    source := "int_from_string docstring and the comment at _pylong.py:392-396", status := .proven
    prop := ``IntFromStringExact, thm := some ``intFromString_proven
    notes := "Wrong functions rejected on 3.15.2: switching at > 2_000_000 (Rounded trapped, 2e6 ones), always using _dec_str_to_int_inner (int_from_string('')), keeping underscores ('1_' * 1500 + '1')." },
  { id := "longobj-pylong-str-to-int", pyFile := "Lib/_pylong.py", pyFns := ["str_to_int"]
    statement := "For every string cut into leading whitespace, an optional sign, the longest run of digits and underscores, and the rest (what re.match sees): no run raises ValueError('invalid literal for int() with base 10'), a run of underscores raises int('')'s ValueError, and otherwise the result is the signed value of the run without underscores, with trailing text ignored, under the conditions of IntFromStringExact (and decimal.Rounded above the switch when trapped)."
    source := "str_to_int docstring; the regex at _pylong.py:405", status := .proven
    prop := ``StrToIntExact, thm := some ``strToInt_proven
    notes := "Wrong functions rejected on 3.15.2: re.fullmatch (' -12x' gives -12), sign ignored ('-5'), digits-only run ('1_2' gives 12)." },
  { id := "longobj-pylong-trap-independent", pyFile := "Lib/_pylong.py"
    pyFns := ["int_from_string", "_dec_str_to_int_inner"]
    statement := "int_from_string(s) does not depend on the traps of the decimal context the importing thread had when _pylong was imported."
    source := "int() docs: the value of a str of digits; nothing depends on decimal's state", status := .refuted
    prop := ``PylongTrapIndependent, thm := some ``pylongTrapIndependent_refuted
    bug := some "longobj-pylong-inherited-rounded-trap"
    notes := "Counterexample: '1' * 2_000_000 at limit 0 raises decimal.Rounded when _unbounded_dec_context (a copy of the importing thread's context, :133) traps Rounded, and converts under the default traps." },
  { id := "longobj-pylong-divmod", pyFile := "Lib/_pylong.py"
    pyFns := ["_divmod_pos", "_div2n1n", "_div3n2n", "_int2digits", "_digits2int"]
    statement := "_pylong._divmod_pos, with Burnikel-Ziegler's _div2n1n and _div3n2n, is exact division for all a and b > 0."
    source := "twin of long_divrem", status := .proven
    prop := ``PylongDivmodExact, thm := some ``pylongDivmodExact_proven }
]

end PyLean.LongObj
