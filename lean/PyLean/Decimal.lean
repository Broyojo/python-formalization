import PyLean.Registry
import PyLean.Decimal.Diff
import PyLean.Decimal.Refute
import PyLean.Decimal.TupleProps
import PyLean.Decimal.Props
import PyLean.Decimal.Quantize
import PyLean.Decimal.RoundTrip
import PyLean.Decimal.MulProps
import PyLean.Decimal.ParseAgree
import PyLean.Decimal.OpenProps
import PyLean.Decimal.DivisionProps
import PyLean.Decimal.ExactProps
import PyLean.Decimal.Pow10Refute
import PyLean.Decimal.FixExact
import PyLean.Decimal.ContextExact
import PyLean.Decimal.DelegateExact
import PyLean.Decimal.Pow10a
import PyLean.Decimal.DelegateExact2
import PyLean.Decimal.Exact3
import PyLean.Decimal.Exact4
import PyLean.Decimal.AddExact
import PyLean.Decimal.RotateShift
import PyLean.Decimal.DivExact
import PyLean.Decimal.LogicalExact
import PyLean.Decimal.NextExact
import PyLean.Decimal.EngExact
import PyLean.Decimal.MiscExact
import PyLean.Decimal.RatioExact
import PyLean.Decimal.IsInt
import PyLean.Decimal.DecMisc
import PyLean.Decimal.FormatOutProps
import PyLean.Decimal.FormatSpecProps
import PyLean.Decimal.RoundSig
import PyLean.Decimal.PlumbingExact
import PyLean.Decimal.IntHelpers
import PyLean.Decimal.FormatExact
import PyLean.Decimal.CreateExact
import PyLean.Decimal.ExpLogProps
import PyLean.Decimal.ExpLogPins
import PyLean.Decimal.ExpLogBody
import PyLean.Decimal.CCtxObjProps
import PyLean.Decimal.CSignals
import PyLean.Decimal.CNew
import PyLean.Decimal.CNewProps
import PyLean.Decimal.CPins
import PyLean.Decimal.CMethodsProps
import PyLean.Decimal.PowerProps
import PyLean.Decimal.SqrtProps
import PyLean.Decimal.PowProps
import PyLean.Decimal.PowModProps
import PyLean.Decimal.PowerExactBody
import PyLean.Decimal.PowExact
import PyLean.Decimal.CRichProps
import PyLean.Decimal.CFmtHelpers
import PyLean.Decimal.CFmtText
import PyLean.Decimal.CWrong
import PyLean.Decimal.CFmtSpec
import PyLean.Decimal.CLongConv
import PyLean.Decimal.CCtxSet
import PyLean.Decimal.CSdHeap

/-!
`Lib/_pydecimal.py` vs `Modules/_decimal/` (libmpdec), CPython 3.15.2.

Both twins are modelled side by side where their code differs (string and
tuple constructors, `__format__` spec handling, `hash`, integer conversions,
`as_integer_ratio`, `Decimal(int)`, `Context` objects and attributes, status words
and `SignalDict`, `//` and `divmod`); the context arithmetic and the remaining methods
are modelled from `_pydecimal` and checked against both twins by
`difftest/decimal_diff.py`. pow, sqrt, exp, ln, log10 and floats are not modelled yet.
`__format__` is modelled as far as which specs are accepted; what an accepted spec
renders is not modelled.

Properties about `Ctx`-dependent operations are conditional on the operation
returning: a trapped signal, or `_pydecimal`'s int-limit `ValueError`, raises
instead (the C twin sets all of an operation's flags before raising, `_pydecimal`
stops at the first trapped signal; deccheck.py excludes this deliberately).

The difftest and reproducers run on interpreters built with the bundled
libmpdec 2.5.1, whose source these line numbers cite. A build against system
libmpdec 4.0.1 (Homebrew) differs only in the format-spec parser, which also
takes `z`; Format.lean models both.
-/

namespace PyLean.Decimal

open PyLean.Registry

def entries : List Entry := [
  { id := "decimal-parse-c-accepts-py", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["Decimal.__new__", "PyDecType_FromUnicodeExactWS", "PyDecType_FromCStringExact", "numeric_as_ascii"]
    statement := "For every string s, if _pydecimal.Decimal(s) returns a value within the C module's documented limits, _decimal.Decimal(s) returns the same value."
    source := "twin agreement (both implement the spec's numeric-string syntax, whose letters are ASCII, case-insensitive)"
    status := .refuted, prop := ``ParseCAcceptsPy, thm := some ``parseCAcceptsPy_refuted
    bug := some "decimal-pydecimal-parser-unicode-casefold"
    notes := "Decimal('ınf') (U+0131), 'İnfinity' (U+0130), 'ſNaN' (U+017F): _pydecimal's regex is compiled with re.IGNORECASE and matches these by Unicode case folding; _decimal rejects them. Exhaustively, these three code points are the only non-ASCII characters any letter of the pattern matches." },
  { id := "decimal-parse-c-accepts-py-casefree", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["Decimal.__new__", "PyDecType_FromUnicodeExactWS", "PyDecType_FromCStringExact", "numeric_as_ascii"]
    statement := "For every string s not containing U+0130, U+0131 or U+017F, if _pydecimal.Decimal(s) returns a value within the C module's documented limits, _decimal.Decimal(s) returns the same value (sign, coefficient, exponent, NaN kind and payload), for arbitrary Unicode input: Nd digits, whitespace, underscores, every spelling of Inf and NaN."
    source := "twin agreement (narrowed version of decimal-parse-c-accepts-py)"
    status := .proven, prop := ``ParseCAcceptsPyCasefree, thm := some ``parseCAcceptsPyCasefree_proven
    notes := "One direction only: _pydecimal accepts => _decimal agrees. The converse is decimal-parse-converse, open." },
  { id := "decimal-parse-py-accepts-c", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__new__", "PyDecType_FromUnicodeExactWS", "PyDecType_FromCStringExact", "numeric_as_ascii"]
    statement := "For every string s, if _decimal.Decimal(s) returns a value, _pydecimal.Decimal(s) returns the same value."
    source := "twin agreement; decimal docs: 'user alterable precision ... which can be as large as needed for a given problem' (Doc/library/decimal.rst:55-57)"
    status := .refuted, prop := ``ParsePyAcceptsC, thm := some ``parsePyAcceptsC_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "Decimal('1'*4301): _pydecimal stores str(int(intpart+fracpart)), and int() refuses more than 4300 digits (leading zeros included), so it raises ValueError. Known and declined upstream: python/cpython#96589, closed as not planned." },
  { id := "decimal-str-roundtrip-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__str__", "Decimal.__new__"]
    statement := "For every decimal d within the C limits, Decimal(str(d)) == d in _pydecimal, with the same sign, coefficient and exponent."
    source := "invariant (__repr__ comment, _pydecimal.py:1073: 'eval(repr(d)) == d')"
    status := .refuted, prop := ``StrRoundTripPy, thm := some ``strRoundTripPy_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "d = Decimal(10**4300) built from a tuple: str(d) has 4301 digits and cannot be parsed back." },
  { id := "decimal-str-roundtrip-py-bounded", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__str__", "Decimal.__new__"]
    statement := "For every decimal d and both capitals settings, if its coefficient has at most 4294 digits, its adjusted exponent at most 4300 digits and a NaN payload at most 4300 digits, Decimal(str(d)) == d in _pydecimal, with the same sign, coefficient, exponent and NaN kind and payload. No other bound: exponents beyond the C module's 10**18 (Decimal((0, (1,), 10**19)), Context(Emax=10**20)) round-trip."
    source := "invariant (narrowed version of decimal-str-roundtrip-py)"
    status := .proven, prop := ``StrRoundTripPyBounded, thm := some ``strRoundTripPyBounded_proven
    notes := "4294 rather than 4300 because str() of a value such as 0.00000ddd adds up to six zeros, which int() counts; past a 4300-digit adjusted exponent str() itself raises (decimal-str-spell-exact). The excluded coefficient cases are the int-limit refutation. The InCLimits hypothesis of the earlier version (the C module's limits, which do not bind _pydecimal) is gone; sci_shape now covers capitals=0 ('e'). Checked on 3.15.2: Decimal((0, (1,), 10**19)) round-trips." },
  { id := "decimal-str-spell-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__str__"]
    statement := "For every finite decimal sign·c·10**e and both capitals settings, str() in _pydecimal is the scientific spelling of the specification (no exponent when e <= 0 and the adjusted exponent is at least -6: the digits with -e of them after the point and a 0 before it when needed; otherwise the first digit, the others after a point, and E (e under capitals=0) with the signed adjusted exponent), and raises the int/str-limit ValueError exactly when it would print an adjusted exponent of more than 4300 digits; infinities and NaNs are Infinity, NaN, sNaN with the sign and the payload digits."
    source := "General Decimal Arithmetic, 'to-scientific-string'; decimal docs (Decimal.__str__, capitals); Lib/_pydecimal.py:1076-1126"
    status := .proven, prop := ``StrSpellExact, thm := some ``strSpellExact_proven
    notes := "sciSpec is written from the specification's description (take/drop of the digits), not from __str__'s dotplace arithmetic; sciFinite_spec connects them. Checked on 3.15.2: 20,000 random values (both twins, both capitals, exponents to ±10**6, zeros) against a Python transcription of sciSpec, and str() of exponents around 10**4300 raises exactly when the adjusted exponent has 4301 digits." },
  { id := "decimal-str-roundtrip-c", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_str", "PyDecType_FromUnicodeExactWS", "PyDecType_FromCStringExact", "numeric_as_ascii"]
    statement := "For every decimal d within the C limits (NaNs and infinities included) whose coefficient has at most MPD_MAX_PREC - 5 digits, Decimal(str(d)) == d in _decimal, with the same sign, coefficient, exponent and NaN kind and payload."
    source := "invariant (__repr__ comment, _pydecimal.py:1073: 'eval(repr(d)) == d'; both twins)"
    status := .proven, prop := ``StrRoundTripC, thm := some ``strRoundTripC_proven
    notes := "The -5 is real in the model: mpd_qset_string rejects more than MPD_MAX_PREC fraction digits (io.c:286), and 0.00000ddd adds zeros to the fraction, so a value with about 10**18 digits would not read back. No such string fits in memory; this is not recorded as a bug." },
  { id := "decimal-hash-twins-agree", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__hash__", "_dec_hash"]
    statement := "Whenever _decimal hashes a decimal, _pydecimal hashes it to the same int."
    source := "twin agreement; Built-in Types, Hashing of numeric types"
    status := .refuted, prop := ``HashTwinsAgree, thm := some ``hashTwinsAgree_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "hash(Decimal(10**4300)): __hash__ evaluates int(self._int)." },
  { id := "decimal-int-conversions-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__floor__", "Decimal.__ceil__", "Decimal.__round__", "Decimal._rescale", "Decimal.__int__",
              "dec_as_long", "_decimal_Decimal___floor___impl", "_decimal_Decimal___ceil___impl",
              "_decimal_Decimal___round___impl"]
    statement := "For every finite decimal, math.floor, math.ceil and round() of a _pydecimal.Decimal return the correctly rounded int (the one _decimal returns)."
    source := "__floor__/__ceil__/__round__ docstrings, _pydecimal.py:1883-1973"
    status := .refuted, prop := ``IntConversionsPy, thm := some ``intConversionsPy_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "math.floor(Decimal('1E+4300')): _rescale(0, ...) pads the coefficient to 4301 digits and int() of it fails, although int(Decimal('1E+4300')) works." },
  { id := "decimal-mul-no-valueerror-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "_WorkRep.__init__"]
    statement := "Under every context, _pydecimal's * returns a value or raises a trapped decimal signal; it never raises ValueError."
    source := "invariant; twin agreement (_decimal rounds the product to the context precision)"
    status := .refuted, prop := ``MulNoValueErrorPy, thm := some ``mulNoValueErrorPy_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "Decimal('1'*2200) * Decimal('1'*2200) at the default precision 28: __mul__ formats the exact 4400-digit product with str() before rounding. Both operands are under the limit here, but the root cause is the one declined in python/cpython#96589." },
  { id := "decimal-add-no-valueerror-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__add__", "_WorkRep.__init__", "_normalize"]
    statement := "Under every context, _pydecimal's + returns a value or raises a trapped decimal signal; it never raises ValueError."
    source := "invariant; twin agreement (_decimal rounds the sum to the context precision)"
    status := .refuted, prop := ``AddNoValueErrorPy, thm := some ``addNoValueErrorPy_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "Decimal('9'*4300) + Decimal('9'*4300): both operands pass _WorkRep and _normalize, and Decimal(result) formats the exact 4301-digit sum with str() before rounding. Same root cause as python/cpython#96589." },
  { id := "decimal-sub-no-valueerror-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__sub__", "Decimal.__add__", "Decimal.copy_negate", "_WorkRep.__init__", "_normalize"]
    statement := "Under every context, _pydecimal's - returns a value or raises a trapped decimal signal; it never raises ValueError."
    source := "invariant; twin agreement (_decimal rounds the difference to the context precision)"
    status := .refuted, prop := ``SubNoValueErrorPy, thm := some ``subNoValueErrorPy_refuted
    bug := some "decimal-pydecimal-int-max-str-digits"
    notes := "Decimal('9'*4300) - Decimal('-' + '9'*4300): __sub__ negates the operand and calls __add__, which fails as in decimal-add-no-valueerror-py." },
  { id := "decimal-add-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__add__", "_normalize", "_WorkRep.__init__", "Decimal._fix"]
    statement := "For every context with prec >= 1 and all finite non-zero operands with a non-zero exact sum, when + returns a value in the normal range, it is the exact sum correctly rounded to prec digits, with Inexact set exactly when non-zero digits were dropped and Rounded exactly when any were."
    source := "General Decimal Arithmetic, 'add' and 'Rounding'; decimal docs, signals Inexact and Rounded"
    status := .proven, prop := ``AddCorrect, thm := some ``addCorrect_proven
    notes := "A consequence of decimal-add-exact (the sum is fixSpec of the exact sum, so a returning + is fix of it) and fix_normal; decimal-add-exact also states the overflow, subnormal and int-limit outcomes this statement assumes away." },
  { id := "decimal-add-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__add__", "_normalize", "_WorkRep.__init__"]
    statement := "For every context with prec >= 1, on every operand pair: for non-zero finite operands, _WorkRep's int/str-limit ValueError when a coefficient has more than 4300 digits (the first operand's first); an exact sum of zero is the zero _fix makes of +0 (of -0 under ROUND_FLOOR) at min(ea, eb); the int/str-limit ValueError of str(result.int) exactly when _normalize's working sum has more than 4300 digits; and otherwise the exact sum rounded into the context by _fix (fixSpec: overflow, subnormals, clamping, the signals in order with the first trapped one raising), whatever _normalize's substitution of the smaller operand did. 0 + b is b padded to exponent max(min(ea, eb), eb - prec - 1) through _fix (and a + 0 alike); 0 + 0 is the zero of sign (sa and sb), or negative under ROUND_FLOOR when the signs differ, at min(ea, eb); a NaN operand goes through _check_nans; an infinity plus t is t's NaN, InvalidOperation for the opposite infinity, else the infinity; a finite value plus an infinity is the infinity."
    source := "General Decimal Arithmetic, 'add' and 'Rounding'; decimal docs, Context.add; Lib/_pydecimal.py:1202-1286, :5723-5749"
    status := .proven, prop := ``AddExact, thm := some ``addExact_proven
    notes := "Unconditional equations for (add c a b).run fl. The sticky-digit lemma (fixSpec_sticky) shows that the substituted working sum, which has at least prec + 1 digits, agrees with the exact sum on the kept prefix, on dropping non-zero digits and on the comparison with half a unit, so _fix gives the same result and signals, subnormal and overflow ranges included. Checked on 3.15.2 (200,000 random contexts and operands, zeros, subnormal and overflow ranges and clamp included): _pydecimal's add equals _decimal's correctly rounded add with the same flags; Context(prec=6000).add(Decimal('1E+5000'), 1) and Context(prec=5000).add(Decimal('1E+10000'), 1) raise the int/str-limit ValueError and Context(prec=4000).add(Decimal('1E+10000'), 1) does not, as the working-sum condition says." },
  { id := "decimal-sub-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__sub__", "Decimal.__add__", "_normalize", "Decimal._fix"]
    statement := "For every context with prec >= 1 and all finite non-zero operands with a non-zero exact difference, when - returns a value in the normal range, it is the exact difference correctly rounded to prec digits."
    source := "General Decimal Arithmetic, 'subtract'"
    status := .proven, prop := ``SubCorrect, thm := some ``subCorrect_proven
    notes := "A consequence of decimal-sub-exact and fix_normal." },
  { id := "decimal-fma-fin-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.fma", "Decimal.__add__", "_normalize"]
    statement := "For every context with prec >= 1 and non-zero finite a, b, t whose coefficients and product have at most 4300 digits, fma(a, b, t) is the exact a*b + t rounded once into the context by _fix (fixSpec), an exact zero giving the zero of sign ROUND_FLOOR, except for __add__'s int/str-limit ValueErrors (t's coefficient past 4300 digits, or the working sum past 4300 digits)."
    source := "Decimal.fma docstring: 'Returns self*other+third with no rounding of the intermediate product self*other'"
    status := .proven, prop := ``FmaFinExact, thm := some ``fmaFinExact_proven
    notes := "decimal-fma-exact's finite conjunct (fma is __add__ of the unrounded product) composed with decimal-add-exact. Checked on 3.15.2 (100,000 random contexts and operands, subnormal and overflow ranges and clamp included): _pydecimal's fma equals _decimal's correctly rounded fma with the same flags." },
  { id := "decimal-rotate-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.rotate"]
    statement := "For every context with prec >= 1, on every operand pair: a NaN operand goes through _check_nans; a second operand that is not integral (non-zero exponent, infinity) is InvalidOperation; int(other) raises the int/str-limit ValueError for more than 4300 digits; n outside [-prec, prec] is InvalidOperation; an infinite first operand is returned; a finite one keeps its sign and exponent and gets a coefficient below 10**prec whose digit i (from the right, i < prec) is digit (i - n) mod prec of the operand's coefficient mod 10**prec."
    source := "rotate docs: 'The coefficient of the result is a rotated copy of the digits in the coefficient of the first operand. The amount of rotation is taken from the absolute value of the second operand'; General Decimal Arithmetic, 'rotate'; Lib/_pydecimal.py:3713-3744"
    status := .proven, prop := ``RotateExact, thm := some ``rotateExact_proven
    notes := "The source works on the digit string and the model on the integer; the statement fixes every digit position, so a wrong slice or direction fails it. Checked on 3.15.2 (100,000 random cases, prec 1 to 28, n in [-prec, prec]): both twins agree with the digit formula." },
  { id := "decimal-shift-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.shift"]
    statement := "For every context with prec >= 1, on every operand pair: the operand checks of rotate (NaNs, a non-integral second operand, the int/str limit, n outside [-prec, prec], an infinite first operand); a finite first operand keeps its sign and exponent and gets a coefficient below 10**prec whose digit i (i < prec) is digit i - n of the operand's coefficient mod 10**prec when 0 <= i - n < prec, and 0 otherwise."
    source := "shift docs: 'Return the result of shifting the digits of the first operand by an amount specified by the second operand'; General Decimal Arithmetic, 'shift'; Lib/_pydecimal.py:3771-3807"
    status := .proven, prop := ``ShiftExact, thm := some ``shiftExact_proven
    notes := "Checked on 3.15.2 alongside decimal-rotate-exact (100,000 cases, both twins)." },
  { id := "decimal-sub-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__sub__", "Decimal.__add__", "_normalize", "_WorkRep.__init__"]
    statement := "For every context with prec >= 1, on every operand pair: a NaN operand goes through _check_nans on the operands as given; on finite operands a - b is decimal-add-exact with the sign of b flipped (the exact difference rounded by _fix, the same int/str-limit ValueErrors, x - x the zero of sign ROUND_FLOOR); an infinity minus a non-NaN t is the infinity added to -t; a finite value minus an infinity is the opposite infinity."
    source := "General Decimal Arithmetic, 'subtract'; Lib/_pydecimal.py:1290-1302"
    status := .proven, prop := ``SubExact, thm := some ``subExact_proven
    notes := "Checked on 3.15.2: Context(rounding=ROUND_FLOOR).subtract(Decimal('1.5'), Decimal('1.5')) is -0.0, at the default rounding 0.0." },
  { id := "decimal-mul-overflow-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "Decimal._fix", "Overflow.handle"]
    statement := "For every context with prec >= 1 and Emin <= 0 <= Emax and all finite non-zero operands, if the correctly rounded product has an adjusted exponent above Emax, a returning * gives the rounding mode's overflow value and sets Overflow, Inexact and Rounded."
    source := "decimal docs, signal Overflow; General Decimal Arithmetic, 'Overflow'"
    status := .open, prop := ``MulOverflowCorrect
    notes := "Missing: the two overflow branches of _fix (before rounding, and after a carry) joined to roundPrec." },
  { id := "decimal-mul-subnormal-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "Decimal._fix"]
    statement := "For every context with prec >= 1 and Emin <= 0 <= Emax and all finite non-zero operands whose product is below the normal range and has digits below Etiny, a returning * rounds the product at exponent Etiny and sets Subnormal and Rounded, with Inexact and Underflow set exactly when non-zero digits were dropped."
    source := "decimal docs, signals Subnormal and Underflow; General Decimal Arithmetic, 'Subnormal numbers'"
    status := .open, prop := ``MulSubnormalCorrect
    notes := "Missing: _fix's digits-below-zero substitution joined to quantSpec, as rescale_quantSpec does for _rescale, and the absence of a carry past prec digits." },
  { id := "decimal-parse-converse", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__new__", "PyDecType_FromUnicodeExactWS", "numeric_as_ascii"]
    statement := "For every string s, if _decimal.Decimal(s) returns a value, _pydecimal.Decimal(s) returns the same value or raises the int-limit ValueError."
    source := "twin agreement (narrowed version of decimal-parse-py-accepts-c)"
    status := .open, prop := ``ParseConverse
    notes := "Missing: inverting mpd_qset_string's scanner into the regex's accepted shape, the mirror image of ParseAgree.lean. The difftest finds no counterexample." },
  { id := "decimal-as-tuple-roundtrip", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.as_tuple", "_decimal_Decimal_as_tuple_impl", "dectuple_as_str"]
    statement := "For every decimal d within the C limits, Decimal(d.as_tuple()) returns d in _decimal: sign, coefficient, exponent, NaN kind and payload."
    source := "as_tuple docs and the Decimal constructor's tuple form (Doc/library/decimal.rst:387-389)"
    status := .open, prop := ``AsTupleRoundTrip
    notes := "Missing: joining toDigits_digs (TupleProps.lean) to asTuple's three cases." },
  { id := "decimal-normalize-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.normalize", "Decimal._fix"]
    statement := "For every context and non-NaN operand, a returning normalize gives the value of _fix with trailing zeros stripped: no trailing zero remains unless the exponent limit stopped it, and a zero becomes the zero with exponent 0."
    source := "normalize docs: 'Normalize the number by stripping the rightmost trailing zeros' (Doc/library/decimal.rst)"
    status := .open, prop := ``NormalizeCorrect
    notes := "Missing: an induction on the strip loop, whose fuel is numDigits co." },
  { id := "decimal-copy-ops-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.copy_abs", "Decimal.copy_negate", "Decimal.copy_sign", "Decimal.compare_total_mag"]
    statement := "copy_negate is an involution flipping the sign, copy_abs clears it and is idempotent, copy_sign takes the sign of the second operand and the magnitude of the first, and compare_total_mag is compare_total on magnitudes, reflexive and antisymmetric, for all decimals including NaNs."
    source := "decimal docs, copy_abs, copy_negate, copy_sign, compare_total_mag"
    status := .proven, prop := ``CopyOpsCorrect, thm := some ``copyOpsCorrect_proven },
  { id := "decimal-classification-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.number_class", "Decimal.is_nan", "Decimal.is_qnan", "Decimal.is_snan", "Decimal.is_finite",
              "Decimal.is_infinite", "Decimal.is_normal", "Decimal.is_subnormal", "Decimal.is_zero",
              "Decimal.__bool__", "Decimal._isnan", "Decimal._isinfinity"]
    statement := "For every context and decimal: number_class reports sNaN and NaN exactly for is_snan and is_qnan, is_nan is their union, bool(d) is not is_zero, is_finite, is_infinite and is_nan partition the values, is_normal and is_subnormal partition the finite non-zero values, and is_canonical is true."
    source := "decimal docs, is_* methods and number_class"
    status := .proven, prop := ``ClassificationCorrect, thm := some ``classificationCorrect_proven },
  { id := "decimal-comparisons-consistent", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__eq__", "Decimal.__lt__", "Decimal.__le__", "Decimal.__gt__", "Decimal.__ge__",
              "Decimal.compare", "Decimal.compare_signal", "Decimal._cmp", "Decimal._check_nans",
              "Decimal._compare_check_nans", "Decimal._fix_nan"]
    statement := "For non-NaN Decimal operands, ==, <, <=, >, >= follow _cmp and set no flag, compare and compare_signal return it as a Decimal, and it is antisymmetric. With a quiet NaN on the left and no signaling NaN, == is False with no flag, and < is False with InvalidOperation set."
    source := "decimal docs, comparisons; invariant"
    status := .proven, prop := ``ComparisonsConsistent, thm := some ``comparisonsConsistent_proven
    notes := "Decimal operands only: _convert_for_comparison (int, Rational, float, complex) is not modelled yet." },
  { id := "decimal-minmax-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.max", "Decimal.min", "Decimal.max_mag", "Decimal.min_mag"]
    statement := "For non-NaN operands, max, min, max_mag and min_mag do not depend on operand order, even for numerically equal operands, where compare_total decides; when a > b, max is _fix(a) and min is _fix(b); and a quiet NaN loses to a number."
    source := "decimal docs, max and min; General Decimal Arithmetic, 'max'"
    status := .proven, prop := ``MinMaxCorrect, thm := some ``minMaxCorrect_proven },
  { id := "decimal-raise-error-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._raise_error"]
    statement := "For every condition: an ignored signal sets no flag and raises nothing; otherwise the flag is set, and the result is the handler's unless the signal is trapped, when its exception is raised. The handlers return NaN, the quieted operand, a signed infinity, the rounding mode's overflow value, or None, per condition."
    source := "decimal docs, Signals; invariant"
    status := .proven, prop := ``RaiseErrorCorrect, thm := some ``raiseErrorCorrect_proven },
  { id := "decimal-context-methods-match-decimal", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_other", "Context.add", "Context.subtract", "Context.multiply", "Context.divide",
              "Context.divide_int", "Context.divmod", "Context.remainder", "Context.compare",
              "Context.compare_signal", "Context.max", "Context.max_mag", "Context.min", "Context.min_mag",
              "Context.logical_and", "Context.logical_or", "Context.logical_xor", "Context.next_toward",
              "Context.quantize", "Context.remainder_near", "Context.rotate", "Context.scaleb", "Context.shift",
              "Context.compare_total", "Context.compare_total_mag", "Context.copy_sign", "Context.same_quantum",
              "Context.abs", "Context.logb", "Context.logical_invert", "Context.minus", "Context.plus",
              "Context.next_minus", "Context.next_plus", "Context.normalize", "Context.to_integral_exact",
              "Context.to_integral_value", "Context.number_class", "Context.is_normal", "Context.is_subnormal",
              "Context.to_eng_string", "Context.to_sci_string", "Context.copy_abs", "Context.copy_negate",
              "Context.copy_decimal", "Context.is_finite", "Context.is_infinite", "Context.is_nan",
              "Context.is_qnan", "Context.is_signed", "Context.is_snan", "Context.is_zero", "Context.canonical",
              "Context.is_canonical", "Context.radix", "Context.fma"]
    statement := "Every Context method on one to three operands behaves as the Decimal method under that context on the operands converted by _convert_other, for Decimal and int operands; any other operand raises the conversion's TypeError, and an int past the 4300-digit limit its ValueError. canonical and is_canonical take only a Decimal."
    source := "Doc/library/decimal.rst:1162-1168: 'C.exp(x) is equivalent to x.exp(context=C). Each Context method accepts a Python integer anywhere that a Decimal instance is accepted.'"
    status := .proven, prop := ``ContextMethodsMatchDecimal, thm := some ``contextMethodsMatchDecimal_proven
    notes := "canonical and is_canonical reject an int, against the literal doc sentence, in both twins and deliberately: Lib/test/test_decimal.py:5447-5448. Not recorded as a bug. Context.exp, ln, log10, sqrt and power wait for those methods." },
  { id := "decimal-reflected-operators", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_other", "Decimal.__rsub__", "Decimal.__rtruediv__", "Decimal.__rdivmod__", "Decimal.__rmod__",
              "Decimal.__rfloordiv__"]
    statement := "a.__rop__(b) for a Decimal or int b is the operator with the operands swapped, under the same context; for anything else it is NotImplemented, with no flag set."
    source := "Python data model, reflected operators"
    status := .proven, prop := ``ReflectedOperators, thm := some ``reflectedOperators_proven },
  { id := "decimal-c-context-clears-flags", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_new", "context_init_impl"]
    statement := "For every state of DefaultContext, _decimal's Context() with no flags argument has all flags clear."
    source := "Doc/library/decimal.rst:1110-1111: 'If the flags field is not specified or is None, all flags are cleared.'"
    status := .refuted, prop := ``ContextNewClearsFlagsC, thm := some ``contextNewClearsFlagsC_refuted
    bug := some "decimal-c-context-inherits-flags"
    notes := "After DefaultContext.divide(Decimal(1), Decimal(3)), Context().flags[Inexact] is True: context_new copies the template's status word." },
  { id := "decimal-c-context-copies-capitals", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_new", "context_init_impl"]
    statement := "_decimal's Context() with no capitals argument takes capitals from DefaultContext."
    source := "Doc/library/decimal.rst:1109-1110: 'If a field is not specified or is None, the default values are copied from the DefaultContext.'"
    status := .refuted, prop := ``ContextNewCopiesCapitalsC, thm := some ``contextNewCopiesCapitalsC_refuted
    bug := some "decimal-c-context-ignores-default-capitals"
    notes := "context_new sets CtxCaps(self) = 1 after copying the template." },
  { id := "decimal-context-clears-flags-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__init__", "Context.__setattr__", "Context._set_signal_dict"]
    statement := "For every state of DefaultContext, _pydecimal's Context() with no flags argument has all flags clear."
    source := "Doc/library/decimal.rst:1110-1111"
    status := .proven, prop := ``ContextNewClearsFlagsPy, thm := some ``contextNewClearsFlagsPy_proven },
  { id := "decimal-fix-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._fix", "Context.Etiny", "Context.Etop", "Overflow.handle", "Decimal._fix_nan"]
    statement := "For every context with prec >= 1 and every flag state, _fix of a finite non-zero ±co·10^e is the exact value rounded into the context: an adjusted exponent above Emax overflows (Overflow, Inexact, Rounded, the mode's overflow value); otherwise the exponent becomes max(e + digits - prec, Emin - prec + 1), the dropped digits rounded as the mode says, a carry to 10**prec taking one more exponent, a result exponent above Emax - prec + 1 overflowing, with Underflow (inexact and subnormal), Subnormal, Inexact (non-zero digits dropped), Rounded and Clamped (zero result) in that order; a value already at or above that exponent is kept, folded down to Emax - prec + 1 under clamp=1 with Clamped, and Subnormal when below Emin. The first trapped signal raises. _pydecimal's only other outcome is the int-limit ValueError when the rounded coefficient is the kept prefix plus one with more than 4300 digits. A zero has its exponent clamped into [Etiny, Emax] ([Etiny, Etop] under clamp=1) with Clamped when that changes it; infinities are unchanged and a NaN keeps the last prec - clamp payload digits."
    source := "General Decimal Arithmetic, 'Rounding' and 'Exceptional conditions'; decimal docs, signals Clamped, Inexact, Overflow, Rounded, Subnormal, Underflow"
    status := .proven, prop := ``FixExact, thm := some ``fixExact_proven
    notes := "Unconditional: an equation for (fix c d).run fl, so an always-raising or always-returning _fix fails it. fixSpec writes Etiny and Etop out as Emin - prec + 1 and Emax - prec + 1, so it also pins Context.Etiny and Context.Etop." },
  { id := "decimal-context-setattr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__setattr__", "Context._set_integer_check", "Context._set_signal_dict"]
    statement := "Every assignment to a _pydecimal Context attribute: prec, Emin, Emax, capitals, clamp store an int (or bool) in [1, inf], [-inf, 0], [0, inf], [0, 1], [0, 1] and refuse one outside with ValueError and _set_integer_check's exact message (a bool printed as True/False), except that an int of more than 4300 digits raises the int/str-limit ValueError from the message's %s; any non-int raises TypeError('<name> must be an integer'); rounding stores one of the eight mode names and refuses any other string with TypeError('<s>: invalid rounding mode'); because `value in _rounding_modes` compares with ==, an object whose __eq__ answers true for a mode is stored (the first such mode in order), an exception from __eq__ propagates, and an object equal to none of them is refused with TypeError; any other value (an int, a bool, None, a tuple, a list, a dict, a plain object) is refused with what raise TypeError('%s: invalid rounding mode' % value) raises: the TypeError, the exception of str(value) itself (an int of more than 4300 digits, a list holding one, a __str__ that raises), or for a tuple the argument-tuple errors of %; flags and traps given a dict search each key in _signals with == in insertion order: a key whose __eq__ raises raises that exception, a key equal to no signal raises what raise KeyError('%s is not a valid signal dict' % d) raises (the KeyError, or the exception repr() of the first key or value that does not print raises), and when every key equals some signal a missing signal raises the same, otherwise the dict is stored with any non-signal key that compared equal to a signal; anything but a dict raises what raise TypeError('%s must be a signal dict' % d) raises; _ignored_flags stores its list; any other name raises AttributeError."
    source := "Lib/_pydecimal.py:4005-4053; decimal docs, Context attributes"
    status := .proven, prop := ``SetattrExact, thm := some ``setattrExact_proven
    notes := "Context().prec = -10**5000 raises 'Exceeds the limit (4300 digits) for integer string conversion...' (checked on 3.15.2), so the message conjuncts carry limitOr. For a tuple, '%s must be a signal dict' % d formats the tuple's elements as the arguments, so () and tuples of two or more elements give a format-string TypeError instead of the message (decimal-pydecimal-signal-dict-tuple-message); the rounding message does the same. Checked on 3.15.2: Context().rounding = [10**5000], Context().traps = {10**5000: 1}, Context().traps = {Clamped: 10**5000} and Context().traps = 10**5000 raise the int/str-limit ValueError; an object whose __repr__ raises in a traps dict raises that exception; Context().rounding = (10**5000, 1) raises the limit ValueError (the first element is formatted before the argument count is checked). The model stores only the signals of a list assigned to _ignored_flags; other objects are out of scope (the module only assigns lists). Checked on 3.15.2: Context().traps = {k: 1} with a hashable k whose __eq__ raises raises that exception, and a dict of the nine signals plus a k whose __eq__ returns True is accepted and stored as given. A non-str rounding object is recorded by identity (roundingObj); what arithmetic does under such a context is out of scope, as are int subclasses overriding __str__, a key whose hash equals a signal's (signals hash by identity), two non-signal keys that compare equal or raise against each other, and a dict value's __bool__ that runs Python code." },
  { id := "decimal-signal-dict-type-error-message", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._set_signal_dict", "Context.__setattr__"]
    statement := "Assigning anything but a dict to a _pydecimal Context's traps (or flags) raises TypeError('<value> must be a signal dict')."
    source := "the message Lib/_pydecimal.py:4021 writes; twin agreement (_decimal: 'argument must be a signal dict')"
    status := .refuted, prop := ``SignalDictTypeErrorMessage, thm := some ``signalDictTypeErrorMessage_refuted
    bug := some "decimal-pydecimal-signal-dict-tuple-message"
    notes := "Context().traps = (): '%s must be a signal dict' % () fails with 'not enough arguments for format string (got 0)'; a tuple of two or more elements gives 'not all arguments converted during string formatting'." },
  { id := "decimal-context-init-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__init__", "Context.__setattr__", "Context._set_integer_check", "Context._set_signal_dict"]
    statement := "For every DefaultContext (traps a signal dict, any other key it holds equal to a signal; a non-str rounding it holds equal to its stored mode), Context(prec, rounding, Emin, Emax, capitals, clamp, flags, traps, _ignored_flags) with ints, rounding modes, a list of signals for _ignored_flags, and lists or dicts for flags and traps assigns prec, rounding, Emin, Emax, capitals, clamp, _ignored_flags, traps, flags in that order, the first refused value raising: the ValueError of _set_integer_check (the int/str-limit ValueError for an int of more than 4300 digits), TypeError('<s>: invalid rounding mode'), TypeError('prec must be an integer') for a non-int prec; a list l for traps or flags becomes dict((s, int(s in l)) for s in _signals + l), whose s in l runs each element's __eq__ against each signal (the first exception propagating, a true answer setting that signal), whose k in l for an element compares each element before it with it (a signal through k's reflected __eq__, another element through x == k, either able to raise), and which hashes each element (an unhashable one's TypeError becoming 'cannot use <type> as a dict key') and compares it with each stored key of equal hash (an exception propagating, an equal one adding no key); that dict, or a dict argument, then goes through _set_signal_dict (each key searched in _signals with ==: an exception from __eq__, or KeyError('<d> is not a valid signal dict') or the exception repr() raises formatting it for a key equal to no signal or a missing signal); any other value raises TypeError at _signals + value. When every value is accepted the context holds exactly the given values, the DefaultContext's for the omitted ones (flags clear and _ignored_flags empty when omitted), and the stored dicts, other keys included."
    source := "Doc/library/decimal.rst:1104-1120 (Context constructor); Lib/_pydecimal.py:3969-4003"
    status := .proven, prop := ``ContextInitExact, thm := some ``contextInitExact_proven
    notes := "Context(prec=-10**5000) and Context(clamp=10**5000) raise the int/str-limit ValueError (checked on 3.15.2); Context(flags={1: 2}, traps={3: 4}) reports the traps dict, which is assigned first. Checked on 3.15.2: Context(traps=[[]]) raises TypeError: cannot use 'list' as a dict key (unhashable type: 'list'), Context(traps=[10**5000]) and Context(flags={10**5000: 1}) the int/str-limit ValueError, Context(traps=[R(), []]) the unhashable TypeError before R's raising __repr__ is reached; Context(traps=[k]) with a k whose __eq__ raises raises it, with a k whose __eq__ returns True traps every signal and keeps k as a key (also for flags), and Context(traps=(Clamped,)), {Clamped}, 5 and 'x' raise TypeError: can only concatenate list (not \"tuple\") to list. Checked on 3.15.2: Context(traps=[R(), R()]) with R.__eq__ raising against another R raises that exception (the second R's k in l compares the first with it), and Context(traps=[K(), K()]) with K.__eq__ always True and a constant hash keeps one K key (one extra key, nine signals trapped). Scope: element hashes differ from every signal's, and __eq__ is stateless (SigKey.other)." },
  { id := "decimal-convert-other-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_other"]
    statement := "_convert_other returns a Decimal unchanged and an int n as the exact Decimal(n) (sign n < 0, coefficient |n|, exponent 0), raising the int/str-limit ValueError exactly when |n| has more than 4300 digits; any other operand is NotImplemented, or with raiseit what raise TypeError('Unable to convert %s to Decimal' % other) raises: the TypeError when str(other) prints, its own exception when it does not (the int/str-limit ValueError for [10**5000] or Fraction(10**5000))."
    source := "Lib/_pydecimal.py:6096-6113; decimal docs: 'Each Context method accepts a Python integer anywhere that a Decimal instance is accepted'"
    status := .proven, prop := ``ConvertOtherExact, thm := some ``convertOtherExact_proven
    notes := "With decimal-context-methods-match-decimal (each Context method is the Decimal method on the converted operands, the first failing conversion raising), this fixes what every Context method does with an int operand. Checked on 3.15.2: Context().plus([10**5000]), Context().plus(Fraction(10**5000)) and Context().add(1, [10**5000]) (the wrapper's own '% b', :4248) raise the int/str-limit ValueError." },
  { id := "decimal-convert-other-type-error-message", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_other"]
    statement := "_convert_other(x, raiseit=True) raises TypeError('Unable to convert <x> to Decimal') for every operand that is not a Decimal or an int."
    source := "the message Lib/_pydecimal.py:6112 writes; twin agreement (_decimal: 'conversion from <type> to Decimal is not supported')"
    status := .refuted, prop := ``ConvertOtherTypeErrorMessage, thm := some ``convertOtherTypeErrorMessage_refuted
    bug := some "decimal-pydecimal-signal-dict-tuple-message"
    notes := "Context().plus(()): '... %s ...' % () takes the empty tuple as the argument tuple and fails with 'not enough arguments for format string (got 0)'. Context.add and the other arithmetic wrappers format their second operand the same way (:4248)." },
  { id := "decimal-unary-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__pos__", "Decimal.__neg__", "Decimal.__abs__", "Decimal._fix", "Decimal._check_nans"]
    statement := "For every context with prec >= 1: +x, -x and abs(x) of a finite non-zero x are x, -x and |x| rounded into the context by _fix (decimal-fix-exact); of a zero, the zero _fix makes of +0 (of -0 for +(-0) and -(+0) under ROUND_FLOOR), abs giving +0 always; of an infinity, the same, the negated and the positive infinity; of a quiet NaN, the NaN quieted with its own sign (no negation), and a signaling NaN signals InvalidOperation."
    source := "decimal docs, Context.plus/minus/abs ('the result is rounded to the context'); General Decimal Arithmetic, 'plus', 'minus', 'abs'"
    status := .proven, prop := ``UnaryExact, thm := some ``unaryExact_proven },
  { id := "decimal-mul-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "_WorkRep.__init__", "Decimal._fix", "Context.Etiny", "Context.Etop"]
    statement := "For every context with prec >= 1: the product of two finite non-zero decimals is the exact product rounded into the context by _fix (overflow and the subnormal range included, decimal-fix-exact), and the only other outcome is the int/str-limit ValueError, raised exactly when a coefficient or the product has more than 4300 digits and neither coefficient is 1; a zero operand gives the zero _fix makes of ±0·10^(ea+eb); an infinity times a non-zero finite value or an infinity is the infinity of the product's sign, times a zero InvalidOperation."
    source := "General Decimal Arithmetic, 'multiply'; decimal docs, Context.multiply"
    status := .proven, prop := ``MulExact, thm := some ``mulExact_proven
    notes := "Unconditional equation for (mul c a b).run fl; supersedes the conditional decimal-mul-correctly-rounded, and decides the open decimal-mul-overflow-correct and decimal-mul-subnormal-correct through fixSpec (those statements are left as they were)." },
  { id := "decimal-same-quantum-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.same_quantum"]
    statement := "same_quantum of two finite values is True exactly when their exponents are equal; with a special operand it is True exactly when both are NaNs or both are infinities."
    source := "decimal docs, same_quantum: 'Test whether self and other have the same exponent or whether both are NaN'; General Decimal Arithmetic, 'samequantum'"
    status := .proven, prop := ``SameQuantumExact, thm := some ``sameQuantumExact_proven },
  { id := "decimal-logb-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.logb", "Decimal.adjusted"]
    statement := "For every context with prec >= 1, logb of a finite non-zero value is its adjusted exponent A = e + digits - 1 as a Decimal rounded into the context by _fix when |A| has at most 4300 digits, and otherwise the int/str-limit ValueError of Decimal(A)'s str(abs(A)); logb(0) signals DivisionByZero and returns -Infinity; logb(±Infinity) is Infinity; a NaN goes through _check_nans."
    source := "decimal docs, logb: 'the adjusted exponent of the operand ... If the operand is a zero then Decimal('-Infinity') is returned and the DivisionByZero flag is raised. If the operand is an infinity then Decimal('Infinity') is returned'"
    status := .proven, prop := ``LogbExact, thm := some ``logbExact_proven
    notes := "Decimal((0, (1,), 10**4300)).logb() raises 'Exceeds the limit (4300 digits) for integer string conversion...' and Decimal((0, (1,), 10**4299)).logb() returns 1.000000000000000000000000000E+4299 (checked on 3.15.2). The model makes the result with pyFromInt, the mirror of Decimal(int)." },
  { id := "decimal-scaleb-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.scaleb"]
    statement := "For every context with prec >= 1, scaleb(±co·10^e, n) for an integral n (exponent 0, at most 4300 digits) with |n| <= 2·(Emax + prec) is ±co·10^(e+n) rounded into the context by _fix; an n outside that range, a non-integral n (non-zero exponent or infinity) signals InvalidOperation; an infinite first operand is returned unchanged; NaNs go through _check_nans."
    source := "decimal docs, scaleb: 'Return the first operand with exponent adjusted by the second'; General Decimal Arithmetic, 'scaleb'"
    status := .proven, prop := ``ScalebExact, thm := some ``scalebExact_proven },
  { id := "decimal-fma-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.fma", "Context.fma", "_convert_other"]
    statement := "Context.fma converts a, b and t in order, the first failing conversion raising; for finite a and b, fma is __add__ of the exact, unrounded product ±(ca·cb)·10^(ea+eb) and t, except for the int/str-limit ValueError: int(a._int), then int(b._int), of more than 4300 digits raises 'Exceeds the limit (4300 digits) for integer string conversion: value has <n> digits; ...', and str() of a product of more than 4300 digits 'Exceeds the limit (4300 digits) for integer string conversion; ...'; a signaling NaN a, else b, signals InvalidOperation and is returned quieted; an infinity times zero is InvalidOperation; an infinity times a non-zero finite value adds the signed infinity to t."
    source := "Decimal.fma docstring: 'Returns self*other+third with no rounding of the intermediate product self*other'"
    status := .proven, prop := ``FmaExact, thm := some ``fmaExact_proven
    notes := "The single final rounding is __add__'s, which decimal-add-exact states for every operand pair: for finite a, b, t with a non-zero product the result is the exact a*b + t rounded once by _fix." },
  { id := "decimal-context-predicates-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.is_signed", "Context.canonical", "Context.is_canonical", "_convert_other"]
    statement := "Context.is_signed(a) is the sign bit of a Decimal (True for -0) and n < 0 for an int within the int/str limit; Context.canonical and is_canonical return the Decimal itself and True for a Decimal and raise TypeError for every other operand, ints included."
    source := "decimal docs, Context.is_signed, canonical, is_canonical"
    status := .proven, prop := ``ContextPredicatesExact, thm := some ``contextPredicatesExact_proven },
  { id := "decimal-pow10a-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_is_less_than_pow10a", "_tento"]
    statement := "For every math.log10 that is accurate to 19 ulps (on ints q >= 10 with fewer than 2**40 digits: a finite double in [1, 2**40) whose 19-ulp interval meets [len(str(q)) - 1, len(str(q)))), _is_less_than_pow10a(q, a) returns len(str(q)) <= a for every a and every such q: both assertions hold, z - 20 ulp is exact, z + 20 ulp rounds within the band, and the exact _tento(inthi) = 10**inthi comparison settles a band that straddles an integer."
    source := "the helper's docstring: 'Check that len(str(q)) <= a without computing str(q)' (Lib/_pydecimal.py:504-517)"
    status := .proven, prop := ``Pow10aExact, thm := some ``pow10aExact_proven
    notes := "math.log10 is a parameter of the model (it is libm's). Unlike _is_less_than_pow10a_use_str (decimal-pydecimal-pow10-float-misfire), the margin here is wide: CPython's log10 of an int is within about one ulp (libm log10 of the correctly rounded double, or fma(log10(2), e, log10(x)) past 2**1024, whose constant's error contributes under 0.1 ulp), and the largest error measured on 3.15.2 over 2824 ints up to 2**1000000 bits is 0.56 ulp, against the 19 the proof allows. No misfire, so no bug record. The digit bound excludes only ints of more than 10**12 digits." },
  { id := "decimal-remainder-near-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.remainder_near", "_is_less_than_pow10a", "_tento", "_WorkRep.__init__"]
    statement := "For every context with prec >= 1 and every accurate math.log10: for finite non-zero operands within the int/str limit whose adjusted exponents differ by -1 to prec, remainder_near(a, b) is InvalidOperation (DivisionImpossible) exactly when the integer n nearest a/b (ties to even) has more than prec digits, and otherwise r = a - n·b at exponent min(ea, eb), with the sign of a flipped when r < 0, rounded into the context by _fix, where |r| <= |b|/2 (and n is even when |r| = |b|/2); the int/str-limit ValueError of str(r) is the only other outcome. A zero b or an infinite a is InvalidOperation, an infinite b gives a through _fix."
    source := "decimal docs, remainder_near: 'Return the remainder from dividing self by other ... the nearest integer to the exact value of self / other, and if two integers are equally near then the even one is chosen'; General Decimal Arithmetic, 'remainder-near'"
    status := .proven, prop := ``RemainderNearExact, thm := some ``remainderNearExact_proven
    notes := "The model's remainderNear (and Context.remainder_near) runs with log10Stand, which log10Stand_accurate proves accurate, so the statement covers it. The quotient is assumed to have fewer than 2**40 digits." },
  { id := "decimal-to-integral-exact-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.to_integral_exact", "Decimal._rescale", "Decimal._cmp", "Context._raise_error"]
    statement := "For every context and rounding argument: to_integral_exact returns a finite value with exponent >= 0 unchanged, turns a zero with a negative exponent into the zero of its sign at exponent 0, and rounds a non-zero value with a negative exponent to the integer the mode prescribes at exponent 0, signalling Inexact (only when non-zero digits were dropped) and then Rounded, the first trapped one raising; the int/str-limit ValueError is raised exactly when the rounded integer is the truncated one plus one with more than 4300 digits; an infinity is returned unchanged and a NaN goes through _check_nans."
    source := "decimal docs: 'Round to the nearest integer, signaling Inexact or Rounded as appropriate if rounding occurs' (Doc/library/decimal.rst:921-922)"
    status := .proven, prop := ``ToIntegralExactExact, thm := some ``toIntegralExactExact_proven
    notes := "Unconditional; supersedes decimal-to-integral-exact-correct (which holds only when it returns). Rounded is raised even when the dropped digits are zeros (:2759), as in libmpdec." },
  { id := "decimal-normalize-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.normalize", "Decimal._fix", "Decimal._check_nans"]
    statement := "For every context and every operand that is not a NaN, normalize first rounds it with _fix (decimal-fix-exact), raising what _fix raises; a zero result becomes the zero of its sign at exponent 0; a non-zero ±co·10^e loses as many trailing zeros as divide co, but none past the exponent Emax (Etop under clamp=1); an infinity is returned. NaNs go through _check_nans."
    source := "decimal docs, normalize: 'Normalize the number by stripping the rightmost trailing zeros and converting any result equal to Decimal('0') to Decimal('0e0')'"
    status := .proven, prop := ``NormalizeExact, thm := some ``normalizeExact_proven
    notes := "The count k of stripped zeros is pinned by its three properties (10**k divides co; the exponent limit is reached or 10**(k+1) does not divide co; k = 0 or e + k <= the limit). Supersedes the open decimal-normalize-correct." },
  { id := "decimal-c-context-clean-template", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_new", "context_init_impl"]
    statement := "For a template whose flags are clear and whose capitals is 1, the state DefaultContext starts in, _decimal's Context() equals the template in every field."
    source := "narrowed version of decimal-c-context-clears-flags and decimal-c-context-copies-capitals"
    status := .proven, prop := ``ContextNewCleanTemplate, thm := some ``contextNewCleanTemplate_proven },
  { id := "decimal-context-attr-twins", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__setattr__", "Context._set_integer_check", "context_setattr", "context_setprec",
              "context_setemin", "context_setemax", "context_setcapitals", "context_setclamp"]
    statement := "An integer prec, Emin, Emax, capitals or clamp in its documented range is stored by both twins, and one outside it (within ssize_t) is refused by both with ValueError."
    source := "twin agreement; decimal docs, Context attributes"
    status := .proven, prop := ``ContextAttrTwins, thm := some ``contextAttrTwins_proven
    notes := "prec above MAX_PREC and Emin, Emax beyond their limits are outside the documented ranges; _pydecimal does not enforce those limits." },
  { id := "decimal-c-signaldict-eq-items", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_richcompare"]
    statement := "Two SignalDicts with the same items compare equal."
    source := "Mapping contract, Lib/_collections_abc.py:822; SignalDict is a MutableMapping, _decimal.c:7796-7797; twin agreement"
    status := .refuted, prop := ``SignalDictEqualityByItems, thm := some ``signalDictEqualityByItems_refuted
    bug := some "decimal-c-signaldict-eq-raw-bits"
    notes := "After ctx.divide(0, 0) in one context and ctx.create_decimal('xyz') in another, both show InvalidOperation, but the status words differ in which condition bit is set." },
  { id := "decimal-c-signaldict-eq-copy", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_richcompare", "dict_as_flags", "flags_as_dict"]
    statement := "ctx.flags == ctx.flags.copy(), for every status word."
    source := "Mapping contract, Lib/_collections_abc.py:822; twin agreement"
    status := .refuted, prop := ``SignalDictEqualsCopy, thm := some ``signalDictEqualsCopy_refuted
    bug := some "decimal-c-signaldict-eq-raw-bits"
    notes := "dict_as_flags turns InvalidOperation: True into all seven bits of MPD_IEEE_Invalid_operation; an operation sets one." },
  { id := "decimal-c-signaldict-eq-canonical", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_richcompare"]
    statement := "Status words in which the bits of InvalidOperation are all set or all clear, as assignment and dict conversion leave them, compare equal when their items are equal."
    source := "narrowed version of decimal-c-signaldict-eq-items"
    status := .proven, prop := ``SignalDictEqualityCanonical, thm := some ``signalDictEqualityCanonical_proven },
  { id := "decimal-c-signaldict-set-get", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_getitem", "signaldict_setitem"]
    statement := "ctx.flags[s] = v then ctx.flags[s] gives v, whichever bits were set before, and no other signal changes."
    source := "Mapping contract; invariant"
    status := .proven, prop := ``SignalDictSetGet, thm := some ``signalDictSetGet_proven },
  { id := "decimal-divide-verdict", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._divide", "Decimal._rescale", "_WorkRep.__init__", "_is_less_than_pow10a_use_str"]
    statement := "For finite non-zero operands, a returning _divide gives the exact integer quotient and remainder of the operands scaled to their lower exponent, when the operand gap is small or _is_less_than_pow10a_use_str says the quotient fits, and otherwise InvalidOperation."
    source := "Doc/library/decimal.rst:441: 'the usual identity x == (x // y) * y + x % y'; _pydecimal.py:1452-1459"
    status := .proven, prop := ``DivideVerdict, thm := some ``divideVerdict_proven
    notes := "The conclusion names the decision instead of q < 10**prec, because 3.15 replaced that comparison with float tests; decimal-divide-correct keeps the stronger statement, open." },
  { id := "decimal-pow10-band-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_is_less_than_pow10a_use_str"]
    statement := "In the band the two float tests leave open, _is_less_than_pow10a_use_str(q, a) is q < 10**a, for every q and a >= 1."
    source := "Docstring of _is_less_than_pow10a_use_str, _pydecimal.py:471-476"
    status := .proven, prop := ``Pow10BandExact, thm := some ``pow10BandExact_proven },
  { id := "decimal-divide-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._divide", "_WorkRep.__init__", "_is_less_than_pow10a_use_str"]
    statement := "For finite non-zero operands, a returning _divide gives the integer quotient and remainder of the operands scaled to their lower exponent, the quotient at exponent 0 with the sign of the product and the remainder at min(ea, eb) with the sign of the dividend, or NaN for both with InvalidOperation exactly when the quotient has more than prec digits."
    source := "Doc/library/decimal.rst:441: 'the usual identity x == (x // y) * y + x % y'; General Decimal Arithmetic, 'divide-integer' and 'remainder'; DivisionImpossible docstring, _pydecimal.py:190-196"
    status := .refuted, prop := ``DivideCorrect, thm := some ``divideCorrect_refuted
    bug := some "decimal-pydecimal-pow10-float-misfire"
    notes := "Decimal('1E+355861594')._divide(Decimal('1.000000001')) at prec 355861594, traps off: the quotient 10**355861603 // 1000000001 has 355861594 digits (proven with 128-bit interval arithmetic, Pow10Refute.lean), but _is_less_than_pow10a_use_str's float test calls it too large, so the result is NaN with InvalidOperation. Proven on 3.14.7, where the test was q < 10**prec." },
  { id := "decimal-truediv-specials", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__truediv__", "DivisionByZero.handle"]
    statement := "x/0 is a signed infinity with DivisionByZero, 0/0 and inf/inf are NaN with InvalidOperation, inf/x is a signed infinity with no flag, and x/inf is a signed zero at Etiny with Clamped."
    source := "General Decimal Arithmetic, 'divide'"
    status := .proven, prop := ``TruedivSpecials, thm := some ``truedivSpecials_proven },
  { id := "decimal-truediv-core", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__truediv__", "_WorkRep.__init__"]
    statement := "For finite non-zero operands, __truediv__'s integer division gives q, e with: either q*10^e is the exact quotient, at the ideal exponent unless trailing digits prevent it, or q has more than prec digits, its last digit is not 0 or 5, and the exact quotient lies strictly between q0 and q0+1 for q0 equal to q or q-1."
    source := "General Decimal Arithmetic, 'divide'; the comment at _pydecimal.py:1415"
    status := .proven, prop := ``TruedivCoreCorrect, thm := some ``truedivCoreCorrect_proven
    notes := "This is the integer core; decimal-truediv-exact states the whole operator, the sticky-digit argument included." },
  { id := "decimal-divmod-consistent", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__divmod__", "Decimal.__mod__", "Decimal.__floordiv__", "Decimal._divide", "Decimal._fix"]
    statement := "For finite operands with a non-zero divisor, //, % and divmod run the same _divide, so divmod(x, y) is (x // y, x % y), with _fix applied to the remainder alone."
    source := "Doc/reference/datamodel.rst:3418: __divmod__ 'should be the equivalent to using __floordiv__() and __mod__()'"
    status := .proven, prop := ``DivmodConsistent, thm := some ``divmodConsistent_proven },
  { id := "decimal-floordiv-twins-agree", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__floordiv__", "Decimal._divide"]
    statement := "// gives the same result and flags in both twins, for every context and operands."
    source := "twin agreement; Doc/library/decimal.rst:1738 on Overflow"
    status := .refuted, prop := ``FloordivTwinsAgree, thm := some ``floordivTwinsAgree_refuted
    bug := some "decimal-pydecimal-floordiv-no-finalize"
    notes := "Context(prec=28, Emax=10, Emin=-10, traps=[]).divide_int(Decimal(10)**20, 1): _pydecimal returns the quotient unfixed, _decimal gives Infinity with Overflow." },
  { id := "decimal-floordiv-twins-in-range", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__floordiv__", "Decimal._divide"]
    statement := "In a context with Emin <= 0 and Emax >= prec - 1, a returning // gives the same value and flags in both twins, for finite operands with a non-zero divisor."
    source := "narrowed version of decimal-floordiv-twins-agree"
    status := .open, prop := ``FloordivTwinsAgreeInRange
    notes := "Missing: joining DivideCorrect to mpdDivmodFin and cOp. fix_int, the main lemma, is proven." },
  { id := "decimal-tuple-twins-agree", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__new__", "dectuple_as_str", "PyDecType_FromCStringExact", "Decimal.__str__", "dec_str"]
    statement := "For every tuple (sign, digits, exp) with |exp| <= 10**17 and at most 10**17 digits, if _pydecimal.Decimal(t) succeeds then _decimal.Decimal(t) succeeds and str() of both agree."
    source := "twin agreement; Decimal docs: 'three components, a sign ..., a tuple of digits, and an integer exponent' (Doc/library/decimal.rst:387-389)"
    status := .refuted, prop := ``TupleTwinsAgree, thm := some ``tupleTwinsAgree_refuted
    bug := some "decimal-pydecimal-tuple-bool-digits"
    notes := "Decimal((0, (True,), 0)) is Decimal('True') in _pydecimal (the bool passes isinstance(digit, int) and is joined with str()) and Decimal('1') in _decimal. Also Decimal((0, None, 'F')): _pydecimal ignores the coefficient of an infinity, _decimal requires a tuple of digits." },
  { id := "decimal-tuple-twins-agree-int-digits", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__new__", "dectuple_as_str", "PyDecType_FromCStringExact", "Decimal.__str__", "dec_str"]
    statement := "For every tuple whose coefficient is a tuple of ints in 0..9, with |exp| <= 10**17 and at most 10**17 digits, if _pydecimal.Decimal(t) succeeds then _decimal.Decimal(t) succeeds and str() of both agree (leading zeros, NaN payloads, any sign or exponent value)."
    source := "twin agreement (narrowed version of decimal-tuple-twins-agree)"
    status := .proven, prop := ``TupleTwinsAgreeDigits, thm := some ``tupleTwinsAgreeDigits_proven
    notes := "The excluded cases are bool digits and out-of-range digits under 'F', both recorded by the refuted entry." },
  { id := "decimal-format-c-accepts-only-py", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "For every format spec not ending in the C-only deprecated type 'N', if format(_decimal.Decimal(x), spec) accepts the spec, so does _pydecimal."
    source := "twin agreement; format spec mini-language (int, str and Fraction reject these specs; float rejects all but a single trailing NUL)"
    status := .refuted, prop := ``FormatCAcceptsOnlyPy, thm := some ``formatCAcceptsOnlyPy_refuted
    bug := some "decimal-c-format-spec-nul"
    notes := "format(Decimal('1234.5'), '10\\x00xyz') == '    1234.5': _decimal_Decimal___format___impl passes the UTF-8 buffer to libmpdec as a C string, which ends at the embedded NUL." },
  { id := "decimal-format-no-encode-error", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "format(_decimal.Decimal(x), spec) never raises UnicodeEncodeError."
    source := "invariant; twin agreement (_pydecimal, float, int and Fraction accept a lone surrogate fill)"
    status := .refuted, prop := ``FormatNoEncodeError, thm := some ``formatNoEncodeError_refuted
    bug := some "decimal-c-format-surrogate-fill"
    notes := "format(Decimal('1.5'), '\\ud800<5'): PyUnicode_AsUTF8AndSize fails on the surrogate before any parsing." },
  { id := "decimal-rounding-modes-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._rescale", "Decimal._round_down", "Decimal._round_up", "Decimal._round_half_up",
              "Decimal._round_half_down", "Decimal._round_half_even", "Decimal._round_ceiling",
              "Decimal._round_floor", "Decimal._round_05up"]
    statement := "For all 8 rounding modes, every finite non-zero value and every larger target exponent, _rescale returns the coefficient the mode prescribes (roundSpec: truncate / away from zero / toward ±inf / nearest with ties up, down, even / 05up), and raises the int-limit ValueError exactly when that coefficient is the truncated prefix plus one and has more than 4300 digits (a 5000-digit coefficient that is only truncated rounds without error); to a smaller or equal exponent it pads with zeros, and a zero coefficient just takes the new exponent."
    source := "decimal docs, 'Rounding modes'; General Decimal Arithmetic, 'Rounding'"
    status := .proven, prop := ``RoundingModesCorrect, thm := some ``roundingModesCorrect_proven
    notes := "Covers the digits-below-zero substitution (_pydecimal.py:2700-2702). The ValueError branch is decimal-pydecimal-int-max-str-digits." },
  { id := "decimal-to-integral-value-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.to_integral_value", "Decimal._rescale"]
    statement := "For every context, rounding argument and value, to_integral_value returns a finite value unchanged if its exponent is >= 0, and otherwise the correctly rounded integer at exponent 0 without setting any flag (a zero gives the signed zero); it raises the int-limit ValueError exactly when that integer is the truncated one plus one with more than 4300 digits; an infinity is returned unchanged, a quiet NaN quieted, and a signaling NaN signals InvalidOperation."
    source := "to_integral_value docstring ('without raising inexact, rounded'), decimal docs"
    status := .proven, prop := ``ToIntegralValueCorrect, thm := some ``toIntegralValueCorrect_proven },
  { id := "decimal-quantize-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.quantize", "Decimal._rescale", "Decimal._fix", "Decimal.__round__", "Decimal._cmp",
              "Decimal.adjusted", "Context.Etiny", "Context.Etop", "Context._raise_error"]
    statement := "For every context with prec >= 1, rounding mode and finite operands, when quantize returns: if the correctly rounded (or zero-padded) coefficient q' at the target exponent fits (target in [Etiny, Emax], q' has at most prec digits, its adjusted exponent is at most Emax), the result is q' at that exponent (folded down to Etop under clamp, same value) and Inexact is set exactly when non-zero digits were dropped; otherwise the result is NaN with InvalidOperation set."
    source := "decimal docs, quantize: 'Return a value equal to the first operand after rounding and having the exponent of the second operand'; 'if the length of the coefficient after the quantize operation would be greater than precision, then an InvalidOperation is signaled'"
    status := .proven, prop := ``QuantizeCorrect, thm := some ``quantizeCorrect_proven
    notes := "round(d, n) is quantize(Decimal((0, (1,), -n))) by definition (_pydecimal.py:1934-1935, _decimal.c _decimal_Decimal___round___impl, formerly PyDec_Round), so this covers it for |n| < 2**63. Beyond that _decimal raises OverflowError and _pydecimal does not: a discrepancy deccheck.py already lists (SkipHandler.__round__), not recorded as a bug here. Conditional on returning: a trapped signal or the int-limit ValueError raises instead. Under clamp=1 the result's exponent can be below the operand's (the fold-down keeps the value), so the docs' 'the quantized exponent is always equal to that of the right-hand operand' holds only for clamp=0, in both twins." },
  { id := "decimal-mul-correctly-rounded", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "Decimal._fix", "_WorkRep.__init__", "Context.Etiny", "Context.Etop", "Context._raise_error"]
    statement := "For every context with prec >= 1, all 8 rounding modes and all finite non-zero operands, when * returns a value in the normal range (no subnormal result, no overflow after rounding), that value is the exact product correctly rounded to prec digits, including the carry from 99...9 to 100...0 (folded down under clamp when nothing was rounded), Inexact is set exactly when non-zero digits were dropped, and Rounded exactly when any digits were dropped."
    source := "General Decimal Arithmetic, 'multiply' and 'Rounding'; decimal docs, signals Inexact and Rounded"
    status := .proven, prop := ``MulCorrect, thm := some ``mulCorrect_proven
    notes := "The subnormal and overflow ranges of _fix are hypotheses here; they are stated by decimal-mul-subnormal-correct and decimal-mul-overflow-correct, and + and - by decimal-add-correct and decimal-sub-correct, all open. Conditional on returning: a trapped signal or the int-limit ValueError raises instead." },
  { id := "decimal-to-integral-exact-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.to_integral_exact", "Decimal._rescale", "Decimal._cmp", "Context._raise_error"]
    statement := "For every context, rounding argument and finite non-zero value with exponent < 0, when to_integral_exact returns, the result is the correctly rounded integer at exponent 0, Rounded is set, and Inexact is set exactly when non-zero digits were dropped."
    source := "decimal docs: 'signaling Inexact or Rounded as appropriate if rounding occurs' (Doc/library/decimal.rst:921-922)"
    status := .proven, prop := ``ToIntegralExactCorrect, thm := some ``toIntegralExactCorrect_proven },
  { id := "decimal-int-conversions-c", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_as_long", "_decimal_Decimal___round___impl", "_decimal_Decimal___floor___impl",
      "_decimal_Decimal___ceil___impl", "_decimal_Decimal___trunc___impl"]
    statement := "For every finite decimal and rounding mode, _decimal's int()/math.floor/math.ceil/round() return the signed integer whose magnitude the mode prescribes (exact for exponents >= 0)."
    source := "__floor__/__ceil__/__round__/__int__ docs"
    status := .proven, prop := ``IntConversionsC, thm := some ``intConversionsC_proven },
  { id := "decimal-int-conversions-py-or-limit", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__floor__", "Decimal.__ceil__", "Decimal.__round__", "Decimal.__int__", "Decimal._rescale"]
    statement := "For every finite decimal and rounding mode, _pydecimal's int(), math.floor, math.ceil and round() return the same int as _decimal's when that int has at most 4300 digits, and raise the int-limit ValueError exactly when it has more (math.floor(Decimal((0, (1,)*5000, -4999))) is 1); a NaN raises ValueError('cannot round a NaN') and an infinity OverflowError('cannot round an infinity'); round(d, n) with a non-int n raises TypeError, and with an int n is quantize(Decimal((0, (1,), -n)))."
    source := "twin agreement (narrowed version of decimal-int-conversions-py)"
    status := .proven, prop := ``IntConversionsPyOrLimit, thm := some ``intConversionsPyOrLimit_proven },
  { id := "decimal-hash-consistent-c", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_dec_hash", "dec_from_long"]
    statement := "For every finite Decimal d, hash(d) == hash(Fraction(*d.as_integer_ratio())), and for every int n, hash(Decimal(n)) == hash(n), in _decimal."
    source := "Built-in Types, 'Hashing of numeric types': x == y implies hash(x) == hash(y)"
    status := .proven, prop := ``HashConsistentC, thm := some ``hashConsistentC_proven
    notes := "Reuses PyLean.Fractions.hashMatchesDecimal_proven / hashMatchesInt_proven. The C constant inv10_p equals pow(10, P-2, P) (tenInv_eq)." },
  { id := "decimal-ratio-correct-c", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_as_integer_ratio_impl"]
    statement := "For every finite Decimal, as_integer_ratio() returns (n, d) with d > 0, n and d coprime, and n/d exactly the value."
    source := "as_integer_ratio docstring, _pydecimal.py:1021-1033"
    status := .proven, prop := ``RatioCorrectC, thm := some ``ratioCorrectC_proven },
  { id := "decimal-pow10-correct", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_is_less_than_pow10a_use_str"]
    statement := "For every q and a >= 1, if _is_less_than_pow10a_use_str(q, a) returns, its first item is q < 10**a."
    source := "Docstring of _is_less_than_pow10a_use_str, _pydecimal.py:471-476, and the claims in its comments (:479-492)"
    status := .refuted, prop := ``Pow10Correct, thm := some ``pow10Correct_refuted
    bug := some "decimal-pydecimal-pow10-float-misfire"
    notes := "q = 10**355861603 // 1000000001, a = 355861594: q has bit length 1182146628 and 355861594 digits, and the double 1 + a*_LOG_10_BASE_2_HI is exactly 1182146628.0, so the helper returns (False, None). The smallest such a below 4*10**9; the _LOG_10_BASE_2_LO test never misfires in that range. The band where str(q) decides is decimal-pow10-band-exact." },
  { id := "decimal-cmp-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._cmp", "Decimal._isinfinity", "Decimal.__bool__"]
    statement := "For all decimals that are not NaNs, _cmp is the exact numeric order: finite values compared at the lower exponent as integers, -Infinity below and Infinity above every finite value, +0 equal to -0."
    source := "_cmp docstring, _pydecimal.py:863-866: 'Returns -1 if self < other, 0 if self == other and 1 if self > other'"
    status := .proven, prop := ``CmpExact, thm := some ``cmpExact_proven },
  { id := "decimal-check-nans-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._check_nans", "Decimal._isnan", "Decimal._fix_nan", "InvalidOperation.handle", "Context._raise_error"]
    statement := "_check_nans: a signaling NaN on either side signals InvalidOperation (raising if trapped) and returns that operand quiet with its payload cut to prec - clamp digits, the left one first; otherwise a quiet NaN is returned so, the left one first, with no flag; with no NaN it returns 0. The same for the one-operand form."
    source := "_check_nans docstring, _pydecimal.py:791-798; InvalidOperation docstring (:136-157)"
    status := .proven, prop := ``CheckNansExact, thm := some ``checkNansExact_proven },
  { id := "decimal-compare-check-nans-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._compare_check_nans", "Decimal.is_snan", "Decimal.is_qnan", "Decimal._fix_nan",
              "InvalidOperation.handle", "Context._raise_error"]
    statement := "_compare_check_nans signals InvalidOperation for any NaN operand and returns the signaling one before a quiet one, the left before the right, quieted; with no NaN it returns 0 and sets nothing."
    source := "_compare_check_nans docstring, _pydecimal.py:823-831: 'Signaling NaNs take precedence over quiet NaNs.'"
    status := .proven, prop := ``CompareCheckNansExact, thm := some ``compareCheckNansExact_proven },
  { id := "decimal-comparisons-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__eq__", "Decimal.__lt__", "Decimal.__le__", "Decimal.__gt__", "Decimal.__ge__",
              "Decimal.compare", "Decimal.compare_signal", "Decimal._cmp", "Decimal._check_nans",
              "Decimal._compare_check_nans", "_convert_for_comparison"]
    statement := "For two Decimals: without NaNs, ==, <, <=, >, >= are the exact numeric order with no flag, and compare and compare_signal return Decimal(-1/0/1) of it; with a NaN, == is False and signals InvalidOperation only for a signaling NaN, the orderings and compare_signal signal InvalidOperation for every NaN and the orderings are False, and compare and compare_signal return the NaN chosen sNaN-first, left-first."
    source := "Comment at _pydecimal.py:909-924 on rich comparisons and NaNs; compare docstring (:971-977); decimal docs, compare_signal"
    status := .proven, prop := ``ComparisonsExact, thm := some ``comparisonsExact_proven
    notes := "Operators are called as a == b (context=None), so the context read is getcontext()." },
  { id := "decimal-convert-comparisons", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_for_comparison", "Decimal.__eq__", "Decimal.__lt__", "Decimal.__le__", "Decimal.__gt__",
              "Decimal.__ge__"]
    statement := "Against an int or Fraction n/d, a comparison is that of self*d with Decimal(n) (for a finite self the exact order of the value and n/d), raising ValueError exactly past the 4300-digit limits; against a float, that with Decimal.from_float(f) after FloatOperation, which == only flags and the orderings signal; a complex with zero imaginary part compares under == as its real part; any other complex or object gives NotImplemented with no flag."
    source := "_convert_for_comparison docstring and comments, _pydecimal.py:6116-6140; decimal docs, FloatOperation"
    status := .proven, prop := ``ConvertComparisonsCorrect, thm := some ``convertComparisonsCorrect_proven
    notes := "The float path is stated through fromFloat, whose exactness is decimal-from-float-exact (proven)." },
  { id := "decimal-minmax-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.max", "Decimal.min", "Decimal.max_mag", "Decimal.min_mag"]
    statement := "max, min, max_mag and min_mag of two numbers return _fix of the operand the exact order picks (of the magnitudes for the _mag forms), ties broken by compare_total; a quiet NaN against a number gives _fix of the number; a signaling NaN or two quiet NaNs give _check_nans's result."
    source := "max/min docstrings and comments, _pydecimal.py:2880-2954, :3515-3573; General Decimal Arithmetic, 'max', 'min'"
    status := .proven, prop := ``MinMaxExact, thm := some ``minMaxExact_proven },
  { id := "decimal-compare-total-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.compare_total", "Decimal.compare_total_mag"]
    statement := "compare_total is antisymmetric and 0 only for identical representations; for numbers of different value it is the numeric order; equal values put the negative sign first, and then the lower exponent first when positive and last when negative; a positive NaN is above every number and a negative one below, sNaN below qNaN for positive NaNs and above for negative, NaNs of one kind by payload; operands of opposite signs (NaNs included) put the negative one first. compare_total_mag is that order of the magnitudes: different magnitudes by value, equal magnitudes by exponent (Decimal('1.0').compare_total_mag(Decimal('-1')) is -1, 1 against -1 is 0), every NaN above every number, sNaN below qNaN and NaNs of one kind by payload whatever their signs."
    source := "Doc/library/decimal.rst:518-545 (Decimal('12.0').compare_total(Decimal('12')) == Decimal('-1')); General Decimal Arithmetic, 'compare-total'"
    status := .proven, prop := ``CompareTotalExact, thm := some ``compareTotalExact_proven },
  { id := "decimal-classification-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.number_class", "Decimal.is_normal", "Decimal.is_subnormal", "Decimal.is_zero",
              "Decimal.__bool__", "Decimal._isinfinity", "Decimal.is_snan", "Decimal.is_qnan"]
    statement := "number_class returns each of the ten documented classes by sign, kind, zero coefficient and adjusted() < Emin; is_normal and is_subnormal test that threshold for non-zero finite values and are False otherwise; is_zero and bool test the coefficient (specials are nonzero); _isinfinity is +1/-1 by sign and 0 otherwise."
    source := "number_class docstring (_pydecimal.py:3668-3681); is_normal, is_subnormal, is_zero docstrings; __bool__ docstring (:856-859)"
    status := .proven, prop := ``ClassificationExact, thm := some ``classificationExact_proven },
  { id := "decimal-copy-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.copy_abs", "Decimal.copy_negate", "Decimal.copy_sign"]
    statement := "copy_negate flips the sign and keeps coefficient, exponent, NaN kind and payload: an involution reversing the numeric order; copy_abs is copy_negate on a negative operand and the operand otherwise, and copy_sign(copy_abs(a), a) rebuilds a."
    source := "decimal docs, copy_abs ('Return the absolute value of the argument'), copy_negate ('Return the negation of the argument')"
    status := .proven, prop := ``CopyExact, thm := some ``copyExact_proven },
  { id := "decimal-overflow-handle-table", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Overflow.handle"]
    statement := "Overflow.handle gives the signed infinity for ROUND_HALF_UP, HALF_EVEN, HALF_DOWN and UP; prec nines at exponent Emax - prec + 1 (prec digits, adjusted exponent Emax) with the result's sign for ROUND_DOWN and ROUND_05UP; for ROUND_CEILING that for a negative result and +Infinity otherwise; for ROUND_FLOOR that for a positive result and -Infinity otherwise."
    source := "Overflow docstring, _pydecimal.py:263-282"
    status := .proven, prop := ``OverflowHandleTable, thm := some ``overflowHandleTable_proven
    notes := "ROUND_05UP is not in the docstring; the handler gives the ROUND_DOWN value, which is what 05up rounding of nines gives." },
  { id := "decimal-fix-nan-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._fix_nan", "InvalidOperation.handle"]
    statement := "_fix_nan keeps the sign and kind and the last prec - clamp payload digits (leading zeros dropped); InvalidOperation.handle returns that, quiet, for its NaN argument, and the positive quiet NaN without one."
    source := "_fix_nan comment, _pydecimal.py:1704-1708; InvalidOperation docstring (:136-157)"
    status := .proven, prop := ``FixNanExact, thm := some ``fixNanExact_proven },
  { id := "decimal-int-trunc-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__int__"]
    statement := "int(d) truncates toward zero, as _decimal's int() does, for every finite decimal; it raises the int-limit ValueError exactly when the digit string it converts (the coefficient for exp >= 0, the integer part otherwise) has more than 4300 digits; NaN raises ValueError and an infinity OverflowError."
    source := "__int__ docstring, _pydecimal.py:1673; twin agreement"
    status := .proven, prop := ``IntTruncExact, thm := some ``intTruncExact_proven },
  { id := "decimal-from-float-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.from_float"]
    statement := "Decimal.from_float(f) for every argument: a finite float exactly (sign of f, so -0.0 gives Decimal('-0'), and co / 10**k = |f|) at the least such k (k = 0 or co not a multiple of 10, which fixes co and k: 0.5 is 5E-1, 2.0 is 2, 0.0 is 0, 100.0 is 100); an infinity the signed infinity; a NaN of either sign Decimal('NaN'); an int or bool n exactly as +-|n|E0, or the int/str-limit ValueError when |n| has more than 4300 digits; a str, Decimal, tuple or any other object TypeError('argument must be int or float.')."
    source := "from_float docstring, _pydecimal.py:720-735: 'Converts a float to a decimal number, exactly.' (examples: 0.1, nan, inf, -inf, -0.0)"
    status := .proven, prop := ``FromFloatArgExact, thm := some ``fromFloatArgExact_proven
    notes := "Scope: cls is Decimal. fromFloatArg (FromExact.lean) mirrors :739-760, the int branch and the TypeError included; the float branch is fromFloat (Convert.lean). ratio_small bounds as_integer_ratio's numerator and exponent from the double's significand (< 2**53) and exponent (>= -1074), so str(n*5**k) never reaches the 4300-digit limit. Wrong functions that fail it: Decimal('0.50') for 0.5, Decimal('2.0') for 2.0 or '0E-3' for 0.0 (the review's: the exponent is pinned since co = n*5**k with n odd when k > 0, as as_integer_ratio reduces), rounding to 17 significant digits (0.1 must give its 55-digit expansion), keeping a NaN's sign (-nan gives Decimal('NaN')), no int limit (10**4300 raises), accepting a Decimal. Checked on 3.15.2: 20,000 random doubles (subnormals, -0.0, infinities, NaNs) against Fraction, ints of 4300 and 4301 digits, bools, and str/Decimal/tuple/list/None/complex/Fraction/bytes arguments. _decimal converts an int of any size (already recorded as decimal-pydecimal-int-max-str-digits). Difftested (from2, m=ff)." },
  { id := "decimal-from-number-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.from_number"]
    statement := "Decimal.from_number(x) with getcontext() = c: an int or bool n exactly as +-|n|E0, or the int/str-limit ValueError past 4300 digits; a Decimal itself; a float signals FloatOperation (raising it when trapped, else setting its flag) and is then from_float's exact value; a str, tuple or any other object raises TypeError('Cannot convert %r to Decimal'), or what repr() of it raises."
    source := "from_number docstring, _pydecimal.py:704-712: 'Converts a real number to a decimal number, exactly.'"
    status := .proven, prop := ``FromNumberExact, thm := some ``fromNumberExact_proven
    notes := "Scope: cls is Decimal; a tuple's message (the % argument tuple) is not compared (~). Wrong functions that fail it: from_float semantics for floats (no FloatOperation: from_number(0.5) under a FloatOperation trap raises), accepting a str ('1' raises TypeError), rounding to the context. Checked on 3.15.2: FloatOperation trapped and not (flag set), 4300/4301-digit ints, str/tuple/complex/Fraction/object. The C twin raises FloatOperation too. Difftested (from2, m=fn)." },
  { id := "decimal-create-decimal-from-float-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.create_decimal_from_float"]
    statement := "For every context and flag state, create_decimal_from_float(f) is from_float's exact value rounded into the context by _fix: for a finite float the _fix of +-co*10**-k with co / 10**k = |f| and k least (k = 0 or co not a multiple of 10, so 0.5 enters _fix as 5E-1 and 0.0 as 0); an infinity kept and a NaN (either sign) the positive quiet NaN, no flag; an int n the _fix of +-|n|E0 (create_decimal_from_float(12345) at prec 3 is 1.23E+4), or the limit ValueError past 4300 digits; anything else TypeError('argument must be int or float.')."
    source := "create_decimal_from_float docstring, _pydecimal.py:4193-4205 ('Creates a new Decimal instance from a float but rounding using self as the context.'; Context(prec=5, rounding=ROUND_DOWN) gives 3.1415; traps=[Inexact] raises Inexact)"
    status := .proven, prop := ``CreateDecimalFromFloatExact, thm := some ``createDecimalFromFloatExact_proven
    notes := "_fix is pinned by decimal-fix-exact (fixSpec), so returning Decimal('0.50') for 0.5 or '0E-3' for 0.0 under the default context (the review's), returning from_float unrounded, rounding with the default context, or Decimal(repr(f)) fails it. Checked on 3.15.2: 40,000 random floats and ints under random contexts (prec 1-30, all roundings, small Emin/Emax, clamp, traps Inexact/Rounded/Overflow/Underflow/Clamped/Subnormal) against from_float(x)._fix(ctx), and the TypeError for other arguments. Difftested (from2, m=cdf)." },
  { id := "decimal-ctx-apply-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._apply"]
    statement := "For every context, flag state and current context: Context._apply(d) of a Decimal is _fix's result in that context (its signals and exceptions first) spelled by str(), which reads the current context's capitals, not the context's own (Context(capitals=0)._apply(Decimal('1E+10')) is '1E+10' when the current context has capitals 1), and raises the int/str-limit ValueError for an adjusted exponent of more than 4300 digits; a non-Decimal raises AttributeError (no _fix)."
    source := "Lib/_pydecimal.py:4252-4253 (str(a._fix(self))); __str__ docstring (:1077-1080); decimal-fix-exact"
    status := .proven, prop := ``CtxApplyExact, thm := some ``ctxApplyExact_proven
    notes := "Scope: a's class does not override _fix. strSpec is the str() spelling of decimal-str (sciSpec, specialSpell). Wrong functions that fail it: using self.capitals, returning the Decimal unconverted (the C twin's ctx_apply returns a Decimal and converts an int: a twin difference on a private method, which test_decimal's deccheck maps apply -> _apply; not recorded as a bug), skipping _fix (prec 3 gives 1.23E+4 for 12345). Checked on 3.15.2: both capitals combinations, _apply(5) AttributeError, an exponent of 10**4301 under Emax=10**4400 raising the str() limit, Inexact trapped, -sNaN12345 at prec 3 giving -sNaN345. Difftested (from2, m=apply)." },
  { id := "decimal-compare-total-order", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.compare_total", "Decimal._cmp", "Decimal._isnan"]
    statement := "For all decimals a, b (NaNs, infinities, signed zeros, any exponents), compare_total(b, a) == -compare_total(a, b), and compare_total(a, b) == 0 iff a and b are the same representation."
    source := "compare_total docs: 'the result gives a total ordering on Decimal instances' (Doc/library/decimal.rst:521-522)"
    status := .proven, prop := ``CompareTotalOrder, thm := some ``compareTotalOrder_proven },
  { id := "decimal-mul-nan-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mul__", "Decimal._check_nans", "_convert_other"]
    statement := "For every context: a product with a NaN operand is what _check_nans gives, whatever the other operand (an infinity included): a signaling NaN on the left, else on the right, signals InvalidOperation and is returned quiet with its payload cut to prec - clamp digits, else the left quiet NaN, else the right one, quieted, with no flag. __mul__'s prologue multiplies a Decimal operand as is and an int n as the exact Decimal(n), raising the int/str-limit ValueError when |n| has more than 4300 digits, and returns NotImplemented for any other operand with no flag."
    source := "Lib/_pydecimal.py:1317-1329; _check_nans docstring (:791-798); General Decimal Arithmetic, 'multiply' (NaN operands)"
    status := .proven, prop := ``MulNanExact, thm := some ``mulNanExact_proven
    notes := "With decimal-mul-exact (finite, zero and infinite operands) every pair of operands is stated. Checked on 3.15.2: NaN12 * Inf = NaN12 with no flag; Inf * sNaN7 = NaN7 with InvalidOperation; NaN123456789 * 1 = NaN56789 at prec 5." },
  { id := "decimal-normalize-nan-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.normalize", "Decimal._check_nans", "Decimal._fix_nan"]
    statement := "For every context, normalize of a quiet NaN returns it with its payload cut to prec - clamp digits and no flag, and of a signaling NaN signals InvalidOperation (raising if trapped) and returns it quiet."
    source := "Lib/_pydecimal.py:2581-2584; General Decimal Arithmetic, 'reduce' (NaN operands)"
    status := .proven, prop := ``NormalizeNanExact, thm := some ``normalizeNanExact_proven
    notes := "With decimal-normalize-exact (every non-NaN operand) normalize is stated for every operand." },
  { id := "decimal-scaleb-rest-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.scaleb", "Decimal._check_nans"]
    statement := "For every context: scaleb with a NaN operand is what _check_nans gives (a signaling NaN, left first, signals InvalidOperation and is returned quiet, else the quiet NaN); for an integral second operand whose digit string has more than 4300 digits, int(other) raises the int/str-limit ValueError ('value has N digits') whatever the non-NaN first operand; and an infinite first operand with an integral n outside [-2*(Emax+prec), 2*(Emax+prec)] signals InvalidOperation."
    source := "Lib/_pydecimal.py:3751-3769; General Decimal Arithmetic, 'scaleb'"
    status := .proven, prop := ``ScalebRestExact, thm := some ``scalebRestExact_proven
    notes := "With decimal-scaleb-exact every operand pair is stated. Checked on 3.15.2: Context().scaleb(1, Decimal((0, (1,)+(0,)*5000, 0))) and the same with Infinity raise 'value has 5001 digits'; scaleb(Inf, 10**9) is NaN with InvalidOperation." },
  { id := "decimal-fma-special-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.fma"]
    statement := "For every context, with no signaling NaN among a and b: a quiet NaN a (else b) is the product, which __add__ returns quieted unless t is a signaling NaN (InvalidOperation, t returned quiet); an infinity times an infinity or a non-zero finite value is the infinity of the product's sign added to t: a NaN t goes through _check_nans, the opposite infinity is InvalidOperation, anything else gives the infinity."
    source := "Decimal.fma docstring and Lib/_pydecimal.py:1986-2017, with __add__'s special branch (:1213-1225)"
    status := .proven, prop := ``FmaSpecialExact, thm := some ``fmaSpecialExact_proven
    notes := "Checked on 3.15.2: fma(NaN1, 2, sNaN2) = NaN2 with InvalidOperation; fma(Inf, -Inf, Inf) = NaN with InvalidOperation; fma(-Inf, 2, sNaN3) = NaN3 with InvalidOperation. The finite product's sum is decimal-fma-exact's __add__, stated by decimal-add-exact." },
  { id := "decimal-abs-no-round-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__abs__", "Decimal.copy_abs"]
    statement := "For every context, abs(x, round=False) is x with its sign cleared, unrounded and with no flag, a signaling NaN included (no _check_nans)."
    source := "__abs__ docstring: 'self.__abs__(round=False) is equivalent to self.copy_abs()' (Lib/_pydecimal.py:1183-1188)"
    status := .proven, prop := ``AbsNoRoundExact, thm := some ``absNoRoundExact_proven
    notes := "Checked on 3.15.2: Decimal('-sNaN5').__abs__(round=False) is sNaN5 with no flag; Decimal('-1.23456789').__abs__(round=False) at prec 5 is 1.23456789." },
  { id := "decimal-compare-total-mag-rest", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.compare_total_mag"]
    statement := "compare_total_mag(b, a) == -compare_total_mag(a, b) for all decimals, and a number (finite or infinite) against a NaN of either sign and kind is -1."
    source := "compare_total_mag docs: 'like compare_total, but ignoring the sign of each operand' (Doc/library/decimal.rst); total-order antisymmetry"
    status := .proven, prop := ``CompareTotalMagRest, thm := some ``compareTotalMagRest_proven
    notes := "With decimal-compare-total-exact's compare_total_mag conjuncts every pair is stated. Checked on 3.15.2: Decimal(5).compare_total_mag(Decimal('-NaN')) and Decimal('-Inf').compare_total_mag(Decimal('sNaN')) are -1." },
  { id := "decimal-convert-other-tuple-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_convert_other"]
    statement := "_convert_other(t, raiseit=True) for a tuple t raises what raise TypeError('Unable to convert %s to Decimal' % t) raises: 'not enough arguments for format string (got 0)' for (); the exception str() of the first element raises, when it does (the int/str-limit ValueError for (10**5000,) and (10**5000, 1)); otherwise the TypeError with the formatted message for a 1-tuple and 'not all arguments converted during string formatting (required 1, got k)' for k >= 2 elements."
    source := "Lib/_pydecimal.py:6111-6112; PyUnicode_Format's argument-count errors"
    status := .proven, prop := ``ConvertOtherTupleExact, thm := some ``convertOtherTupleExact_proven
    notes := "What CPython 3.15.2 does (checked: Context().plus((10**5000,)) raises the int/str-limit ValueError), which is the wrong message recorded in decimal-pydecimal-signal-dict-tuple-message; with decimal-convert-other-exact every operand and both raiseit values are stated." },
  { id := "decimal-remainder-near-rest", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.remainder_near", "Decimal._check_nans", "_WorkRep.__init__"]
    statement := "For every context and every math.log10: remainder_near with a NaN operand is what _check_nans gives, before the infinity and zero tests; a zero a is the zero of a's sign at min(ea, eb) through _fix for a non-zero finite b, and a through _fix for an infinite b; for non-zero finite operands whose adjusted exponents differ by prec + 1 or more the result is InvalidOperation (DivisionImpossible), and by -2 or less it is a, padded to exponent min(ea, eb), through _fix; in between, a coefficient of more than 4300 digits raises _WorkRep's int/str-limit ValueError, a's first."
    source := "remainder_near docstring and Lib/_pydecimal.py:1559-1598; General Decimal Arithmetic, 'remainder-near'"
    status := .proven, prop := ``RemainderNearRest, thm := some ``remainderNearRest_proven
    notes := "With decimal-remainder-near-exact (the in-between case within the limit, a zero b, an infinite a or b) every operand pair is stated; the only remaining hypothesis there is a quotient of fewer than 2**40 digits (the domain on which math.log10's accuracy is assumed). Checked on 3.15.2 at prec 5: remainder_near(-0E+5, 3E-2) = -0.00; remainder_near(1E+5, 1) is NaN with InvalidOperation; remainder_near(0.0123456789, 7) = 0.012346 with Inexact, Rounded; a 4301-digit coefficient raises 'value has 4301 digits'." },
  { id := "decimal-quantize-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.quantize", "Decimal._check_nans", "Decimal.__round__", "Context.quantize"]
    statement := "For every context and rounding argument, on every operand pair: for finite ±co·10^e and a finite target exponent qe, with v the coefficient at qe (co padded with zeros when qe <= e, otherwise co with its last qe - e digits dropped and rounded as the mode says): qe outside [Etiny, Emax] is InvalidOperation; a zero becomes the zero of its sign at qe through _fix; an adjusted exponent above Emax, or adjusted - qe + 1 above prec, is InvalidOperation; the int/str-limit ValueError is raised exactly when the rounding incremented to a coefficient of more than 4300 digits; otherwise a result with adjusted exponent above Emax or more than prec digits is InvalidOperation, and else Subnormal (non-zero and below Emin), Inexact (non-zero digits dropped) and Rounded (digits dropped) are signalled in that order, the first trapped one raising, and ±v·10^qe goes through _fix. A NaN operand goes through _check_nans, two infinities give the first operand, one infinity is InvalidOperation."
    source := "quantize docs (Doc/library/decimal.rst, Decimal.quantize); Lib/_pydecimal.py:2600-2659; General Decimal Arithmetic, 'quantize'"
    status := .proven, prop := ``QuantizeExact, thm := some ``quantizeExact_proven
    notes := "Unconditional, so it supersedes decimal-quantize-correct (which holds only when quantize returns). Checked on 3.15.2 at prec 5, Emin -5: quantize(1.234E-6, 1E-8) = 1.23E-6 with Subnormal, Inexact, Rounded, and Subnormal is the one raised when both it and Inexact are trapped; quantize(123, 1E-3) is NaN with InvalidOperation; 4301 nines E-1 quantized to 1 with ROUND_UP raises the int/str-limit ValueError, 4300 nines does not." },
  { id := "decimal-adjusted-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.adjusted"]
    statement := "adjusted() is exp + (number of coefficient digits) - 1 for every finite decimal, zeros included (Decimal('0E+5').adjusted() == 5), and 0 for every infinity and NaN."
    source := "adjusted docstring 'Return the adjusted exponent of self' and Lib/_pydecimal.py:2973-2977 (the except TypeError for special values)"
    status := .proven, prop := ``AdjustedExact, thm := some ``adjustedExact_proven
    notes := "The difftest compares adjusted() with both twins on every operand kind (the 'adjusted' method case)." },
  { id := "decimal-truediv-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__truediv__", "_WorkRep.__init__"]
    statement := "For every context with prec >= 1 and finite operands a = ±ca·10^ea, b = ±cb·10^eb with cb != 0: a coefficient of more than 4300 digits raises the int/str-limit ValueError ('value has N digits'), a's first; otherwise, with shift = len(cb) - len(ca) + prec + 1, E0 = ea - eb - shift and N/D the exact quotient scaled to E0, T = N // D has more than prec digits; when D does not divide N, the exact quotient lies strictly between T·10^E0 and (T+1)·10^E0, str(coeff) raises the int/str-limit ValueError when T has more than 4300 digits, and otherwise a / b is _fix of every decimal strictly between those bounds (the truncated quotient with an inexact digit, 10T+1 at E0-1, among them), so the exact rational quotient rounded into the context; when D divides N, a / b is _fix of the exact quotient at the exponent closest to the ideal ea - eb (unique), after str()'s limit; 0 / b is _fix of the signed zero at ea - eb; a NaN operand gives _check_nans's NaN (decimal-truediv-specials states x/0, 0/0 and infinities)."
    source := "General Decimal Arithmetic, 'divide' (the exact quotient rounded; the ideal exponent for an exact result); Lib/_pydecimal.py:1369-1426"
    status := .proven, prop := ``TruedivExact, thm := some ``truedivExact_proven
    notes := "The sticky argument: _fix drops at least two digits of 10T+1 (T has prec+1 or prec+2 digits), so every decimal in (T·10^E0, (T+1)·10^E0) rounds alike (fixSpec_sticky2), and the coeff % 5 bump at E0 is one of them (sticky_bump). Checked on 3.15.2: Context.divide(a, b) equals Context.plus of a random decimal strictly between the bounds, value and flags, on 38,349 random inexact pairs over every rounding, clamp, subnormal and overflow range." },
  { id := "decimal-divide-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._divide", "_WorkRep.__init__"]
    statement := "For every context, a finite dividend and a non-zero finite divisor, _divide returns: for a zero dividend or an adjusted-exponent gap <= -2, the zero quotient (sign the exclusive or) at exponent 0 and the dividend itself at min(ea, eb); for a gap above prec, InvalidOperation (DivisionImpossible) with a NaN pair; otherwise the int/str-limit ValueError of _WorkRep for a coefficient of more than 4300 digits, then whatever _is_less_than_pow10a_use_str(X // Y, prec) decides on the operands scaled to min(ea, eb): its exception, InvalidOperation for 'too large', or the quotient X // Y at exponent 0 and the remainder X % Y at min(ea, eb) with the dividend's sign, after the int/str limit of str(q) (when the helper did not compute it) and str(r)."
    source := "Lib/_pydecimal.py:1428-1464; Doc/library/decimal.rst:441"
    status := .proven, prop := ``DivideExact, thm := some ``divideExact_proven
    notes := "The helper's verdict is the code's own behaviour and is kept as such: decimal-pow10-band-exact pins it where it computes str(q), and decimal-pow10-correct / decimal-divide-correct refute 'it says q < 10**prec' at prec 355861594 (decimal-pydecimal-pow10-float-misfire), where this statement gives InvalidOperation for a quotient that fits, as CPython does." },
  { id := "decimal-mod-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__mod__"]
    statement := "For every context: x % y with a NaN operand is _check_nans's NaN; INF % y, x % 0 and 0 % 0 are InvalidOperation with a NaN; x % INF is x through _fix; and for a finite non-zero divisor, the remainder _divide makes (decimal-divide-exact's cases, the helper's verdict included) through _fix, with _divide's exceptions (a too-large quotient gives InvalidOperation and NaN)."
    source := "Lib/_pydecimal.py:1516-1541; General Decimal Arithmetic, 'remainder'"
    status := .proven, prop := ``ModExact, thm := some ``modExact_proven
    notes := "Checked on 3.15.2 with traps off, DivisionByZero, InvalidOperation and both trapped: remainder(5, 0), remainder(Inf, 3) and remainder(1E+9, 7) at prec 5 give NaN with InvalidOperation (or raise it), remainder(-123456.7, Inf) gives -1.2346E+5 with Inexact and Rounded." },
  { id := "decimal-divmod-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__divmod__"]
    statement := "For every context: divmod with a NaN operand is _check_nans's NaN twice; divmod(INF, INF) and divmod(0, 0) are InvalidOperation with a NaN pair; divmod(INF, x) for finite x is the signed infinity and InvalidOperation's NaN; divmod(x, 0) for non-zero x is DivisionByZero's signed infinity then InvalidOperation's NaN, the first trapped of them raising; divmod(x, INF) is the signed zero and x through _fix; and for a finite non-zero divisor, _divide's quotient (decimal-divide-exact's cases) with its remainder through _fix."
    source := "Lib/_pydecimal.py:1473-1507; Doc/reference/datamodel.rst (__divmod__)"
    status := .proven, prop := ``DivmodExact, thm := some ``divmodExact_proven
    notes := "Checked on 3.15.2 under the four trap sets: divmod(-3, 0) gives (-Infinity, NaN) with DivisionByZero and InvalidOperation, raises DivisionByZero when it is trapped and InvalidOperation (both flags set) when only that is; divmod(-Inf, 2) and divmod(-Inf, 0) give (-Infinity, NaN); divmod(-123456.7, -Inf) gives (0, -1.2346E+5)." },
  { id := "decimal-logical-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.logical_and", "Decimal.logical_or", "Decimal.logical_xor", "Decimal.logical_invert",
              "Decimal._islogical", "Decimal._fill_logical"]
    statement := "For every context: logical_and, logical_or and logical_xor of two logical operands (finite, sign 0, exponent 0, every decimal digit 0 or 1) give the logical number whose digit at each of the low prec positions is the and / or / exclusive or of the operands' digits at that position (an operand's digits beyond prec are cut, missing ones are 0), with no flag; logical_invert of a logical operand gives the one whose low prec digits are its inverted digits; any other operand (a sign, an exponent, a digit above 1, an infinity or a NaN, quiet or signaling) is InvalidOperation with a NaN."
    source := "Lib/_pydecimal.py:3418-3513 (the docstrings of _islogical and logical_*); General Decimal Arithmetic, 'Logical operations'"
    status := .proven, prop := ``LogicalExact, thm := some ``logicalExact_proven
    notes := "lspec reads the digits arithmetically (x / 10**i % 10); islogical_iff and fill_reverse connect them to _pydecimal's digit strings and _fill_logical's padding and cut. Checked on 3.15.2: 118,443 random operations (prec 1 to 14, operands of up to 18 digits, and -1, 2, 10E1, 1.0, -0, 0E-1, 102, NaN, sNaN, Inf) agree with this statement, value and flags." },
  { id := "decimal-next-plus-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.next_plus"]
    statement := "For every context (prec >= 1, Emin <= Emax) and flag state: next_plus of a finite value x, when it returns, is the smallest number representable in the context that is larger than x (finite, at most prec digits, exponent in [Etiny, Etop], above x and at most every representable value above x), or Infinity when no representable value is above x, and it leaves the flags as they were; it returns for every finite x whose coefficient has at most 4300 - prec - 3 digits; every outcome of a finite x, exceptions included, is _fix toward +Infinity in a flag-ignoring copy (fixSpec, with its int/str-limit ValueError) followed, when that keeps the value, by __add__ of 1E(Etiny-1) with __add__'s two int/str-limit ValueErrors (int(self._int) on a coefficient of more than 4300 digits, str(result.int) on a working sum of more than 4300 digits) and its _fix; Infinity gives Infinity, -Infinity the most negative finite value -(10**prec - 1)E(Etop); a quiet NaN gives itself (payload cut to prec - clamp digits), a signaling NaN InvalidOperation and that quiet NaN."
    source := "Decimal.next_plus docstring (Lib/_pydecimal.py:3599, 'Returns the smallest representable number larger than itself'); decimal docs, next_plus; Lib/_pydecimal.py:3598-3619"
    status := .proven, prop := ``NextPlusExact, thm := some ``nextPlusExact_proven
    notes := "The proof goes through fixSpec: _fix under ROUND_CEILING in a context that traps nothing is the least representable value at or above its operand (ceil_fixSpec; overflow to Infinity or the largest negative finite value, the subnormal range, clamp folding), and when that leaves the value unchanged the operand is on the grid of 10**Etiny, so x + 1E(Etiny-1) rounded up (AddExact) is the least representable value above x. Checked on 3.15.2: 4,000 random contexts (prec 1-3, Emin -4..0, Emax 0..4, clamp 0/1) and operands of up to 6 digits against a brute-force list of every representable value; Decimal((0, (1,) + (0,)*4299, -4299)).next_plus() raises the int/str-limit ValueError (the python/cpython#96589 class), as does Decimal(1).next_plus(Context(prec=5000)), and Decimal((0, (1,) + (0,)*4300, 0)).next_plus() raises int()'s 'value has 4301 digits' form (checked on 3.15.2, prec 28 and 5000); nextPlusFinSpec gives each of these (nextPlus_fin_spec, through FixExact and AddExact's cases)." },
  { id := "decimal-next-minus-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.next_minus"]
    statement := "For every context (prec >= 1, Emin <= Emax), operand and flag state, x.next_minus() is x.copy_negate().next_plus().copy_negate(), flags and exceptions included; so next_minus of a finite value x, when it returns, is the largest number representable in the context that is smaller than x, or -Infinity when none is, with the flags unchanged, and it returns for every finite x whose coefficient has at most 4300 - prec - 3 digits; -Infinity gives -Infinity, Infinity the largest finite value; NaNs as for next_plus."
    source := "Decimal.next_minus docstring (Lib/_pydecimal.py:3576, 'Returns the largest representable number smaller than itself'); decimal docs, next_minus; Lib/_pydecimal.py:3575-3596"
    status := .proven, prop := ``NextMinusExact, thm := some ``nextMinusExact_proven
    notes := "The twin step: fixSpec under ROUND_FLOOR is fixSpec under ROUND_CEILING of the negated value, negated (fixSpec_floor, overflow values included), and x - 1E(Etiny-1) under ROUND_FLOOR is -((-x) + 1E(Etiny-1)) under ROUND_CEILING (add_floor, the zero sum's sign included). Checked on 3.15.2: the same 4,000 cases (largest representable below, and repr(x.next_minus()) == repr(x.copy_negate().next_plus().copy_negate())), and NaN, -sNaN12, ±Infinity, -0 and 0E+5 with their flags." },
  { id := "decimal-next-toward-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.next_toward"]
    statement := "For every context and flag state: next_toward with a NaN operand is _check_nans of the pair; for numerically equal operands it is self.copy_sign(other) with no flag; otherwise it is next_plus(self) when self < other and next_minus(self) when self > other (decimal-next-plus-exact, decimal-next-minus-exact), after which an infinite result raises Overflow, Inexact, Rounded, and a result whose adjusted exponent is below Emin raises Underflow, Subnormal, Inexact, Rounded and, for a zero, Clamped, in that order on the caller's context, the first trapped one raising."
    source := "Decimal.next_toward docstring (Lib/_pydecimal.py:3622-3629); Lib/_pydecimal.py:3621-3665"
    status := .proven, prop := ``NextTowardExact, thm := some ``nextTowardExact_proven
    notes := "The comparison is numOrder (cmpVal_exact), the order of the values; with the two next_* statements this fixes the value, the flags and the exceptions of next_toward for every operand pair." },
  { id := "decimal-eng-string-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.to_eng_string"]
    statement := "For every finite decimal sign·c·10**e and both capitals settings, d.to_eng_string() in _pydecimal is the engineering spelling of the specification: plain notation as str() when e <= 0 and the adjusted exponent is at least -6; otherwise the exponent X is a multiple of 3, for a non-zero d the greatest at or below the adjusted exponent (one to three digits before the point, zeros appended to a shorter coefficient), for a zero the least at or above e (X - e zeros after the point), E (e under capitals=0) and the signed X, omitted when X is 0; it raises the int/str-limit ValueError exactly when X has more than 4300 digits; infinities and NaNs as in str(). Decimal(d.to_eng_string()) is d with the zero to two trailing zeros the spelling adds moved into the coefficient, whenever the coefficient has at most 4294 digits and X and a NaN payload at most 4300."
    source := "Decimal.to_eng_string docstring (Lib/_pydecimal.py:1129-1134: 'Engineering notation has an exponent which is a multiple of 3. This can leave up to 3 digits to the left of the decimal place and may require the addition of either one or two trailing zeros.'); Lib/_pydecimal.py:1076-1135"
    status := .proven, prop := ``EngStringExact, thm := some ``engStringExact_proven
    notes := "engSpec and engX are written from the specification's description, not from the dotplace arithmetic (:1097-1108); engFinite_spec and eng_dp connect them, so a '12.3e+2', '12.3E+02' or '0.00123E+6' for Decimal('1.23E+3') contradicts the statement. The limit is on X, not on the adjusted exponent: Decimal((0, (1, 2), 10**4300 - 1)).to_eng_string() works (X = 10**4300 - 1 has 4300 digits) while its str() raises. Checked on 3.15.2: 20,000 random values (both twins, both capitals, zeros, exponents to ±10**6) against a Python transcription of engSpec; '1E+1' -> '10', '0E1' -> '0.00E+3', '0E-8' -> '0.00E-6', '123E-10' -> '12.3E-9'. The C twin's mpd_to_eng has no limit; the difftest (eng_py/eng_c, exponents near 10**4300 for _pydecimal, random capitals) checks both." },
  { id := "decimal-repr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__repr__"]
    statement := "For every decimal and both settings of getcontext().capitals, repr(d) in _pydecimal is Decimal('...') around the scientific spelling of decimal-str-spell-exact (E or e as capitals says), raising the int/str-limit ValueError exactly when str(d) would print an adjusted exponent of more than 4300 digits (Decimal((0, (1,), 10**4300))); and whenever the coefficient has at most 4294 digits and the adjusted exponent and a NaN payload at most 4300, the quoted string reads back to d exactly (sign, coefficient, exponent, NaN kind and payload), the invariant eval(repr(d)) == d the source states."
    source := "Lib/_pydecimal.py:1071-1074 (comment '# Invariant:  eval(repr(d)) == d')"
    status := .proven, prop := ``ReprExact, thm := some ``reprExact_proven
    notes := "pyRepr takes capitals: str(self) is __str__(context=None), which reads getcontext().capitals (:1122-1124); the C twin's dec_repr also uses the current context's capitals (reprD caps). No InCLimits hypothesis: Decimal((0, (1,), 10**19)) round-trips (checked on 3.15.2). The read-back is decimal-str-roundtrip-py-bounded on the quoted string; past the bounds it is the int-limit class (decimal-str-roundtrip-py, python/cpython#96589). Checked on 3.15.2: repr under localcontext(capitals=0) writes 'e' in both twins." },
  { id := "decimal-hash-exact-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__hash__"]
    statement := "For every decimal, hash() in _pydecimal: a finite d hashes to hash(Fraction(d)) (the numeric hash of its exact value modulo 2**61 - 1) unless its coefficient has more than 4300 digits, where int(self._int) raises the int/str-limit ValueError ('value has N digits'); so hash(Decimal(n)) == hash(n) for every int n within the limit; for every non-NaN within the limit it equals _decimal's hash; Infinity and -Infinity hash to 314159 and -314159 (sys.hash_info.inf, the hash of float('inf')); a signaling NaN raises TypeError('Cannot hash a signaling NaN value.'), a quiet NaN hashes by identity (not modelled)."
    source := "Lib/_pydecimal.py:988-1012 (comment: 'the hash of a Decimal instance agrees with the hash of a numerically equal integer, float or Fraction'); Built-in Types, 'Hashing of numeric types'"
    status := .proven, prop := ``HashExactPy, thm := some ``hashExactPy_proven
    notes := "The Fraction side is Fractions.hash of ofDecimal (HashMatchesDecimal, HashMatchesInt in Fractions/Hash.lean). Past 4300 coefficient digits it is the declined int-limit class (decimal-hash-twins-agree, python/cpython#96589). Checked on 3.15.2: 20,000 random values against hash(Fraction(*d.as_integer_ratio())), hash(_decimal.Decimal) and hash(int(d)); the C twin's sNaN message has no final period ('Cannot hash a signaling NaN value'), a cosmetic twin difference." },
  { id := "decimal-as-tuple-exact-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.as_tuple"]
    statement := "For every decimal d, d.as_tuple() in _pydecimal is (sign, the digits of _int as ints, each in 0..9 and reading as the coefficient, the exponent), for an infinity exactly (sign, (0,), 'F'), for a NaN exactly (sign, the payload's digits or () without one, 'n' or 'N'), and Decimal(d.as_tuple()) rebuilds exactly d's _sign, _int and _exp, with no digit limit."
    source := "Decimal.as_tuple docstring (Lib/_pydecimal.py:1015-1017: 'To show the internals exactly as they are'); decimal docs, as_tuple and the tuple constructor; Lib/_pydecimal.py:642-685, :1014-1019"
    status := .proven, prop := ``AsTupleExactPy, thm := some ``asTupleExactPy_proven
    notes := "The special values are stated as equations (the review found the round trip alone let (0, (), 'F') or (0, (0, 1, 2), 'n') through, since the tuple constructor ignores digits under 'F' and skips leading zeros). The rebuild goes through pyFromTuple's leading-zero skipping (collect_nil) and str() of each digit (flatMap_digs); a zero coefficient comes back as '0'. Checked on 3.15.2: 20,000 random values (coefficients to 40 digits, exponents to ±10**4) and the six specials." },
  { id := "decimal-shallow-copy-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._shallow_copy"]
    statement := "For every context c whose attributes __setattr__ stored, c._shallow_copy() checks c's traps then flags dict as Context() does (a dict no longer a signal dict raises its KeyError) and otherwise returns a new context holding the same traps and flags dict objects and the same _ignored_flags list, with c's attributes; nothing else changes."
    source := "Context._shallow_copy docstring 'Returns a shallow copy from self.' (Lib/_pydecimal.py:4089-4094)"
    status := .proven, prop := ``PlShallowCopyExact, thm := some ``plShallowCopyExact_proven
    notes := "Modelled by identity on a heap of contexts, dicts and lists (Plumbing.lean). Checked on 3.15.2: Context()._shallow_copy().flags is the original's flags dict. Wrong functions excluded: copy (new dicts), returning self, dropping a dict's non-signal keys." },
  { id := "decimal-context-copy-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.copy"]
    statement := "For every context c whose attributes __setattr__ stored, c.copy() (and copy.copy(c)) makes new dicts with the items of c.flags and c.traps (in that order), checks them as Context() does (traps first), and returns a new context holding them, c's attributes and c's own _ignored_flags list; nothing else changes."
    source := "Context.copy docstring 'Returns a deep copy from self.' (Lib/_pydecimal.py:4096-4103)"
    status := .proven, prop := ``PlCopyExact, thm := some ``plCopyExact_proven
    notes := "The _ignored_flags list is passed, not copied, so a copy shares it (checked on 3.15.2: c.copy()._ignored_flags is c._ignored_flags); _regard_flags mutates it in place (decimal-regard-flags-exact). Wrong functions excluded: _shallow_copy (same dicts), returning self, sharing the dicts." },
  { id := "decimal-clear-flags-traps-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.clear_flags", "Context.clear_traps"]
    statement := "c.clear_flags() sets every value of c's flags dict object to 0 in place, keys and order kept, so every context holding that dict sees it; no other dict, context or the current context changes. clear_traps does the same to the traps dict."
    source := "docstrings 'Reset all flags to zero', 'Reset all traps to zero' (Lib/_pydecimal.py:4079-4087)"
    status := .proven, prop := ``PlClearExact, thm := some ``plClearExact_proven
    notes := "Any key a dict holds is cleared, not only the signals. The int value 0 is modelled by its truth value (SigVal), as every dict value is." },
  { id := "decimal-ignore-flags-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._ignore_flags", "Context._ignore_all_flags"]
    statement := "c._ignore_flags(*flags) returns list(flags) and makes c._ignored_flags a new list, the old one followed by the flags, leaving the old list object unchanged; _ignore_all_flags() is _ignore_flags with the nine signals in _signals order."
    source := "Lib/_pydecimal.py:4127-4136 (comment 'Do not mutate-- This way, copies of a context leave the original alone.')"
    status := .proven, prop := ``PlIgnoreFlagsExact, thm := some ``plIgnoreFlagsExact_proven },
  { id := "decimal-regard-flags-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._regard_flags"]
    statement := "c._regard_flags(*flags) removes the flags (the elements of a tuple or list given first) one at a time from the _ignored_flags list object in place, each its first occurrence; a flag not there raises ValueError('list.remove(x): x not in list') with the earlier removals kept; only that list changes, so a context sharing it (a copy) sees the removals."
    source := "docstring 'Stop ignoring the flags, if they are raised' (Lib/_pydecimal.py:4138-4143)"
    status := .proven, prop := ``PlRegardFlagsExact, thm := some ``plRegardFlagsExact_proven
    notes := "Checked on 3.15.2: after c._ignore_flags(Inexact); c2 = c.copy(); c._regard_flags(Inexact, Rounded) raises ValueError and both c._ignored_flags and c2._ignored_flags are []." },
  { id := "decimal-set-rounding-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context._set_rounding"]
    statement := "c._set_rounding(v) assigns v to rounding through __setattr__ and returns the object rounding held before: a mode name is stored, any other string raises TypeError('<s>: invalid rounding mode') with c unchanged, any other value is what __setattr__ makes of it."
    source := "Context._set_rounding docstring (Lib/_pydecimal.py:4156-4173: 'returns the current (previous) rounding type')"
    status := .proven, prop := ``PlSetRoundingExact, thm := some ``plSetRoundingExact_proven },
  { id := "decimal-context-delattr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__delattr__"]
    statement := "Deleting any attribute of a _pydecimal Context raises AttributeError('<name> cannot be deleted')."
    source := "Lib/_pydecimal.py:4055-4056"
    status := .proven, prop := ``PlDelattrExact, thm := some ``plDelattrExact_proven
    notes := "The C twin's message is 'context attributes cannot be deleted' for every name (checked on 3.15.2); a message-only difference, not recorded as a bug." },
  { id := "decimal-context-reduce-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__reduce__"]
    statement := "c.__reduce__() gives type(c) (a Context subclass pickles as itself) and c's prec, rounding object, Emin, Emax, capitals, clamp and, for flags and traps, the keys whose value is true in the dicts' insertion order; for a flags dict holding exactly the signals, those are the set signals in its order."
    source := "Lib/_pydecimal.py:4059-4064 ('Support for pickling, copy, and deepcopy')"
    status := .proven, prop := ``PlReduceExact, thm := some ``plReduceExact_proven
    notes := "Classes by identity (typeOf), so a __reduce__ returning Context for a subclass fails it. Checked on 3.15.2: Context(flags=[Inexact], traps=[]).__reduce__() in both twins; a Context subclass's __reduce__()[0] is the subclass." },
  { id := "decimal-context-repr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.__repr__"]
    statement := "For a context whose ints have at most 4300 digits and whose rounding prints as R, and whatever its flags and traps dicts hold (they are mutable: c.flags[int] = 1 puts the class int there), repr(c) is 'Context(prec=P, rounding=R, Emin=E1, Emax=E2, capitals=C, clamp=K, flags=[...], traps=[...])' listing __name__ of every key whose value tests true (bool(v) through type(v).__bool__), signal or not, in the dicts' insertion order. Otherwise the first failure in the format's order is raised: prec past 4300 digits (the int/str-limit ValueError), str() of the rounding object, Emin, Emax, capitals or clamp past 4300 digits, then item by item in the flags and then the traps dict, a value's __bool__ exception or, for a true value, the key's __name__ exception."
    source := "Context.__repr__ docstring 'Show the current context.' (Lib/_pydecimal.py:4066-4077)"
    status := .proven, prop := ``PlReprExact, thm := some ``plReprExact_proven
    notes := "PlReprLimit (plReprLimit_proven) is the error side, every int field included. Checked on 3.15.2: Context(prec=10**5000), and Context() with Emin=-10**5000 or Emax=10**5000, repr raise the limit ValueError; a flags dict assigned as {Inexact: 1, Clamped: 1, ...} prints flags=[Inexact, Clamped]; c.flags[int] = 1 prints flags=[int], and c.flags[object()] = 1 raises AttributeError (\"'object' object has no attribute '__name__'\"). keyNameOf is the list comprehension's f.__name__ and SigVal.test its `if v` (a value's __bool__ may raise: boolErr); setNamesH_eq_nameList shows the loop is the item-by-item mapM of test-then-name, so a repr printing only signal names fails PlReprExact at the int key, one treating a raising value as false fails PlReprLimit, and one testing all values before reading any name fails it at {object(): 1} followed by a raising value. Checked on 3.15.2: c.flags[Inexact] = obj with a raising __bool__ (and the same in traps) raises its ZeroDivisionError; c.flags[object()] = 1 then c.traps[Inexact] = obj raises the AttributeError first; c.flags[object()] = obj raises obj's error, not AttributeError. Difftested (plumb, 'boom' flag values). A __bool__ that mutates the dict is out of scope. The C twin prints names in its own fixed order (traps=[InvalidOperation, DivisionByZero, Overflow] for the default context, against _pydecimal's [DivisionByZero, Overflow, InvalidOperation]); a cosmetic twin difference, not recorded as a bug." },
  { id := "decimal-getcontext-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["getcontext"]
    statement := "getcontext() returns the current context when one is set, changing nothing; otherwise it builds Context() from DefaultContext d (d's attributes, a new copy of d's traps dict, checked as a signal dict, a new flags dict with every signal 0, a new empty _ignored_flags list), makes it current and returns it."
    source := "getcontext docstring (Lib/_pydecimal.py:358-370: 'If this thread does not yet have a context, returns a new context and sets this thread's context. New contexts are copies of DefaultContext.')"
    status := .proven, prop := ``PlGetcontextExact, thm := some ``plGetcontextExact_proven
    notes := "The flags are cleared whatever DefaultContext's flags are, unlike _decimal's Context() (decimal-c-context-inherits-flags)." },
  { id := "decimal-setcontext-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["setcontext"]
    statement := "setcontext(o) makes o the current context, unchanged, for any object that is not DefaultContext, BasicContext or ExtendedContext (a Context or not); for one of those it makes current a copy of it (PlCopyExact) whose new flags dict is then cleared, leaving the template's dicts as they were."
    source := "setcontext docstring 'Set this thread's context to context.' (Lib/_pydecimal.py:372-377)"
    status := .proven, prop := ``PlSetcontextExact, thm := some ``plSetcontextExact_proven
    notes := "_decimal refuses a non-context with TypeError('argument must be a context') (checked on 3.15.2: _pydecimal.setcontext(5) succeeds and getcontext() returns 5); duck typing in Python against an exact type check in C, kept apart here and not recorded as a bug. Scope: an object whose __eq__ answers true for a template is out of scope (the `in` test compares with ==)." },
  { id := "decimal-localcontext-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["localcontext"]
    statement := "localcontext(ctx, **kw) makes a manager holding ctx.copy() (getcontext() for ctx=None, which creates the current context when there is none), never ctx itself, and sets no current context; the keywords are assigned to the copy in the order given, a key outside the eight attribute names raising TypeError(\"'<key>' is an invalid keyword argument for this function\") when reached, every other value going through Context.__setattr__, so localcontext(prec=None) raises TypeError('prec must be an integer'). When getcontext() itself raises (Context() refusing a DefaultContext.traps holding a non-signal key), the heap is the one before the call: no current context is set. When it raises after getcontext() ran, what getcontext() did stays: with no current context, the new Context() is current afterwards."
    source := "localcontext docstring (Lib/_pydecimal.py:381-424: 'Return a context manager for a copy of the supplied context')"
    status := .proven, prop := ``PlLocalcontextExact, thm := some ``plLocalcontextExact_proven
    notes := "_decimal ignores a None keyword (python/cpython#155051, closed; still so on 3.15.2) and assigns the keywords in its own fixed order, so localcontext(rounding='x', prec=-1) raises TypeError in _pydecimal and ValueError in _decimal (checked on 3.15.2). hLocalcontextSt returns the heap with the exception; the objects made after getcontext() (manager, copy) are unreachable then and dropped. Checked on 3.15.2 in a fresh contextvars.Context: with DefaultContext.traps['x'] = 1, localcontext() raises KeyError('... is not a valid signal dict') and _current_context_var stays unset; after localcontext(foo=1) and localcontext(prec=None) raise, _current_context_var holds a Context. Difftested (plumb), refused keywords included." },
  { id := "decimal-context-manager-init-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ContextManager.__init__"]
    statement := "_ContextManager(c) for a context c stores c.copy() (PlCopyExact), a new context, never c itself, as new_context, with no saved context; an object without copy raises AttributeError."
    source := "_ContextManager docstring (Lib/_pydecimal.py:3935-3942: 'Sets a copy of the supplied context in __enter__()')"
    status := .proven, prop := ``PlMgrInitExact, thm := some ``plMgrInitExact_proven },
  { id := "decimal-context-manager-enter-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ContextManager.__enter__"]
    statement := "__enter__ saves the context current when it runs (getcontext(), which creates one when there is none; its exception propagates), not the one current when the manager was made, makes new_context current and returns it. Entering one manager twice saves new_context the second time, so after two exits new_context stays current."
    source := "_ContextManager docstring (Lib/_pydecimal.py:3935-3946: 'restores the previous decimal context in __exit__()')"
    status := .proven, prop := ``PlMgrEnterExact, thm := some ``plMgrEnterExact_proven
    notes := "Checked on 3.15.2: with cm: with cm: pass leaves cm's context current in _pydecimal and restores the outer one in _decimal (decimal-localcontext-twins)." },
  { id := "decimal-context-manager-exit-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ContextManager.__exit__"]
    statement := "__exit__ is setcontext(saved_context) (PlSetcontextExact); before any __enter__ it raises AttributeError(\"'_ContextManager' object has no attribute 'saved_context'\")."
    source := "_ContextManager docstring (Lib/_pydecimal.py:3935-3948)"
    status := .proven, prop := ``PlMgrExitExact, thm := some ``plMgrExitExact_proven
    notes := "Checked on 3.15.2: cm.__exit__ before __enter__ raises in _pydecimal; _decimal restores the context captured at creation instead." },
  { id := "decimal-localcontext-twins", pyFile := "Lib/_pydecimal.py"
    pyFns := ["localcontext", "_ContextManager.__init__", "_ContextManager.__enter__", "_ContextManager.__exit__", "setcontext", "getcontext"]
    statement := "_pydecimal and _decimal leave the same context current after cm = localcontext(); setcontext(x); with cm: pass."
    source := "twin agreement; Doc/library/decimal.rst, localcontext: 'restore the previous context when exiting the with-statement'"
    status := .refuted, prop := ``PlLocalcontextTwins, thm := some ``plLocalcontextTwins_refuted
    bug := some "decimal-localcontext-twins"
    notes := "_pydecimal saves the context in __enter__ and restores x; _decimal captures the current context when localcontext() is called (_decimal.c:2082, :2116) and restores that (:2170). The C model is cLocalcontext/cMgrEnter/cMgrExit (Plumbing.lean)." },
  { id := "decimal-dec-from-triple-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dec_from_triple"]
    statement := "_dec_from_triple(sign, coefficient, exponent, special) stores its four arguments unchecked and unnormalized: a finite object with exponent 0 prints its non-empty coefficient string as given, leading zeros and all."
    source := "_dec_from_triple docstring (Lib/_pydecimal.py:3911-3917: 'without any validation, normalization (e.g. removal of leading zeros) or argument conversion')"
    status := .proven, prop := ``DecFromTripleExact, thm := some ``decFromTripleExact_proven
    notes := "Checked on 3.15.2: str(_dec_from_triple(0, '007', 0)) == '007', with sign 1 '-007'; an empty coefficient prints '0.' (excluded by the hypothesis cs != [])." },
  { id := "decimal-workrep-repr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_WorkRep.__repr__"]
    statement := "repr(_WorkRep) is '(%r, %r, %r)' of sign, int, exp, each repr() in that order: None, an int's decimal spelling (the int/str-limit ValueError past 4300 digits), a str's repr; e.g. '(1, 25, -2)'; the first failing repr's error is raised, the exponent's included (sign 0, int 1, exp past 4300 digits raises the limit ValueError)."
    source := "Lib/_pydecimal.py:5718-5719"
    status := .proven, prop := ``WorkRepReprExact, thm := some ``workRepReprExact_proven
    notes := "Checked on 3.15.2: repr(_WorkRep((1, 25, -2))) == '(1, 25, -2)', repr(_WorkRep(Decimal('Infinity'))) == \"(0, 0, 'F')\", repr(_WorkRep()) == '(None, 0, None)', repr(_WorkRep(Decimal((0, (1,), 10**5000)))) raises the limit ValueError." },
  { id := "decimal-module-getattr-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["__getattr__"]
    statement := "For every warnings machinery, decimal.__version__ makes one warnings call, category DeprecationWarning, message \"'__version__' is deprecated and slated for removal in Python 3.20\", attributed to the frame reading the attribute (stacklevel=3 from _deprecated), and is '1.70' or what that call raises; any other missing name raises AttributeError(\"module 'decimal' has no attribute <repr(name)>\") without warning; for an exact str name _decimal's call is seen the same and the twins agree (not for a str subclass: _pydecimal runs its __eq__, C compares code points)."
    source := "Lib/_pydecimal.py:6508-6514; Lib/_py_warnings.py:873-892; twin agreement (Modules/_decimal/_decimal.c:7591-7610, decimal-c-module-getattr-exact)"
    status := .proven, prop := ``ModGetattrExact, thm := some ``modGetattrExact_proven
    notes := "warn is the warnings machinery as a parameter, given the category, message, stacklevel and the module's own frames (WarnCall). Checked on 3.15.2 in both twins: catch_warnings(record=True) shows one DeprecationWarning with that message and the reading file as filename; the warning text and category, '1.70', the DeprecationWarning raised under simplefilter('error'), and getattr(decimal, \"nope'x\") giving AttributeError: module 'decimal' has no attribute \"nope'x\". For a str subclass S whose __eq__ always answers True the twins differ: _pydecimal.__getattr__(S('x')) is '1.70', _decimal's raises AttributeError." },
  { id := "decimal-c-module-getattr-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["decimal_getattr"]
    statement := "_decimal.__getattr__(*args), for every warnings machinery: other than one argument raises TypeError('__getattr__ expected 1 argument, got <n>'); a str or str subclass whose code points are __version__ (its __eq__ not called) makes one DeprecationWarning call (that message, stacklevel 1) and is '1.70' or that call's error; any other str and any non-str raises AttributeError(\"module 'decimal' has no attribute <repr(name)>\") with repr through its class, or the error repr raises, and makes no warning call."
    source := "Modules/_decimal/_decimal.c:7591-7610; Python/getargs.c:2897-2917 (PyArg_UnpackTuple), 2879-2895, 2835-2877 (_PyArg_CheckPositional); Objects/unicodeobject.c:11168-11172 (PyUnicode_EqualToUTF8); Python/errors.c:1218-1234 (a failing %R leaves repr's error)"
    status := .proven, prop := ``CModGetattrExact, thm := some ``cModGetattrExact_proven
    notes := "warn is the warnings machinery as a parameter (WarnCall). Wrong functions rejected: ignoring the argument count, comparing through __eq__ (S('x') with __eq__ always True would warn), the exact str repr for a subclass with its own __repr__, AttributeError when repr raises, warning for any name. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): __getattr__() and __getattr__(1, 2) give 'expected 1 argument, got 0/2'; __getattr__(1) gives \"module 'decimal' has no attribute 1\"; an object whose __repr__ raises ValueError('boom') propagates it; S('x') raises AttributeError, S('__version__') is '1.70'; a str subclass with __repr__ returning 'R!' gives 'no attribute R!'." },
  { id := "decimal-copy-reduce-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__copy__", "Decimal.__deepcopy__", "Decimal.__reduce__"]
    statement := "copy.copy and copy.deepcopy of an exact Decimal return the object itself; of a subclass instance, the class called on str(self), str dispatching to the subclass's __str__ (its error first); __reduce__ is (type(self), (str(self),)) with that same str, and for an exact Decimal (Decimal, (Decimal.__str__(self),))."
    source := "Lib/_pydecimal.py:3809-3821 (comments 'I'm immutable; therefore I am my own clone', 'Support for pickling, copy, and deepcopy')"
    status := .proven, prop := ``DecCopyExact, thm := some ``decCopyExact_proven
    notes := "Checked on 3.15.2 in both twins: copy.copy(D('1.5')) for a subclass D is a D, copy.deepcopy(Decimal(3)) is the object; Decimal('1.5').__reduce__() == (Decimal, ('1.5',)); for a subclass S overriding __str__ to return '2.5', copy, deepcopy and __reduce__ give S and '2.5'. The C twin calls dec_str directly (_decimal.c:5957), a duck-typing twin difference kept apart." },
  { id := "decimal-float-complex-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__float__", "Decimal.__complex__"]
    statement := "float(d), with self._isnan(), self.is_snan() and str(self) dispatching through type(self): an error from _isnan() propagates; when it is true, an error from is_snan() propagates, a true is_snan() raises ValueError('Cannot convert signaling NaN to float') and a false one gives the float NaN with the sign slot's sign (so a subclass whose is_snan returns False converts sNaN to nan); when _isnan() is false, float() of the string str(self) gives (its error first); for an exact Decimal an sNaN raises, a quiet NaN is the signed float NaN, and for an exact Decimal an infinity is the float infinity with its sign. complex(d) is complex(float(self), 0.0), float dispatching to type(self).__float__."
    source := "Lib/_pydecimal.py:1662-1670, :1698-1699; float() on 'nan', '-nan', 'Infinity', '-Infinity' (Binary64.FromStringInfNan)"
    status := .proven, prop := ``DecFloatExact, thm := some ``decFloatExact_proven
    notes := "The finite case is the Binary64 model of PyFloat_FromString on the exact digits; that it rounds correctly is Binary64's business. Checked on 3.15.2 in both twins: float(Decimal('-NaN')) has the sign bit set, float(Decimal('-Infinity')) == -inf, complex(Decimal('-0')) == (-0+0j), and _pydecimal's float(Decimal((0, (1,), 10**5000))) raises the int/str-limit ValueError; for a subclass with __str__ giving '2.5' and __float__ giving 7.0, Decimal.__float__(x) == 2.5 and complex(x) == 7+0j; a subclass whose is_snan returns False gives float(D('-sNaN')) == nan, one whose _isnan raises KeyError raises it, one whose _isnan returns 0 gives float(D3('nan')) through str ('NaN', so nan). A __float__ testing the sNaN slot directly (C's PyDec_AsFloat) fails the fourth conjunct. C's PyDec_AsFloat calls dec_str directly (_decimal.c:4230), a twin difference kept apart." },
  { id := "decimal-isinteger-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._isinteger"]
    statement := "d._isinteger(): False for NaNs and infinities; for a finite d, True exactly when the exponent is >= 0 or every one of the -exp lowest coefficient digits is 0 (Decimal('1.00'), '120E-1', '0E-5' are; '1.10', '125E-1', '5E-3' are not)."
    source := "_isinteger docstring ('Returns whether self is an integer', Lib/_pydecimal.py:2956-2963)"
    status := .proven, prop := ``IsIntegerExact, thm := some ``isIntegerExact_proven
    notes := "Mirrors the slice self._int[self._exp:] on the digit string, including a coefficient shorter than -exp (the whole string). Checked on 3.15.2 on the examples listed." },
  { id := "decimal-iseven-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._iseven"]
    statement := "d._iseven(): NaNs and infinities raise TypeError(\"'>' not supported between instances of 'str' and 'int'\"); a zero or a positive exponent gives True; otherwise with k = -exp, (co // 10**k) % 2 == 0 when co has more than k digits, and IndexError('string index out of range') when it has at most k (Decimal('5E-3'))."
    source := "Lib/_pydecimal.py:2965-2969 (docstring: 'Assumes self is an integer'; the non-integer and special outcomes are what the body does)"
    status := .proven, prop := ``IsEvenExact, thm := some ``isEvenExact_proven
    notes := "Checked on 3.15.2: Decimal('1.10')._iseven() is False (digit '1'), Decimal('125E-1')._iseven() True, Decimal('5E-3') and Decimal('1E-1') raise IndexError, NaN/Inf/-sNaN raise the TypeError." },
  { id := "decimal-parse-format-spec-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_parse_format_specifier"]
    statement := "For every specifier string (lone surrogates included) and locale dict: a string that no choice of pieces [[fill]align][sign][z][#][0][minimumwidth][,|_][.[precision][,|_]][type] spells (fill any character, align in <>=^, sign in +- space, digit runs of Unicode Nd characters, a '.' followed by at least a precision or a separator, type in eEfFgGn%) raises ValueError('Invalid format specifier: ' + spec); a string valid pieces spell is read as exactly those pieces (a leading 0 of the width is the 0 flag) and gives, in source order, ValueError for the 0 flag with a fill, then with an alignment, the int/str-limit ValueError for a width or precision of more than 4300 digits, ValueError for type n with an explicit separator, and otherwise the dict: fill ' ', align '>' and sign '-' by default, the width and precision as ints, a precision of 0 read as 1 for no type or g, G, n, type n becoming g with the locale's thousands_sep, grouping and decimal_point, other types the explicit separator or '', grouping [3, 0] and '.', and the fractional separator or ''."
    source := "the format-spec grammar of Lib/_pydecimal.py:6224-6249 and _parse_format_specifier's docstring (:6262-6277); format specification mini-language (Doc/library/string.rst)"
    status := .proven, prop := ``ParseSpecExact, thm := some ``parseSpecExact_proven
    notes := "The regex is pinned in both directions (matchSpec_render: valid pieces read back as themselves; matchSpec_sound: whatever is read is valid pieces spelling the input), so a matcher that rejects '05', gives the width '05' without the flag, or accepts 'q' contradicts the statement; expectedParse is written from the docstring's dict, so default '<', a kept precision 0 for g, or n without the locale fail it. Checked on 3.15.2: 60,000 random valid piece choices (Unicode digit runs, surrogate fills, 4300/4301-digit runs) give the stated dict or error; the fmtout difftest exercises the invalid strings. A message embedding a lone surrogate is compared without its text ('~')." },
  { id := "decimal-format-align-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_format_align"]
    statement := "For every sign, body and spec, _format_align returns fill*a + sign + fill*b + body + fill*c where a + b + c is the shortfall minimumwidth - len(sign) - len(body) (0 when there is none): all of it on the right for '<', on the left for '>', between sign and body for '=', and for '^' half (rounded down) on the left and the rest on the right; so the result has length max(minimumwidth, len(sign) + len(body)). Any other alignment raises ValueError('Unrecognised alignment field')."
    source := "_format_align docstring (Lib/_pydecimal.py:6345-6350); format spec mini-language, alignment options (Doc/library/string.rst)"
    status := .proven, prop := ``FormatAlignExact, thm := some ``formatAlignExact_proven
    notes := "alignRuns is written from the documented alignment table, so swapping the '^' halves, padding before the sign for '=', or overshooting the width fails it. Checked on 3.15.2: 20,000 random widths, signs, bodies and alignments." },
  { id := "decimal-group-lengths-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_group_lengths"]
    statement := "For CHAR_MAX != 0: _group_lengths([]) yields nothing; _group_lengths(pre + [x, 0]) yields the elements of pre + [x] and then x forever; _group_lengths(pre + [CHAR_MAX]) yields the elements of pre and stops; every other non-empty list (including [0]) raises ValueError('unrecognised format for grouping')."
    source := "the localeconv grouping forms listed at Lib/_pydecimal.py:6376-6384; localeconv() grouping (Doc/library/locale.rst)"
    status := .proven, prop := ``GroupLengthsExact, thm := some ``groupLengthsExact_proven
    notes := "Stated element by element (GroupIter.nth). CHAR_MAX is a parameter: 127 on x86-64 (the pod), 255 where char is unsigned. Checked on 3.15.2 for several prefixes and both forms, and the refused lists." },
  { id := "decimal-insert-thousands-sep-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_insert_thousands_sep"]
    statement := "For every digit string, separator, grouping and min_width: a grouping _group_lengths refuses raises its error; otherwise the result is sep.join of groups (rightmost first) such that, read left to right, they spell the digits after z zeros, every group but the leftmost has exactly its grouping length, the leftmost has between 1 and its grouping length digits, the result is at least min_width long, and the zeros are as few as possible (with one fewer the result would be shorter than min_width, or it is the lone digit '0'); the groups are non-empty; it raises ValueError('group length should be positive') exactly when the loop reaches a grouping element <= 0 (every element before it positive, and the groups those cut, each with a separator after it, leaving digits or width over, so the loop's break was not taken): reaching one forces the error; an element after the break is never read, so digits '12' under [3, 0, 0] or [3, -1, CHAR_MAX] give '12'. The loop never runs out of fuel."
    source := "_insert_thousands_sep docstring (Lib/_pydecimal.py:6395-6409: 'The min_width keyword argument gives the minimum length of the result, which will be padded on the left with zeros if necessary. If necessary, the zero padding adds an extra '0' on the left to avoid a leading thousands separator.')"
    status := .proven, prop := ``InsertThousandsSepExact, thm := some ``insertThousandsSepExact_proven
    notes := "Review fix: a reached non-positive element now forces the error (itsLoop_reach_err) and the returned groups are non-empty (itsLoop_nonempty), so '12,,345' for '12345' under [3, 0, 5, CHAR_MAX] fails (checked on 3.15.2: ValueError). LoopSpec is the docstring's promise, not the loop: a version that pads to min_width without the extra '0' (a leading separator), pads one zero too many, or makes the inner groups shorter fails it. itsLoop_spec proves the fuel digits + max(min_width, 0) + 1 enough. Reaches pins the error to the element the loop reaches, so a version rejecting any non-positive element up front fails on '12' under [3, 0, 0] (checked on 3.15.2: '12'; '1234' raises; '12' with min_width 5 under [3, -1, 127] raises). Difftested directly (its). Checked on 3.15.2: 30,000 random digit strings, separators ('', ',', '..', 'abc'), groupings (finite, repeating, refused, with 0 or -1) and min_width in [-3, 25], recovering the groups and testing every clause." },
  { id := "decimal-format-number-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_format_number", "_format_sign"]
    statement := "For every sign, integer and fraction digit strings, exponent and spec: _format_sign gives '-' for a negative value and otherwise '+' under '+', ' ' under ' ', nothing under '-'; _format_number joins, in order, the integer digits through _insert_thousands_sep (with, under the 0 flag, min_width = minimumwidth minus the length of the sign and the rest), the decimal point when the fraction is non-empty or # is given, the fraction digits split into threes from the point by the fractional separator, for a nonzero exponent or type e/E the exponent letter (E for E and G, e for e and g) and the exponent with its sign, and % for type %, then aligns sign and body with _format_align. A type of None raises, for exponent 0, the 'in <string>' TypeError and, for a nonzero exponent, KeyError(None) (`exp != 0 or spec['type'] in 'eE'` short-circuits, so the in-test runs only at exponent 0, and the exponent-letter dict then fails); an exponent part for types f, F, % raises KeyError, and an exponent of more than 4300 digits the int/str-limit ValueError, in that order."
    source := "_format_number docstring (Lib/_pydecimal.py:6442-6458); format spec mini-language, sign options and the '_'/',' fraction grouping (Doc/library/string.rst)"
    status := .proven, prop := ``FormatNumberExact, thm := some ``formatNumberExact_proven
    notes := "docSign is written from the sign-option table; chunks3_facts states the fraction grouping independently (all groups of three but the last, which has 1 to 3 digits). The integer part is pinned by decimal-insert-thousands-sep-exact and the padding by decimal-format-align-exact. The TypeError and KeyError are unreachable from __format__ (it sets the type, and f/F/% place the point so the exponent is 0) and stated as the helper's own behaviour. Checked on 3.15.2: type None gives the TypeError at exp 0 and KeyError(None) at exp 1 and -2, type 'f' at exp 1 KeyError('f'). A model evaluating the in-test first (TypeError at every exponent) fails the statement at exp 1. Difftested through fmtout and directly (fmtnum: specs parsed by _parse_format_specifier, type set to None in 30% of cases)." },
  { id := "decimal-format-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__format__"]
    statement := "For every value (finite, infinite, NaN with any payload), every specifier string, capitals 0 or 1, every rounding mode, every locale dict and CHAR_MAX, Decimal.__format__ gives exactly: the specifier's error if _parse_format_specifier refuses it; for a special, _format_align of the sign and 'Infinity' / 'NaN<payload>' / 'sNaN<payload>' (with '%' for type %), type and precision ignored; for a finite value, the type defaulting to g (G under capitals), % multiplying by 100, then with a precision p: e/E rounded to p+1 significant digits (_round), f/F/% to p places (_rescale to -p), g/G to p significant digits only when the coefficient is longer (their exceptions propagating); a zero with a positive exponent written at exponent 0 for f/F/%; the z flag clearing the sign of a zero after rounding; the point after one digit for e/E (1 - p for a zero with a precision), at the value's own place for f/F/%, and for g/G there when the exponent is <= 0 and the adjusted exponent >= -6, else after one digit; the integer part co // 10**(k - dp) (or co followed by dp - k zeros), the fraction the k - dp lowest digits of co, and the exponent exp + k - dp, handed to _format_number with the type."
    source := "Decimal.__format__ docstring (Lib/_pydecimal.py:3826-3838); format spec mini-language, presentation types e, E, f, F, g, G, n, %, the z option (Doc/library/string.rst); decimal docs, capitals"
    status := .proven, prop := ``FormatExact, thm := some ``formatExact_proven
    notes := "formatRef (FormatExact.lean) states __format__'s own steps and uses the helpers whose entries pin them (decimal-parse-format-spec-exact, decimal-round-sig-exact, decimal-rounding-modes-correct, decimal-format-number-exact, decimal-format-align-exact); layoutSpec writes the source's string slicing as integer division and low digits (splitDigits_layout), and parseSpec_type shows the UnboundLocalError branch is unreachable. Wrong functions that fail it (checked on 3.15.2): ignoring capitals (Decimal('1E+10') with '' gives '1e+10' at capitals 0, '1E+10' at 1); % without scaling ('%' of 0.125 is '12.5%'); e rounding to p digits ('.2e' of 12345 is '1.23e+4'); a g threshold of -5 or ignoring the exponent sign ('g' of 0.000001 is '0.000001', of 1E-7 '1e-7', of 1E+1 '1e+1'); ignoring z ('z.1f' of -0.01 is '0.0', '.1f' '-0.0'); no zero rescale ('.2f' of 0E+3 is '0.00'); a zero e with dotplace 1 ('.3e' of 0E+5 is '0.000e+8'). Checked on 3.15.2: a Python transcription of formatRef against format() on 90,000 random values, specifiers (fills, aligns, signs, z, #, 0, widths, separators, precisions, all types), both capitals, all eight roundings and five locale dicts (grouping [3, 0], [3, 2, 0], [], [2, CHAR_MAX], [3, 0, 0]): no difference. Difftested (fmtout)." },
  { id := "decimal-format-fixed-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__format__"]
    statement := "For every finite decimal, precision p <= 4300 and rounding mode, format(d, '.<p>f') under that context's rounding is the value rescaled to exponent -p (Decimal._rescale) written in fixed point: '-' for a negative sign, the integer digits (at least one), and when p > 0 a '.' and exactly p fraction digits."
    source := "format spec mini-language, presentation type 'f' (Doc/library/string.rst); Decimal.__format__ docstring (Lib/_pydecimal.py:3826-3833)"
    status := .open, prop := ``FormatFixedExact
    notes := "Superseded by decimal-format-exact (proven), which gives the exact output for every specifier; this fixed-point corollary (fixedSpell) is left open: what is missing is evaluating _parse_format_specifier on '.<p>f' and _insert_thousands_sep with an empty separator. Earlier note: missing the digit placement of __format__ (:3880-3900) joined to splitDigits and to _format_number with an empty grouping, for all p. The model pyFormatOut mirrors the whole body and agrees with _pydecimal on the fmtout difftest (specs, locales, roundings, capitals, exponents near 10**4300); a full statement for every type (e, g, %, 'z', zero exponents) is the goal after this one." },
  { id := "decimal-round-sig-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._round"]
    statement := "For every decimal, int places and rounding mode, d._round(places, rounding): places <= 0 raises ValueError('argument should be at least 1 in _round'); an infinity, NaN or zero is returned unchanged; a nonzero c*10**e with at most places digits is padded with zeros to exactly places digits at the same value; one with more digits keeps its first places digits q and rounds by the mode on the dropped digits (roundSpec), at the exponent leaving places digits, a carry to 10**places being written as 10**(places-1) one exponent higher, so the result has exactly places digits; the int/str-limit ValueError is raised exactly when the incremented coefficient has more than 4300 digits: int() of the places-digit prefix string first ('value has <places> digits' message) when places > 4300, else str() of the sum (the message without a count)."
    source := "Decimal._round docstring (Lib/_pydecimal.py:2711-2718: 'Round a nonzero, nonspecial Decimal to a fixed number of significant figures, using the given rounding mode. Infinities, NaNs and zeros are returned unaltered.'); General Decimal Arithmetic, rounding"
    status := .proven, prop := ``RoundSigExact, thm := some ``roundSigExact_proven
    notes := "incrErrMsg pins the overflow message: checked on 3.15.2, _dec_from_triple(0, '9'*4302, 0)._round(4301, ROUND_UP) raises the 'value has 4301 digits' ValueError and _dec_from_triple(0, '9'*4301, 0)._round(4300, ROUND_UP) the str() limit one, so raising the places ValueError there fails the statement. roundSpec is the rounding specification (Round.lean), so a version without the second _rescale (leaving 10**places digits, e.g. 99.97 to 3 places as 1000E-1 instead of 1.00E+2), rounding the wrong way at a tie, or skipping the padding fails it. Checked on 3.15.2: 40,000 random values, places in [-1, 12] and all eight modes against a Python transcription of the statement; difftested (rsig) and through __format__ (fmtout)." },
  { id := "decimal-ieee-context-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["IEEEContext"]
    statement := "For every DefaultContext and every int bits: IEEEContext(bits) raises ValueError('argument must be a multiple of 32, with a maximum of 512') when bits <= 0, bits > 512 or bits % 32 != 0; otherwise it is Context() (its exceptions included) with prec = 9*(bits//32) - 2, Emax = 3*2**(bits//16 + 3), Emin = 1 - Emax, ROUND_HALF_EVEN, clamp = 1 and every trap off; so 32, 64 and 128 bits give the IEEE 754 decimal32/64/128 parameters (7, 96), (16, 384), (34, 6144)."
    source := "IEEEContext docstring (Lib/_pydecimal.py:428-432); decimal docs, IEEEContext; IEEE 754-2008 Table 3.6"
    status := .proven, prop := ``IEEEContextExact, thm := some ``ieeeContextExact_proven
    notes := "Scope: an int argument (IEEE_CONTEXT_MAX_BITS is 512 on a 64-bit build); a float reaches ctx.prec = ... as a float and is refused there. Checked on 3.15.2: every bits in [-64, 600) gives the stated context or the stated ValueError." },
  { id := "decimal-ratio-exact-py", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.as_integer_ratio"]
    statement := "For every decimal, as_integer_ratio() in _pydecimal: a zero gives (0, 1); a coefficient of more than 4300 digits raises int(self._int)'s int/str-limit ValueError; every pair (n, d) it returns has d > 0, gcd(n, d) = 1 and n/d equal to the value exactly; within the limit it is the pair _decimal returns; a NaN raises ValueError('cannot convert NaN to integer ratio') and an infinity OverflowError('cannot convert Infinity to integer ratio')."
    source := "Decimal.as_integer_ratio docstring (Lib/_pydecimal.py:1022-1034: 'Express a finite Decimal instance in the form n / d ... When called on an infinity or NaN, raises OverflowError or ValueError respectively.'); Lib/_pydecimal.py:1021-1069"
    status := .proven, prop := ``RatioExactPy, thm := some ``ratioExactPy_proven
    notes := "pyRatio now mirrors the source's reduction (strip5 for the d5 loop at :1053-1055, trailing zero bits for (n & -n).bit_length() - 1 at :1060, d = 5**d5 << d2 at :1065) instead of a gcd; strip_ratio shows the loops leave n/d in lowest terms (the 5s stop only at a factor-free n, the 2s only at an odd n or d2 = 0), lowest_unique gives the C twin's gcd pair, and the value and lowest-terms facts then come from decimal-ratio-correct-c. Difftested (ratio_py, ratio_c) on 3.15.2." },
  { id := "decimal-lshift-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_decimal_lshift_exact"]
    statement := "For all ints n, e: _decimal_lshift_exact(n, e) is 0 for n == 0 and n * 10**e for e >= 0; for e < 0 it is the int r with r * 10**-e == n when 10**-e divides n and None otherwise, except that a nonzero n of more than 4300 digits makes str(abs(n)) raise the int/str-limit ValueError."
    source := "_decimal_lshift_exact docstring (Lib/_pydecimal.py:5756-5764: 'return n * 10**e if it's an integer, else None')"
    status := .proven, prop := ``LshiftExact, thm := some ``lshiftExact_proven
    notes := "pyDecimalLshiftExact (IntHelpers.lean) mirrors :5766-5774, the rstrip('0') count included; tz_iff shows that count is the power of ten dividing |n|. Wrong functions that fail it: always None for e < 0 (n = 300, e = -2 must give 3), n // 10**-e without the divisibility test (n = 1, e = -1 must give None), no str() limit (10**4301, e = -1 must raise). Checked on 3.15.2: 40,000 random cases of the statement, 10**4301 and -10**4301+1 with e = -1 raise, 10**4301 with e = 2 does not. Difftested (ih)." },
  { id := "decimal-sqrt-nearest-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_sqrt_nearest"]
    statement := "For all ints n, a: n <= 0 or a <= 0 raises ValueError('Both arguments to _sqrt_nearest should be positive.'); otherwise the Newton loop stops for every starting guess a and returns r with r*(r-1) < n <= r*(r+1), the integer closest to sqrt(n)."
    source := "_sqrt_nearest docstring (Lib/_pydecimal.py:5777-5782: 'Closest integer to the square root of the positive integer n. ... Any positive integer will do for a')"
    status := .proven, prop := ``SqrtNearestExact, thm := some ``sqrtNearestExact_proven
    notes := "sqrtLoop mirrors `while a != b: b, a = a, a--n//a>>1` with fuel n + a + 2, proved enough (sqrtLoop_good: every step lands at a guess m with m*(m+1) >= n, a too-large guess strictly decreases, the nearest integer is a fixed point, and the loop stops one pass after reaching it). Wrong functions that fail it: floor sqrt (n = 3 gives 1, but 3 > 1*2), ceil sqrt (n = 2 gives 2, but 2*1 is not < 2), returning a (a = 100, n = 3). Checked on 3.15.2: 40,000 random pairs. Difftested (ih)." },
  { id := "decimal-rshift-nearest-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_rshift_nearest"]
    statement := "For every int x and int shift >= 0, _rshift_nearest(x, shift) is the integer t nearest to x / 2**shift, a tie going to the even one (|x - t*2**shift| < 2**(shift-1), or equal with t even), negative x included; a negative shift raises ValueError('negative shift count')."
    source := "_rshift_nearest docstring (Lib/_pydecimal.py:5792-5794: 'return closest integer to x / 2**shift; use round-to-even in case of a tie')"
    status := .proven, prop := ``RshiftNearestExact, thm := some ``rshiftNearestExact_proven
    notes := "x & (b-1) is x % b and q & 1 is q % 2 for Python's unbounded two's complement. Wrong functions that fail it: x >> shift (x = 3, shift = 1 gives 1, odd at a tie), round half up (x = 1, shift = 1 gives 1), no negative-shift error. Checked on 3.15.2: 40,000 random cases. Difftested (ih)." },
  { id := "decimal-div-nearest-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_div_nearest"]
    statement := "For every int a and int b > 0, _div_nearest(a, b) is the integer nearest to a / b, a tie going to the even one. Outside the documented range: b == 0 raises ZeroDivisionError('division by zero'), and for b < 0 the result is floor(a/b) or floor(a/b) + 1, whichever is farther from a / b (a tie to the even one): _div_nearest(10, -5) == -1."
    source := "_div_nearest docstring (Lib/_pydecimal.py:5800-5802: 'Closest integer to a/b, a and b positive integers; rounds to even in the case of a tie')"
    status := .proven, prop := ``DivNearestExact, thm := some ``divNearestExact_proven
    notes := "divmod is Int.fdiv/Int.fmod (floor) for every sign of b. Every caller passes b > 0, so the b < 0 behaviour is not reachable from the decimal operations. Wrong functions that fail it: a // b (a = 3, b = 2), round half up (a = 1, b = 2), round-to-nearest for b < 0 ((10, -5) gives -1 in CPython, not -2). Checked on 3.15.2: 40,000 random pairs including negative and zero b. Difftested (ih)." },
  { id := "decimal-log10-lb-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_log10_lb"]
    statement := "For every positive int c of at most 4300 digits, _log10_lb(c) = r = floor(100*log10(c0)) where c0 is c cut to its leading digit (stated as 10**r <= c0**100 < 10**(r+1)), so 10**r <= c**100: a lower bound for 100*log10(c). c <= 0 raises ValueError('The argument to _log10_lb should be nonnegative.'); a longer c the int/str-limit ValueError of str(c)."
    source := "_log10_lb docstring (Lib/_pydecimal.py:6088: 'Compute a lower bound for 100*log10(c) for a positive integer c')"
    status := .proven, prop := ``Log10LbExact, thm := some ``log10LbExact_proven
    notes := "Scope: the default correction dict (no caller passes another). The table is checked against floor(100*log10(d)) for d = 1..9 by exact integer powers (corr_table), so an entry off by one fails. Wrong functions that fail it: 100*len(str(c)) (c = 1 gives 100), 100*(len(str(c))-1) (c = 9 gives 0, but 9**100 >= 10), no str() limit. Checked on 3.15.2: 40,000 random values. Difftested (ih)." },
  { id := "decimal-create-decimal-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.create_decimal", "Decimal._fix", "Decimal._fix_nan", "Decimal._isnan", "Decimal.__bool__",
              "Decimal._round_down", "Decimal._round_up", "Decimal._round_half_up", "Decimal._round_half_down",
              "Decimal._round_half_even", "Decimal._round_ceiling", "Decimal._round_floor", "Decimal._round_05up",
              "_dec_from_triple", "Context._raise_error"]
    statement := "For every context (prec >= 1) and flag state, create_decimal(num): a str with surrounding whitespace or an underscore signals ConversionSyntax (InvalidOperation raised when trapped, else flagged with NaN returned unfixed) without parsing; otherwise Decimal(num, context=self) runs, a NaN whose diagnostic is longer than prec - clamp signals ConversionSyntax the same way, and anything else is _fix(self) of its raw attributes; when those are a value d's (every str, int, Decimal, float, and tuple of int digits) the result is exactly fix(self, d) with its flags (decimal-fix-exact), and _fix over raw attributes equals fix exactly on a value's attributes."
    source := "create_decimal docstring, _pydecimal.py:4176-4179 ('Creates a new Decimal instance but using self as context. This method implements the to-number operation of the IBM Decimal specification.'); :4181-4190"
    status := .proven, prop := ``CreateDecimalExact, thm := some ``createDecimalExact_proven
    notes := "fixObj (CreateExact.lean) mirrors _fix, _fix_nan and the rounding functions over the raw _int string, as the tuple branch stores it unvalidated: (0, (1, True), 0) at prec 3 gives _int '1Tr' at exponent 2 with Inexact and Rounded, and under ROUND_UP int('1Tr') raises ValueError before any flag; fixObj_toPyObj proves it is fix on well-formed attributes (string slicing, _all_zeros, _exact_half and the digit tests against the arithmetic rounding). Scope: a bool _sign/_exp is modelled by its int value (the object identity shows only in as_tuple()). Wrong functions that fail it: skipping the whitespace check (' 1' would parse), skipping the diagnostic check ('NaN1234' at prec 3 would give NaN234), fixing with the default context or not at all ('12345' at prec 3 must be 1.23E+4), fixing the ConversionSyntax NaN. Checked on 3.15.2: the cases above, sNaN0001 -> sNaN1, 1.5 with FloatOperation, (0,(9,9,9,9),0) at prec 3 -> 1.00E+4, bool digits under clamp/subnormal/overflow contexts. Difftested (create). _decimal's create_decimal((0, (True,), 0)) is Decimal('1'): the bool-digit twin difference already recorded as decimal-pydecimal-tuple-bool-digits (duplicate, no new record)." },
  { id := "decimal-new-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__new__", "Context._raise_error"]
    statement := "For every context and flag state, Decimal(value, context): a str whose stripped, underscore-free text does not match _parser signals ConversionSyntax (InvalidOperation raised when trapped, else flagged, NaN returned); a matching numeral is sign * int(intpart+fracpart) * 10**(exp - len(fracpart)), the int-limit ValueError for an exponent (checked first) or a digit string of more than 4300 digits; an infinity spelling the signed infinity; a NaN its kind with payload int(diag) (more than 4300 digits raise); none of these touch the flags. An int is +-|n|E0 (str limit past 4300 digits), a Decimal is copied, a list or tuple of other than three items raises ValueError('Invalid tuple size in creation of Decimal from list or tuple.  The list or tuple should have exactly three elements.'), a three-item one gives the tuple branch's attributes with no flag (an infinity never iterates value[1]; the digits iterable is consumed one checked digit at a time, so an out-of-range digit raises the digit ValueError before the iterator's own exception, and once every yielded digit is valid the iterator's exception propagates), a float signals FloatOperation (raised when trapped, else flagged) and is then from_float's exact value, anything else raises TypeError or what its repr() raises."
    source := "__new__ docstring, _pydecimal.py:553-565 (string, tuple, int, Decimal and whitespace examples); decimal docs, FloatOperation ('Decimal(float) ... signals FloatOperation')"
    status := .proven, prop := ``NewExact, thm := some ``newExact_proven
    notes := "pyNew (Convert.lean) mirrors :574-700; the regex is pyMatch (Parse.lean), the tuple branch pyFromTuple (Tuple.lean, decimal-tuple-twins-agree-int-digits and its refutation), from_float fromFloatArg (decimal-from-float-exact). Scope: cls is Decimal; the _WorkRep branch is internal. Wrong functions that fail it: always raising on ConversionSyntax (Decimal('xyz', Context(traps=[])) is NaN with InvalidOperation flagged), no FloatOperation for floats, int(exp) without the limit (Decimal('1e' + '1'*4301) raises), rounding to the context (Decimal('1.23456', Context(prec=2)) keeps every digit), ignoring the length (Decimal((0, (1,))) and Decimal([0, (1,), 2, 3]) raise 'Invalid tuple size'), materialising value[1] before the sign/exponent checks or swallowing the iterator's exception (Decimal((0, g, 1)) with g yielding 1, 2 then raising KeyError raises that KeyError; with g yielding 'x' first, the digit ValueError), iterating value[1] for an infinity (Decimal((0, g, 'F')) is Infinity). Checked on 3.15.2: those, (), [1, [2, 3], -1], (2, g, 1) (sign ValueError first), (0, 5, 1) ('int' object is not iterable), (0, g, 'x') (the iterator's KeyError before the exponent check), and Decimal(1.5) with FloatOperation trapped. Difftested (new_py, create; create now draws 2-, 4-, 0-item lists and tuples and digit iterators that raise)." },

  { id := "decimal-ilog-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ilog"]
    statement := "For all ints x, M, L, _ilog(x, M, L) never hangs: for x > 0 and M > 0 (any L) the argument reduction stops with a pair (y, R), R >= 0, that fails the loop condition, has the sign of x - M and, when negative, 2|y| < (2M-1)*2**R, and the result is the Taylor part on that pair; M <= 0 raises _sqrt_nearest's ValueError('Both arguments to _sqrt_nearest should be positive.') in the first pass, as does x <= 0 for L >= 0. After the loop an M of more than 4300 digits raises the int/str-limit ValueError of len(str(M)), L = 0 raises ZeroDivisionError('division by zero'), and for L > 0 the result is an int; _ilog(M, M, L) == 0 for M > 0, L > 0."
    source := "invariant (termination, exceptions); _ilog docstring (Lib/_pydecimal.py:5808-5815: 'Given positive integers x and M, return an integer approximation to M * log(x/M)')"
    status := .proven, prop := ``IlogExact, thm := some ``ilogExact_proven
    notes := "pyIlog/ilogLoop/ilogTaylor (ExpLog.lean) mirror :5837-5853 (the loop condition with << and >>, the argument order of the nested _div_nearest/_sqrt_nearest/_rshift_nearest call, T = -int(-10*len(str(M))//(3*L)), the range(T-1, 0, -1) fold). Fuel ilogFuel is proved enough (ilogLoop_ok): each pass has M + t >= 1, s >= 1, and (2|y'|-1)(M+1) <= 4M|y|, so |y'| <= 2|y| and, once R > L, 4|y| // 2**(R-L) drops by one per pass. The main-path result is pinned by decimal-ilog-values (exact values and the exp(log x) cross-check); the docstring's error bounds (22 and 15 for L = 8) are not stated, the model having no real logarithm. Wrong functions that fail it: no argument reduction (x = 10**6, M = 1 leaves y = 999999, which meets the loop condition), returning 0 (_ilog(1, 2) is -1 = ilogTaylor on (y, R)), raising for x > M or not raising for M = 0, no str() limit (M = 10**4300, x = 10**4301 raises), not raising for L = 0 (the term count divides by 3*L). Checked on 3.15.2: 30,000 random triples (L in 8, 0, 1, 2, -1, -2, -7, -100, 30; M and x of either sign), the loop facts on a copy of :5837-5844. Difftested (el)." },
  { id := "decimal-log10-memoize-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_Log10Memoize.__init__", "_Log10Memoize.getdigits"]
    statement := "_Log10Memoize() caches the 47 digits 2302585...4886; for every cached digit string and every int p, getdigits(p) raises ValueError('p should be nonnegative') for p < 0 with the cache unchanged; for p < len(cache) it is int(cache[:p+1]) with the cache unchanged (the value of the first p+1 digits for a cache of at most 4300 ASCII digits, so getdigits(p) on a new instance is int('2302585...'[:p+1]) for 0 <= p <= 46); otherwise its while-True loop stops (an exception from it propagates with the cache unchanged; from p >= 4295 on, _ilog raises the int/str-limit ValueError of len(str(M)) for M = 10**(p+extra+2)), and on success the cache becomes digits.rstrip('0')[:-1] before int(cache[:p+1]) is taken."
    source := "getdigits docstring (Lib/_pydecimal.py:5941-5944: 'Given an integer p >= 0, return floor(10**p)*log(10)'); the ValueError at :5949-5950; invariant (termination)"
    status := .proven, prop := ``GetdigitsExact, thm := some ``getdigitsExact_proven
    notes := "getdigits (ExpLog.lean) mirrors :5949-5966 on the cache as EStateM state (an exception keeps the state, as self.digits is assigned before int()); getdigitsLoop mirrors :5956-5962 (digits[-extra:] != '0'*extra as a drop of the last extra characters), with fuel 1500 proved enough (getdigitsLoop_noFuel: once p + extra + 2 >= 4300 an iteration raises, by decimal-ilog-exact). The digits of a recomputed cache are pinned by decimal-log10-memoize-values (exact misses and the agreement of the stored constant with the class's own recomputation). Wrong functions that fail it: int(cache) without the slice (getdigits(3) is 2302), accepting p = -1, raising for p = 0, recomputing a cached p (the cache must stay as it was), not assigning the cache before int() (it must hold the new digits), a loop that never stops for large p (getdigits(4295) raises ValueError). Checked on 3.15.2: all p <= 46 on a new instance, 3,000 random (cache prefix, p) pairs against the statement (the recomputation on a copy of :5956-5962), p = 4295, 4296, 5000 raise with the cache unchanged. Difftested (el, getdigits and every caller with the cache state)." },
  { id := "decimal-ilog-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ilog"]
    statement := "_ilog returns exactly CPython 3.15.2's values on 7 inputs that run every part of the body (x > M, x < M, x/M near 10, x = M+1, L = 2, M = 7, x = M/3), e.g. _ilog(2*10**20, 10**20) == 69314718055994530942; and _iexp(_ilog(x, 10**20), 10**20) is within 40 of x for x in 2e20, 5e19, 1e21-1, 1e20+1 (exp(log x) = x)."
    source := "_ilog docstring (Lib/_pydecimal.py:5808-5816: 'an integer approximation to M * log(x/M)'), checked through the inverse _iexp; exact values from CPython 3.15.2"
    status := .proven, prop := ``IlogValues, thm := some ``ilogValues_proven
    notes := "Decided by the kernel (decide +kernel) on the mirror pyIlog. Wrong functions that fail it, each checked on 3.15.2 against a copy of :5837-5853: the sign-flipped Taylor step w = _div_nearest(M, k) + _div_nearest(yshift*w, M) and a reduction that zeroes y in one pass (both named by review), w*y // M at the end, one Taylor term fewer, yshift = y >> R (floor), and _rshift_nearest dropped from the sqrt argument. The cross-check is independent of the mirror: an _ilog off by more than ~40 units fails it whatever its structure. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-log10-memoize-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_Log10Memoize.__init__", "_Log10Memoize.getdigits"]
    statement := "The 47-digit constant _Log10Memoize.__init__ stores is what the class itself recomputes: the getdigits while-True loop for p = 46 returns digits beginning with it, and for every 0 <= p <= 46 getdigits(p) from an empty cache returns the same int as from a new instance. Cache misses return digits and leave an exact cache: getdigits(10) on '2302' returns 23025850929 and leaves '230258509299'; getdigits(60) on a new instance returns the 61-digit int and leaves a 63-digit cache that extends the old one; getdigits(0) on '' returns 2 and leaves '230'."
    source := "getdigits docstring (Lib/_pydecimal.py:5941-5944: 'return floor(10**p)*log(10)') and the comment at :5946-5948 ('the stored digits should always be correct'); exact values from CPython 3.15.2"
    status := .proven, prop := ``Log10MemoValues, thm := some ``log10MemoValues_proven
    notes := "Decided by the kernel on the mirrors getdigits/getdigitsLoop/pyIlog. Wrong functions that fail it: any other 47-digit constant (e.g. ending ...4887, named by review: the recomputation for p = 46 disagrees), a loop calling _ilog(M, M) instead of _ilog(10*M, M) (named by review: every miss raises int('')'s ValueError), breaking after the first pass without the trailing-zero test, a cache assignment without rstrip('0')[:-1] (the cache after the miss is pinned), recomputing p+1 digits only. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-iexp-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_iexp"]
    statement := "For all ints x, M, L, _iexp(x, M, L) raises, in source order, ValueError('negative shift count') for L < 0 (x<<L), ZeroDivisionError('division by zero') for M = 0, the int/str-limit ValueError of len(str(M)) for an M of more than 4300 digits, ZeroDivisionError for L = 0 (//(3*L)), and returns an int for every other input (x and M of either sign, no fuel); _iexp(0, M, L) == M for M > 0, L > 0 (exp(0) = 1)."
    source := "invariant (exceptions, totality); _iexp docstring (Lib/_pydecimal.py:5971-5974: 'Given integers x and M, M > 0 ... compute an integer approximation to M*exp(x/M)')"
    status := .proven, prop := ``IexpExact, thm := some ``iexpExact_proven
    notes := "pyIexp (ExpLog.lean) mirrors :5970-6005 (R = _nbits((x<<L)//M) with _nbits = int.bit_length on |q|, T, the range(T-1, 0, -1) Taylor fold with Mshift = M<<R, the range(R-1, -1, -1) squaring fold). Values: decimal-iexp-values. Wrong functions that fail it: raising for M < 0 (it returns), not raising for L = 0, returning x for x = 0. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-iexp-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_iexp"]
    statement := "_iexp returns exactly CPython 3.15.2's values on 7 inputs (e, 1/e, exp(2.3), x = 1, x = -10**17, M = 7, L = 3 with M = 10**20 unless stated), e.g. _iexp(10**20, 10**20) == 271828182845904523535; and _iexp(a)*_iexp(b)//M is within 30 of _iexp(a+b) for (1e20, 1e20), (1e20, -1e20), (2.3e20, -1e17) at M = 10**20 (exp(a)exp(b) = exp(a+b))."
    source := "_iexp docstring (Lib/_pydecimal.py:5971-5974, 'approximation to M*exp(x/M)'), checked through the functional equation; exact values from CPython 3.15.2"
    status := .proven, prop := ``IexpValues, thm := some ``iexpValues_proven
    notes := "Decided by the kernel on pyIexp. Wrong functions that fail it, each checked against a copy of :5970-6005: R = _nbits(x//M) (no <<L), Mshift - y in the Taylor step, no squaring stage, y*(y-Mshift) in the squaring stage. The functional-equation check is independent of the mirror. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dlog10-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog10"]
    statement := "For all ints c, e, p and every _log10_digits cache, with P = p+2: a c of more than 4300 digits raises the int/str-limit ValueError (cache unchanged); P <= 0 returns an int without reading the cache; for P > 0, c <= 0 raises _sqrt_nearest's ValueError (inside _ilog) and P >= 4300 the int/str-limit ValueError of _ilog's len(str(M)), both with the cache unchanged; otherwise _log10_digits(P) runs after _ilog: its exception propagates with the cache it leaves, a zero result raises ZeroDivisionError, any other gives an int with that cache."
    source := "invariant (exceptions, call order, cache threading); _dlog10 docstring (Lib/_pydecimal.py:5856-5858: 'c > 0, p >= 0')"
    status := .proven, prop := ``Dlog10Exact, thm := some ``dlog10Exact_proven
    notes := "pyDlog10 (ExpLog.lean) mirrors :5855-5887 with the cache as EStateM state. For c > 0 the rescaled c stays positive (10**-k has at most len(str(c)) digits, dlogScale_facts), so _ilog never sees a non-positive argument. Values: decimal-dlog10-values. The docstring's 'error of at most 1' is not stated (no real log10 in the model). Wrong functions that fail it: reading the cache for P <= 0 (state must be unchanged), calling _log10_digits before _ilog (the c <= 0 error must leave the cache), not raising for c = 0. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dlog10-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog10"]
    statement := "_dlog10 returns exactly CPython 3.15.2's values and caches on 6 inputs from a new instance: log10(2) at p = 20, 0.005 (f < 0), 123456789e5 (k < 0), the P <= 0 arm twice, p = 50, which extends the cache to 54 digits, and 123456789987654321987654321 at p = 5 (k = -19, the dropped digits round c up)."
    source := "_dlog10 docstring (Lib/_pydecimal.py:5856-5858, '10**p * log10(c*10**e)'); exact values from CPython 3.15.2"
    status := .proven, prop := ``Dlog10Values, thm := some ``dlog10Values_proven
    notes := "Decided by the kernel on pyDlog10/pyIlog/getdigits. Wrong functions that fail it, checked against a copy of :5855-5887: log_tenpower = 0, p += 1 instead of 2, k = e+p+f, log_d not divided by log_10. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dlog-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog"]
    statement := "For all ints c, e, p and every cache, with P = p+2, f = e+l-(e+l >= 1), extra = len(str(abs(f)))-1: a c of more than 4300 digits raises the int/str-limit ValueError; for P > 0, c <= 0 raises _sqrt_nearest's ValueError and P >= 4300 _ilog's int/str-limit ValueError (log_d first, cache unchanged); then f = 0 and P+extra < 0 return an int without reading the cache, an f of more than 4300 digits raises the int/str-limit ValueError, and otherwise _log10_digits(P+extra) runs: its exception propagates with its cache, else an int is returned with its cache."
    source := "invariant (exceptions, call order, cache threading); _dlog docstring (Lib/_pydecimal.py:5890-5892: 'c > 0')"
    status := .proven, prop := ``DlogExact, thm := some ``dlogExact_proven
    notes := "pyDlog/dlogD (ExpLog.lean) mirror :5889-5931 (dlogD is the log_d block :5904-5916, factored without change). Wrong functions that fail it: calling _log10_digits when f = 0, or when P+extra < 0 (a cache read would raise for negative arguments and change state), not raising for c <= 0. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dlog-one", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog"]
    statement := "ln(1) = 0: for every n >= 0 (10**n of at most 4300 digits), every p with p+2 < 4300 and every cache, _dlog(10**n, -n, p) == 0 and the cache is unchanged."
    source := "_dlog docstring (Lib/_pydecimal.py:5890-5891, '10**p * log(c*10**e)'), at the one point where the exact value is an int"
    status := .proven, prop := ``DlogOne, thm := some ``dlogOne_proven
    notes := "Proved from the body: f = 0 (e+l = 1), the rescaled c is exactly 10**P, and _ilog(M, M) = 0 (decimal-ilog-exact). Wrong functions that fail it: an off-by-one in f (f = e+l), k = e+p+f, f_log_ten taken for f = 0. Checked on 3.15.2 for n < 30, p in -4..29. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dlog-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog"]
    statement := "_dlog returns exactly CPython 3.15.2's values (cache unchanged) on 8 inputs from a new instance: ln 2, ln 0.3, ln 10**30, the P <= 0 arm, 5e-40 at p = -1, ln 3 at p = 50, 33e961367 (extra = 6) 5e-4000 at p = -6 (P+extra < 0), and 61436055491008265073e-36 at p = 5 (k < 0, c rounded up)."
    source := "_dlog docstring (Lib/_pydecimal.py:5890-5891); exact values from CPython 3.15.2"
    status := .proven, prop := ``DlogValues, thm := some ``dlogValues_proven
    notes := "Decided by the kernel. Wrong functions that fail it, checked against a copy of :5889-5931: f_log_ten negated, extra = len(str(abs(f))) (33e961367), f_log_ten = f when P+extra < 0 (5e-4000), p += 1. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dexp-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dexp"]
    statement := "For all ints c, e, p and every cache, with q = p+2+max(0, e+len(str(c))-1): a c of more than 4300 digits raises the int/str-limit ValueError; q < 0 raises ValueError('p should be nonnegative') from _log10_digits(q), cache unchanged; otherwise _log10_digits(q) runs: its exception propagates with its cache, a zero result raises ZeroDivisionError (divmod), and with that cache p+2 < 0 is outside the int model (10**(p+2) is a float), p+2 >= 4300 raises _iexp's int/str-limit ValueError, and every other input returns a pair of ints."
    source := "invariant (exceptions, call order, cache threading); _dexp docstring (Lib/_pydecimal.py:6008-6019)"
    status := .proven, prop := ``DexpExact, thm := some ``dexpExact_proven
    notes := "pyDexp (ExpLog.lean) mirrors :6007-6041 (cshift by c*10**shift or c//10**-shift, divmod, the remainder reduced by 10**extra, _iexp at M = 10**(p+2), _div_nearest(..., 1000)). Scope: p+2 < 0 (callers pass p >= 1). Wrong functions that fail it: not raising for q < 0, reading the cache before len(str(c)), raising for negative c (it returns). Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dexp-zero", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dexp"]
    statement := "exp(0) = 1: for every e, every p with 1 <= p and p+2 < 4300, and every cache on which _log10_digits(q) returns a non-zero lg, _dexp(0, e, p) == (10**(p-1), 1-p), with the cache _log10_digits left."
    source := "_dexp docstring (Lib/_pydecimal.py:6008-6019: d*10**f approximates exp(c*10**e) with p digits)"
    status := .proven, prop := ``DexpZero, thm := some ``dexpZero_proven
    notes := "Proved from the body: quotient and remainder are 0, _iexp(0, M) = M (decimal-iexp-exact), _div_nearest(10**(p+2), 1000) = 10**(p-1). Wrong functions that fail it: exponent quot-p+2, no _div_nearest by 1000, p not increased by 2. Checked on 3.15.2 for p in 1..39, e in -10..9. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dexp-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dexp"]
    statement := "_dexp returns exactly CPython 3.15.2's values on 6 inputs from a new instance: e and 1/e at p = 20, exp(2.3), exp(5e-30) (shift < 0), exp(12300) (extra = 4) e at p = 50, which extends the cache to 54 digits, and -95051248284724311135e-33 at p = 10 (shift = -18, cshift floored to -96)."
    source := "_dexp docstring (Lib/_pydecimal.py:6008-6019); exact values from CPython 3.15.2"
    status := .proven, prop := ``DexpValues, thm := some ``dexpValues_proven
    notes := "Decided by the kernel. Wrong functions that fail it, checked against a copy of :6007-6041: the remainder not divided by 10**extra, exponent quot-p+2, extra = 0, a floor instead of _div_nearest by 1000. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-ilog-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ilog"]
    statement := "For all ints x > 0, M > 0 (M within the int/str limit) and every int L: L = 0 raises ZeroDivisionError('division by zero') from //(3*L); for L != 0 the argument reduction from (x-M, 0) ends at some (y, R) (IlogRed: while (R <= L and abs(y) << L-R >= M) or (R > L and abs(y) >> R-L >= M), y = _div_nearest((M*y) << 1, M + _sqrt_nearest(M*(M+_rshift_nearest(y, R)), M)), R += 1), and for every such end, with yshift = _rshift_nearest(y, R) and T = -int(-10*len(str(M))//(3*L)) (T <= 0 when L < 0): T = 0 raises _div_nearest(M, 0)'s ZeroDivisionError; otherwise w = _div_nearest(M, T) taken through exactly the steps w = _div_nearest(M, k) - _div_nearest(yshift*w, M) for k = T-1, ..., 1 (none when T <= 1), _ilog(x, M, L) == _div_nearest(w*y, M)."
    source := "the body itself (Lib/_pydecimal.py:5837-5853), relative to _div_nearest, _rshift_nearest and _sqrt_nearest; _ilog docstring precondition 'Given positive integers x and M' (:5811)"
    status := .proven, prop := ``IlogBody, thm := some ``ilogBody_proven
    notes := "IlogRed, IlogGo, ilogTw, ilogT (ExpLogBody.lean) are written from the source independently of ilogLoop/ilogTaylor (dn is _div_nearest's value). Proof: a successful ilogLoop run is an IlogRed derivation and IlogRed is deterministic (ilogLoop_red, ilogLoop_det), and the foldlM over downFrom T is ilogTw (T-1). Wrong functions that fail it, each a copy of :5807-5853 checked on 3.15.2 against the statement with inputs x in [M/1000, 1e5*M]: one Taylor term more, range(T, 0, -1) (named by review; x = 76624, M = 7, L = 3), one fewer, range(T-2, 0, -1) (2827363, 100, 8), yshift = y >> R (492709, 7, 3), loop condition R < L (2.6e25, 3e20, 3), w = M // T (158535, 3, 2). L is no longer assumed positive (review): the term count from abs(L) (named by review) gives _ilog(1, 10, -1) = -19 where the source and the statement give 1 (T = -6, no Taylor step), checked on 3.15.2 in a subprocess; decimal-ilog-neg-l pins it." },
  { id := "decimal-ilog-neg-l", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_ilog"]
    statement := "_ilog with L < 0, as on CPython 3.15.2: T = -int(-10*len(str(10))//(3*-1)) = -6; _ilog(1, 10, -1) == 1, _ilog(1, 10, -10) raises ZeroDivisionError('division by zero') (T = 0), _ilog(5, 10, -3) == 2, _ilog(123, 100, -2) == -4."
    source := "values printed by python3 3.15.2 (_pydecimal._ilog)"
    status := .proven, prop := ``IlogNegL, thm := some ``ilogNegL_proven
    notes := "Value pins of the L < 0 branch of IlogBody, decided by the kernel on the model. The abs(L) term-count mutant prints -19 for _ilog(1, 10, -1)." },
  { id := "decimal-iexp-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_iexp"]
    statement := "For every int x, every M > 0 within the int/str limit and every L > 0, with R = _nbits((x<<L)//M), T = -int(-10*len(str(M))//(3*L)) and Mshift = M<<R: y = _div_nearest(x, T) taken through exactly the T-1 Taylor steps y = _div_nearest(x*(Mshift + y), Mshift*i) for i = T-1, ..., 1 and then the R steps y = _div_nearest(y*(y + (M<<(k+2))), M<<(k+2)) for k = R-1, ..., 0 gives _iexp(x, M, L) == M + y."
    source := "the body itself (Lib/_pydecimal.py:5991-6005), relative to _div_nearest; _iexp docstring precondition 'M > 0' (:5971)"
    status := .proven, prop := ``IexpBody, thm := some ``iexpBody_proven
    notes := "iexpTay, iexpSq, iexpR (ExpLogBody.lean) are explicit recursions over the source ranges, independent of the mirror's folds. Wrong functions that fail it, each a copy of :5970-6005 checked on 3.15.2 against the statement with |x| <= 3M: one Taylor term more, range(T, 0, -1) (named by review; x = 5, M = 7, L = 2), range(T-2, 0, -1) (-1413, 1000, 8), the expansion over range(R-2, -1, -1) (2361, 1000, 8), Mshift = M<<(k+1) (-578368, 10**6, 2)." },
  { id := "decimal-getdigits-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_Log10Memoize.getdigits"]
    statement := "For every p >= 0 and every cache st with len(st) <= p: whenever the while-True loop from extra = 3 ends with digits d (GdRuns: each pass takes M = 10**(p+extra+2), digits = str(_div_nearest(_ilog(10*M, M), 100)), breaks when digits[-extra:] != '0'*extra and otherwise continues with extra + 3, any number of passes), getdigits(p) leaves the cache d.rstrip('0')[:-1] and returns int of its first p+1 characters. getdigits(409) is such a two-pass miss: its first pass (extra = 3) ends in '000', the second ends in '000278', and from a new instance it returns CPython 3.15.2's 410-digit int and leaves its 412-digit cache."
    source := "the body itself (Lib/_pydecimal.py:5952-5966), relative to _ilog, _div_nearest, str and int; exact values from CPython 3.15.2"
    status := .proven, prop := ``GetdigitsBody, thm := some ``getdigitsBody_proven
    notes := "GdRuns (ExpLogBody.lean) is an inductive relation over passes, independent of getdigitsLoop and its fuel (gdRuns_loop: once p+extra+2 >= 4300 a pass raises, so 1500 is enough). The two-pass instance is decimal-getdigits-two-pass. Wrong functions that fail it, each a copy of the class checked on 3.15.2 against the statement from an empty cache: breaking unconditionally after the first pass (named by review; p = 409), extra += 1 (p = 409), testing only digits[-1] (p = 16), the cache without [:-1] (p = 409), extra starting at 2 (p = 409). 409 is the only p < 1200 whose first pass ends in '000'." },
  { id := "decimal-getdigits-two-pass", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_Log10Memoize.getdigits"]
    statement := "getdigits(409) runs the while loop twice: str(_div_nearest(_ilog(10*M, M), 100)) for M = 10**414 ends in '000', GdRuns 409 3 holds of the second pass's digits (ending '000278'), and getdigits(409) on a new instance returns exactly CPython 3.15.2's 410-digit int and cache."
    source := "the continuation of the while loop (Lib/_pydecimal.py:5960-5962); exact values from CPython 3.15.2"
    status := .proven, prop := ``GetdigitsTwoPass, thm := some ``getdigitsTwoPass_proven
    notes := "Decided by the kernel. Makes decimal-getdigits-body non-vacuous on the continuation: a getdigits that breaks after the first pass leaves a 409-character cache and returns a 409-digit int. Checked on 3.15.2." },
  { id := "decimal-dlog10-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog10"]
    statement := "For all ints c (within the int/str limit), e, p and every cache, with P = p+2, f = e+l-(e+l >= 1), M = 10**P: P <= 0 gives _div_nearest(_div_nearest(f, 10**-P), 100) with the cache unchanged; for P > 0, with c' = c*10**k for k = e+P-f >= 0 and c' = _div_nearest(c, 10**-k) for k < 0, whenever _ilog(c', M) returns log_d and _log10_digits(P) then returns a non-zero log_10 leaving cache s', _dlog10(c, e, p) == _div_nearest(f*M + _div_nearest(log_d*M, log_10), 100) with cache s'."
    source := "the body itself (Lib/_pydecimal.py:5862-5887), relative to _ilog and _log10_digits"
    status := .proven, prop := ``Dlog10Body, thm := some ``dlog10Body_proven
    notes := "scaleOf and dn (ExpLogBody.lean, ExpLogPins.lean) name each rounding site. Wrong functions that fail it, each a copy of :5855-5887 checked on 3.15.2 against the statement: c = c // 10**-k at :5877 (named by review; c = 88969395937020607716, e = -41, p = 1, and the pin 123456789987654321987654321 at p = 5 in decimal-dlog10-values), a floored final division by 100 (7588971249, -37, 1), log_d*M // log_10 (8.7e49, 20, 5), f // 10**-p in the P <= 0 arm (8, 1496, -3)." },
  { id := "decimal-dlog-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dlog"]
    statement := "For all ints c (within the int/str limit), e, p and every cache, with P = p+2, f = e+l-(e+l >= 1): let log_d be _ilog(c', 10**P) for P > 0, with c' = c*10**k for k = e+P-f >= 0 and c' = _div_nearest(c, 10**-k) for k < 0, else 0; for every such log_d, f = 0 gives _div_nearest(log_d, 100) with the cache unchanged; for f != 0 (within the limit), extra = len(str(abs(f)))-1, P+extra < 0 gives the same, and whenever _log10_digits(P+extra) returns d leaving s', _dlog(c, e, p) == _div_nearest(_div_nearest(f*d, 10**extra) + log_d, 100) with cache s'."
    source := "the body itself (Lib/_pydecimal.py:5896-5931), relative to _ilog and _log10_digits"
    status := .proven, prop := ``DlogBody, thm := some ``dlogBody_proven
    notes := "Wrong functions that fail it, each a copy of :5889-5931 checked on 3.15.2 against the statement: c = c // 10**-k at :5910 (named by review; 61436055491008265073e-36 at p = 5, also pinned in decimal-dlog-values), f*d // 10**extra (44, 26, 1), extra = len(str(abs(f))) (269120, 24, -1), p + extra > 0 (477583, -29, -3 from an empty cache: the original reads _log10_digits(0) and fills the cache)." },
  { id := "decimal-dexp-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dexp"]
    statement := "For all ints c (within the int/str limit), e, p with 0 <= p+2 and every cache, with P = p+2, extra = max(0, e+len(str(c))-1), q = P+extra, shift = e+q and cshift = c*10**shift for shift >= 0, else the floor c // 10**-shift: whenever _log10_digits(q) returns a non-zero lg leaving s' and _iexp(_div_nearest(cshift mod lg, 10**extra), 10**P) returns r, _dexp(c, e, p) == (_div_nearest(r, 1000), cshift // lg - P + 3) with cache s'."
    source := "the body itself (Lib/_pydecimal.py:6022-6041), relative to _log10_digits and _iexp"
    status := .proven, prop := ``DexpBody, thm := some ``dexpBody_proven
    notes := "Wrong functions that fail it, each a copy of :6007-6041 checked on 3.15.2 against the statement: cshift = _div_nearest(c, 10**-shift) at :6034 (named by review; -95051248284724311135e-33 at p = 10, also pinned in decimal-dexp-values), rem // 10**extra (-896, 0, 2), exponent quot-p+2 (-9, -23, 5), _iexp(...) // 1000 (-56984, -44, 5)." },
  { id := "decimal-dpower-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dpower"]
    statement := "For all ints xc, xe, yc, ye, p and every cache, with b = len(str(abs(yc)))+ye: a yc of more than 4300 digits raises the int/str-limit ValueError; then _dlog(xc, xe, p+b+1) runs first and its exception propagates with its cache; on its result pc == 0 returns (10**(p-1)+1, 1-p) when (len(str(xc))+xe >= 1) == (yc > 0) and (10**p-1, -p) otherwise (p < 1, resp. p < 0, is outside the int model), without another cache access; pc != 0 calls _dexp(pc, -(p+1), p+1), whose exception propagates with its cache, and returns (_div_nearest(coeff, 10), exp+1)."
    source := "invariant (exceptions, call order, cache threading); _dpower docstring (Lib/_pydecimal.py:6044-6056) and the comment at :6074-6075 ('we prefer a result that isn't exactly 1')"
    status := .proven, prop := ``DpowerExact, thm := some ``dpowerExact_proven
    notes := "pyDpower (ExpLog.lean) mirrors :6043-6083. The pc == 0 values are stated exactly (neither is 10**(p-1) * 10**(1-p) = 1, and for p >= 1 both lie in [10**(p-1), 10**p], the docstring's range). Wrong functions that fail it: swapped pc == 0 arms, returning exactly 1, the coefficient not divided by 10. Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-dpower-values", pyFile := "Lib/_pydecimal.py"
    pyFns := ["_dpower"]
    statement := "_dpower returns exactly CPython 3.15.2's values (cache unchanged) on 8 inputs from a new instance: 2**10, 2**0.1, 0.3**-2.5, 5**3, 2**1e-40 and 2**-1e-40 (the pc == 0 arm both ways), 1.1**700 and 0.99**30.8."
    source := "_dpower docstring (Lib/_pydecimal.py:6044-6056); exact values from CPython 3.15.2"
    status := .proven, prop := ``DpowerValues, thm := some ``dpowerValues_proven
    notes := "Decided by the kernel. Wrong functions that fail it, checked against a copy of :6043-6083: swapped pc == 0 arms, no _div_nearest(coeff, 10)/exp += 1, b without ye, pc floored instead of _div_nearest (0.99**30.8). Checked on 3.15.2 (scratch smoke: every exception path and value). Difftested (el, 3 seeds x 17,000, with the cache state)." },
  { id := "decimal-sqrt-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.sqrt", "Context.sqrt"]
    statement := "For every context (prec >= 1) and operand: NaNs give the quiet NaN (InvalidOperation first for sNaN); +Infinity gives itself; a zero of either sign gives _dec_from_triple(sign, '0', exp // 2)._fix(context) in the caller's context (the exponent clamped into [Etiny, Emax or Etop], Clamped when it moved); -Infinity and every negative non-zero value are _raise_error(InvalidOperation, 'sqrt(-x), x > 0'); a positive coefficient over the int/str limit raises _WorkRep's ValueError; every other positive value is, with P = prec+1, the base-100 decomposition (C = co*10, l = len//2+1 for an odd exponent, else C = co, l = (len+1)//2), shift = P - l, C' = C*100**shift or C // 100**-shift (exact iff the remainder is 0), n the integer square root of C' (n*n <= C' < (n+1)**2), then n // 10**shift or n * 10**-shift at exponent exp//2 when exact and n*n == C', else n (plus 1 when n % 5 == 0) at exp//2 - shift, str(n) (int/str limit) and _fix on a ROUND_HALF_EVEN copy of the context; Context.sqrt(a) is a.sqrt(context=self) for a Decimal, converts an int (int/str limit) and refuses a tuple or any other object with the formatted TypeError."
    source := "sqrt comments (Lib/_pydecimal.py:2781-2878, 'n = floor(sqrt(c)) using Newton's method', the exactness and last-digit trick at :2812-2818); Context.sqrt (:5544-5574)"
    status := .proven, prop := ``SqrtExact, thm := some ``sqrtExact_proven
    notes := "sqrtD/sqrtCore (Power.lean) mirror :2781-2878. Newton's loop (:2846-2854) is stated by what it computes: sqrtNewton_isqrt proves that from n = 10**P, any start at or above the integer square root s of a c >= 1, every step stays >= s (newton_ge, the integer AM-GM inequality) and drops while n > c//n, so the loop ends with s within the fuel 10**P + 2 (sqrt_rescaled: 1 <= C' < 100**P, from sqrt_base100: 100**(l-1) <= C < 100**l). That the final _fix gives the correctly rounded square root (the comment at :2803-2818) is NOT proven. Model fix: the negative operand now raises InvalidOperation('sqrt(-x), x > 0') (it was the generic InvalidOperation). Wrong functions, each a copy of _pydecimal.py run in a subprocess on 3.15.2 against a Python oracle of this statement (4,000 random operands and contexts: value, flags, exception and message; the unmutated source has 0 mismatches), all rejected: Newton started at 10**(prec-1) (sqrt(3.610E+31) at prec 1 gives 1E+15, the statement 6E+15), no n % 5 nudge (same input loses Inexact), the exact case without e += shift (sqrt(1.024000E-27) prec 5: 3.200E-16 vs 3.200E-14), the zero exponent rounded up (sqrt(-0E-17) prec 9 loses Clamped), a changed trap message, keeping the caller's rounding (7E+15 under ROUND_UP vs 6E+15); Context.sqrt: a.sqrt() without the context, Decimal(0), a.exp. Difftested (decimal_pow_diff.py)." },
  { id := "decimal-ln-exp-bound-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._ln_exp_bound"]
    statement := "For every finite operand (any sign; the body reads only the exponent and the digits), in source order: adj = exp + len(int) - 1; adj >= 1 gives len(str(adj*23//10)) - 1, adj <= -2 gives len(str((-1-adj)*23//10)) - 1 (str() with the int/str limit); otherwise _WorkRep's int() limit, then adj == 0 gives len(num) - len(den) - (num < den) for num = str(c - 10**-e), den = str(c) and Python's string order (list order on characters), adj == -1 gives e + len(str(10**-e - c)) - 1; an infinity or NaN raises TypeError."
    source := "_ln_exp_bound (Lib/_pydecimal.py:3232-3254); str/len/< on str as Python defines them"
    status := .proven, prop := ``LnExpBoundBody, thm := some ``lnExpBoundBody_proven
    notes := "lnExpBound (Power.lean) mirrors :3232-3254; the statement is written over strOf/strI (str of an int with the limit) and core List order, independently of the mirror (strLt_eq proves the model's string comparison is that order). The docstring's bound (ln(self) >= 10**r) is NOT stated: no real logarithm in the model. Wrong functions, each a copy of _pydecimal.py run in a subprocess on 3.15.2 against a Python oracle of this statement (5,000 operands, 60% with adj in {-1, 0}; 0 mismatches unmutated), all rejected: 22//10 for 23//10 (1.001E+45 gives 1, the statement 2), (-adj)*23//10 (0.0000342623: 1 vs 0), num > den for num < den (2.58176: 0 vs -1), e + len(...) without the - 1 (0.1: 0 vs -1). (num <= den is equivalent: num == den never happens.)" },
  { id := "decimal-log10-exp-bound-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._log10_exp_bound"]
    statement := "For every finite operand, in source order: adj >= 1 gives len(str(adj)) - 1, adj <= -2 gives len(str(-1-adj)) - 1; otherwise _WorkRep's int() limit, then adj == 0 gives len(num) - len(den) - (num < den) + 2 for num = str(c - 10**-e), den = str(231*c), adj == -1 gives len(num) + e - (num < '231') - 1 for num = str(10**-e - c); every str() with the int/str limit; an infinity or NaN raises TypeError."
    source := "_log10_exp_bound (Lib/_pydecimal.py:3307-3335)"
    status := .proven, prop := ``Log10ExpBoundBody, thm := some ``log10ExpBoundBody_proven
    notes := "log10ExpBound (Power.lean) mirrors :3307-3335; statement over strOf/strI and core List order. The docstring's bound is NOT stated. Wrong functions on 3.15.2 (as for _ln_exp_bound), all rejected: len(str(adj)) without - 1 (-5.70E+69: 2 vs 1), str(-adj) (1.00E-10: 1 vs 0), + 1 for + 2 (2.58176: -2 vs -1), str(23*c) (2.58176: 0 vs -1), num < '23' (0.77: -1 vs -2)." },
  { id := "decimal-rpow-delegate", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__rpow__"]
    statement := "For every self, other, modulo, context and _log10_digits cache: a Decimal other gives exactly other.__pow__(self, modulo, context) (operands swapped, modulo passed on); an int is converted first (int/str limit) and then the same; a tuple or any other object gives NotImplemented with nothing changed."
    source := "__rpow__ docstring 'Swaps self/other and returns __pow__' (Lib/_pydecimal.py:2568-2573); _convert_other (:6096-6113)"
    status := .proven, prop := ``RpowExact, thm := some ``rpowExact_proven
    notes := "dunderRpow (Power.lean) mirrors :2568-2573. Exact delegation; the value of __pow__ itself is the Decimal.__pow__ row (todo). Wrong functions on 3.15.2 (5,000 random operands, moduli and contexts against an oracle of this statement; 0 mismatches unmutated), all rejected: self.__pow__(other) (swapped back), dropping modulo, dropping the context, _convert_other(raiseit=True) (a tuple raises TypeError instead of NotImplemented)." },
  { id := "decimal-context-power-delegate", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Context.power"]
    statement := "For every a, b, modulo, context and cache: a Decimal a gives a.__pow__(b, modulo, context=self), whose value or exception is returned as is and whose NotImplemented raises TypeError('Unable to convert %s to Decimal' % b) formatting b; an int a is converted first (int/str limit); a tuple or any other a raises the formatted TypeError of _convert_other(raiseit=True)."
    source := "Context.power (Lib/_pydecimal.py:5224-5302)"
    status := .proven, prop := ``ContextPowerExact, thm := some ``contextPowerExact_proven
    notes := "contextPower (Power.lean) mirrors :5297-5302. Exact delegation; the value of __pow__ is the Decimal.__pow__ row (todo). Wrong functions on 3.15.2 (as for __rpow__), all rejected: a.__pow__ without the context, the TypeError formatting a (Context.power(-Infinity, -3, 'x')), dropping modulo, returning NotImplemented." },
  { id := "decimal-power-modulo-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._power_modulo"]
    statement := "For every context, self, and other and modulo of every kind (Decimal, int, tuple, any other object), in source order: other = _convert_other(other) first (a tuple or other object gives NotImplemented without flags whatever modulo is; an int over the int/str limit raises Decimal(int)'s ValueError whatever modulo is; a Decimal is kept, an int n becomes Decimal(n)), then modulo likewise (NotImplemented, ValueError, or converted); when both convert, the result is the body on the converted operands: the sNaN/NaN cascade with _raise_error(InvalidOperation, 'sNaN', x); not all integral gives 'pow() 3rd argument not allowed unless all arguments are integers'; then other < 0 (int(other._int), int/str limit), the four exact messages (negative exponent, modulo 0, modulo.adjusted() >= prec, 0**0); else A**B % M (magnitudes, Nat power and remainder) at exponent 0, negative iff self is and B is odd, with the int/str limits of int(modulo), the two _WorkRep conversions and str() of the result."
    source := "_power_modulo (Lib/_pydecimal.py:2019-2102), _convert_other (:6096-6113); __pow__ docstring (:2353-2369: 'identical to the result that would be obtained by computing (self**other) % modulo with unbounded precision')"
    status := .proven, prop := ``PowerModuloExact, thm := some ``powerModuloExact_proven
    notes := "powerModulo (Power.lean) mirrors the prologue :2022-2027 over Arg (convertOther false, then powerModuloD), powerModuloD mirrors :2029-2102; ConvOk (PowModProps.lean) is what _convert_other returns for a Decimal or an in-limit int. Prologue wrong functions, each a copy of _pydecimal.py run in a subprocess (20 s timeout) on 3.15.2 against a Python oracle of the prologue conjuncts (3,000 random self, other and modulo of every kind incl. 10**5000; 0 mismatches unmutated), all rejected: NotImplemented for every int modulo (99 ** 7 % 1: NotImplemented vs 0), modulo converted before other (10**5000 with a tuple modulo: NotImplemented vs ValueError), _convert_other(other, raiseit=True) (an object other raises TypeError), no NotImplemented check for modulo (AttributeError on _isnan). The value is stated as Lean's A ^ B % M, independent of the source's arithmetic: powModNat_eq proves repeated squaring computes b^e % m, fold_pow10 the pow(base, 10, modulo) loop over the exponent's trailing zeros, powmod_arith the whole combination; isEven_integral, pyInt_integral and rescale_integral give _iseven, int() and to_integral_value of an integral value (integral_mod: its -exp low digits are 0), richLt_zero the comparison other < 0. Wrong functions, each a copy of _pydecimal.py run in a subprocess (20 s timeout) on 3.15.2 against a Python oracle of this statement (3,000 random integral and NaN/non-integral triples and contexts: value, flags, exception and message; 0 mismatches unmutated), all rejected: the sign test inverted (-99 ** 3 % 10.0: 9 vs -9), range(exponent.exp - 1) (10 ** 70 % 123456789.0), pow(base, exponent.int + 1, modulo) (-99 ** 3 % 10.0: -1 vs -9), modulo.adjusted() > prec (12.00 ** 3 % 1.23456789E+9 at prec 9 must be InvalidOperation), base.exp dropped (12E+2 ** 12.00 % 10.0: 6 vs 0). Difftested (decimal_pow_diff.py, 3 seeds x 17,000, 100%)." },
  { id := "decimal-pow-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__pow__"]
    statement := "Two-argument __pow__ after _convert_other, for every pair of operands and every context (prec >= 1; prec, Emax, -Etiny within the int/str limit), in source order: the _check_nans cascade; other zero: InvalidOperation('0 ** 0') for a zero self, else Decimal(1); a negative non-zero self with a non-integral other: InvalidOperation('x ** y with x negative and y not an integer'); result_sign = self negative and other an odd integer (powSign); |self| zero or infinite: 0 or Infinity by other's sign; |self| == 1 (10**k at -k): the multiplier (0, prec, or int(other); other > prec through _convert_for_comparison and its int/str limit), 10**(-exp) at exp, or 10**(prec-1) at 1-prec with Rounded below 1-prec, and Inexact+Rounded for a non-integral other; an infinite other: 0 or Infinity by (other > 0) == (adjusted(self) < 0); the crude bounds from _log10_exp_bound() + other.adjusted() against len(str(Emax)) and len(str(-Etiny)) giving 1E(Emax+1) or 1E(Etiny-1) through _fix (fixSpec); else _power_exact(other, prec+1): its exception, an exact result through _fix (integral other) or through the trap-free copy and the ordered flag replay (exactNonIntSpec: padding, Inexact, Underflow for Subnormal, Overflow('above Emax'), Underflow, Subnormal, Inexact, Rounded, Clamped), or None: _WorkRep of both, then the loop PowRun (_dpower(xc, xe, yc, ye, p+extra) from extra = 3 in steps of 3, exit test coeff % (5*10**(len(str(coeff))-p-1))) whose run exists for every operand, and its result through _fix, with the cache it leaves."
    source := "__pow__ (Lib/_pydecimal.py:2352-2566) and its comments (:2412-2417, :2462-2474, :2516-2528)"
    status := .proven, prop := ``PowExact, thm := some ``powExact_proven
    notes := "powD (Power.lean) mirrors :2385-2566. Correct rounding of the inexact result is NOT proven (no real logarithm or exponential; _dpower is composed, DpowerExact); the C twin differs by one unit there (documented 'almost always correctly rounded', see the __pow__ smoke below), so the difftest compares _decimal only off that path. Model fixes: the two InvalidOperation messages are now the source's ('0 ** 0', 'x ** y with x negative and y not an integer'; they were wildcards), the exact non-integer path's Overflow trap raises Overflow('above Emax'), and the loop's fuel is loopFuel (p+3) instead of 100 passes: powRun_fuel proves every run fits it (dpower_cont_small: a pass with p+extra+3 >= 4300 raises in _dexp, or, for pc == 0, returns 10**(P-1)+1 or 10**P-1, which are not multiples of 5 and so break), powRun_exists that a run exists for every operand. PowRun is written step by step from :2509-2514, independently of powLoop (powRun_loop). Wrong functions, each a copy of _pydecimal.py run in a subprocess (20 s timeout) on 3.15.2 against a Python oracle of this statement built on the unmutated callees (3,000 random operands and contexts: value, flags, exception and message, final _log10_digits length; 0 mismatches unmutated), all rejected: result_sign for even exponents (-3.6 ** 80 overflows to -Infinity), 1**y clamped at -prec (1.0 ** 7520670 at prec 3: 1.000 vs 1.00 with Rounded), the crude overflow value 1E(Emax) (27 ** 10.0, Emax 5: 1E+5 vs the Rounded trap), _dpower(..., p+extra+1) (0.00349 ** 7210.4 at prec 40: cache 54 vs 53), _power_exact(other, prec) (630E5 ** 1.00 at prec 2 loses Rounded), no Inexact for an exact non-integer power (81 ** 0.5 prec 2), the '0 ** 0' message, the inexact path through a ROUND_HALF_EVEN copy (flags lost). Survived, not claimed: extra += 2 (no generated run needed a second pass). Difftested (decimal_pow_diff.py, 3 seeds x 17,000, 100%, per-case time bound, _pydecimal and the 3.15.2 _decimal build off the inexact path)." },
  { id := "decimal-power-exact-body", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._power_exact"]
    statement := "For every x = xc*10**xe > 0 with x != 1 and y = ±yc*10**ye non-zero (the docstring's preconditions, :2105-2110) and p >= 1: a Decimal d = dc*10**de returned by _power_exact(y, p) is positive, has at most p digits, and is exactly x**y: with y = ±M/N in lowest terms, dc**N*10**(de*N) == xc**M*10**(xe*M) for y > 0 and dc**N*xc**M*10**(de*N + xe*M) == 1 for y < 0. Completeness (None only when x**y is not representable in p digits), the ideal-exponent padding and the int/str-limit errors are not stated. For x == 1 in any spelling CPython loops forever in `while xe % 10 == 0` (:2179-2181); the model returns modelFuel there."
    source := "_power_exact docstring and comments (Lib/_pydecimal.py:2104-2350)"
    status := .open, prop := ``PowerExactSound
    notes := "OPEN. The whole body is proven (decimal-power-exact-whole, loops in closed form); what this soundness statement still needs is the arithmetic of each branch: 10**(X*y) for xc == 1; for y < 0, that a divisor of 5**e0 is a power of 5 (prime factorisation, not in core Lean) and _decimal_lshift_exact exact; for y > 0, (rt**m)**N == xc**M from rt**N == xc, and the ideal-exponent padding. PowerExactSound states the soundness half (a returned d is exact, positive, at most p digits) in primitive integer terms; smoke-tested on 3.15.2 (39,764 random operands, 3,661 exact results, 0 violations). powerExact (Power.lean) mirrors :2104-2350 and is difftested directly (pex op of decimal_pow_diff.py, 3 seeds x 17,000, 100%, per-case time bound, x == 1 excluded since CPython hangs there). Completeness (None only when inexact) is not attempted. On 3.15.2, __pow__ never calls _power_exact with |x| == 1: 20,676 random __pow__ calls (x including 1, 1.0, 1.00, 10E-1, 100E-2, -1.000 at prec 1-28) made 8,878 _power_exact calls, none with |x| == 1; PowExact proves the same of the model (conjuncts 9-10 return before it)." },
  { id := "decimal-power-exact-whole", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal._power_exact"]
    statement := "The whole body of _power_exact(other, p), for every finite self (either sign; the body never reads it), every finite other and every p, in source order: _WorkRep(self) then _WorkRep(other) raise the int/str-limit ValueError past 4300 digits; outside the docstring's preconditions the model runs out of fuel where CPython never returns (self zero, other zero, self numerically 1: while xe % 10 == 0 on xe*yc == 0); otherwise the result is powerExactSpec, the body with every loop in closed form: xc0 = xc*10**k and yc0 = yc*10**j with xc, yc not divisible by 10; for xc == 1, X*yc = E*10**l with E % 10 != 0; in the 5-branch of y < 0, 5**e0 // xc = w*5**u5 with w % 5 != 0; y = m/n in lowest terms by gcd (yFrac); Newton's root check is xc != rt**n for the integer n-th root rt (rt**n <= xc < (rt+1)**n). Also: Newton's loop as the body runs it, from 1 << -(-_nbits(X)//n) with its fuel, returns (r, X // r**(n-1), X % r**(n-1)) for the integer n-th root r of every X >= 1, n >= 2."
    source := "_power_exact (Lib/_pydecimal.py:2104-2350), its docstring preconditions (:2111-2115)"
    status := .proven, prop := ``PowerExactBody, thm := some ``powerExactBody_proven
    notes := "powerExact (Power.lean) mirrors :2104-2350; PowerExactBody.lean proves the loops in closed form within the model's fuel: strip10_eq/strip10_zero (:2164-2166, :2170-2172, :2179-2181), strip5p_eq (:2252-2254), yFrac_strip (:2295-2300 leave gcd-reduced lowest terms; a divisor of 10**K coprime to 2 and 5 is 1), rootNewton_root (:2313-2319; bern: n*t*a**(n-1) <= (n-1)*a**n + t**n for t <= a, so each step stays above every t with t**n <= X, newton_step, and decreases strictly; root_start: 2**ceil(bits/n) is above them), root_check (not (a == q and r == 0) iff X != r**n). The callees (len(str()), _decimal_lshift_exact, _log10_lb, int(), str(), **) are composed. Soundness (a returned value is exactly x**y) is the open entry decimal-power-exact-body. Wrong functions, each a copy of _pydecimal.py run in a subprocess (20 s timeout) on 3.15.2 against a Python oracle of this statement (closed forms computed independently: valuations, math.gcd, bisection root; 3,000 random operands with exact powers, x != 1, incl. 4301-digit coefficients; 0 mismatches unmutated), rejected: root check without r == 0 (38 ** 1.2, p = 29: 64 vs None), Newton start 1 << (_nbits(xc)//n) (81E2 ** 1.5, p = 9: None vs 729E+3), no 5-strip of m/n (same case), zeros = min(xe-ideal, p-len-1) (700E2 ** 1, p = 1: 7E+5 vs 7E+4). Also rejected (found in review): e -= 2 in the 5-branch strip (:2252-2254). Its body runs once xc is a power of 5 above 5**2658, where e0 overshoots: Context(prec=800).power(Decimal(5**2659), -1) gives 2.7463663581... vs 1.3731831790... (checked on 3.15.2). Difftested (pex op of decimal_pow_diff.py, 3 seeds x 17,000, 100%)." },
  { id := "decimal-pow-dispatch", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.__pow__"]
    statement := "__pow__(other, modulo): a modulo goes to _power_modulo unchanged; without one, a Decimal other runs the two-argument body, an int is converted (int/str limit), and a tuple or any other object gives NotImplemented without flags."
    source := "__pow__ (Lib/_pydecimal.py:2370-2376)"
    status := .proven, prop := ``PowDispatch, thm := some ``powDispatch_proven
    notes := "dunderPow (Power.lean) mirrors :2370-2376; the two bodies are decimal-pow-exact and decimal-power-modulo-exact. Wrong functions on 3.15.2 for __rpow__ and Context.power (which call this) already reject dropping modulo and _convert_other(raiseit=True)." },
  { id := "decimal-exp-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.exp", "Context.exp"]
    statement := "For every context (prec >= 1, Emin <= 0 <= Emax) and operand: NaNs give the quiet NaN (InvalidOperation first for sNaN); -Infinity gives 0, any zero 1, +Infinity itself, without flags; x > 0 with adjusted exponent above len(str((Emax+1)*3)) gives Overflow, Inexact, Rounded and +Infinity in every rounding mode; x < 0 beyond len(str((-Etiny+1)*3)) gives 10**(Etiny-1) rounded by fixSpec with ROUND_HALF_EVEN; 0 < x < 10**-prec gives 1+10**-prec and -10**(-prec-1) < x < 0 gives prec+1 nines, both rounded by fixSpec with ROUND_HALF_EVEN; otherwise a coefficient over the int/str limit raises _WorkRep's ValueError, and every other operand runs the explicit loop ExpRun (coeff, exp = _dexp(c, e, p+extra) with c signed, from extra = 3 in steps of 3; _dexp's exception, or len(str(coeff))'s int/str-limit ValueError, propagates; break when coeff % (5*10**(len(str(coeff))-p-1)) != 0) and gives its exception or _dec_from_triple(0, str(coeff), exp)._fix on a ROUND_HALF_EVEN copy of the context, with the _log10_digits cache the loop left; such a run exists for every operand and is not assumed short (a pass with p+extra+2 >= 4300 raises; with a cache of at most 4300 characters, the int/str-limit ValueError); Context.exp(a) is a.exp(context=self) for a Decimal, converts an int (int/str limit) and refuses a tuple or any other object with the formatted TypeError."
    source := "exp docstring and comments (Lib/_pydecimal.py:3101-3174, 'final round will raise correct flags', 'should round correctly with *any* rounding mode'); Context.exp (:4522-4544); fixSpec (FixExact.lean) as the rounding specification"
    status := .proven, prop := ``ExpExact, thm := some ``expExact_proven
    notes := "expD (Power.lean) mirrors :3101-3174. Correct rounding of the main path is NOT proven (no real exponential in the model); it is the composition of _dexp at the stated precisions. Wrong functions run against a copy of the source and rejected: the tiny branch without the trailing 1 (no Inexact), keeping the context rounding (exp(1) at prec 3 ROUND_DOWN = 2.71), exp(0) returning self, extra starting at 2 (composition). Review (HOLLOW: main path through the model's own expLoop on both sides) fixed: the loop is now ExpRun, written from the source independently of expLoop (expRun_loop: every run of n <= precFuel passes is what expLoop computes). Mutants of :3101-3174 and :4543-4544, each run in a subprocess on 3.15.2 against an oracle evaluating the statement's instance (value, flags, exception, final _log10_digits length), all distinguished: extra += 2 (named; exp(ln 2 to 68 digits) at prec 50 leaves the cache 74 long, not 76), exit test without the 5 (named; exp(4.0253516907...) at prec 60, cache 71 vs 68), extra = 2, _dexp(c, e, p+extra+1), exponent exp+1 (2.00 -> 20.0), exit test 5*10**(len-p) (exp(54087E1) at prec 3: 7.18E+234896 vs 7.19E+234896), keeping the caller's rounding (exp(1) ROUND_DOWN prec 3 = 2.71); Context.exp returning Decimal('0') for a Decimal (named), a.exp() without the context, raiseit=False, a.ln, accepting str. Review (HOLLOW: the main path held only for runs of <= precFuel = 100 passes) fixed: the run count is no longer capped. expLoop's fuel is loopFuel (p+3) = (4300-p-3).toNat+1 and expRun_fuel proves every run fits it (a pass with p+extra+2 >= 4300 raises, dexp_big via DexpExact), expRun_exists proves a run exists for every operand (ExpRun now has a rule for every pass outcome, the unreachable L-p-1 < 0 included as pow10Scope), and expRun_limit states the int/str-limit ValueError of such a pass. Smoke on 3.15.2: Context(prec=10).exp(ln 2 rounded up to 1000 digits) runs 331 passes and returns 2.000000000 (the review's example), which the old model's modelFuel and the named 'Decimal(0) after 100 passes' mutant both miss; Context(prec=4296).exp(1) raises the int/str-limit ValueError on its first pass. Loop citation fixed to :3158-3163. Difftested (decimal_pow_diff.py, 3 seeds x 20,000, _pydecimal and the 3.15.2 _decimal build, every special path, the crude ranges and the main loop)." },
  { id := "decimal-exp-tiny-twins", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.exp"]
    statement := "For every context and -10**(-prec-1) < x < 0 with no traps, exp gives 1 at full precision with exactly Inexact and Rounded, as _decimal's _mpd_qexp_check_one does."
    source := "twin agreement; Doc/library/decimal.rst:1757 (Subnormal), :1765 (Underflow)"
    status := .refuted, prop := ``ExpTinyTwins, thm := some ``expTinyTwins_refuted
    bug := some "decimal-exp-tiny-subnormal-twin"
    notes := "Context(prec=1, Emin=0, Emax=0, traps=[]).exp(Decimal('-1E-5')): _pydecimal flags Inexact, Rounded, Subnormal, Underflow; _decimal Inexact, Rounded. The narrowed statement is ExpExact's tiny-negative conjunct." },
  { id := "decimal-ln-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.ln", "Context.ln"]
    statement := "For every context and operand: NaNs give the quiet NaN (InvalidOperation first for sNaN); any zero gives -Infinity and +Infinity gives +Infinity, without flags; every spelling of 1 (10**k at exponent -k) gives the exact 0 with no flags; any other negative value, -Infinity included, is InvalidOperation with NaN; the trap message is 'ln of a negative value'; another positive coefficient over the int/str limit raises _WorkRep's ValueError; every other positive value computes _ln_exp_bound() (its exception propagates) and runs the explicit loop LogRun (coeff = _dlog(c, e, places) from places = prec - bound + 2 in steps of 3, break when coeff % (5*10**(len(str(abs(coeff)))-p-1)) != 0) and gives its exception or _dec_from_triple(int(coeff<0), str(abs(coeff)), -places)._fix on a ROUND_HALF_EVEN copy (logEnd); such a run exists for every operand, of any length (the pass with places+2 >= 4300 raises the int/str-limit ValueError); Context.ln(a) is a.ln(context=self) for a Decimal, converts an int and refuses a tuple or any other object with the formatted TypeError."
    source := "ln docstring and comments (Lib/_pydecimal.py:3257-3305, 'ln(1.0) == 0.0', 'ln(negative) raises InvalidOperation'); Context.ln (:4745-4765)"
    status := .proven, prop := ``LnExact, thm := some ``lnExact_proven
    notes := "lnD (Power.lean) mirrors :3257-3305. Correct rounding of ln is NOT proven; _ln_exp_bound is only composed here (its own row stays todo). Wrong functions run against a copy of the source and rejected: ln(1) tested by _int == '1' (ln(1.000)), negative operand returning NaN without InvalidOperation, places starting one lower (composition). Review (HOLLOW: logMain over the model's own logLoopP) fixed: LogRun is written from the source independently of logLoopP (logRun_loop), _WorkRep's limit is a conjunct, and lnD now raises InvalidOperation('ln of a negative value'). Mutants run in subprocesses on 3.15.2 against the statement's instance, all distinguished: places += 2 (named; cache 87 vs 90 at prec 50), exit test without the 5 (named; ln(22769387398301235437) at prec 70, cache 80 vs 77), -(places+3) (named; 0.500 -> 0.000500), places = prec - bound + 3, sign int(coeff>0), len(str(coeff)) without abs (ln(0.548785) prec 1 loses Inexact), keeping the caller's rounding (ln(3) ROUND_DOWN = 1.09), a changed trap message; Context.ln: Decimal('0') for a Decimal, no context, raiseit=False, a.exp, accepting str. Review (HOLLOW: runs of <= precFuel = 100 passes only) fixed: logLoopP's fuel is loopFuel places = (4300-places).toNat+1, logRun_fuel proves every run fits it (the pass with places+2 >= 4300 raises, dlog_big via DlogExact), logRun_exists proves a run exists (LogRun has a rule for every pass outcome, the unreachable L-p-1 < 0 as pow10Scope), logRun_limit gives the int/str-limit ValueError of that pass. Smoke on 3.15.2: Context(prec=10).ln(e rounded up to 1000 digits) runs 330 passes and returns 1.000000000; Context(prec=4297).ln(2) raises the int/str-limit ValueError. Loop citation fixed to :3292-3298. Difftested (decimal_pow_diff.py, 3 seeds x 20,000, _pydecimal and the 3.15.2 _decimal build, every special path, the crude ranges and the main loop)." },
  { id := "decimal-log10-exact", pyFile := "Lib/_pydecimal.py"
    pyFns := ["Decimal.log10", "Context.log10"]
    statement := "For every context and operand: NaNs, zeros and +Infinity as for ln; a negative value, -Infinity included, is InvalidOperation (trap message 'log10 of a negative value'); a coefficient 10**k (the source's string test, which accepts 10**k and rejects its neighbours, tenPowDetect) gives Decimal(exp + k) through _fix with ROUND_HALF_EVEN (int/str limit on the int); another coefficient over the int/str limit raises _WorkRep's ValueError; every other positive value computes _log10_exp_bound() and runs the explicit loop LogRun with _dlog10 from places = prec - bound + 2 in steps of 3 and the 5*10**(len(str(abs(coeff)))-p-1) exit test, then logEnd (a run exists for every operand, of any length; the pass with places+2 >= 4300 raises the int/str-limit ValueError); Context.log10(a) is a.log10(context=self) for a Decimal, converts an int and refuses a tuple or any other object."
    source := "log10 comments (Lib/_pydecimal.py:3337-3386, 'log10(10**n) = n', 'answer may need rounding'); Context.log10 (:4767-4793)"
    status := .proven, prop := ``Log10Exact, thm := some ``log10Exact_proven
    notes := "log10D (Power.lean) mirrors :3337-3386. Correct rounding of the irrational case is NOT proven; _log10_exp_bound is only composed here. Wrong functions run against a copy of the source and rejected: Decimal(exp + len) (log10(1) = 1), returning the power-of-ten result without _fix (log10(1E+2000) at prec 3), -Infinity giving -Infinity, places + 3 (composition). Review (HOLLOW: logMain over logLoopP) fixed as for ln (LogRun, logEnd, the _WorkRep conjunct, the trap message). Mutants run in subprocesses on 3.15.2, all distinguished: places += 2 (named; cache 92 vs 91 at prec 50), exit test without the 5 (named; log10(6.6924222047058496692) at prec 45, cache 54 vs 51), -(places+3), places = prec - bound + 3, _dlog for _dlog10, len(str(coeff)) without abs (log10(0.5) prec 5 loses Inexact); Context.log10: Decimal('0') for a Decimal, no context, raiseit=False, a.ln, accepting str. Review (HOLLOW: runs of <= precFuel = 100 passes only) fixed as for ln (loopFuel, logRun_fuel with dlog10_big, logRun_exists, logRun_limit). Smoke on 3.15.2: Context(prec=10).log10(sqrt(10) rounded up to 1000 digits) runs 330 passes and returns 0.5000000000. Loop citation fixed to :3373-3379. Difftested (decimal_pow_diff.py, 3 seeds x 20,000, _pydecimal and the 3.15.2 _decimal build, every special path, the crude ranges and the main loop)." },
  { id := "decimal-c-ctx-copy-heap-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_copy", "_decimal_Context_copy_impl", "_decimal_Context___copy___impl"]
    statement := "For every heap of C contexts and every context object, Context.copy() and copy.copy(ctx) allocate one new object of exact class Context (whatever the class of self) holding the same prec, Emin, Emax, rounding, capitals, clamp, traps and flags; the old object and every other object are unchanged; a missing self raises TypeError."
    source := "Modules/_decimal/_decimal.c:1671-1717 (3.15.2)"
    status := .proven, prop := ``CCtxCopyExact, thm := some ``cCtxCopyExact_proven
    notes := "CHeap (CCtxObj.lean) models object identity by id. Wrong functions rejected: returning self (fails 'new id'), copying with flags cleared, type(self)(...) for a subclass. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): c.copy() is not c, all fields equal, SC().copy() and SC().__copy__() are exact Context, mutating the copy's flags leaves c unchanged." },
  { id := "decimal-c-ctx-reduce-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context___reduce___impl"]
    statement := "ctx.__reduce__() is (type(ctx), (prec, rounding name, Emin, Emax, capitals, clamp, flags as a list, traps as a list)), the lists in signal_map order (InvalidOperation, FloatOperation, DivisionByZero, Overflow, Underflow, Subnormal, Inexact, Rounded, Clamped), holding exactly the set signals; calling the class on those arguments rebuilds a context with the same fields, flags and traps."
    source := "Modules/_decimal/_decimal.c:1723-1756"
    status := .proven, prop := ``CCtxReduceExact, thm := some ``cCtxReduceExact_proven
    notes := "Wrong functions rejected: flags and traps swapped, _pydecimal's dict order (Clamped first: Context(traps=[Clamped, InvalidOperation, Inexact, Overflow]).__reduce__ gives [InvalidOperation, Overflow, Inexact, Clamped] in C), Context for a subclass. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-etiny-etop-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context_Etiny_impl", "_decimal_Context_Etop_impl"]
    statement := "Context.Etiny() is Emin - prec + 1 and Etop() is Emax - prec + 1, for every context; they agree with _pydecimal's Etiny/Etop under corresponding contexts."
    source := "Modules/_decimal/_decimal.c:930-951; libmpdec mpd_etiny/mpd_etop"
    status := .proven, prop := ``CEtinyEtopExact, thm := some ``cEtinyEtopExact_proven
    notes := "Wrong functions rejected: Emin - prec, Emax - prec, Emin + prec - 1. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(prec=7, Emin=-50, Emax=60) gives -56 and 54." },
  { id := "decimal-c-clear-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context_clear_traps_impl", "_decimal_Context_clear_flags_impl"]
    statement := "clear_traps() empties the traps and clear_flags() the flags of that context object, touching no other field and no other object, and return None."
    source := "Modules/_decimal/_decimal.c:1402-1423"
    status := .proven, prop := ``CClearExact, thm := some ``cClearExact_proven
    notes := "Wrong functions rejected: clearing both, clearing the current context instead of self, no-op. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-ieee-context-heap-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_IEEEContext_impl"]
    statement := "IEEEContext(bits), through the clinic Py_ssize_t converter: an object with __index__ is accepted (its error propagates, a non-int result is TypeError, a strict int subclass result makes a DeprecationWarning call whose error propagates, then counts as that int), an int or bool is used as is, any other object raises TypeError, an int outside Py_ssize_t raises OverflowError('Python int too large to convert to C ssize_t'); bits <= 0, > 512 or not a multiple of 32 raise ValueError('argument must be a multiple of 32, with a maximum of 512'); otherwise a new Context object with prec = 9*bits/32 - 2, Emax = 3*2**(bits/16+3), Emin = 1 - Emax, ROUND_HALF_EVEN, clamp 1, capitals 1, no traps, no flags; it agrees with the value-level ieeeContextC used by the difftest."
    source := "Modules/_decimal/clinic/_decimal.c.h:346-368; Objects/abstract.c:1409-1449 (_PyNumber_Index); Objects/longobject.c:707-751 (PyLong_AsSsize_t); Modules/_decimal/_decimal.c:1640-1669; Modules/_decimal/libmpdec/context.c:128-146 (mpd_ieee_context)"
    status := .proven, prop := ``CIEEEContextExact, thm := some ``cIEEEContextExact_proven
    notes := "warn is what the DeprecationWarning call does under the filters. Wrong functions rejected: refusing __index__ objects (TypeError for I() with __index__ returning 64), ignoring the warning's error, ValueError instead of OverflowError for 2**63, accepting 544, accepting bits = 0, capitals 0. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): IEEEContext(I(64)).prec == 16; I(2**63), 2**63 and -2**63-1 give OverflowError 'Python int too large to convert to C ssize_t'; I(1.5) gives TypeError 'I.__index__() must return an int, not float'; a raising __index__ propagates ValueError; I(IntSub(64)) works with a DeprecationWarning and raises it under simplefilter('error'); True gives the ValueError; 'x' and None give TypeError; 32/64/128/512 bit contexts, ValueError for 0, -32, 33, 544, 2**31." },
  { id := "decimal-c-getcontext-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["init_current_context", "current_context", "PyDec_GetCurrentContext", "_decimal_getcontext_impl"]
    statement := "getcontext() with the context variable set returns that object; unset, it creates one new Context copied from DefaultContext with flags cleared, stores it in the variable and returns it, so a second call returns the same object."
    source := "Modules/_decimal/_decimal.c:1931-1963, 1975-1981, 2022-2027 (WITH_DECIMAL_CONTEXTVAR, the configured build)"
    status := .proven, prop := ``CGetcontextExact, thm := some ``cGetcontextExact_proven
    notes := "Wrong functions rejected: returning DefaultContext itself, keeping DefaultContext's flags, a new object per call. The thread-dict variants (#ifndef WITH_DECIMAL_CONTEXTVAR, :1805) are excluded as platform. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): in a new thread getcontext() is not DefaultContext, has no flags though DefaultContext had Inexact set, prec 28, and repeated calls return the same object." },
  { id := "decimal-c-setcontext-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["PyDec_SetCurrentContext", "_decimal_setcontext"]
    statement := "setcontext(v): a non-context raises TypeError('argument must be a context'); DefaultContext, BasicContext or ExtendedContext is copied (flags cleared) and the copy installed; any other context object is installed itself."
    source := "Modules/_decimal/_decimal.c:1983-2013, 2037-2043, CONTEXT_CHECK :1776-1781"
    status := .proven, prop := ``CSetcontextExact, thm := some ``cSetcontextExact_proven
    notes := "Wrong functions rejected: installing the template itself, copying every context, copying with the template's flags. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-localcontext-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_localcontext_impl", "ctxmanager_set_local", "ctxmanager_restore_global"]
    statement := "localcontext(ctx=None, **kw): reads the current context first; a ctx that is neither None nor a context raises TypeError('optional argument must be a context'); copies ctx (or the current context), applies the keyword settings to the copy (their error propagates, no manager made); returns a new manager whose __enter__ installs the copy and returns it and whose __exit__ reinstalls the context that was current when localcontext() was called."
    source := "Modules/_decimal/_decimal.c:2071-2177"
    status := .proven, prop := ``CLocalcontextExact, thm := some ``cLocalcontextExact_proven
    notes := "Wrong functions rejected: entering ctx itself instead of a copy, restoring the context current at __enter__ time, settings applied to ctx. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): localcontext(prec=3) created, setcontext(Context(prec=11)), then with-block sees prec 3 and exit restores the context captured at creation; localcontext(prec=0) raises ValueError and leaves the context." },
  { id := "decimal-c-addstatus-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_addstatus"]
    statement := "dec_addstatus merges the status into the context's flags whatever follows; nothing is raised when no status bit is trapped (MPD_Malloc_error counts as trapped); MPD_Malloc_error gives MemoryError; otherwise the exception of the first signal in signal_map order that is both trapped and in the status."
    source := "Modules/_decimal/_decimal.c:610-639"
    status := .proven, prop := ``DecAddStatusExact, thm := some ``decAddStatusExact_proven
    notes := "Wrong functions rejected: raising before merging the flags, _pydecimal's order (Clamped first), raising for an untrapped condition. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): with traps [Inexact, Rounded] 1/3 raises Inexact and both flags are set." },
  { id := "decimal-c-getround-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["getround"]
    statement := "getround(v): a str equal to a rounding constant's value (str subclasses included, compared by code points) is that mode; any other str or non-str raises TypeError with exactly invalid_rounding_err, 'valid values for rounding are:\\n  [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN,\\n   ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN,\\n   ROUND_05UP]'."
    source := "Modules/_decimal/_decimal.c:641-659, 349-353"
    status := .proven, prop := ``GetRoundExact, thm := some ``getRoundExact_proven
    notes := "Wrong functions rejected: identity comparison only, accepting ints, default rounding on an unknown name, _pydecimal's message, the message without its value list. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(rounding=S('ROUND_UP')) for a str subclass S whose __eq__ always answers True gives ROUND_UP and S('x') is refused; Context(rounding='nope') and Context(rounding=1) raise TypeError with that exact text; the difftest compares it exactly." },
  { id := "decimal-c-convert-op-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["convert_op"]
    statement := "convert_op: a Decimal is used as is, an int converted exactly (no 4300-digit limit), anything else is TypeError('conversion from <type> to Decimal is not supported') in the raising form and NotImplemented in the other; every operand _pydecimal's _convert_other(raiseit=True) converts, _decimal converts to the same value."
    source := "Modules/_decimal/_decimal.c:3319-3344"
    status := .proven, prop := ``ConvertOpExact, thm := some ``convertOpExact_proven
    notes := "Wrong functions rejected: converting str, applying the int/str limit, NotImplemented in the raising form. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): copy_sign('x') and Context().divmod(1, 'x') messages." },
  { id := "decimal-c-adjusted-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_adjusted_impl"]
    statement := "adjusted() is exp + digits - 1 for a finite value (a zero has one digit) and 0 for an infinity or NaN; it is _pydecimal's adjusted for every value."
    source := "Modules/_decimal/_decimal.c:5112-5126"
    status := .proven, prop := ``CAdjustedExact, thm := some ``cAdjustedExact_proven
    notes := "Wrong functions rejected: the exponent, the digit count, 0 for zero. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): 123E5 -> 7, 0E5 -> 5, Inf -> 0." },
  { id := "decimal-c-copy-methods-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_copy_abs_impl", "_decimal_Decimal_copy_negate_impl", "_decimal_Decimal_copy_sign_impl", "_decimal_Context_copy_abs_impl", "_decimal_Context_copy_negate_impl", "_decimal_Context_copy_decimal_impl", "_decimal_Context_copy_sign_impl"]
    statement := "copy_abs, copy_negate and copy_sign of Decimal and Context, and Context.copy_decimal, give _pydecimal's copyAbs/copyNegate/copySign values (sign cleared, flipped, or taken from the second operand; coefficient, exponent, NaN kind and payload kept); operands are converted by convert_op in order; Decimal.copy_sign checks its context argument first; no flag is written."
    source := "Modules/_decimal/_decimal.c:5201-5252, 5432-5461, 7041-7114, 7274-7301"
    status := .proven, prop := ``CCopyMethodsExact, thm := some ``cCopyMethodsExact_proven
    notes := "Wrong functions rejected: sign from the first operand, converting the second operand first, dropping a NaN payload. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): D('-NaN3').copy_abs() is NaN3, D('NaN5').copy_sign(D(-1)) is -NaN5, copy_sign('x', context=5) raises the context TypeError, Context().copy_decimal(d) is d." },
  { id := "decimal-c-number-class-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_number_class_impl", "_decimal_Context_number_class_impl"]
    statement := "number_class(context=None) and Context.number_class(x) give _pydecimal's class string under a context with the same Emin (subnormal exactly when adjusted < Emin); a context argument that is not None or a context raises TypeError; Context.number_class converts x first."
    source := "Modules/_decimal/_decimal.c:5310-5322, 7158-7172; libmpdec mpd_class"
    status := .proven, prop := ``CNumberClassExact, thm := some ``cNumberClassExact_proven
    notes := "Wrong functions rejected: testing against Etiny, reading the current context when one is passed, +Normal for zero. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): 0.0001 under Emin=-3 is +Subnormal, -0.001 is -Normal." },
  { id := "decimal-c-same-quantum-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_same_quantum_impl", "_decimal_Context_same_quantum_impl"]
    statement := "same_quantum gives _pydecimal's answer as a bool (equal exponents for two finite values, true for two NaNs or two infinities, false otherwise); operands converted by convert_op; the context argument checked first."
    source := "Modules/_decimal/_decimal.c:5474-5491, 7446-7461; Modules/_decimal/libmpdec/mpdecimal.c:7396-7405 (mpd_same_quantum)"
    status := .proven, prop := ``CSameQuantumExact, thm := some ``cSameQuantumExact_proven
    notes := "Wrong functions rejected: comparing values, an infinity matching a NaN, a NaN not matching an sNaN. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): NaN vs sNaN True, Inf vs NaN False, 1.0 vs 1.00 False, same_quantum(1, context=5) raises the context TypeError, Context().same_quantum(D('1.5'), 'x') the conversion TypeError." },
  { id := "decimal-c-string-methods-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_to_eng_string_impl", "_decimal_Context_to_sci_string_impl", "_decimal_Context_to_eng_string_impl"]
    statement := "to_eng_string(context=None), Context.to_eng_string and Context.to_sci_string give _pydecimal's spelling with the same capitals whenever _pydecimal returns one; the context argument is checked first and only its capitals read."
    source := "Modules/_decimal/_decimal.c:5338-5360, 7180-7234"
    status := .proven, prop := ``CStringMethodsExact, thm := some ``cStringMethodsExact_proven
    notes := "Wrong functions rejected: the current context's capitals when another is passed, sci spelling for eng (to_eng_string of 123E+10), always capital E. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): D('123E+10').to_eng_string(Context(capitals=0)) is '1.23e+12'." },
  { id := "decimal-c-quantize-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_quantize_impl"]
    statement := "quantize(exp, rounding=None, context=None), for every libmpdec mpd_qquantize: context check first, then rounding (TypeError for a non-constant, before exp is converted), then exp converted, then mpd_qquantize under the context with that rounding; the status merged into and raised from the context passed (or current) whose rounding is not changed."
    source := "Modules/_decimal/_decimal.c:5623-5666"
    status := .proven, prop := ``CQuantizeExact, thm := some ``cQuantizeExact_proven
    notes := "mpd_qquantize is a parameter (libmpdec is outside the inventory). Wrong functions rejected: status to the current context when one is passed, ignoring rounding, converting exp before checking rounding. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): quantize('x', rounding='bad') raises the rounding TypeError, quantize(D('0.1'), rounding=ROUND_UP, context=Context(rounding=ROUND_DOWN, traps=[])) is 1.3 with Inexact set and rounding unchanged." },
  { id := "decimal-c-to-integral-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_to_integral_value_impl", "_decimal_Decimal_to_integral_impl", "_decimal_Decimal_to_integral_exact_impl"]
    statement := "to_integral_value, to_integral and to_integral_exact, for every libmpdec rounding function: context check, then rounding (TypeError for a non-constant), then the libmpdec call under the context with that rounding, the status merged and raised from the context passed (or current); to_integral is to_integral_value."
    source := "Modules/_decimal/_decimal.c:4106-4209"
    status := .proven, prop := ``CToIntegralExact, thm := some ``cToIntegralExact_proven
    notes := "Wrong functions rejected: current context when one is passed, ignoring rounding, to_integral as to_integral_exact. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): D('2.5').to_integral_exact(rounding=ROUND_HALF_UP, context=Context(traps=[])) is 3 with Inexact and Rounded, to_integral gives 2." },
  { id := "decimal-c-divmod-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["nm_mpd_qdivmod", "_decimal_Context_divmod_impl"]
    statement := "divmod on Decimal operands returns NotImplemented when either operand is not a Decimal or int (first operand checked first), else one mpd_qdivmod under the current context with its status merged and raised once; Context.divmod raises the convert_op TypeError instead and uses the context."
    source := "Modules/_decimal/_decimal.c:4626-4662, 6689-6723"
    status := .proven, prop := ``CDivmodExact, thm := some ``cDivmodExact_proven
    notes := "mpd_qdivmod is a parameter. 3.15 builds the result with _PyTuple_FromPairSteal (no visible change). Wrong functions rejected: TypeError from the number protocol, converting y first, two separate status merges. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): divmod(D(1), 'x') gives 'unsupported operand', Context().divmod(1.5, 'x') reports float." },
  { id := "decimal-c-ctx-power-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context_power_impl"]
    statement := "Context.power(a, b, modulo=None), for every mpd_qpow and mpd_qpowmod: a, b converted in order, then modulo unless None; mpd_qpow without a modulus, mpd_qpowmod with one, under the context, status merged and raised."
    source := "Modules/_decimal/_decimal.c:6754-6799"
    status := .proven, prop := ``CPowerExact, thm := some ``cPowerExact_proven
    notes := "Wrong functions rejected: converting modulo before b, mpd_qpow then reduce, ignoring modulo. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): power(2, 'y', 'x') reports str for b, power(2, 10, 1000) is 24." },
  { id := "decimal-c-apply-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context__apply_impl", "dec_apply"]
    statement := "Context._apply(x): x converted (TypeError otherwise), then rounded into the context by mpd_qfinalize with the status merged and raised; the result is a Decimal."
    source := "Modules/_decimal/_decimal.c:6984-6996, 3151-3176"
    status := .proven, prop := ``CApplyExact, thm := some ``cApplyExact_proven
    notes := "mpd_qfinalize is a parameter; dec_apply's mpd_qcopy can only report MPD_Malloc_error (no allocator model). Wrong functions rejected: returning x unrounded, returning str, dropping the status (no flag, no trap). Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(prec=2)._apply(D('1.234')) is Decimal 1.2, _apply(1234) is a Decimal; with traps=[Inexact] it raises Inexact with Inexact and Rounded set." },
  { id := "decimal-c-canonical-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context_is_canonical_impl", "_decimal_Context_canonical_impl"]
    statement := "Context.is_canonical(x) is True and Context.canonical(x) is x for a Decimal; anything else, an int included, raises TypeError('argument must be a Decimal')."
    source := "Modules/_decimal/_decimal.c:6962-6975, 7020-7033"
    status := .proven, prop := ``CCanonicalExact, thm := some ``cCanonicalExact_proven
    notes := "Wrong functions rejected: converting an int, returning False, _pydecimal's message. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-as-tuple-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_as_tuple_impl"]
    statement := "as_tuple() equals _pydecimal's as_tuple for every value: sign, coefficient digits, exponent; (0,) and 'F' for an infinity, () for a NaN without payload, 'n'/'N' for NaN kinds."
    source := "Modules/_decimal/_decimal.c:4305-4398"
    status := .proven, prop := ``CAsTupleExact, thm := some ``cAsTupleExact_proven
    notes := "Wrong functions rejected: () for an infinity, (0,) for an empty NaN payload, 'n' for sNaN. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): NaN, -Inf, 0E-3, sNaN12." },
  { id := "decimal-c-complex-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___complex___impl", "PyDec_AsFloat"]
    statement := "complex(d) for a C Decimal: an sNaN raises ValueError('cannot convert signaling NaN to float') (lower case, unlike _pydecimal), a quiet NaN gives the NaN with its sign, an infinity the signed infinity, a finite value float() of its libmpdec string; the imaginary part is +0.0; read from the slots, not through subclass methods."
    source := "Modules/_decimal/_decimal.c:5753-5772, 4210-4241"
    status := .proven, prop := ``CComplexExact, thm := some ``cComplexExact_proven
    notes := "Wrong functions rejected: dropping the NaN sign, -0.0 imaginary part, _pydecimal's capitalised message. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-dec-reduce-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___reduce___impl"]
    statement := "d.__reduce__() is (type(d), (str(d),)) with libmpdec's spelling under the current capitals; it equals _pydecimal's str whenever that returns; with capitals 1 the string parses back to d within the C limits."
    source := "Modules/_decimal/_decimal.c:5951-5966"
    status := .proven, prop := ``CDecReduceExact, thm := some ``cDecReduceExact_proven
    notes := "Wrong functions rejected: Decimal for a subclass, always capitals 1, the subclass's __str__ (class S overriding __str__ to '9': S('2').__reduce__() is (S, ('2',))). Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): D('1.5E+3') -> (Decimal, ('1.5E+3',)), under capitals=0 '1e+10'." },
  { id := "decimal-c-signal-lists-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["flags_as_exception", "runtime_error_ptr", "exception_as_flag", "flags_as_list", "signals_as_list", "list_as_flags"]
    statement := "flags_as_exception picks the first signal_map row meeting the word (InvalidOperation for any of its seven bits), each signal's own word gives that signal, the empty word is RuntimeError('internal error in flags_as_exception'); exception_as_flag maps a signal class to its flag and anything else to KeyError(invalid_signals_err); flags_as_list lists cond_map conditions first; signals_as_list lists exactly the signals met, in signal_map order, once; list_as_flags of signal classes meets exactly those signals, any other element is the KeyError."
    source := "Modules/_decimal/_decimal.c:403-408, 418-524"
    status := .proven, prop := ``CSignalListsExact, thm := some ``cSignalListsExact_proven
    notes := "KeyError messages are str(e), the repr of the constant. Wrong functions rejected: _pydecimal's Clamped-first order, listing InvalidOperation once per bit, ignoring non-signal list elements, another KeyError text. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(traps=[int]) gives KeyError with the exact constant; Context(traps=[]).divide(0, 0) flags only InvalidOperation." },
  { id := "decimal-c-signaldict-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_init", "signaldict_len", "signaldict_iter", "signaldict_repr", "signaldict_copy", "value_error_int", "value_error_ptr", "context_getattr", "context_clear"]
    statement := "A live SignalDict has length 9, iterates and prints the nine signals in signal_map order with their bits, copies to a dict; signaldict_init nulls the pointer so len/iter/repr/copy/[] raise ValueError('invalid signal dict'); ctx.traps/ctx.flags are the context's own SignalDict objects; context_clear nulls both pointers and leaves everything else, so a SignalDict outliving its context raises the ValueError."
    source := "Modules/_decimal/_decimal.c:373-385, 674-834, 1296-1313, 1498-1519"
    status := .proven, prop := ``CSignalDictExact, thm := some ``cSignalDictExact_proven
    notes := "Heap model SdHeap (CSignals.lean): contexts, their two SignalDict ids, each SignalDict's pointer (a context word or NULL). Wrong functions rejected: ctx.traps returning a copy, SignalDict() empty instead of invalid, context_clear keeping the pointers, Clamped-first repr. Difftested (sd, ctxobj mode) and smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): t = ctx.traps; t.__init__() makes len/list/repr/copy raise ValueError('invalid signal dict'); repr(Context().traps) of a dead temporary context raises it too." },
  { id := "decimal-c-set-word-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_settraps_list", "context_setstatus_list", "context_settraps_dict", "context_setstatus_dict"]
    statement := "A list of signal classes replaces traps/flags with exactly those signals (no merge); a non-signal element is KeyError(invalid_signals_err) with nothing changed; a SignalDict with a live pointer copies its word; a dict goes through dict_as_flags; a SignalDict whose pointer is NULL crashes; only the named word changes."
    source := "Modules/_decimal/_decimal.c:1144-1161, 1163-1186, 1209-1227, 1229-1252"
    status := .proven, prop := ``CSetWordExact, thm := some ``cSetWordExact_proven
    notes := "mpd_qsettraps/mpd_qsetstatus (libmpdec/context.c:237-255) refuse only words above MPD_Max_status, which list_as_flags/dict_as_flags/SdFlags never give, so INTERNAL_ERROR_INT is unreachable. Wrong functions rejected: OR-ing into the old word, setting status for traps, a NULL SignalDict as ValueError, refusing a SignalDict. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): ctx.traps = [Overflow] is TypeError('argument must be a signal dict') (setattr takes the dict form), Context(traps=[Overflow]) sets only Overflow." },
  { id := "decimal-c-signaldict-null-settraps", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_settraps_dict", "signaldict_init"]
    statement := "Assigning any object to ctx.traps or ctx.flags returns or raises; it never crashes the interpreter."
    source := "Modules/_decimal/_decimal.c:674-680, 1163-1186"
    status := .refuted, prop := ``CSetWordNoCrash, thm := some ``cSetWordNoCrash_refuted
    bug := some "decimal-c-signaldict-null-settraps"
    notes := "Counterexample: c.traps = type(c.traps)() (signaldict_init leaves the pointer NULL; SdFlags reads through it). Recorded as a plain refutation with the reproducer output only." },
  { id := "decimal-c-rounding-attr-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_getround", "context_setround", "type_error_int"]
    statement := "Assigning a str equal to a mode name sets that mode (only the mode changes) and reading it back gives the name; reading always gives one of the eight names; any other value or text is TypeError(invalid_rounding_err), the exact constant, with nothing changed."
    source := "Modules/_decimal/_decimal.c:387-392, 898-905, 1084-1102"
    status := .proven, prop := ``CRoundingAttrExact, thm := some ``cRoundingAttrExact_proven
    notes := "Wrong functions rejected: returning the mode index, a fixed name, accepting 'round_up', another message. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): rounding='round_up' gives the exact multi-line TypeError." },
  { id := "decimal-c-context-repr-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_repr", "init_basic_context", "init_extended_context"]
    statement := "repr(context) prints prec, rounding, Emin, Emax, capitals, clamp, flags and traps, a word's signals in status-bit order with InvalidOperation once at its first bit; BasicContext is prec 9, ROUND_HALF_UP, traps Clamped/InvalidOperation/DivisionByZero/Overflow/Underflow, ExtendedContext prec 9, ROUND_HALF_EVEN, no traps, both without flags."
    source := "Modules/_decimal/_decimal.c:1569-1624"
    status := .proven, prop := ``CContextReprExact, thm := some ``cContextReprExact_proven
    notes := "mpd_lsnprint_signals is libmpdec/io.c:1534-1575. Wrong functions rejected: InvalidOperation per bit, signal_map order, ROUND_HALF_EVEN in BasicContext, trapping Inexact. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): the two template reprs and repr(Context()) are exactly the strings in the theorem; difftested (ctxrepr)." },
  { id := "decimal-c-dec-new-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_from_long", "dec_new_impl", "PyDecType_FromObjectExact", "PyDecType_New", "PyDecType_FromSsizeExact", "PyDecType_FromDecimalExact", "PyDecType_FromUnicodeExactWS", "PyDecType_FromCStringExact", "PyDecType_FromLongExact", "PyDecType_FromFloatExact", "PyDecType_FromSequenceExact", "numeric_as_ascii"]
    statement := "Decimal(value, context): a non-context context is TypeError('optional argument must be a context') before anything else; no value is 0; an exact Decimal is itself, otherwise a new object of the class; a str is the C parse of the stripped underscore-free text, or the positive NaN with ConversionSyntax/InvalidOperation merged and raised when trapped; an int is exact; a float merges FloatOperation (raised when trapped) and is then _pydecimal's from_float value; a tuple or list is its dectuple_as_str text parsed exactly; anything else the conversion TypeError."
    source := "Modules/_decimal/_decimal.c:2208-2237, 2270-2323, 2351-2379, 2402-2417, 2462-2483, 2560-2591, 2595-2715, 2739-2762, 2955-2979, 3181-3212, 3279-3287"
    status := .proven, prop := ``CDecNewExact, thm := some ``cDecNewExact_proven
    notes := "The str clause goes through cParse (Parse.lean), whose agreement with _pydecimal is decimal-parse-c-accepts-py*. mpd_qset_string/mpd_qmul/mpd_qpow under maxcontext are concrete (InCLimits); MPD_Malloc_error not modelled. Wrong functions rejected: rounding to the context, not signalling FloatOperation, raising ConversionSyntax when InvalidOperation is untrapped, copying an exact Decimal, keeping a NaN's sign. Difftested (cnew, m=new) on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): seeds 237, 238, 239 x 17000 at 100%, incl. NUL, underscores, Unicode spaces and digits, 1e999999999999999999, tuples with bad signs/digits/exponents, -0.0/inf/nan/subnormal floats, ints near 2**63/2**64 and 10**5000, Decimal subclasses." },
  { id := "decimal-c-create-decimal-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_from_long", "_decimal_Context_create_decimal_impl", "PyDec_FromObject", "PyDecType_FromSsize", "PyDecType_FromUnicode", "PyDecType_FromCString", "PyDecType_FromLong", "PyDecType_FromFloat", "PyDecType_FromSequence", "dec_apply"]
    statement := "Context.create_decimal(num) for every mpd_qfinalize: no argument is 0 rounded; a str with any space, underscore or NUL is the positive NaN with ConversionSyntax (raised as InvalidOperation when trapped), nothing stripped; an int is rounded exactly; a Decimal NaN with more payload digits than prec - clamp is the same conversion error, any other Decimal is rounded; a float merges FloatOperation then is from_float rounded; a tuple raises what dectuple_as_str raises or is parsed under the context; anything else the TypeError."
    source := "Modules/_decimal/_decimal.c:2327-2346, 2382-2397, 2441-2459, 2533-2556, 2717-2736, 2928-2952, 3151-3176, 3216-3262, 3302-3307"
    status := .proven, prop := ``CCreateDecimalExact, thm := some ``cCreateDecimalExact_proven
    notes := "mpd_qfinalize is the parameter fin (difftest: _pydecimal's _fix with traps off). Wrong functions rejected: Decimal() (stripping, no rounding), ignoring underscores, keeping a long NaN payload, raising ConversionSyntax, not signalling FloatOperation. Difftested (cnew, m=create) on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), seeds 237-239 x 17000 at 100%; create_decimal(' 1'), ('1_0'), ('1\\x00'), ('1\\u2003') raise InvalidOperation [ConversionSyntax] while Decimal() accepts all but NUL." },
  { id := "decimal-c-from-float-number-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_from_float_impl", "_decimal_Decimal_from_number_impl", "PyDecType_FromNumberExact", "_decimal_Context_create_decimal_from_float_impl", "PyDecType_FromFloatExact", "PyDecType_FromFloat"]
    statement := "Decimal.from_float(f) is _pydecimal's from_float value with no condition set (FloatOperation included), an int exactly, anything else TypeError('argument must be int or float'); a subclass gets what calling it returns; Decimal.from_number takes a Decimal (itself when exact), an int, or a float after FloatOperation, and refuses a str, tuple or list with the conversion TypeError; Context.create_decimal_from_float is the from_float value rounded, without FloatOperation."
    source := "Modules/_decimal/_decimal.c:2595-2736, 3037-3054, 3059-3083, 3105-3122, 3140-3148"
    status := .proven, prop := ``CFromFloatNumberExact, thm := some ``cFromFloatNumberExact_proven
    notes := "Twin difference on record: _pydecimal's message ends in a period (_pydecimal.py:754) and _pydecimal applies the int/str limit to ints (decimal-pydecimal-int-max-str-digits). CURRENT_CONTEXT is the current context argument. Wrong functions rejected: FloatOperation in from_float or create_decimal_from_float, a str accepted by from_number, the exact Decimal for a subclass, no rounding in create_decimal_from_float. Difftested (cnew, m=ff/fn/cdf) on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), seeds 237-239 x 17000 at 100%." },
  { id := "decimal-c-dectuple-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dectuple_as_str", "sequence_as_tuple"]
    statement := "dectuple_as_str checks length 3, the sign (int, C long, 0 or 1), the exponent ('F'/'n'/'N' exactly or an int in ssize_t), the coefficient (a tuple or list of ints 0..9), each with its exact ValueError/OverflowError in that order; a valid number is the sign, the digits ('0' for none), 'E' and the exponent; an infinity drops its checked digits."
    source := "Modules/_decimal/_decimal.c:2764-2776, 2779-2925"
    status := .proven, prop := ``CDectupleExact, thm := some ``cDectupleExact_proven
    notes := "Wrong functions rejected: sign 2 accepted, 'f' accepted, the empty coefficient as '', keeping an infinity's digits, the overflow check after the range check. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): (2,(1,),0), (2**63,(1,),0), (0,(1,),'f'), (0,(1,),1.0), (0,1,0), (0,(10,),0), (1,(),5) -> -0E+5, (0,(1,2),'F') -> Infinity; difftested through cnew." },
  { id := "decimal-c-imag-repr-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_imag", "_dec_settriple", "dec_repr", "unicode_fromascii"]
    statement := "Decimal.imag is a new Decimal('0') for every value; repr(d) is \"Decimal('\" + str + \"')\" and equals _pydecimal's repr whenever that returns; str through unicode_fromascii is _pydecimal's str; unicode_fromascii keeps exactly the first size characters."
    source := "Modules/_decimal/_decimal.c:2420-2438, 3574-3586, 3611-3627, 6011-6024"
    status := .proven, prop := ``CImagReprExact, thm := some ``cImagReprExact_proven
    notes := "Wrong functions rejected: imag returning self or -0, repr with the engineering string or the subclass name, dropping the last character. Difftested (cnew, m=imag/repr) on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315)." },
  { id := "decimal-c-flags-as-exception-first", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["flags_as_exception", "runtime_error_ptr"]
    statement := "For every status word, flags_as_exception returns signal s exactly when s meets the word and no earlier signal_map row does; a word meeting no row is RuntimeError('internal error in flags_as_exception')."
    source := "Modules/_decimal/_decimal.c:290-300, 403-410, 418-430"
    status := .proven, prop := ``CFlagsAsExceptionFirst, thm := some ``cFlagsAsExceptionFirst_proven
    notes := "Wrong functions rejected: the last matching row (Rounded for Overflow|Inexact|Rounded), the lowest bit's signal (Clamped first), always InvalidOperation, None for a non-empty word. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): traps [Overflow, Inexact, Rounded], create_decimal('1E+10') under Emax=5 raises Overflow; traps [Inexact, Rounded] raises Inexact. Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-flags-as-list-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["flags_as_list"]
    statement := "For every status word, flags_as_list is a sublist of the fixed order (the five cond_map conditions, then signal_map after InvalidOperation) whose members are exactly the conditions whose own bit is set and the signals after InvalidOperation that meet the word; so the full list is fixed for each of the 2^15 words."
    source := "Modules/_decimal/_decimal.c:290-313, 448-478"
    status := .proven, prop := ``CFlagsAsListExact, thm := some ``cFlagsAsListExact_proven
    notes := "Wrong functions rejected: reordering or dropping entries when several signals are set, InvalidOperation once per bit, a FpuError entry, _pydecimal's Clamped-first order. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): the Overflow exception's args are ([Overflow, Inexact, Rounded],). Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-list-as-flags-bits", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["list_as_flags", "exception_as_flag", "context_settraps_list", "context_setstatus_list"]
    statement := "For every context and list of signal classes, list_as_flags and the traps/flags list setters store a word holding condition bit b exactly when some listed signal's signal_map flag holds b (InvalidOperation sets all seven IEEE_Invalid_operation bits); only the named word changes; after Context(traps=[InvalidOperation]) a ConversionSyntax status raises InvalidOperation."
    source := "Modules/_decimal/_decimal.c:290-300, 432-445, 503-524, 1144-1161, 1209-1227"
    status := .proven, prop := ``CListAsFlagsBits, thm := some ``cListAsFlagsBits_proven
    notes := "exception_as_flag is the per-element step (its KeyError branch is in decimal-c-signal-lists-exact). Wrong functions rejected: one bit for InvalidOperation, OR-ing into the old word, setting status for traps, dropping the last element. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(traps=[InvalidOperation]).create_decimal('x') raises InvalidOperation([ConversionSyntax]); c2.traps = c1.flags after c1 flagged ConversionSyntax makes c2.create_decimal('y') raise. Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-templates-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["init_basic_context", "init_extended_context"]
    statement := "init_basic_context and init_extended_context overwrite the whole context whatever it held, and the result equals what C's Context() builds from the arguments _pydecimal defines BasicContext/ExtendedContext with; BasicContext reads rounding ROUND_HALF_UP and prints prec 9 with traps [Clamped, InvalidOperation, DivisionByZero, Overflow, Underflow], ExtendedContext ROUND_HALF_EVEN, prec 9, no traps."
    source := "Modules/_decimal/_decimal.c:1428-1432, 1601-1624, 7910-7922; Lib/_pydecimal.py:6172-6182"
    status := .proven, prop := ``CTemplatesExact, thm := some ``cTemplatesExact_proven
    notes := "Wrong functions rejected: traps = Underflow|Clamped without the default traps, ROUND_HALF_EVEN in BasicContext, keeping the object's old status or capitals, prec 28, trapping Inexact. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): repr(BasicContext) equals repr(Context(prec=9, rounding=ROUND_HALF_UP, traps=[DivisionByZero, Overflow, InvalidOperation, Clamped, Underflow], flags=[])), and likewise ExtendedContext. Difftested (cnew, m=tmpl). Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-settriple-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_dec_settriple"]
    statement := "For every prior mpd_t, sign MPD_POS/MPD_NEG, word v and exponent, _dec_settriple leaves the value (-1)**sign * v * 10**exp in one word, digits = the digit count of v, the low flags = sign, the memory flags unchanged; through its callers Decimal.imag is 0 and _dec_mpd_radix is Decimal(10)."
    source := "Modules/_decimal/_decimal.c:2419-2438, 5157-5169, 6011-6024"
    status := .proven, prop := ``CSettripleExact, thm := some ``cSettripleExact_proven
    notes := "Model MpdWords (CNew.lean): flags split into memory bits and sign/special bits; mpd_set_flags is libmpdec/mpdecimal.c:738-743, mpd_setdigits :622-627. Wrong functions rejected: ignoring v or exp, keeping the old length, digits 0, the sign bit for MPD_POS, clearing the memory flags. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Decimal(5).radix() is Decimal('10'), Decimal('-1.5').imag is Decimal('0'). Difftested (cnew, m=imag/radix). Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-create-decimal-str", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Context_create_decimal_impl", "PyDec_FromObject", "PyDecType_FromUnicode", "PyDecType_FromCString"]
    statement := "For every rounding function, context and ASCII str, create_decimal parses with mpd_qset_string (payload limit prec - clamp): a finite parse is fin of it under the context (status merged, raised when trapped), a syntax error the positive NaN with ConversionSyntax, an infinity unrounded, a NaN payload through fin; for an ordinary numeric string create_decimal(s) is Decimal(s) rounded; under prec 3 create_decimal('1.23456') is 1.23 with Inexact and Rounded."
    source := "Modules/_decimal/_decimal.c:2327-2346, 2382-2397, 3216-3262, 3302-3307"
    status := .proven, prop := ``CCreateDecimalStr, thm := some ``cCreateDecimalStr_proven
    notes := "fin is mpd_qfinalize (the concrete conjunct uses finFix, _pydecimal's _fix, the difftest instance). Wrong functions rejected: never rounding (Decimal()'s exact parse), rounding an infinity, mpd_maxcontext's payload limit, stripping whitespace. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(prec=3).create_decimal('1.23456') is Decimal('1.23') with Inexact and Rounded; create_decimal('12345') is Decimal('1.23E+4'). Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-from-float-int-paths", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["PyDecType_FromFloat", "_decimal_Context_create_decimal_from_float_impl", "PyDecType_FromNumberExact", "_decimal_Decimal_from_number_impl"]
    statement := "create_decimal_from_float(n) for an int is the exact int rounded under the context with no FloatOperation, a non-int non-float is TypeError('argument must be int or float') with nothing written; from_number(n) and PyDecType_FromNumberExact give an int exactly; from_number of a float with FloatOperation untrapped merges FloatOperation and is _pydecimal's from_float value exactly."
    source := "Modules/_decimal/_decimal.c:2595-2619, 2717-2736, 3059-3083, 3105-3122, 3140-3148"
    status := .proven, prop := ``CFromFloatIntPaths, thm := some ``cFromFloatIntPaths_proven
    notes := "Twin difference on record: _pydecimal.from_number's TypeError is 'Cannot convert %r to Decimal' (_pydecimal.py:715), C's 'conversion from %s to Decimal is not supported'. Wrong functions rejected: refusing or not rounding ints in create_decimal_from_float, FloatOperation for an int, Decimal('0') for ints/floats in from_number, rounding a float in from_number. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): Context(prec=3).create_decimal_from_float(12345) is Decimal('1.23E+4'), no FloatOperation; create_decimal_from_float('1') is the TypeError; Decimal.from_number(-7) is Decimal('-7') without FloatOperation, from_number(1.5) sets it. Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-dectuple-nan-digits", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dectuple_as_str"]
    statement := "dectuple_as_str of (s, digits, 'n') is +NaN/-NaN and the digits (no '0' for none), of 'N' sNaN likewise; an exponent int outside ssize_t is OverflowError('Python int too large to convert to C ssize_t'); at any position after valid digits a non-int digit or an int outside 0..9 is ValueError('coefficient must be a tuple of digits'), an int outside a C long OverflowError('Python int too large to convert to C long')."
    source := "Modules/_decimal/_decimal.c:2779-2925"
    status := .proven, prop := ``CDectupleNanDigits, thm := some ``cDectupleNanDigits_proven
    notes := "With decimal-c-dectuple-exact (length, sign, exponent text, valid numbers and infinities) every branch of the body is stated. Wrong functions rejected: 'n' as sNaN, '0' for an empty NaN payload, digit -1 or 10 accepted anywhere, a float digit accepted, an out-of-long digit as ValueError. Smoke-tested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315): (0,(1,2),'n') -> NaN12, (1,(1,2),'N') -> -sNaN12, (0,(),'n') -> NaN; (0,(-1,),0), (0,(1.0,),0), (0,('1',),0) ValueError; (0,(2**63,),0) C long OverflowError; (0,(1,),2**63) ssize_t OverflowError. Difftested on 3.15.2 with the C _decimal (PYTHONPATH=~/pf/tmp/dec315), DECIMAL_DIFF_ONLY=cnew and ctxobj and the default mix, seeds 241, 242 x 17000 at 100%." },
  { id := "decimal-c-richcompare-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_richcompare", "convert_op_cmp", "numerator_as_decimal", "multiply_by_denominator"]
    statement := "For every context, Decimal v and operator: two non-NaN Decimals compare by exact numeric order with nothing written (the _pydecimal answer for == and <); a quiet NaN under ==/!= gives op == != with nothing written; a NaN under an ordering or any sNaN merges InvalidOperation (raised if trapped, else op == !=); an int n compares as Decimal(n); a float compares exactly as Decimal.from_float(f), setting FloatOperation, which raises only under an ordering when trapped; a complex under ==/!= is its real part when imag == 0.0 and NotImplemented otherwise, under an ordering it is any other object; isinstance(w, Rational) raising propagates, False gives NotImplemented; a Rational n/d with finite v compares v*d (sign of d folded in) with n, a product past MPD_MAX_PREC digits raises ValueError('exact conversion for comparison failed'), errors reading numerator or denominator propagate, and for a special v the denominator is never read."
    source := "Modules/_decimal/_decimal.c:3410-3484, 3492-3562, 5670-5726; Modules/_decimal/libmpdec/mpdecimal.c:2230-2276, 2331-2341"
    status := .proven, prop := ``CRichCompareExact, thm := some ``cRichCompareExact_proven
    notes := "Model CRich.lean (cConvertOpCmp, cmpRatTail, cMultiplyByDenominator, cNumeratorAsDecimal, richFinish; mpd_qcmp as mpdQcmp over _mpd_cmp's tests = cmpVal). Wrong functions rejected on 3.15.2 C _decimal: raising InvalidOperation for a quiet NaN under == (D('nan')==D(1) is False, no flag); raising FloatOperation under == when trapped (D(1)==1.0 is True and sets the flag; < raises); treating complex(1,-0.0) as NotImplemented (it is True) or complex(1,nan) as equal (NotImplemented); comparing a Rational through float (D(0.1)==Fraction(1,10) is False, D('0.1')==Fraction(1,10) True); reading the denominator for an infinity (a raising denominator gives False for inf/nan, propagates for finite). C vs Py: _pydecimal raises the int/str-limit ValueError for a Fraction comparison past 4300 digits, C does not; _pydecimal duck-types Complex (numbers.Complex with .imag), C uses PyComplex_Check. Difftest: decimal_diff.py cr/rich, 100% on seeds 244-246." },
  { id := "decimal-c-hash-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_hash", "_dec_hash"]
    statement := "For every cached hash state reachable from -1, dec_hash returns _dec_hash's answer and caches it (a signaling NaN raises TypeError('Cannot hash a signaling NaN value') on every call, leaving -1); a finite Decimal hashes as the Fraction of the same value, Decimal(n) as int n, an infinity as the float infinity of its sign, a quiet NaN by identity, and no successful answer is -1."
    source := "Modules/_decimal/_decimal.c:5820-5943; Python/pyhash.c:143-146"
    status := .proven, prop := ``CDecHashExact, thm := some ``cDecHashExact_proven
    notes := "Model cDecHash/cDecHashVal (CRich.lean) over cHash (HashConsistentC). Wrong functions rejected on 3.15.2 C _decimal: returning -1 for Decimal(-1) (it is -2); caching the sNaN error (both calls raise TypeError with no period); one hash for all NaNs (two live NaNs hash by identity, hash(a) == object.__hash__(a)); hashing 0.5 differently from Fraction(1,2) and 0.5 (all 1152921504606846976). Difftest cr/hash calls dec_hash twice and compares with hash(Fraction)." },
  { id := "decimal-c-hash-float", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_hash", "_dec_hash"]
    statement := "For every finite float f, hash(Decimal.from_float(f)) == hash(f)."
    source := "Built-in Types, Hashing of numeric types; Modules/_decimal/_decimal.c:5820-5932; Python/pyhash.c:84-141"
    status := .open, prop := ``CDecHashFloat
    notes := "Missing: _dec_hash's modular arithmetic joined to _Py_HashDouble's mantissa loop for every binary64 value. The infinity case is proven in decimal-c-hash-exact. Difftest cr/hashf agrees 100% on seeds 244-246." },
  { id := "decimal-c-int-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["nm_dec_as_long"]
    statement := "For every context and Decimal, int(d) truncates a finite value toward zero with no digit limit (equal to _pydecimal's int() whenever that converts at most 4300 digits), a NaN raises ValueError('cannot convert NaN to integer') and an infinity OverflowError('cannot convert Infinity to integer')."
    source := "Modules/_decimal/_decimal.c:4612-4618, 3894-3976"
    status := .proven, prop := ``CNmDecAsLongExact, thm := some ``cNmDecAsLongExact_proven
    notes := "nm_dec_as_long is dec_as_long(dec, context, MPD_ROUND_DOWN), cToInt .down (CMethods). Wrong functions rejected on 3.15.2 C _decimal: rounding half-even (int(D('3.5')) is 3) or floor (int(D('-1.9')) is -1); _pydecimal's capitalised messages (C: 'cannot convert NaN to integer', 'cannot convert Infinity to integer'); applying the 4300-digit limit (C has none)." },
  { id := "decimal-c-bool-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["nm_nonzero"]
    statement := "For every Decimal, bool(d) is False exactly for a finite value with a zero coefficient (any sign and exponent) and equals _pydecimal's __bool__; NaNs and infinities are true."
    source := "Modules/_decimal/_decimal.c:4621-4624; Modules/_decimal/libmpdec/mpdecimal.c:342-346"
    status := .proven, prop := ``CNmNonzeroExact, thm := some ``cNmNonzeroExact_proven
    notes := "mpd_iszero is !special && coefficient zero. Wrong functions rejected on 3.15.2 C _decimal: NaN false (bool(D('nan')) is True); negative zero true (bool(D('-0')) False); zero with a positive exponent true (bool(D('0E+5')) False); -inf false (True)." },
  { id := "decimal-c-pow-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["nm_mpd_qpow"]
    statement := "For every mpd_qpow and mpd_qpowmod, context and operands: NotImplemented with nothing written when the base, then the exponent, then a modulus other than None is not a Decimal or int; otherwise one mpd_qpow (no modulus) or mpd_qpowmod (converted modulus) under the current context, its status merged and the first trapped signal raised."
    source := "Modules/_decimal/_decimal.c:4665-4709"
    status := .proven, prop := ``CNmPowExact, thm := some ``cNmPowExact_proven
    notes := "libmpdec operations are parameters; the difftest instance is _pydecimal's power and _power_modulo (traps off). Wrong functions rejected on 3.15.2 C _decimal: TypeError instead of NotImplemented for a str modulus (D(2).__pow__(10,'x') is NotImplemented); ignoring the modulus (pow(D(2),10,1000) is 24); converting a non-integral exponent with a modulus (pow(D(2),D('0.5'),7) raises InvalidOperation from qpowmod)." },
  { id := "decimal-c-strdup-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_strdup"]
    statement := "For every byte string src, dec_strdup returns all its bytes, embedded NULs included, followed by a NUL; after the NUL-fill branch sets byte 0 to '_', the C string libmpdec reads is '_' plus the spec up to its next NUL, as cFormat models it."
    source := "Modules/_decimal/_decimal.c:3631-3642, 3791-3800"
    status := .proven, prop := ``DecStrdupExact, thm := some ``decStrdupExact_proven
    notes := "Wrong functions rejected on 3.15.2 C _decimal: stopping the copy at the first NUL (then the '_' substitution reads nothing past byte 0, but format(D('1.5'), '\\0<5') is '1.5\\x00\\x00'); keeping the text after a second NUL (format(D('1234.5'), '\\0<10\\0xyz') formats with '<10'); no terminator (libmpdec would read past the buffer). Difftest cr/nulfill." },
  { id := "decimal-c-replace-fillchar-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_replace_fillchar"]
    statement := "For every formatted output whose characters are non-NUL code points written as UTF-8 with the 0xff placeholder fill, dec_replace_fillchar turns exactly the fill bytes into NUL, giving the output written with a NUL fill, and keeps the terminator."
    source := "Modules/_decimal/_decimal.c:3645-3651, 3875-3877"
    status := .proven, prop := ``DecReplaceFillcharExact, thm := some ``decReplaceFillcharExact_proven
    notes := "Wrong functions rejected on 3.15.2 C _decimal: stopping at the first fill byte (format(D('-1.5'), '\\0^9') has fills on both sides); replacing only leading fills; touching UTF-8 bytes of a multibyte separator (the override decimal_point 'é' and thousands_sep U+00A0 survive). Difftest cr/nulfill compares the UTF-8 output bytewise." },
  { id := "decimal-c-dict-get-item-string-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dict_get_item_string"]
    statement := "For every override dict lookup and key: an absent key leaves the field, a lookup error propagates, a non-str value raises TypeError('bad argument type for built-in operation'), a str with a lone surrogate raises UnicodeEncodeError, and any other str gives the UTF-8 of its code points before the first NUL."
    source := "Modules/_decimal/_decimal.c:3680-3702"
    status := .proven, prop := ``DictGetItemStringExact, thm := some ``dictGetItemStringExact_proven
    notes := "Wrong functions rejected on 3.15.2 C _decimal: keeping text after a NUL (thousands_sep 'a\\0b' formats 1234.5 as '1a234.5'); str() of a non-str (int value raises TypeError 'bad argument type for built-in operation'); an empty dict as an error (D('1234.5').__format__('n', {}) is '1234.5'); encoding a surrogate with surrogatepass (raises UnicodeEncodeError). Difftest cr/nulfill passes override dicts." },
  { id := "decimal-c-pydec-format-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["pydec_format"]
    statement := "For every import outcome, locale, context, value and spec: an import error propagates and nothing is cached; otherwise the class is cached, and for every value whose str() _pydecimal reads back the result is _pydecimal's formatting of that value with the context's capitals and rounding, each ValueError replaced by ValueError('invalid format string'); an error constructing the _pydecimal value propagates unchanged."
    source := "Modules/_decimal/_decimal.c:3710-3744, 3802-3808"
    status := .proven, prop := ``CPydecFormatExact, thm := some ``cPydecFormatExact_proven
    notes := "Wrong functions rejected on 3.15.2 C _decimal: passing _pydecimal's own message (format(D(1),'x') says 'invalid format string'); ignoring the context's capitals (Context(capitals=0): format(D('1E+10'),'z') is '1e+10'); replacing the constructor's ValueError too (format(D(10**4300),'_') leaks the int-limit message, see decimal-c-pydec-format-int-limit). Difftest cr/pyfmt runs only specs the bundled libmpdec 2.5.1 rejects." },
  { id := "decimal-c-pydec-format-int-limit", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["pydec_format", "_decimal_Decimal___format___impl"]
    statement := "Every ValueError pydec_format raises is ValueError('invalid format string'), for every value within the C limits (the comment at _decimal.c:3737-3738)."
    source := "Modules/_decimal/_decimal.c:3723-3741; Lib/_pydecimal.py:596"
    status := .refuted, prop := ``PydecFormatOnlyInvalidSpec, thm := some ``pydecFormatOnlyInvalidSpec_refuted
    bug := some "decimal-c-format-fallback-int-limit"
    notes := "Counterexample format(Decimal(10**4300), '_'): the fallback's _pydecimal.Decimal(str(d)) raises the int/str-limit ValueError. Bug decimal-c-format-fallback-int-limit." },
  { id := "decimal-c-dict-as-flags-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dict_as_flags"]
    statement := "dict_as_flags: a non-dict (a list or tuple of signals included) is TypeError('argument must be a signal dict'); a dict or frozendict of length other than 9 is KeyError('invalid signal dict') before any lookup; the nine signals are looked up in signal_map order, each value's truth test right after its lookup, and the first failure ends the run: an exception of the lookup or of __bool__ comes out unchanged (DEC_ERR_OCCURRED), a missing signal is the KeyError (DEC_INVALID_SIGNALS); otherwise the word has exactly the bits of the true signals."
    source := "Modules/_decimal/_decimal.c:549-589"
    status := .proven, prop := ``DictAsFlagsExact, thm := some ``dictAsFlagsExact_proven
    notes := "Python code called from C (__bool__, a dict key's __eq__) is any function on the heap of contexts and SignalDicts: it may raise and may change them. The dict is its length and a lookup function, any for the theorem; _pydecimal accepts no frozendict. Tested by difftest sdh (raising and re-entrant __bool__, frozendict, wrong lengths, foreign keys) and wrong functions in CWrong.lean." },
  { id := "decimal-c-signaldict-getitem-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_getitem"]
    statement := "ctx.flags[key]: ValueError('invalid signal dict') for a released SignalDict; for a signal, True exactly when the word has one of that signal's bits (one of seven for InvalidOperation); KeyError(invalid_signals_err) for any other key, by identity, with no __hash__ or __eq__ call."
    source := "Modules/_decimal/_decimal.c:702-716"
    status := .proven, prop := ``SdGetitemExact, thm := some ``sdGetitemExact_proven
    notes := "For every heap, SignalDict and key. Difftest sdh." },
  { id := "decimal-c-signaldict-setitem-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_setitem"]
    statement := "ctx.flags[key] = value and del ctx.flags[key], in order: ValueError('invalid signal dict') for a released SignalDict, ValueError('signal keys cannot be deleted'), KeyError(invalid_signals_err) before the value's truth test, the truth test's exception with nothing written, else exactly the signal's bits are set or cleared in that one word, and no other context or word changes."
    source := "Modules/_decimal/_decimal.c:719-751"
    status := .proven, prop := ``SdSetitemExact, thm := some ``sdSetitemExact_proven
    notes := "Python code called from C (__bool__, a dict key's __eq__) is any function on the heap of contexts and SignalDicts: it may raise and may change them. The write goes through the pointer as it is after the truth test; if that made it NULL the model says crash (python/cpython#155493, open, a duplicate). Difftest sdh." },
  { id := "decimal-c-signaldict-richcompare-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["signaldict_richcompare"]
    statement := "Comparisons of a SignalDict: ValueError('invalid signal dict') for a released operand on either side, for all six operators, and for a right operand whose word C reads as 0 (an empty dict, [], 0.0); the ordering operators are otherwise NotImplemented; == with a SignalDict is equality of the raw words and != its negation; with a dict the word is compared with dict_as_flags of it, an invalid dict is NotImplemented and an exception of its Python code propagates; any other object is NotImplemented."
    source := "Modules/_decimal/_decimal.c:791-824"
    status := .proven, prop := ``SdRichcompareExact, thm := some ``sdRichcompareExact_proven
    notes := "Python code called from C (__bool__, a dict key's __eq__) is any function on the heap of contexts and SignalDicts: it may raise and may change them. C reads SdFlagAddr(w) before it knows that w is a SignalDict (python/cpython#158063, open, a duplicate): whether that word is 0 is a parameter for objects other than a dict, and a read past a 16-byte object is outside the model. A NULL pointer after the dict's code ran is a crash (python/cpython#155493). Difftest sdh compares every pair of words." },
  { id := "decimal-c-context-dealloc-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_dealloc", "context_clear"]
    statement := "After context_dealloc, both SignalDicts of the context refuse every operation (len, iter, repr, copy, [], []=, del, six comparisons) with ValueError('invalid signal dict'), whatever the arguments, every other context and SignalDict is as it was, and no pointer to the freed context is left."
    source := "Modules/_decimal/_decimal.c:1507-1529"
    status := .proven, prop := ``ContextDeallocExact, thm := some ``contextDeallocExact_proven
    notes := "WF and Linked are type invariants, established by context_new (decimal-c-context-new-exact). When the object is freed (reference counts, the garbage collector) is outside the model. Difftest sdh." },
  { id := "decimal-c-ctx-setters-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_setprec", "context_setemin", "context_setemax", "context_setcapitals", "context_setclamp"]
    statement := "The C setters of prec, Emin, Emax, capitals and clamp, for every context and value: an int or bool in [1, MAX_PREC], [MIN_EMIN, 0], [0, MAX_EMAX], {0, 1}, {0, 1} is stored and nothing else changes; any other ssize_t is ValueError with that setter's text; an int past ssize_t is OverflowError('Python int too large to convert to C ssize_t'); a non-int is TypeError('an integer is required'); NULL is the SystemError of PyErr_BadInternalCall; every refusal leaves the context unchanged."
    source := "Modules/_decimal/_decimal.c:954-1011, :1105-1121, :1255-1272; Objects/longobject.c:707-751"
    status := .proven, prop := ``CtxSettersExact, thm := some ``ctxSettersExact_proven
    notes := "64-bit build. _pydecimal has no upper limits (it accepts prec = 10**18). clamp = 2**32 is refused: BOUNDS_CHECK maps it to INT_MAX before the cast to int. Difftest sdh and ctxobj." },
  { id := "decimal-c-context-setattr-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_setattr"]
    statement := "ctx.name = value: deleting any attribute is AttributeError('context attributes cannot be deleted') before the name is looked at; traps and flags write their own word from a SignalDict or a dict (dict_as_flags' errors propagate, a list or anything else is TypeError('argument must be a signal dict')), before the type is consulted; every other name, a non-str one included, is PyObject_GenericSetAttr's, which for a plain Context reaches the setter of that name."
    source := "Modules/_decimal/_decimal.c:1316-1334, :1164-1186, :1230-1252, :1759-1773"
    status := .proven, prop := ``ContextSetattrExact, thm := some ``contextSetattrExact_proven
    notes := "PyObject_GenericSetAttr is a parameter; the getset table is modelled for the six writable names. A SignalDict with a NULL pointer crashes the interpreter (python/cpython#161389, recorded by decimal-c-signaldict-null-settraps). The context stays alive while the dict's Python code runs (the caller holds a reference). Difftest sdh." },
  { id := "decimal-c-context-new-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_new"]
    statement := "Context.__new__, for every template: the new context has every field of default_context_template, flags included, with capitals 1 (dflt_ctx: prec 28, Emax 999999, Emin -999999, ROUND_HALF_EVEN, clamp 0, traps InvalidOperation, DivisionByZero, Overflow, when there is no template yet); its two SignalDicts are new, distinct and read its own two words; no other context or SignalDict changes, so no two contexts share one; the arguments are ignored."
    source := "Modules/_decimal/_decimal.c:1435-1486"
    status := .proven, prop := ``ContextNewExact, thm := some ``contextNewExact_proven
    notes := "Fresh states what the allocator guarantees (three new objects); allocation failure is outside the model, and the exact type and a subclass differ only in the allocator. Difftest sdh and ctxobj, over templates with flags and capitals 0. The branch without a template runs only while the module is initialised and is not reachable from the difftest." },
  { id := "decimal-c-context-init-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["context_init_impl"]
    statement := "Context.__init__ is the assignments prec, rounding, Emin, Emax, capitals, clamp, traps, flags in that order, None skipping its field alone, a list accepted for traps and flags; the first failure ends it with that exception and what was assigned before stays (ctx.__init__(prec=5, clamp=7) raises with prec changed); valid ints, a mode name and lists of signals give exactly that context."
    source := "Modules/_decimal/_decimal.c:1557-1567, :1337-1395"
    status := .proven, prop := ``CInitExact, thm := some ``cInitExact_proven
    notes := "Each assignment is decimal-c-context-setattr-exact and decimal-c-ctx-setters-exact. Difftest sdh (with SignalDict, dict, frozendict and list arguments, on contexts in use) and ctxobj." },
  { id := "decimal-c-dec-from-long-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_from_long", "PyDecType_FromLong", "PyDecType_FromLongExact"]
    statement := "dec_from_long hands every int over exactly, sign and magnitude, then finalizes once under the given context: an int64 value through mpd_qset_i64 (INT64_MIN included), any other through its base-2**30 digits with the sign apart, and both routes give the same decimal; PyDecType_FromLong is this under the current context and PyDecType_FromLongExact under maxcontext, so Decimal(n) == n for every int of at most MAX_PREC digits."
    source := "Modules/_decimal/_decimal.c:2488-2591; Objects/longobject.c:6883-6922; libmpdec/mpdecimal.c:1103-1125"
    status := .proven, prop := ``DecFromLongExact, thm := some ``decFromLongExact_proven
    notes := "libmpdec is taken as a specification, not mirrored: mpd_qimport_u32 is the number its digits denote, then mpd_qfinalize (a parameter). Memory exhaustion (MPD_Malloc_error, PyErr_NoMemory) is outside the model. So is mpd_qimport_u32's Invalid_operation for an array too long for mpd_ssize_t. 64-bit build with 30-bit digits. Difftest lconv (from, create) around 2**30, 2**63, 2**64 and past 4300 digits." },
  { id := "decimal-c-dec-as-long-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["dec_as_long"]
    statement := "dec_as_long, for every context, value and rounding mode: ValueError('cannot convert NaN to integer') or OverflowError('cannot convert Infinity to integer'); any finite value gives an int, the value itself for an exponent >= 0, else the magnitude the mode prescribes with the sign, the same by the int64 route and by the digit route; the context's own mode and precision do not matter and no flag is set."
    source := "Modules/_decimal/_decimal.c:3894-3976; libmpdec/mpdecimal.c:1339-1440, :7300-7350"
    status := .proven, prop := ``DecAsLongExact, thm := some ``decAsLongExact_proven
    notes := "libmpdec is taken as a specification, not mirrored: mpd_qround_to_int rounds by roundSpec and is silent, mpd_qexport_u32 gives the base-2**30 digits. mpd_qget_i64 is mirrored. Memory exhaustion (MPD_Malloc_error, PyErr_NoMemory) is outside the model. Difftest lconv." },
  { id := "decimal-c-floor-ceil-trunc-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___floor___impl", "_decimal_Decimal___ceil___impl", "_decimal_Decimal___trunc___impl", "dec_as_long"]
    statement := "math.floor(d), math.ceil(d) and math.trunc(d) of a C Decimal are, for every finite d, the greatest int <= d, the least int >= d, and the one of the two toward zero (equal to int(d)); a NaN is ValueError('cannot convert NaN to integer'), an infinity OverflowError('cannot convert Infinity to integer'); the current context has no influence and stays as it was."
    source := "Modules/_decimal/_decimal.c:5737-5745, :5808-5816, :5994-6002; decimal docs; numbers.Real"
    status := .proven, prop := ``FloorCeilTruncExact, thm := some ``floorCeilTruncExact_proven
    notes := "libmpdec is taken as a specification, not mirrored: see decimal-c-dec-as-long-exact. _pydecimal differs: its texts are 'cannot round a NaN' and 'cannot round an infinity' (floor, ceil), and past 4300 digits it raises the int/str-limit ValueError (decimal-int-conversions-py-or-limit). Difftest lconv." },
  { id := "decimal-c-round-method-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___round___impl", "dec_as_long"]
    statement := "Decimal.__round__ in C: without an argument the nearest int, ties to even whatever the context's mode, with dec_as_long's errors for NaN and infinity and the context untouched; with one, TypeError('optional arg must be an integer') for a non-int (None included), OverflowError past ssize_t, else mpd_qquantize(self, 1E-n) under the current context (n = -2**63 as exponent 2**63 - 1), its value returned as a Decimal, its conditions merged into the flags and a trapped one raised."
    source := "Modules/_decimal/_decimal.c:4254-4295"
    status := .proven, prop := ``RoundMethodExact, thm := some ``roundMethodExact_proven
    notes := "libmpdec is taken as a specification, not mirrored: mpd_qquantize is a parameter (the theorem holds for every one; the difftest runs _pydecimal's quantize for it). _pydecimal says 'Second argument to round should be integral' and has no OverflowError. Difftest lconv." },
  { id := "decimal-c-as-integer-ratio-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal_as_integer_ratio_impl", "dec_as_long"]
    statement := "Decimal.as_integer_ratio() in C returns for every finite value, of any length, the pair (n, d) in lowest terms with d > 0 and n/d the exact value, (0, 1) for a zero of any sign and exponent; ValueError('cannot convert NaN to integer ratio') and OverflowError('cannot convert Infinity to integer ratio') otherwise; the context is untouched. _pydecimal agrees up to 4300 digits and raises the int/str-limit ValueError past them."
    source := "Modules/_decimal/_decimal.c:3991-4090; decimal docs"
    status := .proven, prop := ``CRatioExact, thm := some ``cRatioExact_proven
    notes := "The numerator goes through dec_as_long (decimal-c-dec-as-long-exact), whose libmpdec calls are a specification. Memory exhaustion (MPD_Malloc_error, PyErr_NoMemory) is outside the model. 10**abs(exp) for an exponent near 10**18 is such a case. Difftest lconv." },
  { id := "decimal-c-format-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "Decimal.__format__(spec[, override]) in C, in order: a lone surrogate is UnicodeEncodeError; a spec ending in N warns before it is parsed, and a warning turned into an error is raised; the spec up to an embedded NUL, a leading NUL read as a fill character, goes to mpd_parse_fmt_str, and when that refuses it the result is pydec_format's for the original spec; an override that is not a dict is TypeError; the separators come from the override or the locale (decimal-c-format-separators-exact); mpd_qformat_spec failing is ValueError('format specification exceeds internal limits of _decimal'); its text is the result, with NUL in exactly the fill positions for a NUL fill."
    source := "Modules/_decimal/_decimal.c:3761-3889"
    status := .proven, prop := ``CFormatExact, thm := some ``cFormatExact_proven
    notes := "libmpdec's formatter mpd_qformat_spec is a parameter: the theorem holds for every one, so the padding, rounding and grouping it does are not part of this statement. CFmtText.lean also mirrors it (io.c:994-1406) and the difftest fmtc runs that mirror, text compared, C locale, over fills of 1 to 4 bytes, NUL fill, all types, override dicts with wrong, raising and surrogate values, and the N warning as an error; decimal-c-format-text-exact proves its text for specs without separators, and the grouping with separators is only difftested. dotsep_as_utf8 (its own row) and localeconv() are parameters. Limit: the warning hook and the override's lookups return values only, while in C they can run Python code that changes the current context, whose capitals (:3802), rounding and precision (:3863) are read afterwards. Bundled libmpdec 2.5.1. Memory exhaustion is outside the model. An interpreter built with assertions aborts for an infinity or NaN with a non-ASCII fill (assert(strlen(spec->fill) == 1), io.c:1292); a release build is not affected; the difftest, whose C module has assertions, gives those values ASCII fills only." },
  { id := "decimal-c-format-separators-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "The separators of the C __format__: an override that is not a dict is TypeError('optional argument must be a dict'); from a dict decimal_point, thousands_sep and grouping are read in that order and the first error is raised, an absent key keeps the spec's own value, and the three are used exactly when the point has 1 to 4 bytes, the separator at most 4 and no group length is negative, else ValueError('invalid override dict'); without an override, a separator of at most one ASCII byte is used as it is and any other is replaced by the C string dotsep_as_utf8 returns for it, the point first: the point's error is raised whatever the separator is, then the separator's, and when both are through the spec is the parsed one with exactly these two strings."
    source := "Modules/_decimal/_decimal.c:3818-3860; libmpdec/io.c:773-794"
    status := .proven, prop := ``FormatSeparatorsExact, thm := some ``formatSeparatorsExact_proven
    notes := "PyDict_Check: a frozendict is refused. Each lookup is decimal-c-dict-get-item-string-exact. dotsep_as_utf8 is a parameter, any function that returns bytes or raises; its own row says why it is not modelled. Difftest fmtc (C locale, whose strings need no decoding). Wrong functions refuted in CWrong.lean: locale strings passed on undecoded, thousands_sep never decoded, the two answers exchanged, the separator decoded first, an error swallowed." },
  { id := "decimal-c-parse-fmt-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "The specs the C __format__ handles itself are exactly [[fill]align][sign][0][width][,][.prec][type] with type one of eEfFgG%nN, a fill only with an alignment, 0 without one, no width starting with 0, width and precision within ssize_t, and no comma with n or N; the fields handed to the formatter are those of the spec, with the documented defaults, type G or g by the context's capitals. Every other spec goes to _pydecimal."
    source := "Modules/_decimal/libmpdec/io.c:696-915, called at _decimal.c:3802"
    status := .proven, prop := ``ParseFmtExact, thm := some ``parseFmtExact_proven
    notes := "mpd_parse_fmt_str of the bundled libmpdec 2.5.1, mirrored; an equivalence, for every byte string and localeconv(). _, z, # and a fraction separator are the specs that reach pydec_format." },
  { id := "decimal-c-format-text-exact", pyFile := "Modules/_decimal/_decimal.c"
    pyFns := ["_decimal_Decimal___format___impl"]
    statement := "The text of format(d, spec) in C for specs without separators, for every fill character, alignment, sign option and width: a NaN or infinity is its sign, name, payload and % sign laid out, 0 padding becoming spaces; without a precision the general type is str(d) laid out; f with p digits is d rounded by the context's mode to a multiple of 10**-p, in full; and format(d, '') is str(d)."
    source := "Modules/_decimal/libmpdec/io.c:469-653, :1158-1406, called at _decimal.c:3863; string docs, Format Specification Mini-Language"
    status := .proven, prop := ``FormatTextExact, thm := some ``formatTextExact_proven
    notes := "About the mirror of mpd_qformat_spec. Its roundings are taken from the specification roundSpec, not from the word loops. Not proven, only difftested (fmtc): the types e, %, g with a precision, and the text with separators." }
]

end PyLean.Decimal
