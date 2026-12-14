import PyLean.Registry
import PyLean.Fractions.Model
import PyLean.Fractions.Parse
import PyLean.Fractions.CtorOne
import PyLean.Fractions.Format
import PyLean.Fractions.Diff
import PyLean.Fractions.Ctor
import PyLean.Fractions.Arith
import PyLean.Fractions.ArithProps
import PyLean.Fractions.Round
import PyLean.Fractions.Limit
import PyLean.Fractions.Hash
import PyLean.Fractions.StrProps
import PyLean.Fractions.FormatProps
import PyLean.Fractions.FormatF
import PyLean.Fractions.ObjRpow

/-!
`Lib/fractions.py`, CPython 3.15.2. The model covers construction from ints
and strings, the one-argument dispatch (with `as_integer_ratio` as a callback), the
arithmetic and comparison operators with Fraction and int operands, `**` with an int exponent, the integer conversions and rounding,
`__hash__`, `limit_denominator`, `__str__` and `__format__`.

`Obj.lean` models Fractions as Python objects (identity, class, slots as stored, a heap
that callbacks may change) for the alternate constructors `from_number`, `from_float` and
`from_decimal`, `_from_coprime_ints`, `__repr__`, `__rpow__`, the unary operators,
`_richcmp` with the four ordering methods (float operands through the exact binary64
model), `__bool__`, `__reduce__`, `__copy__` and `__deepcopy__`; its scope limits are in
that file's docstring.
-/

namespace PyLean.Fractions

open PyLean.Registry

def entries : List Entry := [
  { id := "fractions-ctor-normalizes", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__new__"]
    statement := "For all ints n and d != 0, Fraction(n, d) has a positive denominator, numerator and denominator coprime, and value n/d."
    source := "Fraction docs (\"value equal to numerator/denominator\", numerator/denominator \"in lowest terms\", denominator \"Guaranteed to be positive\"); fractions.py:302-311"
    status := .proven, prop := ``CtorNormalizes, thm := some ``ctorNormalizes_proven },
  { id := "fractions-ctor-one-arg", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__new__"]
    statement := "With one argument, Fraction(x) takes an exact int, then as_integer_ratio (unless x is a type), then str, then numbers.Rational, and otherwise raises TypeError; an x that is Rational and whose as_integer_ratio agrees with numerator and denominator gives that pair."
    source := "fractions.py:239-287; __new__ docstring (\"another Rational instance\")"
    status := .proven, prop := ``CtorOneArgOrder, thm := some ``ctorOneArgOrder_proven
    notes := "3.15 moved the Rational branch last. On 3.14.7 a Rational with a disagreeing as_integer_ratio took numerator and denominator. No branch normalizes what the object returns." },
  { id := "fractions-ctor-zero-denominator", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__new__"]
    statement := "For every int n, Fraction(n, 0) raises ZeroDivisionError."
    source := "Fraction docs: \"If denominator is zero, it raises a ZeroDivisionError.\""
    status := .refuted, prop := ``CtorZeroDenominatorRaises, thm := some ``ctorZeroDenominatorRaises_refuted
    bug := some "fractions-zero-denominator-huge-numerator-valueerror"
    notes := "Building the message 'Fraction(%s, 0)' % numerator hits int_max_str_digits when the numerator has more than 4300 digits, so ValueError escapes instead." },
  { id := "fractions-arith-exact", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._add", "Fraction._sub", "Fraction._mul", "Fraction._div", "_operator_fallbacks"]
    statement := "For all Fraction or int operands, +, -, * and / return a Fraction in lowest terms with positive denominator and the exact rational value; / by zero raises ZeroDivisionError."
    source := "invariant (class invariant; Knuth's normalization argument in the comment at fractions.py:726-790)"
    status := .proven, prop := ``ArithExact, thm := some ``arithExact_proven },
  { id := "fractions-pow-exact", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__pow__"]
    statement := "For every Fraction a and int e, a ** e is a normalized Fraction equal to a^e; 0 ** e raises ZeroDivisionError for e < 0."
    source := "__pow__ docstring, fractions.py:886-891 (\"If b is an integer, the result will be rational\")"
    status := .proven, prop := ``PowExact, thm := some ``powExact_proven },
  { id := "fractions-compare-consistent", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__eq__", "Fraction._richcmp"]
    statement := "For Fraction or int operands, == (structural) and <, <=, >, >= (cross-multiplication) all agree with the rational order."
    source := "invariant"
    status := .proven, prop := ``CompareConsistent, thm := some ``compareConsistent_proven },
  { id := "fractions-divmod-consistent", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._floordiv", "Fraction._mod", "Fraction._divmod"]
    statement := "For b != 0, divmod(a, b) == (a // b, a % b), a == (a//b)*b + a%b exactly, and a % b is normalized with the sign of b and smaller magnitude; b == 0 raises ZeroDivisionError."
    source := "Python Reference, binary arithmetic operations (floor division and modulo identities)"
    status := .proven, prop := ``DivmodConsistent, thm := some ``divmodConsistent_proven },
  { id := "fractions-int-conversions", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__floor__", "Fraction.__ceil__", "Fraction.__trunc__", "Fraction.__int__",
              "Fraction.is_integer", "Fraction.as_integer_ratio"]
    statement := "floor is the greatest int <= x, ceil the least int >= x, trunc and int round toward zero, is_integer holds iff x is an integer, and as_integer_ratio is in lowest terms with positive denominator."
    source := "fractions docs for __floor__, __ceil__, is_integer, as_integer_ratio"
    status := .proven, prop := ``IntConversions, thm := some ``intConversions_proven },
  { id := "fractions-round-half-even", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__round__"]
    statement := "round(x) is the int nearest to x, and an even int when x is exactly halfway."
    source := "__round__ docs: \"returns the nearest int to self, rounding half to even\""
    status := .proven, prop := ``RoundHalfEven, thm := some ``roundHalfEven_proven },
  { id := "fractions-round-ndigits", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__round__"]
    statement := "For every int ndigits, round(x, ndigits) is the multiple of 10**-ndigits nearest to x (ties to even), as a normalized Fraction."
    source := "__round__ docs: \"rounds self to the nearest multiple of Fraction(1, 10**ndigits) ... again rounding half toward even\""
    status := .proven, prop := ``RoundNdigits, thm := some ``roundNdigits_proven },
  { id := "fractions-limit-denominator-closest", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.limit_denominator"]
    statement := "For max_denominator >= 1, limit_denominator returns a normalized Fraction with denominator <= max_denominator, and no fraction r/s with 1 <= s <= max_denominator is strictly closer to self; for max_denominator < 1 it raises ValueError."
    source := "limit_denominator docstring, fractions.py:387 (\"Closest Fraction to self with denominator at most max_denominator\")"
    status := .proven, prop := ``LimitDenominatorClosest, thm := some ``limitDenominatorClosest_proven
    notes := "Includes ties and max_denominator == 1; the proof is the Farey-neighbour argument (see Limit.lean)." },
  { id := "fractions-hash-int", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__hash__", "_hash_algorithm"]
    statement := "For every int n, hash(Fraction(n)) == hash(n)."
    source := "Built-in Types, Hashing of numeric types: hash(x) == hash(y) whenever x == y"
    status := .proven, prop := ``HashMatchesInt, thm := some ``hashMatchesInt_proven },
  { id := "fractions-hash-decimal", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__hash__", "_hash_algorithm"]
    statement := "For every finite Decimal d, hash(Fraction(d)) == hash(d)."
    source := "Built-in Types, Hashing of numeric types: hash(x) == hash(y) whenever x == y"
    status := .proven, prop := ``HashMatchesDecimal, thm := some ``hashMatchesDecimal_proven
    notes := "Decimal.__hash__ modelled from Lib/_pydecimal.py:988-1012; the proof needs only that 10 is invertible mod 2**61-1." },
  { id := "fractions-str-roundtrip", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__str__", "Fraction.__new__"]
    statement := "For every Fraction x whose str() succeeds, Fraction(str(x)) == x (same numerator and denominator)."
    source := "invariant (round trip between __str__ and the string constructor)"
    status := .proven, prop := ``StrRoundTrip, thm := some ``strRoundTrip_proven },
  { id := "fractions-format-empty-is-str", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__format__", "Fraction._format_general", "Fraction.__str__"]
    statement := "For every Fraction x, format(x, '') behaves exactly like str(x), including the exception raised."
    source := "format() convention (an empty spec gives str()); Fraction docs on formatting without a presentation type"
    status := .proven, prop := ``FormatEmptyIsStr, thm := some ``formatEmptyIsStr_proven },
  { id := "fractions-format-f-matches-round", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__format__", "Fraction._format_float_style", "_round_to_exponent",
              "Fraction.__round__", "Fraction.__new__"]
    statement := "For every Fraction x and 0 <= p <= 4300, whenever format(x, '.{p}f') returns s, Fraction(s) == round(x, p)."
    source := "Fraction.__format__ docs ('f' follows the float rules: fixed point, round half to even) and __round__ docs; self-consistency of three code paths"
    status := .proven, prop := ``FormatFRoundTrip, thm := some ``formatFRoundTrip_proven
    notes := "p <= 4300 because Fraction(s) itself applies int()'s 4300-digit limit to the p fractional digits. Covers p == 0 (no decimal point) and negative values that round to -0." },
  { id := "fractions-format-e-total", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__format__", "Fraction._format_float_style", "_round_to_figures"]
    statement := "For every Fraction x and precision p, format(x, '.{p}e') returns a string."
    source := "Fraction.__format__ docs: with a presentation type, formatting \"follows the rules outlined for the float type\" (float formatting does not raise for a valid spec)"
    status := .refuted, prop := ``FormatETotal, thm := some ``formatETotal_refuted
    bug := some "fractions-format-e-int-max-str-digits"
    notes := "_round_to_figures computes the decimal magnitude with str(abs(n)) and str(d), which raise past 4300 digits even when the requested output is a few characters. Duplicate of python/cpython#158716 (closed as bulk-filing cleanup)." }
,
  { id := "fractions-from-coprime-ints", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._from_coprime_ints"]
    statement := "For every class cls, values n and d and heap, cls._from_coprime_ints(n, d) appends one new object of class cls whose slots are n and d as given (no normalization, no type check) and returns it, or, for an abstract cls, raises object.__new__'s TypeError naming the sorted abstract methods, with the heap unchanged."
    source := "_from_coprime_ints docstring, fractions.py:362-371 (\"for internal use\": stores the pair); Objects/typeobject.c:7461-7529 (object_new)"
    status := .proven, prop := ``Obj.FromCoprimeIntsBody, thm := some ``Obj.fromCoprimeIntsBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): normalizing the pair, allocating Fraction instead of cls, swapping the slots. Messages checked on 3.15.2." },
  { id := "fractions-from-number", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.from_number", "Fraction._from_coprime_ints"]
    statement := "Fraction.from_number(x), for every x: an exact int n gives a new cls instance n/1; a numbers.Rational gives its numerator and denominator answers stored unnormalized; a float or a non-type with as_integer_ratio is unpacked into _from_coprime_ints (exact value in lowest terms for every finite double, OverflowError/ValueError for infinities and NaN, the unpacking TypeErrors otherwise); anything else is the TypeError; each callback's exception propagates with the state it left."
    source := "from_number docstring, fractions.py:314-333 (\"Converts a finite real number to a rational number, exactly\")"
    status := .proven, prop := ``Obj.FromNumberBody, thm := some ``Obj.fromNumberBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): normalizing a Rational's pair, treating bool as int, dropping the isinstance(x, type) guard." },
  { id := "fractions-from-float", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.from_float", "Fraction._from_coprime_ints"]
    statement := "Fraction.from_float(f), for every f: a numbers.Integral is passed to cls(f); a non-float is the TypeError 'C.from_float() only takes floats, not repr (type)' (the repr's own exception propagates); a float gives a new cls instance equal to its exact value in lowest terms, and an infinity or NaN raises OverflowError or ValueError."
    source := "from_float docstring, fractions.py:336-347 (\"Converts a finite float to a rational number, exactly\")"
    status := .proven, prop := ``Obj.FromFloatBody, thm := some ``Obj.fromFloatBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): returning Fraction(f) for an Integral, dropping the float check, %r -> %s in the message." },
  { id := "fractions-from-decimal", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.from_decimal", "Fraction._from_coprime_ints"]
    statement := "Fraction.from_decimal(d), for every d: a numbers.Integral goes through Decimal(int(d)) (an int n gives n/1 with the C decimal, and with _pydecimal unless n has more than 4300 digits); a Decimal is unpacked from its as_integer_ratio(); anything else is the TypeError 'C.from_decimal() only takes Decimals, not repr (type)'."
    source := "from_decimal docstring, fractions.py:350-359 (\"Converts a finite Decimal instance to a rational number, exactly\")"
    status := .proven, prop := ``Obj.FromDecimalBody, thm := some ``Obj.fromDecimalBody_proven
    notes := "Decimal(int) and as_integer_ratio are Decimal.Arith's twins. Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): Decimal(d) instead of Decimal(int(d)), cls(*ratio) instead of _from_coprime_ints, cls's name as the type name." },
  { id := "fractions-repr", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__repr__"]
    statement := "For every Fraction instance, repr is 'Name(n, d)' with the class's own name and the slots formatted by str() in order (ints in decimal, or the 4300-digit ValueError); the denominator formatted is the one read before the numerator's __str__ ran, and either str()'s exception propagates."
    source := "fractions.py:449-452; invariant (repr names the instance's class)"
    status := .proven, prop := ``Obj.ReprBody, thm := some ``Obj.reprBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): hard-coded 'Fraction', %r for the numerator, swapped slots." },
  { id := "fractions-rpow", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__rpow__"]
    statement := "For every Fraction b = n/d (d > 0) and operand a: a modulus gives NotImplemented; for d == 1 and n >= 0, a ** n (an int a gives a**n exactly); for an int a otherwise, a new Fraction(a, 1) raised by Fraction.__pow__ (exact for d == 1, float(a) ** float(b) otherwise); for a non-Rational a, a ** n when d == 1 and a ** float(b) otherwise, float(b) being int/int true division; a Rational object's answers are asked in order."
    source := "__rpow__ docstring and comment, fractions.py:919-933 (\"If a is an int, keep it that way if possible\")"
    status := .proven, prop := ``Obj.RpowBody, thm := some ``Obj.rpowBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): dropping the modulo check, float ** float for a Rational a, > 0 instead of >= 0, float(a) ** float(b) in the last branch. An exponent slot that is not an exact int in Fraction.__pow__ is a model gap." },
  { id := "fractions-pos", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__pos__", "Fraction._from_coprime_ints"]
    statement := "For every Fraction instance a (also of a subclass), +a is a new object of class Fraction with a's slots unchanged and unnormalized."
    source := "__pos__ docstring, fractions.py:935-937 (\"Coerces a subclass instance to Fraction\")"
    status := .proven, prop := ``Obj.PosBody, thm := some ``Obj.posBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): returning a, type(a)._from_coprime_ints, Fraction(n, d)." },
  { id := "fractions-neg", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__neg__", "Fraction._from_coprime_ints"]
    statement := "For every Fraction instance a, -a is a new Fraction with numerator -n for an int n, or the numerator's own __neg__ result (its exception propagates), and the denominator read after that call."
    source := "fractions.py:939-941"
    status := .proven, prop := ``Obj.NegBody, thm := some ``Obj.negBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): Fraction(-n, d), type(a)._from_coprime_ints, 0 - n." },
  { id := "fractions-abs", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__abs__", "Fraction._from_coprime_ints"]
    statement := "For every Fraction instance a, abs(a) is a new Fraction with numerator |n| for an int n, or the numerator's own __abs__ result (its exception propagates), and the denominator read after that call."
    source := "fractions.py:943-945"
    status := .proven, prop := ``Obj.AbsBody, thm := some ``Obj.absBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): Fraction(abs(n), d), type(a)._from_coprime_ints, returning a when n >= 0." },
  { id := "fractions-lt", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__lt__", "Fraction._richcmp", "Fraction.from_float", "Fraction._from_coprime_ints"]
    statement := "For every Fraction a = n/d and operand b, a < b calls the instance's own _richcmp with operator.lt when it has one; otherwise a Rational b compares n * b.denominator < d * b.numerator (answers asked in order, slots re-read), a NaN or infinite float compares 0.0 < b, a finite float compares a with its exact value through a new from_float instance, and anything else gives NotImplemented."
    source := "fractions.py:1043-1045 and _richcmp docstring, fractions.py:1021-1041"
    status := .proven, prop := ``Obj.LtBody, thm := some ``Obj.ltBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): operator.le, Fraction._richcmp ignoring the instance's own, float(a) < b." },
  { id := "fractions-gt", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__gt__", "Fraction._richcmp", "Fraction.from_float", "Fraction._from_coprime_ints"]
    statement := "As fractions-lt with operator.gt: n * b.denominator > d * b.numerator, 0.0 > b for NaN and infinities, a > b exactly for a finite float."
    source := "fractions.py:1047-1049 and _richcmp, fractions.py:1021-1041"
    status := .proven, prop := ``Obj.GtBody, thm := some ``Obj.gtBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): operator.ge, Fraction._richcmp ignoring the instance's own, float(a) > b." },
  { id := "fractions-le", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__le__", "Fraction._richcmp", "Fraction.from_float", "Fraction._from_coprime_ints"]
    statement := "As fractions-lt with operator.le: n * b.denominator <= d * b.numerator, 0.0 <= b for NaN and infinities, a <= b exactly for a finite float."
    source := "fractions.py:1051-1053 and _richcmp, fractions.py:1021-1041"
    status := .proven, prop := ``Obj.LeBody, thm := some ``Obj.leBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): operator.lt, Fraction._richcmp ignoring the instance's own, float(a) <= b." },
  { id := "fractions-ge", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__ge__", "Fraction._richcmp", "Fraction.from_float", "Fraction._from_coprime_ints"]
    statement := "As fractions-lt with operator.ge: n * b.denominator >= d * b.numerator, 0.0 >= b for NaN and infinities, a >= b exactly for a finite float."
    source := "fractions.py:1055-1057 and _richcmp, fractions.py:1021-1041"
    status := .proven, prop := ``Obj.GeBody, thm := some ``Obj.geBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): operator.gt, Fraction._richcmp ignoring the instance's own, float(a) >= b." },
  { id := "fractions-bool", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__bool__"]
    statement := "For every Fraction instance, bool(a) is n != 0 for an int numerator and otherwise the numerator's own truth value (its exception propagates), never the result of a != comparison."
    source := "__bool__ docstring and bpo-39274 comment, fractions.py:1059-1063"
    status := .proven, prop := ``Obj.BoolBody, thm := some ``Obj.boolBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): numerator != 0, bool(denominator), numerator > 0." },
  { id := "fractions-reduce", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__reduce__"]
    statement := "For every Fraction instance, __reduce__ returns (type(self), (numerator slot, denominator slot)) and changes nothing."
    source := "fractions.py:1067-1068 (\"support for pickling\")"
    status := .proven, prop := ``Obj.ReduceBody, thm := some ``Obj.reduceBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): (Fraction, ...), (cls, (str(self),)), swapped slots." },
  { id := "fractions-copy", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__copy__"]
    statement := "For every Fraction instance, copy.copy returns the same object, allocating nothing, when its class is exactly Fraction, and otherwise calls its class with its two slots."
    source := "fractions.py:1070-1073 (\"I'm immutable; therefore I am my own clone\")"
    status := .proven, prop := ``Obj.CopyBody, thm := some ``Obj.copyBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): always self, Fraction(n, d) for a subclass, isinstance instead of type ==, never self." },
  { id := "fractions-deepcopy", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__deepcopy__"]
    statement := "For every Fraction instance and memo, copy.deepcopy returns the same object when its class is exactly Fraction, and otherwise calls its class with its two slots."
    source := "fractions.py:1075-1078 (\"My components are also immutable\")"
    status := .proven, prop := ``Obj.DeepcopyBody, thm := some ``Obj.deepcopyBody_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): always self, Fraction(n, d) for a subclass, isinstance instead of type ==, never self." }
]

end PyLean.Fractions
