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
import PyLean.Fractions.HashAlg
import PyLean.Fractions.ObjInt
import PyLean.Fractions.ObjEq
import PyLean.Fractions.ObjPow
import PyLean.Fractions.ObjFallback
import PyLean.Fractions.ObjLimit
import PyLean.Fractions.ObjFormat
import PyLean.Fractions.Gram
import PyLean.Fractions.Wrong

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
that file's docstring. `ObjMore.lean` adds, on the same objects, `__new__` with every form of
argument, `as_integer_ratio`, `limit_denominator`, `__int__`, `__hash__`, `__eq__`, `__pow__`,
`_operator_fallbacks` and `__format__`, with its own scope limits. `Gram.lean`,
`SpecGram.lean`, `RoundFig.lean` and `FormatText.lean` pin the constructor's string grammar,
the format-spec grammars, the rounding helpers and the formatted text.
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
    pyFns := ["Fraction._add", "Fraction._sub", "Fraction._mul", "Fraction._div"]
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
    source := "limit_denominator docstring, fractions.py:385 (\"Closest Fraction to self with denominator at most max_denominator\")"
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
    notes := "Wrong functions rejected on 3.15.2 (mutated fractions.py copies in a subprocess): always self, Fraction(n, d) for a subclass, isinstance instead of type ==, never self." },
  { id := "fractions-hash-algorithm", pyFile := "Lib/fractions.py"
    pyFns := ["_hash_algorithm"]
    statement := "With P = 2**61 - 1: for all ints n, d with d coprime to P, _hash_algorithm(n, d) is h for n >= 0 and -h for n < 0 (-2 when h = 1), where h is the one int in [0, P) with h * d == |n| (mod P); for every other d it is 314159 (sys.hash_info.inf), or -314159 for n < 0. This leaves one value for each pair."
    source := "Built-in Types, Hashing of numeric types; fractions.py:23-54"
    status := .proven, prop := ``HashAlgorithmExact, thm := some ``hashAlgorithmExact_proven
    notes := "Scope: the lru_cache on the function is not modelled (for ints it returns what the body returns); 64-bit builds (sys.hash_info.modulus = 2**61 - 1). Wrong functions it refutes (checked in Lean): 0 when P divides d, another value when 3 divides d, no -1 to -2 rule." },
  { id := "fractions-hash", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__hash__", "_hash_algorithm"]
    statement := "For every Fraction whose slots are ints n and d, in lowest terms or not, hash(self) is the value fractions-hash-algorithm fixes for (n, d), and nothing changes."
    source := "fractions.py:996-998"
    status := .proven, prop := ``Obj.HashBody, thm := some ``Obj.hashBody_proven
    notes := "Scope: slots that are not ints (a Rational's answers stored unconverted) are a model gap here. Wrong functions it refutes (checked in Lean): the slots swapped, the denominator ignored, 0 for a denominator above 1." },
  { id := "fractions-as-integer-ratio", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.as_integer_ratio"]
    statement := "For every Fraction instance, as_integer_ratio() is the 2-tuple of the two slots as stored, whatever objects they are, neither reduced nor converted, with nothing changed; so after from_number(x) for a Rational x it is exactly what x.numerator and x.denominator answered."
    source := "fractions.py:377-382"
    status := .proven, prop := ``Obj.AsIntegerRatioBody, thm := some ``Obj.asIntegerRatioBody_proven
    notes := "Wrong functions it refutes (checked in Lean): a reduced pair, a swapped pair, a refusal of slots that are not ints." },
  { id := "fractions-int-index", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__int__"]
    statement := "a.__int__(_index) hands _index the quotient n/d rounded toward zero (int slots, d > 0) and returns its result or raises its exception; for any slots, numerator < 0, its truth value, the negations, // and _index run in the source's order with the slots re-read, each exception propagating; the default operator.index returns an int as it is, refuses a float with TypeError, and otherwise asks the object's __index__."
    source := "fractions.py:947-952"
    status := .proven, prop := ``Obj.IntBody, thm := some ``Obj.intBody_proven
    notes := "Wrong functions it refutes (checked in Lean): _index ignored, floor, ceiling." },
  { id := "fractions-new", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__new__"]
    statement := "cls(numerator=0, denominator=None) for every cls and every pair of arguments: an abstract cls is refused first; cls() is 0/1; one int, bool, Fraction, float (exact value in lowest terms; OverflowError for infinities, ValueError for NaN), Decimal, string, object with as_integer_ratio (unpacked and stored as it is, with each unpacking error) or Rational object (its two answers stored as they are) gives the stated new object of class cls, anything else the TypeError. Two ints give the ratio in lowest terms with a positive denominator, or ZeroDivisionError 'Fraction(n, 0)'. Two Rationals give the products n = n1*d2 and d = n2*d1, the attributes read in the source's order, and then, for product objects of any kind, each step of the tail in order: d == 0 and its truth (ZeroDivisionError with the text of n), gcd(n, d), d < 0 and its truth, the negated gcd, n //= g and d //= g, whose results are stored (an object's own __ifloordiv__ is used, // where it has none). Two arguments not both Rational are the TypeError 'both arguments should be Rational instances'. Each step's exception propagates with the state it left. Scope limits: the unfinished instance that __new__ allocates before it reads its arguments is not visible, and a tuple other than a pair as the argument of '%s' is not told apart from other objects."
    source := "fractions.py:206-311; __new__ docstring"
    status := .proven, prop := ``Obj.NewBody, thm := some ``Obj.newBody_proven
    notes := "Which strings match, and their value, is fractions-new-string. Other wrong functions it refutes: always class Fraction, a Fraction argument reduced again, another TypeError text, another zero-denominator text, no reduction. Checked in Lean in Fractions/Wrong.lean, it refutes: object products stored unreduced, a zero denominator accepted, an exception of gcd swallowed, // in place of //=." },
  { id := "fractions-new-string", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__new__"]
    statement := "cls(s) accepts exactly the strings: whitespace, optional sign, then digits / digits (whitespace allowed around the slash) or digits with an optional point, fraction digits and exponent (at least one digit before or right after the point), then whitespace, where digits are any Unicode decimal digits with single underscores between them; the result is (+/-)num/den or (+/-)(num + dec/10**k) * 10**exp in lowest terms; any other string is ValueError 'Invalid literal for Fraction: <repr>', '1/0' is ZeroDivisionError, and a group of more than 4300 digits is int()'s ValueError, the first in the order num, den or dec, exp."
    source := "Fraction docs (the string form [sign] numerator ['/' denominator], and any string float() accepts that is finite); _RATIONAL_FORMAT, fractions.py:56-68; fractions.py:252-278"
    status := .proven, prop := ``Obj.NewString, thm := some ``Obj.newString_proven
    notes := "Scope: strings with lone surrogates are outside Lean's Char. The digit and whitespace tables are Unicode 17's, compared with the running interpreter over every code point. Wrong functions it refutes (checked in Lean): underscores refused, underscores ignored, the exponent's sign dropped, spaces refused." },
  { id := "fractions-eq", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__eq__"]
    statement := "a == b for every Fraction a, with slots of any kind, and every operand b: an int, bool or Rational (also a Fraction with slots of any kind) compares numerators and, only if that answer is true, denominators, returning the object the last == gave; a NaN or infinity is compared as 0.0 == b, so unequal; a finite float is compared slot by slot with its exact ratio through a new a.from_float(b) (for int slots in lowest terms: whether the values are equal); a complex with zero imaginary part is compared as its real part; anything else is NotImplemented; each answer is asked in the source's order and each exception propagates. Scope limits: the final a == a.from_float(b) is Fraction.__eq__ again (a subclass overriding __eq__ is outside the model), and an == between slots never yields the object NotImplemented."
    source := "fractions.py:1000-1019"
    status := .proven, prop := ``Obj.EqBody, thm := some ``Obj.eqBody_proven
    notes := "Other wrong functions it refutes: the denominator ignored, False for None, NotImplemented for an infinity, the denominator read when the numerators differ. Checked in Lean in Fractions/Wrong.lean, it refutes: NotImplemented, always False, or the denominators ignored for a Fraction operand when a slot is not an int; False for every finite float then." },
  { id := "fractions-pow", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__pow__"]
    statement := "a.__pow__(b, modulo) for a Fraction a whose slots are any objects: a modulus gives NotImplemented, without an operation on the slots. A Rational b with denominator 1 takes the exact branches with its numerator p, whatever object p is (p = b for an int, 0 or 1 for a bool): by p >= 0, then a's numerator > 0, then == 0, the new Fraction n**p/d**p, d**-p/n**-p or (-d)**-p/(-n)**-p, or the ZeroDivisionError 'Fraction(d**-p, 0)', each comparison, truth value, negation and power asked in order and its exception propagated; for int slots and an int p this is the value (n/d)**p in lowest terms with a positive denominator (or the 4300-digit ValueError of the error text). Only a Rational b with another denominator is float(a) ** float(b); a float or complex b is float(a) ** b, where float(a) is int(numerator), then int(denominator), then int/int true division with its OverflowError and ZeroDivisionError, each exception propagated; anything else is NotImplemented, again without an operation on the slots. Scope limit: float ** float and float ** complex are those types' own operators, not computed here."
    source := "__pow__ docstring, fractions.py:885-917"
    status := .proven, prop := ``Obj.PowBody, thm := some ``Obj.powBody_proven
    notes := "Other wrong functions it refutes: the modulus ignored, a negative denominator kept, another ZeroDivisionError text, an exception for a string. Checked in Lean in Fractions/Wrong.lean, it refutes: float(a) ** float(b) or NotImplemented for an integer-valued exponent whose numerator is not an int, p used for -p, NotImplemented for a Fraction exponent with such a numerator; and, for slots that are objects, NotImplemented for an int, a bool or a float exponent, the denominator's power taken first, a slot's exception turned into NotImplemented, an exception for a modulus or for None." },
  { id := "fractions-operator-fallbacks", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._operator_fallbacks"]
    statement := "_operator_fallbacks(mono, fallback, handle_complex=True) for every two functions returns (forward, reverse), named __x__ and __rx__ after fallback and carrying mono's docstring. forward(a, b): mono(a, b) for a Fraction, mono(a, Fraction(b)) for an int, fallback(float(a), b) for a float and, with handle_complex, a complex, else NotImplemented. reverse(b, a): mono(Fraction(a), b) for a Rational, fallback(float(a), float(b)) for a Real, fallback(complex(a), float(b)) for a Complex with handle_complex, else NotImplemented. The tests and conversions run in this order and each exception, such as float(a)'s OverflowError, propagates."
    source := "fractions.py:616-724"
    status := .proven, prop := ``Obj.OperatorFallbacksBody, thm := some ``Obj.operatorFallbacksBody_proven
    notes := "The last clause runs the pair on _add, _sub, _mul or _div with an int operand on either side. Wrong functions it refutes (checked in Lean): reverse with swapped operands, reverse named __x__, the docstring of fallback, handle_complex ignored, a bool refused." },
  { id := "fractions-limit-denominator-tie", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.limit_denominator"]
    statement := "For x in lowest terms and max_denominator M >= 1, if a fraction r/s in lowest terms with s <= M is exactly as close to x as the result c, then r/s is c, or c has the smaller denominator, or both denominators are 1 and c is the floor of x."
    source := "source comment, fractions.py:409-414"
    status := .proven, prop := ``LimitDenominatorTie, thm := some ``limitDenominatorTie_proven
    notes := "With fractions-limit-denominator-closest this leaves one result. Wrong functions it refutes (checked in Lean): the ceiling at 1/2 with bound 1, the larger denominator at 3/4 with bound 2." },
  { id := "fractions-limit-denominator", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.limit_denominator"]
    statement := "limit_denominator(M=1000000) for an int M: M < 1 is ValueError 'max_denominator should be at least 1'; otherwise a new object of class Fraction (also for a subclass instance, and when self already fits) with the closest value and the tie rule of fractions-limit-denominator-tie. For a bound of any other kind: the comparisons with 1 and with self's denominator are asked in order; a bound that is not below the denominator gives a new Fraction with self's slots; otherwise the loop runs step by step, stopping at the first q2 > M that is true, with the exception of that comparison or of its truth value, or ZeroDivisionError 'division by zero' when no comparison stops it; after the loop the candidate is chosen with the bound's own -, //, *, + and <=, each in order with its exception. A NaN bound is therefore ZeroDivisionError. Scope limit: self's slots are ints."
    source := "fractions.py:384-439"
    status := .proven, prop := ``Obj.LimitBody, thm := some ``Obj.limitBody_proven
    notes := "Other wrong functions it refutes: a result of self's class, self returned when it fits, the other side of a tie, another default bound. Checked in Lean in Fractions/Wrong.lean, it refutes: Fraction(self) or the ValueError for a NaN bound, an exception of the bound's > in the loop or of its // after the loop swallowed." },
  { id := "fractions-round-to-exponent", pyFile := "Lib/fractions.py"
    pyFns := ["_round_to_exponent"]
    statement := "For all ints n, d > 0 and exponent and either flag, _round_to_exponent returns (sign, |R|) with R the int nearest to n/d / 10**exponent, ties to even; sign is n < 0, also when R is 0, and R < 0 with no_neg_zero."
    source := "_round_to_exponent docstring, fractions.py:73-99"
    status := .proven, prop := ``RoundToExponentExact, thm := some ``roundToExponentExact_proven
    notes := "d > 0 is the documented precondition. Wrong functions it refutes (checked in Lean): no_neg_zero ignored, sign False for every zero, floor for positive exponents, ties away from zero." },
  { id := "fractions-round-to-figures", pyFile := "Lib/fractions.py"
    pyFns := ["_round_to_figures", "_round_to_exponent"]
    statement := "For d > 0 and figures f >= 1, _round_to_figures(n, d, f) is (False, 0, 1 - f) for n = 0; otherwise, with 10**(m-1) <= |n|/d <= 10**m and R the half-even rounding of n/d to a multiple of 10**(m-f), it is (n < 0, |R|, m - f), or (n < 0, 10**(f-1), m - f + 1) when |R| = 10**f; an n, d or |R| of more than 4300 digits is str()'s ValueError."
    source := "_round_to_figures docstring and comments, fractions.py:102-138"
    status := .proven, prop := ``RoundToFiguresExact, thm := some ``roundToFiguresExact_proven
    notes := "d > 0 and f > 0 are the documented preconditions. The digit-string comparison that picks m is proven to compare the leading digits. Wrong functions it refutes (checked in Lean): exponent 0 for n = 0, no carry adjustment, one figure too few, the sign dropped." },
  { id := "fractions-format-spec-grammar", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__format__"]
    statement := "A format spec matches the general pattern exactly when it spells [[fill]align][sign][#][width][,_] with the width 0 or without a leading zero, and the float pattern exactly when it spells [[fill]align][sign][z][#][0][width][,_][.precision[,_]]type with a type of eEfFgG% (the 0 a flag only before another digit); the groups are determined by the spec, and no spec matches both."
    source := "fractions.py:142-179"
    status := .proven, prop := ``SpecGrammar, thm := some ``specGrammar_proven },
  { id := "fractions-format", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction.__format__"]
    statement := "self.__format__(spec) is _format_general's answer for a spec of the general grammar and _format_float_style's for one of the float grammar without both an alignment and the zeropad flag; every other spec is ValueError 'Invalid format specifier <repr(spec)> for object of type <repr(type name)>', the two reprs asked in this order."
    source := "fractions.py:599-614"
    status := .proven, prop := ``Obj.FormatDispatch, thm := some ``Obj.formatDispatch_proven
    notes := "Scope: slots that are not ints are a model gap; the reprs are answers of the runtime. Wrong functions it refutes (checked in Lean): the spec ignored, an alignment with zeropad accepted, another message." },
  { id := "fractions-format-general", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._format_general"]
    statement := "For every n/d with d > 0 and every spec of the general grammar the body is the sign ('-', or the spec's '+' or space), the digits of |n| and, when d != 1 or '#' is given, '/' and the digits of d, each number with its separator before every third digit from the right. If the width exceeds the length of the body by more than sys.maxsize, the result is OverflowError (\"cannot fit 'int' into an index-sized integer\", or 'Python int too large to convert to C ssize_t' once the bytecode is specialized); otherwise it is the body padded with the fill (default space) to the width on the side the alignment says (default right-aligned; '^' puts the odd character on the right). A width or number of more than 4300 digits is the corresponding ValueError. Scope limit: memory suffices; a smaller padding that cannot be allocated is a MemoryError in CPython."
    source := "Fraction docs on formatting without a presentation type; fractions.py:461-493"
    status := .proven, prop := ``FormatGeneralText, thm := some ``formatGeneralText_proven
    notes := "The two OverflowError texts are fractions-padding-overflow-message. Other wrong functions it refutes: the spec ignored, '^' split the other way, '#' ignored, separators ignored. Checked in Lean in Fractions/Wrong.lean, it refutes: text for every width, one OverflowError text for both bytecode states, every width above sys.maxsize refused." },
  { id := "fractions-format-float-style", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._format_float_style", "_round_to_exponent"]
    statement := "For every n/d with d > 0 and every spec of the float grammar, the full text: f, F and % spell the half-even rounding R of n/d * 10**p (p + 2 for %) with p digits after the point, e and E the sign, digits and exponent of _round_to_figures(n, d, p + 1), g and G those of max(p, 1) figures in scientific form when the exponent asks for it, with trailing zeros removed unless '#'; then point, separators on both sides, suffix, the least zero padding that reaches the width with its separators, or fill and alignment; and each 4300-digit ValueError. Past sys.maxsize there is an error instead: ValueError 'Too many decimal digits in format string' when the digits are to be zero-filled to more than sys.maxsize places (a zero value with e from precision sys.maxsize, with g from sys.maxsize + 1), OverflowError from zfill for the zero padding, and OverflowError from the fill count when it exceeds sys.maxsize (text as in fractions-format-general). Scope limits: memory and time suffice (otherwise CPython gives MemoryError or does not finish), and for f, F and % with a precision of sys.maxsize or more only the absence of a text is stated, not which exception."
    source := "Fraction docs (float-style presentation types follow the float rules); fractions.py:495-597"
    status := .proven, prop := ``FormatFloatText, thm := some ``formatFloatText_proven
    notes := "The precision defaults to 6 and the width to 0. z has an effect only for f, F and %. Other wrong functions it refutes: z ignored, trailing zeros kept in g, fraction separators ignored, default precision 5, E as e, % as f, '=' as '>', one zero too few with separators. Checked in Lean in Fractions/Wrong.lean, it refutes: text for every width, the fill count's OverflowError text for zfill, text for a zero with a huge precision, g refused from the precision where e is." },
  { id := "fractions-padding-overflow-message", pyFile := "Lib/fractions.py"
    pyFns := ["Fraction._format_general"]
    statement := "format(x, spec) for a spec of the general grammar gives the same result, exception text included, before and after CPython has specialized the bytecode of _format_general."
    source := "fractions.py:484; specialization is not meant to be observable (Python/specialize.c:2146-2155 against Objects/abstract.c:1157-1173)"
    status := .refuted, prop := ``PaddingWarmAgrees, thm := some ``paddingWarmAgrees_refuted
    bug := some "fractions-padding-overflow-message-specialized"
    notes := "Only the text of the OverflowError for a padding count above sys.maxsize differs; new in 3.15." }
]

end PyLean.Fractions
