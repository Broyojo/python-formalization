import PyLean.Registry
import PyLean.Binary64.Model
import PyLean.Binary64.Round
import PyLean.Binary64.Lemmas
import PyLean.Binary64.Bigint
import PyLean.Binary64.BigintProps
import PyLean.Binary64.BigintProps2
import PyLean.Binary64.Float
import PyLean.Binary64.Strtod
import PyLean.Binary64.Dtoa
import PyLean.Binary64.Props
import PyLean.Binary64.Props2
import PyLean.Binary64.Props3
import PyLean.Binary64.Props4
import PyLean.Binary64.CompareProps
import PyLean.Binary64.StrtodProps
import PyLean.Binary64.DtoaProps
import PyLean.Binary64.RatioProps
import PyLean.Binary64.Pack4Props
import PyLean.Binary64.OpenProps
import PyLean.Binary64.Complex
import PyLean.Binary64.ComplexProps
import PyLean.Binary64.FloatArith
import PyLean.Binary64.FloatRem
import PyLean.Binary64.FloatSmall
import PyLean.Binary64.FloatPow
import PyLean.Binary64.FloatObj
import PyLean.Binary64.FloatObjProps
import PyLean.Binary64.FloatParse
import PyLean.Binary64.FloatPack4
import PyLean.Binary64.Diff
import PyLean.Binary64.ComplexExact
import PyLean.Binary64.ComplexAnnexG
import PyLean.Binary64.ComplexWhole
import PyLean.Binary64.ComplexFormat
import PyLean.Binary64.Exact
import PyLean.Binary64.HashProps
import PyLean.Binary64.HexProps
import PyLean.Binary64.Pack2Props
import PyLean.Binary64.DtoaKernel
import PyLean.Binary64.DtoaKeeps
import PyLean.Binary64.DtoaK
import PyLean.Binary64.DtoaTerm
import PyLean.Binary64.DtoaMode2
import PyLean.Binary64.DtoaQuick
import PyLean.Binary64.DtoaFixed
import PyLean.Binary64.DtoaQuickRound
import PyLean.Binary64.DtoaShortest
import PyLean.Binary64.EFormat
import PyLean.Binary64.EFormatProof
import PyLean.Binary64.DtoaSig
import PyLean.Binary64.DtoaLead
import PyLean.Binary64.DtoaLR
import PyLean.Binary64.DtoaUnique
import PyLean.Binary64.EFormatString
import PyLean.Binary64.StrtodScale
import PyLean.Binary64.StrtodStep
import PyLean.Binary64.StrtodExit
import PyLean.Binary64.StrtodAdjust
import PyLean.Binary64.StrtodLoop
import PyLean.Binary64.StrtodIter
import PyLean.Binary64.StrtodBigcomp
import PyLean.Binary64.StrtodApprox
import PyLean.Binary64.StrtodDown
import PyLean.Binary64.StrtodInit
import PyLean.Binary64.StrtodMain
import PyLean.Binary64.StrtodParse
import PyLean.Binary64.FloatDecimal
import PyLean.Binary64.FloatReprRound
import PyLean.Binary64.FloatStr
import PyLean.Binary64.FloatShort
import PyLean.Binary64.RoundHalfEven

/-!
Shared exact IEEE-754 binary64 model, and `Objects/floatobject.c`, `Python/dtoa.c`,
`Python/pystrtod.c`, CPython 3.15.2.

Other modules import `PyLean.Binary64.Model` for the type `F64` and its operations, and
`PyLean.Binary64.Lemmas` for the theorems about them.
-/

namespace PyLean.Binary64

open PyLean.Registry

def floatFile : String := "Objects/floatobject.c"
def strtodFile : String := "Python/pystrtod.c"
def dtoaFile : String := "Python/dtoa.c"
def complexFile : String := "Objects/complexobject.c"

def entries : List Entry := [
  { id := "binary64-round-nearest-even", pyFile := floatFile
    pyFns := []
    statement := "For every rational q, F64.ofRat q is not a NaN, is as close to q as every finite float, has an even mantissa on a tie, and is an infinity exactly when |q| is at least DBL_MAX + 2^970."
    source := "IEEE 754-2019 section 4.3.1 (roundTiesToEven); sys.float_info.rounds == 1"
    status := .proven, prop := ``RoundToNearestEven, thm := some ``roundToNearestEven_proven
    notes := "Foundation." },
  { id := "binary64-bits-value-roundtrip", pyFile := floatFile
    pyFns := []
    statement := "Every F64 is its bit pattern, and every nonzero finite F64 is the rounding of its exact value."
    source := "invariant"
    status := .proven, prop := ``BitsAndValueRoundTrip, thm := some ``bitsAndValueRoundTrip_proven
    notes := "Foundation." },
  { id := "binary64-fma-correct", pyFile := floatFile, pyFns := []
    statement := "For finite x, y, z, F64.fma x y z is x * y + z with a single rounding."
    source := "IEEE 754-2019 section 5.4.1 (fusedMultiplyAdd); math.fma docs"
    status := .proven, prop := ``FmaCorrect, thm := some ``fmaCorrect_proven
    notes := "Foundation, for math.fma." },
  { id := "float-add-correct", pyFile := floatFile, pyFns := ["float_add", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, float_add converts the left operand first (a float or float subclass gives its value, an int its rounded value or OverflowError, anything else NotImplemented) and then the right one; on floats, a NaN operand or infinities of opposite signs give a NaN, an infinity otherwise wins, and finite operands give the exact sum rounded to nearest even, -0.0 only for two negative operands, and any other result, an overflow to infinity included, has the sign of the exact sum (-1e308 + -1e308 is -inf)."
    source := "floatobject.c:311-315, :541-549; IEEE 754-2019 6.1, 6.3 (addition, infinities, sign of an exact zero sum)"
    status := .proven, prop := ``FloatAddSpec, thm := some ``floatAddSpec_proven
    notes := "Smoke-tested on 3.15.2: inf + 1.0 is inf, inf + -inf is nan, 1.0 + 10**400 and 10**400 + 1.0 raise OverflowError, float.__add__(1.0, 'a') is NotImplemented, -1e308 + -1e308 is -inf and 1e308 + 1e308 is inf." },
  { id := "float-sub-correct", pyFile := floatFile, pyFns := ["float_sub", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, float_sub has the same conversion dispatch as float_add; on floats, a NaN operand or infinities of the same sign give a NaN, a left infinity otherwise wins, a finite left operand minus an infinity is the opposite infinity, and finite operands give the exact difference rounded, -0.0 only for -0.0 - 0.0, and any other result, an overflow to infinity included, has the sign of the exact difference (-1e308 - 1e308 is -inf)."
    source := "floatobject.c:551-559; IEEE 754-2019 6.1, 6.3"
    status := .proven, prop := ``FloatSubSpec, thm := some ``floatSubSpec_proven
    notes := "Smoke-tested on 3.15.2: -1e308 - 1e308 is -inf, 1e308 - -1e308 is inf." },
  { id := "float-mul-correct", pyFile := floatFile, pyFns := ["float_mul", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, float_mul has the CONVERT_TO_DOUBLE dispatch; on floats, a NaN operand or an infinity times a zero gives a NaN, an infinity times anything else the infinity of the exclusive or of the signs, and finite operands the exact product rounded with that sign, zero included."
    source := "floatobject.c:561-569; IEEE 754-2019 6.1, 6.3"
    status := .proven, prop := ``FloatMulSpec, thm := some ``floatMulSpec_proven },
  { id := "float-div-correct", pyFile := floatFile, pyFns := ["float_div", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, float_div has the CONVERT_TO_DOUBLE dispatch; on floats, a zero divisor of either sign raises ZeroDivisionError whatever the dividend, NaN included; otherwise a NaN operand or inf / inf gives a NaN, an infinite dividend an infinity, an infinite divisor a zero, finite operands the exact quotient rounded, every non-NaN result with the exclusive or of the signs."
    source := "floatobject.c:571-584; IEEE 754-2019 6.1, 6.3"
    status := .proven, prop := ``FloatDivSpec, thm := some ``floatDivSpec_proven },
  { id := "float-int-operand-correct", pyFile := floatFile
    pyFns := ["_Py_convert_int_to_double"]
    statement := "CONVERT_TO_DOUBLE with _Py_convert_int_to_double gives a float's value, an int's value rounded to nearest even below DBL_MAX + 2**970 and OverflowError('int too large to convert to float') from there on (10**400 and -10**400 raise), and NotImplemented, not an error, for anything else."
    source := "floatobject.c:305-336; PyLong_AsDouble documentation"
    status := .proven, prop := ``ConvertToDoubleSpec, thm := some ``convertToDoubleSpec_proven },
  { id := "float-rem-correct", pyFile := floatFile, pyFns := ["float_rem", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, float_rem has the CONVERT_TO_DOUBLE dispatch; on floats, a zero divisor raises ZeroDivisionError whatever the dividend, a NaN operand or an infinite dividend gives a NaN, an infinite divisor gives the dividend when the signs agree, the divisor when they do not and a zero with the divisor's sign for a zero dividend, and finite operands give x - y * floor(x / y) exactly, rounded to nearest even, always with the sign of y."
    source := "floatobject.c:586-612 (comments at :601 and :605-607); Doc/builtins/stdtypes.rst, x % y"
    status := .proven, prop := ``FloatRemSpec, thm := some ``floatRemSpec_proven
    notes := "Smoke-tested on 3.15.2: -1.0 % inf is inf, 1.0 % -inf is -inf, 0.0 % -inf is -0.0, -1e-300 % 1e300 is 1e300 (the exact value rounds up to y), 1.0 % 10**400 raises OverflowError." },
  { id := "float-divmod-wrappers", pyFile := floatFile
    pyFns := ["float_divmod", "float_floor_div", "_Py_convert_int_to_double"]
    statement := "On every pair of operands, divmod and // have the CONVERT_TO_DOUBLE dispatch (1e308 // 10**400 raises OverflowError), raise ZeroDivisionError for a zero divisor whatever the dividend, and otherwise divmod(x, y) is (x // y, x % y)."
    source := "floatobject.c:652-680; divmod docs"
    status := .proven, prop := ``FloatDivmodSpec, thm := some ``floatDivmodSpec_proven
    notes := "The quotient itself is pinned by float-floordiv-exact-floor and float-divmod-quotient-doc, whose counterexamples run these wrappers." },
  { id := "float-int-conversions", pyFile := floatFile
    pyFns := ["float___trunc___impl", "float___floor___impl", "float___ceil___impl"]
    statement := "math.floor and math.ceil of a finite float are its exact floor and ceiling, int(x) truncates toward zero, a NaN raises ValueError and an infinity raises OverflowError."
    source := "float.__trunc__, __floor__, __ceil__ docstrings (floatobject.c:858, :871, :885)"
    status := .proven, prop := ``FloatIntConversions, thm := some ``floatIntConversions_proven },
  { id := "float-is-integer", pyFile := floatFile, pyFns := ["float_is_integer_impl"]
    statement := "x.is_integer() is true exactly when x is finite with an integer value."
    source := "float.is_integer docstring, floatobject.c:831"
    status := .proven, prop := ``FloatIsInteger, thm := some ``floatIsInteger_proven },
  { id := "float-divmod-twins", pyFile := floatFile
    pyFns := ["float_rem", "_float_div_mod", "float_divmod", "float_floor_div"]
    statement := "For every x and nonzero y, x % y equals divmod(x, y)[1], and x // y equals divmod(x, y)[0], including NaN and infinite operands."
    source := "The two copies of the remainder logic at floatobject.c:593-611 and :618-638 must agree; divmod docs"
    status := .proven, prop := ``DivmodTwins, thm := some ``divmodTwins_proven },
  { id := "float-divmod-zero", pyFile := floatFile
    pyFns := ["float_rem", "float_divmod", "float_floor_div"]
    statement := "%, // and divmod raise ZeroDivisionError for a zero divisor, whatever the dividend."
    source := "floatobject.c:593, :659, :674"
    status := .proven, prop := ``DivmodZero, thm := some ``divmodZero_proven },
  { id := "float-floordiv-exact-floor", pyFile := floatFile
    pyFns := ["_float_div_mod", "float_floor_div"]
    statement := "For finite x and nonzero finite y, if the exact floor of x / y fits in 53 bits, then x // y equals that floor."
    source := "Docs: x // y is the floored quotient. Every such floor is a float, so the result could be exact."
    status := .refuted, prop := ``FloorDivExactFloor, thm := some ``floorDivExactFloor_refuted
    bug := some "binary64-floordiv-not-exact-floor"
    notes := "574432016605032.2 // 0.24012708848409187 is 2392199981398964.0; the floor is 2392199981398965, below 2**52." },
  { id := "float-divmod-quotient-doc", pyFile := floatFile
    pyFns := ["_float_div_mod", "float_divmod"]
    statement := "For finite x and nonzero finite y with finite x / y, divmod(x, y)[0] is math.floor(x / y) or one less."
    source := "Doc/builtins/functions.rst, divmod: q is usually math.floor(a / b) but may be 1 less than that"
    status := .refuted, prop := ``DivmodQuotientDoc, thm := some ``divmodQuotientDoc_refuted
    bug := some "binary64-floordiv-not-exact-floor"
    notes := "The quotient can be one more than the floor, and for quotients above 2**52 two less." },
  { id := "float-pow-special-values", pyFile := floatFile, pyFns := ["float_pow", "_Py_convert_int_to_double"]
    statement := "For every C library pow and every errno it leaves: a third argument raises TypeError before conversion, the operands go through CONVERT_TO_DOUBLE, x ** 0 is 1.0 even for NaN x, nan ** y is that NaN, x ** nan is that NaN unless x == 1.0, x ** +-inf is 1.0 for |x| == 1, +inf when y > 0 and |x| > 1 agree and +0.0 otherwise, (+-inf) ** y and (+-0.0) ** y keep the sign of x exactly for odd integer y (and 0.0 ** y raises ZeroDivisionError for y < 0), a negative base with a non-integer exponent goes to complex and with an integer exponent is pow(-x, y) negated for odd y ((-2.0) ** 3 == -8.0), and pow's result becomes OverflowError for an infinity with no errno, is kept for ERANGE with a zero result, and raises for any other errno."
    source := "Comments at floatobject.c:701-787; C99 Annex F.10.4.4; _Py_ADJUST_ERANGE1, pycore_pymath.h:33-43"
    status := .proven, prop := ``FloatPowSpec, thm := some ``floatPowSpec_proven
    notes := "Smoke-tested on 3.15.2 (glibc): (-2.0)**3 == -8.0, 0.5**inf == 0.0, (-inf)**-3 is -0.0, (-0.0)**3 is -0.0, 0.0**-inf is inf, (-1.0)**inf is 1.0, (-2.0)**1025.0 raises OverflowError. Probe: 2.0 ** -1074.5 and 0.5 ** 1074.2 both give 5e-324 (bits 0x1) with no error on the pod's glibc, which leaves errno at 0 for these inexact subnormal results. A C library that set ERANGE on a nonzero subnormal result would make float_pow raise OverflowError for an underflow, since _Py_ADJUST_ERANGE1 clears ERANGE only for a zero result; PowSpec states that case for every libm. Not recorded as a bug: it does not reproduce on 3.15.2." },
  { id := "float-hash-basics", pyFile := floatFile, pyFns := ["float_hash"]
    statement := "hash(x) is never -1, infinities hash to +-314159, a NaN hashes by identity, and floats that compare equal hash equal."
    source := "tp_hash contract; Doc/builtins/stdtypes.rst, hashing of numeric types"
    status := .proven, prop := ``FloatHashBasics, thm := some ``floatHashBasics_proven
    notes := "The hash of a finite float against the exact rational rule is the separate open entry." },
  { id := "float-unary", pyFile := floatFile, pyFns := ["float_neg", "float_abs", "float_bool"]
    statement := "-x flips the sign bit and keeps the exponent and fraction bits (so a NaN keeps its payload), abs(x) clears the sign bit and keeps the rest, and bool(x) is false exactly for the two zeros."
    source := "IEEE 754 sign-bit operations; float_bool, floatobject.c:825"
    status := .proven, prop := ``FloatUnary, thm := some ``floatUnary_proven },
  { id := "float-float-identity", pyFile := floatFile
    pyFns := ["float_float", "float_conjugate_impl", "float_getreal"]
    statement := "x.__float__(), x.conjugate() and x.real are always an exact float with all 64 bits of x, the object x itself exactly when x is an exact float, and a new float for a subclass instance."
    source := "floatobject.c:1069-1090, :1704-1707; conjugate docstring (:1082)"
    status := .proven, prop := ``FloatFloatSpec, thm := some ``floatFloatSpec_proven
    notes := "Smoke-tested on 3.15.2: x.conjugate() is x and x.real is x for x = 1.5; for an instance f of a float subclass, f.real is not f and type(f.real) is float." },
  { id := "float-getnewargs", pyFile := floatFile, pyFns := []
    statement := "x.__getnewargs__() is the 1-tuple (x,), and float(*x.__getnewargs__()) gives back all 64 bits of x, NaN payload included, whatever identity the new float gets."
    source := "floatobject.c:1665-1669; copy and pickle protocol (__getnewargs__)"
    status := .proven, prop := ``GetnewargsSpec, thm := some ``getnewargsSpec_proven
    notes := "Credits no row: float___getnewargs___impl is excluded (trivial: one field in a 1-tuple, no branch); the round trip is float_new's." },
  { id := "float-new", pyFile := floatFile, pyFns := ["float_new_impl"]
    statement := "float() is a new 0.0; float(s) for an exact str goes straight to PyFloat_FromString; float(x) for an exact float is x itself; anything else goes through PyNumber_Float, which calls nb_float first (an exception propagates, an exact float result is returned as that object, a float subclass result raises the DeprecationWarning under an error filter and is copied otherwise, anything else is TypeError), then nb_index through PyLong_AsDouble, then a float subclass's own value, then PyFloat_FromString."
    source := "floatobject.c:1567-1585; Objects/abstract.c:1602-1657"
    status := .proven, prop := ``FloatNewSpec, thm := some ``floatNewSpec_proven
    notes := "Smoke-tested on 3.15.2: float(1.5) is the same object, a float subclass overriding __float__ to return 9.0 gives 9.0, a str subclass with __float__ gives its __float__, a str subclass without parses, a __float__ raising KeyError propagates, and under warnings.simplefilter('error') a __float__ returning a float subclass raises DeprecationWarning." },
  { id := "float-subtype-new", pyFile := floatFile, pyFns := ["float_subtype_new"]
    statement := "F(x) for a float subclass F computes float(x) exactly as float would, its exceptions propagating unchanged, and returns a new F instance holding that value; F() holds 0.0."
    source := "floatobject.c:1587-1610 (comment at :1587-1591), :1573-1578"
    status := .proven, prop := ``FloatSubtypeNewSpec, thm := some ``floatSubtypeNewSpec_proven },
  { id := "float-vectorcall", pyFile := floatFile, pyFns := ["float_vectorcall"]
    statement := "float(...) through vectorcall raises TypeError('float() takes no keyword arguments') for any keyword argument, before the positional ones are looked at, TypeError('float expected at most 1 argument, got n') for n > 1 arguments, and is float_new_impl otherwise."
    source := "floatobject.c:1613-1627; Python/getargs.c:2979-2993, :2836-2870"
    status := .proven, prop := ``FloatVectorcallSpec, thm := some ``floatVectorcallSpec_proven },
  { id := "float-from-number", pyFile := floatFile, pyFns := ["float_from_number_impl"]
    statement := "float.from_number(x) is x itself for an exact float, a new float of the value for a float subclass instance (its __float__ is not called), PyFloat_AsDouble's value or exception for anything else (a str raises TypeError, its tp_name cut to 50 UTF-8 bytes), and for a subclass F, F.from_number(x) returns whatever F(value) returns."
    source := "floatobject.c:1631-1657"
    status := .proven, prop := ``FloatFromNumberSpec, thm := some ``floatFromNumberSpec_proven
    notes := "Smoke-tested on 3.15.2: float.from_number(1.5) is the same object; a subclass G whose __new__ returns 'G!' gives 'G!'; float.from_number(FO(1.0)) is 1.0 though FO.__float__ returns 9.0." },
  { id := "float-getformat", pyFile := floatFile, pyFns := ["float___getformat___impl"]
    statement := "float.__getformat__ answers for 'double' and 'float' and raises ValueError for any other string."
    source := "float.__getformat__ docstring, floatobject.c:1672-1688"
    status := .proven, prop := ``GetFormat, thm := some ``getFormat_proven },
  { id := "float-info", pyFile := floatFile
    pyFns := ["PyFloat_GetMax", "PyFloat_GetMin", "PyFloat_GetInfo"]
    statement := "sys.float_info.max bounds every finite float, min is 2**-1022 and the smallest normal, epsilon is the gap above 1.0, and the digit and exponent fields have their IEEE values."
    source := "floatinfo_fields, floatobject.c:53-73"
    status := .proven, prop := ``FloatInfoCorrect, thm := some ``floatInfoCorrect_proven },
  { id := "float-hex-sign", pyFile := floatFile, pyFns := []
    statement := "(-x).hex() is '-' + x.hex() for every positive finite x."
    source := "float.hex docstring, floatobject.c:1145-1150"
    status := .proven, prop := ``FloatHexSign, thm := some ``floatHexSign_proven
    notes := "Holds for any digit table, so it credits no row." },
  { id := "float-fromhex-trailing-garbage", pyFile := floatFile
    pyFns := ["float_fromhex_impl", "hex_from_char"]
    statement := "float.fromhex raises ValueError for every string that ends in 'x', since no valid hexadecimal float does."
    source := "float.fromhex docs (ValueError for a malformed string); parse_error label, floatobject.c:1454"
    status := .refuted, prop := ``FromhexRejectsTrailingGarbage
    thm := some ``fromhexRejectsTrailingGarbage_refuted
    bug := some "binary64-fromhex-overflow-before-trailing-garbage"
    notes := "float.fromhex('1p2000x') raises OverflowError: overflow_error leaves before finished: checks the end of the string." },
  { id := "float-pack8-roundtrip", pyFile := floatFile, pyFns := ["PyFloat_Pack8", "PyFloat_Unpack8"]
    statement := "struct.unpack('d', struct.pack('d', x)) restores all 64 bits of every float, NaNs included, in both byte orders."
    source := "struct docs; floatobject.c:2069-2087"
    status := .proven, prop := ``Pack8RoundTrip, thm := some ``pack8RoundTrip_proven },
  { id := "float-pack2-roundtrip", pyFile := floatFile, pyFns := ["PyFloat_Pack2", "PyFloat_Unpack2"]
    statement := "PyFloat_Pack2 inverts PyFloat_Unpack2 on all 65536 half precision patterns, in both byte orders."
    source := "struct docs ('e' format); floatobject.c:1895-2000, 2090-2143"
    status := .proven, prop := ``Pack2RoundTrip, thm := some ``pack2RoundTrip_proven
    notes := "Derived from float-pack2-exact and float-unpack2-exact through roundPos_exact, not by enumeration. Checked on 3.15.2 for all 65536 patterns in both byte orders: 0 mismatches." },
  { id := "float-pack2-exact", pyFile := floatFile, pyFns := ["PyFloat_Pack2"]
    statement := "For every double and byte order, PyFloat_Pack2 writes the signed zero or infinity of x's sign, for a NaN the quiet-if-empty payload of fraction bits 51-42 with x's sign, and otherwise binary16.encode of the binary16 value nearest |x| (ties to even) with x's sign, raising OverflowError('float too large to pack with e format') exactly when that rounding overflows."
    source := "struct docs ('e' format, IEEE 754 binary16 round-half-even); floatobject.c:1895-2000"
    status := .proven, prop := ``Pack2Exact, thm := some ``pack2Exact_proven
    notes := "Spec is the generic roundPos binary16 of the exact rational |x|, independent of the frexp/ldexp mirror. Wrong functions rejected on 3.15.2: truncation (pack('>e', 1.000732421875) is 3c01, 65519.99 is 7bff), round-half-away (1.00048828125 packs to 3c00, 2**-25 to 0000), saturation (65520.0 raises OverflowError, 65504.0 is 7bff), a canonical NaN (bits 0x7ff4000000000000 pack to 7d00, 0x7ff0000000000001 to 7e00, -nan to fe00), flushing subnormals (2**-24 packs to 0001)." },
  { id := "float-unpack2-exact", pyFile := floatFile, pyFns := ["PyFloat_Unpack2"]
    statement := "For every 16-bit pattern and byte order, PyFloat_Unpack2 returns, for a NaN pattern the double with the same sign whose fraction bits 51-42 are the ten half fraction bits (signaling kept), for an infinity the infinity of that sign, and for a finite pattern +-m * 2**e (binary16.view) the double of exactly that value and sign."
    source := "struct docs ('e' format); floatobject.c:2090-2143 (3.15.2: INFINITY replaces Py_INFINITY, no behaviour change)"
    status := .proven, prop := ``Unpack2Exact, thm := some ``unpack2Exact_proven
    notes := "Checked against an independent Fraction spec on 3.15.2 for all 65536 patterns in both byte orders: 0 mismatches. Wrong functions rejected: quieting NaNs (unpack('>e', 7c01) has bits 0x7ff0040000000000), dropping the sign of zero (8000 gives -0.0), reading exponent 0 as normal (0001 gives 2**-24 = 5.96e-08), an off-by-one bias (7bff gives 65504.0, 3c00 gives 1.0)." },
  { id := "dtoa-fixed-keeps-integer-part", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 3, for |x| >= 1 and every int ndigits >= 0, _Py_dg_dtoa returns sign(x) and ASCII digits that read M * 10**-ndigits, with M the integer nearest |x| * 10**ndigits (ties to even), and decpt is the decimal exponent of that value plus one (10**(decpt-1) <= value < 10**decpt), so the integer part is kept: decpt >= 1; and the last digit is not 0."
    source := "Comment at dtoa.c:2216-2219: through ndigits past the decimal point, trailing zeros suppressed"
    status := .proven, prop := ``DtoaFixedKeepsIntegerPart, thm := some ``dtoaFixedKeepsIntegerPart_proven
    notes := "Restated after review (coverage/review/notes-dtoa-kernel-2026-12-24.md: WEAK, decpt >= 1 alone let a constant output or round half up through). It now pins the digits and decpt exactly. It stays a separate entry from dtoa-fixed-correct because it covers every ndigits up to INT_MAX, which double_round never passes but '%.{p}f' does (p up to INT_MAX - 1024), including ndigits above INT_MAX - 1024, where dtoa.c:2385-2388 clamps: both roundings are then exact (int_of_large: a double times 10**c is an integer once c >= 1074), so the clamp changes nothing. Refuted on 3.14.7 (bugs/binary64-format-precision-near-int-max.yaml): i = ndigits + k + 1 wrapped; 3.15 clamps ndigits (gh-158446). Proof (DtoaSig.lean, dtoaFixedKeepsIntegerPart_proven): k >= 0, so the quick path (dtoa.c:2401-2497) runs only with k_check false (a k_check needs k >= 23, so ilim > Quick_max), where tail_val gives the half-even rounding at the exact k (k_bounds: 10**k <= x < 10**(k+1)); otherwise bigPathF: the small-integer loop (dtoa.c:2501-2541, smallIntDigits_val) or the bignum path (dtoa.c:2543-2787, dtoaBigF_val, with the k_check fix-up of :2631-2642 and fixedDigits_gen: the digit loop of :2756-2766 ends within its fuel of 1300 or earlier once b = 0, because S divides b * 10**m for some m below the fuel). Each path ends in Shape (at most ilim digits at the exact exponent kk, or the carried '1' at kk + 1), and sig_fin turns the shape and 10**(ilim-1) <= M (m_lower) into a nonzero leading digit, which pins decpt. The earlier statement (returns, decpt >= 1) is kept as the lemma DtoaMode3Returns (DtoaTerm.lean). Wrong functions that fail: round half up (2.5, ndigits 0 gives 3, odd at a tie); the constant '1' with decpt 1 (123.0 reads 1, not 123); decpt = k (1.0, ndigits 0 gives decpt 0, so 10**(decpt-1) <= value fails); an uncorrected k one too large (a leading '0' digit with decpt one too high, so 10**(decpt-1) <= value fails); the 3.14.7 wrap (no digits and decpt < 1); a dtoa that runs out of fuel (none). Smoke test on 3.15.2: '%.*f' % (nd, x) for nd up to 1100, 59990 cases of either sign over 3 seeds against exact Fraction half-even rounding, 0 mismatches; 31480 of them with |x| >= 1 checked for a nonzero leading digit and 10**(decpt-1) <= value < 10**decpt, 0 mismatches. The no-trailing-zero conjunct (added after review b0aa9811, HOLLOW: no entry pinned the strips of dtoa.c:2484-2485, :2533-2535 and :2785-2786) is proved on the reversed buffer the model keeps, whose head is the last digit (HeadOK, DtoaFixed.lean): the quick loop of :2474-2490 ends only in bump_up or the strip (quickDigits_head, dtoaQuick_head, structural); the small-integer loop's exact exit (:2514-2516) follows a nonzero digit because a digit 0 leaves the integer u = U > 0 as it was, and its i == ilim exit bumps or strips (smallInt_head); the bignum loop's exit on b = 0 (:2758-2759) follows a nonzero digit because quorem returns 0 only with b untouched (quorem_q0, dtoa.c:1164, :1182-1183) and multadd keeps b nonzero (multadd10_isZero), and its round-off bumps or strips (fixedDigits_head, bumpUp_head, strip_head); the fcvt exits give '' or '1'. Here every path gets it: bigPathF and dtoaBigF_val return HeadOK (b > 0 from d2b), the quick path dtoaQuick_head. A body without the three strips fails it: mode 2 on 1001.0 with ndigits 2 would return '10' (quick path), mode 3 on 1001.0 with ndigits -1 '100' (small-integer loop) and on 1.5 with ndigits 3 '1500' (quick path); the model (#eval) returns '1' (decpt 4), '1' (decpt 4) and '15' (decpt 1). Smoke test of the conjunct on 3.15.2 (the digits themselves are not observable: format_float_short re-pads zeros): the string the statement pins, the half-even M with its trailing zeros cut, is what '%.{p}e' (mode 2, n = p + 1) and '%.{q}f' (mode 3) print once the formatter's padding zeros are removed, and repr's digits so cut still read back as x (mode 0), 60000 cases of either sign over 3 seeds, 0 mismatches." },
  { id := "dtoa-mode3-no-wrap", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 3, for every int ndigits and -330 < k < 330, ndigits is clamped to +-(INT_MAX - 1024) and ndigits + k + 1 does not wrap; for ndigits >= 0 and k >= 0, ilim is positive."
    source := "Comment at dtoa.c:2380-2384"
    status := .proven, prop := ``Mode3NoWrap, thm := some ``mode3NoWrap_proven },
  { id := "pystrtod-e-format-digit-count", pyFile := strtodFile
    pyFns := ["PyOS_double_to_string", "format_float_short"]
    statement := "For finite x and 0 <= p <= INT_MAX - 1024, '%.{p}e' % x with no flags is the string: '-' exactly when the sign bit of x is set, then |x| correctly rounded (half to even) to p + 1 significant digits, '.' after the first digit unless p = 0, then 'e', the sign of the exponent and at least two digits of it; for x = 0 the digits and the exponent are 0."
    source := "Doc/library/string.rst, format code 'e'"
    status := .proven, prop := ``EFormatString, thm := some ``eFormatString_proven
    notes := "Strengthened after review (coverage/review/notes-dtoa-kernel-2026-12-24.md: WEAK, only the digit count was pinned). The id is kept; the statement is now the whole output string. Refuted on 3.14.7 for p = INT_MAX (bugs/binary64-format-precision-near-int-max.yaml); 3.15 refuses p above INT_MAX - 1024 (pystrtod-precision-guard). Proof (EFormatString.lean, eFormatString_proven): PyOS_double_to_string takes the 'e' arm with precision + 1 (pystrtod.c:1261-1264, the call at :1302-1307); _Py_dg_dtoa in mode 2 returns sign(x) and 1 to p + 1 correctly rounded digits with a nonzero first digit (dtoa-mode2-correct), or '0' with decpt 1 for a zero (dtoa.c:2268-2271); ffs_e unfolds format_float_short for 'e' with no flags: use_exp and vdigits_end = precision (:1095-1098), exp = decpt - 1, decpt = 1 (:1125-1128), the sign (:1167-1170), first digit, '.', the other digits and the zero padding (:1174-1211), the trailing '.' dropped only when p = 0 (:1214-1215), then 'e' and sprintf('%+.02d') (:1218-1222; fmtExp_spec: sign, at least two digits, reading |exp|, from Nat.toDigits). N is the digits followed by the zero padding (natDigits_pad), and N * 10**(X - p) is the digits' value. This entry is the 'e' form only, with the digits spelled out as a number; every code, flag, infinity and NaN is in pystrtod-format-float-short and pystrtod-double-to-string. Wrong functions that fail: truncation instead of rounding ('%.1e' % 0.96 would be '9.5e-01'); round half up ('%.0e' % 2.5 would be '3e+00', odd at a tie); no zero padding ('%.3e' % 1.0 would be '1e+00'); padding to p instead of p + 1 digits; no carry into a new exponent ('%.2e' % 9.996 must be '1.00e+01'); an exponent without its two-digit padding ('1.0e+5'); dropping the sign of -0.0 ('0.000e+00'); a dtoa that runs out of fuel (none). Smoke test on 3.15.2: '%.*e' % (p, x) and format(x, '.{p}e') against an exact Fraction spec of this statement, 59995 cases over 3 seeds (p up to 400, zeros, subnormals, ties such as 0.125, 2.5, 9.995, negative values), 0 mismatches." },
  { id := "pystrtod-precision-guard", pyFile := strtodFile, pyFns := ["PyOS_double_to_string"]
    statement := "A precision beyond +-(INT_MAX - 1024) raises ValueError('precision too big') for every value and format code; any other reaches the body, where precision + 1 for 'e' is exact."
    source := "Comment at pystrtod.c:404-411"
    status := .proven, prop := ``PrecisionGuard, thm := some ``precisionGuard_proven },
  { id := "pystrtod-format-float-short", pyFile := strtodFile, pyFns := ["format_float_short"]
    statement := "For every double, every C int precision, every combination of the four flags, both sets of float_strings and each of the codes e, f, g, r with its mode: a NaN gives 'nan' without its sign, an infinity 'inf' with it, both with '+' on request; a finite double gives the text made of the correctly rounded digits: the sign ('-' unless no_negative_zero is set and all digits are 0), the zero-padded digits up to the point, the point and the digits after it (nothing when there are none, unless use_alt_formatting), and the exponent, where the code, the precision and the flags fix the form, the place of the point and the last digit; and the two asserts of :1138-1142 hold. The one exception is 'g' with use_alt_formatting, a precision of at most 0 and no exponent, where the first assert fails. An unknown code is SystemError for a finite double."
    source := "pystrtod.c:956-982 and :1071-1092, the comments that specify the arguments and the text; Doc/c-api/conversion.rst:121-154"
    status := .proven, prop := ``FormatFloatShortText, thm := some ``formatFloatShortText_proven
    notes := "FloatShort.lean. Model: format_float_short (Dtoa.lean) with the default: of the switch added (format_float_short_py). The digits are DtsDigits: '0' for a zero, else ShortestResult, Mode2Result or Mode3Result, each of which one DtoaOut satisfies (dtsDigits_unique), so the right-hand side is one string. dtsText is written from the comment, as a slice of the padded digits, not from the code's memset and strncpy runs; layout proves the runs equal to the slice in the three cases decpt <= 0, 0 < decpt <= digits_len and digits_len < decpt. The assert digits_len <= vdigits_end is what makes the last run well defined; it needs m3_len (mode 3 returns at most decpt + precision digits, since the last one is not 0) and the digit bound of mode 2. Scope: MemoryError (:1007-1011, :1032-1035, :1159-1162) is not modelled. Wrong functions that fail: '%.2f' with 'z' keeping the sign of -0.0001 (the digits are empty, not '0'); repr with an exponent from 1e17 (1e16 must be '1e+16'); 'g' with ADD_DOT_0 switching at the same power as without (format(100000.0, '.6') must be '1e+05'); no padding for '%#.3g' (1.0 must be '1.00'); '-nan'; 'inf' for '%F'; the point cut in '%#.0f' (1.0 must be '1.'); an unknown code treated as 'r'; '%+.03d' for the exponent. Each was run as a change to the specification of the smoke test and gave mismatches. Smoke test of the exact statement: see pystrtod-double-to-string, the only caller (:1302)." },
  { id := "pystrtod-double-to-string", pyFile := strtodFile, pyFns := ["PyOS_double_to_string", "format_float_short"]
    statement := "For every double, format_code, C int precision and C int flags: ValueError('precision too big') past INT_MAX - 1024 either way; otherwise SystemError for a code that is not one of e E f F g G r, and for 'r' with a precision other than 0; otherwise the text of pystrtod-format-float-short with precision + 1 significant digits for e and E, precision digits after the point for f and F, precision significant digits (0 counts as 1) for g and G, the shortest digits that read back for r, and capital letters for E, F and G; *type is finite, infinite or nan."
    source := "Doc/c-api/conversion.rst:121-174; pystrtod.c:1237-1308; pystrtod.h:21-31"
    status := .proven, prop := ``DoubleToStringText, thm := some ``doubleToStringText_proven
    notes := "FloatShort.lean. PyOS_double_to_string_py takes the flags as the C int and keeps the two PyErr_BadInternalCall (:1292, :1298); dts_py_checked proves that PyOS_double_to_string_checked, which repr, format() and % are modelled with, returns the same strings. The guard makes precision++ (:1263) exact. Same exception as pystrtod-format-float-short, for a negative precision (pystrtod-vdigits-assert). Wrong functions that fail: 'e' with precision digits instead of precision + 1; 'g' with 0 left as 0 in use_exp ('%.0g' % 5.0 would be '5e+00'); the code checked before the precision (code 'x' with precision INT_MAX is ValueError); 'r' accepting any precision; ADD_DOT_0 ignored ('1' for repr(1.0)); 'G' writing 'e'. Smoke test of the exact statement on 3.15.2 through ctypes.pythonapi.PyOS_double_to_string, with the digits from a separate Fraction implementation: 120000 calls over 3 seeds, 0 mismatches, 83 left out as the exception; every flag combination, flags outside 0-15, negative precisions, unknown codes; where Python can make the call, '%', format() (with '+', '#', 'z' and no type) and repr gave the same string." },
  { id := "pystrtod-vdigits-assert", pyFile := strtodFile, pyFns := ["format_float_short", "PyOS_double_to_string"]
    statement := "For every finite double, every code and every precision that PyOS_double_to_string accepts, the asserts of pystrtod.c:1138-1142 hold."
    source := "pystrtod.c:1137-1142; the comment at :404-411 (a C caller may pass a negative precision)"
    status := .refuted, prop := ``VdigitsAssertHolds, thm := some ``vdigitsAssertHolds_refuted
    bug := some "binary64-format-negative-precision-assert"
    notes := "PyOS_double_to_string(0.01, 'g', -1, Py_DTSF_ALT, NULL): digits_len = 1, vdigits_end = -1. Not reachable from Python code, which never passes a negative precision. pystrtod-format-float-short proves that the asserts hold in every other case: exactly 'g' or 'G', Py_DTSF_ALT, a negative precision and no exponent fail." },
  { id := "float-int-compare-exact", pyFile := floatFile, pyFns := ["float_richcompare"]
    statement := "Comparing a finite float with an int of any size gives the exact answer, for all six operators; a NaN compares false except for !=, and an infinity compares like its sign."
    source := "Comment at floatobject.c:356-369; Doc/builtins/stdtypes.rst: comparisons between numbers of different types behave as though the exact values were compared"
    status := .proven, prop := ``FloatIntCompareExact, thm := some ``floatIntCompareExact_proven },
  { id := "float-as-double", pyFile := floatFile, pyFns := ["PyFloat_AsDouble"]
    statement := "For every object and every slot result: PyFloat_AsDouble returns a float's value (a subclass too, whatever its __float__); otherwise a __float__ that raises propagates, an exact float result is taken, a float subclass result raises the DeprecationWarning under an error filter and is taken otherwise, any other result is TypeError; with no __float__, __index__ goes through _PyNumber_Index (its exception, a non-int result or an int subclass under an error filter raising) and PyLong_AsDouble; with neither it is TypeError('must be real number, not T'), T the tp_name cut by %.50s to the whole characters whose UTF-8 fits in 50 bytes (a character straddling byte 50 dropped; witnesses 'é'*30 and 'A'*49+'é', checked on 3.15.2, in tpName_cut_bytes)."
    source := "Doc/c-api/float.rst, PyFloat_AsDouble; floatobject.c:247-303; abstract.c:1410-1449; unicodeobject.c:2623-2661"
    status := .proven, prop := ``AsDoubleSpec, thm := some ``asDoubleSpec_proven
    notes := "Smoke-tested on 3.15.2 through math.nextafter: a __float__ raising KeyError propagates; under warnings.simplefilter('error') a __float__ returning a float subclass raises DeprecationWarning." },
  { id := "float-number-index", pyFile := floatFile, pyFns := []
    statement := "_PyNumber_Index, as PyFloat_AsDouble, PyNumber_Float and round use it: an int gives its value; otherwise no __index__ is TypeError (the tp_name cut by %.200s to 200 UTF-8 bytes, a straddling character dropped), an exception from __index__ propagates, an exact int result is taken, an int subclass result raises the DeprecationWarning under an error filter and is taken otherwise, and any other result is TypeError."
    source := "Objects/abstract.c:1410-1449"
    status := .proven, prop := ``NumberIndexSpec, thm := some ``numberIndexSpec_proven
    notes := "A helper from Objects/abstract.c; credits no row here." },
  { id := "float-from-string-infnan", pyFile := floatFile
    pyFns := ["float_from_string_inner", "PyFloat_FromString"]
    statement := "float() of [spaces] [sign] word [spaces], as bytes or as an ASCII str, where word spells inf, infinity or nan in any mix of cases, is the infinity or the NaN with that sign; with one more non-space byte other than '_' right after the word (float('infx'), float('nan1'), float(b'-inf\\x00')) it raises ValueError from the end != last check."
    source := "floatobject.c:140-177 (leading whitespace :145-148, trailing :156-159, end != last :165), :180-227; pystrtod.c:92-113 (inf and nan fallback)"
    status := .proven, prop := ``FromStringInfNan, thm := some ``fromStringInfNan_proven
    notes := "Smoke-tested on 3.15.2: float(' -InFiNiTy\\n') is -inf, float('-NaN') has bits 0xfff8000000000000, float(b'\\x0b+INFINITY\\x0c ') is inf, and 'infx', 'nan1', 'infi', '  infinityx  ' and b'-inf\\x00' raise ValueError. Decimal numerals are in float-from-string-numeral, words in a str with Unicode spaces in float-from-string-str." },
  { id := "float-from-string-dispatch", pyFile := floatFile, pyFns := ["PyFloat_FromString"]
    statement := "float(v) through PyFloat_FromString, for every object v: a str or a subclass gives what float-from-string-str says of its characters; bytes, bytearray and any other object with a contiguous buffer what their bytes give; the outcome is a float or a failed conversion, never anything else, and a failed one is ValueError('could not convert string to float: ' + repr(v)), or the exception repr(v) raised; an object without such a buffer is TypeError('float() argument must be a string or a real number, not T'), T the tp_name cut by %.200s to the whole characters whose UTF-8 fits in 200 bytes."
    source := "floatobject.c:188-226 (the types :188-215, the TypeError :216-221), :150-152 and :165-168 (the ValueError); pystrtod.c:396-401"
    status := .proven, prop := ``FromStringObject, thm := some ``fromStringObject_proven
    notes := "Strengthened after review 6246401d. The error names v itself, not the transformed or underscore-free copy: the call passes v twice (:222) and both %R use it. Wrong functions that fail: one that shows the transformed text (float('\\uff11x') says '\\uff11x'), one that raises ValueError when repr(v) raised KeyError, one that lets the exception of a failing __buffer__ through (it is TypeError), one that rejects bytearray or array.array. Smoke-tested on 3.15.2 with str subclasses with their own and with a raising __repr__, bytes, bytearray, memoryview, array.array, memoryview(b'1234')[::2], a class whose __buffer__ raises, and []; difftest o_fromstr compares the whole message." },
  { id := "float-compare-floats", pyFile := floatFile, pyFns := ["float_richcompare"]
    statement := "Comparing a float with a float or float subclass gives the IEEE 754 relation for each of the six operators (every one false on a NaN except !=, -inf below and +inf above everything else, 0.0 == -0.0), and comparing with anything that is neither a float nor an int is NotImplemented, for finite and non-finite floats alike."
    source := "floatobject.c:371-532 (comment at :356-358: x == y as the platform C x == y)"
    status := .proven, prop := ``FloatCompareFloats, thm := some ``floatCompareFloats_proven },
  { id := "float-hex-tables", pyFile := floatFile, pyFns := ["char_from_hex", "hex_from_char"]
    statement := "char_from_hex maps 0..15 to the characters 0-9a-f in order, hex_from_char reads each of them and the capitals A-F back to its value, and maps every other byte to -1."
    source := "floatobject.c:1094-1134 (comment at :1100-1105)"
    status := .proven, prop := ``HexDigitTables, thm := some ``hexDigitTables_proven },
  { id := "float-pack8-bytes", pyFile := floatFile, pyFns := ["PyFloat_Pack8"]
    statement := "PyFloat_Pack8 writes exactly eight bytes, byte i holding bits 8i..8i+7 of the double when le is set and byte 7 - i holding them otherwise, for every double."
    source := "floatobject.c:2069-2087; struct docs ('<d', '>d')"
    status := .proven, prop := ``Pack8Bytes, thm := some ``pack8Bytes_proven },
  { id := "float-pack4-spec", pyFile := floatFile, pyFns := ["PyFloat_Pack4"]
    statement := "PyFloat_Pack4 raises OverflowError for a finite double with |x| >= 2**128 - 2**103 and otherwise packs a finite double to a binary32 pattern with its sign whose value is a binary32 number at least as close to x as every binary32 number, with an even significand on a tie (round to nearest even, so 0.1 packs to 0x3dcccccd); an infinity packs to the infinity of its sign; a NaN packs to a NaN pattern with its sign that keeps fraction bits 51-29 as the payload, drops bits 28-0, and is signaling exactly when the double was signaling with a nonzero kept payload."
    source := "floatobject.c:2003-2066 (overflow :2009-2013, signaling NaN :2015-2029); struct docs ('f' format, IEEE 754 binary32)"
    status := .proven, prop := ``Pack4Spec, thm := some ``pack4Spec_proven
    notes := "Smoke-tested on 3.15.2: struct.pack('>f', 0.1) is 3dcccccd, 1e300 and 3.4028235677973366e38 (2**128 - 2**103) raise OverflowError, 3.4028235677973362e38 packs to 7f7fffff. The conversion (float)x is taken as correctly rounded, as on x86-64 and AArch64." },
  { id := "float-unpack4-widen", pyFile := floatFile, pyFns := ["PyFloat_Unpack4"]
    statement := "PyFloat_Unpack4 widens every binary32 pattern exactly, in both byte orders: a finite value keeps its value and sign, signed zeros included, an infinity its sign, and a NaN its sign and all 23 fraction bits shifted up by 29, so a signaling NaN stays signaling."
    source := "floatobject.c:2146-2201 (comment at :2165)"
    status := .proven, prop := ``Unpack4Widen, thm := some ``unpack4Widen_proven },
  { id := "float-fromhex-object", pyFile := floatFile, pyFns := ["float_fromhex_impl"]
    statement := "float.fromhex raises TypeError for a non-str argument and UnicodeEncodeError for a str holding a surrogate, parses the UTF-8 of any other str with its parse and overflow errors raised before any class is called, and returns a new float for float and whatever cls(x) returns for a subclass cls."
    source := "floatobject.c:1225-1463, :1280-1282, :1444-1446"
    status := .proven, prop := ``FloatFromhexObjSpec, thm := some ``floatFromhexObjSpec_proven
    notes := "Smoke-tested on 3.15.2: float.fromhex(b'1') raises TypeError('bad argument type for built-in operation'), a lone surrogate raises UnicodeEncodeError, F.fromhex('1') is an F, and G.fromhex('1') is 'G!' for a G whose __new__ returns 'G!'." },
  { id := "float-round-object", pyFile := floatFile, pyFns := ["float___round___impl"]
    statement := "round(x, ndigits): ndigits=None rounds to an int; otherwise PyNumber_AsSsize_t runs first, so a non-integer ndigits, an __index__ that raises or returns a non-int, or an int subclass under an error filter raises before x is used; an ndigits beyond Py_ssize_t is clipped, so a huge positive one returns x and a huge negative one 0.0 * x."
    source := "floatobject.c:1024-1066; abstract.c:1467-1515"
    status := .proven, prop := ``FloatRoundObjSpec, thm := some ``floatRoundObjSpec_proven
    notes := "The dispatch on ndigits. The int for ndigits=None is float-round-half-even, the float for an int ndigits is float-round-digits." },
  { id := "float-blank-string", pyFile := floatFile
    pyFns := ["float_from_string_inner", "PyFloat_FromString"]
    statement := "float() of an empty string, or of a str or bytes that is only spaces, raises ValueError."
    source := "floatobject.c:149-154"
    status := .proven, prop := ``FloatBlankRaises, thm := some ``floatBlankRaises_proven },
  { id := "float-repr-special", pyFile := floatFile, pyFns := ["float_repr"]
    statement := "repr gives 'nan' for every NaN, 'inf' and '-inf' for the infinities, and '0.0' and '-0.0' for the zeros."
    source := "Doc/builtins/functions.rst, float; floatobject.c:338-354"
    status := .proven, prop := ``ReprSpecial, thm := some ``reprSpecial_proven },
  { id := "float-round-extremes", pyFile := floatFile
    pyFns := ["float___round___impl", "double_round"]
    statement := "round(x, n) returns a NaN or infinity unchanged, x for n > 323, a zero with the sign of x for n < -308, and a zero unchanged for every n."
    source := "Comment at floatobject.c:1050-1052"
    status := .proven, prop := ``FloatRoundExtremes, thm := some ``floatRoundExtremes_proven },
  { id := "dtoa-multadd", pyFile := dtoaFile, pyFns := ["multadd"]
    statement := "multadd(b, m, a) is b * m + a, on every limb list."
    source := "Comment at dtoa.c:440"
    status := .proven, prop := ``MultaddValue, thm := some ``multaddValue_proven },
  { id := "dtoa-s2b", pyFile := dtoaFile, pyFns := ["s2b", "i2b"]
    statement := "s2b appends the digits past the ninth to y9 as decimal digits, and i2b holds its argument."
    source := "Comment at dtoa.c:479-483"
    status := .proven, prop := ``S2bValue, thm := some ``s2bValue_proven },
  { id := "dtoa-hi0bits", pyFile := dtoaFile, pyFns := ["hi0bits"]
    statement := "hi0bits(0) is 32, and for 0 < x < 2**32, shifting x left by hi0bits(x) puts its top bit at bit 31."
    source := "Comment at dtoa.c:518"
    status := .proven, prop := ``Hi0bitsSpec, thm := some ``hi0bitsSpec_proven },
  { id := "dtoa-lo0bits", pyFile := dtoaFile, pyFns := ["lo0bits"]
    statement := "For 0 < y < 2**32, lo0bits(&y) leaves y odd and counts the bits removed, and it reports 32 for 0."
    source := "Comment at dtoa.c:549-550"
    status := .proven, prop := ``Lo0bitsSpec, thm := some ``lo0bitsSpec_proven },
  { id := "dtoa-mult", pyFile := dtoaFile, pyFns := ["mult"]
    statement := "mult(a, b) is a * b on all Bigints."
    source := "Comment at dtoa.c:610-611"
    status := .proven, prop := ``MultValue, thm := some ``multValue_proven },
  { id := "dtoa-pow5mult", pyFile := dtoaFile, pyFns := ["pow5mult"]
    statement := "pow5mult(b, k) is b * 5**k for every k below the bound of 1024 the source asserts."
    source := "Comment at dtoa.c:673-675"
    status := .proven, prop := ``Pow5multValue, thm := some ``pow5multValue_proven },
  { id := "dtoa-lshift", pyFile := dtoaFile, pyFns := ["lshift"]
    statement := "lshift(b, k) is b * 2**k for a Bigint with 32-bit limbs."
    source := "Comment at dtoa.c:770-772"
    status := .proven, prop := ``LshiftValue, thm := some ``lshiftValue_proven },
  { id := "dtoa-cmp", pyFile := dtoaFile, pyFns := ["cmp"]
    statement := "On normalized Bigints, cmp is negative, zero or positive exactly as a is below, equal to or above b."
    source := "Comment at dtoa.c:818-819"
    status := .proven, prop := ``CmpSpec, thm := some ``cmpSpec_proven },
  { id := "dtoa-diff", pyFile := dtoaFile, pyFns := ["diff"]
    statement := "On normalized Bigints, diff(a, b) is |a - b| and its sign is set exactly when a < b."
    source := "Comment at dtoa.c:850-852"
    status := .proven, prop := ``DiffValue, thm := some ``diffValue_proven },
  { id := "dtoa-dshift", pyFile := dtoaFile, pyFns := ["dshift"]
    statement := "dshift(b, p2) is a shift below 32 that, with p2, leaves four leading zero bits in the top limb, modulo 32."
    source := "Comment at dtoa.c:2609-2615"
    status := .proven, prop := ``DshiftSpec, thm := some ``dshiftSpec_proven },
  { id := "dtoa-ulp", pyFile := dtoaFile, pyFns := ["ulp", "sulp"]
    statement := "For a positive float with biased exponent at least 53, ulp is the gap 2**lsb above it, and sulp without scaling agrees."
    source := "Comments at dtoa.c:908-909 and :1207-1211"
    status := .proven, prop := ``UlpSpec, thm := some ``ulpSpec_proven },
  { id := "dtoa-sd2b", pyFile := dtoaFile, pyFns := ["sd2b"]
    statement := "With scale 0, sd2b reads a positive finite float as its mantissa and exponent, for subnormals too."
    source := "Comment at dtoa.c:960-979"
    status := .proven, prop := ``Sd2bSpec, thm := some ``sd2bSpec_proven },
  { id := "dtoa-bigcomp-choice", pyFile := dtoaFile, pyFns := ["bigcomp"]
    statement := "bigcomp returns rv or rv + ulp(rv), and nothing else."
    source := "Comment at dtoa.c:1235-1240"
    status := .proven, prop := ``BigcompChoice, thm := some ``bigcompChoice_proven },
  { id := "dtoa-strtod-no-number", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "With no sign, digit or point at the start, _Py_dg_strtod consumes nothing and returns 0.0."
    source := "dtoa.c:1454-1458"
    status := .proven, prop := ``StrtodNoNumber, thm := some ``strtodNoNumber_proven },
  { id := "dtoa-strtod-sign", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "The sign only negates the result, at every magnitude, so a negative parse is the negation of the positive one with the same errno."
    source := "dtoa.c:2078, :2091, :2099"
    status := .proven, prop := ``StrtodSign, thm := some ``strtodSign_proven },
  { id := "dtoa-strtod-fast-path", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "For a significand below 10**15 and an exponent up to 22 in size, the fast path gives the correctly rounded value of n * 10**e."
    source := "Comment at dtoa.c:105-111 (Clinger's fast path)"
    status := .proven, prop := ``StrtodFastPathExact, thm := some ``strtodFastPathExact_proven },
  { id := "dtoa-special-values", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "_Py_dg_dtoa returns Infinity, NaN and 0 for infinities, NaNs and zeros, with the input's sign, and decpt 9999 or 1."
    source := "Comment at dtoa.c:2204-2205; dtoa.c:2260-2272"
    status := .proven, prop := ``DtoaSpecial, thm := some ``dtoaSpecial_proven },
  { id := "float-hash-numeric-tower", pyFile := floatFile, pyFns := ["float_hash"]
    statement := "For a finite float with value m / n, hash(x) is m * n^-1 modulo 2**61 - 1, with the sign of x."
    source := "Doc/builtins/stdtypes.rst, hashing of numeric types"
    status := .proven, prop := ``FloatHashNumericTower, thm := some ``floatHashNumericTower_proven
    notes := "Corollary of float-hash-exact." },
  { id := "float-hash-exact", pyFile := floatFile, pyFns := ["float_hash"]
    statement := "For every double: a NaN gives no fixed hash (identity), +-inf hash to +-314159, and a finite x of value n/d hashes to r or -r (sign of x), where r < 2**61 - 1 is the unique residue with r * d == |n| mod 2**61 - 1, except that -1 becomes -2."
    source := "Doc/builtins/stdtypes.rst, hashing of numeric types; float_hash floatobject.c:535-539 -> _Py_HashDouble, Python/pyhash.c:87-130"
    status := .proven, prop := ``FloatHashExact, thm := some ``floatHashExact_proven
    notes := "Spec from x.toRat's num/den only, independent of the frexp loop (proved by a loop invariant on hashLoop). Wrong functions rejected on 3.15.2: constant 0 (hash(1.5) == 1152921504606846977), hash(int(x)) (hash(0.5) == 1152921504606846976), no -1 -> -2 (hash(-1.0) == -2), |hash| (hash(-1.5) == -1152921504606846977). Checked against a Fraction spec on 200000 doubles per seed: 0 mismatches." },
  { id := "float-hex-exact", pyFile := floatFile, pyFns := ["float_hex_impl"]
    statement := "For every double, x.hex() is 'nan', '[-]inf', '[-]0x0.0p+0' for zeros, and otherwise '[-]0x' + d + '.' + the 13 hex digits of the 52 fraction bits + 'p' + signed exponent, with d = '1' and exponent bexp - 1023 for normals and d = '0' and -1022 for subnormals."
    source := "float.hex docs; floatobject.c:1154-1205"
    status := .proven, prop := ``FloatHexExact, thm := some ``floatHexExact_proven
    notes := "Spec read off the bit fields, independent of the frexp/ldexp digit loop. Wrong functions rejected on 3.15.2: C %a ((1.0).hex() == '0x1.0000000000000p+0', not '0x1p+0'), normalising subnormals ((5e-324).hex() == '0x0.0000000000001p-1022'), dropping the zero's sign ((-0.0).hex() == '-0x0.0p+0'), wrong digits ((0.1).hex() == '0x1.999999999999ap-4'). Checked against the spec on 200000 doubles per seed: 0 mismatches." },
  { id := "float-hex-roundtrip", pyFile := floatFile, pyFns := ["float_hex_impl", "float_fromhex_impl"]
    statement := "float.fromhex(x.hex()) == x for every finite x."
    source := "float.hex docs"
    status := .open, prop := ``HexRoundTrip
    notes := "Needs the digits of hexDigits and the exact no-rounding path of hexValue related to mant. Difftested." },
  { id := "float-repr-roundtrip", pyFile := floatFile
    pyFns := ["float_repr", "float_from_string_inner", "PyFloat_FromString"]
    statement := "float(repr(x)) == x for every finite x, with the sign of a zero."
    source := "Doc/tutorial/floatingpoint.rst"
    status := .proven, prop := ``ReprRoundTrip, thm := some ``reprRoundTrip_proven
    notes := "From float-repr-finite (the text is a numeral with the value of the digits, repr_numeral) and float-from-string-numeral. The digits round to |x| by dtoa-shortest-roundtrip. Wrong functions that fail: a repr with 16 digits (0.1 + 0.2), a repr that drops the sign of -0.0, a float() that truncates instead of rounding (0.3). Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 80000 cases over 2 seeds, 0 mismatches." },
  { id := "float-repr-finite", pyFile := floatFile, pyFns := ["float_repr"]
    statement := "For every finite nonzero x, repr(x) is '-' for a negative x and then the shortest digits that read back as x (the closest to x of those, no leading zero) laid out with the point after digit k: positional for -4 < k <= 16, with '0.' and zeros before the digits for k <= 0 and with zeros and '.0' after them when k is at least their number; otherwise first digit, point and the rest if any, 'e', and k - 1 with a sign and at least two digits."
    source := "Doc/whatsnew/3.1.rst (shortest repr); floatobject.c:338-354; pystrtod.c:1109-1128 (the form), :1167-1222 (the text)"
    status := .proven, prop := ``ReprFinite, thm := some ``reprFinite_proven
    notes := "float_repr's whole body with float-repr-special (NaN, infinities, zeros). ffs_r unfolds format_float_short for 'r' with Py_DTSF_ADD_DOT_0; the digits are dtoa-shortest-roundtrip, which leaves one choice (dtoa-output-determined). Wrong functions that fail: one that stays positional for k = 17 (repr(1e16) is '1e+16'), no '.0' (repr(1.0)), an exponent of one digit (repr(1e-05)), '1.e+16' with the point kept, 17 digits always (repr(0.1)). Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 80000 cases over 2 seeds, 0 mismatches." },
  { id := "strtod-correctly-rounded", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod", "bigcomp", "sulp"]
    statement := "For every digit string the parser of _Py_dg_strtod accepts, of any length, the magnitude returned is the double nearest its exact value, ties to even, with subnormals, zero below 2**-1075 and infinity from 2**1024 - 2**970; the correction loop ends (at most 5 passes); and errno is set to ERANGE exactly when the value the loop sees (all digits up to 40 significant ones, otherwise the first 18) is past 2**1024 - 2**970."
    source := "Doc/whatsnew/2.7.rst:192 (string-to-float conversions are correctly rounded); dtoa.c:1387-2110"
    status := .proven, prop := ``StrtodCorrectlyRounded, thm := some ``strtodCorrectlyRounded_proven
    notes := "Strengthened: the open version did not mention errno. Every exit of dtoa.c:1524-2075 is proven: no digits, the fast path (fast_ok), the initial approximation within the error the loop needs (init_ok, StrtodInit.lean), each pass (StrtodExit/StrtodLoop.lean: exact, below half an ulp, drop_down at a power of two, the half-way case with parity and bc.scale, the ratio-based adjustment with its overflow and subnormal branches), termination (loop_ok), bigcomp on the digits after the 18th (bigcomp_ok), ovfl, undfl and the final unscaling (finish_ok). A run out of fuel is none and would fail the statement. Model fix on the way: the zero test in bigcompLoop is b->wds == 1 (dtoa.c:1367). errno: the loop sees 18 digits of a long input (dtoa.c:1698-1726), so the 309 digits of 2**1024 - 2**970 give inf with no ERANGE, and pickle.loads(b'F<those digits>\\n.') returns inf where b'F1.7976931348623158079373e308\\n.' raises OverflowError. Wrong functions that fail: round half up (1 + 2**-53 written out must give 1.0), truncating to 18 digits without bigcomp (the same number with a 1 after its last digit must give 1 + 2**-52), flushing subnormals to zero (5e-324), ERANGE on every infinite result, a loop that gives up. Smoke test on 3.15.2: 120000 strings over 2 seeds, value and errno, 0 mismatches." },
  { id := "strtod-numeral", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "On every decimal numeral (optional sign, digits with an optional point, optional exponent) at any place in a string, not continued by what follows, with at most MAX_DIGITS = 10**9 digits after its leading zeros and at most as many after its point, _Py_dg_strtod returns, negated for '-' (so '-0' is -0.0), the double nearest the exact value, ties to even, if the exponent is below 10**9 in absolute value; for a larger exponent, which is clipped to 1100000000, a zero if it is negative or every digit is 0 and an infinity otherwise, which is still the nearest double when both digit counts are 400 below MAX_DIGITS. *se is just past the numeral. ERANGE is set only when the value read is past 2**1024 - 2**970, and always for such a numeral of at most 40 digits after its leading zeros."
    source := "dtoa.c:200-207 (the bound and its reason), :1404-1522 (the grammar; the bound :1462, the clipping :1503-1508), :2077-2110"
    status := .proven, prop := ``StrtodNumeral, thm := some ``strtodNumeral_proven
    notes := "No input is assumed away: the two digit bounds are the test of dtoa.c:1462 itself, and past them strtod-rejects applies; strtod-every-input puts both together for every string. The value is read off the text (Numeral.readMag), so the parser is pinned as well: leading zeros, the skipped point, the exponent and its sign, nd and nd0 (parse_text). The clipped case differs from the exact value only for strings of about a billion digits: strtod-clip-harmless. Wrong functions that fail: one that counts leading zeros at :1462 ('0'*(10**9+1) + '1' is 1.0), one that clips from MAX_ABS_EXP only and so returns 1.0 for '.' + '0'*(10**9-1) + '1e1000000000' (C returns inf), one that returns inf for '0e1000000000', one that ignores the exponent sign (1e-5), stops at the point (1.5), takes 'e' as consumed in '1e+' (*se must be 1), drops the sign of a zero. Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 120000 strings over 2 seeds, 0 mismatches (through float()), and on strings of 10**9 digits: '0'*(10**9+1) + '1' is 1.0, '1'*10**9 + 'e1000000000' inf, '1' + '0'*(10**9-1) + 'e-1000000000' 0.0, the same with e-999999999 1.0, '1'*(10**9+1) and '.' + '0'*(10**9+1) are rejected." },
  { id := "strtod-clip-harmless", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "The same for every numeral of at most MAX_DIGITS digits: clipping the exponent to MAX_ABS_EXP cannot affect the value of the output."
    source := "Comment at dtoa.c:200-204"
    status := .refuted, prop := ``StrtodClipHarmless, thm := some ``strtodClipHarmless_refuted
    bug := some "binary64-strtod-exponent-clip"
    notes := "bugs/binary64-strtod-exponent-clip.yaml: '.' + '0' * (10**9 - 1) + '1e1000000000' is 1 and gives inf. Of no practical weight (a 1 GB string); it is why strtod-numeral states a zero or an infinity from an exponent of 10**9 on. That entry gives the value returned for every such numeral." },
  { id := "strtod-rejects", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "_Py_dg_strtod returns 0.0 with *se at the start and errno untouched when, after an optional sign, there is neither a digit nor a point followed by a digit, and for a numeral with more than MAX_DIGITS digits after its leading zeros or after its point."
    source := "dtoa.c:1454-1458, :1462-1466, :2081-2083"
    status := .proven, prop := ``StrtodRejects, thm := some ``strtodRejects_proven
    notes := "The strings strtod-numeral does not cover; strtod-every-input proves that the two together are every string. Wrong functions that fail: *se past the sign for '+', '.' read as 0.0 with *se = 1, and no length check ('.' + '0'*(10**9+1))." },
  { id := "strtod-every-input", pyFile := dtoaFile, pyFns := ["_Py_dg_strtod"]
    statement := "For every string at every place in a buffer: either it starts with a decimal numeral, taken as long as possible, and _Py_dg_strtod returns the value of strtod-numeral, with *se past it and ERANGE exactly when Numeral.errnoVal is past 2**1024 - 2**970, when the digits pass the test of dtoa.c:1462, and 0.0 with *se at the start and no ERANGE when they do not; or no numeral starts there, and it returns that same 0.0 and start."
    source := "dtoa.c:1387-2110 (:1454-1466 the two rejections, :1520-1522 *se, :1528-1536 and :1698-1726 the digits errno depends on)"
    status := .proven, prop := ``StrtodEveryInput, thm := some ``strtodEveryInput_proven
    notes := "The whole function without a hypothesis, errno included: decomp splits any string, strtod-numeral and strtod-rejects give the value, strtod_errno gives errno. Numeral.errnoVal is read off the text: the clipped value itself when at most 40 digits remain between the leading and the trailing zeros (dtoa.c:1528-1536), otherwise that of the first 18 digits in their place (dtoa.c:1698-1726). Wrong functions that fail on errno (after review of 2d091ae4, which found it open past 40 digits): er && digits <= 40 ('1' + '0'*400 must set it), the whole value past 40 digits (2**1024 - 2**970 + 1 in its 309 digits is inf without ERANGE), 40 counted before the trailing zeros are cut ('1797693134862315808' + '0'*290 must set it), er for every infinity. Smoke test of errno on 3.15.2, pickle.loads(b'F' + s + b'\\n.') raising OverflowError (pystrtod.c:321) against a separate Fraction implementation of errnoVal: 120000 numerals around the threshold over 3 seeds, 0 mismatches, 38034 of them with ERANGE and more than 40 digits. Wrong functions that fail: always 0.0 and the start (on '1'), a parser that takes a prefix numeral ('1' of '1e5'), one that reads '.' or '+' as a zero, one that counts leading zeros at :1462 ('0'*(10**9+1) + '1')." },
  { id := "float-from-string-numeral", pyFile := floatFile
    pyFns := ["float_from_string_inner", "PyFloat_FromString"]
    statement := "float() of a byte string: a decimal numeral with whitespace around it, with at most MAX_DIGITS = 10**9 digits after its leading zeros and at most as many after its point, gives with its sign the double nearest its exact value, ties to even (infinity or a zero past the range, no exception), except that an exponent of 10**9 or more in absolute value gives a zero if it is negative or every digit is 0 and an infinity otherwise, even if about a billion digits would make up for it; past either bound it is ValueError; any other string without an underscore that is not a signed inf, infinity or nan in whitespace is ValueError; a string whose underscores all stand between two digits converts as the string without them, and any other with an underscore is ValueError; a NUL anywhere is ValueError."
    source := "Doc/builtins/functions.rst:815-837, float (the grammar); PEP 515; floatobject.c:140-227; pystrtod.c:344-402; dtoa.c:1462, :1503-1508 (the digit bounds, the exponent clipping)"
    status := .proven, prop := ``FromStringNumeral, thm := some ``fromStringNumeral_proven
    notes := "Together with float-from-string-infnan (the values of the words) this is every byte string; float-from-string-str does the same for every str, and float-from-string-dispatch for every object with the text of the errors. The clipped exponents are the ones of strtod-clip-harmless; the second part of the statement says that outside them the value is the exact one correctly rounded. Wrong functions that fail: one that raises for every numeral or returns 0.0, one that counts leading zeros as digits (b'0'*(10**9+1) + b'1' is 1.0), one that accepts a prefix ('1x', '1 2'), OverflowError on '1e400', one that removes every underscore ('1__0', '1_.5'), one that stops at a NUL (b'1\\0'). Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 120000 strings over 2 seeds, 0 mismatches; strings of 10**9 digits as in strtod-numeral." },
  { id := "float-from-string-str", pyFile := floatFile, pyFns := ["PyFloat_FromString"]
    statement := "float() of every str: if each character is below 127, a Unicode space or a Unicode decimal digit, the result is that of the bytes with the spaces replaced by ' ' and the digits by the ASCII ones of the same value (so float('1.5') is float(b'1.5'), and float('\\u0661\\uff15') is 15.0); if any character is something else (or is DEL), ValueError; a NUL anywhere is ValueError. The decimal digits are the ten from each of the zeros in ndZeros on, with values 0 to 9, and nothing else."
    source := "Doc/builtins/functions.rst:815-834 (digit: a Unicode decimal digit, Nd); floatobject.c:188-196; unicodeobject.c:9514-9558"
    status := .proven, prop := ``FromStringStr, thm := some ``fromStringStr_proven
    notes := "With float-from-string-numeral and float-from-string-infnan this gives float(s) for every str. An unmappable character turns into '?' and cuts the rest off (unicodeobject.c:9546-9551), and no float contains a '?'. Wrong functions that fail: ValueError for every str, or for float('1.5') or float('1_0'); a map that keeps the last digit off by one; one that drops the character instead of failing (float('1\u00e9') would be 1.0); one that cuts at it without the '?' (float('1\u00e92')). Smoke test of the exact statement on 3.15.2: asciiOf against unicodedata and str.isspace and float('1' + c) for all 1114112 code points, 0 mismatches; 120000 strings over 2 seeds with digits of every script, Unicode spaces, underscores, NULs and unmappable characters, against a separate Fraction implementation, 0 mismatches." },
  { id := "float-double-round", pyFile := floatFile, pyFns := ["double_round"]
    statement := "For every finite x and -308 <= n <= 323, double_round(x, n) is the double nearest M * 10**-n, ties to even, with the sign of x, where M is the integer nearest |x| * 10**n, ties to even; if M * 10**-n >= 2**1024 - 2**970 it raises OverflowError('rounded value too large to represent')."
    source := "Doc/builtins/functions.rst:1813-1826, round; floatobject.c:905-956"
    status := .proven, prop := ``DoubleRoundCorrect, thm := some ``doubleRoundCorrect_proven
    notes := "dtoa-fixed-correct gives the digits, the text '[-]0<digits>e<decpt - len>' is a numeral with their value, strtod-numeral reads it. The error test needs errno exactly: a rounded value past the threshold has n <= -293, so at most 17 digits, and is never the threshold itself (5 does not divide it), so ERANGE is set. Wrong functions that fail: rounding x * 10**n in floating point (round(2.675, 2) is 2.67), half away from zero (round(0.5, 0) is 0.0), losing the sign (round(-0.4, 0) is -0.0), returning inf for round(1.7e308, -308). Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 80000 cases over 2 seeds, 0 mismatches." },
  { id := "float-round-digits", pyFile := floatFile, pyFns := ["float___round___impl", "double_round"]
    statement := "round(x, n) for every double and int n: x for a NaN, an infinity or n > 323, a zero with the sign of x for finite x and n < -308, and between them the correctly rounded value of float-double-round, with its OverflowError."
    source := "Doc/builtins/functions.rst:1813-1826, round; floatobject.c:1041-1065"
    status := .proven, prop := ``FloatRoundDigits, thm := some ``floatRoundDigits_proven
    notes := "The ndigits half of float___round___impl; round(x) with no ndigits is float-round-half-even. Wrong functions that fail: double_round called for every n (n = 400), returning 0.0 for a negative x and n < -308, no rounding at all. Smoke test of the exact statement on 3.15.2, against a separate Fraction implementation: 80000 cases over 2 seeds, 0 mismatches." },
  { id := "dtoa-fixed-correct", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 3, for every finite x of either sign and the ndigits double_round passes (-308..323), the call returns sign(x) and ASCII digits that read M * 10**-ndigits, with M the integer nearest |x| * 10**ndigits, ties to even; for x != 0 the last digit is not 0, an empty result (exactly when M = 0) has decpt = -ndigits, and a nonempty one starts with a digit 1-9, so 10**(decpt-1) <= value < 10**decpt: the digits are those of M with its trailing zeros cut and decpt places the point (a zero x returns '0', decpt 1)."
    source := "Comment at dtoa.c:2216-2219 (trailing zeros suppressed) and :2201-2203; round(x, n) docs (round half to even)"
    status := .proven, prop := ``DtoaFixedCorrect, thm := some ``dtoaFixedCorrect_proven
    notes := "Leading digit and decpt (after review 62079fb8, which found that pinning only digitsValue let a body prepend '0' and raise decpt by one, and left the decpt of an empty result free): the statement now adds LeadDecpt (DtoaLead.lean): an empty result has decpt = -ndigits after the clamp of dtoa.c:2385-2388 (k = -1 - ndigits at the no_digits label, :2648-2649, reached from the ilim == 0 tests of the quick path :2444-2452 and the small-integer branch :2504-2509 and the fcvt exit :2645-2650, then *decpt = k + 1 at :2798), and a nonempty one starts with a digit other than 0, 10**(decpt-1) <= value < 10**decpt. Proof (DtoaLead.lean, mode3_lead, beside the value proof dtoaMode3Value_proven in DtoaSig.lean): LeadR c r for every path, c the clamped ndigits: the quick path (quick3_lead: tail_val for the value, quickDigits_shape, and sig_of, which handles a k one off when the float test u < 1 of :2434 disagrees with the exact ratio: the rounding is then a power of ten), the small-integer loop (smallIntDigits_shape, k exact there since k_check needs k < 0 or k > 22) and the bignum path (dtoaBig3_struct: the fcvt exits give '' with k = -1 - ndigits or '1'; otherwise fixedDigits_shape at (k, ilim0), where X = b/S >= 1 whenever the k_check of :2631-2642 did not fire, or at (k - 1, ilim1) after it, and 10**(k-1) <= x always), each in shape at an exact decimal exponent kk with ilim = c + kk + 1 >= 1, so the half-even M is at least 10**(ilim-1) (m_lower) and sig_fin gives the bounds; lead_out moves them to the DtoaOut and head_of_lower rules out a leading '0'. Wrong functions that now fail: prepending '0' with decpt + 1 (0.05, ndigits 3: '05' decpt 0 has head '0'; 1234.0, ndigits -2: '012' decpt 5), and an empty result with any decpt other than -ndigits (0.04, ndigits 1 must give decpt -1; 1e300 with ndigits -400 decpt 400). With the value, no trailing 0 and a nonzero leading digit, the string is exactly the decimal digits of M with its trailing zeros cut. dtoa-fixed-correct is the instance -308 <= ndigits <= 323 of dtoa-mode3-all-ndigits (dtoaFixedCorrect_proven), where the clamp does nothing; the value part below is DtoaFixedValue. Smoke test of the exact statement on the real 3.15.2 C code: _Py_dg_dtoa is not exported dynamically, so a 25-line C program linked against the pod's static libpython3.15.a (python3-config --embed, after Py_Initialize) calls it directly; 180000 random (x, mode, ndigits) over 3 seeds, modes 3, 5, 7 and 9, x of either sign including subnormals, ndigits in -330..330, -8..20 and the clamp edges (+-(INT_MAX - 1024), +-1 beyond, INT_MAX, INT_MIN), plus 0.05/3, 1234.0/-2, 1234.5/-2, 0.04/1, 0.0004/2, 5e-324/5, 1e300/-400, 0.96/1, 0.5/0, 9.5/0, 1234.5/-4: every empty result has decpt = -clamp(ndigits) and every nonempty one starts with 1-9 with 10**(decpt-1) <= value < 10**decpt and no trailing 0, and modes 3 and 7 read the exact half-even rounding, 0 mismatches (0.05, ndigits 3 gives '5', decpt -1; 1234.0, ndigits -2 gives '12', decpt 4; 0.04, ndigits 1 gives '', decpt -1). Extended after review (coverage/review/notes-dtoa-kernel-2026-12-24.md: the hypothesis x.sign = false was not in the English statement): the statement now covers negative x. dtoa.c:2251-2258 sets *sign and clears the sign bit before anything else, so dtoaFixedCorrect_of_quick runs on x.abs (abs_facts) and every path returns sign = x.sign. Every path of mode 3. DtoaFixed.lean: the zero result, the small-integer loop (dtoa.c:2501-2541, smallIntDigits_val: every dval operation exact, the rest compared as 2 * u vs ds with the parity of L), the bignum path (dtoa.c:2543-2787, dtoaBig3_val: b / S = x / 10 ** k (scales_val), the k_check fix-up, the no-digit and single '1' cases at :2645-2663 (fcvt_neg, fcvt_zero: a tie rounds to the even 0), the digit loop fixedDigits_val: quorem gives each digit exactly, cmp(2b, S) with the last digit's parity is half to even, roundoff carries through nines (bumpUp_val)) and termination (k never too small, k <= 308, ilim <= 632 < 1300), assembled as dtoaFixedValue_of_quick : DtoaQuickRounds -> DtoaFixedValue. DtoaQuickRound.lean proves DtoaQuickRounds, the floating-point quick path (dtoa.c:2401-2497, taken for 0 <= ilim <= 14): a rounding is off by at most 2**-53 relative for a normal or 2**-1074-grid result (rnd_rel); the tens/bigtens scaling (dtoa.c:2410-2433) leaves u within (1 + 2**-53 + 2**-105) ** (2 * ieps - 3) of x / 10**k, each bigtens[i] rounded once and its product again (qs_neg_iv, qs_pos_iv; the k > 0 case uses x / 10**k >= 10**-300, k_low); the k_check u *= 10 adds one rounding and one ieps; eps = (ieps * u + 7) * 2**-52 (exact word0 shift, sw52), times tens[ilim-1], rounded, covers that error times 10**(ilim-1) plus 10/9 * 2**-53 for the u *= 10 of the digit loop (each u - L exact) plus 2**-53 for rounding 0.5 +- eps (key_bound, qd_val), so u > 0.5 + eps and u < 0.5 - eps each decide the half-even rounding and a tie fails both and falls back to the bignum path; ilim == 0 compares u - 5 with +-eps (tail_val). Wrong functions that fail the statement: dropping the sign (-2.5 would return sign 0), round half up (2.5, ndigits 0 gives 3, odd at a tie), truncation (0.96, ndigits 1 gives 0.9), a missing carry in roundoff (0.96 gives '9' with the same decpt, or ':'), exact digits without rounding (not a multiple of 10**-ndigits), and running out of fuel (none). Smoke test on 3.15.2: '%.*f' % (n, x) and round(x, n) against exact Fraction half-even rounding, 179973 cases over 3 seeds with exact ties (0.125, 2.5, 1e22, k/2**j), no mismatch; and 56956 cases with ilim = ndigits + k + 1 in [0, 14] (the quick path), no mismatch. The no-trailing-zero conjunct (added after review b0aa9811, HOLLOW: no entry pinned the strips of dtoa.c:2484-2485, :2533-2535 and :2785-2786) is proved on the reversed buffer the model keeps, whose head is the last digit (HeadOK, DtoaFixed.lean): the quick loop of :2474-2490 ends only in bump_up or the strip (quickDigits_head, dtoaQuick_head, structural); the small-integer loop's exact exit (:2514-2516) follows a nonzero digit because a digit 0 leaves the integer u = U > 0 as it was, and its i == ilim exit bumps or strips (smallInt_head); the bignum loop's exit on b = 0 (:2758-2759) follows a nonzero digit because quorem returns 0 only with b untouched (quorem_q0, dtoa.c:1164, :1182-1183) and multadd keeps b nonzero (multadd10_isZero), and its round-off bumps or strips (fixedDigits_head, bumpUp_head, strip_head); the fcvt exits give '' or '1'. dtoaBig3_val and bigPath3_val return HeadOK when b > 0, the quick path dtoaQuick_head; zero is excluded because dtoa.c:2269-2271 returns '0'. With the value pinned, no trailing 0 makes the string unique, and empty iff M = 0 (the no_digits exits :2648-2650, :2449-2450, :2506-2507). A body without the three strips fails it: mode 2 on 1001.0 with ndigits 2 would return '10' (quick path), mode 3 on 1001.0 with ndigits -1 '100' (small-integer loop) and on 1.5 with ndigits 3 '1500' (quick path); the model (#eval) returns '1' (decpt 4), '1' (decpt 4) and '15' (decpt 1). Smoke test of the conjunct on 3.15.2 (the digits themselves are not observable: format_float_short re-pads zeros): the string the statement pins, the half-even M with its trailing zeros cut, is what '%.{p}e' (mode 2, n = p + 1) and '%.{q}f' (mode 3) print once the formatter's padding zeros are removed, and repr's digits so cut still read back as x (mode 0), 60000 cases of either sign over 3 seeds, 0 mismatches." },
  { id := "dtoa-mode3-all-ndigits", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 3 ('%.{p}f', round(x, n)), for every finite x of either sign and every C int ndigits, the call returns sign(x) and ASCII digits that read M * 10**-ndigits, with M the integer nearest |x| * 10**ndigits, ties to even; for x != 0 the last digit is not 0, an empty result (exactly when M = 0) has decpt = -ndigits after the clamp to +-(INT_MAX - 1024) (so INT_MAX - 1024 for ndigits below -(INT_MAX - 1024)), and a nonempty one starts with a digit 1-9, so 10**(decpt-1) <= value < 10**decpt."
    source := "Comment at dtoa.c:2216-2219: through ndigits past the decimal point, trailing zeros suppressed; dtoa.c:2380-2393"
    status := .proven, prop := ``DtoaMode3AllNdigits, thm := some ``dtoaMode3AllNdigits_proven
    notes := "Leading digit and decpt (after review 62079fb8, which found that pinning only digitsValue let a body prepend '0' and raise decpt by one, and left the decpt of an empty result free): the statement now adds LeadDecpt (DtoaLead.lean): an empty result has decpt = -ndigits after the clamp of dtoa.c:2385-2388 (k = -1 - ndigits at the no_digits label, :2648-2649, reached from the ilim == 0 tests of the quick path :2444-2452 and the small-integer branch :2504-2509 and the fcvt exit :2645-2650, then *decpt = k + 1 at :2798), and a nonempty one starts with a digit other than 0, 10**(decpt-1) <= value < 10**decpt. Proof (DtoaLead.lean, mode3_lead, beside the value proof dtoaMode3Value_proven in DtoaSig.lean): LeadR c r for every path, c the clamped ndigits: the quick path (quick3_lead: tail_val for the value, quickDigits_shape, and sig_of, which handles a k one off when the float test u < 1 of :2434 disagrees with the exact ratio: the rounding is then a power of ten), the small-integer loop (smallIntDigits_shape, k exact there since k_check needs k < 0 or k > 22) and the bignum path (dtoaBig3_struct: the fcvt exits give '' with k = -1 - ndigits or '1'; otherwise fixedDigits_shape at (k, ilim0), where X = b/S >= 1 whenever the k_check of :2631-2642 did not fire, or at (k - 1, ilim1) after it, and 10**(k-1) <= x always), each in shape at an exact decimal exponent kk with ilim = c + kk + 1 >= 1, so the half-even M is at least 10**(ilim-1) (m_lower) and sig_fin gives the bounds; lead_out moves them to the DtoaOut and head_of_lower rules out a leading '0'. Wrong functions that now fail: prepending '0' with decpt + 1 (0.05, ndigits 3: '05' decpt 0 has head '0'; 1234.0, ndigits -2: '012' decpt 5), and an empty result with any decpt other than -ndigits (0.04, ndigits 1 must give decpt -1; 1e300 with ndigits -400 decpt 400). With the value, no trailing 0 and a nonzero leading digit, the string is exactly the decimal digits of M with its trailing zeros cut. Smoke test of the exact statement on the real 3.15.2 C code: _Py_dg_dtoa is not exported dynamically, so a 25-line C program linked against the pod's static libpython3.15.a (python3-config --embed, after Py_Initialize) calls it directly; 180000 random (x, mode, ndigits) over 3 seeds, modes 3, 5, 7 and 9, x of either sign including subnormals, ndigits in -330..330, -8..20 and the clamp edges (+-(INT_MAX - 1024), +-1 beyond, INT_MAX, INT_MIN), plus 0.05/3, 1234.0/-2, 1234.5/-2, 0.04/1, 0.0004/2, 5e-324/5, 1e300/-400, 0.96/1, 0.5/0, 9.5/0, 1234.5/-4: every empty result has decpt = -clamp(ndigits) and every nonempty one starts with 1-9 with 10**(decpt-1) <= value < 10**decpt and no trailing 0, and modes 3 and 7 read the exact half-even rounding, 0 mismatches (0.05, ndigits 3 gives '5', decpt -1; 1234.0, ndigits -2 gives '12', decpt 4; 0.04, ndigits 1 gives '', decpt -1). Closes the ndigits that dtoa-fixed-correct (-308..323, what double_round passes) and dtoa-fixed-keeps-integer-part (|x| >= 1, ndigits >= 0) leave out: |x| < 1 with ndigits > 323 ('%.400f' % 0.1, reachable through '%' and format up to INT_MAX - 1024) and ndigits < -308 (C callers only). Value proof (DtoaSig.lean, dtoaMode3Value_proven, combined with mode3_lead in dtoaMode3AllNdigits_proven), on x.abs (dtoa.c:2251-2258): the clamp of dtoa.c:2385-2388 makes c = clampNdigits ndigits and ilim = c + k + 1 (mode3NoWrap); every path rounds at c: the quick path (dtoa.c:2401-2497, DtoaQuickRounds, now stated without a range for ndigits since its proof never used one; with |x| < 1 and c > 323 it is reached only for subnormals), the small-integer loop and the bignum path through bigPath3_val when ilim <= 1300 (its hypothesis is now that bound, the fuel of the digit loop, instead of -308 <= ndigits <= 323), and through bigPathF (fixedDigits_gen: the loop stops once b = 0) when ilim > 1300. Then from c back to ndigits (fin): inside the clamp c = ndigits; above it both roundings are exact (int_of_large, c >= 1074); below its negative |x| * 10**c and |x| * 10**ndigits are both below 1/2 (tiny_scale: |x| < 10**(k+1) <= 10**309), so M = 0 for both. For ndigits <= -309 the digits are empty: the fcvt no_digits of dtoa.c:2645-2650 (k = -1 - ndigits, so decpt = -clampNdigits(ndigits), now pinned), the ilim == 0 test of the quick path (:2444-2452) or of the small-integer branch (:2504-2509). Wrong functions that fail: round half up (2.5, ndigits 0 gives 3); truncation ('%.400f' % 0.1 cut at a digit that should round up: 0.1 = 0.1000000000000000055511151231257827..., so ndigits 20 must end in ...0000555 rounded, not truncated); the 3.14.7 wrap of ndigits + k + 1 (no digits for ndigits near INT_MAX); returning '1' at decpt -ndigits + 1 for ndigits <= -309 (the value would be 10**-ndigits, not the rounding 0); a digit loop that stops at a fixed 1300 digits for ndigits > 1300 (no: b reaches 0 first, the exact expansion has at most 1074 + 17 digits); dropping the sign; a dtoa that runs out of fuel (none). Smoke test on 3.15.2: '%.*f' % (p, x) and format(x, '.{p}f') for |x| < 1 (subnormals, powers of two, random) of either sign and p in 324..1200, against exact Fraction half-even rounding, 60000 strings over 3 seeds, 0 mismatches. ndigits <= -309 and ndigits beyond INT_MAX - 1024 are reachable only from C ('%' rejects a negative precision; pystrtod.c:1246-1251 refuses the large ones), so they rest on the proof. The no-trailing-zero conjunct (added after review b0aa9811, HOLLOW: no entry pinned the strips of dtoa.c:2484-2485, :2533-2535 and :2785-2786) is proved on the reversed buffer the model keeps, whose head is the last digit (HeadOK, DtoaFixed.lean): the quick loop of :2474-2490 ends only in bump_up or the strip (quickDigits_head, dtoaQuick_head, structural); the small-integer loop's exact exit (:2514-2516) follows a nonzero digit because a digit 0 leaves the integer u = U > 0 as it was, and its i == ilim exit bumps or strips (smallInt_head); the bignum loop's exit on b = 0 (:2758-2759) follows a nonzero digit because quorem returns 0 only with b untouched (quorem_q0, dtoa.c:1164, :1182-1183) and multadd keeps b nonzero (multadd10_isZero), and its round-off bumps or strips (fixedDigits_head, bumpUp_head, strip_head); the fcvt exits give '' or '1'. mode3_core threads HeadOK from bigPath3_val, bigPathF and dtoaQuick_head through fin (the clamp changes the rounding position, not the returned string). A body without the three strips fails it: mode 2 on 1001.0 with ndigits 2 would return '10' (quick path), mode 3 on 1001.0 with ndigits -1 '100' (small-integer loop) and on 1.5 with ndigits 3 '1500' (quick path); the model (#eval) returns '1' (decpt 4), '1' (decpt 4) and '15' (decpt 1). Smoke test of the conjunct on 3.15.2 (the digits themselves are not observable: format_float_short re-pads zeros): the string the statement pins, the half-even M with its trailing zeros cut, is what '%.{p}e' (mode 2, n = p + 1) and '%.{q}f' (mode 3) print once the formatter's padding zeros are removed, and repr's digits so cut still read back as x (mode 0), 60000 cases of either sign over 3 seeds, 0 mismatches." },
  { id := "dtoa-mode-normalization", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "A mode outside 0-9, negative or above 9, behaves exactly as mode 0, for every double and every ndigits."
    source := "Comment at dtoa.c:2229 (Values of mode other than 0-9 are treated as mode 0); dtoa.c:2350-2351"
    status := .proven, prop := ``DtoaModeOutside, thm := some ``dtoaModeOutside_proven
    notes := "dtoa_mode_outside (DtoaProps.lean) unfolds the normalization dtoaMode (dtoa.c:2350-2357): mode < 0 || mode > 9 becomes 0 with try_quick = 1, so the call is the mode 0 call. The model takes the C int mode as an Int (after review 4861af7b; it was a Nat, which left negative modes out). dtoa-shortest-roundtrip states the result of these modes directly, at every ndigits. The debugging modes 6 and 7 are dtoa-mode6-correct and dtoa-mode7-all-ndigits; mode 8 (mode 4 without the quick path) is dtoa-mode8-leftright, next to mode 4 (dtoa-mode4-leftright); modes 5 and 9 are dtoa-mode5-leftright and dtoa-mode9-leftright. Wrong functions that fail: treating mode 10 as mode 2 (10 - 8) or as mode 6 (10 - 4); clamping it to 9; dropping the mode < 0 test (mode -1 would match no case of the switch and keep the caller's ndigits); clamping a negative mode to 1 (1e23 would give 9999999999999999)." },
  { id := "dtoa-mode6-correct", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In the debugging mode 6 (mode 2 without the floating-point quick path; CPython never calls it), for every finite nonzero x and every ndigits, the call returns what dtoa-mode2-correct says mode 2 returns: sign(x) and 1 to max(1, ndigits) correctly rounded (half-even) ASCII digits with a nonzero first digit and a nonzero last digit."
    source := "Comment at dtoa.c:2226-2227 (6-9: like mode - 4, without the fast floating-point estimate); dtoa.c:2353-2357"
    status := .proven, prop := ``DtoaMode6Correct, thm := some ``dtoaMode6Correct_proven
    notes := "dtoaMode 6 = (2, try_quick = 0) (dtoa.c:2353-2357), so the call skips the quick path of dtoa.c:2401 and goes straight to the small-integer loop or the bignum path. D2.dtoa_eqVq6 unfolds _Py_dg_dtoa to dtoaVq x 2 false (dtoaV with the try_quick test), and mode2_core (DtoaSig.lean), the proof of dtoa-mode2-correct with the quick path behind try_quick, covers both: bigPathF gives the half-even rounding at the exact exponent, and with try_quick false the quick branch is dead. Wrong functions that fail: mode 6 read as mode 0 or 1 (shortest digits: 2/3 with ndigits 3 would give 16 digits, more than 3); mode 6 read as mode 4 (0.1 with ndigits 17 would give '1', whose value is not the 17-digit rounding 0.10000000000000001); truncation (0.96, ndigits 1 would give 9 * 10**-1); round half up (2.5, ndigits 1 would give 3, odd at a tie); dropping the sign; running out of fuel (none). Smoke test: none possible (_Py_dg_dtoa is not exported, no Python API reaches mode 6). The no-trailing-zero conjunct comes with mode2_core (bigPathF returns HeadOK); a body without the strips of :2533-2535 and :2785-2786 fails it (1001.0 with ndigits 2 would give '10')." },
  { id := "dtoa-mode7-all-ndigits", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In the debugging mode 7 (mode 3 without the floating-point quick path; CPython never calls it), for every finite x and every C int ndigits, the call returns what dtoa-mode3-all-ndigits says mode 3 returns: sign(x) and ASCII digits reading M * 10**-ndigits with M the half-even rounding of |x| * 10**ndigits; for x != 0 with no trailing 0, empty with decpt = -ndigits (clamped to +-(INT_MAX - 1024)) exactly when M = 0, else starting with a digit 1-9, so 10**(decpt-1) <= value < 10**decpt."
    source := "Comment at dtoa.c:2226-2227; dtoa.c:2353-2357"
    status := .proven, prop := ``DtoaMode7AllNdigits, thm := some ``dtoaMode7AllNdigits_proven
    notes := "dtoaMode 7 = (3, try_quick = 0) (dtoa.c:2353-2357). D2.dtoa_eqVq7 unfolds _Py_dg_dtoa to dtoaVq x 3 false, and mode3_core (DtoaSig.lean) with mode3_lead (DtoaLead.lean, try_quick false), the proof of dtoa-mode3-all-ndigits with the quick path behind try_quick, covers it (leading digit and decpt as in dtoa-mode3-all-ndigits, without quick3_lead): the small-integer loop and bignum path (bigPath3_val for ilim <= 1300, bigPathF above), then fin from the clamped c back to ndigits. Wrong functions that fail: mode 7 read as mode 1 (shortest digits, not fixed-point: 0.125 with ndigits 2 would give '125', not '12'); round half up; truncation; dropping the sign; running out of fuel; a body without the strips (1001.0 with ndigits -1 would give '100', not '1'); a body that prepends '0' and raises decpt (0.05, ndigits 3: '05' decpt 0, not '5' decpt -1); an empty result with a decpt other than -ndigits. Smoke test of the exact statement on the real 3.15.2 C code: _Py_dg_dtoa is not exported dynamically, so a 25-line C program linked against the pod's static libpython3.15.a (python3-config --embed, after Py_Initialize) calls it directly; 180000 random (x, mode, ndigits) over 3 seeds, modes 3, 5, 7 and 9, x of either sign including subnormals, ndigits in -330..330, -8..20 and the clamp edges (+-(INT_MAX - 1024), +-1 beyond, INT_MAX, INT_MIN), plus 0.05/3, 1234.0/-2, 1234.5/-2, 0.04/1, 0.0004/2, 5e-324/5, 1e300/-400, 0.96/1, 0.5/0, 9.5/0, 1234.5/-4: every empty result has decpt = -clamp(ndigits) and every nonempty one starts with 1-9 with 10**(decpt-1) <= value < 10**decpt and no trailing 0, and modes 3 and 7 read the exact half-even rounding, 0 mismatches (0.05, ndigits 3 gives '5', decpt -1; 1234.0, ndigits -2 gives '12', decpt 4; 0.04, ndigits 1 gives '', decpt -1)." },
  { id := "dtoa-mode2-correct", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 2 ('%e', '%g'), for every finite nonzero x and every ndigits, the call returns sign(x) and 1 to n = max(1, ndigits) ASCII digits that read M * 10**(E + 1 - n), with E the decimal exponent of |x| (10**E <= |x| < 10**(E+1)) and M the integer nearest |x| * 10**(n - 1 - E), ties to even; the first digit is not 0 (10**(decpt-1) <= value < 10**decpt) and the last digit is not 0, so the digits are those of M with its trailing zeros cut."
    source := "Comment at dtoa.c:2213-2215: max(1,ndigits) significant digits, trailing zeros suppressed"
    status := .proven, prop := ``DtoaMode2Correct, thm := some ``dtoaMode2Correct_proven
    notes := "Every path of mode 2 (DtoaSig.lean), on x.abs (dtoa.c:2251-2258 strips the sign), ilim = ilim1 = n (dtoa.c:2368-2375). The quick path (dtoa.c:2401-2497, quick2_sig, for n <= 14): the digit loop returns the half-even rounding at the k it ran with (DQR.tail_val); that k is the exponent of x, or one off when the float test u < 1 at dtoa.c:2434 disagrees with the exact ratio, which leaves x / 10**k within Rq = (1 + 2**-53 + 2**-105)**15 of 1 or 10 (qs_iv, mul_iv), and then both roundings are the same power of ten (sig_of, near_pow, int_pin: 10**14 * Rq * (Rq - 1) < 1/2). The small-integer loop (dtoa.c:2501-2541, smallIntDigits_val with k exact) and the bignum path (dtoa.c:2543-2787, dtoaBigF_val: b / S = x / 10**k, the k_check fix-up of :2631-2642 moves to k - 1 when b < S, so 1 <= b / S < 10) both round at the exact exponent (bigPathF, sig_of1). Each path ends in Shape, and sig_fin gives the nonzero leading digit. Modes 1, 4 and 5 (the leftright paths, which CPython never calls) are modelled since; see dtoa-mode1-shortest, dtoa-mode4-leftright and dtoa-mode5-leftright; in mode 2 the model is dtoa023 by definition (dtoa_eq2). Wrong functions that fail: truncation (0.96, n = 1 gives 9 * 10**-1, not 1); round half up (2.5, n = 1 gives 3, odd at a tie); n + 1 digits ('%.0e' keeping two); an uncorrected k one too large (a leading 0); the constant '0'; dropping the sign; a dtoa that runs out of fuel (none). Smoke test on 3.15.2: through '%.{p}e' with n = p + 1 (pystrtod-e-format-digit-count), 59995 cases over 3 seeds, 0 mismatches. The no-trailing-zero conjunct (added after review b0aa9811, HOLLOW: no entry pinned the strips of dtoa.c:2484-2485, :2533-2535 and :2785-2786) is proved on the reversed buffer the model keeps, whose head is the last digit (HeadOK, DtoaFixed.lean): the quick loop of :2474-2490 ends only in bump_up or the strip (quickDigits_head, dtoaQuick_head, structural); the small-integer loop's exact exit (:2514-2516) follows a nonzero digit because a digit 0 leaves the integer u = U > 0 as it was, and its i == ilim exit bumps or strips (smallInt_head); the bignum loop's exit on b = 0 (:2758-2759) follows a nonzero digit because quorem returns 0 only with b untouched (quorem_q0, dtoa.c:1164, :1182-1183) and multadd keeps b nonzero (multadd10_isZero), and its round-off bumps or strips (fixedDigits_head, bumpUp_head, strip_head); the fcvt exits give '' or '1'. mode2_core: dtoaQuick_head for the quick path, bigPathF's HeadOK (b > 0) otherwise. A body without the three strips fails it: mode 2 on 1001.0 with ndigits 2 would return '10' (quick path), mode 3 on 1001.0 with ndigits -1 '100' (small-integer loop) and on 1.5 with ndigits 3 '1500' (quick path); the model (#eval) returns '1' (decpt 4), '1' (decpt 4) and '15' (decpt 1). Smoke test of the conjunct on 3.15.2 (the digits themselves are not observable: format_float_short re-pads zeros): the string the statement pins, the half-even M with its trailing zeros cut, is what '%.{p}e' (mode 2, n = p + 1) and '%.{q}f' (mode 3) print once the formatter's padding zeros are removed, and repr's digits so cut still read back as x (mode 0), 60000 cases of either sign over 3 seeds, 0 mismatches." },
  { id := "dtoa-shortest-roundtrip", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 0 (repr) and every mode outside 0-9, for every finite nonzero x of either sign and every ndigits, the call returns sign(x) and ASCII digits that round back to |x| (nearest, ties to even); no digit string shorter than them rounds to |x|; and of the strings of the same length that round to |x| they are the closest to |x|, a tie going to the even last digit."
    source := "Comment at dtoa.c:2208-2209 (shortest string) and :2229 (modes other than 0-9); the choice among equally short strings is what the code does (dtoa.c:2691-2733), not documented"
    status := .proven, prop := ``DtoaShortestRoundTrip, thm := some ``DS.dtoaShortestRoundTrip_proven
    notes := "Which string, and every ndigits (after review 4861af7b, which found mode 0 stated only at ndigits = 0 and the last digit free: 5e-324 could give 4). The statement now takes every mode <= 0 or > 9 and every ndigits (ndigits = 0 at dtoa.c:2366), and adds ClosestAccepted: any other value of at most as many digits that rounds to |x| is strictly farther from |x|, or equally far and then the last digit returned is even. Closest is among the strings that read back, not among all of that length: 2**-44 is halfway between 5.684341886080801e-14 and ...802e-14, and only the second reads back, because the gap below a power of two is half the gap above. Ties do occur: 1125899906842624.25 gives ...4.2 and 1125899906842624.75 gives ...4.8. Proof: at the accepting step only the truncation W * u and the round-up (W + 1) * u can be closest (grid_split); if one is outside the interval the other is returned, else 2b against S decides, ties by dig & 1 (:2712-2720; near_down, near_up). Three branches would break the rule and never run for a double (tieOK_of): :2697-2705 keeping the truncation at an exact tie whatever its parity (2 * mant would be odd), the same branch rounding a first digit 9 up to the endpoint while 9 is in the interval, and a tie at a first digit 9 going to 1 (both would make 5 divide 2**n or 19 * 2**n); a 9 rounded up at a later digit would be a shorter string (hnil). The small-integer path is exact. The result is unique: dtoa-output-determined. Wrong functions that now fail: 5e-324 giving 3, 4, 6 or 7; no last-digit rounding (:2712-2720 dropped); ties up or away (1125899906842624.3); closest without the read-back test (2**-44); skipping the ndigits reset (5.0 with ndigits -1 giving an empty string). Smoke test on the real 3.15.2 C function (a small C program linked against the pod's static libpython3.15.a): 190112 calls over 3 seeds, modes 0, 1, -1, INT_MIN, 10, 11, 12, 13 and INT_MAX, ndigits 0, -1, -5, 1, 3, 17, INT_MIN, INT_MAX, x of either sign: every power of two of the normal range, subnormals 1..2999 * 2**-1074, neighbours of powers of two, random bit patterns and constructed decimal ties. Each result was compared by exact Fractions with every string of its length in the interval: always the closest, 2809 exact ties all to the even digit, 0 mismatches. Leading digit (after review 62079fb8): the statement already rules out a leading '0': dropping it leaves a string one digit shorter with the same value, which the no-shorter conjunct forbids; proven as the corollary DLead.dtoaMode0_lead (DtoaLead.lean, lead_of_short), so with the value decpt is the decimal exponent of the digits' value plus one. Extended after review (coverage/review/notes-dtoa-kernel-2026-12-24.md: positive x only): the statement now covers every finite nonzero x of either sign, reading back as |x|, with out.sign = x.sign; dtoa.c:2251-2258 sets *sign and clears the sign bit first (sign_word, clear_sign), and shortest_core runs on x.abs. Zeros, infinities and NaNs are dtoa-special-values. Every path of mode 0 (DtoaShortest.lean, shortest_core, shared with mode 1 through the endpoint flag ev = mode != 1 && !(word1 & 1)); mode 0 never takes the quick path (ilim = -1). The model is the whole body (every mode); in mode 0 it is dtoa023 by definition (dtoa_eq0), and the leftright loop shortestDigitsG never meets i == ilim (shortestDigitsG_neg). The rounding interval of x: InI x v (strictly inside [x - lo, x + hi], endpoints when the significand is even; lo halved at a power of two above the bottom binade) is equivalent to ofRat v = x (inI_ofRat, ofRat_inI). The bignum path (dtoa.c:2543-2787, dtoaBigLR_val): b / S = x / 10 ** k, mlo / S and mhi / S the half gaps scaled the same way (mhi = 2 * mlo at the spec_case of :2596-2607 and :2676-2684, sc_word), the shortest-digits loop shortestDigits_val keeps x = (10 * digits + b / S) * 10 ** (k - i) and stops within the fuel of 40 (the gap measure S <= mlo * 10 ** n starts at n = 17); each of its accept tests (j < 0 or j1 > 0, with the ROUND_BIASED-off endpoint rule word1 & 1, ev_word, and the cmp quirk when quorem leaves wds 0) puts the digit string in the interval, and a step that accepts neither the truncation nor the round-up proves no string of that length is in it (noShort_step), given 10 ** k <= x. That needs the estimate k at most one too large (k_low: the tangent ds overshoots log10 x by < 0.04, top_bound) and the k_check fix-up. The small-integer path (dtoa.c:2501-2541, taken for integers x < 10 ** 15): smallInt0, every dval operation exact, at most k + 1 digits, last digit nonzero, so no shorter string is within a half unit (exact_short). Wrong functions that fail the statement: '%.17g' digits (0.1 gives 10000000000000001, not shortest), '%.16g' digits (0.1 + 0.2 gives 3, reads back as 0.3), the exact decimal expansion of x (not shortest), a leading 0 digit from k one too large (not shortest), and running out of fuel (none). Smoke test on 3.15.2: for either sign, float(repr(x)) == x and repr(-x) is repr(x) with the sign flipped, 30000 doubles over 3 seeds, no failure; earlier: float(repr(x)) == x, the exact Fraction of the digits rounds to x, no leading zero, and neither floor nor ceiling at one digit fewer rounds to x, 350000 positive finite doubles over 5 seeds (subnormals, powers of two, boundary significands, integers below 1e15, decimal-like values), no failure. Trailing zeros (dtoa.c:2201-2203): mode 0 never strips, and the statement already rules a last '0' out, since cutting it gives a shorter string of the same value (dtoaMode0_noTrail, noTrail_of_short in DtoaSig.lean, proved from this statement); repr's digits with the formatter's zeros cut read back as x in the smoke test of dtoa-mode2-correct." },
  { id := "dtoa-mode1-shortest", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 1 (Steele & White stopping rule; CPython never calls it), for every finite nonzero x and every ndigits, the call returns sign(x) and ASCII digits whose value lies strictly inside the rounding interval of |x| (no endpoint, whatever the significand's parity), so they read back as |x|; no digit string shorter than them lies strictly inside it; and of the strings of the same length strictly inside it they are the closest to |x|, a tie going to the even last digit."
    source := "Comment at dtoa.c:2210-2212: like 0, but with Steele & White stopping rule"
    status := .proven, prop := ``DS.DtoaMode1Shortest, thm := some ``DS.dtoaMode1Shortest_proven
    notes := "Which string (after review 4861af7b): ClosestAccepted with the strict interval, proved with mode 0 (shortest_core; see dtoa-shortest-roundtrip); the result is unique (dtoa-output-determined). Leading digit (after review 62079fb8): the statement already rules out a leading '0': dropping it leaves a string one digit shorter with the same value, which the no-shorter conjunct forbids; proven as the corollary DLead.dtoaMode1_lead (DtoaLead.lean, lead_of_short), so with the value decpt is the decimal exponent of the digits' value plus one. Mode 1 (dtoa.c:2359-2367): leftright = 1, ilim = ilim1 = -1 and ndigits = 0, so the quick path is never tried (dtoa.c:2401) and the call is the mode 0 body except for the two `mode != 1` tests of the shortest-digits loop (dtoa.c:2697, :2706-2707), which make the interval's endpoints never acceptable; spec_case (dtoa.c:2596-2607, mode < 2) is the same as in mode 0. The model (_Py_dg_dtoa, Dtoa.lean) mirrors this with ev = mode != 1 && !(word1 & 1) in shortestDigitsG. Proof (DtoaShortest.lean): shortest_core covers modes 0 and 1 together (dtoa_eqLR unfolds both to dtoaVLR); the small-integer path returns x exactly (strictly inside); the bignum path is dtoaBigLR_val with ev = false, whose loop lemma shortestDigitsG/shortestDigits_val holds for every ev; inI_ofRat turns the strict interval into ofRat v = |x|. Wrong functions that fail: mode 0's digits (1e23 reads back from '1', which lies on the endpoint of the interval of the double nearest 1e23, so it is not strictly inside; the comment at dtoa.c:2210-2212 gives 9.999999999999999e22 for mode 1); '%.17g' digits (0.1 gives 17 digits where '1' is strictly inside); truncation to fewer digits than needed (outside the interval); a dtoa that drops the sign or runs out of fuel (none). No Python API reaches mode 1, but the C function was called directly: see the smoke test of dtoa-shortest-roundtrip, which includes mode 1. The model of the shared mode 0/2/3 paths is difftested (difftest/binary64_diff.py). Trailing zeros: as for mode 0, the statement rules a last '0' out (NoShortV at one digit fewer; dtoaMode1_noTrail, DtoaSig.lean)." },
  { id := "dtoa-mode4-leftright", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 4 (CPython never calls it), for every finite nonzero x and every ndigits, with n = max(1, ndigits) and o0 the mode 0 result for x: if o0 has more than n digits, the call returns mode 2's result (sign(x), 1 to n ASCII digits with a nonzero first digit and a nonzero last digit reading M * 10**(E + 1 - n), M the half-even rounding of |x| * 10**(n - 1 - E)); if o0 has at most n digits, the call returns exactly o0, except that for n <= 14 the floating-point quick path may return mode 2's result instead."
    source := "Comment at dtoa.c:2220-2222 (4,5 ==> similar to 2 and 3, respectively, but with the tests of mode 0 to possibly return a shorter string that rounds to d)"
    status := .proven, prop := ``DtoaMode4, thm := some ``dtoaMode4_proven
    notes := "Mode 4 (dtoa.c:2359, :2371-2375): leftright = 1, ilim = ilim1 = n, try_quick = 1. Proof (DtoaLR.lean): mode4_core runs shortest_core for the mode 0 result next to the mode 4 call on x.abs. Small-integer path (dtoa.c:2501-2541): smallIntDigits with ilim = n returns the mode 0 digits when those are at most n long (smallInt_sim: the i == ilim test of :2517 never fires first), else the half-even rounding at n digits (smallIntDigits_val). Bignum path: dtoaBigLR4_val, the mode 0 proof dtoaBigLR_val generalized to the i == ilim exit of the leftright loop (dtoa.c:2735-2736, shortestDigitsG_val): either a mode 0 test accepts at a step i <= ilim, and the result is the mode 0 result (fin_inj), or no test accepts up to ilim, so no string of at most ilim digits is in the rounding interval (NoShortV), and the round-off of :2768-2787 gives the half-even rounding (RoundOff); NoShortV with InIv for o0 forces o0 longer than n. Quick path (dtoa.c:2401-2471 with leftright, n <= 14): quickLR_sig, the Steele & White loop with eps = 0.5/tens[n-1] - eps1 (qdLR_val, tailLR): after each digit the error of u is that of the mode 2 loop (qd_val), eps * 10**(n-1-i) stays below C * r1**i, and C * r1**n + 10**(n-1) * G < (1 - 2**-53)/2 (lr_const) makes both exits (u < eps, 1 - u < eps) the half-even rounding at n digits; the k fix-up is sig_of as in mode 2. The quick-path exception is real: #eval of the model gives digits '49' for 5e-324 with ndigits 2 where mode 0 gives '5' (not checkable on CPython: _Py_dg_dtoa is not exported). Wrong functions that fail: mode 2's output (0.1 with ndigits 17: o0 = '1' has 1 <= 17 digits and n > 14, so the result must be '1', not the 17 digits 10000000000000001); mode 0's output (2/3 with ndigits 3: o0 has 16 digits, more than 3, so mode 2's '667' is required); mode 0 truncated to n digits (2/3, ndigits 3 gives '666', not the half-even rounding 667); round half up at n digits (2.5 with ndigits 1: o0 = '25' is longer than 1, mode 2 gives '2', round half up '3'); dropping the sign; running out of fuel (none). No trailing 0 in mode 2's result (Mode2ResultV, added after review b0aa9811): the round-off exit of the leftright loop bumps or strips (:2775-2786; RoundOff now carries HeadOK); the small-integer loop as in mode 2 (smallInt_head); the Steele & White quick loop (qdLR_head) exits by u < eps (:2462-2463, ret1, no strip) only after a digit L >= 1, because it keeps eps <= u: on entry eps <= 1/2 <= u (tailLR: eps = 0.5/tens[n-1] - eps1 rounded, eps1 > 0; u >= 1/2 from the k fix-up), a digit 0 would leave u < eps unchanged, and eps *= 10, u *= 10 (:2468-2469) are monotone roundings (mul10_mono); its 1 - u < eps exit bumps (:2464-2465). o0 itself has no trailing 0 (dtoaMode0_noTrail). A body without the strips fails: 0.30000000000000004 with ndigits 15 (n > 14, so no quick path; o0 has 17 digits, so no mode 0 test accepts) reaches the round-off and would return '300000000000000' where the model (#eval) returns '3' (decpt 0). In mode 4 itself 1001.0 with ndigits 2 still gives '1' without the strips (the quick loop exits by u < eps after the digit 1). Smoke test: none possible (_Py_dg_dtoa is not exported, no Python API reaches mode 4)." },
  { id := "dtoa-mode8-leftright", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In the debugging mode 8 (mode 4 without the floating-point quick path; CPython never calls it), for every finite nonzero x and every ndigits, with n = max(1, ndigits) and o0 the mode 0 result for x: if o0 has at most n digits the call returns exactly o0, else it returns mode 2's result (sign(x), 1 to n correctly rounded, half-even, ASCII digits with a nonzero first digit and a nonzero last digit)."
    source := "Comment at dtoa.c:2220-2222 and :2226-2227 (6-9: like mode - 4, without the fast floating-point estimate); dtoa.c:2353-2357"
    status := .proven, prop := ``DtoaMode8, thm := some ``dtoaMode8_proven
    notes := "dtoaMode 8 = (4, try_quick = 0) (dtoa.c:2353-2357); dtoa_eq8 unfolds _Py_dg_dtoa to dtoaV45 x 4 false, and mode4_core with try_quick false (DtoaLR.lean) gives the small-integer and bignum paths of dtoa-mode4-leftright without the quick-path exception. This is the sharp form of the header comment: the result is mode 0's shortest string whenever that fits in n digits, and mode 2's rounding otherwise. Wrong functions that fail: mode 2's output (0.1 with ndigits 17 gives 17 digits where o0 = '1' is required); mode 0's output (2/3 with ndigits 3 gives 16 digits where mode 2's '667' is required); mode 0 truncated to n digits (2/3, ndigits 3: '666'); round half up (2.5, ndigits 1: '3' where mode 2 gives '2'); mode 4 with its quick path (5e-324 with ndigits 2 gives '49' by #eval of the model, where o0 = '5' fits); dropping the sign; running out of fuel (none); a body without the strips (1001.0 with ndigits 2 would give '10' from the small-integer loop, :2533-2535, and 0.30000000000000004 with ndigits 15 '300000000000000' from the round-off, :2785-2786, where the model (#eval) gives '1' and '3'; mode 2's result now has no trailing 0, through RoundOff and smallInt_head). Smoke test: none possible (_Py_dg_dtoa is not exported)." },
  { id := "dtoa-mode5-leftright", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In mode 5 (CPython never calls it), for every finite nonzero x, every C int ndigits and E the decimal exponent of |x| (10**E <= |x| < 10**(E+1)), with o0 the mode 0 result for x: if o0 has more than ndigits + E + 1 digits (its last digit is below 10**-ndigits), the call returns mode 3's result (sign(x) and ASCII digits reading M * 10**-ndigits, M the half-even rounding of |x| * 10**ndigits, with no trailing 0; empty with decpt = -ndigits after the clamp exactly when M = 0, else starting with a digit 1-9, so 10**(decpt-1) <= value < 10**decpt); if o0 has at most ndigits + E + 1 digits, the call returns exactly o0, except that for ndigits + E + 1 <= 14 the floating-point quick path may return mode 3's result instead."
    source := "Comment at dtoa.c:2220-2225 (4,5 ==> similar to 2 and 3, respectively, but with the tests of mode 0 to possibly return a shorter string that rounds to d)"
    status := .proven, prop := ``DtoaMode5, thm := some ``dtoaMode5_proven
    notes := "Leading digit and decpt of mode 3's result (Mode3R now includes DLead.LeadDecpt, after review 62079fb8): every path that gives Mode3R also gives DLead.LeadR c r: the small-integer path through DLead.bigPath3_lead (the mode 3 code, bigPath45_small); the bignum round-off through RoundOff's Shape at the exact exponent kk (e1) with ilim = c + kk + 1 >= 1 (dtoaBigLR4_val now states 1 <= ilim there) and DLead.lead_shape; the fcvt branch, where dtoaBigLR4_val now states the result is ('', k = -1 - ndigits) or ('1', kk + 1); and the quick path through quick5_lead (tailG_shape: the ilim == 0 exits, else tailLR's Shape, then sig_of for a k one off). Wrong functions that now fail: '05' with decpt 0 for '5' with decpt -1, and an empty result with a decpt other than -ndigits. Mode 5 (dtoa.c:2376-2394): leftright = 1, ndigits clamped to +-(INT_MAX - 1024), ilim = ndigits + k + 1, ilim1 = ilim - 1, try_quick = 1. Proof (DtoaLR.lean, mode5_core): shortest_core for o0 next to the mode 5 call on x.abs; the clamp as in mode3_core (fin3 moves the rounding from the clamped c back to ndigits; o0 has 1 to 800 digits, len_bound from the exact decimal expansion, so the clamp never changes which branch applies). Small-integer path: smallInt_sim when o0 fits (the ndigits < 0 && ilim <= 0 test of dtoa.c:2504 cannot fire then), else the mode 3 small-integer code, which is the same text (bigPath45_small, bigPath3_val). Bignum path: dtoaBigLR4_val with m = 5, now with the fcvt branch of dtoa.c:2645-2663 (ilim <= 0, also after the k_check fix-up to ilim1 = 0; fcvt_neg, fcvt_zero), the accept-within-ilim case (= o0, fin_inj) and the round-off case (NoShortV, so o0 does not fit). The decimal exponent E is pinned against the call's k (t10_unique); the condition is stated with E because o0's decpt can be E + 2 after a carry. Quick path (ilim in [0, 14]): dtoaQuickRoundsLR_proven, the mode 3 proof with tailG: the ilim == 0 branch is mode 3's code (tail_val), ilim >= 1 is the Steele & White loop (tailLR, qdLR_val). The quick-path exception is attained: #eval of the model on 5e-324 (bits 1) with ndigits 325 gives mode 5 digits '49', decpt -323, while mode 0 and mode 9 give '5'; the C program of the smoke test below confirms both on 3.15.2 ('49' decpt -323 and '5' decpt -323), and 0.1 with ndigits 20 ('1', decpt 0), 0.30000000000000004 with ndigits 15 ('3', decpt 0) in mode 5 and 1001.0 with ndigits -1 ('1', decpt 4) in mode 9. Wrong functions that fail: mode 3's output (0.1 with ndigits 20: o0 = '1' fits and 20 > 14, so the result must be '1', not the 20 digits 10000000000000000555); mode 0's output (2/3 with ndigits 2: o0 has 16 digits, mode 3's '67' is required); truncation (2/3, ndigits 2: '66'); round half up (2.5 with ndigits 0: o0 = '25' does not fit in 1 digit, mode 3 gives '2', round half up '3'); dropping the sign; running out of fuel (none). No trailing 0 in mode 3's result (Mode3R): as in dtoa-mode4-leftright (RoundOff, qdLR_head through tailG and DtoaQuickRoundsLR), plus bigPath3_val for the small-integer path and '' or '1' at the fcvt and ilim == 0 exits (:2645-2663, :2444-2452). A body without the strips fails: 0.30000000000000004 with ndigits 15 (ilim = 15 > 14, no quick path) would return '300000000000000' from the round-off, where the model (#eval) returns '3' (decpt 0). No Python API reaches mode 5. Smoke test of the exact statement on the real 3.15.2 C code: _Py_dg_dtoa is not exported dynamically, so a 25-line C program linked against the pod's static libpython3.15.a (python3-config --embed, after Py_Initialize) calls it directly; 180000 random (x, mode, ndigits) over 3 seeds, modes 3, 5, 7 and 9, x of either sign including subnormals, ndigits in -330..330, -8..20 and the clamp edges (+-(INT_MAX - 1024), +-1 beyond, INT_MAX, INT_MIN), plus 0.05/3, 1234.0/-2, 1234.5/-2, 0.04/1, 0.0004/2, 5e-324/5, 1e300/-400, 0.96/1, 0.5/0, 9.5/0, 1234.5/-4: every empty result has decpt = -clamp(ndigits) and every nonempty one starts with 1-9 with 10**(decpt-1) <= value < 10**decpt and no trailing 0, and modes 3 and 7 read the exact half-even rounding, 0 mismatches (0.05, ndigits 3 gives '5', decpt -1; 1234.0, ndigits -2 gives '12', decpt 4; 0.04, ndigits 1 gives '', decpt -1)." },
  { id := "dtoa-mode9-leftright", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "In the debugging mode 9 (mode 5 without the floating-point quick path; CPython never calls it), for every finite nonzero x, every C int ndigits and E the decimal exponent of |x|, with o0 the mode 0 result for x: if o0 has at most ndigits + E + 1 digits the call returns exactly o0, else mode 3's result (sign(x) and ASCII digits reading M * 10**-ndigits, M the half-even rounding of |x| * 10**ndigits, with no trailing 0; empty with decpt = -ndigits after the clamp exactly when M = 0, else starting with a digit 1-9, so 10**(decpt-1) <= value < 10**decpt)."
    source := "Comment at dtoa.c:2220-2225 and :2226-2227 (6-9: like mode - 4, without the fast floating-point estimate); dtoa.c:2353-2357"
    status := .proven, prop := ``DtoaMode9, thm := some ``dtoaMode9_proven
    notes := "Leading digit and decpt of mode 3's result (Mode3R now includes DLead.LeadDecpt, after review 62079fb8): every path that gives Mode3R also gives DLead.LeadR c r: the small-integer path through DLead.bigPath3_lead (the mode 3 code, bigPath45_small); the bignum round-off through RoundOff's Shape at the exact exponent kk (e1) with ilim = c + kk + 1 >= 1 (dtoaBigLR4_val now states 1 <= ilim there) and DLead.lead_shape; the fcvt branch, where dtoaBigLR4_val now states the result is ('', k = -1 - ndigits) or ('1', kk + 1); and the quick path through quick5_lead (tailG_shape: the ilim == 0 exits, else tailLR's Shape, then sig_of for a k one off). Wrong functions that now fail: '05' with decpt 0 for '5' with decpt -1, and an empty result with a decpt other than -ndigits. dtoaMode 9 = (5, try_quick = 0) (dtoa.c:2353-2357); dtoa_eq9 unfolds _Py_dg_dtoa to dtoaV45 x 5 false, and mode5_core with try_quick false (DtoaLR.lean) gives the small-integer and bignum paths of dtoa-mode5-leftright without the quick-path exception: the sharp form of the header comment, mode 0's shortest string whenever its last digit is at or above 10**-ndigits, else mode 3's rounding. Wrong functions that fail: mode 3's output (0.1 with ndigits 20 gives 20 digits where o0 = '1' is required); mode 0's output (2/3 with ndigits 2 gives 16 digits where '67' is required); truncation (2/3, ndigits 2: '66'); round half up (2.5, ndigits 0: '3' where mode 3 gives '2'); mode 5 with its quick path (5e-324 with ndigits 325 gives '49' by #eval of the model, where o0 = '5' fits); dropping the sign; running out of fuel (none); a body without the strips (1001.0 with ndigits -1 would give '100' from the small-integer loop, 0.30000000000000004 with ndigits 15 '300000000000000' from the round-off; the model (#eval) gives '1' and '3'). Smoke test of the exact statement on the real 3.15.2 C code: _Py_dg_dtoa is not exported dynamically, so a 25-line C program linked against the pod's static libpython3.15.a (python3-config --embed, after Py_Initialize) calls it directly; 180000 random (x, mode, ndigits) over 3 seeds, modes 3, 5, 7 and 9, x of either sign including subnormals, ndigits in -330..330, -8..20 and the clamp edges (+-(INT_MAX - 1024), +-1 beyond, INT_MAX, INT_MIN), plus 0.05/3, 1234.0/-2, 1234.5/-2, 0.04/1, 0.0004/2, 5e-324/5, 1e300/-400, 0.96/1, 0.5/0, 9.5/0, 1234.5/-4: every empty result has decpt = -clamp(ndigits) and every nonempty one starts with 1-9 with 10**(decpt-1) <= value < 10**decpt and no trailing 0, and modes 3 and 7 read the exact half-even rounding, 0 mismatches (0.05, ndigits 3 gives '5', decpt -1; 1234.0, ndigits -2 gives '12', decpt 4; 0.04, ndigits 1 gives '', decpt -1)." },
  { id := "dtoa-output-determined", pyFile := dtoaFile, pyFns := ["_Py_dg_dtoa"]
    statement := "For every finite nonzero x, _Py_dg_dtoa returns o = (digits, decpt, sign) exactly when o satisfies the statement of its mode, so nothing is left free: modes <= 0 and > 9 at every ndigits (dtoa-shortest-roundtrip), mode 1 at every ndigits (dtoa-mode1-shortest), modes 2 and 6 at every ndigits (dtoa-mode2-correct), modes 3 and 7 at every C int ndigits (dtoa-mode3-all-ndigits), mode 8 at every ndigits and mode 9 at every C int ndigits (dtoa-mode8-leftright, dtoa-mode9-leftright). Mode 4 returns mode 8's result and mode 5 mode 9's, except that when at most 14 digits are asked for and mode 0's result fits in them, they may return mode 2's (mode 3's) result."
    source := "Comments at dtoa.c:2201-2229 (what each mode returns); :2183-2190 (fewer than 15 digits are first tried in floating point)"
    status := .proven, prop := ``DtoaDetermined, thm := some ``dtoaDetermined_proven
    notes := "Added after review 4861af7b, the fourth to find an output the statements left free. DtoaUnique.lean proves that each statement holds of one DtoaOut only and combines that with the entry of the mode: digits_unique (digits without a leading or trailing 0 are fixed by their value, and so is decpt), short_unique (two strings, each shortest, closest and even at a tie, read the same value: otherwise they lie on both sides of x and a third string of that length between them is closer, no_tie), rhe_unique (half-even rounding gives one integer), mode2_unique, mode3_unique. Input classes: infinities, NaNs and zeros are fixed for every mode and ndigits by dtoa-special-values; finite nonzero x of either sign, subnormals included, are here. The only freedom is the one named for modes 4 and 5: the quick path of dtoa.c:2401-2497 accepts or gives up by its floating-point error estimate, and the header says the shorter string is returned 'possibly' (:2220-2222). It is a choice between two exact strings, and CPython never calls these modes. The model itself is deterministic there. Any wrong function that differs from the C in one output fails, apart from that choice. Smoke test on the real 3.15.2 C function (the program of dtoa-shortest-roundtrip): 180000 calls over 3 seeds, modes 2-9, ndigits near the digit count, in -330..330 and at the clamp and INT_MIN/INT_MAX edges, against exact Fraction rounding and the mode 0 result: 0 mismatches; modes 4 and 5 took mode 2's or 3's result 852 times (5e-324 in mode 5 with ndigits 336 gives 4940656458412, not 5)." },
  { id := "float-round-half-even", pyFile := floatFile, pyFns := ["float___round___impl"]
    statement := "round(x) and round(x, None) for every float x: the int nearest a finite x of any size, the even one of the two when x is half-way between them; OverflowError('cannot convert float infinity to integer') for the infinities and ValueError('cannot convert float NaN to integer') for a NaN."
    source := "Doc/builtins/functions.rst:1813-1826, round; float.__round__ docstring, floatobject.c:1018; floatobject.c:1031-1039; longobject.c:490-499"
    status := .proven, prop := ``FloatRoundHalfEven, thm := some ``floatRoundHalfEven_proven
    notes := "Strengthened: the open version said nothing of infinities and NaNs. Proof (RoundHalfEven.lean): x - round(x) is exact, so the test at :1035 finds exactly the half-way cases; there x / 2.0 is exact and has a fraction of 1/4 or 3/4, so C round of it is not a tie and twice it is the even neighbour (:1037). A double from 2**52 on is an int. Wrong functions that fail: C round alone (round(0.5) would be 1, round(2.5) 3), floor(x + 0.5) (round(0.49999999999999994) would be 1), truncation (round(1.7)), 0 for an infinity. Smoke test of the exact statement on 3.15.2 against Fraction: 120000 doubles over 2 seeds, both call forms, half-way values and their neighbours up to 2**53 and 1e308, 0 mismatches." },
  { id := "float-as-integer-ratio", pyFile := floatFile, pyFns := ["float_as_integer_ratio_impl"]
    statement := "x.as_integer_ratio() is exact, in lowest terms, with a positive denominator, and raises OverflowError for infinities and ValueError for NaNs."
    source := "float.as_integer_ratio docstring, floatobject.c:1469-1472"
    status := .proven, prop := ``AsIntegerRatioExact, thm := some ``asIntegerRatioExact_proven },
  { id := "float-struct-f-orders-agree", pyFile := floatFile, pyFns := ["PyFloat_Unpack4"]
    statement := "On a little-endian host struct.unpack('<f', b) and struct.unpack('>f', b[::-1]) return the same bits."
    source := "struct docs: '<' and '>' select the same standard size and IEEE 754 format; floatobject.c:2165-2172 keeps a signaling NaN signaling"
    status := .refuted, prop := ``StructFloatOrdersAgree, thm := some ``structFloatOrdersAgree_refuted
    bug := some "binary64-struct-f-le-quiets-snan"
    notes := "New in 3.15: gh-145633 removed the float exception in init_endian_tables, so '<f' reaches nu_float, whose (double)x quiets a signaling NaN." },
  { id := "float-pack4-roundtrip", pyFile := floatFile, pyFns := ["PyFloat_Pack4", "PyFloat_Unpack4"]
    statement := "PyFloat_Pack4 inverts PyFloat_Unpack4 on every binary32 pattern, in both byte orders."
    source := "struct docs; floatobject.c:2015-2029 and :2165-2172"
    status := .proven, prop := ``Pack4RoundTrip, thm := some ``pack4RoundTrip_proven },
  { id := "dtoa-quorem", pyFile := dtoaFile, pyFns := ["quorem"]
    statement := "For b < 10 * S with S normalized and bit 27 the top bit of its top limb, quorem(b, S) returns b // S and leaves b holding b % S with 32-bit limbs and no high zero limb."
    source := "Comment at dtoa.c:1137-1139"
    status := .proven, prop := ``QuoremSpec, thm := some ``quoremSpec_proven },
  { id := "dtoa-d2b", pyFile := dtoaFile, pyFns := ["d2b"]
    statement := "For every finite float, d2b gives a normalized Bigint; for a nonzero float it is odd, has the returned bit count, and times 2**e is |x|; for a zero it is 0 with e = -1010 and bits 0."
    source := "Comment at dtoa.c:1030-1037"
    status := .proven, prop := ``D2bSpec, thm := some ``d2bSpec_proven },
  { id := "dtoa-b2d", pyFile := dtoaFile, pyFns := ["b2d"]
    statement := "For a nonzero normalized Bigint a with bit length L, b2d gives a positive double in [1, 2) equal to the top 53 bits of a over 2**52, and e = L - 32 * (wds - 1)."
    source := "Comment at dtoa.c:923"
    status := .proven, prop := ``B2dSpec, thm := some ``b2dSpec_proven },
  { id := "dtoa-ratio", pyFile := dtoaFile, pyFns := ["ratio"]
    statement := "For nonzero normalized Bigints with a / b strictly between 2**-1023 and 2**1023, ratio(a, b) is finite and within 2.5 ulps of a / b."
    source := "Comment at dtoa.c:1084-1085"
    status := .proven, prop := ``RatioBound, thm := some ``ratioBound_proven },
  { id := "complex-parts", pyFile := complexFile
    pyFns := ["_Py_c_sum", "_Py_cr_sum", "_Py_rc_sum", "_Py_c_diff", "_Py_cr_diff", "_Py_rc_diff",
      "_Py_c_neg", "complex_neg", "complex_pos", "complex_conjugate_impl",
      "complex___getnewargs___impl", "complex___complex___impl"]
    statement := "Complex addition and subtraction give each part correctly rounded, mixed real and complex forms leave the other part alone, and negation and conjugation only flip signs."
    source := "Comment at complexobject.c:681-694 (C11 Annex G mixed-mode rules)"
    status := .proven, prop := ``ComplexParts, thm := some ``complexParts_proven },
  { id := "complex-prod-shape", pyFile := complexFile
    pyFns := ["_Py_c_prod", "_Py_cr_prod", "_Py_rc_prod"]
    statement := "_Py_c_prod is the textbook product unless both of its parts are NaN, and multiplication by a real scales both parts."
    source := "Comment at complexobject.c:96-97 (C11 Annex G.5.1)"
    status := .proven, prop := ``ComplexProdShape, thm := some ``complexProdShape_proven },
  { id := "complex-div-zero", pyFile := complexFile
    pyFns := ["_Py_c_quot", "_Py_cr_quot", "_Py_rc_quot"]
    statement := "Dividing by a complex or real zero, of any signs, sets EDOM, so complex division raises ZeroDivisionError for every dividend."
    source := "complexobject.c:200-203, :257-258, :272-274, :726-729"
    status := .proven, prop := ``ComplexDivZero, thm := some ``complexDivZero_proven },
  { id := "complex-abs", pyFile := complexFile, pyFns := ["_Py_c_abs", "complex_abs"]
    statement := "abs(z) is infinite when a part is infinite, even with a NaN in the other, and for finite parts is hypot, with OverflowError exactly when hypot is not finite. Holds for any C library and any errno on entry."
    source := "Comment at complexobject.c:374-376"
    status := .proven, prop := ``ComplexAbs, thm := some ``complexAbs_proven },
  { id := "complex-bool", pyFile := complexFile, pyFns := ["complex_bool"]
    statement := "bool(z) is false exactly when both parts are zero."
    source := "complexobject.c:815"
    status := .proven, prop := ``ComplexBool, thm := some ``complexBool_proven },
  { id := "complex-compare", pyFile := complexFile, pyFns := ["complex_richcompare"]
    statement := "Order comparisons are NotImplemented, == with a float needs a zero imaginary part, and == with an int of any size is exact."
    source := "complexobject.c:825-861; Doc/builtins/stdtypes.rst, comparisons"
    status := .proven, prop := ``ComplexCompare, thm := some ``complexCompare_proven },
  { id := "complex-pow-special", pyFile := complexFile
    pyFns := ["_Py_c_pow", "c_powu", "c_powi", "complex_pow"]
    statement := "z ** 0 is 1 for every z, _Py_c_pow answers 1 for a zero exponent, and a zero base with a nonzero imaginary exponent sets EDOM. Holds for any C library."
    source := "complexobject.c:314-323, :754-765"
    status := .proven, prop := ``ComplexPowSpecial, thm := some ``complexPowSpecial_proven },
  { id := "complex-abs-nan-any-errno", pyFile := complexFile, pyFns := ["_Py_c_abs", "complex_abs"]
    statement := "abs(z) is a NaN for a NaN real part and finite imaginary part, whatever errno held before the call."
    source := "Comment at complexobject.c:370: sets errno = ERANGE on overflow; otherwise errno = 0"
    status := .proven, prop := ``ComplexAbsNaN, thm := some ``complexAbsNaN_proven
    notes := "Refuted on 3.14.7 (bugs/binary64-complex-abs-stale-errno.yaml): the NaN return at complexobject.c:389 leaves errno alone. 3.15 sets errno = 0 in complex_abs at :801 (gh-155526)." },
  { id := "complex-pow-edom-only-for-zero", pyFile := complexFile, pyFns := ["_Py_c_pow"]
    statement := "With a nonzero base, _Py_c_pow never leaves EDOM set, for any C library."
    source := "complex_pow, complexobject.c:762-765: EDOM is reported as zero to a negative or complex power"
    status := .refuted, prop := ``ComplexPowEdomOnlyForZero, thm := some ``complexPowEdomOnlyForZero_refuted
    bug := some "longobj-complex-pow-infinite-phase-edom"
    notes := "On glibc, cos(inf) sets EDOM, so (1+1j) ** complex(1, inf) raises ZeroDivisionError with a nonzero base." },
  { id := "complex-real-operand", pyFile := complexFile, pyFns := ["real_to_double", "real_to_complex"]
    statement := "A float operand keeps its value and gets imaginary part 0.0, and an int goes through the float conversion."
    source := "complexobject.c:660-679"
    status := .proven, prop := ``ComplexRealOperand, thm := some ``complexRealOperand_proven },
  { id := "complex-repr", pyFile := complexFile, pyFns := ["complex_repr"]
    statement := "With a positive zero real part, repr(z) is the repr of the imaginary part followed by j, with no parentheses."
    source := "Comment at complexobject.c:593-594"
    status := .proven, prop := ``ComplexRepr, thm := some ``complexRepr_proven },
  { id := "complex-blank-string", pyFile := complexFile
    pyFns := ["complex_from_string_inner", "complex_subtype_from_string"]
    statement := "complex() of an empty string, or of one that is only spaces, raises ValueError."
    source := "parse_error label, complexobject.c:1067-1070"
    status := .proven, prop := ``ComplexBlankRaises, thm := some ``complexBlankRaises_proven },
  { id := "complex-sum-diff-exact", pyFile := complexFile
    pyFns := ["_Py_c_sum", "_Py_cr_sum", "_Py_rc_sum", "_Py_c_diff", "_Py_cr_diff", "_Py_rc_diff"]
    statement := "For every pair of complex numbers and every float, each part of _Py_c_sum and _Py_c_diff is the IEEE 754 sum or difference of the matching parts (NaN for a NaN or opposite infinities, the infinity otherwise, the exact result rounded to nearest even with its sign, -0.0 only for two negative operands); the mixed forms do that to the real part only, keep the complex operand's imaginary part bit for bit, and _Py_rc_diff flips its sign bit."
    source := "IEEE 754 6.3 and 5.4.1; complexobject.c:32-78, the mixed-mode rules of :681-694"
    status := .proven, prop := ``ComplexSumDiffExact, thm := some ``complexSumDiffExact_proven
    notes := "AddSpec, SubSpec and NegSpec fix a part bit for bit except for which NaN." },
  { id := "complex-neg-conj-exact", pyFile := complexFile
    pyFns := ["_Py_c_neg", "complex_neg", "complex_conjugate_impl"]
    statement := "-z flips the sign bit of both parts and nothing else, NaNs included, through _Py_c_neg and through complex_neg's own negation; z.conjugate() keeps the real part bit for bit and flips the sign bit of the imaginary part."
    source := "IEEE 754 5.5.1; complexobject.c:81-87, :776-783, :882-888"
    status := .proven, prop := ``ComplexNegConjExact, thm := some ``complexNegConjExact_proven },
  { id := "complex-mixed-prod-exact", pyFile := complexFile
    pyFns := ["_Py_cr_prod", "_Py_rc_prod"]
    statement := "complex * float and float * complex multiply each part by the float, each an IEEE 754 product (NaN for a NaN or an infinity times a zero, the signed infinity otherwise, the exact product rounded with the exclusive or of the signs), so 2.0 * complex(inf, 0.0) is inf+0j."
    source := "IEEE 754 6.3; complexobject.c:151-163 and the mixed-mode rules of :681-694"
    status := .proven, prop := ``ComplexMixedProdExact, thm := some ``complexMixedProdExact_proven },
  { id := "complex-cr-quot-exact", pyFile := complexFile, pyFns := ["_Py_cr_quot"]
    statement := "complex / float with a zero float of either sign sets EDOM and gives 0; with any other float, a NaN included, each part is the IEEE 754 quotient by it and errno is untouched."
    source := "complexobject.c:249-261 (if (b) is b != 0)"
    status := .proven, prop := ``ComplexCrQuotExact, thm := some ``complexCrQuotExact_proven },
  { id := "complex-real-operand-exact", pyFile := complexFile, pyFns := ["real_to_double", "real_to_complex"]
    statement := "real_to_double on every object: a float or float subclass instance gives its value, an int its value rounded to nearest even or OverflowError from DBL_MAX + 2**970 on, anything else NotImplemented; real_to_complex adds a +0.0 imaginary part."
    source := "complexobject.c:661-679; floatobject.c:319-336"
    status := .proven, prop := ``ComplexRealOperandExact, thm := some ``complexRealOperandExact_proven },
  { id := "complex-pow-real-twin", pyFile := complexFile, pyFns := ["_Py_c_pow", "complex_pow"]
    statement := "For a C library with the C99 Annex F values at +-0 and for pow of a positive base, complex(x, 0) ** complex(y, +-0) with x > 0 finite and y finite, nonzero and not a small integer takes the general branch of _Py_c_pow and gives pow(x, y) with a zero imaginary part of the sign of y, or OverflowError when pow(x, y) is infinite: exactly when float.__pow__ gives pow(x, y) or raises OverflowError."
    source := "twin of float_pow (floatobject.c:686-803); complexobject.c:325-336, :752-770"
    status := .proven, prop := ``ComplexPowRealTwin, thm := some ``complexPowRealTwin_proven
    notes := "The libm hypotheses are AnnexFPow. The general branch overflows in its intermediate pow(|a|, b.real) before exp(-arg*b.imag) can bring it back: complex(-1e200, 0) ** complex(2, 100) raises OverflowError for a value near 1e263, and complex(2, 300) as the exponent gives nan+nanj for one near 1e-9 (bugs/binary64-complex-pow-intermediate-overflow.yaml, a duplicate of gh-60200). Difftest scope of complex_pow (difftest/binary64_diff.py, pow_reads_made_nan): every result compares bit for bit, zero signs included, except a zero part of the result whose sign is tainted, that is when complexPowReadsMadeNaN holds: complex_pow takes c_powi (test complexobject.c:754, c_powi :755) and that zero's sign descends, through IEEE operations that pass a sign on, from a copysign in _Py_c_prod's recovery (:98-145) or in _Py_c_quot's second recovery (:235-242, copysigns :238-239) that read the sign of a NaN that arithmetic made; that sign is the FPU's (x86-64 makes inf - inf negative) and the model's arithmetic gives every NaN it makes one sign. Each part is tracked on its own (prodTaint, quotTaint), so complex(inf, inf) ** -5, whose -0+0j the boxing takes from infinities, compares bit for bit. Never on the _Py_c_pow path this entry states." },
  { id := "complex-prod-annex-g-binary64", pyFile := complexFile, pyFns := ["_Py_c_prod"]
    statement := "At binary64, for every input: if one factor of _Py_c_prod has an infinite part and the other has no NaN part and is not zero, the product has an infinite part (C11 Annex G.5.1), through the plain product or through the boxing and recomputation of the recovery."
    source := "C11 Annex G.5.1; complexobject.c:94-145"
    status := .proven, prop := ``ProdAnnexG, thm := some ``prodAnnexG_proven
    notes := "The overflow branch of :125-140 is not stated." },
  { id := "complex-quot-annex-g-binary64", pyFile := complexFile, pyFns := ["_Py_c_quot"]
    statement := "At binary64, for every input: an infinite dividend over a nonzero finite divisor gives an infinite part and no EDOM, and a finite dividend over a divisor with exactly one infinite part gives zero parts and no EDOM (C11 Annex G.5.2), through Smith's branches or the recoveries."
    source := "C11 Annex G.5.2; complexobject.c:195-243"
    status := .proven, prop := ``QuotAnnexG, thm := some ``quotAnnexG_proven
    notes := "Both divisor parts infinite is left out: 0.0 * (a.real*x + a.imag*y) at :240 overflows, so complex(1e308, 1e308) / complex(inf, inf) is nan+0j, as in the C11 reference _Cdivd." },
  { id := "complex-rc-quot-zero", pyFile := complexFile, pyFns := ["_Py_rc_quot"]
    statement := "At binary64, a finite float over a complex with an infinite part gives zero parts and no EDOM, for every such divisor, through Smith's branches or the recovery of :294-301."
    source := "C11 Annex G.5.2; complexobject.c:265-304"
    status := .proven, prop := ``RcQuotZero, thm := some ``rcQuotZero_proven },
  { id := "complex-prod-whole", pyFile := complexFile, pyFns := ["_Py_c_prod"]
    statement := "For every pair of complex doubles (signed zeros, subnormals, infinities and NaNs of either sign), _Py_c_prod is C11 Annex G.5.1's _Cmultd up to the choice of NaN: the plain product (ac - bd) + (ad + bc)j with every operation an IEEE 754 one unless both parts are NaN; then the factor with an infinite part is boxed (+-1 for an infinite part, +-0 otherwise) and the other factor boxed too if it has an infinite part, or has its NaN parts made zeros of their sign; with no infinite part but an overflowed partial product every NaN part becomes a zero of its sign; and the boxed recomputation is multiplied by infinity. With neither, the NaNs stand."
    source := "C11 Annex G.5.1 _Cmultd, cited at complexobject.c:96-97; complexobject.c:90-148"
    status := .proven, prop := ``ComplexProdWhole, thm := some ``complexProdWhole_proven
    notes := "complex(1e300, nan) * complex(1e300, 0) is inf+nanj only through the overflow recovery of :125-140 (cmultd_overflow_witness); without any recovery, or without the factor INFINITY, complex(inf, nan) * complex(1, 0) is nan+nanj or 1+0j instead of inf+nanj (cmultd_box_witness); a fused a*c - b*d gives -4.93e-32 for complex(1+2**-52, 1) * complex(1-2**-52, 1), whose real part is 0.0 (cmultd_unfused_witness). All checked on 3.15.2 with _testcapi._py_c_prod." },
  { id := "complex-quot-whole", pyFile := complexFile, pyFns := ["_Py_c_quot"]
    statement := "For every dividend and divisor, _Py_c_quot sets EDOM exactly as smithQuot and returns its quotient up to the choice of NaN: Smith's algorithm on fabs of the divisor's parts at binary64 (the real part on a tie), 0j with EDOM for a zero divisor of any signs, nan+nanj when a divisor part is NaN, and, when both parts are NaN, C11 Annex G.5.2's recovery: an infinite dividend over a finite divisor gives infinity times the boxed dividend against the divisor, a finite dividend over a divisor with an infinite part zeros signed by the boxed divisor."
    source := "Smith, CACM Algorithm 116, cited at complexobject.c:188-193; C11 Annex G.5.2 _Cdivd, cited at :224-225; complexobject.c:170-246"
    status := .proven, prop := ``ComplexQuotWhole, thm := some ``complexQuotWhole_proven
    notes := "complex(1, 1) / complex(1e200, 1e200) is 1e-200+0j where the textbook formula of :172-186 gives 0j (smith_scale_witness); complex(inf, nan) / complex(1, 0) is inf+nanj and complex(1, 1) / complex(inf, nan) is 0j only through the two recoveries (smith_recovery_witness); complex(1, 1) / complex(0.0, -0.0) is 0j with EDOM, not IEEE infinities (smith_zero_witness). All checked on 3.15.2 with _testcapi._py_c_quot." },
  { id := "complex-rc-quot-whole", pyFile := complexFile, pyFns := ["_Py_rc_quot"]
    statement := "For every float and complex, _Py_rc_quot sets EDOM exactly as smithRcQuot and returns its quotient up to the choice of NaN: Smith's algorithm on fabs of the divisor's parts with the real dividend a in a / den and (-a * ratio) / den (or (a * ratio) / den and -a / den), 0j with EDOM for a zero divisor, nan+nanj for a NaN divisor part, and for a finite a over a divisor with an infinite part, when both parts are NaN, 0.0 * (a * x) and 0.0 * (-a * y) with x, y the boxed divisor."
    source := "complexobject.c:265-304 (\"an equivalent of _Py_c_quot() function, when 1st argument is real, comment at :263\"); C11 Annex G.5.2"
    status := .proven, prop := ``ComplexRcQuotWhole, thm := some ``complexRcQuotWhole_proven
    notes := "1.0 / complex(1e200, 1e200) is 5e-201-5e-201j where the textbook formula gives 0j (smithRc_scale_witness); -0.0 / complex(1, 0) is complex(-0.0, 0.0) while complex(-0.0, 0.0) / complex(1, 0) is 0j, so it is not _Py_c_quot with a zero imaginary part; 1.0 / complex(inf, nan) is complex(0.0, -0.0) only through the recovery (smithRc_twin_recovery_witness). All checked on 3.15.2." },
  { id := "complex-format-exact", pyFile := complexFile, pyFns := ["complex___format___impl"]
    statement := "format(z, '') is str(z) whatever str does for z's type; any other spec written from its fields is parsed with default alignment '>' and formatted by format_complex_internal for the types '' e E f F g G n, and raises the unknown-type ValueError otherwise; and a spec with no type, precision, sign or width gives repr(z)."
    source := "complexobject.c:914-929; Objects/unicode_formatter.c:1778-1790, :1929-1964"
    status := .proven, prop := ``ComplexFormatExact, thm := some ``complexFormatExact_proven },
  { id := "pystrtod-case-insensitive-match", pyFile := strtodFile, pyFns := ["case_insensitive_match"]
    statement := "case_insensitive_match(s, t) is true exactly when the lowered prefix of s spells t."
    source := "Comment at pystrtod.c:9-10"
    status := .proven, prop := ``CaseInsensitiveMatch, thm := some ``caseInsensitiveMatch_proven },
  { id := "pystrtod-parse-inf-or-nan", pyFile := strtodFile, pyFns := ["_Py_parse_inf_or_nan"]
    statement := "_Py_parse_inf_or_nan returns -1.0 with the end at the start, or an infinity or NaN with the end past the start."
    source := "Comment at pystrtod.c:22-26"
    status := .proven, prop := ``ParseInfOrNan, thm := some ``parseInfOrNan_proven },
  { id := "pystrtod-ascii-strtod-fallback", pyFile := strtodFile, pyFns := ["_PyOS_ascii_strtod"]
    statement := "_PyOS_ascii_strtod keeps a _Py_dg_strtod result that consumed input, and otherwise tries inf and nan."
    source := "Comment at pystrtod.c:107-109"
    status := .proven, prop := ``AsciiStrtodFallback, thm := some ``asciiStrtodFallback_proven },
  { id := "pystrtod-string-to-double", pyFile := strtodFile, pyFns := ["PyOS_string_to_double"]
    statement := "With endptr NULL, PyOS_string_to_double succeeds only when the conversion consumed input and stopped at the NUL."
    source := "Comment at pystrtod.c:279-281"
    status := .proven, prop := ``StringToDoubleContract, thm := some ``stringToDoubleContract_proven },
  { id := "pystrtod-underscores", pyFile := strtodFile, pyFns := ["_Py_string_to_number_with_underscores"]
    statement := "With no underscore the input reaches the inner conversion untouched, a successful scan removes exactly the underscores, and a leading underscore raises ValueError."
    source := "Comment at pystrtod.c:333-343; PEP 515"
    status := .proven, prop := ``UnderscoreRule, thm := some ``underscoreRule_proven }
]

end PyLean.Binary64
