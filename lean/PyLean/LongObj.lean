import PyLean.Registry
import PyLean.LongObj.Diff
import PyLean.LongObj.EntriesArith
import PyLean.LongObj.EntriesConv
import PyLean.LongObj.Methods
import PyLean.LongObj.Conv2
import PyLean.LongObj.IntNew
import PyLean.LongObj.EntriesComplex
import PyLean.LongObj.LongFloat
import PyLean.LongObj.EntriesStr
import PyLean.LongObj.Binop
import PyLean.LongObj.SignApi
import PyLean.LongObj.Compare
import PyLean.LongObj.AsByteArrayProof
import PyLean.LongObj.NativeBytesProof
import PyLean.LongObj.RoundNear
import PyLean.LongObj.PowObj

/-!
All of `Objects/longobject.c`, `Objects/boolobject.c`, `Objects/complexobject.c`, CPython 3.15.2.

Digit-level model: `LongObj/Digits.lean` (vectors, C widths, the sign-magnitude object),
`AddSub`, `Mul`, `Karatsuba`, `Knuth`, `Div`, `DivOps`, `Shift`, `Bitwise`, `Pow`.
Conversions and methods: `Conv`, `Conv2`, `Methods`, `IntNew`, `BoolObj`, `LongFloat`.
String conversion and `_pylong`: `Format`, `FromString`, `Pylong*`. Complex: `Complex*`.
Registry statements: `LongObj/Props.lean`; entries in `LongObj/Entries*.lean`.
Difftests: `difftest/longobj_diff.py`, `longobj_str_diff.py`, `longobj_complex_diff.py`.
-/

namespace PyLean.LongObj

open PyLean.Registry


def entriesSign : List Entry := [
  { id := "longobj-sign-api-agree", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_GetSign", "PyLong_IsPositive", "PyLong_IsNegative", "PyLong_IsZero"]
    statement := "PyLong_GetSign gives the sign of the value and PyLong_IsPositive/IsNegative/IsZero agree with it for every int; every other object makes all four raise TypeError."
    source := "the implementation disagreeing with itself (method vs equivalent method)", status := .proven
    prop := ``SignApi.SignApiAgree, thm := some ``SignApi.signApiAgree_proven
    notes := "Checked through _testcapi.pylong_* on 3.15.2. PyLong_GetSign's message says 'expect int', the others 'expected int'." }
]

def entriesCompare : List Entry := [
  { id := "longobj-compare", pyFile := "Objects/longobject.c", pyFns := ["long_compare"]
    statement := "long_compare(a, b) is negative exactly when a < b, zero exactly when a == b and positive exactly when a > b, for all ints of every size, on the compact path and on the digit path."
    source := "comment at longobject.c:3600-3602", status := .proven
    prop := ``LongCompareExact, thm := some ``longCompareExact_proven },
  { id := "longobj-richcompare", pyFile := "Objects/longobject.c", pyFns := ["long_richcompare", "long_compare"]
    statement := "For two ints, each of <, <=, ==, !=, >, >= gives the comparison of the values (through the identity shortcut or long_compare); a non-int operand on either side gives NotImplemented."
    source := "stdtypes: comparisons; CHECK_BINOP at longobject.c:1843-1847", status := .proven
    prop := ``LongRichcompareExact, thm := some ``longRichcompareExact_proven
    notes := "Smoke-tested through int.__lt__ ... int.__ge__ on 3.15.2, with bool and int subclasses, float and str operands, and the same object on both sides." },
  { id := "longobj-negate", pyFile := "Objects/longobject.c", pyFns := ["_PyLong_Negate"]
    statement := "_PyLong_Negate gives the canonical object of -v; a shared object (a cached small int) is never modified in place but replaced through _PyLong_FromSTwoDigits."
    source := "comment at longobject.c:353-354", status := .proven
    prop := ``LongNegateExact, thm := some ``longNegateExact_proven
    notes := "longNegate_fst shows that on every caller's argument the result is Long.flip, which is how the models of long_mul, long_divrem and long_rem write the call." },
  { id := "longobj-divmod-near", pyFile := "Objects/longobject.c", pyFns := ["_PyLong_DivmodNear"]
    statement := "_PyLong_DivmodNear raises TypeError('non-integer arguments in division') for a non-int argument and ZeroDivisionError for b == 0, and otherwise returns (q, r) with a == q*b + r, 2*abs(r) <= abs(b) and q even on a tie, for every sign of a and b."
    source := "comment at longobject.c:6112-6115", status := .proven
    prop := ``DivmodNearExact, thm := some ``divmodNearExact_proven
    notes := "Smoke-tested through ctypes on 3.15.2 against the Python reference in the comment at :6127-6137, 300k cases with negative divisors. The fix-up is MathInt.divmodNear, a value-level mirror of :6146-6185." },
  { id := "longobj-int-round", pyFile := "Objects/longobject.c", pyFns := ["int___round___impl"]
    statement := "round(x, ndigits) for an int returns x for None; ndigits goes through _PyNumber_Index (an int directly, another object's __index__, whose exception or TypeError passes through); the value is the multiple of 10**-ndigits nearest x, ties to even, and x for ndigits >= 0."
    source := "built-in round() docs", status := .proven
    prop := ``IntRoundExact, thm := some ``intRoundExact_proven },
  { id := "longobj-pow-obj", pyFile := "Objects/longobject.c", pyFns := ["long_pow"]
    statement := "pow(v, w, x) for ints gives NotImplemented for a non-int base or exponent and for a modulus that is neither an int nor None; with no modulus a negative exponent goes to float_pow and otherwise the result is exactly v**w on all three exponentiation paths; with a modulus, ValueError for x == 0, the Python remainder of v**w by x for w >= 0, and MathInt.powMod for every argument."
    source := "built-in pow() docs; CHECK_BINOP at longobject.c:1843-1847", status := .proven
    prop := ``LongPowExact, thm := some ``longPowExact_proven
    notes := "Smoke-tested on 3.15.2 through int.__pow__: float and str operands and a float modulus give NotImplemented, pow(2, -1) is 0.5, pow(2, 3, 0) raises. The float_pow result itself is outside the integer model." },
  { id := "longobj-as-byte-array-stores", pyFile := "Objects/longobject.c", pyFns := ["_PyLong_AsByteArray"]
    statement := "For every v, n, prior buffer, byte order, signedness and with_exceptions: when v >= 0 or the conversion is signed, _PyLong_AsByteArray leaves exactly n bytes holding v mod 256**n in the requested order whether or not it succeeds, returns 0 exactly when v fits, and on failure sets OverflowError('int too big to convert') only with with_exceptions; a negative v converted unsigned leaves the buffer untouched and sets OverflowError(\"can't convert negative int to unsigned\") only with with_exceptions."
    source := "comment at longobject.c:1154-1157; int.to_bytes docs", status := .proven
    prop := ``AsByteArrayStores, thm := some ``asByteArrayStores_proven
    notes := "asByteArrayW mirrors :1108-1254 with the bounded store loop (:1164-1201, jump to Overflow at :1193) and the sign-extension tail; asByteArrayW_eq simulates it by MathInt.asByteArray. Rejected wrong functions (checked on 3.15.2 by calling _PyLong_AsByteArray through ctypes with both with_exceptions values, difftest fn nb_byte_array, and through PyLong_AsNativeBytes, which passes 0): stop storing at overflow (2**40+0x01020304 into 4 bytes leaves 04030201, not the 0xAA fill); raise when with_exceptions = 0 (AsNativeBytes returns 6 with no exception); bytes not reversed for big endian (0x01020304, flags 0, gives 01020304); store bytes for a negative unsigned conversion (buffer unchanged)." }
]

def entriesNative : List Entry := [
  { id := "longobj-as-native-bytes-exact", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_AsNativeBytes", "_resolve_endianness"]
    statement := "For every argument, buffer, n and flags: n < 0 is SystemError (:1293); a non-int without ALLOW_INDEX (or with flags == -1) is TypeError 'expect int, got T'; __index__'s failure passes through with the buffer untouched; a negative value with REJECT_NEGATIVE is ValueError; otherwise the return value is the size needed, at least 1, at most n exactly when the value fits (signed, or unsigned with UNSIGNED_BUFFER or -1), all n bytes hold the value mod 256**n in the resolved byte order (flags -1 or bit 2 native, else bit 1), and n == 0 leaves the buffer untouched and returns a size that fits."
    source := "C API docs: PyLong_AsNativeBytes", status := .proven
    prop := ``NativeBytesExact, thm := some ``nativeBytesExact_proven
    notes := "Little-endian build. asNativeBytes mirrors :1282-1463: the compact path through the 8-byte cv (take, or fill with 0xFF/0x00) and the slow path through _PyLong_AsByteArray(with_exceptions = 0) and the 0x80..00 / top-bit edge cases (:1422-1447). Rejected wrong functions, each checked on 3.15.2: ignore ALLOW_INDEX (flags 16 with __index__ gives 4; flags -1 gives TypeError 'expect int, got I'); return n on overflow (2**40+0x01020304 into 4 bytes gives 6); count 2**31 as fitting 4 signed bytes (gives 5, 4 with UNSIGNED_BUFFER); treat -2**31 as needing 5 (gives 4); OverflowError instead of ValueError under REJECT_NEGATIVE; return 0 for the n == 0 query (gives 13 for 2**100). Difftest difftest/longobj_native_diff.py." },
  { id := "longobj-fixed-width-exact", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_AsInt32", "PyLong_AsInt64", "PyLong_AsUInt32", "PyLong_AsUInt64"]
    statement := "For every argument and prior *result: __index__'s failure passes through and *result is unchanged; PyLong_AsInt32/AsInt64 succeed exactly on [-2**31, 2**31) / [-2**63, 2**63) storing the value; PyLong_AsUInt32/AsUInt64 raise ValueError('Cannot convert negative int') for a negative value and succeed exactly below 2**32 / 2**64; otherwise OverflowError('Python int too large to convert to C int32_t' etc.) with *result unchanged."
    source := "C API docs: PyLong_AsInt32", status := .proven
    prop := ``FixedWidthC, thm := some ``fixedWidthC_proven
    notes := "asFixedC mirrors LONG_TO_INT/LONG_TO_UINT (:6808-6824, :6836-6854) in their 3.15 form: PyLong_AsNativeBytes into a local with flags ALLOW_INDEX|NATIVE_ENDIAN (+UNSIGNED_BUFFER|REJECT_NEGATIVE), *result written only on success; the theorem goes through NativeBytesExact. Rejected wrong functions, each checked on 3.15.2: the 3.14 form writing the truncated value on overflow (AsInt32(2**31) leaves *result 7); no __index__ call (Idx with __index__ 5 stores 5; a raising __index__ passes KeyError through); off-by-one range (-2**31 succeeds, 2**32-1 succeeds for UInt32); OverflowError for a negative unsigned argument (ValueError)." },
  { id := "longobj-from-native-bytes-exact", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_FromNativeBytes", "PyLong_FromUnsignedNativeBytes", "_resolve_endianness"]
    statement := "For every buffer and flags: NULL is SystemError (:1470, :1492); the bytes are read big endian exactly when flags != -1 and flags % 4 == 0; PyLong_FromNativeBytes reads two's complement unless flags has UNSIGNED_BUFFER (-1 is signed), PyLong_FromUnsignedNativeBytes always unsigned; and what PyLong_AsNativeBytes writes for a value that fits is read back as that value with the same flags."
    source := "C API docs: PyLong_FromNativeBytes; round-trip with PyLong_AsNativeBytes", status := .proven
    prop := ``FromNativeBytesExact2, thm := some ``fromNativeBytesExact2_proven
    notes := "Little-endian build. Rejected wrong functions, each checked on 3.15.2: treat flags 2 as big endian (b'\\x01\\x02' with flags 2 gives 513, as with 1 and 3; flags 0 gives 258); signed regardless of UNSIGNED_BUFFER (b'\\xff' with flags 4 gives 255, with -1 gives -1); PyLong_FromUnsignedNativeBytes signed (gives 255); accept NULL (SystemError naming :1470)." }
]

def entries : List Entry := entriesArith ++ entriesConv ++ entriesMethods ++ entriesConv2 ++ entriesIntNew ++ entriesComplex ++ entriesFloat ++ entriesStr ++ entriesBinop ++ entriesSign ++ entriesCompare ++ entriesNative

end PyLean.LongObj
