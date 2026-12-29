import PyLean.Registry
import PyLean.MathInt.Diff
import PyLean.MathInt.Model
import PyLean.MathInt.IntOps
import PyLean.MathInt.Errors
import PyLean.MathInt.Divmod
import PyLean.MathInt.Round
import PyLean.MathInt.Pow
import PyLean.MathInt.Comb
import PyLean.MathInt.Factorial
import PyLean.MathInt.Isqrt
import PyLean.MathInt.Bytes
import PyLean.MathInt.Gcd
import PyLean.MathInt.Lehmer
import PyLean.MathInt.IntArgWrong
import PyLean.MathInt.IntExec
import PyLean.MathInt.FltClassify
import PyLean.MathInt.FltFrexp
import PyLean.MathInt.FltFloor
import PyLean.MathInt.FltWrap
import PyLean.MathInt.FltLogProps
import PyLean.MathInt.FltNext
import PyLean.MathInt.NextMend
import PyLean.MathInt.FltFma
import PyLean.MathInt.FltHypot
import PyLean.MathInt.FltGammaProps
import PyLean.MathInt.FltIsclose
import PyLean.MathInt.FltFmod
import PyLean.MathInt.FltPow
import PyLean.MathInt.FltProd
import PyLean.MathInt.FltOpen
import PyLean.MathInt.FltRemainder
import PyLean.MathInt.FltLogObj
import PyLean.MathInt.FltGammaVal
import PyLean.MathInt.FltHypotConv
import PyLean.MathInt.FltSinpi
import PyLean.MathInt.FltLgammaRefl
import PyLean.MathInt.FltFsumPaths
import PyLean.MathInt.CmathProps
import PyLean.MathInt.CmathWhole
import PyLean.MathInt.FltMinMax
import PyLean.MathInt.FltSumprodProps
import PyLean.MathInt.FltEft
import PyLean.MathInt.FltTriple
import PyLean.MathInt.FltWhole
import PyLean.MathInt.FltExec
import PyLean.MathInt.FltSumprodInt
import PyLean.MathInt.FltGammaWhole
import PyLean.MathInt.FltLanczos
import PyLean.MathInt.FltFsumWhole
import PyLean.MathInt.FltNormWhole

/-!
Integer functions of `math.integer` (`Modules/mathintegermodule.c`, re-exported by
`math`) and the related `int` operations of `Objects/longobject.c`, CPython 3.15.2.

The float functions of `Modules/mathmodule.c` are in `MathInt/Flt*.lean`: the model in
`FltBase` (argument objects with fallible `__float__`/`__index__`, `errno`, `math_1`,
`math_1a`, `math_2`), `FltFns`, `FltLog`, `FltGamma`, `FltSum`; properties in the other
`Flt*` files. The transcendental C library functions are parameters of every property.
Difftest: `difftest/mathint_float_diff.py`.

Model: `MathInt/Model.lean` (isqrt, comb/perm, factorial, gcd/lcm with
`_PyLong_GCD`) and `MathInt/IntOps.lean` (three-argument pow, to_bytes /
from_bytes at the 30-bit digit level, divmod with its fast path and the
`_pylong` twin, round). Difftest: `difftest/mathint_diff.py`.

No defect was found: every C fast path examined (the uint64 odd-part tables
and loops of `perm_comb_small`, the uint32 `_approximate_isqrt`, the
unsigned-long tight loop of `factorial_partial_product`, the byte/digit
packing of `_PyLong_AsByteArray` / `_PyLong_FromByteArray`) is proven exact
for all inputs, and so is Lehmer's step in `_PyLong_GCD` (`MathInt/Lehmer.lean`).
-/

namespace PyLean.MathInt

open PyLean.Registry

def entries : List Entry := [
  { id := "mathint-fsum-correctly-rounded", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.fsum"]
    statement := "For every list of finite floats, math.fsum returns the exact sum rounded once (a zero for an exact zero sum) or raises OverflowError('intermediate overflow in fsum')."
    source := "Doc/library/math.rst: fsum (\"Return an accurate floating-point sum\"); the msum comment at mathmodule.c:1239-1267", status := .open
    prop := ``FsumCorrectlyRounded
    notes := "Open: needs the invariant that the partials stay non-overlapping and sum exactly (Shewchuk) and the half-even correction of :1371-1383. The building blocks are proven in MathInt/FltEft.lean (each inner step x = hi + lo is Fast2Sum after the swap of :1311-1313, exact by fts when hi is finite; add_err: the error of a rounded sum is a double); missing is the nonoverlap invariant over the partials list (each partial's lowest set bit above the next's highest) and the argument that sum_exact (:1361-1370) plus the correction yields the correctly rounded total. Smoke-tested on 100000 random lists against Fraction sums; the model agrees with CPython in the difftest." },
  { id := "mathint-fsum-realloc", pyFile := "Modules/mathmodule.c"
    pyFns := ["_fsum_realloc"]
    statement := "_fsum_realloc(n, m) doubles the capacity and fails with MemoryError('math.fsum partials') exactly when n >= 2m or 2m >= PY_SSIZE_T_MAX / 8 (allocator failure not modelled); and math.fsum over fewer than 2**59 items never raises that MemoryError itself, because at most one partial per item is kept and the array is grown only when full."
    source := "mathmodule.c:1211-1237 (\"Extend the partials array p[] by doubling its size.\" at :1211) and the call site else if (n >= m && _fsum_realloc(&p, n, ps, &m)) at :1340", status := .proven
    prop := ``FsumReallocWhole, thm := some ``fsumReallocWhole_proven
    notes := "MathInt/FltWhole.lean. Rejected wrong functions: no size check (accepts n >= 2m); a check against PY_SSIZE_T_MAX instead of PY_SSIZE_T_MAX / sizeof(double) (2**62 accepted); tripling instead of doubling; and an fsum that grows only past m (the n == m case) fails CapInv. Awaiting re-review." },
  { id := "mathint-dl-fast-sum", pyFile := "Modules/mathmodule.c"
    pyFns := ["dl_fast_sum"]
    statement := "Under its assert fabs(a) >= fabs(b): hi is a + b rounded; for finite a, either hi is finite and lo is finite with hi + lo == a + b exactly (Fast2Sum), or hi overflowed and lo == -hi; for infinite a, lo is a NaN."
    source := "mathmodule.c:95-103 (\"Algorithm 1.1. Compensated summation of two floating-point numbers.\" at :98, assert(fabs(a) >= fabs(b)) at :99)", status := .proven
    prop := ``DlFastSumExact, thm := some ``dlFastSumExact_proven
    notes := "MathInt/FltEft.lean, from Sterbenz's lemma and the representability of a rounding error (add_err). Rejected wrong functions: lo = 0 (fails exactness at 1 + 2**-60), lo = b - (hi - a) computed as (a - hi) + b with a different rounding on overflow (lo would not be -hi), and lo = a + b - hi in one rounding (not -hi on overflow). Awaiting re-review." },
  { id := "mathint-dl-sum-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["dl_sum"]
    statement := "For every pair of doubles: hi is the C sum a + b; when a, b, hi and z = hi - a are finite, lo is finite and hi + lo == a + b exactly (Knuth's TwoSum); z is finite whenever |b| <= |a|, and hi and z are both finite whenever |a| + |b| is below the overflow limit; in every other case (NaN or infinite input, hi overflowing, or z overflowing as in dl_sum(-3*2**970, DBL_MAX)) lo is a NaN."
    source := "mathmodule.c:105-113 (\"Algorithm 3.1 Error-free transformation of the sum\" at :108)", status := .proven
    prop := ``DlSumWhole, thm := some ``dlSumWhole_proven
    notes := "MathInt/FltEft.lean (twoSumG, dlSumExact_proven). Rejected wrong functions: Fast2Sum without the swap (inexact for |b| > |a|, e.g. 2**-60 + 1), lo always finite (refuted by dlSumFiniteLo_refuted), and lo = 0. Awaiting re-review." },
  { id := "mathint-dl-sum-finite-lo", pyFile := "Modules/mathmodule.c"
    pyFns := ["dl_sum"]
    statement := "Whenever a, b and a + b are finite, dl_sum(a, b).lo is finite."
    source := "mathmodule.c:105-113 and the float path of math_sumprod (:2253-2311), which checks only isfinite(new_flt_total.hi) (:2284)", status := .refuted
    prop := ``DlSumFiniteLo, thm := some ``dlSumFiniteLo_refuted
    bug := some "mathint-sumprod-float-path-nan"
    notes := "Counterexample dl_sum(-3*2**970, DBL_MAX): z = x - a is exactly the overflow threshold DBL_MAX + 2**970 and rounds to inf; lo = inf - inf." },
  { id := "mathint-dl-mul", pyFile := "Modules/mathmodule.c"
    pyFns := ["dl_mul"]
    statement := "For finite x and y: hi is x * y rounded; if hi is finite, lo is finite and equals fma(x, y, -hi) = (x*y - hi) rounded, which is exact (hi + lo == x*y) exactly when that error is a double, in particular when the exponents of the lowest set bits of x and y sum to at least -1074; if hi overflowed, lo == -hi. With an infinite or NaN operand lo is a NaN."
    source := "mathmodule.c:115-124 (\"Algorithm 3.5. Error-free transformation of a product\", the fma branch compiled when UNRELIABLE_FMA is 0)", status := .proven
    prop := ``DlMulExact, thm := some ``dlMulExact_proven
    notes := "MathInt/FltEft.lean (mul_err; dlMulNonFinite_proven, entry mathint-dl-mul-nonfinite, covers the non-finite operands). Platform: the Dekker-split branch for UNRELIABLE_FMA (:126-161) is not compiled on x86-64/aarch64 builds. Rejected wrong functions: lo = 0, lo = x*y - hi in two roundings (fl(fl(x*y) - hi) is 0), and an always-exact claim (false when the error underflows, e.g. 2**-600 * (1 + 2**-52) squared)." },
  { id := "mathint-dl-mul-nonfinite", pyFile := "Modules/mathmodule.c"
    pyFns := ["dl_mul"]
    statement := "dl_mul with an infinite or NaN operand has a NaN lo."
    source := "mathmodule.c:117-124", status := .proven
    prop := ``DlMulNonFinite, thm := some ``dlMulNonFinite_proven },
  { id := "mathint-tl-fma", pyFile := "Modules/mathmodule.c"
    pyFns := ["tl_fma"]
    statement := "tl_fma(x, y, total) on every input, with pr = dl_mul(x, y) and sm, r1, r2 its three dl_sums: the new hi is total.hi + fl(x*y) in C arithmetic; when all three dl_sums are in their exact case (TwoSumOk: both operands, their sum and z = sum - a finite), new.hi, new.lo, r1.lo and r2.lo are finite, new.hi = fl(total.hi + pr.hi), new.lo = fl(fl(total.lo + pr.lo) + sm.lo), each dl_sum is exact so new.hi + new.lo + r1.lo + r2.lo == total.hi + total.lo + pr.hi + pr.lo, and new.tiny == (total.tiny + r1.lo) + r2.lo in C arithmetic; when any of the three is not, new.tiny is a NaN, and new.lo too when the first (sm) is not, even if new.hi is finite; the exact case holds for finite x, y, total.hi, total.lo whose product error is a double (then pr.hi + pr.lo == x*y) and |hi| + 2|lo| + 4|x*y| below the overflow limit."
    source := "mathmodule.c:171-180 (\"Algorithm 5.10 with SumKVert for K=3\" at :174; sm, r1, r2 at :176-178, the result at :179)", status := .proven
    prop := ``TlFmaWhole, thm := some ``tlFmaWhole_proven
    notes := "MathInt/FltTriple.lean, from DlSumWhole for each dl_sum (no hypotheses on the inputs; the overflowing case is stated, not assumed away). Rejected wrong functions: skipping the third dl_sum and returning {sm.hi, r1.hi, (tiny + sm.lo) + r1.lo} (new.lo = r1.hi is not fl(r1.hi + sm.lo), e.g. x = 1.0, y = 2**-53, total = (1.0, 2**-60, 0): sm.lo = 2**-53 is not absorbed, and the four-term identity fails since r2.lo != sm.lo); tiny = tiny + (r1.lo + r2.lo) (breaks new.tiny == (tiny + r1.lo) + r2.lo when tiny + r1.lo rounds); sm by Fast2Sum without the swap (inexact when |pr.hi| > |total.hi|, e.g. total.hi = 0.5, x*y = 2**53 + 2: the identity fails); replacing a NaN lo or tiny by 0.0 when a dl_sum overflows (fails the NaN conjuncts, e.g. total.hi = -3*2**970, x*y = DBL_MAX); a NaN lo whenever |hi| is near overflow although the sums are exact (fails the exact case, e.g. total = (DBL_MAX, 0, 0), x*y = -1.0). Platform: + and - follow the x86-64 SSE2 NaN rules (x86Add, x86Sub). Awaiting re-review." },
  { id := "mathint-tl-to-d", pyFile := "Modules/mathmodule.c"
    pyFns := ["tl_to_d"]
    statement := "tl_to_d(total) on every input, with last = dl_sum(total.lo, total.hi): when that dl_sum is in its exact case (lo, hi, fl(lo + hi) and z finite), last.hi = fl(lo + hi) is finite, last.lo is finite with last.hi + last.lo == hi + lo exactly, and the result is (tiny + last.lo) + last.hi in C arithmetic; otherwise the result is a NaN, the x86-64 default NaN (sign bit set) whenever tiny, lo and hi are each a non-NaN or that default NaN (as in sumprod([-3*2.0**970, DBL_MAX], [1.0, 1.0]), where lo is a NaN and hi finite); the exact case holds for finite lo and hi with |lo| + |hi| below the overflow limit."
    source := "mathmodule.c:182-187", status := .proven
    prop := ``TlToDWhole, thm := some ``tlToDWhole_proven
    notes := "MathInt/FltTriple.lean. Rejected wrong functions: returning hi when lo is not finite (fails the NaN conjunct at total = (1.0, nan, 0.0)); returning 0.0 or hi near overflow (fails the exact case at total = (DBL_MAX, 0.0, 0.0), which gives DBL_MAX); hi + lo + tiny left to right (differs at sumprod([1.0, 2.0**-53, 2.0**-200], [1.0]*3)); adding tiny after last.hi; a NaN with the sign bit clear for the overflowing case (math.copysign(1.0, sumprod([-3*2.0**970, DBL_MAX], [1.0, 1.0])) is -1.0 on the x86-64 build). Awaiting re-review." },
  { id := "mathint-sumprod-float-path", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_sumprod_impl"]
    statement := "math.sumprod(p, q), for iterators that may raise at their end: (1) over pairs the float path takes (float/float, float/int, int/float, float/bool, bool/float, the int converted by PyLong_AsDouble), at least one, with every new hi finite, the iterators' error, else 0 + tl_to_d(total) for the tl_fma fold over the converted doubles; (2) if after such pairs (possibly none) a pair the path takes gives a new hi that is not finite, 0 + tl_to_d(total) (or 0 if no pair was taken) is handed to the generic loop total = total + p_i * q_i, which restarts at that pair with the same iteration and length check; (3) likewise at a pair the path does not take (anything else, or an int too large for a float) after at least one it took; (4) when TlFmaExact's hypotheses hold at every step of an all-float list, the fold's hi and lo are finite and hi + lo + sum(es) == sum(p_i*q_i) exactly for finite doubles es whose left-to-right C sum from 0.0 is tiny. Platform: C + and - follow the x86-64 SSE2 NaN rules (x86Add, x86Sub)."
    source := "mathmodule.c:2253-2311 (the float path: the pair kinds at :2259-2282, the isfinite(new_flt_total.hi) check at :2284, finalize_flt_path at :2293-2310 with \"We're finished, overflowed, have a non-float, or got a non-finite value\" at :2294), the generic step at :2318-2326, and Doc/library/math.rst sumprod (\"For float and mixed int/float inputs, the intermediate products and sums are computed with extended precision.\")", status := .proven
    prop := ``SumprodFloatPath, thm := some ``sumprodFloatPath_proven
    notes := "MathInt/FltTriple.lean; the value of tl_fma and tl_to_d is pinned by mathint-tl-fma and mathint-tl-to-d. Rejected wrong functions on 3.15.2: returning 0.0 for a mixed pair (sumprod([1.5], [2]) is 3.0 = 0 + tl_to_d(tl_fma(1.5, 2.0, tl_zero))); treating int/float pairs generically (sumprod([0.1]*10, [1]*10) is 1.0, a plain float loop gives 0.9999999999999999); a NaN, or dropping the float total, after an overflowing hi (sumprod([1e308, 1e308, -1e308], [1.0]*3) is inf = (0 + 1e308) + 1e308 + -1e308 in the generic loop); restarting the generic loop after the overflowing pair instead of at it; the plain float loop fl(fl(total + p*q)) (no error terms); a result without the int-start PyNumber_Add (returns -0.0 for an all -0.0 product list where CPython returns 0.0); and a fold that resets tiny per step. Awaiting re-review." },
  { id := "mathint-sumprod-int-handover", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_sumprod_impl"]
    statement := "math.sumprod(p, q), for iterators that may raise at their end, on every input that starts with pairs the C long path takes (possibly none; intRun mirrors :2207-2231), giving int_total t: (1) those pairs are exact ints and t is the exact sum of their products, within a C long; (2) at the end of the input: the iterators' error, else the int t; (3) then pairs the float path takes (float/float, float/int, int/float, float/bool, bool/float), at least one, every new hi finite, to the end: the iterators' error, else the float x86Add(float(t), tl_to_d(total)) with total the tl_fma fold from tl_zero over the converted doubles (the int total is added to 0 by finalize_int_path, then PyNumber_Add of that int and the float total converts the int with PyLong_AsDouble); (4) then such pairs (possibly none), then a pair the float path does not keep (not taken, or a non-finite new hi), which the int path does not take either when no float pair came between: the generic loop total = total + p_i * q_i restarts at that pair from the int t (no float pair between) or from the float x86Add(float(t), tl_to_d(total))."
    source := "mathmodule.c:2205-2326: the int path at :2207-2231, finalize_int_path at :2233-2250 (PyLong_FromLong(int_total) at :2237, PyNumber_Add at :2241, Py_SETREF at :2245), the float path at :2253-2291, finalize_flt_path at :2293-2310 (PyFloat_FromDouble(tl_to_d(flt_total)) at :2297, PyNumber_Add at :2301), the generic step at :2318-2326; Objects/floatobject.c:542-549 (float_add, CONVERT_TO_DOUBLE at :311-315)", status := .proven
    prop := ``SumprodIntPath, thm := some ``sumprodIntPath_proven
    notes := "MathInt/FltSumprodInt.lean; with mathint-sumprod-float-path (float pairs from the start) and mathint-sumprod-twin every input is covered. int_total is a C long, so its conversion to a double never overflows; an int too large for a float stops the int path (PyLong_AsLongAndOverflow, :2211-2218) and the float path (PyLong_AsDouble fails, :2268-2272 and :2275-2279), and its OverflowError comes from the generic loop, as conjunct 4 states (sumprod([3, 10**400], [1, 1.0]) raises OverflowError('int too large to convert to float') on 3.15.2). Rejected wrong functions on 3.15.2: dropping int_total when float pairs follow (sumprod([1, 1.5], [1, 1.0]) is 2.5, not 1.5); seeding the triple-length float total with int_total exactly instead of adding float(int_total) at the end (sumprod([2**53 + 1, 1.0], [1, 1.0]) is 9007199254740992.0, the exact sum 2**53 + 2 is 9007199254740994.0); handing the int total to the generic loop instead of the float path (sumprod([1, 1e16, 1.0, -1e16], [1, 1.0, 1.0, 1.0]) is 2.0, the generic loop gives 0.0); starting the generic loop after an int-path overflow from 0 instead of int_total (sumprod([2**62, 2**62, 1.5], [1, 1, 1.0]) is 9.223372036854776e+18). Awaiting re-review." },
  { id := "mathint-sumprod-float-no-nan", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_sumprod_impl", "dl_sum", "tl_fma", "tl_to_d"]
    statement := "For finite floats p and q of equal nonzero length, whenever every new hi is finite, math.sumprod(p, q) returns a non-NaN float."
    source := "mathmodule.c:2284 (the isfinite(new_flt_total.hi) check, the only fallback to the generic path for a pair the float path takes); Doc/library/math.rst sumprod", status := .refuted
    prop := ``SumprodFloatNoNaN, thm := some ``sumprodFloatNoNaN_refuted
    bug := some "mathint-sumprod-float-path-nan"
    notes := "sumprod([-3*2.0**970, DBL_MAX], [1.0, 1.0]) is nan on 3.15.2 and main; sum and fsum give 1.7976931348623155e+308." },
  { id := "mathint-remainder-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_remainder", "math.remainder"]
    statement := "math.remainder(x, y) on all floats: exact IEEE remainder for finite x and finite nonzero y (a zero result has x's sign); ValueError('math domain error') for finite x with y == 0 and for infinite x with non-NaN y; x when x is a NaN, else y when y is a NaN; x for finite x and infinite y."
    source := "mathmodule.c:530-618 and Doc/library/math.rst remainder (\"remainder(x, math.inf) is x for any finite x, and remainder(x, 0) and remainder(math.inf, x) raise ValueError for any non-NaN x\")", status := .proven
    prop := ``RemainderWhole, thm := some ``remainderWhole_proven
    notes := "MathInt/FltWhole.lean, on top of remainderExact_proven and math2Rules_proven. Rejected wrong functions: fmod (not nearest; remainder(3, 2) is -1.0), returning NaN for (finite, inf) instead of x, returning x for (inf, y) instead of raising, and returning the first NaN argument's payload from y before x. Awaiting re-review." },
  { id := "mathint-loghelper-int-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["loghelper_int"]
    statement := "loghelper_int(n, func) for every int n and C function func: ValueError('expected a positive input') for n <= 0; func(float(n)) when float(n) is finite; otherwise, with b the bit length of n and x = n / 2**b rounded (0.5 <= x <= 1), fma(func(2.0), b, func(x)), or fma(func(2.0), b + 1, func(0.5)) when x rounded up to 1.0 (_PyLong_Frexp)."
    source := "mathmodule.c:1582-1612 (\"Value is ~= x * 2**e, so the log ~= log(x) + log(2) * e\") and _PyLong_Frexp, Objects/longobject.c", status := .proven
    prop := ``LoghelperIntWhole, thm := some ``loghelperIntWhole_proven
    notes := "MathInt/FltWhole.lean; pins the mantissa the review found ignored. Rejected wrong functions: fma(func(2.0), b, func(1.0)) (ignores the mantissa), using b instead of b + 1 after the round-up to 1.0, and converting with truncation instead of round-half-even. Awaiting re-review." },
  { id := "mathint-math-exec", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_exec"]
    statement := "import math: raises the error of importing _math_integer, else the first error (in the order comb, factorial, gcd, isqrt, lcm, perm) of getting those names from it, else the error of storing sys.modules['math.integer']; otherwise adds pi, e, tau, inf, nan, comb, factorial, gcd, isqrt, lcm, perm, integer in that order, integer being the _math_integer module, and sets sys.modules['math.integer'] to that same module; pi, e and tau are the doubles every rational within 10**-17 of the C literals rounds to (884279719003555/2**48, 6121026514868073/2**51, and exactly 2*pi), inf is +inf and nan is a NaN with the sign bit clear."
    source := "mathmodule.c:2998-3045 (the constants at :3002-3017, PyImport_ImportModule at :3019-3022, IMPORT_FROM_INTMATH at :3023-3036, _PyImport_SetModuleString(\"math.integer\", intmath) at :3037-3040, the integer attribute at :3041-3043), Python/import.c:248-254, Include/pymath.h:15, :24, :29", status := .proven
    prop := ``MathExecWhole, thm := some ``mathExecWhole_proven
    notes := "MathInt/FltExec.lean. 3.15 added the _math_integer import, the math.integer attribute and the sys.modules['math.integer'] entry (3.14.7 stopped after nan). Smoke-tested on 3.15.2: sys.modules['math.integer'] is math.integer, an earlier sys.modules['math.integer'] is overwritten, and a planted sys.modules['_math_integer'] without gcd makes import math raise AttributeError(\"module 'fake' has no attribute 'gcd'\") and leaves no math.integer entry. Scope: PyModule_Add/PyFloat_FromDouble allocation failure is not modelled; module objects by identity. Rejected wrong functions: no sys.modules registration (dropping :3037-3040; sysModules would be empty); registering under 'integer' or '_math_integer'; ignoring a failed registration; skipping a missing attribute instead of raising, or checking the registration before the attributes (a planted module without gcd and a failing store would give the store's error); the 3.14.7 body (no integer, comb, ...); tau = pi; nan = Py_NAN with its sign (math.copysign(1, math.nan) is 1.0 on 3.15.2). Awaiting re-review." },
  { id := "mathint-cmath-special-type", pyFile := "Modules/cmathmodule.c"
    pyFns := ["special_type"]
    statement := "For every double d, special_type(d) is ST_NAN exactly for a NaN, ST_PINF and ST_NINF exactly for +inf and -inf, ST_PZERO and ST_NZERO exactly for +0.0 and -0.0, and ST_POS and ST_NEG exactly for the other finite numbers by sign."
    source := "cmathmodule.c:105-113 (the enum's comments) and :117-140", status := .proven
    prop := ``SpecialTypeDoc, thm := some ``specialTypeDoc_proven
    notes := "The index that selects the special-value tables of every cmath function (SPECIAL_VALUE, :142-147) and of rect." },
  { id := "mathint-cmath-err-glue", pyFile := "Modules/cmathmodule.c"
    pyFns := ["if", "math_error"]
    statement := "The Py_complex_protected return conversion raises ValueError('math domain error') exactly for errno EDOM and OverflowError('math range error') exactly for ERANGE, and returns the result for any other errno, 0 included; math_error raises the same two exceptions for EDOM and ERANGE and ValueError from PyErr_SetFromErrno for any other errno."
    source := "cmathmodule.c:36-46 (the return converter, generated at clinic/cmathmodule.c.h:37-47) and :979-989 (math_error)", status := .proven
    prop := ``CmathErrGlue, thm := some ``cmathErrGlue_proven
    notes := "The two inventory rows named `if` are the EDOM and ERANGE branches of the converter at :37-40 and :41-44. Twin difference on record: an unexpected errno is ignored by the converter but raised by math_error." },
  { id := "mathint-cmath-phase-polar", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.phase", "cmath.polar"]
    statement := "For every C atan2 following C99 Annex F (no errno, no infinity, a NaN only from a NaN argument), cmath.phase(z) == math.atan2(z.imag, z.real) for every z; for any atan2, phase raises math_error() exactly when atan2 sets errno; and cmath.polar(z) is (abs(z), atan2(z.imag, z.real)) when abs(z) returns, OverflowError('math range error') when abs raises OverflowError, ignoring atan2's errno."
    source := "Doc/library/cmath.rst: phase (\"phase(z) is equivalent to math.atan2(z.imag, z.real)\"), polar (\"polar(z) is equivalent to (abs(z), phase(z))\"); cmathmodule.c:1001-1039", status := .proven
    prop := ``PhasePolar, thm := some ``phasePolar_proven
    notes := "glibc's atan2 is not Annex-F-clean here: it sets ERANGE when the result underflows to 0, and then phase raises; see mathint-cmath-phase-atan2-c23. polar's message on overflow differs from abs()'s ('absolute value too large')." },
  { id := "mathint-cmath-phase-atan2-c23", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.phase"]
    statement := "For every C atan2 that C23 allows (errno 0, or ERANGE with a result below DBL_MIN in magnitude), cmath.phase(z) == math.atan2(z.imag, z.real) for every complex z."
    source := "Doc/library/cmath.rst: phase (\"phase(z) is equivalent to math.atan2(z.imag, z.real)\"); C23 7.12.4.4 (range error on underflow)", status := .refuted
    prop := ``PhaseAtan2C23, thm := some ``phaseAtan2C23_refuted
    bug := some "mathint-cmath-phase-underflow"
    notes := "cmath.phase(complex(1e300, 1e-300)) raises OverflowError('math range error') on python3 3.15.2 (glibc) while math.atan2(1e-300, 1e300) is 0.0: math_2's is_error ignores ERANGE below 1.5, cmath_phase_impl does not. cmath.polar of the same z returns (1e300, 0.0) since 3.15 resets errno after atan2." },
  { id := "mathint-cmath-rect", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.rect"]
    statement := "For every C cos and sin with cos(+-0) = 1 and sin(+-0) = +-0: cmath.rect(r, phi) for finite r and phi is complex(r*cos(phi), r*sin(phi)); for any cos and sin, rect raises ValueError('math domain error') exactly when r is nonzero, not a NaN and phi is infinite, and for an infinite r and finite nonzero phi returns the infinity with the signs of r*cos(phi) and r*sin(phi)."
    source := "Doc/library/cmath.rst: rect (\"equivalent to complex(r * math.cos(phi), r * math.sin(phi))\"); the 'spirit of C99' comment at cmathmodule.c:1041-1048; :1072-1123", status := .proven
    prop := ``RectDoc, thm := some ``rectDoc_proven
    notes := "The phi == 0 branch (:1097-1102, bpo-18513) computes (r, r*phi) and agrees with the general formula given Annex F's cos(0) and sin(+-0). Smoke-tested on python3 3.15.2 against complex(r*math.cos(phi), r*math.sin(phi)) on 100000 cases." },
  { id := "mathint-cmath-predicates", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.isfinite", "cmath.isnan", "cmath.isinf"]
    statement := "For every complex z: cmath.isnan(z) is math.isnan(z.real) or math.isnan(z.imag), cmath.isinf(z) is math.isinf(z.real) or math.isinf(z.imag), cmath.isfinite(z) is math.isfinite(z.real) and math.isfinite(z.imag), and cmath.isfinite(z) == (not cmath.isinf(z) and not cmath.isnan(z))."
    source := "Doc/library/cmath.rst: isfinite, isinf, isnan", status := .proven
    prop := ``CmathPredicates, thm := some ``cmathPredicates_proven },
  { id := "mathint-cmath-isclose", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.isclose"]
    statement := "cmath.isclose(a, b, rel_tol=rt, abs_tol=at) raises ValueError('tolerances must be non-negative') for a negative tolerance; otherwise numbers equal part by part are close, a number with an infinite part is close only to one equal part by part, and otherwise the result is abs(a-b) <= rt*abs(b) or abs(a-b) <= rt*abs(a) or abs(a-b) <= at, with abs the complex modulus _Py_c_abs computes, for every hypot."
    source := "the cmath.isclose docstring (\"the difference between them must be smaller than at least one of the tolerances\"; \"inf and -inf are only close to themselves\"); Doc/library/cmath.rst: isclose", status := .proven
    prop := ``CmathIsClose, thm := some ``cmathIsClose_proven
    notes := "Smoke-tested on python3 3.15.2 (100000 random pairs and tolerances). The docstring's 'NaN is not close to anything' fails with an infinite tolerance: mathint-cmath-isclose-nan." },
  { id := "mathint-cmath-isclose-nan", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.isclose"]
    statement := "For every C library and nonnegative tolerances, cmath.isclose(a, b) is False whenever a has a NaN part."
    source := "the cmath.isclose docstring and Doc/library/cmath.rst: \"NaN is not close to anything, even itself\"", status := .refuted
    prop := ``CmathIsCloseNaN, thm := some ``cmathIsCloseNaN_refuted
    bug := some "mathint-cmath-isclose-nan-inf-tol"
    notes := "cmath.isclose(complex(nan, 1e308), complex(0.0, -1e308), abs_tol=inf) is True: the imaginary difference overflows to inf and _Py_c_abs returns inf for (nan, inf). Needs an infinite tolerance; same overflow family as the closed (not planned) python/cpython#158697." },
  { id := "mathint-cmath-log", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.log"]
    statement := "For every c_log: cmath.log(x) is c_log(x), or math_error() when c_log sets errno; a base whose conversion raises raises that; a base whose c_log is +-0+-0j (base 1) gives ValueError('math domain error'); and when the base's c_log sets no errno and the division is not by zero, cmath.log(x, base) equals c_log(x) / c_log(base) as Python divides complex numbers, whatever errno c_log(x) left."
    source := "cmathmodule.c:955-974; Doc/library/cmath.rst: log", status := .proven
    prop := ``CmathLogBase, thm := some ``cmathLogBase_proven
    notes := "The last clause is the defect of mathint-cmath-log-base-domain: the errno of c_log(x) is overwritten by c_log(base). Smoke-tested on python3 3.15.2 against cmath.log(x)/cmath.log(base)." },
  { id := "mathint-cmath-log-base-domain", pyFile := "Modules/cmathmodule.c"
    pyFns := ["cmath.log"]
    statement := "For every c_log that does what CPython's c_log code fixes (c_log(0j) = (-inf, 0.0) with EDOM; errno 0 for every other finite argument): whenever cmath.log(x) raises ValueError, cmath.log(x, base) raises ValueError too, for every base."
    source := "Doc/library/cmath.rst: log (\"Returns the logarithm of x to the given base\"); the module's 'math domain error' for log(0); math.log(0, 2) raises ValueError", status := .refuted
    prop := ``CmathLogBaseDomain, thm := some ``cmathLogBaseDomain_refuted
    bug := some "mathint-cmath-log-base-errno"
    notes := "cmath.log(0) raises ValueError('math domain error') but cmath.log(0, 2) returns (-inf+nanj) on python3 3.15.2 and main: c_log(base) ends with errno = 0 (cmathmodule.c:636), erasing the EDOM c_log(x) set at :621, before the check at :971." },
  { id := "mathint-fsum-paths", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.fsum", "math_fsum"]
    statement := "For every NaN choice na of the platform's C + (the NaN an addition with an IEEE NaN result returns; IEEE 754 leaves its sign and payload unspecified) and every list of floats xs: fsum over an iterator that raises e after yielding xs raises e unless processing xs already raised OverflowError('intermediate overflow in fsum') or MemoryError('math.fsum partials'), which is raised instead; an item whose conversion raises after xs is handled the same way; and, assuming only that na returns a NaN, when xs contains an infinity or a NaN, fsum(xs) either raises one of those two errors or returns: ValueError('-inf + inf in fsum') when both infinities occur, else when a NaN occurs special_sum itself, 0.0 + x1 + x2 + ... over the non-finite items with the platform's + (a NaN), else the infinity that occurs; any two NaN choices give the same exception or results equal or both NaN; and with the pod's measured choice (a NaN xsave wins, quieted, else the NaN special_sum) fsum([-nan]) and fsum([1.0, -nan]) are -nan, fsum([-nan, nan]) is +nan, fsum([nan, -nan]) is -nan, and NaN payloads are kept and quieted."
    source := "mathmodule.c:1294-1306 (the loop, PyIter_Next and its error check at :1299-1303, ASSIGN_DOUBLE per item at :1305), :1323-1338 (special_sum, inf_sum, \"a nonfinite x could arise either as a result of intermediate overflow, or as a result of a nan or inf in the summands\" at :1325-1328, special_sum += xsave at :1336), :1347-1353 (\"-inf + inf in fsum\", special_sum returned at :1352); IEEE 754-2019 6.2.3 and 6.3 (NaN payload and sign of an operation's result)", status := .proven
    prop := ``FsumPaths, thm := some ``fsumPaths_proven
    notes := "MathInt/FltFsumPaths.lean, model in MathInt/FltSum.lean (cAdd, NaNPick, NanRule, podNa, fsumStep). special_sum += xsave and inf_sum += xsave are cAdd na: the IEEE sum F64.add when it is a number, else the platform's NaN na a b, with NanRule (the result is a NaN) the only hypothesis; the partials loop keeps F64.add because its NaNs are never observable (only isfinite(x) is read and the partials are reset). The proof shows special_sum and inf_sum are the C folds over the non-finite items (fold_special_eq), tracks them with SpecIs/InfIs (some NaN once a NaN or both infinities occurred, else exact), and shows the running x stays non-finite once xsave is (no swap: fabs(inf) < fabs(y) is false). The OverflowError alternative is real: fsum([inf, 1e308, 1e308]) and fsum([nan, 1e308, 1e308]) raise OverflowError on python3 3.15.2. podNa measured on the pod's python3 3.15.2 (x86-64) with struct bit dumps: fsum([-nan]) 0xfff8000000000000, fsum([nan, -nan]) -nan, fsum([-nan, nan]) +nan, fsum([0x7ff8000000000123, 0xfff8000000000456]) the second, fsum([0x7ff0000000000789]) 0x7ff8000000000789; IEEE 754 does not fix these, so the general conjuncts hold for every na and podNa is used only in the witnesses and the difftest. Rejected wrong functions: special_sum computed with F64.add (canonical +nan: fsum([-nan]) would be 0x7ff8000000000000; fails the third conjunct for na = podNa and the first witness); a special_sum that keeps its first NaN (fsum([-nan, nan]) would be -nan; fails the third witness and the third conjunct for podNa); special_sum = xsave instead of += (fsum([nan, inf]) would be inf; fails the third and fourth conjuncts); inf_sum += xsave for NaNs too (fsum([nan]) would raise ValueError; fails the third conjunct). Difftest seeds 137, 138 x 17000 compare fsum results bit for bit (NaN sign and payload included) against podNa, with signed, payload and signaling NaNs among infinities and finite values. Awaiting re-review." },
  { id := "mathint-remainder-exact", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_remainder"]
    statement := "For finite x and finite nonzero y, math.remainder(x, y) is exactly x - n*y with n the integer nearest x/y (ties to even), and a zero result has the sign of x."
    source := "Doc/library/math.rst: remainder (\"the result of this operation is always exactly representable\"); the comments at mathmodule.c:527-529, :545-563 and :578-601", status := .proven
    prop := ``RemainderExact, thm := some ``remainderExact_proven
    notes := "MathInt/FltRemainder.lean proves the comment's argument: with m = fmod(|x|, |y|) exact, c = |y| - m is compared with m; above the half c is exact by Sterbenz's lemma, below it either |y|/2 is a float or |y| is on the bottom grid and c is exact; at the tie |x| = (2k+1)m, so m lies on a grid where (2k+1)m has at most 53 bits and |x| - m, 0.5*(|x| - m), the fmod and the final subtraction are all exact. Smoke-tested on 200000 cases including ties." },
  { id := "mathint-prod-twin", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.prod", "_check_long_mult_overflow"]
    statement := "For every iterable (its iteration may fail after the items) and start, math.prod(iterable, start=start) equals functools.reduce(operator.mul, iterable, start) evaluated with PyNumber_Multiply: the C long fast path, the C double fast path and the hand-overs between them give exactly what the generic loop gives; in particular _check_long_mult_overflow never misses an overflow of the long product, for all long arguments."
    source := "Doc/library/math.rst: prod (\"Calculate the product of all the elements in the input iterable. The default start value for the product is 1.\"); the fast-path comments at mathmodule.c:2714-2717, :2764-2767", status := .proven
    prop := ``ProdTwin, thm := some ``prodTwin_proven
    notes := "Scope: items and start are ints, bools, floats, float subclasses, or objects without __mul__ (TypeError). The overflow check is proven sound with relative rounding-error bounds: whenever the long product wraps, the double product and the wrapped product differ by at least a quarter of the product, so 32*|diff| > |prod|." },
  { id := "mathint-pow-twin", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.pow"]
    statement := "For every C library pow that follows C99 Annex F on finite arguments (pow(1, y) = pow(x, ±0) = 1, the zero-base rules, no NaN and only range errno for a positive base, pow(-x, n) = ±pow(x, n) for integer n, NaN for a negative base and non-integer exponent) and all floats x, y: where x ** y returns a float, math.pow(x, y) returns the same float (or a NaN where that is a NaN); where x ** y returns a complex number or raises ZeroDivisionError, math.pow raises ValueError; where x ** y raises OverflowError, so does math.pow."
    source := "Doc/library/math.rst: pow (\"Exceptional cases follow the IEEE 754 standard as far as possible\"; the ValueError for a negative base and non-integer exponent; the 3.11 change for pow(±0.0, -inf)); the twin float_pow in Objects/floatobject.c", status := .proven
    prop := ``PowTwin, thm := some ``powTwin_proven
    notes := "The two functions special-case infinities, NaNs, zeros and negative bases with separate code (mathmodule.c:2376-2403 and floatobject.c:713-778); the proof checks every branch pair." },
  { id := "mathint-isclose-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.isclose"]
    statement := "isclose(a, b, rel_tol=rt, abs_tol=at) raises ValueError('tolerances must be non-negative') for a negative tolerance; with 0 <= rel_tol < 1 and abs_tol >= 0, a NaN is close to nothing, an infinity only to itself, finite a and b are close exactly when abs(a-b) <= max(rel_tol * max(abs(a), abs(b)), abs_tol) in Python float arithmetic, and isclose(a, b) == isclose(b, a); the defaults are rel_tol=1e-09, abs_tol=0.0."
    source := "Doc/library/math.rst: isclose (\"If no errors occur, the result will be: abs(a-b) <= max(rel_tol * max(abs(a), abs(b)), abs_tol)\"; \"rel_tol must be nonnegative and less than 1.0\"; NaN and inf rules)", status := .proven
    prop := ``IsCloseDoc, thm := some ``isCloseDoc_proven
    notes := "With rel_tol NaN the C test can be true through abs_tol while Python's max(nan, abs_tol) is nan; NaN tolerances are outside the documented range and excluded." },
  { id := "mathint-fmod-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.fmod"]
    statement := "For every argument object, fmod raises conversion errors in argument order; fmod(x, ±inf) is x for finite x; a NaN argument gives a NaN; fmod(inf, y) and fmod(x, 0) raise ValueError('math domain error') for non-NaN arguments; and for finite x and nonzero finite y the result r is finite, exactly x - n*y for an integer n, abs(r) < abs(y), and r has the sign of x (zeros included)."
    source := "Doc/library/math.rst: fmod (\"exactly (mathematically; to infinite precision) equal to x - n*y for some integer n such that the result has the same sign as x and magnitude less than abs(y)\")", status := .proven
    prop := ``FmodDoc, thm := some ``fmodDoc_proven
    notes := "The C fmod is the exact IEEE remainder-by-truncation (F64.fmod); the proof shows its exact value is representable." },
  { id := "mathint-modf-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.modf"]
    statement := "For every argument object, modf raises the conversion error; modf(nan) is (nan, nan); modf(±inf) is (±0.0, ±inf); for finite x it returns (f, i) with i the integer part of x (truncated toward 0), f + i == x exactly, abs(f) < 1, and both f and i carrying the sign of x, zeros included."
    source := "Doc/library/math.rst: modf (\"Return the fractional and integer parts of x. Both results carry the sign of x and are floats.\")", status := .proven
    prop := ``ModfDoc, thm := some ``modfDoc_proven },
  { id := "mathint-fma-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.fma"]
    statement := "For every argument object, math.fma raises conversion errors in argument order; for finite x, y, z it returns the exact x*y + z rounded once (+0.0 for an exact zero unless the product and z are both negative zeros) or raises OverflowError('overflow in fma') when that rounds to infinity; a NaN argument gives a NaN and never raises; otherwise an invalid operation (0*inf, or inf - inf between the product and z) raises ValueError('invalid operation in fma') and anything else returns the infinity of the right sign."
    source := "Doc/library/math.rst: fma (\"computed as though with infinite precision and range followed by a single round\"; fma(0, inf, nan) \"returns a NaN, and does not raise any exception\")", status := .proven
    prop := ``FmaDoc, thm := some ``fmaDoc_proven
    notes := "The C fma is the exact IEEE fusedMultiplyAdd (F64.fma)." },
  { id := "mathint-hypot-dist", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.hypot", "math.dist"]
    statement := "dist(p, q) on float tuples of equal length equals hypot(*(px - qx for px, qx in zip(p, q))), for every vector_norm; points of different dimensions raise ValueError('both points must have the same number of dimensions') after an iteration error of p, then of q; hypot() is 0.0 and hypot(x) is abs(x) for non-NaN x; an infinite coordinate makes hypot inf even next to NaNs, and otherwise a NaN coordinate makes it NaN."
    source := "Doc/library/math.rst: dist (\"Roughly equivalent to sqrt(sum((px - qx) ** 2.0 ...))\"), hypot; the math intro's exception hypot(float('nan'), float('inf'))", status := .proven
    prop := ``HypotDist, thm := some ``hypotDist_proven
    notes := "vector_norm's scaled, compensated core (mathmodule.c:1913-1944) is not pinned by this entry, so vector_norm is not listed." },
  { id := "mathint-hypot-dist-args", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.hypot", "math.dist"]
    statement := "For every list of argument objects, hypot(*args) raises the conversion error of the first argument that has one and otherwise equals hypot of the converted floats (PyFloat_AsDouble); for points p and q of equal dimension, dist(p, q) converts p[0], q[0], p[1], q[1], ... in that order, raises the first conversion error and otherwise equals dist of the converted floats; and hypot(3.0, 4.0) == 5.0, hypot(3*2**1000, 4*2**1000) == 5*2**1000, hypot(3*2**-1074, 4*2**-1074) == 5*2**-1074 (the subnormal rescaling of vector_norm), hypot(5.0, 12.0) == 13.0 and hypot(3, 4) == 5.0."
    source := "Doc/library/math.rst: hypot (\"sqrt(x*x + y*y)\"), dist; ASSIGN_DOUBLE (mathmodule.c:205-220) in the loops at :2012-2013 and :2084-2087", status := .proven
    prop := ``HypotConv, thm := some ``hypotConv_proven
    notes := "The exact cases are evaluated by the kernel through the full vector_norm model, including the dl_mul/dl_fast_sum accumulation, the square root and its differential correction; they are the only value pins for two or more finite coordinates (no general accuracy bound is proven). Smoke-tested on python3 3.15.2." },
  { id := "mathint-gamma-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_tgamma", "m_lgamma", "math_1a"]
    statement := "For every C library whose sin, cos, exp, log and pow report only range errors through errno: gamma(x) raises ValueError exactly when x is -inf or an integer <= 0, and lgamma(x) exactly when x is an integer <= 0; and for every C library: gamma(n) == (n-1)! for n = 1..23, gamma(x) raises OverflowError for every finite x > 200, NaN gives NaN, gamma(inf), lgamma(inf) and lgamma(-inf) are inf, lgamma(1.0) and lgamma(2.0) are 0.0, and conversion errors are raised unchanged."
    source := "Doc/library/math.rst: gamma, lgamma; C99 Annex F (F.9.5.3, F.9.5.4); mathmodule.c:339-347 (gamma_integral)", status := .proven
    prop := ``GammaDoc, thm := some ``gammaDoc_proven
    notes := "The values of the Lanczos branch (lanczos_sum, the reflection with m_sinpi) are pinned by mathint-tgamma-whole and mathint-lgamma-whole as the exact sequence of rounded operations for every C library; this entry adds when ValueError is raised." },
  { id := "mathint-gamma-tiny", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_tgamma", "m_lgamma"]
    statement := "For every nonzero float x with abs(x) < 1e-20: math.gamma(x) == 1.0/x, or OverflowError('math range error') when 1.0/x overflows, for every C library; and math.lgamma(x) == -log(abs(x)) for every C log that returns a finite value without errno on positive finite arguments."
    source := "mathmodule.c:412-418 (\"tiny arguments: tgamma(x) ~ 1/x for x near 0\") and :508-510 (\"lgamma(x) ~ -log(fabs(x)) for small x\")", status := .proven
    prop := ``GammaTiny, thm := some ``gammaTiny_proven
    notes := "Smoke-tested on python3 3.15.2 for 100000 tiny x of both signs, including subnormals (gamma raises OverflowError below 2**-1024)." },
  { id := "mathint-sinpi-sign", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_sinpi"]
    statement := "For every C sin and cos with the sign of the mathematical functions on [-1, 1] (finite there, errno untouched) and every finite non-integer x, m_sinpi(x) is finite and nonzero, leaves errno as it was, and is negative exactly when sin(pi*x) is: when x < 0 and floor(abs(x)) is even, or x > 0 and floor(abs(x)) is odd."
    source := "mathmodule.c:222-254 (m_sinpi: reduction modulo 2, the five argument ranges, the comment at :240-241 that sin(pi*(1.0-y)) keeps 0.0 at y == 1.0)", status := .proven
    prop := ``SinpiSign, thm := some ``sinpiSign_proven
    notes := "Proves that every reduced argument pi*(y), pi*(y-0.5), pi*(1-y), pi*(y-1.5), pi*(y-2) lies in [-1, 1] with the right sign after rounding (1.0 - y and y - 2.0 exact by Sterbenz), and that n = (int)round(2.0*y) is floor(2y + 1/2). Checked on python3 3.15.2 through a Python transcription of m_sinpi on 200000 negative non-integers." },
  { id := "mathint-gamma-underflow-sign", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_tgamma", "m_sinpi"]
    statement := "For every C sin and cos with the sign of the mathematical functions on [-1, 1], math.gamma(x) for every non-integer float x < -200 returns a zero with the sign of Gamma(x): -0.0 when floor(-x) is even and 0.0 when it is odd."
    source := "mathmodule.c:420-431 (\"tgamma(x) ... underflows to +-0.0 for x < -200, not a negative integer\"; 0.0/m_sinpi(x))", status := .proven
    prop := ``GammaUnderflowSign, thm := some ``gammaUnderflowSign_proven
    notes := "Smoke-tested on python3 3.15.2 for 197086 non-integers below -200 up to -2**52." },
  { id := "mathint-lgamma-reflection", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_lgamma", "m_sinpi"]
    statement := "For every C library and every negative non-integer float x with abs(x) >= 1e-20: whenever math.lgamma(x) and math.lgamma(-x) both return, lgamma(x) == ((logpi - log(abs(m_sinpi(-x)))) - log(-x)) - lgamma(-x) in float arithmetic, with CPython's logpi and the C log (the reflection formula, computed from the very Lanczos value lgamma(-x) returns)."
    source := "mathmodule.c:518-520 (\"Use reflection formula to get value for negative x\")", status := .proven
    prop := ``LgammaReflection, thm := some ``lgammaReflection_proven
    notes := "Conditional on both calls returning: when lgamma raises is stated by mathint-gamma-doc (ValueError exactly at the poles, for range-only errno). The positive Lanczos value itself (lanczos_sum, log, the g terms) depends on the C log and is checked by the difftest only. Smoke-tested on python3 3.15.2 for 199455 negative non-integers against a Python transcription of the formula." },
  { id := "mathint-nextafter-default-step", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.nextafter"]
    statement := "For all floats x and y, math.nextafter(x, y) and math.nextafter(x, y, steps=1) return the same float (equal bit patterns, or both NaN)."
    source := "math.nextafter docstring: \"If steps is not specified or is None, it defaults to 1\"", status := .refuted
    prop := ``NextafterDefaultStep, thm := some ``nextafterDefaultStep_refuted
    bug := some "mathint-nextafter-steps-zero-sign"
    notes := "nextafter(-5e-324, 0.0) is -0.0 (the C nextafter) but with steps=1 it is 0.0: the steps path returns y once ax + ay <= steps (mathmodule.c:2938-2939)." },
  { id := "mathint-ulp-doc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.ulp"]
    statement := "For every argument object, math.ulp raises the conversion error; returns a NaN argument unchanged and inf for an infinity; and for finite x returns the finite float 2**e where e is the exponent of the least significant bit of x (5e-324 for zeros and subnormals), with abs(x) + ulp(x) the next float above abs(x), and for the largest float abs(x) - ulp(x) the next float below it."
    source := "Doc/library/math.rst: ulp (the six bullets)", status := .proven
    prop := ``UlpDoc, thm := some ``ulpDoc_proven },
  { id := "mathint-classify", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.isfinite", "math.isnan", "math.isinf", "math.isnormal", "math.issubnormal",
      "math.signbit"]
    statement := "For every argument object, isfinite, isnan, isinf, isnormal, issubnormal and signbit raise the conversion error unchanged; otherwise, with x the converted float, isnan(x) is x != x, isinf(x) is x in (inf, -inf), isfinite(x) is neither, issubnormal(x) is finite, nonzero and abs(x) < 2**-1022, isnormal(x) is finite, nonzero and abs(x) >= 2**-1022, the C11 and C23 branches of issubnormal agree, and signbit(x) == (copysign(1.0, x) < 0)."
    source := "Doc/library/math.rst: isfinite, isnormal (\"a finite nonzero number that is not a subnormal\"), issubnormal (\"a finite nonzero number with a magnitude smaller than sys.float_info.min\"), isinf, isnan, signbit", status := .proven
    prop := ``MathClassify, thm := some ``mathClassify_proven },
  { id := "mathint-frexp-ldexp", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.frexp", "math.ldexp"]
    statement := "For every argument object: a conversion error of x is raised by frexp and ldexp before i is examined; ldexp(x, i) for every int (or bool) i, however large, is x * 2**i rounded once (zeros, infinities and NaNs unchanged, OverflowError('math range error') when it rounds to infinity); any other i raises TypeError('Expected an int as second argument to ldexp.'); frexp(x) is (m, e) with 0.5 <= abs(m) < 1 and m * 2**e == x exactly for finite nonzero x, (x, 0) otherwise; and ldexp(*frexp(x)) is x bit for bit."
    source := "Doc/library/math.rst: frexp, ldexp (\"Return x * (2**i). This is essentially the inverse of function frexp()\")", status := .proven
    prop := ``FrexpLdexp, thm := some ``frexpLdexp_proven
    notes := "Includes the replacement of out-of-range exponents by LONG_MIN/LONG_MAX (mathmodule.c:1486-1490) and the INT_MAX/INT_MIN guards (:1502-1509). The C frexp and ldexp are the exact IEEE operations." },
  { id := "mathint-floor-ceil-trunc", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.floor", "math.ceil", "math.trunc"]
    statement := "For an exact float, or a float subclass that does not override the method, floor, ceil and trunc return the exact floor, ceiling and truncation as an int (ValueError for NaN, OverflowError for an infinity), the C fast path agreeing with float.__floor__/__ceil__/__trunc__; an overriding subclass or any object with __floor__/__ceil__/__trunc__ gets that method's result or exception; ints and bools come back exactly; floor and ceil of an object without the method use its __float__/__index__ conversion and raise its errors, and trunc of such an object raises TypeError."
    source := "Doc/library/math.rst: ceil, floor, trunc (\"If x is not a float, delegates to x.__floor__\")", status := .proven
    prop := ``FloorCeilTrunc, thm := some ``floorCeilTrunc_proven },
  { id := "mathint-math1-rules", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_1", "is_error"]
    statement := "For every C function f, can_overflow flag, error message and argument object, math_1 raises conversion errors unchanged and otherwise never returns a NaN for a non-NaN argument nor an infinity for a finite one: a NaN result from a non-NaN argument is ValueError, an infinite result from a finite argument is OverflowError('math range error') when can_overflow and ValueError otherwise, a finite result with errno EDOM is ValueError('math domain error'), with ERANGE is returned when below 1.5 in magnitude (an underflow) and OverflowError otherwise, a finite result with any other errno n is ValueError from PyErr_SetFromErrno ('[Errno n] ...'), and anything else is f's result."
    source := "mathmodule.c:757-785 (the comment above math_1) and :725-744 (is_error); Doc/library/math.rst: \"A NaN will not be returned from any of the functions above unless one or more of the input arguments was a NaN\"", status := .proven
    prop := ``Math1Rules, thm := some ``math1Rules_proven
    notes := "The last conjunct pins the isfinite(r) guard (:791-813): a non-finite result passing both checks (NaN from a NaN argument, infinity from a non-finite argument) is returned unchanged without reading errno. Rejected wrong functions: checking errno before isfinite (would turn math.exp(inf) with a stray ERANGE into OverflowError), raising for every infinite result, and ignoring can_overflow. Awaiting re-review." },
  { id := "mathint-math1a-rules", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_1a", "is_error"]
    statement := "For every C function f that sets errno, error message and argument object, math_1a raises conversion errors unchanged and otherwise returns f's result when errno is 0, raises ValueError (with the formatted message when there is one) on EDOM, and on ERANGE returns the result when below 1.5 in magnitude and raises OverflowError('math range error') otherwise; any other errno n raises ValueError from PyErr_SetFromErrno ('[Errno n] ...')."
    source := "mathmodule.c:827-829 (\"to be used when the function being wrapped is known to set errno properly\") and :725-744 (is_error)", status := .proven
    prop := ``Math1aRules, thm := some ``math1aRules_proven },
  { id := "mathint-math2-rules", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_2", "is_error"]
    statement := "For every two-argument C function f, math_2 raises TypeError for a wrong number of arguments, then the conversion error of the first argument, then of the second; otherwise a NaN result is ValueError('math domain error') unless an argument is a NaN (then returned), an infinite result is OverflowError('math range error') unless an argument is infinite (then returned), a finite result with EDOM is ValueError, with ERANGE is returned below 1.5 in magnitude and OverflowError otherwise, with any other errno n is ValueError from PyErr_SetFromErrno ('[Errno n] ...'), and f's result otherwise."
    source := "mathmodule.c:854-879 (the comment above math_2) and :725-744 (is_error)", status := .proven
    prop := ``Math2Rules, thm := some ``math2Rules_proven },
  { id := "mathint-log-twins", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_log", "m_log2", "m_log10", "loghelper_int", "loghelper", "math.log", "math.log2",
      "math.log10"]
    statement := "For every C logarithm that returns a finite value without errno on positive finite arguments, math.log (one argument), math.log2 and math.log10: agree on an int and its float conversion; never raise for a positive int however large; treat an object with __index__ (and no __float__) as the int it returns, including beyond the float range, and raise what __index__ raises; raise ValueError('expected a positive input') for ints <= 0 and ValueError for floats <= 0 (zeros and -inf included); return NaN for NaN and inf for inf; and return the C function's value for positive finite floats. math.log(x, base) is log(x) / log(base) as Python divides floats (ZeroDivisionError for base 1)."
    source := "Doc/library/math.rst: log (\"calculated as log(x)/log(base)\"), log2, log10; mathmodule.c:1573-1580 (logs of ints beyond the float range); C99 Annex F special values", status := .proven
    prop := ``LogTwins, thm := some ``logTwins_proven
    notes := "Scope: __index__ is modelled as returning the same int each time it is called (loghelper calls it twice when the float conversion overflows)." },
  { id := "mathint-log2-powers-of-two", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_log2", "loghelper_int", "loghelper", "math.log2"]
    statement := "For a C log2 that is exact on the powers of two a double holds, math.log2(2**k) == k exactly for every k with k + 1 < 2**53, for an int and for an object whose __index__ returns 2**k; past 2**1023 this is the fma(log2(2.0), e, log2(0.5)) path of loghelper_int."
    source := "mathmodule.c:650-658 (log2 \"should produce exact results for powers of 2\")", status := .proven
    prop := ``Log2PowersOfTwo, thm := some ``log2PowersOfTwo_proven
    notes := "The bound k + 1 < 2**53 is where (double)e in loghelper_int stops being exact; an int that large needs a petabyte of memory." },
  { id := "mathint-log-objects", pyFile := "Modules/mathmodule.c"
    pyFns := ["loghelper", "loghelper_int", "math.log", "math.log2", "math.log10"]
    statement := "For every C logarithm that returns a finite value without errno on positive finite arguments, math.log (one argument), math.log2 and math.log10: treat True and False as 1 and 0 and a float subclass as its value; for an object whose __float__ returns a float (or float subclass), return the log of that float without calling __index__; when __float__ raises OverflowError, use the int __index__ returns (or raise what __index__ raises), and without __index__ re-raise the OverflowError; re-raise any other exception of __float__; raise TypeError('T.__float__() must return a float, not U') for a non-float, TypeError('T.__index__() must return an int, not U') for a non-int __index__ result, and TypeError('must be real number, not T') (the type name cut to 50 bytes) for an object with neither; and math.log raises TypeError('log expected at least 1 argument, got 0') with no argument and TypeError('log expected at most 2 arguments, got n') with n >= 3."
    source := "Doc/library/math.rst: log, log2, log10; PyFloat_AsDouble (Objects/floatobject.c:247-303); the OverflowError retry through __index__ (mathmodule.c:1621-1636); _PyArg_CheckPositional(\"log\", nargs, 1, 2) (:1650-1651)", status := .proven
    prop := ``LogObjects, thm := some ``logObjects_proven
    notes := "Scope: __index__ is modelled as returning the same int each time it is called; a strict subclass of OverflowError raised by __float__ is out of scope (PyExc has no subclasses). Smoke-tested against python3 3.15.2 (scratch script, every conjunct)." },
  { id := "mathint-log-big-powers-of-two", pyFile := "Modules/mathmodule.c"
    pyFns := ["loghelper_int", "loghelper", "math.log", "math.log10"]
    statement := "For every C logarithm func that returns a finite value without errno on positive finite arguments and has func(0.5) == -func(2.0) (true of a correctly rounded one), math.log(2**k) and math.log10(2**k) for every k with 1024 <= k and k + 1 < 2**53 equal k * func(2.0) rounded once: the fma(func(2.0), e, func(x)) of loghelper_int with _PyLong_Frexp(2**k) == (0.5, k + 1)."
    source := "mathmodule.c:1573-1580 (\"A decent logarithm is easy to compute even for huge ints\") and :1597-1606 (\"Value is ~= x * 2**e, so the log ~= log(x) + log(2) * e\")", status := .proven
    prop := ``LogBigPowersOfTwo, thm := some ``logBigPowersOfTwo_proven
    notes := "Pins the factor func(2.0) of the fma (a version using 1.0 or omitting the fma fails). Checked on python3 3.15.2 for k = 1024..2999, 10**5 and 10**6 + 7, for log and log10; below the float range the C log of 2.0**k is returned instead, which differs from k * log(2.0) rounded once at 211 of the k < 1024." },
  { id := "mathint-gcd-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.gcd"]
    statement := "gcd(*args) for any number of any objects: the arguments are converted one at a time from the left, all of them, also once the result can only be 1; the first failure is the call's and nothing after it is converted; otherwise the result is an exact int, the greatest common divisor of the converted ints (gcd() is 0, gcd(a) is abs(a)). Conversion (Conv): an int or an instance of a subclass is its value and runs nothing; an object with no __index__ is TypeError(\"'T' object cannot be interpreted as an integer\") with T cut to 200 bytes; otherwise __index__ is called once, what it raises is raised, what is no int is TypeError('T.__index__() must return an int, not U'), and an instance of a strict subclass of int is its value after a DeprecationWarning, which may be raised."
    source := "math.gcd docs; mathintegermodule.c:30-73; abstract.c:1410-1463", status := .proven
    prop := ``GcdObjects, thm := some ``gcdObjects_proven
    notes := "Difftest obj.gcd (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. GcdIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): stopping at 1, converting from the right, the sign of a single argument kept, a single True returned as it is, the warning dropped. Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-lcm-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.lcm"]
    statement := "lcm(*args) for any number of any objects: the arguments are converted one at a time from the left, all of them, also once the result can only be 0; the first failure is the call's and nothing after it is converted; otherwise the result is an exact int, the least common multiple of the converted ints (lcm() is 1, lcm(a) is abs(a)). Conversion as in mathint-gcd-objects."
    source := "math.lcm docs; mathintegermodule.c:113-152", status := .proven
    prop := ``LcmObjects, thm := some ``lcmObjects_proven
    notes := "Difftest obj.lcm (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. LcmIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): stopping at 0, converting from the right, lcm() as 0, every failure as one TypeError. Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-isqrt-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.isqrt"]
    statement := "isqrt(n) for any object: n is converted once (as in mathint-gcd-objects) and a failure is the call's; then an int below 0 is ValueError('isqrt() argument must be nonnegative'), and any other gives the exact int r with r*r <= n < (r+1)*(r+1)."
    source := "math.isqrt docs; mathintegermodule.c:353-481", status := .proven
    prop := ``IsqrtObjects, thm := some ``isqrtObjects_proven
    notes := "Difftest obj.isqrt (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. IsqrtIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): __index__ not called, another text, the root rounded up, __index__ called twice. An int subclass whose methods all raise gives the same (:456-462 compares by int's own method). Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-factorial-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.factorial"]
    statement := "factorial(n) for any object, floats included: n is converted once (as in mathint-gcd-objects) and a failure is the call's; then an int below 0, below LONG_MIN too, is ValueError('factorial() not defined for negative values'), one above LONG_MAX is OverflowError('factorial() argument should not exceed 9223372036854775807'), and any other gives the exact int n!."
    source := "math.factorial docs; mathintegermodule.c:691-727; longobject.c:593-667", status := .proven
    prop := ``FactorialObjects, thm := some ``factorialObjects_proven
    notes := "Difftest obj.factorial (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. FactorialIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): an int below LONG_MIN as too large, overflow not looked at, a float accepted. Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-perm-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.perm"]
    statement := "perm(n, k) for any objects: with k None or left out it is factorial(n), its errors included; otherwise n is converted, then k (as in mathint-gcd-objects), before anything is checked, and the first failure is the call's; then, in this order, n < 0 is ValueError('n must be a non-negative integer'), k < 0 is ValueError('k must be a non-negative integer'), k > n is 0, k > LLONG_MAX is OverflowError('k must not exceed 9223372036854775807'), and the rest is the exact int n! // (n-k)!."
    source := "perm docstring; mathintegermodule.c:1041-1112", status := .proven
    prop := ``PermObjects, thm := some ``permObjects_proven
    notes := "Difftest obj.perm (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. PermIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): n checked before k is converted, k converted first, the two texts swapped, perm(True, 1) as True, perm(-1) with the text for n, the size of k checked before k > n. Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-comb-objects", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.comb"]
    statement := "comb(n, k) for any objects: n is converted, then k (None is no int; as in mathint-gcd-objects), before anything is checked, and the first failure is the call's; then, in this order, n < 0 is ValueError('n must be a non-negative integer'), k < 0 is ValueError('k must be a non-negative integer'), k > n is 0, min(n-k, k) > LLONG_MAX is OverflowError('min(n - k, k) must not exceed 9223372036854775807'), and the rest is the exact int n! // (k! * (n-k)!)."
    source := "comb docstring; mathintegermodule.c:1135-1229", status := .proven
    prop := ``CombObjects, thm := some ``combObjects_proven
    notes := "Difftest obj.comb (difftest/mathint_diff.py): scripted arguments that raise, return non-ints or subclass instances, warnings shown, raised or failing, through math and math.integer; the log of all calls is compared. CombIs.unique: nothing else satisfies the statement. Wrong functions rejected in Lean (IntArgWrong.lean): n checked before k is converted, k converted first, the two texts swapped, comb(True, 1) as True, comb(n, None) as comb(n, n), the size of k checked before k > n. Scope: an object is what the C code can see of it (an int, a subclass instance, a type with no __index__, or an __index__ that is any function of the whole interpreter state: it may raise, answer anything and change anything), the DeprecationWarning is any function of that state too, and memory is not exhausted." },
  { id := "mathint-isqrt-floor-sqrt", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.isqrt", "_approximate_isqrt"]
    statement := "For every n >= 0, isqrt(n) returns r with r*r <= n < (r+1)*(r+1)."
    source := "math.isqrt docs: \"the greatest integer a such that a**2 <= n\"", status := .proven
    prop := ``IsqrtFloorSqrt, thm := some ``isqrtFloorSqrt_proven
    notes := "Covers the n < 2**64 fast path (192-entry table checked by the kernel, no uint32_t wraparound, including the top range where the clamped entry 255 matters) and the slow path. c is modelled as an unbounded Nat (C int64 cannot overflow for any representable n)." },
  { id := "mathint-comb-formula", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.comb", "perm_comb_small", "perm_comb"]
    statement := "For 0 <= k <= n, comb(n, k) == n! // (k! * (n-k)!) exactly, unless min(k, n-k) > LLONG_MAX, where it raises OverflowError."
    source := "comb docstring: \"Evaluates to n! / (k! * (n - k)!) when k <= n\"", status := .proven
    prop := ``CombFormula, thm := some ``combFormula_proven
    notes := "Covers both uint64 fast paths (odd-part tables checked by the kernel, the C(n,k)*k loop bounded by fast_comb_limits2) and both recursions." },
  { id := "mathint-perm-formula", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.perm", "perm_comb_small", "perm_comb"]
    statement := "For 0 <= k <= n, perm(n, k) == n! // (n-k)! exactly, unless k > LLONG_MAX, where it raises OverflowError."
    source := "perm docstring: \"Evaluates to n! / (n - k)! when k <= n\"", status := .proven
    prop := ``PermFormula, thm := some ``permFormula_proven },
  { id := "mathint-factorial-exact", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.factorial", "math.integer.perm", "factorial_odd_part", "factorial_partial_product", "count_set_bits"]
    statement := "For 0 <= n <= LONG_MAX, factorial(n) and perm(n) equal n!."
    source := "math.factorial docs; perm docstring (k=None returns n!)", status := .proven
    prop := ``FactorialExact, thm := some ``factorialExact_proven
    notes := "Includes the unsigned long tight loop of factorial_partial_product (no wraparound under its num_operands * max_bits <= 64 guard)." },
  { id := "mathint-isqrt-negative", pyFile := "Modules/mathintegermodule.c", pyFns := ["math.integer.isqrt"]
    statement := "isqrt(n) raises ValueError for every n < 0."
    source := "math.isqrt docs; mathintegermodule.c:367-372", status := .proven
    prop := ``IsqrtRejectsNegative, thm := some ``isqrtRejectsNegative_proven },
  { id := "mathint-comb-perm-negative", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.comb", "math.integer.perm"]
    statement := "comb(n, k) and perm(n, k) raise ValueError whenever n < 0 or k < 0."
    source := "comb/perm docstrings: \"Raises ValueError if either of the arguments are negative.\""
    status := .proven
    prop := ``CombPermRejectNegative, thm := some ``combPermRejectNegative_proven },
  { id := "mathint-comb-perm-zero-above", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.comb", "math.integer.perm"]
    statement := "For 0 <= n < k (any size), comb(n, k) == 0 and perm(n, k) == 0."
    source := "comb/perm docstrings: \"evaluates to zero when k > n\"", status := .proven
    prop := ``CombPermZeroAbove, thm := some ``combPermZeroAbove_proven },
  { id := "mathint-factorial-arg-errors", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.factorial"]
    statement := "factorial(n) raises ValueError for n < 0 and OverflowError for n > LONG_MAX."
    source := "math.factorial docs; mathintegermodule.c:698-712", status := .proven
    prop := ``FactorialArgErrors, thm := some ``factorialArgErrors_proven },
  { id := "mathint-to-bytes-exact", pyFile := "Objects/longobject.c"
    pyFns := ["int.to_bytes", "_PyLong_AsByteArray"]
    statement := "For 0 <= n <= PY_SSIZE_T_MAX - 33 (the largest bytes object) and a valid byteorder, v.to_bytes(n, byteorder, signed=s) returns n bytes holding v mod 256**n when v fits (0 <= v < 256**n, or -256**n/2 <= v < 256**n/2 if signed) and raises OverflowError otherwise."
    source := "int.to_bytes docs: \"An OverflowError is raised if the integer is not representable with the given number of bytes\"", status := .proven
    prop := ``ToBytesExact, thm := some ``toBytesExact_proven
    notes := "Models the 30-bit digit loop, the two's-complement carry, the bit counting of the top digit, the straggler byte and the sign-bit check of _PyLong_AsByteArray." },
  { id := "mathint-from-bytes-value", pyFile := "Objects/longobject.c"
    pyFns := ["int.from_bytes", "_PyLong_FromByteArray"]
    statement := "int.from_bytes(bs, byteorder, signed=s) is the unsigned value of bs in that byte order, minus 256**len(bs) when s and the top bit is set."
    source := "int.from_bytes docs", status := .proven
    prop := ``FromBytesValue, thm := some ``fromBytesValue_proven
    notes := "Includes the insignificant-leading-byte trimming and its +1 bump for negative values." },
  { id := "mathint-bytes-roundtrip", pyFile := "Objects/longobject.c"
    pyFns := ["int.to_bytes", "int.from_bytes"]
    statement := "If v fits in n bytes, int.from_bytes(v.to_bytes(n, order, signed=s), order, signed=s) == v."
    source := "invariant: round trip", status := .proven
    prop := ``BytesRoundTrip, thm := some ``bytesRoundTrip_proven },
  { id := "mathint-bytes-arg-errors", pyFile := "Objects/longobject.c"
    pyFns := ["int.to_bytes", "int.from_bytes"]
    statement := "A negative length raises ValueError('length cannot be negative') whatever the byteorder; otherwise a byteorder other than 'little'/'big' raises ValueError in to_bytes and from_bytes; a length outside Py_ssize_t raises OverflowError, and so does a length above PY_SSIZE_T_MAX - 33 ('byte string is too large')."
    source := "int.to_bytes / int.from_bytes docs; clinic/longobject.c.h:332-349; longobject.c:6399-6410", status := .proven
    prop := ``BytesArgErrors, thm := some ``bytesArgErrors_proven },
  { id := "mathint-from-bytes-dispatch", pyFile := "Objects/longobject.c"
    pyFns := ["int.from_bytes"]
    statement := "The exact-bytes, buffer and PyObject_Bytes routes of int.from_bytes give the same int for the same bytes, a subclass constructor receives that int, a failing conversion propagates, and a bad byteorder raises before the object is touched."
    source := "int.from_bytes docs: \"a bytes-like object or an iterable producing bytes\"", status := .proven
    prop := ``FromBytesDispatch, thm := some ``fromBytesDispatch_proven
    notes := "The conversions themselves (PyObject_GetBuffer, PyObject_Bytes) are inputs here: the payload is what they yield. Difftest case from_bytes_obj builds real objects for each route." },
  { id := "mathint-gcd-small", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.gcd", "_PyLong_GCD"]
    statement := "If every argument has abs < 2**60, gcd(*args) is the nonnegative greatest common divisor of the arguments (gcd() == 0), including the 2-argument fast path and the res == 1 short cut."
    source := "math.gcd docs", status := .proven
    prop := ``GcdSmall, thm := some ``gcdSmall_proven
    notes := "Scope: the inputs on which _PyLong_GCD takes its simple: path (Euclid on C longs). Subsumed by mathint-gcd-general." },
  { id := "mathint-lcm-small", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.lcm", "long_lcm"]
    statement := "lcm() == 1, lcm(a) == abs(a), and for abs(a), abs(b) < 2**60, lcm(a, b) is the nonnegative least common multiple (0 if either is 0)."
    source := "math.lcm docs", status := .proven
    prop := ``LcmSmall, thm := some ``lcmSmall_proven
    notes := "Scope as for mathint-gcd-small; subsumed by mathint-lcm-general." },
  { id := "mathint-gcd-general", pyFile := "Objects/longobject.c"
    pyFns := ["math.integer.gcd", "_PyLong_GCD"]
    statement := "For all int arguments, gcd(*args) is the nonnegative greatest common divisor (gcd() == 0)."
    source := "math.gcd docs", status := .proven
    prop := ``GcdGeneral, thm := some ``gcdGeneral_proven
    notes := "Includes Lehmer's step of _PyLong_GCD (longobject.c:5782-5907): the cofactors accepted by the test B + q*D <= x - q*y are the true Euclidean cofactors of (a, b), so the digit loop yields two consecutive nonnegative remainders below 2**(30*size_a) (no wraparound), b strictly decreases, and no int64_t intermediate of the inner loop exceeds 2**62 in absolute value." },
  { id := "mathint-lcm-general", pyFile := "Modules/mathintegermodule.c"
    pyFns := ["math.integer.lcm", "long_lcm"]
    statement := "For all int arguments, lcm(*args) is the nonnegative least common multiple (lcm() == 1, 0 if any argument is 0)."
    source := "math.lcm docs", status := .proven
    prop := ``LcmGeneral, thm := some ``lcmGeneral_proven },
  { id := "mathint-divmod-floor", pyFile := "Objects/longobject.c"
    pyFns := ["divmod", "l_divmod", "fast_floor_div", "fast_mod", "_pylong.int_divmod"]
    statement := "For w != 0, divmod(v, w) returns (q, r) with q*w + r == v, r of the sign of w and abs(r) < abs(w), on the single-digit fast path, the _pylong path and the long_divrem path; w == 0 raises ZeroDivisionError."
    source := "language reference, binary arithmetic operations", status := .proven
    prop := ``DivmodFloor, thm := some ``divmod_floor_proven
    notes := "long_divrem and _pylong._divmod_pos are taken as exact truncated / Nat division." },
  { id := "mathint-round-half-even", pyFile := "Objects/longobject.c"
    pyFns := ["int.__round__", "_PyLong_DivmodNear"]
    statement := "round(x, d) for d < 0 is the multiple of 10**-d nearest to x, ties to the even multiple; for d >= 0 or None it is x."
    source := "built-in round() docs", status := .proven
    prop := ``RoundIntHalfEven, thm := some ``roundIntHalfEven_proven },
  { id := "mathint-pow-neg-exp-inverse", pyFile := "Objects/longobject.c"
    pyFns := ["pow", "long_pow", "long_invmod"]
    statement := "For k > 0: pow(a, -k, m) raises ValueError for m == 0; is 0 for abs(m) == 1; for abs(m) > 1 returns r with r*a**k == 1 (mod m) in the range of % m when gcd(a, m) == 1, and raises ValueError otherwise."
    source := "built-in pow() docs", status := .proven
    prop := ``PowNegExpInverse, thm := some ``powNegExpInverse_proven
    notes := "The windowed exponentiation loop of long_pow is taken as a**e % c." },
  { id := "mathint-fmax-fmin", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.fmax", "math.fmin"]
    statement := "For every argument list and every C library whose fmax/fmin are IEEE 754-2008 maxNum/minNum: with other than two arguments both raise the TypeError of _PyArg_CheckPositional ('fmax expected 2 arguments, got n'); otherwise the conversion error of x (PyFloat_AsDouble, e.g. OverflowError for an int past the float range, the TypeError or exception of __float__/__index__), then of y, is raised unchanged; otherwise, with x, y the converted floats, fmax returns the larger and fmin the smaller of two non-NaN values (x for an equal nonzero pair, some zero for two zeros), the other argument when exactly one is a quiet NaN, and a NaN for two NaNs or a signaling NaN. The platform's own fmax/fmin (glibc 2.43, x86-64) meet the hypothesis."
    source := "Doc/library/math.rst:158-179 (\"treating NaNs as missing data\"; the sign of a zero or NaN result of two zeros or NaNs is implementation-defined, C11 F.10.9.2-3); mathmodule.c:1094-1116; clinic/mathmodule.c.h:45-137", status := .proven
    prop := ``FmaxFmin, thm := some ``fmaxFmin_proven
    notes := "Scope limit: math_fmax_impl returns the C library's fmax(x, y), so which zero (fmax(-0.0, 0.0)) and which NaN come back is the platform's; on glibc 2.43/x86-64 equal zeros give y and two NaNs the first quieted, and glibcFmax/glibcFmin, which the theorem proves meet the hypothesis, are difftested bit for bit (difftest/mathint_sumprod_diff.py, NaN payloads and signaling NaNs included). Not pinned by the theorem: calling fmax(y, x) instead, which differs only in what the docs leave implementation-defined (which zero or NaN). Rejected wrong functions on 3.15.2: max(x, y) (max(nan, 1.0) is nan, math.fmax(nan, 1.0) is 1.0); x if x >= y else y (gives nan for (1.0, nan), fmax gives 1.0); min's analogue for fmin (min(nan, 1.0) is nan, fmin gives 1.0); converting y first (fmax(A(), B()) with both __float__ raising raises A's ValueError); returning a NaN for one quiet NaN (C23 fmaximum)." },
  { id := "mathint-degrees-radians", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.degrees", "math.radians"]
    statement := "For every argument object, degrees and radians raise the conversion error of PyFloat_AsDouble unchanged; otherwise, with x the converted float, the result is x * K rounded once for finite nonzero x (an infinity, without OverflowError, past the float range; a signed zero or subnormal below it), x itself for zeros and infinities, and the NaN x quieted (sign and payload kept), where K is radToDeg = 57.29577951308232 (0x404ca5dc1a63c1f8) or degToRad = 0.017453292519943295 (0x3f91df46a2529d39), each within half an ulp of the exact 180/pi and pi/180."
    source := "Doc/library/math.rst:583-590 (\"Convert angle x from radians to degrees\", \"from degrees to radians\"); mathmodule.c:2435-2436, :2447-2469; Py_MATH_PI, Include/pymath.h:15", status := .proven
    prop := ``DegreesRadians, thm := some ``degreesRadians_proven
    notes := "The NaN case states the x86-64 SSE2 rule that mulsd returns a NaN operand quieted (a stated platform assumption, Intel SDM vol. 1 table 4-7); the difftest compares the bits. Rejected wrong functions on 3.15.2: x * 180 / pi (degrees(-482.1664994140733) is -27626.105439023482, that gives -27626.10543902348), x / (pi / 180) (804.3319008791655: 46084.82324811105 vs 46084.823248111046), x * pi / 180 (radians(-190.13172509917138) is -3.3184246154772827, that gives ...823), x / (180 / pi) (radians(-46.80609169528839): -0.8169204100731569 vs ...567); raising OverflowError like math_1 (degrees(1e308) is inf); a canonical NaN (copysign(1.0, degrees(-nan)) is -1.0); exact int arithmetic (radians(2**1024) raises OverflowError('int too large to convert to float'))." },
  { id := "mathint-sumprod-twin", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.sumprod", "math_sumprod_impl", "long_add_would_overflow", "_check_long_mult_overflow"]
    statement := "For every pair of iterables (PyObject_GetIter may fail; iteration may fail after the items) whose items are ints of any size, bools, floats, float subclasses or objects without __mul__/__add__: math.sumprod(p, q) raises exactly the exception that the generic loop total = 0; total = total + p_i * q_i (PyNumber_Multiply/PyNumber_Add, the same p-then-q iteration and ValueError('Inputs are not the same length')) raises, and otherwise returns the same int or, like it, a float; when no item is an exact float the results are equal, so the C long fast path is exact; and for all C longs long_add_would_overflow(a, b) is false exactly when a + b fits a long."
    source := "Doc/library/math.rst:564-575 (\"Roughly equivalent to: sum(map(operator.mul, p, q, strict=True))\"; \"Raises ValueError if the inputs do not have the same length\"); mathmodule.c:2114-2118, :2137-2347", status := .proven
    prop := ``SumprodTwin, thm := some ``sumprodTwin_proven
    notes := "Not stated: the value of the triple-length float path (tl_fma, tl_to_d, dl_sum, dl_mul). It is not always the correctly rounded sum of products: sumprod([1.0, 2.0**-53, 2.0**-200], [1.0]*3) is 1.0 on 3.15.2 while the exact sum rounds to 1.0000000000000002 (fsum gives that), because tl_to_d rounds tiny + last.lo before adding last.hi; the docs promise only extended precision. Platform: C + and * follow the x86-64 SSE2 NaN rules (x86Add, x86Mul). Smoke-tested on 100000 generated pairs against a Python generic loop on 3.15.2 (the 19183 without exact floats equal). Rejected wrong functions on 3.15.2: a long path without the add-overflow check (sumprod([2**62, 2**62], [1, 1]) is 2**63, a wrapped long gives -2**63); returning the long total as a float (sumprod([2], [3]) is the int 6); raising q's iterator error before p's (with both raising after one item, p's ValueError comes out); checking the lengths before p's error (a p raising at once with q = [1] gives p's ValueError, not 'Inputs are not the same length'); and, for the errors math_sumprod_impl raises while still on its int or float path (the theorem unfolds the C mirror math_sumprod, spLoop over every int-path, float-path and hand-over step, and PyRel requires the identical exception): a zip-truncating sumprod (sumprod([1, 2], [3]) returning 3, or sumprod([1.5, 2.5], [3.0]) returning 4.5; CPython raises ValueError('Inputs are not the same length') on both paths); finishing when p ends without calling q's __next__ (sumprod([1], [3, 4]) is that ValueError, not 3); swallowing a __next__ error as exhaustion (sumprod(g, [1]) with g yielding 1 then raising RuntimeError('p') raises it, on the int path and with 1.5/[1.0] on the float path, and after an int-path overflow with g yielding 2**62, 2**62, 1); checking the lengths only at the end by draining the longer iterator (g yielding 1, 2 then raising RuntimeError, with q = [1], gives the ValueError at the second pair, not RuntimeError); q's PyObject_GetIter error first (sumprod(5, None) raises TypeError: 'int' object is not iterable, p's error). Scope limit: It is a list of items then an optional error, so how many items of the longer input are consumed before the ValueError (one more next on q after p stops, :2179-2202) is not observable in the model. Difftest seeds 16, 17, 18 x 17000 include gen_mismatch: lengths cut or extended and iterators raising on every path, and GetIter failures." },
  { id := "mathint-sinpi-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_sinpi"]
    statement := "For every C sin and cos, every finite x and every errno on entry: m_sinpi(x) == copysign(1.0, x) * r, where with rho = abs(x) mod 2 computed exactly (0 <= rho < 2) and n = floor(2*rho + 1/2), r and errno are those of sin(fl(pi*rho)), cos(fl(pi*(rho - 0.5))), sin(fl(pi*(1 - rho))), -cos(fl(pi*(rho - 1.5))) or sin(fl(pi*(rho - 2))) for n = 0..4, each reduced argument rounded once; pi is the double 0x400921fb54442d18."
    source := "mathmodule.c:222-254 (fmod(fabs(x), 2.0) at :229, (int)round(2.0*y) at :230, the switch at :232-251, copysign(1.0, x)*r at :253); pi at :197", status := .proven
    prop := ``SinpiWhole, thm := some ``sinpiWhole_proven
    notes := "MathInt/FltGammaWhole.lean. fmod and round are replaced by what they compute (fmod_val: the exact remainder, as a double with a positive sign; round of 2y by floor(2y + 1/2)); the theorem has no hypothesis on sin and cos. It implies oddness (m_sinpi(-x) == -m_sinpi(x) for non-NaN r) and that only abs(x) mod 2 matters. Smoke-tested on python3 3.15.2 through math.gamma and math.lgamma (3 seeds x 30000-40000 arguments, the statement transcribed with exact Fraction reduction: 0 mismatches). Rejected wrong functions on 3.15.2: sin(pi*abs(x)) without the reduction (lgamma(-117.03480571844256) differs), n = floor(2y) instead of round (lgamma(-6.922277666766488)), sin(pi*y) instead of cos(pi*(y-0.5)) for n == 1 (lgamma(-4.663912788127158)), and no copysign (gamma(-281.25) is -0.0, not 0.0)." },
  { id := "mathint-lanczos-sum-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["lanczos_sum"]
    statement := "lanczos_num_coeffs and lanczos_den_coeffs are the doubles of the C literals (bit patterns 0x4215ea5143c1a49e ... 0x40040d931ff62705; 0, 39916800, ..., 66, 1); for every finite x > 0, lanczos_sum(x) is num/den with num and den evaluated separately by Horner's rule in x from the last coefficient down when x < 5.0 and in 1/x from the first coefficient up otherwise, every multiplication, division and addition rounded once; and for every x >= 1e-20 the result is finite and positive (neither branch overflows, for any size of x)."
    source := "mathmodule.c:351-378 (assert(x > 0.0) at :356; \"For large x, the obvious algorithm risks overflow, so we instead rescale the denominator and numerator\" at :357-364; the loops at :365-376); the tables at :318-337", status := .proven
    prop := ``LanczosSumWhole, thm := some ``lanczosSumWhole_proven
    notes := "MathInt/FltLanczos.lean. The bound uses only rounding monotonicity: every Horner value stays in [c, 2**(36+4k)] (in [c, 2**(36+k)] for the 1/x form), den >= 39916800*x >= 2**-42 for x >= 1e-20 > 2**-67, so num/den lies in [2**-54, 2**130] (in [2**-48, 2**49] for x >= 5). The coefficient bit patterns were read off float.hex of the source literals on python3 3.15.2 and the kernel checks that the decimal literals round to them. Smoke-tested through math.gamma and math.lgamma on python3 3.15.2 (0 mismatches). Rejected wrong functions on 3.15.2: the obvious Horner rule for every x (lgamma(124.07273086948322) differs; it overflows to nan for large x), the 1/x form for every x (gamma(5.039866586927877e-18)), and lanczos_num_coeffs[6] one ulp up (gamma(9.054316006345669))." },
  { id := "mathint-tgamma-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_tgamma"]
    statement := "For every C library and every x, m_tgamma(x) (called with errno == 0) returns: (x, 0) for NaN and inf; (nan, EDOM) for -inf; (copysign(inf, x), EDOM) for +-0; (nan, EDOM) for a negative integer; ((n-1)!, 0) for an integer n in 1..23; (1.0/x, ERANGE iff infinite) for 0 < abs(x) < 1e-20; (0.0/m_sinpi(x), m_sinpi's errno) for a non-integer x < -200; (inf, ERANGE) for x > 200; and for every other finite x the Lanczos branch: y = fl(absx + g - 0.5), z = fl(fl(e*g)/y) with e = y - (absx + g - 0.5) the exact rounding error of y (a double, whichever of the two error formulas runs), then r = lanczos_sum(absx)/exp(y), r += z*r, times pow(y, absx - 0.5) (or twice pow(y, absx/2 - 0.25) from 140 on) for x > 0, and -pi/m_sinpi(absx)/absx*exp(y)/lanczos_sum(absx), r -= z*r, divided likewise for x < 0, every operation rounded once, ERANGE if r is infinite and otherwise the errno the calls left; g, g - 0.5 and 1e-20 are the doubles 0x40181945b9800000, 0x40161945b9800000, 0x3bc79ca10c924223."
    source := "mathmodule.c:381-475 (special cases :386-399, the table :401-409 with gamma_integral at :341-347, \"tiny arguments\" :412-418, the 200.0 cut :420-431, y and the error at :433-447 with the comment's \"e = computed value of x+g-0.5 - exact value of x+g-0.5\" at :280-281, the reflection and the 140 split :448-474)", status := .proven
    prop := ``TgammaWhole, thm := some ``tgammaWhole_proven
    notes := "MathInt/FltGammaWhole.lean. The C library's exp and pow are parameters with no hypothesis; m_sinpi is pinned by mathint-sinpi-whole and lanczos_sum by mathint-lanczos-sum-whole. The error term is proved exact in both branches of :435-446 by Fast2Sum (fts) and the representability of a rounding error (add_err). Smoke-tested on python3 3.15.2 against math.gamma with the statement transcribed (e computed with Fraction), 3 seeds x 30000-40000 arguments from -205 to 205, near 5.5246800407767296, 140, 200 and 1e-20, and random doubles: 0 mismatches. Rejected wrong functions on 3.15.2: z = 0 (no correction; gamma(-3.119713153812191e-08) differs), r*(1+z) instead of r + z*r (gamma(-7.77650065540048)), no 140 split (gamma(23.000000001)), and the first error formula for every absx (gamma(0.0002134654783962855))." },
  { id := "mathint-lgamma-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["m_lgamma"]
    statement := "For every C library and every x, m_lgamma(x) (called with errno == 0) returns: (x, 0) for NaN; (inf, 0) for +-inf; (inf, EDOM) for an integer <= 0; (0.0, 0) for 1 and 2; (-log(abs(x)), log's errno) for 0 < abs(x) < 1e-20; and for every other finite x, r = log(lanczos_sum(absx)) - g, r += (absx - 0.5)*(log(absx + g - 0.5) - 1), and for x < 0 r = logpi - log(fabs(m_sinpi(absx))) - log(absx) - r, every operation rounded once in that order, ERANGE if r is infinite and otherwise the errno the log calls left; logpi is the double 0x3ff250d048e7a1bd."
    source := "mathmodule.c:482-524 (special cases :488-494, integer arguments :496-505, \"tiny arguments\" :508-510, Lanczos :516-517, \"Use reflection formula to get value for negative x\" :518-520, ERANGE :521-522); logpi at :198", status := .proven
    prop := ``LgammaWhole, thm := some ``lgammaWhole_proven
    notes := "MathInt/FltGammaWhole.lean. The C log is a parameter with no hypothesis. Smoke-tested on python3 3.15.2 against math.lgamma with the statement transcribed, 3 seeds x 30000-40000 arguments including 10**2..10**308: 0 mismatches. Rejected wrong functions on 3.15.2: without the - lanczos_g (lgamma(-184.15124048173377) differs), log(absx + (g - 0.5)) instead of log(absx + g - 0.5) (lgamma(-2.007201980495199)), and the reflection regrouped as logpi - (log|s| + log(absx)) - r (lgamma(-2.883375798906698))." },
  { id := "mathint-fsum-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["math_fsum"]
    statement := "For every NaN choice of the platform's C + that returns a NaN (NanRule; the special-value results, NaN sign included, are mathint-fsum-paths), math.fsum, the whole body: PyObject_GetIter failing raises TypeError(\"'<tp_name cut to 200 bytes>' object is not iterable\"), the exception of a raising __iter__, or TypeError('<T>.__iter__() must return an iterator, not <R>'); an item failing ASSIGN_DOUBLE after finite floats whose processing did not raise has its exception raised (__float__ tried first, then __index__, else TypeError('must be real number, not <tp_name>')); for finite floats, processing raises only OverflowError('intermediate overflow in fsum') or MemoryError('math.fsum partials'), else the partials are finite nonzero doubles with the items' exact sum, special_sum and inf_sum are 0.0, and math.fsum raises the iterator's exception or returns fsum_tail_c (a line-by-line transcription of :1347-1385: special values, the top-down sum stopping at the first nonzero lo, the half-even test and the y == yr check) of the partials, for every stale lo; and witnesses pin each branch of the end: fsum([1e-16, 1.0, 1e16]) == 0x1.1c37937e08001p+53, fsum([1.0, 2**-53, -2**-200]) == 1.0, fsum([1.0, -1.5*2**-55, -2**-200]) == 1.0, fsum([1.0, 1e100, 1.0, -1e100]) == 2.0, fsum([-0.0]) and fsum([]) are +0.0, inf/-inf, overflow, inf and iterator-error cases."
    source := "mathmodule.c:1280-1396 (PyObject_GetIter at :1290-1292; ASSIGN_DOUBLE at :205-220 and :1305; the partials loop with the swap at :1309-1320, \"intermediate overflow in fsum\" at :1329-1332, appending at :1340-1343; the end at :1347-1385); Objects/abstract.c:2812-2834 (PyObject_GetIter) and :23-28 (type_error)", status := .proven
    prop := ``FsumWhole, thm := some ``fsumWhole_proven
    notes := "MathInt/FltFsumWhole.lean, model in MathInt/FltSum.lean (Seq, PyObject_GetIter, fsumIter, fsumWhile, fsum_tail_c). That the result is the correctly rounded sum for every list stays open (mathint-fsum-correctly-rounded). Witness bits checked with float.hex on python3 3.15.2. Rejected wrong functions: an end returning 0.0 (first witness), an end without the half-even correction (first witness gives 0x1.1c37937e08000p+53), a half-even test without the sign condition (second witness gives 1.0000000000000002), the adjustment without the y == yr check (third witness gives 0.9999999999999999), a top-down sum that does not stop at the first nonzero lo (first witness), plain left-to-right summation (fourth witness gives 0.0), a PyObject_GetIter that never fails (fsum(5) must raise TypeError(\"'int' object is not iterable\")), and __index__ tried before __float__. The witnesses are computed with the pod's NaN choice podNa by decide and carried to every NaN choice by fsum_indep (none of them is a NaN). Difftest seeds 134, 135 x 17000 at 100% (and 137, 138 x 17000 bit for bit after the NaN change), with non-iterables (long and non-ASCII tp_name), raising __iter__, __iter__ returning a non-iterator, half-even witnesses, and items raising in __float__ or __index__ after them. Awaiting re-review." },
  { id := "mathint-vector-norm-whole", pyFile := "Modules/mathmodule.c"
    pyFns := ["vector_norm"]
    statement := "For every vector, max and found_nan: vector_norm returns max for an infinite max, a NaN when found_nan, and max when max == 0.0 or n <= 1; when max is finite, positive, the largest fabs of finite coordinates and n >= 2: below 2**-1024 (max_e < -1023) every coordinate and max are divided by DBL_MIN exactly (times 2**1022) and the call recurses once into the scaled branch; otherwise scale = ldexp(1.0, -max_e) is exactly 2**-max_e, 0.5 <= max*scale < 1.0 (exact), every scaled coordinate has fabs < 1.0 and its dl_mul square has 0 <= pr.hi <= 1.0, the csum chain of dl_fast_sum from 1.0 is lossless (final csum + sum(sm.lo) == 1.0 + sum(pr.hi) exactly, 1 <= csum <= 2**62 for any n), and the result is the square root and differential correction of :1936-1944 applied to that csum, frac1 = the left-to-right rounded sum of the pr.lo and frac2 = that of the sm.lo, divided by scale."
    source := "mathmodule.c:1896-1945 (the preconditions in the comment at :1798-1803; the special cases :1904-1912; the subnormal rescaling :1913-1920; the asserts at :1922-1923, :1926, :1928, :1930; \"lossless addition\" at :1931; the correction :1936-1944)", status := .proven
    prop := ``VectorNormWhole, thm := some ``vectorNormWhole_proven
    notes := "MathInt/FltNormWhole.lean. csum <= 2**62 is inductive because fl(2**62 + 1) == 2**62, so no bound on n is needed. Not stated: the accuracy of the result (faithful rounding, the comment's claim); an exact search found no result off by more than 1 ulp. Smoke-tested on python3 3.15.2: 3 seeds x 30000-40000 vectors of 2-8 coordinates (one binade, wide spreads, subnormals), the transcribed body gives math.hypot bit for bit and every assert and the exact csum identity held. Rejected wrong functions on 3.15.2: scale = ldexp(1.0, 1 - max_e) (hypot(973.0, 377.0) differs and max*scale >= 1), csum started at 0.0 (hypot(973.0, 377.0)), and no differential correction (hypot of [7.033230615843636e-06, 0.0012995441246691874, 51.53330753860794, 0.00014704181166984653, 0.0001317366116364276, 0.0009187410247524444])." },
  { id := "mathint-integer-exec", pyFile := "Modules/mathintegermodule.c", pyFns := ["math_integer_exec"]
    statement := "math_integer_exec(module), for every module and any behaviour of its attributes: __name__ = 'math.integer' is set first; then for comb, factorial, gcd, isqrt, lcm and perm in turn the attribute is looked up and its __module__ set to 'math.integer'; the first exception ends it. On the module as created, whatever its name, all seven are 'math.integer' after it."
    source := "Modules/mathintegermodule.c:1242-1271", status := .proven
    prop := ``IntExec.ExecLaw, thm := some ``IntExec.execLaw_proven
    notes := "No other function satisfies the statement; refuted: __module__ 'math', perm left out, the module named last, a missing function passed over. Limit: making the string does not run out of memory. Difftest climain_diff.py area exec: the real slot on a module whose functions come from a __getattr__ that records and raises." },
  { id := "mathint-nextafter-place", pyFile := "Modules/mathmodule.c"
    pyFns := ["math.nextafter"]
    statement := "math.nextafter(x, y, steps), with the place of a float in the order of all floats (0 for both zeros, 1 for the least subnormal, inf last, negative ones mirrored), which < and == follow. steps None: the float one place from x towards y, y itself when x == y, a NaN when one is a NaN. steps an int: negative is ValueError, 0 gives x, a NaN x or y gives itself, x first; steps that reach or pass y give y, else the float that many places from x towards y. A zero on the way has the sign of x. Errors of the conversions pass, x first, then y, then steps."
    source := "mathmodule.c:2853-2965; Doc/library/math.rst (nextafter)", status := .proven
    prop := ``NextMend.Nextafter, thm := some ``NextMend.nextafter_proven
    notes := "MathInt/NextMend.lean. Wrong functions refuted there: y without steps and x with them, one step whatever steps is, no stop at y, y for steps=0. Limits: the C library's nextafter is F64.nextafter (IEEE 754); NaN payloads are not stated for steps None; the _AIX block is not compiled." },
  { id := "mathint-cmath-functions", pyFile := "Modules/cmathmodule.c"
    pyFns := ["if", "cmath_sqrt_impl", "cmath_acos_impl", "cmath_acosh_impl", "cmath_asinh_impl", "cmath_asin_impl", "cmath_atanh_impl", "cmath_atan_impl", "cmath_cosh_impl", "cmath_cos_impl", "cmath_sinh_impl", "cmath_sin_impl", "cmath_tanh_impl", "cmath_tan_impl", "cmath_exp_impl", "c_log", "cmath_log10_impl", "cmath_log_impl", "cmath_rect_impl", "cmath_exec"]
    statement := "What each function of cmath gives for every argument, and for whatever cos, sin, tan, cosh, sinh, tanh, exp, log, log1p, asinh, atan2 and hypot of the C library give for the arguments that are written out; + - * / and sqrt are rounded to double, one by one, and ldexp is exact but for subnormal results. An exception of the conversion of the argument goes on, and an errno that it leaves does not count. For z = x + iy with a part that is not finite the result follows rules on the signs and kinds of x and y, one for each function. sqrt: 0 and y for a zero; else s and |y|/(2s), exchanged for x < 0, with the sign of y on the imaginary part, where s is 2 sqrt(|x|/8 + hypot(|x|/8, |y|/8)), or, for two parts below 2^-1022, comes from both times 2^53 and is scaled by 2^-27. acos, acosh, asinh: with a part beyond a quarter of the largest double log(hypot(x/2, y/2)) + 2 log 2 and an atan2, with the signs written out; else the formulas with the two square roots of 1 -+ z, z -+ 1 or 1 +- iz; none of them raises. atanh: -atanh(-z) for x < 0; 1/z and pi/2 with the sign of y beyond the root of that quarter; at 1 and -1 with y = 0 a ValueError; at x = 1 with |y| below 2^-511 a logarithm of square roots; else log1p and atan2. asin, atan, sin, tan are -i f(iz) and cos is cosh(iz), errors included. cosh, sinh, exp: the products of cos y or sin y with cosh, sinh or exp of x; when x (|x| but for exp) is beyond log of that quarter, of x with 1 taken off its size, times e; a result with an infinite part is an OverflowError; an infinite x and a finite y that is not 0 give infinities (or zeros, for exp and -inf) with the signs of cos y and sin y; an infinite y is a ValueError, unless x is a NaN, or -inf for exp. tanh: the formula with tanh x, tan y and cosh x, for a large x the sign of x and 4 sin y cos y exp(-2|x|); an infinite y is a ValueError for a finite x only. The logarithm: atan2(y, x), and for the real part log of the hypot of the halves plus log 2 for a large part, of both times 2^53 less 53 log 2 for two parts below 2^-1022, log1p((a-1)(a+1) + b^2)/2 with a the larger and b the smaller size when hypot is from 0.71 to 1.73, else log(hypot). log10 is this over log 10, and a ValueError for 0. log without a base is this, and a ValueError for 0; with one, which is converted after z, it is the quotient of the two logarithms, and a ValueError when the base is 0 or its logarithm is 0, while a z that is 0 is no error then. rect: r is converted before phi; (r, r phi) for phi = 0, else r cos phi and r sin phi; the special values by a rule; a ValueError for an infinite phi unless r is 0 or a NaN. The errors are ValueError('math domain error') and OverflowError('math range error'). Importing the module adds pi, e, tau, inf, infj, nan and nanj in this order, each a given double, and the first that fails ends it with its exception."
    source := "Modules/cmathmodule.c:27-46, 57-90, 142-940, 956-974, 1052-1123, 1265-1294; Modules/_math.h:7-23", status := .proven
    prop := ``Cm.CmathHere, thm := some ``Cm.cmathHere
    notes := "Eighteen conjuncts of CmathHere, one for each function: SqrtAt with Root, AcosAt, AcoshAt, AsinhAt, Turned (asin, atan, sin, tan), AtanhAt with AtanhRight, CoshAt (also cos), SinhAt, ExpAt, TanhAt with NotFinite and Ranged, Log10At and LogAt with LogOf and LogAbs, RectAt, ExecLaw (MathInt/CmathLaws.lean, CmathWhole.lean; the rules for the special values and the constants by their bits are in CmathLaw.lean, where each table of the source is proven to be its rule at all entries that can be reached). An iff for each (CmathIff.lean) proves that the law leaves one result, but for cmath_exec. c_log is reached through log and log10. The rows named if are the ValueError and the OverflowError of the return converter. Wrong functions refuted: 65, three to seven for each (CmathWhole.lean). The quotient is _Py_c_quot, which has its own entry (Objects/complexobject.c). Limits: errno counts as 0 after a call that does not set it; what the C library sets is always overwritten here. The compiler makes no fused operations and computes in double, as on x86-64; sqrt and ldexp of the platform are those of IEEE 754; the logarithm of the constant DBL_MAX/4 is that of the library. Payload and sign of a NaN are not said. PyModule_Add is asked in turn, and making a float or a complex does not fail. Difftest: mathint_cmath_diff.py." }
]

end PyLean.MathInt
