import PyLean.Registry
import PyLean.CoreLibs.CalStat.StatSqrt
import PyLean.CoreLibs.CalStat.StatExact
import PyLean.CoreLibs.CalStat.StatFix
import PyLean.CoreLibs.CalStat.DistExact
import PyLean.CoreLibs.CalStat.StatKde
import PyLean.CoreLibs.CalStat.DistHollow
import PyLean.CoreLibs.CalStat.DecSqrtNearest
import PyLean.CoreLibs.CalStat.Overlap
import PyLean.CoreLibs.CalStat.PairWrong

/-! Registry entries for `Lib/statistics.py`. -/

namespace PyLean.CoreLibs.CalStat

open PyLean.Registry

private def st (id : String) (fns : List String) (s src : String) (p t : Lean.Name) : Entry :=
  { id := "calstat-statistics-" ++ id, pyFile := "statistics.py", pyFns := fns, statement := s,
    source := src, status := .proven, prop := p, thm := some t }

private def re (id bug : String) (fns : List String) (s src : String) (p t : Lean.Name) : Entry :=
  { id := "calstat-statistics-" ++ id, pyFile := "statistics.py", pyFns := fns, statement := s,
    source := src, status := .refuted, prop := p, thm := some t, bug := some bug }

private def op (id : String) (fns : List String) (s src note : String) (p : Lean.Name) : Entry :=
  { id := "calstat-statistics-" ++ id, pyFile := "statistics.py", pyFns := fns, statement := s,
    source := src, status := .open, prop := p, notes := note }

def statisticsEntries : List Entry := [
  st "coerce-exact" ["_coerce"]
    "_coerce(T, S) for every pair of classes (by identity, issubclass as MRO membership): the bool assertion, then the ten tests in source order with their results, else TypeError naming both classes; and the table over an abstract float subclass F: int/bool/Fraction with F give F in either order, Decimal with F raises, bool first asserts."
    "statistics.py:1566-1595" ``CoerceExact ``coerceExact_proven,
  st "float-sqrt-of-frac-exact" ["_float_sqrt_of_frac"]
    "_float_sqrt_of_frac(n, m) for every int n and m > 0: q = (n.bit_length() - m.bit_length() - 109) // 2, the shift by 2q of m (q >= 0) or of n (q < 0), the floor square root a of N // M (ValueError when negative) or-ed with 1 when a*a*M != N, then int true division by 1 or 2**-q (correctly rounded, OverflowError past the largest float)."
    "statistics.py:1706-1728" ``FloatSqrtOfFracExact ``floatSqrtOfFracExact_proven,
  st "mean-stdev-exact" ["_mean_stdev"]
    "_mean_stdev(data) for every fallible iterable: iter(), the per-item _ss steps, the iterator's exception, the coercion, n < 2; then float(sx/n) and _float_sqrt_of_frac of ((n*sxx - sx*sx)/n)/(n-1) for finite data, or (float(s), float(s)/float(s)) through the AttributeError branch for a NaN/infinity s."
    "statistics.py:1759-1769, 1521-1556" ``MeanStdevExact ``meanStdevExact_proven,
  st "median-grouped-exact" ["median_grouped"]
    "median_grouped over any element type, any fallible < and float(), any fallible iterable: sorted(data) (length hint included), the empty error, x = data[n//2], bisect_left then bisect_right from i (both loops given step by step), float(interval) then float(x) with ValueError becoming TypeError, then (x - interval/2.0) + interval*(n/2 - i)/(j - i) in binary64 in source order."
    "statistics.py:439-465; Modules/_bisectmodule.c:53-145, 233-325" ``MedianGroupedRow ``medianGroupedRow_proven,
  st "covariance-exact" ["covariance"]
    "covariance(x, y) over any element type and fallible sequences: len(x), len(y), the two StatisticsErrors, fsum(x)/n and fsum(y)/n, iter(x) and iter(y) when the generators are made, sumprod of the two lazy generators (p before q each step, a raising subtraction ending its generator), then sxy / (n - 1)."
    "statistics.py:675-684" ``CovarianceRow ``covarianceRow_proven,
  st "rank-exact" ["_rank"]
    "_rank over any element type, key function, fallible iterable, == and < (identity first): the ties test and its ValueError with repr(ties), map(key, data) zipped with positions and sorted (reverse) by the tuple comparison, i = start - 1, then each groupby group (compared with its first key) gets i + (size+1)/2 at its positions and i += size, every step given exactly."
    "statistics.py:1689-1703; Objects/listobject.c:2904-2938; Modules/itertoolsmodule.c:532-695" ``RankRow ``rankRow_proven,
  st "kde-exact" ["kde"]
    "kde(data, h, kernel, cumulative) for every list, h, name and flag: the four checks in order (repr(h) in the bandwidth message), the registered spec with each kernel's pdf/cdf lambda mirrored on t = (x - x_i) / h as it comes (float, Fraction or Decimal: Python operators, abs, **, <, sumprod, and math functions through PyFloat_AsDouble), sorted(data) and bandwidth = h * support at kde() time for bounded kernels, __doc__; each call over the current data: the generator consumed item by item by built-in sum (int loop, Neumaier float loop, generic loop), the unbounded sums, or the re-sort when len(data) changed, the bisect window [x - bandwidth, x + bandwidth] and the sums over it (cdf from i) divided by n*h or n; an unchanged length leaves the state alone. Corollaries: a Decimal x with the normal pdf raises TypeError naming 'decimal.Decimal' (_decimal) or 'Decimal' (_pydecimal), sNaN InvalidOperation; logistic/sigmoid convert t like float(t); a Fraction t gives float results."
    "statistics.py:812-929, 936-1092; Python/bltinmodule.c:2878-3111; Objects/floatobject.c:687-803" ``KdeRow ``kdeRow_proven,
  st "kde-random-exact" ["kde_random"]
    "kde_random for every generator: the same four checks, invcdf from the registered table, Random(seed), __doc__; each call is choice(data) (IndexError when empty; getrandbits(len.bit_length()) until below len) then random(), invcdf, h * that, and the sum."
    "statistics.py:1113-1137; Lib/random.py:245-252, 347-354" ``KdeRandomRow ``kdeRandomRow_proven,
  st "normaldist-init-exact" ["NormalDist.__init__"]
    "NormalDist(mu, sigma) for every mu and sigma of any type: the sigma < 0.0 check with its TypeError/InvalidOperation/StatisticsError, then float(mu), then float(sigma), in that order; float() pinned on every operand kind: str through PyFloat_FromString (NormalDist('1.5') is mu 1.5), Decimal sNaN raising ValueError, 'cannot convert signaling NaN to float' under C _decimal and 'Cannot convert ...' under _pydecimal, the InvalidOperation of a Decimal NaN sigma carrying _pydecimal's 'comparison involving (s)NaN' (C prints the signal list), int/Fraction rounding, TypeError otherwise."
    "statistics.py:1241-1244; Objects/floatobject.c:179-227, 1566-1585" ``NormalDistInitFull ``normalDistInitFull_proven,
  st "nd-samples-exact" ["NormalDist.samples"]
    "samples(n, seed) for every n and seed: Random(seed)'s TypeError for an unsupported seed type first, then repeat's n conversion (TypeError for a non-integer, OverflowError outside [-2**63, 2**63)), then [C _normal_dist_inv_cdf(rnd(), mu, sigma) for each of max(n, 0) draws] in order, the first error ending it."
    "statistics.py:1251-1257; Lib/random.py:169-171; Modules/itertoolsmodule.c:3744" ``NDSamplesFull ``ndSamplesFull_proven,
  st "nd-cdf-exact" ["NormalDist.cdf"]
    "cdf(x) for every x: zero sigma raises; otherwise 0.5 * erfc((mu - x) / (sigma * sqrt(2.0))) in binary64 with x converted as float arithmetic does, TypeError for non-numbers."
    "statistics.py:1269-1271" ``NDCdfExact ``ndCdfExact_proven,
  st "nd-zscore-exact" ["NormalDist.zscore"]
    "zscore(x) for every x: zero sigma raises; otherwise (x - mu) / sigma in binary64."
    "statistics.py:1339-1341" ``NDZscoreExact ``ndZscoreExact_proven,
  st "nd-inv-cdf-exact" ["NormalDist.inv_cdf"]
    "inv_cdf(p) for every p: the <= TypeError for non-numbers, InvalidOperation for a Decimal NaN (_pydecimal's 'comparison involving NaN'/'sNaN'; _decimal prints the signal list), StatisticsError outside (0, 1), otherwise C _normal_dist_inv_cdf(float(p), mu, sigma)."
    "statistics.py:1283-1285" ``NDInvCdfRow ``ndInvCdfRow_proven,
  st "nd-quantiles-exact" ["NormalDist.quantiles"]
    "quantiles(n) is [self.inv_cdf(i / n) for i in range(1, n)] with inv_cdf looked up on type(self), TypeError for a non-int n; for the base class and n >= 2 each i / n is the correctly rounded quotient."
    "statistics.py:1296" ``NDQuantilesExact ``ndQuantilesExact_proven,
  st "nd-quantiles-base" ["NormalDist.quantiles"]
    "For the base class and n >= 2, quantiles(n) is [inv_cdf(fl(i/n)) for i in range(1, n)]."
    "statistics.py:1296" ``NDQuantilesBase ``ndQuantilesBase_proven,
  st "nd-overlap-exact" ["NormalDist.overlap"]
    "overlap(other) for every pair, with the variance and cdf of the instances' classes: the TypeError, the (sigma, mu) tuple ordering with its identity shortcut (a shared slot object, a shared NaN included, counts as equal), the zero-variance error, the equal-variance erfc branch, and 1 - (|F_Y(x1) - F_X(x1)| + |F_Y(x2) - F_X(x2)|) at the two crossing points, in binary64 in source order."
    "statistics.py:1314-1330" ``NDOverlapExact ``ndOverlapExact_proven,
  { id := "calstat-statistics-nd-overlap-crossing"
    pyFile := "statistics.py"
    pyFns := ["NormalDist.overlap"]
    statement := "NormalDist.overlap, the body once for any arithmetic: in binary64 it is the model of the method, and in every ordered " ++
      "field (exact arithmetic, with any log, sqrt, erfc and cdf): (1) for 0 < s1 < s2, log(s2**2/s1**2) > 0 and an exact root of " ++
      "(m2-m1)**2 + (s2**2-s1**2)*log(s2**2/s1**2), the result is 1 - (|F2(x1)-F1(x1)| + |F2(x2)-F1(x2)|) for two different points " ++
      "x1, x2 at which the two densities agree, (x-m1)**2/s1**2 - (x-m2)**2/s2**2 = log(s2**2/s1**2); (2) for equal deviations it is " ++
      "erfc(|m2-m1|/(2*s1*sqrt(2))); (3) overlap(X, Y) = overlap(Y, X); (4) a zero deviation raises StatisticsError."
    source := "Lib/statistics.py:1298-1330 (docstring: the overlapping area; the comment on commutativity at 1318)"
    status := .proven
    prop := ``OverlapCrossing
    thm := some ``overlapCrossing_proven
    notes := "The hypotheses on log and sqrt are properties of the real functions. With calstat-statistics-nd-overlap-exact, which " ++
      "has the TypeError and what a subclass changes. Limit: no bound on the error of the binary64 result. Wrong functions refuted " ++
      "in Lean: a with the wrong sign (not_a) or a sum (not_aSum), dv*log subtracted in the root (not_dv), one point twice " ++
      "(not_twice), the difference of the distances (not_diff), the area that does not overlap (not_rest), a constant (not_const). " ++
      "Checked: python3 difftest/statistics_overlap_diff.py --cases 20000, seeds 1-4." },
  st "nd-variance-exact" ["NormalDist.variance"]
    "variance is the correctly rounded square of sigma (+0.0 for a zero, +inf for an infinity, NaN for NaN), never negative even for a negative sigma."
    "statistics.py:1370" ``NDVarianceExact ``ndVarianceExact_proven,
  st "nd-add-exact" ["NormalDist.__add__"]
    "X + Y and X + c for every operand: NormalDist(mu1 + mu2, hypot(sigma1, sigma2)) for an instance, NormalDist(mu + c, sigma) for a number, TypeError otherwise; the result is always a NormalDist."
    "statistics.py:1382-1384" ``NDAddExact ``ndAddExact_proven,
  st "nd-sub-exact" ["NormalDist.__sub__"]
    "X - Y and X - c for every operand, as for __add__ with the means subtracted."
    "statistics.py:1396-1398" ``NDSubExact ``ndSubExact_proven,
  st "nd-mul-exact" ["NormalDist.__mul__"]
    "X * c for every operand: NormalDist(mu * c, sigma * fabs(c)) for a number, the str and operator TypeErrors, and for an instance Y the __rmul__ round trip followed by fabs's TypeError naming Y's class cut to 50 UTF-8 bytes (PyFloat_AsDouble's %.50s; a multibyte character at the cut dropped)."
    "statistics.py:1406; Objects/floatobject.c:273-274" ``NDMulExact ``ndMulExact_proven,
  st "nd-div-exact" ["NormalDist.__truediv__"]
    "X / c for every operand: NormalDist(mu / c, sigma / fabs(c)) for a number (ZeroDivisionError first for zero), TypeError for non-numbers and for an instance (binop_type_error's '%.100s': type names cut to 100 UTF-8 bytes)."
    "statistics.py:1414; Objects/abstract.c:998-1008" ``NDDivExact ``ndDivExact_proven,
  st "nd-repr-exact" ["NormalDist.__repr__"]
    "repr(X) is type(X).__name__ + '(mu=' + repr(mu) + ', sigma=' + repr(sigma) + ')'."
    "statistics.py:1443" ``NDReprExact ``ndReprExact_proven,
  st "register-table" ["register"]
    "The kernel table that kde looks names up in is exactly the one the nine register decorations build in source order: fifteen names, each bound to its builder's spec."
    "statistics.py:812-929" ``RegisterTable ``registerTable_proven,
  st "normal-kernel-exact" ["normal_kernel", "register"]
    "normal/gauss: pdf exp(-1/2*t*t)/sqrt(2pi), cdf 1/2*erfc(t/-sqrt(2)), invcdf C _normal_dist_inv_cdf(t, 0.0, 1.0), no support, constants pinned."
    "statistics.py:822-829" ``NormalKernelExact ``normalKernelExact_proven,
  st "logistic-kernel-exact" ["logistic_kernel"]
    "logistic: the exact pdf, cdf and invcdf closures, no support."
    "statistics.py:832-838" ``LogisticKernelExact ``logisticKernelExact_proven,
  st "sigmoid-kernel-exact" ["sigmoid_kernel"]
    "sigmoid: the exact closures with 1/pi, 2/pi, pi/2 pinned."
    "statistics.py:841-850" ``SigmoidKernelExact ``sigmoidKernelExact_proven,
  st "rectangular-kernel-exact" ["rectangular_kernel"]
    "rectangular/uniform: pdf 1/2, cdf t/2 + 1/2, invcdf 2p - 1, support 1.0."
    "statistics.py:853-858" ``RectangularKernelExact ``rectangularKernelExact_proven,
  st "triangular-kernel-exact" ["triangular_kernel"]
    "triangular: the exact closures, including the sign-dependent cdf and the two sqrt branches of invcdf."
    "statistics.py:861-866" ``TriangularKernelExact ``triangularKernelExact_proven,
  st "parabolic-kernel-exact" ["parabolic_kernel"]
    "parabolic/epanechnikov: the exact closures (float_pow, sumprod, acos, cos)."
    "statistics.py:869-874" ``ParabolicKernelExact ``parabolicKernelExact_proven,
  st "quartic-kernel-exact" ["quartic_kernel"]
    "quartic/biweight: the exact pdf and cdf, and invcdf = _newton_raphson(_quartic_invcdf_estimate, cdf, pdf)."
    "statistics.py:896-902" ``QuarticKernelExact ``quarticKernelExact_proven,
  st "triweight-kernel-exact" ["triweight_kernel"]
    "triweight: the exact pdf and cdf, and invcdf = _newton_raphson(_triweight_invcdf_estimate, cdf, pdf)."
    "statistics.py:913-919" ``TriweightKernelExact ``triweightKernelExact_proven,
  st "cosine-kernel-exact" ["cosine_kernel"]
    "cosine: the exact closures with pi/4 and pi/2 pinned."
    "statistics.py:922-929" ``CosineKernelExact ``cosineKernelExact_proven,
  st "newton-exact" ["_newton_raphson"]
    "f_inv(y) starts at the estimate and steps x -= (f(x) - y) / f_prime(x) while abs(f(x) - y) > tolerance, for every float tolerance (the default is the binary64 1e-12), every error of the callables propagating in call order."
    "statistics.py:876-883" ``NewtonExact ``newtonExact_proven,
  st "quartic-estimate-exact" ["_quartic_invcdf_estimate"]
    "The exact piecewise estimate for every float p, every literal at its binary64 value, ** the full float_pow: a negative base (p outside [0, 1]) gives the complex _Py_c_pow value len*cos(pi*y), len*sin(pi*y), carried through - 1.0 and * sign by the mixed-mode complex rules."
    "statistics.py:885-893; Objects/floatobject.c:687-803; Objects/complexobject.c:40-69, 150-157, 310-339, 740-773" ``QuarticEstimateFull ``quarticEstimateFull_proven,
  st "triweight-estimate-exact" ["_triweight_invcdf_estimate"]
    "The exact piecewise estimate for every float p, every literal at its binary64 value, ** the full float_pow (complex for p outside [0, 1])."
    "statistics.py:904-910; Objects/floatobject.c:687-803; Objects/complexobject.c:40-69, 150-157, 310-339, 740-773" ``TriweightEstimateFull ``triweightEstimateFull_proven,
  st "inv-cdf-twins" ["_normal_dist_inv_cdf"]
    "Both twins' full outcome for every p, mu, sigma: C raises ValueError('inv_cdf undefined for these parameters') for p <= 0 or p >= 1, a zero denominator or a tail r outside (0, 1), else the value; Python divides (ZeroDivisionError) and calls math.log/math.sqrt (their ValueErrors at p = 0.0, 1.0 and outside (0, 1)); and wherever C returns a value Python returns the same float (log of (0,1) finite and non-positive, log(nan) nan)."
    "statistics.py:1798-1873; Modules/_statisticsmodule.c:34-126" ``InvCdfTwinsFull ``invCdfTwinsFull_proven,
  st "sum-exact" ["_sum"]
    "For any mix of finite values, _sum returns the exact rational sum and the count, with the coerced type."
    "docstring of _sum" ``SumExact ``sumExact_proven,
  st "mean-fractions" ["mean"]
    "mean of Fractions is the exact mean as a Fraction; mean([]) raises StatisticsError."
    "docstring of mean" ``MeanFractions ``meanFractions_proven,
  st "mean-ints" ["mean", "_convert"]
    "mean of ints is an int when the exact mean is whole and otherwise the correctly rounded float."
    "docstring of mean; statistics.py:1631-1636" ``MeanInts ``meanInts_proven,
  st "mean-floats" ["mean", "_convert"]
    "mean of finite floats is the exact mean correctly rounded."
    "docstring of _sum (no round-off)" ``MeanFloats ``meanFloats_proven,
  re "mean-int-subclass" "corelibs-statistics-mean-intenum-valueerror"
    ["mean", "_convert"]
    "mean of valid members of an int subclass does not raise ValueError."
    "Doc/library/statistics.rst, mean" ``MeanIntSubclass ``meanIntSubclass_refuted,
  st "variance-fractions" ["variance", "pvariance", "_ss"]
    "variance and pvariance of Fractions are the exact sum of squared deviations from the mean over n-1 and n, as Fraction."
    "docstrings of variance, pvariance, _ss" ``VarianceFractions ``varianceFractions_proven,
  st "variance-with-mean" ["variance", "pvariance", "_ss"]
    "For Fractions, passing the mean as xbar or mu gives the same result as not passing it."
    "docstring of variance" ``VarianceWithMean ``varianceWithMean_proven,
  st "stdev-of-variance" ["stdev", "pstdev", "_mean_stdev"]
    "stdev and pstdev apply _float_sqrt_of_frac to the exact variance; _mean_stdev agrees with mean and stdev."
    "docstrings of stdev, pstdev" ``StdevOfVariance ``stdevOfVariance_proven,
  st "exact-ratio-spec" ["_exact_ratio", "_isfinite"]
    "_exact_ratio gives the value with a positive denominator for finite numbers, (x, None) exactly for what _isfinite calls non-finite, TypeError for non-numbers."
    "docstring of _exact_ratio; statistics.py:1613" ``ExactRatioSpec ``exactRatioSpec_proven,
  re "coerce-order" "corelibs-statistics-coerce-set-order" ["_coerce"]
    "The result of reduce(_coerce, types, int) does not depend on the order of the set of types."
    "invariant: same input, same outcome" ``CoerceOrderIndependent ``coerceOrderIndependent_refuted,
  st "coerce-builtin-order" ["_coerce"]
    "On int, bool, float, Fraction and Decimal the outcome of the reduction does not depend on the order."
    "narrowing of coerce-order" ``CoerceBuiltinOrder ``coerceBuiltinOrder_proven,
  st "convert-spec" ["_convert"]
    "_convert keeps a Fraction, gives a whole value to an unrestricted int type and a non-whole value the rounded float, for every int subclass."
    "statistics.py:1624-1641" ``ConvertSpec ``convertSpec_proven,
  st "fail-neg" ["_fail_neg"]
    "_fail_neg passes values through when none is negative and otherwise raises StatisticsError(errmsg)."
    "docstring" ``FailNegSpec ``failNegSpec_proven,
  st "harmonic-exact" ["harmonic_mean"]
    "For two or more positive Fractions harmonic_mean is n / sum(1/x) exactly; one non-negative value is returned as it is; empty data raises."
    "docstring" ``HarmonicMeanExact ``harmonicMeanExact_proven,
  st "harmonic-early-out" ["harmonic_mean"]
    "A zero met before any negative value gives 0 whatever follows; a negative value met before any zero raises."
    "actual behaviour, kept by decision in gh-82563" ``HarmonicEarlyOut ``harmonicEarlyOut_proven,
  st "integer-sqrt-rto" ["_integer_sqrt_of_frac_rto"]
    "For n >= 0, m > 0 the result is the floor a of sqrt(n/m), with the low bit set when the root is inexact."
    "docstring: round-to-odd" ``IntegerSqrtRto ``integerSqrtRto_proven,
  st "float-sqrt-basic" ["_float_sqrt_of_frac"]
    "_float_sqrt_of_frac(0, m) is 0.0 and _float_sqrt_of_frac(k*k, 1) is float(k) for 0 < k < 2**53."
    "docstring (narrowing of float-sqrt-rounded)" ``FloatSqrtBasic ``floatSqrtBasic_proven,
  op "float-sqrt-rounded" ["_float_sqrt_of_frac"]
    "_float_sqrt_of_frac(n, m) is the correctly rounded square root of n/m."
    "docstring"
    "Stated in rationals. Needs the double-rounding argument for round-to-odd: a 109-bit odd result rounds to 53 bits as the exact root does. Not attempted." ``FloatSqrtCorrectlyRounded,
  st "decimal-sqrt-sign" ["_decimal_sqrt_of_frac"]
    "_decimal_sqrt_of_frac(0, m) is 0, and (-n, -m) gives the same as (n, m)."
    "statistics.py:1736-1739" ``DecimalSqrtSign ``decimalSqrtSign_proven,
  st "sqrtprod" ["_sqrtprod"]
    "_sqrtprod with a zero factor is 0.0; sqrtprod(4, 9) == 6 and sqrtprod(1e308, 1e308) == 1e308 through the rescaling."
    "docstring" ``SqrtprodSpec ``sqrtprodSpec_proven,
  st "rank" ["_rank"]
    "Only ties='average' exists, there is one rank per item, and the docstring examples hold, including idempotence and reverse."
    "docstring" ``RankSpec ``rankSpec_proven,
  st "median-order" ["median", "median_low", "median_high"]
    "For items with an integer key the low and high medians are items of the data, in order, equal for odd sizes, and split the data in half; median is the middle item or the average of the two."
    "docstrings" ``MedianOrder ``medianOrder_proven,
  st "grouped-bounds" ["median_grouped"]
    "In median_grouped on sorted data, i <= n//2 < j <= n, so the run length j - i is positive; empty data raises."
    "statistics.py:446-465" ``GroupedBounds ``groupedBounds_proven,
  st "mode-spec" ["mode", "multimode"]
    "For == an equivalence, multimode lists exactly the items of maximal count, mode is its first item and the first such item in the data; empty data: mode raises, multimode gives []."
    "docstrings" ``ModeSpec ``modeSpec_proven,
  st "quantiles-inclusive" ["quantiles"]
    "With method='inclusive' on sorted Fractions the indices stay in range and each cut point lies between two neighbours, hence between minimum and maximum."
    "docstring" ``QuantilesInclusive ``quantilesInclusive_proven,
  st "quantiles-exclusive" ["quantiles"]
    "With method='exclusive' the clamp keeps both indices valid and an interior cut point lies between two neighbours."
    "statistics.py:1216-1221" ``QuantilesExclusive ``quantilesExclusive_proven,
  st "quantiles-shape" ["quantiles"]
    "n < 1 and empty data raise; two or more Fractions give n - 1 cut points with either method."
    "docstring: Returns a list of (n - 1) cut points" ``QuantilesShape ``quantilesShape_proven,
  re "quantiles-method" "corelibs-statistics-quantiles-method-unchecked" ["quantiles"]
    "An unknown method raises ValueError whenever there is data."
    "statistics.py:1224" ``QuantilesMethodChecked ``quantilesMethodChecked_refuted,
  st "fmean-checks" ["fmean"]
    "fmean raises for empty data without weights, for a length mismatch, and for zero total weight."
    "docstring" ``FmeanChecks ``fmeanChecks_proven,
  st "fmean-exact" ["fmean"]
    "fmean is fsum over the count, and with weights sumprod over the sum of the weights; each step's exception comes out, and sumprod's ValueError becomes the length message."
    "Lib/statistics.py:182-222" ``FmeanExact ``fmeanExact_proven,
  st "geometric-exact" ["geometric_mean"]
    "After its scan geometric_mean is exp of the mean of the logarithms; a NaN total is NaN, a zero gives 0.0 or NaN with an infinity, and a failure comes out."
    "Lib/statistics.py:225-262" ``GeometricExact ``geometricExact_proven,
  st "pdf-exact" ["NormalDist.pdf"]
    "pdf of a float is exp(-0.5 * z * z) / (sqrt(tau) * sigma) for every non-zero sigma, including one whose square underflows."
    "Lib/statistics.py:1259-1265" ``PdfExact ``pdfExact_proven,
  st "geometric-checks" ["geometric_mean"]
    "geometric_mean raises for empty data, gives 0.0 for zeros, and a negative value after a zero still raises."
    "docstring" ``GeometricChecks ``geometricChecks_proven,
  st "two-input-checks" ["covariance", "correlation", "linear_regression"]
    "Length mismatch, fewer than two points and an unknown method raise, in source order; proportional=True gives intercept 0.0."
    "docstrings" ``TwoInputChecks ``twoInputChecks_proven,
  re "correlation-constant" "corelibs-statistics-correlation-constant-undetected"
    ["correlation"]
    "correlation raises StatisticsError for constant x."
    "Doc/library/statistics.rst:757" ``ConstantInputDetected ``constantInputDetected_refuted,
  re "correlation-bounded" "corelibs-statistics-correlation-out-of-range" ["correlation", "_sqrtprod"]
    "correlation returns a value in [-1, 1]."
    "docstring" ``CorrelationBounded ``correlationBounded_refuted,
  st "kernels-centred" ["register", "normal_kernel", "logistic_kernel", "sigmoid_kernel",
      "rectangular_kernel", "triangular_kernel", "parabolic_kernel", "quartic_kernel",
      "triweight_kernel", "cosine_kernel"]
    "Under the exact libm values of C99 Annex F, every kernel has cdf(0) == 0.5 for each registered name, and the polynomial bounded kernels have cdf(-1) == 0, cdf(1) == 1, support 1.0."
    "kernel definitions" ``KernelsCentred ``kernelsCentred_proven,
  st "newton-post" ["_newton_raphson", "_quartic_invcdf_estimate", "_triweight_invcdf_estimate"]
    "When the Newton loop ends, f(x) is within the tolerance of y; both estimates are 0 at p = 0.5."
    "docstring of f_inv" ``NewtonPost ``newtonPost_proven,
  st "kde-checks" ["kde", "kde_random"]
    "kde and kde_random check empty data, the type of the first element, h <= 0.0 and the kernel name, in that order; kde_random makes one value per draw."
    "docstrings" ``KdeChecks ``kdeChecks_proven,
  st "kde-cdf-outside" ["kde"]
    "The cdf of a bounded kernel is exactly 0.0 below the data and 1.0 above it."
    "cdf contract; statistics.py:1076-1084" ``KdeCdfOutside ``kdeCdfOutside_proven,
  st "normaldist-init" ["NormalDist.__init__", "NormalDist.mean", "NormalDist.median",
      "NormalDist.mode", "NormalDist.stdev", "NormalDist.variance", "NormalDist.__getstate__",
      "NormalDist.__setstate__"]
    "NormalDist refuses a negative sigma; a constructed object reports mu and sigma back, variance is stdev*stdev, and the pickling state round-trips."
    "docstrings" ``NormalDistInit ``normalDistInit_proven,
  st "normaldist-arith" ["NormalDist.__add__", "NormalDist.__sub__", "NormalDist.__mul__",
      "NormalDist.__truediv__", "NormalDist.__pos__", "NormalDist.__neg__", "NormalDist.__rsub__"]
    "With a constant, + and - translate mu, * and / scale mu by c and sigma by |c|, -(-x) is x, c - x is -(x - c), and dividing by zero raises."
    "docstrings" ``NormalDistArith ``normalDistArith_proven,
  st "normaldist-sum" ["NormalDist.__add__", "NormalDist.__sub__"]
    "X + Y and X - Y add and subtract the means and take hypot of the sigmas; the means of X + Y and Y + X agree."
    "docstrings" ``NormalDistSum ``normalDistSum_proven,
  op "normaldist-hypot-commutes" ["NormalDist.__add__"]
    "hypot(a, b) == hypot(b, a) for finite a, b, so X + Y == Y + X."
    "invariant"
    "vector_norm accumulates in argument order, so it needs an error analysis of the compensated sum; a scan of 300000 random pairs found no difference." ``HypotCommutes,
  st "normaldist-eq-hash" ["NormalDist.__eq__", "NormalDist.__hash__", "NormalDist.__repr__"]
    "__eq__ is symmetric, equal objects hash equal whatever the identity hash of a NaN field, also for 0.0 and -0.0, and __repr__ shows type(self).__name__, mu and sigma with repr(float)."
    "docstrings" ``NormalDistEqHash ``normalDistEqHash_proven,
  st "normaldist-undefined" ["NormalDist.pdf", "NormalDist.cdf", "NormalDist.zscore",
      "NormalDist.overlap", "NormalDist.inv_cdf"]
    "With sigma == 0, pdf, cdf, zscore and overlap raise StatisticsError; p outside 0 < p < 1 raises in inv_cdf."
    "docstrings; Lib/statistics.py:1259-1341" ``NormalDistUndefined ``normalDistUndefined_proven,
  st "inv-cdf-centre" ["NormalDist.inv_cdf", "NormalDist.quantiles", "NormalDist.samples",
      "_normal_dist_inv_cdf"]
    "inv_cdf(0.5) == mu for finite mu and sigma; quantiles(n) gives n - 1 values and samples one value per draw when they succeed."
    "docstrings" ``InvCdfCentre ``invCdfCentre_proven,
  st "from-samples-short" ["NormalDist.from_samples"]
    "from_samples needs two points and raises the StatisticsError of _mean_stdev otherwise."
    "statistics.py:1762-1763" ``FromSamplesShort ``fromSamplesShort_proven,
  re "sqrtprod-accurate" "calstat-statistics-sqrtprod-partial-underflow" ["_sqrtprod"]
    "For positive finite floats x, y, _sqrtprod(x, y) is a finite float v with |v*v - x*y| <= 2**-50 * x*y."
    "Lib/statistics.py:1773 (docstring: improved accuracy, without overflow/underflow)"
    ``SqrtprodAccurate ``sqrtprodAccurate_refuted,
  re "correlation-proportional" "calstat-statistics-sqrtprod-partial-underflow" ["correlation", "_sqrtprod"]
    "For exactly proportional normal-float data y = c*x, c > 0, x not constant, correlation(x, y) is within 2**-50 of 1."
    "Lib/statistics.py:691-692; docstring of _sqrtprod"
    ``CorrelationProportional ``correlationProportional_refuted,
  re "decimal-sqrt-half-even" "calstat-statistics-decimal-sqrt-tie" ["_decimal_sqrt_of_frac"]
    "Whenever sqrt(n/m) is rational, _decimal_sqrt_of_frac(n, m) is its 28-digit half-even rounding."
    "Lib/statistics.py:1732 (docstring: correctly rounded)" ``DecimalSqrtHalfEven ``decimalSqrtHalfEven_refuted,
  { id := "calstat-statistics-decimal-sqrt-nearest"
    pyFile := "statistics.py"
    pyFns := ["_decimal_sqrt_of_frac"]
    statement := "_decimal_sqrt_of_frac(n, m), default context: (1) for n, m > 0 with 10**-999999 <= n/m < 10**999999 it returns a value " ++
      "r = j * 10**z, 0 < j < 10**28, and no other such value y is nearer to sqrt(n/m): n/m <= ((r+y)/2)**2 for y > r and " ++
      "((r+y)/2)**2 <= n/m for y < r; (2) 0 for n = 0; (3) (-n, -m) gives the same as (n, m); (4) with one of them negative it " ++
      "raises InvalidOperation from Decimal.sqrt, and with m = 0 DivisionByZero. The result is compared as a number: its exponent (0.5 or 0.50) is not stated. (4) is said for |n/m| in the range of (1)."
    source := "Lib/statistics.py:1731-1756; the docstring's 'correctly rounded', up to the choice at a tie"
    status := .proven
    prop := ``DecimalSqrtFrac
    thm := some ``decimalSqrtFrac_proven
    notes := "At an exact tie the value that Decimal.sqrt gave stays, which is not always the half-even one " ++
      "(calstat-statistics-decimal-sqrt-half-even, refuted). The proof bounds the quotient's half unit and shows that one step to a " ++
      "neighbour is enough, powers of ten included. Limits: the default context (28 digits, half-even); quotients outside the " ++
      "exponent range, where Decimal overflows or underflows, are left out. The root of the model is the exact root rounded " ++
      "half-even. Wrong functions refuted in Lean: the root of the rounded quotient as it is (not_rootOnly), no step up (not_noPlus), " ++
      "no step down (not_noMinus), always a step up (not_always), the tests the wrong way round (not_swapped), the signs not turned " ++
      "(not_noTurn), a zero that raises (not_zero). Checked: python3 difftest/statistics_dsqrt_diff.py --cases 20000, seeds 1-4, " ++
      "which also checks (1) on CPython's results." },
  re "quantiles-inclusive-in-range" "calstat-statistics-quantiles-inclusive-outside-range" ["quantiles"]
    "With method='inclusive' every cut point of finite float data lies between the minimum and the maximum."
    "Lib/statistics.py:1188-1190" ``QuantilesInclusiveInRange ``quantilesInclusiveInRange_refuted,
  st "quantiles-hf" ["quantiles"]
    "For Fraction data, n < 1 raises before the data is read; with two or more points the cut points are Hyndman-Fan definition 7 ('inclusive') or 6 ('exclusive', extended linearly past the ends) of sorted(data) at i/n, exactly; an unknown method raises ValueError."
    "Lib/statistics.py:1149-1170 (R6/R7), 1176-1224" ``QuantilesHF ``quantilesHF_proven,
  st "quantiles-iter" ["quantiles"]
    "With n < 1 quantiles raises before touching the iterable; otherwise the iterator's exception comes out before any comparison; an iterable that ends normally behaves as the list of its items."
    "Lib/statistics.py:1193-1196" ``QuantilesIter ``quantilesIter_proven,
  st "linreg-proportional" ["linear_regression"]
    "For int data, linear_regression(x, y, proportional=True) checks the lengths, then computes the exact sums sum(x*y) and sum(x*x) (sumprod is exact on ints), converts them to float (OverflowError past the float range), raises 'x is constant' when sum(x*x) == 0, and otherwise returns float(sum(x*y)) / float(sum(x*x)) with intercept 0.0: the correctly rounded least-squares slope through the origin when both sums are below 2**53."
    "Lib/statistics.py:745-805 (docstring: fit through the origin, intercept always 0.0)" ``LinRegProportional ``linRegProportional_proven,
  st "fmean-ints" ["fmean"]
    "For int data with magnitudes summing below 2**53 and len() truthful or raising a TypeError (an iterator, decided by the class relation H), fmean is the correctly rounded mean, StatisticsError for no data; an exception of the iterator propagates; another exception of len() propagates before iteration."
    "Lib/statistics.py:182-207" ``FmeanInts ``fmeanInts_proven,
  st "fmean-weighted-ints" ["fmean"]
    "For int data and int weights (sum(x*w) and the weights' magnitudes below 2**53), fmean(data, weights) is sum(x*w) / sum(w) correctly rounded (a signed zero for a zero numerator), raises for zero total weight, turns sumprod's ValueError and any ValueError (under H) of the data iterator into the length error, and lets any other iterator exception through."
    "Lib/statistics.py:209-222" ``FmeanWeightedInts ``fmeanWeightedInts_proven,
  st "normaldist-eq" ["NormalDist.__eq__", "NormalDist.__hash__"]
    "__eq__ is NotImplemented for non-NormalDist, true iff mu and sigma compare equal, symmetric, transitive, reflexive iff no NaN; equal objects hash equal (whatever the identity hash of a NaN) and give the same pdf(x), cdf(x) (erfc(+-0) equal) and zscore(x) up to ==."
    "Lib/statistics.py:1432-1440 (docstrings)" ``NormalDistEq ``normalDistEq_proven,
  st "from-samples-twin" ["NormalDist.from_samples"]
    "For Fraction data, NormalDist.from_samples(data) has the same outcome as NormalDist(mean(data), stdev(data)): the correctly rounded exact mean and _float_sqrt_of_frac of the exact sample variance, the same OverflowError; fewer than two points raise."
    "Lib/statistics.py:1246-1249, 1759-1769; Doc/library/statistics.rst:918-919" ``FromSamplesTwin ``fromSamplesTwin_proven,
  re "from-samples-fmean" "calstat-statistics-from-samples-not-fmean-stdev" ["NormalDist.from_samples"]
    "For float data, from_samples(data) has the outcome of NormalDist(fmean(data), stdev(data)), as the documentation says."
    "Doc/library/statistics.rst:918-919" ``FromSamplesFmeanStdev ``fromSamplesFmeanStdev_refuted,
  re "from-samples-twin-floats" "calstat-statistics-from-samples-not-fmean-stdev" ["NormalDist.from_samples", "_mean_stdev"]
    "For float data, from_samples(data) has the outcome of NormalDist(mean(data), stdev(data))."
    "the Fraction twin from-samples-twin, extended to floats" ``FromSamplesTwinFloats ``fromSamplesTwinFloats_refuted,
  st "normaldist-hash-value" ["NormalDist.__hash__"]
    "With no NaN field, hash(NormalDist(mu, sigma)) is the tuple hash of the field hashes, and each finite non-zero field hashes as its exact value (the numeric hash: r * den = |num| mod 2**61-1, as hash(Fraction(x))); zeros hash 0, infinities +-314159; a NaN field hashes by identity, an input of the model."
    "Lib/statistics.py:1438-1440; Doc/library/stdtypes.rst, hashing of numeric types" ``NormalDistHashValue ``normalDistHashValue_proven,
  st "fmean-weights-arg" ["fmean"]
    "Weights that are not a list or tuple are copied by list() first, whose exception propagates before the data is read; a list or tuple (subclasses included) is iterated inside sumprod's try, so an exception of its iter() or of its iterator before the data ends becomes the length StatisticsError when it is a ValueError (under H) and comes out otherwise."
    "Lib/statistics.py:209-215" ``FmeanWeightsArg ``fmeanWeightsArg_proven,
  st "fmean-floats" ["fmean"]
    "If math.fsum is correctly rounded (the open mathint-fsum-correctly-rounded, a hypothesis), fmean of finite float data with a non-zero exact sum S is round(round(S) / n), for a sequence or an iterator."
    "Lib/statistics.py:183, 192-207" ``FmeanFloats ``fmeanFloats_proven,
  st "geometric-scan" ["geometric_mean"]
    "geometric_mean of positive data is exp(fsum(map(log, data)) / n) (NaN for a NaN sum); with zeros it is 0.0, or NaN when the sum of the logs of the positive items is NaN or +inf; the first negative item raises after the logs of the items before it; empty data raises."
    "Lib/statistics.py:225-262" ``GeometricScan ``geometricScan_proven,
  st "pdf-shape" ["NormalDist.pdf"]
    "For positive sigma, pdf is symmetric about mu (equal computed distances give equal densities, any exp), pdf(mu) is 1/(sqrt(tau)*sigma) given exp(-0.0) == 1, and pdf(+-inf) is 0.0 given exp(-inf) == 0."
    "Lib/statistics.py:1259-1265; C99 Annex F" ``PdfShape ``pdfShape_proven,
  st "linreg-centred" ["linear_regression"]
    "linear_regression(x, y) with an intercept is the regression through the origin of the centred data [xi - fmean(x)], [yi - fmean(y)], with intercept fmean(y) - slope * fmean(x); fsum(x) / n is fmean(x)."
    "Lib/statistics.py:790-805" ``LinRegCentred ``linRegCentred_proven,
  st "median-empty" ["median", "median_low", "median_high"]
    "median, median_low and median_high of empty data raise StatisticsError('no median for empty data')."
    "Lib/statistics.py:343-344, 369-370, 391-392" ``MedianEmpty ``medianEmpty_proven,
  st "quantiles-one" ["quantiles"]
    "quantiles of one data point, n >= 1, is that point repeated n - 1 times, whatever the method."
    "Lib/statistics.py:1199-1201" ``QuantilesOne ``quantilesOne_proven,
  st "convert-branches" ["_convert"]
    "_convert returns a float or Decimal (NaN and infinities included) of type T as it is, and turns a Fraction into a Decimal through T(numerator) / T(denominator), the 28-digit half-even rounding."
    "Lib/statistics.py:1624-1641" ``ConvertBranches ``convertBranches_proven,
  st "decimal-paths" ["mean", "variance", "pvariance", "stdev", "pstdev", "_convert"]
    "On finite Decimal data, mean and (p)variance are the exact values rounded to 28 digits and (p)stdev is _decimal_sqrt_of_frac of the exact variance."
    "docstring examples; Lib/statistics.py:628-629, 651-652" ``DecimalPaths ``decimalPaths_proven,
  st "too-few-points" ["variance", "pvariance", "stdev", "pstdev"]
    "variance and stdev of fewer than two points, pvariance and pstdev of no data, raise their StatisticsError."
    "Lib/statistics.py:562-563, 605-606, 620-621, 643-644" ``TooFewPoints ``tooFewPoints_proven,
  st "special-data" ["_sum", "_ss", "mean", "variance", "pvariance", "stdev", "pstdev"]
    "For float data with a NaN or infinity, _sum and _ss return the in-order sum s of the non-finite items (partials[None]); mean, variance, pvariance give s / n, s / (n-1), s / n; stdev and pstdev raise ValueError('inf or nan encountered in data')."
    "Lib/statistics.py:1499-1503, 1541-1545, 626-627, 649-650" ``SpecialData ``specialData_proven,
  st "exact-ratio-fallback" ["_exact_ratio"]
    "_exact_ratio of an object with numerator and denominator (not float, not Decimal) is that pair."
    "Lib/statistics.py:1616-1618" ``ExactRatioFallback ``exactRatioFallback_proven,
  st "pos-revalidates" ["NormalDist.__pos__"]
    "+X builds a new instance through __init__: a negative sigma (possible after __setstate__) raises StatisticsError, otherwise the fields are kept."
    "Lib/statistics.py:1416-1418" ``PosRevalidates ``posRevalidates_proven,
  st "pdf-one-sigma" ["NormalDist.pdf"]
    "When x - mu is exactly sigma, pdf(x) = exp(-0.5) / (sqrt(tau) * sigma), for any exp."
    "Lib/statistics.py:1264-1265" ``PdfOneSigma ``pdfOneSigma_proven,
  st "harmonic-weighted" ["harmonic_mean"]
    "For positive Fraction data and non-negative Fraction weights, harmonic_mean(data, weights) is sum(w) / sum(w/x) exactly; mismatched lengths and all-zero weights raise."
    "Lib/statistics.py:306-325; docstring example" ``HarmonicWeighted ``harmonicWeighted_proven,
  st "fail-neg-gen" ["_fail_neg"]
    "_fail_neg is a generator: it yields every value before the first negative one, then raises StatisticsError(errmsg), or ends; a comparison that raises ends it with that exception; consuming it gives the values or the first exception."
    "Lib/statistics.py:1644-1649" ``FailNegGen ``failNegGen_proven,
  st "multimode-order" ["multimode"]
    "multimode's result is a sublist of the data's first occurrences, in order, with no two items equal (== an equivalence)."
    "Lib/statistics.py:498-516 (docstring: in the order they were first encountered)" ``MultimodeOrder ``multimodeOrder_proven,
  st "harmonic-refusals" ["harmonic_mean"]
    "A single non-number raises TypeError('unsupported type'); a single negative int, Fraction, float or Decimal raises StatisticsError; a negative weight raises StatisticsError('harmonic mean does not support negative values') from _fail_neg(weights)."
    "Lib/statistics.py:297-314" ``HarmonicRefusals ``harmonicRefusals_proven,
  st "state-round-trip" ["NormalDist.__getstate__", "NormalDist.__setstate__"]
    "__getstate__ is the tuple of the two slots and __setstate__ of it restores them exactly; a 2-item state is stored unconverted; any other length raises the unpacking ValueError."
    "Lib/statistics.py:1445-1449" ``StateRoundTrip ``stateRoundTrip_proven,
  st "sqrtprod-law" ["_sqrtprod"]
    ("_sqrtprod(x, y) for floats that are not negative, with the product p = x*y taken exactly. p in the range of the floats: the float nearest to a t " ++
      "with |t*t - p| <= 2**-97*p + 2**-1072. p overflows: 2**512 times the float nearest to such a t for p * 2**-1024 (the scaling by 2**-512). p rounds to zero: " ++
      "the t for p * 2**1074, rounded, over 2**537, rounded again. A zero factor gives a zero with the product of the signs, inf with a positive " ++
      "number or inf gives inf, inf with a zero and NaN give NaN. For p >= 2**-900 the result v is positive and |v*v - p| <= (1 + 2**-40) * 2**-52 * p. " ++
      "Limits: negative finite arguments (math.sqrt refuses them; correlation passes sums of squares) are not stated; below 2**-900 only the first form is.")
    "Lib/statistics.py:1772-1795" ``SqrtP.SqrtprodLaw ``SqrtP.sqrtprodLaw_proven,
  st "covariance-law" ["covariance"]
    ("covariance(x, y): different lengths, then fewer than two points, raise the two StatisticsErrors before an item is looked at. For ints, Fractions and floats " ++
      "that are values of floats: where the items of an input and its mean are multiples of a 2**k and their absolute values add up to less than 2**(52+k), and the products of " ++
      "the deviations to less than 2**53 times their unit (small ints with an int mean, say), the result is the sum of (xi - xbar)*(yi - ybar) over n - 1, rounded once. " ++
      "Limit: two sequences of known length; other means are in calstat-statistics-covariance-any.")
    "Lib/statistics.py:658-684" ``PairP.CovarianceLaw ``PairP.covarianceLaw_proven,
  st "covariance-any" ["covariance"]
    ("covariance(x, y) for any ints, Fractions and floats that are values of floats, 2 to 2**20 pairs. Let m = fsum(x)/n and p = fsum(y)/n as floats. The result times n - 1 is " ++
      "the sum of the products of the deviations from the exact means, plus n*(m - xbar)*(p - ybar), up to 2**-50 of the sum of |xi - m|*|yi - p|, and 2**-900. " ++
      "And m is the exact mean rounded once if the items are multiples of a 2**k with absolute values that add up to less than 2**(53+k). " ++
      "Limits: the sum of |xi - m|*|yi - p| at most 2**980, no deviation overflows; ints and Fractions that are no floats, Decimals, inf and NaN are not in it; fsum(x)/n is what the model's fsum gives, and only for items on one such grid is it pinned to the rounded mean here (fsum itself: mathint-fsum-whole, mathint-fsum-paths).")
    "Lib/statistics.py:675-684" ``PairP.CovarianceAny ``PairP.covarianceAny_proven,
  st "correlation-law" ["correlation"]
    ("correlation(x, y, method=m): the errors for different lengths, for fewer than two points and for a method other than 'linear' and 'ranked', in this order, before an item is " ++
      "looked at. 'ranked', for ints, Fractions, finite floats and Decimals, 2 to 100000 pairs: each item becomes its rank less the middle one, equal items sharing the mean of their " ++
      "places; 'linear', under the conditions of calstat-statistics-covariance-law: its deviation from the mean. The result is sum(a*b) / v, rounded once, for a float v > 0 " ++
      "with |v*v - s| <= (1 + 2**-40) * 2**-52 * s, s = sum(a*a) * sum(b*b); if a sum of squares is 0, which is so exactly if all items of that input are equal, " ++
      "StatisticsError('at least one of the inputs is constant'). Limits: method is always given, so its default, 'linear', is not in the statement; s >= 2**-900 for the value (below it calstat-statistics-correlation-proportional is refuted); the text of the " ++
      "unknown-method error is compared only by its type where repr(method) is not the plain quoted text.")
    "Lib/statistics.py:687-739" ``PairP.CorrelationLaw ``PairP.correlationLaw_proven,
  st "correlation-any" ["correlation"]
    ("correlation(x, y), linear, for any ints, Fractions and floats that are values of floats, 2 to 2**20 pairs. With m = fsum(x)/n and p = fsum(y)/n there are three floats sxy, sxx, syy, " ++
      "each the sum of the products of the deviations from the exact means (x with y, x with x, y with y) plus n times the product of the errors of the two means used, up to 2**-51 of the sum of the absolute " ++
      "products and 2**-950. The result is sxy / v, rounded once, with |v*v - sxx*syy| <= (1 + 2**-40) * 2**-52 * sxx*syy; if sxx or syy is 0 the input is refused as constant. " ++
      "So a constant input whose mean is rounded away from it is not refused (calstat-statistics-correlation-constant). Limits: the three sums of absolute products at most 2**980; sxx*syy >= 2**-900 for the value; fsum(x)/n is what the model's fsum gives, and only for items on one grid (calstat-statistics-covariance-any) is it pinned to the rounded mean (fsum itself: mathint-fsum-whole, mathint-fsum-paths).")
    "Lib/statistics.py:711-739" ``PairP.CorrelationAny ``PairP.correlationAny_proven
]

end PyLean.CoreLibs.CalStat
