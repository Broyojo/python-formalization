"""Difftest of statistics.covariance, correlation and _sqrtprod (Lib/statistics.py:658-739, 1772-1795) with the laws proven of them.

Every case is run on the model and on the interpreter. The results of the interpreter are also checked against the statements
SqrtprodLaw, CovarianceLaw, CovarianceAny, CorrelationLaw and CorrelationAny of lean/PyLean/CoreLibs/CalStat, on Fractions: which
hypotheses hold is computed for each case, and the number of cases for each law is printed.

Data: ints, Fractions, floats, mixtures, Decimals (ranked), dyadic and other means, constant and nearly constant input, ties,
signed zeros, tiny and huge scales, unequal and too short lengths, unknown methods.

Run: python3 difftest/statistics_pair_diff.py --cases 20000 --seed 1
"""

import atexit
import math
import statistics as st
from collections import Counter
from decimal import Decimal
from fractions import Fraction as F
from math import isqrt

import common
import corelibs_diff as cd

LIM = F(2) ** 1024 - F(2) ** 970
seen = Counter()
atexit.register(lambda: print("laws checked:", dict(sorted(seen.items()))))


def pw(k):
    return F(2) ** k


def is_float(q):
    try:
        return F(float(q)) == q
    except OverflowError:
        return False


# --- generation ---

def item(rng, kind, scale):
    if kind == "int":
        return rng.randint(-9, 9)
    if kind == "bigint":
        return rng.choice([-1, 1]) * rng.randint(0, 2 ** 53)
    if kind == "frac":
        return F(rng.randint(-40, 40), rng.choice([1, 2, 4, 8]))
    if kind == "float":
        return rng.uniform(-10, 10)
    if kind == "zero":
        return rng.choice([0.0, -0.0, 0, F(0)])
    if kind == "near":
        return 1.0 + rng.randint(0, 3) * 2.0 ** -52
    if kind == "dec":
        return Decimal(rng.randint(-30, 30)) / 4
    return math.ldexp(rng.randint(-99, 99) if rng.random() < 0.5 else rng.uniform(-1, 1), scale)


def data(rng, n, dec):
    kinds = rng.choice([["int"], ["int"], ["int", "frac"], ["float"], ["float"], ["float", "int", "frac"], ["bigint"], ["zero", "int"], ["near"], ["scaled"],
                        ["scaled"], ["frac", "float", "zero"]] + ([["dec"], ["dec", "int"]] if dec else []))
    scale = rng.choice([-1070, -540, -500, -300, -30, 0, 60, 300, 450])
    xs = [item(rng, rng.choice(kinds), scale) for _ in range(n)]
    k = rng.random()
    if n and k < 0.08:
        xs = [xs[0]] * n
    elif n and k < 0.35 and kinds[0] in ("int", "frac"):  # a mean that is an int
        xs[0] -= sum(xs)
    return xs


def gen(rng):
    k = rng.random()
    if k < 0.3:
        def pick():
            r = rng.random()
            if r < 0.12:
                return rng.choice([0.0, -0.0, math.inf, math.nan, 1.0, 5e-324, 1.7976931348623157e308, 2.0 ** 1000, 34.0, 9007199254740991.0])
            if r < 0.4:
                return float(rng.randint(1, 2 ** 53 - 1))
            return math.ldexp(rng.uniform(0.5, 1), rng.randint(-1073, 1024))
        x, y = pick(), pick()
        if rng.random() < 0.2:  # products next to the least and the greatest float
            e = rng.randint(-1000, 0)
            x, y = math.ldexp(rng.uniform(0.5, 1), e), math.ldexp(rng.uniform(0.5, 1), max(-1073, rng.choice([-1074, -1076, -1070]) - e))
        elif rng.random() < 0.2:
            e = rng.randint(1, 1023)
            x, y = math.ldexp(rng.uniform(0.5, 1), e), math.ldexp(rng.uniform(0.5, 1), 1025 - e)
        return {"mod": "corelibs", "fn": "calstat.s._sqrtprod", "x": cd.calstat_fstr(x), "y": cd.calstat_fstr(y)}
    n = rng.choice([0, 1, 2, 2, 3, 3, 4, 5, 6, 8, 12])
    m = n if rng.random() < 0.94 else rng.randint(0, 5)
    cov = k < 0.6
    method = None if cov else rng.choice(["linear"] * 6 + ["ranked"] * 6 + ["bogus"])
    x, y = data(rng, n, method == "ranked"), data(rng, m, method == "ranked")
    if n == m and rng.random() < 0.15 and method != "ranked":
        y = [v * 2 for v in x] if rng.random() < 0.5 else [-v for v in x]
    c = {"mod": "corelibs", "fn": "calstat.s.covariance_l" if cov else "calstat.s.correlation",
         "x": [cd.calstat_spec(v) for v in x], "y": [cd.calstat_spec(v) for v in y]}
    if method:
        c["method"] = method
    return c


# --- the statements ---

def root_ok(q, r):
    """Some t > 0 with |t*t - q| <= 2**-97 q + 2**-1072 rounds to the float r."""
    e = pw(-97) * q + pw(-1072)

    def low(v):  # a lower bound of the root, 2**-300 relative
        if v <= 0:
            return F(0)
        s = max(0, 700 - (v.numerator.bit_length() - v.denominator.bit_length()))
        s += s % 2
        return F(isqrt(v.numerator * 2 ** s // v.denominator), 2 ** (s // 2))
    lo, hi = low(q - e), low(q + e)
    return float(lo) <= r <= float(hi)


def sqrt_law(x, y):
    r = st._sqrtprod(x, y)
    if x > 0 and y > 0 and x < math.inf and y < math.inf:
        q = F(x) * F(y)
        if q >= LIM:
            seen["sqrtprod overflow"] += 1
            assert root_ok(q * pw(-1024), r / 2.0 ** 512)
        elif q <= pw(-1075):
            seen["sqrtprod to zero"] += 1
            e = pw(-97) * q * pw(1074) + pw(-1072)
            v = float(math.sqrt(q * pw(1074)))
            near = [math.nextafter(v, 0), v, math.nextafter(v, 9)]
            assert any(root_ok(q * pw(1074), w) and w / 2.0 ** 537 == r for w in near), e
        else:
            seen["sqrtprod in range"] += 1
            assert root_ok(q, r)
        if q >= pw(-900):
            seen["sqrtprod near"] += 1
            assert r > 0 and abs(F(r) ** 2 - q) <= (1 + pw(-40)) * pw(-52) * q
    else:
        seen["sqrtprod other"] += 1
        if x == 0 and math.isfinite(y) or y == 0 and math.isfinite(x):
            assert r == 0 and math.copysign(1, r) == math.copysign(1, x) * math.copysign(1, y)
        elif x != x or y != y or x == 0 or y == 0:
            assert r != r
        else:
            assert r == math.inf


def grid(q):
    """The greatest k with q a multiple of 2**k, None for 0, False if there is none."""
    if q == 0:
        return None
    if q.denominator & (q.denominator - 1):
        return False
    return (q.numerator & -q.numerator).bit_length() - q.denominator.bit_length()


def fit(qs):
    gs = [grid(q) for q in qs + [sum(qs) / len(qs)]]
    if False in [g for g in gs if g is not None and g is False]:
        return None
    k = min([g for g in gs if g is not None], default=0)
    k = min(k, 900)
    return k if k >= -1074 and sum(map(abs, qs)) < pw(52 + k) else None


def dot(a, b):
    return sum((p * q for p, q in zip(a, b)), F(0))


def adot(a, b):
    return sum((abs(p * q) for p, q in zip(a, b)), F(0))


def rng_ok(k, b):
    return -1074 <= k <= 900 and b < pw(53 + k)


CONST = {"exc": "StatisticsError", "msg": "at least one of the inputs is constant"}


def val(f):
    r = common.py_result(f)
    if "ok" in r:
        assert type(r["ok"]) is float
        return F(r["ok"])
    return r


def coef(a, b, r):
    xx, yy = dot(a, a), dot(b, b)
    if xx == 0 or yy == 0:
        assert r == CONST
        return
    if xx * yy < pw(-900):
        return
    # r = float(xy / v) for a float v with |v*v - xx*yy| <= (1 + 2**-40) 2**-52 xx*yy
    v0 = float(st._sqrtprod(float(xx), float(yy)))
    ok = [v for v in (math.nextafter(v0, 0), v0, math.nextafter(v0, math.inf)) if abs(F(v) ** 2 - xx * yy) <= (1 + pw(-40)) * pw(-52) * xx * yy]
    assert any(F(float(dot(a, b) / F(v))) == r for v in ok)


def pair_law(x, y, method):
    n = len(x)
    name = "covariance" if method is None else "correlation"
    r = val(lambda: st.covariance(x, y) if method is None else st.correlation(x, y, method=method))
    if len(y) != n:
        assert r == {"exc": "StatisticsError", "msg": name + " requires that both inputs have same number of data points"}
        return
    if n < 2:
        assert r == {"exc": "StatisticsError", "msg": name + " requires at least two data points"}
        return
    if method == "bogus":
        assert r == {"exc": "ValueError", "msg": "Unknown method: 'bogus'"}
        return
    qx, qy = [F(v) for v in x], [F(v) for v in y]
    if method == "ranked":
        def ranks(d):
            return [sum(e < q for e in d) + F(sum(e == q for e in d) - n, 2) for q in d]
        seen["ranked"] += 1
        coef(ranks(qx), ranks(qy), r)
        return
    if not all(map(is_float, qx + qy)):
        return
    mx, my = sum(qx) / n, sum(qy) / n
    dx, dy = [q - mx for q in qx], [q - my for q in qy]
    k, l = fit(qx), fit(qy)
    if k is not None and l is not None and rng_ok(k + l, adot(dx, dy)):
        if method is None:
            seen["covariance exact"] += 1
            assert r == F(float(dot(dx, dy) / (n - 1)))
        elif rng_ok(2 * k, adot(dx, dx)) and rng_ok(2 * l, adot(dy, dy)):
            seen["correlation exact"] += 1
            coef(dx, dy, r)
    try:
        m, p = F(math.fsum(x) / n), F(math.fsum(y) / n)
    except OverflowError:
        return
    for qs, a, b in ((qx, m, mx), (qy, p, my)):
        gs = [g for g in map(grid, qs) if g is not None]
        k = min(gs, default=0)
        if rng_ok(min(k, 900), sum(map(abs, qs))):
            seen["mean rounded"] += 1
            assert a == F(float(b)) and abs(a - b) <= pw(-53) * abs(b) + pw(-1075)
    ex, ey = [q - m for q in qx], [q - p for q in qy]
    if any(abs(q) >= LIM for q in ex + ey):
        return

    def near(s, a, b, ma, mb, ea, eb, da, db):
        return abs(s - (dot(da, db) + n * (ma - a) * (mb - b))) <= pw(-51) * adot(ea, eb) + pw(-950)
    if method is None:
        if adot(ex, ey) <= pw(980):
            seen["covariance any"] += 1
            assert abs(r * (n - 1) - (dot(dx, dy) + n * (m - mx) * (p - my))) <= pw(-50) * adot(ex, ey) + pw(-900)
    elif max(adot(ex, ey), adot(ex, ex), adot(ey, ey)) <= pw(980):
        seen["correlation any"] += 1
        fx, fy = [v - float(m) for v in x], [v - float(p) for v in y]
        sxy, sxx, syy = math.sumprod(fx, fy), math.sumprod(fx, fx), math.sumprod(fy, fy)
        assert near(F(sxy), mx, my, m, p, ex, ey, dx, dy)
        assert near(F(sxx), mx, mx, m, m, ex, ex, dx, dx) and near(F(syy), my, my, p, p, ey, ey, dy, dy)
        if sxx == 0 or syy == 0:
            assert r == CONST
        elif F(sxx) * F(syy) >= pw(-900):
            v = st._sqrtprod(sxx, syy)
            assert abs(F(v) ** 2 - F(sxx) * F(syy)) <= (1 + pw(-40)) * pw(-52) * F(sxx) * F(syy) and r == F(sxy / v)


def run(c):
    if c["fn"] == "calstat.s._sqrtprod":
        sqrt_law(cd.calstat_obj("f:" + c["x"]), cd.calstat_obj("f:" + c["y"]))
        return cd.calstat_run(c)
    x, y = cd.calstat_L(c["x"]), cd.calstat_L(c["y"])
    pair_law(x, y, c.get("method"))
    if "method" not in c:
        return common.py_result(lambda: cd.calstat_res(st.covariance(x, y)))
    return cd.calstat_run(c)


if __name__ == "__main__":
    common.main(gen, run, default_cases=20000)
