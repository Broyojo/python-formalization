"""Difftest of statistics._decimal_sqrt_of_frac (Lib/statistics.py:1731-1756) with the law that is proven of it.

Every case is run on the model and on the interpreter: quotients of all sizes to 10**+-2000, exact squares, ties between two
28-digit values and their neighbours, roots next to a power of ten, both signs, a zero, a negative quotient (InvalidOperation)
and m = 0 (DivisionByZero). For each result r of CPython the law is also checked: no 28-digit value next to r is nearer to the
root, on fractions. `decimal` is what the interpreter imports (Modules/_decimal, or Lib/_pydecimal.py without it).

Run: python3 difftest/statistics_dsqrt_diff.py --cases 20000 --seed 1
"""

import statistics
from fractions import Fraction

import common
import corelibs_diff as cd


def gen(rng):
    k = rng.random()
    if k < 0.3:
        n, m = rng.randint(1, 10 ** rng.randint(1, 60)), rng.randint(1, 10 ** rng.randint(1, 60))
    elif k < 0.4:
        n, m = rng.randint(1, 10 ** rng.randint(1, 2000)), rng.randint(1, 10 ** rng.randint(1, 2000))
    elif k < 0.6:  # squares of 27 to 30 digits, near ties
        d = rng.choice([27, 28, 29, 29, 30])
        r = rng.randint(10 ** (d - 1), 10 ** d - 1)
        r += -(r % 10) + rng.choice([0, 5, 5, 5, 1, 9]) if d > 27 else 0
        n, m = r * r + rng.choice([0, 0, 0, 1, -1, rng.randint(-10 ** 30, 10 ** 30)]), 10 ** rng.randint(0, 60)
    elif k < 0.8:  # next to a power of ten
        e = rng.randint(27, 40)
        s = rng.randint(1, 200) * 10 ** rng.randint(0, 29)
        n, m = max(1, 10 ** (2 * e) + rng.choice([1, -1]) * s * 10 ** (2 * e - 56 + rng.randint(0, 2))
                   if 2 * e >= 56 else 10 ** (2 * e) + rng.choice([1, -1]) * s), 10 ** rng.randint(0, 80)
    else:
        n, m = rng.randint(1, 50), rng.randint(1, 50)
    k = rng.random()
    if k < 0.1:
        n, m = -n, -m
    elif k < 0.13:
        m = -m
    elif k < 0.16:
        n = -n
    elif k < 0.18:
        n = 0
    elif k < 0.2:
        m = 0
    return {"mod": "corelibs", "fn": "calstat.s._decimal_sqrt_of_frac", "n": n, "m": m, **EXTRA}


def law(n, m):
    r = statistics._decimal_sqrt_of_frac(n, m)
    q, f = Fraction(n, m), Fraction(r)
    assert len(r.as_tuple().digits) <= 28
    e = r.adjusted() - 27
    u = Fraction(10) ** e
    below = f - (u / 10 if f == Fraction(10) ** r.adjusted() else u)
    assert ((f + below) / 2) ** 2 <= q <= ((f + f + u) / 2) ** 2, (n, m)


def run(c):
    if c["n"] and c["m"] and (c["n"] > 0) == (c["m"] > 0):
        law(c["n"], c["m"])
    return cd.calstat_run(c)


try:
    import _decimal  # noqa: F401
    EXTRA = {}
except ImportError:
    EXTRA = {"dec": "py"}  # the texts of Lib/_pydecimal.py

if __name__ == "__main__":
    common.main(gen, run, default_cases=20000)
