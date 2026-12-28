"""Cases of statistics (median_grouped, _rank, the functions of kde) and collections.namedtuple for corelibs_values.py."""

import collections
import math
import statistics
import unicodedata
from fractions import Fraction


def num(x):
    if isinstance(x, Fraction):
        return ("q", x.numerator, x.denominator)
    if isinstance(x, float):
        return ("f", repr(x)) if not math.isfinite(x) or repr(x) == "-0.0" else ("f", *x.as_integer_ratio())
    return x


def real(x):
    if isinstance(x, tuple):
        return Fraction(*x[1:]) if x[0] == "q" else float(x[1]) if len(x) == 2 else x[1] / x[2]
    return x


def number(rng, kinds="iiiqfffbh"):
    k = rng.choice(kinds)
    n = rng.randrange(-4, 6)
    if k == "i":
        return n
    if k == "q":
        return Fraction(rng.randrange(-9, 10), rng.choice([1, 2, 3, 7]))
    if k == "f":
        return rng.choice([float(n), n / 2, n / 10, -0.0, 0.0])
    if k == "b":
        return rng.choice([2**53, 2**53 + 1, 10**17, float(2**53), -(2**60)])
    return rng.choice([1e308, -1e308, 5e-324, 2.5e-310, 1e200, 1 / 3])


def data(rng, kinds="iiiqfffbh", most=9):
    if rng.random() < .3:
        kinds = rng.choice([k for k in ("i", "f", "q", "if") if set(k) <= set(kinds)] or [kinds])
    pool = [number(rng, kinds) for _ in range(rng.randrange(1, 6))]
    return [num(rng.choice(pool)) for _ in range(rng.randrange(most + 1))]


def grouped(rng):
    k = rng.random()
    w = rng.choice([1, 2, 5, 10, 1.0, 0.5, 0.1]) if k < .6 else number(rng) if k < .92 else rng.choice([10**400, "abc", "2.5", " 1 ", float("inf"), float("nan"), Fraction(10**400, 3)])
    d = data(rng)
    if d and rng.random() < .02:
        d[rng.randrange(len(d))] = rng.choice([10**400, -(10**400)])
    return d, num(w)


def rank(rng):
    return data(rng), rng.random() < .5, num(rng.choice([1, 1, 0, 2, -3, 1.0, 0.0, 0.5, -2.5, 2**60, Fraction(1, 2), Fraction(5, 3), (rng.randrange(1, 9) - 1) / -2]))


KERNELS = list(statistics._kernel_specs)


def call_kde(d, d2, h, kernel, cum, x, _):
    l = [real(v) for v in d]
    try:
        f = statistics.kde(l, real(h), kernel, cumulative=cum)
    except statistics.StatisticsError as e:
        # the repr of h and of the name are not in the model, which marks this with ~
        for t in ("Bandwidth h must be positive", ):
            if str(e).startswith(t):
                raise statistics.StatisticsError("~" + t) from None
        if str(e) == f"Unknown kernel name: {kernel!r}":
            raise statistics.StatisticsError(f"~Unknown kernel name: '{kernel}'") from None
        raise
    l[:] = [real(v) for v in d2]
    return num(f(real(x)))


def kde(rng):
    # ints and floats, as the documentation asks for: with a Fraction after the first item the kernel computes in Fractions, and the last digits of a polynomial kernel are not those of the model
    kinds = rng.choice(["i", "if", "f", "iff"])
    d = data(rng, kinds)
    if d and rng.random() < .02:
        d[0] = num(Fraction(1, 2))
    d2 = d if rng.random() < .6 else data(rng, kinds) if rng.random() < .6 else [num(number(rng, kinds)) for _ in d]
    a = [d, d2, num(rng.choice([1, 2, 3, 0.5, 1.5, 0.1, 1.0]) if rng.random() < .95 else rng.choice([0, -1, 0.0, -0.5])), rng.choice(KERNELS) if rng.random() < .98 else "gauss", rng.random() < .5, num(number(rng, "iiff"))]
    # erfc is not in the C library that the model can call: its values in this run are given
    seen, erfc = [], statistics.erfc

    def noted(t):
        r = erfc(t)
        seen.append((num(float(t)), num(r)))
        return r

    statistics.erfc = noted
    try:
        call_kde(*a, None)
    except Exception:
        pass
    finally:
        statistics.erfc = erfc
    return (*a, seen)


NAMES = ["a", "b", "x", "count", "self", "_a", "__b", "_0", "_1", "_2", "_cls", "class", "None", "True", "1x", "a b", "", "a-b", "\ufb01", "fi", "a\uff3fb", "a_b", "\xe9", "e\u0301", "'", "x,y"]
GOOD = ["a", "b", "x", "y", "z", "count", "a_b", "\xe9"]


def nt(rng):
    pool = GOOD if rng.random() < .5 else NAMES if rng.random() < .5 else GOOD + ["_a", "class", "\ufb01", "fi", "_1"]
    n = [rng.choice(pool) for _ in range(rng.randrange(6))]
    if rng.random() < .5:
        n = list(dict.fromkeys(n))
    d = None if rng.random() < .3 else [rng.randrange(9) for _ in range(rng.randrange(len(n) + 1 + (rng.random() < .2)))]
    tn = rng.choice(["T", "P", "_T", "\xe9"]) if rng.random() < .85 else rng.choice(NAMES)
    return tn, n, rng.random() < .5, d, [(s, s.isidentifier(), unicodedata.normalize("NFKC", s)) for s in dict.fromkeys([tn] + n)]


def call_nt(tn, n, r, d, _):
    try:
        c = collections.namedtuple(tn, n, rename=r, defaults=d)
    except SyntaxError as e:
        # its other arguments say where in the generated text it is; the text with the line is compared
        raise SyntaxError(str(e)) from None
    assert c.__new__.__code__.co_varnames[0] == "_cls"
    return c.__name__, list(c._fields), list(c.__new__.__code__.co_varnames[1:]), list(c.__new__.__defaults__ or ()), [(k, v) for k, v in c._field_defaults.items()], c.__doc__


FNS = {
    "median_grouped": (grouped, lambda d, w: num(statistics.median_grouped([real(x) for x in d], real(w)))),
    "_rank": (rank, lambda d, r, s: [num(x) for x in statistics._rank([real(x) for x in d], reverse=r, start=real(s))]),
    "kde": (kde, call_kde),
    "namedtuple": (nt, call_nt),
}
