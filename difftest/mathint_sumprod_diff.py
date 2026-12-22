"""Differential test: Lean model of `math.fmax`, `math.fmin`, `math.degrees`, `math.radians`
and `math.sumprod` (Modules/mathmodule.c) vs. the running CPython.

Usage: python3 difftest/mathint_sumprod_diff.py [--cases N] [--seed S]

Floats are compared bit for bit, with no normalisation: signed zeros and the sign and payload
of NaNs (quiet and signaling) count. The model's `fmax`/`fmin` are the platform's (glibc,
x86-64), and its C `+`/`*` follow the x86-64 SSE2 NaN rules. Arguments are floats, ints of any
size, bools, float subclasses and objects with `__float__`/`__index__` that return or raise;
sumprod items add non-numbers, and iterables that fail to start or fail at the end. Exits
non-zero on any mismatch. See difftest/common.py.
"""

import math
import sys
import warnings

sys.set_int_max_str_digits(0)
warnings.simplefilter("ignore")

import common
import mathint_float_diff
from mathint_float_diff import (EXC, MAXF, MINN, P31, P63, P64, TINY, b2f, build, edge_float,
                                edge_int, f2b, gen_arg)

# The classes `build` creates print as `Foo`, not `mathint_float_diff.Foo`, as in that script.
mathint_float_diff.__name__ = "__main__"
mathint_float_diff.Thing.__module__ = mathint_float_diff.FSub.__module__ = "__main__"

QNAN, SNAN = 0x7ff8000000000000, 0x7ff0000000000000
SIGN = 1 << 63
K_DEG = 57.29577951308232
K_RAD = 0.017453292519943295


def nan_bits(rng):
    """A NaN: quiet or signaling, either sign, a random or edge payload."""
    quiet = rng.random() < 0.5
    pay = rng.choice([1, 2, 3, (1 << 51) - 1, rng.getrandbits(51) or 1, 1 << 50, 0])
    if not quiet and pay == 0:
        pay = 1
    b = (QNAN if quiet else SNAN) | pay
    return b | SIGN if rng.random() < 0.5 else b


def flt_bits(rng):
    r = rng.random()
    if r < 0.15:
        return nan_bits(rng)
    if r < 0.3:
        return f2b(rng.choice([0.0, -0.0, math.inf, -math.inf, TINY, -TINY, MAXF, -MAXF, MINN,
                               -MINN, 1.0, -1.0, 2.0 ** -1074 * 3, 0.5]))
    return f2b(edge_float(rng))


def arg(rng):
    """A conversion argument: mostly floats from `flt_bits`."""
    if rng.random() < 0.6:
        return {"f": flt_bits(rng)}
    return gen_arg(rng)


def angle_arg(rng):
    r = rng.random()
    if r < 0.25:
        # around the overflow and underflow thresholds of x * K
        k = rng.choice([K_DEG, K_RAD])
        x = rng.choice([MAXF / k, MINN / k, TINY / k, 2 ** -1022 / k, 1e-310, 3e-322])
        for _ in range(rng.randrange(0, 4)):
            x = math.nextafter(x, rng.choice([math.inf, -math.inf]))
        return {"f": f2b(x if rng.random() < 0.7 else -x)}
    if r < 0.35:
        return {"i": rng.choice([2 ** 1024, -2 ** 1024, 2 ** 1023, 10 ** 308, 2 ** 1024 - 2 ** 970,
                                 2 ** 1024 - 2 ** 970 - 1, 180, -360, 0, 1])}
    return arg(rng)


LONGS = [0, 1, -1, 2, 3, -3, 7, P31, -P31, 3037000499, 3037000500, -3037000500, 2 ** 32 + 1,
         2 ** 62, -2 ** 62, P63 - 1, -P63, P63, -P63 - 1, P64, 2 ** 100, 10 ** 30]


def sp_item(rng, mode):
    r = rng.random()
    if mode == "int" and r < 0.85:
        return {"i": rng.choice(LONGS + [rng.randrange(-1000, 1000), rng.randrange(-P63, P63),
                                         rng.randrange(-P31, P31)])}
    if mode == "flt" and r < 0.8:
        if rng.random() < 0.15:
            return {"i": rng.choice(LONGS + [2 ** 1024, -2 ** 1030, 2 ** 1023, 2 ** 53 + 1])}
        if rng.random() < 0.1:
            return {"b": rng.random() < 0.5}
        return {"f": flt_bits(rng) if rng.random() < 0.3 else f2b(rng.choice(
            [rng.uniform(-10, 10), float(rng.randrange(-20, 20)), 0.1, 1e100, -1e100, 1e200,
             -1e200, 1e300, 2.0 ** -53, 2.0 ** -200, 2.0 ** -600, 1.0, 1e-300, 2.0 ** 970,
             math.ldexp(rng.uniform(0.5, 1), rng.randrange(-1080, 1024))]))}
    r = rng.random()
    if r < 0.3:
        return {"i": rng.choice(LONGS)}
    if r < 0.55:
        return {"f": flt_bits(rng)}
    if r < 0.65:
        return {"b": rng.random() < 0.5}
    if r < 0.75:
        return {"fs": flt_bits(rng), "fq": "FSub"}
    if r < 0.82:
        return {"o": "Thing", "fq": "Thing"}
    return gen_arg(rng)


def sp_iter(rng, items):
    it = {"items": items}
    if rng.random() < 0.06:
        it["err"] = {"exc": rng.choice(["ValueError", "RuntimeError"]), "msg": "iter boom"}
    return it


SPECIAL_SP = [
    ([1.0, 2.0 ** -53, 2.0 ** -200], [1.0, 1.0, 1.0]),
    ([1.0, 1e100, 1.0, -1e100], [1.0, 1.0, 1.0, 1.0]),
    ([0.1] * 10, [1] * 10),
    ([0.1] * 20, [True, False] * 10),
    ([2 ** 62, 2 ** 62], [1, 1]),
    ([-5, -5, 10], [1.5, 4611686018427387904, 2305843009213693952]),
    ([1e200, 1e200], [1e200, -1e200]),
    ([1e308, 1e308, -1e308], [1.0, 1.0, 1.0]),
    ([3037000499, 3037000500], [3037000499, 3037000500]),
    ([10 ** 7] * 50, [10 ** 7] * 50),
    # TwoSum's z = x - a overflowing although a + b does not (bug mathint-sumprod-float-path-nan)
    ([-3 * 2.0 ** 970, MAXF], [1.0, 1.0]),
    ([MAXF, -3 * 2.0 ** 970], [1.0, 1.0]),
    ([-MAXF, 3 * 2.0 ** 970], [1.0, 1.0]),
    ([2.0 ** 1023, 2.0 ** 1023, -MAXF], [1.0, 1.0, 1.0]),
    ([MAXF, -MAXF, MAXF], [1.0, 1.0, 1.0]),
    # mixed int/float/bool pairs on the float path
    ([1.5], [2]),
    ([0.5, 3, True], [2.0, 0.25, 1.5]),
    ([0.1] * 10, [1] * 10),
    ([2 ** 53 + 1, 0.5], [1.0, 3]),
    # hand-over to the generic loop: a non-finite hi, then more pairs
    ([1e308, 1e308, -1e308], [1.0, 1.0, 1.0]),
    ([1e308, 1e308, -1e308, 2.0], [1, 1, 1, 3]),
    ([1e200, 2.0, 3], [1e200, 3, 0.5]),
    ([True, 1e308, 1.0], [1e308, 10.0, -1.0]),
    ([1.0, MAXF, -MAXF], [1.0, 2, 1]),
    # hand-over at a pair the float path does not take
    ([1.0, 1.0, 1.0], [1.5, 2 ** 1024, 2.0]),
    ([1.5, 2, 3], [2.5, 4, 5]),
    ([2.0, 2 ** 1030], [0.5, 2 ** 1030]),
    # the int path, then the float path: int_total carried into the float result
    ([1, 1.5], [1, 1.0]),
    ([2 ** 53 + 1, 1.0], [1, 1.0]),
    ([1, 1e16, 1.0, -1e16], [1, 1.0, 1.0, 1.0]),
    ([P63 - 1, 0.5], [1, 3]),
    ([-P63, 2.0 ** -60], [1, 1.0]),
    ([3, -3, -0.0], [5, 5, 1.0]),
    ([7, MAXF, MAXF], [1, 1.0, 1.0]),
    ([1, 1e308, 1e308, 2], [1, 1.0, 10.0, 3]),
    # the int path, then the generic loop (overflow, huge ints, bools, non-numbers)
    ([2 ** 62, 2 ** 62, 1.5], [1, 1, 1.0]),
    ([3, 2 ** 64, 1.5], [1, 1, 1.0]),
    ([3, 10 ** 400, 1.0], [1, 1, 1.0]),
    ([3, 10 ** 400], [1, 1.0]),
    ([3, True, 1.5], [1, True, 1.0]),
    ([5, 2 ** 1024, 0.5], [1, -1, 2.0]),
]

# near the overflow threshold: totals within a factor of two of DBL_MAX
BIG_SP = [MAXF, -MAXF, 3 * 2.0 ** 970, -3 * 2.0 ** 970, 2.0 ** 1023, -2.0 ** 1023, 2.0 ** 970,
          -2.0 ** 970, 1.5 * 2.0 ** 1023, -1.5 * 2.0 ** 1023, 1e308, -1e308, 1.0, 0.5, 2.0]


def int_item(rng):
    """An int the long path takes, or (rarely) a huge one."""
    r = rng.random()
    if r < 0.1:
        return rng.choice([P63, -P63 - 1, P64, 2 ** 100, 10 ** 30, 2 ** 1024, 10 ** 400])
    if r < 0.4:
        return rng.choice(LONGS[:-4] + [2 ** 53 + 1, 2 ** 53 - 1, 2 ** 54 + 3, 3 * 2 ** 60])
    return rng.choice([rng.randrange(-1000, 1000), rng.randrange(-P63, P63),
                       rng.randrange(-P31, P31), rng.randrange(-2 ** 27, 2 ** 27)])


def gen_int_then_float(rng):
    """Pairs of ints (int_total near 2**53, 2**63, overflowing, or a huge int), then float or
    mixed pairs, then maybe a tail of anything: the int path handing over to the float path or
    to the generic loop."""
    k = rng.randrange(0, 5)
    p = [{"i": int_item(rng)} for _ in range(k)]
    q = [{"i": int_item(rng) if rng.random() < 0.3 else rng.choice([1, -1, 2, 1, 1])}
         for _ in range(k)]
    for _ in range(rng.randrange(0, 5)):
        r = rng.random()
        x = f2b(rng.choice([1.0, -1.0, 0.5, 1.5, 0.1, 1e16, -1e16, 2.0 ** -60, 1e308, -1e308,
                            MAXF, -0.0, 0.0, 2.0 ** 53, rng.uniform(-1e20, 1e20)]))
        y = f2b(rng.choice([1.0, -1.0, 2.0, 0.5, 10.0]))
        if r < 0.5:
            p.append({"f": x}); q.append({"f": y})
        elif r < 0.75:
            p.append({"f": x}); q.append({"i": int_item(rng)} if rng.random() < 0.8 else
                                         {"b": rng.random() < 0.5})
        else:
            p.append({"i": int_item(rng)}); q.append({"f": x})
    for _ in range(rng.choice([0, 0, 1, 2])):
        p.append(sp_item(rng, "any")); q.append(sp_item(rng, "any"))
    return {"p": sp_iter(rng, p), "q": sp_iter(rng, q)}


def gen_mismatch(rng):
    """Inputs of unequal length, or iterators raising part-way, while on a given path: the int
    path, the float path, the int path then the float path, or either then the generic loop
    (after an int overflow or a non-finite hi, or at a non-number).  One side is cut short or
    extended; either iterator may raise after its items; either may fail PyObject_GetIter."""
    path = rng.choice(["int", "flt", "int-flt", "int-gen", "flt-gen", "gen"])
    n = rng.randrange(0, 6)
    p, q = [], []
    for i in range(n):
        if path == "int" or (path in ("int-flt", "int-gen") and i < n // 2 + 1):
            p.append({"i": int_item(rng)}); q.append({"i": rng.choice([1, -1, 3, P63 - 1])})
        elif path in ("flt", "int-flt") or (path == "flt-gen" and i < n // 2 + 1):
            p.append({"f": f2b(rng.choice([1.5, -0.5, 0.1, 1e308, MAXF, 2.0 ** -60]))})
            q.append(rng.choice([{"f": f2b(rng.choice([1.0, 2.0, -1.0]))}, {"i": 3},
                                 {"b": True}]))
        else:
            p.append(rng.choice([{"i": P63 - 1}, {"i": 2 ** 1024}, {"f": f2b(1e308)},
                                 {"o": "Thing", "fq": "Thing"}, {"fs": f2b(2.5), "fq": "FSub"},
                                 {"i": 10 ** 30}]))
            q.append(rng.choice([{"i": 3}, {"f": f2b(10.0)}, {"b": False}, {"i": 1}]))
    side = p if rng.random() < 0.5 else q
    if side and rng.random() < 0.6:
        del side[len(side) - rng.randrange(1, len(side) + 1):]
    else:
        for _ in range(rng.randrange(1, 4)):
            side.append(sp_item(rng, rng.choice(["int", "flt", "any"])))
    c = {"p": {"items": p}, "q": {"items": q}}
    for k in ("p", "q"):
        if rng.random() < 0.35:
            c[k]["err"] = {"exc": rng.choice(["ValueError", "RuntimeError"]),
                           "msg": "iter boom " + k}
        if rng.random() < 0.06:
            c[k] = {"noiter": rng.choice(["int", "float", "NoneType"])}
    return c


def gen_sumprod(rng):
    if rng.random() < 0.15:
        return gen_mismatch(rng)
    if rng.random() < 0.06:
        n = rng.randrange(1, 5)
        p = [{"f": f2b(rng.choice(BIG_SP))} for _ in range(n)]
        q = [{"f": f2b(rng.choice([1.0, 1.0, -1.0, 0.5, 2.0]))} for _ in range(n)]
        return {"p": sp_iter(rng, p), "q": sp_iter(rng, q)}
    if rng.random() < 0.05:
        p, q = rng.choice(SPECIAL_SP)
        enc = lambda v: {"f": f2b(v)} if type(v) is float else (
            {"b": v} if type(v) is bool else {"i": v})
        return {"p": sp_iter(rng, [enc(v) for v in p]), "q": sp_iter(rng, [enc(v) for v in q])}
    if rng.random() < 0.15:
        return gen_int_then_float(rng)
    n = rng.randrange(0, 9)
    modes = []
    for _ in range(n):
        modes.append(rng.choice(["int", "int", "flt", "flt", "flt", "any"]))
    # runs of one kind, so each fast path is entered and left
    if rng.random() < 0.5:
        modes.sort(key=lambda m: rng.random() if m == "any" else ("int", "flt").index(m))
    p = [sp_item(rng, m) for m in modes]
    q = [sp_item(rng, m) for m in modes]
    if rng.random() < 0.15 and n:
        # cancellation: the next item undoes the previous product
        i = rng.randrange(n)
        if "f" in p[i] and "f" in q[i]:
            p.append(p[i])
            q.append({"f": q[i]["f"] ^ SIGN})
    if rng.random() < 0.08:
        (p if rng.random() < 0.5 else q).append(sp_item(rng, "any"))
    c = {"p": sp_iter(rng, p), "q": sp_iter(rng, q)}
    for k in ("p", "q"):
        if rng.random() < 0.02:
            c[k] = {"noiter": rng.choice(["int", "float", "NoneType"])}
    return c


def gen_case(rng):
    r = rng.random()
    c = {"mod": "mathint"}
    if r < 0.3:
        fn = rng.choice(["fmax", "fmin"])
        n = 2 if rng.random() < 0.97 else rng.choice([0, 1, 3])
        c["args"] = [arg(rng) for _ in range(n)]
        if n == 2 and rng.random() < 0.2:
            # equal values, opposite zeros, a value and its neighbour
            x = rng.choice([0.0, -0.0, 1.0, math.inf, -math.inf, MAXF, TINY])
            y = rng.choice([x, -x, math.nextafter(x, math.inf)])
            c["args"] = [{"f": f2b(x)}, {"f": f2b(y)}]
    elif r < 0.5:
        fn = rng.choice(["degrees", "radians"])
        c["x"] = angle_arg(rng)
    else:
        fn = "sumprod"
        c.update(gen_sumprod(rng))
    c["fn"] = "m." + fn
    return c


# -- running Python ---------------------------------------------------------------

def build_iterable(it):
    if "noiter" in it:
        return {"int": 5, "float": 2.5, "NoneType": None}[it["noiter"]]
    items = [build(s) for s in it["items"]]
    err = it.get("err")

    def g():
        yield from items
        if err:
            raise EXC[err["exc"]](err["msg"])
    return g()


def enc(o):
    if type(o) is float:
        return {"f": f2b(o)}
    if type(o) is int:
        return {"i": o}
    raise TypeError(type(o))


def call(c):
    fn = c["fn"][2:]
    if fn in ("fmax", "fmin"):
        return f2b(getattr(math, fn)(*[build(a) for a in c["args"]]))
    if fn in ("degrees", "radians"):
        return f2b(getattr(math, fn)(build(c["x"])))
    if fn == "sumprod":
        return enc(math.sumprod(build_iterable(c["p"]), build_iterable(c["q"])))
    raise ValueError(fn)


def run_python(c):
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
