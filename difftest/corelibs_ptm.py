"""Python/pytime.c: lean/PyLean/CoreLibs/Ptm against the C functions.

The whole file is compiled as it is, in corelibs_ptm_shim.c; the clocks, localtime_r() and gmtime_r() of the system answer what the case says, and each call is told. The conversions of objects are the real ones, on real objects. Before the cases, check() compares what python3 itself has of these functions: _testinternalcapi, _testcapi and the module time."""

import csv
import decimal
import fractions
import math
import operator
import os
import struct
import tempfile
from pathlib import Path

import common
from corelibs_cln import SRC, build

MIN, MAX = -2**63, 2**63 - 1


def made():
    rows = csv.DictReader(open(Path(common.ROOT) / "coverage/methods/Python__pytime.c.tsv"), delimiter="\t")
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "ptm_names.h").write_text("".join("#define %s here_%s\n" % (r["name"], r["name"]) for r in rows))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_ptm_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
bits = lambda d: struct.unpack("<Q", struct.pack("<d", d))[0]
back = lambda b: struct.unpack("<d", struct.pack("<Q", b % 2**64))[0]

UNITS = [10**9, 10**6, 1000, 2, 4, 10**7, 100]
# the arguments that a function takes: a and b any numbers, p positive, k at least 0, q at least 1, u a unit, o an object, d a double, t answers of a clock
TAKES = {"gcd": "pP", "fracset": "xX", "resolution": "ab", "timetoverflow": "", "overflow": "", "add": "ab", "Add": "ab", "mulcheck": "ak", "mul": "ak", "Mul": "ak", "fracmul": "akq", "astimet": "o", "fromtimet": "at", "narrow": "a",
         "halfeven": "d", "round": "d", "doubleto": "du", "objectto": "ou", "objecttotimet": "o", "objecttotimespec": "o", "objecttotimeval": "o", "fromseconds": "i", "frommicroseconds": "a", "fromtimespec": "ab", "Fromtimespec": "ab", "fromtimeval": "ab", "Fromtimeval": "ab",
         "fromdouble": "dv", "fromobject": "ov", "fromsecondsobject": "o", "frommillisecondsobject": "o", "assecondsdouble": "a", "fromsecondsdouble": "d", "divideup": "aw", "divide": "aw", "divmod": "aw", "asmicroseconds": "a", "asmilliseconds": "a", "timeval": "a", "timevalstruct": "a", "astimeval": "a", "astimevalclamp": "a", "astimevaltimet": "a",
         "timespec": "a", "astimespecclamp": "a", "astimespec": "a", "system": "t", "time": "t", "timeraw": "t", "timewithinfo": "t", "init": "", "monotonic": "t", "Monotonic": "t", "monotonicraw": "t", "monotonicwithinfo": "t", "perfwithinfo": "t", "perf": "t", "perfraw": "t", "localtime": "am", "gmtime": "am", "deadlineinit": "at", "deadlineget": "at"}
FNS = list(TAKES)
WEIGHT = [1 if not TAKES[f] else 3 if "o" in TAKES[f] or "t" in TAKES[f] or "d" in TAKES[f] else 2 for f in FNS]
COUNT = {}


def i64(rng):
    k = rng.randrange(8)
    if k == 0:
        v = rng.randint(-5, 5)
    elif k == 1:
        v = rng.choice([MIN, MAX]) + rng.choice([-1, 1]) * rng.randint(0, 3)
    elif k == 2:
        v = rng.choice([1, -1]) * (2 ** rng.randrange(64) + rng.randint(-2, 2))
    elif k == 3:
        v = rng.randint(MIN, MAX)
    elif k == 4:
        # halfway between two multiples of a unit, or near
        u = rng.choice(UNITS)
        v = rng.choice([rng.randint(-10, 10), rng.randint(MIN // u, MAX // u)]) * u + rng.choice([0, 0, u // 2, -(u // 2)]) + rng.choice([0, 0, -1, 1])
    elif k == 5:
        v = rng.choice([MIN, MAX]) // rng.choice(UNITS) + rng.randint(-2, 2)
    elif k == 6:
        v = int(rng.choice([1, -1]) * 10 ** rng.uniform(0, 18.9))
    else:
        v = rng.choice([1, -1]) * rng.randint(0, 2 * 10**9)
    return min(max(v, MIN), MAX)


def double(rng):
    k = rng.randrange(10)
    s = rng.choice([1, -1])
    if k == 0:
        return s * rng.choice([0.0, 0.5, 1.0, 1.5, 2.5, 5e-324, 1e-9, 5e-10, 1.5e-9, 2.5e-9, 1e-6, 5e-7, 0.9999999995, 0.9999995, 0.9999999999999999, 1e308, float("inf"), float("nan"), 2.0**53 - 1])
    if k == 1:
        return back(rng.getrandbits(64))
    if k == 2:
        return back(bits(2.0**63 / rng.choice([1, 1e9, 1e6, 1e3])) + rng.randint(-3, 3)) * s
    if k in (3, 4):
        u = rng.choice([1e9, 1e6, 1e3, 1])
        return s * (rng.randint(0, 10 ** rng.randrange(1, 16)) + rng.choice([0, 0.5, 0.5, 0.25])) / u
    if k == 5:
        return s * (rng.randrange(2 ** rng.randrange(54)) + rng.choice([0, 0.5]))
    if k == 6:
        return back(bits(float(rng.randint(0, 2000))) + rng.randint(-2, 2)) * s if rng.random() < .5 else s * rng.random()
    return s * 10 ** rng.uniform(-12, 20)


class Index:
    def __init__(self, v): self.v = v
    def __index__(self):
        if isinstance(self.v, BaseException): raise self.v
        return self.v
class Float:
    def __init__(self, v): self.v = v
    def __float__(self):
        if isinstance(self.v, BaseException): raise self.v
        return self.v
class Both(float):
    def __index__(self): return 7
class Real(float): pass
class Whole(int): pass
class Too(OverflowError): pass


def thing(rng):
    k = rng.randrange(20)
    if k < 6:
        return rng.choice([int, int, int, Whole])(i64(rng))
    if k < 12:
        return rng.choice([float, float, float, Real, Both])(double(rng))
    if k == 12:
        return rng.choice([-1, -1, True, False, 2**63, -2**63 - 1, 10**400, -1.0, -1.0])
    if k == 13:
        return Index(rng.choice([-1, i64(rng), 2**63, -2**70, ValueError("v"), OverflowError("o"), Too("t"), 1.5, None]))
    if k == 14:
        return Float(rng.choice([-1.0, double(rng), ValueError("v"), OverflowError("o"), Too("t"), 1, None]))
    if k == 15:
        return fractions.Fraction(i64(rng), rng.choice([1, 2, 3, 10**9, 2 * 10**9]))
    if k == 16:
        return decimal.Decimal(i64(rng)) / rng.choice([1, 2, 10**9, 2 * 10**9])
    if k == 17:
        return rng.choice([fractions.Fraction(10**400), decimal.Decimal("NaN"), decimal.Decimal("Infinity"), decimal.Decimal("1e400")])
    return rng.choice([None, "1", b"1", (), [], {}, 1j, object, "long" * 30])


def text(e):
    if e is None:
        return "NULL"
    if isinstance(e, OSError):
        return "OSError %s" % e.errno
    return "%s: %s" % (type(e).__name__, e)


KEEP = {}


def gen_case(rng):
    fn = rng.choices(FNS, WEIGHT)[0]
    takes = TAKES[fn]
    c = dict(mod="corelibs", fn="ptm." + fn, a=0, b=0, c=1, m=rng.choice([0, 1, 2, 3, 3, 0, 1, 2, 4, -1]), r=rng.random() < .5, i=rng.random() < .6, d=0, isindex=False, ll=[0, -1], dbl=[0, -1], texts=[], exc=-1, errno=rng.choice([0, 0, 0, 1, 4, 22, 75]), tape=[])
    if "a" in takes:
        c["a"] = i64(rng)
    if "b" in takes:
        c["b"] = i64(rng) if rng.random() < .3 else rng.randint(-10**9, 2 * 10**9)
        if rng.random() < .5:
            c["a"] = rng.choice([MIN, MAX]) // 10**9 + rng.randint(-1, 2) if rng.random() < .4 else rng.randint(-10**10 // 2, 9 * 10**9)
    if "p" in takes:
        g = rng.choice([1, 1, rng.randint(1, 10**6)])
        c["a"], c["b"] = (min(max(abs(i64(rng)) // g, 1) * g, MAX) for _ in "ab")
    if "x" in takes:
        g = rng.choice([1, 1, rng.randint(1, 10**6)])
        c["a"], c["b"] = (rng.choice([1, 1, 1, 1, 1, 1, 1, -1, 0]) * min(max(abs(i64(rng)) // g, 1) * g, MAX) for _ in "ab")
    if "k" in takes:
        c["b"] = rng.choice([0, 1, 1000, 10**6, 10**9, rng.randint(1, 10**9), min(abs(i64(rng)), MAX)])
    if "q" in takes:
        c["c"] = rng.choice([1, 1, rng.randint(1, 10**9), rng.choice(UNITS), 33333335, max(1, min(abs(i64(rng)), MAX))])
    if "i" in takes:
        c["a"] = min(max(rng.choice([i64(rng) >> 32, i64(rng), rng.randint(-10**5, 10**5)]), -2**31), 2**31 - 1)
    if "u" in takes:
        c["c"] = rng.choice([10**9, 10**6])
    if "v" in takes:
        c["c"] = rng.choice([10**9, 10**6, 1000, 1])
    if "w" in takes:
        c["c"] = rng.choice([1000, 10**6, 10**9, 2, 4, 100, 2 * rng.randint(1, 10**9), 2**62])
    if fn in ("divide", "divideup", "divmod") and rng.random() < .3:
        k = c["c"]
        c["a"] = min(max(rng.randint(-20, 20) * k + k // 2 + rng.randint(-1, 1), MIN), MAX)
    if "d" in takes:
        d = float(double(rng))
        c["d"] = bits(d)
    pick = lambda e: c["texts"].append([isinstance(e, OverflowError), text(e)]) or len(c["texts"]) - 1
    o = exc = None
    if "o" in takes:
        o = thing(rng)
        c["isindex"] = hasattr(type(o), "__index__")
        # _PyLong_AsTime_t() does not ask whether the object has __index__()
        whole = c["isindex"] or fn == "astimet"
        key = "ll" if whole else "dbl"
        import _testlimitedcapi
        # the functions of this module take None for NULL
        f = (operator.index if whole else math.fabs) if o is None else _testlimitedcapi.pylong_aslonglong if whole else _testlimitedcapi.float_asdouble
        try:
            v = f(o)
            c[key] = [v if whole else bits(v), -1]
        except BaseException as e:
            c[key] = [-1 if whole else bits(-1.0), pick(e)]
        # an exception that is set before: only for objects that run no code
        if type(o) in (int, float, bool) and rng.random() < .15 and c[key][1] < 0:
            exc = rng.choice([ValueError("before"), OverflowError("before")])
            c["exc"] = pick(exc)
    if "t" in takes:
        for _ in range(3):
            big = rng.random() < .12
            c["tape"].append([rng.random() < .85, i64(rng) if big else rng.randint(0, 4 * 10**9), i64(rng) if big and rng.random() < .3 else rng.choice([0, 1, 999999999, rng.randrange(10**9)]), rng.choice([0, 1, 4, 22, 75, 95])])
        if fn.startswith("deadline") and rng.random() < .7:
            c["a"] = c["tape"][0][1] * 10**9 + rng.randint(-10**12, 10**12) if fn == "deadlineget" else rng.randint(-10**12, 10**12)
            c["a"] = min(max(c["a"], MIN), MAX)
    if "m" in takes:
        c["tape"].append([rng.random() < .6, rng.randint(0, 76), 0, rng.choice([0, 1, 22, 75])])
    KEEP[id(c)] = (o, exc)
    return c


def nanos(t):
    clamp = lambda x: min(max(x, MIN), MAX)
    return clamp(clamp(t[1] * 10**9) + t[2]) if t[0] else 0


def run_python(c):
    fn = c["fn"][4:]
    o, exc = KEEP[id(c)]
    # what C leaves undefined is not run
    if fn in ("fromtimeval", "Fromtimeval") and not MIN <= c["b"] * 1000 <= MAX or fn == "deadlineget" and not MIN <= c["a"] - nanos(c["tape"][0]) <= MAX:
        COUNT[fn + " undefined"] = COUNT.get(fn + " undefined", 0) + 1
        return {"ok": ["undefined"]}
    log = []
    out, after, no, used = shim.run(fn, c["a"], c["b"], c["c"], c["m"], c["r"], c["i"], c["d"], o, exc, [tuple(t) for t in c["tape"]], c["errno"], log)
    flat = []
    for x in out:
        flat += ["NULL"] if x is None else map(lambda y: "NULL" if y is None else str(y), x) if isinstance(x, tuple) else [str(x)]
    w = "%s %s" % (fn, "raises " + text(after)[:42] if after is not None else "no exception")
    COUNT[w] = COUNT.get(w, 0) + 1
    # the bits of a NaN are not compared
    if fn in ("halfeven", "round"):
        flat = ["nan" if back(int(x)) != back(int(x)) else x for x in flat]
    return {"ok": flat + [text(after), str(no) if fn in ("localtime", "gmtime", "system", "monotonic") and after is None else "", *log]}


def check():
    """The functions of python3 itself against exact arithmetic."""
    import random
    import time
    import _testcapi
    import _testinternalcapi as t
    F = fractions.Fraction
    rng = random.Random(1)
    half = lambda q: round(q)
    R = {0: lambda q: q.__floor__(), 1: lambda q: q.__ceil__(), 2: half, 3: lambda q: q.__ceil__() if q >= 0 else q.__floor__()}
    def got(f, *a):
        try:
            return f(*a)
        except Exception as e:
            return text(e)
    TIME_T, PYTIME = "OverflowError: timestamp out of range for platform time_t", "OverflowError: timestamp out of range for C PyTime_t"
    fits = lambda n: MIN <= n <= MAX
    for _ in range(20000):
        n, m = i64(rng), rng.randrange(4)
        us = R[m](F(n, 1000))
        assert t._PyTime_AsMicroseconds(n, m) == us
        assert t._PyTime_AsMilliseconds(n, m) == R[m](F(n, 10**6))
        assert t._PyTime_AsTimeval(n, m) == t._PyTime_AsTimeval_clamp(n, m) == divmod(us, 10**6)
        assert t._PyTime_AsTimespec(n) == t._PyTime_AsTimespec_clamp(n) == divmod(n, 10**9)
        assert got(t._PyTime_FromSecondsObject, n, m) == (n * 10**9 if fits(n * 10**9) else PYTIME)
        assert t._PyTime_ObjectToTimespec(n, m) == t._PyTime_ObjectToTimeval(n, m) == (n, 0) and t._PyTime_ObjectToTime_t(n, m) == n
        s = n >> 32
        assert t._PyTime_FromSeconds(s) == s * 10**9
        assert _testcapi.PyTime_AsSecondsDouble(n) == (n / 10**9 if n % 10**9 == 0 else float(n) / 1e9)
        d = float(double(rng))
        if d != d:
            for f in t._PyTime_FromSecondsObject, t._PyTime_ObjectToTimespec, t._PyTime_ObjectToTimeval, t._PyTime_ObjectToTime_t:
                assert got(f, d, m) == "ValueError: Invalid value NaN (not a number)"
            continue
        p = d * 1e9
        ns = R[m](F(p)) if abs(p) < 1e300 else 10**300
        assert got(t._PyTime_FromSecondsObject, d, m) == (ns if fits(ns) else PYTIME), (d, m)
        sec = R[m](F(d)) if abs(d) < 1e300 else 10**300
        assert got(t._PyTime_ObjectToTime_t, d, m) == (sec if fits(sec) else TIME_T)
        for f, den in (t._PyTime_ObjectToTimespec, 10**9), (t._PyTime_ObjectToTimeval, 10**6):
            w = int(d) if abs(d) < 1e300 else 10**300
            a, b = divmod(w * den + (R[m](F((d - w) * den)) if abs(d) < 1e300 else 0), den)
            assert got(f, d, m) == ((a, b) if fits(a) else TIME_T), (d, m, den)
    for f in time.gmtime, time.localtime:
        assert got(f, 2**63) == got(f, 1e30) == TIME_T
        assert got(f, 2**62) == "OSError 75" and got(f, -2**62) == "OSError 75"
        assert got(f, float("nan")) == "ValueError: Invalid value NaN (not a number)"
        assert got(f, 1.999999999) == f(1) and f(-0.5) == f(-1)
        assert got(f, "1") == "TypeError: must be real number, not str"
    assert got(time.sleep, 1e10) == got(time.sleep, 10**10) == PYTIME
    assert got(time.sleep, float("nan")) == "ValueError: Invalid value NaN (not a number)"
    i = time.get_clock_info("time")
    assert (i.implementation, i.monotonic, i.adjustable, i.resolution) == ("clock_gettime(CLOCK_REALTIME)", False, True, 1e-9)
    for n in "monotonic", "perf_counter":
        i = time.get_clock_info(n)
        assert (i.implementation, i.monotonic, i.adjustable, i.resolution) == ("clock_gettime(CLOCK_MONOTONIC)", True, False, 1e-9)
    a, b, c, d = time.monotonic_ns(), _testcapi.PyTime_Monotonic(), _testcapi.PyTime_MonotonicRaw(), _testcapi.PyTime_PerfCounterRaw()
    assert a / 1e9 <= b <= c <= d
    print("the functions of python3 have run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: n for k, n in sorted(COUNT.items()) if n < 100})
