"""Difftest of Lib/pstats.py against lean/PyLean/CoreLibs/PstatsMod/*.lean.

The real functions and methods run on real objects: a Stats (or SampledStats) whose attributes are set, functions with files of the same
base name, counts as ints and tuples, times as ints and floats with their bits, restrictions of all kinds with real patterns, and a stream
that logs each write and may raise at one. Lines and counts go beyond 4300 digits and beyond the largest float, patterns make `re.compile`
raise PatternError, OverflowError and RecursionError, and sort words are also objects of other types, some of them unhashable. Compared: the result, the exception with its arguments, every attribute afterwards, and the writes.
top_level is a set: it is walked in the order that the set has, which is given to the model, and compared as a set.

Run: python3 difftest/corelibs_pstats.py --cases 20000 --seed 1
"""

import json
import math
import pstats
import random
import re
import struct
import sys

import common
from pstats import SampledStats, SortKey, Stats


class Ext(Exception):
    pass


class wide:
    """JSON with ints of any size; everywhere else the limit is the default of 4300 digits."""

    def __enter__(self):
        sys.set_int_max_str_digits(0)

    def __exit__(self, *a):
        sys.set_int_max_str_digits(4300)


def T(s):
    return [ord(c) for c in s]


def N(x):
    if type(x) is int:
        return ["i", x]
    return ["f", "nan" if x != x else struct.unpack("<Q", struct.pack("<d", x))[0]]


def F(f):
    return [T(f[0]), f[1], T(f[2])]


def C(c):
    return [c[0], c[1], N(c[2]), N(c[3])] if type(c) is tuple else [c]


def CS(d):
    return [[F(k), C(v)] for k, v in d.items()]


def E(e):
    return [e[0], e[1], N(e[2]), N(e[3]), CS(e[4])]


def ST(d):
    return [[F(k), E(v)] for k, v in d.items()]


def O(o):
    """The object as the model gives it back; the set sorted."""
    return [ST(o.stats), sorted(F(f) for f in o.top_level), o.total_calls, o.prim_calls, N(o.total_tt), o.max_name_len, [T(f) for f in o.files],
            None if o.fcn_list is None else 0 if o.fcn_list == 0 and type(o.fcn_list) is int else [F(f) for f in o.fcn_list],
            None if o.all_callees is None else [[F(k), CS(v)] for k, v in o.all_callees.items()],
            [[T(k), [list(p) for p in v[0]], T(v[1])] for k, v in o.sort_arg_dict.items()], T(o.sort_type) if hasattr(o, "sort_type") else None]


def J(o):
    """The object for the model; top_level in the order of the set"""
    return {"sampled": type(o) is SampledStats, "stats": ST(o.stats), "top": [F(f) for f in o.top_level], "calls": o.total_calls, "prim": o.prim_calls, "tt": N(o.total_tt),
            "width": o.max_name_len, "files": [T(f) for f in o.files], "fcn": 0 if o.fcn_list == 0 else None if o.fcn_list is None else [F(f) for f in o.fcn_list], "sorttype": T(o.sort_type)}


class Log:
    def __init__(self, fail):
        self.l, self.fail = [], fail

    def write(self, t):
        if len(self.l) == self.fail:
            raise Ext(7)
        self.l.append(T(t))


FILES = ["a.py", "/x/a.py", "/y/a.py", "/x/b.py", "~", "d/", "", "/", "é/a.py", "<string>", "/x/~"]
NAMES = ["f", "g", "<module>", "<built-in method len>", "<", ">", "<>", "", "a longer name", "fé"]
SPECIAL = ("jprofile", 0, "profiler")
LONG = [10**4300 - 1, 10**4300, 1 - 10**4300, -10**4300, 10**5000]
BIG = LONG + [10**400, -10**400, 2**1024 - 2**970, 2**1024 - 2**970 - 1, 2**970 - 2**1024, 10**308, 2**1024 - 2**971]


def func(rng):
    if rng.random() < 0.06:
        return SPECIAL
    if rng.random() < 0.008:
        return (rng.choice(FILES), rng.choice(LONG), rng.choice(NAMES))
    if rng.random() < 0.15:
        return ("~", rng.choice([0, 0, 0, 1]), rng.choice(NAMES))
    return (rng.choice(FILES), rng.choice([0, 1, 1, 2, 10, -3]), rng.choice(NAMES))


def time_(rng, odd=0.03):
    r = rng.random()
    if r < 0.15:
        return rng.choice([0, 1, 2, 12345])
    if r < 0.15 + odd:
        return rng.choice([math.inf, -math.inf, 1e300, -0.0, 1e-320])
    return rng.choice([0.0, 0.5, 0.0005, 0.0015, 0.0025, 1.0005, 99999.9995, 0.1, 0.2, 0.3, -0.0004, -1.5, rng.random(), rng.random() * 1000, rng.random() / 1000, rng.randint(0, 9999) / 2000])


def caller(rng, kind):
    if rng.random() < 0.02:
        a = rng.choice(BIG)
        return a if kind == 0 else (a, rng.choice([a, 1]), time_(rng), time_(rng))
    if kind == 0:
        return rng.choice([0, 1, 2, 7, -1, 100])
    a = rng.choice([1, 2, 3, 100000])
    return (a, rng.choice([a, a, 1, 0]), time_(rng), time_(rng))


def callers(rng, kind, mix=0.0):
    return {func(rng): caller(rng, kind if rng.random() >= mix else 1 - kind) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))}


def entry(rng, kind, mix=0.0):
    nc = rng.choice([0, 1, 1, 2, 3, 7, 1000, 12345678901] * 4 + [-1, -7])
    if rng.random() < 0.05:
        nc = rng.choice(BIG)
    if rng.random() < 0.02:
        return (rng.choice(BIG), nc, time_(rng), time_(rng), callers(rng, kind, mix))
    return (rng.choice([nc, nc, 1, 0] * 4 + [-2]), nc, time_(rng), time_(rng), callers(rng, kind, mix))


def texts(fs):
    """The names of those functions that have one"""
    return [pstats.func_std_string(f) for f in fs if abs(f[1]) < 10**4300]


def obj(rng, mix=0.0, close=0.4):
    kind = rng.choice([0, 1, 1])
    o = Stats.__new__(rng.choice([Stats, Stats, Stats, SampledStats]))
    o.stats = {func(rng): entry(rng, kind, mix) for _ in range(rng.choice([0, 1, 2, 3, 4, 6]))}
    if rng.random() < close:  # callers that are functions of the table, as in a real profile
        ks = list(o.stats)
        o.stats = {k: v[:4] + ({rng.choice(ks): c for c in v[4].values()},) for k, v in o.stats.items()}
    ks = list(o.stats)
    o.top_level = {rng.choice(ks) if ks and rng.random() < 0.7 else func(rng) for _ in range(rng.choice([0, 0, 1, 2, 3]))}
    o.total_calls = rng.choice([0, 5, 5, 123]) if rng.random() > 0.03 else rng.choice(BIG)
    o.prim_calls = rng.choice([5, 5, 100]) if rng.random() > 0.03 else rng.choice([o.total_calls, *BIG])
    o.total_tt = time_(rng)
    o.max_name_len = rng.choice([0, 5, 20, 40, max([len(t) for t in texts(ks)], default=0)])
    o.files = [rng.choice(["Mon    x", "", "a b"]) for _ in range(rng.choice([0, 0, 1, 2]))]
    o.fcn_list = rng.choice([None, 0, 1])
    if o.fcn_list == 1:
        rng.shuffle(ks)
        if rng.random() < 0.1:  # a function that is not in the table
            ks.insert(rng.randint(0, len(ks)), func(rng))
        o.fcn_list = ks
    o.all_callees = None
    o.sort_type = rng.choice(["", "call count, function name"])
    o.sort_arg_dict = {}
    if type(o) is SampledStats:
        o.sort_arg_dict = dict(SampledStats().sort_arg_dict)
    return o


PATS = ["a", "f$", "^\\{", "(", "x/a", "", ".*", "[", "built", "\\(g\\)", "é", "\\d+", "*"]


def sel(rng, n):
    r = rng.random()
    if r < 0.02:
        s = rng.choice(["a{99999999999999}", "x{4294967295}", "(" * 5000 + ")" * 5000])
        return s, ["t", T(s)]
    if r < 0.35:
        s = rng.choice(PATS)
        return s, ["t", T(s)]
    if r < 0.65:
        x = rng.choice([0.0, -0.0, 0.5, 0.1, 0.25, 0.75, 0.999999, 1.0, 1.5, -0.5, math.inf, math.nan, rng.random(), rng.random(), 0.49999999999999994, 5e-324, 1 / 3, 1 / 6])
        return x, ["f", struct.unpack("<Q", struct.pack("<d", x))[0]]
    if r < 0.93:
        x = rng.choice([0, 1, 2, 3, 5, -1, n, n - 1, n + 1, 10**30, 10**5000, -10**5000])
        return x, ["i", x]
    return rng.choice([(True, ["b", 1]), (False, ["b", 0]), (None, ["o", 0]), ([1], ["o", 0]), (b"a", ["o", 0])])


def outside(sels, texts):
    pats, reprs = [], []
    for s, j in sels:
        if type(s) is not int or abs(s) < 10**4300:
            reprs.append([j, T(repr(s))])
        if isinstance(s, str):
            try:
                rx = re.compile(s)
                pats.append([T(s), [T(t) for t in texts if rx.search(t)]])
            except re.PatternError:
                pats.append([T(s), None])
            except (OverflowError, RecursionError) as e:
                pats.append([T(s), {"exc": [T(type(e).__name__), T(str(e))]}])
    return {"pats": pats, "reprs": reprs}


FIELDS = list(Stats.sort_arg_dict_default) + ["cu", "cum", "cumu", "c", "ti", "t", "to", "s", "st", "n", "na", "nf", "p", "f", "l", "m", "", "x", "samples", "namex", "ca"]


class Raises:
    def __init__(self, e):
        self.e = e

    def __hash__(self):
        raise self.e


class Plain:
    pass


OBJS = [None, 2.0, 2.5, ("calls",), b"calls", Plain(), [], ["time"], {}, {1}, ([],), Raises(ValueError("no hash")), Raises(TypeError("x")), bytearray(b"calls")]
TYPES = [type(x) for x in OBJS]


def other(i):
    """An object that is no word: its type, its number, and what a dict says to it as a key"""
    try:
        {"calls": 1}.get(OBJS[i])
        e = None
    except Exception as x:
        e = [T(type(x).__name__), T(str(x))]
    return OBJS[i], ["o", [TYPES.index(TYPES[i]), i, e]]


def field(rng):
    r = rng.random()
    if r > 0.97:
        return other(rng.randrange(len(OBJS)))
    if r < 0.6:
        s = rng.choice(FIELDS)
        return s, ["t", T(s)]
    if r < 0.8:
        k = rng.choice(list(SortKey))
        return k, ["k", T(k.value)]
    if r < 0.95:
        i = rng.choice([-1, 0, 1, 2, 3, -2, -1, 0, 1, 2, 10**5000])
        return i, ["i", i]
    return rng.choice([(True, ["b", 1]), (False, ["b", 0])])


def res(thunk):
    try:
        return ["ok", thunk()]
    except Ext as e:
        return ["ext", e.args[0]]
    except KeyError as e:
        a = e.args[0]
        for i, x in enumerate(OBJS):
            if a is x:
                return ["KeyError", "obj", i]
        return ["KeyError", T(a) if isinstance(a, str) else int(a)] if not isinstance(a, tuple) else ["KeyError", F(a)]
    except (TypeError, ValueError, OverflowError, RecursionError) as e:
        return [type(e).__name__, T(str(e))]


def fix(x):
    """JSON has no tuples and no bools here."""
    with wide():
        return json.loads(json.dumps(x))


FNS = ["std", "strip_path", "name", "f8", "count", "add_callers", "add_func", "compare", "top", "add", "strip", "reverse", "callees", "sortdefs", "sort", "sort", "sort", "eval", "eval", "profile",
       "print_list", "print_stats", "print_stats", "print_callees", "print_callers"]


def make(rng):
    """(case, thunk): the thunk runs CPython."""
    fn = rng.choice(FNS)
    c = {"mod": "corelibs", "fn": "pstats." + fn}
    if fn in ("std", "strip_path", "name"):
        f = func(rng)
        c["f"] = F(f)
        g = {"std": lambda: res(lambda: T(pstats.func_std_string(f))), "strip_path": lambda: F(pstats.func_strip_path(f)), "name": lambda: T(pstats.func_get_function_name(f))}[fn]
        return c, g
    if fn == "f8":
        x = time_(rng, 0.2)
        x = math.nan if rng.random() < 0.02 else x
        c["x"] = N(x) if x == x else ["f", 0x7ff8000000000000]
        return c, lambda: T(pstats.f8(x))
    if fn == "count":
        a = callers(rng, 0, 0.1)
        c["a"] = CS(a)
        return c, lambda: res(lambda: pstats.count_calls(a))
    if fn == "add_callers":
        k = rng.choice([0, 1])
        a, b = callers(rng, k, 0.05), callers(rng, k, 0.05)
        if a and rng.random() < 0.6:
            b[rng.choice(list(a))] = caller(rng, k if rng.random() < 0.9 else 1 - k)
        c["a"], c["b"] = CS(a), CS(b)

        def go():
            r = res(lambda: CS(pstats.add_callers(a, b)))
            assert [CS(a), CS(b)] == [c["a"], c["b"]]
            return r
        return c, go
    if fn == "add_func":
        k = rng.choice([0, 1])
        a, b = entry(rng, k, 0.05), entry(rng, k, 0.05)
        c["a"], c["b"] = E(a), E(b)
        return c, lambda: res(lambda: E(pstats.add_func_stats(a, b)))
    if fn == "compare":
        s = [(rng.randint(0, 3), rng.choice([1, -1, 1, -1, 5, 0])) for _ in range(rng.randint(0, 4))]
        a, b = ([rng.randint(0, 2) for _ in range(4)] for _ in "ab")
        c["sel"], c["a"], c["b"] = s, a, b
        return c, lambda: pstats.TupleComp(s).compare(tuple(a), tuple(b))
    if fn == "eval":
        l = [func(rng) for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 20]))]
        s, j = sel(rng, len(l))
        c.update(outside([(s, j)], texts(l)), sel=j, l=[F(f) for f in l], msg=T("m\n"))

        def go():
            def run():
                a, b = Stats().eval_print_amount(s, l, "m\n")
                return [[F(f) for f in a], T(b)]
            return res(run)
        return c, go
    o = obj(rng, 0.05 if fn in ("add", "strip") else 0.0)
    c["o"] = J(o)
    if fn == "sort" and (any(x != x for e in o.stats.values() for x in e[2:4])):
        return make(rng)
    if fn == "add":
        p = obj(rng, 0.03)
        p.__class__ = type(o)
        if o.stats and rng.random() < 0.7:
            k = rng.choice(list(o.stats))
            p.stats[k] = entry(rng, 0 if any(type(v) is int for v in o.stats[k][4].values()) else 1)
        c["p"] = J(p)

        def go():
            r = res(lambda: None if o.add(p) is o else 1 / 0)
            return [r, O(o)]
        return c, go
    if fn in ("strip", "reverse", "callees", "top", "sortdefs"):
        def go():
            if fn == "strip":
                r = res(lambda: None if o.strip_dirs() is o else 1 / 0)
                return [r, O(o)]
            if fn == "reverse":
                assert o.reverse_order() is o
            elif fn == "callees":
                o.calc_callees()
                o.calc_callees()
            elif fn == "top":
                return [res(o.get_top_level_stats), O(o)]
            else:
                assert o.get_sort_arg_defs() is o.sort_arg_dict
            return O(o)
        return c, go
    if fn == "sort":
        fs = [field(rng) for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))]
        if len(fs) > 1 and fs[0][1][0] == "o" and rng.random() < 0.7:
            fs[1] = fs[0]
        if rng.random() < 0.6 and fs and fs[0][1][0] != "o":
            fs = [f for f in fs if f[1][0] == "t"]
        c["fields"] = [j for _, j in fs]

        def go():
            r = res(lambda: None if o.sort_stats(*[s for s, _ in fs]) is o else 1 / 0)
            return [r, O(o)]
        return c, go
    if fn == "profile":
        def go():
            def run():
                p = o.get_stats_profile()
                return [N(p.total_tt), [[T(k), T(v.ncalls), N(v.tottime), N(v.percall_tottime), N(v.cumtime), N(v.percall_cumtime), T(v.file_name), v.line_number] for k, v in p.func_profiles.items()]]
            return res(run)
        return c, go
    ss = [sel(rng, len(o.stats)) for _ in range(rng.choice([0, 0, 1, 1, 2]))]
    c.update(outside(ss, texts({*o.stats, *(o.fcn_list or [])})), amount=[j for _, j in ss], fail=rng.randint(0, 40) if rng.random() < 0.15 else None)

    def go():
        o.stream = Log(c["fail"])
        amount = [s for s, _ in ss]
        if fn == "print_list":
            def run():
                w, l = o.get_print_list(amount)
                return [w, [F(f) for f in l]]
        else:
            def run():
                assert getattr(o, fn)(*amount) is o
        r = res(run)
        return [r, O(o), o.stream.l]
    return c, go


def norm(fn, v):
    """top_level of the model as a set"""
    if fn in ("reverse", "callees", "sortdefs"):
        v[1].sort()
    elif fn in ("top", "add", "strip", "sort", "print_list", "print_stats", "print_callees", "print_callers"):
        v[1][1].sort()
    return v


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    cases = [make(rng) for _ in range(a.cases)]
    bad, by = 0, {}
    with wide():
        out = list(common.run_lean([c for c, _ in cases]))
    for (c, go), lo in zip(cases, out):
        fn = c["fn"].split(".")[1]
        py = fix(go())
        le = norm(fn, lo["ok"]) if "ok" in lo else lo
        t = by.setdefault(fn, [0, 0])
        t[0] += 1
        t[1] += py == le
        if py != le:
            bad += 1
            if bad <= 6:
                with wide():
                    print("MISMATCH", json.dumps(c)[:3000], "\n  python", json.dumps(py)[:2000], "\n  lean  ", json.dumps(le)[:2000], file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]}" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {len(cases) - bad}/{len(cases)} agree")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
