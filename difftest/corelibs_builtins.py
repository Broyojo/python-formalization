"""Difftest of CoreLibs/Blt: the functions of Python/bltinmodule.c that work on iterators, numbers and comparisons.

The real builtin gets ordinary values and stand-ins. A method of a stand-in is written to a log and answers what is next on the tape of the case,
an exception too; result, log and the identity of the objects are compared. Functions of the constructors are run through the call of the type,
through __new__ and through subclasses.
"""

import gc
import math
import operator
import struct

import common


class IntSub(int):
    pass


class FloatSub(float):
    pass


class Boom(Exception):
    pass


class SubStop(StopIteration):
    pass


class C:
    """The case that runs"""


FNS = {"neg": operator.neg, "count": lambda *a: len(a), "first": lambda *a: a[0]}
RAISES = {"stop": StopIteration, "substop": SubStop, "boom": Boom}


def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def flt(b):
    return struct.unpack("<d", struct.pack("<Q", int(b)))[0]


def pop(name, args, names, dflt):
    C.log.append([name, [enc(a) for a in args], names])
    t = C.tape.pop(0) if C.tape else dflt
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    return dec(t)


def as_stand(v):
    return v if type(v) is Stand else dec(["x", 900])


class Stand:
    def __init__(self, n):
        self.n = n

    def __iter__(self):
        return as_stand(pop("iter", [self], [], enc(self)))

    def __next__(self):
        return pop("next", [self], [], ["raise", "stop", 0])

    def __bool__(self):
        v = pop("bool", [self], [], ["b", False])
        return type(v) in (bool, int) and v != 0

    def __call__(self, *a, **k):
        return pop("call", [self, *a, *k.values()], list(k), ["n"])

    def __lt__(self, o):
        return pop("lt", [self, o], [], ["b", False])

    def __gt__(self, o):
        return pop("gt", [self, o], [], ["b", False])

    def __add__(self, o):
        return pop("add", [self, o], [], ["x", 901])

    def __radd__(self, o):
        return pop("radd", [self, o], [], ["x", 901])

    def __aiter__(self):
        return as_stand(pop("aiter", [self], [], enc(self)))

    def __anext__(self):
        return pop("anext", [self], [], ["n"])


def dec(j):
    t = j[0]
    if t == "n":
        return None
    if t == "T":
        return bool
    if t == "b":
        return j[1]
    if t == "i":
        return int(j[1])
    if t == "I":
        return IntSub(int(j[1]))
    if t == "f":
        return flt(j[1])
    if t == "F":
        # kept alive to the end of the case: sum() of 3.15.2 frees a float of a subclass as an exact float when the
        # sum is complex, and later floats are damaged (bugs/corelibs-sum-complex-float-subclass.yaml)
        C.kept.append(FloatSub(flt(j[1])))
        return C.kept[-1]
    if t == "c":
        return complex(flt(j[1]), flt(j[2]))
    if t == "s":
        return j[1]
    if t == "y":
        return j[1].encode()
    if t == "a":
        return bytearray(j[1].encode())
    if t == "l":
        return C.lists[j[1]]
    if t == "li":
        return C.iters[j[1]]
    if t == "fn":
        return FNS[j[1]]
    if t == "x":
        if j[1] not in C.stands:
            C.stands[j[1]] = Stand(j[1])
        return C.stands[j[1]]
    if j[1] not in C.plain:
        C.plain[j[1]] = type(j[2], (), {"n": j[1]})()
    return C.plain[j[1]]


def fl(x):
    return "nan" if math.isnan(x) else bits(x)


def enc(v):
    t = type(v)
    if v is None:
        return ["n"]
    if v is bool:
        return ["T"]
    if t is bool:
        return ["b", v]
    if t is int:
        return ["i", str(v)]
    if t is IntSub:
        return ["I", str(int(v))]
    if t is float:
        return ["f", fl(v)]
    if t is FloatSub:
        return ["F", fl(v)]
    if t is complex:
        return ["c", fl(v.real), fl(v.imag)]
    if t is str:
        return ["s", v]
    if t is bytes:
        return ["y", v.decode()]
    if t is bytearray:
        return ["a", v.decode()]
    if t is list:
        for k, l in enumerate(C.lists):
            if l is v:
                return ["l", k]
        return ["new", [enc(x) for x in v]]
    if t is Stand:
        return ["x", v.n] if C.stands.get(v.n) is v else ["copy"]
    for k, f in FNS.items():
        if f is v:
            return ["fn", k]
    if t.__name__ in ("list_iterator", "str_ascii_iterator", "str_iterator"):
        r = v.__reduce__()
        return ["it", [enc(x) for x in r[1][0][r[2] if len(r) > 2 else 0:]]]
    if t.__name__ == "callable_iterator":
        return ["ci", *map(enc, v.__reduce__()[1])]
    if t.__name__ == "anext_awaitable":
        return ["aw", *map(enc, gc.get_referents(v))]
    return ["p", v.n, t.__name__] if C.plain.get(v.n) is v else ["copy"]


def enc_exc(e):
    if type(e) in (Boom, SubStop) or type(e) is StopIteration and e.args:
        if not any(e is r for r in C.raised):
            return ["another exception", str(e)]
    return ["raise", type(e).__name__, str(e)]


class FilterSub(filter):
    pass


class FilterInit(filter):
    def __init__(self, *args, **kw):
        pass


class MapSub(map):
    pass


class ZipInit(zip):
    def __init__(self, *args, **kw):
        pass


TYPES = {("filter", "sub"): FilterSub, ("filter", "init"): FilterInit, ("map", "sub"): MapSub, ("zip", "init"): ZipInit}


def objects(fn, case, args, kw):
    base = {"filter": filter, "map": map, "zip": zip}[fn]
    mode = case["mode"]
    if mode == "new":
        o = base.__new__(base, *args, **kw)
    else:
        o = TYPES.get((fn, mode), base)(*args, **kw)
    out, kept, first = [], [], None
    for st in case["steps"]:
        try:
            if st[0] == "next":
                r = type(o).__next__(o)
                if fn == "zip":
                    if first is None:
                        first = id(r)  # the zip object holds this one as long as it lives
                    out.append(["z", id(r) == first, [enc(x) for x in r]])
                    if st[1]:
                        kept.append(r)
                    r = None
                else:
                    out.append(enc(r))
            elif st[0] == "reduce":
                r = o.__reduce__()
                assert r[0] is type(o) and type(r) is tuple and r is not o.__reduce__()
                own = "own" if r[1] is o.__reduce__()[1] else "new"
                assert len(r) == 2 or r[2] is True
                out.append(["red", fn, own, [enc(x) for x in r[1]], enc(r[2]) if len(r) > 2 else None])
                r = None
            else:
                out.append(enc(o.__setstate__(dec(st[1]))))
        except Exception as e:
            out.append(enc_exc(e))
    if fn == "zip":
        out.append([[enc(x) for x in r] for r in kept])
    return out


BUILTIN = {"all": all, "any": any, "next": next, "iter": iter, "aiter": aiter, "anext": anext, "min": min, "max": max, "sorted": sorted, "sum": sum}


def run_python(case):
    C.stands, C.plain, C.log, C.raised, C.kept = {}, {}, [], [], []
    C.lists = [[] for _ in case["lists"]]
    C.iters = []
    for l, js in zip(C.lists, case["lists"]):
        l.extend(dec(j) for j in js)
    C.iters = [iter([dec(j) for j in js]) for js in case["iters"]]
    C.tape = list(case["tape"])
    fn = case["fn"][4:]
    args = [dec(j) for j in case["args"]]
    kw = {k: dec(v) for k, v in case["kw"]}
    try:
        r = objects(fn, case, args, kw) if fn in ("filter", "map", "zip") else enc(BUILTIN[fn](*args, **kw))
    except Exception as e:
        r = enc_exc(e)
    return {"ok": [r, C.log]}


# --- cases
INTS = [0, 1, -1, 2, 3, 7, 255, 2**30, 2**31, 2**62, -2**62, 2**63 - 1, -2**63, 2**63, -2**63 - 1, 2**64, 10**30, 2**1023, 2**1024, -2**1024, 2**53 + 1]
FLTS = [0.0, -0.0, 1.0, -1.0, 0.1, 0.2, 0.3, 1e100, -1e100, 1e16, 1.0, 1e308, -1e308, 1.7976931348623157e308, 5e-324, math.inf, -math.inf, math.nan, 2.5, 3.0, 2.0**53, 1e-9]
STRS = ["", "a", "b", "ab", "abc", "hello", "Z", "é", "\U0001f600"]
NAMES = ["Plain", "A", "L" * 130, "é" * 120, "x" + "é" * 101, "N" * 250]


def small(rng):
    return ["i", str(rng.randint(-5, 9))]


def num(rng):
    r = rng.random()
    if r < 0.45:
        return small(rng)
    if r < 0.6:
        return ["i", str(rng.choice(INTS))]
    if r < 0.7:
        return ["b", rng.random() < 0.5]
    if r < 0.75:
        return ["I", str(rng.choice(INTS + [4, 5]))]
    if r < 0.95:
        return ["f", bits(rng.choice(FLTS))]
    return ["F", bits(rng.choice(FLTS))]


def flo(rng):
    return ["f", bits(rng.choice(FLTS) if rng.random() < 0.6 else rng.uniform(-10, 10))]


def cpx(rng):
    return ["c", bits(rng.choice(FLTS)), bits(rng.choice(FLTS))]


def plain(rng):
    k = rng.randrange(len(NAMES))
    return ["p", k, NAMES[k]]


def stand(rng):
    return ["x", rng.randint(1, 4)]


def anyval(rng):
    r = rng.random()
    if r < 0.5:
        return num(rng)
    if r < 0.65:
        return ["s", rng.choice(STRS)]
    if r < 0.72:
        return ["n"]
    if r < 0.88:
        return stand(rng)
    if r < 0.92:
        return cpx(rng)
    return plain(rng)


class Case:
    def __init__(self, rng, fn):
        self.rng, self.c = rng, {"mod": "corelibs", "fn": "blt." + fn, "args": [], "kw": [], "lists": [], "iters": [], "tape": [], "steps": [], "mode": "call"}

    def new_list(self, js):
        self.c["lists"].append(js)
        return ["l", len(self.c["lists"]) - 1]

    def new_iter(self, js):
        self.c["iters"].append(js)
        return ["li", len(self.c["iters"]) - 1]

    def items(self, gen, top=6):
        return [gen(self.rng) for _ in range(self.rng.choice([0, 1, 1, 2, 2, 3, 3, 4, top]))]

    def iterable(self, gen, top=6):
        """Most often a list, else an iterator, a string or a stand-in with its items on the tape"""
        rng, r = self.rng, self.rng.random()
        if r < 0.6:
            return self.new_list(self.items(gen, top))
        if r < 0.7:
            return self.new_iter(self.items(gen, top))
        if r < 0.78:
            return ["s", rng.choice(STRS)]
        if r < 0.95:
            x = stand(rng)
            self.c["tape"] += [x if rng.random() < 0.9 else self.answer()]
            for j in self.items(gen, top):
                self.c["tape"].append(j)
                if j[0] == "x" and rng.random() < 0.7:
                    self.c["tape"].append(self.answer())
            if rng.random() < 0.5:
                self.c["tape"].append(["raise", rng.choice(["stop", "stop", "substop", "boom"]), rng.randint(1, 9)])
            return x
        return anyval(rng)

    def answer(self):
        rng, r = self.rng, self.rng.random()
        if r < 0.5:
            return ["b", rng.random() < 0.6]
        if r < 0.75:
            return stand(rng)
        if r < 0.85:
            return anyval(rng)
        return ["raise", rng.choice(["stop", "substop", "boom", "boom"]), rng.randint(1, 9)]

    def more(self, n=6):
        if self.rng.random() < 0.6:
            self.c["tape"] += [self.answer() for _ in range(self.rng.randint(0, n))]


FN = {}


def case(name, weight=1):
    def deco(f):
        FN[name] = (f, weight)
        return f
    return deco


def quant(rng, c):
    c.c["args"] = [c.iterable(rng.choice([lambda r: ["b", r.random() < 0.8], lambda r: ["b", r.random() < 0.2], anyval, small]))]
    c.more()


FN["all"] = FN["any"] = (quant, 1)


def function(rng):
    r = rng.random()
    return ["fn", rng.choice(["neg", "count", "first"])] if r < 0.6 else stand(rng) if r < 0.9 else anyval(rng)


def steps(rng, reduce=0.12, state=0.1):
    out = []
    for _ in range(rng.randint(1, 6)):
        r = rng.random()
        out.append(["reduce"] if r < reduce else ["set", anyval(rng) if rng.random() < 0.5 else ["b", rng.random() < 0.6]] if r < reduce + state else ["next", rng.random() < 0.4])
    return out


@case("filter", 2)
def _(rng, c):
    c.c["mode"] = rng.choice(["call", "call", "call", "new", "sub", "init"])
    f = rng.choice([["n"], ["T"], None, None])
    c.c["args"] = [f or function(rng), c.iterable(rng.choice([anyval, num, small]))]
    if rng.random() < 0.06:
        c.c["args"] = [anyval(rng) for _ in range(rng.choice([0, 1, 3, 4]))]
    if rng.random() < 0.08:
        c.c["kw"] = [[rng.choice(["a", "strict"]), anyval(rng)]]
    c.c["steps"] = steps(rng, state=0)
    c.more()


def strict(rng, c):
    r = rng.random()
    if r < 0.45:
        c.c["kw"] = [["strict", ["b", True] if rng.random() < 0.7 else anyval(rng)]]
    elif r < 0.5:
        c.c["kw"] = [[rng.choice(["strct", "stric", "Strict", "foo", "a"]), anyval(rng)]]
    elif r < 0.52:
        c.c["kw"] = [[k, anyval(rng)] for k in rng.sample(["strict", "a", "b", "foo"], rng.choice([2, 3]))]


def same_length(rng, c, n):
    """The arguments of an ordinary strict call"""
    k = rng.randint(0, 4)
    out = []
    for _ in range(n):
        k2 = k if rng.random() < 0.8 else rng.randint(0, 4)
        js = [anyval(rng) if rng.random() < 0.2 else small(rng) for _ in range(k2)]
        out.append(rng.choice([c.new_list, c.new_list, c.new_iter])(js))
    return out


@case("map", 2)
def _(rng, c):
    c.c["mode"] = rng.choice(["call", "call", "call", "new", "sub"])
    n = rng.choice([1, 1, 2, 2, 3, 6, 7])
    its = same_length(rng, c, n) if rng.random() < 0.6 else [c.iterable(anyval, 3) for _ in range(n)]
    c.c["args"] = [function(rng) if rng.random() < 0.5 else ["fn", "count"], *its]
    if rng.random() < 0.04:
        c.c["args"] = c.c["args"][:rng.choice([0, 1])]
    strict(rng, c)
    c.c["steps"] = steps(rng)
    c.more(8)


@case("zip", 3)
def _(rng, c):
    c.c["mode"] = rng.choice(["call", "call", "new", "init"])
    n = rng.choice([0, 1, 1, 2, 2, 2, 3, 3, 5])
    c.c["args"] = same_length(rng, c, n) if rng.random() < 0.7 else [c.iterable(anyval, 3) for _ in range(n)]
    strict(rng, c)
    c.c["steps"] = steps(rng)
    c.more(8)


def iterator(rng, c):
    r = rng.random()
    return c.new_iter(c.items(anyval)) if r < 0.6 else stand(rng) if r < 0.85 else c.iterable(anyval) if r < 0.92 else anyval(rng)


@case("next")
def _(rng, c):
    c.c["args"] = [iterator(rng, c)] + [anyval(rng) for _ in range(rng.choice([0, 0, 1, 1, 1]))]
    if rng.random() < 0.06:
        c.c["args"] = [anyval(rng) for _ in range(rng.choice([0, 3, 4]))]
    c.more(2)


@case("iter")
def _(rng, c):
    c.c["args"] = [c.iterable(anyval)] if rng.random() < 0.5 else [function(rng), anyval(rng)]
    if rng.random() < 0.06:
        c.c["args"] = [anyval(rng) for _ in range(rng.choice([0, 3, 4]))]
    c.more(2)


@case("aiter", 0.5)
def _(rng, c):
    c.c["args"] = [stand(rng) if rng.random() < 0.7 else c.iterable(anyval)]
    c.more(2)


@case("anext", 0.5)
def _(rng, c):
    c.c["args"] = [stand(rng) if rng.random() < 0.7 else c.iterable(anyval)] + [anyval(rng) for _ in range(rng.randint(0, 1))]
    c.more(2)


def minmax(rng, c):
    g = rng.choice([num, num, small, small, flo, lambda r: ["s", r.choice(STRS)], anyval, lambda r: num(r) if r.random() < 0.7 else stand(r)])
    if rng.random() < 0.5:
        c.c["args"] = [c.iterable(g)]
    else:
        c.c["args"] = [g(rng) for _ in range(rng.choice([0, 1, 2, 2, 2, 3, 3, 4, 5]))]
    kw = []
    if rng.random() < 0.35:
        kw.append(["key", rng.choice([["n"], ["fn", "neg"], ["fn", "count"], ["fn", "first"], stand(rng), anyval(rng)])])
    if rng.random() < 0.25:
        kw.append(["default", anyval(rng)])
    if rng.random() < 0.05:
        kw.append([rng.choice(["keys", "kee", "Key", "defalt", "defaults", "foo", "a", "strct"]), anyval(rng)])
    rng.shuffle(kw)
    c.c["kw"] = kw
    c.more()


FN["min"] = FN["max"] = (minmax, 1.5)


@case("sorted", 1.5)
def _(rng, c):
    def fine(r):
        while True:
            j = num(r)
            if j[0] not in "fF" or not math.isnan(flt(j[1])):
                return j
    g = rng.choice([fine, small, lambda r: ["s", r.choice(STRS)]])
    x = c.iterable(g)
    if x[0] == "x" or rng.random() < 0.1:
        # one item of any kind, or two: more of them would compare in the order of the sort itself
        js = [anyval(rng) if rng.random() < 0.5 else g(rng) for _ in range(rng.choice([1, 2, 2]))]
        if len(js) == 2 and "x" in (js[0][0], js[1][0]) or any(j[0] in "fF" and math.isnan(flt(j[1])) for j in js):
            js = js[:1]
        if rng.random() < 0.5:
            c.c["tape"] = []
            x = c.new_list(js)
        else:
            x = stand(rng)
            c.c["tape"] = [x, *js, ["raise", rng.choice(["stop", "substop", "boom"]), rng.randint(1, 9)]]
    elif x[0] not in ("l", "li", "s"):
        c.c["tape"] = []
    c.c["args"] = [x]
    if rng.random() < 0.06:
        c.c["args"] = [anyval(rng) for _ in range(rng.choice([0, 2, 3]))]
    kw = []
    if rng.random() < 0.3:
        kw.append(["key", rng.choice([["n"], ["fn", "count"], ["fn", "first"]])])
    if rng.random() < 0.4:
        kw.append(["reverse", ["b", rng.random() < 0.6]])
    if rng.random() < 0.05:
        kw.append([rng.choice(["keys", "kee", "revers", "foo", "a"]), anyval(rng)])
    rng.shuffle(kw)
    c.c["kw"] = kw


@case("sum", 4)
def _(rng, c):
    big = lambda r: ["i", str(r.choice(INTS))]
    g = rng.choice([small, big, big, flo, flo, flo, num, num, cpx, lambda r: cpx(r) if r.random() < 0.4 else num(r), anyval, lambda r: stand(r) if r.random() < 0.3 else num(r)])
    r = rng.random()
    if r < 0.06:
        js = [c.new_list(c.items(small, 3)) for _ in range(rng.randint(0, 3))]
        c.c["args"] = [c.new_list(js), c.new_list(c.items(small, 3))]
    else:
        c.c["args"] = [c.iterable(g, 9)]
        if rng.random() < 0.5:
            c.c["args"].append(rng.choice([small(rng), big(rng), flo(rng), cpx(rng), num(rng), anyval(rng), ["s", "a"], ["y", "a"], ["a", "a"]]))
    c.more(4)


KEYS = sorted(FN)
WEIGHTS = [FN[k][1] for k in KEYS]


def gen_case(rng):
    k = rng.choices(KEYS, WEIGHTS)[0]
    c = Case(rng, k)
    FN[k][0](rng, c)
    return c.c


if __name__ == "__main__":
    common.main(gen_case, run_python)
