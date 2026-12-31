"""Objects/call.c: lean/PyLean/CoreLibs/Cll against the C functions, which corelibs_cll_shim.c calls.

The callables of a case are of four types: with vectorcall, with tp_call alone, without a call, and with a place for the pointer but without the flag; the pointer can be NULL. Each tells what it gets and gives an object, NULL without an exception, an exception, or an object and
an exception at once; the repr() can raise. There are also modules, Python functions with ordinary code and with the code of a module, and an object with attributes: an attribute of its own, a function, a class method and a static method. The operation "new" calls a class whose `__new__` is one of the callables."""

import importlib.util
import subprocess
import sysconfig
import tempfile
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_cll_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_cll_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_cll_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

NUL = type("NUL", (), {})()
BIG = "a" + "é" * 120


class Boom(Exception):
    pass


class S:
    pass


big = type(BIG, (), {})()


def enc(x):
    if x is NUL:
        return "NULL"
    for k, l in S.named.items():
        for i, y in enumerate(l):
            if y is x:
                return "%s%d" % (k, i)
    if x is None or type(x) is int:
        return repr(x)
    if type(x) is str:
        return "'%s'" % x
    if type(x) is tuple:
        return "(%s)" % ", ".join(map(enc, x))
    if type(x) is dict:
        return "{%s}" % ", ".join("%s: %s" % (enc(a), enc(b)) for a, b in x.items())
    raise AssertionError(x)


def hook(c, *a):
    n = enc(c)
    if len(a) == 4:
        S.log.append("vec %s %s %s %s%s" % (n, enc(a[0]), enc(a[1]), enc(a[2]), " +" if a[3] else ""))
    elif a:
        S.log.append("tp %s %s %s" % (n, enc(a[0]), enc(a[1])))
    else:
        S.log.append("repr " + n)
        if S.reprs[S.named["c"].index(c)]:
            raise Boom("repr")
        return "<%s>" % n


shim.setup(hook, NUL)


def fun(*a, **k):
    S.log.append("run f0 %s %s NULL" % (enc(a), enc(k)))
    return 7


G = {"S": S}
top = types.FunctionType(compile("S.log.append('run f1 () {} ' + ('globals' if locals() is globals() else '?'))", "top", "exec"), G)


class H:
    cls = stat = None

    def fun(self, *a, **k):
        S.log.append("run f2 %s %s NULL" % (enc((self,) + a), enc(k)))
        return 7


H.__module__ = "m"


def dec(j):
    k = j[0]
    if k == "t":
        return tuple([dec(x) for x in j[1]])
    if k == "d":
        return {dec(a): dec(b) for a, b in j[1]}
    if k in ("i", "str"):
        return j[1]
    if k in ("null", "none", "big"):
        return {"null": NUL, "none": None, "big": big}[k]
    return S.named[k][j[1]]


COUNT = {}
VALUES = ("vector", "vdict", "mktp", "fvec", "vmeth", "unpack")
NAMES = ["inst", "fun", "cls", "stat", "zz", "num"]
FMT = ["", "O", "OO", "OOO", "OOOOOO", "()", "(O)", "(OO)", "O(OO)", "O", "(OO)", "!"]


def gen_case(rng):
    def value(deep=True):
        r = rng.random()
        if r < 0.4:
            return ["i", rng.randrange(-2, 9)]
        if r < 0.55:
            return ["str", rng.choice(["", "a", "xyz", "é"])]
        if r < 0.7:
            return ["none"]
        if r < 0.85:
            return ["c", rng.randrange(3)]
        return ["t", [value(False) for _ in range(rng.randrange(4))]] if deep else ["i", 1]

    def pairs(p):
        keys = rng.sample(["a", "b", "k", "é", ""], rng.randrange(0, 4))
        return [[["i", 5] if rng.random() < p else ["str", k], value()] for k in keys]

    def callee():
        r = rng.random()
        end = [["i", 8], None] if r < 0.6 else [["null"], "ans"] if r < 0.72 else [["null"], None] if r < 0.86 else [["c", 0], "ans"]
        return [rng.choice([0, 0, 0, 1, 1, 2, 3]), rng.random() < 0.88, end[0], end[1], rng.random() < 0.1]
    cs = [callee() for _ in range(3)]
    mods = [[rng.random() < 0.8, rng.choice([None, ["c", 0], ["c", 1], ["i", 3], "boom"])]]
    attrs = [["c", rng.randrange(3)] for _ in range(3)]

    def func():
        r = rng.random()
        return ["c", rng.randrange(3)] if r < 0.8 else ["f", rng.randrange(2)] if r < 0.88 else rng.choice([["m", 0], ["m", 0], ["big"], ["none"]])
    ops = []
    for _ in range(rng.randrange(1, 7)):
        f = func()
        kw = ["null"] if rng.random() < 0.35 else ["d", pairs(0.06)]
        args = [value() for _ in range(rng.choice([0, 1, 2, 2, 3, 5, 6]))]
        six = [value() for _ in range(6)]
        o = rng.choice(["noargs", "one", "call", "call", "cfcall", "withkw", "object", "ptrcall", "new", "new", "function", "asdict", "fmt", "efmt", "sfmt", "meth", "emeth", "smeth", "ometh", "imeth", "mobj", "mobj", "fobj", "check"] + list(VALUES) * 2 + ["vmeth"] * 2)
        fmt = ["null"] if rng.random() < 0.08 else ["str", rng.choice(FMT)]
        h = ["null"] if rng.random() < 0.08 else ["h", 0]
        name = ["null"] if rng.random() < 0.08 else ["str", rng.choice(NAMES)]
        names = rng.sample(["a", "b", "k", "é"], rng.randrange(0, 4))
        cut = rng.randrange(7)
        if f == ["f", 1] and o not in ("noargs", "function"):
            f = ["f", 0]  # the code of a module takes no arguments
        if o in ("noargs", "function"):
            ops.append([o, f, ["null"], ["null"], []])
        elif o == "one":
            ops.append([o, f, value(), ["null"], []])
        elif o in ("call", "cfcall", "ptrcall", "new"):
            if o in ("ptrcall", "new") and f[0] == "f":
                f = ["c", 0]
            ops.append([o, f, ["t", args], kw, []])
        elif o == "withkw":
            ops.append([o, f, ["null"] if rng.random() < 0.3 else value() if rng.random() < 0.15 else ["t", args], value() if rng.random() < 0.1 else kw, []])
        elif o == "object":
            ops.append([o, f, ["null"] if rng.random() < 0.3 else value() if rng.random() < 0.2 else ["t", args], ["null"], []])
        elif o == "asdict":
            ops.append([o, ["t", [["str", x] for x in names]], ["t", [value() for _ in names]], ["null"], []])
        elif o in ("fmt", "efmt", "sfmt"):
            ops.append([o, ["null"] if rng.random() < 0.12 else f, ["null"], fmt, six])
        elif o in ("meth", "emeth", "smeth", "ometh", "imeth"):
            ops.append([o, h, name, fmt, six])
        elif o == "mobj":
            ops.append([o, h, name, ["null"], six[:cut]])
        elif o == "fobj":
            ops.append([o, ["null"] if rng.random() < 0.12 else f, ["null"], ["null"], six[:cut]])
        elif o == "check":
            r = rng.random()
            ops.append([o, ["null"] if rng.random() < 0.3 else ["c", rng.randrange(3)], ["null"], ["null"], [["i", 4] if r < 0.6 else ["null"], ["str", "e"] if r > 0.3 else ["null"]]])
        else:
            off = rng.random() < 0.5
            if o == "fvec":
                f = ["f", rng.randrange(2)]
                if f == ["f", 1]:
                    args, names = [], []
            if o == "vmeth":
                f = ["str", rng.choice(NAMES)]
                args = [["h", 0]] + args
            if o in ("vdict", "unpack"):
                ops.append([o, f, ["t", args], ["d", pairs(0.06)] if o == "unpack" else kw, [["i", len(args)], off]])
            elif o == "mktp" and rng.random() < 0.5:
                ops.append([o, f if f[0] != "f" else ["c", 1], ["t", args], kw, [["i", len(args)], off]])
            else:
                null = not names and rng.random() < 0.7
                ops.append([o, f if o != "mktp" or f[0] != "f" else ["c", 1], ["t", args + [value() for _ in names]], ["null"] if null else ["t", [["str", x] for x in names]], [["i", len(args)], off]])
    for o in ops:  # with NULL for an object, often an exception is set already, as when a C program hands on what a failed call gave it
        null = o[0] in ("fmt", "efmt", "sfmt", "fobj") and o[1] == ["null"] or o[0] in ("meth", "emeth", "smeth", "ometh", "imeth", "mobj") and ["null"] in o[1:3]
        o.append(rng.choice(["set", "é", ""]) if null and rng.random() < 0.6 else None)
    return {"mod": "corelibs", "fn": "cll.run", "cs": cs, "mods": mods, "attrs": attrs, "ops": ops}


def run_python(c):
    S.log, S.reprs = [], [x[4] for x in c["cs"]]
    h = H()
    S.named = {"c": [shim.callee(x[0], x[1]) for x in c["cs"]], "m": [], "f": [fun, top], "h": [h]}
    for x, y in zip(S.named["c"], c["cs"]):
        shim.gives(x, dec(y[2]), Boom(y[3]) if y[3] else NUL)
    for named, attr in c["mods"]:
        m = types.ModuleType("mm")
        if attr == "boom":
            def get(n):
                raise Boom(n)
            m.__getattr__ = get
        elif attr:
            m.mm = dec(attr)
        if not named:
            m.__name__ = 3
        S.named["m"].append(m)
    a, b, d = map(dec, c["attrs"])
    h.inst, h.num, H.cls, H.stat = a, 3, classmethod(b), staticmethod(d)
    S.named["H"], S.named["N"] = [H], []
    for o in c["ops"]:
        n = COUNT.setdefault(o[0], [0, 0])
        n[0] += 1
        x, y, z = map(dec, o[1:4])
        rest = [v if isinstance(v, bool) else dec(v) for v in o[4]]
        if o[0] == "check" and rest[1] is not NUL:
            rest[1] = Boom(rest[1])
        rest += [NUL] * (6 - len(rest))
        op = o[0]
        if op == "new":  # the slot tp_new calls _PyObject_Call_Prepend()
            op, x = "call", type("N", (), {"__new__": x})
            S.named["N"] = [x]
        try:
            pend = NUL if o[5] is None else Boom(o[5])
            r = shim.run(op, x, y, z, *rest, pend)
            if isinstance(r, bool):
                t = str(r)
            elif r[0] == "both":
                t = "both %s %s: %s" % (enc(r[1]), type(r[2]).__name__, r[2])
            else:
                t = " ".join([r[0]] + [enc(v) for v in r[1:]])
            n[1] += 1
        except AssertionError:
            raise
        except Exception as e:
            t = "!%s: %s" % (type(e).__name__, e)
            if pend is not NUL:
                n = COUNT.setdefault("set, kept" if e is pend else "set, lost", [0, 0])
                n[0] += 1
            if e.__cause__ is not None:
                assert e.__cause__ is e.__context__
                t += " <- %s: %s" % (type(e.__cause__).__name__, e.__cause__)
        S.log.append("%s -> %s" % (o[0], t))
    return {"ok": S.log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
