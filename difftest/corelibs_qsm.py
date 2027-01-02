"""Modules/_queuemodule.c: lean/PyLean/CoreLibs/Qsm against the C functions.

A case is a list of calls on one queue; after each one the fields and the whole array are compared. corelibs_qsm_shim.c compiles the file as a whole and tells each call that it makes; the case says what it answers, and the answer can have calls of its own, of other threads or of __del__(), which are made before it."""

import fractions
import sys

import common
from corelibs_cln import build

shim = build("corelibs_qsm_shim")
NUL = object()
E0, E1, X, X2, Y = (type(n, (Exception,), {}) for n in ("E0", "E1", "X", "X2", "Y"))
NAMED = {"NULL": NUL, "None": None, **{k.__name__: k for k in (E0, E1, X, X2, Y)}, **{k: sys.intern(k) for k in "a b c d e f g h p0 p1 p2 M0 M1 C0 C1 D self".split()}}


class Index:
    def __init__(self, v): self.v = v
    def __index__(self):
        if isinstance(self.v, BaseException): raise self.v
        return self.v


TIMES = {"0": 0, "1": 1, "-1": -1, "True": True, "0.0": 0.0, "-0.0": -0.0, "0.5": 0.5, "1e-10": 1e-10, "-1e-10": -1e-10, "-0.5": -0.5, "5e-324": 5e-324, "nan": float("nan"), "inf": float("inf"), "big": 2**63, "most": 9223372036, "more": 9223372037, "9223372036.854775": 9223372036.854775,
         "1e10": 1e10, "3.5": 3.5, "half": fractions.Fraction(1, 2), "less": fractions.Fraction(-1, 2), "str": "1", "bytes": b"1", "list": [], "index": Index(2), "bad": Index(ValueError("v")), "minus": Index(-3), "complex": 1j}
NAMED.update(TIMES)
NAMES = {id(v): k for k, v in NAMED.items()}


def name(o):
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o)
    return NAMES.get(id(o)) or str(o)


def _times():
    import _testinternalcapi
    for k, o in TIMES.items():
        try:
            yield [k, _testinternalcapi._PyTime_FromSecondsObject(o, 1)]
        except Exception as e:
            yield [k, name(e)]


ALL_TIMES = list(_times())
COUNT = {}
ITEMS = "abcdefgh"


def ans(rng, subs=0.0, **k):
    return {"obj": "NULL", "num": 0, "exc": "", "subs": [rng.choice(["get", "get", "clear", *ITEMS]) for _ in range(rng.choice([1, 1, 2, 3, 12]))] if rng.random() < subs else [], **k}


def fails(rng, p, **k):
    """An answer of a call that fails with the probability p, mostly with an exception"""
    if rng.random() < p:
        return ans(rng, .1, num=-1, exc=rng.choice(["ValueError: v", "MemoryError: m", "TypeError: t", ""]))
    return ans(rng, .1, exc=rng.choice(["", "", "", "", "ValueError: w"]), **k)


def call(f, n=0, x="None", y="None"):
    return {"f": f, "n": n, "x": x, "y": y}


def gen_case(rng):
    calls = []
    for _ in range(rng.choice([0, 0, 1])):
        calls.append(call("init"))
    calls.append(rng.choice([call("init"), call("new"), call("new")]))
    item = lambda: rng.choice(ITEMS)
    for _ in range(rng.randint(1, 9)):
        k = rng.randrange(20)
        if k < 2:
            calls.append(call("fill", rng.choice([1, 5, 7, 8, 9, 16, 17, 30, 33, 65]), item()))
        elif k == 2:
            calls += [call(rng.choice(["getnowait", "bufget"]), 0, "C0")] * rng.choice([1, 2, 3, 5, 8, 14, 30])
        elif k < 7:
            calls.append(call("get", rng.choice([0, 1, 1, 1, 2, -1]), rng.choice(["C0", "C0", "C1"]), rng.choice(["None", "None", *TIMES])))
        elif k < 11:
            calls.append(call("put", rng.choice([0, 1, 7]), item(), rng.choice(["None", "0.5", "str"])))
        elif k == 11:
            calls += [call(rng.choice(["putnowait", "bufput"]), 0, item()) for _ in range(rng.randint(1, 5))]
        elif k == 12:
            calls.append(call("set", rng.choice([1, 1, 1, 0]), "None", rng.choice(["NULL", "None"])))
        elif k == 13:
            calls.append(call("resize", rng.choice([0, 1, 7, 8, 9, 12, 16, 24, 32, 64, rng.randrange(100)])))
        elif k == 14:
            calls.append(call("handoff", rng.choice([0, 1]), item(), rng.choice(["NULL", "p0", "p1"])))
        elif k == 15:
            calls.append(call(rng.choice(["clear", "fini"])))
        elif k == 16:
            calls.append(call("at", rng.choice([0, 0, 1, 2, 7, 8, rng.randrange(40)])))
        else:
            calls.append(call(rng.choice(["len", "isempty", "empty", "qsize", "sizeof", "emptyerror", "state", "pyinit"]), 0, rng.choice(["C0", "C1"])))
            if calls[-1]["f"] == "state":
                calls[-1]["x"] = rng.choice(["M0", "M1"])
    k = rng.randrange(6)
    if k == 0:
        calls.append(call("dealloc"))
    elif k < 3:
        calls.append(call("exec", 0, rng.choice(["M0", "M1"])))
    many = lambda f, n=6: [f() for _ in range(rng.randrange(n))]
    bad = rng.choice([0, 0, .15, .5])
    tapes = [
        ["calloc", many(lambda: ans(rng, num=int(rng.random() >= bad)), 12)],
        ["eff", many(lambda: ans(rng, .25), 20)],
        ["alloc", many(lambda: ans(rng, num=1) if rng.random() < .8 else ans(rng, exc="MemoryError: "), 3)],
        ["init", many(lambda: ans(rng, num=rng.choice([0, 1, 10**9, 2**63 - 1, rng.randrange(10**12)])))],
        ["get", many(lambda: ans(rng, num=rng.choice([-1, 0, 1, 10**9, -10**12, 5, 6, rng.randrange(10**12)])))],
        ["park", many(lambda: ans(rng, .5, num=0, obj=rng.choice(ITEMS)) if rng.random() < .3 else ans(rng, .5, num=rng.choice([-1, -1, -2, -3, -3, -3])), 9)],
        ["unpark", many(lambda: ans(rng, obj=rng.choice(["NULL", "p0", "p1", "p2"]), num=rng.choice([0, 1])), 8)],
        ["pending", many(lambda: fails(rng, .25))],
        ["newexc", [fails(rng, .2, obj=rng.choice(["X", "X2"]))]], ["addobject", [fails(rng, .2)]], ["fromspec", [fails(rng, .2, obj="Y")]], ["addtype", [fails(rng, .2, num=rng.choice([0, 1]))]],
        ["definit", [fails(rng, .3, obj="D")]],
    ]
    for t in tapes:
        for a in t[1]:
            if t[0] in ("newexc", "fromspec", "definit"):
                a["num"] = 0
    return dict(mod="corelibs", fn="qsm.run", calls=calls, tapes=tapes, times=ALL_TIMES)


DEFAULT = {"calloc": ("NULL", 1), "alloc": ("NULL", 1), "init": ("NULL", 1000), "get": ("NULL", 7), "park": ("NULL", -2), "newexc": ("X", 0), "fromspec": ("Y", 0), "definit": ("D", 0)}
KEY = {"untrack": "eff", "decref": "eff", "clearweak": "eff", "tpfree": "eff", "deadlineinit": "init", "deadlineget": "get"}
SMALL = {"calloc", "deadlineinit", "deadlineget", "unpark"}


def raised(t):
    if not t:
        return None
    n, _, text = t.partition(": ")
    return {"ValueError": ValueError, "MemoryError": MemoryError, "TypeError": TypeError}[n](*[text] if text else [])


def run_python(c):
    log, arrays, state = [], {}, {"deep": 2}
    tapes = {k: list(l) for k, l in c["tapes"]}

    def fields():
        *a, weak = shim.fields()
        return " ".join([*map(str, a), name(weak)])

    def told(what, args, exc):
        if what == "address":
            arrays[args[0]] = "m%d" % state.setdefault("n", 0)
            state["n"] += 1
            return NUL, 0, None
        if what == "free":
            log.append("free(%s)" % arrays.get(args[0], "NULL" if args[0] == 0 else "?"))
            return NUL, 0, None
        if what == "store":
            log.append("store(%s)" % " ".join(map(name, args)))
            return NUL, 0, None
        t = "%s(%s)" % (what, " ".join(map(name, args)))
        log.append(t if what in SMALL else "%s %s %s" % (t, name(exc), fields()))
        key = KEY.get(what, what)
        l = tapes.get(key)
        obj, num = DEFAULT.get(key, ("NULL", 0))
        a = l.pop(0) if l else {"obj": obj, "num": num, "exc": "", "subs": []}
        k = "answer of %s: %s%s%s" % (what, a["num"] if what in ("park", "calloc", "alloc", "pending", "addobject", "addtype") else a["obj"] if what in ("newexc", "fromspec", "definit") else "", " with calls" if a["subs"] else "", " with an exception" if a["exc"] else "")
        COUNT[k] = COUNT.get(k, 0) + 1
        if state["deep"]:
            state["deep"] -= 1
            for s in a["subs"]:
                f = {"get": "getnowait", "clear": "clear"}.get(s, "put")
                r, e = shim.run(f, 1, NAMED["C0"] if f == "getnowait" else NAMED.get(s, None), None)
                log.append("- %s %s %s %s" % (f.replace("nowait", ""), name(r), name(e), fields()))
            state["deep"] += 1
        return NAMED[a["obj"]], a["num"], raised(a["exc"])

    shim.reset(told, NUL, *(NAMED[k] for k in ("M0", "M1", "C0", "C1")), (E0, E1))
    for d in c["calls"]:
        f, n = d["f"], d["n"]
        size = shim.fields()[4]
        # what an assertion of the file asks for
        if f == "bufget" and not size or f == "resize" and max(8, n) < size or f == "at" and size <= n:
            continue
        if f == "fill":
            for _ in range(n):
                shim.run("put", 1, NAMED[d["x"]], None)
            log.append("fill NULL " + fields())
        elif f == "set":
            shim.set(n, NAMED[d["y"]])
        else:
            r, e = shim.run(f, n, NAMED[d["x"]], NAMED[d["y"]])
            log.append("%s %s %s %s" % (f, name(r), name(e), fields()))
            k = "%s %s, %s" % (f, r if f in ("empty", "isempty", "init", "resize", "bufput", "handoff", "exec") else "NULL" if r is NUL else "value", "exception " + name(e)[:60] if e is not NUL else "none")
            COUNT[k] = COUNT.get(k, 0) + 1
            size2 = shim.fields()[3]
            if f in ("put", "bufput", "putnowait", "get", "getnowait", "bufget"):
                k = "%s with a capacity of %d" % (f, size2)
                COUNT[k] = COUNT.get(k, 0) + 1
        log.append("[%s]" % " ".join(map(name, shim.items())))
        if f == "resize" and max(8, n) == size:
            # A full array made by a direct call: put_idx is behind it, which no function but RingBuf_Put() of a full buffer repairs. No caller asks for it.
            break
    s = list(map(name, shim.states()))
    return {"ok": log + ["%s %s" % (s[0], s[1]), "%s %s" % (s[2], s[3])]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
