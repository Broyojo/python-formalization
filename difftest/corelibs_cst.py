"""Counts of the variables of a code object and the checks that need them, Objects/codeobject.c: lean/PyLean/CoreLibs/Cst against the C functions.

A case is a code object of the compiler or one with names, kinds and instructions changed, two sets or other objects for globalnames and attrnames, and two dicts. The sets are made by adding one name after the other, and grows(), which
watches the allocator, says at which sizes a set asks for memory."""

import common
from corelibs_cln import build

shim = build("corelibs_cln_shim")
CACHES = list(shim.caches())
GROW = [n for n in range(60) if shim.grows(n)]
COUNT = {}
RESULT = {}
SOURCES = [
    "def f(): pass", "def f(): return len(x)", "def f(a, /, b, *c, d, **e): return a.x + b.y", "def f(a, *, k): return k.a.b.a(k)", "def f(*a): return [x for x in a if len(x)]", "def f(**k): return lambda: k",
    "def f(a, b=1):\n def g(): return a, c\n c = b\n return g", "class C:\n v = 1\n f = [v for v in (1, 2)]\n g = [lambda: w for w in (1,)]\n", "x = 1\ny = [x for x in (1, 2)]\nz = [lambda: q for q in (1,)]\n",
    "def f(): return print, len, abc, abc.abc, abc.print, len.len", "def f(print): return print.len(len)", "def f():\n global g\n g = 1\n return g", "def f():\n import os\n return os.path.join(os, os.sep)", "def f(x): x.a = 1; x.b += 1; del x.c",
    "def o():\n a = b = 1\n def f(c): return a, b, c, len, d.a\n return f\nf = o()", "def o():\n a = 1\n class K:\n  def m(self): return a, __class__, super().m\n return K.m\nf = o()",
    "def f(): yield a; await_ = b.a", "def f():\n a\n b\n c\n d\n e\n g\n h\n return a.h.g.e.d.c.b.a", "def f(x): return x.a.b.c.d.e.g.h.i, a, i",
    "def f():\n " + "\n ".join("n%d.m%d" % (i, i % 7) for i in range(30)), "def f():\n " + "\n ".join("n%d.n%d" % (i, i + 1) for i in range(140)),
]
CODES = []
for src in SOURCES:
    ns = {"len": len, "x": (), "abc": 1, "g": 1}
    try:
        exec(src, ns)
    except Exception:
        pass
    if "f" in ns and hasattr(ns["f"], "__code__"):
        CODES.append(ns["f"].__code__)
    CODES.append(compile(src, "s", "exec"))
CODES += [c for co in CODES for c in co.co_consts if hasattr(c, "co_code")]
WORDS = ["a", "b", "len", "print", "abc", "x", "n1", "n2", "m1", "m3", "h", "g", "zz", "path", "os", "", "é"]


class BadRepr:
    def __repr__(self):
        raise KeyError("no repr")


class Sub(set):
    pass


def oneof(rng, null):
    r = rng.random()
    if r < null:
        return shim.NULL
    if r < 0.95:
        s = Sub() if rng.random() < 0.1 else set()
        for w in rng.choice([[], [], rng.sample(WORDS, rng.randrange(1, 8)), rng.sample(WORDS, 3)]):
            s.add(w)
        return s
    return rng.choice([frozenset({"a"}), ["a"], None, 0, {}, "a" * rng.choice([1, 300]), (), BadRepr()])


def space(rng):
    return shim.NULL if rng.random() < 0.4 else {w: 1 for w in rng.sample(WORDS, rng.choice([0, 1, 5, 12]))}


def arg(o):
    if o is shim.NULL:
        return {"k": "null"}
    if isinstance(o, set):
        return {"k": "set", "v": sorted(o)}
    try:
        return {"k": "other", "c": "TypeError", "v": "%r" % (o,)}
    except KeyError as e:
        return {"k": "other", "c": "KeyError", "v": str(e)}


def show(o):
    return sorted(o) if isinstance(o, set) else []


def gen_case(rng):
    fn = rng.choice(["identify", "set", "set", "stateless", "stateless", "internal", "external"])
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    if fn in ("internal", "external"):
        p = rng.choice([None, "-", "old"])
        nums = [rng.choice([0, 0, 0, 1, 2, 2**31 - 1, -1]) for _ in range(4)]
        x = rng.random() < 0.5
        c = {"mod": "corelibs", "fn": "cst." + fn, "p": p, "nums": nums, "extra": x}
        co = None
        if fn == "internal":
            co = CODES[0].replace()
            if x:
                assert shim.extra(co)
        r = shim.checks(co, p, *nums)
        n[1] += r[0]
        RESULT[id(c)] = {"ok": list(map(str, r))}
        return c
    co = rng.choice(CODES).replace()
    if rng.random() < 0.4:
        names = list(co.co_names)
        for i in range(len(names)):
            if rng.random() < 0.4:
                names[i] = rng.choice(WORDS)
        co = co.replace(co_names=tuple(names))
    extra = fn == "stateless" and rng.random() < 0.1
    if extra:
        shim.extra(co)
    d = {"gn": oneof(rng, 0.3 if fn != "identify" else 0), "an": oneof(rng, 0.3 if fn != "identify" else 0), "gns": space(rng), "bns": space(rng)}
    both = 1
    if fn == "identify":
        for k in ("gn", "an"):
            if not isinstance(d[k], set):
                d[k] = set()
        both = rng.choice([0, 1, 1, 1])
        if not both:
            d["gn"], d["an"] = set(), set()
    how = rng.choice([0, 0, 0, 0, 1] if fn == "identify" else [0, 0, 0, 0, 0, 1, 2, 3])
    mine = [k for k in (("gn", "an") if fn == "set" else ("gn",)) if d[k] is shim.NULL] + (["an"] if fn == "stateless" else [])
    if how >= 2 and how - 2 >= len(mine) or how and any(not isinstance(v, set) and v is not shim.NULL for v in (d["gn"], d["an"])):
        # The text of a TypeError, with the repr() of the object, needs memory too, and that is outside of the model.
        how = 0
    if fn == "stateless":
        d["an"] = shim.NULL
    c = {"mod": "corelibs", "fn": "cst." + fn, "kinds": list(shim.info(co)[1]), "names": list(co.co_names), "base": shim.base(co)[0].hex(), "caches": CACHES[:129], "extra": extra, "both": both, "how": how, "grow": GROW if how == 1 else [],
         "gn": arg(d["gn"]), "an": arg(d["an"]), "gns": None if d["gns"] is shim.NULL else list(d["gns"]), "bns": None if d["bns"] is shim.NULL else list(d["bns"])}
    out = []
    try:
        if fn == "identify":
            r = shim.identify(co, d, both, how)
            out.append(str(r))
        elif fn == "set":
            r = shim.setunbound(co, d, how, out)
            out = list(map(str, out)) + [str(r)]
        else:
            r = shim.stateless(co, d, how)
            out.append(str(r))
        n[1] += 1
    except Exception as e:
        out = list(map(str, out)) + ["%s: %s" % (type(e).__name__, e)]
    RESULT[id(c)] = {"ok": out + [" ".join(show(d["gn"])), " ".join(show(d["an"]))]}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
