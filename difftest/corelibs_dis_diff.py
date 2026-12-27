"""Differential test of Lib/dis.py against lean/PyLean/CoreLibs/DisMod.

Usage: python3 difftest/corelibs_dis_diff.py [--cases N] [--seed S]

Half of the code objects are real ones, of functions, generators, classes and sources; the others are objects with the
fields of a code object and random bytecode, lines, positions, exception table and executors. `compile`, `open` and
`get_executor` of the module dis answer from the case; every function of dis is the real one.
"""

import calendar
import colorsys
import contextlib
import dis
import io
import shlex
import statistics
import sys
import types
import warnings

import common

warnings.simplefilter("ignore")
NAMES = ["a", "b", "xy", "é", "long_name_of_a_variable", "f"]
OPS = [i for i, n in enumerate(dis._all_opname[:256]) if not n.startswith("<")]
SPECIAL = {}
for _s, _b in dis.deoptmap.items():
    SPECIAL.setdefault(dis._all_opmap[_b], []).append(dis._all_opmap[_s])
INSTR = [i for i in OPS if dis._all_opname[i].startswith("INSTRUMENTED")]
FIELDS = "name filename argcount posonlyargcount kwonlyargcount nlocals stacksize flags consts names varnames freevars cellvars code exceptiontable firstlineno".split()


class Bad:
    __slots__ = ()

    def __repr__(self):
        raise ValueError("bad repr")


class FakeCode:
    __slots__ = ["co_" + f for f in FIELDS] + ["_co_code_adaptive", "locs", "li", "ps", "ex", "n"]

    def co_lines(self):
        return iter(self.li)

    def co_positions(self):
        return iter(self.ps)

    def _varname_from_oparg(self, i):
        if not -2 ** 31 <= i < 2 ** 31:
            raise OverflowError("Python int too large to convert to C int")
        if i < 0 or i >= len(self.locs):
            raise IndexError("tuple index out of range")
        return self.locs[i]

    def __repr__(self):
        return f"<fake {self.n}>"


class Raises:
    """An object whose attribute raises something that is no AttributeError."""
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n

    def __getattribute__(self, k):
        if k == object.__getattribute__(self, "n"):
            raise ValueError("no " + k)
        return object.__getattribute__(self, k)

    def __repr__(self):
        return "raises"


def executor(co, i):
    if not isinstance(co, FakeCode):
        return EXEC(co, i)
    r = co.ex.get(i)
    if isinstance(r, Exception):
        raise r
    return r and types.SimpleNamespace(get_opcode=lambda: r[0], get_oparg=lambda: r[1])


EXEC = dis.get_executor
dis.get_executor = executor
COMP = {}


def compile_(s, n, m, *, real=compile):
    k = (id(s), n, m)
    if k not in COMP:
        try:
            COMP[k] = (s, real(s, n, m))
        except Exception as e:
            COMP[k] = (s, e)
    r = COMP[k][1]
    if isinstance(r, Exception):
        raise r.with_traceback(None)
    return r


dis.compile = compile_


def err(e):
    return {"err": [type(e).__name__, str(e)]}


class World:
    def __init__(self):
        self.objs, self.ids, self.keep = [], {}, []
        self.comp = []
        self.plain = self.ref(object())

    def ref(self, o):
        if id(o) in self.ids:
            return self.ids[id(o)]
        n = self.ids[id(o)] = len(self.objs)
        self.keep.append(o)
        d = {"repr": "", "attrs": [], "code": None, "str": type(o) is str, "bytes": None, "ty": type(o).__name__, "dict": [], "have": isinstance(o, dis._have_code), "none": o is None}
        self.objs.append(d)
        try:
            d["repr"] = repr(o)
        except Exception as e:
            d["repr"] = err(e)
        if isinstance(o, (bytes, bytearray)):
            d["bytes"] = list(o)
        for k in ("__func__", "__code__", "gi_code", "ag_code", "cr_code", "__dict__", "co_code"):
            try:
                v = getattr(o, k)
            except AttributeError:
                continue
            except Exception as e:
                d["attrs"].append([k, err(e)])
                continue
            d["attrs"].append([k, 0 if k in ("__dict__", "co_code") else self.ref(v)])
            if k == "__dict__" and not hasattr(o, "__code__") and not hasattr(o, "__func__"):
                try:
                    d["dict"] = [[str(a), self.ref(b) if isinstance(b, dis._have_code) else self.plain] for a, b in sorted(v.items())]
                except Exception as e:
                    d["dict"] = err(e)
            if k == "co_code":
                d["code"] = self.code(o)
        return n

    def code(self, c):
        locs, i = [], 0
        try:
            while True:
                locs.append(c._varname_from_oparg(i))
                i += 1
        except IndexError:
            pass
        ex = []
        if isinstance(c, FakeCode):
            ex = [[k, err(v) if isinstance(v, Exception) else v] for k, v in c.ex.items()]
        return {"name": c.co_name, "filename": c.co_filename, "argcount": c.co_argcount, "posonly": c.co_posonlyargcount, "kwonly": c.co_kwonlyargcount, "nlocals": c.co_nlocals, "stacksize": c.co_stacksize, "flags": c.co_flags,
                "consts": [self.ref(x) for x in c.co_consts], "names": list(c.co_names), "varnames": list(c.co_varnames), "freevars": list(c.co_freevars), "cellvars": list(c.co_cellvars), "locals": locs, "code": list(c.co_code),
                "adaptive": list(c._co_code_adaptive), "exctable": list(c.co_exceptiontable), "lines": [list(x) for x in c.co_lines()], "poss": [list(x) for x in c.co_positions()], "firstline": c.co_firstlineno, "exec": ex}

    def compiled(self, s, names):
        for n in names:
            for m in ("eval", "exec"):
                try:
                    r = self.ref(compile_(s, n, m))
                except Exception as e:
                    r = err(e)
                self.comp.append([self.ref(s), n, m, r])


SRC = ["x = 1\n", "a + b", "import os.path as p, sys\nfrom a import b, c\nfrom . import *\n", "lazy import os\n", "def f(x, *a, k=1, **kw):\n    'doc'\n    for i in x:\n        yield i\n    return lambda: (x, k)\n", "class C:\n    x = 1\n    def m(self): return super().m()\n",
       "try:\n    f()\nexcept E as e:\n    g(e)\nfinally:\n    h()\n", "async def f():\n    async for x in y:\n        await x\n    async with a as b: pass\n", "(", "if x:\n  a\n b\n", "", "x is not None in y", "with a: b\n", "def f():\n    global g, h\n    g = h = 3\n    del g\n    return f'{g!r:>5}{h!s}{h}'\n",
       "def f(a: int = 3) -> str: ...\n", "[x for x in y if x > 300]", "x[1:2] = x[a], -5, 3.5, None\n", "while a < b <= c:\n    a += 1\n    if a == 3: break\n", "type T[X: int] = list[X]\n", "assert a, 'b'\nraise NotImplementedError\n", "x = {**a, 'b': (1, 2)}; print(*x)\n",
       "def g():\n    a = 1\n    def h():\n        nonlocal a\n        a += 1\n        return a, g\n    return h\n", "match x:\n    case {'a': 1, **r}: r\n    case C(x=2): 3\n", "x\0", "é = 'ü'\n"]
POOL = []


def pool():
    ns = {}
    for s in SRC:
        try:
            exec(compile(s, "<pool>", "exec"), dict(ns), ns) if s.startswith(("def", "async def", "class")) else None
        except Exception:
            pass
        for k, v in list(ns.items()):
            POOL.append(v)
        ns = {}

    def gen(x):
        yield from x

    async def co(x):
        async for i in x:
            await i

    async def agen(x):
        try:
            yield x
        finally:
            x.close()

    class K:
        a = 1

        def f(self, y=2):
            for i in range(y):
                self.a += i
            return [self.f(i) for i in y]

        @classmethod
        def c(cls):
            with cls as d:
                return d.x if d else None

        @staticmethod
        def s(*a, **k):
            return a, k

        class In:
            def z(self):
                return 5

    c = co(3)
    POOL.extend([gen, gen([1]), c, co, agen(1), agen, K, K().f, K.c, K.__dict__["c"], K.__dict__["s"], K.In, K()])
    for m in (calendar, shlex, statistics, colorsys):
        for v in vars(m).values():
            if isinstance(v, types.FunctionType) and len(v.__code__.co_code) < 500:
                POOL.append(v)
    for i in range(3):
        for f in (gen, K().f, shlex.split):
            with contextlib.suppress(Exception):
                for _ in range(20):
                    list(f("ab")) if f is gen else f("ab 'c d' e")


pool()


def varint(n, msb=0):
    d = [n & 63]
    while n > 63:
        n >>= 6
        d.append(n & 63 | 64)
    d.reverse()
    d[0] |= msb
    return d


def instr_bytes(rng, ops=None):
    op = rng.choice(ops or OPS)
    if rng.random() < .5:
        op = rng.choice([o for o in (*dis.hasjrel, *dis.hasname, *dis.haslocal, *dis.hasfree, dis.LOAD_CONST if hasattr(dis, "LOAD_CONST") else 81, 93, 80, 72, 115, 114, 54, 56, 107, 42, 51, 52, 94, 73, 55) if o < 256])
    b = []
    for _ in range(rng.choice([0] * 12 + [1, 1, 2, 3, 4, 5])):
        b += [67, rng.choice([0, 0, 1, 127, 128, 255, rng.randrange(256)])]
    b += [op, rng.choice([0, 1, 2, 3, 4, 5, 7, 11, 12, 16, 17, 33, 64, rng.randrange(256)])]
    n = dis._inline_cache_entries.get(dis._all_opname[dis._deoptop(op)], 0)
    return b + [rng.choice([0, 0, rng.randrange(256)]) for _ in range(2 * n)]


def code_bytes(rng, ops=None):
    b = []
    for _ in range(rng.choice([0, 1, 1, 2, 3, 4, 6])):
        b += instr_bytes(rng, ops)
        if rng.random() < .12:
            b += [rng.choice([81, 93, 80]), rng.randrange(12), rng.choice([81, 80, 93]), rng.randrange(12), 72, rng.randrange(20)]
    if rng.random() < .06 and b:
        b = b[:rng.randrange(len(b))]
    return b


def table(rng, n):
    b = []
    for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
        for k in range(4):
            b += varint(rng.choice([rng.randrange(n // 2 + 1), rng.randrange(6), rng.randrange(6), rng.choice([63, 64, 4095, 4096, 2 ** 18, 2 ** 24])if rng.random() < .1 else 1]), 128 if k == 0 else 0)
    if rng.random() < .06 and b:
        b = b[:rng.randrange(len(b))]
    return b


def lines(rng, n):
    r, a = [], 0
    while a < n:
        e = a + 2 * rng.choice([1, 1, 2, 3, 5])
        r.append((a, e, rng.choice([None, None, 1, 1, 2, 3, 0, rng.randrange(20), rng.choice([999, 1000, 9999, 10000])])))
        a = e
    if rng.random() < .1 and r:
        r.append((r[0][0], n, rng.choice([None, 7, 12345])))
    return r


def posns(rng, n):
    v = lambda: rng.choice([None, 0, 1, 5, 12, 100, rng.randrange(3000)])
    k = rng.random()
    return [(None,) * 4 if k < .15 or rng.random() < .2 else (v(), v(), v(), v()) for _ in range(max(0, n // 2 + rng.choice([0, 0, 0, -1, 1])))]


def some(rng, l, k):
    return tuple(rng.choice(l) for _ in range(rng.randrange(k)))


def fake(rng, depth=2):
    c = FakeCode()
    b = code_bytes(rng, [o for o in OPS if o not in INSTR] if rng.random() < .8 else None)
    c.n = rng.randrange(100)
    c.co_name, c.co_filename = rng.choice(NAMES), rng.choice(["<s>", "x.py"])
    for f in ("argcount", "posonlyargcount", "kwonlyargcount", "nlocals", "stacksize"):
        setattr(c, "co_" + f, rng.randrange(12))
    c.co_flags = flag(rng)
    c.co_consts = tuple(rng.choice([1, None, "s", 2.5, (1, "a"), Bad() if rng.random() < .15 else True, fake(rng, depth - 1) if depth and rng.random() < .4 else 7]) for _ in range(rng.choice([0, 2, 5, 12, 12])))
    big = rng.random() < .8
    c.co_names = tuple(rng.choice(NAMES + [""] * (rng.random() < .1)) for _ in range(40 if big else rng.randrange(4)))
    c.locs = [rng.choice(NAMES) for _ in range(260 if big else rng.randrange(4))]
    c.co_varnames, c.co_freevars, c.co_cellvars = some(rng, NAMES, 4), some(rng, NAMES, 3), some(rng, NAMES, 3)
    c.co_code = bytes(b)
    a, i, c.ex = list(b), 0, {}
    ad = rng.random()
    while i + 1 < len(a):
        if ad < .6 and rng.random() < .4 and a[i] in SPECIAL:
            a[i] = rng.choice(SPECIAL[a[i]])
        elif ad < .2 and rng.random() < .2:
            a[i] = rng.choice(INSTR + [254, 254])
        if a[i] == 254:
            r = rng.choice([None, None, (rng.choice([b[i], b[i], 74, 300, -1]), rng.choice([b[i + 1], 3, 256])), (b[i], b[i + 1]), ValueError("v"), RuntimeError("r"), TypeError("t")])
            if r is not None or rng.random() < .5:
                c.ex[i] = r
        i += 2
    if ad > .97 and len(a) >= 2:
        a = a[:-2]
    if len(a) % 2:
        a.append(0)
    c._co_code_adaptive = bytes(a)
    c.co_exceptiontable = bytes(table(rng, len(b)))
    c.li, c.ps, c.co_firstlineno = lines(rng, len(b)), posns(rng, len(b)), rng.choice([1, 5, 100])
    return c


def flag(rng):
    return rng.choice([0, 3, 0x4000003, 0x8000003, rng.randrange(1 << 12), rng.randrange(1 << 34), -rng.randrange(1 << 34), 1 << 32, -1, 1 << rng.randrange(40), -(1 << rng.randrange(40))])


CACHE = {}


def anycode(rng):
    if rng.random() < .55:
        return fake(rng)
    while True:
        try:
            c = dis._get_code_object(rng.choice(POOL + [s for s in SRC]))
        except (TypeError, SyntaxError):
            continue
        if rng.random() < .3:
            c = rng.choice([c, *[k for k in c.co_consts if hasattr(k, "co_code")]])
        return c


def anyobj(rng):
    k = rng.random()
    if k < .3:
        return rng.choice(POOL)
    if k < .5:
        return rng.choice(SRC)
    if k < .75:
        return anycode(rng)
    if k < .85:
        return bytes(code_bytes(rng, [o for o in OPS if o not in INSTR])) if rng.random() < .7 else bytearray(code_bytes(rng) * 2)
    if k < .9:
        return types.SimpleNamespace(**{n: rng.choice([rng.choice(POOL), fake(rng, 0), 5, "s"]) for n in rng.sample(NAMES, 3)})
    if k < .92:
        r = types.SimpleNamespace(a=rng.choice(POOL))
        r.__dict__[1] = 2
        return r
    if k < .95:
        return Raises(rng.choice(["__func__", "__code__", "gi_code", "cr_code", "__dict__", "co_code"]))
    return rng.choice([5, 2.5, (1,), Bad(), [1], None])


def tb(rng, obj=None):
    return [(anycode(rng), rng.choice([-1, 0, 2, 4, 10])) for _ in range(rng.choice([1, 1, 2, 3]))]


def rint(rng):
    return rng.choice([0, 1, -1, 2, 3, 4, 5, 7, 11, 12, 16, 17, 33, -3, -4, -5, 255, 256, rng.randrange(-300, 300), 2 ** 31 - 1, 2 ** 40, -2 ** 40, 2 ** 63, -2 ** 63 - 1])


def rop(rng):
    return rng.choice([rng.randrange(256), rng.randrange(-270, 270), rng.choice(INSTR), rng.choice([266, 267, -267, -268, 2 ** 63, -2 ** 70, 263, 257]), *rng.sample(dis.hasjrel, 2), rng.choice(dis.hasname)])


def instr(rng):
    op = rng.choice(OPS)
    n = lambda: rng.choice([0, 1, 5, 10, 99, 100, 1000, 12345])
    return {"opname": dis._all_opname[op] if rng.random() < .9 else rng.choice(["nope", "x" * 23, ""]), "opcode": op if rng.random() < .8 else rop(rng), "arg": rng.choice([None, 0, 3, 12, -5, 99999, 1234567]), "argrepr": rng.choice(["", "x", "to L3", "é + NULL"]), "offset": rng.choice([0, 0, 2, 100, 10000]), "start": rng.choice([0, 2, 98]),
            "starts": rng.random() < .5, "line": rng.choice([None, n(), -3]), "label": rng.choice([None, None, 1, 12, 1234]), "positions": rng.choice([None, *[list(p) for p in posns(rng, 4)]]),
            "cache": rng.choice([None, [], [["counter", 1, [1, 2]]], [["counter", 1, [255, 255]], ["version", 2, [rng.randrange(256) for _ in range(4)]], ["z", 0, []], ["descr", 4, [rng.randrange(256) for _ in range(8)]], ["s", 1, []]]])}


def fmt(rng):
    return {"lineW": rng.choice([0, 0, 3, 4, 12, 20]), "offW": rng.choice([0, 0, 2, 4, 6]), "labW": rng.choice([0, 4, 5, 6]), "caches": rng.random() < .5, "positions": rng.random() < .5}


def resolver(rng, w, c, n):
    if rng.random() < .3:
        labels = {k: rng.randrange(20) for k in range(-10, 40, 2)}
    else:
        try:
            labels = dis._make_labels_map(bytes(n))
        except IndexError:
            labels = {}
    q = lambda x: x if rng.random() < .85 else None
    return {"consts": q([w.ref(x) for x in c.co_consts]), "names": q(list(c.co_names)), "vars": q([v for v in w.code(c)["locals"]]), "labels": [list(p) for p in labels.items()]}


WHAT = ["deopt", "cachesize", "back", "target", "offsetfrom", "varint", "table", "flags", "constvalue", "constinfo", "nameinfo", "arg", "arg", "arg", "arg", "unpack", "unpack", "labels", "starts", "labelsmap", "labelsmap", "getlabel", "linew", "posw", "line", "line", "instr", "str", "fields", "ptable", "gen", "gen", "gen", "disbytes", "tryc", "getcode", "getcode", "info", "finfo", "show",
        "array", "getinstrs", "getinstrs", "disassemble", "disassemble", "rec", "rec", "disstr", "distb", "distb", "dis", "dis", "dis", "stores", "imports", "imports", "bytecode", "bytecode", "bytecode", "fromtb", "main", "main"]
HID = {}


def gen(rng):
    w, fn = World(), rng.choice(WHAT)
    a, h = {}, {}
    ent = lambda: [2 * rng.randrange(20), 2 * rng.randrange(20), 2 * rng.randrange(20), rng.randrange(20), rng.random() < .5]
    labent = lambda: [[[rng.randrange(20), rng.randrange(20), rng.randrange(200)], ent()] for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    opts = lambda: [rng.random() < .4 for _ in range(4)]

    def last():
        for k in ("lastexc", "lasttb"):
            t = rng.choice([None, False, 1, 1, 1])
            h[k] = tb(rng) if t else t
            a[k] = [[w.ref(c), i] for c, i in h[k]] if t else t
    if fn in ("deopt", "back", "target", "offsetfrom", "arg", "constvalue", "constinfo", "nameinfo"):
        a = {"op": rop(rng), "arg": rint(rng), "off": rng.choice([0, 2, 10, 100])}
        if fn in ("target", "offsetfrom", "arg") and rng.random() < .1:
            a["arg"] = None
        if fn == "arg":
            c = anycode(rng)
            a["res"] = resolver(rng, w, c, [])
            if rng.random() < .5:
                a["arg"] = rng.randrange(40)
            if a["arg"] is not None and not -2 ** 31 <= a["arg"] < 2 ** 35:
                a["arg"] = 6
        if fn.startswith("const"):
            a["op"] = rng.choice([81, 81, 81, 93, 80, 80, a["op"]])
            a["consts"] = rng.choice([None, [w.ref(x) for x in (1, "s", 2.5, Bad(), (1, 2), fake(rng, 0))]])
        if fn == "nameinfo":
            a["names"] = rng.choice([None, NAMES])
    elif fn == "cachesize":
        a = {"name": rng.choice([rng.choice(dis._all_opname), rng.choice(list(dis._inline_cache_entries)), "x"])}
    elif fn == "varint":
        a = {"l": [rng.choice([64, 65, 127, 192, 255, rng.randrange(256)]) for _ in range(rng.randrange(7))]}
    elif fn == "table":
        a = {"l": table(rng, 40) if rng.random() < .8 else [rng.randrange(256) for _ in range(rng.randrange(20))]}
    elif fn == "flags":
        a = {"f": flag(rng)}
    elif fn in ("unpack", "labels", "labelsmap"):
        a = {"l": code_bytes(rng), "es": [ent() for _ in range(rng.choice([0, 1, 2]))]}
    elif fn == "getlabel":
        a = {"res": resolver(rng, w, anycode(rng), code_bytes(rng)), "off": rng.choice([0, 1, 2, 4, 6, 8, 10, -10, rng.randrange(50)])}
    elif fn == "starts":
        a = {"lines": lines(rng, rng.randrange(30))}
    elif fn == "linew":
        a = {"l": rng.choice([None, [rng.choice([None, 0, 1, -1, 50, 999, 1000, 12345, -20000]) for _ in range(rng.randrange(5))]])}
    elif fn == "posw":
        a = {"l": posns(rng, rng.randrange(12))}
    elif fn in ("line", "instr", "str", "fields"):
        a = {"fmt": fmt(rng), "i": instr(rng), "cur": rng.random() < .3}
    elif fn == "ptable":
        a = {"es": labent()}
    elif fn in ("gen", "disbytes"):
        c = fake(rng, 0)
        n = rng.choice([[], list(c.co_code), list(c.co_code)])
        code = list(c._co_code_adaptive)
        a = {"g": {"code": code, "starts": rng.choice([None, *[list(map(list, dict(dis.findlinestarts(c)).items()))] * 3]), "off": rng.choice([0, 0, 5, -3]), "poss": rng.choice([[], c.ps]), "orig": n, "res": resolver(rng, w, c, n or code) if rng.random() < .85 else None},
             "lasti": rng.choice([-1, 0, 2, 4, 6]), "es": labent(), "fmt": fmt(rng) if rng.random() < .9 else None}
    elif fn == "tryc":
        h["x"] = rng.choice(SRC)
        a = {"x": w.ref(h["x"]), "name": "q"}
        w.compiled(h["x"], ["q"])
    elif fn == "main":
        s = rng.choice(SRC).encode()
        r, f = [], rng.choice([None, "-", "f.py", "g.py"])
        av = [rng.choice(["-C", "-O", "-P", "-S", "--show-caches", "--spec", "--show-pos", "-CO", "-OSP"]) for _ in range(rng.randrange(3))] + [f] * (f is not None)
        if rng.random() < .15:
            av.append(rng.choice(["-h", "-x", "z", "--show", "--help"]))
        rng.shuffle(av)
        h["src"], h["read"] = s, rng.random() < .1
        for n, k in (("<stdin>", None), ("f.py", "f.py")):
            w.compiled(s, [n])
            r.append([k, {"err": ["OSError", "noread"]} if h["read"] else w.ref(s)])
        last()
        a.update(argv=av, files=r)
    elif fn in ("distb", "fromtb"):
        last()
        h["tb"] = tb(rng) if fn == "fromtb" or rng.random() < .5 else None
        a.update(tb=h["tb"] and [[w.ref(c), i] for c, i in h["tb"]], opts=opts(), caches=rng.random() < .5, adaptive=rng.random() < .5, cls=rng.choice(["Bytecode", "Sub", "Sub2"]))
    else:
        x = anyobj(rng) if fn in ("getcode", "info", "show", "dis", "bytecode", "getinstrs") else rng.choice(SRC) if fn == "disstr" else anycode(rng)
        h["x"] = x
        last()
        a.update(x=w.ref(x), adaptive=rng.random() < .5, opts=opts(), depth=rng.choice([None, None, 0, 1, 2, -1]), lasti=rng.choice([-1, 0, 2, 4, 6, 20]), first=rng.choice([None, None, 1, 100, 123456, -5]), cur=rng.choice([None, -1, 0, 4]))
        if type(x) is str:
            w.compiled(x, ["<dis>", "<disassembly>"])
    if len(w.objs) > 60 or sum(len(o["code"]["code"]) for o in w.objs if o["code"]) > 1500:
        return None
    c = {"mod": "corelibs", "fn": "dis." + fn, "objs": w.objs, "comp": w.comp, "a": a, "k": len(HID)}
    HID[c["k"]] = (w, h)
    return c


def enc(w, op, v):
    d = dis._deoptop(op)
    if v is dis.UNKNOWN:
        return ["U"]
    if d == 81:
        return ["c", w.ref(v)] if id(v) in w.ids else ["?", repr(v)]
    if d == 80:
        return ["k", next(i for i, x in enumerate(dis._common_constants) if x is v)]
    if v is None:
        return None
    if d == 56:
        return ["v", [None, str, repr, ascii].index(v)]
    if type(v) is tuple:
        return ["p", *(enc(w, 61, x) for x in v)]
    return ["i", v] if type(v) is int else v


def ins(w, i):
    v = enc(w, i.opcode, i.argval) if i.arg is not None else i.argval
    return [i.opname, i.opcode, i.arg, v, i.argrepr, i.offset, i.start_offset, i.starts_line, i.line_number, i.label, None if i.positions is None else list(i.positions), None if i.cache_info is None else [[n, s, list(d)] for n, s, d in i.cache_info]]


def bare(w, i):
    """An instruction without a resolver: the value is the argument itself."""
    r = ins(w, i._replace(argval=None, arg=None))
    return [*r[:2], i.arg, i.argval if i.argval is None else ["i", i.argval], *r[4:]]


def items(g, f):
    r = []
    try:
        for x in g:
            r.append(f(x))
    except Exception as e:
        return [r, [type(e).__name__, str(e)]]
    return [r, None]


def text(f):
    o = io.StringIO()
    try:
        f(o)
    except Exception as e:
        return [o.getvalue(), [type(e).__name__, str(e)]]
    return [o.getvalue(), None]


def mkinstr(i, cls=None):
    return dis.Instruction(i["opname"], i["opcode"], i["arg"], None, i["argrepr"], i["offset"], i["start"], i["starts"], i["line"], i["label"], i["positions"] and dis.Positions(*i["positions"]), i["cache"] and [(n, s, bytes(d)) for n, s, d in i["cache"]] if i["cache"] != [] else [])


def mkfmt(f, o):
    r = dis.Formatter(o, f["lineW"], f["offW"], f["labW"], 7, f["caches"], show_positions=f["positions"])
    assert vars(r) == {"file": o, "lineno_width": f["lineW"], "offset_width": f["offW"], "label_width": f["labW"], "show_caches": f["caches"], "show_positions": f["positions"]}
    return r


def mkres(w, r):
    if r is None:
        return None
    names = None if r["names"] is None else tuple(r["names"])
    c = FakeCode()
    c.locs = r["vars"]
    lab = dict(map(tuple, r["labels"]))
    q = dis.ArgResolver(None if r["consts"] is None else tuple(w.keep[i] for i in r["consts"]), names, None if r["vars"] is None else c._varname_from_oparg, lab)
    assert q.names is names and q.labels_map == lab and dis.ArgResolver().labels_map == {} and q.get_label_for_offset(10 ** 9) is None and all(q.get_label_for_offset(k) == v for k, v in lab.items())
    return q


def entry(e):
    r = dis._ExceptionTableEntry(*e)
    return r


def labeled(l):
    r = []
    for (s, t, g), e in l:
        x = entry(e)
        x.start_label, x.end_label, x.target_label = s, t, g
        r.append(x)
    return r


def mktb(l):
    r = None
    for c, i in reversed(l):
        r = types.SimpleNamespace(tb_frame=types.SimpleNamespace(f_code=c), tb_lasti=i, tb_next=r)
    return r


GOT = []


class Sub(dis.Bytecode):
    pass


class Sub2(Sub):
    def __init__(self, *a, **k):
        GOT.append((a, k))
        super().__init__(*a, **k)


def bytecode(w, b):
    P = common.py_result
    ex = [list(e) for e in b.exception_entries]
    r = [w.ref(b.codeobj), b.first_line, b._line_offset, [list(p) for p in b._linestarts.items()], w.ref(b._original_object), b.current_offset, ex, [b.show_caches, b.adaptive, b.show_offsets, b.show_positions]]
    return r + [P(lambda: items(iter(b), lambda i: ins(w, i))), P(lambda: repr(b)), P(b.info), P(b.dis)]


def runmain(a, h):
    def open_(p, m):
        assert m == "rb"
        return Src(h) if p == "f.py" else (_ for _ in ()).throw(OSError("nofile"))
    dis.open = open_
    out, er, old = io.StringIO(), io.StringIO(), sys.stdin
    sys.stdin = types.SimpleNamespace(buffer=Src(h))
    e = None
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(er):
            dis.main(a["argv"])
    except SystemExit as x:
        return ["help"] if x.code == 0 else ["usage", er.getvalue().split("error: ", 1)[1][:-1]]
    except Exception as x:
        e = [type(x).__name__, str(x)]
    finally:
        sys.stdin = old
    return [out.getvalue(), e]


class Src:
    def __init__(self, h):
        self.h = h

    def read(self):
        if self.h["read"]:
            raise OSError("noread")
        return self.h["src"]

    def __enter__(self):
        return self

    def __exit__(self, *a):
        pass


def run(c):
    (w, h), a, fn = HID[c["k"]], c["a"], c["fn"][4:]
    P = common.py_result
    x = h.get("x")
    for k, s in (("lastexc", "last_exc"), ("lasttb", "last_traceback")):
        if hasattr(sys, s):
            delattr(sys, s)
        if a.get(k) is not None:
            t = mktb(h[k]) if h[k] else None
            setattr(sys, s, types.SimpleNamespace(__traceback__=t) if s == "last_exc" else t)
    o = dict(zip(("show_caches", "adaptive", "show_offsets", "show_positions"), a.get("opts", [])))
    F = types.SimpleNamespace
    T = lambda f: {"ok": text(f)}
    if fn == "deopt":
        return P(lambda: dis._deoptop(a["op"]))
    if fn == "cachesize":
        return P(lambda: dis._get_cache_size(a["name"]))
    if fn == "back":
        return P(lambda: dis._is_backward_jump(a["op"]))
    if fn == "target":
        return P(lambda: dis._get_jump_target(a["op"], a["arg"], a["off"]))
    if fn == "offsetfrom":
        return P(lambda: dis.ArgResolver().offset_from_jump_arg(a["op"], a["arg"], a["off"]))
    if fn == "varint":
        def f():
            i = iter(bytes(a["l"]))
            try:
                return [dis._parse_varint(i), list(i)]
            except StopIteration:
                return None
        return P(f)
    if fn == "table":
        return P(lambda: [list(e) for e in dis._parse_exception_table(F(co_exceptiontable=bytes(a["l"])))])
    if fn == "flags":
        return P(lambda: dis.pretty_flags(a["f"]))
    if fn in ("constvalue", "constinfo"):
        cs = a["consts"] and tuple(w.keep[i] for i in a["consts"])
        k = {81: 81, 80: 80}.get(a["op"], 93)
        if fn == "constvalue":
            return P(lambda: enc(w, k, dis._get_const_value(a["op"], a["arg"], cs)))
        return P(lambda: (lambda v, r: [enc(w, k, v), r])(*dis._get_const_info(a["op"], a["arg"], cs)))
    if fn == "nameinfo":
        g = a["names"] and tuple(a["names"]).__getitem__
        return P(lambda: (lambda v, r: [enc(w, 61, v), r])(*dis._get_name_info(a["arg"], g)))
    if fn == "arg":
        r = mkres(w, a["res"])
        return P(lambda: (lambda v, r: [enc(w, a["op"], v) if a["arg"] is not None else v, r])(*r.get_argval_argrepr(a["op"], a["arg"], a["off"])))
    if fn == "unpack":
        return {"ok": items(dis._unpack_opargs(bytes(a["l"])), list)}
    if fn == "labels":
        return P(lambda: dis.findlabels(bytes(a["l"])))
    if fn == "starts":
        return P(lambda: [list(p) for p in dis.findlinestarts(F(co_lines=lambda: a["lines"]))])
    if fn == "labelsmap":
        es = [entry(e) for e in a["es"]]
        return P(lambda: (lambda m: [[list(p) for p in m.items()], [[[e.start_label, e.end_label, e.target_label], list(e)] for e in es]])(dis._make_labels_map(bytes(a["l"]), es)))
    if fn == "getlabel":
        return P(lambda: mkres(w, a["res"]).get_label_for_offset(a["off"]))
    if fn == "linew":
        return P(lambda: dis._get_lineno_width(None if a["l"] is None else dict(enumerate(a["l"]))))
    if fn == "posw":
        return P(lambda: dis._get_positions_width(F(co_positions=lambda: a["l"])))
    if fn == "line":
        return T(lambda f: mkfmt(a["fmt"], f).print_instruction_line(mkinstr(a["i"]), a["cur"]))
    if fn == "instr":
        return T(lambda f: mkfmt(a["fmt"], f).print_instruction(mkinstr(a["i"]), a["cur"]))
    if fn == "str":
        return P(lambda: str(mkinstr(a["i"])))
    if fn == "fields":
        i = mkinstr(a["i"])
        t = lambda f: P(f)
        mk = t(lambda: bare(w, dis.Instruction.make(i.opname, *i[2:])))
        if "exc" in mk:
            mk["msg"] = "~"
        return {"ok": [mk, i.oparg, t(lambda: i.baseopcode), t(lambda: i.baseopname), i.cache_offset, t(lambda: i.end_offset), t(lambda: i.jump_target), i.is_jump_target]}
    if fn == "ptable":
        return T(lambda f: dis.Formatter(f).print_exception_table(labeled(a["es"])))
    if fn in ("gen", "disbytes"):
        g = a["g"]
        k = dict(linestarts=g["starts"] if g["starts"] is None else {p: q for p, q in g["starts"]}, line_offset=g["off"], co_positions=iter(g["poss"]) if g["poss"] else None, original_code=bytes(g["orig"]) or None, arg_resolver=mkres(w, g["res"]))
        if fn == "gen":
            return {"ok": items(dis._get_instructions_bytes(bytes(g["code"]), **k), lambda i: ins(w, i) if g["res"] else bare(w, i))}
        return T(lambda f: dis._disassemble_bytes(bytes(g["code"]), a["lasti"], exception_entries=labeled(a["es"]), formatter=a["fmt"] and mkfmt(a["fmt"], f), **k))
    if fn == "tryc":
        return P(lambda: w.ref(dis._try_compile(x, a["name"])))
    if fn == "getcode":
        return P(lambda: w.ref(dis._get_code_object(x)))
    if fn == "info":
        return P(lambda: dis.code_info(x))
    if fn == "finfo":
        return P(lambda: dis._format_code_info(x))
    if fn == "show":
        return T(lambda f: dis.show_code(x, file=f))
    if fn == "array":
        return P(lambda: list(dis._get_code_array(x, a["adaptive"])))
    if fn == "getinstrs":
        return P(lambda: items(dis.get_instructions(x, first_line=a["first"], adaptive=a["adaptive"], show_caches=a["opts"][0]), lambda i: ins(w, i)))
    if fn == "disassemble":
        return T(lambda f: dis.disassemble(x, a["lasti"], file=f, **o))
    if fn == "rec":
        return T(lambda f: dis._disassemble_recursive(x, file=f, depth=a["depth"], **o))
    if fn == "disstr":
        return T(lambda f: dis._disassemble_str(x, file=f, depth=a["depth"], **o))
    if fn == "distb":
        return T(lambda f: dis.distb(h["tb"] and mktb(h["tb"]), file=f, **o))
    if fn == "dis":
        return T(lambda f: dis.dis(x, file=f, depth=a["depth"], **o))
    if fn == "stores":
        return {"ok": items(dis._find_store_names(x), lambda n: n)}
    if fn == "imports":
        ids = lambda v: ["U"] if v is dis.UNKNOWN else v
        return {"ok": items(dis._find_imports(x), lambda t: list(t))}
    if fn == "bytecode":
        return P(lambda: bytecode(w, dis.Bytecode(x, first_line=a["first"], current_offset=a["cur"], **o)))
    if fn == "fromtb":
        c = {"Bytecode": dis.Bytecode, "Sub": Sub, "Sub2": Sub2}[a["cls"]]

        def f():
            GOT.clear()
            b = c.from_traceback(mktb(h["tb"]), show_caches=a["caches"], adaptive=a["adaptive"])
            assert type(b) is c
            if c is Sub2:
                assert GOT == [((h["tb"][-1][0],), {"current_offset": h["tb"][-1][1], "show_caches": a["caches"], "adaptive": a["adaptive"]})]
            return bytecode(w, b)
        return P(f)
    if fn == "main":
        return {"ok": runmain(a, h)}


def imports(c, r, lean):
    """The level and the fromlist of the model are named by where they come from: look them up."""
    w = HID[c["k"]][0]
    val = lambda v: v if v is None else dis.UNKNOWN if v[0] == "U" else v[1] if v[0] == "i" else w.keep[v[1]] if v[0] == "c" else dis._common_constants[v[1]]
    if len(r["ok"][0]) == len(lean["ok"][0]) and all(p[0] == q[0] and all(x is y or type(x) is int and x == y for x, y in zip(p[1:], map(val, q[1:]))) for p, q in zip(r["ok"][0], lean["ok"][0])):
        r["ok"][0] = lean["ok"][0]
    return r


if __name__ == "__main__":
    LEAN = []
    real = common.run_lean

    def run_lean(cases):
        LEAN.extend(real(cases))
        return LEAN
    common.run_lean = run_lean
    it = iter(range(10 ** 9))

    def go(c):
        i = next(it)
        r = run(c)
        return imports(c, r, LEAN[i]) if c["fn"] == "dis.imports" and "ok" in LEAN[i] else r
    common.main(gen, go)
