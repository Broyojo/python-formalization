"""Python/getargs.c, counts and the parsing of arguments by a format: lean/PyLean/CoreLibs/Gta against the C functions, called through corelibs_gta_shim.c.

A case has a table of objects (ints at the ends of the C types, bools, floats, strs with NUL, surrogates and characters of each width, bytes, bytearrays, tuples, lists, dicts, subclasses, objects whose special
methods log their call and answer, raise or give a wrong type), and calls. A format is made of all units, tuples in it, '|', ':' and ';'; some get one more character at any place. Each argument behind the
format is a pointer of the type that its unit asks for; the shim reads it by this type.
After each call the test shows the answer, every target, the exception that is set, and what was called, in order. A format that ends the process is run in a child process."""

import ctypes
import importlib.util
import os
import re
import signal
import struct
import subprocess
import sys
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_gta_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_gta_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_gta_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

COUNT = {}
PRCTL = ctypes.CDLL(None).prctl
log = shim.log


class X(Exception):
    pass


XS = [X(k) for k in range(3)]
TYPES = {"object": object, "int": int, "str": str, "tuple": tuple, "bool": bool, "bytes": bytes}


def dbl(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def make_obj(k, name, m, vals):
    ns = {"__module__": "m"}

    def answer(what, a):
        log.append("%s %d" % (what, k))
        if a[0] == "exc":
            raise XS[a[1]]
        return vals[a[1]]

    for n in ("index", "float", "complex", "bool", "len"):
        if m.get(n):
            ns["__%s__" % n] = lambda self, n=n: answer(n, m[n])
    if m.get("items"):
        l, e = m["items"]

        def __getitem__(self, i):
            log.append("getitem %d %d" % (k, i))
            if i < len(l):
                return vals[l[i]]
            raise IndexError if e is None else XS[e]

        ns["__getitem__"] = __getitem__
    if m.get("buffer"):
        ns["__buffer__"] = lambda self, flags: memoryview(answer("buffer", m["buffer"]))

        def __release_buffer__(self, view):
            log.append("release %d" % k)
            view.release()

        ns["__release_buffer__"] = __release_buffer__
    return type(name, (), ns)()


def make(k, v, names, vals):
    sub = lambda c, base: base if c is None else type(names[c], (base,), {"__module__": "m"})
    kind = v[0]
    if kind == "none":
        return None
    if kind == "int":
        return int(v[1])
    if kind == "bool":
        return v[1]
    if kind == "isub":
        return sub(v[1], int)(int(v[2]))
    if kind == "float":
        return dbl(v[1])
    if kind == "cplx":
        return complex(dbl(v[1]), dbl(v[2]))
    if kind == "str":
        return sub(v[1], str)("".join(map(chr, v[2])))
    if kind == "bytes":
        return sub(v[1], bytes)(bytes(v[2]))
    if kind == "ba":
        return bytearray(v[1])
    if kind == "tup":
        return sub(v[1], tuple)([vals[i] for i in v[2]])
    if kind == "list":
        return [vals[i] for i in v[1]]
    if kind == "dict":
        return sub(v[1], dict)([(vals[a], vals[b]) for a, b in v[2]])
    if kind == "typ":
        return TYPES[v[1]]
    if kind == "cls":
        return next(type(vals[i]) for i, w in v[2])
    return make_obj(k, names[v[1]], v[2], vals)


def oid(o, vals):
    if o is shim.NULL:
        return "NULL"
    return next(("v%d" % i for i, v in enumerate(vals) if v is o), "?")


def out(x, vals):
    if type(x) is str:
        return x
    if x[0] == "obj":
        return oid(x[1], vals)
    if x[0] == "buf":
        return "buffer %s %s %s" % (oid(x[1], vals), "NULL" if x[2] is shim.NULL else list(x[2]), "true" if x[3] else "false")
    return "%s %s" % (x[0], list(x[1]))


def exc(e):
    if e is shim.NULL:
        return "-"
    if type(e) is X:
        return "x%d" % e.args[0]
    return "%s: %s" % (type(e).__name__, e.args[0] if type(e) is KeyError else e)


def va_specs(o, vals):
    l = []
    for (kind, *r), letter in zip(o["va"], o["letters"]):
        if kind == "adr" and r[0] == 0:
            l.append(("null", None, None))
        elif kind == "adr":
            l.append(("adr", None, letter))
        elif kind == "len":
            l.append(("len", int(r[1]), letter))
        elif kind in ("room", "nul"):
            l.append((kind, None, letter))
        elif kind == "typ":
            l.append(("typ", vals[r[0]], None))
        else:
            l.append((kind, r[0], None))
    return l


def balanced(f):
    level = 0
    for c in f:
        if c in ":;":
            break
        level += {"(": 1, ")": -1}.get(c, 0)
        if level < 0 or level >= 30:
            return False
    return level == 0


def call(o, vals):
    a = shim.NULL if o.get("args") is None else vals[o["args"]]
    if "f" in o:
        r = shim.run(o["op"], a, o["f"].encode(), va_specs(o, vals), shim.NULL if o.get("cur") is None else XS[o["cur"]])
    else:
        n = lambda k: int(o.get(k, 0))
        r = shim.small(o["op"], a, o.get("name"), n("n"), n("min"), n("max"), o.get("display", ""), o.get("expected", ""), va_specs(o, vals))
    return "%d [%s] %s [%s]" % (r[0], ", ".join(out(x, vals) for x in r[1]), exc(r[2]), ", ".join(r[3]))


def in_child(o, vals):
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        PRCTL(4, 0)  # PR_SET_DUMPABLE: no core dump
        os.dup2(w, 2)
        os.write(2, b"OK" + call(o, vals).encode() + b"\n")
        os._exit(0)
    os.close(w)
    with open(r, "rb") as h:
        t = h.read().decode()
    st = os.waitpid(pid, 0)[1]
    if t.startswith("OK"):
        return t[2:-1]
    assert os.WTERMSIG(st) == signal.SIGABRT
    return "fatal %s [%s] %s []" % (re.match("Fatal Python error: vgetargs1_impl: (.*)\n", t)[1], ", ".join("-" if s[0] == "adr" else "NULL" if s[0] == "nul" else "room []" if s[0] == "room" else "Py_ssize_t %d" % s[1] for s in va_specs(o, vals) if s[2]), "-" if o["cur"] is None else "x%d" % o["cur"])


def warned(m):
    log.append("%s: %s" % (m.category.__name__, m.message))


def run_python(case):
    names = case["names"]
    vals = []
    # The byte in the targets before a call is none that a call of this case can write.
    used = {int(v[-1]) & 255 for v in case["vals"] if v[0] in ("int", "isub")} | {b for v in case["vals"] if v[0] in ("bytes", "ba") for b in v[-1]} | {0, 1, 90, 255}
    shim.fill(next(b for b in range(165, 0, -1) if b not in used))
    for k, v in enumerate(case["vals"]):
        vals.append(make(k, v, names, vals) if v[0] != "cls" else type(vals[v[2]]))
    res = []
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["error"] else "always")
        old = warnings._showwarnmsg
        warnings._showwarnmsg = warned
        try:
            for o in case["ops"]:
                log.clear()
                bad = "f" in o and not balanced(o["f"])
                t = in_child(o, vals) if bad else call(o, vals)
                res.append(t)
                keys = [o["op"]]
                if "f" in o:
                    keys += sorted({"unit " + u for u in re.findall(r"e[st]#?|[szyw]\*|[szy]#|O[!&]|[A-Za-z]|\(", re.split("[:;]", o["f"])[0])})
                for u in keys:
                    c = COUNT.setdefault(u, [0, 0])
                    c[0] += 1
                    c[1] += t[0] == "1"
            log.clear()
            return {"ok": res}
        finally:
            warnings._showwarnmsg = old


EDGES = sorted({s * (2**k + d) for k in (0, 7, 8, 15, 16, 31, 32, 63, 64) for d in (-1, 0, 1) for s in (1, -1)} | {2**100, -(2**100), 10**400, 77})
FLOATS = [0, 1 << 63, bits(1.0), bits(-1.0), bits(2.5), bits(1e300), bits(-1e39), bits(3.4028235677973366e38), bits(3.4028235677973362e38), bits(1e-45), bits(5e-324), bits(0.1), bits(float("inf")), bits(float("-inf")), bits(float("nan"))]
CHARS = [97, 98, 122, 0, 0xE9, 0x20AC, 0x1F600, 0xDC80]
SMALL = "bhilLnfdDcCpszySYUO"
MASKS = "BHIkK"


class Gen:
    def __init__(self, rng, plain):
        self.rng, self.plain = rng, plain
        self.vals = [["none"]]
        self.names = []
        self.hints = []

    def add(self, v):
        if v in self.vals and v[0] in ("none", "int", "bool", "str", "bytes", "typ", "float", "tup", "cplx"):
            return self.vals.index(v)
        self.vals.append(v)
        return len(self.vals) - 1

    def name(self):
        k = len(self.names)
        self.names.append(self.rng.choice(["X%d", "X%d", "X%d", "é%d", "L%d" + "a" * self.rng.choice([44, 47, 48, 60, 97, 98, 197, 198, 250]), "é%d" + "é" * self.rng.choice([22, 23, 24, 30, 48, 49, 97, 98, 120]), "%d" + "€" * self.rng.choice([16, 17, 33, 66])]) % k)
        return k

    def sub(self, p=0.1):
        return self.name() if self.rng.random() < p else None

    def num(self, unit=None):
        rng = self.rng
        lim = {"b": 8, "B": 8, "h": 15, "H": 16, "i": 31, "I": 32}.get(unit, 63)
        w = rng.random()
        i = rng.choice(EDGES) if w < 0.35 else rng.randrange(0, 2**lim) if w < 0.8 or unit in ("b",) else -rng.randrange(1, 2 ** min(lim, 63))
        w = rng.random()
        if w < 0.06:
            return self.add(["bool", rng.random() < 0.5])
        if w < 0.12:
            return self.add(["isub", self.name(), str(i)])
        return self.add(["int", str(i)])

    def text(self, n=None):
        rng = self.rng
        n = rng.choice([0, 1, 1, 2, 3, 5]) if n is None else n
        c = [97, 98, 122, 0xE9, 0x20AC] if rng.random() < 0.7 else CHARS
        return self.add(["str", self.sub(), [rng.choice(c) for _ in range(n)]])

    def data(self, n=None, ba=0.3):
        rng = self.rng
        n = rng.choice([0, 1, 1, 2, 3, 5]) if n is None else n
        c = [97, 98, 122, 200] if rng.random() < 0.75 else [97, 0, 255]
        b = [rng.choice(c) for _ in range(n)]
        return self.add(["ba", b]) if rng.random() < ba else self.add(["bytes", self.sub(), b])

    def flt(self):
        return self.add(["float", self.rng.choice(FLOATS)])

    def act(self, good, p=0.7):
        w = self.rng.random()
        if w < p:
            return ["val", good()]
        if w < p + 0.15:
            return ["exc", self.rng.randrange(3)]
        return ["val", self.rng.choice([lambda: 0, self.text, self.num, self.flt])()]

    def obj(self, *kinds):
        m = {}
        for k in kinds:
            if k == "index":
                m[k] = self.act(self.num)
            elif k == "float":
                m[k] = self.act(self.flt)
            elif k == "complex":
                m[k] = self.act(lambda: self.add(["cplx", self.rng.choice(FLOATS), self.rng.choice(FLOATS)]))
            elif k == "bool":
                m[k] = self.act(lambda: self.add(["bool", self.rng.random() < 0.5]))
            elif k == "buffer":
                m[k] = ["exc", self.rng.randrange(3)] if self.rng.random() < 0.2 else ["val", self.data()]
        return self.add(["obj", self.name(), m])

    def seq(self, l, n):
        rng = self.rng
        w = rng.random()
        if self.plain or w < 0.6:
            return self.add(["tup", self.sub(), l])
        if w < 0.8:
            return self.add(["list", l])
        ln = rng.choice([n, n, n, n, len(l), n + 1, -1])
        m = {"items": [l, rng.randrange(3) if rng.random() < 0.15 else None], "len": ["exc", 1] if rng.random() < 0.15 else ["val", self.add(["int", str(ln)])]}
        if rng.random() < 0.05:
            del m["len"]
        return self.add(["obj", self.name(), m])

    def any(self):
        rng = self.rng
        l = [lambda: 0, self.num, self.text, self.data, self.flt, lambda: self.add(["tup", None, []])]
        if not self.plain:
            l += [lambda: self.obj(), lambda: self.obj(rng.choice(["index", "float", "complex", "bool", "buffer"])), lambda: self.add(["list", []]), lambda: self.add(["dict", None, []]), lambda: self.add(["typ", "int"])]
        return rng.choice(l)()

    def good(self, u):
        """An object that fits the unit, most of the time"""
        rng = self.rng
        o = None if self.plain else rng.random()
        special = o is not None and o < 0.2
        if u == "O!":
            o = self.any()
            self.hints.append(o)
            return o
        if rng.random() < 0.12:
            return self.any()
        if u in list("bBhHiIlkLKn"):
            return self.obj("index") if special else self.num(u)
        if u in ("f", "d"):
            return self.obj(*rng.choice([["float"], ["index"], ["float", "index"]])) if special else self.flt() if rng.random() < 0.6 else self.num()
        if u == "D":
            return self.obj(*rng.choice([["complex"], ["float"], ["complex", "float"]])) if special else rng.choice([self.flt, self.num, lambda: self.add(["cplx", rng.choice(FLOATS), rng.choice(FLOATS)])])()
        if u == "p":
            return self.obj("bool") if special else self.any()
        if u == "c":
            return self.data(1 if rng.random() < 0.85 else None)
        if u == "C":
            return self.text(1 if rng.random() < 0.85 else None)
        if u in ("s", "z", "s#", "z#", "s*", "z*"):
            if u[0] == "z" and rng.random() < 0.3:
                return 0
            return self.data() if u[1:] and rng.random() < 0.3 else self.obj("buffer") if u[1:] == "*" and special else self.text()
        if u in ("y", "y#", "y*", "w*"):
            return self.obj("buffer") if special else self.data(ba=0.8 if u == "w*" else 0.2 if u != "y*" else 0.5)
        if u in ("es", "es#", "et", "et#"):
            return self.data() if u[1] == "t" and rng.random() < 0.4 else self.text()
        if u == "S":
            return self.data(ba=0)
        if u == "Y":
            return self.data(ba=1)
        if u == "U":
            return self.text()
        return self.any()

    def unit(self, depth=0):
        rng = self.rng
        if depth < 3 and rng.random() < 0.12:
            return [self.unit(depth + 1) for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))]
        l = list(SMALL) + ["s*", "z*", "y*", "w*", "s#", "z#", "y#", "es", "es#", "et", "et#", "O!", "O&", "O&"]
        if not self.plain:
            l += list(MASKS)
        return rng.choice(l)

    def arg(self, u):
        if type(u) is str:
            return self.good(u)
        n = len(u)
        l = [self.arg(x) for x in u]
        w = self.rng.random()
        if w < 0.07:
            return self.any()
        if w < 0.15:
            l = l[:-1] if self.rng.random() < 0.5 else l + [0]
        return self.seq(l, n)

    def va(self, f):
        """The arguments behind the format, as the C functions read them"""
        rng, va, letters, hints = self.rng, [], [], iter(self.hints)
        f = re.split("[:;]", f)[0]

        def put(v, letter=None):
            va.append(v)
            letters.append(letter)

        adr = lambda letter: put(["adr", len(va) + 1], letter)
        i = 0
        while i < len(f):
            c, n = f[i], f[i + 1 : i + 2]
            i += 1
            if c == "e":
                put(["enc", rng.choice([None, "utf-8", "latin-1", "ascii"] + ([] if self.plain else ["nosuch"]))])
                if not n or n not in "st":
                    continue
                i += 1
                size = f[i : i + 1] == "#"
                w = rng.random()
                if w < 0.03:
                    put(["adr", 0])
                else:
                    put(["room", len(va) + 1, None] if w < 0.5 and size else ["nul", len(va) + 1], "E")
                if size:
                    i += 1
                    if rng.random() < 0.03:
                        put(["adr", 0])
                    else:
                        put(["len", len(va) + 1, str(rng.choice([0, 1, 2, 3, 4, 6, 8, 20, 300]))], "nn")
            elif c in "szy":
                if n == "*":
                    adr("v")
                    i += 1
                elif n == "#":
                    adr("s")
                    adr("nn")
                    i += 1
                else:
                    adr("s")
            elif c == "w":
                adr("v")
                i += n == "*"
            elif c == "O" and n == "!":
                w = rng.random()
                hint = self.vals[next(hints, 0)][0]
                own = [k for k, v in enumerate(self.vals) if v[0] in ("obj", "isub") or v[0] in ("str", "bytes", "tup") and v[1] is not None]
                if w < 0.3 and own:
                    k = rng.choice(own)
                    put(["typ", self.add(["cls", self.vals[k][1], k])])
                elif w < 0.7:
                    put(["typ", self.add(["typ", {"tup": "tuple"}.get(hint, hint if hint in TYPES else "object")])])
                else:
                    put(["typ", self.add(["typ", rng.choice(["object", "object", "int", "str", "tuple", "bool", "bytes"])])])
                adr("O")
                i += 1
            elif c == "O" and n == "&":
                put(["conv", rng.choice([0, 0, 3, 3, 3, 5, 1, 2] + ([4] if self.plain else []))])
                adr("O")
                i += 1
            elif c in SMALL or c in MASKS:
                adr("O" if c in "SYUO" else c)
        return va, letters


def flat(u):
    return u if type(u) is str else "(" + "".join(map(flat, u)) + ")"


def gen_format(g, rng, compat=False):
    n = 1 if compat and rng.random() < 0.8 else rng.choice([0, 1, 1, 1, 2, 2, 3, 4, 9, 10] if rng.random() < 0.3 else [1, 1, 2, 2, 3])
    units = [g.unit() for _ in range(n)]
    f = [flat(u) for u in units]
    if rng.random() < 0.3 and not (compat and rng.random() < 0.8):
        f.insert(rng.randrange(len(f) + 1), "|")
    f = "".join(f)
    if rng.random() < 0.07:
        i = rng.randrange(len(f) + 1)
        f = f[:i] + rng.choice(" |,-x?#*!$eéi_") + f[i:]
    if rng.random() < 0.01:
        i = rng.randrange(len(f) + 1)
        f = f[:i] + rng.choice(["(", ")", "(" * 30]) + f[i:]
    w = rng.random()
    if w < 0.3:
        f += ":" + rng.choice(["f", "name", "é", "a" * 148 + "éé", "b" * 149 + "é", "c" * 199 + "é", "d" * 230, "", "x:y;z"])
    elif w < 0.42:
        f += ";" + rng.choice(["message", "", "(odd", "é", "m" * 600, "a;b:c"])
    return units, f


def gen_case(rng):
    plain = rng.random() < 0.1
    g = Gen(rng, plain)
    ops = []
    for _ in range(rng.randrange(1, 4)):
        op = rng.choice(["tuple"] * 5 + ["tupleS", "stack", "array", "array", "va", "vaS", "parse", "parse", "parseS", "check", "unpack", "nokw", "nopos", "nokwnames", "validate", "bad"])
        o = {"op": op}
        name = lambda: rng.choice(["f", "name", "é" * 99 + "a", "a" * 199 + "é", "é" * 101, "n" * 260, ""])
        if op in ("parse", "parseS", "tuple", "tupleS", "stack", "array", "va", "vaS"):
            compat = op in ("parse", "parseS")
            g.hints = []
            units, f = gen_format(g, rng, compat)
            l = [g.arg(u) for u in units]
            w = rng.random()
            if w < 0.1:
                l = l[: rng.randrange(len(l) + 1)]
            elif w < 0.15:
                l += [g.any() for _ in range(rng.choice([1, 2]))]
            if compat:
                a = None if rng.random() < 0.05 else l[0] if l else g.any()
            else:
                a = g.add(["tup", g.sub(0.05), l]) if op in ("stack", "array") or rng.random() < 0.98 else g.any()
            va, letters = g.va(f)
            # The freelist has room for 8 clean-ups, or for one for each argument when there are more: a format that needs more than 8 is left out.
            if len(va) > 24 or len(re.findall(r"e[st]|[szyw]\*|O&", f)) > 8:
                return None
            o.update(args=a, f=f, va=va, letters=letters, cur=rng.randrange(3) if plain and rng.random() < 0.6 else None)
        elif op == "check":
            m = rng.choice([0, 1, 1, 2, 3])
            o.update(name=rng.choice([None, name()]), n=str(rng.choice([0, 1, 2, 3, 4, 2**62])), min=str(m), max=str(m + rng.choice([0, 0, 1, 2, 2**62])), va=[], letters=[])
        elif op == "unpack":
            n, m = rng.randrange(5), rng.choice([0, 1, 1, 2, 3])
            k = m + rng.choice([0, 0, 1, 2, 3])
            o.update(name=rng.choice([None, name()]), args=g.add(["tup", g.sub(), [g.any() for _ in range(n)]]) if rng.random() < 0.95 else g.any(), min=str(m), max=str(k), va=[["adr", i + 1] for i in range(k)], letters=["O"] * k)
        elif op in ("nokw", "nopos", "validate"):
            keys = [g.add(["str", None, [97 + i]]) for i in range(rng.choice([0, 0, 1, 2, 3]))]
            if keys and rng.random() < 0.3:
                keys.insert(rng.randrange(len(keys) + 1), g.add(["int", "7"]))
            w = rng.random()
            a = g.add(["tup", g.sub(), keys]) if w < (0.7 if op == "nopos" else 0.1) else g.add(["dict", g.sub(), [[k, 0] for k in keys]]) if w < 0.85 else g.any()
            o.update(name=name(), args=None if op != "validate" and rng.random() < 0.15 else a, va=[], letters=[])
        elif op == "nokwnames":
            o.update(args=rng.choice([None, g.add(["tup", None, [g.add(["str", None, [97 + i]]) for i in range(rng.randrange(3))]])]), va=[], letters=[])
        else:
            o.update(name=name(), display=rng.choice(["argument", "argument 'x'", "é" * 101, "a" * 199 + "é"]), expected=rng.choice(["str", "e" * 49 + "é", "é" * 30, "int or None"]), args=g.any(), va=[], letters=[])
        ops.append(o)
    return {"mod": "corelibs", "fn": "gta.run", "names": g.names, "vals": g.vals, "error": rng.random() < 0.2, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
