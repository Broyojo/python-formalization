"""Python/modsupport.c, Py_BuildValue() and its relatives: lean/PyLean/CoreLibs/Bvl against the C functions.

ctypes calls Py_BuildValue(), _Py_BuildValue_SizeT() and PyObject_CallFunction() (for _Py_VaBuildStack()) themselves, and Py_VaBuildValue() and _Py_VaBuildValue_SizeT() through corelibs_bvl_shim.c, each with arguments of the C types that the format asks for.
A format is made of all units, tuples, lists and dicts in each other, and separators; some get one character more, less or another one. The test shows the object with all that is in it, the exception, the calls of the converters, and how many references to the objects of the case are new.
A format with which the functions would read on behind its NUL is not called: that needs brackets that do not match, and reads_on() looks for it."""

import ctypes
import importlib.util
import itertools
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path

import common
import corelibs_gta as gta

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_bvl_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_bvl_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_bvl_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
    lib = ctypes.PyDLL(so)
gta.shim, gta.log = shim, shim.log
log, NULL, api, P = shim.log, shim.NULL, ctypes.pythonapi, ctypes.c_void_p
for f in (api.Py_BuildValue, api._Py_BuildValue_SizeT, api.PyObject_CallFunction):
    f.restype = P
api.Py_BuildValue.argtypes = api._Py_BuildValue_SizeT.argtypes = [ctypes.c_char_p]
api.PyObject_CallFunction.argtypes = [ctypes.py_object, ctypes.c_char_p]
lib.bvl_va.restype = ctypes.py_object
lib.bvl_va.argtypes = [ctypes.c_int, ctypes.py_object, ctypes.c_char_p]
CONV = [ctypes.cast(getattr(lib, "bvl_conv%d" % k), P) for k in range(3)]
COUNT = {}


class Complex(ctypes.Structure):
    _fields_ = [("real", ctypes.c_double), ("imag", ctypes.c_double)]


INT = {"b": ctypes.c_int, "B": ctypes.c_int, "h": ctypes.c_int, "i": ctypes.c_int, "c": ctypes.c_int, "C": ctypes.c_int, "p": ctypes.c_int, "H": ctypes.c_uint, "I": ctypes.c_uint, "n": ctypes.c_ssize_t, "l": ctypes.c_long, "k": ctypes.c_ulong, "L": ctypes.c_longlong, "K": ctypes.c_ulonglong, "#": ctypes.c_ssize_t, "&": P}


def show(o, vals):
    k = next((k for k, v in enumerate(vals) if k > 2 and v is o), None)
    if k is not None:
        return "v%d" % k
    t = type(o)
    if o is None:
        return "None"
    if t is bool:
        return "bool true" if o else "bool false"
    if t is int:
        return "int %d" % o
    if t is float:
        return "float %d" % gta.bits(o)
    if t is complex:
        return "complex %d %d" % (gta.bits(o.real), gta.bits(o.imag))
    if t is bytes:
        return "bytes %s" % list(o)
    if t is str:
        return "str %s" % [ord(c) for c in o]
    if t is dict:
        return "{%s}" % " ".join(show(k, vals) + "=" + show(v, vals) for k, v in o.items())
    return ("(%s)" if t is tuple else "[%s]") % " ".join(show(x, vals) for x in o)


def c_args(o, vals):
    l, keep = [], []
    for (kind, *r), u in zip(o["va"], o["letters"]):
        if kind == "int":
            l.append(INT[u](int(r[0])))
        elif kind == "flt":
            l.append(ctypes.c_double(gta.dbl(r[0])))
        elif kind == "cplx":
            keep.append(Complex(gta.dbl(r[0]), gta.dbl(r[1])))
            l.append(ctypes.byref(keep[-1]))
        elif kind == "conv":
            l.append(CONV[r[0]])
        elif r[0] is None:
            l.append(P(None))
        elif kind == "obj":
            l.append(P(id(vals[r[0]])))
        else:
            keep.append(((ctypes.c_ubyte if kind == "str" else ctypes.c_int32) * len(r[0]))(*r[0]))
            l.append(ctypes.cast(keep[-1], P))
    return l, keep


def call(o, vals):
    args, keep = c_args(o, vals)
    f = o["f"].encode()
    given = [0] * len(vals)
    before = [sys.getrefcount(v) for v in vals]
    for a, u in zip(o["va"], o["letters"]):
        if u == "N" and a[1] is not None:
            shim.give(vals[a[1]])
            given[a[1]] += 1
    e = NULL
    if o["op"] in ("va", "vaS"):
        r, e = lib.bvl_va(o["op"] == "vaS", NULL if o["cur"] is None else gta.XS[o["cur"]], f, *args)
    else:
        try:
            if o["op"] == "call":
                p = api.PyObject_CallFunction(lambda *a: a, f, *args)
            else:
                p = (api.Py_BuildValue if o["op"] == "build" else api._Py_BuildValue_SizeT)(f, *args)
            r = NULL if p is None else shim.take(p)
        except Exception as x:
            r, e = NULL, x.with_traceback(None)
    after = [sys.getrefcount(v) for v in vals]
    ok = r is not NULL
    refs = [after[k] - before[k] - given[k] for k in range(3, len(vals))]
    for u in [o["op"]] + sorted(set(o["f"]) - set(" \t,:")):
        c = COUNT.setdefault(u, [0, 0])
        c[0] += 1
        c[1] += ok
    return "%s %s [%s] %s" % (show(r, vals) if ok else "NULL", gta.exc(e), ", ".join(log), refs if ok and "{" not in o["f"] else "-")


def run_python(case):
    vals = [None, True, False] + [object() for _ in range(case["objects"])]
    res = []
    for o in case["ops"]:
        log.clear()
        res.append(call(o, vals))
    log.clear()
    return {"ok": res}


class Past(Exception):
    pass


class Reader:
    """The places that the functions read: a value that fails changes none of them, because the rest is read all the same."""

    def __init__(self, f):
        self.f, self.p = f, 0

    def at(self, p):
        if p > len(self.f):
            raise Past
        return self.f[p : p + 1]

    def count(self, end):
        n = level = 0
        for p in itertools.count(self.p):
            c = self.at(p)
            if level <= 0 and c == end:
                return n
            if c == "":
                return -1
            if c in "([{":
                n, level = n + (level == 0), level + 1
            elif c in ")]}":
                level -= 1
            elif c not in "#&,: \t":
                n += level == 0

    def value(self):
        c = self.at(self.p)
        self.p += 1
        if c in tuple(",: \t"):
            self.value()
        elif c in tuple("([{"):
            end = {"(": ")", "[": "]", "{": "}"}[c]
            self.items(end, self.count(end))
        elif c and (c in "suzUy" and self.at(self.p) == "#" or c in "NSO" and self.at(self.p) == "&"):
            self.p += 1

    def items(self, end, n):
        if n < 0:
            return
        for _ in range(n):
            self.value()
        p = self.p
        while (c := self.at(p)) != end:
            if c not in tuple(",: \t"):
                return
            p += 1
        self.p = p + (end != "")


def reads_on(f):
    """Whether the functions read behind the NUL of the format"""
    r = Reader(f)
    try:
        n = r.count("")
        if n == 1:
            r.value()
        elif n > 1:
            r.items("", n)
    except Past:
        return True
    return False


UNITS = "bBhiHInlkLKufdDcCpszUyNSO"
TEXTS = [b"", b"a", b"abc", b"a\0b", "é€".encode(), "\U0001f600".encode(), b"\0"]
BAD = [b"\xff", b"a\xc3", b"\xed\xa0\x80", b"ok\0\xfe"]


def fmt(rng, depth, wrong):
    def item(d):
        w = rng.random()
        if d > 0 and w < 0.35:
            k = rng.choice("([{")
            n = rng.choice([0, 1, 2, 2, 3])
            if k == "{" and rng.random() > wrong:
                n = 2 * rng.choice([0, 1, 1, 2])
                l = [item(0) if i % 2 == 0 and rng.random() < 0.9 else item(d - 1) for i in range(n)]
            else:
                l = [item(d - 1) for _ in range(n)]
            return k + join(l) + {"(": ")", "[": "]", "{": "}"}[k]
        u = rng.choice(UNITS)
        if u in "suzUy" and rng.random() < 0.4:
            u += "#"
        elif u in "NSO" and rng.random() < 0.3:
            u += "&"
        return u

    def join(l):
        sep = lambda: rng.choice(["", "", "", "", ",", " ", ":", "\t", ", "])
        return sep() + "".join(x + sep() for x in l)

    f = join([item(depth) for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 3, 4, 6, 7]))])
    if rng.random() < wrong:
        k = rng.randrange(len(f) + 1)
        c = rng.choice("()[]{}#&xe1!*|" + UNITS)
        f = rng.choice([f[:k] + c + f[k:], f[:k] + c + f[k + 1 :], f[:k] + f[k + 1 :]])
    return f


def gen_op(rng, objects):
    good = rng.random() < 0.6
    f = fmt(rng, rng.choice([0, 1, 2, 3]), 0 if good else 0.6)
    while reads_on(f):
        f = fmt(rng, 2, 0.6)
    op = rng.choice(["build", "buildS", "va", "vaS", "call"])
    cur = rng.randrange(3) if op in ("va", "vaS") and rng.random() < 0.2 else None
    p = 0 if good else 0.12
    va, letters = [], ""
    i = 0
    while i < len(f):
        u, c = f[i], None
        i += 1
        nx = f[i : i + 1]
        if u in "suzUy":
            if rng.random() < 0.1:
                t = None
            elif u == "u":
                t = [rng.choice([97, 98, 0xE9, 0x20AC, 0x1F600, 0xDC80, 0x10FFFF, 0]) for _ in range(rng.choice([0, 1, 2, 4]))] + [0]
            else:
                t = list(rng.choice(BAD if rng.random() < p else TEXTS)) + [0]
            va.append(["wide" if u == "u" else "str", t])
            letters += u
            if nx == "#":
                i += 1
                va.append(["int", str(rng.choice([-1, -5, -(2**63)]) if rng.random() < 0.2 else rng.randrange(len(t or [0]) + 1))])
                letters += "#"
        elif u in "NSO":
            if nx == "&":
                i += 1
                va += [["conv", 0 if rng.random() >= p else rng.choice([1, 2])], ["int", str(rng.choice([0, 1, -1, 7, 2**63 - 1, -(2**63)]))]]
                letters += "&&"
            else:
                va.append(["obj", None if rng.random() < p else rng.randrange(objects + 3)])
                letters += u
        elif u in "fd":
            va.append(["flt", rng.choice(gta.FLOATS)])
            letters += u
        elif u == "D":
            va.append(["cplx", rng.choice(gta.FLOATS), rng.choice(gta.FLOATS)])
            letters += u
        elif u == "C":
            va.append(["int", str(rng.choice([-1, 0x110000, 2**31 - 1, -(2**31)]) if rng.random() < p else rng.choice([0, 97, 0xE9, 0x20AC, 0xD800, 0x10FFFF]))])
            letters += u
        elif u in INT and u not in "#&":
            w = rng.random()
            va.append(["int", str(rng.choice([0, 1, -1, 5]) if w < 0.4 else rng.choice([x for x in gta.EDGES if abs(x) <= 2**65]))])
            letters += u
    return {"op": op, "f": f, "va": va, "letters": letters, "cur": cur}


def gen_case(rng):
    n = rng.randrange(1, 4)
    return {"mod": "corelibs", "fn": "bvl.run", "objects": n, "ops": [gen_op(rng, n) for _ in range(rng.choice([1, 2, 3]))]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
