"""Python/traceback.c, the traceback object: lean/PyLean/CoreLibs/Tbo against types.TracebackType, tb_next, tb_lineno and dir() of python3, and PyTraceBack_Here(), _PyTraceBack_FromFrame() and _PyTraceback_Add(), called through corelibs_tbo_shim.c.

A case has three frames (a function of several lines, one whose code has instructions without a line, a generator that has not begun), a few tracebacks in chains, exceptions with and without one, and a list of calls: a new traceback, an assignment or a deletion of tb_next with tracebacks (a loop among them), None and other values, dir(), and the three C functions.
After each call the test shows the answer, the exception that is set, class, args, context and traceback of each exception, and the four fields of each traceback, each told apart by identity."""

import importlib.util
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common
import corelibs_exs as X

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_tbo_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_tbo_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_tbo_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

TB = types.TracebackType


def f0(a=1):
    b = [a,
         a + 1]
    for c in b:
        a += c
    return sys._getframe()


def f1(a=1):
    b = a + 1
    return sys._getframe(), b


def f2():
    yield 1


# The first eight code units of f1 have no line.
f1.__code__ = f1.__code__.replace(co_linetable=bytes([0x80 | 15 << 3 | 7]) + f1.__code__.co_linetable)
GEN = f2()
FRAMES = [f0(), f1()[0], GEN.gi_frame]
INFO = [{"first": f.f_code.co_firstlineno, "lines": [list(x) for x in f.f_code.co_lines()], "instr": f.f_lasti // 2} for f in FRAMES]
SIZE = [len(f.f_code.co_code) for f in FRAMES]
COUNT = {}


class S:
    pass


def value(j):
    if j is None or j[0] == "none":
        return None
    if j[0] == "tb":
        return S.tbs[j[1]]
    if j[0] == "f":
        return FRAMES[j[1]]
    if j[0] == "e":
        return S.excs[j[1]]
    if j[0] == "s":
        return "".join(map(chr, j[1]))
    if j[0] == "c":
        return S.classes[j[1]]
    return j[1]


def show(x):
    t = type(x)
    if t is TB:
        for k, y in enumerate(S.names):
            if y is x:
                return "T%d" % k
        S.names.append(x)
        return "T%d" % (len(S.names) - 1)
    if t is types.FrameType:
        for k, y in enumerate(FRAMES):
            if y is x:
                return "F%d" % k
        c = x.f_code
        return "F(%s, %s, %d, %d)" % (X.enc(c.co_filename), X.enc(c.co_name), c.co_firstlineno, x.f_lineno)
    if isinstance(x, BaseException):
        for k, y in enumerate(S.enames):
            if y is x:
                return "e%d" % k
        S.enames.append(x)
        return "e%d" % (len(S.enames) - 1)
    if t is list:
        return "[%s]" % ", ".join(map(X.enc, x))
    return X.enc(x)


def nul(x):
    return "NULL" if x is None else show(x)


def step(o):
    op = o[0]
    cur, ok = None, 1
    if op in ("new", "set"):
        a = value(o[1])
        try:
            if op == "new":
                r = TB(a, FRAMES[o[2][1]], *o[3:])
            elif o[2] is None:
                del a.tb_next
                r = 0
            else:
                a.tb_next = value(o[2])
                r = 0
        except (TypeError, ValueError) as e:
            cur, r, ok = e.with_traceback(None), None if op == "new" else -1, 0
    elif op == "dir":
        # dir() sorts what __dir__() gives.
        r = S.tbs[0].__dir__() if S.tbs else TB(None, FRAMES[0], 0, 1).__dir__()
    elif op == "from":
        r, cur = shim.run(op, None, value(o[1]), FRAMES[o[2][1]], 0)
    elif op == "here":
        r, cur = shim.run(op, value(o[1]), FRAMES[o[2][1]], None, 0)
    else:
        r, cur = shim.run(op, value(o[1]), bytes(o[2]), bytes(o[3]), o[4])
        ok = cur is value(o[1])
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    n[1] += ok
    r = "" if op == "add" else nul(r)
    c = nul(cur)
    k, l = 0, []
    while k < len(S.enames):
        x = S.enames[k]
        l.append("%s<[%s]|%s|%s>" % (type(x).__name__, ", ".join(map(X.enc, x.args)), nul(x.__context__), nul(x.__traceback__)))
        k += 1
    k, t = 0, []
    while k < len(S.names):
        x = S.names[k]
        a = "None" if x.tb_next is None else show(x.tb_next)
        t.append("<%s|%s|%d|%s>" % (a, show(x.tb_frame), x.tb_lasti, x.tb_lineno))
        k += 1
    return "%s -> [%s] cur %s %s %s" % (op, r, c, " ".join(l), " ".join(t))


def run_python(case):
    S.classes = X.BUILTIN + [types.FrameType]
    for name, base in case["classes"]:
        S.classes.append(type(name, (S.classes[base],), {}))
    S.tbs = []
    for n, f, i, l in case["tbs"]:
        S.tbs.append(TB(None if n < 0 else S.tbs[n], FRAMES[f], i, l))
    S.excs = []
    for c, t in case["excs"]:
        e = S.classes[c]()
        e.__traceback__ = None if t is None else S.tbs[t]
        S.excs.append(e)
    S.names, S.enames = list(S.tbs), list(S.excs)
    return {"ok": [step(o) for o in case["ops"]]}


def gen_case(rng):
    nt = rng.choice([1, 2, 3, 4, 5])

    def fields():
        f = rng.randrange(3)
        return [f, rng.choice([-1, -2, *[rng.randrange(SIZE[f] // 2) * 2 for _ in range(6)]]), rng.choice([-1, -1, -1, 0, 7, 12, -2, 2**31 - 1])]

    tbs = [[rng.choice([-1, *range(k), *range(k)]), *fields()] for k in range(nt)]
    classes = [["K", 5], ["L" * 230, 19]]
    ne = rng.choice([1, 2])
    excs = [[rng.choice([5, 8, 22]), rng.choice([None, rng.randrange(nt)])] for _ in range(ne)]
    tb = lambda: ["tb", rng.randrange(nt)]
    bad = lambda: rng.choice([["i", 3], ["s", [97]], ["e", 0], ["c", 5], ["c", 23], ["f", 0]])
    text = lambda: [rng.choice([97, 98, 60]) for _ in range(rng.randrange(1, 4))] + ([255] if rng.random() < 0.15 else [])
    ops = []
    for _ in range(rng.randrange(1, 6)):
        op = rng.choice(["new", "new", "set", "set", "set", "set", "dir", "from", "here", "here", "add"])
        if op == "new":
            f, i, l = fields()
            o = [op, rng.choice([tb(), tb(), ["none"], ["none"], bad()]), ["f", f], i, l]
        elif op == "set":
            o = [op, tb(), rng.choice([tb(), tb(), tb(), tb(), ["none"], ["none"], bad(), None])]
        elif op == "from":
            o = [op, rng.choice([tb(), None]), ["f", rng.randrange(3)]]
        elif op == "here":
            o = [op, ["e", rng.randrange(ne)], ["f", rng.randrange(3)]]
        elif op == "add":
            o = [op, ["e", rng.randrange(ne)], text(), text(), rng.choice([1, 7, 2**31 - 1])]
        else:
            o = [op]
        ops.append(o)
    return {"mod": "corelibs", "fn": "tbo.run", "frames": INFO, "tbs": tbs, "classes": classes, "excs": excs, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
