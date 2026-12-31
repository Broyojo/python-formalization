"""Python/errors.c, the place of a SyntaxError and the line of the source: lean/PyLean/CoreLibs/Syn against the C functions, called through corelibs_syn_shim.c.

A case has files with short and long lines (about 999 and 1998 bytes), \\n, \\r and \\r\\n, a byte order mark, a coding cookie, bytes that are no UTF-8, and with and without an end of the last line; exceptions of built-in classes and of classes whose __str__, __setattr__ and __getattr__ can raise; what warnings do with a SyntaxWarning; and a list of calls.
After each call the test shows the answer, the exception that is set, what the methods and the warnings module were asked for, and class, args and the eight attributes of every exception; exceptions are told apart by identity.
_PyErr_RaiseSyntaxError() is reached through _PyErr_EmitSyntaxWarning(): python3 does not export it."""

import atexit
import gc
import importlib.util
import os
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common
import corelibs_exs as X
from corelibs_exs import S, act, dec, enc

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_syn_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_syn_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_syn_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

MORE = [AttributeError, SyntaxError, SyntaxWarning, IndentationError, FileNotFoundError, ImportError]
X.BUILTIN += MORE
NAMES = ["filename", "lineno", "offset", "end_lineno", "end_offset", "text", "msg", "print_file_and_line"]
COUNT = {}
S.dir = None


def showwarnmsg(m):
    S.log.append(("warn", [str(m.message), m.filename, m.lineno]))
    if S.warn:
        act(S.warn, "warn")


def make_class(c):
    ns = {"__module__": "m"}
    if c["str"]:
        def __str__(self):
            S.log.append("str")
            return act(c["str"], "str")

        ns["__str__"] = __str__
    if c["get"]:
        def __getattr__(self, name):
            if not S.quiet:
                S.log.append("get " + name)
                act(c["get"], "get")
            raise AttributeError(name)

        ns["__getattr__"] = __getattr__
    base = S.classes[c["base"]]
    if c["set"]:
        def __setattr__(self, name, v):
            S.log.append("set " + name)
            if name in c["set"][0]:
                act(c["set"][1], "set")
            BaseException.__setattr__(self, name, v)

        ns["__setattr__"] = __setattr__
    return type(c["name"], (base,), ns)


def attrs(x):
    l = []
    for n in NAMES:
        if isinstance(x, SyntaxError) or isinstance(x, ImportError) and n == "msg":
            l.append((n, getattr(x, n)))
        elif n in x.__dict__:
            l.append((n, x.__dict__[n]))
    return "<%s>" % ", ".join("%s=%s" % (n, enc(v)) for n, v in l)


def step(o):
    S.log = []
    op = o[0]
    N = X.NUL
    null = lambda x: shim.NULL if x is N else x
    raw = lambda x: shim.NULL if x is None else bytes(x)
    cur = null(dec(o[1]))
    nums = [x for x in o[3:] if type(x) is int]
    b = None
    if op == "emit":
        a, b, nums = dec(o[2]), dec(o[3]), o[4:]
    elif op in ("ex", "line", "prog"):
        a = raw(o[2])
    else:
        a = null(dec(o[2]))
        if op == "decoded":
            b, nums = raw(o[4]), [o[3]]
    # A collection that runs while the exception of the tokenizer is left set (errors-programtext-exception-left) reports and drops it, at a time that no case fixes.
    gc.disable()
    try:
        r, S.cur = [N if x is shim.NULL else x for x in shim.run(op, cur, a, b, *nums, *[0] * (4 - len(nums)))]
    finally:
        gc.enable()
    if type(S.cur) is UnicodeDecodeError:
        # the one of the tokenizer, whose args are not compared
        S.cur.args = ()
    res = [r] if op in ("emit", "decoded", "prog", "progobj") else []
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    S.quiet = True
    n[1] += r != N if op in ("decoded", "prog", "progobj") else type(S.cur) is SyntaxError if op == "emit" else getattr(S.cur, "text", None) is not None
    a = [enc(x) for x in res]
    b = enc(S.cur)
    l = [x if type(x) is str else "%s [%s]" % (x[0], ", ".join(map(enc, x[1]))) for x in S.log]
    d = X.dump()
    e = " ".join(map(attrs, S.names))
    S.quiet = False
    return "%s -> [%s] cur %s [%s] %s %s" % (op, ", ".join(a), b, ", ".join(l), d, e)


def run_python(case):
    if S.dir is None:
        S.dir = tempfile.mkdtemp()
        atexit.register(shutil.rmtree, S.dir)
        os.chdir(S.dir)
    for name in os.listdir(b"."):
        os.remove(name)
    for f in case["files"]:
        with open(bytes(f["name"]), "wb") as h:
            h.write(b"".join(bytes(x[:1]) * x[1] if type(x) is list else bytes([x]) for x in f["bytes"]))
    S.log, S.checks, S.warn, S.quiet = [], {}, case["warn"], True
    S.classes = list(X.BUILTIN)
    S.excs = []
    S.objs = [X.C(k, a) for k, a in enumerate(case["objs"])]
    for c in case["classes"]:
        S.classes.append(make_class(c))
    for e in case["excs"]:
        k = S.classes[e["cls"]]
        x = next(b for b in k.__mro__ if b in S.classes[:27]).__new__(k)
        BaseException.args.__set__(x, tuple(map(dec, e["args"])))
        S.excs.append(x)
    S.names = list(S.excs)
    S.quiet = False
    with warnings.catch_warnings():
        warnings.simplefilter("always")
        old = warnings._showwarnmsg
        warnings._showwarnmsg = showwarnmsg
        try:
            return {"ok": [step(o) for o in case["ops"]]}
        finally:
            warnings._showwarnmsg = old


def gen_case(rng):
    chars = lambda n=0: [rng.choice([97, 98, 122]) for _ in range(rng.randrange(n, n + 4))]
    simple = lambda: rng.choice([["s", chars()], ["s", chars()], ["i", rng.choice([0, 1, -5])], ["none"], ["o", rng.randrange(2)]])
    wrong = lambda p, v: ["exc", rng.choice([5, 0, 2])] if rng.random() < p else ["val", v()]
    objs = [wrong(0.3, lambda: rng.choice([["s", chars()], ["s", chars()], ["i", 3]])) for _ in range(2)]
    files = []
    for name in rng.sample([[102], [103], [104, 255]], rng.choice([1, 2, 3])):
        b, cookie = [], None
        w = rng.random()
        if w < 0.15:
            b += [239, 187, 191]
            cookie = "utf-8"
        elif w < 0.4:
            cookie = rng.choice(["iso-8859-1", "utf-8"])
            if rng.random() < 0.3:
                b += rng.choice([[10], [35, 97, 10]])
            b += [ord(c) for c in "# coding: " + {"iso-8859-1": "latin-1"}.get(cookie, cookie)] + [10]
        for _ in range(rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 7])):
            w = rng.random()
            if w < 0.25:
                b += [35, [rng.choice([97, 98]), rng.choice([996, 997, 998, 999, 1995, 1996, 1997, 1998, 2995, 2996])]]
            else:
                b += [35] + chars()
            if rng.random() < 0.2:
                b += rng.choice([[195, 169], [255], [195]])
            if rng.random() < 0.2:
                b += chars()
            b += rng.choice([[10], [10], [10], [13], [13, 10], [10, 10]])
        if rng.random() < 0.4:
            b += [35] + chars()
        if b[:3] == [239, 187, 191] and b[3:4] == [35] and rng.random() < 0.3:
            b[3] = 120
        files.append({"name": name, "bytes": b, "enc": cookie})
    classes = []
    for k in range(rng.choice([0, 1, 2, 3])):
        c = {"name": "KLM"[k], "base": rng.choice([5, 8, 22, 22, 26, 2, *[27 + j for j in range(k)]]), "str": None, "set": None, "get": None}
        if rng.random() < 0.4:
            c["str"] = wrong(0.4, lambda: ["s", chars()])
        if rng.random() < 0.4:
            c["set"] = [rng.sample(NAMES, rng.choice([1, 2, 8])), ["exc", rng.choice([5, 0])]]
        if rng.random() < 0.4:
            c["get"] = ["exc", rng.choice([5, 21])]
        classes.append(c)
    ne = rng.choice([1, 2, 3])
    excs = [{"cls": rng.choice([22, 22, 22, 24, 5, 8, 2, 26, *[27 + k for k in range(len(classes))] * 3]), "args": [simple() for _ in range(rng.choice([0, 1, 1, 1]))]} for _ in range(ne)]
    exc = lambda: ["e", rng.randrange(ne)]
    known = [f["name"] for f in files]
    raw = lambda: rng.choice(known * 4 + [[120], None])
    fobj = lambda: (lambda b: None if b is None else ["s", [0xdcff if c == 255 else c for c in b]])(raw()) if rng.random() < 0.94 else rng.choice([["none"], ["i", -3], ["o", 0]])
    line = lambda: rng.choice([1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 5, 7, 0, -1, 2**31 - 1])
    num = lambda: rng.choice([0, 1, 5, 80, -1, -1, -7, 2**31 - 1])
    ops = []
    for _ in range(rng.randrange(1, 5)):
        op = rng.choice(["ranged", "ranged", "obj", "ex", "line", "decoded", "decoded", "progobj", "prog", "emit", "emit"])
        if op == "ranged":
            o = [op, exc(), fobj(), line(), num(), num(), num()]
        elif op == "obj":
            o = [op, exc(), fobj(), line(), num()]
        elif op == "ex":
            o = [op, exc(), raw(), line(), num()]
        elif op == "line":
            o = [op, exc(), raw(), line()]
        elif op == "decoded":
            o = [op, None, fobj(), line(), rng.choice([None, None, [ord(c) for c in "utf-8"], [ord(c) for c in "iso-8859-1"], [ord(c) for c in "nosuch"]])]
        elif op == "progobj":
            o = [op, None, fobj(), line()]
        elif op == "prog":
            o = [op, None, raw(), line()]
        else:
            f = raw() or [102]
            o = [op, None, ["s", chars(1)], ["s", [0xdcff if c == 255 else c for c in f]], max(line(), 0), num(), num(), num()]
        ops.append(o)
    return {"mod": "corelibs", "fn": "syn.run", "objs": objs, "files": files, "classes": classes, "excs": excs, "ops": ops, "warn": rng.choice([None, ["exc", 23], ["exc", 23], ["exc", 23], ["exc", 5]])}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
