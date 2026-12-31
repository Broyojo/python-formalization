"""Python/errors.c, OSError from errno, ImportError with its attributes and new classes of exceptions: lean/PyLean/CoreLibs/Exm against the C functions, called through corelibs_exm_shim.c.

A case has classes of exceptions (with a __new__ or an __init__ that does what the case says), two exceptions that exist, objects with a __repr__, an exception that is handled or none, and a list of calls, each with errno and, for EINTR, with a signal whose handler logs and can raise.
After each call the test shows the answer, the exception that is set, what was logged, the dict that was given, and class, args and attributes of every exception that it has seen; exceptions are told apart by identity.
_PyErr_SetModuleNotFoundError() is seen in _imp.create_builtin(), and _PyErr_SetImportErrorWithNameFrom() in `from m import x`: python3 does not export them."""

import _imp
import importlib.util
import os
import signal
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common
import corelibs_exs as X
from corelibs_exs import S, act, dec, enc, orn, short

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_exm_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_exm_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_exm_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

MORE = [ImportError, ModuleNotFoundError, OSError, FileNotFoundError, PermissionError, InterruptedError, FileExistsError, BlockingIOError]
COUNT = {}


def handler(n, frame):
    S.log.append("signal")
    if S.sig:
        act(S.sig, "signal")


signal.signal(signal.SIGUSR1, handler)


def make_class(c):
    ns = {"__module__": "m"}
    if c["new"]:
        def new(cls, *args, **kw):
            S.log.append("new %s [%s]" % (cls.__name__, ", ".join(map(short, (*args, *kw.values())))))
            return act(c["new"], "new")

        ns["__new__"] = staticmethod(new)
        ns["__init__"] = lambda self, *args, **kw: None
    elif c["one"]:
        def __init__(self):
            pass

        __init__.__qualname__ = c["name"] + ".__init__"
        ns["__init__"] = __init__
    return type(c["name"], (S.classes[c["base"]],), ns)


def dump():
    k, l = 0, []
    while k < len(S.names):
        x = S.names[k]
        a = list(x.args)
        if isinstance(x, OSError):
            a += [x.filename, x.filename2]
        elif isinstance(x, ImportError):
            a += [x.name, x.path, x.name_from]
        a = ", ".join(map(enc, a))
        l.append("%s<%s|%s|%s|%s|%s|[]>" % (type(x).__name__, a, enc(orn(x.__context__)), enc(orn(x.__cause__)), str(x.__suppress_context__).lower(), enc(orn(x.__traceback__))))
        k += 1
    return " ".join(l)


def python(f):
    try:
        f()
    except BaseException as e:
        e.__traceback__ = None
        return e


def step(o):
    S.log = []
    op = o[0]
    no, sig, dic = 0, False, None
    N = X.NUL
    null = lambda x: shim.NULL if x is N else x
    if op in ("new", "newdoc"):
        dic = None if o[3] is None else dict(zip(map(dec, o[3][::2]), map(dec, o[3][1::2])))
        args = [bytes(o[1]), null(dec(o[2])), shim.NULL if dic is None else dic, shim.NULL if op == "new" or o[4] is None else bytes(o[4])]
    elif op == "errnoname":
        args = [dec(o[1]), shim.NULL if o[2] is None else bytes(o[2]), N, N]
    else:
        args = [null(dec(x)) for x in (o[1:4] if op.startswith("errno") else o[1:])]
        args += [N] * (4 - len(args))
    if op.startswith("errno"):
        no, S.sig = o[4], o[6]
        sig = no == 4 and S.sig is not None
    if op == "notfound":
        S.cur = python(lambda: _imp.create_builtin(types.SimpleNamespace(name=args[0])))
        res = [-0]
    elif op == "from":
        m = types.ModuleType(args[1])
        sys.modules["exm_module"] = m
        S.cur = python(lambda: exec("from exm_module import " + args[3], {}))
        res = [N]
    else:
        r, S.cur = shim.run(op, *args, no, sig)
        r, S.cur = [N if x is shim.NULL else x for x in (r, S.cur)]
        res = [r]
        if op in ("new", "newdoc"):
            res = [N] if r is N else [r.__name__, r.__bases__ if r.__bases__ != (object,) else (), r.__module__, r.__doc__]
            res.append(N if dic is None else tuple(y for x in dic.items() for y in x))
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    n[1] += S.cur is N if op.startswith("new") else isinstance(S.cur, (OSError if op.startswith("errno") else ImportError))
    a = [enc(x) for x in res]
    b = enc(S.cur)
    d = dump()
    return "%s -> [%s] cur %s #[%s] %s" % (op, ", ".join(a), b, ", ".join(S.log), d)


def run_python(case):
    S.log, S.checks = [], {}
    S.classes = X.BUILTIN + MORE
    S.excs = [ValueError(), KeyError()]
    S.objs = [X.C(k, a) for k, a in enumerate(case["objs"])]
    for c in case["classes"]:
        S.classes.append(make_class(c))
    S.names = list(S.excs)
    X.shim.put(dec(case["top"]))
    try:
        return {"ok": [step(o) for o in case["ops"]]}
    finally:
        X.shim.put(X.NUL)


def gen_case(rng):
    chars = lambda n=0: [rng.choice([97, 98, 122]) for _ in range(rng.randrange(n, n + 4))]
    simple = lambda: rng.choice([["s", chars()], ["s", chars()], ["s", chars()], ["i", rng.choice([0, 1, -5, 10**12])], ["none"], ["o", rng.randrange(2)]])
    classes = []
    for k in range(rng.choice([0, 1, 2, 3])):
        c = {"name": "KLM"[k], "base": rng.choice([21, 21, 22, 23, 23, 24, 5, 8, *[29 + j for j, d in enumerate(classes) if not d["new"] and not d["one"]]]), "new": None, "one": False, "check": None}
        w = rng.random()
        if w < 0.3:
            c["new"] = rng.choice([["exc", rng.choice([5, 0, 2])], ["val", ["e", rng.randrange(2)]], ["val", rng.choice([["i", 5], ["none"], ["s", [97]]])]])
        elif w < 0.4:
            c["one"] = True
        classes.append(c)
    objs = [["exc", 5] if rng.random() < 0.3 else ["val", rng.choice([["s", chars()], ["s", chars()], ["i", 3]])] for _ in range(2)]
    maybe = lambda p, f: f() if rng.random() < p else None
    own = [29 + k for k in range(len(classes))]
    err = lambda: ["c", 23] if rng.random() < 0.6 else rng.choice([["c", rng.choice([*own, *own, 28, 24, 21, 5, 8, 2])], ["c", rng.choice([*own, 23])], ["c", 28], ["i", 3], ["none"]])
    imp = lambda: ["c", rng.choice([21, 22, *own, *own])] if rng.random() < 0.85 else rng.choice([["c", 5], ["c", 11], ["i", 3], ["none"]])
    raw = lambda: chars() + ([255] + chars() if rng.random() < 0.12 else [])
    ops = []
    for _ in range(rng.randrange(1, 5)):
        op = rng.choice(["errnoobjs", "errnoobjs", "errnoobj", "errno", "errnoname", "importsub", "importsub", "import", "from", "notfound", "new", "new", "newdoc", "newdoc"])
        if op.startswith("errno"):
            no = rng.choice([2, 2, 1, 13, 17, 11, 0, 4, 4, 5, 9999, -1])
            f = maybe(0.8, simple) if op in ("errnoobjs", "errnoobj") else maybe(0.8, raw) if op == "errnoname" else None
            g = maybe(0.7, simple) if op == "errnoobjs" else None
            sig = None
            if no == 4 and rng.random() < 0.7:
                sig = ["exc", rng.choice([5, 10])] if rng.random() < 0.4 else ["val", ["i", 3]]
            o = [op, err(), f, g, no, [ord(c) for c in os.strerror(no)], sig]
        elif op == "importsub":
            o = [op, imp(), maybe(0.9, simple), maybe(0.7, simple), maybe(0.7, simple)]
        elif op == "import":
            o = [op, maybe(0.9, simple), maybe(0.7, simple), maybe(0.7, simple)]
        elif op == "from":
            m, x = chars(1), chars(1)
            o = [op, ["s", [ord(c) for c in "cannot import name '%s' from '%s' (unknown location)" % ("".join(map(chr, x)), "".join(map(chr, m)))]], ["s", m], None, ["s", x]]
        elif op == "notfound":
            o = [op, ["s", chars(1)]]
        else:
            name = chars(1) + [46] + chars(1)
            w = rng.random()
            if w < 0.2:
                name = chars() + [46] + name
            elif w < 0.3:
                name = chars()
            elif w < 0.4:
                name = raw() + [46] + raw()
            base = maybe(0.6, lambda: rng.choice([["c", rng.choice([5, 6, 8, 23, 0])], ["c", 5], ["t", rng.choice([[["c", 5]], [["c", 5], ["c", 6]], [["c", 0], ["c", 5]], []])], ["i", 3], ["none"]]))
            d = maybe(0.5, lambda: [y for k in rng.sample(["__module__", "__doc__", "x"], rng.randrange(4)) for y in (["s", [ord(c) for c in k]], rng.choice([["s", chars()], ["i", 7], ["none"]]))])
            o = [op, name, base, d]
            if op == "newdoc":
                o.append(maybe(0.8, raw))
        ops.append(o)
    return {"mod": "corelibs", "fn": "exm.run", "objs": objs, "classes": classes, "top": rng.choice([None, None, ["e", 0], ["e", 1], ["none"]]), "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
