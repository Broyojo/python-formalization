"""Python/errors.c, exceptions that nobody can handle: lean/PyLean/CoreLibs/Unr against the C functions, called through corelibs_unr_shim.c.

A case has a sys.stderr (a file that keeps what is written and can raise at some of the texts, an object without write(), None, or none), a sys.unraisablehook (the default one, a function that logs its arguments and can raise, None, an int, or none), an audit hook that does nothing or raises, a traceback._print_exception_bltin that logs, raises, cannot be called or is missing, exceptions with and without a traceback, classes with a computed __module__ and a __str__, and a list of calls.
After each call the test shows the answer, the exception that is set, everything that was written and called in its order, and each exception; exceptions are told apart by identity.
traceback._print_exception_bltin itself is replaced, and of what PyTraceBack_Print() writes only the first line is compared."""

import importlib.util
import subprocess
import sys
import sysconfig
import tempfile
import traceback
import types
from pathlib import Path

import common
import corelibs_exs as X
from corelibs_exs import S, act, dec

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_unr_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_unr_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_unr_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

DEFAULT = sys.__unraisablehook__
seen = []
sys.unraisablehook = lambda u: seen.append(type(u))
shim.run("write", ValueError(), None, None, None)
sys.unraisablehook = DEFAULT
ARGS = seen[0]
CODE = compile("res = run(*args)", "<t>", "exec")
COUNT = {}


class File:
    def write(self, t):
        # the lines of PyTraceBack_Print() behind the first one
        if t.startswith("  "):
            return
        if t in S.fails:
            act(["exc", 5], "write")
        S.log.append("w" + str([ord(c) for c in t]))

    def flush(self):
        S.log.append("flush")
        if S.flush:
            act(["exc", 0], "flush")


class Hook:
    def __repr__(self):
        return "HOOK"

    def __call__(self, u):
        S.log.append(("hook", list(u)))
        act(S.act, "hook")


class Print:
    def __call__(self, v, file):
        S.log.append(("print", [v]))
        act(S.print, "print")


class Computed(type):
    @property
    def __module__(cls):
        a = S.mods.get(cls.__name__)
        if a is None:
            return "m"
        S.log.append("mod")
        return act(a, "mod")


def audit(event, args):
    if event == "sys.unraisablehook" and S.audit:
        S.log.append("audit")
        act(S.audit, "audit")


def nowhere(f):
    # Without a file PyTraceBack_Print() writes no source lines.
    f.__code__ = f.__code__.replace(co_filename="<t>")
    return f


for f in (act, X.C.__repr__, File.write, File.flush, Hook.__call__, Print.__call__, vars(Computed)["__module__"].fget, audit):
    nowhere(f)
ns = {"sys": sys}
exec(compile("frame = sys._getframe()", "<t>", "exec"), ns)
X.TB[:] = [types.TracebackType(None, ns["frame"], 0, k + 1) for k in range(3)]
S.audit = None
sys.addaudithook(audit)
FILE, HOOK, PRINT = File(), Hook(), Print()


def enc(x):
    return "o91" if x is HOOK else X.enc(x)


def value(j):
    if j and j[0] == "o" and j[1] >= 90:
        return {90: FILE, 91: HOOK, 92: DEFAULT}[j[1]]
    return dec(j)


def make_class(c):
    ns = {"__module__": "m"}
    if c["str"]:
        def __str__(self):
            S.log.append("str")
            return act(c["str"], "str")

        ns["__str__"] = nowhere(__str__)
    if c["mod"]:
        S.mods[c["name"]] = c["mod"]
    base = S.classes[c["base"]]
    return (Computed if c["mod"] else type(base))(c["name"], (base,), ns)


def put(o, name, v):
    if v is X.NUL:
        if hasattr(o, name):
            delattr(o, name)
    else:
        setattr(o, name, v)


def step(o):
    S.log = []
    op = o[0]
    N = X.NUL
    null = lambda x: shim.NULL if x is N else x
    cur = null(dec(o[1]))
    if op == "write":
        a = [null(value(o[2])), None, None]
    elif op == "format":
        a = [o[2].encode()] + [bytes(x) if type(x) is list and all(type(y) is int for y in x) else x if type(x) is int else dec(x) for x in o[3:]]
        a += [None] * (3 - len(a))
    elif op == "default":
        a = [DEFAULT, ARGS(tuple(map(value, o[2:]))) if len(o) > 2 else 3, None]
    if op == "type":
        S.log.append("%s|%s|[%s]|%d" % (ARGS.__name__, ARGS.__doc__, ", ".join(f + "=" + getattr(ARGS, f).__doc__ for f in ARGS.__match_args__), ARGS.n_sequence_fields))
        res, S.cur = [], N
    else:
        ns = {"run": shim.run, "args": (op, cur, *a)}
        exec(CODE, ns)
        r, S.cur = [N if x is shim.NULL else x for x in ns["res"]]
        res = [r] if op == "default" else []
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    n[1] += op == "type" or any(type(x) is tuple or x[0] == "w" for x in S.log)
    a = [enc(x) for x in res]
    b = enc(S.cur)
    l = [x if type(x) is str else "%s [%s]" % (x[0], ", ".join(map(enc, x[1]))) for x in S.log]
    d = X.dump()
    return "%s -> [%s] cur %s [%s] %s" % (op, ", ".join(a), b, ", ".join(l), d)


def run_python(case):
    S.log, S.checks, S.mods = [], {}, {}
    S.classes = X.BUILTIN + [AttributeError]
    S.excs = []
    S.objs = [X.C(k, a) for k, a in enumerate(case["objs"])]
    for c in case["classes"]:
        S.classes.append(make_class(c))
    for e in case["excs"]:
        k = S.classes[e["cls"]]
        x = next(b for b in k.__mro__ if b in S.classes[:22]).__new__(k)
        x.args = tuple(map(dec, e["args"]))
        if e["tb"]:
            x.__traceback__ = dec(e["tb"])
        S.excs.append(x)
    S.names = list(S.excs)
    S.fails = ["".join(map(chr, x)) for x in case["fails"]]
    S.flush, S.act, S.print = case["flush"], case["act"], case["print"]
    old = sys.stderr, traceback._print_exception_bltin
    try:
        put(sys, "stderr", value(case["stderr"]))
        put(sys, "unraisablehook", value(case["hook"]))
        put(traceback, "_print_exception_bltin", X.NUL if S.print is None else 5 if S.print == "no" else PRINT)
        S.audit = case["audit"]
        return {"ok": [step(o) for o in case["ops"]]}
    finally:
        S.audit = None
        sys.stderr, traceback._print_exception_bltin = old
        sys.unraisablehook = DEFAULT


TEXTS = ["Exception ignored in: ", ": ", ":\n", "\n", "<object repr() failed>", "<unknown>", ".", "<exception str() failed>", "Traceback (most recent call last):\n", "m", "K", "ValueError", "plain", "Exception ignored in audit hook", "Exception ignored in sys.unraisablehook"]


def gen_case(rng):
    chars = lambda: [rng.choice([97, 98, 122]) for _ in range(rng.randrange(4))]
    simple = lambda: rng.choice([["s", chars()], ["s", chars()], ["i", rng.choice([0, 1, -5, 10**12])], ["none"], ["o", rng.randrange(2)]])
    wrong = lambda p, v: ["exc", rng.choice([5, 0, 2])] if rng.random() < p else ["val", v()]
    objs = [wrong(0.3, lambda: rng.choice([["s", chars()], ["s", chars()], ["i", 3]])) for _ in range(2)]
    classes = []
    for k in range(rng.choice([0, 1, 2, 3])):
        c = {"name": "KLM"[k], "base": rng.choice([5, 8, 2, 6, *[22 + j for j in range(k)]]), "mod": None, "str": None}
        if rng.random() < 0.5:
            c["mod"] = wrong(0.25, lambda: rng.choice([["i", 5], *[["s", [ord(x) for x in t]] for t in ("builtins", "__main__", "a.b", "")]]))
        if rng.random() < 0.4:
            c["str"] = wrong(0.4, lambda: ["s", chars()])
        classes.append(c)
    ne = rng.choice([1, 2, 3])
    cls = lambda: rng.choice([5, 0, 1, 2, 8, 9, *[22 + k for k in range(len(classes))] * 3])
    excs = [{"cls": cls(), "args": [simple() for _ in range(rng.choice([0, 1, 1, 2]))], "tb": rng.choice([None, ["tb", 0], ["tb", 1]])} for _ in range(ne)]
    exc = lambda: ["e", rng.randrange(ne)]
    obj = lambda: rng.choice([None, None, ["none"], ["o", 0], ["o", 1], ["s", chars()], ["i", 7], exc(), ["o", 91]])
    ops = []
    for _ in range(rng.randrange(1, 4)):
        op = rng.choice(["write"] * 4 + ["format"] * 3 + ["default"] * 3 + ["type"])
        if op == "write":
            o = [op, exc(), obj()]
        elif op == "format":
            k = rng.choice(["R", "S", "two", "sd", "plain"])
            o = [op, exc(), k] + {"R": lambda: [simple()], "S": lambda: [rng.choice([["s", chars()], ["o", 0], ["i", 4]])], "two": lambda: [simple(), simple()], "sd": lambda: [chars(), rng.choice([0, -3, 77])], "plain": lambda: []}[k]()
        elif op == "default":
            o = [op, None]
            if rng.random() < 0.92:
                e = exc()
                w = rng.random()
                t = ["none"] if w < 0.12 else ["c", 11] if w < 0.15 else ["c", excs[e[1]]["cls"]]
                o += [t, e if rng.random() < 0.85 else rng.choice([["none"], simple()]), rng.choice([["none"], ["tb", 2], ["tb", 0], ["i", 3]]), rng.choice([["none"], ["none"], simple()]), obj() or ["none"]]
        else:
            o = [op, None]
        ops.append(o)
    fails = [[ord(c) for c in t] for t in rng.sample(TEXTS, rng.choice([0, 0, 0, 1, 1, 2]))]
    return {"mod": "corelibs", "fn": "unr.run", "objs": objs, "classes": classes, "excs": excs, "ops": ops, "fails": fails, "flush": rng.random() < 0.15,
            "stderr": rng.choice([["o", 90]] * 12 + [["none"], None, ["o", 0]]), "hook": rng.choice([["o", 92]] * 5 + [["o", 91]] * 4 + [["none"], None, ["i", 3]]),
            "act": wrong(0.4, lambda: ["none"]), "audit": wrong(0.5, lambda: ["none"]) if rng.random() < 0.3 else None, "print": rng.choice([["val", ["none"]]] * 3 + [["exc", 5]] * 4 + ["no", None])}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
