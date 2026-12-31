"""Python/errors.c, the state of exceptions: lean/PyLean/CoreLibs/Exs against the C functions, called through corelibs_exs_shim.c.

A case has classes of exceptions (with a __new__, an __init__ or a __subclasscheck__ that does what the case says), objects with a __repr__, exceptions with contexts, args and tracebacks, a stack of handled exceptions (one item for each running generator), an exception that is set or none, and a list of calls.
After each call the test shows the answers, the exception that is set, the stack, what the methods logged, and class, args, __context__, __cause__, __suppress_context__, __traceback__ and __notes__ of every exception that it has seen; exceptions are told apart by identity.
_PyErr_ChainStackItem() is seen in throw() of a generator that handles an exception, _PyErr_StackItemToExcInfoTuple() in sys.exc_info(). No call reaches _PyErr_ChainExceptions(), which python3 does not export and does not use. The end of the C stack is reached with tuples in tuples."""

import importlib.util
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_exs_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_exs_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_exs_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

NUL = shim.NULL


class S:
    pass


class C:
    def __init__(self, n, a):
        self.n, self.a = n, a

    def __repr__(self):
        S.log.append("repr o%d" % self.n)
        return act(self.a, "repr")


class Meta(type):
    def check(cls, sub):
        S.log.append("check %s %s" % (cls.__name__, sub.__name__))
        return act(next(S.checks[k.__name__] for k in cls.__mro__ if k.__name__ in S.checks), "check")

    __subclasscheck__ = shim.method(check)


C.__module__ = Meta.__module__ = "m"
BUILTIN = [TypeError, SystemError, KeyError, RecursionError, MemoryError, ValueError, LookupError, UnicodeDecodeError, Exception, BaseException, RuntimeError, int, C, str, type(None), tuple, type, types.TracebackType, bytes, object, Meta]
TB = [types.TracebackType(None, sys._getframe(), 0, k + 1) for k in range(3)]
DEEP = ()
for _ in range(1000000):
    DEEP = (DEEP,)


def act(a, msg):
    if a[0] == "exc":
        raise BUILTIN[a[1]](msg)
    if a[0] == "set":
        shim.raise_(S.excs[a[1]])
    return dec(a[1])


def dec(j):
    if j is None:
        return NUL
    k = j[0]
    if k == "none":
        return None
    if k == "deep":
        return DEEP
    if k == "i":
        return j[1]
    if k == "s":
        return "".join(map(chr, j[1]))
    if k == "t":
        return tuple(map(dec, j[1]))
    return {"c": S.classes, "e": S.excs, "o": S.objs, "tb": TB}[k][j[1]]


def enc(x):
    t = type(x)
    if x is NUL:
        return "NULL"
    if x is DEEP:
        return "deep"
    if x is None or t is int:
        return repr(x)
    if t is str:
        for w in ("<built-in function cb>", "<built-in method cb of ", "<instancemethod", "<bound method"):
            if x.startswith(w) and x.endswith(" returned a result with an exception set"):
                x = "~ returned a result with an exception set"
        return "s" + str([ord(c) for c in x])
    if t is bytes:
        return "b" + str(list(x))
    if t is tuple:
        return "(" + ", ".join(map(enc, x)) + ")"
    if t is types.TracebackType:
        return "tb%d" % next((k for k, y in enumerate(TB) if y is x), 99)
    if t is C:
        return "o%d" % x.n
    if isinstance(t, type) and BaseException in t.__mro__:
        for k, y in enumerate(S.names):
            if y is x:
                return "e%d" % k
        S.names.append(x)
        return "e%d" % (len(S.names) - 1)
    return x.__name__


def orn(x):
    return NUL if x is None else x


def dump():
    k, l = 0, []
    while k < len(S.names):
        x = S.names[k]
        notes = getattr(x, "__notes__", [])
        a = ", ".join(map(enc, x.args))
        l.append("%s<%s|%s|%s|%s|%s|%s>" % (type(x).__name__, a, enc(orn(x.__context__)), enc(orn(x.__cause__)), str(x.__suppress_context__).lower(), enc(orn(x.__traceback__)), [[ord(c) for c in n] for n in notes] if type(notes) is list else []))
        k += 1
    return " ".join(l)


def make_class(c):
    ns = {"__module__": "m"}
    if c["new"]:
        def new(cls, *args):
            S.log.append("new %s [%s]" % (cls.__name__, ", ".join(map(short, args))))
            return act(c["new"], "new")

        ns["__new__"] = staticmethod(shim.callback(new))
        ns["__init__"] = lambda self, *args: None
    elif c["one"]:
        def __init__(self):
            pass

        __init__.__qualname__ = c["name"] + ".__init__"
        ns["__init__"] = __init__
    base = S.classes[c["base"]]
    if c["check"]:
        S.checks[c["name"]] = c["check"]
    return (Meta if c["check"] else type(base))(c["name"], (base,), ns)


def short(x):
    if type(x) is tuple:
        return "tuple"
    return "e?" if isinstance(x, BaseException) else enc(x)


sys.unraisablehook = lambda u: S.log.append("%s: %s" % (u.err_msg, u.exc_type.__name__))
COUNT = {}


def count(o, res, cur):
    op = o[0]
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    if op in ("setobject", "setnone", "setstring", "setlocale", "format", "cause"):
        k = dec(o[1])
        n[1] += isinstance(k, type) and k in type(cur).__mro__
    elif op == "restore":
        n[1] += cur is not NUL and dec(o[1]) in type(cur).__mro__
    elif op in ("given", "matches"):
        n[1] += res[0]
    elif op == "normalize":
        n[1] += res[0] is dec(o[1]) and res[0] in type(res[1]).__mro__
    else:
        n[1] += cur is not NUL if op not in ("set", "clear", "sethandled", "setexcinfo", "get", "handled", "excinfo", "sysinfo", "top", "occ", "fetch") else 1


def throw(e, h):
    def g():
        shim.put(h)
        yield

    top = shim.stack()[0]
    k = g()
    next(k)
    try:
        k.throw(e)
    except BaseException as x:
        S.cur = x
    shim.put(top)


def step(o):
    S.log = []
    args = [bytes(x) if type(x) is list and all(type(y) is int for y in x) else x.encode() if type(x) is str else x if type(x) is int else dec(x) for x in o[1:]]
    room = 0
    if o[0] == "sysinfo":
        res = [sys.exc_info()]
    elif o[0] == "throw":
        throw(*args)
        res = []
    else:
        res, S.cur, room = shim.run(o[0], S.cur, *args, *[NUL] * (4 - len(args)))
    count(o, res, S.cur)
    a = [enc(x) for x in res]
    b = enc(S.cur)
    t = [enc(x) for x in shim.stack()]
    d = dump()
    return "%s -> [%s] cur %s stack [%s] room %d #[%s] %s" % (o[0], ", ".join(a), b, ", ".join(t), room, ", ".join(S.log), d)


def level(stack, k, ops, out):
    shim.put(dec(stack[k]))
    try:
        if k == 0:
            for o in ops:
                out.append(step(o))
        else:
            for _ in inner(stack, k - 1, ops, out):
                pass
    finally:
        shim.put(NUL)


def inner(stack, k, ops, out):
    level(stack, k, ops, out)
    yield


def run_python(case):
    S.log, S.checks = [], {}
    S.classes = list(BUILTIN)
    S.excs = []
    S.objs = [C(k, a) for k, a in enumerate(case["objs"])]
    for c in case["classes"]:
        S.classes.append(make_class(c))
    for e in case["excs"]:
        k = S.classes[e["cls"]]
        x = next(b for b in k.__mro__ if b in BUILTIN).__new__(k)
        x.args = tuple(map(dec, e["args"]))
        S.excs.append(x)
        if e["tb"]:
            x.__traceback__ = dec(e["tb"])
        if e["odd"]:
            x.__notes__ = 5
    for x, e in zip(S.excs, case["excs"]):
        if e["ctx"]:
            x.__context__ = dec(e["ctx"])
    S.names = list(S.excs)
    S.cur = dec(case["cur"])
    # PyErr_NoMemory() takes a MemoryError that was freed; there are some.
    [MemoryError() for _ in range(16)]
    out = []
    level(case["stack"], len(case["stack"]) - 1, case["ops"], out)
    # A MemoryError is used again after its end, and keeps the flag (python/cpython#163590).
    for x in S.names:
        x.__suppress_context__ = False
    return {"ok": out}


NAMES = ["K", "Err", "Long" + "g" * 220, "Lx", "Q"]


def gen_case(rng):
    chars = lambda: [rng.choice([97, 98, 122]) for _ in range(rng.randrange(4))]
    raw = lambda: chars() + ([255] + chars() if rng.random() < 0.12 else [])
    ne = rng.choice([1, 2, 3, 3, 4, 5])
    objs = []
    simple = lambda: rng.choice([["s", chars()], ["s", chars()], ["i", rng.choice([0, 1, -5, 10**12])], ["none"], ["o", rng.randrange(2)]])
    act = lambda v: ["exc", rng.choice([5, 0, 2, 4])] if rng.random() < 0.3 else ["val", v()]
    for _ in range(2):
        objs.append(act(lambda: rng.choice([["s", chars()], ["s", chars()], ["s", chars()], ["i", 3], ["none"]])))
    classes = []
    for k in range(rng.choice([0, 1, 2, 3, 4])):
        c = {"name": NAMES[k], "base": rng.choice([8, 8, 5, 6, 2, 9, 0, *[21 + j for j, d in enumerate(classes) if not d["new"] and not d["one"]]]), "new": None, "one": False, "check": None}
        w = rng.random()
        if w < 0.35:
            c["new"] = rng.choice([["exc", rng.choice([5, 0, 2])], ["set", rng.randrange(ne)], ["val", ["e", rng.randrange(ne)]], ["val", ["e", rng.randrange(ne)]], ["val", rng.choice([["i", 5], ["none"], ["c", 5]])]])
        elif w < 0.5:
            c["one"] = True
        if rng.random() < 0.3:
            c["check"] = rng.choice([["exc", rng.choice([5, 2])], ["set", rng.randrange(ne)], ["val", ["none"]], ["val", ["i", 0]], ["val", ["i", 1]], ["val", ["s", [97]]], ["val", ["s", []]]])
        classes.append(c)
    known = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]
    own = [21 + k for k in range(len(classes))]
    cls = lambda: ["c", rng.choice(own if own and rng.random() < 0.5 else known)]
    exc = lambda: ["e", rng.randrange(ne)]
    excs = [{"cls": cls()[1], "args": [simple() for _ in range(rng.choice([0, 1, 1, 2]))], "tb": rng.choice([None, None, ["tb", 0], ["tb", 1]]), "ctx": exc() if rng.random() < 0.6 else None, "odd": rng.random() < 0.1} for _ in range(ne)]
    maybe = lambda p, f: f() if rng.random() < p else None
    item = lambda: rng.choice([exc(), exc(), None, ["none"]])
    tup = lambda: ["t", [simple() for _ in range(rng.choice([0, 1, 2, 3]))]]
    value = lambda: rng.choice([exc(), exc(), simple(), simple(), tup(), None, ["none"]])
    any_ = lambda: cls() if rng.random() < 0.92 else rng.choice([exc(), ["i", 3], ["none"], ["c", 11], ["o", 0], ["s", [97]]])

    def pattern(d=0):
        w = rng.random()
        if w < 0.35 and d < 4:
            return ["t", [pattern(d + 1) for _ in range(rng.choice([0, 1, 2, 3]))]]
        if w < 0.37:
            return ["deep"]
        return rng.choice([cls(), cls(), cls(), ["c", 8], ["c", 9], exc(), ["i", 3], ["c", 11]])

    def form():
        k = rng.choice(["R", "S", "two", "sd", "plain"])
        if k == "sd":
            return [k, chars(), rng.choice([0, -3, 77])]
        v = lambda: rng.choice([simple(), simple(), exc(), cls(), tup()])
        return [k] + {"R": [v()], "S": [v()], "two": [v(), v()], "plain": []}[k] if k != "S" else [k, rng.choice([["s", chars()], ["o", 0], ["i", 4]])]

    ops, live = [], None
    case = {"mod": "corelibs", "fn": "exs.run", "objs": objs, "classes": classes, "excs": excs, "stack": [item() for _ in range(rng.choice([1, 1, 2, 3, 4]))], "cur": maybe(0.35, exc), "ops": ops}
    for _ in range(rng.randrange(1, 6)):
        op = rng.choice(["setobject"] * 6 + ["restore"] * 3 + ["normalize"] * 3 + ["given"] * 3 + ["cause"] * 2 + ["format", "format", "note", "note", "matches", "matches", "chain1", "chain1", "throw", "throw", "set", "get", "occ", "top", "clear", "fetch", "keyerror", "setnone", "setstring", "setlocale", "badarg", "nomem", "badcallat", "badcall", "excinfo", "sysinfo", "handled", "sethandled", "setexcinfo"])
        if op == "setobject":
            o = [op, any_(), value()]
        elif op in ("restore", "normalize"):
            t = cls()
            v = value()
            if op == "restore" and rng.random() < 0.1:
                t, v = None, maybe(0.5, exc)
            elif v and v[0] == "e" and rng.random() < 0.5:
                t = ["c", excs[v[1]]["cls"]]
            o = [op, t, v, rng.choice([None, None, ["tb", 2], ["none"], *([["i", 1]] if op == "restore" else [])])]
            if op == "normalize":
                w = rng.random()
                if w < 0.05:
                    o[1] = None
                elif w < 0.1:
                    o[1] = rng.choice([["i", 3], ["c", 11]])
        elif op == "given":
            e = rng.choice([exc(), exc(), exc(), cls(), cls(), None, ["i", 3], ["none"]])
            p = pattern() if rng.random() < 0.97 else None
            if e and e[0] in "ec" and rng.random() < 0.5:
                q = rng.choice([["c", excs[e[1]]["cls"]] if e[0] == "e" else e, ["c", 8], ["c", 9]])
                p = rng.choice([q, ["t", [cls(), q]], ["t", [q, cls()]], ["t", [["c", 6], ["t", []], ["t", [["i", 1], q]]]]])
            o = [op, e, p]
        elif op == "matches":
            o = [op, rng.choice([pattern(), ["c", 8], ["t", [["c", 6], ["t", [["c", 9]]]]]])]
            if rng.random() < 0.6:
                ops.append(["set", exc()])
        elif op in ("format", "cause"):
            o = [op, any_()] + form()
            if op == "cause":
                ops.append(["set", exc()])
        elif op == "note":
            if rng.random() < 0.8:
                ops.append(["set", exc()])
            o = [op, None] + form()
        elif op == "chain1":
            o = [op, maybe(0.9, exc)]
        elif op == "throw":
            o = [op, exc(), item()]
        elif op == "set":
            o = [op, maybe(0.8, exc)]
        elif op == "keyerror":
            o = [op, rng.choice([simple(), tup(), exc()])]
        elif op == "setnone":
            o = [op, any_()]
        elif op in ("setstring", "setlocale"):
            o = [op, any_(), raw()]
        elif op == "badcallat":
            o = [op, chars(), rng.choice([1, 0, -7, 2**31 - 1])]
        elif op == "sethandled":
            o = [op, item()]
        elif op == "setexcinfo":
            o = [op, maybe(0.5, cls), item(), None]
        else:
            o = [op]
        ops.append(o)
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
