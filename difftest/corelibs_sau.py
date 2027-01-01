"""Audit hooks, Python/sysmodule.c: lean/PyLean/CoreLibs/Sau against the C functions.

Each case has hooks of its own, of C and of Python, in the place of those of the interpreter; they note how they are called, and some of them raise or add another hook. sys.audit() and sys.addaudithook() are called as sys has them, the others through corelibs_sau_shim.c."""

import sys

import common
from corelibs_cln import build

shim = build("corelibs_sau_shim")
NULL = shim.NULL
FNS = ["should", "tstate", "audit", "publicAudit", "auditTuple", "clear", "insert", "addC", "addPy", "sysAudit"]
COUNT = {}
RESULT = {}
LOG = []
DEPTH = [0]


class NT(tuple):
    pass


class MyRuntime(RuntimeError):
    pass


class MyBase(BaseException):
    pass


CLASSES = [RuntimeError, RecursionError, MyRuntime, ValueError, TypeError, KeyError, StopIteration, AttributeError, KeyboardInterrupt, SystemExit, MyBase]


def label(o):
    # Not by id(), which is an event itself.
    for x, l in LABELS:
        if x is o:
            return l
    return text(o)


def text(o):
    if type(o) is tuple:
        return "(" + ", ".join(map(label, o)) + ("," if len(o) == 1 else "") + ")"
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o)
    return "new " + type(o).__name__ if type(o) not in (int, type(None)) else repr(o)


LABELS = []


def codes(s):
    return str([ord(c) for c in s])


class Truth:
    def __init__(self, v):
        self.v = v

    def __bool__(self):
        LOG.append("truth %d" % (shim.tracing() - DEPTH[0]))
        if isinstance(self.v, BaseException):
            raise self.v
        return self.v


class Acts:
    def __init__(self, spec, i):
        self.spec, self.i = spec, i

    def add(self):
        if self.spec["addc"] is not None:
            shim.addc(CHOOKS[self.spec["addc"]])
        if self.spec["addpy"] is not None:
            shim.addpy(HOOKS[self.spec["addpy"]])


class CHook(Acts):
    def __call__(self, event, args):
        LOG.append("C%d %s %s %d" % (self.i, list(event), label(args), shim.tracing() - DEPTH[0]))
        self.add()
        return self.spec["r"], self.spec["e"]


class Hook(Acts):
    @property
    def __cantrace__(self):
        LOG.append("can%d %d" % (self.i, shim.tracing() - DEPTH[0]))
        c = self.spec["can"]
        if c is None:
            raise AttributeError("__cantrace__")
        if isinstance(c, BaseException):
            raise c
        return c

    def __call__(self, name, args):
        LOG.append("H%d %s %s %d" % (self.i, codes(name), label(args), shim.tracing() - DEPTH[0]))
        self.add()
        if self.spec["e"] is not None:
            raise self.spec["e"]
        return self.spec["ret"]


class Err:
    def write(self, s):
        LOG.append("stderr " + s)

    def flush(self):
        pass


CHOOKS, HOOKS = [], []
EVENTS = [b"open", b"import", b"my.event", b"sys.addaudithook", b"", b"a b", "été.é".encode(), "\U0001f40d".encode(), b"x" * 50]


def gen_case(rng):
    i = rng.randrange(10)
    fn = FNS[i]
    LABELS.clear()

    def name(o, l):
        LABELS.append((o, l))
        return o

    def exc():
        c = rng.choice(CLASSES)
        return name(c("x"), "E%d:%s" % (len(LABELS), c.__name__))

    def maybe(p, f):
        return f() if rng.random() < p else None

    for l, L in ((CHOOKS, "C"), (HOOKS, "H")):
        l.clear()
    nc, np = rng.choice([0, 0, 0, 1, 2, 3]), rng.choice([0, 1, 1, 2, 3, 4])
    empty = rng.random() < 0.1
    if empty:
        np = 0
    more = rng.random() < 0.3
    # Only a hook with a greater number is added, so that each walk ends.
    for k in range(nc + 2 if more else nc):
        e = maybe(0.12, exc)
        keeps = e is not None and empty and rng.random() < 0.4
        spec = {"e": e, "r": rng.choice([0, 1]) if e is None or keeps else rng.choice([-1, -1, -5]), "addc": maybe(0.5, lambda: rng.randrange(k + 1, nc + 2)) if more and k < nc + 1 else None, "addpy": maybe(0.3, lambda: rng.randrange(np + 2)) if more and not empty else None}
        CHOOKS.append(name(CHook(spec, k), "C%d" % k))
    for k in range(np + 2 if more else np):
        can = rng.choice([None, None, None, True, False, True, "err", "truth", "truth", "truthbad"])
        if can == "err":
            can = maybe(0.5, exc)
            if isinstance(can, AttributeError):
                can = None
        elif can == "truth":
            can = name(Truth(rng.random() < 0.5), "T")
        elif can == "truthbad":
            can = maybe(0.5, lambda: name(Truth(exc()), "T"))
        spec = {"e": maybe(0.12, exc), "ret": rng.choice([None, 0, "text"]), "can": can, "addc": maybe(0.3, lambda: rng.randrange(nc + 2)) if more else None, "addpy": maybe(0.5, lambda: rng.randrange(k + 1, np + 2)) if more and k < np + 1 else None}
        HOOKS.append(name(Hook(spec, k), "H%d" % k))
    chooks = list(range(nc))
    hooks = list(range(np)) if np or empty and rng.random() < 0.7 else None
    pending = maybe(0.2, exc) if i < 8 else None
    ts, thread = rng.random() < 0.9, i not in (3, 7) or rng.random() < 0.85
    init, final, verbose = i != 7 or rng.random() < 0.8, i == 5 and rng.random() < 0.85, rng.choice([0, 0, 1, 2]) if i == 5 else 0
    event = rng.choice(EVENTS + [b"\xff"] if i < 8 else EVENTS)
    obj = rng.choice([name((1, 2), "(given)"), name(NT((5,)), "(nt)"), name((), "()"), name([1], "list"), name("x", "text"), name(5, "5"), name(None, "None"), name({}, "dict")])
    fmt = rng.choice([0, 1, 2, 2, 3, 4, 5, 6]) if 0 < i < 4 else 0
    call = None
    o = obj
    if i == 4:
        o = rng.choice([NULL, obj, obj, name((1, "a"), "(given)")])
    elif i in (6, 7):
        o = name(CHook({}, 90), "C90")
    elif i == 8:
        o, call = (name(Hook({}, 90), "H90") if rng.random() < 0.8 else obj,), sys.addaudithook
    elif i == 9:
        o, call = (event.decode(), *rng.choice([(), (1,), (obj,), (obj, 2), (None, "a", 3)])), sys.audit
    try:
        event.decode()
        bad = None
    except UnicodeDecodeError as e:
        bad = text(e)
    c = {"mod": "corelibs", "fn": "sau." + fn, "chooks": chooks, "hooks": hooks, "pending": pending and label(pending), "ts": ts, "thread": thread, "init": init, "final": final, "verbose": verbose, "event": list(event), "bad": bad, "fmt": fmt,
         "object": None if o is NULL else label(o[0]) if i == 8 else label(o[1:]) if i == 9 else label(obj) if i in (1, 2, 3, 4) and o is obj else label(o), "type": type(o).__name__}
    c["cspecs"] = [[h.spec["r"], h.spec["e"] and label(h.spec["e"]), h.spec["addc"], h.spec["addpy"]] for h in CHOOKS]

    def can(v):
        if v is None or isinstance(v, (bool, BaseException)):
            return ["none" if v is None else "error" if v not in (True, False) else "bool", v if isinstance(v, bool) else None, label(v) if isinstance(v, BaseException) else None]
        return ["truth", v.v if isinstance(v.v, bool) else None, label(v.v) if isinstance(v.v, BaseException) else None]

    c["pspecs"] = [[can(h.spec["can"]), h.spec["e"] and label(h.spec["e"]), h.spec["addc"], h.spec["addpy"]] for h in HOOKS]
    LOG.clear()
    DEPTH[0] = shim.tracing()
    err, sys.stderr = sys.stderr, Err()
    try:
        r, out, e, cs, hs, depth = shim.audit(min(i, 8), [CHOOKS[k] for k in chooks], NULL if hooks is None else [HOOKS[k] for k in hooks], pending, (ts, thread, init, final, verbose), event, fmt, o, call)
    finally:
        sys.stderr = err
    res = [str(r) if r != -9 else "-" if i < 8 else "NULL" if out is NULL else label(out)]
    res += ["-" if e is None else label(e), " ".join(map(label, cs)), "NULL" if hs is NULL else " ".join(map(label, hs)), str(depth)] + LOG
    n = COUNT.setdefault(fn, [0, 0, 0])
    n[0] += 1
    n[1] += len(LOG) > 0
    n[2] += len(LOG) > 0 and (e is None or e is pending)
    RESULT[id(c)] = {"ok": res}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # of the cases, those in which something was called, and those of them without an exception that is new
        print({k: "%d/%d/%d" % (z, b, a) for k, (a, b, z) in sorted(COUNT.items())})
