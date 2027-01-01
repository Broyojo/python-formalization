"""Trace and profile functions and the hooks of asynchronous generators, Python/sysmodule.c: lean/PyLean/CoreLibs/Stf against the C functions.

Some cases call the functions as sys has them, with an audit hook that raises now and then; the trace and the profile function are read in C and taken away at once. In the other cases the function of the source runs in corelibs_sau_shim.c, and the test tells what the setters of Python/legacy_tracing.c and Python/ceval.c, which it calls, give back."""

import sys

import common
from corelibs_cln import build

shim = build("corelibs_sau_shim")
NULL = shim.NULL
FNS = ["call", "profile", "trace", "settrace", "settraceAll", "gettrace", "setprofile", "setprofileAll", "getprofile", "setHooks", "getHooks"]
REAL = {"settrace": sys.settrace, "settraceAll": sys._settraceallthreads, "setprofile": sys.setprofile, "setprofileAll": sys._setprofileallthreads, "setHooks": sys.set_asyncgen_hooks}
EVENTS = {"sys.settrace": "setTrace", "sys.setprofile": "setProfile", "sys.set_asyncgen_hook_firstiter": "setFirstiter", "sys.set_asyncgen_hook_finalizer": "setFinalizer"}
COUNT = {}
RESULT = {}
LOG = []
LABELS = []


class C:
    pass


class LongName_0123456789_0123456789_0123456789_0123456789_0123456789:
    pass


class MyError(Exception):
    pass


def label(o):
    for x, l in LABELS:
        if x is o:
            return l
    if o is NULL:
        return "NULL"
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o)
    return repr(o) if o is None or isinstance(o, (str, int)) else type(o).__name__


class Function:
    def __init__(self, answer):
        self.answer = answer

    def __call__(self, *args):
        LOG.append("%s %s" % (label(self), " ".join(map(label, args))))
        if isinstance(self.answer, BaseException):
            raise self.answer
        return self.answer


def frame():
    return sys._getframe()


def gen_case(rng):
    i = rng.randrange(11)
    fn = FNS[i]
    LABELS.clear()
    LOG.clear()

    def name(o, l):
        LABELS.append((o, "%s%d" % (l, len(LABELS))))
        return o

    def exc():
        return name(rng.choice([ValueError("v"), RuntimeError("r"), KeyboardInterrupt(), MyError("m"), StopIteration(1)]), "E")

    answer = rng.choice([None, None, "value", "function", "exception"])
    answer = name(object(), "A") if answer == "value" else name(Function(None), "F") if answer == "function" else exc() if answer == "exception" else None
    f = name(Function(answer), "F")
    others = [5, "text", 0, "", C(), LongName_0123456789_0123456789_0123456789_0123456789_0123456789()]

    def thing(call=0.6, nothing=0.25):
        r = rng.random()
        return f if r < call else None if r < call + nothing else rng.choice(others)

    fr = frame()
    LABELS.append((fr, "frame1"))
    arg = rng.choice([NULL, None, name(object(), "arg"), 3])
    what = rng.randrange(8) if rng.random() < 0.7 else 0
    a, kw = (f if i < 3 else thing()), NULL
    ftrace = rng.choice([NULL, f, name(Function(rng.choice([None, answer])), "G")])
    pick = lambda: NULL if rng.random() < 0.3 else name(Function(None), "S")
    trace, profile, first, last = pick(), pick(), pick(), pick()
    if i == 9:
        names = ["firstiter", "finalizer"]
        r = rng.random()
        if r < 0.9:
            n = rng.randrange(3)
            a = tuple(thing(0.65, 0.2) for _ in range(n))
            kw = {k: thing(0.65, 0.2) for k in names[n:] if rng.random() < 0.7}
        else:
            a = tuple(f for _ in range(rng.randrange(4)))
            kw = {k: f for k in rng.sample(["firstiter", "finalizer", "first", "FINALIZER", ""], rng.randrange(3))}
        kw = kw or rng.choice([NULL, {}])
    real = fn in REAL and rng.random() < 0.5
    fails = [exc() if rng.random() < 0.15 else None for _ in range(3)]
    if i == 9 and rng.random() < 0.15:
        fails = [None, exc(), rng.choice([None, exc()])]
    if real:
        trace, profile, first, last = NULL, NULL, *(name(Function(None), "S") if rng.random() < 0.6 else NULL for _ in range(2))
    c = {"mod": "corelibs", "fn": "stf." + fn, "real": real, "what": what, "a": [label(x) for x in a] if i == 9 else label(a), "kw": None if kw is NULL else [[k, label(v)] for k, v in kw.items()], "arg": label(arg), "fails": [e and label(e) for e in fails], "answer": label(answer),
         "ganswer": label(ftrace.answer) if ftrace is not NULL else "None", "ftrace": label(ftrace), "trace": label(trace), "profile": label(profile), "first": label(first), "last": label(last), "self": label(f)}
    c["types"] = [[label(x), type(x).__name__, callable(x)] for x in [f, None, *others]]
    calls = []

    def told(what, number, o):
        LOG.append("%s %d %s" % (what, number, label(o)))
        calls.append(0)
        return fails[len(calls) - 1]

    def audit(event, args):
        LOG.append(EVENTS[event])
        calls.append(0)
        if fails[len(calls) - 1]:
            raise fails[len(calls) - 1]

    if real:
        old = sys.get_asyncgen_hooks()
        sys.set_asyncgen_hooks(None if first is NULL else first, None if last is NULL else last)
        out, e, t, to, p, po = shim.real(REAL[fn], a if i == 9 else (a,), {} if kw is NULL else kw, [audit])
        first, last = (NULL if x is None else x for x in sys.get_asyncgen_hooks())
        sys.set_asyncgen_hooks(*old)
        r, ft, tail = -9, ftrace, ["%d %s %d %s" % (t, label(to), p, label(po))]
    else:
        r, out, e, ft, first, last = shim.traces(i, a, fr, what, arg, kw, (trace, profile, ftrace, first, last), told)
        tail = []
    if i == 10 and type(out).__name__ == "asyncgen_hooks":
        out = "new %s %s" % tuple(map(label, out)) if len(out) == 2 else "?"
    elif out is not None and out is not NULL:
        out = label(out)
    res = [str(r) if r != -9 else out if isinstance(out, str) else label(out), "-" if e is None else label(e), label(ft), label(first), label(last)] + tail + LOG
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += e is None
    RESULT[id(c)] = {"ok": res}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an exception
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
