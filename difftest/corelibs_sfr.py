"""Frames and threads, Python/sysmodule.c: lean/PyLean/CoreLibs/Sfr against the functions of sys.

Each case of _getframe() and _getframemodulename() runs in a new thread, so the test knows each frame: functions of several modules that call each other, straight or through C (map(), a generator, sorted(), exec()). An audit hook notes the event and raises now and then; corelibs_sau_shim.c puts it in and takes it away."""

import _thread
import sys
import threading

import common
from corelibs_cln import build

shim = build("corelibs_sau_shim")
NULL = shim.NULL
COUNT = {}
RESULT = {}
MAX = 2**31 - 1


class Box:
    pass


def module(name):
    """Functions whose globals are those of a module of this name, which can be missing or no str"""
    g = {"sys": sys}
    if name is not None:
        g["__name__"] = name[0]
    exec("""
def straight(box, rest):
    box.frames.append(sys._getframe())
    return rest[0](box, rest[1:])
def mapped(box, rest):
    box.frames.append(sys._getframe())
    return list(map(lambda x: rest[0](box, rest[1:]), [0]))[0]
def generator(box, rest):
    box.frames.append(sys._getframe())
    def g():
        box.frames.append(sys._getframe())
        yield rest[0](box, rest[1:])
    return next(g())
def key(box, rest):
    box.frames.append(sys._getframe())
    def k(x):
        box.frames.append(sys._getframe())
        box.value = rest[0](box, rest[1:])
        return 0
    sorted([0], key=k)
    return box.value
def last(box, rest):
    box.frames.append(sys._getframe())
    return box.call()
""", g)
    return g


NAMES = [("m",), ("pkg.mod",), ("__main__",), ("",), (None,), (5,), None]
MODULES = [module(n) for n in NAMES]
# How many frames a function makes, and where a frame that is not complete stands: behind a frame that C has called.
KINDS = {"straight": [0], "mapped": [0, 1], "generator": [0, 1], "key": [0, 1], "last": [0]}


def show(v):
    return "None" if v is None else "'%s'" % v if isinstance(v, str) else repr(v)


def error(e):
    return "%s: %s" % (type(e).__name__, e)


def refused(rng):
    return rng.choice([RuntimeError("r"), ValueError("v"), KeyboardInterrupt("k")]) if rng.random() < 0.12 else None


def in_thread(f):
    lock = _thread.allocate_lock()
    lock.acquire()
    res = []

    def run():
        try:
            res.append(f())
        finally:
            lock.release()

    _thread.start_new_thread(run, ())
    lock.acquire()
    return res[0]


def gen_case(rng):
    fn = rng.choice(["getframe", "getframe", "getframe", "moduleName", "moduleName", "moduleName", "currentFrames", "currentExceptions", "callTracing", "callTracing"])
    c = {"mod": "corelibs", "fn": "sfr." + fn, "frames": [], "depth": 0, "fail": None, "result": None, "error": None, "func": "", "args": ""}
    if fn in ("getframe", "moduleName"):
        res = frames(rng, fn, c)
    elif fn == "callTracing":
        res = tracing(rng, c)
    else:
        res = tables(rng, fn, c)
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += res[1] == "-"
    RESULT[id(c)] = {"ok": res}
    return c


def frames(rng, fn, c):
    kinds = [rng.choice(["straight", "straight", "mapped", "generator", "key"]) for _ in range(rng.randrange(4))] + ["last"]
    where = [rng.randrange(len(MODULES)) if rng.random() < 0.6 else 0 for _ in kinds]
    chain = [MODULES[w][k] for k, w in zip(kinds, where)]
    # The frames from the outermost on: those of in_thread(), which C has called, and then those of the functions.
    told = [[1, "__main__"], [0, "__main__"]] if __name__ == "__main__" else [[1, __name__], [0, __name__]]
    for k, w in zip(kinds, where):
        told += [[b, None if NAMES[w] is None else NAMES[w][0], NAMES[w] is None] for b in KINDS[k]]
    n = len(told)
    depth = rng.choice([0, 0, 1, 1, 2, 3, rng.randrange(n + 1), n - 1, n, n + 1, -1, -5, MAX, -MAX - 1])
    short = depth == 0 and rng.random() < 0.5
    fail = refused(rng)
    log = []

    def hook(event, args):
        if event.startswith("sys._getframe"):
            log.append((event, args))
            if fail:
                raise fail

    f = sys._getframe if fn == "getframe" else sys._getframemodulename
    args, kw = ((), None) if short else ((depth,), None) if fn == "getframe" or rng.random() < 0.5 else ((), {"depth": depth})
    box = Box()
    box.frames = []
    # shim.real() is C and has no frame.
    box.call = Call(f, args, kw or {}, [hook])

    def start():
        box.frames.append(sys._getframe())
        return chain[0](box, chain[1:])

    r, e = in_thread(start)[:2]
    # The frames that are known by their object: all but those of run() and of the lambda.
    lines = []
    i = 0
    known = {}
    for b, name, *lost in told:
        if b:
            lines.append([1000 + i, True, False, None])
        lines.append([i, False, True, "None" if lost and lost[0] else show(name)])
        i += 1
    k = 0
    flat = [None, "start"] + [x for kind in kinds for x in {"straight": ["f"], "mapped": ["f", None], "generator": ["f", "f"], "key": ["f", "f"], "last": ["f"]}[kind]]
    for j, x in enumerate(flat):
        if x:
            known[j] = box.frames[k]
            k += 1

    def label(o):
        for j, x in known.items():
            if x is o:
                return "frame %d" % j
        if o.f_code.co_name == "run":
            return "frame 0"
        # The lambda of mapped(): the frame whose f_back is known.
        for j, x in known.items():
            if o.f_back is x:
                return "frame %d" % (j + 1)
        return "?"

    c["frames"] = lines[::-1]
    c["depth"] = depth
    c["fail"] = fail and error(fail)
    out = "NULL" if r is NULL else label(r) if fn == "getframe" else show(r)
    notes = ["%s (O) %s" % (v, label(*a)) if fn == "getframe" else "%s i %d" % (v, *a) for v, a in log]
    res = [out, "-" if e is None else error(e)] + notes
    box.__dict__.clear()
    return res


class Call:
    """shim.real() with its arguments; the instance is called by C, so this makes no frame of Python."""
    def __new__(cls, *args):
        import functools
        return functools.partial(shim.real, *args)


def tracing(rng, c):
    seen = []

    def func(*a):
        seen.append(a)
        if fail:
            raise fail
        return value

    value, fail = rng.choice([None, 0, "x", 2.5]), refused(rng)
    args = rng.choice([(), (1,), (1, "a"), (None, 2, 3)])
    c["func"], c["args"] = "func", repr(args)
    if fail:
        c["error"] = error(fail)
    else:
        c["result"] = show(value)
    try:
        r, e = show(sys.call_tracing(func, args)), "-"
    except BaseException as x:
        r, e = "NULL", error(x)
    return [r, e] + ["func " + repr(a) for a in seen]


def tables(rng, fn, c):
    """Threads that wait, each in a function of its own, some while they handle an exception"""
    n = rng.choice([0, 0, 1, 2])
    go, ready = threading.Event(), threading.Semaphore(0)
    what = {}

    def wait(i, e):
        if e:
            try:
                raise e
            except Exception:
                what[_thread.get_ident()] = (sys._getframe(), e)
                ready.release()
                go.wait()
        else:
            what[_thread.get_ident()] = (sys._getframe(), None)
            ready.release()
            go.wait()

    ts = [threading.Thread(target=wait, args=(i, rng.choice([None, ValueError(i)]))) for i in range(n)]
    for t in ts:
        t.start()
    for t in ts:
        ready.acquire()
    me = _thread.get_ident()
    d = sys._current_frames() if fn == "currentFrames" else sys._current_exceptions()

    def inside(f, g):
        while f:
            if f is g:
                return True
            f = f.f_back
        return False

    what[me] = (sys._getframe(), None)
    ids = sorted(what)
    text = lambda f: "{" + ", ".join("%d: %s" % (i, f(k)) for i, k in enumerate(ids)) + "}"
    if fn == "currentFrames":
        c["result"] = text(lambda k: "in the function")
        r = text(lambda k: "in the function" if k in d and inside(d[k], what[k][0]) else "?")
    else:
        c["result"] = text(lambda k: show(what[k][1]))
        r = text(lambda k: show(d[k]) if d.get(k) is what[k][1] else "?")
    if len(d) != len(ids):
        r = "%d threads" % len(d)
    go.set()
    for t in ts:
        t.join()
    return [r, "-"]


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases without an exception
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
