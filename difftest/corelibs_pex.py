"""Printing an exception and leaving with SystemExit, Python/pythonrun.c: lean/PyLean/CoreLibs/Pex against the C functions.

The text of the functions is cut out of pythonrun.c as it is and compiled in corelibs_pex_shim.c with stand-ins for what they call, so that each call can fail. A third of the cases is the other kind, `real`: PyErr_Display(), PyErr_DisplayException(), PyErr_Print() and their kin of python3 itself, with a sys.stderr, a sys.excepthook and a module traceback of the test, which can be missing or fail, and with exceptions that have causes, contexts, cycles and tracebacks; what the file gets is compared. Before the cases, check() runs programs of their own (corelibs_pex_check.py): exit codes, and what comes on their stderr."""

import ctypes
import os
import re
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import SRC, build


def made():
    text = (SRC / "Python/pythonrun.c").read_text()
    m = re.search(r"^static int\nparse_exit_code\(.*?^void PyErr_DisplayException\(.*?^\}\n", text, re.M | re.S)
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "pex_source.h").write_text('#line %d "Python/pythonrun.c"\n%s' % (text.count("\n", 0, m.start()) + 1, m[0]))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_pex_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
FNS = ["parse", "handle", "exit", "invalid", "traceback", "fileline", "message", "print", "chained", "seen", "causecontext", "recursive", "display", "pydisplay", "displayexc", "pydisplayexc", "printex", "pyprintex", "print1", "pyprint"]
COUNT, WAYS, FAILED, RESULT, LOG, ANSWERS, NOW, NAMED, FIXED, NAMES_NOW = {}, {}, {}, {}, [], [], {}, {}, {}, {}


def hexed(t):
    return "s" + ",".join(str(ord(c)) for c in t)


def fixed(t, o):
    FIXED[id(o)] = t
    NAMED[t] = o
    return o


class Str(str):
    pass


class Plain:
    pass


class Int(int):
    pass


class Odd(Exception):
    pass


class Quit(SystemExit):
    pass


class Stop(KeyboardInterrupt):
    pass


class Deep(RecursionError):
    pass


class NoMem(MemoryError):
    pass


NAMED["NULL"], NAMED["None"] = NULL, None
FIXED[id(NULL)], FIXED[id(None)] = "NULL", "None"
CLASSES = [ValueError, KeyError, Odd, SyntaxError, RuntimeError, Deep, KeyboardInterrupt, Stop, SystemExit, Quit, MemoryError, NoMem, OverflowError, int, type(None), str, Plain]
for c in CLASSES:
    fixed("T" + c.__name__, c)
fixed("overflow", shim.OVERFLOW)
FILE, HOOK, PRINTER, NOTCALLABLE = fixed("file", Plain()), fixed("hook", lambda *a: None), fixed("printer", print), fixed("object", Plain())
INTS = [0, 1, 2, 3, 255, 256, -1, -2, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**32 - 1, 2**32, 2**32 + 7, -2**32, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64 - 1, 10**30, -10**30, 3 * 2**32 - 1, True, False, Int(5), Int(2**70), Int(-1)]
for i, x in enumerate(INTS):
    INTS[i] = x = int(str(int(x))) if type(x) is int and not -6 < x < 1025 else x
    fixed("i%d" % i, x)
TEXTS = ["", "msg", "two\nlines", "builtins", "__main__", "mod.sub", "\xe4\u03b2", "\udc80", "<string>", "a b"]
TEXTS = [fixed("x%d" % i, "".join(list(t)) if len(t) > 1 else t) for i, t in enumerate(TEXTS)] + [fixed("y%d" % i, Str(t)) for i, t in enumerate(["", "sub", "builtins"])]
OTHERS = [fixed("plain", Plain())]


def traceback_of(n):
    try:
        exec(compile("\n" * n + "1 / 0", "no file", "exec"), {})
    except ZeroDivisionError as e:
        return e.__traceback__


TBS = [fixed("tb%d" % i, traceback_of(i)) for i in range(3)]


def label(o):
    if id(o) in NAMES_NOW:
        return NAMES_NOW[id(o)]
    if id(o) in FIXED:
        return FIXED[id(o)]
    if type(o) is str:
        return hexed(o)
    raise AssertionError(repr(o))


def info(o):
    """What the model is told of an object: its checks of types and its fields"""
    exc = isinstance(o, BaseException)
    lab = lambda x: None if x is None else label(x)
    return [label(o), exc, isinstance(o, types.TracebackType), isinstance(o, KeyboardInterrupt), isinstance(o, SystemExit), isinstance(o, RuntimeError), isinstance(o, MemoryError), "T" + type(o).__name__, hexed(type(o).__name__ if type(o).__module__ == "builtins" else type(o).__name__), lab(o.__traceback__) if exc else None, lab(o.__cause__) if exc else None,
            lab(o.__context__) if exc else None, exc and o.__suppress_context__, callable(o), str(int(o)) if isinstance(o, int) else None, hexed(str.__str__(o)) if isinstance(o, str) else None]


def exceptions(rng, n, weird=True):
    """Some exceptions, with causes and contexts among them, cycles too"""
    some, odds = rng.choice, rng.random
    NAMES_NOW.clear()
    out = []
    for i in range(n):
        c = some([ValueError, KeyError, Odd, SyntaxError, RuntimeError, Deep] * 3 + [KeyboardInterrupt, Stop, SystemExit, Quit, MemoryError, NoMem]) if weird else some([ValueError, Odd, SyntaxError, KeyError])
        e = c("e%d" % i)
        NAMES_NOW[id(e)] = "e%d" % i
        out.append(e)
    for i, e in enumerate(out):
        # mostly a chain, sometimes any way
        nxt = out[i + 1] if i + 1 < n and odds() < 0.8 else some(out) if odds() < 0.3 else None
        if nxt is not None:
            if odds() < 0.5:
                e.__cause__ = nxt
                if odds() < 0.3:
                    e.__context__ = some(out) if nxt is not out[-1] else None
            else:
                setattr_context(e, nxt)
                e.__suppress_context__ = odds() < 0.15
        if odds() < 0.3:
            e.__traceback__ = some(TBS)
    return out


def setattr_context(e, c):
    e.__context__ = c


ALWAYS = {"writestring", "write", "print", "setsys", "audit", "flush", "traceback", "enter", "newset", "idof", "add", "contains"}
SILENT = {"fflush", "cstderr", "sysstderr", "dump", "settraceback", "unraisable", "leave"}


def usual(name, a):
    some, odds = NOW["rng"].choice, NOW["rng"].random
    if name in ALWAYS:
        return NULL, 1
    if name == "attr":
        if a[1] == "code":
            return some(INTS * 2 + [None] * 12 + TEXTS + OTHERS + NOW["excs"]), 1
        if a[1] == "filename":
            return some(TEXTS + [None] * 6 + INTS[:3] + OTHERS), 1
        return some(TEXTS + TEXTS[3:6] * 4 + INTS[:2]), 1
    if name == "qualname":
        return some(TEXTS + INTS[:2]), 1
    if name == "str":
        return some(TEXTS + INTS[:1]), 1
    if name == "strof":
        return some(TEXTS), 1
    if name == "sys":
        if a[0] == "stderr":
            return (FILE, 1) if odds() < (0.3 if ("print", 0) in NOW["fails"] else 0.75) else some([(NULL, 0), (None, 1)])
        return (HOOK, 1) if odds() < 0.8 else some([(NULL, 0), (None, 1)])
    if name == "optattr":
        return (INTS[0], 1) if odds() < 0.5 else (NULL, 0)
    if name == "import":
        return (PRINTER if odds() < 0.9 else NOTCALLABLE), 1
    if name == "one":
        return (None, 1) if odds() < 0.5 else (NULL, 0)
    if name == "hook":
        return (None, 1) if odds() < 0.6 else (NULL, 0)
    raise AssertionError(name)


def told(name, args, exc):
    words = [hexed(a) if name in ("fflush",) and False else a if name == "fflush" else label(a) if not (type(a) is str and id(a) not in FIXED) else hexed(a) for a in args]
    if name in SILENT:
        LOG.append("%s(%s)" % (name, " ".join(words)))
        return NULL, 0, exc
    LOG.append("%s(%s)" % (name, " ".join([*words, label(exc)])))
    n = NOW["nth"].get(name, 0)
    NOW["nth"][name] = n + 1
    fail = NOW["fails"].get((name, n))
    o, k = usual(name, args)
    if fail is None and name in ("one", "hook") and o is NULL:
        fail = NOW["rng"].choice(NOW["excs"])
    if fail is not None:
        o, k, exc = NULL, 0 if name in ALWAYS else -1, fail
        w = NOW["fn"], name
        FAILED[w] = FAILED.get(w, 0) + 1
    ANSWERS.append([label(o), k, label(exc)])
    return o, k, exc


OUTSIDE = {"parse": [], "handle": ["attr", "sys", "write", "print"], "invalid": ["writestring"], "traceback": ["traceback"], "fileline": ["optattr", "attr", "strof", "write"], "message": ["attr", "writestring", "write", "qualname", "str"], "chained": ["enter", "writestring"], "seen": ["idof", "contains"]}
OUTSIDE["exit"] = OUTSIDE["handle"]
OUTSIDE["print"] = OUTSIDE["invalid"] + OUTSIDE["traceback"] + OUTSIDE["fileline"] + OUTSIDE["message"]
OUTSIDE["causecontext"] = OUTSIDE["print"] + ["idof", "contains", "add", "enter"]
OUTSIDE["recursive"] = OUTSIDE["causecontext"]
OUTSIDE["display"] = OUTSIDE["displayexc"] = OUTSIDE["recursive"] + ["import", "newset", "flush"] * 2
OUTSIDE["pydisplay"] = OUTSIDE["pydisplayexc"] = OUTSIDE["display"] + ["sys"] * 3
OUTSIDE["printex"] = OUTSIDE["pydisplay"] + ["setsys", "audit", "hook"] * 4 + OUTSIDE["handle"]
OUTSIDE["pyprintex"] = OUTSIDE["print1"] = OUTSIDE["pyprint"] = OUTSIDE["printex"]


def gen_case(rng):
    return real(rng) if rng.random() < 0.33 else cut(rng)


def cut(rng):
    some, odds = rng.choice, rng.random
    fn = rng.choices(FNS, [3, 8, 4, 2, 2, 4, 9, 6, 3, 2, 5, 6, 8, 5, 3, 3, 14, 3, 3, 3])[0]
    excs = exceptions(rng, some([1, 1, 2, 3, 4]))
    NOW.clear()
    NOW.update(nth={}, fails={}, rng=rng, fn=fn, excs=excs)
    LOG.clear()
    ANSWERS.clear()
    leaves = fn in ("handle", "exit") or fn in ("printex", "pyprintex", "print1", "pyprint") and odds() < 0.15
    v = excs[0]
    if leaves and odds() < 0.8:
        v = some([SystemExit, Quit])("leaves")
        NAMES_NOW[id(v)] = "v"
    if fn in ("print", "causecontext", "recursive", "display", "pydisplay", "displayexc", "pydisplayexc", "chained", "invalid") and (fn == "invalid" or odds() < 0.12):
        v = some([INTS[0], None, TEXTS[1], OTHERS[0]])
    if OUTSIDE[fn] and odds() < 0.5:
        for _ in range(some([1, 1, 2])):
            NOW["fails"][some(OUTSIDE[fn]), some([0, 0, 0, 1, 2, 3])] = some(excs)
    if fn in ("printex", "pyprintex", "print1", "pyprint") and odds() < 0.3:
        # the failures on the way that the function takes itself
        NOW["fails"] = {(some(["audit", "audit", "hook", "setsys"]), some([0, 0, 0, 1, 2, 3])): some(excs)}
    elif fn in ("printex", "pyprintex", "print1", "pyprint") and odds() < 0.45:
        # the calls far inside, each one as often as another, without the module traceback
        NOW["fails"] = {("one", 0): some(excs), (some(["import", "hook"]), 0): some(excs), (some(sorted(set(OUTSIDE[fn]))), some([0, 0, 1])): some(excs)}
    a = b = c = d = NULL
    n = 0
    seen = NULL
    if fn == "parse":
        a = some(INTS + [None] * 3 + TEXTS[:3] + OTHERS)
    elif fn not in ("handle", "exit", "printex", "pyprintex", "print1", "pyprint"):
        a, b = FILE, v
    if fn == "message":
        c = some(CLASSES)
        if odds() < 0.05:
            b = None
    if fn == "chained":
        c, d = some(["message\n", "another"]), "tag"
    if fn in ("display", "pydisplay"):
        c, d = some([NULL, OTHERS[0]]), some([NULL, None, *TBS, *TBS, OTHERS[0]])
    if fn in ("printex", "pyprintex"):
        n = some([0, 1, 1, 2, -1])
    if fn in ("chained", "seen", "causecontext", "recursive"):
        seen = NULL if odds() < 0.1 and fn in ("recursive", "chained") else tuple(e for e in excs if odds() < (0.5 if fn == "seen" else 0.15))
    exc = NULL
    if fn in ("handle", "exit", "printex", "pyprintex", "print1", "pyprint"):
        exc = v if odds() < 0.95 else NULL
    elif fn == "parse":
        exc = some([NULL, NULL, excs[0]])
    inspect = int(odds() < 0.1)
    # the fields of the exceptions as they are before the call
    objects = [x for x in [*excs, v, *NAMED.values()]]
    infos = {}
    for o in objects:
        if o is not NULL:
            infos[label(o)] = info(o)
    case = {"mod": "corelibs", "fn": "pex." + fn, "args": [label(x) if x is NULL or id(x) in FIXED or id(x) in NAMES_NOW else hexed(x) for x in (a, b, c, d)], "n": n, "inspect": inspect, "seen": None if seen is NULL else [label(x) for x in seen], "exc": label(exc)}
    r, more, left, interrupted, set_, how = shim.run(FNS.index(fn), a, b, c, d, n, inspect, seen, exc, told)
    case["answers"] = [list(x) for x in ANSWERS]
    ids = {id(o): label(o) for o in objects}
    out = [str(r), str(more), how, label(left), str(interrupted), "NULL" if set_ is NULL else " ".join(sorted(ids[x] for x in set_))] + list(LOG)
    used = set(re.findall(r"[^\s()]+", " ".join(case["args"] + out + [w for x in case["answers"] for w in (x[0], x[2])] + (case["seen"] or []))))
    used |= {infos[w][k] for w in used if w in infos for k in (9, 10, 11) if infos[w][k]} | {e for e in infos if e[0] == "e"}
    case["infos"] = [infos[w] for w in sorted(used) if w in infos]
    last = [x.split("(")[0] for x in LOG if not x.startswith(("leave", "fflush"))]
    good = not NOW["fails"] or "fail" not in str(r)
    return finish(case, out, fn, "%s %s" % (how, r) if fn not in ("parse", "handle", "exit") else how, last[-1] if last else "nothing")


def finish(case, out, *way):
    RESULT[id(case)] = {"ok": out}
    COUNT[way[0]] = COUNT.get(way[0], 0) + 1
    WAYS[way] = WAYS.get(way, 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


# ---- python3 itself

api = ctypes.pythonapi
api.PyTraceBack_Print.argtypes = [ctypes.py_object, ctypes.py_object]
SAVED = tempfile.TemporaryFile()


class File:
    def __init__(self, failat):
        self.parts, self.failat, self.n = [], failat, 0

    def write(self, t):
        self.n += 1
        if self.failat and self.n > self.failat:
            raise OSError("no more")
        self.parts.append(str(t))

    def flush(self):
        LOG.append("flush(file)")


def words_of(rng):
    return rng.choice(["", "msg", "two\nlines", "\xe4", "a: b", "{x}"])


def real(rng):
    some, odds = rng.choice, rng.random
    LOG.clear()
    excs = exceptions(rng, some([1, 2, 2, 3, 4]), weird=False)
    texts = {}
    for i, e in enumerate(excs):
        w = words_of(rng)
        if odds() < 0.15:
            # a class of its own, whose str() may fail
            fails = odds() < 0.5
            name, mod = some(["Own", "Own.In", "K"]), some(["builtins", "__main__", "pack.mod", 5, ""])
            c = type("Own", (Exception,), {"__str__": (lambda s: 1 / 0) if fails else (lambda s, w=w: w), "__module__": mod, "__qualname__": name})
            new = c()
            new.__cause__, new.__context__, new.__suppress_context__, new.__traceback__ = e.__cause__, e.__context__, e.__suppress_context__, e.__traceback__
            for x in excs:
                if x.__cause__ is e:
                    keep = x.__suppress_context__
                    x.__cause__ = new
                    x.__suppress_context__ = keep
                if x.__context__ is e:
                    x.__context__ = new
            if new.__cause__ is e:
                new.__cause__ = new
            if new.__context__ is e:
                new.__context__ = new
            new.__suppress_context__ = e.__suppress_context__
            del NAMES_NOW[id(e)]
            NAMES_NOW[id(new)] = "e%d" % i
            excs[i] = e = new
            texts["e%d.str" % i] = None if fails else hexed(w)
            texts["C%d.__module__" % i] = hexed(mod) if type(mod) is str else None
            texts["C%d.qualname" % i] = hexed(name)
        else:
            e.args = (w,)
            texts["e%d.str" % i] = hexed(str(e)) if not isinstance(e, SyntaxError) else None
            if isinstance(e, SyntaxError):
                e.msg, e.filename = w, some([None, "f.py", "\xe4.py"])
                e.lineno = some([None, 3])
                texts["e%d.str" % i] = hexed(str(e))
                texts["e%d.filename" % i] = hexed(e.filename) if e.filename else "None"
            texts["C%d.__module__" % i] = hexed(type(e).__module__)
            texts["C%d.qualname" % i] = hexed(type(e).__qualname__)
    v = excs[0]
    what = some(["display", "display", "displayexc", "print", "print", "printex"])
    if what in ("display", "displayexc") and odds() < 0.15:
        v = some([INTS[0], None, TEXTS[1], OTHERS[0]])
    failat = some([1, 2, 3, 5, 8, 12]) if odds() < 0.25 else 0
    if failat:
        for e in excs:
            e.__traceback__ = None
    tb = some([NULL, None, *TBS, OTHERS[0]]) if what == "display" and not failat else NULL
    file = File(failat)
    for i, t in enumerate(TBS):
        f = File(0)
        api.PyTraceBack_Print(t, f)
        texts["tb tb%d" % i] = hexed("".join(f.parts))
    infos = [info(o) for o in [*excs, INTS[0], None, TEXTS[1], OTHERS[0], *TBS]]
    for i, e in enumerate(excs):
        infos[i][7] = "C%d" % i
    infos[len(excs)][8] = hexed("int")
    stderr_ = some(["file"] * 8 + ["None", "missing"])
    hook = some(["returns", "fails", "fails", "missing", "missing"] if not failat else ["returns", "missing"]) if what.startswith("print") else "missing"
    tbmod = some(["none", "none", "none", "object", "fails", "printer"])
    n = some([0, 1, 2]) if what == "printex" else 1
    raised = KeyError("of the hook")
    NAMES_NOW[id(raised)] = "raised"
    infos.append(info(raised))
    infos[-1][7] = "CR"
    texts.update({"raised.str": hexed(str(raised)), "CR.__module__": hexed("builtins"), "CR.qualname": hexed("KeyError")})
    arg = label

    def hooked(t, e, b):
        LOG.append("hook(hook %s %s %s)" % ("C%d" % excs.index(e) if type(e) is t else "?", label(e), label(b)))
        if hook == "fails":
            raise raised

    def printer(e):
        LOG.append("one(%s %s)" % (tbmod, label(e)))
        if tbmod == "fails":
            raise OSError("traceback")
    case = {"mod": "corelibs", "fn": "pex.real", "what": what, "args": [label(v), label(tb)], "n": n, "inspect": 0, "stderr": stderr_, "hook": hook, "tbmod": tbmod, "failat": failat, "texts": [[k, x] for k, x in texts.items()], "infos": infos}
    old = sys.stderr, sys.excepthook, sys.modules.get("traceback")
    names = ("last_exc", "last_type", "last_value", "last_traceback")
    SAVED.seek(0)
    SAVED.truncate()
    fd = os.dup(2)
    try:
        sys.stderr.flush()
        os.dup2(SAVED.fileno(), 2)
        for k in names:
            sys.__dict__.pop(k, None)
        sys.modules["traceback"] = None if tbmod == "none" else types.SimpleNamespace(_print_exception_bltin=printer if tbmod != "object" else 5)
        if stderr_ == "missing":
            del sys.stderr
        else:
            sys.stderr = file if stderr_ == "file" else None
        if hook == "missing":
            del sys.excepthook
        else:
            sys.excepthook = hooked
        if what in ("display", "displayexc"):
            clean = shim.real_display(None, v, 0 if what == "displayexc" else None if tb is NULL else tb)
        else:
            clean = shim.real_print(v, -1 if what == "print" else n)
    finally:
        os.dup2(fd, 2)
        os.close(fd)
        sys.stderr, sys.excepthook, sys.modules["traceback"] = old
    last = ["setsys(%s %s)" % (hexed(k), label(x) if not isinstance(x, type) else "C%d" % excs.index(v) if x is type(v) else "?") for k in names if k in sys.__dict__ for x in [sys.__dict__[k]]]
    SAVED.seek(0)
    lost = SAVED.read().decode("utf8", "backslashreplace").count("lost sys.stderr\n")
    if raised.__traceback__:
        # the hook is a function of Python, so its exception has a traceback
        f = File(0)
        api.PyTraceBack_Print(raised.__traceback__, f)
        case["texts"].append(["tb tbr", hexed("".join(f.parts))])
        infos[-1][9] = "tbr"
    for e in [*excs, raised]:
        e.__traceback__ = e.__cause__ = None
        setattr_context(e, None)
    case["infos"] = infos
    return finish(case, [hexed("".join(file.parts)), str(lost), "NULL" if clean else "set", *last, *LOG], "real", what, "lost" if lost else "text" if file.parts else "nothing")


def check():
    """Programs of their own: exit codes and stderr"""
    child([str(Path(__file__).with_name("corelibs_pex_check.py"))], "the programs have ended")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases of each function; the calls that fail in few of them; how often each end comes after its last call
        print(dict(sorted(COUNT.items())))
        print({"%s %s" % (k, w): "%d of %d" % (FAILED.get((k, w), 0), COUNT[k]) for k in COUNT if k != "real" for w in sorted(set(OUTSIDE[k])) if FAILED.get((k, w), 0) * 1000 < 1.5 * COUNT[k]})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1])})
