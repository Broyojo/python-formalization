"""Lazy import objects, Objects/lazyimportobject.c: lean/PyLean/CoreLibs/Lzo against the C functions.

corelibs_lzo_shim.c includes the file as it is, with stand-ins for the functions that it calls, so that each call can fail. A third of the cases is the other kind, `real`: lazy imports of python3 itself, made by _PyLazyImport_New(), with an __import__() and objects of the test, and their repr(), their attributes, resolve() and the use as a global name; there the model gets the answers of these Python functions only, and everything else works. Before the cases, check() uses the statement `lazy import` in a python3 of its own (corelibs_lzo_check.py)."""

import builtins
import ctypes
import sys
import types
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import build

shim = build("corelibs_lzo_shim")
NULL = shim.NULL
FNS = ["new", "loaded", "lazyfrom", "path", "name", "repr", "getattro", "isresolving", "isactive", "result", "replay", "cause", "resolve", "load", "method", "child", "replace", "reify"]
COUNT, WAYS, FAILED, RESULT, LOG, ANSWERS, NOW, NAMED, INFO = {}, {}, {}, {}, [], [], {}, {}, {}
KEEP = []


def named(t, o, **info):
    NAMED[id(o)] = t
    KEEP.append(o)
    INFO[t] = {"module": isinstance(o, types.ModuleType), "exact": type(o) is types.ModuleType, "dict": "d:" + t, "exception": isinstance(o, Exception), "chained": isinstance(o, BaseException) and bool(o.__cause__ or o.__context__ or o.__suppress_context__), "text": hexed(str.__str__(o)) if isinstance(o, str) else None, "space": "dict" if type(o) is dict else "readOnly" if isinstance(o, types.MappingProxyType) or type(o) is object else "mapping", "file": None, "func": None, "first": 0, **info}
    return o


def hexed(t):
    return "s" + ",".join(str(ord(c)) for c in t)


class Sub(types.ModuleType):
    pass


class Str(str):
    pass


class Space(dict):
    pass


def chained(e, **kw):
    for k, v in kw.items():
        setattr(e, k, v)
    return e


NAMED[id(NULL)], NAMED[id(None)] = "NULL", "None"
INFO["None"] = {**{k: False for k in ("module", "exact", "exception", "chained")}, "dict": "d:None", "text": None, "space": "readOnly", "file": None, "func": None, "first": 0}
MODULES = [named("M%d" % i, types.ModuleType("m%d" % i)) for i in range(4)] + [named("Sub", Sub("x"))]
for m in MODULES:
    NAMED[id(m.__dict__)] = "d:" + NAMED[id(m)]
    INFO["d:" + NAMED[id(m)]] = {**INFO["M0"], "module": False, "exact": False, "space": "dict"}
OTHERS = [named("plain", object()), named("strsub", Str("a")), named("namespace", types.SimpleNamespace())]
EXCS = [named("ValueError", ValueError("v")), named("ImportErr", ImportError("i")), named("KeyErr", KeyError("k")), named("Interrupt", KeyboardInterrupt()), named("Caused", chained(ValueError("c"), __cause__=KeyError())), named("InContext", chained(KeyError("c"), __context__=KeyError())), named("FromNone", chained(ImportError("c"), __suppress_context__=True))]
ERROR, CAUSE = named("ERROR", TypeError("set by the function")), named("CAUSE", ImportError("cause"))
SYSMODULES, BUILTINS, BUILTINS2, GLOBALS, IMPORT, HOOK = named("sys.modules", {}), named("builtins", {}), named("builtins2", {}), named("globals", {}), named("import", object()), named("hook", object())
NOTES = named("notes", [])
SPACES = [GLOBALS, named("proxy", types.MappingProxyType({})), named("custom", Space()), named("noSpace", object()), MODULES[1].__dict__]
TUPLES = [named("t0", ()), named("t1", ("b",)), named("t2", ("b", "c")), named("t3", ("*",)), named("t4", (Str("b"),))]
SPEC = named("spec", types.SimpleNamespace())


def coded(i, name, file, first):
    c = compile("x = 1\n" * 3, "f", "exec").replace(co_filename=file, co_name=name, co_firstlineno=first)
    return named("c%d" % i, c, file=hexed(file), func=hexed(name), first=first)


CODES = [coded(0, "<module>", "/a/b.py", 1), coded(1, "f", "x\xe4.py", 10), coded(2, "g\0h", "y.py", 5), coded(3, "<module>", "a\udc80.py", 2), coded(4, "a\ud800", "z\0z.py", 2)]
NAMES = ["a", "a.b", "a.b.c", "b", "pkg.mod", "x..y", ".a", "a.", "", "\xe4.\u03b2", "a\udc80.b", "n\0l", "a.b.c.d", "it's", "M1.b", "\U0001f40d.y"]
ATTRS = ["b", "c", "mod", "x", "__path__", "\u03b2", "\udc80", "a b", "d", ""]


def label(o):
    if id(o) in NAMED:
        return NAMED[id(o)]
    if isinstance(o, str):
        return hexed(str.__str__(o))
    if type(o) is tuple and len(o) == 1:
        return "one:" + hexed(o[0])
    k = shim.number(o)
    assert k >= 0, o
    return "z%d" % k


def whole(o):
    f = shim.fields(o)
    if f is None:
        return label(o)
    # the model tells a str by its characters, a str of a subclass too
    text = lambda x: hexed(str.__str__(x)) if isinstance(x, str) else label(x)
    return "(%d %s %s %s %s %d %d)" % (f[0], label(f[1]), text(f[2]) if isinstance(f[2], str) else whole(f[2]), text(f[3]), label(f[4]), f[5], f[6])


def put(b, f, a, c, i):
    z = shim.put(b, f, a, c, i)
    NOW["lazy"].append(["z%d" % shim.number(z), label(b), label(f), label(a), label(c), i])
    return z


ONE = {"str", "find", "utf8", "enter", "newset", "setadd", "discard", "tuple", "tail", "new"}


def usual(name, a):
    """What the case says that a call gives: an object, a number"""
    some, odds = NOW["rng"].choice, NOW["rng"].random
    if name in ONE:
        return NULL, 1
    if name == "item":
        NOW["last"] = a[1]
        if a[1] == "__import__":
            return (NOW["f"], 1) if odds() < 0.97 else (NULL, 0)
        if a[0] is not SYSMODULES:
            return (NOW["current"], 1) if odds() < 0.8 else (NULL, 0)
        same = a[1] in NOW["seen"]
        m = NOW["seen"].setdefault(a[1], some(MODULES * 5 + OTHERS) if odds() < 0.85 else NULL)
        if same and odds() < 0.05:
            m = some(MODULES + [NULL])
        return m, int(m is not NULL)
    if name == "attr":
        if a[1] == "__notes__":
            return (NOTES, 1) if odds() < 0.5 else (NULL, 0)
        return (SPEC, 1) if odds() < 0.7 else (NULL, 0)
    if name == "dictitem":
        if odds() < 0.12:
            return NULL, 0
        if a[1] == "__name__":
            return (NOW["last"] if odds() < 0.9 else some([NOW["last"] + "x", OTHERS[1], OTHERS[0]])), 1
        return (some(MODULES + OTHERS + ["text", NOW["spare"]]) if odds() < 0.9 else NOW["spare"]), 1
    if name in ("isinitializing", "clearsub"):
        return NULL, 1 if odds() < 0.1 else 0
    if name in ("contains", "notescontain", "discardlazy", "replaceif"):
        return NULL, some([0, 1])
    if name == "setitem":
        return NULL, 0
    if name == "generic":
        return (some([OTHERS[0], "v"]) if odds() < 0.5 else NULL), 0
    if name in ("import", "importfrom"):
        return (some(MODULES * 2 + OTHERS + ["text", NOW["spare"]]) if odds() < 0.93 else NOW["spare"]), 0
    if name == "importerror":
        return CAUSE, 0
    if name == "repr":
        return repr(str.__str__(a[0])) if isinstance(a[0], str) else "<odd>", 0
    return NULL, 0


def told(name, args, exc):
    if name == "error" and type(args[1]) is not str:
        raise AssertionError
    words = [str(a) if isinstance(a, int) else a.__name__ if isinstance(a, type) else label(a) for a in args]
    LOG.append("%s(%s) %s" % (name, " ".join(words), label(exc)))
    n = NOW["nth"].get(name, 0)
    NOW["nth"][name] = n + 1
    fail = NOW["fails"].get((name, n))
    o, k = usual(name, args)
    if name == "utf8" and fail is None:
        try:
            args[0].encode()
        except UnicodeEncodeError:
            fail = EXCS[0]
    if fail is not None:
        o, k, exc = NULL, 0 if name in ONE else -1, fail
        w = NOW["fn"], name
        FAILED[w] = FAILED.get(w, 0) + 1
    elif name in ("error", "cycle"):
        exc = ERROR
    ANSWERS.append([name, label(o), k, label(exc)])
    return o, k, exc


OUTSIDE = {"path": ["enter", "find", "str"], "new": ["new"], "loaded": ["item", "attr", "isinitializing", "dictitem"], "cause": ["str", "utf8", "find", "enter", "attr", "notescontain", "importerror", "str"]}
OUTSIDE["name"] = OUTSIDE["path"]
OUTSIDE["repr"] = OUTSIDE["path"] + ["str"]
OUTSIDE["getattro"] = OUTSIDE["path"] + ["generic", "repr", "generic"]
OUTSIDE["lazyfrom"] = OUTSIDE["loaded"] + ["new"]
OUTSIDE["replay"] = ["enter", "importfrom"]
OUTSIDE["load"] = ["enter", "newset", "setadd", "tuple", "item", "str", "find", "import", "import", "contains", "clearsub", "discardlazy", "discard", "importfrom", "dictitem"] + OUTSIDE["cause"]
OUTSIDE["resolve"] = OUTSIDE["method"] = OUTSIDE["load"]
OUTSIDE["child"] = OUTSIDE["load"] + ["new", "new", "str", "find"]
OUTSIDE["replace"] = ["find", "tail", "str", "item", "replaceif"]
OUTSIDE["reify"] = OUTSIDE["load"] + ["replaceif", "replaceif", "setitem", "tail", "item"]
OUTSIDE["result"] = ["enter", "import"]


# Calls that fail seldom by themselves: in these functions the cases lead to them.
SELDOM = {"method": ["importerror", "notes"], "load": ["contains", "dictitem", "notes"], "reify": ["dictitem", "tail", "notes", "contains", "importerror"], "child": ["attr", "notes", "contains", "dictitem"], "resolve": ["contains", "attr", "notes"]}


def gen_case(rng):
    return real(rng) if rng.random() < 0.33 else cut(rng)


def cut(rng):
    some, odds = rng.choice, rng.random
    fn = rng.choices(FNS, [3, 5, 3, 2, 2, 2, 3, 1, 1, 1, 3, 5, 14, 2, 1, 8, 5, 10])[0]
    shim.reset()
    NOW.clear()
    NOW.update(nth={}, fails={}, lazy=[], seen={}, rng=rng, last="", fn=fn)
    LOG.clear()
    ANSWERS.clear()
    name = some(NAMES) if odds() < 0.7 else ".".join(some(["a", "b", "mod", "M1"]) for _ in range(rng.randrange(1, 5)))
    plain = odds() < 0.5
    attr = some([NULL, NULL, TUPLES[0]]) if plain else some(TUPLES + ["b", Str("b")])
    # a failure that needs a special way to it
    seldom = some(SELDOM[fn]) if fn in SELDOM and odds() < 0.15 else None
    if seldom in ("contains", "dictitem", "attr"):
        name, plain, attr = some(["a.b", "a.b.c", "pkg.mod", "M1.b"]), True, some([NULL, NULL, TUPLES[0]])
    if seldom == "tail":
        name, plain, attr = some(["a.b", "a.b.c", "M1.b", "pkg.mod"]), False, some([TUPLES[1], TUPLES[2], "b"])
    if seldom == "notes":
        name, plain = some(["a", "b"]), True
    if odds() < 0.08:
        name = Str(name)
    b = BUILTINS if odds() < 0.8 or seldom else BUILTINS2
    code, off = (some(CODES[:3] if odds() < 0.9 else CODES), some([0, 1, 7])) if odds() < 0.8 or seldom in ("importerror", "notes") else some([(NULL, -1), (CODES[0], -1), (NULL, 3)])
    root = put(b, name, attr, code, off)
    NOW["spare"] = put(b, some(NAMES[:4]), some([NULL, TUPLES[1]]), NULL, -1)
    z = root
    for _ in range(0 if plain and (seldom or odds() < 0.8) else some([1, 1, 1, 2, 3])):
        if fn == "child":
            break
        k = some(ATTRS)
        z = put(NULL, z, Str(k) if odds() < 0.05 else k, *((code, off) if odds() < 0.7 else (NULL, -1)))
    NOW["f"] = IMPORT if seldom else some([IMPORT, IMPORT, HOOK])
    here = z if odds() < 0.8 else some([OTHERS[0], root])
    NOW["current"] = here
    if fn in OUTSIDE and odds() < (0.15 if fn == "loaded" else 0.45):
        for _ in range(some([1, 1, 2])):
            NOW["fails"][some(OUTSIDE[fn]), some([0, 0, 0, 1, 2])] = some(EXCS)
    if seldom:
        NOW["fails"] = {("attr" if seldom == "notes" else seldom, 0): some([EXCS[0], EXCS[3], EXCS[3]]) if seldom in ("dictitem", "attr") else some(EXCS)}
        if seldom in ("importerror", "notes"):
            NOW["fails"]["import", 0] = some(EXCS[:4] if seldom == "importerror" else EXCS[4:])
    a = bb = c = d = NULL
    n = 0
    frame = some([NULL, CODES[0], CODES[1]])
    if fn == "new":
        bb = some([name, name, name, z, NULL, OTHERS[0], OTHERS[1]])
        c = some(ATTRS + [OTHERS[1]]) if bb is z else some([NULL, None, "b"] + TUPLES + [OTHERS[0], OTHERS[1], NOW["spare"]])
        if bb is z and odds() < 0.1:
            c = OTHERS[0]
        a = NULL if bb is z else b
    elif fn == "loaded":
        a, bb = name, some(ATTRS + ["__name__"])
    elif fn == "lazyfrom":
        a = some(ATTRS)
    elif fn == "getattro":
        a = some(ATTRS + OTHERS[:2])
    elif fn == "result":
        a = some([NULL, root, NOW["spare"], MODULES[0], "text", OTHERS[0]])
    elif fn == "replay":
        a = some(MODULES)
    elif fn == "method":
        a = some([NULL, OTHERS[0]])
    elif fn == "child":
        # the names that _PyImport_TryLoadLazySubmodule() asks for begin like the declaration
        parts = name.split(".")
        a = ".".join(parts[:rng.randrange(1, len(parts) + 1)]) if odds() < 0.8 else some(NAMES)
    elif fn == "replace":
        a = name.rsplit(".")[-1] if odds() < 0.75 else some(ATTRS)
        m = some(MODULES)
        NOW["seen"][name.rpartition(".")[0]] = m
        bb, c, d = m.__dict__ if odds() < 0.8 else some(SPACES), MODULES[0], some([OTHERS[0], "v"])
        NAMED.setdefault(id(bb), label(bb))
    elif fn == "reify":
        a, bb = (name.rsplit(".")[-1] if odds() < 0.5 or seldom == "tail" else some(ATTRS)), GLOBALS if seldom == "tail" else some([GLOBALS, GLOBALS] + SPACES)
    elif fn in ("resolve", "isactive"):
        n = some([0, 1])
    held = NULL if odds() < 0.5 or seldom else tuple(x for x in (root, NOW["spare"], z) if odds() < (0.5 if fn == "isresolving" else 0.08))
    exc = some(EXCS) if fn == "cause" and odds() < 0.93 or odds() < 0.02 else NULL
    env = (SYSMODULES if odds() < 0.97 else NULL, GLOBALS if odds() < 0.9 else NULL, IMPORT, BUILTINS, frame, some([0, 4]))
    case = {"mod": "corelibs", "fn": "lzo." + fn, "z": label(z), "args": [label(x) for x in (a, bb, c, d)], "n": n, "env": [label(x) for x in env[:5]] + [env[5]], "held": None if held is NULL else sorted({shim.number(x) for x in held}), "exc": label(exc), "lazy": NOW["lazy"]}
    out, more, left, set_, sub = shim.run(FNS.index(fn), z, a, bb, c, d, n, env, held, exc, told)
    case["answers"] = [list(x) for x in ANSWERS]
    first = whole(out)
    active = [i for i in range(len(NOW["lazy"])) if shim.fields([root, NOW["spare"]][i] if i < 2 else z if i == len(NOW["lazy"]) - 1 else root)[6]]
    r = [first, str(more) if isinstance(more, int) else label(more), label(left), "NULL" if set_ is NULL else str(sorted({shim.number(x) for x in set_})), str(sub), str(0 in active)] + list(LOG)
    return finish(case, r, first not in ("NULL",) or fn in ("isresolving", "isactive", "replace", "cause"))


def finish(case, r, good):
    words = set(" ".join([case["z"], *case["args"], *map(str, case["env"]), case["exc"], *(str(x) for l in case["lazy"] for x in l), *(str(x) for a in case["answers"] for x in a)]).split())
    words |= {"d:" + w for w in words}
    case["infos"] = [[k, *(INFO[k][f] for f in ("module", "exact", "dict", "exception", "chained", "text", "space", "file", "func", "first"))] for k in sorted(words) if k in INFO]
    RESULT[id(case)] = {"ok": r}
    k = COUNT.setdefault(case["fn"][4:], [0, 0])
    k[0] += 1
    k[1] += good
    log = [x.split("(")[0] for x in r[6:] if not x.startswith("leave") and not x.startswith("discard(")]
    w = case["fn"][4:], "value" if good else r[0], log[-1] if log else "nothing"
    WAYS[w] = WAYS.get(w, 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


# ---- lazy imports of python3 itself

api = ctypes.pythonapi
api._PyLazyImport_New.argtypes, api._PyLazyImport_New.restype = [ctypes.c_void_p, ctypes.py_object, ctypes.py_object, ctypes.py_object], ctypes.py_object
projection = ctypes.PYFUNCTYPE(ctypes.py_object, ctypes.c_void_p, ctypes.c_void_p, ctypes.py_object, ctypes.py_object)(("_PyLazyImport_New", api))


class Thing:
    """An object with an attribute for each name that the case has; a module is none of the things here, so that the import function keeps control."""

    def __init__(self, name):
        self.__dict__["_n"] = name

    def __getattribute__(self, k):
        if k in ("__class__", "__dict__", "_n"):
            return object.__getattribute__(self, k)
        return REAL["ask"]("importfrom(%s %s)" % (self._n, hexed(k)))


REAL = {}


def real(rng):
    some, odds = rng.choice, rng.random
    LOG.clear()
    ANSWERS.clear()
    things = [Thing("T%d" % i) for i in range(4)]
    words = {id(t): t._n for t in things}
    lazies, zs, made = [], [], []

    def say(o):
        return words[id(o)] if id(o) in words else hexed(str.__str__(o)) if isinstance(o, str) else "one:" + hexed(o[0]) if type(o) is tuple and len(o) == 1 and id(o) not in NAMED else NAMED[id(o)]

    def answer(e):
        x = some(things + ["text", zs[1]]) if odds() < 0.9 else zs[1]
        if rng.random() < 0.15:
            x = some([ValueError, KeyError, ImportError, KeyboardInterrupt])("made by the test")
            kind = some(["", "", "__cause__", "__context__", "__suppress_context__"])
            if kind:
                setattr(x, kind, True if "supp" in kind else KeyError("before"))
            if odds() < 0.2:
                x.add_note("a note")
            t = "E%d" % len(made)
            made.append(x)
            words[id(x)] = t
            ANSWERS.append(["real", "NULL", -1, t])
            raise x
        ANSWERS.append(["real", say(x), 0, "NULL"])
        return x

    def ask(line):
        LOG.append(line)
        return answer(line)

    REAL["ask"] = ask

    def hook(name, globals=None, locals=None, fromlist=None, level=0):
        assert globals is locals and level == 0
        return ask("import(%s %s)" % (hexed(name), say(fromlist)))

    space = some([{}, {}, {"__import__": hook}]) if odds() < 0.02 else {"__import__": hook}
    has = bool(space)
    name = some(NAMES) if odds() < 0.6 else ".".join(some(["a", "b", "\xe4"]) for _ in range(rng.randrange(1, 4)))
    attr = some([None, None, "b", Str("b")] + TUPLES)
    if odds() < 0.15:
        name = Str(name)

    def new(b, f, a, t):
        z = api._PyLazyImport_New(None, b, f, a) if b is not None else projection(None, None, f, a)
        words[id(z)] = "z%d" % len(zs)
        zs.append(z)
        lazies.append([words[id(z)], "builtins" if b is not None else "NULL", say(f), "NULL" if a is None else say(a), "NULL", -1])
        return z
    root = new(space, name, attr, None)
    new(space, some(["l", "l.m"]), some([None, TUPLES[1]]), None)
    z = root
    for _ in range(some([0, 1, 1, 2, 3, 6])):
        k = some(ATTRS[:5] + ATTRS[6:])
        z = new(None, z, Str(k) if odds() < 0.08 else k, None)
    fn = some(["repr", "getattro", "load", "load", "global"])
    a = NULL
    n = 0
    out, left, more = NULL, NULL, []
    try:
        if fn == "repr":
            out = repr(z)
        elif fn == "getattro":
            a = some(ATTRS[:6] + ["__class__", "resolve", Str("odd'"), Str("\xe4")])
            getattr(z, a)
            out = NULL
            left = "value"
        elif fn == "load":
            out = z.resolve()
        else:
            n = some([0, 1, 2])
            g = {"__builtins__": builtins, "x": z}
            code = compile("x" if n < 2 else "(lambda: x)()", "f.py", "eval")
            try:
                out = eval(code, g)
            finally:
                more = ["kept" if g["x"] is z else "other" if out is NULL else "value" if g["x"] is out else "other"]
    except BaseException as e:
        out = NULL
        left = e
    if isinstance(left, BaseException):
        c = left.__cause__
        if id(left) in words:
            notes = [x for x in getattr(left, "__notes__", []) if x != "a note"]
            left = words[id(left)] + (" cause" if type(c) is ImportError and "during resolution" in str(c) else "") + " ".join(map(hexed, notes))
        else:
            left = "%s %s %s" % (type(left).__name__, hexed(str(left)), hexed(left.name) if isinstance(left, ImportError) and type(left) is not ImportError else "")
    elif left is NULL:
        left = "NULL"
    shown = "NULL" if out is NULL else say(out)
    case = {"mod": "corelibs", "fn": "lzo.real", "what": fn, "z": words[id(z)], "args": [label(a) if a is not NULL and not isinstance(a, Str) else "NULL", "NULL", "NULL", "NULL"], "text": hexed(str.__str__(a)) if a is not NULL else "s", "known": fn == "getattro" and a in ("__class__", "resolve"), "has": has, "n": n, "env": ["sys.modules", "globals", "import", "builtins2", "NULL", 0], "held": None, "exc": "NULL", "lazy": lazies, "answers": [list(x) for x in ANSWERS]}
    case["infos"] = [[words[id(x)], False, False, "d", isinstance(x, Exception), bool(x.__cause__ and "during resolution" not in str(x.__cause__) or x.__context__ or x.__suppress_context__ and not (x.__cause__ and "during resolution" in str(x.__cause__))), None, "dict", None, None, 0] for x in made]
    return finish(case, [shown, left, *more, *LOG], shown != "NULL" or left == "value")


def check():
    """python3 itself, with real packages"""
    child([str(Path(__file__).with_name("corelibs_lzo_check.py"))], "the lazy imports have run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases and those with a result that is no failure; the calls that fail in few of the cases of a function; then how often each end comes after its last call
        print({k: tuple(v) for k, v in sorted(COUNT.items())})
        print({" ".join(k): "%d of %d" % (v, COUNT[k[0]][0]) for k, v in sorted(FAILED.items()) if v * 1000 < 1.5 * COUNT[k[0]][0]})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1]) if v < 60})
