"""Running and compiling source, Python/pythonrun.c: lean/PyLean/CoreLibs/Rsc against the C functions.

The text of the functions is cut out of pythonrun.c as it is and compiled in corelibs_rsc_shim.c with stand-ins for what they call, so that each call can fail and change the flags of the caller. Before the cases, check() runs programs of their own (corelibs_rsc_check.py) with python3 itself: a file, a .pyc file, a text, and the functions of the C API."""

import os
import re
import tempfile
import types
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import SRC, build


def sources(text):
    """The parts of pythonrun.c: the functions, and those with fewer arguments"""
    line = lambda i: text.count("\n", 0, i) + 1
    parts = [r"^/\* Check whether a file maybe a pyc file.*?^PyRun_SimpleStringFlags\(.*?^\}\n", r"^static int\ncheck_start\(.*?^#if defined\(USE_STACKCHECK\)"]
    out = ""
    for p in parts:
        m = re.search(p, text, re.M | re.S)
        out += '#line %d "Python/pythonrun.c"\n%s\n' % (line(m.start()), re.sub(r"#if defined\(USE_STACKCHECK\)$", "", m[0]))
    # the #undef lines are left out, as they would take away the names of the test
    m = re.search(r"^#undef PyRun_File\n.*?^#undef PyRun_InteractiveOne$", text, re.M | re.S)
    return out, '#line %d "Python/pythonrun.c"\n%s' % (line(m.start()), re.sub(r"^#undef .*$", "", m[0], flags=re.M))


def made():
    out, short = sources((SRC / "Python/pythonrun.c").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "rsc_source.h").write_text(out)
        Path(tmp, "rsc_short.h").write_text(short)
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_rsc_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL, MAGIC = shim.NULL, shim.MAGIC
FNS = ["checkstart", "evalcode", "interactivename", "runmod", "runstring", "runfile", "fileex", "flushstream", "flushio", "runpyc", "compile", "compileobject", "compileex", "supported", "source", "maybepyc", "mainloader", "simplefile", "simplefileex", "simplestring", "simplestringflags", "stringflags", "file", "fileclose", "fileflags", "simplefile0", "simplefileclose", "string", "simplestring0", "compilestring", "compileflags"]
WEIGHT = [1, 3, 2, 8, 5, 4, 2, 2, 2, 6, 6, 1, 2, 1, 6, 4, 2, 12, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
COUNT, WAYS, FAILED, RESULT, LOG, ANSWERS, NOW, LABEL, NAMED = {}, {}, {}, {}, [], [], {}, {}, {}


class Thing:
    pass


def hexed(t):
    return "s" + ",".join(str(ord(c)) for c in t)


def fixed(t, o):
    LABEL[id(o)] = t
    NAMED[t] = o
    return o


fixed("NULL", NULL), fixed("None", None), fixed("builtins", shim.BUILTINS), fixed("anon", shim.ANON)
MAIN = fixed("main", types.ModuleType("__main__"))
DICTS = [fixed("dict0", MAIN.__dict__), fixed("dict1", {}), fixed("dict2", type("D", (dict,), {})()), fixed("dict3", frozendict({"a": 1}))]
THINGS = [fixed("thing%d" % i, Thing()) for i in range(4)] + [fixed("list", [])]
FP, FP2, ARENA, MOD = (fixed(n, Thing()) for n in ("fp", "fp2", "arena", "mod"))
FUNC = fixed("function", lambda *a: None)


def fresh(t):
    return "".join(list(t))


NAMES = [fixed("name%d" % i, fresh(t)) for i, t in enumerate(["<stdin>", "<string>", "<>", "<", ">", "<a", "a>", "x.py", "x.pyc", "<\xe9\u03b2>", "a b", "<<a>>"])]
NAMES.append(fixed("name12", type("S", (str,), {})("<stdin>")))
CS = [fixed("c%d" % i, fresh(t)) for i, t in enumerate(["x = 1", "1 +", "pass\n"])]
CODES = [fixed("code%d" % i, (lambda: None).__code__.replace(co_flags=f)) for i, f in enumerate([3, 0x1000003, 0x20043, 0x1FE0003, 0x400003, 0x2000003])]
LOADERS = [fresh(t) for t in ["SourceFileLoader", "SourcelessFileLoader"]]
STREAMS = [fresh(t) for t in ["stderr", "stdout"]]
EXCS = [fixed("e%d" % i, c("x")) for i, c in enumerate([ValueError, KeyError, SystemExit, RuntimeError, BufferError])]
RAW = [b"", b"x = 1", b"a\0b", b"\0", b"ab\0", bytes(range(1, 256)), b"\xff"]
SOURCES = [fixed("bytes%d" % i, bytes(bytearray(b))) for i, b in enumerate(RAW) if len(b) != 1 and b] + [fixed("ba%d" % i, bytearray(b)) for i, b in enumerate(RAW)] + [fixed("mv%d" % i, memoryview(b)) for i, b in enumerate(RAW[:3])]
SUBB = fixed("subb", type("B", (bytes,), {})(b"sub"))


def label(o):
    if id(o) in LABEL and NAMED[LABEL[id(o)]] is o:
        return LABEL[id(o)]
    if isinstance(o, BaseException):
        return "new:%s:%s" % (type(o).__name__, hexed(o.args[0]))
    if type(o) is str:
        return hexed(o)
    if type(o) is bytes:
        return "b" + ",".join(map(str, o))
    if type(o) is int:
        return str(o)
    raise AssertionError(repr(o))


def info(o):
    kind, data, n = "other", "", 0
    if isinstance(o, str):
        kind, data = "str", hexed(o)
    elif isinstance(o, bytes):
        kind, data = "bytes", "b" + ",".join(map(str, o))
    elif isinstance(o, bytearray):
        kind, data = "bytearray", "b" + ",".join(map(str, o))
    elif isinstance(o, memoryview):
        kind = "buffer"
    elif isinstance(o, (dict, frozendict)):
        kind = "dict"
    elif isinstance(o, types.CodeType):
        kind, n = "code", o.co_flags
    elif callable(o):
        kind = "function"
    return [label(o), kind, data, n]


INFOS = {t: info(o) for t, o in NAMED.items() if o is not NULL}
POINTERS = {"newarena", "fromc", "lit", "decode", "parse", "parsefile", "compile", "treeof", "import", "register", "eval", "sub", "format", "main", "reopen", "loadertype", "loader", "readlast", "newbytes", "utf8", "buffer"}
NUMBERS = {"contains", "setitem", "pop", "preprocess", "audit", "flush"}
SILENT = {"release", "free", "fclose", "cstderr", "rewind"}


def usual(name, a):
    some, odds = NOW["rng"].choice, NOW["rng"].random
    if name in NUMBERS:
        return NULL, some([0, 1]) if name == "contains" else some([0, 0, 0, 1])
    if name in ("item", "sys"):
        return (some(THINGS + NAMES[:2]), 1) if odds() < 0.7 else (NULL, 0)
    if name == "tail":
        return NULL, 0 if odds() < 0.6 else 1
    if name == "tell":
        return NULL, 0 if odds() < 0.8 else some([5, -1])
    if name == "fread":
        return some([(MAGIC & 0xFFFF).to_bytes(2, "little")] * 3 + [(MAGIC & 0xFFFF).to_bytes(2, "big"), b"", b"a", b"xy"]), 0
    if name == "readlong":
        return NULL, MAGIC if odds() < 0.9 else some([0, -1, MAGIC & 0xFFFF])
    if name == "pyerrprint":
        return NULL, int(odds() < 0.6)
    if name == "newbytes":
        return a[0], 0
    if name in ("utf8", "buffer"):
        return some(RAW), 0
    return {"newarena": ARENA, "parse": MOD, "parsefile": MOD, "main": MAIN, "reopen": FP2, "import": FUNC if odds() < 0.85 else THINGS[1], "readlast": some(CODES) if odds() < 0.85 else THINGS[2], "compile": some(CODES), "decode": some(NAMES)}.get(name) or some(THINGS + NAMES[:2]), 0


def told(name, args, exc, flags, count):
    # the two texts of a format are texts, also when "<" is the object of a name
    words = [hexed(a) if name == "format" and i != 1 else label(a) for i, a in enumerate(args)]
    if name in SILENT:
        LOG.append("%s(%s)" % (name, " ".join(words)))
        return NULL, 0, exc, flags, count
    LOG.append("%s(%s)" % (name, " ".join([*words, label(exc), str(flags), str(count)])))
    n = NOW["nth"].get(name, 0)
    NOW["nth"][name] = n + 1
    fail = NOW["fails"].get((name, n))
    o, k = usual(name, args)
    if fail is not None:
        if name in ("readlong", "pyerrprint", "fread"):
            k, exc = -1 if name == "readlong" else 0, fail
        elif name == "tail":
            k, exc = -1, fail
        else:
            o, k, exc = NULL, -1, fail
        w = NOW["fn"], name
        FAILED[w] = FAILED.get(w, 0) + 1
    elif name == "pyerrprint":
        exc = NULL
    if name in ("parse", "parsefile", "eval") and NOW["rng"].random() < 0.2:
        flags |= NOW["rng"].choice([0x20000, 0x1000000, 0x400])
        count += NOW["rng"].choice([0, 1])
    ANSWERS.append([label(o), k, label(exc), flags, count])
    return o, k, exc, flags, count


NAMED_ = ["item"]
EVAL = ["contains", "setitem", "eval"]
RUN = ["item", "compile", "audit", *EVAL]
OUTSIDE = {"checkstart": [], "supported": [], "evalcode": EVAL, "interactivename": ["sub", "format"], "runmod": [*RUN, "import", "register", "sub", "format"], "runstring": ["newarena", "fromc", "parse", *RUN], "runfile": ["newarena", "parsefile", *RUN], "flushstream": ["sys", "flush"], "flushio": ["sys", "flush"], "runpyc": ["readlong", "readlast", *EVAL], "compile": ["newarena", "parse", "preprocess", "treeof", "compile"], "source": ["utf8", "buffer", "newbytes"], "maybepyc": ["lit", "tail"], "mainloader": ["loadertype", "loader", "setitem"]}
OUTSIDE["fileex"] = OUTSIDE["file"] = OUTSIDE["fileclose"] = OUTSIDE["fileflags"] = ["decode", *OUTSIDE["runfile"]]
OUTSIDE["compileobject"] = OUTSIDE["compile"]
OUTSIDE["compileex"] = OUTSIDE["compilestring"] = OUTSIDE["compileflags"] = ["decode", *OUTSIDE["compile"]]
OUTSIDE["compilestring"] = ["decode", "newarena", "parse", "compile"]
OUTSIDE["simplefile"] = ["main", "contains", "setitem", "pop", "lit", "tail", "loadertype", "loader", "reopen", "readlong", "readlast", *OUTSIDE["runfile"], "sys", "flush"]
OUTSIDE["simplefileex"] = OUTSIDE["simplefile0"] = OUTSIDE["simplefileclose"] = ["decode", *OUTSIDE["simplefile"]]
OUTSIDE["stringflags"] = OUTSIDE["string"] = ["newarena", "parse", *RUN]
OUTSIDE["simplestring"] = ["main", "fromc", *OUTSIDE["string"]]
OUTSIDE["simplestringflags"] = OUTSIDE["simplestring0"] = ["main", *OUTSIDE["string"]]


def gen_case(rng):
    some, odds = rng.choice, rng.random
    fn = rng.choices(FNS, WEIGHT)[0]
    NOW.clear()
    NOW.update(nth={}, fails={}, rng=rng, fn=fn)
    LOG.clear()
    ANSWERS.clear()
    if OUTSIDE[fn] and odds() < 0.55:
        k = some(sorted(set(OUTSIDE[fn])))
        NOW["fails"][k, some([0, 0, 0, 1, 2, 3]) if k in ("setitem", "readlong", "contains", "sys", "flush") else 0] = some(EXCS)
    a, b, g, l, x, n, m = NULL, NULL, NULL, NULL, NULL, 0, 0
    fl = int(odds() < 0.75)
    flags = some([0, 0, 0x400, 0x8400, 0x8000, 0x800, 0x1000000, 0x20000])
    start = some([256, 257, 257, 258, 345] * 3 + [0, 255, 259, 344, -1, 2**31 - 1])
    dicts = lambda: some(DICTS * 3 + [NULL, THINGS[0], None])
    if fn in ("runstring", "runfile", "fileex", "stringflags", "file", "fileclose", "fileflags", "string", "runmod", "evalcode", "runpyc"):
        g, l = dicts(), some(DICTS + THINGS[:1] + [NULL, None])
        n = start
    if fn == "checkstart":
        n = some([start, rng.randrange(-400, 400)])
    elif fn == "evalcode":
        a = some(CODES)
    elif fn == "interactivename":
        a = some(NAMES)
    elif fn == "runmod":
        a, b, x, n = MOD, some(NAMES), some([NULL, THINGS[0], THINGS[1]]), some([0, 1, 1, -1])
    elif fn in ("runstring", "stringflags", "string", "simplestring", "simplestringflags", "simplestring0"):
        a = some(CS)
        if fn in ("runstring", "simplestring"):
            b, m = some([NULL, *NAMES]), some([0, 1]) if fn == "runstring" else 0
    elif fn in ("runfile", "fileex", "file", "fileclose", "fileflags", "simplefile", "simplefileex", "simplefile0", "simplefileclose", "maybepyc"):
        a, b, m = FP, some(NAMES) if fn in ("runfile", "simplefile", "maybepyc") else some(CS), some([0, 1, 1, 2, -1])
        if fn == "maybepyc" and odds() < 0.05:
            b = THINGS[0]
    elif fn == "flushstream":
        b = some(STREAMS)
    elif fn == "runpyc":
        a = FP
    elif fn in ("compile", "compileobject", "compileex", "compilestring", "compileflags"):
        a, b, n, m = some(CS), some(NAMES) if fn in ("compile", "compileobject") else some(CS), start, some([-1, 0, 1, 2])
        x = some([NULL, NAMES[1]]) if fn == "compile" else NULL
    elif fn in ("supported", "source"):
        a, fl = some(SOURCES + [SUBB, FUNC] + NAMES + THINGS + [None]), 1
    elif fn == "mainloader":
        g, b, x = some(DICTS), some(NAMES), some(LOADERS)
    # an exception that is there before the call; a function that reads exc as its own failure may see it
    exc = some(EXCS) if odds() < (0.5 if fn in ("flushio", "flushstream") else 0.06) else NULL
    count = some([0, 1, 9, 10, 2**31])
    case = {"mod": "corelibs", "fn": "rsc." + fn, "args": [label(o) for o in (a, b, g, l, x)], "n": n, "m": m, "fl": fl, "flags": flags, "count": count, "exc": label(exc), "magic": MAGIC, "builtins": "builtins", "anon": "anon"}
    r, more, left, flags, count, how = shim.run(FNS.index(fn), a, b, g, l, x, n, m, 0, fl, flags, count, exc, told)
    case["answers"] = [list(y) for y in ANSWERS]
    out = [label(r), label(more), how, label(left), str(flags), str(count), *LOG]
    used = {"dict0"} | set(re.findall(r"[^\s()]+", " ".join(case["args"] + [y[0] for y in case["answers"]])))
    case["infos"] = [INFOS[w] for w in sorted(used) if w in INFOS]
    RESULT[id(case)] = {"ok": out}
    way = fn, "%s %s" % (how, "NULL or -1" if r is NULL or r == -1 else "works"), ([y.split("(")[0] for y in LOG if not y.startswith(("free", "fclose", "rewind", "release"))] or ["nothing"])[-1]
    COUNT[fn] = COUNT.get(fn, 0) + 1
    WAYS[way] = WAYS.get(way, 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """Programs of their own, with python3 itself"""
    child([str(Path(__file__).with_name("corelibs_rsc_check.py"))], "the sources have run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases of each function; the calls that fail in few of them; how often each end comes after its last call
        print(dict(sorted(COUNT.items())))
        print({"%s %s" % (k, w): "%d of %d" % (FAILED.get((k, w), 0), COUNT[k]) for k in COUNT for w in sorted(set(OUTSIDE[k])) if FAILED.get((k, w), 0) * 1000 < 1.5 * COUNT[k]})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1])})
