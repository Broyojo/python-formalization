"""The interactive loop and the functions that take a terminal or a file, Python/pythonrun.c: lean/PyLean/CoreLibs/Rin against the C functions.

The text of the functions is cut out of pythonrun.c as it is and compiled in corelibs_rin_shim.c with the stand-ins of corelibs_rsc_shim.c and more, so that each call can fail, once or each time. Before the cases, check() runs programs of their own (corelibs_rin_check.py) with python3 itself: `python3 -i` with its input from a pipe, and the exported functions of the C API on files."""

import os
import re
import tempfile
from pathlib import Path

import common
import corelibs_rsc as rsc
from corelibs_child import child
from corelibs_cln import SRC, build
from corelibs_rsc import ANSWERS, ARENA, FP, LOG, MAIN, NAMED, NULL, CS, NAMES, NOW, THINGS, fixed, label


def made():
    text = (SRC / "Python/pythonrun.c").read_text()
    line = lambda i: text.count("\n", 0, i) + 1
    parts = {"a": r"^PyObject\*\n_PyRun_AnyFile\(.*?^PyRun_AnyFileExFlags\(.*?^\}\n", "b": r"^static PyObject\*\n_PyRun_InteractiveLoop\([^;]*?\)\n\{.*?^\}\n", "c": r"^int\nPyRun_InteractiveLoopFlags\(.*?^\}\n", "d": r"^// Call _PyParser_ASTFromFile\(\) with sys.stdin.*?^PyRun_InteractiveOneFlags\(.*?^\}\n"}
    with tempfile.TemporaryDirectory() as tmp:
        for k, p in parts.items():
            m = re.search(p, text, re.M | re.S)
            Path(tmp, "rin_%s.h" % k).write_text('#line %d "Python/pythonrun.c"\n%s\n' % (line(m.start()), m[0]))
        # the #undef lines are in the shim, in front of the names of the test
        out = ""
        for a, b in (("PyRun_AnyFile", "PyRun_File"), ("PyRun_InteractiveOne", None)):
            m = re.search(r"^#undef %s\n.*?%s" % (a, "(?=^#undef %s$)" % b if b else r"\Z"), text, re.M | re.S)
            out += '#line %d "Python/pythonrun.c"\n%s\n' % (line(m.start()), re.sub(r"^#undef .*$", "", m[0], flags=re.M))
        Path(tmp, "rin_short.h").write_text(re.sub(r"^#ifdef __cplusplus\n.*?^#endif$", "", out, flags=re.M | re.S))
        # the sources of corelibs_rsc_shim.c
        r1, r2 = rsc.sources(text)
        Path(tmp, "rsc_source.h").write_text(r1)
        Path(tmp, "rsc_short.h").write_text(r2)
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_rin_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
shim.setup(NULL, rsc.shim.BUILTINS)
FNS = ["parseone", "one", "oneobject", "oneflags", "loop", "loopflags", "any", "anyex", "anyfile", "anyclose", "anyflags", "oneshort", "loopshort"]
WEIGHT = [5, 8, 3, 2, 8, 3, 5, 3, 1, 1, 1, 1, 1]
COUNT, WAYS, FAILED, RESULT = {}, {}, {}, {}
fixed("stdin1", type("Stdin", (), {})())
EXCS = [fixed("x%d" % i, c("x")) for i, c in enumerate([ValueError, KeyError, RuntimeError, SyntaxError, IndentationError, MemoryError, type("M", (MemoryError,), {}), SystemExit, type("E", (SystemExit,), {}), KeyboardInterrupt, type("Both", (MemoryError, SyntaxError), {})])]
SYNTAX, MEMORY, EXIT = [e for e in EXCS if isinstance(e, SyntaxError)], [e for e in EXCS if isinstance(e, MemoryError)], [e for e in EXCS if isinstance(e, SystemExit)]


class Tree:
    """A tree of the parser, with its source"""


SOURCES = ["x = 1\n", "1 +\n", "if 1:\n  pass\n  yy\n", "\n\n", "a", "", "b\x0cc\r\nd"]
TREES = []
for i, t in enumerate(SOURCES):
    TREES.append(fixed("tree%d" % i, Tree()))
    TREES[-1].src = fixed("src%d" % i, "".join(list(t)) if len(t) > 1 else type("S", (str,), {})(t))
TEXTS = [b">>> ", b"... ", b"utf-8", b"", b"a\0b", b"latin-1", b"\0"]


def name_of(t):
    return t.__qualname__ if t.__module__ == "builtins" else t.__module__ + "." + t.__qualname__


def info(o):
    if isinstance(o, Tree):
        return [label(o), "tree", label(o.src), 0]
    if isinstance(o, BaseException):
        return [label(o), "other", rsc.hexed(name_of(type(o))), isinstance(o, SyntaxError) + 2 * isinstance(o, MemoryError) + 4 * isinstance(o, SystemExit)]
    r = rsc.info(o)
    return r if r[1] == "str" else [r[0], r[1], r[2] or rsc.hexed(name_of(type(o))), r[3]]


INFOS = {t: info(o) for t, o in NAMED.items() if o is not NULL}


def words(o):
    if type(o) is list and id(o) not in rsc.LABEL:
        # lines of a source; the only line of one is the source itself
        for x in o:
            if id(x) not in rsc.LABEL:
                fixed("line%d:%s" % (len(NAMED), rsc.hexed(x)), x)
        return "|".join(["lines", *map(label, o)])
    return label(o)


def usual(name, a):
    some, odds = NOW["rng"].choice, NOW["rng"].random
    if name == "isinteractive":
        return NULL, int(odds() < 0.65)
    if name in ("encoding", "sys"):
        return (some(THINGS[:2] + NAMES[1:3] + [None]), 1) if odds() < (0.2 if "missing" in NOW else 0.8) else (NULL, 0)
    if name == "str":
        return some(NAMES[:3] * 5 + THINGS[:1]), 0
    if name == "utf8":
        return some(TEXTS), 0
    if name == "parsei":
        NOW["rounds"] -= 1
        if NOW["rounds"] < 0:
            return NULL, 11
        return (some(TREES), 0) if odds() < 0.95 else (NULL, some([11, 12, 0, 23]))
    if name == "splitlines":
        return a[0].splitlines(True), 0
    if name == "lineno":
        return some([1, 1, 1, 2, 3, 0, -1, 4, 9]), 0
    if name == "asint":
        return NULL, a[0]
    if name in ("setsys", "settext"):
        return NULL, 0
    if name == "pyerrprint":
        return NULL, int(odds() < 0.93)
    return rsc.usual(name, a)


def told(name, args, exc, flags, count):
    w = [rsc.hexed(a) if name == "format" and i != 1 else words(a) for i, a in enumerate(args)]
    if name in rsc.SILENT:
        LOG.append("%s(%s)" % (name, " ".join(w)))
        return NULL, 0, exc, flags, count
    LOG.append("%s(%s)" % (name, " ".join([*w, label(exc), str(flags), str(count)])))
    n = NOW["nth"].get(name, 0)
    NOW["nth"][name] = n + 1
    fail = NOW["fails"].get((name, n))
    if fail is None and name in NOW["always"] and NOW["rng"].random() < 0.97:
        fail = NOW["always"][name]
    o, k = usual(name, args)
    if fail is not None:
        o, k, exc = NULL, 0 if name in ("pyerrprint", "parsei", "isinteractive") else -1, fail
        NOW["failed"].add(name)
    elif name == "pyerrprint":
        exc = NULL
    elif name == "parsei" and o is NULL:
        # a failure that says E_EOF may have an exception too, and others may have none
        exc = NOW["rng"].choice([NULL, *EXCS])
    if name in ("parsei", "eval") and NOW["rng"].random() < 0.2:
        flags |= NOW["rng"].choice([0x20000, 0x1000000, 0x400])
        count += NOW["rng"].choice([0, 1])
    ANSWERS.append([words(o), k, label(exc), flags, count])
    return o, k, exc, flags, count


PARSE = ["sys", "encoding", "str", "utf8", "parsei"]
ONE = ["newarena", *PARSE, "main", "sub", "format", "item", "compile", "import", "register", "audit", "contains", "setitem", "eval", "flush", "splitlines", "lineno", "asint", "settext"]
LOOP = ["sys", "lit", "setsys", "pyerrprint", *ONE]
ANY = ["lit", *LOOP, "tail", "loadertype", "loader", "parsefile", "pop"]
OUTSIDE = {"parseone": PARSE, "one": ONE, "oneobject": [*ONE, "pyerrprint"], "oneflags": ["decode", *ONE], "loop": LOOP, "loopflags": ["decode", *LOOP], "any": ANY, "anyex": ["decode", *ANY]}
OUTSIDE["oneshort"] = OUTSIDE["oneflags"]
OUTSIDE["loopshort"] = OUTSIDE["loopflags"]
OUTSIDE["anyfile"] = OUTSIDE["anyclose"] = OUTSIDE["anyflags"] = OUTSIDE["anyex"]


def gen_case(rng):
    some, odds = rng.choice, rng.random
    fn = rng.choices(FNS, WEIGHT)[0]
    loops = fn.startswith(("loop", "any"))
    NOW.clear()
    NOW.update(nth={}, fails={}, always={}, failed=set(), rng=rng, fn=fn, rounds=some([0, 1, 1, 2, 3]) if loops else 1 if odds() < 0.9 else 0)
    LOG.clear()
    ANSWERS.clear()
    for _ in range(some([0, 0, 1, 1, 2])):
        k = some(sorted(set(OUTSIDE[fn])) + [w for w in ("setsys", "splitlines", "lineno", "asint", "settext", "pop", "setitem") if w in OUTSIDE[fn]])
        if k in ("splitlines", "lineno", "asint", "settext"):
            NOW["always"] = {"compile": some(SYNTAX)}
        if k in ("setsys", "lit"):
            NOW["missing"] = 1
        NOW["fails"][k, some([0, 0, 1, 2, 3, 4, 5]) if k in ("sys", "str", "utf8", "setsys", "setitem", "flush", "lit") else some([0, 0, 1]) if loops else 0] = some(EXCS)
    if loops and odds() < 0.06:
        NOW["rounds"] = some([14, 17, 18, 25])
        NOW["always"] = {some(["parsei", "eval", "main", "newarena", "compile"]): some(MEMORY)}
    elif odds() < 0.3 and not NOW["always"]:
        # the code raises, mostly a SyntaxError
        NOW["always"] = {some(["eval", "compile", "compile"]): some(SYNTAX * 2 + EXIT + EXCS)}
    fl = int(odds() < 0.6)
    flags, count = some([0, 0, 0x400, 0x8000, 0x1000000, 0x20000]), some([0, 1, 9, 10])
    exc = some(EXCS) if odds() < 0.05 else NULL
    chars = fn in ("oneflags", "loopflags", "anyex", "anyfile", "anyclose", "anyflags", "oneshort", "loopshort")
    name = some(CS) if chars else some(NAMES)
    if fn.startswith("any") and odds() < 0.25:
        name = NULL
    elif not chars and odds() < 0.05:
        name = some([THINGS[0], None, EXCS[0]])
    closeit, isstdin, inspect = some([0, 1, 1, -1]), int(odds() < 0.7), some([0, 0, 1, 2])
    case = {"mod": "corelibs", "fn": "rin." + fn, "fp": "fp", "name": label(name), "closeit": closeit, "isstdin": isstdin, "inspect": inspect, "fl": fl, "flags": flags, "count": count, "exc": label(exc), "magic": rsc.MAGIC, "builtins": "builtins", "anon": "anon"}
    r, how, left, flags, count = shim.run(FNS.index(fn), FP, name, ARENA, closeit, isstdin, inspect, fl, flags, count, exc, told)
    case["answers"] = [list(y) for y in ANSWERS]
    out = ["0 %s %s" % (label(r[0]), label(r[1])) if type(r) is tuple else label(r), how, label(left), str(flags), str(count), *LOG]
    used = {"dict0", "fp"} | set(re.findall(r"[^\s()|]+", " ".join([case["name"], case["exc"]] + [y[0] + " " + y[2] for y in case["answers"]])))
    used |= {INFOS[w][2] for w in used if w in INFOS and INFOS[w][1] == "tree"}
    case["infos"] = [INFOS[w] for w in sorted(used) if w in INFOS]
    RESULT[id(case)] = {"ok": out}
    for k in NOW["failed"]:
        FAILED[fn, k] = FAILED.get((fn, k), 0) + 1
    COUNT[fn] = COUNT.get(fn, 0) + 1
    way = fn, how, "NULL" if r is NULL else str(r) if type(r) is int else "a tree" if type(r) is tuple else "object", "settext" if any(y.startswith("settext") for y in LOG) else "reads %d" % min(3, NOW["nth"].get("parsei", 0))
    WAYS[way] = WAYS.get(way, 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """Programs of their own, with python3 itself"""
    child([str(Path(__file__).with_name("corelibs_rin_check.py"))], "the loops have run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases of each function; the calls that fail in few of them; how often each end comes
        print(dict(sorted(COUNT.items())))
        print({"%s %s" % (k, w): "%d of %d" % (FAILED.get((k, w), 0), COUNT[k]) for k in COUNT for w in sorted(set(OUTSIDE[k])) if FAILED.get((k, w), 0) * 1000 < 1.5 * COUNT[k]})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1])})
