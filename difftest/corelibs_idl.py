"""Extension modules before they are loaded, Python/importdl.c and Python/dynload_shlib.c: lean/PyLean/CoreLibs/Idl against the C functions.

corelibs_idl_shim.c includes the two files as they are, with stand-ins for the functions that they call. What the stand-ins for the methods of str and bytes, for the codecs and for attributes answer is what Python itself answers, unless the case lets the step fail; the other ones answer what the case says. Before the cases, check() compiles a small extension with an init function for each outcome, and loads it with _imp.create_dynamic() of python3 itself."""

import os
import subprocess
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import build

shim = build("corelibs_idl_shim")
NULL = shim.NULL
FNS = ["encoded", "clear", "info", "builtin", "core", "spec", "resclear", "seterror", "apply", "shared", "find", "hooks", "run"]
COUNT, WAYS, RESULT, LOG, ANSWERS, NOW, NAMED = {}, {}, {}, [], [], {}, {}


class EncodeSub(UnicodeEncodeError):
    pass


class Name(str):
    pass


class Spec:
    pass


def named(t, o):
    NAMED[id(o)] = t
    return o


EXCS = [named("UnicodeEncodeError", UnicodeEncodeError("ascii", "x", 0, 1, "no")), named("EncodeSub", EncodeSub("ascii", "x", 0, 1, "no")), named("MemoryError", MemoryError()), named("UnicodeError", UnicodeError("other")), named("LookupError", LookupError("codec")), named("ValueError", ValueError("v"))]
MODULE, DICT, PLAIN = named("module", types.ModuleType("m")), named("dict", {}), named("plain", Spec())
SPEC, SET = named("spec", Spec()), named("SET", Exception("set"))
named("NULL", NULL), named("RAW", shim.RAW), named("DEF", shim.DEF)
KEEP = {}


def label(o):
    t = NAMED.get(id(o)) or "%s:%s" % (type(o).__name__, ascii(o))
    if t not in KEEP:
        KEEP[t] = o
    NOW["objs"][t] = [isinstance(o, str), isinstance(o, UnicodeEncodeError), o is shim.RAW, o is shim.DEF, isinstance(o, types.ModuleType), o.split(b"\0")[0].decode("latin-1") if isinstance(o, bytes) else ""]
    return t


def real(name, a):
    """What Python answers: an object or a number, or an exception"""
    if name == "length":
        return None, len(a[0])
    if name == "findchar":
        return None, a[0].rfind(a[1], a[2], a[3])
    if name == "substring":
        return a[0][a[1]:a[2]], 0
    if name == "encode":
        try:
            return a[0].encode(a[1].decode()), 0
        except UnicodeEncodeError:
            return EXCS[0]
    if name == "replace":
        return a[0].replace(a[1], a[2]), 0
    if name == "encodefs":
        try:
            return os.fsencode(a[0]), 0
        except UnicodeEncodeError:
            return EXCS[0]
    if name == "attr":
        try:
            return getattr(a[0], a[1].decode()), 0
        except AttributeError:
            return EXCS[5]
    if name == "utf8":
        try:
            a[0].encode()
            return None, 55
        except UnicodeEncodeError:
            return EXCS[0]
    if name == "text":
        return a[0].decode().replace("%s", "{}").format(*(x.decode("utf-8", "replace") for x in a[1:])), 0
    if name in ("decodelocale", "str", "decodefs"):
        return a[0].decode("utf-8", "surrogateescape"), 0
    return NOW["gives"][name].pop(0) if len(NOW["gives"].get(name, ())) > 1 else NOW["gives"].get(name, [(None, 0)])[0]


def told(name, args, exc):
    words = [a.decode("latin-1") if isinstance(a, bytes) and not (i == 0 and name in ("replace", "drop")) else str(a) if isinstance(a, int) else a if name == "findchar" and i == 1 else label(a) for i, a in enumerate(args)]
    LOG.append("%s(%s) %s" % (name, ", ".join(words), label(exc)))
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    fail = NOW["fails"].get((name, n))
    r = fail if fail else real(name, args)
    o, k, e = (NULL, {"length": -1, "findchar": -2, "fstat": -1}.get(name, 0), r) if not isinstance(r, tuple) else (NULL if r[0] is None else r[0], r[1], r[2] if len(r) > 2 else exc)
    if fail == "quiet":
        e = exc
    if name in ("typeerror", "format", "fromcause", "importerror") and not fail:
        e = SET
    ANSWERS.append([name, label(o), k, label(e)])
    return o, k, e


USES = {"encoded": ["length", "findchar", "substring", "encode", "encode", "replace"], "builtin": ["encode"], "core": ["encode"], "find": ["fstat", "dlopen", "decodelocale", "str", "decodefs"]}
USES["info"] = USES["encoded"] + ["utf8", "encodefs"]
USES["spec"] = ["attr", "attr"] + USES["info"]
USES["shared"] = USES["find"]
USES["hooks"] = USES["find"] + ["text"]
TEXTS = ["spam", "a.b.spam", "my-mod", "a-b.c-d", "sp\xe4m", "pkg.\u0107x-y", "\u65e5\u672c", "a.", ".", "", "..x", "nul\0x", "a\udc80", "p\udc80.ok", "x" * 300, "\U0001f40d.py", "-", "a_b"]
FILES = ["/lib/spam.so", "spam.so", "/l\xe4/x.so", "\udcff.so", "\ud800.so", "", "a\0/b.so", "/a\0b", "d/" + "y" * 300, "z" * 300, "./x.so"]


def gen_case(rng):
    some = rng.choice
    fn = rng.choices(FNS, [4, 1, 5, 2, 2, 3, 1, 2, 3, 6, 2, 6, 7])[0]
    NOW.clear()
    NOW.update(seen={}, objs={}, fails={}, gives={})
    LOG.clear()
    ANSWERS.clear()
    name = some(TEXTS) if rng.random() < 0.6 else "".join(some("ab.-_c\xe9\u03b1") for _ in range(rng.randrange(1, 8)))
    if rng.random() < 0.05:
        name = Name(name)
    odd = lambda: some([5, None, b"spam", DICT, 2.5])
    if fn in ("info", "spec") and rng.random() < 0.06:
        name = odd()
    filename = some(FILES) if rng.random() < 0.85 else odd() if rng.random() < 0.5 else NULL
    given = name
    if fn == "spec":
        given = SPEC
        SPEC.__dict__.clear()
        if rng.random() < 0.95:
            given.name = name
        if rng.random() < 0.95:
            given.origin = None if filename is NULL else filename
    if fn in USES and rng.random() < 0.3:
        for _ in range(some([1, 1, 2])):
            k = some(USES[fn])
            NOW["fails"][k, some([0, 0, 1]) if k in ("encode", "attr", "fstat", "dlopen", "str") else 0] = some(EXCS) if rng.random() < 0.85 else "quiet"
    short = some(["spam", "my_mod", "x" * 199, "x" * 200, "x" * 201, "x" * 300, "", "sp\xe4"]).encode()
    pre = some([b"PyInit", b"PyModExport", b"PyInitU", b"PyModExportU", b"p" * 19, b"p" * 20, b"p" * 21, b""])
    path = os.fsencode(some(["/lib/spam.so", "spam.so", "", "d/x.so", "y" * 254, "y" * 255, "y" * 256, "y" * 400, "y" * 300 + "/x", "\xe4.so"]))
    clean = lambda: (None, 0)
    handle = lambda: [(None, some([31, 31, 32, 0])) for _ in range(2)]
    NOW["gives"] = {"dlopen": handle(), "dlerror": [(some([b"no such file", b"bad \xff elf", None]), 0)], "dlsym": [(None, some([0, 0, 0, 91])), (None, some([0, 91, 92]))], "fstat": [(None, 0)], "swap": [(None, some([0, 61])), (None, some([0, 62]))]}
    if fn in ("shared", "find"):
        NOW["gives"]["dlopen"], NOW["gives"]["dlsym"] = [(None, some([31, 31, 31, 32, 0]))], [(None, some([91, 92, 93, 94, 0]))]
    if rng.random() < 0.05:
        NOW["gives"]["dlsym"][0] = (None, 0, some(EXCS))
    m = some([MODULE] * 7 + [shim.DEF] * 4 + [shim.RAW, PLAIN, DICT, None])
    NOW["gives"]["init"] = [(m, 0)] if rng.random() < 0.88 else [(m, 0, some(EXCS))]
    NOW["gives"]["defof"] = [(shim.DEF, 0)] if rng.random() < 0.85 else [(None, 0)] if rng.random() < 0.6 else [(None, 0, some(EXCS))]
    fp = some([0, 0, 5])
    fenc = os.fsencode(some(["/lib/spam.so", "spam.so", "x\0y/z"]))
    info = [some(["/lib/spam.so", "spam.so"]), fenc, "spam", some([b"spam", b"my_mod", b"x" * 250, b"n\0l"]), "spam", some([1, 2, 3]), some([1, 1, 1, 2]), some([0, 55])]
    if fn in ("find", "hooks", "run") and rng.random() < 0.04 or fn == "run" and rng.random() < 0.3:
        info[0] = info[1] = NULL
    if fn == "clear":
        info = [NULL if rng.random() < 0.3 else x for x in info[:5]] + [info[5], some([0, 1, 2]), info[7]]
    kind = some([0, 1, 2, 3, 4, 5, 6, 7, 8])
    e = NULL if rng.random() < 0.5 else some(EXCS)
    if fn == "apply" and rng.random() < 0.7:
        e = some(EXCS) if kind in (0, 2) else NULL
    res = [some([shim.DEF, NULL]), some([MODULE, NULL]), some([0, 1, 2, 3]), -1 if fn == "seterror" or rng.random() < 0.05 else kind, e]
    if res[3] == -1:
        res[4] = NULL
    exc = NULL
    if fn == "seterror" and rng.random() < 0.5 or rng.random() < 0.02:
        exc = some(EXCS)
    flags = some([2, 2, 1, 258])
    p0 = some([71, 72])
    origin = some([1, 2, 3])
    texts = (pre, short, path)
    out, more, left = shim.run(FNS.index(fn), given, filename, origin, tuple(info), tuple(res), kind, texts, fp, p0, flags, exc, told)
    show = lambda o: [show(x) for x in o] if isinstance(o, tuple) else str(o) if isinstance(o, int) else "None" if o is None else label(o)
    flat = lambda o: " ".join(o) if isinstance(o, list) else o
    first = "crash" if out == "crash" and more is None else show(out)
    r = ["crash"] if first == "crash" else [first, flat(show(more)), label(left)] + list(LOG)
    case = {"mod": "corelibs", "fn": "idl." + fn, "name": label(given), "filename": label(filename), "origin": origin, "info": [x if isinstance(x, int) else label(x) for x in info], "res": [x if isinstance(x, int) else label(x) for x in res], "kind": kind, "texts": [t.decode("latin-1") for t in texts], "fp": fp, "p0": p0, "flags": flags, "exc": label(exc), "answers": [list(a) for a in ANSWERS], "objs": [[k, v] for k, v in NOW["objs"].items()]}
    RESULT[id(case)] = {"ok": r}
    k = COUNT.setdefault(fn, [0, 0, 0])
    k[0] += 1
    k[1] += first not in ("crash", "NULL", "-1") and not (fn in ("shared", "find") and first == "0")
    k[2] += first == "crash"
    last = LOG[-1].split("(")[0] if LOG else "nothing"
    extra = str(more[3]) if fn == "run" and more else ""
    WAYS[fn, first if len(first) < 6 else "value", extra, last] = WAYS.get((fn, first if len(first) < 6 else "value", extra, last), 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


SOURCE = r"""
#include "Python.h"
static struct PyModuleDef good = {PyModuleDef_HEAD_INIT, "good", NULL, 0, NULL}, never = {PyModuleDef_HEAD_INIT, "never", NULL, 0, NULL};
#define F(n) PyMODINIT_FUNC PyInit_##n(void)
F(nothing) { return NULL; }
F(raises) { PyErr_SetString(PyExc_KeyError, "k"); return NULL; }
F(both) { PyErr_SetString(PyExc_KeyError, "k"); return PyLong_FromLong(1); }
F(uninit) { return (PyObject *)&never; }
F(number) { return PyLong_FromLong(1000000); }
F(nodef) { return PyModule_New("nodef"); }
F(multi) { return PyModuleDef_Init(&good); }
F(a_b) { return PyModuleDef_Init(&good); }
PyMODINIT_FUNC PyInitU_ZNAME(void) { return PyModule_New("x"); }
PyMODINIT_FUNC PyInitU_YNAME(void) { return PyModuleDef_Init(&good); }
"""
CHECK = r'''if 1:
    import _imp, sys
    from types import SimpleNamespace as N
    so = sys.argv[1]
    def load(name, origin=so):
        try:
            return type(_imp.create_dynamic(N(name=name, origin=origin))).__name__
        except BaseException as e:
            c = e.__cause__
            return type(e).__name__, str(e), type(c).__name__ if c else None, getattr(e, "name", None), getattr(e, "path", None) == origin
    S = "SystemError"
    assert load("nothing") == (S, "initialization of nothing failed without raising an exception", None, None, False), load("nothing")
    assert load("raises")[:3] == ("KeyError", "'k'", None)
    assert load("both")[:3] == (S, "initialization of both raised unreported exception", "KeyError")
    assert load("uninit")[:3] == (S, "init function of uninit returned uninitialized object", None)
    assert load("number")[:3] == (S, "initialization of number did not return an extension module", None)
    assert load("nodef")[:3] == (S, "initialization of nodef did not return a valid extension module", None), load("nodef")
    assert load("multi") == load("p.q.multi") == load("a-b") == load("p-q.a-b") == "module"
    assert load("z\xe4")[:3] == (S, "initialization of z_0fa did not return PyModuleDef", None), load("z\xe4")
    assert load("y\xe4") == "module", load("y\xe4")
    assert load("p.no-no") == ("ImportError", "dynamic module does not define module export function (PyModExport_no_no or PyInit_no_no)", None, "p.no-no", True), load("p.no-no")
    assert load("n\xe4")[1] == "dynamic module does not define module export function (PyModExportU_n_0fa or PyInitU_n_0fa)", load("n\xe4")
    e = load("p.a-b", "/nowhere/x.so")
    assert e[0] == "ImportError" and "/nowhere/x.so" in e[1] and e[3:] == ("a_b", True), e
    e = load("a", "nowhere.so")
    assert "./nowhere.so" in e[1] and e[4] is False, e
    assert load(5)[:2] == ("TypeError", "module name must be a string") and load("a", None)[:2] == ("TypeError", "module filename must be a string"), load(5)
    assert load("a\udc80")[0] == load("a", "\ud800")[0] == "UnicodeEncodeError"
    try:
        _imp.create_builtin(N(name="\xe4"))
    except UnicodeEncodeError as e:
        assert e.encoding == "ascii"
    else:
        raise AssertionError
    for o in (N(name="a"), N(origin=so)):
        try:
            _imp.create_dynamic(o)
        except AttributeError:
            pass
        else:
            raise AssertionError
    print("the init functions have run")
'''


def check():
    """python3 itself"""
    import sysconfig
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "x.c").write_text(SOURCE.replace("ZNAME", "z\xe4".encode("punycode").decode().replace("-", "_")).replace("YNAME", "y\xe4".encode("punycode").decode().replace("-", "_")))
        subprocess.run(["gcc", "-shared", "-fPIC", "-w", "-I" + sysconfig.get_paths()["include"], tmp + "/x.c", "-o", tmp + "/x.so"], check=True)
        child(["-c", CHECK, tmp + "/x.so"], "the init functions have run")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases, those with a result that is no failure, and those that read from NULL; then how often each result comes with its last call
        print({k: tuple(v) for k, v in sorted(COUNT.items())})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1]) if v < 100})
