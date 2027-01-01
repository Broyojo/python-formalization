"""Built-in and extension modules, the context for the names of their modules, and the module _imp, Python/import.c: lean/PyLean/CoreLibs/Ibx against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_ibx_shim.c with stand-ins for what they call, so that each call can fail. Before the cases, check() calls the functions of this python3: _imp.create_builtin(), _imp.create_dynamic() with an auditing hook, _imp.exec_builtin(), _imp.exec_dynamic(), PyImport_CreateModuleFromInitfunc() and PyInit__imp()."""

import _imp
import ctypes
import importlib.machinery
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["is_interpreter_isolated", "_PyImport_ResolveNameWithPackageContext", "_PyImport_SwapPackageContext", "exec_builtin_or_dynamic", "check_multi_interp_extensions", "_PyImport_CheckSubinterpIncompatibleExtensionAllowed", "create_builtin", "PyImport_CreateModuleFromInitfunc", "_imp_create_builtin",
         "_imp_create_dynamic_impl", "_imp_exec_dynamic_impl", "_imp_exec_builtin_impl", "imp_module_exec"]


def made():
    """The shim, with the text of the variable and the functions, and their lines"""
    text = (SRC / "Python/import.c").read_text()
    parts = [re.search(r"^static _Py_thread_local const char \*pkgcontext = NULL;\n# undef PKGCONTEXT\n# define PKGCONTEXT pkgcontext\n", text, re.M)[0]]
    for n in NAMES:
        m = re.search(r"^[^\n;/]*\n%s\([^;{]*?\)\n?(?:/\*\[clinic end[^\n]*\n)?[ ]?\{\n.*?^\}\n" % n, text, re.M | re.S)
        parts.append('#line %d "Python/import.c"\n%s' % (text.count("\n", 0, m.start()) + 1, m[0]))
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "ibx_source.h").write_text("\n".join(parts))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_ibx_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
COUNT, RESULT, LOG, NOW = {}, {}, [], {}
OBJECTS, LABELS = {}, {}
FNS = ["isolated", "resolve", "swap", "exec", "multi", "allowed", "create", "fromInitfunc", "createBuiltin", "createDynamic", "execDynamic", "execBuiltin", "moduleExec"]


class Obj:
    pass


class Sub(types.ModuleType):
    pass


class E(Exception):
    pass


LONG = type("X" * 199 + "ä" * 9, (), {})
MAKE = {"mod": lambda: types.ModuleType("m"), "sub": lambda: Sub("m"), "int#": lambda: 10**6, "bytes#": lambda: bytes([1, 2, 3]), LONG.__name__ + "#": LONG}


def obj(t):
    """The object with this label"""
    if t is None:
        return NULL
    if t == "None":
        return None
    if t not in OBJECTS:
        o = OBJECTS[t] = next((f for p, f in MAKE.items() if t.startswith(p)), Obj)()
        LABELS[id(o)] = t
    return OBJECTS[t]


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, str):
        return "s" + str([ord(c) for c in o])
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0] if o.args else "")
    return LABELS.get(id(o)) or str(o)


def value(x):
    return None if x is NULL else [ord(c) for c in x] if isinstance(x, str) else label(x)


# Texts in memory. An address is told to the model by its place here; 0 is NULL.
TEXTS = [None, b"m", b"p.m", b"p.q.m", b"q.m", b"", b".", b"p.", b".m", "ä.ö".encode(), "ö".encode(), b"m", b"p.q", b"p.m.", b"x" * 300 + b".m"]
BUFFERS = [None] + [ctypes.create_string_buffer(t) for t in TEXTS[1:]]
ADDRESS = [0] + [ctypes.addressof(b) for b in BUFFERS[1:]]


def place(a):
    return ADDRESS.index(a & (2**64 - 1))


def told(name, args, pending):
    """A call of a stand-in: its answer and its number, and the exception that it sets, or None"""
    if name == "state":
        return None, int(label(args[0]) in NOW["state"]), None
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    if name in ("error", "format"):
        words = ["%s: %s" % (args[0].__name__, args[1])] + [label(x.decode()) if isinstance(x, bytes) and id(x) not in LABELS else label(x) for x in args[2:]]
    elif name in ("find", "entry", "hooks", "runextension", "runmodexport"):
        words = [label(a) for a in args[:-1]] + ["-" if args[-1] is None else label(args[-1])]
    else:
        words = list(map(label, args))
    if name != "entry":
        LOG.append("%s(%s)%s" % (name, ", ".join(words), "" if pending is None else " with " + label(pending)))
    if name in ("error", "format"):
        return None, 0, args[0](args[1])
    if name == "badcall":
        return None, 0, SystemError("bad argument")
    if name == "notfound":
        return None, 0, ModuleNotFoundError("no module")
    for f, k, e in NOW["fails"]:
        if f == name and k == n:
            return NULL, -1, e
    if name in ("audit", "exec", "add", "addint"):
        return None, -1 if name == "add" and args[2] is NULL else NOW["nums"].get(name, 0), None
    if name in ("cachedelete", "fclose"):
        return None, 0, None
    if name in ("infobuiltin", "infospec"):
        a, b, c, d = NOW["info"]
        return (a, b, c, ADDRESS[d] if d else None), 0, None
    if name == "find":
        return obj(NOW["found"]), int(NOW["cached"]), None
    if name == "entry":
        e = NOW["entry"]
        return NULL if not e else e, int(e is not None), None
    if name == "hooks":
        return tuple(NOW["hooks"]), 0, None
    if name == "utf8":
        return ADDRESS[NOW["utf8"]], 0, None
    if name == "fopen":
        return NOW["file"], 0, None
    if name in ("getattr", "getattrstring"):
        return NOW["name"], 0, None
    return obj(name), 0, None


def gen_case(rng):
    fn = rng.choices(FNS, [1, 4, 1, 2, 1, 2, 6, 3, 4, 8, 1, 1, 2])[0]
    name = rng.choice(["m", "p.m", "ä", "x y", "\udc80", ""] if rng.random() < 0.3 else ["m", "p.m", "time"])
    if fn in ("fromInitfunc", "createBuiltin") and rng.random() < 0.2:
        name = obj(rng.choice(["None", "int#1", "bytes#1", "mod1", LONG.__name__ + "#1"]))
    info = [rng.choice([name, name, "other"]) if isinstance(name, str) else "other", rng.choice(["path", "m"]), rng.choice(["file", "file", NULL]) if fn != "createDynamic" else "file", rng.choice([0, 1, 2, 9])]
    good = rng.random() < 0.55
    found, cached = (None, rng.random() < 0.3) if good or rng.random() < 0.6 else ("mod9", True)
    calls = {"exec": ["exec"], "execDynamic": ["exec"], "execBuiltin": ["exec"], "create": ["infobuiltin", "utf8", "find", "runextension", "addmodule"], "fromInitfunc": ["getattr", "infobuiltin", "utf8", "find", "runextension"],
             "createBuiltin": ["getattrstring", "infobuiltin", "find", "runextension", "addmodule"], "createDynamic": ["infospec", "find", "audit", "fopen", "runextension", "runmodexport"], "moduleExec": ["fromwide", "add", "addint"]}.get(fn, [])
    fails = [(rng.choice(calls), 0, rng.choice([ValueError, E, KeyError, ImportError, KeyboardInterrupt])("new")) for _ in range(rng.choice([1, 1, 2]))] if calls and not good else []
    if any(f == "find" for f, _, _ in fails):
        found = None
    entry = rng.choice([1001, 1001, 1002, 0, None]) if rng.random() < 0.6 else 1003
    hooks = rng.choice([(2001, 0), (2001, 0), (0, 2002), (0, 2002), (2001, 2002), (0, 0)])
    nums = {k: rng.choice([0, 0, 1]) for k in ("audit", "exec", "add", "addint")}
    state = [k for k in ("mod1", "mod2", "sub1") if rng.random() < 0.3]
    # a failure of the hooks has an exception and two NULLs
    a, b, c, f = NULL, obj(rng.choice(["None", "module1"])), NULL, 0
    if fn in ("exec", "execDynamic", "execBuiltin"):
        a = obj(rng.choice(["mod1", "mod1", "mod2", "sub1", "None", "int#1", "other1"]))
    elif fn == "create":
        a, b, f = name, obj("spec1"), rng.choice([0, 0, 1005])
    elif fn == "fromInitfunc":
        a, f = obj("spec1"), rng.choice([1005, 1005, 1005, 1005, 1005, 0])
    elif fn == "createBuiltin":
        a = obj("spec1")
    elif fn == "createDynamic":
        a, c = obj("spec1"), obj(rng.choice([None, None, "None", "file1"]))
    elif fn == "moduleExec":
        a = obj("mod1")
    elif fn in ("resolve", "swap", "allowed"):
        f = rng.randrange(0 if fn == "swap" else 1, len(TEXTS))
        if fn == "resolve" and rng.random() < 0.7:
            f = 1
    context = rng.choice([0, *range(1, len(TEXTS)), 2, 3, 14])
    if fn == "resolve" and f == 1 and rng.random() < 0.6:
        # a context that ends with the name
        context = rng.choice([2, 3, 4, 8])
    main, mainmem, multi = (rng.random() < 0.3 for _ in range(3))
    gil, over = rng.choice([0, 1, 1]), rng.choice([0, 0, 1, -1, 5, -2**31, 2**31 - 1])
    multi = rng.random() < 0.5
    other = rng.choice([0, 1 << 10, 1 << 11])
    mode = rng.choice(["default", "always", "never", "ä"])
    pending = E("p") if rng.random() < 0.04 and fn not in ("isolated", "multi", "resolve", "swap") else None
    case = {"mod": "corelibs", "fn": "ibx." + fn, "pending": pending and label(pending), "fails": [[g, k, label(e)] for g, k, e in fails], "nums": [list(x) for x in nums.items()], "state": state, "info": [value(info[0]), value(info[1]), value(info[2]), info[3]], "found": found, "cached": cached,
            "entry": entry, "hooks": list(hooks), "name": value(name), "utf8": 4, "file": 3001, "texts": [list(t or b"") for t in TEXTS], "main": main, "mainmem": mainmem, "multi": multi, "gil": gil, "override": over, "mode": mode, "context": context, "a": value(a), "b": value(b), "c": value(c), "f": f}
    LOG.clear()
    NOW.update(seen={}, fails=fails, nums=nums, state=state, info=info, found=found, cached=cached, entry=entry, hooks=hooks, name=name, utf8=4, file=3001)
    flags = other | (shim.main_obmalloc if mainmem else 0) | (shim.multi_interp if multi else 0)
    out, rc, x, ctx = shim.run(FNS.index(fn), pending, a, b, c, ADDRESS[f] if fn in ("resolve", "swap", "allowed") else f, (main, flags, gil, over), mode, ADDRESS[context] if context else None, obj("modules"), told)
    first = str(place(rc)) if fn in ("resolve", "swap") else label(out) if fn in ("create", "fromInitfunc", "createBuiltin", "createDynamic") else str(rc)
    RESULT[id(case)] = {"ok": [first, "-" if x is None else label(x), str(place(ctx))] + list(LOG)}
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += rc != ADDRESS[f] if fn == "resolve" else rc == 1 if fn in ("isolated", "multi") else x is None
    return case


def run_python(c):
    return RESULT.pop(id(c))


def raises(f, kind, text):
    try:
        f()
    except kind as e:
        assert type(e) is kind and str(e).endswith(text), e
    else:
        raise AssertionError(text)


def check():
    """The functions of python3 itself"""
    spec = lambda **k: types.SimpleNamespace(**k)
    for n in ("_abc", "atexit", "_tracemalloc", "errno"):
        s = importlib.machinery.ModuleSpec(n, None)
        m = _imp.create_builtin(s)
        assert type(m) is types.ModuleType and m.__name__ == n
        assert _imp.exec_builtin(m) == 0 and _imp.exec_dynamic(m) == 0
    raises(lambda: _imp.create_builtin(spec(name=5)), TypeError, "name must be string, not int")
    raises(lambda: _imp.create_builtin(spec(name=LONG())), TypeError, "name must be string, not " + "X" * 199)
    raises(lambda: _imp.create_builtin(spec(name="")), ValueError, "name must not be empty")
    raises(lambda: _imp.create_builtin(spec(name="corelibs_ibx_none")), ModuleNotFoundError, "corelibs_ibx_none module not found")
    raises(lambda: _imp.create_builtin(spec()), AttributeError, "has no attribute 'name'")
    assert [f(x) for f in (_imp.exec_builtin, _imp.exec_dynamic) for x in (None, 5, types.ModuleType("x"), Sub("x"), sys)] == [0] * 10
    f = ctypes.pythonapi.PyImport_CreateModuleFromInitfunc
    f.argtypes, f.restype = [ctypes.py_object, ctypes.c_void_p], ctypes.py_object
    raises(lambda: f(spec(name="m"), None), SystemError, "import.c:2604: bad argument to internal function")
    raises(lambda: f(spec(name=5), shim.init_multi), TypeError, "spec name must be string, not int")
    raises(lambda: f(spec(name=LONG()), shim.init_multi), TypeError, "spec name must be string, not corelibs_ibx." + LONG.__name__ if __name__ != "__main__" else LONG.__name__)
    s = importlib.machinery.ModuleSpec("corelibs_ibx_p.m", None)
    m = f(s, shim.init_multi)
    assert m.__name__ == "corelibs_ibx_p.m" and m is not f(s, shim.init_multi)
    # A module that is made by PyModule_Create("m") gets the whole name by the context.
    assert f(s, shim.init_single).__name__ == "corelibs_ibx_p.m"
    sys.modules.pop("corelibs_ibx_p.m", None)
    assert _imp.pyc_magic_number_token == 168627794 and _imp.check_hash_based_pycs == "default"
    g = ctypes.pythonapi.PyInit__imp
    g.restype = ctypes.c_void_p
    name, doc, size, methods, slots = shim.definition(g())
    which = {shim.exec_slot: "exec", shim.abi_slot: "abi", shim.interpreters_slot: "interpreters", shim.gil_slot: "gil"}
    DEFINITION.update(name=name, doc=doc, size=size, methods=methods, slots=[[which[k], v if which[k] in ("interpreters", "gil") else 0] for k, v in slots])
    code = '''if 1:
        import importlib.util, sys, _imp
        seen = []
        sys.addaudithook(lambda e, a: seen.append(a) if e == "import" and len(a) == 5 else None)
        s = importlib.util.find_spec("_testmultiphase")
        if s and s.origin and s.origin.endswith(".so"):
            m = _imp.create_dynamic(s)
            assert seen[-1] == ("_testmultiphase", s.origin, None, None, None) and m.__name__ == "_testmultiphase", seen
            assert _imp.create_dynamic(s, None).__name__ == "_testmultiphase" and _imp.exec_dynamic(m) == 0
            print("the extension module has run")
    '''
    print(subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True).stdout.strip())


DEFINITION = {}
if __name__ == "__main__":
    check()
    first = [True]

    def cases(rng):
        if first:
            first.clear()
            c = {"mod": "corelibs", "fn": "ibx.init"}
            RESULT[id(c)] = {"ok": [DEFINITION["name"], DEFINITION["doc"], str(DEFINITION["size"])] + DEFINITION["methods"] + ["%s %d" % (a, b) for a, b in DEFINITION["slots"]]}
            return c
        return gen_case(rng)
    try:
        common.main(cases, run_python)
    finally:
        # the cases that do not fail, and for resolve, isolated and multi those with the answer that is no default
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
