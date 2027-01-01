"""Importing from C, sys.path_hooks, lazy imports and small functions of _imp, Python/import.c: lean/PyLean/CoreLibs/Imw against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_imw_shim.c with stand-ins for what they call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails. At the start the test calls the functions of this python3 itself."""

import ctypes
import importlib.machinery
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
import types
import warnings
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["PyImport_Import", "PyImport_ImportModule", "PyImport_ImportModuleNoBlock", "PyImport_ImportModuleLevel", "PyImport_ImportModuleAttr", "PyImport_ImportModuleAttrString", "PyImport_ReloadModule", "get_path_importer", "PyImport_GetImporter", "PyImport_SetLazyImportsFilter", "PyImport_GetLazyImportsFilter", "PyImport_SetLazyImportsMode", "PyImport_GetLazyImportsMode",
         "_PyImport_GetDLOpenFlags", "_PyImport_SetDLOpenFlags", "_PyImport_InitDefaultImportFunc", "_PyImport_IsDefaultImportFunc", "_PyImport_IsDefaultLazyImportFunc", "_imp_lock_held_impl", "_imp_acquire_lock_impl", "_imp_release_lock_impl", "_imp_extension_suffixes_impl", "_imp_init_frozen_impl", "_imp__override_frozen_modules_for_tests_impl", "_imp__override_multi_interp_extensions_check_impl", "_imp_source_hash_impl"]


def made():
    """The shim, with the text of the functions"""
    text = (SRC / "Python/import.c").read_text()
    a = text.index("#define MODULES(interp)")
    b = text.index("#endif", text.index("#define LAZY_IMPORTS_UNLOCK(interp)\n")) + len("#endif\n")
    parts = [text[a:b]]
    # PyImport_ImportModuleNoBlock() and the others call some that stand behind them: those that are called come first.
    order = [n for n in re.findall(r"^(\w+)\(", text, re.M) if n in NAMES]
    order.sort(key=lambda n: (n not in ("PyImport_Import", "get_path_importer"), n != "PyImport_ImportModule", n != "PyImport_ImportModuleAttr"))
    for n in dict.fromkeys(order):
        m = re.search(r"^[^\n;]*\n%s\([^;]*?\)\n(/\*[^\n]*\*/\n)?\{\n.*?^\}\n" % n, text, re.M | re.S)
        parts.append(m[0])
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "imw_source.h").write_text("\n".join(parts))
        Path(tmp, "imw_names.h").write_text("".join("#define %s tested_%s\n" % (n, n) for n in NAMES))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_imw_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
FNS = ["import", "importModule", "noBlock", "importLevel", "attr", "attrString", "reload", "pathImporter", "importer", "setFilter", "getFilter", "setMode", "getMode", "getDlopen", "setDlopen", "initDefault", "isDefault", "isDefaultLazy", "lockHeld", "acquireLock", "releaseLock", "suffixes", "initFrozen", "overrideFrozen", "overrideMulti", "sourceHash"]
CALLS = {"import": ["newlist", "globals", "newdict", "ensurebuiltins", "getitem", "getattr", "callfunction", "lookup"], "importLevel": ["str", "importlevel"], "pathImporter": ["listsize", "getref", "setitem", "listitem"], "initDefault": ["getrefstring"], "suffixes": ["newlist", "str", "append"], "initFrozen": ["frozen", "addmodule"], "overrideMulti": ["long"], "sourceHash": ["bytes"]}
CALLS["importModule"] = CALLS["import"] + ["str"]
CALLS["noBlock"] = CALLS["importModule"] + ["warn", "warn"]
CALLS["attr"] = CALLS["import"] + ["getattr"]
CALLS["attrString"] = CALLS["importModule"] + ["getattr"]
CALLS["reload"] = CALLS["importModule"] + ["getmodule", "getmodule", "method", "method"]
CALLS["importer"] = CALLS["pathImporter"] + ["sysattr", "sysattr"]
NUMBERS = {"warn", "setitem", "append", "listsize", "frozen", "lock", "unlock", "keyerror"}
COUNT = {}
RESULT = {}
LOG = []
KEEP = []
NOW = {}


class Obj:
    def __init__(self, text):
        self.text = text


class Func(Obj):
    def __call__(self):
        pass


class E(Exception):
    pass


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, Obj):
        return o.text
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0])
    return str(list(o) if isinstance(o, bytes) else o)


def told(name, args, pending):
    """A call of a stand-in: its answer, and the exception that it sets, or None. Names with ? are questions and are not noted."""
    if name == "failed?":
        return int(NOW["failed"]), None
    if name in ("dict?", "list?"):
        return NOW["nums"][name], None
    text = "%s(%s)" % (name, ", ".join(map(label, args)))
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append(text + ("" if pending is None else " with " + label(pending)))
    if name == "keyerror":
        return 0, KeyError(label(args[0]))
    fail = NOW["fail"]
    NOW["failed"] = bad = fail is not None and fail[0] == name and fail[1] == n
    if bad:
        return -1 if name in NUMBERS else NULL, fail[2]
    if name in NUMBERS:
        return NOW["nums"].get(name, 0), None
    if name == "call" and NOW["hooks"][n] is not None:
        return NULL, NOW["hooks"][n] or None
    if name in NOW["absent"]:
        return NULL, None
    o = Obj(text)
    KEEP.append(o)
    return o, None


TEXTS = ["a", "json", "pkg.sub", "", "ä", "x y", "__main__", "\U0001f40d", ".cpython-315-x86_64-linux-gnu.so", ".abi3.so", ".so"]
INTS = [0, 1, 2, -1, 3, 258, 2**31 - 1, -2**31]


def gen_case(rng):
    i = rng.randrange(len(FNS) + 10)
    i = i if i < len(FNS) else rng.choice([0, 0, 7, 7, 7, 8, 6, 15, 21, 25])
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.15 else None
    fail = None
    if fn in CALLS and rng.random() < 0.35:
        name = rng.choice(CALLS[fn])
        fail = (name, rng.choice([0, 0, 1]), rng.choice([MemoryError, ValueError, E, KeyError, KeyboardInterrupt, ImportError])("new"))
    left = rng.randrange(5)
    hooks = [rng.choice([None, None, ImportError("h"), ImportError("h"), ModuleNotFoundError("h"), ModuleNotFoundError("h"), ValueError("h")]) for _ in range(left)]
    hooks = [False if h is not None and rng.random() < 0.05 else h for h in hooks]
    nums = {"dict?": int(rng.random() < 0.8), "list?": int(rng.random() < 0.9), "listsize": left, "frozen": rng.choice([0, 1, 1])}
    if fn == "importer" or fn == "pathImporter":
        nums["dict?"] = int(rng.random() < 0.9)
    absent = [x for x, p in (("globals", 0.3), ("lookup", 0.1), ("getmodule", 0.4), ("getref", 0.75), ("getrefstring", 0.1)) if rng.random() < p]
    flt, func, lazy = (rng.choice([NULL, Obj(x)]) for x in ("F", "I", "Z"))
    mode, dlopen, frozen, multi = (rng.choice(INTS) for _ in range(4))
    locked, mine, main = (rng.random() < 0.5 for _ in range(3))
    b = rng.choice([NULL, None, Obj("b"), Func("f"), func, lazy]) if fn in ("setFilter", "isDefault", "isDefaultLazy", "importLevel") else Obj("b")
    c, d = (rng.choice([NULL, None, Obj(x)]) if fn == "importLevel" else Obj(x) for x in ("c", "d"))
    text, text2 = rng.choice(TEXTS), rng.choice(TEXTS)
    n = rng.choice(INTS)
    if fn == "sourceHash":
        n = rng.choice([0, 1, -1, 2**63 - 1, -2**63, rng.randrange(-2**63, 2**63)])
    suffixes = tuple(rng.choice(TEXTS) for _ in range(rng.randrange(5)))
    source = bytes(rng.randrange(256) for _ in range(rng.randrange(12)))
    opt = lambda o: None if o is NULL else label(o)
    case = {"mod": "corelibs", "fn": "imw." + fn, "fail": fail and [fail[0], fail[1], label(fail[2])], "nums": list(map(list, nums.items())), "hooks": [None if h is None else "" if h is False else label(h) for h in hooks], "absent": absent, "pending": pending and label(pending),
            "filter": opt(flt), "func": opt(func), "lazy": opt(lazy), "mode": mode, "dlopen": dlopen, "frozen": frozen, "multi": multi, "locked": locked, "mine": mine, "main": main, "b": opt(b), "c": opt(c), "d": opt(d), "text": text, "text2": text2, "number": n, "suffixes": list(suffixes), "source": list(source)}
    LOG.clear()
    KEEP.clear()
    NOW.update(seen={}, fail=fail, nums=nums, hooks=hooks, absent=absent, failed=False)
    out, end, e, *after = shim.run(i, pending, (flt, func, lazy), (mode, dlopen, frozen, multi), (locked, mine, main), Obj("name"), b, c, d, text, text2, n, suffixes, source, told)
    r = end if end is not None else "-" if fn == "setDlopen" else label(out)
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += r not in ("NULL", "-1")
    RESULT[id(case)] = {"ok": [r, "-" if e is None else label(e), *map(label, after)] + LOG}
    return case


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """The functions of this python3"""
    import _imp
    import json
    api, obj, text = ctypes.pythonapi, ctypes.py_object, ctypes.c_char_p

    def f(name, *args, result=obj):
        g = getattr(api, name)
        g.argtypes, g.restype = args, result
        return g

    def raises(t, e, f, *a):
        try:
            f(*a)
        except e as y:
            assert str(y) == t, y
        else:
            raise AssertionError(f)

    imp, mod = f("PyImport_Import", obj), f("PyImport_ImportModule", text)
    assert imp("json") is json and mod(b"json.decoder") is json.decoder
    raises("No module named 'corelibs_imw_no'", ModuleNotFoundError, mod, b"corelibs_imw_no")
    assert f("PyImport_ImportModuleAttrString", text, text)(b"json", b"dumps") is json.dumps and f("PyImport_ImportModuleAttr", obj, obj)("json", "loads") is json.loads
    raises("module 'json' has no attribute 'no'", AttributeError, api.PyImport_ImportModuleAttrString, b"json", b"no")
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        assert f("PyImport_ImportModuleNoBlock", text)(b"json") is json
    assert [(x.category, str(x.message)) for x in w] == [(DeprecationWarning, "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.")]
    assert f("PyImport_ReloadModule", obj)(types) is types
    raises("reload() argument must be a module", TypeError, api.PyImport_ReloadModule, 5)

    # The function __import__ of the builtins of the globals; its answer is not the result.
    calls = []
    space = {"__builtins__": {"__import__": lambda *a: calls.append(a) or 7}, "imp": imp}
    assert eval("imp('json')", space) is json and len(calls) == 1 and calls[0][0] == "json" and calls[0][1] is space and calls[0][2] is space and calls[0][3:] == ([], 0)
    raises("'corelibs_imw_no'", KeyError, eval, "imp('corelibs_imw_no')", space)
    raises("'__import__'", KeyError, eval, "imp('json')", {"__builtins__": {}, "imp": imp})

    get = f("PyImport_GetImporter", obj)
    hooks, cache = sys.path_hooks, sys.path_importer_cache
    try:
        log = []

        def hook(r):
            def h(p):
                log.append((r, sys.path_importer_cache.get(p, 0)))
                if isinstance(r, type):
                    raise r("hook")
                return r
            return h

        sys.path_importer_cache = {}
        sys.path_hooks = [hook(ImportError), hook(ModuleNotFoundError), hook("finder"), hook("other")]
        assert get("/x") == "finder" and log == [(ImportError, None), (ModuleNotFoundError, None), ("finder", None)] and sys.path_importer_cache == {"/x": "finder"}
        assert get("/x") == "finder" and len(log) == 3
        sys.path_hooks = [hook(ValueError), hook("finder")]
        raises("hook", ValueError, get, "/y")
        assert sys.path_importer_cache["/y"] is None and get("/y") is None
        sys.path_hooks = [hook(ImportError)]
        assert get("/z") is None and sys.path_importer_cache["/z"] is None
        sys.path_hooks = (hook("finder"),)
        raises("sys.path_hooks is not a list", RuntimeError, get, "/w")
        sys.path_hooks, sys.path_importer_cache = [], None
        raises("sys.path_importer_cache is not a dict", RuntimeError, get, "/w")
        sys.path_importer_cache = {}
        del sys.path_hooks
        raises("lost sys.path_hooks", RuntimeError, get, "/w")
    finally:
        sys.path_hooks, sys.path_importer_cache = hooks, cache

    def g():
        _imp.acquire_lock()
        _imp.acquire_lock()
        a = _imp.lock_held()
        _imp.release_lock()
        b = _imp.lock_held()
        _imp.release_lock()
        return a, b, _imp.lock_held()

    assert g() == (True, True, False)
    raises("not holding the import lock", RuntimeError, _imp.release_lock)
    assert _imp.extension_suffixes() == importlib.machinery.EXTENSION_SUFFIXES and ".abi3.so" in _imp.extension_suffixes() and _imp.extension_suffixes() is not _imp.extension_suffixes()
    assert _imp.init_frozen("corelibs_imw_no") is None
    old = sys.modules.pop("__phello__", None)
    m = _imp.init_frozen("__phello__")
    assert type(m) is types.ModuleType and sys.modules["__phello__"] is m
    del sys.modules["__phello__"]
    raises("_imp._override_multi_interp_extensions_check() cannot be used in the main interpreter", RuntimeError, _imp._override_multi_interp_extensions_check, 0)
    assert _imp._override_frozen_modules_for_tests(0) is None
    assert type(_imp.source_hash(1, b"a")) is bytes and len(_imp.source_hash(1, b"a")) == 8 and _imp.source_hash(-1, b"a") != _imp.source_hash(1, b"a")
    old = sys.getdlopenflags()
    get, put = f("PyImport_GetLazyImportsMode", result=ctypes.c_int), f("PyImport_SetLazyImportsMode", ctypes.c_int, result=ctypes.c_int)
    mode = get()
    assert put(1) == 0 and get() == 1 and sys.get_lazy_imports() == "all" and put(mode) == 0
    put = f("PyImport_SetLazyImportsFilter", obj, result=ctypes.c_int)
    assert put(len) == 0 and sys.get_lazy_imports_filter() is len
    raises("filter provided but is not callable", ValueError, put, 5)
    assert sys.get_lazy_imports_filter() is len and put(None) == 0 and sys.get_lazy_imports_filter() is None


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give an object or a number that is no error
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
