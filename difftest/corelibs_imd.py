"""sys.modules as C uses it, Python/import.c: lean/PyLean/CoreLibs/Imd against the C functions.

corelibs_imd_shim.c has the source with stand-ins for what the functions call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails. At the start the test calls the functions of this python3 itself, with its own sys.modules and with mappings in the place of it."""

import ctypes
import sys
import types

import common
from corelibs_cln import build

shim = build("corelibs_imd_shim")
NULL = shim.NULL
FNS = ["acquire", "release", "reinit", "initModules", "getModules", "modulesRef", "clearModules", "getDict", "moduleDict", "setModule", "setModuleString", "lookup", "initLazy", "clearLazy", "timeName", "ensure", "getModule", "addHeld", "addModule", "addRef", "addObject", "addString", "remove"]
CALLS = {"initModules": ["newdict"], "setModule": ["setitem"], "setModuleString": ["setitemstring"], "lookup": ["getitem"], "initLazy": ["newdict", "newset"], "timeName": ["encode"], "ensure": ["getattr", "isinitializing", "method", "encode"], "getModule": ["getitem", "getattr", "isinitializing", "method", "encode"], "addHeld": ["getitem", "newmodule", "setitem"], "remove": ["dictpop", "delitem"]}
CALLS["addModule"] = CALLS["addHeld"]
CALLS["addRef"] = ["str"] + CALLS["addHeld"]
CALLS["addObject"] = ["weakref"] + CALLS["addHeld"]
CALLS["addString"] = ["str"] + CALLS["addObject"]
NUMBERS = {"setitem", "setitemstring", "dictpop", "delitem", "isinitializing", "lock", "unlock", "fputs", "fprintf", "trim"}
COUNT = {}
RESULT = {}
LOG = []
KEEP = []
NOW = {}


class Obj:
    def __init__(self, text):
        self.text = text


class E(Exception):
    pass


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, Obj):
        return o.text
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0])
    return str(o)


def told(name, args, pending):
    """A call of a stand-in: its answer, and the exception that it sets, or None. Names with ? are questions about an object and are not noted."""
    if name == "failed?":
        return int(NOW["failed"]), None
    if name == "ismodule?":
        return int(label(args[0]) in NOW["modulelike"]), None
    if name == "dictexact?":
        return int(NOW["dict"]), None
    if name == "bytes?":
        return label(args[0]).encode(), None
    text = "%s(%s)" % (name, ", ".join(map(label, args)))
    if name == "target":
        if not NOW["nums"]["target"]:
            return NULL, None
        o = Obj(text)
        KEEP.append(o)
        return o, None
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append(text + ("" if pending is None else " with " + label(pending)))
    fail = NOW["fail"]
    NOW["failed"] = bad = fail is not None and fail[0] == name and fail[1] == n
    if bad:
        return -1 if name in NUMBERS else NULL, fail[2]
    if name in NUMBERS:
        return NOW["nums"].get(name, 0), None
    if name == "getattr" and not NOW["nums"]["getattr"]:
        return NULL, None
    if name == "getitem":
        return NOW["found"][n], None
    o = Obj(text)
    KEEP.append(o)
    return o, None


TEXTS = ["a", "json", "pkg.sub", "", "ä", "x y", "__main__", "\U0001f40d"]


def gen_case(rng):
    i = rng.randrange(len(FNS) + 8)
    i = i if i < len(FNS) else rng.choice([15, 16, 16, 16, 18, 20, 20, 22])
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.15 else None
    fail = None
    if fn in CALLS and rng.random() < 0.3:
        name = rng.choice(CALLS[fn])
        e = rng.choice([MemoryError, ValueError, E, KeyError, KeyboardInterrupt])("new")
        if name == "delitem" and rng.random() < 0.5:
            e = KeyError("gone")
        fail = (name, rng.choice([0, 0, 1]) if name == "getitem" else 0, e)
    a, b = Obj("module a"), Obj("object b")
    first = rng.choice([a, a, a, b, None, NULL])
    found = [first, first if rng.random() < 0.7 else rng.choice([a, b, None, NULL])]
    nums = {"target": rng.choice([0, 1, 1]), "getattr": rng.choice([0, 1, 1, 1]), "isinitializing": rng.choice([0, 0, 1]), "dictpop": rng.randrange(2), "setitem": 0}
    # _PyImport_ClearModules() may not be called without modules.
    modules = Obj("D") if fn == "clearModules" or rng.random() < 0.9 else NULL
    lazy, lazypending = (rng.choice([NULL, Obj(x)]) for x in ("L", "P"))
    o = rng.choice([a, b])
    header, level, time = rng.choice([0, 1]), rng.randrange(4), rng.choice([0, 1, 2, 2])
    text = rng.choice(TEXTS)
    c = {"mod": "corelibs", "fn": "imd." + fn, "fail": fail and [fail[0], fail[1], label(fail[2])], "nums": list(map(list, nums.items())), "found": [None if x is NULL else label(x) for x in found], "modulelike": ["module a"], "dict": rng.random() < 0.5, "pending": pending and label(pending),
         "modules": None if modules is NULL else "D", "lazymodules": None if lazy is NULL else "L", "lazypending": None if lazypending is NULL else "P", "header": header, "level": level, "importtime": time, "object": label(o), "text": text, "fatal": rng.random() < 0.5}
    LOG.clear()
    KEEP.clear()
    NOW.update(seen={}, fail=fail, nums=nums, found=found, modulelike=["module a"], dict=c["dict"], failed=False)
    out, end, e, *after = shim.run(i, pending, (modules, lazy, lazypending, Obj("importlib")), (header, level, time), Obj("name"), o, text, c["fatal"], told)
    if e is not None and e.__context__ is not None:
        LOG.append("setcontext(%s, %s)" % (label(e), label(e.__context__)))
    empty = fn in ("acquire", "release", "reinit", "clearModules", "clearLazy", "remove")
    r = end if end is not None else "-" if empty else label(out)
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += (r not in ("NULL", "-1") and ": " not in r)
    RESULT[id(c)] = {"ok": [r, "-" if e is None else label(e), *map(label, after)] + LOG}
    return c


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """The functions of this python3"""
    api = ctypes.pythonapi
    obj, text = ctypes.py_object, ctypes.c_char_p
    get, add, addref, addstr = api.PyImport_GetModule, api.PyImport_AddModuleObject, api.PyImport_AddModuleRef, api.PyImport_AddModule
    get.argtypes = add.argtypes = [obj]
    addref.argtypes = addstr.argtypes = [text]
    get.restype = add.restype = addref.restype = addstr.restype = ctypes.c_void_p

    def call(f, x):
        """The object, None for NULL; the reference that the call gives is not taken back"""
        p = f(x)
        return None if p is None else ctypes.cast(p, obj).value

    def raises(t, e, f, x):
        try:
            f(x)
        except e as y:
            assert str(y) == t, y
        else:
            raise AssertionError(f)

    name = "corelibs_imd_made"
    assert call(get, "types") is types and call(get, name) is None
    raises("cannot use 'list' as a dict key (unhashable type: 'list')", TypeError, get, [])
    m = call(addref, name.encode())
    assert type(m) is types.ModuleType and m.__name__ == name and sys.modules[name] is m and call(addstr, name.encode()) is m and call(add, name) is m and call(get, name) is m
    sys.modules[name] = None
    assert call(get, name) is None and sys.modules[name] is None
    n = call(add, name)
    assert n is not m and sys.modules[name] is n
    sys.modules[name] = 5
    assert call(get, name) == 5 and type(call(add, name)) is types.ModuleType

    class Spec:
        @property
        def _initializing(self):
            del sys.modules[name]
            return False

    m.__spec__ = Spec()
    sys.modules[name] = m
    assert get(name) is None and name not in sys.modules

    class Bad:
        @property
        def _initializing(self):
            raise ValueError("spec")

    m.__spec__ = Bad()
    sys.modules[name] = m
    raises("spec", ValueError, get, name)
    del sys.modules[name]

    class Forgets(dict):
        def __setitem__(self, k, v):
            pass

        def __getitem__(self, k):
            raise KeyError(k)

    real = shim.swap(Forgets())
    try:
        try:
            add(name)
        except RuntimeError as e:
            r = str(e)
    finally:
        shim.swap(real)
    assert r == "sys.modules does not hold a strong reference to the module"


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give an object or a number that is no error
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
