"""Running the code of a module from C, frozen modules, the file names of code objects, the loaders of importlib and the magic number, Python/import.c: lean/PyLean/CoreLibs/Ime against the C functions.

A case is of one of three kinds. In the first the test calls the function of this python3 itself, with what its callees give arranged by the test: importlib._bootstrap._bootstrap_external is replaced, the code object and the table PyImport_FrozenModules are made for the case. In the second the text of the functions is cut out of import.c as it is and compiled in corelibs_ime_shim.c with stand-ins for what they call, so that each call can fail. The third is about code objects, with _imp._fix_co_filename() itself and, for other old names, with the text that was cut out."""

import ctypes
import marshal
import os
import re
import sys
import tempfile
import types
import warnings
from pathlib import Path

import common
from corelibs_cln import SRC, build

import _imp
import _frozen_importlib
import _warnings

NAMES = ["PyImport_ExecCodeModule", "PyImport_ExecCodeModuleEx", "PyImport_ExecCodeModuleWithPathnames", "module_dict_for_exec", "exec_code_in_module", "PyImport_ExecCodeModuleObject", "update_code_filenames", "update_compiled_module", "PyImport_ImportFrozenModuleObject", "PyImport_ImportFrozenModule", "_PyImport_GetImportlibLoader", "_PyImport_GetImportlibExternalLoader", "_PyImport_BlessMyLoader", "_PyImport_ImportlibModuleRepr"]


def made():
    """The shim, with the text of the types and functions"""
    text = (SRC / "Python/import.c").read_text()
    kinds = []
    for start, end in (("typedef enum {\n    FROZEN_OKAY", "} frozen_status;\n"), ("struct frozen_info {\n", "};\n")):
        a = text.index(start)
        kinds.append(text[a:text.index(end, a) + len(end)])
    parts = [re.search(r"^[^\n;]*\n%s\([^;]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S)[0] for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "ime_types.h").write_text("\n".join(kinds))
        # The functions that are declared in a header come later in the file than their callers.
        Path(tmp, "ime_source.h").write_text("\n".join(parts))
        Path(tmp, "ime_names.h").write_text("".join("#define %s tested_%s\n" % (n, n) for n in NAMES if "mport_" in n))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_ime_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
FNS = ["moduleDict", "exec", "execObject", "execPaths", "execModule", "execEx", "frozen", "frozenName", "loader", "externalLoader", "bless", "moduleRepr"]
CALLS = {"moduleDict": ["addmodule", "contains", "setitem"], "exec": ["eval", "lookup"]}
CALLS["execObject"] = CALLS["moduleDict"] + CALLS["exec"] + ["getattr", "methodobjs"]
CALLS["execPaths"] = CALLS["execObject"] + ["str", "decodefs", "decodefs", "getattr", "methodone", "methodone"]
CALLS["execModule"] = CALLS["execObject"] + ["str"]
CALLS["execEx"] = CALLS["execObject"] + ["str", "decodefs"]
CALLS["frozen"] = CALLS["moduleDict"] + CALLS["exec"] + ["unmarshal", "newlist", "setitemstring", "setitemstring", "str"]
CALLS["frozenName"] = CALLS["frozen"] + ["intern"]
CALLS["loader"] = CALLS["externalLoader"] = ["getattr"]
CALLS["bless"] = ["getattr", "methodformat"]
CALLS["moduleRepr"] = ["methodformat"]
STATUS = ["okay", "badName", "notFound", "disabled", "excluded", "invalid"]
NUMBERS = {"contains", "setitem", "setitemstring", "remove", "format", "find", "frozenerror"}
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


def base():
    pass


CO = base.__code__.replace(co_filename="co.filename")


def label(o):
    if o is NULL:
        return "NULL"
    if o is CO:
        return "co"
    if isinstance(o, Obj):
        return o.text
    if isinstance(o, UnicodeDecodeError):
        return "UnicodeDecodeError: %s" % o
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0] if o.args else "")
    return o.decode("latin-1") if isinstance(o, bytes) else str(o)


def told(name, args, pending):
    """A call of a stand-in: its answer, and the exception that it sets, or None"""
    text = "%s(%s)" % (name, ", ".join(map(label, args)))
    if name in ("dict", "builtins"):
        o = Obj(text) if name == "dict" else NOW["builtins"]
        KEEP.append(o)
        return o, None
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append(text + ("" if pending is None else " with " + label(pending)))
    for f, k, e in NOW["fails"]:
        if f == name and k in (n, -1):
            return -1 if name in NUMBERS else NULL, e
    if name == "format":
        return 0, ImportError(args[0].replace("%R", NOW["repr"]))
    if name == "frozenerror":
        return 0, NOW["refused"]
    if name in NUMBERS:
        return NOW["nums"].get(name, 0), None
    if name in NOW["absent"]:
        return NULL, None
    o = Obj(text)
    KEEP.append(o)
    return o, None


TEXTS = ["a", "json", "pkg.sub", "", "ä", "x y", "__main__", "\U0001f40d", "<string>", "/usr/lib/x.py", "x.pyc", "\udc80"]


def nul(s):
    return s.encode("utf-8", "surrogatepass")


def case(fn, real=False, pending=None, fails=(), absent=(), nums=(), rep="'name'", refused=ImportError("refused"), status="okay", package=False, origname=None, builtins="builtins", interp=True, text=b"", p=None, cp=None, path=None, cpath=None):
    opt = lambda b: None if b is None else list(b)
    return {"mod": "corelibs", "fn": "ime." + fn, "real": real, "pending": pending and label(pending), "fails": [[a, b, label(c)] for a, b, c in fails], "absent": list(absent), "nums": [list(x) for x in nums], "repr": rep, "refused": label(refused), "status": status, "package": package,
            "origname": opt(origname), "builtins": builtins, "interp": interp, "text": list(text), "p": p, "cp": cp, "path": opt(path), "cpath": opt(cpath)}


def cut(rng):
    """A case with the text that was cut out"""
    i = rng.choice([0, 1, 2, 2, 3, 3, 3, 4, 5, 6, 6, 6, 6, 7, 8, 9, 10, 11])
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.15 else None
    fails = [(rng.choice(CALLS[fn]), rng.choice([0, 0, 1, -1]), rng.choice([MemoryError, ValueError, E, KeyError, KeyboardInterrupt, ImportError])("new")) for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]
    absent = ["lookup"] if rng.random() < 0.15 else []
    nums = {"contains": rng.choice([0, 0, 1])}
    status = rng.choice(STATUS) if rng.random() < 0.3 else "okay"
    package, interp = rng.random() < 0.5, rng.random() < 0.95
    text, path, cpath, origname = (nul(rng.choice(TEXTS)) for _ in range(4))
    path, cpath, origname = (None if rng.random() < 0.4 else x for x in (path, cpath, origname))
    builtins = None if rng.random() < 0.05 else "builtins"
    p, cp = (rng.choice([None, x]) for x in ("p", "cp"))
    if fn == "exec":
        p = "p"
    refused = ImportError("refused")
    c = case(fn, False, pending, fails, absent, nums.items(), "'name'", refused, status, package, origname, builtins, interp, text, p, cp, path, cpath)
    LOG.clear()
    KEEP.clear()
    NOW.update(seen={}, fails=fails, absent=absent, nums=nums, repr="'name'", refused=refused, builtins=NULL if builtins is None else Obj("builtins"))
    obj = lambda x: NULL if x is None else Obj(x)
    out, end, e = shim.run(i, pending, Obj("name"), CO, obj(p), obj(cp), text, path, cpath, (interp, STATUS.index(status), package), origname, Obj("importlib"), Obj("info"), told)
    r = end if end is not None else label(out)
    if r == "None":
        r = "NULL"
    RESULT[id(c)] = {"ok": [r, "-" if e is None else label(e)] + LOG}
    count(fn, r in ("NULL", "-1"))
    return c


def count(fn, failed):
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += not failed


# ---- the functions of this python3
api = ctypes.pythonapi


def function(name, result, *args):
    f = getattr(api, name)
    f.argtypes, f.restype = args, result
    return f


obj, chars = ctypes.py_object, ctypes.c_char_p
execModule, execEx, execPaths = function("PyImport_ExecCodeModule", obj, chars, obj), function("PyImport_ExecCodeModuleEx", obj, chars, obj, chars), function("PyImport_ExecCodeModuleWithPathnames", obj, chars, obj, chars, chars)
execObject = function("PyImport_ExecCodeModuleObject", obj, obj, obj, ctypes.c_void_p, ctypes.c_void_p)
importFrozen, importFrozenObject = function("PyImport_ImportFrozenModule", ctypes.c_int, chars), function("PyImport_ImportFrozenModuleObject", ctypes.c_int, obj)
EXTERNAL = _frozen_importlib._bootstrap_external
NEW = ["corelibs_ime_a", "corelibs_ime_ä", "corelibs_ime.b", "corelibs_ime_\U0001f40d"]
DO = {"": "", "gone": "; del sys.modules[__name__]", "other": "; sys.modules[__name__] = sys.corelibs_ime_other", "raises": "; raise sys.corelibs_ime_raise", "exits": "; del sys.modules[__name__]; raise sys.corelibs_ime_raise"}


class Frozen(ctypes.Structure):
    _fields_ = [("name", chars), ("code", ctypes.c_void_p), ("size", ctypes.c_int), ("is_package", ctypes.c_int)]


FROZEN = ctypes.c_void_p.in_dll(api, "PyImport_FrozenModules")


def source(name, do):
    return compile("import sys; sys.corelibs_ime_hook(globals(), locals())" + DO[do], "co.filename", "exec")


def real(rng):
    """A case with the function of this python3"""
    fn = rng.choice(["execObject", "execPaths", "execPaths", "execModule", "execEx", "frozen", "frozen", "frozenName", "moduleRepr", "bless"])
    if fn in ("moduleRepr", "bless"):
        return realMethod(rng, fn)
    name = rng.choice(NEW)
    do = rng.choice(["", "", "", "gone", "other", "raises", "exits"])
    error = rng.choice([ValueError, E, KeyboardInterrupt, ImportError, MemoryError])("code")
    fails, absent = [], []
    text = name.encode()
    log = []
    old = rng.choice([None, None, "module", "module", "object", "builtins"])
    mapping = sys.modules
    mapping.pop(name, None)
    if old is not None:
        mapping[name] = None if old == "object" else types.ModuleType(name)
        if old == "builtins":
            mapping[name].__dict__["__builtins__"] = __builtins__
    nums = {"contains": int(old == "builtins")}
    path, cpath = (rng.choice([None, x]) for x in (b"/p\xff\xc3\xa4.py", b"/c/p.cpython-315.pyc"))
    if fn in ("execModule", "execObject"):
        path = path if fn == "execObject" else None
    if fn in ("execModule", "execEx"):
        cpath = None
    frozen = fn.startswith("frozen")
    ids = "name" if fn in ("execObject", "frozen") else "%s(%s)" % ("intern" if frozen else "str", text.decode("latin-1"))
    lab = {name: ids, "co.filename": "co.filename", "source": "methodone(getattr(importlib, _bootstrap_external), _get_sourcefile, decodefs(%s))" % (cpath or b"").decode("latin-1")}
    for x in (path, cpath):
        if x is not None:
            lab[os.fsdecode(x)] = ("p" if x == path else "cp") if fn == "execObject" else "decodefs(%s)" % x.decode("latin-1")
    dict_ = "dict(addmodule(%s))" % ids

    def which(d):
        return dict_ if name in mapping and d is mapping[name].__dict__ else "?"

    def hook(g, l):
        assert "__builtins__" in g
        box.append(g)
        log.append("eval(%s, %s, %s)" % ("unmarshal(info)" if frozen else "co", which(g), which(l)))

    class External:
        @staticmethod
        def _get_sourcefile(*a):
            log.append("methodone(getattr(importlib, _bootstrap_external), _get_sourcefile, %s)" % ", ".join(lab[x] for x in a))
            if "source" in bad:
                raise E("source")
            return "source"

        @staticmethod
        def _fix_up_module(d, *a):
            log.append("methodobjs(getattr(importlib, _bootstrap_external), _fix_up_module, %s, %s)" % (which(d), ", ".join(lab[x] for x in a)))
            if "fix" in bad:
                raise E("fix")

    box = []
    bad = [x for x in ("source", "fix", "external", "name") if rng.random() < 0.12]
    if "name" in bad and fn not in ("execObject", "frozen") and old is None:
        text = b"corelibs_ime_\xff"
        try:
            text.decode()
        except UnicodeDecodeError as e:
            fails.append(("intern" if frozen else "str", 0, e))
    if do in ("raises", "exits"):
        fails.append(("eval", 0, error))
    elif do == "gone":
        absent.append("lookup")
    status, package, origname, refused = "okay", False, None, ImportError("-")
    other = Obj("other")
    sys.corelibs_ime_hook, sys.corelibs_ime_other, sys.corelibs_ime_raise = hook, other, error
    co = source(name, do)
    e = None
    if frozen:
        package = rng.random() < 0.5
        status = rng.choice(["okay", "okay", "okay", "okay", "notFound", "excluded", "invalid", "marshal", "nocode"])
        origname = text
        data = marshal.dumps(co)
        if status == "excluded":
            refused = ImportError("Excluded frozen object named %r" % name)
        elif status == "invalid":
            data = b"\0" + data
            refused = ImportError("Frozen object named %r is invalid" % name)
        elif status == "marshal":
            data, status = b"?", "okay"
            fails.append(("unmarshal", 0, ImportError("Frozen object named %r is invalid" % name)))
        elif status == "nocode":
            data, status = marshal.dumps(5), "okay"
            fails.append(("unmarshal", 0, TypeError("frozen object %r is not a code object" % name)))
        buf = ctypes.create_string_buffer(data, len(data))
        size = len(data) * (-1 if package and rng.random() < 0.5 else 1)
        table = (Frozen * 2)(Frozen(b"corelibs_ime_no" if status == "notFound" else text, None if status == "excluded" else ctypes.addressof(buf), size, int(package and size > 0)), Frozen(None, None, 0, 0))
        was, FROZEN.value = FROZEN.value, ctypes.addressof(table)
        try:
            r = importFrozenObject(name) if fn == "frozen" else importFrozen(text)
        except BaseException as x:
            r, e = -1, x
        finally:
            FROZEN.value = was
        r = str(r)
    else:
        fails += [(a, -1, b) for a, b in (("methodone", E("source")), ("methodobjs", E("fix")), ("getattr", AttributeError("module 'importlib._bootstrap' has no attribute '_bootstrap_external'"))) if {"methodone": "source", "methodobjs": "fix", "getattr": "external"}[a] in bad]
        if "external" in bad:
            del _frozen_importlib._bootstrap_external
        else:
            _frozen_importlib._bootstrap_external = External
        q, cq = (None if x is None else os.fsdecode(x) for x in (path, cpath))
        try:
            if fn == "execObject":
                r = execObject(name, co, *(None if x is None else id(x) for x in (q, cq)))
            elif fn == "execPaths":
                r = execPaths(text, co, path, cpath)
            elif fn == "execEx":
                r = execEx(text, co, path)
            else:
                r = execModule(text, co)
            assert r is mapping[name] and (do != "other" or r is other)
            r = "lookup(%s)" % ids
        except BaseException as x:
            r, e = "NULL", x
        finally:
            _frozen_importlib._bootstrap_external = EXTERNAL
    there = name in mapping
    d = box[0] if r == "1" else None
    res = [r, "-" if e is None else label(e)] + log
    removed = not there and do != "gone" and r in ("NULL", "-1") and bool(log) and any(x.startswith("eval") for x in log)
    res.append("removed" if removed else "stays")
    if r == "1" and d is not None:
        if package:
            assert d["__path__"] == [] and type(d["__path__"]) is list
            res.append("setitemstring(%s, __path__, newlist())" % dict_)
        else:
            assert "__path__" not in d
        assert d["__origname__"] == name and type(d["__origname__"]) is str
        res.append("setitemstring(%s, __origname__, str(%s))" % (dict_, text.decode("latin-1")))
    mapping.pop(name, None)
    del sys.corelibs_ime_hook, sys.corelibs_ime_other, sys.corelibs_ime_raise
    c = case(fn, True, None, fails, absent, nums.items(), repr(name), refused, status, package, origname, "builtins", True, text, None if path is None else "p", None if cpath is None else "cp", path, cpath)
    RESULT[id(c)] = {"ok": res}
    count(fn + " of python3", r in ("NULL", "-1"))
    return c


def realMethod(rng, fn):
    """repr(module), and the loader that _warnings.warn_explicit() asks for"""
    log, e = [], None
    bad = rng.random() < 0.3
    gone = fn == "bless" and rng.random() < 0.2
    error = rng.choice([ValueError, E, KeyboardInterrupt, AttributeError])("method")
    fails = [("methodformat", 0, error)] * bad + [("getattr", 0, AttributeError("module 'importlib._bootstrap' has no attribute '_bootstrap_external'"))] * gone
    if fn == "moduleRepr":
        m = types.ModuleType("corelibs_ime_m")
        answer = "methodformat(importlib, _module_repr, O, name)"

        def method(*a):
            assert len(a) == 1 and a[0] is m
            log.append(answer)
            if bad:
                raise error
            return answer

        was, _frozen_importlib._module_repr = _frozen_importlib._module_repr, method
        try:
            r = repr(m)
        except BaseException as x:
            r, e = "NULL", x
        finally:
            _frozen_importlib._module_repr = was
    else:
        g = {"__name__": "corelibs_ime_m"}
        answer = "methodformat(getattr(importlib, _bootstrap_external), _bless_my_loader, O, name)"

        class Loader:
            def get_source(self, name):
                raise LookupError("this loader")

        class External:
            @staticmethod
            def _bless_my_loader(*a):
                assert len(a) == 1 and a[0] is g
                log.append(answer)
                if bad:
                    raise error
                return Loader()

        if gone:
            del _frozen_importlib._bootstrap_external
        else:
            _frozen_importlib._bootstrap_external = External
        try:
            _warnings.warn_explicit("text", UserWarning, "file", 1, "m", None, g)
            r = "?"
        except LookupError as x:
            r = answer if str(x) == "this loader" else "?"
        except BaseException as x:
            r, e = "NULL", x
        finally:
            _frozen_importlib._bootstrap_external = EXTERNAL
    c = case(fn, True, None, fails)
    RESULT[id(c)] = {"ok": [r, "-" if e is None else label(e)] + log + ["stays"]}
    count(fn + " of python3", r == "NULL")
    return c


def update(rng):
    """Code objects one in another; some are constants of more than one."""
    pool = ["/a/old.py", "/b/new.py", "x.py", "/a/ä.py", "/a/old.pyc"]
    fresh = lambda t: "".join(list(t))
    n = rng.randrange(1, 7)
    common_ = rng.choice(pool)
    texts = [common_ if rng.random() < 0.75 else rng.choice(pool) for _ in range(n)]
    consts, cos = [], []
    for i in range(n):
        l = [rng.randrange(i) for _ in range(rng.randrange(1, 4))] if i else []
        l = [x if rng.random() < 0.9 else n + 2 for x in l]
        consts.append(l)
        cos.append(base.__code__.replace(co_filename=fresh(texts[i]), co_name="f%d" % i, co_consts=(None, *(cos[x] if x < n else rng.choice([5, (cos[-1],), "s"]) for x in l))))
    old, new = (fresh(rng.choice(pool)) for _ in range(2))
    compiled = rng.random() < 0.6
    if compiled:
        assert _imp._fix_co_filename(cos[-1], new) is None
    else:
        old = fresh(common_) if rng.random() < 0.7 else old
        shim.update(cos[-1], old, new)
    res = [c.co_filename is new for c in cos]
    assert all(x or c.co_filename == t for x, c, t in zip(res, cos, texts))
    c = {"mod": "corelibs", "fn": "ime.update", "consts": consts, "texts": [list(map(ord, t)) for t in texts + [old, new]], "compiled": compiled}
    RESULT[id(c)] = {"ok": res}
    count("_fix_co_filename of python3" if compiled else "update", not any(res))
    return c


def gen_case(rng):
    x = rng.random()
    return cut(rng) if x < 0.5 else real(rng) if x < 0.8 else update(rng)


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """The magic number and the tag; frozen modules that python3 has; a module of a real cached file"""
    import importlib.util
    number, tag = function("PyImport_GetMagicNumber", ctypes.c_long)(), function("PyImport_GetMagicTag", chars)()
    lean = common.run_lean([{"mod": "corelibs", "fn": "ime.magic"}])[0]
    assert lean == {"ok": [number, tag.decode()]}, (lean, number, tag)
    assert number.to_bytes(4, "little") == importlib.util.MAGIC_NUMBER and tag.decode() == sys.implementation.cache_tag
    was = _imp._override_frozen_modules_for_tests(1)
    try:
        for name, path, origin in (("__hello__", None, "__hello__"), ("__phello__", [], "__phello__"), ("__hello_alias__", None, "__hello__"), ("__hello_only__", None, None), ("__phello_alias__", [], "__hello__")):
            sys.modules.pop(name, None)
            assert importFrozen(name.encode()) == 1
            m = sys.modules.pop(name)
            assert getattr(m, "__path__", None) == path and m.__origname__ == origin, (name, m.__origname__)
        assert importFrozen(b"corelibs_ime_no") == 0 and importFrozenObject(None) == 0 and importFrozenObject("a\0b") == 0
    finally:
        _imp._override_frozen_modules_for_tests(0)
    with tempfile.TemporaryDirectory() as tmp:
        p = os.path.join(tmp, "corelibs_ime_x.py")
        Path(p).write_text("x = 1")
        cp = importlib.util.cache_from_source(p)
        for a, b, file, cached in ((p, cp, p, cp), (None, cp, p, cp), (p, None, p, cp), (None, None, "f.py", importlib.util.cache_from_source(os.path.abspath("f.py")))):
            m = execPaths(b"corelibs_ime_x", compile("x = 1", "f.py", "exec"), a and a.encode(), b and b.encode())
            assert m is sys.modules.pop("corelibs_ime_x") and m.x == 1 and m.__file__ == file and m.__spec__.cached == cached, (a, b, m.__file__, m.__spec__)
        assert execEx(b"corelibs_ime_x", compile("x = 1", "f.py", "exec"), p.encode()).__file__ == p
        del sys.modules["corelibs_ime_x"]


if __name__ == "__main__":
    warnings.simplefilter("ignore")
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give an object or a number that is no error; for the file names those in which one changes
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
