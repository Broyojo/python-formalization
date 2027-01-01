"""Frozen and built-in modules, Python/import.c: lean/PyLean/CoreLibs/Imf against the C functions.

The text of the functions is cut out of import.c as it is and compiled in corelibs_imf_shim.c, with tables that the case makes and with stand-ins for what the functions call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails. At the start the test calls the functions of _imp of this python3 itself."""

import marshal
import os
import re
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["resolve_module_alias", "use_frozen", "list_frozen_module_names", "set_frozen_error", "look_up_frozen", "find_frozen", "unmarshal_frozen_code", "is_builtin", "_imp_find_frozen_impl", "_imp_get_frozen_object_impl", "_imp_is_frozen_package_impl", "_imp_is_builtin_impl", "_imp_is_frozen_impl", "_imp__frozen_module_names_impl"]


def made():
    """The shim, with the text of the types and functions"""
    text = (SRC / "Python/import.c").read_text()
    a = text.index("#define OVERRIDE_FROZEN_MODULES(interp)")
    parts = [text[a:text.index("#ifdef", a)]]
    for start, end in (("typedef enum {\n    FROZEN_OKAY", "} frozen_status;\n"), ("struct frozen_info {\n", "};\n")):
        a = text.index(start)
        parts.append(text[a:text.index(end, a) + len(end)])
    for n in NAMES:
        parts.append(re.search(r"^[^\n;]*\n%s\([^;]*?\)\n(/\*[^\n]*\*/\n)?\{\n.*?^\}\n" % n, text, re.M | re.S)[0])
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "imf_source.h").write_text("\n".join(parts))
        Path(tmp, "imf_names.h").write_text("".join("#define %s tested_%s\n" % (n, n) for n in NAMES))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_imf_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
FNS = ["resolve", "useFrozen", "names", "setError", "lookUp", "find", "unmarshal", "isBuiltin", "findFrozen", "getObject", "isPackage", "isBuiltinObj", "isFrozen", "namesObj"]
ERROR = ["format", "format", "importerror"]
CALLS = {"names": ["newlist", "str", "str", "append", "contains"], "setError": ["format"], "unmarshal": ["read"] + ERROR, "findFrozen": ["view", "str", "pack"] + ERROR, "getObject": ["read", "read", "getbuffer"] + ERROR, "isPackage": ["format"], "isBuiltinObj": ["long"]}
CALLS["namesObj"] = CALLS["names"]
SETS = {"importerror": ImportError("import"), "typeerror": TypeError("type"), "badargument": TypeError("bad")}
NUMBERS = {"append", "contains", "release", *SETS}
COUNT = {}
RESULT = {}
LOG = []
KEEP = []
NOW = {}


class Obj:
    def __init__(self, text):
        self.text = text


class Name(str):
    pass


class E(Exception):
    pass


def label(o):
    if o is NULL:
        return "NULL"
    if o is NOW["data"] and o is not None:
        return "data"
    if isinstance(o, Name):
        return "name"
    if isinstance(o, Obj):
        return o.text
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0])
    return str(list(o) if isinstance(o, bytes) else o)


def told(name, args, pending):
    """A call of a stand-in: its answer, and the exception that it sets, or None. Names with ? are questions and are not noted."""
    if name == "code?":
        return NOW["nums"]["code?"], None
    # b"" and a byte are one object each time, so bytes that were read are told apart from the argument `data` here.
    text = "%s(%s)" % (name, ", ".join([str(list(args[0])), *map(str, args[1:])] if name in ("read", "view") else map(label, args)))
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append(text + ("" if pending is None else " with " + label(pending)))
    if name in SETS:
        return 0, SETS[name]
    fail = NOW["fail"]
    if fail is not None and fail[0] == name and fail[1] == n:
        return -1 if name in NUMBERS else NULL, fail[2]
    if name == "contains":
        return NOW["has"][n % len(NOW["has"])], None
    if name in NUMBERS:
        return 0, None
    o = Obj(text)
    KEEP.append(o)
    return o, None


TEXTS = ["a", "b", "pkg", "pkg.sub", "zip", "os", ""]
ODD = ["a\0b", "ä", "\ud800", "A", "nope", "\0"]


def entries(rng, p):
    l = []
    for _ in range(rng.choice([0, 1, 2, 3, 3])):
        code = None if rng.random() < p else bytes([rng.choice([0, 227, 1, 227, 99, 99])]) + bytes(rng.randrange(256) for _ in range(rng.randrange(4)))
        n = len(code or b"xy")
        l.append((rng.choice(TEXTS), code, rng.choice([n, n, n, n, -n, 1, 0]), rng.choice([0, 0, 1])))
    return tuple(l)


def gen_case(rng):
    i = rng.randrange(len(FNS) + 8)
    i = i if i < len(FNS) else rng.choice([2, 5, 8, 8, 9, 9, 10, 12])
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.15 else None
    fail = None
    if fn in CALLS and rng.random() < 0.3:
        fail = (rng.choice(CALLS[fn]), rng.choice([0, 0, 1, 3]), rng.choice([MemoryError, ValueError, E, EOFError, KeyboardInterrupt])("new"))
    boot, stdlib, tests, custom = (entries(rng, 0.1) for _ in range(4))
    if rng.random() < 0.4:
        custom = None
    there = [e[0] for t in (boot, stdlib, tests, custom or ()) for e in t]
    aliases = tuple((rng.choice(TEXTS), rng.choice(["orig", "pkg", "", None])) for _ in range(rng.randrange(5)))
    inits = tuple((rng.choice(TEXTS), rng.choice([0, 1, 1])) for _ in range(rng.randrange(6)))
    if fn in ("isBuiltin", "isBuiltinObj"):
        there = [e[0] for e in inits]
    elif fn == "resolve":
        there = [e[0] for e in aliases]
    text = rng.choice(there) if there and rng.random() < 0.8 else rng.choice(TEXTS + ODD)
    name = Name(text)
    if fn in ("setError", "find", "unmarshal") and rng.random() < 0.15:
        name = rng.choice([NULL, None])
    c = text if text in TEXTS or text in ("A", "nope") else "x"
    data = rng.choice([None, None, None, b"", b"c", b"\0ab", bytearray(b"xyz"), bytearray(), memoryview(b"abcd"), "str", 5]) if fn == "getObject" else b"" if rng.random() < 0.2 else b"code"
    raw = None if data is None or isinstance(data, (str, int)) else bytes(data)
    override, config = rng.choice([0, 0, 1, -1, 5, -2**31]), rng.choice([0, 1, 1])
    n = rng.randrange(6) if fn == "setError" else rng.randrange(2)
    has = [rng.choice([0, 0, 1]) for _ in range(4)]
    nums = [["code?", int(rng.random() < 0.8)]]
    try:
        utf8 = None if "\0" in text else text.encode().decode()
    except UnicodeEncodeError:
        utf8 = None
    table = lambda t: None if t is None else [[a, None if b is None else list(b), s, p] for a, b, s, p in t]
    case = {"mod": "corelibs", "fn": "imf." + fn, "fail": fail and [fail[0], fail[1], label_exc(fail[2])], "nums": nums, "has": has, "pending": pending and label_exc(pending), "boot": table(boot), "stdlib": table(stdlib), "tests": table(tests), "custom": table(custom), "aliases": [list(a) for a in aliases], "inits": [[a, bool(b)] for a, b in inits],
            "override": override, "config": config, "name": "NULL" if name is NULL else "None" if name is None else "name", "utf8": utf8, "text": c, "data": "None" if data is None else "data", "raw": None if raw is None else list(raw), "number": n}
    LOG.clear()
    KEEP.clear()
    NOW.update(seen={}, fail=fail, nums=dict(nums), has=has, data=data)
    out, end, e = shim.run(i, pending, (boot, stdlib, tests, custom), aliases, inits, (override, config), name, data, c, n, told)
    r = label(out) if end is None else render(end)
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += (fn == "setError" and n != 0) or r.startswith("[1,") if fn in ("setError", "resolve") else (r not in ("NULL", "None", "0", "[0, None]") and not r.startswith(("[1,", "[2,", "[0, before")))
    RESULT[id(case)] = {"ok": [r, "-" if e is None else label(e)] + LOG}
    return case


def label_exc(e):
    return "%s: %s" % (type(e).__name__, e.args[0])


def render(x):
    return "[%s]" % ", ".join(map(render, x)) if isinstance(x, tuple) else str(list(x)) if isinstance(x, bytes) else label(x)


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """The functions of this python3"""
    import _imp

    def raises(t, e, f, *a, **k):
        try:
            f(*a, **k)
        except e as y:
            assert str(y) == t, y
            return y
        raise AssertionError(f)

    assert _imp.is_builtin("sys") in (1, -1) and _imp.is_builtin("builtins") == -1 and _imp.is_builtin("_imp") == 1 and _imp.is_builtin("json") == 0 and _imp.is_builtin("\ud800") == 0
    names = _imp._frozen_module_names()
    assert type(names) is list and names[:3] == ["_frozen_importlib", "_frozen_importlib_external", "zipimport"] and "__phello__" in names
    _imp._override_frozen_modules_for_tests(-1)
    try:
        assert _imp._frozen_module_names() == names[:3] and not _imp.is_frozen("__phello__") and _imp.is_frozen("zipimport")
    finally:
        _imp._override_frozen_modules_for_tests(0)
    _imp._override_frozen_modules_for_tests(1)
    try:
        assert _imp.is_frozen("__phello__") is True and _imp.is_frozen("nope") is False and _imp.is_frozen("a\0b") is False
        assert _imp.is_frozen_package("__phello__") is True and _imp.is_frozen_package("zipimport") is False
        e = raises("No such frozen object named 'nope'", ImportError, _imp.is_frozen_package, "nope")
        assert e.name == "nope" and e.path is None
        assert _imp.find_frozen("nope") is None and _imp.find_frozen("zipimport") == (None, False, "zipimport") and _imp.find_frozen("__phello__.spam")[1:] == (False, "__phello__.spam")
        assert _imp.find_frozen("__hello_only__")[2] is None and _imp.find_frozen("__hello_alias__")[2] == "__hello__" and _imp.find_frozen("__phello_alias__")[1:] == (True, "__hello__")
        data = _imp.find_frozen("zipimport", withdata=True)[0]
        assert type(data) is memoryview and data.readonly and type(_imp.get_frozen_object("zipimport", data)) is types.CodeType and _imp.get_frozen_object("zipimport") == marshal.loads(data)
        raises("No such frozen object named 'nope'", ImportError, _imp.get_frozen_object, "nope")
        raises("Frozen object named 'nope' is invalid", ImportError, _imp.get_frozen_object, "nope", b"")
        raises("Frozen object named 'nope' is invalid", ImportError, _imp.get_frozen_object, "nope", b"\xff")
        raises("frozen object 'nope' is not a code object", TypeError, _imp.get_frozen_object, "nope", marshal.dumps(5))
        raises("get_frozen_object() argument 2 must be bytes, not str", TypeError, _imp.get_frozen_object, "nope", "x")
        for start, free in ((b"", False), (b"\xff", True)):
            b = bytearray(start)
            raises("Frozen object named 'nope' is invalid", ImportError, _imp.get_frozen_object, "nope", b)
            try:
                b.append(1)
            except BufferError:
                assert not free
            else:
                assert free
    finally:
        _imp._override_frozen_modules_for_tests(0)


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give an object, a number that tells of something, or an error that is asked for
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
