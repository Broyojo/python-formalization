"""The import of a module with a level and a fromlist, and the call of importlib with the times of -X importtime, Python/import.c: lean/PyLean/CoreLibs/Iml against the C functions.

In one kind of case the text of the functions is cut out of import.c as it is and compiled in corelibs_iml_shim.c with stand-ins for what they call, so that each call can fail and can change the fields of the interpreter. In the other the test calls PyImport_ImportModuleLevelObject() of this python3, with modules made for the case and with _find_and_load() and _handle_fromlist() of importlib replaced."""

import ctypes
import os
import re
import subprocess
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_cln import SRC, build

import _frozen_importlib

NAMES = ["import_find_and_load_with_name", "import_find_and_load", "PyImport_ImportModuleLevelObject"]


def made():
    """The shim, with the text of the macro and the functions"""
    text = (SRC / "Python/import.c").read_text()
    head = re.search(r"^#define _IMPORT_TIME_HEADER.*?while \(0\)\n", text, re.M | re.S)[0]
    macros = [re.search(r"^#define %s\(interp\) \\\n.*\n" % n, text, re.M)[0] for n in ("IMPORTLIB", "IMPORT_FUNC", "FIND_AND_LOAD")]
    parts = [re.search(r"^[^\n;]*\n%s\([^;]*?\)\n\{\n.*?^\}\n" % n, text, re.M | re.S)[0] for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "iml_source.h").write_text("\n".join(macros + [head] + parts))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_iml_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
COUNT, RESULT, LOG, NOW = {}, {}, [], {}
OBJECTS = {}


class Obj:
    def __init__(self, text):
        self.text = text


class Str(str):
    pass


class E(Exception):
    pass


def obj(t):
    """The object with this label"""
    if t is None:
        return NULL
    if t == "None":
        return None
    return OBJECTS.setdefault(t, Obj(t))


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, str):
        return "s" + str([ord(c) for c in o])
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0] if o.args else "")
    return o.text if isinstance(o, Obj) else str(o)


EXC = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError}
NUMBERS = {"ensure", "clearlazy", "istrue", "hasattr", "find", "clock", "fputs", "fprintf", "loadstart", "loaddone", "error", "trim"}


def told(name, args, pending):
    """A call of a stand-in: its answer, the exception that it sets, or None, and the fields that it changes"""
    if name == "error":
        words = ["%s: %s" % (args[0].__name__, args[1])] + [label(a) for a in args[2:]]
    elif name in ("fputs", "fprintf"):
        words = list(map(str, args))
        # one character for each byte of the name
        words[-1] = words[-1].encode().decode("latin-1")
    else:
        words = list(map(label, args))
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append("%s(%s)%s" % (name, ", ".join(words), "" if pending is None else " with " + label(pending)))
    sets = [(f, v) for m, k, f, v in NOW["sets"] if m == name and k == n]
    if name == "error":
        e = args[1]
        for a in args[2:]:
            e = e.replace("%R", label(a))
        return 0, args[0](e), sets
    for f, k, e in NOW["fails"]:
        if f == name and k == n:
            return -1 if name in NUMBERS else NULL, e, sets
    if name in NUMBERS:
        l = NOW["nums"].get(name, [0])
        return l[n % len(l)], None, sets
    if name == "absname":
        # the name alone when the level is 0, so also for the call for the front
        return NOW["abs"] if args[2] > 0 else args[0], None, sets
    if name == "substring":
        return args[0][args[1]:max(args[2], 0)], None, sets
    l = NOW["objs"].get(name)
    o = obj("%s%d" % (name, n) if l is None else l[n % len(l)])
    if name == "timename" and o is not NULL:
        o = NOW["tname"]
    return o, None, sets


WORDS = ["a", "b", "json", "ä", "\U0001f40d", "x y", "long_name", "\udc80", ""]


def value(x):
    return None if x is NULL else [ord(c) for c in x] if isinstance(x, str) else label(x)


def name_(rng):
    n = rng.choice([1, 1, 1, 2, 2, 2, 3, 4])
    return ".".join(rng.choice(WORDS[:-1] if rng.random() < 0.9 else WORDS) for _ in range(n))


def cut(rng):
    """A case with the text that was cut out"""
    fn = rng.choice(["loadWith", "load", "level", "level", "level", "level"])
    name = name_(rng)
    if rng.random() < 0.1:
        name = Str(name)
    objs = {"method": [rng.choice(["mod", "mod2", "mod", "None"]) for _ in range(3)], "timename": [rng.choice(["t", "t", "t", None])]}
    level = rng.choice([0, 0, 0, 1, 1, 2, -1]) if rng.random() < 0.9 else rng.choice([2**31 - 1, -2**31])
    what = rng.random()
    same = "mod%d" % rng.randrange(3)
    objs["lookup"] = [None] if what < 0.25 else ["None"] if what < 0.3 else [same] if what < 0.8 else [rng.choice([None, "None", "x", "y"]) for _ in range(4)]
    b = c = d = NULL
    if fn == "loadWith":
        b, c = rng.choice([Obj("f"), "_find_and_load"]), rng.choice([NULL, obj("None"), obj("mod")])
    elif fn == "level":
        b, c, d = rng.choice([NULL, Obj("globals"), None]), rng.choice([NULL, Obj("locals")]), rng.choice([NULL, None, None, Obj("fromlist"), Obj("fromlist")])
        x = rng.random()
        name = NULL if x < 0.02 else rng.choice([Obj("bytes"), None]) if x < 0.05 else "" if x < 0.1 else name
    abs_ = name if level == 0 or not isinstance(name, str) else ".".join(rng.choice(WORDS[:-1]) for _ in range(rng.randrange(1, 4))) + ("." + name if name else "")
    when = rng.random() < 0.6 if fn != "level" else rng.random() < 0.2
    big = lambda: rng.choice([0, 1, 999, 1000, 1001, 123456789, 10**12 + rng.randrange(2000), rng.randrange(10**7)])
    t1 = big()
    clock = [t1, t1 + big() if rng.random() < 0.9 else max(0, t1 - big()), big(), big()]
    nums = {"clock": clock, "istrue": [rng.choice([0, 1, 1, 5])], "hasattr": [rng.choice([0, 1])], "ensure": [rng.choice([0, 0, 1])], "clearlazy": [rng.choice([0, 1])], "startenabled": [int(rng.random() < 0.2)], "doneenabled": [int(rng.random() < 0.2)]}
    calls = ["method", "method", "timename", "fputs", "clock"] + (["absname", "lookup", "lookup", "substring", "ensure", "clearlazy", "istrue", "hasattr", "find", "method"] if fn == "level" else [])
    fails = [(rng.choice(calls), rng.choice([0, 0, 0, 1, 2]), rng.choice([ValueError, E, KeyError, ImportError, KeyboardInterrupt])("new")) for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]
    # A reading of the clock that fails gives 0, and its exception is none.
    fails = [f for f in fails if f[0] not in ("clock", "fputs")]
    sets = [(rng.choice(calls), rng.choice([0, 0, 1]), f, rng.choice([None, 1]) if f == "importfunc" else rng.choice([0, 1, 5000])) for f in rng.choices(["accumulated", "level", "header", "lazy", "importfunc"], k=rng.choice([0, 0, 1, 2]))]
    pending = E("p") if fn != "level" and rng.random() < 0.15 else None
    tname = rng.choice([b"a", b"a.b", "ä".encode(), b"", b"a\0b", b"%s"])
    importtime, header, level0, acc, lazy = (rng.choice([1, 2]) if when else 0), rng.choice([0, 1]), rng.choice([0, 0, 1, 7]), rng.choice([0, 5, 123456]), rng.choice([0, 1])
    func = rng.choice([obj("importfunc"), obj("importfunc"), NULL])
    case = {"mod": "corelibs", "fn": "iml." + fn, "real": False, "pending": pending and label(pending), "fails": [[a, k, label(e)] for a, k, e in fails], "objs": [list(x) for x in objs.items()], "nums": [list(x) for x in nums.items()], "sets": [list(x) for x in sets], "modules": None,
            "tname": list(tname.split(b"\0")[0]), "abs": value(abs_), "importtime": importtime, "header": header, "level0": level0, "accumulated": acc, "lazy": lazy, "importfunc": value(func), "name": value(name), "b": value(b), "c": value(c), "d": value(d), "level": level}
    LOG.clear()
    NOW.update(seen={}, fails=fails, objs=objs, nums=nums, sets=sets, abs=abs_, tname=tname)
    out, e, (h, l, a, z, f) = shim.run(["loadWith", "load", "level"].index(fn), pending, name, b, c, d, level, (importtime, header, level0, acc, lazy), (func, obj("importfunc2"), obj("importlib")), (nums["startenabled"][0], nums["doneenabled"][0]), told)
    RESULT[id(case)] = {"ok": [label(out), "-" if e is None else label(e), "%d %d %d %d %s" % (h, l, a, z, label(f))] + [x.encode("latin-1", "backslashreplace").decode("latin-1") if 0 else x for x in LOG]}
    count(fn, out is NULL)
    return case


def count(fn, failed):
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += not failed


# ---- the function of this python3
api = ctypes.pythonapi
levelObject = api.PyImport_ImportModuleLevelObject
levelObject.argtypes, levelObject.restype = [ctypes.c_void_p] * 4 + [ctypes.c_int], ctypes.py_object
MODS = {}


class List(list):
    """A fromlist that tells its truth"""
    def __bool__(self):
        LOG.append("istrue(fromlist)")
        if self.truth == "raises":
            raise E("truth")
        return self.truth


class Module(types.ModuleType):
    def __getattr__(self, name):
        if name != "__path__":
            raise AttributeError(name)
        LOG.append("hasattr(%s, %s)" % (self.__dict__["text"], label(name)))
        if self.__dict__["way"] == "raises":
            raise E("path")
        if self.__dict__["way"] == "path":
            return []
        raise AttributeError(name)


def real(rng):
    """A case with the function of this python3: modules p, p.q, p.q.r and others, some of them in sys.modules"""
    parts = ["corelibs_iml_" + x for x in rng.choice([["a"], ["a", "b"], ["a", "b"], ["a", "b", "c"], ["ä", "b"]])]
    package = ["corelibs_iml_" + x for x in rng.choice([["p"], ["p", "q"]])]
    level = rng.choice([0, 0, 0, 1, 2, -1])
    name = "" if level > 0 and rng.random() < 0.2 else ".".join(parts)
    pkg = list(package) + ["corelibs_iml_%d" % i for i in range(level - 1)]
    whole = name if level <= 0 else ".".join(package + (parts if name else []))
    words = whole.split(".")
    way = rng.choice(["path", "path", "none", "raises"] if rng.random() < 0.5 else ["path", "none"])
    mapping, modules = sys.modules, []
    for i in range(1, len(words) + 1):
        n = ".".join(words[:i])
        x = rng.random()
        if x < (0.6 if i == len(words) else 0.85):
            m = Module(n)
            m.__dict__.update(text="mod" + str(i), way=way)
            mapping[n] = m
            modules.append([list(map(ord, n)), "mod" + str(i)])
        elif x < (0.65 if i == len(words) else 0.9):
            mapping[n] = None
            modules.append([list(map(ord, n)), "None"])
    d = rng.choice([NULL, None, "list", "list", "list"])
    truth = rng.choice([True, True, True, False, "raises"])
    if d == "list":
        d = List(["x"])
        d.truth, d.text = truth, "fromlist"
    fails, log = [], LOG
    log.clear()
    bad = rng.random() < 0.15, rng.random() < 0.15
    lab = lambda o: o.text if isinstance(o, List) else o.__dict__["text"] if isinstance(o, Module) else "importfunc" if o is __import__ else label(o)
    nth = [0]

    def find(*a):
        log.append("method(importlib, %s, %s)" % (label("_find_and_load"), ", ".join(map(lab, a))))
        nth[0] += 1
        if bad[0]:
            raise E("find")
        m = Module("m")
        m.__dict__.update(text="found%d" % nth[0], way=way)
        return m

    def handle(*a):
        log.append("method(importlib, %s, %s)" % (label("_handle_fromlist"), ", ".join(map(lab, a))))
        nth[0] += 1
        if bad[1]:
            raise E("handle")
        return Obj("found%d" % nth[0])

    g = {"__package__": ".".join(pkg), "__name__": "n", "__path__": []} if level > 0 or rng.random() < 0.5 else NULL
    keep = [name, g, d]
    was = _frozen_importlib._find_and_load, _frozen_importlib._handle_fromlist
    _frozen_importlib._find_and_load, _frozen_importlib._handle_fromlist = find, handle
    e = None
    try:
        r = levelObject(*(None if x is NULL else id(x) for x in (name, g, rng.choice([NULL, None]), d)), level)
    except BaseException as x:
        r, e = NULL, x
    finally:
        _frozen_importlib._find_and_load, _frozen_importlib._handle_fromlist = was
        for i in range(1, len(words) + 1):
            mapping.pop(".".join(words[:i]), None)
    # What fails for the model: each call of importlib, by the function that it is
    objs = [["method", ["found1", "found2", "found3"]]]
    k = [i for i, x in enumerate(x for x in log if x.startswith("method(")) if (bad[0] and "s%s" % [ord(c) for c in "_find_and_load"] in x) or (bad[1] and "s%s" % [ord(c) for c in "_handle_fromlist"] in x)]
    fails += [["method", i, "E: find" if bad[0] and i == 0 and "[95, 102" in [x for x in log if x.startswith("method(")][i] else "E: handle"] for i in k]
    if truth == "raises":
        fails.append(["istrue", 0, "E: truth"])
    if way == "raises":
        fails.append(["hasattr", 0, "E: path"])
    if isinstance(e, KeyError):
        e = KeyError("%s not in sys.modules as expected" % label(eval(str(e.args[0]).split(" not in ")[0])))
    case = {"mod": "corelibs", "fn": "iml.level", "real": True, "pending": None, "fails": fails, "objs": objs, "nums": [["istrue", [int(truth is True)]], ["hasattr", [int(way == "path")]]], "sets": [], "modules": modules, "tname": [], "abs": value(whole), "importtime": 0, "header": 0, "level0": 0, "accumulated": 0, "lazy": 0,
            "importfunc": "importfunc", "name": value(name), "b": None if g is NULL else "globals", "c": None, "d": None if d is NULL else "None" if d is None else "fromlist", "level": level}
    RESULT[id(case)] = {"ok": [lab(r), "-" if e is None else label(e)] + log}
    count("level of python3", r is NULL)
    return case


def gen_case(rng):
    return cut(rng) if rng.random() < 0.7 else real(rng)


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """-X importtime of python3: the header once, the inner module first and two more columns to the right; __import__() of modules that the library has"""
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "corelibs_iml_x.py").write_text("import corelibs_iml_y")
        Path(tmp, "corelibs_iml_y.py").write_text("import time; time.sleep(0.002)")
        p = subprocess.run([sys.executable, "-X", "importtime", "-c", "import corelibs_iml_x"], env={**os.environ, "PYTHONPATH": tmp}, capture_output=True, text=True, check=True)
    lines = p.stderr.splitlines()
    assert lines[0] == "import time: self [us] | cumulative | imported package" and lines.count(lines[0]) == 1
    y, x = ([l for l in lines if l.endswith("corelibs_iml_" + c)] for c in "yx")
    assert len(y) == len(x) == 1 and lines.index(y[0]) < lines.index(x[0])
    (sy, cy, ny), (sx, cx, nx) = (l[len("import time:"):].split("|") for l in (y[0], x[0]))
    assert ny == "   corelibs_iml_y" and nx == " corelibs_iml_x" and len(sy) == len(sx) == 11 and len(cy) == len(cx) == 12
    assert int(cy) >= int(sy) >= 2000 and 0 <= int(cx) - int(sx) - int(cy) <= 1 or abs(int(cx) - int(sx) - int(cy)) <= 1
    import xml.dom.minidom
    assert __import__("xml.dom.minidom") is xml and __import__("xml.dom.minidom", None, None, ()) is xml
    assert __import__("xml.dom.minidom", fromlist=["x"]) is xml.dom.minidom and __import__("dom.minidom", {"__package__": "xml"}, None, None, 1) is xml.dom
    assert __import__("", {"__package__": "xml"}, None, ["dom"], 1) is xml


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give an object
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
