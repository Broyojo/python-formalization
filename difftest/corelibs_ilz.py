"""Lazy imports: what is registered, and how a pending submodule is loaded and forgotten, Python/import.c: lean/PyLean/CoreLibs/Ilz against the C functions.

In one kind of case the text of the functions is cut out of import.c as it is and compiled in corelibs_ilz_shim.c with stand-ins for what they call, so that each call can fail and can change the fields of the interpreter. In the other the functions of this python3 run, by __lazy_import__(), _imp._set_lazy_attributes(), an attribute of a module and __import__(), with modules made for the case, and sys.modules, sys.lazy_modules and the dict of the pending names are compared with the world of Ilz/Small.lean."""

import _imp
import gc
import importlib.machinery
import os
import re
import sys
import tempfile
import types
from pathlib import Path

import common
from corelibs_cln import SRC, build

NAMES = ["lazy_modules_add", "ensure_lazy_pending_submodules", "register_lazy_on_parent", "register_from_lazy_on_parent", "_PyImport_ClearLazySubmodule", "lazy_submodule_matches", "_PyImport_TryLoadLazySubmodule", "_PyImport_LazyImportModuleLevelObject", "_imp__set_lazy_attributes_impl"]


def made():
    """The shim, with the text of the macros and the functions"""
    text = (SRC / "Python/import.c").read_text()
    macros = [re.search(r"^#define %s\(interp\) \\\n.*\n" % n, text, re.M)[0] for n in ("LAZY_MODULES", "LAZY_PENDING_SUBMODULES")]
    parts = [re.search(r"^[^\n;]*\n%s\([^;{]*?\)\n(?:/\*\[clinic end[^\n]*\n)?\{\n.*?^\}\n" % n, text, re.M | re.S)[0] for n in NAMES]
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, "ilz_source.h").write_text("\n".join(macros + parts))
        os.environ["CPATH"] = tmp
        try:
            return build("corelibs_ilz_shim")
        finally:
            del os.environ["CPATH"]


shim = made()
NULL = shim.NULL
COUNT, RESULT, LOG, NOW = {}, {}, [], {}
OBJECTS, LABELS = {}, {}


class Obj:
    pass


class Spec:
    pass


class Slots:
    __slots__ = ()


class Sub(types.ModuleType):
    pass


class Str(str):
    pass


class E(Exception):
    pass


LONG = type("X" * 199 + "ä" * 9, (), {})
MAKE = {"mod": lambda: types.ModuleType("m"), "sub": lambda: Sub("m"), "spec": Spec, "slots": Slots, "pending": lambda: {1: 1}, "empty": dict, "int#": lambda: 10**6, "bytes#": lambda: bytes([1, 2, 3]), LONG.__name__ + "#": LONG}


def obj(t):
    """The object with this label"""
    if t is None:
        return NULL
    if t in ("None", "False"):
        return {"None": None, "False": False}[t]
    if t not in OBJECTS:
        o = OBJECTS[t] = next((f for p, f in MAKE.items() if t.startswith(p)), Obj)()
        LABELS[id(o)] = t
    return OBJECTS[t]


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, str):
        return "s" + str([ord(c) for c in o])
    if isinstance(o, tuple):
        return "(" + " ".join(map(label, o)) + ")"
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o.args[0] if o.args else "")
    return LABELS.get(id(o)) or str(o)


def value(x):
    return None if x is NULL else [ord(c) for c in x] if isinstance(x, str) else {"t": list(map(value, x))} if isinstance(x, tuple) else label(x)


NUMBERS = {"setadd", "setitem", "setdefault", "contains", "pop", "delitemif", "isinitializing", "istrue", "discard", "error", "format", "trim", "item", "attr"}


def told(name, args, pending):
    """A call of a stand-in: its answer and its number, the exception that it sets, or None, and the fields that it changes"""
    if name == "dictof":
        return obj("dict(%s)" % label(args[0])), 0, None, []
    if name == "active":
        return None, int(label(args[0]) in NOW["active"]), None, []
    if name == "inline":
        assert args[1] == "_initializing"
        n, v = NOW["inline"].get(label(args[0]), (0, NULL))
        return v, n, None, []
    if name == "find":
        for stop, e in NOW["findFails"]:
            if stop == args[1]:
                return None, -1, e, []
        return None, 0, None, []
    if name == "substring":
        for a, b, e in NOW["subFails"]:
            if (a, b) == args[1:]:
                return NULL, 0, e, []
        return args[0][args[1]:args[2]], 0, None, []
    words = ["%s: %s" % (args[0].__name__, args[1])] + [x if "%.200s" in args[1] else label(x) for x in args[2:]] if name in ("error", "format") else [str(a) if type(a) is int and name in ("newlazy", "absname", "importlevel", "delitemif") and a is not obj("int#1") else label(a) for a in args]
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append("%s(%s)%s" % (name, ", ".join(words), "" if pending is None else " with " + label(pending)))
    sets = [(f, v) for m, k, f, v in NOW["sets"] if m == name and k == n]
    if name in ("error", "format"):
        return None, 0, args[0](args[1]), sets
    for f, k, e in NOW["fails"]:
        if f == name and k == n:
            return NULL, -1, e, sets
    if name in NUMBERS and name not in ("item", "attr"):
        l = NOW["nums"].get(name, [0])
        return None, l[n % len(l)], None, sets
    if name == "join":
        return args[0] + "." + args[1], 0, None, sets
    if name == "pack":
        return (args[0],), 0, None, sets
    if name == "absname":
        return NOW["abs"], 0, None, sets
    l = NOW["objs"].get(name)
    o = obj("%s%d" % (name, n)) if l is None else l[n % len(l)]
    return o, int(o is not NULL), None, sets


WORDS = ["a", "b", "json", "ä", "\U0001f40d", "x y", "long_name", "\udc80", ""]


def name_(rng, low=1):
    n = rng.choice([1, 2, 2, 2, 3, 3, 4]) if low == 1 else rng.choice([2, 2, 3, 4])
    s = ".".join(rng.choice(WORDS[:-1] if rng.random() < 0.9 else WORDS) for _ in range(n))
    return Str(s) if rng.random() < 0.1 else s


FNS = ["add", "ensure", "register", "from", "clear", "try", "lazy", "set"]


def cut(rng):
    """A case with the text that was cut out"""
    fn = rng.choices(FNS, [3, 1, 3, 3, 5, 6, 7, 2])[0]
    name = name_(rng, 2 if fn in ("register", "clear", "set") and rng.random() < 0.9 else 1)
    O = lambda *l: obj(rng.choice(l))
    mods = lambda: O("mod1", "mod1", "mod2", "sub1", None, None, "None", "other1")
    a = b = c = d = e = NULL
    n = 0
    objs = {"lookup": [mods() for _ in range(5)], "attr": [O("spec1", "slots1", "None", None) for _ in range(3)], "newlazy": [O("lazy1", "lazy1", "lazy1", None)], "vector": [O("decision", "decision", None)], "importlevel": [O("mod7", "mod7", None)], "getmodule": [mods()], "findwith": [mods()], "loadchild": [mods()]}
    spec = lambda: O("spec1", "spec1", "spec2", "slots1", "None", None)
    item = [spec() for _ in range(3)]
    if fn in ("register", "ensure") or fn == "from" and rng.random() < 0.5:
        item = [O("subs1", "subs2", None) for _ in range(4)]
    if fn == "add":
        a, n = name, rng.choice([0, 1])
    elif fn == "ensure":
        a, b = obj("pending1"), name
    elif fn == "register":
        a, b = name, O("None", "None", "lazy1", "lazy1")
    elif fn == "from":
        a, b, c = mods(), name, rng.choice(WORDS)
    elif fn in ("clear", "set"):
        a, n = name, rng.choice([0, 1, 1])
        item = [O("subs1", "subs1", "subs1", "subs1", None)]
        x = rng.random()
        if x < 0.4:
            objs["lookup"] = [O("mod1", None), O("mod2", "mod2", "sub1", None), O("mod1", "mod1", "None", None)]
        if fn == "set":
            a, b, c, n = obj("None"), O("mod1", "None"), name, 0
    elif fn == "try":
        a, b, n = O("mod1", "sub1"), rng.choice(WORDS), rng.choice([0, 0, 0, 1])
        x = rng.random()
        item = [name if x < 0.9 else O(None, "None", "int#1"), O("subs1", *["subs1"] * 11, None), O(*["None", "lazy1", "lazy2"] * 5, None)]
        if rng.random() < 0.5:
            for k in ("getmodule", "findwith", "loadchild"):
                objs[k] = [O("mod1", "mod2")]
    else:
        a = name if rng.random() < 0.93 else O("None", "int#1", "mod1", LONG.__name__ + "#1")
        b, c, d, n = O("builtins1"), O("globals1", "None"), O("locals1", None, "None"), rng.choice([0, 0, 0, 0, 1, 2, 2**31 - 1, -1, -2**31]) if rng.random() < 0.6 else 0
        e = rng.choice([NULL, None, "x", Str("y.z"), "", (), ("x",), ("x", "ä"), ("x", "y", "x"), ("x", "", "*"), O("fromlist1")]) if rng.random() < 0.85 else tuple(rng.choice(["x", "y", obj("int#1"), None, obj("bytes#1"), obj(LONG.__name__ + "#1")]) for _ in range(rng.randrange(1, 4)))
        item = [rng.choice([name_(rng), None, NULL]) if rng.random() < 0.6 else spec() for _ in range(3)]
    objs["item"] = item
    calm = rng.random() < 0.6
    nums = {"contains": [rng.choice([0, 1, 1]) for _ in range(3)], "isinitializing": [rng.choice([0, 0, 0, 1]) for _ in range(3)], "istrue": [rng.choice([0, 1, 1, 7])], "pop": [1], "setdefault": [rng.choice([0, 1])], "discard": [rng.choice([0, 1])], "delitemif": [rng.choice([0, 1])]}
    if fn == "clear" and rng.random() < 0.6:
        nums["contains"] = [1]
    calls = {"add": ["lookup", "item", "setadd"], "ensure": ["item", "newdict", "setitem"], "register": ["lookup", "item", "newdict", "setitem", "setdefault"], "from": ["contains", "join", "lookup", "item", "setadd", "setdefault"],
             "clear": ["item", "contains", "lookup", "attr", "isinitializing", "setdefault", "pop", "setitem"], "try": ["item", "join", "contains", "loadchild", "getmodule", "findwith", "lookup", "delitemif", "setdefault", "attr", "isinitializing", "setitem", "pop"],
             "lazy": ["absname", "pack", "item", "vector", "istrue", "importlevel", "newlazy", "lookup", "setadd", "contains", "join", "setdefault", "setitem"], "set": ["discard", "item", "contains", "lookup", "attr", "isinitializing", "pop", "setitem"]}[fn]
    new = lambda: rng.choice([ValueError, E, KeyError, ImportError, KeyboardInterrupt])("new")
    fails = [] if calm else [(rng.choice(calls), rng.choice([0, 0, 0, 1, 1, 2]), new()) for _ in range(rng.choice([1, 1, 2]))]
    sets = [] if calm or rng.random() < 0.7 else [(rng.choice(calls), rng.choice([0, 0, 1]), f, obj(rng.choice([None, f + "2"]) if f != "pending" else rng.choice([None, "pending2", "empty1"]))) for f in rng.choices(["lazy", "pending", "filter"], k=rng.choice([1, 2]))]
    size = len(name) + 3
    find_fails = [(rng.randrange(size), rng.choice([new(), NULL])) for _ in range(3)] if rng.random() < 0.05 else []
    whole = c if fn == "set" else name
    dots = [i for i, x in enumerate(whole) if x == "."] + [len(whole)]
    sub_fails = [(rng.choice([0, rng.choice(dots) + 1]), rng.choice(dots), new()) for _ in range(rng.choice([1, 2, 3]))] if rng.random() < 0.05 else []
    inline = {k: rng.choice([(0, NULL), (1, NULL), (1, False), (1, False), (1, obj("other2")), (1, None)]) for k in ("spec1", "spec2")}
    active = [k for k in ("lazy1", "lazy2") if rng.random() < 0.5]
    pending = E("p") if rng.random() < 0.04 else None
    lazy, table, filter_ = O("set1", "set1", "set1", None), O(*["pending1"] * 9, None, "empty1"), O(None, None, "filter1")
    g = obj("globals1")
    frame = None if rng.random() < 0.03 else (g, g if rng.random() < 0.93 else obj("locals1"))
    abs_ = name if n == 0 else name_(rng)
    case = {"mod": "corelibs", "fn": "ilz." + fn, "pending": pending and label(pending), "fails": [[f, k, label(x)] for f, k, x in fails], "objs": [[k, list(map(value, l))] for k, l in objs.items()], "nums": [list(x) for x in nums.items()], "sets": [[f, k, x, value(v)] for f, k, x, v in sets],
            "findFails": [[k, None if x is NULL else label(x)] for k, x in find_fails], "subFails": [[i, k, label(x)] for i, k, x in sub_fails], "inline": [[k, i, value(v)] for k, (i, v) in inline.items()], "active": active, "abs": value(abs_), "frame": frame and [value(x) for x in frame],
            "lazyModules": value(lazy), "table": value(table), "filter": value(filter_), "a": value(a), "b": value(b), "c": value(c), "d": value(d), "e": value(e), "n": n}
    LOG.clear()
    NOW.update(seen={}, fails=fails, objs=objs, nums=nums, sets=sets, abs=abs_, findFails=find_fails, subFails=sub_fails, inline=inline, active=active)
    out, rc, second, x, fields = shim.run(FNS.index(fn), pending, a, b, c, d, e, n, (lazy, table, filter_), frame, told)
    first = {"add": "%d %s" % (rc, "-" if second is None and not n else label(second)), "try": "%s %d" % (label(out), rc)}.get(fn, str(rc) if fn in ("register", "from", "clear") else label(out))
    if fn == "add" and n and rc == -1 and not stored(x):
        first = "-1 -"
    RESULT[id(case)] = {"ok": [first, "-" if x is None else label(x), " ".join(map(label, fields))] + list(LOG)}
    count(fn, out is NULL if fn in ("ensure", "try", "lazy", "set") else rc < 0)
    return case


def stored(x):
    """Whether lazy_modules_add() came to the place where it stores the module: PySet_Add() is called after it alone"""
    return any(l.startswith("setadd(") for l in LOG)


def count(fn, failed):
    k = COUNT.setdefault(fn, [0, 0])
    k[0] += 1
    k[1] += not failed


# ---- the functions of this python3
ROOTS = ["corelibs_ilz_p", "corelibs_ilz_q", "corelibs_ilz_ä"]
LEAVES = ["c", "d", "ü"]
ALL = ROOTS + [r + "." + c for r in ROOTS for c in LEAVES] + [r + "." + c + "." + d for r in ROOTS for c in LEAVES for d in ("c", "e")]
LZ, LZNAME = {}, {}


def lazily(name, globals, fromlist, level, top):
    """__lazy_import__() at the module level, or in a function"""
    space = {"__name__": "corelibs_ilz_m", "__builtins__": __builtins__, "args": (name, globals, None, *([] if fromlist is NULL else [fromlist])), "level": level}
    if not top:
        exec("def f():\n    return __lazy_import__(*args, level=level)\nr = f()" if fromlist is not NULL else "def f():\n    return __lazy_import__(*args[:2], fromlist=(), level=level)\nr = f()", space)
    else:
        exec("r = __lazy_import__(*args, level=level)", space)
    return space["r"]


# A lazy import of a dotted name that loads the package alone: from now on has_lazy_submodules is 1, and __import__() calls _PyImport_ClearLazySubmodule().
exec("lazy import xml.dom\nxml.__name__", {"__builtins__": __builtins__, "__name__": "corelibs_ilz_m"})
sys.lazy_modules.discard("xml.dom")
for n in ALL:
    LZ[n] = lazily(n, {"__builtins__": __builtins__}, NULL, 0, True)
    LZNAME[id(LZ[n])] = "lazy %s %s" % (label(n), [])
TABLE = next(d for d in gc.get_objects() if type(d) is dict and type(d.get(ROOTS[0])) is dict and "c" in d[ROOTS[0]] and type(d[ROOTS[0]]["c"]) is type(LZ[ROOTS[0]]))
TABLE.clear()
SET = sys.lazy_modules
SET.difference_update(ALL)
assert not [n for n in SET if n.startswith("corelibs_ilz")]


class Finder:
    def __init__(self):
        self.has = {}

    def find_spec(self, name, path=None, target=None):
        if name in self.has:
            return importlib.machinery.ModuleSpec(name, self)

    def create_module(self, spec):
        return self.has[spec.name]

    def exec_module(self, module):
        pass


FINDER = Finder()


def real(rng):
    """A case with the functions of this python3"""
    fn = rng.choices(["rlazy", "rtry", "rset", "rclear"], [5, 4, 2, 2])[0]
    objects, heap, made_ = {}, [], {}

    def module(name, ready=None):
        """A module, and its number"""
        k = 100 + len(heap)
        m = (Sub if rng.random() < 0.15 else types.ModuleType)(name)
        entries = [["__name__", ["str", name]]]
        x = rng.random() if ready is None else 0.9
        if x < 0.1:
            del m.__spec__
        elif x < 0.2:
            entries.append(["__spec__", ["none"]])
        else:
            m.__spec__ = importlib.machinery.ModuleSpec(name, None)
            s = rng.choice([None, False, False, True, True]) if ready is None else rng.choice([None, False])
            if s is None:
                m.__spec__.__dict__.pop("_initializing", None)
            else:
                m.__spec__._initializing = s
            entries.append(["__spec__", ["spec", s]])
        m.__path__ = []
        entries.append(["__path__", ["other", 5, "list"]])
        heap.append([k, entries])
        made_[id(m)] = "mod %d" % k
        objects[k] = m
        return m, ["sub" if type(m) is Sub else "mod", k]

    name = rng.choice(ALL[3:] if rng.random() < 0.85 else ALL)
    if fn == "rtry":
        name = rng.choice(ALL[3:12])
    parent, _, child = name.rpartition(".")
    modules, mods = [], {}
    for n in ALL:
        x = rng.random()
        near = n in (name, parent)
        if x < (0.6 if near else 0.15) or n == parent and fn == "rtry":
            m, code = module(n, True if n == parent and fn == "rtry" else None)
        elif x < (0.65 if near else 0.2):
            m, code = None, ["none"]
        elif x < (0.68 if near else 0.22):
            m, code = types.SimpleNamespace(), ["other", 3, "types.SimpleNamespace"]
            made_[id(m)] = "other 3"
        else:
            continue
        mods[n] = m
        modules.append([n, code])
    table, pend = [], {}
    dicts = []
    for p in ALL:
        if rng.random() < (0.9 if p == parent else 0.15):
            kids = {}
            for q in ALL:
                if q.rpartition(".")[0] == p and rng.random() < (0.9 if q == name else 0.3):
                    kids[q.rpartition(".")[2]] = None if rng.random() < 0.5 else LZ[q]
            pend[p] = kids
            k = 2 + len(dicts)
            table.append([p, ["dict", k]])
            dicts.append([k, [[c, ["none"] if v is None else ["lazy", p + "." + c, []]] for c, v in kids.items()]])
    finds = []
    FINDER.has = {}
    if fn == "rtry" and rng.random() < 0.6 and mods.get(name, 0) in (0, None):
        m, code = module(name, True)
        heap[-1][1][:] = [e for e in heap[-1][1] if e[0] != "__spec__"] + [["__spec__", ["spec", False]]]
        FINDER.has[name] = m
        finds = [[name, code]]
    lazy_set = [n for n in ALL if rng.random() < 0.3]
    # a level above 0 is the name in front of the package
    a, b, level, top, filter_, decision = ["str", name], None, 0, True, None, None
    g, entries = {"__builtins__": __builtins__}, []
    fromlist, absolute = NULL, name
    if fn == "rlazy":
        top = rng.random() < 0.93
        x = rng.random()
        if x < 0.5:
            fromlist = rng.choice([("c",), ("c", "d"), ("e", "c"), ("c", "c"), (), None, "c", Str("d"), ("__name__",), ("c", "x", "ü")])
        elif x < 0.6:
            fromlist = tuple(rng.choice(["c", 5, None, b"", LONG()]) for _ in range(rng.randrange(1, 4)))
        b = None if fromlist is NULL else ["none"] if fromlist is None else ["str", fromlist] if isinstance(fromlist, str) else ["tuple", [["str", x] if isinstance(x, str) else ["other", type(x).__name__] for x in fromlist]]
        # the default of python3 for an argument that is left out is the same as ()
        level = rng.choice([0, 0, 0, 0, 1, 2, -1])
        written = name
        if level > 0:
            first, _, rest = name.partition(".")
            g["__package__"] = first if level == 1 else first + ".z"
            written = rest if level == 1 else rest
        if rng.random() < 0.03:
            written = absolute = rng.choice(["", 5, None])
        a = ["str", written] if isinstance(written, str) else ["none"] if written is None else ["other", 1, "int"]
        if level > 0 and written == "":
            absolute = g["__package__"] if level == 1 else g["__package__"].partition(".")[0]
        if not isinstance(absolute, str):
            absolute = ""
        who = rng.choice([NULL, "corelibs_ilz_m", "corelibs_ilz_m", None])
        if who is not NULL:
            g["__name__"] = who
            entries.append(["__name__", ["none"] if who is None else ["str", who]])
        if rng.random() < 0.4:
            filter_ = rng.choice([True, True, False, None, "raises"])
            decision = ["err", "ValueError", "filter"] if filter_ == "raises" else ["yes"] if filter_ else ["no"] if filter_ is False else ["none"]
    elif fn == "rtry":
        a, b = next(c for n, c in modules if n == parent), ["str", child]
        mods[parent].__dict__.pop(child, None)
    elif fn == "rclear":
        # __import__() of a name that is there and ready, which looks for the child of its parent
        for n in (parent, name):
            if n and (not isinstance(mods.get(n), types.ModuleType)):
                modules[:] = [x for x in modules if x[0] != n]
                m, code = module(n)
                mods[n] = m
                modules.append([n, code])
        m = mods[name]
        if getattr(m, "__spec__", None) is not None:
            m.__spec__._initializing = False
            next(h for h in heap if made_[id(m)] == "mod %d" % h[0])[1][:] = [["__name__", ["str", name]], ["__spec__", ["spec", False]], ["__path__", ["other", 5, "list"]]]
    code = lambda o: [ord(c) for c in o] if isinstance(o, str) else [code(x) for x in o] if isinstance(o, list) else o
    plain = lambda o: o if isinstance(o, (int, type(None))) else o
    TAGS = {"none", "no", "yes", "str", "dict", "mod", "sub", "other", "spec", "tuple", "lazy", "err"}

    def enc(o):
        return [o[0]] + [code(x) if o[0] != "tuple" else [[y[0], code(y[1])] for y in x] for x in o[1:]]
    pairs = lambda l: [[code(k), enc(v)] for k, v in l]
    case = {"mod": "corelibs", "fn": "ilz." + fn, "heap": [[0, pairs(table)], [1, pairs(entries)]] + [[k, pairs(l)] for k, l in dicts + heap], "next": 2 + len(dicts), "modules": pairs(modules), "lazySet": [code(n) for n in lazy_set], "finds": pairs(finds), "top": top,
            "filter": decision and enc(decision), "abs": code(absolute), "a": enc(a), "b": b and enc(b), "n": level, "names": [code(n) for n in WATCH]}
    log = []

    def asked(*args):
        log.append("filter " + " ".join(tupled(x) for x in args))
        if filter_ == "raises":
            raise ValueError("filter")
        return filter_
    TABLE.update(pend)
    SET.update(lazy_set)
    sys.modules.update(mods)
    sys.meta_path.insert(0, FINDER)
    if filter_ is not None or decision is not None:
        sys.set_lazy_imports_filter(asked)
    r, e = NULL, None
    imported = None
    try:
        if fn == "rlazy":
            r = call_lazy(written, g, fromlist, level, top)
        elif fn == "rset":
            r = _imp._set_lazy_attributes(None, name)
        elif fn == "rclear":
            # with a fromlist, because without one the name in front of the first dot is imported as well
            __import__(name, None, None, ("__name__",))
            r = None
        else:
            r = getattr(mods[parent], child)
    except BaseException as x:
        e = x
    finally:
        sys.set_lazy_imports_filter(None)
        sys.meta_path.remove(FINDER)
        after = {n: sys.modules.pop(n) for n in ALL if n in sys.modules}
        pend2 = {p: dict(d) for p, d in TABLE.items()}
        TABLE.clear()
        set2 = {n for n in SET if n.startswith("corelibs_ilz")}
        SET.difference_update(set2)
    if fn == "rtry" and isinstance(e, AttributeError):
        # the function gave NULL without an exception
        e = None
    words = tuple(fromlist) if isinstance(fromlist, tuple) else (fromlist,) if isinstance(fromlist, str) else ()
    if r is not NULL and id(r) not in made_ and id(r) not in LZNAME and r is not None and fn == "rlazy":
        made_[id(r)] = "lazy %s [%s]" % (label(absolute), ", ".join(map(label, words)))

    def see(o):
        return "NULL" if o is NULL else "None" if o is None else made_.get(id(o)) or LZNAME.get(id(o)) or (label(o) if type(o) is str else repr(o))
    if decision is not None and filter_ in (False, None) and log:
        # an import at once: compared by what the filter was asked
        RESULT[id(case)] = {"ok": ["imported", *log[:1]]}
        count("rlazy refused", False)
        return case
    lines = [see(r), "-" if e is None else type(e).__name__ if isinstance(e, ModuleNotFoundError) else label(e)] + log
    for p in WATCH:
        if p in pend2:
            lines.append("parent %s" % label(p))
            lines += ["pending %s %s %s" % (label(p), label(c), see(pend2[p][c])) for c in WATCH if c in pend2[p]]
    lines += ["module %s %s" % (label(n), see(after[n])) for n in WATCH if n in after]
    for k, _ in heap:
        lines += ["bound %d %s %s" % (k, label(c), see(vars(objects[k])[c])) for c in WATCH if c in vars(objects[k])]
    lines += ["lazy %s" % label(n) for n in WATCH if n in set2]
    assert set2 <= set(WATCH) and set(pend2) <= set(WATCH), (set2, pend2)
    RESULT[id(case)] = {"ok": lines}
    count(fn, r is NULL)
    return case



def call_lazy(name, g, fromlist, level, top):
    """__lazy_import__() with the globals g, which are those of the code when it is at the module level"""
    args = {"args": (name, g), "more": {"level": level, **({} if fromlist is NULL else {"fromlist": fromlist})}, "out": []}
    if top:
        space = {"__builtins__": __builtins__, **args}
        exec("out.append(__lazy_import__(*args, **more))", space)
    else:
        space = {"__builtins__": __builtins__, **args}
        exec("def f():\n    out.append(__lazy_import__(*args, **more))\nf()", space)
    return args["out"][0]


def tupled(x):
    return "None" if x is None else label(x) if isinstance(x, str) else "(" + " ".join(label(y) if isinstance(y, str) else type(y).__name__ for y in x) + ")"


WATCH = ALL + [n + "." + x for n in ALL for x in ("c", "d", "e", "x", "ü", "__name__")] + LEAVES + ["e", "x", "__name__", ""]
WATCH = list(dict.fromkeys(WATCH))


def gen_case(rng):
    return cut(rng) if rng.random() < 0.7 else real(rng)


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that do not fail
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
