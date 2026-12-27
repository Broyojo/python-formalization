"""Differential test of classify_class_attrs, getmodule, _get_details_for_cli, _render_details_for_cli and _main of Lib/inspect.py against lean/PyLean/CoreLibs/InspectMod/{Classify,Module,Details,Main}.lean.

Usage: python3 difftest/corelibs_inspect_module_diff.py [--cases N] [--seed S]

The objects write down each question, and any question may raise. sys.modules, linecache, os.path, the two dicts of inspect and the import are those of the case; every function of inspect is the real one, but getblock.
"""

import argparse
import importlib
import inspect
import os
import sys
import types

import common

LOG, FAILS = [], set()
CLS = {"module": types.ModuleType, "type": type, "function": types.FunctionType, "method": types.MethodType, "code": types.CodeType, "frame": types.FrameType, "traceback": types.TracebackType, "x": int, "staticmethod": staticmethod, "builtin": types.BuiltinMethodType, "classmethod": classmethod, "classmethodDescr": types.ClassMethodDescriptorType, "property": property, "dyn": types.DynamicClassAttribute}
TEXTS = {2000 + i: s for i, s in enumerate(["", "m", "n", "__main__", "builtins", "sys", "a.py", "b.pyc", "c.so", "<s>", "<frozen m>", "f", "C.f", "g", "<module>", "o.fwork", "__dict__"])}
TNUM = {s: n for n, s in TEXTS.items()}
OBJS, C = {}, None


class Own(Exception):
    pass


class OwnB(BaseException):
    pass


def say(s):
    LOG.append(s)
    if s in FAILS:
        raise OwnB("own") if C["base"] else Own("own")


class D:
    def __init__(self, n):
        self.n, self.d = n, dict((k, v) for k, v in dict(C["dicts"])[n])

    def items(self):
        say(f"items {self.n}")
        return [(k, val(v)) for k, v in self.d.items()]

    def __contains__(self, k):
        say(f"in {self.n} {k}")
        return k in self.d

    def __getitem__(self, k):
        say(f"item {self.n} {k}")
        return val(self.d[k])


def ask(f, cls, name):
    assert num(cls) == 10
    say(f"ask {f} {name}")
    say(f"get {f} call {name}")
    a = dict(dict(C["objs"])[f]["attrs"])
    if "call " + name not in a:
        raise AttributeError
    return val(a["call " + name])


def dir_(o):
    say(f"dir {num(o)}")
    return [TEXTS[n] for n in C["dir"]]


class Type(type):
    def __call__(self, o):
        return OBJS[20] if type(o) is X and num(o) == 10 else types.SimpleNamespace()

    def __instancecheck__(self, o):
        return isinstance(o, type)


class type_(metaclass=Type):
    """Stands for `type` in inspect."""


def val(n):
    if n in (1, 2):
        return (type_, object)[n - 1]
    if n in (90, 91):
        return tuple(val(x) for x in C["mro" if n == 90 else "metas"])
    if 100 <= n < 200:
        return D(n)
    if 200 <= n < 300:
        return lambda cls, name: ask(n, cls, name)
    return None if n == 0 else TEXTS[n] if 2000 <= n < 5000 else n - 5000 if n >= 5000 else OBJS[n]


def num(o):
    return 0 if o is None else TNUM[o] if type(o) is str else o + 5000 if type(o) is int else object.__getattribute__(o, "n")


class X:
    def __init__(self, n, o):
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "a", dict(o["attrs"]))
        object.__setattr__(self, "c", CLS[o["cls"]])

    def __getattribute__(self, name):
        if name == "__class__":
            return object.__getattribute__(self, "c")
        say(f"get {num(self)} {name}")
        a = object.__getattribute__(self, "a")
        if name not in a:
            raise AttributeError(name)
        return val(a[name])

    def __bool__(self):
        say(f"bool {num(self)}")
        return True

    def __repr__(self):
        say(f"repr {num(self)}")
        return f"<{num(self)}>"

    def __str__(self):
        say(f"str {num(self)}")
        return f"[{num(self)}]"


class Vars:
    def __init__(self, o):
        self.o = o

    def __getitem__(self, name):
        assert name == "__firstlineno__"
        say(f"first {num(self.o)}")
        return val(object.__getattribute__(self.o, "a")[name])


class Fake:
    """linecache, os, and importlib in inspect."""
    path = machinery = cache = property(lambda self: self)
    BYTECODE_SUFFIXES, SOURCE_SUFFIXES, EXTENSION_SUFFIXES = [".pyc"], [".py", ".pyw"], [".so"]
    splitext, normcase = staticmethod(os.path.splitext), staticmethod(lambda p: p)

    def __contains__(self, p):
        say(f"cache {p}")
        return p in C["cache"]

    def exists(self, p):
        say(f"exists {p}")
        return p in C["exist"]

    def abspath(self, p):
        say(f"abs {p}")
        return "/" + p

    def realpath(self, p):
        say(f"real {p}")
        return "/r" + p

    def checkcache(self, p):
        say(f"check {p}")

    def getlines(self, p, *d):
        say(f"lines {p}" + "".join(f" {num(x)}" for x in d))
        return list(C["lines"])

    def _getlines_from_code(self, c):
        say(f"codelines {num(c)}")
        return []


class Out:
    @staticmethod
    def reconfigure(errors):
        assert errors == "backslashreplace"
        say("reconfigure")


class Sys:
    stdout, stderr, exit, builtin_module_names = Out, "E", sys.exit, ("sys",)
    modules = None

    @staticmethod
    def getrecursionlimit():
        return 7


def print_(t, file=None):
    assert file in (None, "E")
    say(("err " if file else "out ") + t)


def block(l):
    say(f"block {len(l)}")
    return l[:2]


def import_module(name):
    say(f"import {name}")
    d = dict(C["imports"])
    if name not in d:
        raise ImportError("no " + name)
    return val(d[name])


def error(self, m):
    say(f"error {m}")
    sys.exit(2)


def print_help(self, file=None):
    say("help")


FAKE = Fake()
PATCH = [(inspect, "os", FAKE), (inspect, "linecache", FAKE), (inspect, "importlib", FAKE), (inspect, "sys", Sys), (inspect, "print", print_), (inspect, "vars", Vars), (inspect, "getblock", block),
         (importlib, "import_module", import_module), (argparse.ArgumentParser, "error", error), (argparse.ArgumentParser, "print_help", print_help)]


def run(c):
    global C
    C = c
    LOG.clear()
    FAILS.clear()
    FAILS.update(c["fails"])
    OBJS.clear()
    if c["fn"].endswith("classify"):
        inspect.dir, inspect.type = dir_, type_
    for n, o in c["objs"]:
        OBJS[n] = X(n, o)
    Sys.modules = {TEXTS[n]: val(m) for n, m in c["mods"]}
    byfile, names = {p: val(n) for p, n in c["byfile"]}, {TEXTS[n]: val(f) for n, f in c["names"]}
    o, w = val(c["obj"]), c["fn"].split(":")[1]
    enc = {"getmodule": num, "render": str, "main": lambda r: r, "classify": lambda r: [[a, b, num(h), num(o)] for a, b, h, o in r]}.get(w) or (lambda r: [[k, ["i", v] if type(v) is int else v if type(v) is str else num(v)] for k, v in r.items()])
    old = [(a, b, getattr(a, b, None)) for a, b, _ in PATCH] + [(sys, "argv", sys.argv)]
    for a, b, v in PATCH + [(inspect, "modulesbyfile", byfile), (inspect, "_filesbymodname", names), (sys, "argv", ["p", *c["argv"]])]:
        setattr(a, b, v)
    try:
        if w == "getmodule":
            r = inspect.getmodule(o, c["file"])
        elif w == "details":
            r = inspect._get_details_for_cli(val(c["module"]), c["nominal"], o)
        elif w == "classify":
            r = inspect.classify_class_attrs(OBJS[10])
            assert all(type(x) is inspect.Attribute for x in r)
        elif w == "render":
            r = inspect._render_details_for_cli({k: v[1] if type(v) is list else v if type(v) is str else val(v) for k, v in c["details"]})
        else:
            r = inspect._main()
        r = enc(r)
    except (Own, OwnB):
        r = {"user": 9000}
    except SystemExit as e:
        r = {"exc": "SystemExit", "msg": str(e.code)}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": "" if isinstance(e, AttributeError) or type(e) is KeyError and w != "render" and "'" not in str(e) else str(e)}
    finally:
        for a, b, v in old:
            setattr(a, b, v)
        for b in ("print", "vars", "dir", "type"):
            vars(inspect).pop(b, None)
    if type(r) is dict and r.get("exc") == "KeyError":
        r["msg"] = r["msg"].strip("'") if w == "render" else r["msg"]
    return {"ok": {"r": r, "log": list(LOG), "byfile": [[p, num(n)] for p, n in byfile.items()], "names": [[num(n), num(f)] for n, f in names.items()]}}


def classify(rng):
    p = lambda x: rng.random() < x
    objs, names = {}, ["m", "n", "f", "g", "__dict__"]
    vals = list(range(50, 60)) + [0]
    for v in vals[:-1]:
        k = rng.choice([*CLS])
        objs[v] = {"cls": k, "attrs": [["fget", rng.choice([0, 50])]] * (k == "dyn" and p(.95)) + [["__objclass__", rng.choice([0, 10, 11, 12, 20, 50])]] * p(.4)}
    home = {n: rng.choice(vals) for n in names}
    given = lambda n: home[n] if p(.7) else rng.choice(vals)
    for n in (10, 11, 12):
        objs[n] = {"cls": "type", "attrs": [["__dict__", 100 + n]] + [[x, given(x)] for x in names[:4] if p(.7)]}
    objs[10]["attrs"].append(["__mro__", 90])
    for n in (20, 21):
        objs[n] = {"cls": "type", "attrs": [["__dict__", 100 + n], ["__mro__", 91]] + [["__getattr__", 200 + n]] * p(.6)}
        objs[200 + n] = {"cls": "x", "attrs": [["call " + x, given(x)] for x in names if p(.6)]}
    dicts = [[100 + n, [[x, given(x)] for x in names if p(.35)]] for n in (10, 11, 12, 20, 21)]
    dirs = [TNUM[rng.choice(names[:4])] for _ in range(rng.randint(0, 4))]
    if "__dict__" in TNUM and p(.3):
        dirs.append(TNUM["__dict__"])
    c = {"mod": "corelibs", "fn": "inspect.mod:classify", "objs": sorted([k, v] for k, v in objs.items()), "texts": list(map(list, TEXTS.items())), "mro": rng.choice([[10, 11, 12], [10, 11, 12], [10], [11, 10]]), "metas": rng.choice([[20, 21, 1, 2], [20, 1, 2], [1, 2], [20, 21]]),
         "dir": dirs, "dicts": dicts, "fails": [], "base": p(.3), "obj": 10} | {k: [] for k in ("mods", "cache", "exist", "lines", "argv", "imports", "byfile", "names")}
    if p(.35):
        l = run(c)["ok"]["log"]
        c["fails"] = [rng.choice(l)] if l else []
    return c


def gen(rng):
    if rng.random() < .3:
        return classify(rng)
    T = lambda *l: TNUM[rng.choice(l)]
    p = lambda x: rng.random() < x
    FILES = ["a.py", "b.pyc", "c.so", "<s>", "<frozen m>", "o.fwork"]
    objs = {}

    def spec():
        n = 40 + rng.randrange(2)
        objs[n] = {"cls": "x", "attrs": [[k, v] for k, v in [("origin", rng.choice([0, T("a.py"), 42])), ("cached", rng.choice([0, T("b.pyc")])), ("loader", rng.choice([0, 42]))] if p(.95)]}
        objs[42] = {"cls": "x", "attrs": []}
        return n if p(.95) else 0
    mnames = {10: "m", 11: "n", 12: "__main__", 13: "builtins", 14: "sys"}
    for n, s in mnames.items():
        a = [("__name__", TNUM[s] if p(.95) else T("m", "n")), ("__spec__", spec()), ("__dict__", 42)]
        if p(.8):
            a.append(("__file__", T(*FILES) if p(.85) else rng.choice([0, TNUM[""]])))
        if p(.2):
            a.append(("__loader__", rng.choice([0, 42])))
        if p(.2):
            a.append(("__path__", rng.choice([42, 0])))
        a += [(k, rng.choice([20, 21, 22, 23, 24])) for k in ("f", "g") if p(.6)]
        objs[n] = {"cls": "module", "attrs": [x for x in a if p(.98)]}
    code = lambda n: {"cls": "code", "attrs": [[k, v] for k, v in [("co_filename", T(*FILES)), ("co_firstlineno", 5000 + rng.randint(0, 5)), ("co_name", T("f", "<module>"))] if p(.97)]}
    named = lambda: [[k, v] for k, v in [("__name__", T("f", "g") if p(.95) else 0), ("__qualname__", T("f", "C.f", "") if p(.95) else 0)] if p(.85)]
    mod = lambda x: [["__module__", T("m", "n", "__main__", "f") if p(.95) else 0]] if p(x) else []
    objs[30], objs[31] = code(30), code(31)
    objs[20] = {"cls": "function", "attrs": [["__code__", 30]] + named() + mod(.4)}
    objs[21] = {"cls": "type", "attrs": named() + mod(.9) + ([["__firstlineno__", 5000 + rng.randint(1, 5)]] if p(.8) else [])}
    objs[22] = {"cls": "method", "attrs": [["__func__", 20]] + named() + mod(.3)}
    objs[23] = {"cls": "x", "attrs": named() + mod(.4) + ([["__wrapped__", rng.choice([20, 21, 23])]] if p(.3) else [])}
    objs[24] = code(24)
    objs[24]["attrs"] += named()
    objs[25] = {"cls": "frame", "attrs": [["f_code", 31]]}
    w = rng.choice(["getmodule", "getmodule", "details", "details", "render", "main", "main"])
    mods = [[TNUM[s], n] for n, s in mnames.items() if p(.93)]
    if p(.1):
        mods.append([TNUM["f"], rng.choice([0, 23])])
    rng.shuffle(mods)
    c = {"mod": "corelibs", "fn": "inspect.mod:" + w, "objs": sorted([k, v] for k, v in objs.items()), "texts": list(map(list, TEXTS.items())), "mods": mods, "cache": [f for f in FILES if p(.4)], "exist": [f for f in FILES if p(.4)],
         "lines": ["l\n"] * rng.choice([0, 3, 3, 5]), "fails": [], "base": p(.3), "argv": [], "imports": [["m", 10], ["n", 11]] + ([["", 14]] if p(.2) else []), "byfile": [["/" + f, T("m", "n", "f")] for f in FILES if p(.15)], "names": [[TNUM[s], T(*FILES)] for s in ("m", "n", "sys") if p(.3)],
         "obj": rng.choice([20, 20, 21, 21, 22, 23, 24, 25, 10, 11, 14, 0]), "file": rng.choice([None, None, "/a.py", "/b.py", "z", ""]), "module": rng.choice([10, 10, 11, 12, 14]), "nominal": rng.choice(["m", "m:f", "m:C.f", "n:x", "m:", "sys"]), "details": []}
    if w == "render":
        v = lambda: rng.choice(["", "x", "y.py", 0, 42, ["i", 0], ["i", rng.randint(-3, 99)]])
        c["details"] = [[k, v()] for k in ("target", "origin", "cached", "source") if p(.97)] + [[k, v()] for k in ("alias", "loader", "submodule_paths", "error", "lineno") if p(.6)]
    if w == "main":
        c["argv"] = rng.choice([["m"], ["m:f"], ["m:g"], ["n:f"], ["m:f.g"], ["m:"], ["q"], [":f"], [], ["-h"], ["m", "n"], ["m:f:g"], ["-x", "m"], ["m:g.f"]]) + rng.choice([[], [], ["-d"], ["--details"], ["--det"]])
    if p(.35):
        l = run(c)["ok"]["log"]
        c["fails"] = [rng.choice(l)] if l else []
    return c


if __name__ == "__main__":
    common.main(gen, run)
