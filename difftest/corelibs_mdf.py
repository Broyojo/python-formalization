"""What a module keeps from its definition, Objects/moduleobject.c: lean/PyLean/CoreLibs/Mdf against the C API and three functions that are not exported.

The shim corelibs_mdf_shim.c puts the fields of a case into modules, and names C functions in them and in their definitions; what such a function returns and which exception it leaves is part of the case. The calls
of a case work on the same modules in turn, and after each call the dict and the state of each module are read. A watcher of the dict tells the order in which names are set to None."""

import importlib.util
import io
import os
import subprocess
import sys
import sysconfig
import tempfile
import types
import warnings
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_mdf_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_mdf_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_mdf_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
SYM = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", os.path.realpath(sys.executable)], check=True, capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
NULL = shim.NULL
COUNT = {}
log = []
events = []
XS = [ValueError("a"), KeyError("b"), TypeError("c"), SystemError("d")]
now = {"vals": [], "funcs": [], "defs": [], "made": []}


def place(o):
    for i, v in enumerate(now["vals"]):
        if v is o:
            return i
    return -1


def shown(o):
    i = place(o)
    if i >= 0:
        return "v%d" % i
    for i, f in enumerate(now["made"]):
        if f is o:
            return "F%d" % i
    if type(o) is types.BuiltinFunctionType:
        now["made"].append(o)
        log.append("make %s %s %s" % (o.__name__, shown(o.__self__), shown(o.__module__)))
        return "F%d" % (len(now["made"]) - 1)
    return "? %r" % (o,)


def pointer(p):
    if p == 0:
        return "NULL"
    if p in now["defs"]:
        return "d%d" % now["defs"].index(p)
    return next(("v%d" % i for i, v in enumerate(now["vals"]) if id(v) == p), "?")


def text(s):
    return s.replace("\udc80", "\ue000")


HOW = {}


class Mod(types.ModuleType):
    def __repr__(self):
        log.append("repr " + shown(self))
        k = HOW[id(self)][0]
        if k is not None:
            raise XS[k]
        return "<m%d>" % place(self)

    def __setattr__(self, name, value):
        f = shown(value)
        log.append("set %s %s %s" % (shown(self), name, f))
        k = HOW[id(self)][1]
        if k is not None:
            raise XS[k]
        types.ModuleType.__setattr__(self, name, value)


class Obj:
    pass


Mod.__module__ = Obj.__module__ = "odd"


def behave(k, m):
    log.append("call f%d %s" % (k, shown(m)))
    ret, e = now["funcs"][k]
    return int(ret), None if e is None else XS[e]


shim.setup(SYM["PyModule_New"], behave, events)


def hook(u):
    log.append("unraisable %s: %s" % (u.err_msg, exc(u.exc_value)))


def exc(e):
    for i, x in enumerate(XS):
        if x is e:
            return "E%d" % i
    return "%s: %s" % (type(e).__name__, e)


def raised(e):
    r = "raise " + exc(e)
    if e.__cause__ is not None:
        r += " from " + exc(e.__cause__) if e.__context__ is e.__cause__ else " ?"
    return r


def state(b):
    return "NULL" if b is NULL else str(list(b))


SLOT = {"exec": shim.EXEC, "other": shim.OTHER}


def make(case):
    for x in XS:
        x.__cause__ = x.__context__ = x.__traceback__ = None
    vals = []
    HOW.clear()
    now.update(vals=vals, funcs=case["funcs"], made=[])
    for v in case["vals"]:
        if v[0] == "none":
            vals.append(None)
        elif v[0] in ("str", "sur"):
            vals.append("".join(list(v[1])) + ("\udc80" if v[0] == "sur" else ""))
        elif v[0] == "obj":
            vals.append(Obj())
        else:
            vals.append(types.ModuleType.__new__(Mod, "m"))
            HOW[id(vals[-1])] = v[1:]
    v = lambda o: NULL if o is None else vals[o]
    now["defs"] = [shim.define(k, d["methods"], NULL if d["slots"] is None else tuple((s[1], 0) if s[0] == "bad" else (SLOT[s[0]], s[1] if s[0] == "exec" else 1) for s in d["slots"])) for k, d in enumerate(case["defs"])]
    for m in case["mods"]:
        d = {}
        for a, b in m["dict"]:
            d[vals[a]] = vals[b]
        n = lambda x: NULL if x is None else x
        shim.fill(vals[m["at"]], d, NULL if m["state"] is None else bytes(m["state"]), int(m["size"]), n(m["clear"]), n(m["exec"]), m["isdef"], n(m["token"]) if m["isdef"] else v(m["token"]), n(m["name"]))
    return vals


def call(o):
    op, m, n = o["op"], now["vals"][o["m"]], int(o["n"])
    if op == "functions":
        r, e = shim.functions(m, NAMEB := tuple(d[0].encode() for d in o["defs"]), tuple(d[1] for d in o["defs"]))
        KEEP.append(NAMEB)
        return "0" if e is None and r == 0 else raised(e)
    if op == "api":
        m = types.SimpleNamespace(name=m)
    if op == "clear":
        events.clear()
        old, sys.stderr = sys.stderr, io.StringIO()
        try:
            shim.call(op, m, n, SYM["_PyModule_Clear"])
            err = sys.stderr.getvalue()
        finally:
            sys.stderr = old
        return "[%s] [%s]" % (", ".join(map(text, events)), ", ".join(text(l) for l in err.splitlines(True)))
    r, e = shim.call(op, m, n, SYM[{"extension": "_PyModule_IsExtension", "filename": "_PyModule_GetFilenameUTF8"}.get(op, "PyModule_New")])
    s = "" if e is None else " " + raised(e)
    if op in ("extension", "size", "tpclear"):
        return "%d%s" % (r, s)
    if op in ("tokengc", "token"):
        return "%s %d%s" % (pointer(r[0]), r[1], s)
    if op == "def":
        return pointer(r) + s
    if op in ("state", "stategc"):
        return state(r) + s
    if op == "filename":
        return raised(e) if r[0] == -1 and e is not None else "%d %s%s" % (r[0], list(r[1]), s)
    return raised(e) if r == -1 and e is not None else "%d%s" % (r, s)


KEEP = []


def run_python(case):
    make(case)
    res = []
    sys.unraisablehook = hook
    try:
        for o in case["ops"]:
            c = COUNT.setdefault(o["op"], [0, 0])
            c[0] += 1
            log.clear()
            for x in XS:
                x.__cause__ = x.__context__ = None
            with warnings.catch_warnings(record=True) as ws:
                warnings.simplefilter("error" if o["strict"] else "always")
                r = call(o)
                log.extend("warn %s" % w.message for w in ws if w.category is RuntimeWarning)
            c[1] += "raise" not in r
            ms = []
            for m in case["mods"]:
                d, s = shim.dump(now["vals"][m["at"]])
                ms.append(("NULL" if d is NULL else "[" + ", ".join("%s: %s" % (text(k) if type(k) is str else shown(k), shown(v)) for k, v in d.items()) + "]") + " " + state(s))
            res.append("%s | [%s] | [%s]" % (r, ", ".join(log), ", ".join(ms)))
    finally:
        sys.unraisablehook = sys.__unraisablehook__
        for m in case["mods"]:
            shim.fill(now["vals"][m["at"]], {}, NULL, 0, NULL, NULL, False, NULL, NULL)
    return {"ok": res}


KEYS = ["__name__", "__file__", "__builtins__", "_a", "_", "__b", "x", "yy", "", "\u00e9", "__doc__", "_\u20ac"]
OPS = ["extension", "size", "tokengc", "token", "def", "stategc", "state", "exec", "exec", "exec", "exec", "execdef", "execdef", "functions", "functions", "functions", "filename", "filename", "clear", "clear", "clear", "tpclear", "tpclear", "api", "api"]


def gen_case(rng):
    vals = [["none"], ["obj"], ["obj"]] + [["str", k] for k in KEYS]
    vals += [["str", s] for s in ("pkg.mod", "dir/file.py", "a\x00b", "m\x00", "\u00e9\u20ac.py")] + [["sur", ""], ["sur", "_s"], ["sur", "dir/"]]
    strs = list(range(len(vals) - 8, len(vals)))
    keys = list(range(3, 3 + len(KEYS))) + strs[5:7] + [1]
    count = rng.choice([1, 2])
    some = lambda p: rng.randrange(4) if rng.random() < p else None
    at = []
    for _ in range(count):
        at.append(len(vals))
        vals.append(["mod", some(0.15), some(0.1)])
    funcs = [[str(r), e] for r, e in (rng.choice([(0, None)] * 6 + [(-1, 0), (-1, None), (0, 1), (1, 2), (5, None), (0, 3)]) for _ in range(4))]
    defs = []
    for _ in range(3):
        slots = None
        if rng.random() < 0.8:
            slots = [["exec", rng.randrange(4)] for _ in range(rng.choice([0, 1, 1, 2, 3]))]
            if rng.random() < 0.5:
                slots.insert(rng.randint(0, len(slots)), ["other"])
            if rng.random() < 0.15:
                slots.insert(rng.randint(0, len(slots)), ["bad", rng.choice([999, 5000, 65000])])
        defs.append({"methods": rng.random() < 0.5, "slots": slots})
    mods = []
    for i in at:
        d = [[k, rng.choice([0, 1, 2, strs[0]])] for k in rng.sample(keys, rng.randint(0, 9)) if k not in (3, 4)]
        if rng.random() < 0.9:
            d.insert(rng.randint(0, len(d)), [3, rng.choice([strs[0]] * 8 + [strs[4], 0, 1])])
        if rng.random() < 0.8:
            d.insert(rng.randint(0, len(d)), [4, rng.choice(strs + [strs[1]] * 4 + [0, 1])])
        size = rng.choice([-1, 0, 0, 1, 3, 8, 20])
        isdef = rng.random() < 0.55
        mods.append({"at": i, "dict": d, "state": None if rng.random() < 0.6 else [rng.randrange(1, 256) for _ in range(max(size, 0))], "size": str(size), "clear": some(0.6), "exec": some(0.1 if isdef else 0.6), "isdef": isdef,
                     "token": rng.randrange(3) if isdef else rng.choice([None, 1, 2]), "name": rng.choice([None, "m", "pkg.\u00e9"])})
    ops = []
    for _ in range(rng.choice([1, 2, 4, 6])):
        op = rng.choice(OPS)
        o = {"op": op, "m": rng.choice(at), "n": "0", "strict": False, "defs": []}
        if rng.random() < 0.12 and op not in ("clear", "tpclear"):
            o["m"] = rng.choice([0, 1, strs[0]])
        if op == "execdef":
            o["n"] = str(rng.randrange(3))
        elif op == "functions":
            o["defs"] = [[rng.choice(["x", "yy", "_a", "\u00e9", "__doc__"]), rng.choice([1, 1, 3, 4, 8, 0x80, 0x82, 0x44, 1, 4] * 6 + [0x11, 0x24, 0x31, 0, 5, 2])] for _ in range(rng.choice([0, 1, 2, 3]))]
        elif op == "filename":
            o["n"] = str(rng.choice([0, 1, 3, 9, 10, 11, 12, 64, 64, 64]))
        elif op == "clear":
            o["n"] = str(rng.choice([0, 0, 1, 2, 2, 3]))
        elif op == "api":
            w = rng.choice(["m", "pkg.mod", "n" * 100, "n" * 101, "n" * 99 + "\u00e9", "n" * 98 + "\u20ac", "\u00e9" * 50 + "x"])
            vals.append(["str", w])
            o.update(m=len(vals) - 1, n=str(rng.choice([1013, 1013, 3, 0, 1, 4, 1012, 1014, -5, 2**31 - 1])), strict=rng.random() < 0.3)
        ops.append(o)
    return {"mod": "corelibs", "fn": "mdf.run", "vals": vals, "funcs": funcs, "defs": defs, "mods": mods, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
