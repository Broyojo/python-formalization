"""How a module is made, Objects/moduleobject.c: lean/PyLean/CoreLibs/Mnw against the C API and some functions that are not exported.

The shim corelibs_mnw_shim.c lays definitions, arrays of slots and C functions in memory; what such a function returns and which exception it leaves is part of the case. The interpreter can be told that it is not the main one,
that it has its own GIL, that extensions need the support of subinterpreters, and that sys.modules is missing. After each call the new module, the module M and the heads of the definitions are read."""

import gc
import importlib.util
import os
import subprocess
import sys
import sysconfig
import tempfile
import types
import warnings
import weakref
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_mnw_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_mnw_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_mnw_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
SYM = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", os.path.realpath(sys.executable)], check=True, capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
COUNT = {}
log = []
XS = [ValueError("a"), KeyError("b"), TypeError("c"), SystemError("d")]
NULL = object()
now = {}
warnings.showwarning = lambda m, c, *a, **k: log.append("%s: %s" % (c.__name__, m))
ns = {}
exec("lazy import json.tool as q", ns)
# In a list: the name of a global variable would load the module.
LAZY = [dict.__getitem__(ns, "q")]


class Sub(types.ModuleType):
    pass


class Str(str):
    pass


class Obj:
    def __setattr__(self, name, value):
        n = sum(l.startswith("set ") for l in log)
        log.append("set X %s %s" % (name, token(value)))
        e, after = now["case"]["xset"]
        if e is not None and n >= after:
            raise XS[e]


class Spec:
    @property
    def name(self):
        log.append("name")
        how = now["case"]["spec"]
        if how[0] == "raise":
            raise XS[int(how[1])]
        return now["N"]


class Bare:
    def __getattribute__(self, name):
        if name == "name":
            log.append("name")
            raise AttributeError("'Spec' object has no attribute 'name'")
        return object.__getattribute__(self, name)


def token(o):
    if o is NULL:
        return "NULL"
    if o is None:
        return "None"
    # There is one empty str, so it is shown by its text.
    if o is now.get("N") and (type(o) is not str or o):
        return "N"
    if o is now.get("M"):
        return "M"
    if o is now.get("X"):
        return "X"
    if o is now.get("S"):
        return "S"
    if o is now.get("d"):
        return "d:M"
    if type(o) is str:
        return "s:" + o
    if type(o) is types.BuiltinFunctionType:
        return "F(%s,%s,%s)" % (o.__name__, token(o.__self__), token(o.__module__))
    if isinstance(o, types.ModuleType):
        return "m"
    return repr(o)


def behave(kind, k, a, b, c):
    case = now["case"]
    if kind == "create":
        log.append("create %d %s %s" % (k, token(a), b))
        v, e = case["creates"][k]
        return {"NULL": NULL, "M": now["M"], "X": now["X"], "None": None}[v], None if e is None else XS[e]
    if kind == "visit":
        log.append("visit " + token(a))
        return int(case["numbers"][4]), None
    if kind == "traverse" and now.get("collect"):
        return 0, None
    if kind == "traverse":
        log.append("traverse %d %s" % (k, token(a)))
        return int(case["numbers"][k]), None
    if now["M"] is not None:
        # A new module that is given up
        return 0, None
    log.append("free %d M %s %d" % (k, str(now["gc"](a)).lower(), now["ref"] is not None and now["ref"]() is not None))
    return 0, None


shim.setup(SYM["PyModule_New"], behave, NULL)
now["gc"] = gc.is_tracked
# A collection in the middle of a case would call the functions of its modules.
gc.disable()


class Err:
    def write(self, t):
        if t.strip():
            log.append(t.rstrip("\n"))

    def flush(self):
        pass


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


def dump(m, names):
    d, st, size, t, c, f, x, tok, isdef, name, watch, tracked = shim.dump(m)
    return "[%s] %s %d %d %d %d %d %d %d %s %d %d" % (", ".join("%s=%s" % (k, token(v).replace(",m,", "," + names + ",")) for k, v in d.items()), "NULL" if st is None else list(st), size, t, c, f, x, tok, isdef, token(name), watch, tracked)


def run_python(case):
    for x in XS:
        x.__cause__ = x.__context__ = x.__traceback__ = None
    how = case["spec"]
    m = types.ModuleType("M0")
    now.update(case=case, N=None, M=m, X=Obj(), S=Bare() if how[0] == "missing" else Spec(), ref=None, d=m.__dict__)
    now["N"] = {"str": lambda: "".join(list(how[1])), "sub": lambda: Str(how[1]), "sur": lambda: how[1] + "\udc80", "int": lambda: 5, "none": lambda: NULL, "raise": lambda: NULL, "missing": lambda: NULL}[how[0]]()
    if how[0] == "none":
        now["N"] = b"n"
    st, size, t, c, f, e, tok, isdef, name, weak = case["M"]
    shim.fill(m, None if st is None else bytes(st), int(size), t, c, f, e, tok, isdef, NULL if name is None else name[2:])
    first = shim.lay(tuple(tuple(int(x) for x in d) for d in case["defs"]), tuple((0, tuple((i, fl, int(v)) for i, fl, v in a)) for a in case["arrays"]))
    names = 0
    out = []
    for o in case["ops"]:
        log.clear()
        op, p, v = o["op"], o["p"], int(o["v"])
        warnings.simplefilter("error" if o["strict"] else "always")
        ctx = o["ctx"]
        if op in ("def", "array", "create2", "init", "new"):
            obj = (types.ModuleType if v == 0 else Sub) if op == "new" else now["S"]
            (r, e), ctx = shim.call(op, p, obj, v, tuple(case["world"]), ctx, SYM["_PyImport_SwapPackageContext"])
            # The number of modules made is counted by the model as well, so a name in the answer is enough.
            if e is not None:
                r = ("" if r is NULL else "BOTH ") + raised(e)
            elif op == "init":
                r = str(r)
            elif isinstance(r, types.ModuleType) and r is not m:
                r = "new %s %s" % (type(r).__name__, dump(r, "m"))
            else:
                r = token(r)
            key = "%s: %s" % (op, "raises " + " ".join(w for w in exc(e).split() if w.isalpha())[:50] if e is not None else "gives")
            COUNT[key] = COUNT.get(key, 0) + 1
            e = None
        elif op == "traverse":
            r = str(shim.traverse(m))
        elif op == "watch":
            a, b = {"a": 1}, {"b": 1}
            assert p != 1 or type(LAZY[0]).__name__ == "lazy_import", LAZY
            r = "%d %d %d" % shim.watch(SYM["module_dict_watcher"], v, a, "a", NULL if p == 0 else LAZY[0] if p == 1 else 7, b)
        elif op == "initwatcher":
            n, l, same = shim.initwatcher(SYM["_PyModule_InitModuleDictWatcher"], SYM["module_dict_watcher"])
            assert same, "the watcher of this interpreter"
            r = "%d [%s]" % (n, ", ".join(str(x).lower() for x in l))
        else:
            now["ref"] = weakref.ref(m, lambda r: log.append("weakref")) if weak else None
            # Functions of M in its own dict would keep it.
            for k in [k for k, x in vars(m).items() if type(x) is types.BuiltinFunctionType]:
                del vars(m)[k]
            l = [m]
            now["M"] = m = None
            old, sys.stderr = sys.stderr, Err()
            try:
                r = str(shim.drop(l, v) - 1)
            finally:
                sys.stderr = old
            out.append("%s | [%s]" % (r, ", ".join(log)))
            break
        heads = []
        for k in range(len(case["defs"])):
            i, last, refs, typed = shim.head(5000 + k)
            heads.append("%d %d %d" % (i - first if typed else i, refs, typed))
        out.append("%s | [%s] | %s | [%s] %d %d" % (r, ", ".join(log), dump(m, "m"), ", ".join(heads), last - first, ctx))
    now.update(M=None, ref=None)
    now["cases"] = now.get("cases", 0) + 1
    if now["cases"] % 1000 == 0:
        now["collect"] = True
        gc.collect()
        now["collect"] = False
    return {"ok": out}


PLAIN = {84: (1000, 4), 85: (1100, 4), 104: (1200, 4), 105: (1300, 4), 106: (1400, 4), 100: (2000, 6), 101: (2000, 6), 103: (3000, 4), 109: (4000, 2)}


def slot(rng, i, clean, d):
    base = {1: 84, 2: 85, 3: 86, 4: 87}.get(i, i)
    if base in PLAIN:
        a, n = PLAIN[base]
        v = a + rng.randrange(n)
    elif base in (86, 87):
        v = rng.choice([0, 1, 1, 2, 2, 3, 2**32, 2**64 - 1])
    elif base == 102:
        v = rng.choice([0, 0, 3, 8] if clean else [0, 3, 2**62, 2**63, 2**64 - 1])
    elif base == 110:
        v = rng.choice([1, 77, 5000, 5001])
    else:
        v = 1
    if d is not None and base in (100, 101, 102, 103, 104, 105, 106, 110) and rng.random() < (1 if clean else 0.6):
        # As a definition has to have it
        v = {100: d[0], 101: d[1], 102: int(d[2]) % 2**64, 103: d[3], 104: d[5], 105: d[6], 106: d[7], 110: d[9]}[base]
    if not clean and rng.random() < 0.08:
        v = 0
    f = rng.choice([2, 6]) if clean or rng.random() < 0.8 else rng.choice([0, 1, 4])
    return [i, f, str(v)]


def gen_case(rng):
    clean = rng.random() < 0.65
    nd = rng.choice([1, 2, 3])
    ops = []
    defs = []
    for k in range(nd):
        d = [2000 + rng.choice([0, 0, 1, 3, 4, 5] + ([] if clean else [2])), rng.choice([0, 2000, 2001, 2003, 2005] + ([] if clean else [2002])), rng.choice([-1, 0, 0, 3, 8] if clean else [-1, -(2**63), 0, 3, 2**62]),
             rng.choice([0, 3000, 3001, 3002] + ([] if clean else [3003])), 0, rng.choice([0, 0, 1200]), rng.choice([0, 0, 1301]), rng.choice([0, 0, 1402]), rng.choice([0, 0, 0, 4]), 5000 + k, rng.choice([3221225472, 3221225472, 7, 2**31 - 1, 2**31])]
        defs.append(d)
    arrays = []
    na = rng.choice([1, 2, 3])
    MOD = [84, 85, 86, 87, 100, 101, 102, 103, 104, 105, 106, 110]
    for k in range(na):
        ids = rng.sample(MOD, rng.choice([0, 1, 2, 3, 5, 8]))
        if rng.random() < 0.9:
            ids.insert(rng.randrange(len(ids) + 1), 109)
        if not clean and rng.random() < 0.4:
            ids.insert(rng.randrange(len(ids) + 1), rng.choice(MOD + [85, 85, 109, 1, 2, 3, 4, 5, 200, 0]))
        d = None
        if rng.random() < 0.6:
            d = rng.choice(defs)
            if d[4] == 0:
                d[4] = 7000 + k
                if clean and int(d[2]) < 0:
                    d[2] = 0
            else:
                d = None
        if clean and d is None and 102 in ids and rng.random() < 0.3:
            ids.remove(102)
        a = [slot(rng, i, clean, d) for i in ids]
        if clean:
            a = [x for x in a if x[2] != "0" or x[0] in (86, 87, 102)]
        if k + 1 < na and rng.random() < 0.15:
            t = rng.randrange(k + 1, na)
            a.insert(rng.randrange(len(a) + 1), rng.choice([[92, 2, str(6000 + t)], [94, 2, str(7000 + t)]]))
        arrays.append(a)
    defs = [[d[0], d[1], str(d[2])] + d[3:9] + d[10:] for d in defs]
    for _ in range(rng.choice([1, 2, 3])):
        op = rng.choice(["def", "def", "def", "def", "array", "array", "array", "array", "create2", "create2", "init", "new", "traverse", "watch", "initwatcher"])
        p = 0
        v = rng.choice([1013, 1013, 1013, 3, 3, 0, 1012, -1, 2**31 - 1])
        if op == "def":
            p = rng.choice([5000 + k for k in range(nd) if defs[k][4]] or [5000])
        elif op == "create2":
            p = rng.choice([5000 + k for k in range(nd) if not defs[k][4]] or [5000])
        elif op == "init":
            p = 5000 + rng.randrange(nd)
        elif op == "array":
            p = 0 if rng.random() < 0.03 else 6000 + rng.randrange(na)
        elif op == "new":
            v = rng.choice([0, 1])
        elif op == "watch":
            p, v = rng.choice([0, 1, 1, 2]), rng.choice([0, 1, 1, 1, 2, 3, 4, 5])
        ops.append({"op": op, "p": p, "v": str(v), "strict": rng.random() < 0.2, "ctx": rng.choice([0, 0, 2003, 2000]) if op == "create2" else 0})
    if rng.random() < 0.15:
        ops.append({"op": "drop", "p": 0, "v": str(rng.choice([0, 0, 1, 2])), "strict": False, "ctx": 0})
    M = [rng.choice([None, None, [], [1, 2]]), str(rng.choice([-1, 0, 2, 2])), rng.choice([0, 1200, 1201]), rng.choice([0, 1300]), rng.choice([0, 1400, 1401]), rng.choice([0, 1100]), rng.choice([0, 5000, 77]), rng.random() < 0.4, rng.choice([None, "s:M0", "s:\u00e9"]), rng.randrange(2)]
    if M[0] is not None:
        M[1] = str(len(M[0]) or rng.choice([0, -1]))
    q = rng.random()
    spec = ["str", rng.choice(["mod", "a.b", "\u00e9\u20ac", "x\x00y", "", "100%s", "z" * 120])] if q < 0.85 or clean else rng.choice([["sub", "sub"], ["sur", "ab"], ["int"], ["none"], ["raise", str(rng.randrange(4))], ["missing"]])
    if clean and q > 0.95:
        spec = ["sub", "sub"]
    return {"mod": "corelibs", "fn": "mnw.run", "defs": defs, "arrays": arrays,
            "creates": [[rng.choice(["M", "M", "X", "X", "None"] + ([] if clean else ["NULL"])), rng.randrange(4) if not clean and rng.random() < 0.3 else None] for _ in range(4)],
            "numbers": [str(rng.choice([0, 0, 1, -1, 7])) for _ in range(5)], "spec": spec, "xset": [None if clean or rng.random() < 0.5 else rng.randrange(4), rng.randrange(3)],
            "world": [rng.random() < 0.7, rng.random() < 0.5, rng.random() < 0.5, clean or rng.random() < 0.95], "M": M, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print(dict(sorted(COUNT.items())))
