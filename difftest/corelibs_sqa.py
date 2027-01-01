"""Short functions of the module sys, Python/sysmodule.c: lean/PyLean/CoreLibs/Sqa against the C functions.

corelibs_sqa_shim.c has the source with stand-ins for what the functions call; the test notes each call with its arguments and the exception that is set, and tells the answer, or that the call fails. The cases that are real call the functions as sys has them, and compare the answer and the exception."""

import ctypes
import os
import sys
import tempfile
import warnings

import common
from corelibs_cln import build

shim = build("corelibs_sqa_shim")
NULL = shim.NULL
FNS = ["allocatedBlocks", "internedSize", "debugStats", "clearTypeCache", "clearCaches", "isFinalizing", "cpuCount", "baserepl", "gilEnabled", "dumpTracelets", "jitAvailable", "jitEnabled", "jitActive", "setFilter", "getFilter", "setLazy", "getLazy", "hashInfo"]
# The functions that a tested one calls, and that can fail
CALLS = {"clearTypeCache": ["warn"], "dumpTracelets": ["fopen", "dump"], "setFilter": ["setfilter"], "setLazy": ["setmode"], "getLazy": ["str"], "hashInfo": ["newseq", "long", "ssize", "str"], "baserepl": ["runfile"]}
NUMBERS = {"blocks", "immortal", "interned", "mallocstats", "fputc", "typestats", "warn", "cleartypes", "runfile", "dump", "fclose", "setfilter", "setmode", "getmode", "setitem"}
COUNT = {}
RESULT = {}
LOG = []
KEEP = []
NOW = {}


class Obj:
    def __init__(self, text):
        self.text = text


class Str(str):
    pass


class E(Exception):
    pass


def label(o):
    if o is NULL:
        return "NULL"
    if isinstance(o, Obj):
        return o.text
    if isinstance(o, bytes):
        return o.decode()
    if isinstance(o, type):
        return o.__name__
    if isinstance(o, BaseException):
        return "%s: %s" % (type(o).__name__, o)
    if isinstance(o, tuple):
        return "[" + "|".join(map(label, o)) + "]"
    return str(o)


def told(name, args, pending):
    """A call of a stand-in: its answer, and the exception that it sets, or None"""
    text = "%s(%s)" % (name, ", ".join(map(label, args)))
    n = NOW["seen"].get(name, 0)
    NOW["seen"][name] = n + 1
    LOG.append(text + ("" if pending is None else " with " + label(pending)))
    fail = NOW["fail"]
    number = name in NOW["numbers"]
    if fail and fail[0] == name and fail[1] == n:
        return NOW["answers"].get(name + "!", NOW["nums"].get(name + "!", -1) if number else NULL), fail[2]
    if name in NOW["answers"]:
        return NOW["answers"][name], None
    if number:
        return NOW["nums"].get(name, 0), None
    o = Obj(text)
    KEEP.append(o)
    return o, None


def told_now(fail, nums, answers, numbers):
    LOG.clear()
    KEEP.clear()
    NOW.update(seen={}, fail=fail, nums=nums, answers=answers, numbers=numbers)


def count(fn, res):
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += res[0] != "NULL" and res[1] == "-"


MODES = ["normal", "all", "normal", "all", Str("all"), Str("normal"), "ALL", "Normal", "", "normal ", "al", "alle", "normal\0", "ä", "\U0001f40d", "none", None, 5, b"all", True, ["all"], 2.5]
FUNCS = [None, None, len, lambda *a: True, int, Obj("callable?"), 5, "text", 0, False]


def gen_case(rng):
    i = rng.randrange(len(FNS) + 6)
    i = i if i < len(FNS) else rng.choice([13, 14, 15, 15, 16, 17])
    fn = FNS[i]
    pending = E("p") if rng.random() < 0.1 else None
    fail = None
    if fn in CALLS and rng.random() < 0.3:
        name = rng.choice(CALLS[fn])
        fail = (name, rng.randrange(7) if name == "long" else 0, rng.choice([MemoryError("m"), ValueError("v"), E("e"), KeyboardInterrupt("k")]))
    big = rng.choice([0, 1, 7, 2**31, 2**62, rng.randrange(10**6)])
    nums = {"blocks": big, "immortal": rng.randrange(5), "interned": big, "mallocstats": rng.choice([0, 1, 1, 2, -1]), "getmode": rng.choice([0, 0, 0, 1, 1, 1, 2, 7]), "setmode!": rng.choice([-1, 1]), "warn": 0, "fputc": 10, "fclose": rng.choice([0, -1]), "cleartypes": rng.randrange(3), "dump": 0, "dump!": rng.choice([-1, 1])}
    mode = rng.choice(MODES)
    o = mode if fn == "setLazy" else rng.choice(FUNCS)
    c = {"mod": "corelibs", "fn": "sqa." + fn, "fail": fail and [fail[0], fail[1], label(fail[2])], "nums": list(map(list, nums.items())), "pending": pending and label(pending), "number": rng.choice([0, 0, 1, 1, 2, -1]), "object": label(o), "text": o if isinstance(o, str) else None, "none": rng.random() < 0.4, "tier2": False, "nogil": False, "pymalloc": True,
         "finalizing": rng.random() < 0.5, "cpu": rng.choice([-1, 1, 4, 2**31 - 1, 0]), "jit": rng.random() < 0.5, "executor": rng.random() < 0.5, "hash": rng.choice(["siphash13", "fnv", "siphash24", ""]), "hashbits": rng.choice([64, 32]), "seedbits": rng.choice([128, 64]), "real": False}
    if rng.random() < 0.25:
        r = dict(c)
        res = real(rng, fn, r, o)
        if res:
            c = r
            count(fn + "*", res)
            RESULT[id(c)] = {"ok": res}
            return c
    answers = {"funcdef": (c["hash"].encode(), c["hashbits"], c["seedbits"])}
    if c["none"]:
        answers["getfilter"] = NULL
    told_now(fail, nums, answers, NUMBERS)
    r, out, e = shim.quick(i, pending, c["number"], o, (c["finalizing"], c["cpu"], c["jit"], c["executor"]), told)
    notes = [x for x in LOG if not x.startswith("funcdef()")]
    res = [str(r) if fn in ("allocatedBlocks", "internedSize", "cpuCount", "gilEnabled", "jitAvailable", "jitEnabled", "jitActive") else label(out), "-" if e is None else label(e)] + notes
    count(fn, res)
    RESULT[id(c)] = {"ok": res}
    return c


def real(rng, fn, c, o):
    """The function of sys itself; the case gets what the functions of other files answer, known by their documentation"""
    c.update(real=True, fail=None, pending=None, finalizing=False, jit=False, executor=False)
    nums = dict(c["nums"])

    def call(f, *a, **k):
        try:
            return f(*a, **k), None
        except BaseException as e:
            return NULL, e

    def refuse(name, e):
        c["fail"] = [name, 0, e]

    if fn == "setFilter":
        old = sys.get_lazy_imports_filter()
        if o is not None and not callable(o):
            refuse("setfilter", "ValueError: filter provided but is not callable")
        r, e = call(sys.set_lazy_imports_filter, o)
        assert sys.get_lazy_imports_filter() is (old if e else o)
        sys.set_lazy_imports_filter(None)
    elif fn == "getFilter":
        f = None if c["none"] else len
        sys.set_lazy_imports_filter(f)
        r, e = call(sys.get_lazy_imports_filter)
        sys.set_lazy_imports_filter(None)
        if not c["none"]:
            r = Obj("getfilter()") if r is len else r
    elif fn == "setLazy":
        r, e = call(sys.set_lazy_imports, o)
        if e is None:
            assert sys.get_lazy_imports() == o
        sys.set_lazy_imports("normal")
    elif fn == "getLazy":
        ctypes.pythonapi.PyImport_SetLazyImportsMode(nums["getmode"])
        r, e = call(sys.get_lazy_imports)
        sys.set_lazy_imports("normal")
        if e is None:
            assert type(r) is str
            r = "str(%s)" % r
    elif fn == "clearTypeCache":
        how = rng.choice(["error", "ignore"])
        text = "sys._clear_type_cache() is deprecated and scheduled for removal in a future version. Use sys._clear_internal_caches() instead."
        if how == "error":
            refuse("warn", "DeprecationWarning: " + text)
        with warnings.catch_warnings():
            warnings.simplefilter(how)
            r, e = call(sys._clear_type_cache)
    elif fn == "clearCaches":
        r, e = call(sys._clear_internal_caches)
    elif fn == "isFinalizing":
        r, e = call(sys.is_finalizing)
    elif fn == "gilEnabled":
        r, e = call(sys._is_gil_enabled)
        assert type(r) is bool
        r = int(r)
    elif fn in ("jitAvailable", "jitEnabled", "jitActive"):
        r, e = call(getattr(sys._jit, {"jitAvailable": "is_available", "jitEnabled": "is_enabled", "jitActive": "is_active"}[fn]))
        assert type(r) is bool
        r = int(r)
    elif fn == "internedSize":
        k = rng.choice([{}, {"_only_immortal": False}, {"_only_immortal": True}])
        r, e = call(sys.getunicodeinternedsize, **k)
        a, b = sys.getunicodeinternedsize(), sys.getunicodeinternedsize(_only_immortal=True)
        assert r == (b if k.get("_only_immortal") else a) and b < a
        c["nums"] = [["interned", a], ["immortal", b]]
        c["number"] = int(bool(k.get("_only_immortal")))
    elif fn == "dumpTracelets":
        if rng.random() < 0.9:
            return None
        with tempfile.TemporaryDirectory() as tmp:
            p = os.path.join(tmp, rng.choice(["a", "b/c"]))
            r, e = call(sys._dump_tracelets, p)
            if p.endswith("a"):
                assert os.path.getsize(p) == 0
                refuse("dump", "NotImplementedError: No JIT available")
            else:
                refuse("fopen", "FileNotFoundError: [Errno 2] No such file or directory: %r" % p)
    elif fn == "hashInfo":
        # The fields of the real one are what the stand-ins were asked for.
        c.update(hash=sys.hash_info.algorithm, hashbits=64, seedbits=128, real=False)
        told_now(None, nums, {"funcdef": (c["hash"].encode(), 64, 128)}, NUMBERS)
        r, out, e = shim.quick(17, None, 0, None, (False, 0, False, False), told)
        items = [x.split(", ", 2)[2][:-1] for x in LOG if x.startswith("setitem")]
        assert items == [("str(%s)" if isinstance(v, str) else "ssize(%d)" if k == 1 else "long(%d)") % v for k, v in enumerate(sys.hash_info)], items
        return [label(out), "-"] + [x for x in LOG if x != "funcdef()"]
    else:
        return None
    return [label(r), "-" if e is None else label(e)]


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases that give a value and no exception; those with * call the function as sys has it
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
