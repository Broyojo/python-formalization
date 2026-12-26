"""Differential test of func_dealloc and cm_descr_get (`Objects/funcobject.c`, `TypeObj/FuncObj.lean`) and of PyCell_New and cell_new
(`Objects/cellobject.c`, `Bytecode/CellObj.lean`).

The objects that a function owns log their death, the weak reference callbacks and the watchers of PyFunction_AddWatcher log their
call; a callback may raise or let an object go, a watcher may set `__module__` or keep the function (it never raises here). The slot of classmethod is called by address, so `obj`
and `type` can be NULL. _testcapi.set_nomemory gives the MemoryErrors.
"""

import ctypes
import gc
import sys
import types
import weakref
from pathlib import Path

import _testcapi

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402
from typeobj_descr_diff import DGET, LOG, P, PO, VP, INT, result, slot  # noqa: E402

CM = types.CellType
PLAIN = ["globals", "builtins", "module", "defaults", "kwdefaults", "doc", "dict", "closure", "annotations", "annotate", "typeparams", "code"]
OBJ = ["o0", "o1", "o2", "o3"]


class Fin:
    def __init__(self, name):
        self.name = name

    def __del__(self):
        LOG.append(f"del:{self.name}")

    def __call__(self, fmt):
        return self.gives


class Name(str):
    def __del__(self):
        LOG.append(f"del:{self}")


def gen_dealloc(rng):
    k = rng.choice([1, 2, 4])
    fields = {s: rng.choice(OBJ[:k]) for s in PLAIN if rng.random() < rng.choice([0.2, 0.6, 0.9])}
    fields |= {s: rng.choice(["n0", "n1"]) for s in ("name", "qualname") if rng.random() < 0.6}
    refs = [{"id": f"c{i}", "x": rng.random() < 0.3, "release": rng.sample(OBJ, rng.choice([0, 0, 1, 2]))} for i in range(rng.randint(0, 4))]
    if rng.random() < 0.5:
        refs.insert(0, None)
    c = {"mod": "typeobj", "fn": "fun_dealloc", "fields": fields, "refs": refs, "held": rng.sample(OBJ, rng.randint(0, 3))}
    if rng.random() < 0.3:
        c["watch"] = {"keep": rng.random() < 0.3, "x": False, "set": rng.random() < 0.4}
    return c


WATCH = ctypes.PYFUNCTYPE(INT, INT, VP, VP)
P.PyFunction_AddWatcher.argtypes = [WATCH]


def make(f, objs):
    """A function that owns these objects; nothing else is in the containers."""
    o = {k: objs[v] for k, v in f.items()}
    g = {"__builtins__": {"b": o.get("builtins")}, "g": o.get("globals")}
    code = (lambda x: lambda: x)(1).__code__
    fn = types.FunctionType(code.replace(co_consts=code.co_consts + (o.get("code"),)), g, "f", None, (CM(o.get("closure")),))
    del g["__builtins__"]
    fn.__module__ = o.get("module")
    fn.__defaults__ = (o.get("defaults"),)
    fn.__kwdefaults__ = {"k": o.get("kwdefaults")}
    fn.__doc__ = o.get("doc")
    fn.__dict__["a"] = o.get("dict")
    if "annotate" in o:
        a = o["annotate"]
        a.gives = {"a": o.get("annotations")}
        fn.__annotate__ = a
        fn.__annotations__
        a.gives = None
    else:
        fn.__annotations__ = {"a": o.get("annotations")}
    fn.__type_params__ = (o.get("typeparams"),)
    for k in ("name", "qualname"):
        if k in o:
            setattr(fn, f"__{k}__", o[k])
    return fn


def run_dealloc(c):
    objs = {o: Fin(o) for o in OBJ} | {n: Name(n) for n in ("n0", "n1")}
    fn = make(c["fields"], objs)
    held = {o: objs[o] for o in c["held"]}
    objs = None
    refs, kept, un = [], [], []

    def callback(r):
        def run(ref):
            LOG.append(f"cb:{r['id']}:{'false' if ref() is None else 'true'}")
            for o in r["release"]:
                held.pop(o, None)
            if r["x"]:
                raise ValueError(r["id"])
        return run
    # the newest reference comes first, after the one without a callback
    for r in reversed(c["refs"]):
        refs.append(weakref.ref(fn) if r is None else weakref.ref(fn, callback(r)))
    me, w = id(fn), c.get("watch")

    @WATCH
    def watcher(event, func, new):
        if event == 1 and func == me and not kept:
            f = ctypes.cast(func, PO).value
            LOG.append("watch")
            if w["set"]:
                f.__module__ = None
            if w["keep"]:
                kept.append(f)
            del f
        return 0
    wid = P.PyFunction_AddWatcher(watcher) if w else None
    hook, sys.unraisablehook = sys.unraisablehook, lambda u: un.append(f"{type(u.exc_value).__name__}:{u.exc_value}")
    LOG.clear()
    try:
        del fn
        out = {"log": list(LOG), "unraisable": list(un)}
    finally:
        sys.unraisablehook = hook
        if w:
            assert P.PyFunction_ClearWatcher(wid) == 0
    assert all((r() is None) == (not kept) for r in refs)
    for r in refs:  # no callback for a function that a watcher kept
        del r
    refs.clear()
    return out


# ---------------------------------------------------------------- classmethod.__get__

class A:
    pass


class B(A):
    __class__ = property(lambda self: LOG.append("class") or A)

    def __eq__(self, o):
        LOG.append("eq")
        return True


class SubCM(classmethod):
    pass


CALL = {"len": len, "five": 5, "None": None, "f": lambda cls: cls, "A": A}
OBJS = {"a": A(), "b": B(), "five": 5, "None": None, "A": A, "str": "x"}
GET = slot(classmethod, DGET, PO, VP, VP, VP)


def gen_cmget(rng):
    nomem = rng.random() < 0.1
    c = {"mod": "typeobj", "fn": "fun_cmget", "nomem": nomem, "callable": rng.choice(list(CALL)), "sub": rng.random() < 0.3, "again": rng.random() < 0.3}
    obj, typ = (None, "A") if nomem else (rng.choice([None, *OBJS]), rng.choice([None, *OBJS]))
    if obj is None and typ is None:
        return None
    return {**c, **({"obj": obj} if obj else {}), **({"type": typ} if typ else {})}


def run_cmget(c):
    LOG.clear()
    f = CALL[c["callable"]]
    cm = (SubCM if c["sub"] else classmethod)(print if c["again"] else f)
    if c["again"]:
        cm.__init__(f)
    if c["nomem"]:
        A.cm, b = cm, B()
        hold = [b.__eq__ for _ in range(100)]  # so that the free list of methods is empty
        try:
            _testcapi.set_nomemory(0, 0)
            try:
                getattr(A, "cm")
            finally:
                _testcapi.remove_mem_hooks()
        except MemoryError as e:
            return {"cls": "MemoryError", "msg": str(e)}
        finally:
            del A.cm, hold
        return "no error"
    p = lambda k: id(OBJS[c[k]]) if k in c else None
    m, m2 = (GET(id(cm), p("obj"), p("type")) for _ in range(2))
    assert type(m) is types.MethodType and m is not m2 and not LOG and m.__func__ is f and m2.__self__ is m.__self__
    if "type" in c:
        assert m.__self__ is OBJS[c["type"]]
        return [c["callable"], c["type"]]
    assert m.__self__ is type(OBJS[c["obj"]])
    return [c["callable"], "#" + c["obj"]]


# ---------------------------------------------------------------- cells

VALS = {"x": (1, 2), "y": tuple([1, 2]), "None": None, "": "", "c": CM(1)}


class Own:
    """Equal to everything."""
    def __eq__(self, o):
        return True


VALS |= {"o1": Own(), "o2": Own()}


def gen_cell(rng):
    ops, n = [], 0
    for _ in range(rng.randint(1, 8)):
        r = rng.random()
        if r < 0.55:
            args = [rng.choice(list(VALS)) for _ in range(rng.choice([0, 0, 1, 1, 1, 2, 3, 11]))]
            kw = rng.choice([None, None, None, 0, 0, 1, 2])
            bad = len(args) > 1 or bool(kw)
            ops.append({"op": "new", "args": args, "nomem": not bad and rng.random() < 0.15} | ({} if kw is None else {"kw": kw}))
            n += not bad and not ops[-1]["nomem"]
        elif r < 0.75:
            ops.append({"op": "capi", "nomem": False} | ({"obj": rng.choice(list(VALS))} if rng.random() < 0.6 else {}))
            n += 1
        elif n:
            ops.append({"op": "set", "nomem": False, "cell": rng.randrange(n)} | ({"obj": rng.choice(list(VALS))} if rng.random() < 0.6 else {}))
    return {"mod": "bytecode", "fn": "cell_new", "ops": ops}


P.PyCell_New.restype = PO
P.PyCell_New.argtypes = [VP]


def run_cell(c):
    cells = []

    def one(op):
        if op["op"] == "new":
            args, kw = tuple(VALS[a] for a in op["args"]), {f"k{i}": i for i in range(op.get("kw", 0))}
            if op["nomem"]:
                _testcapi.set_nomemory(0, 0)
            try:
                r = CM(*args, **kw) if "kw" in op else CM(*args)
            finally:
                _testcapi.remove_mem_hooks()
        else:
            r = P.PyCell_New(id(VALS[op["obj"]]) if "obj" in op else None)
        assert type(r) is CM and all(r is not x for x in cells)
        cells.append(r)
        return len(cells) - 1

    def step(op):
        if op["op"] == "set":
            if "obj" in op:
                cells[op["cell"]].cell_contents = VALS[op["obj"]]
            else:
                del cells[op["cell"]].cell_contents
            return None
        try:
            return {"ok": one(op)}
        except (TypeError, MemoryError) as e:
            return {"exc": type(e).__name__, "msg": str(e)}
    out = [step(op) for op in c["ops"]]

    def name(cell):
        try:
            v = cell.cell_contents
        except ValueError:
            return None
        return next(k for k, x in VALS.items() if x is v)
    return {"r": out, "cells": [name(x) for x in cells]}


GEN = {"fun_dealloc": (0.6, gen_dealloc, run_dealloc), "fun_cmget": (0.75, gen_cmget, run_cmget), "cell_new": (1, gen_cell, run_cell)}


def gen_case(rng):
    r = rng.random()
    return next(g for p, g, _ in GEN.values() if r < p)(rng)


if __name__ == "__main__":
    gc.disable()
    main(gen_case, lambda c: {"ok": GEN[c["fn"]][2](c)}, default_cases=20000)
