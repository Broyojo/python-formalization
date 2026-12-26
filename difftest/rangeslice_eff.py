"""Slices with scripted parts (fn "sliceeff" of rangeslice_diff.py), against lean/PyLean/RangeSlice/SliceEffTape.lean.

Every __index__, comparison, __bool__, __hash__ and warning writes a line to LOG and takes its outcome from TAPE: an int,
an int of a subclass, a bool, a str or an exception. PySlice_GetIndices is called through a small extension compiled into
a temporary directory, because its return value is not visible when it leaves an exception.
"""

import atexit
import importlib.machinery
import importlib.util
import os
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import warnings

M = sys.maxsize
LOG, TAPE = [], []


class IntSub(int):
    pass


class Err(Exception):
    pass


EXCS = {"ValueError": ValueError, "TypeError": TypeError, "Err": Err, "KeyError": KeyError,
        "RecursionError": RecursionError, "StopIteration": StopIteration}


def call(line):
    LOG.append(line)
    k, v = TAPE.pop(0) if TAPE else ("v", 1)
    if k in EXCS:
        raise EXCS[k](v)
    return {"v": lambda: v, "s": lambda: IntSub(v), "b": lambda: v, "o": lambda: "x"}[k]()


class Res:
    def __init__(self, k):
        self.k = k

    def __bool__(self):
        r = call(f"bool {self.k}")
        return r if type(r) is bool else (r != 0 if type(r) is int else True)


def cmp_method(name):
    def method(self, other):
        r = call(f"{name} {self.ref} {getattr(other, 'ref', '-')}")
        return r if type(r) is bool else Res(abs(r) if isinstance(r, int) else 0)
    return method


def body(ns):
    def __init__(self, ref):
        self.ref = ref

    def __hash__(self):
        r = call(f"hash {self.ref}")
        return 7 if r == "x" else r

    ns.update(__init__=__init__, __hash__=__hash__,
              **{f"__{n}__": cmp_method(n) for n in ("lt", "le", "eq", "ne", "gt", "ge")})


# Two unrelated classes: with a subclass on the right, its reflected comparison would come first.
class Plain:
    body(vars())


class Obj:
    body(vars())

    def __index__(self):
        return call(f"index {self.ref}")


for _cls in (IntSub, Plain, Obj):
    _cls.__module__ = "__main__"  # %T prints the bare name then


def edge(rng):
    b = rng.choice([0, 1, 2, 31, 61, 62, 63, 63, 63, 64, 100])
    v = rng.choice([0, 1, 2, 3, 2 ** b, 2 ** b - 1, 2 ** b + 1, M, M + 1, rng.randrange(20)])
    return v if rng.random() < 0.5 else -v


def outcome(rng):
    u = rng.random()
    if u < 0.4:
        return ["v", rng.choice([0, 1, -1, 2, -3, 5, edge(rng)])]
    if u < 0.55:
        return ["s", rng.choice([0, 1, -2, edge(rng)])]
    if u < 0.75:
        return ["b", rng.random() < 0.6]
    if u < 0.8:
        return ["o", 0]
    return [rng.choice(["ValueError", "TypeError", "Err", "StopIteration"]), f"m{rng.randrange(9)}"]


def near(rng, n):
    return rng.choice([n, -n, 0]) + rng.randint(-3, 3)


def gen(rng):
    op = rng.choice(["indices", "indices", "hash", "rich", "rich", "rich", "getindices"])
    n = rng.choice([0, 1, 2, 5, 10, 100, M, M - 1, 2 ** 70, abs(edge(rng))])
    if op == "getindices":
        n = min(n, M)
    kinds = []
    for _ in range(rng.choice([3, 4, 5])):
        u = rng.random()
        if u < 0.4:
            kinds.append(["int", rng.choice([near(rng, n), edge(rng), rng.randint(-3, 3)])])
        elif u < 0.6:
            kinds.append(["sub", rng.choice([near(rng, n), edge(rng), 0])])
        elif u < 0.93:
            kinds.append(["obj"])
        else:
            kinds.append(["plain"])

    def ref():  # 0 is None, i the i-th object
        return 0 if rng.random() < 0.15 else rng.randint(1, len(kinds))
    c = {"fn": "sliceeff", "op": op, "kinds": kinds, "s": [ref(), ref(), ref()], "werr": rng.random() < 0.2,
         "tape": [outcome(rng) for _ in range(rng.randrange(9))]}
    if op == "indices":
        # Sometimes an exact length, so that the parts decide.
        if rng.random() < 0.6:
            kinds.append(["int", rng.choice([n, n, n, -1])])
            c["len"] = len(kinds)
        else:
            c["len"] = ref()
    elif op == "getindices":
        c["n"] = n
    elif op == "rich":
        c["cmp"] = rng.choice(["lt", "le", "eq", "ne", "gt", "ge"])
        c["how"] = rng.choice(["same", "other"] + ["slice"] * 8)
        c["w"] = ref()
        # Equal prefixes, so that the later parts are reached.
        t, share = [], rng.random() < 0.7
        for r in c["s"]:
            share = share and rng.random() < 0.7
            t.append(r if share else ref())
        c["t"] = t
        if rng.random() < 0.5:
            for i, o in enumerate(c["tape"]):
                if i % 2 == 0 and rng.random() < 0.5:
                    c["tape"][i] = ["b", True]
    return c


SRC = r"""
#include <Python.h>
static PyObject *
getindices(PyObject *self, PyObject *args)
{
    PyObject *slice;
    Py_ssize_t length, start = -77777777777, stop = -77777777777, step = -77777777777;
    if (!PyArg_ParseTuple(args, "On", &slice, &length)) return NULL;
    int ret = PySlice_GetIndices(slice, length, &start, &stop, &step);
    PyObject *exc = PyErr_GetRaisedException();
    if (exc == NULL) exc = Py_NewRef(Py_None);
    return Py_BuildValue("iNnnn", ret, exc, start, stop, step);
}
static PyMethodDef methods[] = {{"getindices", getindices, METH_VARARGS, NULL}, {NULL}};
static struct PyModuleDef mod = {PyModuleDef_HEAD_INIT, "_pf_getindices", NULL, -1, methods};
PyMODINIT_FUNC PyInit__pf_getindices(void) { return PyModule_Create(&mod); }
"""
_ext = None


def ext():
    global _ext
    if _ext is None:
        d = tempfile.mkdtemp()
        atexit.register(shutil.rmtree, d, True)
        src = os.path.join(d, "gi.c")
        out = os.path.join(d, "_pf_getindices" + importlib.machinery.EXTENSION_SUFFIXES[0])
        with open(src, "w") as f:
            f.write(SRC)
        cc = (sysconfig.get_config_var("CC") or "cc").split()
        incs = {sysconfig.get_paths()["include"], os.path.dirname(sysconfig.get_config_h_filename())}
        link = ["-bundle", "-undefined", "dynamic_lookup"] if sys.platform == "darwin" else ["-shared", "-fPIC"]
        subprocess.run(cc + [f"-I{i}" for i in incs] + link + [src, "-o", out], check=True)
        spec = importlib.util.spec_from_file_location("_pf_getindices", out)
        _ext = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_ext)
    return _ext


def make(kind, ref):
    k = kind[0]
    if k == "int":
        return kind[1]
    return IntSub(kind[1]) if k == "sub" else (Obj if k == "obj" else Plain)(ref)


def enc(r):
    if r is NotImplemented:
        return "NotImplemented"
    return ["res", r.k] if type(r) is Res else (list(r) if type(r) is tuple else r)


def run(c):
    objs = [None] + [make(k, i + 1) for i, k in enumerate(c["kinds"])]
    LOG.clear()
    TAPE[:] = [tuple(x) for x in c["tape"]]
    s = slice(*(objs[r] for r in c["s"]))
    op = c["op"]
    if op == "getindices":
        ret, exc, *out = ext().getindices(s, c["n"])
        return {"ok": [ret, None if exc is None else [type(exc).__name__, str(exc)]]
                + [None if x == -77777777777 else x for x in out]}
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["werr"] else "always")
        if not c["werr"]:
            warnings.showwarning = lambda message, *a, **k: call(f"warn {message}")
        try:
            if op == "indices":
                r = s.indices(objs[c["len"]])
            elif op == "hash":
                r = hash(s)
            else:
                w = s if c["how"] == "same" else (objs[c["w"]] if c["how"] == "other"
                                                  else slice(*(objs[r] for r in c["t"])))
                m = getattr(slice, f"__{c['cmp']}__")
                r = m(s, w)
            res = {"ok": enc(r)}
        except Exception as e:
            res = {"exc": type(e).__name__, "msg": str(e.args[0]) if e.args else ""}
    return {"ok": [res, list(LOG)]}

