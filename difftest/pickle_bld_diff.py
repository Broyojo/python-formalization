"""Differential test: `_Unpickler.load_build`, `load_readonly_buffer`, `_Unpickler.__init__`,
`_load` and `_loads` of `pickle.py` over scripted objects vs. the Lean model
(`lean/PyLean/Pickle/UBuild.lean`, handler `UBuildDiff.lean`).

Usage: python3 difftest/pickle_bld_diff.py [--cases N] [--seed S]

Objects 1-12 are scripted: attribute lookups of `__setstate__`, `__dict__`, `items`, `readline`
and `read`, calls, `bool`, `setattr`, `__buffer__`/`__release_buffer__` and `iter` go to a
scripted callback that logs its arguments, may re-enter the unpickler on its first call
(`self.stack.pop()`, `self.stack = []`, `self.stack.append(O9)`, `sys.intern` rebound) and
returns an object or raises (AttributeError and a subclass, KeyError, RuntimeError). `__dict__`
answers a dict whose `__setitem__` is scripted; `items()` iterators yield scripted pairs (str
keys, object keys, 1- and 3-item entries); tuples 20 (2 items) and 21 (3 items) are real.
`memoryview` targets are bytes, bytearray, an int and scripted `__buffer__` objects; `_loads`
gets str, bytes, bytearray, an int and short streams; `buffers` is None, an int or a scripted
iterable. The result or exception, the call log, the stack and `proto` are compared.
"""

import io
import pickle
import re
import sys

import common


class MyAttr(AttributeError):
    pass


EXC = {"AttributeError": AttributeError, "MyAttr": MyAttr, "KeyError": KeyError,
       "RuntimeError": RuntimeError, "TypeError": TypeError}
NAMES = {"__setstate__": 1, "__dict__": 2, "items": 3, "readline": 4, "read": 5}


def enc(v):
    if isinstance(v, (O, It, DD, Fn)):
        return v.n
    if type(v) is str:
        return {"s": [ord(c) for c in v]}
    if v is None:
        return 0
    if isinstance(v, tuple):
        return 20 if len(v) == 2 else 21 if len(v) == 3 else 99
    if type(v) is memoryview:
        return {"mv": [bool(v.readonly), list(v.tobytes())]}
    if type(v) is bytes:
        return {"b": list(v)}
    if type(v) is bytearray:
        return {"ba": list(v)}
    if type(v) is int:
        return {"i": v}
    return 99


def callback(case, name, args):
    case["log"].append([name, [enc(a) for a in args]])
    sp = case["c"]["cbs"].get(name, {"pre": "none", "ret": 0})
    if sum(1 for e in case["log"] if e[0] == name) == 1:
        u = case["u"]
        pre = sp.get("pre", "none")
        if pre == "pop" and u.stack:
            u.stack.pop()
        elif pre == "newstack":
            u.stack = []
        elif pre == "push":
            u.stack.append(case["objs"][9])
        elif pre == "intern":
            u.proto = 7
            sys.intern = case["objs"][72]
    if sp.get("ret") is not None:
        return sp["ret"]
    e = sp["exc"]
    raise EXC[e[0]](e[1])


class O:
    def __init__(self, n, case):
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "case", case)

    def __getattribute__(self, name):
        if name in NAMES:
            case = object.__getattribute__(self, "case")
            n = object.__getattribute__(self, "n")
            return case["obj"](callback(case, "ga%d" % NAMES[name], [self]))
        return object.__getattribute__(self, name)

    def __call__(self, *a):
        return self.case["obj"](callback(self.case, "call", [self] + list(a)))

    def __bool__(self):
        return bool(callback(self.case, "bool", [self]))

    def __setattr__(self, k, v):
        callback(object.__getattribute__(self, "case"), "attr", [self, k, v])

    def __iter__(self):
        return self.case["obj"](callback(self.case, "iter", [self]))

    def __buffer__(self, flags):
        callback(self.case, "buf", [self])
        return memoryview(b"ab" if self.n == 11 else bytearray(b"ab"))

    def __release_buffer__(self, view):
        callback(self.case, "rel", [self])


class Fn(O):
    """Objects 70 and 72: the `sys.intern` replacements (scripted only while `load_build` runs;
    other code calling `sys.intern` meanwhile gets the real one)."""

    def __call__(self, *a):
        case = object.__getattribute__(self, "case")
        if not case.get("active"):
            return a[0]
        return O.__call__(self, *a)


class DD(dict):
    """Object 60: the scripted `__dict__`."""

    def __init__(self, n, case):
        self.n, self.case = n, case

    def __setitem__(self, k, v):
        callback(self.case, "set", [self, k, v])


class It:
    """Objects 30, 31: iterators over the case's pair lists."""

    def __init__(self, n, case):
        self.n, self.case, self.i = n, case, 0

    def __iter__(self):
        return self

    def __next__(self):
        callback(self.case, "next", [self])
        seq = self.case["c"]["pairs"][self.n - 30]
        if self.i >= len(seq):
            raise StopIteration
        self.i += 1
        return tuple(self.case["dec"](x) for x in seq[self.i - 1])


def run_python(c):
    case = {"c": c, "log": []}
    objs = {0: None}
    for n in range(1, 13):
        objs[n] = O(n, case)
    objs[70] = Fn(70, case)
    objs[72] = Fn(72, case)
    objs[60] = DD(60, case)
    objs[30] = It(30, case)
    objs[31] = It(31, case)

    def dec(x):
        if isinstance(x, dict):
            if "s" in x:
                return "".join(chr(ch) for ch in x["s"])
            if "b" in x:
                return bytes(x["b"])
            if "ba" in x:
                return bytearray(x["ba"])
            if "i" in x:
                return x["i"]
        if x == 20:
            return (objs[2], objs[3])
        if x == 21:
            return (objs[2], objs[3], objs[4])
        return objs[x]

    case["obj"] = lambda n: dec(n)
    case["objs"] = objs
    case["dec"] = dec
    saved_intern = sys.intern
    case["active"] = False
    op = c["op"]
    u = pickle._Unpickler(io.BytesIO(b""))
    case["u"] = u
    u.stack = [dec(x) for x in c["stack"]]
    u.proto = 0
    try:
        if op == "build":
            sys.intern = objs[70]
            case["active"] = True
            try:
                u.load_build()
            finally:
                case["active"] = False
                sys.intern = saved_intern
            r = None
        elif op == "rob":
            u.load_readonly_buffer()
            r = None
        elif op == "init":
            bufs = None if c["bufs"] is None else dec(c["bufs"])
            u2 = pickle._Unpickler(dec(c["file"]), fix_imports=dec(c["fix"]), encoding=dec(c["enc"]),
                                   errors=dec(c["errs"]), buffers=bufs)
            r = [None if u2._buffers is None else enc(u2._buffers), enc(u2._file_readline),
                 enc(u2._file_read), enc(u2.encoding), enc(u2.errors), enc(u2.fix_imports), u2.proto,
                 len(u2.memo)]
        else:
            bufs = None if c["bufs"] is None else dec(c["bufs"])
            r = enc(pickle._loads(dec(c["data"]), buffers=bufs))
        res = {"ok": r}
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": re.sub(r" at 0x[0-9a-f]+>", ">", str(e))}
    finally:
        sys.intern = saved_intern
    return {"ok": {"r": res, "log": list(case["log"]), "stack": [enc(v) for v in u.stack], "proto": u.proto}}


PRES = ["none", "none", "none", "pop", "newstack", "push", "intern"]
EXCS = [("AttributeError", "a"), ("MyAttr", "m"), ("KeyError", "k"), ("RuntimeError", "r")]


def cb(r, rets, pres):
    sp = {"pre": r.choice(pres)}
    if r.random() < 0.85:
        sp["ret"] = r.choice(rets)
    else:
        sp["ret"] = None
        sp["exc"] = list(r.choice(EXCS))
    return sp


def key(r):
    return r.choice([{"s": [97]}, {"s": [98, 99]}, 5, {"i": 3}, {"s": []}])


def gen_case(r):
    op = r.choice(["build", "build", "build", "rob", "init", "loads"])
    objs = list(range(1, 13))
    pres = PRES if op in ("build", "rob") else ["none", "none", "pop", "push"]
    cbs = {"ga1": cb(r, [10, 10, 0], pres), "ga2": cb(r, [60, 60, 5], pres), "ga3": cb(r, [10, 11, 60], pres),
           "ga4": cb(r, [10, 11], pres), "ga5": cb(r, [10, 11], pres), "call": cb(r, [30, 31, 0, 5], pres),
           "bool": cb(r, [0, 1, 1], pres), "attr": cb(r, [0], pres), "set": cb(r, [0], pres),
           "next": cb(r, [0], pres), "iter": cb(r, [30, 31], pres), "buf": cb(r, [0], pres),
           "rel": cb(r, [0], pres)}
    if op == "build" and r.random() < 0.6:
        cbs["ga1"]["ret"] = None
        cbs["ga1"]["exc"] = [r.choice(["AttributeError", "MyAttr", "MyAttr", "KeyError"]), "g"]
    n = r.choice([0, 1, 2, 2, 2, 2])
    stack = ([r.choice(objs)] + [r.choice(objs + [20, 20, 21, 0])])[:n]
    if op == "rob":
        stack = [r.choice([{"b": [97]}, {"ba": [97, 98]}, {"i": 5}, 11, 11]) for _ in range(r.choice([0, 1, 1, 2]))]
    pairs = [[[key(r), r.choice(objs)] if r.random() < 0.9 else
              r.choice([[key(r)], [key(r), 2, 3]]) for _ in range(r.randrange(4))] for _ in range(2)]
    data = r.choice([{"s": [120]}, {"b": [46]}, {"b": [67, 1, 97, 46]}, {"b": []}, {"ba": [67, 0, 46]},
                     {"i": 5}, {"b": [67, 2, 97]}, {"b": [40, 46]}, {"b": [66, 1, 0]}])
    return {"mod": "pickle", "fn": "bld", "op": op, "stack": stack, "cbs": cbs, "pairs": pairs,
            "file": r.choice([1, 2, 3]), "fix": r.choice([0, 4, {"i": 1}]), "enc": r.choice([{"s": [65]}, 5]),
            "errs": r.choice([{"s": [115]}, 6]), "bufs": r.choice([None, None, {"i": 5}, 7, 8]),
            "data": data}


if __name__ == "__main__":
    sys.unraisablehook = lambda u: None
    common.main(gen_case, run_python, default_cases=17000)
