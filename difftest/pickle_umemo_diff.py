"""Difftest of the memo of the C unpickler (Modules/_pickle.c): `lean/PyLean/Pickle/CW/UMemo.lean`.

Operations on three `_pickle.Unpickler` objects (a subclass `U`): LONG_BINPUT, MEMOIZE and LONG_BINGET run by `load()`,
`memo.copy()`, `memo.clear()`, `memo.__reduce__()`, assignments to `memo` (dicts, proxies of the same and of other
unpicklers, other types, a deletion), and `persistent_load` and other names through getattr, setattr and delattr.
After every operation the size of each memo (from `__sizeof__`) and the items of `memo.copy()` in their order are compared.

An index 0 that goes to a memo of size 0 is skipped by both sides (python/cpython#162334).
"""

import _pickle
import struct
import sys

import common


class File:
    def __init__(self):
        self.data = b""

    def read(self, n=-1):
        n = len(self.data) if n < 0 else n
        r, self.data = self.data[:n], self.data[n:]
        return r

    def readinto(self, b):
        r = self.read(len(b))
        b[: len(r)] = r
        return len(r)

    def readline(self):
        return self.read(self.data.find(b"\n") + 1 or -1)


class U(_pickle.Unpickler):
    pass


BASE = U(File()).__sizeof__() - 32 * struct.calcsize("P")


def size(u):
    return (u.__sizeof__() - BASE) // struct.calcsize("P")


def result(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def items(d):
    assert type(d) is dict
    return [[k, v] for k, v in d.items()]


def key(k):
    return {"str": "0", "none": None, "float": 1.0}[k] if type(k) is str else k


def run_python(case):
    fs = [File() for _ in range(3)]
    us = [U(f) for f in fs]
    out = []

    def load(i, data):
        fs[i].data = data
        try:
            return us[i].load()
        finally:
            fs[i].data = b""

    for op in case["ops"]:
        i, k = op["u"], op["op"]
        u = us[i]
        if k == "put":
            r = "skip" if size(u) == 0 and op["i"] == 0 else result(lambda: load(i, b"J" + struct.pack("<i", op["v"]) + b"r" + struct.pack("<I", op["i"]) + b"."))
        elif k == "memoize":
            r = "skip" if size(u) == 0 else result(lambda: load(i, b"J" + struct.pack("<i", op["v"]) + b"\x94."))
        elif k == "get":
            r = result(lambda: load(i, b"j" + struct.pack("<I", op["i"]) + b"."))
        elif k == "copy":
            r = result(lambda: items(u.memo.copy()))
        elif k == "clear":
            r = result(lambda: u.memo.clear())
        elif k == "reduce":

            def red():
                x = u.memo.__reduce__()
                assert type(x) is tuple and len(x) == 2 and type(x[1]) is tuple
                return [x[0].__name__, [items(d) for d in x[1]]]

            r = result(red)
        elif k == "set":
            v = op["v"]
            if v is None:
                r = result(lambda: delattr(u, "memo"))
            else:
                x = type(v, (), {})() if type(v) is str else us[v].memo if type(v) is int else {key(a): b for a, b in v}
                r = "skip" if type(v) is list and size(u) == 0 and any(type(a) is int and a == 0 for a, _ in v) else result(lambda: setattr(u, "memo", x))
        elif k == "getattr":

            def get():
                x = getattr(u, op["n"])
                return x if type(x) is int else 999999 if x == super(U, u).persistent_load else "?"

            r = result(get)
        else:
            r = result(lambda: delattr(u, op["n"]) if op["v"] is None else setattr(u, op["n"], op["v"]))
        out.append([r] + [[size(x), items(x.memo.copy())] for x in us])
    return {"ok": out}


def gen_case(r):
    ops = []
    near = [0, 1, 2, 3, 4, 5, 8]
    for _ in range(r.choice([3, 6, 10, 16, 25])):
        k = r.choice(["put"] * 8 + ["memoize"] * 4 + ["get"] * 7 + ["copy", "reduce", "clear", "getattr", "getattr", "setattr", "setattr"] + ["set"] * 5)
        op = {"op": k, "u": r.choice([0, 0, 0, 1, 2])}
        index = lambda: r.choice([r.choice(near), r.randrange(12), r.choice([30, 31, 32, 33, 34, 62, 63, 64, 65, 66, 127, 128]), r.randrange(80), r.choice([255, 256, 65535, 65536, 2**31, 2**32 - 1])])
        if k in ("put", "get"):
            op["i"] = index()
        if k in ("put", "memoize"):
            op["v"] = r.choice([0, 1, 255, 65536, r.randrange(1000)])
        if k == "set":
            d = {}
            for _ in range(r.choice([0, 1, 1, 2, 3, 5, 8, 33, 40])):
                d[index() if r.random() < 0.6 else len(d)] = r.randrange(1000)
            d = [[a, b] for a, b in d.items()]
            if d and r.random() < 0.25:
                d.insert(r.randrange(len(d) + 1), [r.choice([-1, -(2**63), -(2**63) - 1, 2**63, 2**63 - 1, 2**64, 10**5000, "str", "none", "float"]), 7])
                if any(a == 1 for a, _ in d):
                    d = [e for e in d if e[0] != "float"]
            op["v"] = r.choice([d, d, d, d, r.randrange(3), r.randrange(3), r.choice([None, "list", "A" * 250, "x" * 199 + "\xe9\xe9", "PicklerMemoProxy"])])
        if k in ("getattr", "setattr"):
            op["n"] = r.choice(["persistent_load"] * 3 + ["foo", "persistent_loa", "persistent_load_", "\xe9"])
        if k == "setattr":
            op["v"] = r.choice([None, r.randrange(1000), r.randrange(1000)])
        ops.append(op)
    return {"mod": "pickle", "fn": "um", "ops": ops}


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    common.main(gen_case, run_python, default_cases=20000)
