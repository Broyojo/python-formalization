"""Difftest of opcodes of the C unpickler (Modules/_pickle.c): `lean/PyLean/Pickle/CU/Ops.lean`.

`_pickle.Unpickler.load()`, several times with one memo, over FLOAT, BINFLOAT, STRING, SHORT_BINSTRING, BINSTRING,
NEXT_BUFFER, READONLY_BUFFER, PERSID, BINPERSID, GET, BINPUT, LONG_BINPUT, MEMOIZE and the opcodes around them (marks,
tuples, POP, DUP, BINGET, LONG_BINGET). Lines and sizes may be bad, the data may be cut at any place, `persistent_load`
and the iterator of the buffers are scripted. Compared: every result with the bits of floats, exceptions with their
texts, the arguments of `persistent_load` and the items of `memo.copy()`. That a load begins where the last one
stopped, also after an error, shows in the later results. Texts and strings have no letters that are opcodes outside of the
handler's loop, because after an error the next load may begin inside of them.
"""

import _pickle
import struct
import warnings

import common
from pickle_uread_diff import expand, rle, text


class Boom(Exception):
    pass


class File:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def read(self, n):
        b = self.data[self.pos : self.pos + n]
        self.pos += len(b)
        return b

    def readline(self):
        n = self.data.find(b"\n", self.pos)
        return self.read(len(self.data) - self.pos if n < 0 else n + 1 - self.pos)


class Plain(_pickle.Unpickler):
    pass


class U(_pickle.Unpickler):
    def persistent_load(self, pid):
        self.log.append(show(pid))
        k = self.pers.pop(0) if self.pers else "pid"
        if k == "raise":
            raise Boom(1)
        if k == "ude":
            raise UnicodeDecodeError("x", b"abc", 0, 2, "mine")
        return {"tuple": (pid,), "barr": bytearray(b"\1\2"), "none": None}.get(k, pid)


def show(v):
    t = type(v)
    if v is None:
        return ["none"]
    if t is int:
        return ["int", str(v)]
    if t is float:
        return ["float", struct.unpack("<Q", struct.pack("<d", v))[0]]
    if t is str:
        return ["str", rle([ord(c) for c in v])]
    if t is tuple:
        return ["tuple", [show(x) for x in v]]
    if t is memoryview:
        return ["view", v.readonly, rle(bytes(v))]
    return [t.__name__, rle(v)]


class Bufs:
    def __init__(self, ks):
        self.ks = list(ks)

    def __iter__(self):
        return self

    def __next__(self):
        if not self.ks:
            raise StopIteration
        k = self.ks.pop(0)
        if k == "raise":
            raise Boom(2)
        return {"bytes": b"\1\2\3", "barr": bytearray(b"\1\2"), "roview": memoryview(b"\4"), "rwview": memoryview(bytearray(b"\5")), "str": "a"}.get(k)


def result(f, g):
    try:
        v = f()
    except Boom as e:
        return {"exc": "user", "msg": e.args[0]}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": text(e)}
    return {"ok": g(v)}


def run_python(case):
    f = File(expand(case["data"]))
    u = (U if case["own"] else Plain)(f, encoding=case["encoding"], errors=case["errors"], buffers=None if case["bufs"] is None else Bufs(case["bufs"]))
    u.log, u.pers = [], list(case["pers"])
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["werr"] else "ignore")
        out = [result(u.load, show) for _ in range(case["loads_n"])]
    return {"ok": [out, u.log, [[k, show(v)] for k, v in u.memo.copy().items()]]}


FLOATS = ["1.5", "0", "-0.0", "1e400", "-1e999", "1e-400", "nan", "-nan", "inf", "-infinity", "-1", "-1.0", "1_0", "1.0 ", " 1.0", "1.0x", "", "x", ".", ".5", "5.", "1e", "1e5", "0x10", "1.0\0", "1.0\0x", "\0", "1" * 400, "z" * 300, "1.7976931348623157e308", "5e-324", "0.1", "2.2250738585072011e-308", "infinit", "+3", "\u00e9"]
INTS = ["0", "1", "2", "5", "31", "32", "33", "64", "100", "-1", "-0", "+2", " 3", "3 ", "1_0", "_1", "1__0", "007", "x", "", "0x1", "2A", "1\0", "1\0x", "4294967296", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809", "18446744073709551616", "9" * 4300, "9" * 4301, "z" * 250, "\u00e9"]
STRS = ["'fww'", '"fww"', "''", '""', "'", '"', "", "fww", "'fwy\"", "'f'w'", "'\\n\\x41\\101'", "'\\q'", "'\\xg'", "'\\x4'", "'\\'", "'\\777'", "'\u00e9'", "'\\xe9'", "'f\0b'", "'f' ", " 'f'", "'\\\\'"]
PIDS = ["id", "", "0", "f w", "\u00e9", "f\0b", "x" * 300, "'q'"]


# Bytes that are no opcodes
QUIET = [*range(0x28), 0x66, 0x7F, *range(0x99, 0x100)]


def line(r, op, texts):
    t = r.choice(texts).encode("latin-1")
    return [op] + list(t) + ([10] if r.random() < 0.97 else [])


def item(r):
    k = r.choice(["F", "F", "G", "S", "S", "S", "U", "U", "T", "T", "nb", "nb", "ro", "ro", "P", "P", "Q", "Q", "g", "g", "g", "q", "q", "q", "r", "r", "m", "m", "m", "j", "h", "(", "(", "t", "1", "2", "0", "85", "86", ")", "K", "K", "N"])
    if k == "F":
        return line(r, 0x46, FLOATS)
    if k == "G":
        b = struct.pack(">d", r.choice([1.5, -1.0, 0.0, -0.0, 1e308, float("inf")])) if r.random() < 0.5 else r.choice([b"\x7f\xf0\0\0\0\0\0\1", b"\xff\xf8\0\0\0\0\0\0", b"\xbf\xf0\0\0\0\0\0\0", bytes(r.choice(QUIET) for _ in range(8))])
        return [0x47] + list(b)
    if k == "S":
        return line(r, 0x53, STRS)
    if k in "UT":
        b = r.choice([b"", b"f", b"fwy", b"\xe9", b"f\xffw", b"\x80" * 3, b"x" * 120, b"\0"])
        n = len(b) + r.choice([0] * 12 + [1, -1, 200])
        return [0x55, min(max(n, 0), 255)] + list(b) if k == "U" else [0x54] + list(struct.pack("<i", r.choice([n] * 9 + [-1, -(1 << 31), (1 << 31) - 1]))) + list(b)
    if k == "P":
        return line(r, 0x50, PIDS)
    if k == "g":
        return line(r, 0x67, INTS)
    if k == "q":
        return [0x71, r.choice([0, 1, 2, 3, 5, 31, 32, 33, 127, 128, 255])]
    if k == "h":
        return [0x68, r.choice([0, 1, 2, 3, 5, 31, 32, 33, 255])]
    if k in "rj":
        return [0x72 if k == "r" else 0x6A] + list(struct.pack("<I", r.choice([0, 1, 2, 5, 31, 32, 33, 64, 65, 255, 256, 65536, (1 << 31) - 1, 1 << 31, (1 << 32) - 1])))
    if k == "K":
        return [0x4B, r.choice([*range(0x28), 0x66, 0x7F, 0xFF])]
    return [{"nb": 0x97, "ro": 0x98, "Q": 0x51, "m": 0x94, "(": 0x28, "t": 0x74, "1": 0x31, "2": 0x32, "0": 0x30, "85": 0x85, "86": 0x86, ")": 0x29, "N": 0x4E}[k]]


def gen_case(r):
    d = []
    for _ in range(r.choice([1, 1, 2, 3, 4])):
        if r.random() < 0.85:
            d += r.choice([[0x4E], [0x4B, 7]])
        for _ in range(r.choice([1, 1, 2, 3, 5, 9])):
            d += item(r)
        d += [0x2E]
    if r.random() < 0.15:
        d = d[: r.randrange(len(d) + 1)]
    return {
        "mod": "pickle",
        "fn": "uo",
        "data": d,
        "own": r.random() < 0.93,
        "werr": r.random() < 0.3,
        "encoding": r.choice(["ASCII", "ASCII", "latin-1", "latin-1", "bytes", "bytes", "nope"]),
        "errors": r.choice(["strict", "strict", "strict", "ignore", "replace", "nope"]),
        "pers": [r.choice(["pid", "pid", "raise", "ude", "tuple", "barr", "none"]) for _ in range(4)],
        "bufs": None if r.random() < 0.15 else [r.choice(["bytes", "barr", "barr", "roview", "rwview", "str", "none", "raise"]) for _ in range(r.choice([0, 1, 2, 4]))],
        "loads_n": r.choice([1, 2, 3, 5]),
    }


if __name__ == "__main__":
    common.main(gen_case, run_python)
