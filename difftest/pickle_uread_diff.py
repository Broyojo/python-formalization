"""Difftest of how the C unpickler reads (Modules/_pickle.c): `lean/PyLean/Pickle/CU/Read.lean`.

`_pickle.Unpickler(file, ...).load()`, several times, over a scripted file, and `_pickle.loads(object, ...)`. The file has
or has not `peek` and `readinto`; each of its calls may raise, give fewer or more bytes, another type, an object without a
buffer, or a wrong answer of `readinto`, and may change the unpickler. Pickles have frames (also wrong ones), sizes at the
edges, lines, and are cut at any place. Compared: the results, every call with its argument, the calls of `__buffer__` and
`__release_buffer__`, the attributes that `__init__` asks for, the place in the file and `persistent_load`.

After the file gave an object without a buffer, the unpickler is not used again, on both sides. The same holds for an unpickler whose `__init__` failed at `buffers`. After a `read(2**20)`
that gave fewer bytes the file answers honestly, on both sides.
"""

import _pickle
import struct

import common


class Boom(Exception):
    pass


class Buf:
    def __init__(self, b, log):
        self.b, self.log = b, log

    def __buffer__(self, flags):
        self.log.append(["buf", int(flags)])
        return memoryview(self.b)

    def __release_buffer__(self, view):
        self.log.append(["release"])


class BufRaise:
    def __init__(self, log):
        self.log = log

    def __buffer__(self, flags):
        self.log.append(["buf", int(flags)])
        raise Boom(77)


NOBUF = ("str", "none", "int", "bufraise", "strided")


def make(k, b, log):
    return {
        "bytes": lambda: b,
        "bytearray": lambda: bytearray(b),
        "memview": lambda: memoryview(b),
        "buf": lambda: Buf(b, log),
        "str": lambda: b.decode("latin-1"),
        "none": lambda: None,
        "int": lambda: 5,
        "bufraise": lambda: BufRaise(log),
        "strided": lambda: memoryview(b"abcdef")[::2],
    }.get(k, lambda: b)()


class File:
    def __init__(self, case, data):
        self.__dict__.update(data=data, pos=0, log=[], acts={i: (k, n) for i, k, n in case["acts"]}, calls=0, tame=False, bad=False, case=case, u=None)

    def __getattribute__(self, name):
        if name in ("peek", "readinto", "read", "readline"):
            self.log.append(["get", name])
            if self.case["raising"] == name:
                raise Boom(66)
            if name in self.case["missing"]:
                raise AttributeError(name)
        return object.__getattribute__(self, name)

    def step(self, name, arg):
        a = ("", 0) if self.tame else self.acts.get(self.calls, ("", 0))
        self.log.append([name, arg])
        self.calls += 1
        if a[0] == "pers":
            self.u.persistent_load = a[1]
        elif a[0] == "raise":
            raise Boom(a[1])
        elif a[0] == "nie":
            raise NotImplementedError("no")
        elif a[0] == "raiseU":
            raise _pickle.UnpicklingError("mine")
        elif a[0] == "eof":
            raise EOFError("mine")
        return a

    def size(self, a, n):
        return max(n - a[1], 0) if a[0] == "short" else n + a[1] if a[0] == "long" else n

    def give(self, a, b):
        self.bad = self.bad or a[0] in NOBUF
        return make(a[0], b, self.log)

    def read(self, n):
        a = self.step("read", n)
        b = self.data[self.pos : self.pos + self.size(a, n)]
        self.pos += len(b)
        self.tame = self.tame or (n == 1 << 20 and len(b) < n)
        return self.give(a, b)

    def readline(self):
        a = self.step("readline", None)
        n = self.data.find(b"\n", self.pos)
        n = len(self.data) - self.pos if n < 0 else n + 1 - self.pos
        b = self.data[self.pos : self.pos + self.size(a, n)]
        self.pos += len(b)
        return self.give(a, b)

    def peek(self, n):
        a = self.step("peek", n)
        return self.give(a, self.data[self.pos : self.pos + self.size(a, min(n, self.case["cap"]))])

    def readinto(self, m):
        n = len(m)
        a = self.step("readinto", n)
        b = self.data[self.pos : self.pos + min(n, self.size(a, n))]
        self.pos += len(b)
        m[:] = b + b"\xee" * (n - len(b))
        return {"none": None, "float": 1.5, "big": 1 << 63, "nbig": -(1 << 63) - 1, "true": True, "ans": a[1]}.get(a[0], len(b))


class Iter:
    def __init__(self, log, fail):
        self.log, self.fail = log, fail

    def __iter__(self):
        self.log.append(["iter"])
        if self.fail:
            raise Boom(88)
        return iter([None, None])


class U(_pickle.Unpickler):
    pass


def rle(b):
    out = []
    for c in b:
        if out and out[-1][0] == c:
            out[-1][1] += 1
        else:
            out.append([c, 1])
    return out


def show(v):
    if type(v) is str:
        return ["strq", rle([0xE9 if c == "\ufffd" else ord(c) for c in v])] if "\ufffd" in v else ["str", rle([ord(c) & 255 for c in v])]
    return ["none", []] if v is None else [type(v).__name__, rle(v)]


def result(f, g):
    try:
        v = f()
    except Boom as e:
        return {"exc": "user", "msg": e.args[0]}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": text(e)}
    return {"ok": g(v)}


def text(e):
    # Bytes that are out of step can be bad UTF-8 for BINUNICODE; the text of that error is not compared here.
    return "~can't decode" if isinstance(e, UnicodeDecodeError) and str(e).startswith("'utf-8'") else str(e)


def expand(d):
    return b"".join(bytes([e[0]]) * e[1] if type(e) is list else bytes([e]) for e in d)


def run_python(case):
    data = expand(case["data"])
    log = []
    f = File(case, data) if case["loads"] is None else None
    log = f.log if f else log
    kw = {k: case[k] for k in ("encoding", "errors") if case[k] is not None}
    b = case["buffers"]
    if b is not None:
        kw["buffers"] = {"None": None, "int": 5}.get(b, Iter(log, b == "raise"))
    if f is None:
        r = result(lambda: _pickle.loads(make(case["loads"], data, log), **kw), show)
        log = [x for x in log]
        return {"ok": [r, log[:-1] if case["loads"] == "buf" else log]}
    u = U.__new__(U)
    f.__dict__["u"] = u
    out = [result(lambda: u.__init__(f, **kw), lambda v: v)]
    if "ok" in out[0]:
        for _ in range(case["loads_n"]):
            if not f.bad:
                out.append(result(u.load, show))
    else:
        # An `__init__` that failed at `buffers` has set the file: that object is not used (the allowed skip).
        stream = case["raising"] is not None or "read" in case["missing"] or "readline" in case["missing"]
        out.append(result(u.load, show) if stream else "file")
    p = u.persistent_load
    return {"ok": [out, list(f.log), f.pos, p if type(p) is int else None]}


def filler(r, n):
    """`n` bytes that are no opcodes: after a wrong size the loop of the handler, which has only the opcodes of this test, may meet them. The sizes avoid 99 and 100 (GLOBAL, DICT) for the same reason."""
    return [[r.choice([35, 36, 37, 38, 102]), n]] if n else []


SIZES = [0, 0, 1, 1, 2, 3, 5, 8, 17, 31, 120, 127, 255, 256, 257, 1000]


def total(d):
    return sum(e[1] if type(e) is list else 1 for e in d)


def item(r, big):
    k = r.choice(["C", "C", "B", "B8", "BA", "BA", "X", "x", "V", "V", "V", "N", "0", "U", "P", "F"] + ["O"] * (r.random() < 0.3))
    n = r.choice(SIZES) if r.random() < 0.97 or not big else r.choice([65535, 65536, 131071, 131072, 131073])
    lie = r.choice([0] * 30 + [1, -1, 1 << 16, (1 << 20) - n, (1 << 20) + 1, 1 << 21, 1 << 31, (1 << 63) - 1 - n, (1 << 63) - n, (1 << 64) - 1 - n])
    m = max(n + lie, 0)
    p = filler(r, n)
    if k == "C":
        return [0x43, min(m, 255)] + filler(r, min(n, 255))
    if k == "B":
        return [0x42] + list(struct.pack("<I", min(m, (1 << 32) - 1))) + p
    if k in ("B8", "BA", "x"):
        return [{"B8": 0x8E, "BA": 0x96, "x": 0x8D}[k]] + list(struct.pack("<Q", m)) + p
    if k == "X":
        return [0x58] + list(struct.pack("<I", min(m, (1 << 32) - 1))) + p
    if k == "V":
        return [0x56] + p + ([10] if r.random() < 0.95 else [])
    if k == "U":
        n = min(n, 120)
        return [0x55, n] + ([[0xE9, 1]] * (n > 0) + filler(r, n - 1) if n and r.random() < 0.5 else filler(r, n))
    if k == "P":
        return [0x80, r.choice([0, 2, 4, 5, 6, 255])]
    if k == "F":
        return [0x95] + list(struct.pack("<Q", r.choice([0, 1, 5, 1000, 1 << 21, 1 << 63, (1 << 63) - 1, (1 << 64) - 1])))
    return [{"N": 0x4E, "0": 0x30, "O": 0x97}[k]]


def pickle_of(r, big):
    out = [0x80, 4] if r.random() < 0.3 else []
    for _ in range(r.choice([1, 1, 2, 3])):
        body = []
        for _ in range(r.choice([0, 1, 1, 2, 3, 5])):
            body += item(r, big) if r.random() < 0.8 else [0x4E]
        if r.random() < 0.5:
            n = total(body) + r.choice([0] * 9 + [1, 2, -1, -2, 7])
            while any(0x28 <= b <= 0x7F or 0x81 <= b < 0x99 for b in struct.pack("<Q", max(n, 0))):
                body += [0x4E]
                n += 1
            body = [0x95] + list(struct.pack("<Q", max(n, 0))) + body
        out += body
    return out + ([0x4E] if r.random() < 0.8 else []) + ([0x2E] if r.random() < 0.95 else [])


def cut(d, n):
    """The first `n` bytes."""
    out = []
    for e in d:
        if n <= 0:
            break
        out.append([e[0], min(e[1], n)] if type(e) is list else e)
        n -= total([e])
    return out


def gen_case(r):
    big = r.random() < 0.02
    d = []
    if r.random() < 0.0012:
        n = r.choice([(1 << 20) - 1, 1 << 20, (1 << 20) + 1, (1 << 21) + 3])
        k = r.choice([0x42, 0x58, 0x42])
        d = [k] + list(struct.pack("<I", n)) + [[35, n], 0x2E]
        d = [0x95] + list(struct.pack("<Q", total(d))) + d if r.random() < 0.5 else d
        d = d if r.random() < 0.7 else cut(d, total(d) - r.choice([1, 2, 5, 1 << 20]))
    else:
        for _ in range(r.choice([1, 1, 2, 3])):
            d += pickle_of(r, big)
        if r.random() < 0.3:
            d = cut(d, r.randrange(total(d) + 1))
    c = {"mod": "pickle", "fn": "ur", "data": d, "acts": [], "cap": 0, "loads": None, "missing": [], "raising": None, "loads_n": 1}
    c["encoding"] = r.choice([None, None, None, "ASCII", "latin-1", "bytes"])
    c["errors"] = r.choice([None, None, None, "strict", "ignore", "replace"])
    c["buffers"] = r.choice([None] * 6 + ["None", "two", "two"] + ["raise", "int"] * (r.random() < 0.2))
    if r.random() < 0.25:
        c["loads"] = r.choice(["bytes"] * 5 + ["bytearray", "memview", "buf", "buf", "str", "none", "int", "bufraise", "strided"])
        return c
    c["cap"] = r.choice([0, 1, 2, 3, 7, 20, 300, 1 << 17, 1 << 17, 1 << 17, 1 << 30])
    c["missing"] = [n for n in ("peek", "readinto") if r.random() < 0.45] + [n for n in ("read", "readline") if r.random() < 0.015]
    c["raising"] = r.choice(["peek", "readinto", "read", "readline"]) if r.random() < 0.02 else None
    c["loads_n"] = r.choice([1, 2, 3, 4])
    if r.random() < 0.6:
        for _ in range(r.choice([1, 1, 2, 4])):
            k = r.choice(["raise", "nie", "nie", "raiseU", "eof", "pers", "short", "short", "long", "long", "bytearray", "memview", "buf", "buf", "str", "none", "int", "bufraise", "strided", "none", "float", "big", "nbig", "true", "ans", "ans"])
            n = r.choice([0, 1, 2, 3, 8, 9, 1000, 1 << 20]) if k != "ans" else r.choice([-1, -2, 0, 1, 2, 3, 100, 1 << 20, (1 << 63) - 1, -(1 << 63)])
            c["acts"].append([r.choice([0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 8, 12]), k, n])
        c["acts"] = [[i, k, n] for i, (k, n) in {i: (k, n) for i, k, n in c["acts"]}.items()]
    if r.random() < 0.08:
        # Sizes that the file has to fill, and odd answers of `readinto` or of `read` in its place.
        c["missing"] = r.choice([["peek"], ["peek"], [], ["peek", "readinto"]])
        c["data"] = [x for n in r.choices([1, 2, 3, 17, 255], k=3) for x in [0x43, n] + filler(r, n)] + [0x2E]
        c["acts"] = [[i, r.choice(["none", "float", "big", "nbig", "true", "ans", "ans", "ans", "short", "long", "raise", "bytearray", "buf", "str"]), r.choice([-1, -3, 0, 1, 2, 3, 17, 255, 256, (1 << 63) - 1, -(1 << 63)])] for i in sorted({2, r.choice([2, 5, 8])})]
        c["acts"] = [[i, k, n if k == "ans" else abs(n) % 300] for i, k, n in c["acts"]]
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
