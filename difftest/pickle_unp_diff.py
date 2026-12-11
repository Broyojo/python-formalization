"""Differential test: `_Unframer` and `_Unpickler` opcode handlers of `pickle.py` over a
scripted file and scripted callbacks vs. the Lean model (`lean/PyLean/Pickle/UDiff.lean`).

Usage: python3 difftest/pickle_unp_diff.py [--cases N] [--seed S]

Each case sets up a `pickle._Unpickler` the way `load()` does (`Lib/pickle.py:1328-1336`),
with a frame, stack, metastack and memo, then runs one `_Unframer` method or one
`load_*` handler and reports the result or exception together with every file call
(with its argument), the frame, the stacks, the memo, the `readinto` buffer and every
callback call. The file answers from a script: given bytes, request-relative zero bytes
(short, exact or long), or an exception (some a `UnicodeDecodeError` subclass); past the
script, b''. The one callback (`persistent_load`, a `func(*args)`, `cls.__new__` or
`list.append`) logs its arguments, may re-enter the unpickler (`load_mark`, `pop_mark`,
`stack.pop()`, `self.stack = []`, `self.append = [].append`), then returns an object or
raises. `self.append` may start bound to a list other than `self.stack` (`app`); the
answer reports that list and whether it is `self.stack`.
"""

import codecs
import io
import struct
import sys

import pickle

import common

M = 1 << 20
ZCAP = 4 * M  # a {"z": d} answer to a larger read is b'' (no huge allocation)


class Obj:
    """An opaque object, by number. Iterating it (for `*args`) and using it as a mapping
    (for `**kwargs`) yields nothing but records which object was unpacked."""

    def __init__(self, n, case):
        self.n = n
        self.case = case
        self.__new__ = self._new
        self.append = self._append

    def __iter__(self):
        self.case["last_iter"] = self
        return iter(())

    def keys(self):
        self.case["last_kw"] = self
        return []

    def __getitem__(self, k):
        raise KeyError(k)

    def __call__(self, *a):
        return self.case["cb"](self.case, "call", [self, self.case.pop("last_iter", None)])

    def _new(self, cls, *a, **k):
        args = [cls, self.case.pop("last_iter", None)]
        if "last_kw" in self.case:
            args.append(self.case.pop("last_kw"))
        return self.case["cb"](self.case, "new", args)

    def _append(self, v):
        return self.case["cb"](self.case, "append", [self, v])


class MyUDE(UnicodeDecodeError):
    def __str__(self):
        return self.reason


EXC = {}


class MyStop(StopIteration):
    pass


def exc_class(name):
    if name in ("MyUDE", "MyStop", "StopIteration"):
        return None
    if name not in EXC:
        EXC[name] = type(name, (Exception,), {})
    return EXC[name]


def make_exc(cls, msg):
    if cls == "MyUDE":
        return MyUDE("ascii", b"", 0, 1, msg)
    if cls == "MyStop":
        return MyStop(msg)
    if cls == "StopIteration":
        return StopIteration(msg)
    return exc_class(cls)(msg)


def bj(b):
    b = bytes(b)
    if len(b) <= 64:
        return list(b)
    return ["big", len(b), sum(b) % 2147483648, list(b[:16])]


def enc(v):
    if isinstance(v, Obj):
        return {"o": v.n}
    if type(v) is bytes:
        return {"b": bj(v)}
    if type(v) is bytearray:
        return {"ba": bj(v)}
    if type(v) is float:
        return {"f": struct.unpack(">Q", struct.pack(">d", v))[0]}
    if type(v) is str:
        return {"s": [ord(c) for c in v]}
    return {"?": repr(v)}


def dec(j, case):
    if "o" in j:
        return case["objs"][j["o"]]
    if "b" in j:
        return bytes(j["b"])
    if "f" in j:
        return struct.unpack(">d", struct.pack(">Q", j["f"]))[0]
    if "s" in j:
        return "".join(map(chr, j["s"]))
    raise ValueError(j)


class File:
    def __init__(self, case):
        self.ans = case["file"]
        self.log = []

    def _next(self):
        k = len(self.log) - 1
        return self.ans[k] if k < len(self.ans) else {"b": []}

    def read(self, n):
        self.log.append(["read", n])
        a = self._next()
        if "b" in a:
            return bytes(a["b"])
        if "z" in a:
            return bytes(max(0, n + a["z"])) if n <= ZCAP else b""
        raise make_exc(a["exc"], a["msg"])

    def readline(self):
        self.log.append(["readline"])
        a = self._next()
        if "b" in a:
            return bytes(a["b"])
        if "z" in a:
            return b""
        raise make_exc(a["exc"], a["msg"])


def callback(case, name, args):
    u = case["u"]
    case["cblog"].append([name, [enc(a) for a in args]])
    cb = case["c"]["cb"]
    if cb["pre"] == "mark":
        u.load_mark()
    elif cb["pre"] == "popmark":
        u.pop_mark()
    elif cb["pre"] == "pop":
        u.stack.pop()
    elif cb["pre"] == "newstack":
        u.stack = []
    elif cb["pre"] == "newappend":
        u.append = [].append
    if cb.get("ret") is not None:
        return dec(cb["ret"], case)
    raise make_exc(cb["exc"]["exc"], cb["exc"]["msg"])


def _pfcb_search(name):
    if name == "pfcb":
        def decode(data, errors="strict"):
            case = CUR["case"]
            return (case["cb"](case, "dec", [bytes(data)]), len(data))
        return codecs.CodecInfo(name="pfcb", encode=None, decode=decode)
    return None


CUR = {}
codecs.register(_pfcb_search)


class Bufs:
    def __init__(self, case):
        self.case = case

    def __iter__(self):
        return self

    def __next__(self):
        return self.case["cb"](self.case, "next", [])


def run_python(c):
    case = {"c": c, "cblog": [], "cb": callback}
    case["objs"] = {n: Obj(n, case) for n in range(12)}
    CUR["case"] = case
    f = File(c)
    if c["cb"]["has"]:
        class U(pickle._Unpickler):
            def persistent_load(self, pid):
                return callback(case, "pl", [pid])
    else:
        U = pickle._Unpickler
    u = U(f)
    case["u"] = u
    u._unframer = pickle._Unframer(f.read, f.readline)
    u.read = u._unframer.read
    u.readinto = u._unframer.readinto
    u.readline = u._unframer.readline
    u.metastack = [[dec(v, case) for v in lv] for lv in c["meta"]]
    u.stack = [dec(v, case) for v in c["stack"]]
    u.append = u.stack.append
    if c.get("app") is not None:
        u.append = [dec(v, case) for v in c["app"]].append
    u.proto = 0
    u.encoding = c.get("enc", "ASCII")
    u.errors = c.get("errs", "strict")
    u._buffers = Bufs(case) if c.get("hasbufs") else None
    u.memo = {}
    for k, v in c["memo"]:
        u.memo[k] = dec(v, case)
    if c["frame"] is not None:
        cf = io.BytesIO(bytes(c["frame"]["data"]))
        cf.seek(c["frame"]["pos"])
        u._unframer.current_frame = cf
    buf = bytearray(c["buf"])
    op, n = c["op"], c["n"]
    try:
        if op == "read":
            r = bj(u._unframer.read(n))
        elif op == "readline":
            r = bj(u._unframer.readline())
        elif op == "chunked":
            r = bj(u._unframer._chunked_file_read(n))
        elif op == "readinto":
            r = u._unframer.readinto(buf)
        elif op == "startframe":
            r = u._unframer.load_frame(n)
        elif op == "load_stop":
            try:
                u.load_stop()
                r = "no stop"
            except pickle._Stop as st:
                r = enc(st.value)
        else:
            r = getattr(u, op)()
        res = {"ok": r}
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": str(e)}
        if type(e) is UnicodeDecodeError:
            res["msg"] = "~can't decode"
    cf = u._unframer.current_frame
    return {"ok": {
        "r": res,
        "log": f.log,
        "frame": None if cf is None else [bj(cf.getvalue()), cf.tell()],
        "stack": [enc(v) for v in u.stack],
        "meta": [[enc(v) for v in lv] for lv in u.metastack],
        "memo": [[k, enc(v)] for k, v in u.memo.items()],
        "buf": bj(buf),
        "cblog": case["cblog"],
        "app": [enc(v) for v in u.append.__self__],
        "appst": u.append.__self__ is u.stack,
    }}


OPS_FRAME = ["read", "readline", "chunked", "readinto", "startframe", "load_frame"]
OPS_READ = ["load_binbytes", "load_short_binbytes", "load_binbytes8", "load_binfloat",
            "load_get", "load_put", "load_binput", "load_long_binput"]
OPS_CB = ["load_persid", "load_binpersid", "load_stop", "load_reduce", "load_newobj",
          "load_newobj_ex", "load_append", "load_next_buffer"]
OPS_STR = ["load_float", "load_string", "load_binstring", "load_short_binstring", "load_bytearray8"]

EXCS = [("KeyError", "k"), ("OSError", "io"), ("MyUDE", "bad"), ("UnpicklingError", "u"),
        ("StopIteration", "s"), ("MyStop", "ms")]


def rbytes(r, k):
    alphabet = [0, 1, 0x0a, 0x30, 0x31, 0x39, 0x2d, 0x20, 0x5f, 0x2b, 0x41, 0x7f, 0x80, 0xff]
    return [r.choice(alphabet) if r.random() < 0.8 else r.randrange(256) for _ in range(k)]


def size_bytes(r, k):
    vals = [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 255, 256, 2**31 - 1, 2**31, 2**32 - 1, 2**63 - 1, 2**63,
            2**64 - 1, M - 1, M, M + 1, 2 * M + 3]
    v = r.choice(vals) if r.random() < 0.8 else r.randrange(64)
    v %= 256 ** k
    return list(v.to_bytes(k, "little"))


def line(r):
    k = r.random()
    if k < 0.4:
        body = list(str(r.choice([0, 1, 2, 3, 5, 7, 255, 256, -1, -5, 10**20])).encode())
    elif k < 0.55:
        body = list(r.choice([b" 7 ", b"1_0", b"+3", b"x", b"", b"0x1", b"\xff\xfe", b"pid", b"a\x00b", b"9" * 30]))
    else:
        body = rbytes(r, r.randrange(6))
    t = r.random()
    if t < 0.75:
        return body + [0x0a]
    if t < 0.9:
        return body
    return body + [0x0a] + rbytes(r, 2)


def answer(r, sizes):
    k = r.random()
    if k < 0.08:
        e = r.choice(EXCS)
        return {"exc": e[0], "msg": e[1]}
    if k < 0.3:
        return {"z": r.choice([0, 0, 0, -1, 1, -3, 2])}
    if k < 0.5 and sizes:
        return {"b": size_bytes(r, r.choice([1, 4, 8]))}
    if k < 0.65:
        return {"b": line(r)}
    return {"b": rbytes(r, r.choice([0, 1, 2, 3, 4, 5, 8, 9]))}


def value(r, small=False):
    k = r.random()
    if k < 0.6 or small:
        return {"o": r.randrange(12)}
    if k < 0.8:
        return {"b": rbytes(r, r.randrange(4))}
    if k < 0.9:
        return {"s": [r.choice([97, 98, 0x7f, 0xe9, 0x20ac])] * r.randrange(3)}
    return {"f": r.choice([0, 0x3FF0000000000000, 0x7FF8000000000001, 0xFFF0000000000000])}


def gen_case(rng):
    r = rng
    grp = r.random()
    if grp < 0.35:
        op = r.choice(OPS_FRAME)
    elif grp < 0.7:
        op = r.choice(OPS_READ)
    elif grp < 0.85:
        op = r.choice(OPS_CB)
    else:
        op = r.choice(OPS_STR)
    big = r.random() < 0.01
    n = r.choice([M, M + 1, 2 * M + 3]) if big else r.choice([0, 1, 2, 3, 4, 5, 8, 9, 16])
    file = []
    if op in ("load_frame", "load_binbytes", "load_binbytes8", "load_binfloat", "load_long_binput",
              "load_short_binbytes", "load_binput", "load_binstring", "load_short_binstring",
              "load_bytearray8") and r.random() < 0.6:
        k = {"load_frame": 8, "load_binbytes8": 8, "load_binfloat": 8, "load_short_binbytes": 1,
             "load_binput": 1, "load_short_binstring": 1, "load_bytearray8": 8}.get(op, 4)
        file.append({"b": size_bytes(r, k)} if r.random() < 0.85 else answer(r, True))
    elif op in ("load_get", "load_put", "load_persid", "readline") and r.random() < 0.6:
        file.append({"b": line(r)} if r.random() < 0.85 else answer(r, False))
    elif op == "load_float" and r.random() < 0.7:
        file.append({"b": list(r.choice([b"1.5", b" -0.0 ", b"inf", b"-NaN", b"1_0.5", b"1__0", b"1e400",
                                          b"0x10", b"", b"x", b"2.5e-324", b"1e-400", b"\xff",
                                          b"9007199254740993", b"+.5", b"1.", b"\x00"]))
                     + ([0x0a] if r.random() < 0.8 else rbytes(r, 1))})
    elif op == "load_string" and r.random() < 0.7:
        q = r.choice([b"'", b'"'])
        body = r.choice([b"ab", b"", b"a\\nb", b"\\x41", b"\\101", b"\\", b"\\q", b"\xe9",
                         b"\\x4", b"it's"])
        q2 = q if r.random() < 0.85 else r.choice([b"'", b'"', b""])
        file.append({"b": list(q + body + q2) + ([0x0a] if r.random() < 0.85 else [])})
    for _ in range(r.randrange(5)):
        file.append(answer(r, True))
    if big and r.random() < 0.7:
        file = [{"z": r.choice([0, 0, -1, 1])} for _ in range(4)]
    frame = None
    if r.random() < 0.45:
        if r.random() < 0.3 and op in ("load_frame", "load_binbytes", "load_binbytes8", "load_binfloat",
                                        "load_long_binput"):
            data = size_bytes(r, 8 if op in ("load_frame", "load_binbytes8", "load_binfloat") else 4)
            data += rbytes(r, r.randrange(12))
        elif r.random() < 0.3:
            data = line(r) + rbytes(r, r.randrange(3))
        else:
            data = rbytes(r, r.randrange(12))
        frame = {"data": data, "pos": r.choice([0, 0, 0, 1, 2, len(data), len(data) + 2])}
    stack = [value(r, op in ("load_reduce", "load_newobj", "load_newobj_ex", "load_append"))
             for _ in range(r.choice([0, 1, 1, 2, 3, 3, 4]))]
    meta = [[value(r, True) for _ in range(r.randrange(3))] for _ in range(r.choice([0, 0, 1, 2]))]
    memo = []
    for _ in range(r.randrange(4)):
        memo.append([r.choice([0, 1, 2, 3, 5, 7, 255, 256, -1, 10**20, 2**32 - 1]), value(r)])
    cb = {"has": r.random() < 0.8,
          "pre": r.choice(["none", "none", "mark", "popmark", "pop", "newstack", "newappend"])}
    app = [value(r, True) for _ in range(r.randrange(3))] if r.random() < 0.15 else None
    if r.random() < 0.75:
        cb["ret"] = value(r)
    else:
        e = r.choice(EXCS)
        cb["ret"] = None
        cb["exc"] = {"exc": e[0], "msg": e[1]}
    buf = [0] * (n if op == "readinto" else 0)
    if op == "readinto" and r.random() < 0.3:
        buf = rbytes(r, n)
    if op in ("load_short_binstring", "load_binstring") and file and "b" in file[0] and r.random() < 0.5:
        file.insert(1, {"b": rbytes(r, r.randrange(4))})
    enc = r.choice(["bytes", "ascii", "ASCII", "latin1", "pfcb", "pfcb"])
    errs = r.choice(["strict", "strict", "replace"])
    return {"mod": "pickle", "fn": "unp", "op": op, "n": n, "file": file, "frame": frame,
            "enc": enc, "errs": errs, "hasbufs": r.random() < 0.8,
            "stack": stack, "meta": meta, "memo": memo, "cb": cb, "buf": buf, "app": app}


if __name__ == "__main__":
    common.main(gen_case, run_python)
