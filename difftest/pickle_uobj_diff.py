"""Difftest of the object `_pickle.Unpickler` and of `_pickle.load` and `_pickle.loads`: `lean/PyLean/Pickle/CU/Load.lean`.

A case is a list of operations on one unpickler: `__init__` (also a second one) with each argument given or omitted, `load`,
`find_class`, `persistent_load` called, set and deleted, and the end of the object; or one call of `pickle.load` or
`pickle.loads`. The pickles have every opcode, bytes that are no opcodes, and may end too early. The file may lack or raise
at an attribute, may call `load` or `__init__` of the unpickler from inside, and may give objects of a class whose
`__buffer__` and `__release_buffer__` are logged. `_compat_pickle` gets right and wrong entries. Compared: results,
exceptions with their texts, and one log of attributes, buffers, audit events, `iter()` and ids, in order.

Not used, on both sides: `load` of an unpickler whose `__init__` failed at `buffers`; and in a pickle before or after a
second `__init__`, marks, frames and data that ends too early.
"""

import _compat_pickle
import _pickle
import copyreg
import json
import struct
import sys
import types

import common
from pickle_uread_diff import expand, rle

LOG = []
ACTIVE = []
CUR = [None]


class Boom(Exception):
    pass


class Y:
    pass


class A:
    class B:
        n = 5


Wnn = type("k" + "\u00e9" * 120, (), {})
mm, nn = types.ModuleType("mm"), types.ModuleType("nn")


def f(*a):
    return a


def nn_getattr(name):
    if name == "boom":
        raise Boom(3)
    raise AttributeError(f"module 'nn' has no attribute '{name}'")


mm.Y, mm.f, mm.A = Y, f, A
nn.Y, nn.__getattr__ = Y, nn_getattr


def hook(event, args):
    if ACTIVE and event == "pickle.find_class":
        LOG.append(["audit", *map(show, args)])
        if args[1] == "audit":
            raise Boom(5)


class R(str):
    def __repr__(self):
        raise Boom(6)


class Buf:
    def __init__(self, b):
        self.b = b

    def __buffer__(self, flags):
        LOG.append(["buf"])
        return memoryview(self.b)

    def __release_buffer__(self, view):
        LOG.append(["release"])


Buf.__module__ = "m"


class Iter:
    def __init__(self, fail):
        self.fail = fail

    def __iter__(self):
        LOG.append(["iter"])
        if self.fail:
            raise Boom(88)
        return iter([bytearray(b"\1\2"), b"\1\2\3"])


class File:
    def __init__(self, d):
        self.__dict__.update(d=d, data=expand(d["data"]), pos=0)

    def nested(self, when):
        h = self.d["hook"]
        if h and h.startswith(when):
            u = CUR[0]
            LOG.append(["nested", result(u.load if h.endswith("load") else lambda: u.__init__(None), lambda v: v)])

    def __getattribute__(self, name):
        if name in ("peek", "readinto", "read", "readline"):
            LOG.append(["get", name])
            if name == "peek":
                self.nested("get")
            if self.d["raising"] == name:
                raise Boom(66)
            if name in self.d["missing"] or name in ("peek", "readinto"):
                raise AttributeError(name)
        return object.__getattribute__(self, name)

    def give(self, n):
        self.nested("read")
        b = self.data[self.pos : self.pos + n]
        self.pos += len(b)
        return Buf(b) if self.d["wrap"] else b

    def read(self, n):
        return self.give(n)

    def readline(self):
        n = self.data.find(b"\n", self.pos)
        return self.give(len(self.data) if n < 0 else n + 1 - self.pos)


class U(_pickle.Unpickler):
    pass


class Meth(_pickle.Unpickler):
    def persistent_load(self, pid):
        LOG.append(["pers", show(pid)])
        return pid


class Prop(_pickle.Unpickler):
    @property
    def persistent_load(self):
        raise Boom(4)


Long = type(Wnn.__name__, (_pickle.Unpickler,), {})
Meth.__name__ = Prop.__name__ = "U"
CLASSES = {"plain": U, "meth": Meth, "prop": Prop, "long": Long}


def attr_load(pid):
    LOG.append(["attr", show(pid)])
    return pid


def show(v):
    t = type(v)
    if v is None:
        return ["none"]
    if t is bool:
        return ["bool", v]
    if t is int:
        return ["int", str(v)]
    if t is float:
        return ["float", struct.unpack("<Q", struct.pack("<d", v))[0]]
    if isinstance(v, str):
        return ["str", rle([ord(c) for c in v])]
    if t in (bytes, bytearray):
        return [t.__name__, rle(v)]
    if t is memoryview:
        return ["view", v.readonly, rle(bytes(v))]
    if t in (tuple, list):
        return [t.__name__, [show(x) for x in v]]
    if t in (set, frozenset):
        return ["set" if t is set else "fset", sorted((show(x) for x in v), key=lambda j: json.dumps(j, separators=(",", ":")))]
    if t is dict:
        return ["dict", [[show(a), show(b)] for a, b in v.items()]]
    if t is types.FunctionType:
        return ["fn"]
    if t is types.ModuleType:
        return ["module", v.__name__]
    if isinstance(v, type):
        return ["type", v.__name__]
    return [t.__name__, [[show(a), show(b)] for a, b in v.__dict__.items()]]


def result(g, s=show):
    try:
        v = g()
    except Boom as e:
        return {"exc": "user", "msg": e.args[0]}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": s(v)}


def kwargs(o):
    kw = {k: o[j] for k, j in (("fix_imports", "fix"), ("encoding", "encoding"), ("errors", "errors")) if o[j] is not None}
    b = o["buffers"]
    if b is not None:
        kw["buffers"] = {"None": None, "int": 5}.get(b, Iter(b == "raise"))
    return kw


def name_arg(k):
    return 5 if k is None else [] if k == [] else R(k[0]) if type(k) is list else k


NAMES = {("mm", "old"): ("nn", "Y"), ("mm", "olddot"): ("mm", "A.B"), ("mm", "bad"): 5, ("mm", "badlong"): Wnn(), ("mm", "one"): ("mm",), ("mm", "pair"): ("mm", 5), ("mm", "long"): (Wnn(), "x")}
MODULES = {"oldm": "mm", "badm": 5, "badl": Wnn()}
CODES = [1, 256, 65536]


def run_ops(case, out):
    c = CLASSES[case["cls"]]
    u = c.__new__(c)
    CUR[0] = u
    half = False
    for o in case["ops"]:
        k = o["op"]
        if k == "init":
            x = File(o["file"])
            r = result(lambda: u.__init__(x, **kwargs(o)), lambda v: v)
            half = "exc" in r and x.d["raising"] is None and not x.d["missing"]
            out.append(r)
        elif k == "load":
            out.append("half" if half else result(u.load))
        elif k == "find":
            out.append(result(lambda: u.find_class(name_arg(o["m"]), name_arg(o["n"]))))
        elif k == "call":
            out.append(result(lambda: _pickle.Unpickler.persistent_load(u, 0)))
        elif k == "pers":
            if o["v"] is None:
                try:
                    del u.persistent_load
                except AttributeError:
                    pass
            else:
                u.persistent_load = {"fn": attr_load, "int": 5}[o["v"]]
        elif k == "del":
            CUR[0] = u = None
            LOG.append(["gone"])
        elif k == "loads":
            f = o["file"]
            b = expand(f["data"])
            out.append(result(lambda: _pickle.loads(Buf(b) if f["wrap"] else 5 if f["raising"] else b, **kwargs(o))))
        else:
            out.append(result(lambda: _pickle.load(File(o["file"]), **kwargs(o))))


def run_python(case):
    if not hasattr(sys, "_pickle_uobj_hook"):
        sys._pickle_uobj_hook = True
        sys.addaudithook(hook)
        sys.modules.update(mm=mm, nn=nn)
        _compat_pickle.NAME_MAPPING.update(NAMES)
        _compat_pickle.IMPORT_MAPPING.update(MODULES)
    LOG.clear()
    out = []
    copyreg._extension_cache.clear()
    copyreg._inverted_registry.update({c: ("mm", "Y") for c in CODES})
    ACTIVE.append(1)
    try:
        run_ops(case, out)
    finally:
        ACTIVE.clear()
        CUR[0] = None
        copyreg._inverted_registry.clear()
        copyreg._extension_cache.clear()
    return {"ok": [out, list(LOG)]}


Q = lambda s: [0x8C, len(s)] + list(s.encode())
GLOB = [("mm", "Y")] * 6 + [("mm", "f"), ("mm", "A.B"), ("mm", "old"), ("mm", "olddot"), ("oldm", "Y"), ("mm", "zz"), ("nn", "boom"), ("mm", "audit"), ("mm", "pair"), ("badm", "Y"), ("yy", "Y")]


def glob(r, m, n):
    return r.choice([[0x63] + list(f"{m}\n{n}\n".encode()), Q(m) + Q(n) + [0x93]])


def one(r, marks, frames, d=0):
    """Opcodes that push one object."""
    v = lambda: one(r, marks, frames, d + 1) if d < 3 else [0x4E]
    vs = lambda: [x for _ in range(r.choice([0, 1, 2, 3])) for x in v()]
    n = r.randrange(256)
    y = glob(r, "mm", "Y")
    key = lambda: r.choice([Q("vk"), [0x4B, r.randrange(3)]])
    ks = lambda: [x for _ in range(r.choice([0, 1, 2])) for x in key() + v()]
    h = lambda: r.choice([[0x4B, n], Q("w"), [0x4E]])
    s = bytes(r.choice(b"vwxyz\n\xe9") for _ in range(r.choice([0, 1, 3])))
    t = s.replace(b"\xe9", b"").replace(b"\n", b"")
    k = r.randrange(68)
    simple = [
        [0x4E], [0x4A] + list(struct.pack("<i", r.choice([0, -1, n, -(1 << 31)]))), [0x4B, n], [0x4D, n, n], [0x49] + list(b"%d\n" % r.choice([5, -7, n])), [0x49] + list(r.choice([b"00\n", b"01\n"])), [0x4C] + list(b"%dL\n" % r.choice([5, -7, 1 << 70])),
        [0x8A, 2, n, n], [0x8B, 1, 0, 0, 0, n], [0x46] + list(b"1.5\n"), [0x47] + list(struct.pack(">d", n / 7)), [0x43, len(s)] + list(s), [0x42, len(s), 0, 0, 0] + list(s), [0x8E] + list(struct.pack("<Q", len(s))) + list(s), [0x96] + list(struct.pack("<Q", len(s))) + list(s),
        [0x97], [0x97, 0x98], [0x55, len(s)] + list(s), [0x54, len(s), 0, 0, 0] + list(s), [0x53] + list(b"'" + t + b"'\n"), [0x56] + list(t + b"\n"), Q(t.decode()), [0x58, len(t), 0, 0, 0] + list(t), [0x8D] + list(struct.pack("<Q", len(t))) + list(t),
        [0x29], [0x5D], [0x7D], [0x8F], [0x88], [0x89], [0x50] + list(t + b"\n"), [0x50, 0xE9, 10], [0x82, 1], [0x83, 0, 1], [0x84, 0, 0, 1, 0], [0x82, r.choice([0, 9])],
    ]  # fmt: skip
    if k < 36:
        return simple[k]
    if k in (36, 37, 38):
        return glob(r, *r.choice(GLOB))
    unary = [
        lambda: v() + [0x85], lambda: v() + v() + [0x86], lambda: v() + v() + v() + [0x87], lambda: v() + [0x32, 0x86], lambda: v() + [0x51], lambda: v() + v() + [0x30], lambda: v() + [0x94], lambda: v() + [0x71, r.choice([0, 1, 40, 200])],
        lambda: v() + [0x72, r.choice([0, 3]), 0, 0, 0], lambda: v() + [0x70] + list(b"%d\n" % r.choice([0, 2, 31])), lambda: [0x5D] + v() + [0x61], lambda: [0x7D] + key() + v() + [0x73], lambda: y + [0x7D] + Q("vk") + v() + [0x73, 0x62], lambda: glob(r, "mm", "f") + v() + [0x85, 0x52],
        lambda: y + [0x29, 0x81], lambda: y + [0x29, 0x7D, 0x92], lambda: [0x68, r.choice([0, 1, 2, 40])], lambda: [0x6A, r.choice([0, 1, 3]), 0, 0, 0], lambda: [0x67] + list(b"%d\n" % r.choice([0, 1, 2, 31])),
    ]  # fmt: skip
    if k < 58:
        return unary[(k - 39) % len(unary)]() if k != 58 else [0x4E]
    if not marks:
        return [0x4E]
    return [
        lambda: [0x28] + vs() + [0x74], lambda: [0x28] + vs() + [0x6C], lambda: [0x28] + ks() + [0x64], lambda: [0x8F, 0x28] + h() + h() + [0x90], lambda: [0x28] + h() + h() + [0x91], lambda: [0x5D, 0x28] + vs() + [0x65],
        lambda: [0x7D, 0x28] + ks() + [0x75], lambda: [0x28] + y + [0x6F], lambda: [0x28, 0x69] + list(b"mm\nY\n"), lambda: v() + [0x28] + vs() + [0x31],
    ][k - 58]()  # fmt: skip


def pickle_of(r, marks, frames):
    b = []
    for _ in range(r.choice([1, 1, 1, 2])):
        b += one(r, marks, frames)
    if r.random() < 0.08:
        # No opcodes: every byte of this kind
        b = b[:0] + [r.choice([x for x in range(256) if x not in OPS])]
        return b if not marks else b + [0x2E]
    if r.random() < 0.04:
        b = [0x28] * marks
    b += [0x2E]
    if frames and r.random() < 0.4:
        b = [0x95] + list(struct.pack("<Q", len(b))) + b
    p = r.choice([None, 0, 1, 2, 3, 4, 5, 4, 5]) if r.random() < 0.98 else 6
    return b if p is None else [0x80, p] + b


OPS = set(b"(.012FIJKLMNPQRSTUVXabcd}eghijl]opqrst)uGBC") | set(range(0x80, 0x99))


def file_of(r, data, wrap=0.15, marks=True):
    f = {"data": data, "missing": [], "raising": None, "hook": None, "wrap": r.random() < wrap}
    if r.random() < 0.06:
        f["missing"] = r.choice([["read"], ["readline"], ["read", "readline"]])
    elif r.random() < 0.04:
        f["raising"] = r.choice(["peek", "readinto", "read", "readline"])
    if r.random() < 0.15:
        f["hook"] = r.choice(["read-load", "read-init", "get-load", "get-init"])
    return f


def args_of(r):
    return {
        "fix": r.choice([None, None, True, False]),
        "encoding": r.choice([None, None, "ASCII", "latin-1", "bytes"]),
        "errors": r.choice([None, None, "strict", "ignore", "replace"]),
        "buffers": r.choice([None, None, "None", "two", "two", "two", "two"] + ["raise", "int"] * (r.random() < 0.3)),
    }


def names_of(r):
    m = r.choice(["mm"] * 12 + ["nn", "oldm", "badm", "badl", "zz", "", ["mm"], [], None])
    n = r.choice(["Y", "f", "A.B", "A.zz", "A.B.n", "A.B.n.q", "old", "olddot", "bad", "badlong", "one", "pair", "long", "audit", "boom", "zz", "", ".", ["A.zz"], ["zz"], [], None])
    return {"op": "find", "m": m, "n": n}


def gen_case(r):
    if r.random() < 0.3:
        k = r.choice(["load", "loads"])
        f = file_of(r, cut(r, pickle_of(r, True, True)))
        f["hook"] = None
        if k == "loads":
            f.update(missing=[], raising="data" if r.random() < 0.05 else None)
        return {"mod": "pickle", "fn": "ul", "cls": "plain", "ops": [{"op": "one" if k == "load" else "loads", "file": f, **args_of(r)}]}
    ops = []
    again = r.random() < 0.5
    if r.random() < 0.1:
        ops += [{"op": "load"}]
    for i in range(r.choice([2, 2, 3]) if again else 1):
        if r.random() < 0.3:
            ops += [{"op": "pers", "v": r.choice(["fn", "fn", "int", None])}]
        n = r.choice([1, 1, 2, 3])
        d = [x for _ in range(n) for x in pickle_of(r, not again, not again)]
        last = not again
        ops += [{"op": "init", "file": file_of(r, cut(r, d) if last else d), **args_of(r)}]
        for _ in range(n + (r.random() < 0.2)):
            ops += [{"op": "load"}]
            if r.random() < 0.3:
                ops += [names_of(r) for _ in range(r.choice([1, 2, 3]))]
            if r.random() < 0.1:
                ops += [{"op": "pers", "v": r.choice(["fn", "int", None])}]
        if r.random() < 0.1:
            ops += [{"op": "call"}]
    ops += [{"op": "del"}]
    return {"mod": "pickle", "fn": "ul", "cls": r.choice(["plain", "plain", "meth", "meth", "prop", "long"]), "ops": ops}


def cut(r, d):
    return d[: r.randrange(len(d) + 1)] if r.random() < 0.12 else d


if __name__ == "__main__":
    common.main(gen_case, run_python)
