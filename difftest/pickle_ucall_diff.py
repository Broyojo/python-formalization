"""Difftest of the opcodes of the C unpickler that call something (Modules/_pickle.c): `lean/PyLean/Pickle/CU/Calls.lean`.

`_pickle.Unpickler.load()` with an overridden `find_class` that gives the objects of the case: with `extend`, only `append`,
only `add`, none of them, `__getattr__` that raises, `__setstate__`, a `__dict__` that is a property, classes with
`__new__` and `__init__`, with `__getinitargs__`, with a metaclass that raises, a type without `tp_new`, a function.
APPEND, APPENDS, ADDITEMS, BUILD, REDUCE, OBJ, INST, NEWOBJ, NEWOBJ_EX, EXT1, EXT2, EXT4 on right and wrong stacks. The int 6
makes a call raise; a dict that is set as an item grows while its items are taken. Compared: results, exceptions with
their texts, all calls with their arguments in order, if a key was interned, the objects afterwards and the extension cache.
"""

import _pickle
import copyreg
import json
import struct

import common
from pickle_uops_diff import File

KEYS = ["vkey", "wkey", "ykey"]


class Boom(Exception):
    pass


LOG = []


def log(*a):
    LOG.append(list(a))


def six(v):
    return type(v) is int and v == 6


class Exx:
    def extend(self, items):
        log("extend", show(items))
        if any(six(x) for x in items):
            raise Boom(1)


class Evv(list):
    """Not an exact list: `extend` is called."""

    extend = Exx.extend
    __hash__ = object.__hash__
    __eq__ = object.__eq__


def no_add(self, v):
    raise Boom(10)


# Not an exact set, but the items go in at once; so `add` is not called.
Avset = type("set", (set,), {"__slots__": (), "add": no_add})
Wnn = type("k" + "\u00e9" * 120, (), {})


class Akk:
    def append(self, v):
        log("append", show(v))
        if six(v):
            raise Boom(2)
        return self


class Avv:
    def add(self, v):
        log("add", show(v))
        if six(v):
            raise Boom(3)
        return self


class Zkk:
    def __getattr__(self, name):
        raise Boom(8)


class AtE:
    def __getattr__(self, name):
        raise AttributeError("mine")


class Wzz:
    def __setstate__(self, v):
        log("setstate", show(v))
        if six(v):
            raise Boom(4)
        return 5


class Ozz:
    pass


class Map:
    def __init__(self):
        self.grown = 0

    def __setitem__(self, k, v):
        log("set", show(k), show(v), type(k) is str and k in KEYS and k is KEYS[KEYS.index(k)])
        if six(v):
            raise Boom(7)
        if type(v) is dict and self.grown < 3:
            v[f"grown{self.grown}"] = self.grown
            self.grown += 1


class Hzz:
    def __hash__(self):
        log("hash")
        raise Boom(5)


def classes():
    """New classes for each case, because a pickle can set their attributes."""

    class Y0:
        def __new__(cls, *a, **k):
            log("new", cls.__name__, show(list(a))[1], [[show(x), show(y)] for x, y in k.items()])
            if a and six(a[0]):
                raise Boom(4)
            return object.__new__(cls)

        def __init__(self, *a, **k):
            log("init", show(list(a))[1], [[show(x), show(y)] for x, y in k.items()])

    class Yi(Y0):
        __getinitargs__ = None

    class Meta(type):
        def __getattr__(cls, name):
            if name == "__getinitargs__":
                raise Boom(3)
            raise AttributeError(name)

    class Hkk(Y0, metaclass=Meta):
        pass

    def fn(*a):
        log("call", show(list(a))[1])
        if a and six(a[0]):
            raise Boom(6)
        return a

    return [("fn", fn), ("Y0", Y0), ("Yi", Yi), ("Hkk", Hkk), ("Znew", type(iter([])))]


def show(v, path=()):
    if any(v is x for x in path):
        return ["rec"]
    t, p = type(v), (*path, v)
    if v is None:
        return ["none"]
    if t is int:
        return ["int", str(v)]
    if t is str:
        out = []
        for c in v:
            if out and out[-1][0] == ord(c):
                out[-1][1] += 1
            else:
                out.append([ord(c), 1])
        return ["str", out]
    if t in (tuple, list):
        return [t.__name__, [show(x, p) for x in v]]
    if t is frozenset:
        return ["frozenset"]
    if isinstance(v, set):
        return ["set", sorted((show(x, p) for x in v), key=lambda j: json.dumps(j, separators=(",", ":")))]
    if t is dict:
        return ["dict", [[show(a, p), show(b, p)] for a, b in v.items()]]
    if t is object:
        return ["other"]
    if isinstance(v, type):
        return ["type", v.__name__]
    if t.__name__ == "function":
        return ["fn"]
    return [t.__name__, [[show(a, p), show(b, p)] for a, b in object.__getattribute__(v, "__dict__").items()] if t is not DctT else [[show(a, p), show(b, p)] for a, b in v.set.items()]]


class DctT:
    """`__dict__` is a property here; attributes that are set go to `set`."""

    __slots__ = ("m", "set")

    def __init__(self):
        object.__setattr__(self, "m", Map())
        object.__setattr__(self, "set", {})

    __dict__ = property(lambda self: self.m)

    def __setattr__(self, k, v):
        self.set[k] = v


DctT.__name__ = "Dct"


class U(_pickle.Unpickler):
    def find_class(self, m, n):
        log("find", show(m), show(n))
        if n not in self.objs:
            raise Boom(9)
        return self.objs[n]


def result(f):
    try:
        v = f()
    except Boom as e:
        return {"exc": "user", "msg": e.args[0]}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": show(v)}


def entry(k):
    return {"bad": ("m", 5), "bad0": (5, "fn"), "one": ("m",), "three": ("m",) * 3, "list": []}.get(k, ("m", k))


def run_python(case):
    LOG.clear()
    objs = [("Znone", None), ("Exx", Exx()), ("Akk", Akk()), ("Avv", Avv()), ("Zno", object()), ("Zkk", Zkk()), ("AtE", AtE()), ("Wzz", Wzz()), ("Ozz", Ozz()), ("Dct", DctT()), ("Hzz", Hzz()), *classes(), ("Evv", Evv()), ("Avset", Avset()), ("Fzz", frozenset()), ("Wnn", Wnn())]
    u = U(File(bytes(case["data"])))
    u.objs = dict(objs)
    reg, cache = copyreg._inverted_registry, copyreg._extension_cache
    assert not reg and not cache
    try:
        for c, k in reversed(case["registry"]):
            reg[c] = entry(k)
        out = [result(u.load) for _ in range(case["loads_n"])]
        return {"ok": [out, list(LOG), [show(o) for _, o in objs], [[c, show(o)] for c, o in sorted(cache.items())]]}
    finally:
        reg.clear()
        cache.clear()


def name(r, names):
    return [0x63] + list(b"m\n" + r.choice(names).encode() + b"\n")


CODES = [1, 2, 255, 256, 65535, 65536, (1 << 31) - 1]
CLS = ["Y0", "Y0", "Yi", "Hkk", "Znew", "fn"]
TARGETS = ["Exx", "Akk", "Akk", "Avv", "Avv", "Zno", "Zkk", "AtE", "Wzz", "Ozz", "fn", "Y0", "Znone", "Evv", "Avset", "Avset", "Fzz", "Wnn"]


def text(s):
    return [0x8C, len(s)] + list(s.encode())


def dict_of(r, strs=False):
    k = r.random()
    out = [0x7D]
    own = k < 0.3
    if own:
        out += [0x71, 9]
    if k < 0.9:
        out += [0x28]
        for _ in range(r.choice([0, 1, 2, 3])):
            out += text(r.choice(KEYS)) if strs or r.random() < 0.85 else [0x4B, r.choice([5, 6, 7])]
            out += [0x68, 9] if own and r.random() < 0.5 else atom(r)
        out += [0x75]
    return out


def atom(r):
    return r.choice([[0x4E], [0x4B, 5], [0x4B, 5], [0x4B, 6], [0x4B, 7], text("vkey"), text("x"), [0x29], [0x5D]])


def value(r):
    k = r.random()
    if k < 0.6:
        return atom(r)
    if k < 0.7:
        return dict_of(r)
    if k < 0.8:
        return atom(r) + atom(r) + [0x86]
    if k < 0.85:
        return [0x8F]
    return name(r, ["Hzz", "Ozz", "fn", "Y0", "Exx", "Wnn"])


def values(r):
    return [x for _ in range(r.choice([0, 1, 1, 2, 3, 5])) for x in value(r)]


def tup(r):
    return [0x28] + values(r) + [0x74]


def target(r):
    k = r.random()
    return [0x5D] if k < 0.2 else [0x8F] if k < 0.35 else atom(r) if k < 0.4 else [0x7D] if k < 0.43 else name(r, TARGETS)


def state(r):
    k = r.random()
    part = lambda: dict_of(r) if r.random() < 0.8 else r.choice([[0x4E], [0x4B, 5], [0x5D]])
    return part() if k < 0.5 else part() + part() + [0x86] if k < 0.85 else part() + [0x85] if k < 0.9 else value(r)


def group(r):
    k = r.choice(["a", "e", "e", "add", "add", "b", "b", "b", "R", "R", "o", "o", "i", "i", "new", "new", "newx", "newx", "ext", "ext", "mix"])
    if k == "a":
        return target(r) + value(r) + [0x61]
    if k == "e":
        return target(r) + [0x28] + values(r) + [0x65]
    if k == "add":
        return target(r) + [0x28] + values(r) + [0x90]
    if k == "b":
        return name(r, ["Ozz", "Ozz", "Dct", "Dct", "Dct", "Wzz", "Zkk", "AtE", "Zno", "fn", "Y0", "Znew"]) + state(r) + [0x62] if r.random() < 0.9 else atom(r) + state(r) + [0x62]
    if k == "R":
        return name(r, CLS + ["fn", "fn", "Ozz"]) + (tup(r) if r.random() < 0.85 else value(r)) + [0x52]
    if k == "o":
        return [0x28] + (name(r, CLS + ["Ozz"]) if r.random() < 0.9 else atom(r)) + values(r) + [0x6F] if r.random() < 0.95 else [0x28, 0x6F]
    if k == "i":
        n = r.choice(CLS + ["Ozz", "nowe", "\u00e9", ""]).encode("latin-1")
        return [0x28] + values(r) + [0x69] + list(r.choice([b"m", b"m", b"m", b"m", b"m", b"\xff", b""]) + b"\n" + n + b"\n")
    if k in ("new", "newx"):
        c = name(r, ["Y0", "Y0", "Y0", "Yi", "Hkk", "Znew", "fn", "Ozz", "Wnn"]) if r.random() < 0.95 else atom(r)
        a = tup(r) if r.random() < 0.85 else value(r)
        return c + a + ([0x81] if k == "new" else (dict_of(r, True) if r.random() < 0.85 else value(r)) + [0x92])
    if k == "ext":
        n = r.choice([1, 1, 2, 4])
        c = r.choice([0, *CODES, *CODES, *CODES])
        b = struct.pack("<I", c)[:n] if r.random() < 0.95 or n < 4 else struct.pack("<I", r.choice([1 << 31, (1 << 32) - 1]))
        return [{1: 0x82, 2: 0x83, 4: 0x84}[n], *b]
    # Wrong stacks
    return r.choice([atom(r), [0x28], [0x30], [0x31], [0x32]]) + [r.choice([0x61, 0x65, 0x90, 0x62, 0x52, 0x6F, 0x81, 0x92])]


def gen_case(r):
    d = []
    for _ in range(r.choice([1, 1, 2, 3])):
        if r.random() < 0.1:
            d += [0x4E, 0x28]
        for _ in range(r.choice([1, 1, 2, 3])):
            d += group(r)
        d += [0x2E]
    if r.random() < 0.08:
        d = d[: r.randrange(len(d) + 1)]
    return {
        "mod": "pickle",
        "fn": "uc",
        "data": d,
        "registry": [[c, r.choice(["fn", "fn", "Y0", "Exx", "nowe", "bad", "bad0", "one", "three", "list"])] for c in CODES if r.random() < 0.8],
        "loads_n": r.choice([1, 2, 3]),
    }


if __name__ == "__main__":
    common.main(gen_case, run_python)
