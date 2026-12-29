"""Difftest of the C pickler (Modules/_pickle.c) over a user file and callbacks: `lean/PyLean/Pickle/CW/`.

A case is a heap of objects, a script for the callbacks and a list of operations on one `_pickle.Pickler`
(a subclass `P`): `__init__` (also a second one, and one that fails), `dump`, the memo and its proxy, `persistent_id`,
`fast`, `bin`, `dispatch_table`, other attributes, `__sizeof__`, the memo of a second pickler `q` which gets and gives copies, and `pickle.dump` and `pickle.dumps` of the C module. Every call of `write`
(the bytes, and whether the argument is the pickled object itself), of the hooks, reducers and iterators is logged.
Callbacks may raise, change lists, dicts, sets and bytearrays, `fast`, `bin` and the memo, and call `dump` again.
Objects may have a `__repr__` or a `__class__` that raises, `K` may have a metaclass, and `P` or its base may define `__getattr__` or `__getattribute__`.
The tables of sets are read from memory, since the C code goes through them by place.
The model gets the objects as numbers; the driver says which object it sees by its identity.
"""

import _compat_pickle
import _pickle
import copyreg
import ctypes
import json
import re
import struct
import sys
import types

import common

MOD = "".join(["m", ""])
M = types.ModuleType("m")
sys.modules["m"] = M


LONG = "m." + "L" * 230  # the name of the type of a __qualname__ that is no str
LONGMOD = "nomod" + "d" * 250


def table(x, index):
    """The slots of a set: PyObject_HEAD, fill, used, mask, table; an entry is a key and a hash"""
    mask = ctypes.c_ssize_t.from_address(id(x) + 32).value
    at = ctypes.c_void_p.from_address(id(x) + 40).value
    return [index.get(ctypes.c_void_p.from_address(at + 16 * i).value) for i in range(mask + 1)]


class Boom(Exception):
    pass


class PErr(Exception):
    """Carries the text the way the model does."""


def text(e):
    m = str(e.args[0]) if type(e) is KeyError else str(e)
    m = re.sub(r"\bat 0x[0-9a-f]+", "at 0x?", m)
    return "\x01".join([m] + [re.sub(r"\bat 0x[0-9a-f]+", "at 0x?", x) for x in getattr(e, "__notes__", [])])


WORLD = [None]


def dumping(f):
    """`result(f)` with the tables of the case"""
    undo = WORLD[0].patch()
    try:
        return result(f)
    finally:
        WORLD[0].unpatch(undo)


def result(f):
    try:
        return {"ok": f()}
    except RecursionError:
        raise  # to run_python
    except Exception as e:
        return {"exc": type(e).__name__, "msg": text(e)}


def rle(b):
    out = []
    for x in bytes(b):
        if out and out[-1][0] == x:
            out[-1][1] += 1
        else:
            out.append([x, 1])
    return out


def unrle(l):
    return b"".join(bytes([x]) * n for x, n in l)


class Raw:
    """Something with `__index__` and nothing else."""

    def __init__(self, v):
        self.v = v

    def __index__(self):
        if self.v == "raise":
            raise Boom("index")
        return self.v


class Truth:
    def __init__(self, v):
        self.v = v

    def __bool__(self):
        if self.v == "raise":
            raise Boom("bool")
        return self.v


class World:
    def __init__(self, case):
        self.case, self.script, self.log = case, case["script"], []
        self.writes = self.pids = 0
        self.p = None
        self.in_module = False
        self.keep = []
        self.ticks = {}
        self.hooked = False
        case["slots"] = []
        world = self
        flags = case["glob"]["meta"]
        spec = lambda x: case["objs"][world.index[id(x)]]

        class Meta(type):
            def __repr__(cls):
                if flags["rep"]:
                    raise Boom("mrepr")
                return type.__repr__(cls)

            def __getattribute__(cls, n):
                if n == "__qualname__" and flags["qual"]:
                    if flags["qual"] == "raise":
                        raise Boom("qual")
                    if flags["qual"] == "hide":
                        raise AttributeError(n)
                    return Odd()
                return super().__getattribute__(n)

        class Odd:
            pass

        Odd.__module__, Odd.__qualname__ = LONG.split(".")
        Meta.__module__, Meta.__qualname__ = MOD, "Meta"

        class K(metaclass=Meta if flags else type):
            def __hash__(self):
                return object.__getattribute__(self, "_h")

            def __repr__(self):
                if spec(self).get("rep"):
                    raise Boom("repr")
                return object.__repr__(self)

            def __getattribute__(self, n):
                if n in ("__reduce_ex__", "__reduce__"):
                    f = spec(self).get(n)
                    if f == "raise":
                        raise Boom("lookup")
                    if f == "hide":
                        raise AttributeError(n)
                return object.__getattribute__(self, n)

            @property
            def __class__(self):
                f = spec(self).get("cls")
                if f == "raise":
                    raise Boom("class")
                if f == "attr":
                    raise AttributeError("class")
                return K if f is None else world.ref(f)

            def __reduce__(self, *a):
                world.tick("rd", self, *a)
                return world.value(world.index[id(self)], "rex")

            def __reduce_ex__(self, proto):
                i = world.index[id(self)]
                world.tick("rex", self, proto)
                return world.value(i, "rex")

        g = self.glob = case["glob"]
        K.__module__ = MOD if g["kmod"] == "m" else g["kmod"]
        K.__qualname__ = K.__name__ = "K"

        def F():
            pass

        fm = next((s["mod"] for s in case["objs"] if s["k"] == "fn"), "m")
        F.__module__ = MOD if fm == "m" else fm
        F.__qualname__ = F.__name__ = "F"
        self.K, self.F = K, F
        for x in [x for x in vars(M) if not x.startswith("__")]:
            delattr(M, x)

        def N(cls):
            pass

        N.__module__ = MOD
        N.__qualname__ = N.__name__ = "N"
        M.K, M.N = K, N
        if any(s["k"] == "fn" for s in case["objs"]):
            M.F = F
        self.build(case["objs"])
        self.dtab = {K: self.dt}

    def build(self, specs):
        n = len(specs)
        o = [None] * n
        todo = []
        for i, s in enumerate(specs):
            k = s["k"]
            if k == "bool":
                o[i] = s["v"]
            elif k == "float":
                o[i] = struct.unpack("<d", s["bits"].to_bytes(8, "little"))[0]
            elif k == "str":
                o[i] = "".join(map(chr, s["cps"]))
            elif k == "bytes":
                o[i] = unrle(s["data"])
            elif k == "bytearray":
                o[i] = bytearray(unrle(s["data"]))
            elif k == "list":
                o[i] = []
            elif k == "dict":
                o[i] = {}
            elif k == "set":
                o[i] = set(o[x] for x in s.setdefault("ins", s["items"]))
                s["items"] = [next(j for j in s["ins"] if o[j] is x) for x in o[i]]
                s["slots"] = table(o[i], {id(o[j]): j for j in s["ins"]})
            elif k == "frozenset":
                o[i] = frozenset(o[x] for x in s.setdefault("ins", s["items"]))
                s["items"] = [next(j for j in s["ins"] if o[j] is x) for x in o[i]]
                s["slots"] = table(o[i], {id(o[j]): j for j in s["ins"]})
            elif k == "tuple":
                o[i] = tuple(o[x] for x in s["items"])
            elif k == "buffer":
                d = unrle(s["data"])
                src = d if s["ro"] else bytearray(d)
                if not s["contig"]:
                    src = memoryview(bytes(8) if s["ro"] else bytearray(8))[::2]
                self.keep.append(src)
                o[i] = _pickle.PickleBuffer(src)
                if s["released"]:
                    o[i].release()
            elif k == "cls":
                o[i] = self.K
            elif k == "nonetype":
                o[i] = type(None)
            elif k == "fn":
                o[i] = self.F
            elif k == "inst":
                o[i] = object.__new__(self.K)
                o[i]._h = 1000003 * (i + 1)
        for i, s in enumerate(specs):
            if s["k"] == "list":
                o[i].extend(o[x] for x in s["items"])
            elif s["k"] == "dict":
                for a, b in s["items"]:
                    o[i][o[a]] = o[b]
        self.o = o
        self.index = {id(x): i for i, x in enumerate(o)}
        for i, s in enumerate(specs):
            if s["k"] in ("cls", "fn", "inst"):
                h = types.SimpleNamespace(**{"B": o[i], "_A%d__p" % i: o[i], "__q__": o[i]})
                h.C = h
                for n, x in (("G", o[i]), ("\xc9", o[i]), ("A", h), ("W", Raw)):
                    setattr(M, n + str(i), x)
        self.K.__new__ = staticmethod(M.N)
        self.names = {}

    def name(self, x):
        i = self.index.get(id(x))
        if i is not None:
            return str(i)
        if isinstance(x, type) or type(x) is types.BuiltinFunctionType:
            return "T:" + x.__name__
        return "()" if type(x) is tuple and x == () else "tmp"

    def tick(self, key, x, *more):
        n = self.name(x)
        self.log.append([key, n, *more])
        self.ticks[key, n] = self.ticks.get((key, n), 0) + 1
        if self.ticks[key, n] > 60:
            raise RecursionError

    def acts(self, j):
        o = self.o
        for a in j.get("do", []):
            k = a[0]
            if k == "raise":
                raise Boom("cb")
            elif k == "append":
                o[a[1]].append(o[a[2]])
            elif k in ("clear", "dclear", "sclear"):
                o[a[1]].clear()
            elif k == "pop":
                if o[a[1]]:
                    o[a[1]].pop()
            elif k == "dset":
                o[a[1]][o[a[2]]] = o[a[3]]
            elif k == "ddel":
                o[a[1]].pop(o[a[2]], None)
            elif k == "sadd":
                o[a[1]].add(o[a[2]])
                self.case["slots"].append(table(o[a[1]], self.index))
            elif k == "sdel":
                o[a[1]].discard(o[a[2]])
            elif k == "bclear":
                o[a[1]][:] = b"zzz"
            elif self.in_module:
                pass
            elif k == "fast":
                self.p.fast = a[1]
            elif k == "bin":
                self.p.bin = a[1]
            elif k == "clearmemo":
                self.p.clear_memo()
            elif k == "redump":
                try:
                    self.p.dump(None)
                except RuntimeError as e:
                    self.log.append(["nested", str(e)])

    def write(self, b):
        x = ["w", rle(b)]
        if type(b) is not bytes or id(b) in self.index:
            x.append(self.name(b))
        self.log.append(x)
        j = self.script["write"].get(str(self.writes), {})
        self.writes += 1
        self.acts(j)
        return 3

    def pid(self, x):
        self.log.append(["pid", self.name(x)])
        j = self.script["pid"].get(str(self.pids), {})
        self.pids += 1
        self.acts(j)
        r = j.get("ret")
        return None if r is None else self.o[r]

    def override(self, x):
        self.tick("red", x)
        i = self.index.get(id(x))
        return NotImplemented if i is None else self.value(i, "red")

    def dt(self, x):
        self.tick("dt", x)
        return self.value(self.index[id(x)], "dt")

    def cb(self, x):
        self.log.append(["cb", self.name(x)])
        j = self.script["cb"].get(str(self.index[id(x)]), {})
        self.acts(j)
        r = j.get("ret")
        return Truth(r) if r is not None else None

    def iterate(self, j):
        if j is None:
            return None
        world = self

        class It:
            i = 0

            def __iter__(self):
                return self

            def __next__(self):
                i, self.i = self.i, self.i + 1
                world.log.append(["next", i])
                if j.get("raise") == i:
                    raise Boom("next")
                if i >= len(j["items"]):
                    raise StopIteration
                x = j["items"][i]
                if type(x) is int:
                    return world.o[x]
                return 5 if x is None else tuple(world.o[y] for y in x)

        return It()

    def ref(self, x):
        """An object of a reducer's answer"""
        if type(x) is str:
            return {"K": self.K, "bytearray": bytearray, "newobj": copyreg.__newobj__, "newobj_ex": copyreg.__newobj_ex__, "NoneType": type(None)}[x]
        return None if x is None else self.o[x]

    def patch(self):
        """Fills the tables that the C pickler asks for names, and `sys.modules`."""
        g, undo = self.glob, []

        def put(d, k, v):
            undo.append((d, k))
            d[k] = v

        for n, c in g["ext"]:
            put(copyreg._extension_registry, (MOD, "".join(map(chr, n))), c)
        for n, v in g["names"]:
            put(_compat_pickle.REVERSE_NAME_MAPPING, (MOD, "".join(map(chr, n))), tuple(v) if type(v) is list else v)
        if g["imports"] is not None:
            v = g["imports"]
            put(_compat_pickle.REVERSE_IMPORT_MAPPING, MOD, tuple(v) if type(v) is list else v)
        if g["mods"]:
            world = self

            class Mod:
                def __init__(self, name, kind):
                    object.__getattribute__(self, "__dict__").update(_n=name, _k=kind)

                def __getattribute__(self, a):
                    d = object.__getattribute__(self, "__dict__")
                    world.log.append(["get", d["_n"], list(map(ord, a))])
                    if d["_k"] == "raise":
                        raise Boom("get")
                    if d["_k"] == "wrong":
                        return Raw
                    raise AttributeError(a)

            class Mods:
                def __init__(self, l):
                    self.l = l

                def get(self, n, default=None):
                    return real.get(n, default)

                def __contains__(self, n):
                    return n in real

                def __iter__(self):
                    return iter([n for n, _ in self.l])

                def __getitem__(self, n):
                    world.log.append(["mod", n])
                    x = dict(self.l)[n]
                    if x == "getraise":
                        raise Boom("mods")
                    return x

            real = sys.modules
            l = [(MOD if n == "m" else n, None if k == "None" else M if k == "M" else k if k == "getraise" else Mod(n, k)) for n, k in g["mods"]["entries"]]
            sys.modules = dict(l) if g["mods"]["exact"] else Mods(l)
            undo.append((None, real))
        return undo

    def unpatch(self, undo):
        for d, k in undo:
            if d is None:
                sys.modules = k
            else:
                del d[k]

    def value(self, i, key):
        j = self.script[key].get(str(i), {"k": "ni"})
        k = j["k"]
        if k == "raise":
            raise Boom(key)
        if k == "ni":
            return NotImplemented if key == "red" else 5
        if k == "str":
            r = self.names.get((i, key))
            if r is None:
                r = self.names[(i, key)] = "".join(map(chr, j["name"] + [0x2603]))[:-1]
            return r
        if k == "tuple":
            a = j["args"]
            it = [self.iterate(j.get(k)) if type(j.get(k)) is dict else self.ref(j.get(k)) for k in ("li", "di")]
            r = (self.ref(j["f"]), tuple(map(self.ref, a)) if type(a) is list else self.ref(a), self.ref(j.get("state")), *it, self.ref(j.get("set")), None)
            return r[:j["len"]]
        return 5


def make_file(w, how):
    class File:
        def write(self, b):
            return w.write(b)

    class No:
        pass

    class Bad:
        @property
        def write(self):
            raise Boom("attr")

    return {"ok": File, "nowrite": No, "raise": Bad}[how]()


def run_python(case):
    """Where the C stack ends is not modelled: a pickle without end gives "deep" on both sides, as soon as a reducer is called for the 61st time with one object (nothing else can go on for ever)."""
    try:
        return run(case)
    except RecursionError:
        return {"ok": {"res": "deep"}}


def run(case):
    w = World(case)
    WORLD[0] = w
    d = {}
    if case["clspid"]:
        d["persistent_id"] = lambda self, x: w.pid(x)
    if case["clsred"]:
        d["reducer_override"] = lambda self, x: w.override(x)
    slot = _pickle.Pickler.dispatch_table

    def dt_property(self):
        if not w.hooked or case["clsdt"] == "attr":
            raise AttributeError("ga")
        if case["clsdt"].startswith("set"):
            slot.__set__(self, w.dtab)
        if case["clsdt"].endswith("raise"):
            raise Boom("dtl")
        if case["clsdt"] == "setattr":
            raise AttributeError("ga")
        return w.dtab

    if case["clsdt"] is True:
        d["dispatch_table"] = w.dtab
    elif case["clsdt"]:
        d["dispatch_table"] = property(dt_property)
    via, b, m = case["via"], {}, {}
    if via:
        def defined(self, n):
            if w.hooked and n in via["names"]:
                w.log.append(["ga", n])
                a = via["names"][n]
                if a == "has":
                    return {"persistent_id": hook, "reducer_override": w.override, "dispatch_table": w.dtab}[n]
                if a == "boom":
                    raise Boom("ga")
                raise AttributeError("ga")
            if via["kind"] == "__getattr__":
                raise AttributeError("ga")
            return _pickle.Pickler.__getattribute__(self, n)

        {"P": d, "B": b, "M": m}[via["where"]][via["kind"]] = defined
    hook = lambda x: w.pid(x)
    B = type("B", (_pickle.Pickler,), b)
    M = type("M", (), m)  # a mixin behind Pickler in the MRO
    P = type("P", (B, M), d)
    p = w.p = P.__new__(P)
    fresh_p = P(make_file(w, "ok"), 4)
    keep = w.script, w.log
    w.script, w.log = {"write": {}, "pid": {}}, []
    fresh_p.dump(None)
    w.script, w.log = keep
    w.writes = w.pids = 0
    base = fresh_p.__sizeof__()
    q = _pickle.Pickler(make_file(w, "ok"))
    others = {7: hook, 8: None, 9: fresh_p.persistent_id if not case["clspid"] else q.persistent_id, 10: _pickle.Pickler.persistent_id.__get__(p)}
    has = fresh = half = False
    out = []

    def proto(j):
        if type(j) is not dict:
            return j
        return object() if j["idx"] == "none" else Raw(j["idx"])

    def memo(d):
        assert all(k == id(v[1]) for k, v in d.items())
        return sorted([v[0], w.name(v[1])] for v in d.values())

    for op in case["ops"]:
        k, was, fresh = op["op"], fresh, False
        r = None
        w.hooked = k in ("init", "dump")
        if k == "init":
            r = result(lambda: p.__init__(make_file(w, op["file"]), proto(op["proto"]), fix_imports=op["fix"],
                                          buffer_callback=w.cb if op["cb"] else None))
            has = "ok" in r or r["msg"] in ("dtl", "ga")  # the lookup of dispatch_table comes last
            half = r.get("msg") == "buffer_callback needs protocol >= 5"
        elif k == "dump" and half:
            r = "skip"  # an __init__ that failed at its last argument leaves a pickler that must not be used
        elif k == "dump":
            r = dumping(lambda: p.dump(w.o[op["o"]]))
            fresh = "ok" in r
        elif k in ("mdump", "mdumps"):
            w.in_module = True
            kw = dict(fix_imports=op["fix"], buffer_callback=w.cb if op["cb"] else None)
            if k == "mdump":
                r = dumping(lambda: _pickle.dump(w.o[op["o"]], make_file(w, op["file"]), proto(op["proto"]), **kw))
            else:
                r = dumping(lambda: rle(_pickle.dumps(w.o[op["o"]], proto(op["proto"]), **kw)))
            w.in_module = False
        elif k == "setpid":
            if op["v"] is None:
                r = result(lambda: delattr(p, "persistent_id"))
            else:
                r = result(lambda: setattr(p, "persistent_id", others[op["v"]]))
        elif k == "getpid":
            x = p.persistent_id
            r = {"ok": next((v for v in others if x is others[v]), 7 if case["clspid"] else 99)}
            assert r["ok"] < 90 and not case["clspid"] or x is None or x is hook or x.__self__ is p or r["ok"] == 9
        elif k == "clspid":
            r = {"ok": _pickle.Pickler.persistent_id(p, w)}
        elif k == "setfast":
            p.fast = op["v"]
        elif k == "setbin":
            p.bin = op["v"]
        elif k == "setdt":
            p.dispatch_table = w.dtab
        elif k == "setx":
            r = result(lambda: setattr(p, op["n"], op["v"]))
        elif k == "getx":
            r = result(lambda: getattr(p, op["n"]))
        elif k == "delx":
            r = result(lambda: delattr(p, op["n"]))
        elif k == "qclear":
            q.clear_memo()
        elif not has:
            r = "skip"
        elif k == "clear":
            r = result(p.clear_memo)
        elif k == "pclear":
            r = result(p.memo.clear)
        elif k == "copy":
            r = {"ok": memo(p.memo.copy())}
        elif k == "reduce":
            x = p.memo.__reduce__()
            assert type(x) is tuple and len(x) == 2 and type(x[1]) is tuple
            r = {"ok": [x[0].__name__] + [memo(y) for y in x[1]]}
        elif k == "sizeof":
            r = "skip"
            if was:
                n, rest = divmod(p.__sizeof__() - base, 16)
                assert rest == 0
                r = {"ok": n + 8}
        elif k == "setmemo":
            how = op["how"]
            vals = {i: ((5 if i % 2 else (0, None, None)) if v is None else ("x" if v[0] is None else v[0], w.o[v[1]]))
                    for i, v in enumerate(op["vals"])}
            if how == "delete":
                r = result(lambda: delattr(p, "memo"))
            else:
                if how == "q":
                    try:
                        q.memo = vals
                    except Exception:
                        q.memo = {}
                v = {"self": lambda: p.memo, "qset": lambda: p.memo, "q": lambda: q.memo, "qq": lambda: q.memo, "dict": lambda: vals,
                     "other": lambda: type(op["name"], (), {})()}[how]()
                r = result(lambda: setattr(q if how == "qset" else p, "memo", v))
        out.append([k, r, p.fast, p.bin])
    if has:
        out.append(memo(p.memo.copy()))
    out.append(memo(q.memo.copy()))
    return {"ok": {"res": out, "log": w.log}}


FLOATS = [0.0, -0.0, 1.0, 1.5, -2.25, 0.1, 1e16, 1e-5, 5e-324, 1.7976931348623157e308, float("inf"), float("-inf"), float("nan"), 123456789.125]
CPS = [0, 9, 10, 13, 0x1a, 0x20, 0x41, 0x61, 0x5c, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x7ff, 0x800, 0xd800, 0xdfff, 0xffff, 0x10000, 0x1f600, 0x10ffff]


def gen_data(r):
    k = r.random()
    if k < 0.12:
        return []
    if k < 0.75:
        return [[r.randrange(256), r.choice([1, 2, 3])] for _ in range(r.randrange(2, 5))]
    if k < 0.9:
        return [[r.randrange(256), r.choice([254, 255, 256, 257])]]
    return [[r.randrange(256), r.choice([30000, 65520, 65532, 65535, 65536, 65537, 70000])]]


def gen_inst(r, n):
    s = {"k": "inst", "rep": r.random() < 0.15}
    if r.random() < 0.15:
        s["cls"] = r.choice(["raise", "attr", "bytearray", r.randrange(n), r.randrange(n)])
    if r.random() < 0.2:
        s["__reduce_ex__"] = r.choice(["hide", "hide", "hide", "raise"])
        s["__reduce__"] = r.choice([None, None, "hide", "raise"])
    return s


def gen_objs(r):
    objs = [{"k": "none"}, {"k": "bool", "v": True}]
    hashable = [0, 1]
    once = set()

    def add(s, h=False):
        if h:
            hashable.append(len(objs))
        objs.append(s)

    for _ in range(r.randrange(2, 9)):
        k = r.choice(["float", "str", "str", "bytes", "bytearray", "tuple", "frozenset", "buffer", "list", "list", "dict", "set", "inst", "cls", "fn", "nonetype"])
        n = len(objs)
        if k in ("cls", "fn", "nonetype"):
            if k in once:
                continue
            once.add(k)
            add({"k": k})
        elif k == "float":
            b = struct.unpack("<Q", struct.pack("<d", r.choice(FLOATS)))[0] if r.random() < 0.7 else r.getrandbits(64)
            if r.random() < 0.1:
                b = 0x7ff0000000000000 | r.getrandbits(52) | r.getrandbits(1) << 63
            add({"k": k, "bits": b, "repr": repr(struct.unpack("<d", b.to_bytes(8, "little"))[0])})
        elif k == "str":
            c = [r.choice(CPS) for _ in range(r.choice([0, 2, 3, 4, 6, 130]))]
            if r.random() < 0.05:
                c = [0x61] * r.choice([255, 256, 65535, 65536])
            if not c and "s" in once:
                continue
            if not c:
                once.add("s")
            s = "".join(map(chr, c))
            add({"k": k, "cps": c, "repr": repr(s)}, h=len(c) < 200)
        elif k in ("bytes", "bytearray"):
            d = gen_data(r)
            if k == "bytes":
                if not d and "b" in once:
                    continue
                if not d:
                    once.add("b")
            add({"k": k, "data": d, "repr": repr(unrle(d)) if k == "bytes" and sum(x[1] for x in d) < 300 else "?"})
        elif k == "buffer":
            c = r.random() < 0.85
            ro = r.random() < 0.5
            add({"k": k, "contig": c, "ro": ro, "released": r.random() < 0.08, "data": gen_data(r) if c else [[0, 4]]})
        elif k == "tuple":
            it = [r.randrange(n) for _ in range(r.choice([0, 1, 2, 3, 4, 5]))]
            if not it and "t" in once:
                continue
            if not it:
                once.add("t")
            add({"k": k, "items": it})
        elif k == "frozenset":
            it = pick(r, objs, hashable, n)
            if not it and "f" in once:
                continue
            if not it:
                once.add("f")
            add({"k": k, "items": it})
        elif k == "set":
            add({"k": k, "items": pick(r, objs, hashable, n)})
        elif k == "list":
            add({"k": k, "items": [], "todo": True})
        elif k == "dict":
            add({"k": k, "items": [], "todo": True})
        elif k == "inst":
            add(gen_inst(r, n), h=True)
    n = len(objs)
    for s in objs:
        if s.pop("todo", False):
            if s["k"] == "list":
                m = r.choice([0, 1, 1, 2, 2, 3, 5])
                s["items"] = [r.randrange(n) for _ in range(m)]
                if r.random() < 0.02:
                    one = r.randrange(n)
                    one = 1 if len(str(objs[one].get("cps"))) > 999 or sum(x[1] for x in objs[one].get("data", [])) > 999 else one  # 400 times 64 KiB take minutes in the model
                    s["items"] = [r.choice([0, 0, 0, 1, one]) for _ in range(5)] * r.choice([200, 400]) + [0] * r.choice([0, 1, 2])
            else:
                s["items"] = [[a, r.randrange(n)] for a in pick(r, objs, hashable, n)]
    if r.random() < 0.06:  # deep, and perhaps a cycle
        d = r.choice([47, 48, 49, 50, 51, 60])
        b = len(objs)
        for i in range(d):
            objs.append({"k": "list", "items": [b + i + 1]})
        objs.append({"k": "list", "items": [r.choice([0, b, b + d - 1, b + d])]})
    if r.random() < 0.01:
        b = len(objs)
        m = r.choice([999, 1000, 1001, 1002])
        for i in range(m):
            objs.append({"k": "float", "bits": struct.unpack("<Q", struct.pack("<d", float(i)))[0], "repr": repr(float(i))})
        objs.append({"k": "dict", "items": [[b + i, 0] for i in range(m)]})
        objs.append({"k": "set", "items": [b + i for i in range(m)]})
        objs.append({"k": "frozenset", "items": [b + i for i in range(m)]})
    return objs, hashable


def key(objs, i):
    s = objs[i]
    return (s["k"], str(s.get("v")), str(s.get("cps")), i if s["k"] in ("inst", "float") else 0)


def pick(r, objs, hashable, n):
    out, seen = [], set()
    for _ in range(r.choice([0, 1, 1, 2, 3, 4])):
        i = r.choice(hashable)
        if key(objs, i) not in seen:
            seen.add(key(objs, i))
            out.append(i)
    return out


def gen_acts(r, objs, hashable):
    by = lambda k: [i for i, s in enumerate(objs) if s["k"] == k]
    out = []
    for _ in range(r.choice([0, 1, 1, 1, 2])):
        k = r.choice(["raise", "append", "append", "clear", "pop", "dset", "dclear", "ddel", "sclear", "sadd", "sadd", "sdel", "bclear", "fast", "bin", "clearmemo", "redump"])
        t = by({"append": "list", "clear": "list", "pop": "list", "dset": "dict", "dclear": "dict", "ddel": "dict", "sclear": "set", "sadd": "set", "sdel": "set", "bclear": "bytearray"}.get(k, "none"))
        if not t:
            continue
        x = r.choice(t)
        if k == "append":
            out.append([k, x, r.randrange(2)])
        elif k == "dset":
            have = {key(objs, a) for a, _ in objs[x]["items"]}
            new = [h for h in hashable if key(objs, h) not in have]
            if new and not any(a[0] in ("dset", "ddel", "dclear") for a in out):
                out.append([k, x, r.choice(new), r.randrange(2)])
        elif k == "ddel":
            if objs[x]["items"] and not any(a[0] in ("dset", "ddel", "dclear") for a in out):
                out.append([k, x, r.choice(objs[x]["items"])[0]])
        elif k == "sadd":
            out.append([k, x, r.choice(hashable)])
        elif k == "sdel":
            if objs[x]["items"]:
                out.append([k, x, r.choice(objs[x]["items"])])
        elif k in ("fast", "bin"):
            out.append([k, r.choice([0, 1, 1, -1, 7])])
        elif k in ("clearmemo", "redump", "raise"):
            out.append([k])
        else:
            out.append([k, x])
    return out


def gen_name(r, i):
    return r.choice(["G%d"] * 6 + ["A%d.B"] * 2 + ["A%d.__p"] * 2 + ["A%d.C.C.B", "A%d.C.__p", "__A%d.__p", "A%d.__q__", "\xc9%d", "A%d.<locals>.x", "<locals>%d", "W%d", "nope%d", "A%d.nope", "A%d.C.nope.x", "A%d..B", ".G%d"]) % i


def gen_glob(r, objs):
    names = ["K", "F"] + [n for i, s in enumerate(objs) if s["k"] in ("inst", "cls", "fn") for n in ("G%d" % i, "G%d" % i, "A%d.B" % i, "A%d" % i, "A%d._A%d__p" % (i, i))]
    names = [list(map(ord, n)) for n in names]
    g = {"ext": [], "names": [], "imports": None, "mods": None, "kmod": r.choice(["m"] * 12 + [None, None, "nomod", LONGMOD]), "long": LONGMOD, "meta": None}
    if r.random() < 0.15:
        g["meta"] = {"rep": r.random() < 0.3, "qual": r.choice([None, None, "hide", "obj", "raise"])}
    if r.random() < 0.15:
        g["ext"] = [[n, r.choice([1, 255, 256, 65535, 65536, 2**31 - 1, 0, -1, 2**31, 2**70, "x"])] for n in uniq(r, names)]
    if r.random() < 0.15:
        g["names"] = [[n, r.choice([["pym", "PyG"], ["pym", "PyG"], ["pym", 5], [5, "x"], 5, "x", ["p\xe9", "x"]])] for n in uniq(r, names)]
    if r.random() < 0.15:
        g["imports"] = r.choice(["mm2", "mm2", "m\xe9", 5, ["a", "b"]])
    for s in objs:
        if s["k"] == "fn":
            s["mod"] = r.choice(["m"] * 4 + [None, None, "nomod", LONGMOD])
    if g["kmod"] is None or any(s["k"] == "fn" and s["mod"] is None for s in objs) or r.random() < 0.05:
        l = [[n, r.choice(["None", "other", "other", "wrong", "raise" if r.random() < 0.3 else "other", "M"])] for n in r.sample(["__main__", "__mp_main__", "n1", "n2", "n3"], r.choice([0, 1, 2, 3, 5]))]
        if r.random() < 0.8:
            l.insert(r.randrange(len(l) + 1), ["m", "M"])
        exact = r.random() < 0.5
        if not exact and l and r.random() < 0.15:
            r.choice(l)[1] = "getraise"
        g["mods"] = {"exact": exact, "entries": l}
    return g


def uniq(r, names):
    return [n for i, n in enumerate(names) if n not in names[:i] and r.random() < 0.7]


def gen_value(r, objs, i, red):
    n = len(objs)
    k = r.choice((["ni"] * 4 if red else []) + ["str", "str", "tuple", "tuple", "tuple", "tuple", "bad", "raise"])
    if k == "str":
        return {"k": k, "name": list(map(ord, gen_name(r, i)))}
    if k != "tuple":
        return {"k": k}
    f = r.choice(["bytearray"] * 5 + ["newobj"] * 3 + ["newobj_ex"] * 3 + [r.randrange(n)])
    if f == "newobj" and r.random() < 0.9:
        a = [r.choice(["K"] * 6 + [r.randrange(n), "bytearray"])] + [r.randrange(n) for _ in range(r.choice([0, 1, 2]))]
    elif f == "newobj_ex" and r.random() < 0.9:
        of = lambda k: r.choice([i for i, s in enumerate(objs) if s["k"] == k] * 6 + [r.randrange(n)])
        a = [r.choice(["K"] * 6 + ["NoneType", r.randrange(n)]), of("tuple"), of("dict")]
    else:
        a = [r.randrange(n) for _ in range(r.choice([0, 1, 2, 3]))]
    if r.random() < 0.04:
        a = r.randrange(n)
    j = {"k": k, "f": f, "args": a, "len": r.choice([5, 5, 6])}
    if r.random() < 0.05:
        j["len"] = r.choice([0, 1, 2, 3, 4, 7])
    if r.random() < 0.25:
        j["set"] = r.choice(["bytearray", "bytearray", "K", r.randrange(n)])
    if r.random() < 0.3:
        j["state"] = r.randrange(n)
    for f in ("li", "di"):
        if r.random() < 0.4:
            m = r.choice([0, 1, 2, 3, 5])
            if r.random() < 0.02:
                m = r.choice([999, 1000, 1001, 1002, 2000])
            small = m > 10
            item = (lambda: 0 if small else r.randrange(n)) if f == "li" else (lambda: [0, 1] if small else r.choice([[r.randrange(n), r.randrange(n)]] * 12 + [None, [0], [0, 0, 0]]))
            j[f] = {"items": [item() for _ in range(m)]}
            if r.random() < 0.2:
                j[f]["raise"] = r.choice([0, 1, 2, m])
        elif r.random() < 0.05:
            j[f] = r.randrange(n)
    return j


def gen_proto(r):
    return r.choice([None, 0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, -1, r.choice([6, 7, -7, 2**31, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 10**5000]),
                     {"idx": r.choice([0, 1, 2, 3, 4, 5, -1, 6, 2**63, "raise", "none"])}])


def gen_class(r):
    """`K` with a metaclass, by name and as the class of an instance"""
    objs = [{"k": "none"}, {"k": "bool", "v": True}, dict(gen_inst(r, 2), cls=r.choice([None, None, "raise", "attr", "bytearray", 0, 2, 3])), {"k": "cls"}]
    g = gen_glob(r, objs)
    g["meta"] = r.choice([None, {"rep": r.random() < 0.4, "qual": r.choice([None, "hide", "obj", "obj", "raise"])}])
    new = {"k": "tuple", "f": "newobj", "args": [r.choice(["K", "K", "bytearray"])], "len": 5}
    script = {"write": {}, "pid": {}, "cb": {}, "rex": {"2": r.choice([new, new, gen_value(r, objs, 2, False)])}, "dt": {}, "red": {}}
    ops = [{"op": "init", "proto": r.randrange(6), "fix": True, "cb": False, "file": "ok"}] + [{"op": "dump", "o": r.choice([2, 3, 3])} for _ in range(2)]
    return recorded({"mod": "pickle", "fn": "cw", "glob": g, "objs": objs, "clspid": False, "clsred": False, "clsdt": False, "via": None, "script": script, "ops": ops})


def gen_case(r):
    k = r.random()
    return gen_focus(r) if k < 0.2 else gen_class(r) if k < 0.26 else gen_free(r)


def gen_free(r):
    objs, hashable = gen_objs(r)
    n = len(objs)
    # the order of sets and frozensets is that of the real ones; one object is not in the dict twice
    case = {"mod": "pickle", "fn": "cw", "glob": gen_glob(r, objs), "objs": objs, "clspid": r.random() < 0.3, "clsred": r.random() < 0.25, "clsdt": r.choice([False] * 14 + [True, True, "raise", "setraise", "setans", "setattr", "attr"]), "via": None}
    if r.random() < 0.15:
        case["via"] = {"kind": r.choice(["__getattr__", "__getattribute__"]), "where": r.choice("PBM"),
                       "names": {n: r.choice(["has", "has", "miss", "boom"]) for n in ("persistent_id", "reducer_override", "dispatch_table") if r.random() < (0.3 if n == "persistent_id" else 0.6)}}
    big = n > 40
    script = {"write": {}, "pid": {}, "cb": {}, "rex": {}, "dt": {}, "red": {}}
    ids = [i for i, s in enumerate(objs) if s["k"] in ("str", "float")]
    mutated = set()

    def acts():
        a = [x for x in gen_acts(r, objs, hashable) if not (x[0] in ("dset", "ddel", "dclear", "sclear", "sadd", "sdel") and (x[1] in mutated or mutated.add(x[1])))]
        return a

    for _ in range(r.choice([0, 0, 1, 2])):
        script["write"][str(r.randrange(4))] = {"do": acts()}
    for _ in range(r.choice([0, 1, 2, 4])):
        j = {"do": acts()}
        if ids and r.random() < 0.4:
            j["ret"] = r.choice(ids)
        script["pid"][str(r.randrange(12))] = j
    for i, s in enumerate(objs):
        if s["k"] == "buffer":
            script["cb"][str(i)] = {"do": acts() if r.random() < 0.2 else [], "ret": r.choice([None, True, False, False, "raise"])}
        if s["k"] == "inst":
            script["rex"][str(i)] = gen_value(r, objs, i, False)
            script["dt"][str(i)] = gen_value(r, objs, i, False)
        if s["k"] in ("inst", "cls", "fn"):
            script["red"][str(i)] = gen_value(r, objs, i, True)
        if s["k"] == "nonetype":
            script["red"][str(i)] = {"k": r.choice(["ni", "ni", "bad", "raise"])}
    case["script"] = script

    def init(k="init"):
        return {"op": k, "proto": gen_proto(r), "fix": r.random() < 0.7, "cb": r.random() < 0.2,
                "file": r.choice(["ok"] * 12 + ["nowrite", "raise"])}

    def dump(k="dump"):
        return dict(init(k), o=r.choice([n - 1, n - 1, r.randrange(n)]) if big else r.randrange(n))

    ops = [init()] if r.random() < 0.95 else []
    if r.random() < 0.7 and ops:
        ops[0].update(file="ok", cb=False, proto=r.randrange(6))
    if r.random() < 0.2:
        ops.append({"op": "setfast", "v": r.choice([1, 1, -1])})
    for _ in range(r.randrange(1, 7)):
        k = r.choice(["init", "dump", "dump", "dump", "dump", "clear", "pclear", "copy", "reduce", "setmemo", "setmemo", "sizeof", "setpid", "getpid", "clspid", "setfast", "setbin", "setdt", "mdump", "mdumps", "setx", "getx", "delx", "qclear"])
        if k == "init":
            ops.append(init())
        elif k in ("dump", "mdump", "mdumps"):
            ops.append(dump(k))
            if k == "dump" and r.random() < 0.3:
                ops.append({"op": "sizeof"})
        elif k == "setpid":
            ops.append({"op": k, "v": r.choice([7, 7, 7, None, 8, 9, 10])})
        elif k in ("setfast", "setbin"):
            ops.append({"op": k, "v": r.choice([0, 1, 1, -3])})
        elif k == "setdt":
            if not case["clsdt"]:
                ops.append({"op": k})
        elif k in ("setx", "getx", "delx"):
            ops.append({"op": k, "n": r.choice(["zz", "zz", "persistent_ids", "write"]), "v": r.randrange(5)})
        elif k == "setmemo":
            v = [r.choice([[r.choice([0, 1, 2, 255, 256, 65535, 2**31, 2**32 - 1, 2**32, -1, -300]), r.randrange(n)]] * 14 + [None, [None, 0], [2**63, 1], [-2**63, 1], [2**63 - 1, 0], [-2**63 - 1, 1], [10**5000, 1]])
                 for _ in range(r.choice([0, 1, 2, 3, 5, 6, 7, 12, 22]))]
            ops.append({"op": k, "how": r.choice(["dict", "dict", "dict", "q", "q", "qq", "qq", "qset", "qset", "self", "delete", "other"]), "vals": v,
                        "name": r.choice(["X", "\xe9" * 100, "\xe9" * 101, "a" * 199, "a" * 201, "\U0001f600" * 51, "a" * 198 + "\u20ac", "__x__", "NoneType"])})
        else:
            ops.append({"op": k})
    case["ops"] = ops
    return recorded(case)


def recorded(case):
    """Sets the order of the items of each set, and, if one gets an item on the way, its real table after that."""
    if '"sadd"' in json.dumps(case["script"]):
        run_python(case)
    else:
        World(case)
    return case


def gen_focus(r):
    """One list, dict or set that changes while it is saved, or whose items raise"""
    objs = [{"k": "none"}, {"k": "bool", "v": True}]
    kind = r.choice(["list", "dict", "set"])
    m = r.choice([1, 1, 2, 2, 3, 5]) if r.random() < 0.97 else r.choice([999, 1000, 1001, 1002])
    for i in range(m + 2):
        if m < 9 and r.random() < 0.4:
            objs.append(gen_inst(r, 2))
        else:
            objs.append({"k": "float", "bits": struct.unpack("<Q", struct.pack("<d", i + 0.5))[0], "repr": repr(i + 0.5)})
    ks = list(range(2, m + 2))
    c = len(objs)
    objs.append({"k": kind, "items": [[k, r.choice([0, 1, k])] for k in ks] if kind == "dict" else ks})
    new = r.choice([m + 2, m + 3])
    acts = {"list": [["append", c, new], ["pop", c], ["clear", c]], "dict": [["dset", c, new, 1], ["ddel", c, r.choice(ks)], ["dclear", c]],
            "set": [["sadd", c, new], ["sdel", c, r.choice(ks)], ["sclear", c]]}[kind] + [["raise"]]
    at = r.choice([0, 1, 2, m, m + 1, 2 * m, r.randrange(2 * m + 1)])
    script = {"write": {}, "pid": {str(at): {"do": [r.choice(acts)]}}, "cb": {}, "rex": {}, "dt": {}, "red": {}}
    for i, s in enumerate(objs):
        if s["k"] == "inst":
            for k in ("rex", "dt", "red"):
                script[k][str(i)] = gen_value(r, objs, i, k == "red")
    ops = [{"op": "init", "proto": r.randrange(6), "fix": True, "cb": False, "file": "ok"}, {"op": "setpid", "v": 7}, {"op": "dump", "o": c}, {"op": "dump", "o": c}]
    if r.random() < 0.2:
        ops.insert(2, {"op": "setfast", "v": 1})
    return recorded({"mod": "pickle", "fn": "cw", "glob": gen_glob(r, objs), "objs": objs, "clspid": False, "clsred": False, "clsdt": False, "via": None, "script": script, "ops": ops})


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    sys.set_int_max_str_digits(0)
    common.main(gen_case, run_python, default_cases=20000)
