"""Difftest of the C pickler (Modules/_pickle.c) over a user file and callbacks: `lean/PyLean/Pickle/CW/`.

A case is a heap of objects, a script for the callbacks and a list of operations on one `_pickle.Pickler`
(a subclass `P`): `__init__` (also a second one, and one that fails), `dump`, the memo and its proxy, `persistent_id`,
`fast`, `bin`, `dispatch_table`, `__sizeof__`, and `pickle.dump` and `pickle.dumps` of the C module. Every call of `write`
(the bytes, and whether the argument is the pickled object itself), of the hooks, reducers and iterators is logged.
Callbacks may raise, change lists, dicts, sets and bytearrays, `fast`, `bin` and the memo, and call `dump` again.
The model gets the objects as numbers; the driver says which object it sees by its identity.
"""

import _pickle
import re
import struct
import sys
import types

import common

MOD = "".join(["m", ""])
M = types.ModuleType("m")
sys.modules["m"] = M


class Boom(Exception):
    pass


class PErr(Exception):
    """Carries the text the way the model does."""


def text(e):
    m = str(e.args[0]) if type(e) is KeyError else str(e)
    m = re.sub(r"\bat 0x[0-9a-f]+", "at 0x?", m)
    return "\x01".join([m] + [re.sub(r"\bat 0x[0-9a-f]+", "at 0x?", x) for x in getattr(e, "__notes__", [])])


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
        world = self

        class K:
            def __reduce_ex__(self, proto):
                i = world.index[id(self)]
                world.tick("rex", self, proto)
                return world.value(i, "rex")

        K.__module__ = MOD
        K.__qualname__ = K.__name__ = "K"

        def F():
            pass

        F.__module__ = MOD
        F.__qualname__ = F.__name__ = "F"
        self.K, self.F = K, F
        M.K, M.F = K, F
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
            elif k == "frozenset":
                o[i] = frozenset(o[x] for x in s.setdefault("ins", s["items"]))
                s["items"] = [next(j for j in s["ins"] if o[j] is x) for x in o[i]]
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
                o[i] = self.K()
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
                setattr(M, "G%d" % i, o[i])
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
                r = self.names[(i, key)] = "".join(["G", str(i)])
            return r
        if k == "tuple":
            st = j.get("state")
            return (bytearray, tuple(self.o[x] for x in j["args"]), None if st is None else self.o[st],
                    self.iterate(j.get("li")), self.iterate(j.get("di")))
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
    d = {}
    if case["clspid"]:
        d["persistent_id"] = lambda self, x: w.pid(x)
    if case["clsred"]:
        d["reducer_override"] = lambda self, x: w.override(x)
    if case["clsdt"]:
        d["dispatch_table"] = w.dtab
    P = type("P", (_pickle.Pickler,), d)
    p = w.p = P.__new__(P)
    fresh_p = P(make_file(w, "ok"), 4)
    keep = w.script, w.log
    w.script, w.log = {"write": {}, "pid": {}}, []
    fresh_p.dump(None)
    w.script, w.log = keep
    w.writes = w.pids = 0
    base = fresh_p.__sizeof__()
    hook = lambda x: w.pid(x)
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
        if k == "init":
            r = result(lambda: p.__init__(make_file(w, op["file"]), proto(op["proto"]), fix_imports=op["fix"],
                                          buffer_callback=w.cb if op["cb"] else None))
            has = "ok" in r
            half = r.get("msg") == "buffer_callback needs protocol >= 5"
        elif k == "dump" and half:
            r = "skip"  # an __init__ that failed at its last argument leaves a pickler that must not be used
        elif k == "dump":
            r = result(lambda: p.dump(w.o[op["o"]]))
            fresh = "ok" in r
        elif k in ("mdump", "mdumps"):
            w.in_module = True
            kw = dict(fix_imports=op["fix"], buffer_callback=w.cb if op["cb"] else None)
            if k == "mdump":
                r = result(lambda: _pickle.dump(w.o[op["o"]], make_file(w, op["file"]), proto(op["proto"]), **kw))
            else:
                r = result(lambda: rle(_pickle.dumps(w.o[op["o"]], proto(op["proto"]), **kw)))
            w.in_module = False
        elif k == "setpid":
            if op["v"] is None:
                r = result(lambda: delattr(p, "persistent_id"))
            else:
                r = result(lambda: setattr(p, "persistent_id", hook if op["v"] == 7 else None))
        elif k == "getpid":
            x = p.persistent_id
            r = {"ok": 7 if x is hook else 8 if x is None else 7 if case["clspid"] else 99}
            assert x is None or x is hook or x.__self__ is p
        elif k == "clspid":
            r = {"ok": _pickle.Pickler.persistent_id(p, w)}
        elif k == "setfast":
            p.fast = op["v"]
        elif k == "setbin":
            p.bin = op["v"]
        elif k == "setdt":
            p.dispatch_table = w.dtab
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
                    q = _pickle.Pickler(make_file(w, "ok"))
                    try:
                        q.memo = vals
                    except Exception:
                        q.memo = {}
                v = {"self": lambda: p.memo, "q": lambda: q.memo, "dict": lambda: vals,
                     "other": lambda: type(op["name"], (), {})()}[how]()
                r = result(lambda: setattr(p, "memo", v))
        out.append([k, r, p.fast, p.bin])
    if has:
        out.append(memo(p.memo.copy()))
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
            add({"k": k})
    n = len(objs)
    for s in objs:
        if s.pop("todo", False):
            if s["k"] == "list":
                m = r.choice([0, 1, 1, 2, 2, 3, 5])
                s["items"] = [r.randrange(n) for _ in range(m)]
                if r.random() < 0.02:
                    s["items"] = [r.choice([0, 0, 0, 1, r.randrange(n)]) for _ in range(5)] * r.choice([200, 400]) + [0] * r.choice([0, 1, 2])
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
    return (s["k"], str(s.get("v")), str(s.get("cps")))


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
        k = r.choice(["raise", "append", "append", "clear", "pop", "dset", "dclear", "ddel", "sclear", "bclear", "fast", "bin", "clearmemo", "redump"])
        t = by({"append": "list", "clear": "list", "pop": "list", "dset": "dict", "dclear": "dict", "ddel": "dict", "sclear": "set", "bclear": "bytearray"}.get(k, "none"))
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
        elif k in ("fast", "bin"):
            out.append([k, r.choice([0, 1, 1, -1, 7])])
        elif k in ("clearmemo", "redump", "raise"):
            out.append([k])
        else:
            out.append([k, x])
    return out


def gen_value(r, objs, i, red):
    n = len(objs)
    k = r.choice((["ni"] * 4 if red else []) + ["str", "tuple", "tuple", "tuple", "bad", "raise"])
    if k != "tuple":
        return {"k": k}
    j = {"k": k, "args": [r.randrange(n) for _ in range(r.choice([0, 1, 2]))]}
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
    return j


def gen_proto(r):
    return r.choice([None, 0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, -1, r.choice([6, 7, -7, 2**31, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 10**5000]),
                     {"idx": r.choice([0, 1, 2, 3, 4, 5, -1, 6, 2**63, "raise", "none"])}])


def gen_case(r):
    objs, hashable = gen_objs(r)
    n = len(objs)
    # the order of sets and frozensets is that of the real ones; one object is not in the dict twice
    case = {"mod": "pickle", "fn": "cw", "objs": objs, "clspid": r.random() < 0.3, "clsred": r.random() < 0.25, "clsdt": r.random() < 0.1}
    big = n > 40
    script = {"write": {}, "pid": {}, "cb": {}, "rex": {}, "dt": {}, "red": {}}
    ids = [i for i, s in enumerate(objs) if s["k"] in ("str", "float")]
    mutated = set()

    def acts():
        a = [x for x in gen_acts(r, objs, hashable) if not (x[0] in ("dset", "ddel", "dclear") and (x[1] in mutated or mutated.add(x[1])))]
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
        k = r.choice(["init", "dump", "dump", "dump", "dump", "clear", "pclear", "copy", "reduce", "setmemo", "setmemo", "sizeof", "setpid", "getpid", "clspid", "setfast", "setbin", "setdt", "mdump", "mdumps"])
        if k == "init":
            ops.append(init())
        elif k in ("dump", "mdump", "mdumps"):
            ops.append(dump(k))
            if k == "dump" and r.random() < 0.3:
                ops.append({"op": "sizeof"})
        elif k == "setpid":
            ops.append({"op": k, "v": r.choice([7, 7, 7, None, 8])})
        elif k in ("setfast", "setbin"):
            ops.append({"op": k, "v": r.choice([0, 1, 1, -3])})
        elif k == "setdt":
            if not case["clsdt"]:
                ops.append({"op": k})
        elif k == "setmemo":
            v = [r.choice([[r.choice([0, 1, 2, 255, 256, 65535, 2**31, 2**32 - 1, 2**32, -1, -300]), r.randrange(n)]] * 14 + [None, [None, 0], [2**63, 1], [-2**63, 1], [2**63 - 1, 0], [-2**63 - 1, 1], [10**5000, 1]])
                 for _ in range(r.choice([0, 1, 2, 3, 5, 6, 7, 12, 22]))]
            ops.append({"op": k, "how": r.choice(["dict", "dict", "dict", "q", "q", "self", "delete", "other"]), "vals": v,
                        "name": r.choice(["X", "\xe9" * 100, "\xe9" * 101, "a" * 199, "a" * 201, "\U0001f600" * 51, "a" * 198 + "\u20ac", "__x__", "NoneType"])})
        else:
            ops.append({"op": k})
    case["ops"] = ops
    World(case)  # sets the order of the items of each set
    return case


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    sys.set_int_max_str_digits(0)
    common.main(gen_case, run_python, default_cases=20000)
