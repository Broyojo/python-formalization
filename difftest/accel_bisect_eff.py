"""Lib/bisect.py on objects whose methods are scripted, for accel_diff.py (fn `bisecteff`).

The model is lean/PyLean/Accel/BisectObj.lean, run by BisectObjTape.lean. Each call of a scripted method writes a line to a log and
takes a pair from a tape: changes to make to lists, and an outcome: the default, an object, or an exception. The outcome, the log and
the lists at the end are compared."""

import math

CONST = {0: None, 1: True, 2: False}


class LoopErr(BaseException):
    pass


class NanErr(Exception):
    pass


ERR = {"ValueError": ValueError, "TypeError": TypeError, "IndexError": IndexError, "KeyError": KeyError,
       "StopIteration": StopIteration, "NanErr": NanErr}


class State:
    def __init__(self, case):
        self.kinds, self.tape, self.log, self.objs, self.ids = case["objs"], list(case["tape"]), [], {}, {}
        for i, (k, *v) in enumerate(self.kinds):
            o = {"flt": lambda: v[0] / 2, "nan": lambda: float("nan"), "str": lambda: v[0], "scr": lambda: S(self, 10 + i, v[0]),
                 "list": list}[k]()
            self.objs[10 + i] = o
            self.ids[id(o)] = 10 + i
        for i, (k, *v) in enumerate(self.kinds):
            if k == "list":
                self.objs[10 + i].extend(map(self.obj, v[0]))

    def obj(self, j):
        return j if isinstance(j, int) else CONST[j[1]] if j[1] in CONST else self.objs[j[1]]

    def name(self, o):
        if type(o) is float:
            return "nan" if math.isnan(o) else f"f{int(o * 2)}"
        if o is None or type(o) in (bool, int, str):
            return repr(o)
        return f"#{self.ids.get(id(o))}"

    def call(self, line, default):
        """The scripted outcome; `default` when the tape gives none."""
        self.log.append(line)
        if len(self.log) > 900:
            raise LoopErr
        if not self.tape:
            return default
        cmds, (k, *v) = self.tape.pop(0)
        for c, r, *a in cmds:
            o = self.objs[r]
            if c == "append":
                o.append(self.obj(a[0]))
            elif c == "clear":
                o.clear()
            elif c == "pop":
                del o[-1:]
            elif a[0] < len(o):
                o[a[0]] = self.obj(a[1])
        if k == "d":
            return default
        if k == "o":
            return self.obj(v[0])
        raise ERR[k](*(() if k == "StopIteration" else v))


def val(o):
    if type(o) is S:
        return o._v
    if type(o) is float:
        return 0 if math.isnan(o) else int(o * 2)
    return int(o) if type(o) in (int, bool) else 0


class S:
    def __init__(self, st, r, v):
        self._st, self._r, self._v = st, r, v

    def _call(self, op, args, default):
        return self._st.call(" ".join([op, str(self._r), *map(self._st.name, args)]), default)

    def __bool__(self):
        r = self._call("bool", (), None)
        return r if type(r) is bool else self._v != 0

    def __lt__(self, o):
        return self._call("lt", (o,), self._v < val(o))

    def __gt__(self, o):
        return self._call("gt", (o,), self._v > val(o))

    def __add__(self, o):
        return self._call("add", (o,), self._v + val(o))

    def __radd__(self, o):
        return self._call("radd", (o,), val(o) + self._v)

    def __floordiv__(self, o):
        assert o == 2
        return self._call("half", (), self._v // 2)

    def __len__(self):
        n = self._call("len", (), 3)
        return n if type(n) is int and 0 <= n < 1000 else 3

    def __getitem__(self, i):
        return self._call("item", (i,), i)

    def __call__(self, *a):
        return self._call("call", a, a[0]) if len(a) == 1 else self._call("call2", a, None)

    @property
    def insert(self):
        return self._call("insert", (), lambda i, x: self._call("inserts", (i, x), None))


def run(bisect, c):
    st = State(c)
    a, x, lo, hi, key = map(st.obj, c["args"])
    f = getattr(bisect, c["op"])
    try:
        out = {"ok": st.name(f(a, x, lo, hi, key=key))}
    except Exception as e:
        out = {"exc": type(e).__name__, "msg": "" if type(e) is StopIteration else str(e.args[0])}
    return {"ok": [out, st.log, [[st.name(y) for y in o] if type(o) is list else None for o in st.objs.values()]]}


def gen(rng):
    r = lambda i: ["r", i]
    wild = rng.choice([0, 0, 0.05, 0.15, 0.4])
    style = rng.choice(["scr", "scr", "scr", "int", "flt", "str", "mixed"])
    objs = []

    def new(*k):
        objs.append(list(k))
        return r(9 + len(objs))

    def value(v):
        s = rng.choice(["scr", "int", "flt", "str", "none", "bool", "nan"]) if style == "mixed" else style
        if s == "scr" or rng.random() < 0.05:
            return new("scr", v)
        if s == "int":
            return v
        if s == "flt":
            return new("nan") if rng.random() < 0.1 else new("flt", v)
        if s == "str":
            return new("str", "" if v < 0 else "abcdefgh"[v % 8] * (1 + v // 8))
        return {"none": r(0), "bool": r(rng.choice([1, 2])), "nan": new("nan")}[s]

    n = rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 13])
    vals = [rng.randint(-3, 9) for _ in range(n)]
    if rng.random() < 0.8:
        vals.sort()
    items = [value(v) for v in vals]
    x = value(rng.randint(-4, 10))
    u = rng.random()
    lst = new("list", items)
    a = lst if u < 0.85 else new("scr", 0) if u < 0.95 else new("str", "abcdef"[:rng.randint(0, 6)]) if u < 0.98 else rng.choice([r(0), 3])
    key = r(0) if rng.random() < 0.45 else new("scr", 1) if rng.random() < 0.97 else rng.choice([5, r(1)])
    edge = [0, 0, 1, 2, -1, n - 1, n, n + 1, n // 2]

    def bound(none):
        u = rng.random()
        if u < 0.6:
            return none if rng.random() < 0.6 else rng.choice(edge)
        if u < 0.8:
            return rng.choice(edge)
        if u < 0.85:
            return r(rng.choice([1, 2]))
        if u < 0.92:
            return new("scr", rng.choice(edge))
        if u < 0.96:
            return new("flt", 2 * rng.choice(edge) + rng.randint(0, 1))
        return rng.choice([new("nan"), new("str", "a"), r(0)])

    lo, hi = bound(0), bound(r(0))
    if not any(o[0] == "flt" for o in objs) and rng.random() < 0.08:
        big = lambda: rng.choice([2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, 2**100])
        lo, hi = rng.choice([(big(), hi), (lo, big()), (big(), big()), (0, big())])
    nonlists = [r(10 + i) for i, o in enumerate(objs) if o[0] != "list"]
    any_obj = lambda: rng.choice(nonlists) if nonlists and rng.random() < 0.5 else rng.choice([r(0), r(1), r(2), 0, 1, 2, -1, 5])
    count = [0]

    def outcome():
        cmds = []
        if rng.random() < wild:
            for _ in range(rng.randint(1, 2)):
                k = rng.choice(["append", "pop", "clear", "set"])
                cmds.append([k, lst[1]] + {"append": [any_obj()], "set": [rng.randint(0, 6), any_obj()]}.get(k, []))
        u = rng.random()
        if u > wild:
            return [cmds, ["d"]]
        if u > wild * 0.3:
            return [cmds, ["o", any_obj()]]
        count[0] += 1
        return [cmds, [rng.choice(["ValueError", "TypeError", "IndexError", "KeyError", "StopIteration", "NanErr"]), f"m{count[0]}"]]

    return {"mod": "accel", "fn": "bisecteff", "op": rng.choice(["bisect_right", "bisect_left", "insort_right", "insort_left"]),
            "objs": objs, "args": [a, x, lo, hi, key], "tape": [outcome() for _ in range(rng.choice([0, 5, 30]))]}
