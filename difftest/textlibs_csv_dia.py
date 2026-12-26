"""Modules/_csv.c on scripted objects, for the csv area of textlibs_diff.py (fn `csv.dia`): `_csv.Dialect.__new__`, the call of
`_csv.Dialect` (which is `_call_dialect`) and `register_dialect`.

`N` is any object, `S` an instance of a subclass of `str`, `D` an instance of a subclass of `_csv.Dialect`. Each attribute read,
truth test, `__hash__`, `__eq__` and `__init__` writes a line to a log and takes its outcome from a tape, and can change the
registry on the way, as in lean/PyLean/TextLibs/CsvDiaTape.lean."""

import _csv
import csv


class SubAttr(AttributeError):
    pass


ERR = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError, "StopIteration": StopIteration,
       "AttributeError": AttributeError, "SubAttr": SubAttr, "OSError": OSError}
OPTS = ["delimiter", "doublequote", "escapechar", "lineterminator", "quotechar", "quoting", "skipinitialspace", "strict"]
BUILTIN = {n: csv.get_dialect(n) for n in ("excel", "excel-tab", "unix")}


def cps(t):
    return [ord(c) for c in t]


class State:
    def __init__(self, c):
        self.tape, self.log, self.objs = list(c["tape"]), [], {}
        st = self
        st.ready = False

        def line(text, effects=True):
            if not st.ready:
                return None
            st.log.append(text)
            return st.pop(effects)

        idx = lambda o: object.__getattribute__(o, "i")

        class N:
            __module__, __qualname__ = "m", "N"

            def __getattribute__(self, name):
                return line(f"get N{idx(self)}.{name}")

            def __bool__(self):
                return line(f"truth N{idx(self)}") is not False

        class S(str):
            __module__, __qualname__ = "m", "S"

            def __hash__(self):
                object.__setattr__(self, "eq", None)
                line(f"hash S{idx(self)}")
                return hash(str.__str__(self))

            def __eq__(self, o):  # one lookup can probe a slot again, by chance of the hash seed: the same answer then
                if self.eq is None:
                    object.__setattr__(self, "eq", line(f"eq S{idx(self)}", False) is not False)
                return self.eq

        class D(_csv.Dialect):
            __module__, __qualname__ = "m", "D"

            def __getattribute__(self, name):
                return line(f"get D{idx(self)}.{name}")

            def __init__(self, *args, **kw):
                line(f"init D{idx(self)}({', '.join([st.rep(a) for a in args] + [f'{k}={st.rep(v)}' for k, v in kw.items()])})")

        self.N, self.S, self.D = N, S, D

    def rep(self, o):
        t = type(o)
        for k in "NSD":
            if t is getattr(self, k):
                return f"{k}{object.__getattribute__(o, 'i')}"
        return f"s{cps(o)}" if t is str else "dialect" if t is _csv.Dialect else repr(o)

    def pop(self, effects):
        if not self.tape:
            raise StopIteration
        x = self.tape.pop(0)
        for reg, name in x["ops"] if effects else []:
            if reg:
                csv.register_dialect(name, delimiter=";")
            elif name in csv.list_dialects():
                csv.unregister_dialect(name)
        if "x" in x:
            raise ERR[x["x"]](x["m"])
        return self.obj(x["v"])

    def obj(self, x):
        if type(x) is not dict:
            return x
        s = "".join(map(chr, x.get("s", [])))
        for k in "nSD":
            if k in x:
                key = (k, x[k])
                if key not in self.objs:
                    o = self.S(s) if k == "S" else self.N() if k == "n" else self.D.__new__(self.D)
                    object.__setattr__(o, "i", x[k])
                    self.objs[key] = o
                return self.objs[key]
        return s

    def enc(self, d):
        for n, b in BUILTIN.items():
            if d is b:
                return n
        if type(d) is not _csv.Dialect:
            return self.rep(d)
        ch = lambda x: None if x is None else cps(x)
        return [ch(d.delimiter), d.doublequote, ch(d.escapechar), cps(str.__str__(d.lineterminator)), self.rep(d.lineterminator),
                ch(d.quotechar), d.quoting, d.skipinitialspace, d.strict]


def reset():
    for k in list(csv.list_dialects()):
        csv.unregister_dialect(k)
    for n, d in BUILTIN.items():
        csv.register_dialect(n, d)


def run(c):
    reset()
    st = State(c)
    pos = [st.obj(x) for x in c["pos"]]
    kw = {k: st.obj(v) for k, v in c["kw"]}
    st.ready = True
    f = {"new": lambda *a, **k: _csv.Dialect.__new__(_csv.Dialect, *a, **k), "call": _csv.Dialect,
         "register": _csv.register_dialect}[c["m"]]
    try:
        try:
            out = ["ok", f(*pos, **kw)]
        except Exception as e:
            out = ["exc", "SubAttr" if type(e) is SubAttr else type(e).__name__, str(e.args[0] if type(e) is KeyError else e).split(". Did you mean")[0]]
        else:
            out = ["ok", st.enc(out[1])]
        st.ready = False
        reg = [[st.rep(k), st.enc(csv.get_dialect(k))] for k in csv.list_dialects()] if c["m"] != "register" else registry(st)
    finally:
        st.ready = False
        reset()
    return {"ok": [out, st.log, reg]}


def registry(st):
    """The items: a scripted key compares equal to every key of its hash, so each is looked up with the others removed."""
    import gc
    [d] = [x for x in gc.get_referents(_csv) if type(x) is dict and x is not _csv.__dict__
           and list(x) == csv.list_dialects() and all(isinstance(v, _csv.Dialect) for v in dict.values(x))][:1]
    return [[st.rep(k), st.enc(v)] for k, v in dict.items(d)]


def gen(r):
    m = r.choice(["new", "call", "call", "register", "register"])
    s = lambda t: {"s": cps(t)}

    def ch():
        return r.choice([s(","), s(";"), s("'"), s('"'), s("|"), s(" "), s("\\"), s("\r"), s("\n"), s("x"), s("é"), s("\U0001f600"),
                         s(""), s("ab"), s("abc"), None, 3, True, {"n": 1}, {"S": 1, "s": cps("|")}, {"S": 2, "s": cps("ab")}])

    good = {"delimiter": lambda: r.choice([s(";"), s("|"), s("\t"), s(" ")]), "doublequote": lambda: r.choice([True, False, 0, {"n": 2}]),
            "escapechar": lambda: r.choice([None, s("\\"), s("!")]), "quotechar": lambda: r.choice([None, s("'"), s('"')]),
            "lineterminator": lambda: r.choice([s("\n"), s("\r\n"), s(""), {"S": 3, "s": cps("\n")}]),
            "quoting": lambda: r.choice([0, 1, 2, 3, 3, 4, 5]), "skipinitialspace": lambda: r.choice([True, False, {"n": 3}]),
            "strict": lambda: r.choice([True, None, s("x"), {"n": 4}])}
    bad = {"lineterminator": lambda: r.choice([s(","), s('"'), s("x\\"), 3, None, {"n": 1}]),
           "quoting": lambda: r.choice([-1, 6, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**70, True, None, s("0"), {"n": 1}])}
    p = r.choice([0.0, 0.0, 0.1, 0.5])

    def option(k):
        return bad.get(k, ch if k in ("delimiter", "escapechar", "quotechar") else good[k])() if r.random() < p else good[k]()

    names = [s("excel"), s("unix"), s("x"), s("nope"), {"S": 5, "s": cps("excel")}, {"S": 6, "s": cps("mine")}]
    dia = lambda: r.choice(names + [{"D": 1}, {"D": 1}, {"D": 1}, {"D": 2}, {"n": 5}, {"n": 5}, {"n": 5}, None, 3])
    given = r.sample(OPTS, r.choice([0, 0, 0, 1, 1, 2, 3, 8]))
    kw = [[k, option(k)] for k in given]
    pos = []
    if r.random() < 0.8:
        d = dia()
        if r.random() < 0.8:
            pos = [d]
        else:
            kw.insert(r.randint(0, len(kw)), ["dialect", d])
    if r.random() < 0.06:
        pos += [option(k) for k in OPTS[:r.randint(1, 9)]] if pos else []
    if r.random() < 0.06:
        kw.insert(r.randint(0, len(kw)), [r.choice(["bogus", "zz", "Delimiter"]), 1])
    if m == "register":
        pos = pos[:1]
        name = r.choice(names + [s("mine")] * 4 + [3, None, {"n": 1}, {"D": 1}])
        pos = [name] + pos
        if r.random() < 0.05:
            pos = r.choice([[], pos + [1, 2], pos + [1, 2, 3]])
    fail = r.choice([0.0, 0.0, 0.08, 0.25])
    absent = r.choice([0.0, 0.3, 0.9])

    def item(k=None):
        ops = [[r.random() < 0.6, r.choice(["x", "y", "unix"])] for _ in range(r.choice([0, 0, 0, 1, 2]))]
        ops = [[a or n == "y", n] for a, n in ops]
        if r.random() < fail:
            return {"ops": ops, "x": r.choice(list(ERR)), "m": r.choice(["e1", "e2"])}
        if k and r.random() < absent:
            return {"ops": ops, "x": r.choice(["AttributeError", "SubAttr"]), "m": "e3"}
        v = option(k) if k else r.choice([True, True, False, {"n": 1}])
        return {"ops": ops, "v": v}
    rest = [k for k in OPTS if k not in given]
    tape = [item(k) for k in rest] + [item() for _ in range(6)]
    if any(type(x) is dict and "S" in x for x in pos[:1]) and r.random() < 0.8:  # its hash and __eq__ first
        tape = [item() for _ in range(r.choice([1, 2]))] + tape
    if r.random() < 0.1:
        tape = tape[:r.randint(0, 5)]
    return {"mod": "textlibs", "fn": "csv.dia", "m": m, "pos": pos, "kw": kw, "tape": tape}
