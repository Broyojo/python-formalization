"""Lib/csv.py on scripted objects, for the csv area of textlibs_diff.py (fn `csv.obj`).

Every object, `self` included, is an `N(i)`: each attribute read or store, call, comparison, `iter`, `next`, `len`, slice, item
store, truth test, `repr` and `str` of it writes a line to a log and takes its outcome, an object or an exception, from a tape
(an empty tape raises StopIteration), as in lean/PyLean/TextLibs/CsvObjTape.lean. The globals `reader`, `writer`, `zip`,
`dict`, `list` and `map` of csv.py are replaced by scripted ones, so the log shows every call in its order."""

import csv
import types

ERR = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError, "StopIteration": StopIteration,
       "AttributeError": AttributeError, "OSError": OSError, "Error": csv.Error}
GLOBALS = ["reader", "writer", "zip", "dict", "list", "map"]
METHODS = {"Dialect.__init__": csv.Dialect.__init__, "DictReader.__init__": csv.DictReader.__init__,
           "DictReader.fieldnames": csv.DictReader.fieldnames.fget, "DictReader.__next__": csv.DictReader.__next__,
           "DictWriter.__init__": csv.DictWriter.__init__, "DictWriter.writeheader": csv.DictWriter.writeheader,
           "DictWriter._dict_to_list": csv.DictWriter._dict_to_list, "DictWriter.writerow": csv.DictWriter.writerow,
           "DictWriter.writerows": csv.DictWriter.writerows, "Sniffer.sniff": csv.Sniffer.sniff}
Real = csv.Dialect


class State:
    def __init__(self, c):
        self.tape, self.log, self.objs = list(c["tape"]), [], {}
        st = self

        def line(text):
            st.log.append(text)
            return st.pop()

        class N:
            def __init__(self, i):
                object.__setattr__(self, "i", i)

            def __getattribute__(self, name):
                return line(f"get {rep(self)}.{name}")

            def __setattr__(self, name, value):
                line(f"set {rep(self)}.{name} {rep(value)}")

            def __call__(self, *args, **kwds):
                return line(f"call {rep(self)}({text(args, kwds)})")

            def __eq__(self, o):
                return line(f"{rep(self)} == {rep(o)}")

            def __ne__(self, o):
                return line(f"{rep(self)} != {rep(o)}")

            def __sub__(self, o):
                return line(f"{rep(self)} - {rep(o)}")

            def __bool__(self):
                return line(f"truth {rep(self)}") is not False

            def __iter__(self):
                return line(f"iter {rep(self)}")

            def __next__(self):
                return line(f"next {rep(self)}")

            def __len__(self):
                x = line(f"len {rep(self)}")
                return abs(x) if type(x) is int else 0

            def __getitem__(self, k):
                assert type(k) is slice and k.stop is None and k.step is None
                return line(f"{rep(self)}[{k.start}:]")

            def __setitem__(self, k, v):
                line(f"{rep(self)}[{rep(k)}] = {rep(v)}")

            def __repr__(self):
                x = line(f"repr {rep(self)}")
                return x if type(x) is str else "t"

            def __str__(self):
                x = line(f"str {rep(self)}")
                return x if type(x) is str else "t"

            __hash__ = None

        class Meta(type):
            def __setattr__(self, name, value):
                line(f"set class.{name} {rep(value)}")

        def rep(o):
            if type(o) is N:
                return f"N{object.__getattribute__(o, 'i')}"
            if o is None or type(o) in (int, bool):
                return repr(o)
            if type(o) is str:
                return f"'{o}'"
            if type(o) is tuple:
                return "tuple"
            if type(o) is types.GeneratorType:
                return "gen"
            if type(o) is __builtins_list__:
                return "[]" if o == [] else "?"
            if o is Real or o is st.Dialect:
                return "<Dialect>"
            if type(o) is Meta:
                return "class"
            return "?" + type(o).__name__

        def text(args, kwds):
            return ", ".join([rep(a) for a in args] + [f"{k}={rep(v)}" for k, v in kwds.items()])

        def scripted(name):
            def f(*args, **kwds):
                return line(f"{name}({text(args, kwds)})")
            return f

        self.N, self.rep = N, rep
        self.Dialect = Real
        if c["m"] == "Sniffer.sniff":
            self.Dialect = Meta("Dialect", (), {})
        self.Meta = Meta
        self.globals = {g: scripted(g) for g in GLOBALS}
        self.globals["Dialect"] = self.Dialect

    def pop(self):
        if not self.tape:
            raise StopIteration
        x = self.tape.pop(0)
        if isinstance(x, dict) and "x" in x:
            raise ERR[x["x"]](x["m"])
        return self.obj(x)

    def obj(self, x):
        if type(x) is int:
            if x not in self.objs:
                self.objs[x] = self.N(x)
            return self.objs[x]
        if type(x) is dict:
            if "i" in x:
                return x["i"]
            if "g" in x:
                return self.Dialect
            return tuple(self.obj(y) for y in x["t"])
        return x

    def enc(self, v):
        if type(v) is self.Meta:
            ns = v.__dict__
            return ["class", v.__name__, self.rep(v.__base__),
                    *([k, self.rep(ns[k])] for k in ("_name", "lineterminator", "quoting"))]
        return self.rep(v)


__builtins_list__ = list


TEXTS = ("e1", "e2", "extrasaction (", "dict contains fields", "Could not determine", "generator raised")


def exc(e):
    """A text of the interpreter is `~`; those of a script and of csv.py stay."""
    m = str(e.args[0]) if e.args else ""
    return ["exc", type(e).__name__, m if m == "" or m.startswith(TEXTS) else "~"]


def run(c):
    st = State(c)
    args = [None if type(a) is dict and "absent" in a else (st.obj(a),) for a in c["a"]]
    kw = {k: st.obj(v) for k, v in c["kw"]}
    names = {"DictReader.__init__": ["f", "fieldnames", "restkey", "restval", "dialect"],
             "DictWriter.__init__": ["f", "fieldnames", "restval", "extrasaction", "dialect"]}.get(c["m"])
    extra = [st.obj(x) for x in c["args"]]
    pos = [st.obj(0)]
    if names and not extra:
        kw = {n: a[0] for n, a in zip(names, args) if a} | kw
    else:
        for a in args:
            if a:
                pos.append(a[0])
        pos += extra
    g = csv.__dict__
    saved = {n: g[n] for n in st.globals if n in g}
    g.update(st.globals)
    items = []
    try:
        try:
            r = METHODS[c["m"]](*pos, **kw)
        except Exception as e:
            out = exc(e)
        else:
            out = ["ok", st.enc(r)]
            if type(r) is types.GeneratorType:
                try:
                    while True:
                        try:
                            items.append(st.enc(next(r)))
                        except StopIteration:
                            items.append("end")
                            break
                except Exception as e:
                    items.append(exc(e))
    finally:
        for n in st.globals:
            del g[n]
        g.update(saved)
    return {"ok": [out, items, st.log]}


def gen(r):
    m = r.choice(["Dialect.__init__", "DictReader.__init__", "DictReader.fieldnames", "DictReader.fieldnames",
                  "DictWriter.__init__", "DictWriter.__init__", "DictWriter.writeheader", "DictWriter.writerow",
                  "DictWriter.writerows"] + ["DictReader.__next__", "DictWriter._dict_to_list", "Sniffer.sniff"] * 5)
    absent = {"absent": None}

    def some():
        k = r.random()
        if k < 0.72:
            return r.randint(1, 6)
        pool = [None, {"i": 0}, {"i": 1}, {"i": 2}, {"i": 5}, True, False, False]
        # a str or a tuple only where the body does not iterate over it, but for the results of the guessers
        if m == "Sniffer.sniff":
            pool += [{"t": [1, 2]}, {"t": [False, 3]}, {"t": ["'", 2, ",", True]}, {"t": ["", 2, "", {"i": 0}]},
                     {"t": [1, 2, 3, 4]}, {"t": [1, 2, False, 4]}]
        elif m == "Dialect.__init__":
            pool += [r.randint(1, 6)]
        elif m in ("DictWriter.__init__", "DictWriter.writerow", "DictWriter.writerows"):
            pool += ["raise", "ignore", "RAISE", "", "x"]
        return r.choice(pool)

    fail = r.choice([0.0, 0.0, 0.03, 0.1])

    def out():
        if r.random() < fail:
            return {"x": r.choice(list(ERR)), "m": r.choice(["e1", "e2"])}
        return some()
    c = {"mod": "textlibs", "fn": "csv.obj", "m": m, "a": [], "kw": [], "args": [],
         "tape": [out() for _ in range(r.choice([0, 1, 3, 6, 10, 15, 25, 40]))]}
    if m == "Dialect.__init__" and c["tape"] and r.random() < 0.4:
        c["tape"][0] = {"g": "Dialect"}
    if m.endswith("__init__") and m[0:4] == "Dict":
        c["a"] = [some(), r.choice([None, r.randint(1, 6), {"i": 3}])] + [some() if r.random() < 0.5 else absent for _ in range(3)]
        if m == "DictWriter.__init__" and r.random() < 0.6:
            c["a"][3] = r.choice(["raise", "ignore", "RAISE", "iGnore", "x", "", "raiSe "])
        if m == "DictReader.__init__" and r.random() < 0.3:
            c["a"][1] = absent
        if r.random() < 0.3:
            c["a"] = [some(), r.choice([None, r.randint(1, 6)])] + [some() for _ in range(3)]
            c["args"] = [some() for _ in range(r.randint(0, 2))]
        c["kw"] = [[k, some()] for k in r.sample(["strict", "delimiter", "zz"], r.choice([0, 0, 1, 2]))]
        if r.random() < 0.5:  # reach the second half: fieldnames None
            c["a"][1] = None
    elif m == "Sniffer.sniff":
        c["a"] = [r.choice([some(), some(), "a,b\r\nc\rd", "\r\r\n\n"]), r.choice([absent, some()])]
        if r.random() < 0.5:
            good = [r.randint(1, 6), r.choice([{"t": ["'", 2, ",", True]}, {"t": ["", 2, "", {"i": 0}]}, {"t": [1, 2, 3, 4]},
                                               {"t": [None, 2, None, 4]}, r.randint(1, 6)])]
            if type(c["a"][0]) is not str:
                good = [r.randint(1, 6) for _ in range(4)] + good
            c["tape"] = good + c["tape"]
    elif m.startswith("DictWriter.") and m != "DictWriter.writeheader":
        c["a"] = [some()]
        if m == "DictWriter._dict_to_list" and r.random() < 0.7:
            c["tape"] = r.choice([["raise", 1, 2, 3, 4], ["raise", 1, 2, 3, 4, r.choice([True, False])], ["ignore", 3, 4]]) + c["tape"]
    elif m == "DictReader.__next__":
        if r.random() < 0.7:  # a line_num, the reader, a row, the reader, its line_num, the store
            c["tape"] = [{"i": 3}, 1, 2, 1, {"i": 4}, None] + [x for _ in range(r.choice([0, 0, 1, 2])) for x in (True, 1, 2)] \
                + [False, 3, 4, 5, 3, {"i": r.randint(0, 3)}, {"i": r.randint(0, 3)}] + c["tape"]
    return c


# ---- real dicts, lists and writers over elements that hash, compare and print as they say (fn `csv.dicts`) ----

PRE = "dict contains fields not in fieldnames: "


class E:
    def __init__(self, j):
        self.j = j

    def act(self, k, v):
        if k in self.j:
            raise ERR[self.j[k][0]](self.j[k][1])
        return v

    def __hash__(self):
        return self.act("h", self.j["c"])

    def __eq__(self, o):
        return self.j["c"] == o.j["c"]

    def __str__(self):
        return self.act("s", str(self.j["i"]))

    def __repr__(self):
        return self.act("r", f"r{self.j['i']}")


def enc_x(e):
    m = str(e)
    if m.startswith(PRE):
        return [type(e).__name__, PRE, sorted(m[len(PRE):].split(", "))]
    return [type(e).__name__, m]


class Rows:
    line_num = 0

    def __init__(self, events, el):
        self.events, self.el = list(events), el

    def __next__(self):
        if not self.events:
            raise StopIteration
        e = self.events.pop(0)
        self.line_num = e["l"]
        if type(e["r"]) is dict:
            raise ERR[e["r"]["x"][0]](e["r"]["x"][1])
        return [self.el(x) for x in e["r"]]


def run_dicts(c):
    objs = {}

    def el(j):
        return objs.setdefault(j["i"], E(j))

    def cell(v):
        return [x.j["i"] for x in v] if type(v) is list else v.j["i"]
    names = None if c["names"] is None else [el(x) for x in c["names"]]
    out = []
    if "events" in c:
        saved, csv.reader = csv.reader, lambda f, dialect: f
        try:
            rd = csv.DictReader(Rows(c["events"], el), names, el(c["restkey"]), el(c["restval"]))
        finally:
            csv.reader = saved
        for _ in range(c["n"]):
            try:
                r = {"ok": [[k.j["i"], cell(v)] for k, v in next(rd).items()]}
            except Exception as e:
                r = {"x": enc_x(e)}
            n = rd._fieldnames
            out.append([r, rd.line_num, None if n is None else [x.j["i"] for x in n]])
        return {"ok": out}
    written = []
    f = type("F", (), {"write": lambda self, s: written.append([int(x) for x in s[:-2].split(",") if x])})()
    w = csv.DictWriter(f, names, el(c["restval"]), "raise" if c["raise"] else "ignore")

    def mk(d):
        return {el(k): el(v) for k, v in d}

    class It:
        """An iterator, since a generator cannot raise StopIteration."""
        def __init__(self, l):
            self.l = list(l)

        def __iter__(self):
            return self

        def __next__(self):
            if not self.l:
                raise StopIteration
            d = self.l.pop(0)
            if type(d) is dict:
                raise ERR[d["x"][0]](d["x"][1])
            return mk(d)
    for op, a in c["ops"]:
        del written[:]
        try:
            if op == "row":
                w.writerow(mk(a))
            elif op == "rows":
                assert w.writerows(None if a is None else It(a)) is None
            else:
                w.writeheader()
            r = "ok"
        except Exception as e:
            r = enc_x(e)
        out.append([r, [list(x) for x in written]])
    return {"ok": out}


def gen_dicts(r):
    ids = {}

    def exc_():
        return [r.choice(["TypeError", "ValueError", "StopIteration", "OSError"]), r.choice(["e1", "e2"])]
    flaky = r.random() < 0.3
    bad_repr = [flaky]

    def elem():
        i = r.randint(1, 12)
        if i not in ids:
            j = {"i": i, "c": (i - 1) % 7}
            if flaky:
                if r.random() < 0.08:
                    j["h"] = exc_()
                if r.random() < 0.08:
                    j["s"] = exc_()
                if bad_repr[0] and r.random() < 0.15:
                    j["r"] = exc_()
                    bad_repr[0] = False
            ids[i] = j
        return ids[i]

    def elems(n):
        return [elem() for _ in range(n)]

    def some_names():
        if r.random() < 0.6:
            seen, out = set(), []
            for x in elems(r.randint(0, 5)):
                if x["c"] not in seen:
                    seen.add(x["c"])
                    out.append(x)
            return out
        return elems(r.randint(0, 5))
    c = {"mod": "textlibs", "fn": "csv.dicts", "restkey": elem(), "restval": elem()}
    if r.random() < 0.5:
        c["names"] = r.choice([None, some_names()])
        line, evs = 0, []
        for _ in range(r.choice([0, 1, 2, 3, 5, 8])):
            line += r.choice([1, 1, 1, 2, 0])
            x = r.random()
            evs.append({"r": {"x": exc_()} if x < 0.08 else [] if x < 0.3 else elems(r.randint(1, 6)), "l": line})
        c["events"], c["n"] = evs, r.randint(1, 5)
        return c
    c["names"] = some_names()
    c["raise"] = r.random() < 0.6

    def a_dict():
        d, seen = [], set()
        pool = c["names"] if c["names"] and r.random() < 0.7 else None
        for _ in range(r.randint(0, 5)):
            k = r.choice(pool) if pool else elem()
            if "h" not in k and k["c"] not in seen:
                seen.add(k["c"])
                d.append([k, elem()])
        return d
    ops = []
    for _ in range(r.randint(1, 4)):
        op = r.choice(["row", "row", "rows", "rows", "header"])
        a = None
        if op == "row":
            a = a_dict()
        elif op == "rows" and r.random() < 0.95:
            a = [{"x": exc_()} if r.random() < 0.07 else a_dict() for _ in range(r.randint(0, 5))]
        ops.append([op, a])
    c["ops"] = ops
    return c


class Exact:
    """A value equal only to one of its type."""
    def __init__(self, v):
        self.v = v

    def __eq__(self, o):
        return type(o) is type(self.v) and o == self.v

    def __repr__(self):
        return repr(self.v)
