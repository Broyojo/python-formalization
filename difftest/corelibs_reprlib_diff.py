"""Differential test of Lib/reprlib.py against lean/PyLean/CoreLibs/Reprlib/.

Usage: python3 difftest/corelibs_reprlib_diff.py [--cases N] [--seed S]

Objects are ints, strs and scripted objects, of classes named like the built-in containers and others. Every operation on a scripted object
writes to a log and takes its outcome from a tape: a value, ValueError, KeyboardInterrupt, and at times a new limit for the Repr instance.
`id`, `sorted`, `list` and `get_ident` are replaced in the module, so that ids are fixed and sorting is one scripted step.
"""

import math
import reprlib
import sys

import common

STATE = {}
LIMS = "maxlevel maxtuple maxlist maxarray maxdict maxset maxfrozenset maxdeque maxstring maxlong maxother".split()


def unlimited(f, x):
    """`f(x)` for an int or a text of any number of digits."""
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return f(x)
    finally:
        sys.set_int_max_str_digits(old)


def take(line):
    STATE["log"].append(line)
    if not STATE["tape"]:
        return None
    e = STATE["tape"].pop(0)
    if "set" in e:
        setattr(STATE["r"], *e["set"])
    if type(e["v"]) is bool:
        raise KeyboardInterrupt("S") if e["v"] else ValueError("S")
    return e["v"]


def num(v):
    if type(v) is dict and "i" in v:
        return abs(unlimited(int, v["i"])) % 1000
    return abs(v) if type(v) is int else len(v) if type(v) in (str, list) else 0


def text(v):
    return v if type(v) is str else "v"


def dec(v):
    if type(v) is dict:
        return KINDS[v["o"] % 12](v["o"]) if "o" in v else unlimited(int, v["i"])
    return v


def is_atom(v):
    return v is not None and type(v) is not list


def name(x):
    if type(x) is list:
        return "[" + ", ".join(map(name, x)) + "]"
    return f"S{x.k}" if isinstance(x, Scripted) else "'" + x + "'" if type(x) is str else unlimited(str, x)


class Iter:
    def __init__(self, k):
        self.k = k

    def __iter__(self):
        return self

    def __next__(self):
        v = take(f"next S{self.k}")
        if not is_atom(v):
            raise StopIteration
        return dec(v)


class Scripted:
    def __init__(self, k):
        self.k = k

    def __len__(self):
        return num(take("len " + name(self)))

    def __iter__(self):
        take(f"iter S{self.k}")
        return Iter(self.k)

    def __getitem__(self, key):
        v = take(f"{name(self)}[{name(key)}]")
        return dec(v) if is_atom(v) else 0

    def __bool__(self):
        return num(take("bool " + name(self))) != 0

    @property
    def typecode(self):
        return text(take("typecode " + name(self)))

    @property
    def __class__(self):
        take(f"class S{self.k}")
        return type(self)

    def __repr__(self):
        return text(take("repr " + name(self)))


TYPES = [("tuple", "builtins"), ("list", "builtins"), ("array", "array"), ("set", "builtins"), ("frozenset", "builtins"),
         ("deque", "collections"), ("dict", "builtins"), ("my type", "m"), ("plain", "m"), ("list", "other"), ("raises", "m"), ("none", None)]
KINDS = [type(n, (Scripted,), {"__module__": m}) for n, m in TYPES]


class R(reprlib.Repr):
    repr_none = None

    def repr_my_type(self, x, level):
        return text(take(f"my {name(x)} {level}"))

    @property
    def repr_raises(self):
        take("raises")
        raise ValueError("raises")


def fake(what):
    def f(x):
        v = take(f"{what} {name(x)}")
        return [dec(e) for e in v] if type(v) is list else []
    return f


reprlib.sorted, reprlib.list = fake("sorted"), fake("list")
reprlib.id = lambda x: STATE["ids"](x)
reprlib.get_ident = lambda: STATE["thread"]


def ident(x):
    return 4096 + x.k if type(x) in KINDS else 48879


FNS = ("repr repr1 repr1 repr1 _possibly_sorted repr_instance _join _repr_iterable repr_tuple repr_list repr_array repr_set repr_frozenset "
       "repr_deque repr_dict repr_dict repr_str repr_str repr_int repr_int recursive init decorate").split()
TEXTS = ["", "a", "ab", "'", '"', "a'b", "\\", "\n\n\n", "abcdefgh", "a\\b\nc'd\"e", "x" * 25, "\n" * 18, "0123456789" * 4]


def atom(rng):
    t = rng.random()
    if t < 0.55:
        return {"o": rng.randrange(36)}
    if t < 0.75:
        return rng.choice(TEXTS)
    return rng.choice([0, 1, -1, 7, 12345, -99999]) if t < 0.95 else big(rng)


def big(rng):
    n = rng.choice([3, 10, 38, 39, 40, 41, 42, 60, 639, 640, 641, 700])
    s = "9" * n if rng.random() < 0.5 else "1" + "0" * (n - 1)
    return {"i": rng.choice(["", "-"]) + s}


def huge(v):
    """The ints of more than 640 digits in a case."""
    if type(v) is dict and "i" in v:
        if len(v["i"].lstrip("-")) > 640:
            yield v["i"]
    elif type(v) in (dict, list):
        for w in v.values() if type(v) is dict else v:
            yield from huge(w)


def ev(rng):
    t = rng.random()
    v = (False if t < 0.04 else True if t < 0.05 else rng.randrange(4) if t < 0.35 else atom(rng) if t < 0.75
         else None if t < 0.82 else [atom(rng) for _ in range(rng.randrange(4))])
    e = {"v": v}
    if rng.random() < 0.05:
        e["set"] = [rng.choice(LIMS), rng.randrange(-2, 8)]
    return e


def node(rng, depth):
    return {"fn": rng.choice([0, 0, 1, 1, 2]), "obj": rng.randrange(3), "thread": rng.randrange(1, 3), "raises": rng.random() < 0.2, "catches": rng.random() < 0.5,
            "kids": [node(rng, depth - 1) for _ in range(rng.randrange(3))] if depth else []}


ATTRS = "__module__ __doc__ __name__ __qualname__ __annotate__ __type_params__".split()


def gen(rng):
    fn = rng.choice(FNS)
    case = {"mod": "corelibs", "fn": "reprlib." + fn}
    if fn == "recursive":
        return case | {"node": node(rng, rng.randrange(6))}
    if fn == "init":
        names = LIMS + ["fillvalue", "indent"]
        kw = [[n, rng.choice(["0", "-1", "'x'", "None", "99"])] for n in rng.sample(names, rng.randrange(5))]
        return case | {"kw": kw, "bad": rng.choice(names + [""] * 6)}
    if fn == "decorate":
        good = ["'m'", "'d'", "'n'", "'q'", "None", "()"]
        attrs = []
        for n, g in zip(ATTRS, good):
            t = rng.random()
            if t < 0.85:
                attrs.append([n, g if t < 0.75 else rng.choice(["'z'", "None", "()", "error"])])
        return case | {"attrs": attrs}
    x = atom(rng) if fn in ("repr", "repr1", "repr_instance") else {"o": rng.randrange(36)}
    if fn == "repr_str":
        x = rng.choice(TEXTS) if rng.random() < 0.5 else "".join(rng.choice("ab'\"\\\n") for _ in range(rng.randrange(50)))
    if fn == "repr_int":
        x = big(rng) if rng.random() < 0.7 else rng.randrange(-1000, 1000)
    lims = [rng.choice([6, 6, 5, 4, 3, 2, 1, 0]) for _ in LIMS]
    lims[8:] = [rng.choice([30, 40, 20, 10, 5, 4, 3, 2, 0, -3]) for _ in range(3)]
    if rng.random() < 0.1:
        lims[rng.randrange(11)] = rng.choice([-1, -2, -5, 2**63 - 1 if rng.random() < 0.01 else 9, 2**63, -(2**63), -(2**63) - 1])
    # maxlevel is a count of indents, so it stays small.
    lims[0] = max(-3, min(lims[0], 9))
    indent = None if rng.random() < 0.5 else rng.choice([0, 1, 2, 4, -1, "", "--", ">", {"t": "<class 'float'>"}, {"t": "<class 'list'>"}])
    case |= {
        "x": x, "level": rng.choice([6, 6, 3, 2, 1, 1, 0, -1, 8]), "lims": lims, "indent": indent, "fill": rng.choice(["...", "...", "", "<more>"]),
        "max": 640, "tape": [ev(rng) for _ in range(rng.randrange(1, 40))],
        "pieces": [rng.choice(["a", "", "bc", "x\ny"]) for _ in range(rng.randrange(4))], "trail": rng.choice(["", ",", ";;"])}
    ints = {n for n in huge(case)}
    return case | {"log10": [[n, int(math.log10(abs(unlimited(int, n))))] for n in sorted(ints)]}


def outcome(f):
    try:
        return f()
    except BaseException as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def run_recursive(case):
    log = []
    STATE.update(thread=0, ids=lambda x: x)
    todo = []

    def make(me):
        @reprlib.recursive_repr(f"fill{me}")
        def user(obj):
            d, t = todo[-1], STATE["thread"]
            log.append(f"in {me}:{obj}@{t}")
            out = f"{me}:{obj}("
            for k in d["kids"]:
                try:
                    out += call(k) + ","
                except ValueError:
                    if not d["catches"]:
                        raise
                    out += "E,"
            if d["raises"]:
                raise ValueError(str(obj))
            return out + ")"
        return user

    def call(d):
        old, STATE["thread"] = STATE["thread"], d["thread"]
        todo.append(d)
        try:
            return users[d["fn"]](d["obj"])
        finally:
            STATE["thread"] = old
            todo.pop()

    users = [make(k) for k in range(3)]
    r = outcome(lambda: call(case["node"]))
    sets = [next(c.cell_contents for c in u.__closure__ if type(c.cell_contents) is set) for u in users]
    assert len({id(s) for s in sets}) == 3
    return {"ok": [r, log, [len(s) for s in sets]]}


def run_init(case):
    log = []

    class L(reprlib.Repr):
        def __setattr__(self, n, v):
            log.append(f"{n}={v!r}")
            if n == case["bad"]:
                raise ValueError(n)

    kw = {n: {"0": 0, "-1": -1, "'x'": "x", "None": None, "99": 99}[v] for n, v in case["kw"]}
    return {"ok": [outcome(lambda: (L(**kw), None)[1]), log]}


def run_decorate(case):
    attrs = dict(case["attrs"])
    vals = {"None": None, "()": ()}

    class U:
        def __getattribute__(self, n):
            if n not in attrs:
                raise AttributeError(n)
            if attrs[n] == "error":
                raise ValueError(n)
            return vals[attrs[n]] if attrs[n] in vals else attrs[n].strip("'")

    u = U()

    def go():
        f = reprlib.recursive_repr("fill")
        w = f(u)
        assert w.__wrapped__ is u
        new = type(f) is type(w) is type(go) and w is not u and w is not f and f.__name__ == "decorating_function"
        return [[f"{n}={getattr(w, n)!r}" for n in ATTRS] + ["__wrapped__=user"], new,
                [len(c.cell_contents) for c in w.__closure__ if type(c.cell_contents) is set]]
    return {"ok": [outcome(go)]}


def run(case):
    fn = case["fn"].split(".")[1]
    if fn in ("recursive", "init", "decorate"):
        return globals()["run_" + fn](case)
    i = case["indent"]
    r = R(fillvalue=case["fill"], indent=(1.5 if "float" in i["t"] else []) if type(i) is dict else i, **dict(zip(LIMS, case["lims"])))
    STATE.update(log=[], tape=list(case["tape"]), r=r, ids=ident)
    x, level = dec(case["x"]), case["level"]
    if fn == "repr":
        f = lambda: r.repr(x)
    elif fn == "_possibly_sorted":
        f = lambda: name(reprlib._possibly_sorted(x))
    elif fn == "_join":
        f = lambda: r._join(case["pieces"], level)
    elif fn == "_repr_iterable":
        f = lambda: r._repr_iterable(x, level, "<", ">", r.maxlist, case["trail"])
    else:
        f = lambda: getattr(r, fn)(x, level)
    sys.set_int_max_str_digits(640)
    out = outcome(f)
    return {"ok": [out, STATE["log"]]}


if __name__ == "__main__":
    common.main(gen, run)
