"""Python/hamt.c: lean/PyLean/CoreLibs/Hamt against the hamt of _testinternalcapi.

A case is a list of operations on hamts, whose keys and values are stand-ins with a hash and a class of the case, ints and None. The stand-ins log each call of
`__hash__` and `__eq__`; some calls raise. The answers of a key do not change (the limit that the frame of the entries states);
the hashes of two equal keys can differ. Each object that an operation gives is told by its number, so the
same object and a new one are two answers."""

import weakref

import _testinternalcapi

import common


class Boom(Exception):
    pass


class S:
    log, calls, bad = [], 0, ()


def call(name, a, b):
    S.calls += 1
    S.log.append([name, enc(a), enc(b)])
    if S.calls in S.bad:
        raise Boom("#%d" % S.calls)


class Base:
    def __init__(self, n, h, c):
        self.n, self.h, self.c = n, h, c

    def __hash__(self):
        call("hash", self, None)
        return self.h

    def __eq__(self, other):
        call("eq", self, other)
        return isinstance(other, Base) and other.c == self.c


class Key(Base):
    pass


class ErrKey(Base, KeyError):
    """No subclass of Key: of a subclass on the right side `==` asks the right side first."""


def make(raw):
    return [(ErrKey if e else Key)(i, int(h), int(k)) for i, (h, k, e) in enumerate(raw)]


Hamt = type(_testinternalcapi.hamt())
T = {"hamts": [], "its": [], "keys": []}


def index(l, v):
    for i, x in enumerate(l):
        if x is v:
            return i
    l.append(v)
    return len(l) - 1


def enc(v):
    t = type(v)
    if v is None or v is NotImplemented:
        return ["n"] if v is None else ["ni"]
    if t is bool:
        return ["b", v]
    if t is int:
        return ["i", str(v)]
    if t is Key or t is ErrKey:
        return ["k", v.n]
    if t is Hamt:
        return ["h", index(T["hamts"], v)]
    if t is tuple:
        return ["t"] + [enc(x) for x in v]
    if t.__name__ in ("items", "keys", "values"):
        return ["it", index(T["its"], v)]
    return ["?", t.__name__]


def dec(j):
    if j[0] == "n":
        return None
    if j[0] == "i":
        return int(j[1])
    return T[{"k": "keys", "h": "hamts", "it": "its"}[j[0]]][j[1]]


OPS = {
    "new": lambda *a: Hamt(*a),
    "set": lambda h, *a: h.set(*a),
    "get": lambda h, *a: h.get(*a),
    "delete": lambda h, k: h.delete(k),
    "len": len,
    "contains": lambda h, k: k in h,
    "sub": lambda h, k: h[k],
    "eq": lambda a, b: a == b,
    "ne": lambda a, b: a != b,
    "slot_lt": lambda a, b: Hamt.__lt__(a, b),
    "slot_ge": lambda a, b: Hamt.__ge__(a, b),
    "slot_eq": lambda a, b: Hamt.__eq__(a, b),
    "slot_ne": lambda a, b: Hamt.__ne__(a, b),
    "items": lambda h: h.items(),
    "keys": lambda h: h.keys(),
    "values": lambda h: h.values(),
    "iter": iter,
    "next": next,
    "itlen": len,
}


def one(name, args):
    if name == "drain":
        out = [enc(x) for x in dec(args[0]).items()]
        return out + [["raise", "StopIteration", ""]]
    try:
        return enc(OPS[name](*[dec(a) for a in args]))
    except ErrKey as e:
        e.__traceback__ = None  # its frames would keep the hamt alive
        return ["self", enc(e)]
    except KeyError as e:
        assert len(e.args) <= 1
        return ["key", enc(e.args[0])] if e.args else ["raise", "KeyError", ""]
    except Exception as e:
        return ["raise", type(e).__name__, str(e)]


def drop(args):
    n = args[0][1]
    gone = []
    w = weakref.ref(T["hamts"][n], lambda _: gone.append("callback"))
    T["its"].clear()
    T["hamts"].clear()
    if w() is None:
        gone.append("freed")
    return gone


def run_python(c):
    S.log, S.calls, S.bad = [], 0, ()
    T["hamts"], T["its"] = [_testinternalcapi.hamt()], []
    T["keys"] = make(c["raw"])
    S.bad = set(c["bad"])
    out = []
    for name, *args in c["ops"]:
        S.log = []
        if name == "drop":
            log = drop(args)
            out.append([["dropped"], log])
        else:
            r = one(name, args)
            out.append([r, S.log])
    return {"ok": out}


def hashes(rng, n):
    kind = rng.choice(["small", "small", "word", "deep", "deep", "same", "wide", "mix", "mix"])
    base = rng.choice([0, 7, -5, 2**31 - 3, 123456789])
    pool = [rng.randrange(-(2**60), 2**60) for _ in range(3)]

    def one():
        k = kind if kind != "mix" else rng.choice(["small", "deep", "same", "wide", "word"])
        if k == "small":
            return rng.randrange(-3, 40)
        if k == "word":
            return rng.randrange(-(2**31), 2**32)
        if k == "deep":
            return base + sum(rng.choice([0, 0, 1, 31]) * 32**i for i in rng.sample(range(7), 2))
        if k == "same":
            return rng.choice(pool)
        return rng.choice([1, 2, 3]) * 2**32 + rng.randrange(4)

    return [one() for _ in range(n)]


def gen_case(rng):
    big = rng.random() < 0.12
    n = rng.randrange(17, 46) if big else rng.randrange(1, 13)
    hs = hashes(rng, n)
    if big and rng.random() < 0.7:
        hs = [rng.choice([i, i, i, i, i + 32 * rng.randrange(3)]) for i in range(n)]
        if rng.random() < 0.3:
            hs = [h * 32 for h in hs]
        rng.shuffle(hs)
    classes = [i if rng.random() < 0.75 else rng.randrange(n) for i in range(n)]
    if rng.random() < 0.8:
        for i in range(n):
            hs[i] = hs[classes[i]] if classes[classes[i]] == classes[i] else hs[i]
    raw = [[str(h), str(k), rng.random() < 0.1] for h, k in zip(hs, classes)]
    bad = sorted({rng.randrange(1, 60 if not big else 300) for _ in range(rng.choice([1, 2, 5]))}) if rng.random() < 0.3 else []
    c = {"mod": "corelibs", "fn": "hamt.run", "raw": raw, "keys": [[str(-2 if int(h) == -1 else int(h)), k, e] for h, k, e in raw], "bad": bad, "none": str(hash(None)), "ops": []}

    S.log, S.calls, S.bad = [], 0, set(bad)
    T["hamts"], T["its"] = [_testinternalcapi.hamt()], []
    T["keys"] = make(raw)

    def do(name, *args):
        c["ops"].append([name, *args])
        return one(name, args)

    key = lambda: ["k", rng.randrange(n)] if rng.random() < 0.93 else rng.choice([["n"], ["i", "1"], ["i", "-1"], ["i", "-2"], ["i", "33"], ["i", "0"]])
    val = lambda: rng.choice([["n"], ["i", "1"], ["i", "1"], ["i", "2"], ["k", rng.randrange(n)]])
    ham = lambda: ["h", len(T["hamts"]) - 1 if rng.random() < 0.6 else rng.randrange(len(T["hamts"]))]
    anything = lambda: rng.choice([ham, ham, ham, ham, val])()
    if big or rng.random() < 0.5:
        order = list(range(n))
        rng.shuffle(order)
        for i in order:
            do("set", ["h", len(T["hamts"]) - 1], ["k", i], val())
        if rng.random() < 0.4:
            rng.shuffle(order)
            for i in order[: rng.randrange(1, n + 1)]:
                do("delete", ["h", len(T["hamts"]) - 1], ["k", i])
        if rng.random() < 0.4:
            h = ["h", 0]
            for i in order:
                p = ["h", len(T["hamts"]) - 1]
                r = do("set", h, ["k", i], val())
                h = r if r[0] == "h" else h
            do("eq", h, p)
    for _ in range(rng.randrange(3, 25)):
        o = rng.choice(["set"] * 7 + ["delete"] * 4 + ["get", "get", "get", "sub", "contains", "len", "eq", "eq", "ne", "slot_eq", "slot_ne", "slot_lt", "slot_ge", "items", "keys", "values", "iter", "next", "next", "next", "next", "itlen", "new", "again", "again"])
        if o == "set":
            a = [key(), val()]
            if rng.random() < 0.04:
                a = [val() for _ in range(rng.choice([0, 1, 3, 4]))]
            do(o, ham(), *a)
        elif o == "again":
            h = T["hamts"][ham()[1]]
            p = [(k, v) for k, v in h.items()]
            if p:
                k, v = rng.choice(p)
                do("set", enc(h), enc(k), enc(v))
        elif o == "get":
            a = [key()] + ([val()] if rng.random() < 0.5 else [])
            if rng.random() < 0.06:
                a = [val() for _ in range(rng.choice([0, 3, 4]))]
            do(o, ham(), *a)
        elif o in ("delete", "sub", "contains"):
            do(o, ham(), key())
        elif o in ("eq", "ne"):
            a, b = ham(), anything()
            if b[0] != "k":
                do(o, a, b)
        elif o.startswith("slot"):
            do(o, ham(), anything())
        elif o in ("next", "itlen"):
            if T["its"]:
                do(o, ["it", rng.randrange(len(T["its"]))])
        elif o == "new":
            do(o, *[val() for _ in range(rng.choice([0, 1, 2]))])
        else:
            do(o, ham())
    for i in range(len(T["hamts"])):
        if i > len(T["hamts"]) - 6 or rng.random() < 0.3:
            do("drain", ["h", i])
            do("len", ["h", i])
    c["ops"].append(["drop", ham()])
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
