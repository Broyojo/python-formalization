"""collections.OrderedDict (C), every method: ods and dicts with keys, iterables, mappings and a subclass that log and raise.

    python3 difftest/dictset_odict_rest.py [--cases N] [--seed S]

A program of operations runs on some ods. After it all ods are compared: items of the dict, keys of the list in both
directions, and __sizeof__. No key and no iterable changes an od. After an exception of
a key the list and the dict of an od can differ (odictobject.c:1643-1649); a program ends there, on both sides.
Keyword arguments go to the subclass only, which logs a str key and leaves it out.
"""
import collections
from collections import OrderedDict

import common

assert OrderedDict.__module__ == "collections" and type(OrderedDict.pop).__name__ == "method_descriptor"


class Oops(Exception):
    pass


class S:
    muted = True
    acts, log, calls = [], [], 0


def called(what, a=None, b=None):
    if S.muted:
        return
    S.log.append([what, a, b])
    n, S.calls = S.calls, S.calls + 1
    if S.acts and S.acts.pop(0):
        raise Oops(n)


class Key:
    __slots__ = "n", "h", "c"

    def __init__(self, n, h, c):
        self.n, self.h, self.c = n, h, c

    def __hash__(self):
        called("hash", ["k", self.n])
        return self.h

    def __eq__(self, other):
        called("eq", ["k", self.n], ["k", other.n])
        return self.c == other.c

    def __repr__(self):
        called("repr", ["k", self.n])
        return f"K{self.n}"


class Seq:
    def __init__(self, n, items):
        self.n, self.vals = n, items

    def __iter__(self):
        called("iter", ["sq", self.n])
        return SeqIter(self)


class SeqIter:
    def __init__(self, seq):
        self.n, self.it = seq.n, iter(list(seq.vals))

    def __iter__(self):
        return self

    def __next__(self):
        called("next", ["sq", self.n])
        return next(self.it)


class Mp:
    def __init__(self, seq):
        self.seq = seq

    @property
    def keys(self):
        called("attr")

        def keys():
            called("keys")
            return self.seq
        return keys

    def __getitem__(self, k):
        called("mget", enc(k))
        return 100 + k.n if type(k) is Key else 99


class Im:
    def __init__(self, seq):
        self.seq = seq

    @property
    def items(self):
        called("attr")

        def items():
            called("items")
            return self.seq
        return items


class Sub(OrderedDict):
    pass


class Loud(OrderedDict):
    def __getitem__(self, k):
        called("getitem", enc(k))
        return super().__getitem__(k)

    def __setitem__(self, k, v):
        called("setitem", enc(k))
        if type(k) is not str:
            super().__setitem__(k, v)

    def __contains__(self, k):
        called("contains", enc(k))
        return super().__contains__(k)

    def items(self):
        called("items")
        return super().items()

    def __getstate__(self):
        called("getstate")
        return 5


CLASSES = {0: OrderedDict, 1: Sub, 2: Loud, 9: dict}
BASE = OrderedDict.__basicsize__
assert BASE == Sub.__basicsize__ == Loud.__basicsize__
HEAD = {Key(0, 0, 0): 1}.__sizeof__() - dict.__basicsize__ - 8 - 5 * 24


def enc(o):
    if o is None or type(o) is int:
        return o
    if o is NotImplemented:
        return "NI"
    if o is iter:
        return "iter"
    if type(o) is bool:
        return ["b", o]
    if type(o) is str:
        return ["s", o]
    if type(o) is Key:
        return ["k", o.n]
    if type(o) is Seq:
        return ["sq", o.n]
    if isinstance(o, dict):
        return "od"
    if type(o) is tuple:
        return ["t", [enc(x) for x in o]]
    if type(o) is list:
        return ["l", [enc(x) for x in o]]
    if type(o) is type:
        return ["cls", next(c for c, t in CLASSES.items() if t is o)]
    raise AssertionError(repr(o))


def enc_exc(e):
    c = e.__context__
    if c is not None:
        e.__context__ = None
        return ["ctx", enc_exc(e), enc_exc(c)]
    if type(e) is Oops:
        return ["err", e.args[0]]
    assert type(e) is KeyError
    return ["KeyError", enc(e.args[0])]


def in_step(o):
    """Does the list have the keys of the dict? This can make the table od_fast_nodes anew, which the model does here too."""
    try:
        keys = list(o)
    except KeyError:
        return False
    return {id(k) for k in keys} == {id(k) for k in dict.keys(o)} and len(keys) == len(o)


def gen_case(rng):
    n = rng.choice([1, 2, 3, 4, 6, 8, 12, 24])
    classes = rng.randrange(1, n + 1) if rng.random() < 0.7 else n
    cls = [rng.randrange(classes) for _ in range(n)]
    of = [rng.choice([0, 1, 7, 8]) if rng.random() < 0.8 else rng.randrange(1000) for _ in range(classes)]
    nest = rng.random() < 0.15

    def key():
        return rng.randrange(n)

    def value(c):
        return 100 + c if rng.random() < 0.9 else rng.randrange(200, 210)

    ods, prev = [], None
    for i in range(rng.randrange(1, 5)):
        c = rng.choice([0, 0, 0, 1, 2, 2]) if i == 0 else rng.choice([0, 0, 1, 2, 9])
        if prev and rng.random() < 0.6:
            # equal to the one before, but for an od the order or an item can be another
            items = [[rng.choice([j for j in range(n) if cls[j] == cls[k]]), v] for k, v in prev]
            if rng.random() < 0.5:
                rng.shuffle(items)
            if items and rng.random() < 0.3:
                items[rng.randrange(len(items))][1] = 7
            if rng.random() < 0.2:
                items = items[1:]
        else:
            items = [[k, value(cls[k])] for k in (key() for _ in range(rng.choice([0, 1, 2, 5, 6, 8, 11])))]
        ods.append([c, items])
        seen = {}
        for k, v in items:
            k = next((j for j in seen if cls[j] == cls[k]), k)
            seen[k] = v
        prev = [[k, v] for k, v in seen.items()]

    # iterables: 0-2 of keys, 3-5 of pairs, the rest are pairs
    pairs = []

    def pair():
        size = 2 if rng.random() < 0.93 else rng.randrange(0, 4)
        pairs.append([["k", key()], ["val", rng.randrange(300, 310)], ["val", 1]][:size])
        return ["sq", 5 + len(pairs)] if rng.random() < 0.95 else ["val", 3]
    seqs = [[["k", key()] for _ in range(rng.choice([0, 1, 3, 7]))] for _ in range(3)]
    seqs += [[pair() for _ in range(rng.choice([0, 1, 2, 4]))] for _ in range(3)]
    seqs += pairs

    def other():
        r = rng.random()
        if r < 0.45:
            return ["od", rng.randrange(8)]
        if r < 0.6:
            return ["mp", rng.randrange(3)]
        if r < 0.75:
            return ["im", rng.randrange(3, 6)]
        if r < 0.95:
            return ["sq", rng.randrange(3, 6)]
        return ["val", 4]

    def op():
        i, r = rng.randrange(8), rng.randrange(100)
        if nest and r < 35:
            return ["set", i, key(), ["od", rng.randrange(8)]]
        if nest and r < 60:
            return ["repr", i]
        if r < 10:
            return ["set", i, key(), ["val", rng.randrange(200, 210)]]
        if r < 15:
            return ["del", i, key()]
        if r < 21:
            return ["setdefault", i, key(), rng.randrange(400, 410)]
        if r < 25:
            return ["pop", i, key(), rng.choice([None, 7])]
        if r < 28:
            return ["popitem", i, rng.random() < 0.5]
        if r < 30:
            return ["clear", i]
        if r < 37:
            return ["copy", i]
        if r < 45:
            return ["move", i, key(), rng.random() < 0.5]
        if r < 46:
            return ["sizeof", i]
        if r < 49:
            return ["reduce", i]
        if r < 52:
            return ["repr", i]
        if r < 57:
            return ["iter", i, rng.randrange(4), rng.random() < 0.5]
        if r < 66:
            return ["next"]
        if r < 69:
            return ["itreduce"]
        if nest:
            return ["move", i, key(), rng.random() < 0.5]
        if r < 77:
            return ["cmp", i, ["od", rng.randrange(8)] if rng.random() < 0.95 else ["val", 1],
                    rng.choice(["eq", "ne", "eq", "ne", "lt", "le", "gt", "ge"])]
        if r < 81:
            return [rng.choice(["or", "ror"]), i, other()]
        if r < 84:
            return ["ior", i, other()]
        if r < 94:
            args = [other() for _ in range(rng.choice([0, 1, 1, 1, 1, 1, 2, 3]))]
            kw = [[c, rng.randrange(9)] for c in "abc"[:rng.randrange(0, 3)]] if rng.random() < 0.5 else []
            return [rng.choice(["update", "init"]), i, args, kw]
        return ["fromkeys", rng.randrange(3), rng.choice([["sq", rng.randrange(3)], ["od", rng.randrange(8)], ["val", 3]]), 5]

    ops = [["iter", 0, rng.randrange(4), rng.random() < 0.5]] + [op() for _ in range(rng.randrange(1, 10))]
    p = rng.choice([0, 0, 0.03, 0.1, 0.3])
    return {"mod": "dictset", "fn": "odrest.ops", "base": BASE, "head": HEAD, "hash": [of[c] for c in cls], "cls": cls,
            "seqs": seqs, "ods": ods, "ops": ops, "acts": [rng.random() < p for _ in range(300)] if p else []}


def run_python(c):
    S.muted, S.acts, S.log, S.calls = True, list(c["acts"]), [], 0
    pool = [Key(i, h, k) for i, (h, k) in enumerate(zip(c["hash"], c["cls"]))]
    seqs = [Seq(i, None) for i in range(len(c["seqs"]))]
    mps, ims = [Mp(s) for s in seqs], [Im(s) for s in seqs]
    names = []

    def operand(j):
        kind, n = j
        return {"k": lambda: pool[n], "od": lambda: names[n % len(names)], "sq": lambda: seqs[n], "mp": lambda: mps[n],
                "im": lambda: ims[n], "val": lambda: n}[kind]()
    for s, items in zip(seqs, c["seqs"]):
        s.vals = [operand(j) for j in items]
    for k, items in c["ods"]:
        od = CLASSES[k]()
        for i, v in items:
            od[pool[i]] = v
        names.append(od)
    it, res = None, []

    def step(op, a):
        nonlocal it
        if op == "next":
            r = next(it, S)
            return ["s", "end"] if r is S else enc(r)
        if op == "itreduce":
            return enc(it.__reduce__())
        if op == "fromkeys":
            r = CLASSES[a[0]].fromkeys(operand(a[1]), a[2])
            assert type(r) is CLASSES[a[0]]
            names.append(r)
            return "new"
        ods = [o for o in names if type(o) is not dict]
        od = ods[a[0] % len(ods)]
        if op == "set":
            return OrderedDict.__setitem__(od, pool[a[1]], operand(a[2]))
        if op == "del":
            return OrderedDict.__delitem__(od, pool[a[1]])
        if op == "setdefault":
            return enc(od.setdefault(pool[a[1]], a[2]))
        if op == "pop":
            return enc(od.pop(pool[a[1]]) if a[2] is None else od.pop(pool[a[1]], a[2]))
        if op == "popitem":
            return enc(od.popitem(last=a[1]))
        if op == "clear":
            return od.clear()
        if op == "copy":
            r = od.copy()
            assert type(r) is type(od)
            names.append(r)
            return "new"
        if op == "move":
            return od.move_to_end(pool[a[1]], last=a[2])
        if op == "sizeof":
            return od.__sizeof__()
        if op == "reduce":
            *r, it = od.__reduce__()
            return [enc(x) for x in r]
        if op == "repr":
            return enc(repr(od))
        if op == "cmp":
            return enc(getattr(OrderedDict, f"__{a[2]}__")(od, operand(a[1])))
        if op in ("or", "ror"):
            r = getattr(OrderedDict, f"__{op}__")(od, operand(a[1]))
            if r is NotImplemented:
                return "NI"
            names.append(r)
            return "new"
        if op == "ior":
            assert OrderedDict.__ior__(od, operand(a[1])) is od
            return None
        if op in ("update", "init"):
            f = OrderedDict.update if op == "update" else OrderedDict.__init__
            return f(od, *[operand(j) for j in a[1]], **(dict(a[2]) if type(od) is Loud else {}))
        assert op == "iter"
        if a[1] == 3:
            it = reversed(od) if a[2] else iter(od)
        else:
            v = [OrderedDict.keys, OrderedDict.values, OrderedDict.items][a[1]](od)
            assert type(v).__name__ == ["odict_keys", "odict_values", "odict_items"][a[1]]
            it = reversed(v) if a[2] else iter(v)
        return "it"

    for op, *a in c["ops"]:
        S.muted, before, failed = False, len(S.log), False
        try:
            r = step(op, a)
        except (Oops, KeyError) as e:
            failed = type(e) is Oops
            r = ["raise", "KeyError", str(e)] if type(e.args[0]) is str else ["raise", enc_exc(e)]
        except (RuntimeError, TypeError, ValueError) as e:
            assert e.__context__ is None
            r = ["raise", type(e).__name__, str(e)]
        S.muted = True
        res.append([r, S.log[before:]])
        if failed and not all([type(o) is dict or in_step(o) for o in names]):
            break

    def dump(o):
        k = next(c for c, t in CLASSES.items() if t is type(o))
        items = [[enc(x), enc(v)] for x, v in dict.items(o)]
        if k == 9 or not in_step(o):
            return [k, items]
        return [k, items, [enc(x) for x in o], [enc(x) for x in reversed(o)], o.__sizeof__()]
    return {"ok": [res, [dump(o) for o in names]]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
