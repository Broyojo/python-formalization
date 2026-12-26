"""collections.OrderedDict (C) with keys whose __hash__ and __eq__ are logged and raise: pop, popitem, iterators, dealloc.

    python3 difftest/dictset_odict_any.py [--cases N] [--seed S]

An od is built, then a program of operations runs on it and on one iterator. dict.__delitem__ and dict.__setitem__ on the od
give the states in which the list and the dict differ; nothing is added after that, and no key changes the od.
"""
import sys
import weakref
from collections import OrderedDict

import common

assert OrderedDict.__module__ == "collections" and type(OrderedDict.pop).__name__ == "method_descriptor"


class Oops(Exception):
    pass


class S:
    """The log and the acts of one case."""
    muted = True
    acts, log, calls = [], [], 0


def called(what):
    if S.muted:
        return
    S.log.append(what)
    n, S.calls = S.calls, S.calls + 1
    if S.acts and S.acts.pop(0):
        raise Oops(n)


class Key:
    __slots__ = "n", "h", "c"

    def __init__(self, n, h, c):
        self.n, self.h, self.c = n, h, c

    def __hash__(self):
        called(["hash", self.n])
        return self.h

    def __eq__(self, other):
        called(["eq", self.n, other.n])
        return self.c == other.c


KINDS = [[True, False], [False, True], [True, True]]


def gen_ops(rng):
    n = rng.choice([1, 2, 3, 4, 5, 6, 8, 12])
    classes = rng.randrange(1, n + 1)
    cls = [rng.randrange(classes) for _ in range(n)]
    of = [rng.choice([0, 1, 7, 8]) if rng.random() < 0.8 else rng.randrange(1000) for _ in range(classes)]
    init, seen = [], set()
    for k in rng.sample(range(n), n):
        if cls[k] not in seen and rng.random() < 0.9:
            seen.add(cls[k])
            init.append(k)
    ops = [["iter", rng.choice(KINDS) + [rng.random() < 0.5]]]
    quiet = rng.random() < 0.4
    for _ in range(rng.randrange(1, 14)):
        k = rng.randrange(n)
        r = rng.random()
        if r < 0.45:
            ops.append(["next"])
        elif r < 0.55:
            ops.append(["iter", rng.choice(KINDS) + [rng.random() < 0.5]])
        elif r < 0.62:
            ops.append(["set", k, rng.randrange(200, 300)])
        elif quiet:
            ops.append(["next"])
        elif r < 0.67:
            ops.append(["del", k])
        elif r < 0.73:
            ops.append(["ddel", k])
        elif r < 0.88:
            ops.append(["pop", k, rng.choice([None, 7])])
        else:
            ops.append(["popitem", rng.random() < 0.5])
    # what is left, in order
    ops += [["iter", [True, True, rng.random() < 0.5]]] + [["next"]] * (n + 2)
    p = rng.choice([0, 0, 0.05, 0.2])
    return {"mod": "dictset", "fn": "odany.ops", "hash": [of[c] for c in cls], "cls": cls, "init": init, "ops": ops,
            "acts": [rng.random() < p for _ in range(40)] if p else []}


def enc(o):
    if isinstance(o, Key):
        return ["k", o.n]
    if type(o) is tuple:
        return ["p", enc(o[0]), enc(o[1])]
    return o


def run_ops(c):
    S.muted, S.acts, S.log, S.calls = True, list(c["acts"]), [], 0
    pool = [Key(i, h, k) for i, (h, k) in enumerate(zip(c["hash"], c["cls"]))]
    od = OrderedDict()
    for k in c["init"]:
        od[pool[k]] = 100 + k
    it, res = None, []

    def step(op, a):
        nonlocal it
        if op == "next":
            return next(it, None)
        if op == "pop":
            return od.pop(pool[a[0]]) if a[1] is None else od.pop(pool[a[0]], a[1])
        if op == "popitem":
            return od.popitem(last=a[0])
        S.muted = True
        if op == "iter":
            view = od.items() if a[0][0] and a[0][1] else od.keys() if a[0][0] else od.values()
            it = reversed(view) if a[0][2] else iter(view)
        elif op == "set":
            if dict.__contains__(od, pool[a[0]]):
                dict.__setitem__(od, pool[a[0]], a[1])
        else:
            try:
                (OrderedDict if op == "del" else dict).__delitem__(od, pool[a[0]])
            except KeyError:
                pass

    for op, *a in c["ops"]:
        S.muted, before = False, len(S.log)
        try:
            r = enc(step(op, a))
        except Oops as e:
            r = ["raise", ["err", e.args[0]]]
        except KeyError as e:
            r = ["raise", "KeyError", str(e)] if type(e.args[0]) is str else ["raise", ["KeyError", enc(e.args[0])]]
        except RuntimeError as e:
            r = ["raise", "RuntimeError", str(e)]
        S.muted = True
        res.append([r, S.log[before:]])
    return {"ok": [res, [[enc(k), v] for k, v in dict.items(od)]]}


class Fin:
    """An object whose finalizer is in the log."""

    def __init__(self, n, log):
        self.n, self.log = n, log

    def __del__(self):
        self.log.append(["del", self.n])


def gen_dealloc(rng):
    n = rng.randrange(0, 5)
    gone = [rng.random() < 0.3 for _ in range(n)]
    # key i is object 2 * i, its value 2 * i + 1; `ents` in the order in which the dict lets them go
    ents = [o for i in range(n) if not gone[i] for o in (2 * i, 2 * i + 1)]
    refs = [None if rng.random() < 0.2 else [i, rng.random() < 0.3] for i in range(rng.randrange(0, 5))]
    return {"mod": "dictset", "fn": "odany.dealloc", "ents": ents, "nodes": [2 * i for i in range(n)],
            "gone": gone, "inst": 100 if rng.random() < 0.6 else None, "refs": refs}


def run_dealloc(c):
    log, unraisable = [], []
    od = OrderedDict()
    for k in c["nodes"]:
        od[Fin(k, log)] = Fin(k + 1, log)
    for k in [k for k, g in zip(c["nodes"], c["gone"]) if g]:
        dict.__delitem__(od, next(x for x in dict.keys(od) if x.n == k))
    if c["inst"] is not None:
        od.x = Fin(c["inst"], log)

    def make(i, raises):
        def cb(r):
            log.append(["cb", i, r() is not None])
            if raises:
                raise ValueError(i)
        return weakref.ref(od, cb)
    # the newest one is first in the list
    refs = [weakref.ref(od) if r is None else make(*r) for r in reversed(c["refs"])]
    log.clear()
    old, sys.unraisablehook = sys.unraisablehook, lambda u: unraisable.append(str(u.exc_value))
    try:
        del od
    finally:
        sys.unraisablehook = old
    r = {"ok": [list(log), unraisable]}
    del refs
    return r


def gen_case(rng):
    return gen_dealloc(rng) if rng.random() < 0.15 else gen_ops(rng)


def run_python(c):
    return run_ops(c) if c["fn"] == "odany.ops" else run_dealloc(c)


if __name__ == "__main__":
    common.main(gen_case, run_python)
