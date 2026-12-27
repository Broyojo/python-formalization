"""collections.OrderedDict (C): the order of the keys, with keys that are equal and are different objects.

    python3 difftest/dictset_odict_order.py [--cases N] [--seed S]

A program of operations runs on some ods and dicts: assignment, setdefault, pop, move_to_end, update with a list of pairs, a dict or
another od, copy, a new od from what __reduce__ gives, == and !=, and the iterators. It compares each outcome, and at the end the items of
all, and the keys of the ods backwards. Keys are told apart by their number, not by ==.
"""
import copy
from collections import OrderedDict

import common

assert type(OrderedDict.pop).__name__ == "method_descriptor"


class Key:
    __slots__ = "n",

    def __init__(self, n):
        self.n = n

    def __hash__(self):
        return self.n % 10 % 4

    def __eq__(self, other):
        return self.n % 10 == other.n % 10


def gen_case(rng):
    keys = rng.sample(range(40), rng.choice([2, 3, 5, 12]))
    key = lambda: rng.choice(keys)
    val = lambda: rng.randrange(3)
    ops, isod = [], []

    def new(od):
        ops.append(["new" if od else "dict"])
        isod.append(od)

    new(True)
    if rng.random() < .8:
        new(rng.random() < .5)
    for _ in range(rng.randrange(16)):
        i = rng.randrange(len(isod))
        if not isod[i]:
            ops.append(rng.choice([["dset", i, key(), val()]] * 3 + [["ddel", i, key()]]))
            continue
        op = rng.choice("set set set setdefault pop pop move move update update copy reduce cmp cmp iter new twin".split())
        j = rng.randrange(len(isod))
        if op in ("set", "setdefault"):
            ops.append([op, i, key(), val()])
        elif op == "pop":
            ops.append([op, i, key(), rng.choice([None, val()])])
        elif op == "move":
            ops.append([op, i, key(), rng.random() < .5])
        elif op == "update":
            ops.append([op, i, j if j != i and rng.random() < .5 else [[key(), val()] for _ in range(rng.randrange(6))]])
        elif op in ("copy", "reduce"):
            ops.append([op, i])
            isod.append(True)
        elif op == "cmp":
            ops.append([op, i, j, rng.random() < .7])
        elif op == "iter":
            ops.append([op, i, rng.randrange(4), rng.random() < .5])
        elif op == "new":
            new(rng.random() < .5)
        else:   # the same pairs, perhaps in another order, then a comparison
            od = rng.random() < .5
            new(od)
            n = len(isod) - 1
            for k in rng.sample(keys, len(keys)) if rng.random() < .5 else keys:
                ops.append(["set", i, k, k % 3])
                ops.append(["set" if od else "dset", n, k, k % 3])
            ops.append(["cmp", i, n, rng.random() < .7])
    return {"mod": "dictset", "fn": "odorder.run", "ops": ops}


def run_python(c):
    pool = {n: Key(n) for n in range(40)}
    names, res = [], []

    def enc(x):
        if type(x) is Key:
            return x.n
        if type(x) in (list, tuple):
            return [enc(y) for y in x]
        return x

    def step(op, a):
        if op in ("new", "dict"):
            names.append(OrderedDict() if op == "new" else {})
            return "od"
        od = names[a[0]]
        if op in ("set", "dset"):
            od[pool[a[1]]] = a[2]
            return None
        if op == "ddel":
            return od.pop(pool[a[1]], None)
        if op == "setdefault":
            return od.setdefault(pool[a[1]], a[2])
        if op == "pop":
            return od.pop(pool[a[1]], *[d for d in a[2:] if d is not None])
        if op == "move":
            return od.move_to_end(pool[a[1]], last=a[2])
        if op == "update":
            return od.update([(pool[k], v) for k, v in a[1]] if type(a[1]) is list else names[a[1]])
        if op in ("copy", "reduce"):
            names.append(od.copy() if op == "copy" else copy._reconstruct(od, None, *od.__reduce__()))
            assert type(names[-1]) is OrderedDict and names[-1] == od
            return "od"
        if op == "cmp":
            return od == names[a[1]] if a[2] else od != names[a[1]]
        v = [od, od.keys(), od.items(), od.values()][a[1]]
        return list(reversed(v) if a[2] else v)

    for op, *a in c["ops"]:
        try:
            r = enc(step(op, a))
        except KeyError as e:
            r = ["raise", "KeyError", enc(e.args[0])]
        res.append([] if r == () else r)
    return {"ok": [res, [[enc(list(o.items())), enc(list(reversed(o)))] if type(o) is OrderedDict else enc(list(o.items())) for o in names]]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
