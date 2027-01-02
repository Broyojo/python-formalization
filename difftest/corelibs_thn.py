"""The thread handles of Modules/_threadmodule.c: lean/PyLean/CoreLibs/Thn against the C functions.

A case is one call for a handle with any fields, in two lists of handles, and the answers of the calls that it makes, each of which can also change a field. Compared are the result, the handle and the lists at the end, and the calls with their arguments in order. corelibs_thn_shim.c compiles the file as a whole."""

import common
from corelibs_cln import build

shim = build("corelibs_thn_shim")
COUNT = {}
FNS = "getstate setstate getident getos add clear remove new incref detach decref fork jointhread started join setdoneonce setdone objnew objdealloc objrepr objident objjoin objisdone objsetdone".split()
WEIGHT = [1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 4, 5, 3, 1, 12, 2, 4, 2, 2, 1, 1, 12, 4, 4]


def handle(rng):
    return [rng.choice([0, 5, 6, 50, 50, 2**63 - 1]), rng.choice([0, 7, 2**63 - 1]), rng.randrange(2), rng.choice([1, 2, 3, 3, 3, 3, 3, 4, 4]), rng.choice([0, 0, 1, 2]), rng.choice([0, 0, 1]), rng.choice([0, 0, 1]), rng.choice([1, 1, 1, 2, 3, 2**62])]


def other(rng):
    k = rng.randrange(6)
    return [k, [rng.choice([5, 50]), rng.choice([3, 8]), rng.randrange(2), rng.randrange(1, 5), rng.randrange(2), rng.randrange(2)][k]]


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    bad, late = rng.choice([0, 0, .05, .1, .3]), rng.choice([0, .1, .6])
    change = 0 if f == "fork" else rng.choice([0, 0, 0, .2])
    tape = [[2 if rng.random() < bad else 1 if rng.random() < late else 0, rng.choice([-5, 0, 1, 1, 9, 9]), other(rng) if rng.random() < change else None] for i in range(rng.choice([0, 6, 16, 30]))]
    lists = []
    for _ in range(2):
        l = list(range(1, 7))
        rng.shuffle(l)
        lists.append(l[:rng.randrange(7)])
    me = rng.randrange(1, 7)
    if f in ("new", "objnew", "add"):
        lists = [[i for i in l if i != me] for l in lists]
    a = rng.choice([1, 2, 3, 4]) if f == "setstate" else rng.choice([-1, -1, -1, 0, 1, 5, 10**9, -3])
    args = rng.choice([[], [], [None], [3], [0], [-1], [10**9], [10**9], [3, 4], [None, None, 1]])
    return dict(mod="corelibs", fn="thn.run", f=f, me=me, h=handle(rng), handles=lists[0], shutdown=lists[1], a=a, args=args, fork=[handle(rng) for _ in lists[0]] if f == "fork" else [], tape=tape)


GOOD = {"calloc": 1, "alloc": 1, "waittimed": 1, "myident": 50, "deadlineinit": 8, "deadlineget": 3, "format": 9, "ofnat": 9}


def run_python(c):
    log, tape = [], list(c["tape"])

    def told(what, *a):
        log.append(" ".join(map(str, (what, *a))))
        bad, v, ch = tape.pop(0) if tape else (0, 0, None)
        n, two = GOOD.get(what, 0), 0
        if what == "seconds":
            n, two = (-1, v) if bad == 2 else (0, a[0])
        elif bad and what == "deadlineget":
            # asked for twice, with an answer for each
            n = v
        elif bad == 1 and what == "waittimed":
            n = 0
        elif bad == 2:
            n = {"myident": 5, "detachthread": 1, "jointhread": 1, "finalizing": 1, "once": 1, "pendingcalls": -1}.get(what, 0)
        return n, two, ch and tuple(ch)

    r = shim.run(told, c["f"], c["me"], tuple(c["h"]), tuple(c["handles"]), tuple(c["shutdown"]), c["a"], tuple(c["args"]), tuple(map(tuple, c["fork"])))
    k = "%s %s" % (c["f"], "" if c["f"] == "fork" else "a number" if c["f"] in ("getident", "getos") and r[0] != "no" else r[0])
    if r[0] in (-1, "NULL") and log:
        k += " after " + log[-1]
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [str(x).replace(" ", "") for x in r] + log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
