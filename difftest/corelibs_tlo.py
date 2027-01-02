"""_thread._local of Modules/_threadmodule.c: lean/PyLean/CoreLibs/Tlo against the C functions.

A case is one call for an object with any fields, and the answers of the calls that it makes, each of which can also change a field. Compared are the result, the fields at the end, and the calls with their arguments in order. corelibs_tlo_shim.c compiles the file as a whole."""

import common
from corelibs_cln import build

shim = build("corelibs_tlo_shim")
COUNT = {}
FNS = ["dummydealloc", "watch", "dummies", "made", "new", "clear", "dealloc", "dict", "setattro", "getattro", "callback"]
WEIGHT = [1, 3, 2, 5, 8, 1, 1, 8, 8, 10, 4]
WHERE = ["key", "sentinel", "args", "kw", "dicts", "dogs"]


def other(rng, i):
    """A field that other code changes; the key of a thread, once made, is there until the thread ends."""
    k = rng.randrange(6)
    return [k, "c%d" % i if k == 0 else rng.choice([None, "c%d" % i])]


def gen_case(rng):
    bad = rng.choice([0, 0, .05, .1, .3])
    full = rng.random() < .6
    fields = [w if full or rng.random() < .6 else None for w in WHERE]
    if rng.random() < .4:
        fields[0] = fields[1] = None
    change = rng.choice([0, 0, 0, .2])
    yes = rng.choice([.1, .5, .8])
    tape = [[-1 if rng.random() < bad else int(rng.random() < yes), "o%d" % i, other(rng, i) if rng.random() < change else None] for i in range(rng.choice([0, 4, 14, 14]))]
    maybe = lambda x: x if rng.random() < .7 else None
    f = rng.choices(FNS, WEIGHT)[0]
    if f == "watch" and fields[0] is None:
        # create_localdummies() is always called before
        fields[0] = "key"
    return dict(mod="corelibs", fn="tlo.run", f=f, fields=fields, weak=rng.randrange(2), init=rng.randrange(2), exact=rng.randrange(2), args=["x", maybe("y") if f != "callback" else "y", "z"] if f != "new" else [maybe("x"), maybe("y"), None], tape=tape)


def run_python(c):
    log, tape = [], list(c["tape"])

    def told(*a):
        log.append(" ".join("NULL" if x is None else x for x in a))
        if not tape:
            return 0, "o", None
        n, o, ch = tape.pop(0)
        return n, o, ch and tuple(ch)

    r, m = shim.run(told, c["f"], tuple(c["fields"]), c["weak"], c["init"], c["exact"], tuple(c["args"]))
    r = "NULL" if r is None else " ".join(r) if isinstance(r, tuple) else str(r)
    k = "%s %s" % (c["f"], "object" if r[0] in "oc" else r)
    if log and c["f"] in ("getattro", "setattro", "made", "dict", "new") and r in ("NULL", "-1"):
        k += " after " + log[-1].split()[0]
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [r, " ".join("NULL" if x is None else x for x in m), *log]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
