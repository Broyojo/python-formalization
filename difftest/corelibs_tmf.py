"""Small functions of _thread and its excepthook, of Modules/_threadmodule.c: lean/PyLean/CoreLibs/Tmf against the C functions.

A case is one call, with the answers of the calls that it makes, an int and an object each. Compared are the result and the calls with their arguments in order. corelibs_tmf_shim.c compiles the file as a whole. excepthook() gets its state from a call that the test answers, which is left out of the comparison there."""

import common
from corelibs_cln import build

shim = build("corelibs_tmf_shim")
COUNT = {}
FNS = "state bycls daemon exit interrupt lock ident native count stack ismain mainident file hook".split()
WEIGHT = [1, 2, 2, 1, 4, 2, 3, 1, 1, 8, 1, 1, 10, 16]
MIN = 53248


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    bad, none = rng.choice([0, 0, .1, .3]), rng.choice([0, .1, .3])
    tape = [[rng.choice([-1, -1, -2]) if rng.random() < bad else rng.choice([0, 1, 1]), 0 if rng.random() < bad else 1 if rng.random() < none else rng.choice([2**64 - 1, 10]) if f == "ident" and rng.random() < .5 else rng.randrange(10, 99)] for _ in range(rng.choice([0, 3, 12, 12]))]
    if f == "stack" and rng.random() < .5:
        arg = rng.choice([MIN - 1, MIN, MIN + 1, 2**63 - 1, -2**63, 2**63, 1, 0, -1, 1 << 20])
    else:
        arg = rng.choice([None, None, None, 0, 2, 2, 15, 64, 65, -1, 2**31 - 1, 2**31, "x", 1 << 20, 1 << 20])
    objs = [rng.randrange(10, 99), rng.choice([2, 20, 21, 22, 23, 24, 25, 26]), rng.choice([1, 30]), rng.choice([1, 40]), rng.choice([1, 51, 52])]
    if f == "hook":
        objs[0] = int(rng.random() < .95)
    return dict(mod="corelibs", fn="tmf.run", f=f, objs=objs, arg=arg, flags=rng.choice([0, 2048, 1024, 4096, 6144, 65535, 63487]), count=rng.choice([0, 1, 7, 2**62]), main=rng.randrange(2), mainthread=rng.choice([1, 70, 2**63]), tape=tape)


def fits(c):
    """An int that the format takes; else the real parser refuses it, which is a str in the case of the model"""
    b = 63 if c["f"] == "stack" else 31
    return c["arg"] is None or isinstance(c["arg"], int) and -2**b <= c["arg"] < 2**b


def run_python(c):
    log, tape = [], list(c["tape"])
    hide = c["f"] == "hook"

    def told(what, *a):
        nonlocal hide
        if hide and what == "modulestate":
            hide = False
            return 0, 0
        log.append(" ".join(map(str, (what, *a))))
        return tuple(tape.pop(0)) if tape else (0, 50)

    r = shim.run(told, c["f"], tuple(c["objs"]), () if c["arg"] is None else (c["arg"],), c["flags"], c["count"], c["main"], c["mainthread"])
    k = "%s %s" % (c["f"], r if r in (0, 1, -1) or isinstance(r, str) else "a number")
    if r in (0, -1) and log and c["f"] != "file" or r == -1:
        k += " after " + log[-1].split(" ")[0] + (" " + " ".join(log[-1].split(" ")[1:5]) if log[-1].startswith("raise") else "")
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [str(r), *log]}


def gen(rng):
    c = gen_case(rng)
    if not fits(c):
        c["arg"] = "x" if c["arg"] == "x" else "x%d" % c["arg"]
    return c


def run(c):
    a = c["arg"]
    return run_python(dict(c, arg=int(a[1:]) if isinstance(a, str) and len(a) > 1 else a))


if __name__ == "__main__":
    try:
        common.main(gen, run, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
