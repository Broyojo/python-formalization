"""The grapheme clusters of Modules/unicodedata.c: lean/PyLean/CoreLibs/Ucg against the C functions.

A case is one call of a rule with any numbers, one step from any state, or an iterator over a str until it is over, where the memory can fail. The records of the characters come from the C tables. corelibs_ucg_shim.c compiles the whole file."""

import types

import common
from corelibs_cln import build

shim = build("corelibs_ucg_shim")
mod = shim.module(types.SimpleNamespace(name="unicodedata"))
CLASS = {}
for c in range(0x110000):
    CLASS.setdefault(shim.record(c), []).append(c)
KEYS = sorted(CLASS)
by = lambda test: [k for k in KEYS if test(*k)]
RI, ZWJ, EXT, PICT = by(lambda g, i, p: g == 6), by(lambda g, i, p: g == 13), by(lambda g, i, p: g == 5), by(lambda g, i, p: p)
LINK, CONS, JOIN = by(lambda g, i, p: i == 1), by(lambda g, i, p: i == 2), by(lambda g, i, p: i == 3)
HANGUL, CTRL = by(lambda g, i, p: 8 <= g <= 12), by(lambda g, i, p: 2 <= g <= 4)
COUNT = {}
BIG = [0, 1, 2, -1, -2, 5, -5, 40, 2**63 - 1, -2**63, 2**31]


def text(rng):
    keys = []
    for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 5])):
        k = rng.randrange(8)
        few = lambda l: [rng.choice(l) for _ in range(rng.choice([0, 1, 1, 2]))]
        if k == 0:
            keys += [rng.choice(KEYS) for _ in range(rng.randrange(1, 5))]
        elif k == 1:
            keys += [rng.choice(RI)] * rng.randrange(1, 6)
        elif k == 2:
            keys += [rng.choice(PICT), *few(EXT), rng.choice(ZWJ), *few(ZWJ + EXT)[:rng.randrange(2)], rng.choice(PICT)]
        elif k == 3:
            keys += [rng.choice(CONS), *few(JOIN), rng.choice(LINK), *few(JOIN + LINK), rng.choice(CONS)]
        elif k == 4:
            keys += [rng.choice(HANGUL) for _ in range(rng.randrange(1, 5))]
        elif k == 5:
            keys += [rng.choice(CTRL) for _ in range(rng.randrange(1, 4))]
        elif k == 6:
            keys += [rng.choice(CONS), *few(JOIN), rng.choice(CONS + PICT)]
        else:
            keys += few(by(lambda g, i, p: g in (0, 1, 7)))
    return [rng.choice(CLASS[k]) for k in keys]


def gen_case(rng):
    f = rng.choice(["pict", "incb", "ri", "break", "break", "next", "next", "iter", "iter", "iter", "iter"])
    a = [rng.randrange(4), rng.randrange(15), rng.randrange(2), 0, 0]
    if f == "incb":
        a[1] = rng.randrange(5)
    if f == "ri":
        a[0] = rng.randrange(2)
        a[1] = rng.choice([6, rng.randrange(15)])
    if f == "break":
        a = [rng.randrange(14), rng.randrange(14), rng.randrange(4), rng.randrange(2), rng.randrange(4)]
        if rng.random() < .2:
            a[:2] = 6, 6
    s = text(rng) if f in ("next", "iter") else []
    n = len(s)
    start, end = (rng.choice([0, 0, 0, 0, 0, rng.choice(BIG), rng.randint(-n - 1, n + 1)]), rng.choice([2**63 - 1, 2**63 - 1, 2**63 - 1, n, n, rng.choice(BIG), rng.randint(-n - 1, n + 1)]))
    pos = 0
    if f == "next":
        start, end = rng.randint(0, n), rng.choice([n, n, rng.randint(0, n)])
        pos = rng.choice([-1, min(start + 1, n), rng.randint(start, n)])
        a = [rng.randrange(14), rng.randrange(4), rng.randrange(4), rng.randrange(2), 0]
    bad = rng.choice([-1, -1, -1, 0, 1, 1, 2, 3]) if f == "iter" else -1
    return dict(mod="corelibs", fn="ucg.run", f=f, a=a, s=s, recs=[[c, *shim.record(c)] for c in sorted(set(s))], start=start, pos=pos, end=end, bad=bad)


def run_python(c):
    f, s = c["f"], "".join(map(chr, c["s"]))
    if f == "next":
        r = shim.next_break(s, c["start"], c["pos"], c["end"], *c["a"][:4])
        k = "over" if r[0] < 0 else "end" if r[0] == c["end"] else "break"
        out = [" ".join(map(str, map(int, r)))]
    elif f != "iter":
        k = str(shim.rule(f, *c["a"]))
        out = [k]
    else:
        out, over, k = [], 0, "fine"
        try:
            shim.set_no_memory(c["bad"] == 0)
            it = mod.iter_graphemes(s, c["start"], c["end"])
            n = 0
            while over < 2:
                n += 1
                try:
                    shim.set_no_memory(c["bad"] == n)
                    x = next(it)
                    out.append("%d %d %r %s" % (x.start, x.end, x, " ".join(str(ord(y)) for y in str(x))))
                except StopIteration:
                    over += 1
                    out.append("over")
                except MemoryError:
                    k = "no memory"
                    out.append("memory")
        except MemoryError:
            k = "no iterator"
            out.append("memory")
        finally:
            shim.set_no_memory(False)
        if k == "fine":
            k = "%s clusters%s" % (min(len(out) - 2, 3), " joined" if any(len(x.split()) > 5 for x in out) else "")
    COUNT[f + " " + k] = COUNT.get(f + " " + k, 0) + 1
    return {"ok": out}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
