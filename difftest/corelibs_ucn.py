"""The quick check, normalize(), is_normalized(), the sort of a short run and the search in the tables of the composition of Modules/unicodedata.c: lean/PyLean/CoreLibs/Ucn against the C functions.

A case is one call. The classes and the bytes for the quick check come from the C tables, and what nfd_nfkd() and nfc_nfkc() give comes from these functions themselves. corelibs_ucn_shim.c compiles the whole file."""

import common
from corelibs_cln import build

shim = build("corelibs_ucn_shim")
CLASS = {}
for c in range(0x110000):
    CLASS.setdefault(shim.record(c), []).append(c)
KEYS = sorted(CLASS)
MARKS = [k for k in KEYS if k[0]]
TABLES = [shim.reindexes(0), shim.reindexes(1)]
# the law for the search asks for this
assert all(x[0] + x[1] < y[0] for l in TABLES for x, y in zip(l[:-1], l[1:-1])) and all(l[-1][0] == 0 and all(x[0] > 0 for x in l[:-1]) for l in TABLES)
COUNT = {}


def text(rng, marks):
    out = []
    for _ in range(rng.choice([0, 1, 2, 3, 5, 8])):
        k = rng.randrange(6)
        if k < 2 and not marks:
            out.append(rng.randrange(128) if k else rng.choice([0xE9, 0xC5, 0x212B, 0xAC00, 0xFB01, 0xFDFA, 0x1100, 0x1161, 0x41]))
        elif k == 2 and not marks:
            out.append(rng.choice(CLASS[rng.choice(KEYS)]))
        else:
            out.append(rng.choice(CLASS[rng.choice(MARKS)]))
    if not marks and rng.random() < .3:
        # in order: the quick check goes on to the end
        out.sort(key=lambda c: shim.record(c)[0])
        out = [c for c in out if rng.random() < .5 or not shim.record(c)[1]]
    return [c for c in out if not 0xD800 <= c < 0xE000 or rng.random() < .1]


def gen_case(rng):
    f = rng.choice(["sort", "find", "quick", "quick", "is", "is", "normalize", "normalize"])
    case = dict(mod="corelibs", fn="ucn.run", f=f, s=[], start=0, end=0, wide=0, table=[], code=0, which=-1, older=0, nfc=0, k=0, yes=0, form="", bad=0, result=None, recs=[])
    if f == "find":
        which = rng.choice([-1, 0, 1])
        table = [] if which < 0 else TABLES[which]
        if which < 0:
            at = 1
            for _ in range(rng.randrange(6)):
                at += rng.randrange(5)
                n = rng.randrange(4)
                table.append((at, n, rng.randrange(300)))
                at += n + 1
            table.append((0, 0, 0))
        r = rng.choice(table)
        case.update(which=which, table=table, code=max(0, r[0] + rng.choice([0, -1, r[1], r[1] + 1, rng.randint(0, 5)])))
        return case
    if f == "sort":
        s = text(rng, True) + text(rng, rng.random() < .8)
        if rng.random() < .1:
            s = [rng.randrange(256) for _ in s]
        a = rng.choice([0, rng.randint(0, len(s))])
        case.update(s=s, start=a, end=rng.choice([len(s), rng.randint(a, len(s))]), wide=rng.randrange(2))
    else:
        nfc, k = rng.randrange(2), rng.randrange(2)
        name = ("NFK" if k else "NF") + "DC"[nfc]
        s, older = text(rng, False), rng.choice([0, 0, 0, 1, 2])
        if rng.random() < .1:
            s = [rng.randrange(128) for _ in range(rng.randrange(1, 4))]
        if f != "quick" and rng.random() < .3:
            s = list(map(ord, shim.form(older, "".join(map(chr, s)), nfc, k)))
        bad = int(f != "quick" and rng.random() < .15)
        form = name if rng.random() < .9 else rng.choice(["", "nfc", "NFC ", "NFKCD", "NF", "N\0FC", "NFC\0", "\u0143FC"])
        case.update(s=s, older=older, nfc=nfc, k=k, yes=rng.randrange(2), form=form, bad=bad)
        if f != "quick":
            case["result"] = None if bad else list(map(ord, shim.form(older, "".join(map(chr, s)), nfc, k)))
    case["recs"] = [[c, *shim.record(c)] for c in sorted(set(case["s"]))]
    return case


def run_python(c):
    f, s = c["f"], "".join(map(chr, c["s"]))
    if f == "sort":
        r = shim.sort(s, c["start"], c["end"], c["wide"])
        k = "same" if r == c["s"] else "moved"
    elif f == "find":
        r = shim.find(c["table"] if c["which"] < 0 else c["which"], c["code"])
        k = "none" if r < 0 else "found"
    elif f == "quick":
        r = shim.quick(c["older"], s, c["nfc"], c["k"], c["yes"])
        k = "%d %s%s" % (r, "older " if c["older"] == 1 else "ascii " if s.isascii() else "", "yes_only" if c["yes"] else "")
    else:
        shim.set_no_memory(c["bad"])
        try:
            # a str of one Latin character is the same object however it was made
            made = c["older"] == 1 and c["form"] in ("NFC", "NFKC", "NFD", "NFKD") and len(s) == 1
            x = shim.both(f == "is", c["older"], c["form"], s)
            r = "bool %d" % x if type(x) is bool else "input" if x is s and (len(s) > 1 or not made) else "made " + " ".join(str(ord(y)) for y in x)
            k = r if type(x) is bool else r.split()[0]
        except (ValueError, MemoryError) as e:
            r = k = "error %s %s" % (type(e).__name__, e)
        finally:
            shim.set_no_memory(False)
    COUNT[f + " " + k] = COUNT.get(f + " " + k, 0) + 1
    return {"ok": str(r)}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
