"""The normal forms of Modules/unicodedata.c, nfd_nfkd(), nfc_nfkc() and the counting sort: lean/PyLean/CoreLibs/Ucf against the C functions.

A case is one call with a text, a database and the request for memory that is refused, if there is one. The result, what was asked for and given back in order, and a write beyond a buffer are compared. corelibs_ucf_shim.c compiles the whole file;
the case has what its tables say about the characters that can come up, and the model answers with a number that is in no table where it asks for another one."""

import common
from corelibs_cln import build

shim = build("corelibs_ucf_shim")
DATA, INDEX, COMP, FIRST, LAST, (TOTAL,) = (shim.array(i) for i in range(6))
FACTS = [shim.facts(c) for c in range(0x110000)]
MARKS = [c for c in range(0x110000) if FACTS[c][0]]
CLASSES = {}
for c in MARKS:
    CLASSES.setdefault(FACTS[c][0], []).append(c)
MAPPED = [c for c in range(0x110000) if DATA[FACTS[c][1]] >> 8]
CANONICAL = [c for c in MAPPED if not DATA[FACTS[c][1]] & 255]
LONG = [c for c in MAPPED if DATA[FACTS[c][1]] >> 8 > 3]
FIXED = [c for c in range(0x110000) if FACTS[c][3]]
NEW = [c for c in MAPPED if FACTS[c][2] == 0]
SEATS = [s + i for s, n, _ in FIRST[:-1] for i in range(n + 1)]
ENDS = [s + i for s, n, _ in LAST[:-1] for i in range(n + 1)]


def find(table, c):
    return next((i + c - s for s, n, i in table if s and s <= c <= s + n), None)


def composite(a, b):
    f, l = find(FIRST, a), find(LAST, b)
    if f is None or l is None:
        return 0
    return COMP[INDEX[(f * TOTAL + l) >> 2] * 4 + (f * TOTAL + l) % 4]


PAIRS = [(a, b) for a in SEATS for b in ENDS if composite(a, b)]
COUNT = {}


def step(c, older, k):
    """What c is decomposed to in one step, None for nothing"""
    if 0xAC00 <= c < 0xAC00 + 11172:
        t = (c - 0xAC00) % 28
        return [0x1100 + (c - 0xAC00) // 588, 0x1161 + (c - 0xAC00) % 588 // 28] + [0x11A7 + t] * (t > 0)
    _, at, new, fixed = FACTS[c]
    if older and fixed:
        return [fixed]
    at = 0 if older and new == 0 else at
    n = DATA[at] >> 8
    return DATA[at + 1:at + 1 + n] if n and (k or not DATA[at] & 255) else None


def text(rng):
    out = []
    for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 9, 12])):
        k = rng.randrange(13)
        if k == 0:
            out.append(rng.choice([0x41, 0x61, 0x20, 0xC5, 0x212B, 0xFDFA, 0x1E9B, 0x10FFFF, 0x80]))
        elif k == 1:
            out.append(rng.choice(MAPPED))
        elif k == 2:
            out.append(rng.choice(LONG))
        elif k == 3:
            out.append(rng.choice(CANONICAL))
        elif k == 4:
            out.append(rng.choice([0xAC00, 0xAC01, 0xAC1B, 0xAC1C, 0xD7A3, 0xD7A4, 0xABFF, 0xAC00 + rng.randrange(11172)]))
        elif k in (5, 6):
            l, v, t = rng.choice([0x1100, 0x1112, 0x1113, 0x10FF, 0x1105]), rng.choice([0x1161, 0x1175, 0x1176, 0x1160]), rng.choice([0x11A7, 0x11A8, 0x11C2, 0x11C3])
            out += [l, v, t][rng.choice([0, 0, 0, 1]):rng.choice([1, 2, 3, 3, 3])]
        elif k in (7, 8):
            # a pair of the composition, with marks between the two
            a, b = rng.choice(PAIRS)
            out += [a] + [rng.choice(CLASSES[rng.choice(list(CLASSES))]) for _ in range(rng.choice([0, 0, 1, 2]))] + [b] + rng.choice([[], [], [b], [rng.choice(ENDS)]])
        elif k == 9:
            out.append(rng.choice(FIXED + NEW[:20]))
        elif k == 10:
            out.append(rng.choice(NEW))
        else:
            out += marks(rng, rng.choice([1, 2, 3, 3, 4]))
    if rng.random() < .15:
        out += marks(rng, rng.choice([18, 19, 20, 21, 25, 40]))
        out.append(0x41)
        out += marks(rng, rng.choice([0, 3, 19, 20, 22, 41]))
    if rng.random() < .05:
        # greek with its three marks: two compositions one after the other
        out += [0x3B1, *rng.sample([0x313, 0x301, 0x345, 0x300, 0x323], 4)]
    return out


def marks(rng, n):
    some = rng.sample(list(CLASSES), rng.choice([1, 2, 5]))
    return [rng.choice(CLASSES[rng.choice(some)][:60]) for _ in range(n)]


def gen_case(rng):
    s, older, k = text(rng), rng.choice([0, 0, 0, 1, 1, 2]), rng.randrange(2)
    f = rng.choice(["nfd", "nfd", "nfc", "nfc", "nfc", "sort"])
    case = dict(mod="corelibs", fn="ucf.run", f=f, s=s, older=int(older == 1), null=int(older == 2), k=k, no=-1, start=0, end=0, room=0, wide=0)
    if f == "sort":
        s = case["s"] = marks(rng, rng.randrange(6)) + s[:30]
        a = rng.randint(0, len(s))
        b = rng.choice([len(s), rng.randint(a, len(s))])
        case.update(start=a, end=b, room=b - a + rng.choice([0, 0, 3]), wide=rng.randrange(2))
    elif rng.random() < .3:
        case["no"] = rng.choice([0, 1, 2, 2, 3, 3, 4, 5])
    chars, todo = set(), list(s)
    while todo:
        c = todo.pop()
        if c not in chars:
            chars.add(c)
            todo += step(c, older == 1, k) or []
    at = sorted({0} | {FACTS[c][1] for c in chars})
    heads, todo, index, comp = set(), [c for c in chars if find(FIRST, c) is not None], {}, {}
    ends = [(c, find(LAST, c)) for c in chars if find(LAST, c) is not None]
    while todo and f == "nfc":
        a = todo.pop()
        if a in heads:
            continue
        heads.add(a)
        for b, l in ends:
            i = find(FIRST, a) * TOTAL + l
            index[i >> 2] = INDEX[i >> 2]
            j = INDEX[i >> 2] * 4 + i % 4
            comp[j] = COMP[j]
            if comp[j]:
                chars.add(comp[j])
                if find(FIRST, comp[j]) is not None:
                    todo.append(comp[j])
    def rows(table):
        near = {i + d for i, (s, n, _) in enumerate(table) if any(s <= c <= s + n for c in chars) for d in (-1, 0, 1)} | {len(table) - 1}
        return [table[i] for i in sorted(near) if 0 <= i < len(table)]
    case.update(facts=[[c, *FACTS[c]] for c in sorted(chars)], data=[[i + j, DATA[i + j]] for i in at for j in range((DATA[i] >> 8) + 1)], index=sorted(map(list, index.items())), comp=sorted(map(list, comp.items())), first=rows(FIRST), last=rows(LAST), total=TOTAL)
    return case


def run_python(c):
    s = "".join(map(chr, c["s"]))
    if c["f"] == "sort":
        r, over = shim.sort(s, c["start"], c["end"], c["room"], c["wide"])
        kind = "same" if r == c["s"] else "moved"
        r = "%s over %d" % (r, over)
    else:
        v, over, log = shim.form(1 if c["older"] else 2 if c["null"] else 0, s, c["f"] == "nfc", c["k"], c["no"])
        words = ["%s %s %d" % (e[0], " ".join(str(ord(x)) for x in e[1]) if type(e[1]) is str else e[1], e[2]) if type(e) is tuple else e for e in log]
        kind = ("same" if v == s else "another") if type(v) is str else "%s at %s" % (v.decode(), next(e[0] for e in log if type(e) is tuple and not e[2]))
        if type(v) is str and c["f"] == "nfc":
            kind += " copy" if sum(e[0] == "str" for e in log if type(e) is tuple) == 2 else " of nfd"
        for w in ("grow", "resize"):
            n = sum(type(e) is tuple and e[0] == w for e in log)
            if n:
                COUNT["with %s %s" % (w, min(n, 2))] = COUNT.get("with %s %s" % (w, min(n, 2)), 0) + 1
        r = "%s over %d log %s" % (v.decode() if type(v) is bytes else "ok " + " ".join(str(ord(x)) for x in v), over, ", ".join(words))
    kind = "%s %s" % (c["f"], kind)
    COUNT[kind] = COUNT.get(kind, 0) + 1
    return {"ok": r}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
