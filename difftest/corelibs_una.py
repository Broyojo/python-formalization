"""The names of Modules/unicodedata.c: lean/PyLean/CoreLibs/Una against the C functions.

A case is one call, with the tables of CPython or with a packed table that is made from a few names here. Of the tables of CPython the case has the bytes of the nodes on the way, and the places and codes that are asked for; the model has 255 for another byte."""

import os
import tempfile
from pathlib import Path

import common
import corelibs_cln

CUT = '#include "unicodename_db.h"'
POINTERS = CUT + """
#define packed_real packed_name_dawg
static const unsigned char *const real_dawg = packed_name_dawg; static const unsigned char *const real_index1 = dawg_codepoint_to_pos_index1; static const unsigned short *const real_index2 = dawg_codepoint_to_pos_index2; static const unsigned int *const real_codes = dawg_pos_to_codepoint;
static const unsigned char *dawg_ = packed_name_dawg, *index1_ = dawg_codepoint_to_pos_index1; static const unsigned short *index2_ = dawg_codepoint_to_pos_index2; static const unsigned int *codes_ = dawg_pos_to_codepoint;
"""
# what follows uses the pointers; the arrays keep their names for the tests behind the marker at the end
NAMES = {"packed_name_dawg[": "dawg_[", "dawg_codepoint_to_pos_index1[": "index1_[", "dawg_codepoint_to_pos_index2[": "index2_[", "dawg_pos_to_codepoint[": "codes_["}
text = (corelibs_cln.SRC / "Modules/unicodedata.c").read_text()
head, tail = text.split(CUT)
for old, new in NAMES.items():
    assert old in tail
    tail = tail.replace(old, new)
tail += "\n#define index1_real dawg_codepoint_to_pos_index1\n#define index2_real dawg_codepoint_to_pos_index2\n#define codes_real dawg_pos_to_codepoint\n"
with tempfile.TemporaryDirectory() as tmp:
    Path(tmp, "una_cut.c").write_text(head + POINTERS + tail)
    os.environ["CPATH"] = "%s:%s/Modules" % (tmp, corelibs_cln.SRC)
    shim = corelibs_cln.build("corelibs_una_shim")
    del os.environ["CPATH"]
DEFAULT = object()
shim.set_given(DEFAULT)
REAL, INDEX1, INDEX2, CODES, ALIASES, SEQS, RANGES = (shim.real(i) for i in range(7))
PREFIXES = ["HANGUL SYLLABLE ", "CJK UNIFIED IDEOGRAPH-", "TANGUT IDEOGRAPH-", "CJK COMPATIBILITY IDEOGRAPH-", "EGYPTIAN HIEROGLYPH-", "KHITAN SMALL SCRIPT CHARACTER-", "NUSHU CHARACTER-"]
ALIAS, SEQ = 0xF0000, 0xF0200
COUNT = {}


def varint(b, i):
    n = s = 0
    while True:
        n |= (b[i] & 127) << s
        s += 7
        i += 1
        if b[i - 1] < 128:
            return n, i


def node(b, off):
    """final, the number of names, the edges (label, target), and the end"""
    n, i = varint(b, off)
    edges, target, first = [], i, True
    while True:
        e, j = varint(b, i)
        if first and not e:
            return n & 1, n >> 1, edges, j
        target += e >> 2
        size, j = (1, j) if e & 2 else (b[j], j + 1)
        edges.append((bytes(b[j:j + size]), target))
        i, first = j + size, False
        if e & 1:
            return n & 1, n >> 1, edges, i


def way(b, name=None, pos=None):
    """The pieces of the table that a search reads: each node on the way, and the numbers of the nodes behind its edges"""
    off, out = 0, set()
    while True:
        fin, _, edges, end = node(b, off)
        out.add((off, end))
        for _, t in edges:
            out.add((t, varint(b, t)[1]))
        if name is not None:
            go = [(l, t) for l, t in edges if name.upper().startswith(l)]
            if not go:
                return sorted(out)
            name, off = name[len(go[0][0]):], go[0][1]
        else:
            if fin:
                if not pos:
                    return sorted(out)
                pos -= 1
            for l, t in edges:
                n = varint(b, t)[0] >> 1
                if pos < n:
                    off = t
                    break
                pos -= n
            else:
                return sorted(out)


def number(n):
    out = []
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    return out + [n]


def pack(names):
    """A packed table with these names, where equal ends are one node"""
    made, order = {}, []

    def make(ns):
        key = frozenset(ns)
        if key in made:
            return made[key]
        edges = []
        for c in sorted({n[0] for n in ns if n}):
            sub = [n for n in ns if n and n[0] == c]
            l = os.path.commonprefix(sub)
            edges.append((l, make([n[len(l):] for n in sub])))
        made[key] = len(order)
        order.append(("" in ns, len(key), edges))
        return made[key]

    make(names)
    n = len(order)
    nodes = [(f, c, sorted([(n - 1 - t, l) for l, t in e])) for f, c, e in reversed(order)]
    at = [0] * n
    while True:
        out, new = [], []
        for f, c, edges in nodes:
            new.append(len(out))
            out += number(c << 1 | f)
            prev = len(out)
            if not edges:
                out.append(0)
            for i, (t, l) in enumerate(edges):
                out += number(max(0, at[t] - prev) << 2 | (len(l) == 1) << 1 | (i == len(edges) - 1))
                prev = at[t]
                out += ([] if len(l) == 1 else [len(l)]) + list(l.encode())
        if new == at:
            return bytes(out)
        at = new


def few(rng):
    """A few names with equal beginnings and ends"""
    parts = ["A", "B", "AB", "LETTER ", "LATIN ", "SIGN", "-1", "X", "SMALL ", "CJK ", "HANGUL "]
    return sorted({"".join(rng.choice(parts) for _ in range(rng.choice([1, 1, 2, 2, 3, 5]))) for _ in range(rng.choice([1, 2, 3, 6, 12, 40]))} | ({""} if rng.random() < .1 else set()))


def spoil(rng, s):
    """The name, or nearly"""
    k = rng.randrange(14)
    i = rng.randrange(len(s) + 1)
    if k == 0:
        return s[:i]
    if k == 1:
        return s + rng.choice(["A", " ", "\0", "-", "é", "}"])
    if k == 2:
        return s[:i] + rng.choice("AZ- 09\0x") + s[i + 1:]
    if k == 3:
        return s[:i] + s[i + 1:]
    if k in (4, 5):
        return s.lower()
    if k == 6:
        return "".join(rng.choice([c.lower(), c]) for c in s)
    return s


def computed(rng):
    """A name of the computed kind, or nearly"""
    k = rng.randrange(7)
    if not k:
        col = [["G", "GG", "N", "D", "DD", "R", "M", "B", "BB", "S", "SS", "", "J", "JJ", "C", "K", "T", "P", "H"], ["A", "AE", "YA", "YAE", "EO", "E", "YEO", "YE", "O", "WA", "WAE", "OE", "YO", "U", "WEO", "WE", "WI", "YU", "EU", "YI", "I"],
               ["", "G", "GG", "GS", "N", "NJ", "NH", "D", "L", "LG", "LM", "LB", "LS", "LT", "LP", "LH", "M", "B", "BS", "S", "SS", "NG", "J", "C", "K", "T", "P", "H"]]
        return PREFIXES[0] + "".join(rng.choice(c) for c in col)
    a, b, i = rng.choice(RANGES)
    c = rng.choice([a, b, a - 1, b + 1, rng.randint(a, b), rng.choice([0, 0xFFF, 0x1000, 0x10FFFF, 0x110000, 0xFFFFFF])])
    return PREFIXES[i if rng.random() < .8 else k] + rng.choice(["%04X", "%04X", "%04X", "%04x", "%05X", "%X", "%07X"]) % c


def code(rng):
    k = rng.randrange(9)
    if k == 0:
        a, b, _ = rng.choice(RANGES)
        return rng.choice([a, b, a - 1, b + 1, rng.randint(a, b)])
    if k == 1:
        return rng.randint(0xAC00, 0xD7A3)
    if k == 2:
        return ALIAS + rng.choice([-1, 0, len(ALIASES) - 1, len(ALIASES), rng.randrange(len(ALIASES))])
    if k == 3:
        return SEQ + rng.choice([-1, 0, len(SEQS) - 1, len(SEQS), rng.randrange(len(SEQS))])
    if k == 4:
        return rng.choice([0, 31, 32, 65, 0x7F, 0x10FFFF, 0x110000, 0xFFFFFFFF, rng.randrange(0x110000)])
    return rng.choice(CODES)


def gen_case(rng):
    f = rng.choice(["prefix", "varint", "match", "node", "edge", "search", "search", "inverse", "inverse", "syllable", "hex", "getname", "getname", "getcode", "getcode", "alias", "capiname", "capicode", "name", "name", "name", "lookup", "lookup", "lookup"])
    if f == "node":
        f = rng.choice(["node", "final", "count"])
    c = dict(mod="corelibs", fn="una.run", f=f, older=0, mem=[], a=0, b=0, c=0, d=0, real=1, bytes=[], pos1=[], pos2=[], codes=[], alias=[], seqs=[], old=[])
    if f in ("varint", "node", "final", "count", "edge"):
        b = [rng.choice([0, 1, 2, 3, 127, rng.randrange(128)]) for _ in range(12)]
        for i in range(rng.choice([0, 0, 1, 2, 4])):
            b[1 + i] |= 128
        b[5] &= 15
        c.update(real=0, bytes=[[0, *b]], a=1)
        if f == "edge":
            c.update(a=rng.randrange(2), b=rng.randrange(1000), c=1)
        return c
    if f == "match":
        l = [rng.choice(b"ABC- ") for _ in range(rng.randrange(0, 5))]
        m = [x + 32 * (x > 64 and rng.random() < .4) for x in l]
        if rng.random() < .5 and m:
            m[rng.randrange(len(m))] = rng.choice(b"ABCz\0\xe9")
        m = [rng.choice(b"ab")] * rng.randrange(3) + m
        at = len(m) - len(l)
        m += [rng.choice(b"ABC")] * rng.randrange(2)
        c.update(real=0, bytes=[[0, 9, *l]], mem=m, a=max(0, len(m) - rng.choice([0, 0, 1])), b=len(l), c=1, d=at)
        return c
    if f == "prefix":
        c["a"] = code(rng) if rng.random() < .3 else rng.choice(RANGES)[rng.randrange(2)] + rng.randint(-1, 1)
        return c
    if f == "syllable":
        col = rng.randrange(3)
        s = spoil(rng, computed(rng)[16 if rng.random() < .8 else 0:]) if rng.random() < .5 else "".join(rng.choice("GNDBSAEYOWLJHghae") for _ in range(4))
        c.update(mem=list(s.encode("latin-1")), a=rng.choice([[19, 21, 28][col], rng.randrange([19, 21, 28][col] + 1)]), b=col, d=rng.choice([-1, 5]))
        return c
    if f == "hex":
        s = rng.choice(["%04X", "%04x", "%05X", "%X", "%06X"]) % rng.choice([0, 0xFFF, 0x1000, 0x10FFFF, 0x110000, 0xABCDE, rng.randrange(0x120000), rng.randrange(0x10000)])
        s = spoil(rng, s)
        c.update(mem=list(s.encode("latin-1")), a=rng.choice([len(s), len(s), len(s), len(s) - 1, -3, 4]))
        return c
    if f == "alias":
        c.update(a=code(rng), b=rng.randrange(2))
    test = f in ("search", "inverse") and rng.random() < .8 or f in ("getname", "getcode", "capiname", "capicode") and rng.random() < .3
    b, names = REAL, None
    if test:
        names = few(rng)
        b = pack(names)
        low = rng.sample(range(256), len(names))
        places = [35536] * 256
        for p, x in enumerate(low):
            places[x] = p
        high = rng.choice([0, 0, 0x100, 0xF0000, 0xF0200])
        c.update(real=0, bytes=[[0, *b]], pos1=[], pos2=[[i, p] for i, p in enumerate(places)], codes=[[i, high + x] for i, x in enumerate(low)])
    last = None
    if f in ("search", "getcode", "capicode", "lookup"):
        if test:
            s = spoil(rng, rng.choice(names))
        elif rng.random() < .35 and f != "search":
            s = spoil(rng, computed(rng))
        else:
            _, s, _ = shim.run("capiname", 0, b"", rng.choice([rng.choice(CODES), ALIAS + rng.randrange(len(ALIASES)), SEQ + rng.randrange(len(SEQS))]), 300, 1, 0)
            s = spoil(rng, s[:-1].decode() or "SPACE")
        if f == "lookup" and rng.random() < .05:
            s = rng.choice(["A" * 256, "A" * 257, s + "A" * 250, "", "É" * 129, "HANGUL SYLLABLE " + "A" * 241])
        m = list(s.encode("utf-8" if f == "lookup" else "latin-1"))
        n = len(m)
        if f != "lookup":
            m += list(rng.choice([b"", b"", b"", b"}", b"} A", b"E", b" X"]))
            n = max(0, n - (rng.random() < .05))
        c.update(mem=m, a=n, b=rng.randrange(2) if f == "capicode" else 0)
        if not test:
            c["bytes"] = [[x, *b[x:y]] for x, y in way(b, name=bytes(m[:n]))]
            p = shim.run("search", 0, bytes(m), n, 0, 0, 0)
            if p >= 0:
                c["codes"] = [[p, CODES[p]]]
                last = CODES[p]
        elif f != "search":
            shim.tables(b, places, [x for _, x in c["codes"]])
            p = shim.run("search", 0, bytes(m), n, 0, 0, 0)
            shim.tables(None)
            last = c["codes"][p][1] if p >= 0 else None
        if f == "lookup":
            c["older"] = rng.choice([0, 0, 1, 2])
    elif f == "inverse":
        n = len(names) if test else len(CODES)
        p = rng.choice([0, n - 1, n, rng.randrange(n), rng.randrange(n)])
        c.update(a=rng.choice([256, 256, 256, rng.randrange(30), 1]), b=p)
        if not test:
            c["bytes"] = [[x, *b[x:y]] for x, y in way(b, pos=p)]
        if p < n and rng.random() < .4:
            shim.tables(*((b, places, []) if test else (None,)))
            s = shim.run("inverse", 0, b"", 300, p, 0, 0)[1]
            shim.tables(None)
            c["a"] = max(0, len(s) + rng.choice([-2, -1, 0, 1]))
    elif f in ("getname", "capiname", "name"):
        x = rng.choice(c["codes"])[1] if test and rng.random() < .8 else code(rng)
        c["a"] = x
        if f == "name":
            c.update(b=rng.randrange(2), a=x - (x >= 2**31) * 2**32, older=rng.choice([0, 0, 1, 2]))
        else:
            c.update(b=rng.choice([256, 256, 26, 27, 28, rng.randrange(40)]), c=rng.randrange(2), older=rng.choice([0, 0, 1, 2]) if f == "getname" else 0)
        if x < 0x110000:
            c["old"] = [[x, shim.category(x)]]
            if not test:
                i = INDEX1[x >> 8]
                p = INDEX2[(i << 8) + (x & 255)]
                c.update(pos1=[[x >> 8, i]], pos2=[[(i << 8) + (x & 255), p]])
                if p != 35536:
                    c["bytes"] = [[u, *b[u:v]] for u, v in way(b, pos=p)]
    for x in {last, c["a"] if f == "alias" else None} - {None}:
        if 0 <= x - ALIAS < len(ALIASES):
            c["alias"].append([x - ALIAS, ALIASES[x - ALIAS]])
        if 0 <= x - SEQ < len(SEQS):
            c["seqs"].append([x - SEQ, *SEQS[x - SEQ]])
    return c


def words(l):
    return " ".join(str(x) for x in l)


def run_python(c):
    f = c["f"]
    if c["real"]:
        shim.tables(None)
    else:
        b = bytes(c["bytes"][0][1:])
        shim.tables(b, [p for _, p in c["pos2"]] or [35536] * 256, [x for _, x in c["codes"]])
    try:
        r = shim.run(f, c["older"], bytes(c["mem"]), c["a"], c["b"], c["c"], c["d"])
        if f in ("inverse", "getname", "capiname"):
            r, k = "%d %s%s" % (r[0], words(r[1]), " and more" * r[2]), r[0]
        elif f in ("getcode", "capicode"):
            r, k = "%d %s" % (r[0], "-" if r[1] == 0xEEEEEEEE else r[1]), "%d%s" % (r[0], " code" * (r[1] != 0xEEEEEEEE))
        elif r is DEFAULT:
            r = k = "default"
        elif type(r) is str:
            r, k = ("bytes " if f == "name" else "chars ") + words(map(ord, r)), "str %d" % min(len(r), 2) if f == "lookup" else "str"
        else:
            r = words(r) if type(r) is tuple else str(r)
            k = r if f in ("match", "final") else "none" if r.startswith("-1") else "0" if f == "syllable" and r.startswith("0 -1") else "found"
    except (KeyError, ValueError) as e:
        k = "%s %s" % (type(e).__name__, str(e.args[0])[:24])
        r = "%s %s" % (type(e).__name__, e.args[0])
    finally:
        shim.tables(None)
    k = "%s%s %s" % (f, "" if c["real"] else " own", k)
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": r}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
