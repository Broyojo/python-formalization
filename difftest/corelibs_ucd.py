"""The simple properties of Modules/unicodedata.c: lean/PyLean/CoreLibs/Ucd against the C functions.

A case is one call with a character, and a record of changes of an older database or none. What the tables have for the character is read from the C tables by itself, at the places that the model says, and given to the model. corelibs_ucd_shim.c compiles the whole file."""

import struct

import common
from corelibs_cln import build

shim = build("corelibs_ucd_shim")
GIVEN = object()
shim.set_given(GIVEN)
CAT, BIDI, WIDTH, GCB, INCB, BLOCKS, BLOCK_NAMES = shim.tables()
WITH_SELF = ["decimal", "digit", "numeric", "category", "bidirectional", "combining", "mirrored", "width", "decomposition", "decomprecord"]
FNS = ["record", *WITH_SELF, *WITH_SELF, *WITH_SELF, "isxidstart", "isxidcontinue", "block", "grapheme", "conjunct", "pictographic"]
bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
COUNT = {}
EDGES = [0, 1, 0x7F, 0x80, 0xFF, 0x100, 0xABFF, 0xAC00, 0xAC01, 0xAC1B, 0xAC1C, 0xD7A3, 0xD7A4, 0xD7AF, 0xD800, 0xDFFF, 0xFDFA, 0xFFFF, 0x10000, 0x2F868, 0x10FFFF]
PARTS = {"numbers": [c for c in range(0x110000) if shim.facts(c)[10] >= 0 or shim.facts(c)[11] >= 0 or shim.facts(c)[12] != bits(-1.0)], "parts": [c for c in range(0x110000) if shim.facts(c)[5]], "marks": [c for c in range(0x110000) if shim.facts(c)[2][1]], "changed": [c for c in range(0x110000) if shim.changes(c) != shim.changes(0x41) and shim.changes(c)[1]], "blocks": [x for b in BLOCKS for x in (b[0], b[1], b[1] + 1)], "mirrored": [c for c in range(0x110000) if shim.facts(c)[2][3]], "breaks": [c for c in range(0x110000) if shim.facts(c)[2][6] or shim.facts(c)[2][7]]}


def character(rng, f):
    k = rng.choice(["any", "low", "edge", "hangul", *PARTS] + (["numbers"] * 6 if f in ("decimal", "digit", "numeric") else ["parts"] * 5 if f.startswith("decomp") else []))
    if k == "any":
        return rng.randrange(0x110000)
    if k == "low":
        return rng.randrange(0x3000)
    if k == "edge":
        return rng.choice(EDGES)
    if k == "hangul":
        return 0xAC00 + rng.randrange(19 * 21) * 28 + rng.choice([0, 0, 1, 27, rng.randrange(28)])
    return min(rng.choice(PARTS[k]), 0x10FFFF)


def gen_case(rng):
    f = rng.choice(FNS)
    c = character(rng, f)
    if rng.random() < .03:
        c = rng.choice([0x110000, 0x110001, 2**31 - 1, 2**32 - 1, 2**31] if f in ("record", "decomprecord") else [0x110000, 2**31 - 1, -1, -2**31, -5])
    which = rng.choice([0, 0, 1, 2, 2, 2, 3, 3]) if f in WITH_SELF else 0
    old = [rng.choice([255, 255, rng.randrange(len(BIDI))]), rng.choice([255, 255, 0, rng.randrange(len(CAT))]), rng.choice([255, 255, 0, 5, 9, 254]), rng.choice([255, 255, 0, 1]), rng.choice([255, 255, rng.randrange(len(WIDTH))]), bits(rng.choice([0.0, 0.0, -0.0, -1.0, 1.0, 1e20, .5, -2.0]))]
    u = c % 2**32
    if which == 3:
        old = shim.changes(u)
    i1, i2, rec, zero, d1, d2, data, prefix, data0, prefix0, dec, dig, num, xs, xc = shim.facts(u)
    return dict(mod="corelibs", fn="ucd.run", f=f, c=c, d=rng.randrange(2), which=which, old=old, i1=i1, i2=i2, rec=rec, zero=zero, d1=d1, d2=d2, data=data, prefix=prefix, data0=data0, prefix0=prefix0, dec=dec, dig=dig, num=num, xs=xs, xc=xc,
                names=dict(category=CAT, bidirectional=BIDI, width=WIDTH, grapheme=GCB, conjunct=INCB).get(f, []), blocks=BLOCKS if f == "block" else [], blocknames=BLOCK_NAMES if f == "block" else [])


def run_python(c):
    try:
        r = shim.run(c["f"], c["c"], c["d"], c["which"], tuple(c["old"]))
    except ValueError as e:
        s = "error ValueError " + str(e)
    else:
        s = "given" if r is GIVEN else "float %d" % bits(r) if type(r) is float else "bool %d" % r if type(r) is bool else "int %d" % r if type(r) is int else "str " + r if type(r) is str else " ".join(map(str, r))
    k = c["f"] + " " + ("older " if c["which"] > 1 else "") + ("error" if s.startswith("error") else s if s in ("given", "str ", "str No_Block", "int 0", "bool 0") else "fine")
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": s}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
