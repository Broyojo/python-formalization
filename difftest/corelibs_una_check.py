"""What the entry of lean/PyLean/CoreLibs/Una.lean says about the tables of 3.15.2, for each place and each code, and about python3 itself."""

import re
import sys
import unicodedata as u
from pathlib import Path

from corelibs_una import ALIAS, ALIASES, CODES, INDEX1, INDEX2, PREFIXES, RANGES, REAL, SEQ, SEQS, node, pack, shim, varint

sys.setrecursionlimit(10000)
UP = {c: c - 32 if 97 <= c <= 122 else c for c in range(256)}
made, longest = {}, 0


def names(off):
    """The names from a node on, with the checks that Spells has"""
    global longest
    if off not in made:
        fin, count, edges, end = node(REAL, off)
        i = off
        longest = max(longest, varint(REAL, off)[1] - off)
        assert all(l and all(UP[c] == c for c in l) and b"\0" not in l for l, _ in edges)
        assert len({l[0] for l, _ in edges}) == len(edges)
        assert all(a[1] <= b[1] for a, b in zip(edges, edges[1:])) and all(off < t for _, t in edges)
        made[off] = ([b""] if fin else []) + [l + n for l, t in edges for n in names(t)]
        assert len(made[off]) == count
    return made[off]


NAMES = [n.decode("ascii") for n in names(0)]
# the numbers of the edges, too, are short: the table has less than 2**28 places
assert longest <= 5 and len(REAL) * 4 + 3 < 2**28
assert len(NAMES) == len(CODES) == len(set(NAMES)) < 35536 * 2 and max(map(len, NAMES)) < 255
ORDER = {n: p for p, n in enumerate(NAMES)}


def prefix(c):
    return next((i for a, b, i in RANGES if a <= c <= b), -1)


def place(c):
    return INDEX2[(INDEX1[c >> 8] << 8) + (c & 255)]


NOTFOUND = int(re.search(r"#define DAWG_CODEPOINT_TO_POS_NOTFOUND (\d+)", Path(sys.argv[1] if len(sys.argv) > 1 else __import__("corelibs_cln").SRC / "Modules/unicodename_db.h").read_text())[1])
assert len(NAMES) <= NOTFOUND
assert all(c < 0x110000 and prefix(c) == -1 and place(c) == p for p, c in enumerate(CODES))
assert not any(n.startswith(p) for n in NAMES for p in PREFIXES)
L = ["G", "GG", "N", "D", "DD", "R", "M", "B", "BB", "S", "SS", "", "J", "JJ", "C", "K", "T", "P", "H"]
V = ["A", "AE", "YA", "YAE", "EO", "E", "YEO", "YE", "O", "WA", "WAE", "OE", "YO", "U", "WEO", "WE", "WI", "YU", "EU", "YI", "I"]
T = ["", "G", "GG", "GS", "N", "NJ", "NH", "D", "L", "LG", "LM", "LB", "LS", "LT", "LP", "LH", "M", "B", "BS", "S", "SS", "NG", "J", "C", "K", "T", "P", "H"]
old, seen = u.ucd_3_2_0, {}
for c in range(0x110000):
    i, name = prefix(c), None
    if i == -1:
        p = place(c)
        assert p == NOTFOUND or CODES[p] == c
        name = None if p == NOTFOUND else NAMES[p]
    elif i == 0:
        s = c - 0xAC00
        name = PREFIXES[0] + L[s // 588] + V[s % 588 // 28] + T[s % 28]
    else:
        name = PREFIXES[i] + "%04X" % c
    own = 0 <= c - ALIAS < len(ALIASES) or 0 <= c - SEQ < len(SEQS)
    assert u.name(chr(c), None) == (None if own else name), hex(c)
    assert old.name(chr(c), 7) == (7 if own or name is None or shim.category(c) == 0 else name), hex(c)
    if name is None:
        continue
    assert name not in seen
    seen[name] = c
    want = chr(ALIASES[c - ALIAS]) if 0 <= c - ALIAS < len(ALIASES) else "".join(map(chr, SEQS[c - SEQ])) if own else chr(c)
    assert u.lookup(name) == u.lookup(name.lower()) == want
    if own:
        assert len(want) == 1 if c < SEQ else len(want) >= 2
        try:
            old.lookup(name)
            raise AssertionError(name)
        except KeyError as e:
            assert e.args == ("undefined character name '%s'" % name,)
    else:
        assert old.lookup(name) == want


def fails(f, *a):
    try:
        return f(*a)
    except (KeyError, ValueError, SyntaxError) as e:
        return type(e).__name__, e.args[0]


assert fails(u.lookup, "A" * 257) == ("KeyError", "name too long") and fails(u.lookup, "\xe9" * 129) == ("KeyError", "name too long")
assert fails(u.lookup, "A" * 256) == ("KeyError", "undefined character name '%s'" % ("A" * 256)) and fails(u.lookup, "\xe9" * 128)[1].endswith("\xe9'")
assert fails(u.lookup, "GA\0B") == ("KeyError", "undefined character name 'GA'") and fails(u.lookup, "") == ("KeyError", "undefined character name ''")
assert fails(u.lookup, "SPACE\0") == ("KeyError", "undefined character name 'SPACE'")
assert u.lookup("CJK UNIFIED IDEOGRAPH-4e00") == "\u4e00" and fails(u.lookup, "CJK UNIFIED IDEOGRAPH-04E00")[0] == fails(u.lookup, "TANGUT IDEOGRAPH-4E00")[0] == "KeyError"
assert fails(u.name, "\0") == fails(u.name, "\uffff") == ("ValueError", "no such name") and u.name("\0", u) is u and u.name("a", None) == "LATIN SMALL LETTER A"
assert old.lookup(u.name("\u1e9e")) == "\u1e9e" and fails(old.name, "\u1e9e") == ("ValueError", "no such name")
assert eval(r"'\N{hangul syllable ga}\N{space}'") == "\uac00 " and fails(eval, r"'\N{KEYCAP NUMBER SIGN}'")[0] == "SyntaxError"
# the memory behind the name, a name of a part only, and the two cases of a buffer that just has room
run = lambda f, m, *a: shim.run(f, 0, m, *(a + (0, 0, 0))[:4])
assert run("getcode", b"HANGUL SYLLABLE GA}", 18) == run("getcode", b"HANGUL SYLLABLE GA", 18) == (1, 0xAC00) and run("getcode", b"HANGUL SYLLABLE GAG", 18)[0] == 0
assert run("getcode", b"SPACER", 5) == (1, 32) and run("getcode", b"SPAC", 4) == (0, 0xEEEEEEEE)
assert run("capiname", b"", 0x4E00, 27)[:2] == (1, b"CJK UNIFIED IDEOGRAPH-4E00\0") and run("capiname", b"", 0x20, 6)[0] == 0 and run("capiname", b"", 0x20, 7)[:2] == (1, b"SPACE\0")
assert run("capiname", b"", 0xAC00, 26) == (0, b"", 0) and run("capiname", b"", 0xAC00, 27)[0] == 1 and run("capiname", b"", 0x110000, 256) == (0, b"", 0)
assert run("capiname", b"", ALIAS, 256, 0)[0] == 0 and run("capiname", b"", ALIAS, 256, 1)[0] == 1 and shim.run("getname", 1, b"", ALIAS, 256, 1, 0)[0] == 0
assert run("capicode", b"KEYCAP NUMBER SIGN", 18, 0) == (0, SEQ + SEQS.index([0x23, 0xFE0F, 0x20E3])) and run("capicode", b"KEYCAP NUMBER SIGN", 18, 1)[0] == 1
# the small table of Una/Wrong.lean
small = re.search(r"def small : List Nat := \[(.*?)\]", (Path(__file__).resolve().parent.parent / "lean/PyLean/CoreLibs/Una/Wrong.lean").read_text())[1]
assert pack(["SOLIDUS", "SPACE"]) == bytes(map(int, small.split(",")))
assert sys.version_info[:3] == (3, 15, 2)
print("ok: %d names in the table, %d in all" % (len(NAMES), len(seen)))
