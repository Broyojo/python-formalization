"""What the entry of lean/PyLean/CoreLibs/Ucg.lean says, on python3 itself. The boundaries are found here with regular expressions over the properties, and not with states."""

import random
import re
import sys
import unicodedata as u


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, f, *a):
    try:
        r = f(*a)
    except BaseException as x:
        assert type(x) is e, x
        return
    raise AssertionError(r)


CODE = dict(zip(["Other", "Prepend", "CR", "LF", "Control", "Extend", "Regional_Indicator", "SpacingMark", "L", "V", "T", "LV", "LVT", "ZWJ"], "opRNcergLVTABz"))
CLASS = {}
for c in map(chr, range(sys.maxunicode + 1)):
    CLASS.setdefault((CODE[u.grapheme_cluster_break(c)], {"None": "-", "Linker": "l", "Consonant": "k", "Extend": "x"}[u.indic_conjunct_break(c)], "P" if u.extended_pictographic(c) else "-"), []).append(c)


def joined(s, i):
    """No boundary before s[i], for 0 < i < len(s)"""
    g = "".join(CODE[u.grapheme_cluster_break(c)] for c in s)
    k = "".join({"None": "-", "Linker": "l", "Consonant": "k", "Extend": "x"}[u.indic_conjunct_break(c)] for c in s)
    p = "".join("P" if u.extended_pictographic(c) else g[j] for j, c in enumerate(s))
    a, b = g[i - 1], g[i]
    if a + b == "RN":
        return True
    if a in "RNc" or b in "RNc":
        return False
    return bool(re.fullmatch("L[LVAB]|[AV][VT]|[BT]T|.[ezg]|p.", a + b) or re.search("k[lx]*l[lx]*$", k[:i]) and k[i] == "k" or re.search("Pe*z$", p[:i]) and p[i] == "P" or a + b == "rr" and len(re.search("r*$", g[:i])[0]) % 2)


def clusters(s, a, b):
    """What the entry says, for 0 <= a and b <= len(s)"""
    t = s[a:b]
    ends = [a] + [a + i for i in range(1, len(t)) if not joined(t, i)] + [b]
    return list(zip(ends, ends[1:])) if a < b else []


rng = random.Random(7)
KEYS = list(CLASS)
MORE = [k for k in KEYS if k[1] != "-" or k[2] != "-" or k[0] in "rezLVTAB"]
many = 0
for _ in range(30000):
    s = "".join(rng.choice(CLASS[rng.choice(rng.choice([KEYS, MORE]))]) for _ in range(rng.randrange(9)))
    if rng.random() < .3:
        s = rng.choice(["\U0001f1e6" * 5, "\u231a\u0301\u200d\u231a", "\u0915\u094d\u0937\u094d\u0915", "\r\n\r", "\u1100\u1161\u11a8\u11a8", "\u0600a"]) + s
    n = len(s)
    a, b = rng.choice([0, rng.randint(-n - 2, n + 2)]), rng.choice([sys.maxsize, rng.randint(-n - 2, n + 2)])
    x, y = max(0, a + n) if a < 0 else a, min(n, max(0, b + n) if b < 0 else b)
    l = list(u.iter_graphemes(s, a, b))
    same([(z.start, z.end) for z in l], clusters(s, x, y))
    assert all(str(z) == s[z.start:z.end] and repr(z) == "<Segment %d:%d>" % (z.start, z.end) for z in l)
    many += any(z.end - z.start > 1 for z in l)
assert many > 5000
same([str(x) for x in u.iter_graphemes("e\u0301a\r\n\U0001f1e9\U0001f1ea\U0001f1eb")], ["e\u0301", "a", "\r\n", "\U0001f1e9\U0001f1ea", "\U0001f1eb"])
same([(x.start, x.end) for x in u.iter_graphemes("a\u0301", 1)], [(1, 2)])
it = u.iter_graphemes("ab")
assert iter(it) is it
first, second = next(it), next(it)
assert type(first) is type(second) and first is not second
for _ in range(3):
    raises(StopIteration, next, it)
raises(StopIteration, next, u.iter_graphemes(""))
raises(TypeError, u.iter_graphemes, b"ab")
raises(TypeError, u.iter_graphemes, None)
raises(OverflowError, u.iter_graphemes, "ab", 2**63)
raises(TypeError, type(first))
print("ok")
