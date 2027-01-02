"""What the entry of lean/PyLean/CoreLibs/Ucf.lean says about the tables of 3.15.2, for each code, and about normalize() of python3 itself."""

import functools
import random
import sys
import unicodedata as u

from corelibs_ucf import DATA, FACTS, FIRST, LAST, PAIRS, SEATS, composite, step

ALL = range(0x110000)


@functools.cache
def full(c, older, k):
    m = step(c, older, k)
    return [c] if m is None else [y for x in m for y in (full(x, older, k) if not 0xAC00 <= c < 0xAC00 + 11172 else [x])]


def height(c, older, k):
    """The most that is on the stack at once"""
    stack, top = [c], 1
    while stack:
        x = stack.pop()
        m = step(x, older, k)
        if m and not 0xAC00 <= x < 0xAC00 + 11172:
            stack += reversed(m)
            top = max(top, len(stack))
    return top


# Starts
assert all(FACTS[c][0] == 0 for c in SEATS) and all(FACTS[0x1100 + l][0] == 0 for l in range(19))
jamo = [*range(0x1100, 0x1113), *range(0x1161, 0x1176), *range(0x11A8, 0x11C3)]
tops = []
for older in (False, True):
    for k in (0, 1):
        # each code has a full decomposition, JamoStay, and the array of 20
        tops.append(max(height(c, older, k) for c in ALL))
        assert all(full(c, older, k) for c in ALL)
        assert all(step(c, older, k) is None for c in jamo)
        # Undone
        left = {composite(a, b) for a, b in PAIRS if full(b, older, k) == [b] and full(composite(a, b), older, k) != full(a, older, k) + [b]}
        assert older or not left
        if older:
            assert left and all(FACTS[c][2] == 0 for c in left), left
assert max(tops) == 18, tops
# a decomposition has less than 256 characters, and no record begins behind the end
assert all(FACTS[c][1] + (DATA[FACTS[c][1]] >> 8) < len(DATA) for c in ALL)


@functools.cache
def chain(a):
    """The most compositions one after the other"""
    return max([1 + chain(composite(a, b)) for b in ENDS if composite(a, b)], default=0)


ENDS = sorted({b for _, b in PAIRS})
assert max(chain(a) for a in SEATS) == 3, max(chain(a) for a in SEATS)
assert all(c < 2**31 for t in (FIRST, LAST) for r in t for c in r)

rng = random.Random(7)
marks = [c for c in ALL if FACTS[c][0]]
texts = [chr(c) for c in ALL]
for _ in range(60000):
    a, b = rng.choice(PAIRS)
    t = [chr(a), *(chr(rng.choice(marks)) for _ in range(rng.randrange(4))), chr(b), chr(rng.choice(marks)), chr(rng.choice([0x1100, 0xAC00, 0x41, 0x1161, 0x11A8])), chr(rng.choice([0x1161, 0x11A8, 0x301])), chr(rng.choice([0x11A7, 0x11A8, 0x1161]))]
    texts.append("".join(t[rng.randrange(3):]))
for s in texts:
    for f in ("", "K"):
        d, c = u.normalize("NF%sD" % f, s), u.normalize("NF%sC" % f, s)
        assert u.normalize("NF%sD" % f, d) == d and u.normalize("NF%sC" % f, d) == c and u.normalize("NF%sD" % f, c) == d and u.normalize("NF%sC" % f, c) == c, ascii(s)
        o = u.ucd_3_2_0.normalize("NF%sD" % f, s)
        assert u.ucd_3_2_0.normalize("NF%sD" % f, o) == o and u.ucd_3_2_0.normalize("NF%sC" % f, o) == u.ucd_3_2_0.normalize("NF%sC" % f, s), ascii(s)
old = u.ucd_3_2_0
assert old.normalize("NFC", "\u1b05\u1b35") == "\u1b06" and old.normalize("NFD", "\u1b06") == "\u1b06" and old.normalize("NFD", "\u1b05\u1b35") == "\u1b05\u1b35"
assert u.normalize("NFC", "C\u0300\u0301") == "C\u0300\u0301" and u.normalize("NFC", "C\u0301\u0327") == "\u1e08"
assert u.normalize("NFC", "") == "" and u.normalize("NFD", "a" + "\u0301\u0327" * 30) == "a" + "\u0327" * 30 + "\u0301" * 30
assert sys.version_info[:3] == (3, 15, 2)
print("ok")
