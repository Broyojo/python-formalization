"""What the entries of lean/PyLean/CoreLibs/Ucd.lean say, on python3 itself, for all characters."""

import re
import sys
import unicodedata as u

from corelibs_cln import SRC

old = u.ucd_3_2_0
ALL = [chr(c) for c in range(sys.maxunicode + 1)]


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, t, f, *a):
    try:
        r = f(*a)
    except Exception as x:
        assert type(x) is e and (t is None or str(x) == t), x
        return
    raise AssertionError(r)


# unicodedata-values
D = object()
for db in (u, old):
    for name, text in (("decimal", "not a decimal"), ("digit", "not a digit"), ("numeric", "not a numeric character")):
        f = getattr(db, name)
        raises(ValueError, text, f, "x")
        assert f("x", D) is D and f("x", None) is None
        raises(TypeError, None, f, "xx")
        raises(TypeError, None, f, "")
        raises(TypeError, None, f, 5)
        same(f("7"), 7.0 if name == "numeric" else 7)
# new: assigned now and not in the older one: no value but of digit()
gone = [c for c in ALL if old.category(c) == "Cn" != u.category(c)]
new = set(gone)
assert len(gone) > 1000 and all(old.decimal(c, None) is None and old.numeric(c, None) is None for c in gone)
same({(old.combining(c), old.mirrored(c), old.bidirectional(c), old.east_asian_width(c), old.decomposition(c)) for c in gone}, {(0, 0, "", "N", "")})
same((old.east_asian_width("\U0002fffd"), u.east_asian_width("\U0002fffd"), old.category("\U0002fffd"), u.category("\U0002fffd")), ("W", "W", "Cn", "Cn"))
same((old.digit("\u07c1"), u.digit("\u07c1"), old.decimal("\u07c1", None)), (1, 1, None))
assert all(old.digit(c, -1) == u.digit(c, -1) and (old.combining(c) == u.combining(c) or c in new) for c in ALL)
same((old.numeric("\u5793", None), u.numeric("\u5793", None)), (1e20, None))
same((old.numeric("\u09f6"), u.numeric("\u09f6")), (3.0, 3 / 16))
same((old.mirrored("\u0f3a"), u.mirrored("\u0f3a")), (0, 1))
same(u.category("\u0378"), "Cn")
same((type(u.numeric("1")), type(u.mirrored("(")), type(u.combining("\u0301")), u.combining("\u0301")), (float, int, int, 230))

# unicodedata-decomposition
for s in range(11172):
    l, v, t = s // 28 // 21, s // 28 % 21, s % 28
    want = "%04X %04X" % (0x1100 + l, 0x1161 + v) + (" %04X" % (0x11A7 + t) if t else "")
    same((u.decomposition(chr(0xAC00 + s)), old.decomposition(chr(0xAC00 + s))), (want, want))
texts = [u.decomposition(c) for c in ALL]
assert max(map(len, texts)) <= 255
assert all(re.fullmatch(r"(<\w+> )?[0-9A-F]{4,6}( [0-9A-F]{4,6})*|", t) for t in texts)
same((u.decomposition("\xe9"), u.decomposition("\xb2"), u.decomposition("a"), old.decomposition("\ua69c"), u.decomposition("\ua69c")), ("0065 0301", "<super> 0032", "", "", "<super> 044A"))

# unicodedata-breaks-blocks
text = (SRC / "Modules/unicodedata_db.h").read_text()
body = re.search(r"_PyUnicode_Blocks\[\] = \{(.*?)\n\};", text, re.S).group(1)
blocks = [tuple(int(x, 0) for x in m) for m in re.findall(r"\{(\w+), (\w+), (\w+)\}", body)]
names = re.findall(r'"([^"]*)"', re.search(r"_PyUnicode_BlockNames\[\] = \{(.*?)\n\};", text, re.S).group(1))
same(len(blocks), int(re.search(r"#define BLOCK_COUNT (\d+)", text).group(1)))
assert all(a <= b for a, b, _ in blocks) and all(x[1] < y[0] for x, y in zip(blocks, blocks[1:]))
want = ["No_Block"] * len(ALL)
for a, b, n in blocks:
    want[a:b + 1] = [names[n]] * (b + 1 - a)
assert [u.block(c) for c in ALL] == want and "No_Block" in want
for c in ALL:
    # an identifier is normalized before it is looked at, so this is for the others only
    if u.is_normalized("NFKC", c) and c != "_":
        assert u.isxidstart(c) is c.isidentifier() and u.isxidcontinue(c) is ("a" + c).isidentifier(), c
same((u.grapheme_cluster_break("\r"), u.grapheme_cluster_break("a"), u.indic_conjunct_break("\u094d"), u.indic_conjunct_break("a"), u.extended_pictographic("\u231a"), u.extended_pictographic("a")), ("CR", "Other", "Linker", "None", True, False))
for n in ("isxidstart", "block", "grapheme_cluster_break", "indic_conjunct_break", "extended_pictographic"):
    assert not hasattr(old, n)
    raises(TypeError, None, getattr(u, n), "ab")
print("ok")
