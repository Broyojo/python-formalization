"""What the entries of lean/PyLean/CoreLibs/Ucn.lean say, on python3 itself."""

import random
import sys
import unicodedata as u

old = u.ucd_3_2_0
FORMS = ("NFC", "NFKC", "NFD", "NFKD")


class Text(str):
    pass


def raises(e, t, f, *a):
    try:
        r = f(*a)
    except Exception as x:
        assert type(x) is e and (t is None or str(x) == t), x
        return
    raise AssertionError(r)


for db in (u, old):
    for form in (*FORMS, "", "x", "nfc"):
        assert db.normalize(form, "") == "" and db.is_normalized(form, "") is True
        if form not in FORMS:
            raises(ValueError, "invalid normalization form", db.normalize, form, "a")
            raises(ValueError, "invalid normalization form", db.is_normalized, form, "a")
    raises(TypeError, None, db.normalize, "NFC", b"a")
    raises(TypeError, None, db.is_normalized, None, "a")
s = "".join(["ab", "cd"])
assert all(u.normalize(f, s) is s for f in FORMS) and old.normalize("NFD", s) == s and old.normalize("NFD", s) is not s
t = Text("abc")
assert u.normalize("NFC", t) == t and type(u.normalize("NFC", t)) is str
# the quick check is right for each character, and both functions agree
marks = [c for c in map(chr, range(sys.maxunicode + 1)) if u.combining(c)]
for c in map(chr, range(sys.maxunicode + 1)):
    for f in FORMS:
        assert u.is_normalized(f, c) is (u.normalize(f, c) == c), (f, c)
rng = random.Random(5)
for _ in range(20000):
    run = [rng.choice(marks) for _ in range(rng.randrange(1, 40))]
    x = "a" + "".join(u.normalize("NFD", c) for c in run)
    y = u.normalize("NFD", x)
    # in the order of the classes, and stable
    assert y == "a" + "".join(sorted(x[1:], key=u.combining))
    for f in FORMS:
        assert u.is_normalized(f, x) is (u.normalize(f, x) == x) and old.is_normalized(f, x) is (old.normalize(f, x) == x)
assert u.is_normalized("NFD", "a\u0301\u0323") is False and u.is_normalized("NFD", "a\u0323\u0301") is True
print("ok")
