"""Differential test of Lib/stringprep.py and Lib/encodings/idna.py.

    python3 difftest/textlibs_idna.py --cases 50000 --seed 1

Each function runs with random arguments: characters of every table, labels that are made of them, and what the encoder writes, as it is or with a few changes. The Unicode database 3.2.0 writes down its answers for the model; in a part of the cases a stand-in takes its place, whose categories, directions and normal forms are made at random. An exception is compared with its class and its attributes, or its text.
"""

import encodings.idna as I
import stringprep as SP
import unicodedata

import common
from textlibs_punycode import LONG, E, S, T, buffer, plain, result

REAL = unicodedata.ucd_3_2_0
TABLES = [n for n in dir(SP) if n.startswith(("in_table", "map_table"))]
EDGES = [0x7f, 0x80, 0x9f, 0xa0, 0xad, 0x34f, 0x340, 0x341, 0x1805, 0x1806, 0x180b, 0x180c, 0x180d, 0x180e, 0x6dd, 0x70f, 0x1680, 0x2000, 0x200b, 0x200c, 0x200d, 0x200e, 0x200f, 0x2028, 0x2029, 0x202a, 0x202e, 0x202f, 0x205f, 0x2060, 0x2063, 0x2064, 0x206a, 0x206f, 0x2070, 0x2fef, 0x2ff0,
         0x2ffb, 0x2ffc, 0x3000, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xf8ff, 0xfdcf, 0xfdd0, 0xfdef, 0xfdf0, 0xfe00, 0xfe0f, 0xfe10, 0xfeff, 0xfff8, 0xfff9, 0xfffc, 0xfffd, 0xfffe, 0xffff, 0x10000, 0x1d172, 0x1d173, 0x1d17a, 0x1d17b, 0x1fffd, 0x1fffe, 0x1ffff, 0xe0000, 0xe0001, 0xe0002, 0xe001f,
         0xe0020, 0xe007f, 0xe0080, 0xf0000, 0x10fffd, 0x10ffff, 0x221, 0x378, 0xb5, 0xdf, 0x130, 0x3a3, 0x2126, 0x212a, 0x1e9e, 0x37a, 0x20a8, 0x2121, 0x33c0, 0xfb01, 0x1d400, 0x3b0, 0x2f868]
PLAIN = "aabcdexyzABXN019-- "
OTHER = "üéßöÄÖпрИмер中文の场所łŁİıΣσςﬁK℡½²ª"
RIGHT = "אבגשابتثﷺ\u0661\u0671\ufb1d"
GOOD = ["", "a", "python", "xn--", "XN--A", "xn--bcher-kva", "bücher", "Bücher", "straße", "xn--strae-oqa", "a\u00adb", "\u00ad", "אבג", "אבג1", "1אבג", "אaב", "א", "xn--4dbrk0ce", "ישראל", "例え", "xn--r8jz45g", "xn--\u00fc", "\uff38\uff2e--ü", "\u00adxn--ü", "\u3000", "a b", "a\u0627"]


class Db:
    """The database, which writes down what it answers; with r it answers at random."""

    def __init__(self, r=None):
        self.r, self.cat, self.bidi, self.nf = r, {}, {}, {}

    def category(self, c):
        x = REAL.category(c)
        if self.r and ord(c) not in self.cat:
            x = self.r.choice([x, x, x, "Cn", "Zs", "Cc", "Co", "Cs", "Ll"])
        return self.cat.setdefault(ord(c), x)

    def bidirectional(self, c):
        x = REAL.bidirectional(c)
        if self.r and ord(c) not in self.bidi:
            x = self.r.choice([x, x, "R", "AL", "L", "EN", ""])
        return self.bidi.setdefault(ord(c), x)

    def normalize(self, form, t):
        assert form == "NFKC"
        x = REAL.normalize(form, t)
        if self.r and t not in self.nf:
            x = self.r.choice([x, x, x, x[1:], x + self.r.choice("aüאß"), x[::-1], t])
        return self.nf.setdefault(str(t), str(x))

    def json(self):
        return {"cat": [[c, x] for c, x in self.cat.items()], "bidi": [[c, x] for c, x in self.bidi.items()], "nfkc": [[T(t), T(x)] for t, x in self.nf.items()]}


def char(r):
    q = r.random()
    if q < .45:
        return chr(r.choice(EDGES) + r.choice([0, 0, 0, 1, -1]) & 0x10ffff if r.random() < .97 else 0)
    if q < .6:
        return r.choice(PLAIN + OTHER + RIGHT)
    if q < .7:
        return chr(r.choice(KEYS))
    return chr(r.choice([r.randrange(128), r.randrange(0x3000), r.randrange(0x10000), r.randrange(0x110000)]))


KEYS = list(SP.b3_exceptions)


def label(r):
    q = r.random()
    if q < .25:
        return r.choice(GOOD)
    if q < .35:
        return "a" * r.choice([1, 62, 63, 64, 65]) + r.choice(["", "", "ü"])
    if q < .5:
        return r.choice("אבשا") + "".join(r.choice(RIGHT + "1-\u0300" + "a" * (r.random() < .1)) for _ in range(r.randrange(4))) + r.choice(["", "ב", "ا", "1"])
    if q < .52:
        return r.choice(["a", "ü", "\u00ad", "\ud800", "\U00010000"]) * r.choice([1023, 1024, 1025, 1030])
    pool = [PLAIN, PLAIN + OTHER, PLAIN + OTHER, PLAIN + "ü\u00ad\u200d", None][r.randrange(5)]
    return "".join(r.choice(pool) if pool else char(r) for _ in range(r.choice([1, 2, 3, 5, 8, 20, 56, 60])))


def ace(r):
    q = r.random()
    if q < .15:
        b = b"xn--" + r.choice([b"", b"9" * 20, b"99999a", b"a-", b"abc-", b"ABC-", b"bcher-KVA", b"\xff-a", b"a\xfc", b"tda", b"-"])
    elif q < .8:
        b = ace_(r)
    else:
        b = label(r).encode("utf-8", "surrogatepass")
    q = r.random()
    if q < .12:
        b = b.upper()
    elif q < .2 and b:
        i = r.randrange(len(b))
        b = b[:i] + r.choice([b"", b"\xe9", b"Z", b"0", b"-", b"!"]) + b[i + 1:]
    return b


def ace_(r):
    for _ in range(4):
        try:
            return I.ToASCII(label(r))
        except UnicodeError:
            pass
    return b"xn--bcher-kva"


def lab(r):
    """A label of a text or of bytes"""
    q = r.random()
    if q < .45:
        b = ace(r)
        return b, ["bytes", list(b)]
    t = ace(r).decode("latin-1") if q < .7 else label(r)
    return r.choice([str, str, S])(t), ["str", T(t)]


def name(r, f, dots):
    """Some labels with dots between them"""
    out = f(r)
    for _ in range(r.choice([0, 0, 1, 1, 2, 3])):
        out += r.choice(dots) + f(r)
    q = r.random()
    if q < .25:
        out += r.choice(dots)
    elif q < .35:
        out = r.choice(dots) * r.choice([1, 2]) + out
    elif q < .4:
        out = r.choice(dots) * r.choice([1, 2, 3])
    return out


STOPS = [".", ".", "。", "．", "｡"]


def odd(r):
    q = r.random()
    if q < .2:
        m = memoryview(b"abc")
        m.release()
        return m, ["released"]
    if q < .5:
        n = r.choice([0, 1, 3, 40, -1, -5, False, True, -2 ** 63, -2 ** 63 - 1, -2 ** 70])
        return n, ["int", int(n), isinstance(n, bool)]
    x = r.choice([None, 2.5, 0.0, Ellipsis, len, r.choice(LONG)(), 1j])
    return x, ["other", T(type(x).__name__), bool(x)]


def source(r, t, b):
    """input for the codec, with the text t or the bytes b"""
    q = r.random()
    if t is not None and q < .85 or t is None and q < .08:
        t = b.decode("latin-1") if t is None else t
        return r.choice([str, str, S])(t), ["str", T(t)]
    b = t.encode("utf-8", "replace") if b is None else b
    if q < .7:
        return buffer(r, b) if r.random() < .15 else (b, ["bytes", list(b)])
    if q < .8:
        return bytearray(b), ["bytearray", list(b)]
    if q < .88:
        return memoryview(b), ["view", list(b), len(b)]
    if q < .92:
        b = b[:len(b) // 2 * 2]
        return memoryview(b).cast("H"), ["view", list(b), len(b) // 2]
    return odd(r)


def errors(r, left=True):
    q = r.random()
    if q < .6 or q < .9 and not left:
        return "strict", ["str", T("strict")]
    if q < .9:
        return None, ["left"]
    if q < .95:
        e = r.choice(["", "ignore", "replace", "Strict"])
        return e, ["str", T(e)]
    e = r.choice([None, 5, b"strict", E("x"), E("strict")])
    return e, ["other", T(format(e))]


def arg(r):
    q = r.random()
    if q < .8:
        c = char(r)
        return r.choice([str, str, S])(c), ["str", T(c)]
    if q < .84:
        t = r.choice(["", "ab", "  ", "a" * 12])
        return t, ["str", T(t)]
    if q < .93:
        b = bytes([r.choice([0, 32, 65, 97, 127, 128, 0xad, 0xb5, 0xdf, r.randrange(256)])]) if r.random() < .8 else r.choice([b"", b"ab"])
        k = r.choice([bytes, bytearray])
        return k(b), [k.__name__, list(b)]
    x = r.choice([None, 5, 2.5, True, ("a",), r.choice(LONG)()])
    return x, ["other", T(type(x).__name__)]


def out(x):
    return [type(x).__name__, plain(x)] if isinstance(x, (str, bytes, bytearray)) else x


def gen(r):
    db = Db(r if r.random() < .25 else None)
    SP.unicodedata_320 = I.unicodedata = REAL
    fn = r.choice(TABLES) if r.random() < .4 else r.choice(["nameprep", "nameprep", "ToASCII", "ToASCII", "ToUnicode", "ToUnicode", "Codec.encode", "Codec.encode", "Codec.decode", "Codec.decode", "_buffer_encode", "_buffer_decode", "_buffer_decode"])
    if fn in TABLES:
        x, j = arg(r)
        args, call = [j], lambda: out(getattr(SP, fn)(x))
    elif fn in ("nameprep", "ToASCII"):
        t = label(r)
        args, call = [T(t)], lambda: getattr(I, fn)(t)
    elif fn == "ToUnicode":
        x, j = lab(r)
        args, call = [j], lambda: I.ToUnicode(x)
    elif fn == "_buffer_encode":
        t, (e, k), final = name(r, label, STOPS), errors(r, False), r.choice([True, False, 1, 0, None, "x"])
        args, call = [T(t), k, bool(final)], lambda: I.IncrementalEncoder()._buffer_encode(t, e, final)
    elif fn == "_buffer_decode":
        (e, k), final = errors(r, False), r.choice([True, False, 1, 0, None, "x"])
        if r.random() < .7:
            x = name(r, ace, [b"."])
            j = ["bytes", list(x)]
        else:
            x = name(r, lambda r: r.choice([label, lambda r: ace(r).decode("latin-1")])(r), STOPS)
            j = ["str", T(x)]
        args, call = [j, k, bool(final)], lambda: I.IncrementalDecoder()._buffer_decode(x, e, final)
    else:
        (x, j) = source(r, name(r, label, STOPS), None) if fn == "Codec.encode" else source(r, None, name(r, ace, [b"."]))
        e, k = errors(r)
        args, call = [j, k], lambda: getattr(I.Codec(), fn[6:])(x, *(() if k == ["left"] else (e,)))
    SP.unicodedata_320 = I.unicodedata = db
    try:
        o = result(call)
        if fn in TABLES and o[0] == "ok" and isinstance(o[1], list):        # the name of the class, which out() gives
            o[1][0] = "".join(map(chr, o[1][0]))
    finally:
        SP.unicodedata_320 = I.unicodedata = REAL
    return {"mod": "textlibs", "fn": "idna." + fn, "args": args, "ucd": db.json(), "out": o}


if __name__ == "__main__":
    common.main(gen, lambda c: {"ok": c["out"]})
