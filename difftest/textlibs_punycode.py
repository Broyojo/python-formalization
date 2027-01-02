"""Differential test of Lib/encodings/punycode.py.

    python3 difftest/textlibs_punycode.py --cases 50000 --seed 1

Each function runs with random arguments; the decoder gets what the encoder writes, as it is or with a few changes, and bytes made at random. An exception is compared with its class and its attributes, or its text.
"""

import array
import encodings.punycode as P
import mmap

import common

TEXTS = ["", "a", "abc", "-", "a-b", "--", "é", "bücher", "ü", "Ü-a", "\x80", "\x7f\x80", "ł", "пример", "他们为什么不说中文", "\ud800", "\U0010ffff", "\U00010000a", "ααβα", "Hello-Another-Way-それぞれの場所", "3年B組金八先生", "\xff\xfe\xfd"]
ALPHA = "abcXYZ019- .\x7f\x80\x81éüßłпαβ中文\ud800\uffff\U00010000\U0010ffff"
HUGE = [2 ** 31, 2 ** 63 - 1, 2 ** 63, 2 ** 64, 10 ** 30]
ERRORS = ["strict", "replace", "ignore"]

LONG = [type(n, (), {}) for n in ("K" * 99 + "é", "K" * 99 + "ab", "名" * 70, "é" * 110)]


class S(str):
    pass


class E:
    def __init__(self, t):
        self.t = t

    def __format__(self, spec):
        return self.t


def text(r):
    if r.random() < .3:
        return r.choice(TEXTS)
    pool = ALPHA if r.random() < .6 else [chr(r.choice([r.randrange(128), r.randrange(128, 1000), r.randrange(0x110000)])) for _ in range(4)]
    return "".join(r.choice(pool) for _ in range(r.choice([1, 2, 3, 4, 6, 10, 20])))


def number(r):
    return r.choice([0, 1, 2, r.randrange(40), r.randrange(40), r.randrange(1000), r.randrange(10 ** 6), r.randrange(10 ** 12), r.choice(HUGE), r.choice(HUGE) + 1, -1, -r.randrange(1, 45), -r.randrange(200)])


def digits(r):
    return "".join(r.choice("abcdefghijklmnopqrstuvwxyz0123456789") for _ in range(r.choice([0, 1, 2, 3, 4, 5, 8, 12]))).encode()


def coded(r):
    q = r.random()
    if q < .45:
        b = P.punycode_encode(text(r))
    elif q < .8:
        b = r.choice([b"", b"", b"a-", b"ab-", b"-", b"a\xff-", b"\x80b\xfe-", b"a--"]) + digits(r)
    elif q < .88:
        b = r.choice([b"", b"ab-"]) + b"9" * r.choice([5, 10, 12, 13, 14, 15, 30]) + digits(r)
    else:
        b = bytes(r.choice(b"ab-AZ09!\xff/:@[`{z9999") for _ in range(r.randrange(9)))
    if r.random() < .2 and b:
        i = r.randrange(len(b))
        b = b[:i] + r.choice([b"", b"!", b"-", b"\xe9", b"Z", b"0"]) + b[i + 1:]
    return b


def data(r, b):
    """What is given to the decoder, and its form in the case"""
    q = r.random()
    L = list(b)
    if q < .44:
        return b, ["bytes", L]
    if q < .5:
        return buffer(r, b)
    if q < .6:
        return bytearray(b), ["bytes", L]
    if q < .72:
        return memoryview(b), ["view", L, len(b)]
    if q < .76:
        b = b[:len(b) // 2 * 2]
        return memoryview(b).cast("H"), ["view", list(b), len(b) // 2]
    if q < .94:
        t = "".join(map(chr, b))
        return r.choice([str, S])(t), ["str", L]
    return odd(r)


def buffer(r, b):
    """An mmap with its position, which cannot be empty, or an array of integers"""
    if b and r.random() < .6:
        m = mmap.mmap(-1, len(b))
        if r.random() < .5:
            m[:] = b
        else:
            m.write(b)
        k = m.tell()
        if r.random() < .7:
            m.seek(k := r.choice([0, 0, len(b), r.randrange(len(b) + 1), max(b.rfind(b"-"), 0), b.rfind(b"-") + 1]))
        if r.random() < .1:
            m.close()
            return m, ["closed"]
        return m, ["mmap", list(b), k]
    if r.random() < .7:
        return array.array("B", b), ["array", list(b), len(b)]
    b = b[:len(b) // 2 * 2]
    return array.array("H", b), ["array", list(b), len(b) // 2]


def odd(r):
    if r.random() < .3:
        m = memoryview(b"abc")
        m.release()
        return m, ["released"]
    x = r.choice([None, 5, 2.5, True, 0, NotImplemented, len, r.choice(LONG)()])
    return x, ["other", T(type(x).__name__)]


def input_(r):
    q = r.random()
    if q < .8:
        t = text(r)
        return r.choice([str, str, S])(t), ["str", T(t)]
    if q < .84:
        return buffer(r, r.choice([b"", b"a", b"a-b", b"abc", b"ab\xff", b"\x80", b"\x7f"]))
    return data(r, r.choice([b"", b"", b"a", b"ab\xff"])) if q < .93 else odd(r)


def errors(r, left=True):
    q = r.random()
    if q < .8:
        e = r.choice(ERRORS)
        return e, ["str", T(e)]
    if q < .9:
        e = r.choice(["", "Strict", "backslashreplace", "surrogateescape", "é", "strict "])
        return e, ["str", T(e)]
    if q < .95 or not left:
        e = r.choice([None, 5, b"strict", E("x"), E("strict")])
        return e, ["other", T(format(e))]
    return None, ["left"]


def T(t):
    return [ord(c) for c in t]


def plain(x):
    """Texts and bytes as lists of numbers"""
    if isinstance(x, str):
        return T(x)
    if isinstance(x, (bytes, bytearray)):
        return list(x)
    return [plain(y) for y in x] if isinstance(x, (tuple, list)) else x


def result(f):
    try:
        return ["ok", plain(f())]
    except UnicodeDecodeError as e:
        assert type(e.object) is bytes and e.__cause__ is None
        return ["dec", T(e.encoding), list(e.object), e.start, e.end, T(e.reason), e.__suppress_context__]
    except UnicodeEncodeError as e:
        return ["enc", T(e.encoding), T(e.object), e.start, e.end, T(e.reason)]
    except Exception as e:
        return ["exc", type(e).__name__, T(str(e))]


def gen(r):
    fn = r.choice(["segregate", "selective_len", "selective_find", "insertion_unsort", "T", "generate_generalized_integer", "adapt", "generate_integers", "punycode_encode", "decode_generalized_number", "insertion_sort", "insertion_sort", "punycode_decode",
                   "punycode_decode", "punycode_decode", "Codec.encode", "Codec.decode", "Codec.decode", "IncrementalEncoder.encode", "IncrementalDecoder.decode"])
    f = getattr(P, fn) if "." not in fn else None
    args = None
    if fn == "segregate":
        t = text(r)
        args, call = [T(t)], lambda: f(t)
    elif fn == "selective_len":
        t, m = text(r), r.choice([0, 97, 98, 128, 129, 0xe9, 0x110000, -1, r.randrange(0x3000)])
        args, call = [T(t), m], lambda: f(t, m)
    elif fn == "selective_find":
        t = text(r)
        c = r.choice(t) if t and r.random() < .8 else r.choice(ALPHA)
        p = r.choice([-1, -1, -1, r.randrange(-1, len(t) + 1), r.randrange(-1, len(t) + 1), len(t), len(t) + 2, -2, -r.randrange(1, len(t) + 4)])
        i = r.choice([-1, 0, r.randrange(10)])
        args, call = [T(t), ord(c), i, p], lambda: f(t, c, i, p)
    elif fn == "insertion_unsort":
        t = text(r)
        e = sorted({c for c in t if ord(c) >= 128}) if r.random() < .7 else [r.choice(ALPHA) for _ in range(r.randrange(4))]
        args, call = [T(t), T(e)], lambda: f(t, e)
    elif fn == "T":
        j, b = r.choice([0, 1, 2, 3, r.randrange(20), -1]), r.choice([72, 0, 35, 36, 10, 11, r.randrange(300), -5])
        args, call = [j, b], lambda: f(j, b)
    elif fn == "generate_generalized_integer":
        n, b = number(r), r.choice([72, 0, r.randrange(300), r.randrange(50)])
        args, call = [n, b], lambda: f(n, b)
    elif fn == "adapt":
        d, first, n = number(r), r.random() < .4, r.choice([1, 2, 3, r.randrange(1, 60), r.randrange(1, 60), 0, -1, -7])
        if r.random() < .1:
            d, first, n = r.choice([-76, -75, -74]), False, r.choice([1000, 38, 37, 1])
        args, call = [d, first, n], lambda: f(d, first, n)
    elif fn == "generate_integers":
        n, ds = r.choice([0, 0, 1, 2, 5, r.randrange(40), -1, -2]), [number(r) if r.random() < .5 else r.randrange(5000) for _ in range(r.randrange(6))]
        args, call = [n, ds], lambda: f(n, ds)
    elif fn == "decode_generalized_number":
        x = r.choice([bytes.upper, bytes.upper, bytes.upper, bytes])(coded(r).rpartition(b"-")[2])
        p = r.choice([0, 0, 0, r.randrange(len(x) + 1), len(x), len(x) + 3, -1, -r.randrange(1, 9)])
        b, e = r.choice([72, 72, 0, 21, r.randrange(200)]), r.choice(["strict", "strict", "ignore", "replace", "é"])
        args, call = [list(x), p, b, T(e)], lambda: f(x, p, b, e)
    elif fn == "insertion_sort":
        base, _, x = coded(r).rpartition(b"-")
        base, x, e = base.decode("latin-1"), x.upper() if r.random() < .9 else x, r.choice(["strict", "strict", "ignore", "replace", "é"])
        args, call = [T(base), list(x), T(e)], lambda: f(base, x, e)
    elif fn == "punycode_decode":
        (x, j), e = data(r, coded(r)), r.choice(ERRORS)
        args, call = [j, T(e)], lambda: f(x, e)
    elif fn == "punycode_encode":
        x, j = input_(r)
        args, call = [j], lambda: f(x)
    elif fn == "Codec.encode":
        x, j = input_(r)
        e = r.choice([("strict",), (), (None,), ("foo",)])
        args, call = [j], lambda: P.Codec().encode(x, *e)
    elif fn == "Codec.decode":
        (x, j), (e, k) = data(r, coded(r)), errors(r)
        args, call = [j, k], lambda: P.Codec().decode(x, *(() if k == ["left"] else (e,)))
    else:
        final = r.choice([(), (True,), (None,)])
        if fn == "IncrementalEncoder.encode":
            x, j = input_(r)
            o = P.IncrementalEncoder(r.choice(["strict", "foo"]))
            args, call = [j, repr(vars(o))], lambda: o.encode(x, *final)
            out = [result(call), repr(vars(o))]
        else:
            (x, j), (e, k) = data(r, coded(r)), errors(r, left=False)
            o = P.IncrementalDecoder(e)
            args, call = [j, k], lambda: o.decode(x, *final)
            out = [result(call), vars(o) == {"errors": e}]
        return {"mod": "textlibs", "fn": "puny." + fn, "args": args, "out": out}
    out = result(call)
    if fn in ("segregate", "selective_len", "T"):
        assert out[0] == "ok", out
        out = out[1]
        if fn == "segregate":
            out[1] = [c for c, in out[1]]
    return {"mod": "textlibs", "fn": "puny." + fn, "args": args, "out": out}


if __name__ == "__main__":
    common.main(gen, lambda c: {"ok": c["out"]})
