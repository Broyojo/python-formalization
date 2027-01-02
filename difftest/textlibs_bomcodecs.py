"""Differential test of Lib/encodings/utf_8_sig.py, Lib/encodings/utf_16.py and Lib/encodings/utf_32.py.

    python3 difftest/textlibs_bomcodecs.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The functions and base classes of codecs, and sys.byteorder, are stand-ins that write down what is asked of them: they give an answer of the right kind, mostly, that is made at random. An input of utf_16.py and utf_32.py is also a real memoryview, mmap or instance of a subclass of bytes.
"""

import codecs
import encodings.utf_16 as E16
import encodings.utf_32 as E32
import encodings.utf_8_sig as E8
import mmap
import sys
import types

import common
import textlibs_lzbfiles as L
from textlibs_http_files import Named
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"delattr": .3}
U.ERR += [UnicodeDecodeError, UnicodeEncodeError]
BAD = [UnicodeError, LookupError, TypeError, ValueError, KeyboardInterrupt]


class Mark(bytes):
    """codecs.BOM_UTF8; what it is asked about an object is a call"""

    def startswith(self, x):
        return C.LAST[0].call("codecs.BOM_UTF8.startswith", (x,), {}, boolish, [TypeError]) if isinstance(x, X) else bytes.startswith(self, x)


X.__getitem__ = (lambda old: lambda self, k: old(self, Named(self.w, repr(k)) if type(k) is slice else k))(X.__getitem__)      # a slice is written down as its text
Mark.__name__ = Mark.__qualname__ = "bytes"
T.VALUES[Mark] = lambda x: U.val(bytes(x))


class Me(X):
    """self; to delete an attribute is a call too."""

    def __delattr__(self, n):
        self.w.call("delattr", (self, n), {}, None, [AttributeError, AttributeError, KeyError])


class Input(X):
    """Something that has a length and can be cut"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 3, 5), [TypeError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, Named(self.w, repr(k))), {}, r_(codecs.BOM_UTF8, codecs.BOM_UTF8, b"abc", X), [TypeError])


for c in (Me, Input):
    c.__name__ = c.__qualname__ = "AnObject"
count = most(r_(0, 1, 2, 3, 4, 7), r_(C.Num, None, lambda w: flt(w, 2.0), "a"))
output = most(r_("ab", "", "é"), r_(X, None))
coded = most(lambda w: (w.rng.choice([b"ab", b"", b"\xff\xfe"]), count(w)), r_((b"a",), (), None, 5, X, "ab", lambda w: (X(w), 1), lambda w: (None, 1), lambda w: known([b"a", 1]), lambda w: (bytearray(b"k"), 1)))
decoded = most(lambda w: (output(w), count(w)), r_(("a",), ("a", 1, 2), (), None, 5, lambda w: C.Each(w, count), "ab", lambda w: known(["a", 1])))
order = most(r_(-1, 0, 1), r_(C.Word, None, True, lambda w: flt(w, 1.0), 5))
ordered = most(lambda w: (output(w), count(w), order(w)), r_(("a", 1), (), None, 5, lambda w: C.Each(w, count), "abc", lambda w: known(["a", 1, -1])))
text = most(r_("ab", "", "é", "a" * 5), r_(b"ab", None, 5, Input, X, ("a",)))
data = most(r_(b"", b"\xef", b"\xef\xbb", b"\xef\xbb\xbf", b"\xef\xbb\xbfab", b"ab", b"a", b"abcd", b"\xff\xfea\0", bytearray(b"\xef\xbb\xbfx"), bytearray(b"\xef")), r_(Input, Input, Input, None, 5, "", "ab", "abcd", (), (b"",), (b"a", b"\xef"), (5,), ("a",), (b"b", None), (1, 2, 3), lambda w: known([]), lambda w: known([1, 2, 3]), lambda w: known({}), lambda w: known({1: 2, 3: 4, 5: 6}), lambda w: known([1]), X))


class Blob(bytes):
    """A plain subclass of bytes"""


Long = type("é" + "n" * 120, (), {})
gone = memoryview(b"abcd")
gone.release()
# Real objects that have a buffer, one whose buffer is released, one whose bytes are not side by side, and one without a buffer
VIEWS = [memoryview(b"abcdefgh"), gone, memoryview(b"abcdefgh")[::2], Long(), mmap.mmap(-1, 8), Blob(b"ab\0\0")]
for v in VIEWS:
    T.VALUES[type(v)] = lambda x: {"o": 5 * 10 ** 6 + next(i for i, v in enumerate(VIEWS) if v is x)}
wide_data = lambda w: w.rng.choice(VIEWS) if w.rng.random() < .25 else data(w)
errors = r_("strict", "replace", "ignore", None, X)
final = r_(False, True, 0, 1, None, X)


def coder(n):
    """What self.encoder or self.decoder is: mostly the same each time that it is asked"""
    def f(w):
        k = "32" if w.op.startswith("E32") else "16"
        new = w.rng.choice([None, None, *[w.__dict__["names" if w.op.endswith("decGet") else "held"][f"codecs.utf_{k}_{o}_{n}"] for o in ("le", "be")] * 2, X(w), 5 if w.rng.random() < .1 else None])
        old = w.__dict__.setdefault("coder", [new])
        return old[0] if w.rng.random() < .9 else new
    return f


me = {"first": r_(1, 1, 0, 0, None, True, X, "a"), "errors": errors, "encoder": coder("encode"), "decoder": coder("decode")}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=None, exc=BAD: w.fn(n, give, list(exc))
    give = {"_ex_decode": ordered, "_decode": decoded, "_encode": coded}
    names = w.__dict__["names"] = {}
    for k in ("8", "16", "32"):
        for e in ("_encode", "_decode", *(("_ex_decode", "_le_encode", "_be_encode", "_le_decode", "_be_decode") if k != "8" else ())):
            names[f"codecs.utf_{k}{e}"] = fn(f"codecs.utf_{k}{e}", give[next(g for g in give if e.endswith(g))])
    for n, f in names.items():
        L.N_NAMES[id(f)] = n, f
    held = w.__dict__["held"] = {}
    for n, f in names.items():      # The same function as the value of an attribute, which is called as such a value
        held[n] = (lambda f, g: lambda *a, **k: w.call("()", (f, *a), k, g, BAD))(f, give[next(g for g in give if n.endswith(g))])
        L.N_NAMES[id(held[n])] = n, held[n]
    state = most(r_((b"", 0), (b"ab", 0), (b"ab", 1)), r_((), None, X, 5, (b"a",)))
    base = lambda n: NS(**{m: fn(f"codecs.{n}.{m}", state if m == "getstate" else None) for m in ("__init__", "reset", "getstate", "setstate")})
    fake = NS(BOM_UTF8=Mark(codecs.BOM_UTF8), CodecInfo=fn("codecs.CodecInfo", X), **{n.partition(".")[2]: f for n, f in names.items()}, **{n: base(n) for n in ("IncrementalEncoder", "BufferedIncrementalDecoder", "StreamWriter", "StreamReader")})
    for m in (E8, E16, E32):
        L.N_NAMES[id(m.decode)] = "decode", m.decode
    L.N_NAMES[id(E8.encode)] = "encode", E8.encode
    wide = []
    for m in (E16, E32):
        e = lambda *a: None
        L.N_NAMES[id(e)] = "encode", e
        wide += [(m, "encode", e), (m, "sys", System(w))]
    return V.Both(P.out(w), Patch(*[(m, "codecs", fake) for m in (E8, E16, E32)], *wide))


class System:
    """The module sys, of which byteorder is asked"""

    def __init__(self, w):
        self.w = w

    @property
    def byteorder(self):
        return self.w.call("getattr", (SYS, "byteorder"), {}, r_("little", "little", "big"), [AttributeError])


SYS = type("sys", (), {})


def add(n, f, *fixed, mine=True, **k):
    def outside(w):
        w.op, w.pool = n, None
        L.N_NAMES.clear()
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **(P.self_of(Me, me) if mine else P.free), **k})


e = opt(errors=errors)
state = most(r_((b"", 0), (b"a", 1), (b"", 2), (b"", True)), r_((), (b"",), None, 5, "ab", C.Num, X, lambda w: (b"", X(w)), lambda w: (b"", C.Word(w)), lambda w: known([b"", 1]), lambda w: (b"", flt(w, 1.0))))
for n, m in (("E8", E8), ("E16", E16), ("E32", E32)):
    I, D, W, R = m.IncrementalEncoder, m.IncrementalDecoder, m.StreamWriter, m.StreamReader
    big = 1 if n == "E8" else .7
    if n == "E8":
        add("E8.encode", m.encode, text, mine=False, weight=2, **e)
    add(n + ".decode", m.decode, data if n == "E8" else wide_data, mine=False, weight=4 * big if n == "E8" else .7, **e)
    add(n + ".incInit", I.__init__, weight=.5, **e)
    add(n + ".incEncode", I.encode, text, weight=3 * big, **opt(final=final))
    add(n + ".incReset", I.reset, weight=.5)
    add(n + ".incGet", I.getstate, weight=.5)
    add(n + ".incSet", I.setstate, r_(0, 1, 2, None, True, X, "", lambda w: flt(w, 0.0)), weight=1)
    add(n + ".decInit", D.__init__, weight=.5, **e)
    add(n + ".buffer", D._buffer_decode, data if n == "E8" else wide_data, errors, final, weight=5)
    add(n + ".decReset", D.reset, weight=.5)
    add(n + ".decGet", D.getstate, weight=2)
    add(n + ".decSet", D.setstate, state, weight=2)
    if n != "E8":
        add(n + ".writeInit", W.__init__, X, weight=.5, **e)
    add(n + ".writeReset", W.reset, weight=.7)
    add(n + ".write", W.encode, text, weight=2, **e)
    add(n + ".readReset", R.reset, weight=.7)
    add(n + ".read", R.decode, data if n == "E8" else wide_data, weight=5, **e)
    add(n + ".entry", m.getregentry, mine=False, weight=.2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
