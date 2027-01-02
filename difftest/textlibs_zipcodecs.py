"""Differential test of Lib/encodings/zlib_codec.py and Lib/encodings/bz2_codec.py, and of getregentry() of Lib/encodings/punycode.py and Lib/encodings/idna.py.

    python3 difftest/textlibs_zipcodecs.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The modules zlib, bz2 and codecs and the class Codec of punycode.py and idna.py are stand-ins that write down what is asked of them and give or raise something made at random.
"""

import sys

import common
import textlibs_lzbfiles as L  # gives a python3 without _bz2 an empty one

import encodings.bz2_codec as B
import encodings.idna as I
import encodings.punycode as P_
import encodings.zlib_codec as Z
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {}
U.ERR += [EOFError, OSError]
BAD = [EOFError, EOFError, ValueError, TypeError, OSError, KeyboardInterrupt]


class Input(X):
    """Something that has a length"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 3, 5), [TypeError])


class Same(X):
    """An errors that is compared"""
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(True, True, False, boolish), [TypeError])
    __hash__ = object.__hash__


class Part(X):
    """What a compressor gives, which is added"""
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, some, [TypeError])


class Text(str):
    """A subclass of str"""


for c in (Input, Same, Part):
    c.__name__ = c.__qualname__ = "AnObject"
T.VALUES[Text] = lambda x: U.val(str(x))
data = most(r_(b"ab", b"", b"x\x9c", bytearray(b"k")), r_(Input, Input, "é", None, 5, (1, 2), lambda w: known([1])))
errors = most(r_("strict", "strict", Text("strict")), r_("ignore", "", None, 5, Same, Same, b"strict"))
final = r_(False, True, True, 0, 1, None, X)
part = most(r_(b"ab", b"", b"c"), r_(Part, Part, None, 5, "a", lambda w: known([1])))
worker = lambda w: X(w, {n: meth(part, BAD) for n in ("compress", "decompress", "flush")})
me = {"compressobj": most(worker, r_(None, X)), "decompressobj": most(worker, r_(None, X))}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=None, exc=BAD: w.fn(n, give, list(exc))
    for m, n in ((Z, "zlib"), (B, "bz2")):
        for k in ("_encode", "_decode"):
            L.N_NAMES[id(getattr(m, n + k))] = n + k, getattr(m, n + k)
    codecs = NS(CodecInfo=fn("codecs.CodecInfo", X))
    zlib = NS(compress=fn("zlib.compress", part), decompress=fn("zlib.decompress", part), compressobj=fn("zlib.compressobj", worker), decompressobj=fn("zlib.decompressobj", worker))
    bz2 = NS(compress=fn("bz2.compress", part), decompress=fn("bz2.decompress", part), BZ2Compressor=fn("bz2.BZ2Compressor", worker), BZ2Decompressor=fn("bz2.BZ2Decompressor", worker))
    made = lambda w: X(w, {"encode": some, "decode": some})
    return V.Both(P.out(w), Patch(*[(m, "codecs", codecs) for m in (Z, B, I, P_)], (Z, "zlib", zlib), (B, "bz2", bz2), *[(m, "Codec", fn("Codec", made)) for m in (I, P_)]))


def add(n, f, *fixed, mine=True, **k):
    def outside(w):
        w.op, w.pool = n, None
        L.N_NAMES.clear()
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **(P.self_of(X, me) if mine else P.free), **k})


e, f = opt(errors=errors), opt(final=final)
for n, m, name in (("ZZ.", Z, "zlib"), ("ZB.", B, "bz2")):
    add(n + "encodeF", getattr(m, name + "_encode"), data, mine=False, weight=2, **e)
    add(n + "decodeF", getattr(m, name + "_decode"), data, mine=False, weight=2, **e)
    add(n + "encode", m.Codec.encode, data, weight=2, **e)
    add(n + "decode", m.Codec.decode, data, weight=2, **e)
    add(n + "encInit", m.IncrementalEncoder.__init__, weight=1.5, **e)
    add(n + "decInit", m.IncrementalDecoder.__init__, weight=1.5, **e)
    add(n + "encReset", m.IncrementalEncoder.reset, weight=.7)
    add(n + "decReset", m.IncrementalDecoder.reset, weight=.7)
    add(n + "feed", m.IncrementalEncoder.encode, data, weight=3, **f)
    add(n + "take", m.IncrementalDecoder.decode, data, weight=3, **f)
    add(n + "entry", m.getregentry, mine=False, weight=.3)
add("ZZ.puny", P_.getregentry, mine=False, weight=.5)
add("ZZ.idna", I.getregentry, mine=False, weight=.5)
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
