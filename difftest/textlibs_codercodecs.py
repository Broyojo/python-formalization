"""Differential test of Lib/encodings/charmap.py, hex_codec.py, base64_codec.py, quopri_codec.py, rot_13.py and undefined.py (lean/PyLean/TextLibs/Chs/Coders.lean).

    python3 difftest/textlibs_codercodecs.py --cases 50000 --seed 1

The world is that of textlibs_zipcodecs.py. The modules codecs, binascii, base64 and quopri and the class BytesIO are stand-ins that write down what is asked of them
and give or raise something made at random. The methods of rot_13.py are in textlibs_uucodec.py.
"""

import importlib
import sys

import common
import textlibs_lzbfiles as L
import textlibs_zipcodecs as Z
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, known, meth, most, opt, r_, some
from textlibs_zipcodecs import BAD, Text, data, errors, final, part

CH, HX, B6, QP, RT, UD = (importlib.import_module("encodings." + n) for n in ("charmap", "hex_codec", "base64_codec", "quopri_codec", "rot_13", "undefined"))
for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"codecs.encode": .1, ".read": .1, "Codec": .05}
mapping = lambda w: w.rng.choice([None, X(w), X(w), known({65: 66}), 5])
pair = most(lambda w: (w.rng.choice([b"ab", b"", "ab"]), 2), r_(None, 5, (), X, b"ab", lambda w: known([b"a", 1])))
letters = lambda w: "".join(w.rng.choice("AMNZamnz[`{@5 é\xff\u0100\u0141\U0001f600\ud800\0") for _ in range(w.rng.randrange(7)))
text = most(lambda w: letters(w), r_(lambda w: Text(letters(w)), b"ab", bytearray(b"k"), None, 5, True, (1, 2), X, lambda w: known([1])))
me = {"errors": errors, "mapping": mapping}
stream = most(lambda w: X(w, {"write": meth(r_(None, 5), BAD), "read": meth(r_("ab", b"ab", X), BAD)}), r_(None, 5, X))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=None, exc=BAD: w.fn(n, give, list(exc))
    made = lambda w: X(w, {"encode": some, "decode": some})
    base = {n: NS(__init__=fn(f"codecs.{n}.__init__")) for n in ("IncrementalEncoder", "IncrementalDecoder", "StreamWriter", "StreamReader")}
    codecs = NS(**base, charmap_encode=fn("codecs.charmap_encode", pair), charmap_decode=fn("codecs.charmap_decode", pair), encode=fn("codecs.encode", some), CodecInfo=fn("codecs.CodecInfo", X))
    hexes = NS(b2a_hex=fn("binascii.b2a_hex", part), a2b_hex=fn("binascii.a2b_hex", part))
    b64 = NS(encodebytes=fn("base64.encodebytes", part), decodebytes=fn("base64.decodebytes", part))
    quo = NS(encode=fn("quopri.encode"), decode=fn("quopri.decode"))
    file = fn("BytesIO", lambda w: X(w, {"getvalue": meth(part, BAD)}))
    return V.Both(P.out(w), Patch((CH, "codecs", codecs), (RT, "codecs", codecs), (RT, "Codec", fn("Codec", made)) if w.op == "ZK.rotEntry" else (RT, "Codec", RT.Codec), (HX, "binascii", hexes), (B6, "base64", b64), (QP, "quopri", quo), (QP, "BytesIO", file),
                                  (CH, "Codec", NS(encode=fn("Codec.encode", pair), decode=fn("Codec.decode", pair)))))


def add(n, f, *fixed, mine=True, **k):
    n = "ZK." + n

    def outside(w):
        w.op, w.pool = n, None
        L.N_NAMES.clear()
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **(P.self_of(X, me) if mine else P.free), **k})


e, f, both = opt(errors=errors), opt(final=final), opt(errors=errors, mapping=mapping)
add("incEncInit", CH.IncrementalEncoder.__init__, **both)
add("incDecInit", CH.IncrementalDecoder.__init__, **both)
add("writerInit", CH.StreamWriter.__init__, stream, **both)
add("readerInit", CH.StreamReader.__init__, stream, **both)
add("incEnc", CH.IncrementalEncoder.encode, text, **f)
add("incDec", CH.IncrementalDecoder.decode, data, **f)
add("writerEnc", CH.StreamWriter.encode, text, **e)
add("readerDec", CH.StreamReader.decode, data, **e)
for p, m, name in (("hex", HX, "hex"), ("b64", B6, "base64"), ("qp", QP, "quopri")):
    add(p + "Enc", getattr(m, name + "_encode"), data, mine=False, **e)
    add(p + "Dec", getattr(m, name + "_decode"), data, mine=False, **e)
    add(p + "EncM", m.Codec.encode, data, **e)
    add(p + "DecM", m.Codec.decode, data, **e)
    add(p + "EncI", m.IncrementalEncoder.encode, data, **f)
    add(p + "DecI", m.IncrementalDecoder.decode, data, **f)
for n, f_, k in (("Enc", UD.Codec.encode, e), ("Dec", UD.Codec.decode, e), ("EncI", UD.IncrementalEncoder.encode, f), ("DecI", UD.IncrementalDecoder.decode, f)):
    add("undef" + n, f_, text, weight=.3, **k)
add("rotEntry", RT.getregentry, mine=False, weight=.4)
add("rotFile", RT.rot13, stream, stream, mine=False)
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
