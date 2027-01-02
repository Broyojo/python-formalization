"""Differential test of getregentry() of the codecs in Lib/encodings: the table encodings, the multibyte ones, and ascii, latin_1, charmap, the
utf ones, undefined, the two escapes, hex, base64, quopri and uu.

    python3 difftest/textlibs_charset_entries.py --cases 50000 --seed 1

The world is that of textlibs_zipcodecs.py. codecs.CodecInfo and the class Codec of the file are stand-ins that write down what is asked of them
and give or raise something made at random.
"""

import importlib
import sys
from pathlib import Path

import common
import textlibs_zipcodecs  # the kinds of values
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, r_, some

MULTI = ["big5", "big5hkscs", "cp932", "cp949", "cp950", "euc_jis_2004", "euc_jisx0213", "euc_jp", "euc_kr", "gb18030", "gb2312", "gbk", "hz", "iso2022_jp", "iso2022_jp_1", "iso2022_jp_2", "iso2022_jp_2004",
         "iso2022_jp_3", "iso2022_jp_ext", "iso2022_kr", "johab", "shift_jis", "shift_jis_2004", "shift_jisx0213"]
LIB = Path(importlib.import_module("encodings").__file__).parent
TABLES = [p.stem for p in sorted(LIB.glob("*.py")) if "charmap_decode" in p.read_text(encoding="utf-8") and p.stem != "charmap"]
CLASS = ["ascii", "latin_1", "charmap", "raw_unicode_escape", "unicode_escape"]
UTF = ["utf_7", "utf_8", "utf_16_le", "utf_16_be", "utf_32_le", "utf_32_be"]
OWN = {"hex_codec": "hex", "base64_codec": "base64", "quopri_codec": "quopri", "uu_codec": "uu"}

MODS = {n: importlib.import_module("encodings." + n) for n in [*TABLES, *MULTI, "undefined", *CLASS, *UTF, *OWN]}
PARTS = ["IncrementalEncoder", "IncrementalDecoder", "StreamReader", "StreamWriter"]
for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {}
BAD = [ValueError, TypeError, AttributeError, KeyboardInterrupt]


def out(name):
    m = MODS[name]

    def outside(w):
        w.op, w.pool = "ZE." + name, None
        Y.NOW[0] = C.LAST[0] = w
        L.N_NAMES.clear()
        pairs = [("Codec.encode", m.Codec.encode), ("Codec.decode", m.Codec.decode)] if name in CLASS else [("encode", m.encode), ("decode", m.decode)] if name in UTF else [
            (OWN[name] + k, getattr(m, OWN[name] + k)) for k in ("_encode", "_decode")] if name in OWN else []
        for n, f in pairs:
            L.N_NAMES[id(f)] = n, f
        info = w.fn("codecs.CodecInfo", X, BAD)

        def made(*a, **k):
            for p in PARTS:     # of this file, and not the class of codecs with the same name
                assert k[p.lower()] is vars(m)[p] and k[p.lower()].__module__ == m.__name__
            return info(*a, **k)
        two = [(m, "Codec", w.fn("Codec", lambda w: X(w, {"encode": some, "decode": some}), BAD))] if not pairs else []
        return V.Both(P.out(w), Patch((m, "codecs", NS(CodecInfo=made)), *two))
    return outside


for n in MODS:
    F.op("ZE." + n, MODS[n].getregentry, outside=out(n), bad=(0, 0, 0, .01, .05), weight=1, **P.free)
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
