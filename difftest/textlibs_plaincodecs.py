"""Differential test of Lib/encodings/ascii.py, latin_1.py, utf_7.py, utf_8.py, utf_16_le.py, utf_16_be.py, utf_32_le.py, utf_32_be.py,
raw_unicode_escape.py and unicode_escape.py (lean/PyLean/TextLibs/Chs/Plain.lean).

    python3 difftest/textlibs_plaincodecs.py --cases 50000 --seed 1

The methods and functions of the real files run with inputs of many kinds, errors, final, and error handlers from a script. self is an instance of
the class whose errors is any object or was deleted. The objects are those of unicodeobj_wrap_diff.py.
"""

import codecs
import importlib
import io
import warnings

import common
import unicodeobj_diff as U
import unicodeobj_wrap_diff as W
from textlibs_charsets import seen

UTF = ["utf_7", "utf_8", "utf_16_le", "utf_16_be", "utf_32_le", "utf_32_be"]
LATIN = ["ascii", "latin_1"]
ESC = ["raw_unicode_escape", "unicode_escape"]
M = {n: importlib.import_module("encodings." + n) for n in [*UTF, *LATIN, *ESC]}
FNS = [(f, n) for f in UTF for n in ("decode", "incEncode")] + [(f, n) for f in LATIN for n in ("incEncode", "incDecode")] + [(f, n) for f in ESC for n in ("incEncode", "buffer", "reader")]


def gen_case(rng):
    f, fn = rng.choice(FNS)
    c = {"mod": "textlibs", "fn": "chp." + fn, "file": f}
    if fn == "incEncode":
        raw = {"k": rng.choice(["str", "str", "strsub"]), "v": [rng.choice(W.CHARS) if rng.random() < .6 else rng.choice([65, 92, 43]) for _ in range(rng.randrange(6))]}
        c["names"] = U.char_names(raw["v"])
    else:
        raw = {"k": rng.choice(["b", "b", "b", "bsub", "ba", "mv", "mvs"]), "v": W.data(rng, f + "_decode")}
        if rng.random() < .07:
            raw = {"k": rng.choice(["str", "strsub"]), "v": [rng.choice(W.CHARS) if rng.random() < .3 else rng.choice([65, 92, 43]) for _ in range(rng.randrange(4))]}
        if f == "unicode_escape" and all(x < 256 for x in raw["v"]):
            c["names"] = U.name_table(bytes(raw["v"]))
    if rng.random() < .06:
        raw = {"k": rng.choice(list(W.ODD))}
    errors = W.errors(rng) if rng.random() < .8 or fn == "buffer" else None
    c["cls"] = rng.choice(["IncrementalEncoder", "IncrementalDecoder", "K", "é" * 60])
    c["dscript"] = [U.gen_dec_step(rng) for _ in range(rng.randrange(1, 5))]
    c["escript"] = [U.gen_enc_step(rng) for _ in range(rng.randrange(1, 5))]
    c["warn"] = rng.random() < .3
    c["raw"], c["rawe"] = raw, errors
    c["input"], c["errors"] = seen(raw), errors and seen(errors)
    if fn == "buffer":
        c["rawf"] = {"k": rng.choice(["true", "false", "true", "false", "zero", "int", "none", "empty", "boolbad", "booltext", "list", "list1"])}
        c["final"] = seen(c["rawf"])
    return c


def run_python(c):
    m, fn = M[c["file"]], c["fn"][4:]
    d, e = U.dec_handler(c["dscript"]), U.enc_handler(c["escript"])
    codecs.register_error("uo_cb", lambda x: d(x) if isinstance(x, UnicodeDecodeError) else e(x))
    input, errors = W.build(c["raw"]), c["rawe"] and W.build(c["rawe"])
    args = (input,) if c["rawe"] is None else (input, errors)
    text = lambda t: [ord(x) for x in t]
    pair = lambda r: [text(r[0]), r[1]]
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["warn"] else "ignore")
        if fn == "decode":
            return common.py_result(lambda: pair(m.decode(*args)))
        if fn == "reader":
            return common.py_result(lambda: pair(m.StreamReader(io.BytesIO()).decode(*args)))
        o = type(c["cls"], (m.IncrementalEncoder if fn == "incEncode" else m.IncrementalDecoder,), {})(errors)
        if c["rawe"] is None:
            del o.errors
        before = dict(vars(o))
        final = [[], [True], [W.ODD["boolbad"]()]][len(c["dscript"]) % 3]
        if fn == "buffer":
            r = common.py_result(lambda: pair(o._buffer_decode(input, errors, W.build(c["rawf"]))))
        else:
            r = common.py_result(lambda: list(o.encode(input, *final)) if fn == "incEncode" else text(o.decode(input, *final)))
        assert before == vars(o)
        return r


if __name__ == "__main__":
    common.main(gen_case, run_python)
