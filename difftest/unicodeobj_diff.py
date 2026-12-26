"""Differential test: Lean model of str (Objects/unicodeobject.c and friends)
vs. the running CPython.

Usage: python3 difftest/unicodeobj_diff.py [--cases N] [--seed S]
Set UO_SLICE=object|codec|format|text|writer|cmtr to run one slice only (strformat: the str.format part of format;
cmtr: codecs.charmap_build / EncodingMap lookups and str.translate / PyUnicode_Translate with every handler;
scc: search (str.find/rfind/index/rindex/count, PyUnicode_Find/Count), comparison (unicode_compare,
PyUnicode_Equal/Compare/CompareWithASCIIString/EqualToUTF8[AndSize]/RichCompare/Contains,
_PyUnicode_Equal/_PyUnicode_EqualToASCIIString) over all kind pairs, through the methods, ctypes and
_testlimitedcapi; PyUnicode_Concat/Append/AppendAndDel/Fill and str.replace of one character;
rtx: s * n, str.expandtabs, str.__str__, str.__getnewargs__, str.__sizeof__ and
str.isspace/isalpha/isalnum/istitle, see the rtx section;
jrs: str.join, str.replace/PyUnicode_Replace, str.split/rsplit/PyUnicode_Split/RSplit,
str.splitlines/PyUnicode_Splitlines, see the jrs section;
ffmt: PyUnicode_FromFormat edge cases with every argument of its C type, see the ffmt section;
fltfmt: float.__format__(self, arg) with any spec string, locale, subclass and non-str argument;
srs: repr, s[i] and s[i:j:k] with the returned object, str.maketrans, hash and PyUnicode_FromOrdinal/
GetLength/ReadChar/WriteChar through ctypes, see the srs section;
ctor: lives in difftest/unicodeobj_ctor_diff.py (run that script, UO_SLICE is not read there): the
error-handler fast paths _Py_GetErrorHandler/get_error_handler_wide, backslashreplace and
xmlcharrefreplace against codecs.*_errors, _PyUnicode_TransformDecimalAndSpaceToASCII, str iteration
(unicode_iteritem), str.__format__, and str() through unicode_vectorcall, str.__new__ and a subclass).

Strings and bytes travel as lists of ints, because JSON and Lean's `String` have
no lone surrogates. A slice registers generators with `@gen(slice, weight)` and
python sides with `@run("fn")`; `ONCE` holds cases emitted once, before the random
ones (the all-code-point table sweeps). Each slice edits its own section only.
"""

import os
import re
import struct
import sys

import common

M = sys.maxsize
GENS = []  # (slice, weight, generator)
RUNS = {}  # fn name -> function(case) -> JSON-able result (exceptions are captured)
ONCE = []  # (slice, case)
SLICE = os.environ.get("UO_SLICE")


def gen(slice_name, weight=1):
    def register(f):
        GENS.append((slice_name, weight, f))
        return f
    return register


def run(name):
    def register(f):
        RUNS[name] = f
        return f
    return register


def s_of(cps):
    return "".join(map(chr, cps))


def cps_of(s):
    return [ord(c) for c in s]


# ==== object slice (fn names obj_*) ====

OBJ_ALPH = [0, 65, 97, 127, 128, 233, 255, 256, 0x20ac, 0xd800, 0xffff, 0x10000, 0x1f600, 0x10ffff]


def obj_str(rng, maxlen=7):
    pool = rng.sample(OBJ_ALPH, rng.choice([1, 2, 3, len(OBJ_ALPH)]))
    return [rng.choice(pool) for _ in range(rng.randint(0, maxlen))]


def kind_of(s):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_KIND
    f.restype = ctypes.c_int
    f.argtypes = [ctypes.py_object]
    return [f(s), s.isascii()]


@gen("object", 3)
def gen_obj_concat(rng):
    return {"mod": "unicodeobj", "fn": "obj_concat", "l": obj_str(rng), "r": obj_str(rng)}


@gen("object", 3)
def gen_obj_slice(rng):
    s = obj_str(rng, 12)
    start, stop = rng.randint(-14, 14), rng.randint(-14, 14)
    step = rng.choice([-3, -2, -1, 2, 3, 5])
    sub = s[start:stop:step]
    if not sub:
        return None
    return {"mod": "unicodeobj", "fn": "obj_slice", "s": s, "sub": sub, "start": start,
            "stop": stop, "step": step}


@gen("object", 2)
def gen_obj_repeat(rng):
    n = rng.choice([-1, 0, 1, 2, 3, 7])
    s = obj_str(rng)
    if rng.random() < 0.1 and len(s) >= 2:  # OverflowError; a shorter s would really allocate
        n = sys.maxsize
    return {"mod": "unicodeobj", "fn": "obj_repeat", "s": s, "n": n}


@gen("object", 3)
def gen_obj_compare(rng):
    a = obj_str(rng)
    b = list(a) if rng.random() < 0.3 else obj_str(rng)
    if b and rng.random() < 0.5:
        b[rng.randrange(len(b))] = rng.choice(OBJ_ALPH)
    return {"mod": "unicodeobj", "fn": "obj_compare", "a": a, "b": b}


@run("obj_concat")
def run_obj_concat(c):
    r = s_of(c["l"]) + s_of(c["r"])
    return [cps_of(r), kind_of(r)]


@run("obj_slice")
def run_obj_slice(c):
    r = s_of(c["s"])[c["start"]:c["stop"]:c["step"]]
    assert cps_of(r) == c["sub"]
    return kind_of(r)


@run("obj_repeat")
def run_obj_repeat(c):
    return cps_of(s_of(c["s"]) * c["n"])


@run("obj_compare")
def run_obj_compare(c):
    a, b = s_of(c["a"]), s_of(c["b"])
    return (a > b) - (a < b)

# ==== end object slice ====


# ==== error handler callbacks (fn names codec_cb_*) ====

CB_BYTES = [0, 0x41, 0x7f, 0x80, 0xff, 0x5c, 0x78, 0x75, 0xed, 0xd8, 0xdc, 0xc2, 0xe2, 0x2b, 0x2d, 0xfe]
CB_REPS = ["", "x", "xyz", "\xe9", "\u20ac", "\U0001f600", "\ud800"]
CB_POS = [0, 1, 2, 3, 4, 8, -1, -2, -3, 99, -99, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64]
CB_CODECS = ["utf-8", "utf-16", "utf-32", "ascii", "unicode_escape", "raw_unicode_escape", "utf-7", "charmap"]
CB_TABLE = [cp for cp in (97, 98, 0xfffe, 0x20ac, 0x1f600)]


def cb_bytes(rng):
    b = [rng.choice(CB_BYTES) for _ in range(rng.randint(0, 8))]
    # most cases should reach the handler, so most inputs carry something undecodable
    return b + [rng.choice([0xff, 0xed, 0x5c, 0xfe])] if rng.random() < 0.7 else b


def cb_pos(rng):
    """A position: mostly `end + small`, which makes progress, so the decoder gets to finish."""
    if rng.random() < 0.72:
        return rng.choice([0, 0, 0, 0, 1, 1, 2, -1]), True
    return rng.choice(CB_POS), False


def gen_dec_step(rng):
    r = rng.random()
    if r < 0.08:
        return {"t": "raise"}
    if r < 0.16:
        return {"t": "bad", "form": rng.randint(0, 3)}
    o = rng.random()
    if o < 0.84:
        obj = {"k": "keep"}
    elif o < 0.94:
        obj = {"k": "set", "b": cb_bytes(rng)}
    elif o < 0.97:
        obj = {"k": "wrong"}
    else:
        obj = {"k": "del"}
    pos, rel = cb_pos(rng)
    return {"t": "ret", "rep": cps_of(rng.choice(CB_REPS)), "pos": pos, "rel": rel, "obj": obj}


@gen("codec", 8)
def gen_codec_cb_decode(rng):
    c = {"mod": "unicodeobj", "fn": "codec_cb_decode", "codec": rng.choice(CB_CODECS), "b": cb_bytes(rng),
         "final": rng.random() < 0.7, "bo": rng.choice([-1, 0, 1]), "table": CB_TABLE,
         "script": [gen_dec_step(rng) for _ in range(rng.randint(1, 6))]}
    if rng.random() < 0.03:
        c["missing"] = True
    return c


BAD_RETURNS = ["x", ("x",), (b"x", 1), ("x", 1, 2)]


def dec_handler(script):
    items = list(script)

    def handler(e):
        if not items:
            raise RuntimeError("done")
        r = items.pop(0)
        if r["t"] == "raise":
            raise ValueError("boom")
        if r["t"] == "bad":
            return BAD_RETURNS[r["form"]]
        obj = r["obj"]
        if obj["k"] == "set":
            e.object = bytes(obj["b"])
        elif obj["k"] == "wrong":
            e.object = "text"
        elif obj["k"] == "del":
            del e.object
        return s_of(r["rep"]), r["pos"] + e.end if r["rel"] else r["pos"]
    return handler


@run("codec_cb_decode")
def run_codec_cb_decode(c):
    import codecs
    import warnings
    codecs.register_error("uo_cb", dec_handler(c["script"]))
    errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    b, final, name = bytes(c["b"]), c["final"], c["codec"]
    if name == "ascii":
        return cps_of(codecs.ascii_decode(b, errors)[0])
    if name == "charmap":
        return cps_of(codecs.charmap_decode(b, errors, s_of(c["table"]))[0])
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        if name == "utf-8":
            s, n = codecs.utf_8_decode(b, errors, final)
        elif name in ("utf-16", "utf-32"):
            width = 2 if name == "utf-16" else 4
            s, n = getattr(codecs, WIDE_DEC[width, c["bo"]])(b, errors, final)
        elif name == "unicode_escape":
            s, n = codecs.unicode_escape_decode(b, errors, final)
        elif name == "raw_unicode_escape":
            s, n = codecs.raw_unicode_escape_decode(b, errors, final)
        else:
            s, n = codecs.utf_7_decode(b, errors, final)
    return cps_of(s) if final else [cps_of(s), n]


CB_CHARS = [0x41, 0x7a, 0x80, 0xe9, 0xff, 0x100, 0x20ac, 0xd800, 0xdbff, 0xdc80, 0xdcff, 0xdfff, 0x1f600]
CB_ENC_REPS = ["", "?", "xy", "\xe9", "\u20ac", "\ud800"]
CB_ENC_BYTES = [b"", b"x", b"xy", b"xyz", b"wxyz", b"\xff"]
CB_ENC_CODECS = ["ascii", "latin-1", "utf-8", "utf-16", "utf-32", "charmap"]


def gen_enc_step(rng):
    r = rng.random()
    if r < 0.07:
        return {"t": "raise"}
    if r < 0.13:
        return {"t": "bad", "form": rng.randint(0, 2)}
    if r < 0.18:
        return {"t": "badrep", "pos": rng.choice([0, 1, 2 ** 64])}
    pos, rel = cb_pos(rng)
    if rng.random() < 0.65:
        return {"t": "str", "rep": cps_of(rng.choice(CB_ENC_REPS)), "pos": pos, "rel": rel}
    return {"t": "bytes", "rep": list(rng.choice(CB_ENC_BYTES)), "pos": pos, "rel": rel}


@gen("codec", 8)
def gen_codec_cb_encode(rng):
    s = [rng.choice(CB_CHARS) for _ in range(rng.randint(0, 6))]
    if rng.random() < 0.7:
        s.insert(rng.randint(0, len(s)), rng.choice([0xd800, 0xdc80, 0xdfff]))
    c = {"mod": "unicodeobj", "fn": "codec_cb_encode", "codec": rng.choice(CB_ENC_CODECS), "s": s,
         "bo": rng.choice([-1, 0, 1]), "map": {"k": "build", "table": [0x41, 0x7a, 0xe9, 0x20ac]},
         "script": [gen_enc_step(rng) for _ in range(rng.randint(1, 6))]}
    if rng.random() < 0.15:
        # A handler that moves back over characters above U+FFFF (unicodeobject.c:6456).
        n = rng.randint(1, 8)
        c["codec"] = rng.choice(["utf-16", "utf-32", "utf-8"])
        c["s"] = [0x1f600] * n + [rng.choice([0xd800, 0xdc80])] + [rng.choice(CB_CHARS) for _ in range(rng.randint(0, 3))]
        c["script"] = [{"t": "str", "rep": cps_of(rng.choice(["", "?"])), "pos": rng.randint(0, n), "rel": False}] + \
            [gen_enc_step(rng) for _ in range(rng.randint(0, 3))]
    if rng.random() < 0.03:
        c["missing"] = True
    return c


ENC_BAD = ["x", ("x",), ("x", 1, 2)]


def enc_handler(script):
    items = list(script)

    def handler(e):
        if not items:
            raise RuntimeError("done")
        r = items.pop(0)
        if r["t"] == "raise":
            raise ValueError("boom")
        if r["t"] == "bad":
            return ENC_BAD[r["form"]]
        if r["t"] == "badrep":
            return 1, r["pos"]
        w = s_of(r["rep"]) if r["t"] == "str" else bytes(r["rep"])
        return w, r["pos"] + e.end if r["rel"] else r["pos"]
    return handler


@run("codec_cb_encode")
def run_codec_cb_encode(c):
    import codecs
    codecs.register_error("uo_cb", enc_handler(c["script"]))
    errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    s, name = s_of(c["s"]), c["codec"]
    if name == "charmap":
        return list(codecs.charmap_encode(s, errors, codecs.charmap_build(s_of(c["map"]["table"])))[0])
    if name in ("utf-16", "utf-32"):
        name += {-1: "-le", 0: "", 1: "-be"}[c["bo"]]
    return list(s.encode(name, errors))

# ==== end error handler callbacks ====


# ==== str.format (fn names fmt_strformat, fmt_format_map, fmt_format_map2, fmt_parser, fmt_parser_next,
# fmt_fieldsplit, fmt_fieldsplit_next) ====

SF_NAMES = ["", "", "", "0", "0", "1", "2", "9", "a", "a", "b", "\u0663", "\xb2", "-1", "00", "0.real", "0.imag",
            "0.nope", "1.real", "a.real", ".real", "0[0]", "0[1]", "0[a]", "0[9]", "a[0]", "a[a]", "[0]", "0[]", "0.",
            "0..real", "0[0][0]", "0[0].real", "0[0", "0]", "0[0]x", "0[:]", "0[!]", "0[{]", "9" * 25, "0[" + "9" * 25 + "]",
            "9223372036854775807", "9223372036854775808", "0[9223372036854775807]", "0[9223372036854775808]",
            "0[" + "9" * 20 + "x]", "0[-1]", "0[ ]", "0[a.b]", "0[a[b]", "0[\u0661]", "0.x", "0.x.y", "0[0].x", "[a]",
            ".x", "0[1][a]", "a[\xb2]"]
SF_CONVS = ["", "", "", "", "!r", "!s", "!a", "!x", "!\x00", "!\x01", "!\xe9", "!", "!rx", "!}", "! ", "!\x7f", "!r:"]
SF_SPECS = ["", "", "", ":", ":>5", ":<5", ":^7", ":x", ":d", ":.2f", ":e", ":{}", ":{0}", ":{1}", ":{a}", ":{}>3",
            ":>{}", ":{:{}}", ":{0:{1}}", ":{{}}", ":{", ":}", ":{{", ":\x00", ":{}{}", ":{0:{{}}}", ":{:{:{}}}",
            ":{0!r}", ":{0:{{x}}}", ":{0[0]}", ":{.x}"]
SF_CHARS = list("{}{}[]!:.0a1 ") + ["\xe9", "\U0001f600"]
SF_RAW = ["{0[}", "{0.}", "{!", "{0!", "{0!r", "{0!rx}", "{a{b}c}", "}{", "{{}", "{}}", "{0[}]}", "{0[{]}", "{0:{}",
          "{:{:{:{}}}}", "{0!r:{1!s:{2}}}", "{[}", "{0[0]x}{", "x}y{", "{}{{}}{}", "{0[]}x}"]


def sf_string(rng):
    if rng.random() < 0.08:
        return rng.choice(SF_RAW) + rng.choice(["", "x", "{}", "}"])
    if rng.random() < 0.12:
        return "".join(rng.choice(SF_CHARS) for _ in range(rng.randint(0, 9)))
    out = ""
    for _ in range(rng.randint(0, 3)):
        out += rng.choice(["", "", "x", "{{", "}}", "\xe9", " ", "}", "{"] if rng.random() < 0.3 else ["", "x", " "])
        out += "{" + rng.choice(SF_NAMES) + rng.choice(SF_CONVS) + rng.choice(SF_SPECS) + "}"
    return out + rng.choice(["", "", "x", "{{", "}}"])


def sf_clean(rng, positional=True):
    """A string with coherent numbering and a spec most objects take, so rendering is reached."""
    style = rng.choice(["auto", "manual", "named"]) if positional else "named"
    out = rng.choice(["", "x", "{{"])
    for i in range(rng.randint(1, 3)):
        name = {"auto": "", "manual": str(i), "named": "ab"[i % 2]}[style]
        tail = rng.choice(["", "", ".real", "[0]"]) if rng.random() < 0.2 else ""
        conv = rng.choice(["", "", "!r", "!s", "!a"])
        spec = rng.choice(["", "", ":", ":>5", ":<7", ":^9", ":*^6"])
        out += "{" + name + tail + conv + spec + "}" + rng.choice(["", " ", "}}"])
    return out


SF_INTS = [0, 1, -1, 2, 3, 7, 65, 255, 2 ** 63, -2 ** 63, 10 ** 30, 10 ** 4300]


def sf_obj(rng, depth=0):
    r = rng.random()
    if r < 0.3:
        return {"t": "int", "v": hex_of(rng.choice(SF_INTS))}
    if r < 0.36:
        return {"t": "bool", "v": rng.random() < 0.5}
    if r < 0.46:
        return {"t": "float", "v": format(float_bits(rng.choice(FLOATS)), "x")}
    if r < 0.5:
        return {"t": "complex", "re": format(float_bits(rng.choice(FLOATS)), "x"),
                "im": format(float_bits(rng.choice(FLOATS)), "x")}
    if r < 0.72:
        return {"t": "str", "s": cps_of(rng.choice(["", "a", "abc", "it's", "\xe9t\xe9", "\u20ac", ">5", "x", "d",
                                                   "<", "\U0001f600"]))}
    if r < 0.77:
        return {"t": "none"}
    if depth < 2 and r < 0.84:
        return {"t": "tuple", "items": [sf_obj(rng, depth + 1) for _ in range(rng.randint(0, 2))]}
    if depth < 2 and r < 0.9:
        keys = rng.sample(["a", "b", "0"], rng.randint(0, 2))
        return {"t": "dict", "items": [[cps_of(k), sf_obj(rng, depth + 1)] for k in keys]}
    if depth < 2:
        return sf_user(rng, depth)
    return {"t": "int", "v": hex_of(1)}


def sf_resp(rng, depth, text=True):
    if rng.random() < 0.2:
        return {"k": "raise"}
    if text and rng.random() < 0.8:
        return {"k": "ok", "v": {"t": "str", "s": cps_of(rng.choice(["", "u", ">5", "<u>"]))}}
    return {"k": "ok", "v": sf_obj(rng, depth + 1)}


def sf_user(rng, depth):
    attrs = [[cps_of(n), sf_resp(rng, depth, False)] for n in rng.sample(["real", "imag"], rng.randint(0, 2))]
    r = rng.random()
    item = {"k": "echo"} if r < 0.25 else sf_resp(rng, depth, False) if r < 0.7 else None
    u = {"t": "user", "fmt": sf_resp(rng, depth), "str": sf_resp(rng, depth), "repr": sf_resp(rng, depth),
         "attrs": attrs, "item": item, "echo": rng.random() < 0.2}
    if rng.random() < 0.3:
        u["name"], u["mod"], u["q"] = rng.choice(PO_MODN)
    return u


def sf_dec(j):
    t = j["t"]
    if t == "int":
        s = j["v"]
        return -int(s[1:], 16) if s.startswith("-") else int(s, 16)
    if t == "bool":
        return j["v"]
    if t == "float":
        return float_of(j["v"])
    if t == "complex":
        return complex(float_of(j["re"]), float_of(j["im"]))
    if t == "str":
        return s_of(j["s"])
    if t == "none":
        return None
    if t == "tuple":
        return tuple(sf_dec(x) for x in j["items"])
    if t == "dict":
        return {s_of(k): sf_dec(v) for k, v in j["items"]}

    def answer(r):
        if r["k"] == "raise":
            raise ValueError("boom")
        return sf_dec(r["v"])
    attrs = {s_of(k): v for k, v in j["attrs"]}
    echo = j.get("echo", False)

    class U:
        def __format__(self, spec):
            return answer(j["fmt"])

        def __str__(self):
            return answer(j["str"])

        def __repr__(self):
            return answer(j["repr"])

        def __getattr__(self, name):
            if echo:
                return "attr:" + name
            if name in attrs:
                return answer(attrs[name])
            raise AttributeError(f"'U' object has no attribute '{name}'")
    # `%T` prints the module and qualified name, tp_name is __name__ (the model's TpN)
    U.__name__ = j.get("name", "U")
    U.__qualname__ = j.get("q", "U")
    U.__module__ = j.get("mod", "__main__")
    if j["item"] is not None and j["item"].get("k") == "echo":
        U.__getitem__ = lambda self, k: f"{type(k).__name__}:{k}"
    elif j["item"] is not None:
        U.__getitem__ = lambda self, k: answer(j["item"])
    return U()


@gen("format", 9)
def gen_fmt_strformat(rng):
    if rng.random() < 0.55:
        return {"mod": "unicodeobj", "fn": "fmt_strformat", "s": cps_of(sf_clean(rng)),
                "args": [sf_obj(rng) for _ in range(3)],
                "kw": [[cps_of(k), sf_obj(rng)] for k in ["a", "b"]]}
    return {"mod": "unicodeobj", "fn": "fmt_strformat", "s": cps_of(sf_string(rng)),
            "args": [sf_obj(rng) for _ in range(rng.randint(0, 3))],
            "kw": [[cps_of(k), sf_obj(rng)] for k in rng.sample(["a", "b"], rng.randint(0, 2))]}


@gen("format", 3)
def gen_fmt_format_map(rng):
    s = sf_clean(rng, False) if rng.random() < 0.55 else sf_string(rng)
    return {"mod": "unicodeobj", "fn": "fmt_format_map", "s": cps_of(s),
            "map": [sf_resp(rng, 1, False) for _ in range(rng.randint(0, 4))]}


@gen("format", 3)
def gen_fmt_parser(rng):
    return {"mod": "unicodeobj", "fn": "fmt_parser", "s": cps_of(sf_string(rng)), "bad": rng.random() < 0.03}


@gen("format", 2)
def gen_fmt_fieldsplit(rng):
    name = rng.choice(SF_NAMES) if rng.random() < 0.7 else "".join(rng.choice(list("0a.[]x")) for _ in range(rng.randint(0, 6)))
    return {"mod": "unicodeobj", "fn": "fmt_fieldsplit", "s": cps_of(name), "bad": rng.random() < 0.03}


@gen("format", 2)
def gen_fmt_format_map2(rng):
    s = sf_clean(rng, False) if rng.random() < 0.5 else sf_string(rng)
    kind = rng.choice(["dictsub", "dictsub", "dictsub", "int", "none"])
    keys = rng.sample(["a", "b", "0", ""], rng.randint(0, 3))
    missing = rng.choice([None, sf_resp(rng, 1, False)])
    return {"mod": "unicodeobj", "fn": "fmt_format_map2", "s": cps_of(s), "kind": kind,
            "items": [[cps_of(k), sf_obj(rng, 1)] for k in keys], "missing": missing}


@gen("format", 3)
def gen_fmt_parser_next(rng):
    s = sf_string(rng)
    return {"mod": "unicodeobj", "fn": "fmt_parser_next", "s": cps_of(s), "n": len(s) + 2,
            "bad": rng.random() < 0.02}


@gen("format", 2)
def gen_fmt_fieldsplit_next(rng):
    if rng.random() < 0.6:
        name = rng.choice(SF_NAMES)
    else:
        name = "".join(rng.choice(["0", "a", ".", "[", "]", "x", "9" * 20, "\u0661", "{"])
                       for _ in range(rng.randint(0, 8)))
    return {"mod": "unicodeobj", "fn": "fmt_fieldsplit_next", "s": cps_of(name), "n": len(name) + 2,
            "bad": rng.random() < 0.02}


@run("fmt_strformat")
def run_fmt_strformat(c):
    return cps_of(s_of(c["s"]).format(*[sf_dec(a) for a in c["args"]],
                                      **{s_of(k): sf_dec(v) for k, v in c["kw"]}))


@run("fmt_format_map")
def run_fmt_format_map(c):
    items = list(c["map"])

    class M:
        def __getitem__(self, key):
            if not items:
                raise KeyError(key)
            r = items.pop(0)
            if r["k"] == "raise":
                raise ValueError("boom")
            return sf_dec(r["v"])
    return cps_of(s_of(c["s"]).format_map(M()))


@run("fmt_parser")
def run_fmt_parser(c):
    import _string
    arg = 1 if c["bad"] else s_of(c["s"])
    return [[cps_of(a), None if b is None else cps_of(b), None if s is None else cps_of(s),
             None if k is None else cps_of(k)] for a, b, s, k in _string.formatter_parser(arg)]


@run("fmt_format_map2")
def run_fmt_format_map2(c):
    if c["kind"] == "int":
        m = 5
    elif c["kind"] == "none":
        m = None
    else:
        miss = c["missing"]

        class D(dict):
            pass
        if miss is not None:
            def __missing__(self, key):
                if miss["k"] == "raise":
                    raise ValueError("boom")
                return sf_dec(miss["v"])
            D.__missing__ = __missing__
        m = D({s_of(k): sf_dec(v) for k, v in c["items"]})
    return cps_of(s_of(c["s"]).format_map(m))


def iter_steps(it, n, enc):
    """`n` calls of next(it), each one's value or exception; StopIteration is None."""
    out = []
    for _ in range(n):
        try:
            out.append({"ok": enc(next(it))})
        except StopIteration:
            out.append({"ok": None})
        except Exception as e:
            out.append({"exc": type(e).__name__, "msg": str(e)})
    return out


@run("fmt_parser_next")
def run_fmt_parser_next(c):
    import _string
    it = _string.formatter_parser(1 if c["bad"] else s_of(c["s"]))
    return iter_steps(it, c["n"], lambda t: [cps_of(t[0])] + [None if x is None else cps_of(x) for x in t[1:]])


@run("fmt_fieldsplit_next")
def run_fmt_fieldsplit_next(c):
    import _string
    first, rest = _string.formatter_field_name_split(1 if c["bad"] else s_of(c["s"]))
    return [idx_str(first), iter_steps(rest, c["n"], lambda t: [t[0], idx_str(t[1])])]


def idx_str(v):
    return {"i": v} if isinstance(v, int) else {"s": cps_of(v)}


# UO_SLICE=strformat runs the str.format generators alone.
GENS += [("strformat", _w, _f) for _s, _w, _f in list(GENS) if _f.__name__ in (
    "gen_fmt_strformat", "gen_fmt_format_map", "gen_fmt_format_map2", "gen_fmt_parser", "gen_fmt_parser_next",
    "gen_fmt_fieldsplit", "gen_fmt_fieldsplit_next")]


@run("fmt_fieldsplit")
def run_fmt_fieldsplit(c):
    import _string
    first, rest = _string.formatter_field_name_split(1 if c["bad"] else s_of(c["s"]))
    return [idx_str(first), [[b, idx_str(v)] for b, v in rest]]


# ==== PyUnicodeWriter (fn name fmt_writer) ====

WR_BYTES = [b"", b"a", b"abc", b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x98\x80", b"\xff", b"a\xff",
            b"\xe2\x82\xac\xff", b"\xc3\xa9\xff", b"\xf0\x9f\x98\x80\xc0", b"\xe2\x82", b"\xed\xa0\x80",
            b"a\x00\xc3\xa9", b"\xc3\xa9\xe2\x82", b"\xed\xa0\x80\xff", b"\xe2\x82\xac\xf0\x9f"]
WR_STRS = ["", "a", "abc", "\xe9", "€", "\U0001f600", "a\xe9", "a€", "\xe9€\U0001f600",
           "\ud800", "a\x00b"]
WR_HANDLERS = ["strict", "strict", "ignore", "replace", "surrogateescape", "backslashreplace",
               "surrogatepass", "xmlcharrefreplace", "namereplace"]


def wr_size(rng, n):
    return rng.choice([-1, n, n, rng.randint(0, n)])


def wop_bytes(rng, key):
    b = rng.choice(WR_BYTES)
    return {"op": key, "s": list(b), "n": wr_size(rng, len(b))}


def gen_wop(rng):
    r = rng.random()
    if r < 0.14:
        return {"op": "char", "c": rng.choice([0, 97, 127, 128, 255, 256, 0x20ac, 0xffff, 0x10000, 0x10ffff,
                                               0x110000, 0xffffffff])}
    if r < 0.26:
        o = {"t": "str", "s": cps_of(rng.choice(WR_STRS))} if rng.random() < 0.6 else sf_obj(rng, 1)
        return {"op": "str", "o": o}
    if r < 0.34:
        return {"op": "repr", "o": sf_obj(rng, 1)} if rng.random() < 0.9 else {"op": "reprnull"}
    if r < 0.4:
        s = rng.choice(["", "x", "ascii", "a\x00b"])
        return {"op": "ascii", "s": cps_of(s), "n": wr_size(rng, len(s))}
    if r < 0.47:
        s = rng.choice(WR_STRS)
        return {"op": "ucs4", "s": cps_of(s), "n": rng.choice([-1, len(s), rng.randint(0, len(s))])}
    if r < 0.54:
        s = cps_of(rng.choice(WR_STRS)) + rng.choice([[], [], [0x110000], [0xffffffff], [65, 0x110000]])
        return {"op": "wide", "s": s, "n": wr_size(rng, len(s))}
    if r < 0.68:
        s = rng.choice(WR_STRS)
        o = {"t": "str", "s": cps_of(s)} if rng.random() < 0.9 else rng.choice([
            {"t": "int", "v": hex_of(1)}, {"t": "none"}, "user", "user"])
        if o == "user":
            # "expect str, not %T" (unicode_writer.c:397): module and qualname, uncut
            o = sf_user(rng, 1)
            o["name"], o["mod"], o["q"] = rng.choice(PO_MODN)
        if rng.random() < 0.7:
            a = rng.randint(0, len(s))
            return {"op": "sub", "o": o, "a": a, "b": rng.randint(a, len(s))}
        return {"op": "sub", "o": o, "a": rng.randint(-1, len(s) + 1), "b": rng.randint(-1, len(s) + 1)}
    if r < 0.84:
        return wop_bytes(rng, "utf8")
    op = wop_bytes(rng, "decode")
    op["h"] = rng.choice(WR_HANDLERS)
    op["consumed"] = rng.random() < 0.5
    return op


@gen("format", 6)
def gen_fmt_writer(rng):
    n = rng.choice([0, 0, 0, 1, 16, -1])
    ops = [gen_wop(rng) for _ in range(rng.randint(0, 5))]
    if rng.random() < 0.3:
        # The shape of a rollback: something short, a decode failing after wide characters, and
        # at times more text, so that the kind of the result is decided by the failure.
        first = rng.choice([[], [{"op": "char", "c": 97}], [{"op": "ascii", "s": cps_of("ab"), "n": 2}]])
        fail = {"op": "utf8", "s": list(rng.choice([b"\xc3\xa9\xff", b"\xe2\x82\xac\xff",
                                                    b"\xf0\x9f\x98\x80\xff"])), "n": -1}
        rest = rng.choice([[], [{"op": "char", "c": 98}], [{"op": "ascii", "s": cps_of("cd"), "n": -1}]])
        ops = first + [fail] + rest
    return {"mod": "unicodeobj", "fn": "fmt_writer", "n": n, "ops": ops}


def writer_api():
    import ctypes
    api = ctypes.pythonapi
    P, O, N = ctypes.c_void_p, ctypes.py_object, ctypes.c_ssize_t
    for name, args in [("WriteChar", [P, ctypes.c_uint32]), ("WriteStr", [P, O]), ("WriteRepr", [P, O]),
                       ("WriteASCII", [P, ctypes.c_char_p, N]), ("WriteSubstring", [P, O, N, N]),
                       ("WriteUTF8", [P, ctypes.c_char_p, N]), ("WriteUCS4", [P, P, N]),
                       ("WriteWideChar", [P, P, N]),
                       ("DecodeUTF8Stateful", [P, ctypes.c_char_p, N, ctypes.c_char_p, P])]:
        f = getattr(api, "PyUnicodeWriter_" + name)
        f.restype, f.argtypes = ctypes.c_int, args
    api.PyUnicodeWriter_Create.restype, api.PyUnicodeWriter_Create.argtypes = P, [N]
    api.PyUnicodeWriter_Finish.restype, api.PyUnicodeWriter_Finish.argtypes = O, [P]
    null = ctypes.PYFUNCTYPE(ctypes.c_int, P, P)(("PyUnicodeWriter_WriteRepr", api))
    return api, null


def writer_step(api, null, w, op, consumed):
    import ctypes
    k = op["op"]
    if k == "char":
        api.PyUnicodeWriter_WriteChar(w, op["c"])
    elif k == "str":
        api.PyUnicodeWriter_WriteStr(w, sf_dec(op["o"]))
    elif k == "repr":
        api.PyUnicodeWriter_WriteRepr(w, sf_dec(op["o"]))
    elif k == "reprnull":
        null(w, None)
    elif k == "ascii":
        api.PyUnicodeWriter_WriteASCII(w, bytes(op["s"]), op["n"])
    elif k in ("ucs4", "wide"):
        a = (ctypes.c_uint32 * (len(op["s"]) + 1))(*op["s"], 0)
        f = api.PyUnicodeWriter_WriteUCS4 if k == "ucs4" else api.PyUnicodeWriter_WriteWideChar
        f(w, a, op["n"])
    elif k == "sub":
        api.PyUnicodeWriter_WriteSubstring(w, sf_dec(op["o"]), op["a"], op["b"])
    elif k == "utf8":
        api.PyUnicodeWriter_WriteUTF8(w, bytes(op["s"]), op["n"])
    else:
        ref = ctypes.byref(consumed) if op["consumed"] else None
        api.PyUnicodeWriter_DecodeUTF8Stateful(w, bytes(op["s"]), op["n"], op["h"].encode(), ref)


@run("fmt_writer")
def run_fmt_writer(c):
    import ctypes
    api, null = writer_api()
    w = api.PyUnicodeWriter_Create(c["n"])
    trace = []
    for op in c["ops"]:
        consumed = ctypes.c_ssize_t(77 if op.get("consumed") else 0)
        t = common.py_result(lambda: writer_step(api, null, w, op, consumed))
        trace.append([{"ok": None} if "ok" in t else t, consumed.value])
    r = api.PyUnicodeWriter_Finish(w)
    return [trace, cps_of(r), kind_of(r)]

# ==== PyUnicode_FromFormat (fn names fmt_fromformat, fmt_writerformat) ====

FF_INTS = [0, 1, -1, 7, 123, -123, 255, 2 ** 31 - 1, -2 ** 31, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 63 - 1,
           -2 ** 63, 2 ** 63, 2 ** 64 - 1]
# The C type va_arg asks for (unicodeobject.c:2865-2871): signed for d/i, unsigned for o/u/x/X, ptrdiff_t for t.
FF_CT = {"": ("int", "uint"), "l": ("long", "ulong"), "ll": ("longlong", "ulonglong"), "z": ("ssize", "size"),
         "t": ("ptrdiff", "ptrdiff"), "j": ("intmax", "uintmax")}
FF_RANGE = {"int": (-2 ** 31, 2 ** 31 - 1), "uint": (0, 2 ** 32 - 1), "long": (-2 ** 63, 2 ** 63 - 1),
            "ulong": (0, 2 ** 64 - 1), "longlong": (-2 ** 63, 2 ** 63 - 1), "ulonglong": (0, 2 ** 64 - 1),
            "ssize": (-2 ** 63, 2 ** 63 - 1), "size": (0, 2 ** 64 - 1), "ptrdiff": (-2 ** 63, 2 ** 63 - 1),
            "intmax": (-2 ** 63, 2 ** 63 - 1), "uintmax": (0, 2 ** 64 - 1)}


def ff_ctype(conv, mod):
    return FF_CT[mod][conv in "ouxX"]


def ff_in_range(c, v):
    """v brought into the range of C type c (the type invariant of an argument)."""
    lo, hi = FF_RANGE[c]
    return (v - lo) % (hi - lo + 1) + lo


FF_CSTR = [b"", b"a", b"abc", b"abcdefgh", b"\xc3\xa9", b"a\xc3\xa9b", b"\xe2\x82\xac", b"ab\xe2\x82\xac", b"ab\xe2\x82",
           b"\xf0\x9f\x98\x80", b"a\xf0\x9f\x98", b"\xff", b"a\xffb", b"\xc0\x80", b"a\x00b", b"\xed\xa0\x80"]
FF_STRS = ["", "a", "abc", "abcdefgh", "\xe9", "a\xe9b", "€", "ab€", "\U0001f600", "a\U0001f600", "\ud800"]
FF_WIDE = [[], [97], [97, 98, 99], [233], [0x20ac], [97, 0x1f600], [97, 0, 98], [0x110000], [97, 0xffffffff]]
FF_STATIC = ["int", "str", "NoneType", "tuple", "types.GenericAlias"]
FF_HEAP = [("mod", "Q"), ("mod", "A.B"), ("a.b", "Q"), ("builtins", "Q"), ("__main__", "Q"), (None, "Q"),
           ("collections", "deque")]


def ff_tname(rng):
    if rng.random() < 0.4:
        return {"k": "static", "s": cps_of(rng.choice(FF_STATIC))}
    m, q = rng.choice(FF_HEAP)
    return {"k": "heap", "m": None if m is None else cps_of(m), "q": cps_of(q)}


def ff_builtin_obj(rng):
    return rng.choice([{"t": "int", "v": hex_of(1)}, {"t": "none"}, {"t": "str", "s": cps_of("x")},
                       {"t": "tuple", "items": []}])


def ff_directive(rng):
    """A conversion specification and its arguments, in the order va_arg takes them."""
    args = []
    flags = "".join(rng.choice("-0#") for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 3])))
    r = rng.random()
    width = ""
    if r < 0.3:
        width = str(rng.choice([0, 1, 2, 5, 12]))
    elif r < 0.45:
        width = "*"
        args.append({"t": "int", "c": "int", "v": rng.choice([0, 1, 5, 12, -1, -5])})
    r = rng.random()
    prec, starneg = "", False
    if r < 0.25:
        prec = "." + str(rng.choice([0, 1, 2, 3, 7]))
    elif r < 0.32:
        prec = "."
    elif r < 0.5:
        prec = ".*"
        v = rng.choice([0, 1, 2, 3, 7, -1, -3])
        starneg = v < 0
        args.append({"t": "int", "c": "int", "v": v})
    conv = rng.choice("ddiouxXcpsssUVVSRATNq")
    if conv in "diouxX":
        mod = rng.choice(["", "", "l", "ll", "z", "t", "j"])
        ct = ff_ctype(conv, mod)
        args.append({"t": "int", "c": ct, "v": ff_in_range(ct, rng.choice(FF_INTS))})
    elif conv == "c":
        mod = rng.choice(["", "", "", "l"])
        args.append({"t": "int", "c": "int", "v": rng.choice([0, 97, 233, 0x20ac, 0x1f600, 0x10ffff, 0x110000, -1])})
    elif conv == "p":
        mod = rng.choice(["", "", "", "l"])
        args.append({"t": "ptr", "v": rng.choice([0, 1, 255, 0x7fff0000])})
    elif conv == "s":
        mod = rng.choice(["", "", "", "l", "ll"])
        if mod == "l":
            args.append({"t": "wstr", "s": rng.choice(FF_WIDE)})
        else:
            args.append({"t": "cstr", "s": list(rng.choice(FF_CSTR))})
    elif conv == "V":
        mod = rng.choice(["", "", "l"])
        if starneg or rng.random() < 0.5:
            args.append({"t": "null"})
        else:
            args.append({"t": "obj", "o": {"t": "str", "s": cps_of(rng.choice(FF_STRS))}})
        if mod == "l":
            args.append({"t": "wstr", "s": rng.choice(FF_WIDE)})
        else:
            args.append({"t": "cstr", "s": list(rng.choice(FF_CSTR))})
    else:
        mod = rng.choice(["", "", "", "", "", "l"])
        if starneg and conv != "q":
            # This is the undefined behaviour: see the record of the precision. Not run here.
            prec = ".0"
            args = [a for a in args[:-1]] if prec and args and args[-1]["v"] < 0 else args
        if conv == "U":
            args.append({"t": "obj", "o": {"t": "str", "s": cps_of(rng.choice(FF_STRS))}})
        elif conv in "SRA":
            args.append({"t": "obj", "o": sf_obj(rng, 1)})
        elif conv == "T":
            args.append({"t": "inst", "n": ff_tname(rng)} if rng.random() < 0.6
                        else {"t": "obj", "o": ff_builtin_obj(rng)})
        elif conv == "N":
            args.append({"t": "type", "n": ff_tname(rng)} if rng.random() < 0.85
                        else {"t": "obj", "o": ff_builtin_obj(rng)})
    return "%" + flags + width + prec + mod + conv, args


def ff_format(rng):
    fmt, args = "", []
    for _ in range(rng.randint(0, 4)):
        r = rng.random()
        if r < 0.3:
            fmt += rng.choice(["a", "abc", " ", "x y"])
        elif r < 0.4:
            fmt += "%%"
        else:
            d, a = ff_directive(rng)
            fmt += d
            args += a
    return fmt, args


@gen("format", 8)
def gen_fmt_fromformat(rng):
    fmt, args = ff_format(rng)
    b = list(fmt.encode())
    r = rng.random()
    if r < 0.02:
        b.append(rng.choice([0xe9, 0x80, 0xff]))
    elif r < 0.04:
        b += [37]
    return {"mod": "unicodeobj", "fn": "fmt_fromformat", "fmt": b, "args": args}


@gen("format", 3)
def gen_fmt_writerformat(rng):
    fmt, args = ff_format(rng)
    if rng.random() < 0.3:
        # A failure after wide characters: gh-158439, by way of Format.
        fmt = rng.choice(["%c%c", "%s%c", "x%c%c"])
        args = [{"t": "int", "c": "int", "v": 0x20ac}] if fmt[-3:] == "c%c" else [
            {"t": "cstr", "s": list(b"\xe2\x82\xac")}]
        args = args + [{"t": "int", "c": "int", "v": 0x110000}]
    pre = [gen_wop(rng) for _ in range(rng.randint(0, 2))]
    post = [gen_wop(rng) for _ in range(rng.randint(0, 2))]
    return {"mod": "unicodeobj", "fn": "fmt_writerformat", "pre": pre, "post": post, "fmt": list(fmt.encode()),
            "args": args}


def str_of(cps):
    return "".join(map(chr, cps))


def ff_type(n):
    if n["k"] == "nomod":
        # type() puts no __module__ in the dict when the caller's globals have no __name__.
        g = {"__builtins__": __builtins__}
        exec("C = type('C', (), {})", g)
        cls = g["C"]
        cls.__qualname__ = str_of(n["q"])
        return cls
    if n["k"] == "static":
        import types
        return {"int": int, "str": str, "NoneType": type(None), "tuple": tuple,
                "types.GenericAlias": types.GenericAlias}[str_of(n["s"])]
    if str_of(n["q"]) == "deque":
        import collections
        return collections.deque  # a heap type, with a dotted name
    cls = type("Heap", (), {})
    cls.__qualname__ = str_of(n["q"])
    cls.__module__ = 1 if n["m"] is None else str_of(n["m"])
    return cls


def ff_args(args, keep):
    import ctypes
    ct = {"int": ctypes.c_int, "uint": ctypes.c_uint, "long": ctypes.c_long, "ulong": ctypes.c_ulong,
          "longlong": ctypes.c_longlong, "ulonglong": ctypes.c_ulonglong, "ssize": ctypes.c_ssize_t,
          "size": ctypes.c_size_t, "ptrdiff": ctypes.c_ssize_t, "intmax": ctypes.c_int64, "uintmax": ctypes.c_uint64}
    out = []
    for a in args:
        t = a["t"]
        if t == "int":
            out.append(ct[a["c"]](a["v"]))
        elif t == "obj":
            o = sf_dec(a["o"])
            keep.append(o)
            out.append(ctypes.py_object(o))
        elif t == "null":
            out.append(ctypes.c_void_p(None))
        elif t == "cstr":
            b = ctypes.create_string_buffer(bytes(a["s"]))
            keep.append(b)
            out.append(ctypes.cast(b, ctypes.c_void_p))
        elif t == "wstr":
            b = (ctypes.c_uint32 * (len(a["s"]) + 1))(*a["s"], 0)
            keep.append(b)
            out.append(ctypes.cast(b, ctypes.c_void_p))
        elif t == "ptr":
            out.append(ctypes.c_void_p(a["v"]))
        else:
            o = ff_type(a["n"])
            if t != "type":
                import types
                o = types.GenericAlias(list, int) if o is types.GenericAlias else o()
            keep.append(o)
            out.append(ctypes.py_object(o))
    return out


@run("fmt_fromformat")
def run_fmt_fromformat(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_FromFormat
    f.restype, f.argtypes = ctypes.py_object, [ctypes.c_char_p]
    keep = []
    r = f(bytes(c["fmt"]), *ff_args(c["args"], keep))
    return [cps_of(r), kind_of(r)]


@run("fmt_writerformat")
def run_fmt_writerformat(c):
    import ctypes
    api, null = writer_api()
    f = api.PyUnicodeWriter_Format
    f.restype, f.argtypes = ctypes.c_int, [ctypes.c_void_p, ctypes.c_char_p]
    w = api.PyUnicodeWriter_Create(0)

    def ops(lst):
        for op in lst:
            consumed = ctypes.c_ssize_t(77)
            common.py_result(lambda: writer_step(api, null, w, op, consumed))

    ops(c["pre"])
    keep = []
    res = common.py_result(lambda: f(w, bytes(c["fmt"]), *ff_args(c["args"], keep)))
    ops(c["post"])
    r = api.PyUnicodeWriter_Finish(w)
    return [{"ok": None} if "ok" in res else res, cps_of(r), kind_of(r)]

# ==== str iterators (fn name fmt_iter) ====

IT_STRS = ["", "a", "ab", "abc", "abcdef", "\xe9", "a\xe9", "\xe9\xff", "€", "a€b", "\U0001f600", "a\U0001f600",
           "\ud800", "\x00", "a\x00b"]
IT_STATES = [0, 1, 2, 3, 5, 100, -1, -5, 2 ** 63 - 1, -2 ** 63, 2 ** 63, -2 ** 63 - 1, 2 ** 70]


def it_state(rng):
    r = rng.random()
    if r < 0.7:
        return {"t": "int", "v": hex_of(rng.choice(IT_STATES))}
    if r < 0.85:
        return {"t": "bool", "v": rng.random() < 0.5}
    return sf_obj(rng, 1)


def it_simple(rng):
    return {"op": "next"} if rng.random() < 0.8 else {
        "op": "setstate", "o": {"t": "int", "v": hex_of(rng.choice([0, 1, 2, 100, -1]))}}


def it_op(rng):
    r = rng.random()
    if r < 0.45:
        return {"op": "next"}
    if r < 0.6:
        return {"op": "len"}
    if r < 0.75:
        return {"op": "setstate", "o": it_state(rng)}
    return {"op": "reduce", "pre": [it_simple(rng) for _ in range(rng.choice([0, 0, 1, 2, 8]))],
            "r": rng.choice(["orig", "orig", "alt", "missing", "raise"])}


@gen("format", 4)
def gen_fmt_iter(rng):
    return {"mod": "unicodeobj", "fn": "fmt_iter", "s": cps_of(rng.choice(IT_STRS)), "exact": rng.random() < 0.8,
            "ops": [it_op(rng) for _ in range(rng.randint(0, 9))]}


class ItSub(str):
    pass


def it_step(it, op):
    if op["op"] == "next":
        next(it, None)
    else:
        try:
            it.__setstate__(sf_dec(op["o"]))
        except Exception:
            pass


def it_reduce(it, op):
    """__reduce__ from a frame whose builtins run the script when `iter` is looked up."""
    alt = lambda *a: None

    class Builtins(dict):
        def __getitem__(self, key):
            for s in op["pre"]:
                it_step(it, s)
            if op["r"] == "raise":
                raise ValueError("hook")
            if op["r"] == "missing":
                raise KeyError(key)
            return iter if op["r"] == "orig" else alt

    glob = {"__builtins__": Builtins(), "it": it}
    exec("r = it.__reduce__()", glob)
    r = glob["r"]
    label = 0 if r[0] is iter else 1 if r[0] is alt else -1
    return [label, cps_of(r[1][0]), r[2] if len(r) > 2 else None]


def it_run(it, op):
    k = op["op"]
    if k == "next":
        x = next(it, None)
        return None if x is None else [cps_of(x), kind_of(x)]
    if k == "len":
        return it.__length_hint__()
    if k == "setstate":
        return common.py_result(lambda: (it.__setstate__(sf_dec(op["o"])), None)[1])
    return common.py_result(lambda: it_reduce(it, op))


@gen("format", 1)
def gen_fmt_unicode_char(rng):
    ch = rng.choice([0, 65, 127, 128, 255, 256, 0x20ac, 0xd800, 0xffff, 0x10000, 0x10ffff, 0x110000, 0x110001,
                     0x7fffffff, 0x80000000, 0xffffffff, rng.randrange(0x110000), rng.randrange(0x110000, 2 ** 32)])
    return {"mod": "unicodeobj", "fn": "fmt_unicode_char", "ch": ch}


@run("fmt_unicode_char")
def run_fmt_unicode_char(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_FromKindAndData
    f.restype = ctypes.py_object
    f.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_ssize_t]
    buf = ctypes.c_uint32(c["ch"])
    r = f(4, ctypes.addressof(buf), 1)
    k = kind_of(r)
    return [cps_of(r), k[0], k[1]]


@run("fmt_iter")
def run_fmt_iter(c):
    s = str_of(c["s"])
    it = iter(s if c["exact"] else ItSub(s))
    return [type(it).__name__, [it_run(it, op) for op in c["ops"]]]

# ==== interning (fn name fmt_intern) ====

KN_STATICS = ["__init__", "__name__", "__dict__"]
KN_SUFFIX = ["", "", "\xe9", "€", "\U0001f600"]
KN_WIDE_USED = set()


def kn_wide(rng):
    """One wide character no case of this run has used: it cannot carry a token."""
    while True:
        c = rng.randrange(0x10000, 0x110000)
        if c not in KN_WIDE_USED:
            KN_WIDE_USED.add(c)
            return chr(c)



@gen("format", 4)
def gen_fmt_intern(rng):
    # The interned dict outlives a case and immortal strings never leave it, so a case uses its own
    # text. Handles are in the order the operations make them.
    token = "k" + format(rng.getrandbits(64), "x")
    texts = [token + rng.choice(KN_SUFFIX) for _ in range(2)] + [token]
    texts += ["€" + token[1:], rng.choice(KN_STATICS), rng.choice(["", "a", "\xe9", "\xff"])]
    wide1 = kn_wide(rng)
    ops, n = [], 0
    for _ in range(rng.randint(1, 10)):
        r = rng.random()
        if n == 0 or r < 0.35:
            ops.append({"op": "new", "s": cps_of(rng.choice(texts))})
        elif r < 0.42:
            ops.append({"op": "new", "s": cps_of(wide1)})
        elif r < 0.5:
            ops.append({"op": "sub", "s": cps_of(rng.choice(texts))})
        elif r < 0.54:
            ops.append({"op": "other"})
        elif r < 0.76:
            ops.append({"op": "mortal", "h": rng.randrange(n)})
        elif r < 0.9:
            ops.append({"op": "immortal", "h": rng.randrange(n)})
        else:
            b = rng.choice([rng.choice(texts).encode("utf-8", "surrogatepass"), b"a", b"", b"\xff", token.encode() + b"\xc3"])
            ops.append({"op": "fromstring", "s": list(b)})
            if b in (b"\xff",) or b.endswith(b"\xc3"):
                n -= 1
        n += 1
    return {"mod": "unicodeobj", "fn": "fmt_intern", "statics": [cps_of(s) for s in KN_STATICS], "ops": ops}


class KnSub(str):
    pass


class KnOther:
    pass


def kn_new(s):
    # A fresh object: join makes one unless there is a singleton.
    return "".join(list(s)) if len(s) != 1 else chr(ord(s))


def kn_inplace(fn, x):
    import ctypes
    api = ctypes.pythonapi
    p = ctypes.py_object(x)
    api.Py_IncRef.argtypes = [ctypes.py_object]
    api.Py_IncRef.restype = None
    api.Py_IncRef(x)  # the call steals one reference; what it leaves in p is never released
    f = getattr(api, fn)
    f.argtypes, f.restype = [ctypes.POINTER(ctypes.py_object)], None
    f(ctypes.byref(p))
    return p.value


@run("fmt_intern")
def run_fmt_intern(c):
    import ctypes
    api = ctypes.pythonapi
    api.PyUnicode_InternFromString.restype = ctypes.py_object
    api.PyUnicode_InternFromString.argtypes = [ctypes.c_char_p]
    hs, rs = [], []
    for op in c["ops"]:
        k = op["op"]
        if k == "new":
            hs.append(kn_new(str_of(op["s"])))
        elif k == "sub":
            hs.append(KnSub(str_of(op["s"])))
        elif k == "other":
            hs.append(KnOther())
        elif k == "mortal":
            hs.append(kn_inplace("PyUnicode_InternInPlace", hs[op["h"]]))
        elif k == "immortal":
            hs.append(kn_inplace("PyUnicode_InternImmortal", hs[op["h"]]))
        else:
            r = common.py_result(lambda: api.PyUnicode_InternFromString(bytes(op["s"])))
            if "ok" in r:
                hs.append(r["ok"])
                rs.append({"ok": None})
            else:
                rs.append(r)
            continue
        rs.append({"ok": None})
    import sys

    def is_interned(x):
        return sys._is_interned(x) if type(x) is str or isinstance(x, str) else False

    def show(x):
        first = next(i for i, y in enumerate(hs) if y is x)
        return [first, is_interned(x), sys._is_immortal(x)]

    return [rs, [show(x) for x in hs]]

# ==== join (fn name fmt_join) ====

JN_STRS = ["", "", "a", "abc", "\xe9", "a\xff", "€", "a€", "\U0001f600", "x\U0001f600y", "\ud800"]
# Type names for `%.80s`, which cuts UTF-8 bytes: 41 'é' (82 bytes), and a cut inside a character.
JN_NAMES = ["int", "Thing", "T" * 100, "\xe9" * 41, "a" + "\xe9" * 40, "\u4e2d" * 27, "ab" + "\U00010000" * 20]


def jn_item(rng, other=0.08):
    r = rng.random()
    if r < other:
        return {"t": "other", "n": rng.choice(JN_NAMES)}
    s = cps_of(rng.choice(JN_STRS))
    return {"t": "sub" if rng.random() < 0.15 else "exact", "s": s}


@gen("format", 4)
def gen_fmt_join(rng):
    r = rng.random()
    sep = {"t": "null"} if r < 0.1 else {"t": "other", "n": rng.choice(["int", "T" * 100] + JN_NAMES[3:])} if r < 0.16 else \
        {"t": "str", "s": cps_of(rng.choice(JN_STRS + [" ", ", "]))}
    n = rng.choice([0, 1, 1, 2, 2, 3, 4, 6])
    bad = rng.choice([0, 0.08, 0.3])
    r = rng.random()
    if r < 0.55:
        seq = {"t": "array", "kind": rng.choice(["list", "tuple"]), "items": [jn_item(rng, bad) for _ in range(n)]}
    elif r < 0.9:
        steps = [jn_item(rng, bad) for _ in range(n)]
        cls = rng.random() < 0.4
        jn_add_excs(rng, steps, cls)
        seq = {"t": "iter", "steps": steps}
        if cls:
            seq["cls"] = True
    else:
        seq = {"t": "getiter", "exc": rng.choice(JN_ITER_EXC)}
    return {"mod": "unicodeobj", "fn": "fmt_join", "sep": sep, "seq": seq}


class JnSub(str):
    pass


def jn_obj(x):
    if x["t"] == "exact":
        return kn_new(str_of(x["s"]))
    if x["t"] == "sub":
        return JnSub(str_of(x["s"]))
    return 1 if x["n"] == "int" else type(x["n"], (), {})()


class TSub(TypeError):
    pass


class SSub(StopIteration):
    pass


# What a class's __next__ can raise: StopIteration and a subclass end the iteration
# (listobject.c:1341-1343); a generator's StopIteration would be a RuntimeError (PEP 479).
JN_NEXT_EXC = ["ValueError", "TypeError", "TSub", "StopIteration", "SSub"]
# What __iter__ can raise: a TypeError or subclass becomes "can only join an iterable" (abstract.c:2119).
JN_ITER_EXC = ["ValueError", "TypeError", "TSub", "StopIteration", "SSub"]


def jn_add_excs(rng, steps, cls):
    """Insert 0-2 exceptions among the steps (a class iterator may raise StopIteration)."""
    if rng.random() < 0.4:
        for _ in range(rng.choice([1, 1, 2])):
            steps.insert(rng.randint(0, len(steps)),
                         {"exc": rng.choice(JN_NEXT_EXC if cls else ["ValueError", "TypeError"])})


def jn_exc(name):
    if name == "StopIteration":
        return StopIteration()
    return {"TypeError": TypeError, "ValueError": ValueError, "TSub": TSub, "SSub": SSub}[name]("boom")


class JnClsIter:
    """A class iterator: __next__ gives the steps, raising an exception step, then StopIteration."""

    def __init__(self, steps, got):
        self.steps, self.i, self.got = steps, 0, got

    def __iter__(self):
        return self

    def __next__(self):
        if self.i >= len(self.steps):
            raise StopIteration
        s = self.steps[self.i]
        self.i += 1
        if "exc" in s:
            raise jn_exc(s["exc"])
        self.got.append(jn_obj(s))
        return self.got[-1]


def jn_seq(q):
    if q["t"] == "array":
        items = [jn_obj(x) for x in q["items"]]
        return (items if q["kind"] == "list" else tuple(items)), items
    if q["t"] == "iter" and q.get("cls"):
        got = []
        return JnClsIter(q["steps"], got), got
    if q["t"] == "iter":
        got = []

        def walk():
            for s in q["steps"]:
                if "exc" in s:
                    raise jn_exc(s["exc"])
                got.append(jn_obj(s))
                yield got[-1]
        return walk(), got

    class NoIter:
        def __iter__(self):
            raise jn_exc(q["exc"])
    return NoIter(), None


@run("fmt_join")
def run_fmt_join(c):
    import ctypes
    api = ctypes.pythonapi
    f = api.PyUnicode_Join
    f.restype, f.argtypes = ctypes.py_object, [ctypes.c_void_p, ctypes.py_object]
    q = c["sep"]
    sep = None if q["t"] == "null" else (str_of(q["s"]) if q["t"] == "str" else jn_obj(q))
    seq, items = jn_seq(c["seq"])
    r = f(None if sep is None else id(sep), seq)
    if items is not None and len(items) == 1 and r is items[0]:
        return "itself"
    return [cps_of(r), kind_of(r)]

# ==== UTF-8 through the C entry points, with any handler (codec_utf8_obj, codec_utf8_writer) ====

U8OBJ_BYTES = [0x41, 0x80, 0xa0, 0xbf, 0xc2, 0xc3, 0xc4, 0xdf, 0xe0, 0xe2, 0xed, 0xef, 0xf0, 0xf1, 0xf4, 0xf5, 0xff, 0x82, 0x90]
U8_VALID = ["a", "abc", "\xe9", "\xff", "Ā", "€", "￿", "\U00010000", "\U0001f600", "\U0010ffff"]


def u8_input(rng):
    r = rng.random()
    if r < 0.35:
        return list("".join(rng.choice(U8_VALID) for _ in range(rng.randint(0, 4))).encode())
    if r < 0.5:
        b = "".join(rng.choice(U8_VALID) for _ in range(rng.randint(1, 4))).encode()
        return list(b[:rng.randint(0, len(b))])
    return [rng.choice(U8OBJ_BYTES) for _ in range(rng.randint(0, 7))]


def u8_handler(rng, c):
    r = rng.random()
    if r < 0.45:
        c["handler"] = rng.choice(["ignore", "replace", "surrogateescape", "backslashreplace", "surrogatepass",
                                   "strict", "xmlcharrefreplace", "namereplace"])
    elif r < 0.5:
        c["missing"] = "uo_nonesuch"
    else:
        c["script"] = [gen_dec_step(rng) for _ in range(rng.randint(0, 3))]


@gen("codec", 5)
def gen_codec_utf8_obj(rng):
    c = {"mod": "unicodeobj", "fn": "codec_utf8_obj", "b": u8_input(rng), "consumed": rng.random() < 0.5}
    if rng.random() < 0.4:
        c["null"] = True
    else:
        u8_handler(rng, c)
    return c


@gen("codec", 4)
def gen_codec_utf8_writer(rng):
    c = {"mod": "unicodeobj", "fn": "codec_utf8_writer", "b": u8_input(rng), "consumed": rng.random() < 0.5,
         "pre": cps_of(rng.choice(["", "", "a", "ab", "\xe9", "€", "\U0001f600"])),
         "post": cps_of(rng.choice(["", "", "z", "\xe9"])), "old": rng.choice([77, 0, -1, 2 ** 63 - 1, rng.randint(0, 9)])}
    c["size"] = rng.choice([len(c["b"])] * 4 + [-1, -5, rng.randint(0, len(c["b"]))])
    u8_handler(rng, c)
    return c


def u8_errors(c):
    import codecs
    if "script" in c:
        codecs.register_error("uo_cb8", dec_handler(c["script"]))
        return b"uo_cb8"
    return (c.get("handler") or c.get("missing") or "strict").encode()


@run("codec_utf8_obj")
def run_codec_utf8_obj(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_DecodeUTF8Stateful
    f.restype = ctypes.py_object
    f.argtypes = [ctypes.c_char_p, ctypes.c_ssize_t, ctypes.c_char_p, ctypes.c_void_p]
    n = ctypes.c_ssize_t(0)
    b = bytes(c["b"])
    r = f(b, len(b), None if c.get("null") else u8_errors(c), ctypes.addressof(n) if c["consumed"] else None)
    k = kind_of(r)
    return [cps_of(r), k[0], k[1], n.value]


@run("codec_utf8_writer")
def run_codec_utf8_writer(c):
    import ctypes
    api = ctypes.pythonapi
    writer_api()
    f = api.PyUnicodeWriter_DecodeUTF8Stateful
    w = api.PyUnicodeWriter_Create(0)
    pre = str_of(c["pre"])
    if pre:
        api.PyUnicodeWriter_WriteStr(w, pre)
    n = ctypes.c_ssize_t(c["old"])
    b = bytes(c["b"])
    errors = u8_errors(c)
    res = common.py_result(lambda: f(w, b, c["size"], errors, ctypes.addressof(n) if c["consumed"] else None))
    if c["post"]:
        api.PyUnicodeWriter_WriteStr(w, str_of(c["post"]))
    r = api.PyUnicodeWriter_Finish(w)
    k = kind_of(r)
    return [{"ok": None} if "ok" in res else res, n.value, cps_of(r), k[0], k[1]]


ESC_PIECES = [b"a", b"abc", b"\\n", b"\\\\", b"\\'", b'\\"', b"\\\n", b"\\a", b"\\b", b"\\f", b"\\t", b"\\r", b"\\v",
              b"\\x41", b"\\xe9", b"\\u20ac", b"\\U0001f600", b"\\101", b"\\0", b"\\12", b"\\377", b"\\400", b"\\777", b"\\4001",
              b"\\q", b"\\8", b"\\9", b"\\ ", b"\\Z", b"\\\xff", b"\\\x80", b"\xff", b"\\", b"\\x", b"\\x4", b"\\xg", b"\\u12",
              b"\\u12g", b"\\U0011", b"\\U00110000", b"\\Uffffffff", b"\\N", b"\\Nq", b"\\N{", b"\\N{}", b"\\N{NOPE}", b"\\N{NOPE"]


def esc_input(rng):
    return list(b"".join(rng.choice(ESC_PIECES) for _ in range(rng.randint(0, 4))))


@gen("codec", 4)
def gen_codec_esc_warn(rng):
    c = {"mod": "unicodeobj", "fn": "codec_esc_warn", "b": esc_input(rng), "final": rng.random() < 0.7,
         "warn": rng.random() < 0.6}
    u8_handler(rng, c)
    return c


@run("codec_esc_warn")
def run_codec_esc_warn(c):
    import codecs
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["warn"] else "ignore", DeprecationWarning)
        s, n = codecs.unicode_escape_decode(bytes(c["b"]), u8_errors(c).decode(), c["final"])
    return [cps_of(s), n]


@gen("codec", 3)
def gen_codec_esc_internal(rng):
    c = {"mod": "unicodeobj", "fn": "codec_esc_internal", "b": esc_input(rng), "final": rng.random() < 0.7}
    u8_handler(rng, c)
    return c


@run("codec_esc_internal")
def run_codec_esc_internal(c):
    import ctypes
    f = ctypes.pythonapi._PyUnicode_DecodeUnicodeEscapeInternal2
    f.restype = ctypes.py_object
    f.argtypes = [ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_char_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    b = bytes(c["b"])
    buf = ctypes.create_string_buffer(b, len(b) + 1)
    n = ctypes.c_ssize_t(len(b))
    first = ctypes.c_int(7)
    ptr = ctypes.c_void_p(1)
    r = f(ctypes.addressof(buf), len(b), u8_errors(c), None if c["final"] else ctypes.addressof(n),
          ctypes.addressof(first), ctypes.addressof(ptr))
    return [cps_of(r), 0 if c["final"] else n.value, first.value,
            None if ptr.value is None else ptr.value - ctypes.addressof(buf)]


CHUNK_ALPHA = {
    "utf-8": [0x41, 0x80, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc2, 0xdf, 0xe0, 0xe1, 0xed, 0xef, 0xf0, 0xf1, 0xf4, 0xf5, 0xff],
    "utf-16-le": [0x00, 0x41, 0xd7, 0xd8, 0xdb, 0xdc, 0xdf, 0xe0, 0xff],
    "utf-16-be": [0x00, 0x41, 0xd7, 0xd8, 0xdb, 0xdc, 0xdf, 0xe0, 0xff],
    "utf-32-le": [0x00, 0x01, 0x10, 0x11, 0xd8, 0xdc, 0xff],
    "utf-32-be": [0x00, 0x01, 0x10, 0x11, 0xd8, 0xdc, 0xff],
    "raw_unicode_escape": list(b"\\\\uU0178a\n") + [0xff],
    "unicode_escape": list(b"\\\\\\Nxu U0178{}a\nb") + [0xff],
}


@gen("codec", 5)
def gen_codec_chunks(rng):
    codec = rng.choice(list(CHUNK_ALPHA))
    b = [rng.choice(CHUNK_ALPHA[codec]) for _ in range(rng.randint(0, 9))]
    return {"mod": "unicodeobj", "fn": "codec_chunks", "codec": codec, "b": b, "k": rng.randint(0, len(b) + 1),
            "errors": rng.choice(DEC_HANDLERS)}


@run("codec_chunks")
def run_codec_chunks(c):
    import codecs
    import warnings
    dec = {"utf-8": codecs.utf_8_decode, "utf-16-le": codecs.utf_16_le_decode, "utf-16-be": codecs.utf_16_be_decode,
           "utf-32-le": codecs.utf_32_le_decode, "utf-32-be": codecs.utf_32_be_decode,
           "raw_unicode_escape": codecs.raw_unicode_escape_decode,
           "unicode_escape": codecs.unicode_escape_decode}[c["codec"]]
    b, k, errors = bytes(c["b"]), c["k"], c["errors"]

    def call(x, final):
        try:
            s, n = dec(x, errors, final)
            return cps_of(s), n
        except UnicodeError:
            return None

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        whole = call(b, True)
        whole = list(whole) if whole else None
        first = call(b[:k], False)
        if first is None:
            return ["first", whole]
        s1, n = first
        second = call(b[n:], True)
        if second is None:
            return ["second", s1, n, whole]
        return ["both", s1, n, second[0], second[1], whole]


@gen("codec", 4)
def gen_codec_ascii_obj(rng):
    b = rng.choice([[], [0x41], [0x80], [0xff], [0x41, 0x42]]) if rng.random() < 0.15 else \
        [rng.choice([0, 0x41, 0x7f, 0x80, 0xe9, 0xff]) for _ in range(rng.randint(0, 9))]
    c = {"mod": "unicodeobj", "fn": "codec_ascii_obj", "b": b}
    u8_handler(rng, c)
    return c


@run("codec_ascii_obj")
def run_codec_ascii_obj(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_DecodeASCII
    f.restype = ctypes.py_object
    f.argtypes = [ctypes.c_char_p, ctypes.c_ssize_t, ctypes.c_char_p]
    b = bytes(c["b"])
    r = f(b, len(b), u8_errors(c))
    k = kind_of(r)
    return [cps_of(r), k[0], k[1]]

# ==== end str.format ====


# ==== codec slice (fn names codec_*) ====

U8_BYTES = [0, 0x41, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec,
            0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff]
DEC_HANDLERS = ["strict", "ignore", "replace", "surrogateescape", "backslashreplace", "surrogatepass"]
ENC_HANDLERS = DEC_HANDLERS + ["xmlcharrefreplace", "namereplace"]
ALL_HANDLERS = ENC_HANDLERS
ENC_ALPH = [0, 65, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdc7f, 0xdc80, 0xdcff,
            0xdd00, 0xdfff, 0xe000, 0xffff, 0x10000, 0x10ffff]


def u8_bytes(rng):
    b = []
    for _ in range(rng.randint(0, 5)):
        if rng.random() < 0.3:
            b += list(chr(rng.choice([65, 0xe9, 0x20ac, 0xd7ff, 0xe000, 0x1f600, 0x10ffff])).encode())
        else:
            b.append(rng.choice(U8_BYTES))
    return b


@gen("codec", 5)
def gen_codec_decode(rng):
    fn = rng.choice(["codec_utf8_decode", "codec_utf8_stateful"])
    return {"mod": "unicodeobj", "fn": fn, "b": u8_bytes(rng), "errors": rng.choice(ALL_HANDLERS)}


@gen("codec", 3)
def gen_codec_encode(rng):
    s = [rng.choice(ENC_ALPH) for _ in range(rng.randint(0, 5))]
    return {"mod": "unicodeobj", "fn": "codec_utf8_encode", "s": s, "errors": rng.choice(ENC_HANDLERS)}


def wide_bytes(rng, width):
    out = []
    for _ in range(rng.randint(0, 5)):
        r = rng.random()
        if r < 0.15:
            out += [rng.choice([0, 0x41, 0x80, 0xd8, 0xdc, 0xff]) for _ in range(rng.randint(1, width))]
        else:
            c = rng.choice([0, 0x41, 0xe9, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xfeff,
                            0xfffe, 0xffff, 0x10000, 0x10ffff, 0x110000, 0xfffffffe])
            n = c.to_bytes(4, "little")[:width] if width == 2 else c.to_bytes(4, "little")
            out += list(n if rng.random() < 0.5 else n[::-1])
    return out


WIDE_NAMES = {2: "utf-16", 4: "utf-32"}
WIDE_DEC = {(2, 0): "utf_16_decode", (2, -1): "utf_16_le_decode", (2, 1): "utf_16_be_decode",
            (4, 0): "utf_32_decode", (4, -1): "utf_32_le_decode", (4, 1): "utf_32_be_decode"}


@gen("codec", 5)
def gen_codec_wide_decode(rng):
    width = rng.choice([2, 4])
    return {"mod": "unicodeobj", "fn": "codec_wide_decode", "width": width, "bo": rng.choice([-1, 0, 1]),
            "b": wide_bytes(rng, width), "errors": rng.choice(ALL_HANDLERS),
            "final": rng.random() < 0.7}


@gen("codec", 4)
def gen_codec_wide_encode(rng):
    s = [rng.choice(ENC_ALPH) for _ in range(rng.randint(0, 5))]
    return {"mod": "unicodeobj", "fn": "codec_wide_encode", "width": rng.choice([2, 4]),
            "bo": rng.choice([-1, 0, 1]), "s": s, "errors": rng.choice(ALL_HANDLERS)}


@run("codec_wide_decode")
def run_codec_wide_decode(c):
    import codecs
    f = getattr(codecs, WIDE_DEC[c["width"], c["bo"]])
    s, n = f(bytes(c["b"]), c["errors"], c["final"])
    return [cps_of(s), n]


@run("codec_wide_encode")
def run_codec_wide_encode(c):
    suffix = {-1: "-le", 0: "", 1: "-be"}[c["bo"]]
    return list(s_of(c["s"]).encode(WIDE_NAMES[c["width"]] + suffix, c["errors"]))


NAME_LOOKUPS = ["LATIN SMALL LETTER A", "latin small letter a", "SNOWMAN", "BULLET", "NOPE", "",
                "GRINNING FACE", "CJK UNIFIED IDEOGRAPH-4E00", "LF", "HANGUL SYLLABLE GA", "}"]
UCS1_ALPH = [0, 65, 92, 127, 128, 233, 255, 256, 0x2603, 0xd800, 0xdc80, 0xdcff, 0xdd00, 0x1f600,
             0x10ffff]
ESC_BYTES = [65, 92, 92, 92, 39, 34, 98, 102, 116, 110, 114, 118, 97, 10, 48, 52, 55, 56, 120, 117,
             85, 78, 123, 125, 53, 97, 70, 0x80, 0xff, 0]


def esc_bytes(rng):
    r = rng.random()
    if r < 0.4:
        return [rng.choice(ESC_BYTES) for _ in range(rng.randint(0, 10))]
    pieces = [b"\\x41", b"\\u0041", b"\\U00000041", b"\\U0010ffff", b"\\U00110000", b"\\xZ", b"\\u12",
              b"\\U1", b"\\777", b"\\101", b"\\8", b"\\q", b"\\\n", b"\\", b"a", b"\\N", b"\\N{",
              b"\\N{}", b"\\Nx", b"\xff", b"\\\\", b"\\ud800"]
    pieces += [b"\\N{" + n.encode() + b"}" for n in NAME_LOOKUPS]
    return list(b"".join(rng.choice(pieces) for _ in range(rng.randint(0, 4))))


def name_table(b):
    """The names in the case's bytes that CPython's \\N accepts."""
    out = []
    i = 0
    data = bytes(b)
    while True:
        i = data.find(b"\\N{", i)
        if i < 0:
            return out
        j = data.find(b"}", i)
        if j < 0:
            return out
        name = data[i + 3:j]
        try:
            ch = (b"\\N{" + name + b"}").decode("unicode_escape")
            if len(ch) == 1 and name:
                out.append([list(name), ord(ch)])
        except UnicodeDecodeError:
            pass
        i += 3


def char_names(s):
    out = []
    for c in sorted(set(s)):
        n = unicodedata.name(chr(c), None)
        if n:
            out.append([cps_of(n), c])
    return out


@gen("codec", 3)
def gen_codec_ucs1(rng):
    s = [rng.choice(UCS1_ALPH) for _ in range(rng.randint(0, 6))]
    return {"mod": "unicodeobj", "fn": "codec_ucs1_encode", "s": s, "limit": rng.choice([128, 256]),
            "errors": rng.choice(ALL_HANDLERS), "names": char_names(s)}


@gen("codec", 3)
def gen_codec_ascii(rng):
    b = [rng.choice([0, 65, 127, 128, 200, 255]) for _ in range(rng.randint(0, 12))]
    return {"mod": "unicodeobj", "fn": rng.choice(["codec_ascii_decode", "codec_latin1_decode"]), "b": b,
            "errors": rng.choice(ALL_HANDLERS)}


@gen("codec", 4)
def gen_codec_ue(rng):
    b = esc_bytes(rng)
    fn = rng.choice(["codec_ue_decode", "codec_raw_decode"])
    c = {"mod": "unicodeobj", "fn": fn, "b": b, "errors": rng.choice(ALL_HANDLERS),
         "final": rng.random() < 0.7}
    if fn == "codec_ue_decode":
        c["names"] = name_table(b)
    return c


@gen("codec", 2)
def gen_codec_esc_encode(rng):
    s = [rng.choice(UCS1_ALPH + [9, 10, 13, 31, 32, 126]) for _ in range(rng.randint(0, 6))]
    return {"mod": "unicodeobj", "fn": rng.choice(["codec_ue_encode", "codec_raw_encode",
                                                   "codec_utf7_encode"]), "s": s}


U7_PIECES = [b"+", b"-", b"+-", b"a", b" ", b"~", b"\\", b"\xff", b"!", b"\x00", b"+AGE-", b"+AGE", b"+2AA",
             b"+2AA-", b"+2ADcAA-", b"+3AA-", b"+2AAA", b"+A", b"+AA", b"+AAA", b"+AAB", b"+//8-", b"+AGE.",
             b"+2AAAYQ-", b"/", b"+2D3eAA-", b"+AAA+"]


@gen("codec", 4)
def gen_codec_utf7(rng):
    if rng.random() < 0.3:
        s = "".join(chr(rng.choice([65, 43, 45, 32, 0, 126, 233, 0x20ac, 0x1f600, 0xd800, 0xdc00]))
                    for _ in range(rng.randint(0, 5)))
        b = list(s.encode("utf-7"))
    else:
        b = list(b"".join(rng.choice(U7_PIECES) for _ in range(rng.randint(0, 4))))
    return {"mod": "unicodeobj", "fn": "codec_utf7_decode", "b": b, "errors": rng.choice(ALL_HANDLERS),
            "final": rng.random() < 0.7}


@run("codec_ucs1_encode")
def run_codec_ucs1(c):
    return list(s_of(c["s"]).encode("latin-1" if c["limit"] == 256 else "ascii", c["errors"]))


@run("codec_ascii_decode")
def run_codec_ascii(c):
    return cps_of(bytes(c["b"]).decode("ascii", c["errors"]))


@run("codec_latin1_decode")
def run_codec_latin1(c):
    return cps_of(bytes(c["b"]).decode("latin-1", c["errors"]))


@run("codec_ue_decode")
def run_codec_ue_decode(c):
    import codecs
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        s, n = codecs.unicode_escape_decode(bytes(c["b"]), c["errors"], c["final"])
    return [cps_of(s), n]


@run("codec_raw_decode")
def run_codec_raw_decode(c):
    import codecs
    s, n = codecs.raw_unicode_escape_decode(bytes(c["b"]), c["errors"], c["final"])
    return [cps_of(s), n]


# ---- escape failures and keep-back (fn codec_esc_fail, slice "escape") ----
# Every hex form with a bad byte at each digit position, every digit class (3, 9, b, d, B-E
# especially), \U values above U+10FFFF up to 0xffffffff, octal 6, unknown names of many lengths,
# the input cut at every point, final and not, and \N with unicodedata unimportable.

ESC_HEX = b"0123456789abcdefABCDEF"
ESC_HEX_HOT = b"39bdBCDE"
ESC_BAD = list(b"gGzZ/:@`\\ xuU{}N") + [0xff, 0x00, 0x80]
ESC_UNKNOWN = [b"X", b"NOPE", b"SNOWMAN2", b"LATIN SMALL LETTER QQ", b"A" * 41, b"latin small letter a b",
               b"\xff", b"{", b"\\N", b"CJK UNIFIED IDEOGRAPH-110000", b"HANGUL SYLLABLE GAGA"]
ESC_KNOWN = [b"SNOWMAN", b"LATIN SMALL LETTER A", b"latin small letter a", b"BULLET", b"LF",
             b"CJK UNIFIED IDEOGRAPH-4E00", b"HANGUL SYLLABLE GA", b"GRINNING FACE"]


def esc_hex_digit(rng):
    return rng.choice(ESC_HEX_HOT if rng.random() < 0.5 else ESC_HEX)


def esc_piece(rng, codec):
    forms = [(b"x", 2), (b"u", 4), (b"U", 8)] if codec == "unicode_escape" else [(b"u", 4), (b"U", 8)]
    r = rng.random()
    if r < 0.5:
        e, n = rng.choice(forms)
        digits = [esc_hex_digit(rng) for _ in range(n)]
        if e == b"U" and rng.random() < 0.5:
            v = rng.choice([0x10ffff, 0x110000, 0x7fffffff, 0xffffffff, 0x10fffe, 0x1f600, 0x80000000,
                            rng.randrange(0x110000, 1 << 32), rng.randrange(0, 0x110000)])
            digits = list((("%08x" if rng.random() < 0.5 else "%08X") % v).encode())
        if rng.random() < 0.45:
            digits[rng.randrange(n)] = rng.choice(ESC_BAD)
        return b"\\" + e + bytes(digits)
    if codec == "raw_unicode_escape":
        return rng.choice([b"a", b"\\", b"\\\\", b"\\x", b"\xff", b"\\q", b"\\u0041", b"\\u12g", b"\\U7fffffff"])
    if r < 0.62:
        return rng.choice([b"\\6", b"\\66", b"\\666", b"\\8", b"\\7", b"\\0", b"\\377", b"\\400", b"\\1234"])
    if r < 0.88:
        k = rng.random()
        if k < 0.3:
            return rng.choice([b"\\N", b"\\N{", b"\\Nx", b"\\N{}", b"\\N}", b"\\N{abc"])
        name = rng.choice(ESC_UNKNOWN if k < 0.7 else ESC_KNOWN)
        return b"\\N{" + name + b"}"
    return rng.choice([b"\\x4g", b"\\U7fffffff", b"a", b"\\", b"\\\n", b"\\q", b"\xff", b"\\\\", b"\\x41"])


@gen("escape", 6)
def gen_esc_fail(rng):
    codec = rng.choice(["unicode_escape", "raw_unicode_escape"])
    b = b"".join(esc_piece(rng, codec) for _ in range(rng.randint(1, 3)))
    if rng.random() < 0.5:
        b = b[:rng.randint(0, len(b))]  # every truncation point
    c = {"mod": "unicodeobj", "fn": "codec_esc_fail", "codec": codec, "b": list(b),
         "handler": rng.choice(DEC_HANDLERS), "final": rng.random() < 0.5, "capi": True}
    if codec == "unicode_escape":
        c["names"] = name_table(b)
        if rng.random() < 0.1:
            c["capi"] = False
    return c


NOCAPI_SCRIPT = r"""
import codecs, json, sys, warnings
sys.modules["unicodedata"] = None
b, errors, final = json.loads(sys.stdin.read())
warnings.simplefilter("ignore")
try:
    s, n = codecs.unicode_escape_decode(bytes(b), errors, final)
    print(json.dumps({"ok": [[ord(ch) for ch in s], n]}))
except Exception as e:
    print(json.dumps({"exc": type(e).__name__, "msg": str(e)}))
"""


def esc_nocapi(b, errors, final):
    """unicode_escape in a fresh interpreter where `import unicodedata` fails."""
    import json
    import subprocess
    out = subprocess.run([sys.executable, "-I", "-c", NOCAPI_SCRIPT],
                         input=json.dumps([list(b), errors, final]), capture_output=True, text=True,
                         check=True).stdout
    r = json.loads(out)
    if "exc" in r:
        raise type(r["exc"], (Exception,), {})(r["msg"])
    return r["ok"]


@run("codec_esc_fail")
def run_codec_esc_fail(c):
    import codecs
    import warnings
    b, errors, final = bytes(c["b"]), c["handler"], c["final"]
    if c["codec"] == "raw_unicode_escape":
        s, n = codecs.raw_unicode_escape_decode(b, errors, final)
        return [cps_of(s), n]
    if not c["capi"]:
        return esc_nocapi(b, errors, final)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        s, n = codecs.unicode_escape_decode(b, errors, final)
    return [cps_of(s), n]


@run("codec_ue_encode")
def run_codec_ue_encode(c):
    return list(s_of(c["s"]).encode("unicode_escape"))


@run("codec_raw_encode")
def run_codec_raw_encode(c):
    return list(s_of(c["s"]).encode("raw_unicode_escape"))


@run("codec_utf7_decode")
def run_codec_utf7_decode(c):
    import codecs
    s, n = codecs.utf_7_decode(bytes(c["b"]), c["errors"], c["final"])
    return [cps_of(s), n]


@run("codec_utf7_encode")
def run_codec_utf7_encode(c):
    return list(s_of(c["s"]).encode("utf-7"))


CM_CHARS = [0, 65, 97, 63, 38, 35, 59, 48, 49, 233, 255, 256, 0x20ac, 0xfffe, 0xffff, 0x10000]


def cm_table(rng):
    r = rng.random()
    if r < 0.3:
        n = rng.choice([1, 2, 5, 70, 255, 256, 257])
        return [rng.choice(CM_CHARS) for _ in range(n)]
    base = list(range(256))
    if r < 0.6:
        for _ in range(rng.randint(0, 5)):
            base[rng.randrange(256)] = rng.choice(CM_CHARS)
    elif r < 0.8:
        for _ in range(rng.randint(0, 5)):
            base[rng.randrange(256)] = 0xfffe
    return base


def cm_dec_item(rng):
    r = rng.random()
    if r < 0.5:
        return {"t": "int", "v": rng.choice([65, 233, 0xfffe, 0x20ac, 0x10ffff, 0x110000, -1, 2 ** 70])}
    if r < 0.8:
        return {"t": "str", "s": rng.choice([[], [65], [0xfffe], [0x20ac], [65, 66], [0x1f600]])}
    if rng.random() < 0.4:
        return lk_item(rng)
    return {"t": rng.choice(["none", "none", "wrong", "raise"])}


def cm_enc_item(rng):
    r = rng.random()
    if r < 0.6:
        return {"t": "int", "v": rng.choice([0, 63, 65, 255, 256, -1, 2 ** 70])}
    if r < 0.85:
        return {"t": "bytes", "s": rng.choice([[], [65], [65, 66]])}
    if rng.random() < 0.3:
        return lk_item(rng)
    t = rng.choice(["none", "wrong", "raise"])
    if t == "wrong" and rng.random() < 0.4:
        return {"t": "wrong", "n": rng.choice(REG_OBJ_NAMES)}
    return {"t": t}


@gen("codec", 3)
def gen_codec_charmap_decode(rng):
    b = [rng.choice([0, 1, 2, 65, 97, 200, 255]) for _ in range(rng.randint(0, 6))]
    if rng.random() < 0.5:
        m = {"k": "str", "table": cm_table(rng)}
    else:
        m = {"k": "map", "table": [[k, cm_dec_item(rng)] for k in sorted(set(b)) if rng.random() < 0.8]}
    return {"mod": "unicodeobj", "fn": "codec_charmap_decode", "b": b, "map": m,
            "errors": rng.choice(ALL_HANDLERS)}


@gen("codec", 3)
def gen_codec_charmap_encode(rng):
    s = [rng.choice(CM_CHARS + [0xdc80, 0xd800]) for _ in range(rng.randint(0, 5))]
    if rng.random() < 0.5:
        m = {"k": "build", "table": cm_table(rng)}
    else:
        keys = set(s) | {63, 38, 35, 59, 48, 49}
        m = {"k": "map", "table": [[k, cm_enc_item(rng)] for k in sorted(keys) if rng.random() < 0.7]}
    return {"mod": "unicodeobj", "fn": "codec_charmap_encode", "s": s, "map": m,
            "errors": rng.choice(ALL_HANDLERS), "names": char_names(s)}


@gen("codec", 1)
def gen_codec_charmap_build(rng):
    return {"mod": "unicodeobj", "fn": "codec_charmap_build", "table": cm_table(rng)}


class PfLookupSub(LookupError):
    pass


class PfMultiLookup(ValueError, LookupError):
    pass


class PfValSub(ValueError):
    pass


# What a mapping's __getitem__ raises, all with "boom": charmapencode_lookup, charmap_decode_mapping
# and charmaptranslate_lookup clear a LookupError or any subclass (PyErr_ExceptionMatches) and let
# anything else through (unicodeobject.c:8720-8726, :8404-8410, :9196-9203). The model: excOfKind.
LK_EXC = {"key": KeyError, "index": IndexError, "lookup": LookupError, "sublookup": PfLookupSub,
          "multi": PfMultiLookup, "value": ValueError, "subvalue": PfValSub, "runtime": RuntimeError}
LK_KINDS = list(LK_EXC)


def lk_item(rng):
    return {"t": "exc", "e": rng.choice(LK_KINDS)}


class CmMapping:
    def __init__(self, items, conv):
        self.d = {k: conv(v) for k, v in items}

    def __getitem__(self, k):
        v = self.d[k]
        if v is RAISE:
            raise ValueError("boom")
        if isinstance(v, tuple):
            raise LK_EXC[v[1]]("boom")
        return v


def cm_dec_conv(v):
    if v["t"] == "exc":
        return ("exc", v["e"])
    return {"none": None, "int": v.get("v"), "str": s_of(v.get("s", [])), "raise": RAISE, "wrong": 1.5}[v["t"]]


def cm_enc_conv(v):
    if v["t"] == "exc":
        return ("exc", v["e"])
    if v["t"] == "wrong" and "n" in v:
        return REG_OBJ_CLS[v["n"]]()   # "not %.400s" of its tp_name
    return {"none": None, "int": v.get("v"), "bytes": bytes(v.get("s", [])), "raise": RAISE,
            "wrong": 1.5}[v["t"]]


@run("codec_charmap_decode")
def run_codec_charmap_decode(c):
    import codecs
    m = c["map"]
    table = s_of(m["table"]) if m["k"] == "str" else CmMapping(m["table"], cm_dec_conv)
    return cps_of(codecs.charmap_decode(bytes(c["b"]), c["errors"], table)[0])


@run("codec_charmap_encode")
def run_codec_charmap_encode(c):
    import codecs
    m = c["map"]
    table = (codecs.charmap_build(s_of(m["table"])) if m["k"] == "build"
             else CmMapping(m["table"], cm_enc_conv))
    return list(codecs.charmap_encode(s_of(c["s"]), c["errors"], table)[0])


@run("codec_charmap_build")
def run_codec_charmap_build(c):
    import codecs
    arg = c.get("arg", "str")
    if arg == "other":
        f = ctypes.pythonapi.PyUnicode_BuildEncodingMap
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object]
        obj = {"int": 5, "bytes": bytes(c["table"][:3]) if all(x < 256 for x in c["table"][:3]) else b"x",
               "none": None, "list": c["table"]}[c["obj"]]
        f(obj)
        raise AssertionError("PyUnicode_BuildEncodingMap accepted a non-str")
    table = s_of(c["table"])
    if arg == "sub":
        table = CmtrStr(table)
    m = codecs.charmap_build(table)
    return [[k, v] for k, v in m.items()] if isinstance(m, dict) else m.size()


SHORTCUT_NAMES = ["utf8", "utf_8", "utf-8", "UTF8", "UTF-8", "utf16", "utf-16", "UTF_16", "utf32", "utf-32",
                  "ascii", "ASCII", "us-ascii", "US_ASCII", "latin1", "latin-1", "LATIN_1", "iso-8859-1",
                  "ISO8859-1", "iso_8859_1", "utf$8", "-utf8", "utf  8", "us ascii", "iso8859 1"]


@gen("codec", 2)
def gen_codec_dispatch(rng):
    b = [rng.choice([0, 65, 0xc3, 0xa9, 0xff, 0xfe]) for _ in range(rng.randint(1, 4))]
    return {"mod": "unicodeobj", "fn": "codec_dispatch", "name": cps_of(rng.choice(SHORTCUT_NAMES)), "b": b}


@run("codec_dispatch")
def run_codec_dispatch(c):
    return cps_of(bytes(c["b"]).decode(s_of(c["name"])))


@run("codec_utf8_decode")
def run_codec_decode(c):
    return cps_of(bytes(c["b"]).decode("utf-8", c["errors"]))


@run("codec_utf8_stateful")
def run_codec_stateful(c):
    import codecs
    s, n = codecs.utf_8_decode(bytes(c["b"]), c["errors"], False)
    return [cps_of(s), n]


@run("codec_utf8_encode")
def run_codec_encode(c):
    return list(s_of(c["s"]).encode("utf-8", c["errors"]))

# ==== end codec slice ====


# ==== format slice (fn names fmt_*) ====

SPEC_CHARS = "<>=^ +-z#0123456789,_.bcdeEfFgGnosxX%$a*\x00\xe9٣€\U0001f600"
INT_TYPES = "bcdoxXn"
FMT_INTS = [0, 1, -1, 2, 9, 10, 99, 100, 255, 256, 999, 1000, 1234567, -1234567, 65, 0x10ffff,
            0x110000, 2 ** 31, 2 ** 63 - 1, 2 ** 63, -2 ** 63, 2 ** 64, 10 ** 20, -10 ** 20,
            10 ** 4299, 10 ** 4300 - 1, 10 ** 4300, -10 ** 4300, 16 ** 40]


# DOUBLE_TO_STRING_PRECISION_MAX, pystrtod.c:411: PyOS_double_to_string refuses a larger precision
# (3.15, pystrtod.c:1246-1251) before formatting anything.
DTS_MAX = 2 ** 31 - 1 - 1024
DTS_PRECS = ["." + str(DTS_MAX), "." + str(DTS_MAX + 1), "." + str(DTS_MAX + 2), "." + str(2 ** 31 - 2),
             "." + str(DTS_MAX + 1) + "_", "." + str(DTS_MAX) + ",", "." + str(2 ** 63 - 1), "." + str(2 ** 63)]


def fmt_spec(rng):
    r = rng.random()
    if r < 0.25:
        return "".join(rng.choice(SPEC_CHARS) for _ in range(rng.randint(0, 6)))
    fill = rng.choice(["", "", "*", "0", " ", "\xe9", "\U0001f600", "<", "\x00"])
    align = rng.choice(["", "", "<", ">", "=", "^"]) if fill == "" else rng.choice("<>=^")
    sign = rng.choice(["", "", "+", "-", " "])
    z = rng.choice(["", "", "", "z"])
    alt = rng.choice(["", "", "#"])
    zero = rng.choice(["", "", "0"])
    width = rng.choice(["", "", "1", "5", "12", "30", chr(0x663), "007", str(2 ** 63), "9" * 30])
    group = rng.choice(["", "", "", ",", "_", ",_", "_,"])
    prec = rng.choice(["", "", "", ".", ".3", ".0", ".,", "._", ".3,", ".3_", "._,", ".,_",
                       "." + str(2 ** 31), "." + "9" * 30] + ([rng.choice(DTS_PRECS)] if rng.random() < 0.3 else []))
    typ = rng.choice(["", "", "d", "b", "o", "x", "X", "n", "c", "s", "e", "f", "g", "%", "\x00",
                      "q", "\xe9", "€", "dd"])
    return fill + align + sign + z + alt + zero + width + group + prec + typ


@gen("format", 10)
def gen_fmt_int(rng):
    spec = fmt_spec(rng)
    v = rng.choice(FMT_INTS) if rng.random() < 0.7 else rng.randint(-10 ** 6, 10 ** 6)
    name = "int"
    if rng.random() < 0.08:
        v, name = rng.choice([0, 1]), "bool"
    return {"mod": "unicodeobj", "fn": "fmt_int", "v": hex_of(v), "name": name, "spec": cps_of(spec)}


@gen("format", 6)
def gen_fmt_str(rng):
    return {"mod": "unicodeobj", "fn": "fmt_str", "s": cps_of(rng.choice(
        ["", "a", "abc", "hello world", "\xe9t\xe9", "€", "\U0001f600x"])), "spec": cps_of(fmt_spec(rng))}


FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, 0.1, 0.125, 9.5, 9.995, 99.5, 100.0, 1234.5, 1234.5678,
          -1234.5678, 1234567.125, 0.0001, 0.00001, 1e15, 1e16, 1e17, 1e21, 1e22, 1e23, 1e100, -1e100,
          1.7976931348623157e308, 5e-324, 2.2250738585072014e-308, float("inf"), float("-inf"),
          float("nan"), -float("nan"), 1 / 3, 2 / 3, 123456789012345678.0, -0.0001, 0.999, 0.9999999]


def float_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def float_of(s):
    return struct.unpack("<d", struct.pack("<Q", int(s, 16)))[0]


def rand_float(rng):
    r = rng.random()
    if r < 0.55:
        return rng.choice(FLOATS)
    if r < 0.75:
        return rng.randint(-10 ** 9, 10 ** 9) / rng.choice([1, 2, 4, 8, 10, 100, 1000])
    if r < 0.9:
        return struct.unpack("<d", struct.pack("<Q", rng.getrandbits(64)))[0]
    return rng.choice([-1, 1]) * rng.random() * 10.0 ** rng.randint(-30, 30)


def float_spec(rng):
    if rng.random() < 0.15:
        return fmt_spec(rng)
    fill = rng.choice(["", "", "", "*", "0", " ", "\xe9", "\U0001f600", "<", "\x00"])
    align = rng.choice(["", "", "<", ">", "=", "^"]) if fill == "" else rng.choice("<>=^")
    sign = rng.choice(["", "", "+", "-", " "])
    z = rng.choice(["", "", "", "z"])
    alt = rng.choice(["", "", "", "#"])
    zero = rng.choice(["", "", "", "0"])
    width = rng.choice(["", "", "", "1", "5", "8", "12", "20", "30", "40", chr(0x663), "007"])
    group = rng.choice(["", "", "", ",", "_", ",_", "_,"])
    prec = rng.choice(["", "", ".", ".0", ".1", ".2", ".3", ".6", ".10", ".17", ".20", ".50", ".350", ".1100",
                       ".,", "._", ".3,", ".3_", ".7,", ".10_", ".20_", "._,", ".,_", "." + str(2 ** 31),
                       "." + str(2 ** 31 - 1), "." + "9" * 30] + DTS_PRECS)
    typ = rng.choice(["", "", "e", "E", "f", "F", "g", "G", "n", "%", "\x00", "r", "q", "d"])
    return fill + align + sign + z + alt + zero + width + group + prec + typ


@gen("format", 7)
def gen_fmt_float(rng):
    return {"mod": "unicodeobj", "fn": "fmt_float", "x": format(float_bits(rand_float(rng)), "x"),
            "spec": cps_of(float_spec(rng) if rng.random() < 0.98 else "")}


@gen("format", 5)
def gen_fmt_complex(rng):
    return {"mod": "unicodeobj", "fn": "fmt_complex", "re": format(float_bits(rand_float(rng)), "x"),
            "im": format(float_bits(rand_float(rng)), "x"),
            "spec": cps_of(float_spec(rng) if rng.random() < 0.97 else "")}


def hex_of(v):
    return ("-" if v < 0 else "") + format(abs(v), "x")


PCT_TYPES = "sradiuoxXceEfFgGeEfFgG"
# A `*` takes its width from these, and the model builds a list of that length, so they stay small
# apart from values that fail the conversion.
PCT_OBJS = [0, 1, -1, 7, 255, -255, 65, 2 ** 63, -2 ** 63, 10 ** 30, 10 ** 4300,
            2 ** 1024 - 2 ** 970, 2 ** 1024 - 2 ** 970 - 1, 2 ** 53 + 1,
            True, False, None, "", "a", "abc", chr(0xe9), chr(0x20ac), chr(0x1f600), "it's",
            0.0, -0.0, 1.5, -1.5, 0.1, 3.7, -3.7, 1e22, 1e300, -1e300, 5e-324, float("inf"),
            float("-inf"), float("nan"), 1234.5678, 2.5, 0.0001, 1e16, -2.5]


def pct_enc(o):
    if o is None:
        return {"t": "none"}
    if isinstance(o, dict):
        return {"t": "dict", "items": [[cps_of(k), pct_enc(v)] for k, v in o.items()]}
    if isinstance(o, bool):
        return {"t": "bool", "v": o}
    if isinstance(o, int):
        return {"t": "int", "v": hex_of(o)}
    if isinstance(o, float):
        return {"t": "float", "v": format(float_bits(o), "x")}
    return {"t": "str", "s": cps_of(o)}


def pct_dec(j):
    t = j["t"]
    if t == "none":
        return None
    if t == "dict":
        return {s_of(k): pct_dec(v) for k, v in j["items"]}
    if t == "bool":
        return j["v"]
    if t == "int":
        s = j["v"]
        return -int(s[1:], 16) if s.startswith("-") else int(s, 16)
    if t == "float":
        return float_of(j["v"])
    return s_of(j["s"])


def pct_directive(rng):
    flags = "".join(rng.choice("-+ #0") for _ in range(rng.choice([0, 0, 1, 2])))
    width = rng.choice(["", "", "1", "7", "20", "*", "0"])
    prec = rng.choice(["", "", ".", ".0", ".3", ".12", ".*"])
    mod = rng.choice(["", "", "", "h", "l", "L"])
    typ = rng.choice(PCT_TYPES) if rng.random() < 0.9 else rng.choice(["%", "q", chr(0xe9), "", chr(0x1f600)])
    return "%" + flags + width + prec + mod + typ


@gen("format", 8)
@gen("percent", 6)
def gen_fmt_percent(rng):
    if rng.random() < 0.85:
        fmt = rng.choice(["", "x"]) + "".join(pct_directive(rng) + rng.choice(["", " ", "%%"])
                                              for _ in range(rng.randint(1, 2)))
        count = fmt.count("%") - 2 * fmt.count("%%") + fmt.count("*")
        count = max(0, count + rng.choice([0, 0, 0, 0, 1, -1]))
        items = [rng.choice(PCT_OBJS) if rng.random() < 0.8 else rng.choice([3, -3, 12, 40])
                 for _ in range(count)]
        if rng.random() < 0.15 and len(items) == 1:
            args = {"k": "single", "item": pct_enc(items[0])}
        else:
            args = {"k": "tuple", "items": [pct_enc(o) for o in items]}
    else:
        key = rng.choice(["a", "b", "x(y)z", ""])
        fmt = ("%(" + key + rng.choice([")", ")", ")", ""]) + rng.choice(["s", "d", "5r", "x", "c"])
               + rng.choice(["", "%%", " %(a)s"]))
        args = {"k": "dict", "items": [[cps_of(k), pct_enc(rng.choice(PCT_OBJS))]
                                       for k in rng.sample(["a", "b", "x(y)z", ""], rng.randint(0, 3))]}
    return {"mod": "unicodeobj", "fn": "fmt_percent", "fmt": cps_of(fmt), "args": args}


PCT_CONV_315 = ["'", '"', "$", "!", "q", "Q", "z", "\xe9", "\u20ac", "\x00", "\x7f", "\x80", "\n", "\u0378",
                "\U0001f600", "\U0001fffe", "\ud800", "%", "*", "-", "(", ")", "5", " "]
PCT_BIG_315 = [2 ** 31 - 1, 2 ** 31, -2 ** 31, -2 ** 31 - 1, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 + 1, -2 ** 63 - 1,
               2 ** 64, -1, 0, 1, 5, 7]


@gen("format", 3)
@gen("percent", 3)
def gen_fmt_percent_315(rng):
    """The branches 3.15 added: positions, argument numbers, and keys mixed with no keys."""
    obj = lambda: pct_enc(rng.choice(PCT_OBJS))
    r = rng.randint(0, 8)
    pre = rng.choice(["", "abc", "%d", "%%", "\u20ac"])
    if r == 0:      # a key, then what may not follow one, or the other way round
        fmt = rng.choice(["%(a)s %d", "%(a)s %s", "%d %(a)s", "%s%(a)s", "%(a)*d", "%(a).*d", "%(a)-*d", "%(a)s %*d",
                          "%(a)s%(b)s", "%(a)5.2d", "%(a)", "%(a", "%(", "%(a)%", "%(a))s", "%((a)s", "%(a)d%%"])
        args = {"k": "dict", "items": [[cps_of(k), obj()] for k in rng.sample(["a", "b", "(a)"], rng.randint(0, 3))]}
    elif r == 1:    # a key without a mapping
        fmt = rng.choice(["%(a)s", "x%(a)d", "%d%(a)s"])
        args = rng.choice([{"k": "single", "item": obj()}, {"k": "tuple", "items": [obj()]}, {"k": "tuple", "items": []}])
    elif r == 2:    # a mapping as the one argument
        fmt = rng.choice(["%s", "%r", "%a", "%d", "%x", "%f", "%c", "%5s", "%s %s", "", "x", "%*d", "%.*f", "%%", "%q"])
        args = {"k": "dict", "items": [[cps_of(k), obj()] for k in rng.sample(["a", "b"], rng.randint(0, 2))]}
    elif r == 3:    # `*` with one argument that is not a tuple
        fmt = rng.choice(["%*d", "%.*d", "%-*s", "%*.*f", "%*"])
        args = {"k": "single", "item": obj()}
    elif r == 4:    # bad conversions
        fmt = pre + "%" + rng.choice(["", "-", "5", ".2", "l", "#0"]) + rng.choice(PCT_CONV_315)
        items = [rng.choice(PCT_OBJS) for _ in range(rng.randint(0, 2))]
        args = {"k": "tuple", "items": [pct_enc(o) for o in items]}
    elif r == 5:    # the end of the format
        fmt = pre + rng.choice(["%", "%5", "%.", "%.3", "%-", "%l", "%h", "%L", "%5.", "%*", "%.*", "%5l", "%#0"])
        args = {"k": "tuple", "items": [pct_enc(rng.choice([1, 2.5, "s", None])) for _ in range(rng.randint(0, 2))]}
    elif r == 6:    # sizes
        if rng.random() < 0.5:
            fmt = rng.choice(["%99999999999999999999d", "%9223372036854775807d", "%9223372036854775808d",
                              "%.99999999999d", "%.2147483648d", "%.2147483647d", "x%99999999999999999999d"])
            args = {"k": "tuple", "items": [pct_enc(7)]}
        else:   # around PyOS_double_to_string's bound, literal or from `*`
            p = rng.choice([DTS_MAX, DTS_MAX + 1, DTS_MAX + 2, 2 ** 31 - 2, 2 ** 31 - 1, 2 ** 31])
            conv = rng.choice("eEfFgG")
            x = rng.choice([7, 0.0, -0.0, 1.5, 0.1, -2.5, 1e300, 5e-324, float("inf"), float("nan")])
            if rng.random() < 0.5:
                fmt = rng.choice(["", "x"]) + "%" + rng.choice(["", "-", "+", "#", "10"]) + "." + str(p) + conv
                args = {"k": "tuple", "items": [pct_enc(x)]}
            else:
                fmt = rng.choice(["", "x"]) + "%" + rng.choice(["", "-", "+", "#", "10"]) + ".*" + conv
                args = {"k": "tuple", "items": [pct_enc(p), pct_enc(x)]}
    elif r == 7:    # the sizes of `*`, and a value for each
        fmt = pre + rng.choice(["%*d", "%*s", "%.*d", "%.*s", "%*.*d", "%-*d", "%0*d"])
        vals = [rng.choice(PCT_BIG_315), rng.choice([0, 1, 5, 7, -1] + PCT_BIG_315), 3, "s"]
        keep = rng.randint(1, 4)
        args = {"k": "tuple", "items": ([pct_enc(3)] if pre == "%d" else []) + [pct_enc(v) for v in vals[:keep]]}
    else:           # the argument number
        fmt = pre + rng.choice(["%d", "%x", "%f", "%c", "%*d", "%s %d", "%s %s %x", "%s"])
        args = {"k": "tuple", "items": [obj() for _ in range(rng.randint(0, 4))]}
    return {"mod": "unicodeobj", "fn": "fmt_percent", "fmt": cps_of(fmt), "args": args}


@run("fmt_percent")
def run_fmt_percent(c):
    a = c["args"]
    if a["k"] == "tuple":
        args = tuple(pct_dec(o) for o in a["items"])
    elif a["k"] == "dict":
        args = {s_of(k): pct_dec(v) for k, v in a["items"]}
    else:
        args = pct_dec(a["item"])
    return cps_of(s_of(c["fmt"]) % args)


# A dict as the whole args, given as one object ({"k": "single"} with a dict item, which the handler
# reads as a dict), as {"k": "dict"}, as an item of a tuple and as a value of a dict: PyMapping_Check
# holds for every dict, used with keys or not (unicode_format.c:1062), so '' % {} is ''.
PCT_DICT_FMTS = ["", "x", "%%", "%s", "%r", "%a", "%5s", "%-8r", "%d", "%x", "%c", "%f", "%s %s", "%*d",
                 "%(a)s", "%(b)r", "%(a)s %(b)s", "%(a)d", "x%(a)sy", "%(a)s%%", "%(", "%(a)s %s", "%s%(a)s"]
PCT_DICT_VALS = [0, 1, -7, 2.5, "", "v", "é", None, True, 10 ** 4300, 1e300]


def pct_dict(rng, depth=0):
    d = {}
    for k in rng.sample(["a", "b", "", "(a)"], rng.randint(0, 3)):
        d[k] = pct_dict(rng, depth + 1) if depth == 0 and rng.random() < 0.15 else rng.choice(PCT_DICT_VALS)
    return d


@gen("format", 3)
@gen("percent", 4)
def gen_fmt_percent_dict(rng):
    fmt = rng.choice(["", "ab"]) + rng.choice(PCT_DICT_FMTS) + rng.choice(["", " ", "%%"])
    r = rng.random()
    if r < 0.4:
        args = {"k": "single", "item": pct_enc(pct_dict(rng))}
    elif r < 0.6:
        args = {"k": "dict", "items": pct_enc(pct_dict(rng))["items"]}
    elif r < 0.85:
        items = [pct_dict(rng) if rng.random() < 0.6 else rng.choice(PCT_DICT_VALS) for _ in range(rng.randint(0, 3))]
        args = {"k": "tuple", "items": [pct_enc(o) for o in items]}
    else:
        args = {"k": "single", "item": pct_enc(rng.choice(PCT_DICT_VALS))}
    return {"mod": "unicodeobj", "fn": "fmt_percent", "fmt": cps_of(fmt), "args": args}


def _pct_once(fmt, args, fn="fmt_percent"):
    ONCE.append(("percent", {"mod": "unicodeobj", "fn": fn, "fmt": cps_of(fmt), "args": args}))


for _f, _d in [("", {}), ("%s", {}), ("%(a)s", {"a": 1}), ("x", {}), ("%(a)s", {}), ("%d", {}),
               ("%(a)s", {"a": {}}), ("%s %s", {}), ("%*d", {})]:
    _pct_once(_f, {"k": "single", "item": pct_enc(_d)})
    _pct_once(_f, {"k": "dict", "items": pct_enc(_d)["items"]})
for _f, _t in [("%s", ({},)), ("%d", ({},)), ("%r", ({"a": 1},)), ("", ())]:
    _pct_once(_f, {"k": "tuple", "items": [pct_enc(o) for o in _t]})
# '' % [], '%s' % [], a dict subclass, and a class with __getitem__ (and keys, unused by %)
_PCT_LIST = {"k": "mapping", "self": {"t": "obj", "name": "list", "base": {"k": "object"},
                                      "repr": {"ret": {"t": "str", "s": cps_of("[1, 2]")}}},
             "items": [], "missing": {"exc": "TypeError", "msg": "list indices must be integers or slices, not str"},
             "py": "list"}
for _f in ["", "%s", "%(a)s"]:
    _pct_once(_f, _PCT_LIST, "fmt_percent_obj")
    _pct_once(_f, {"k": "mapping", "py": "dictsub", "items": [[cps_of("a"), {"ok": pct_enc(2)}]], "missing": None,
                   "self": {"t": "obj", "name": "D", "base": {"k": "object"},
                            "repr": {"ret": {"t": "str", "s": cps_of("{'a': 2}")}}}}, "fmt_percent_obj")
    _pct_once(_f, {"k": "mapping", "py": "cls", "items": [[cps_of("a"), {"ok": pct_enc("Ma")}]], "missing": None,
                   "self": {"t": "obj", "name": "M", "base": {"k": "object"},
                            "repr": {"ret": {"t": "str", "s": cps_of("<M>")}}}}, "fmt_percent_obj")


# `%` with objects of classes: __str__, __repr__, __index__, __int__ and __float__ that raise or
# return the wrong type, int/float/str subclasses, and args with __getitem__ (fn fmt_percent_obj).
# Classes are made by type() at run time, so they live in __main__ and %T prints their bare name.
class ISub(int):
    pass


PO_EXCS = [("TypeError", "t-msg"), ("ValueError", "v-msg"), ("LookupError", "l-msg"),
           ("OverflowError", "o-msg"), ("KeyError", "k")]
PO_OTHER = {"NoneType": None, "list": [], "bytes": b"", "dict": {}}
PO_INTS = [0, 1, -1, 7, 65, 255, -255, 0x10FFFF, 0x110000, -2 ** 63, 2 ** 63, 2 ** 64, 10 ** 4299,
           10 ** 4300, -10 ** 4300]
PO_STRS = ["", "a", "ab", "\xe9", "€", "\U0001f600", "it's", "-3", "+x", "0x1f"]
PO_NAMES = ["C", "Num", "\xc9t\xe9", "K"]
# %T prints module.qualname (no module for builtins and __main__), uncut; tp_name (%.200s, %.50s)
# is __name__, cut to whole characters within that many UTF-8 bytes.
PO_MODN = [("C", "pf_mod", "C"), ("Num", "__main__", "Outer.Num"), ("K", "pf_mod.sub", "Outer.K"),
           ("K", "builtins", "Outer.K"), ("P" * 250, "__main__", "P" * 250),
           ("P" * 199 + "\u20ac" + "Q", "pf_mod", "P" * 199 + "\u20ac" + "Q"),
           ("P" * 49 + "\U0001f600" + "Q" * 160, "__main__", "P" * 49 + "\U0001f600" + "Q" * 160)]


def po_exc(rng):
    cls, msg = rng.choice(PO_EXCS)
    return {"exc": cls, "msg": repr(msg) if cls == "KeyError" else msg}


def po_ret(rng, want):
    """A method outcome: mostly the right type (`want`), sometimes raising or the wrong type."""
    r = rng.random()
    if r < 0.15:
        return {"raise": po_exc(rng)}
    if r < 0.3:
        t = rng.choice(["str", "int", "intsub", "float", "other"])
    else:
        t = want
    if t == "str":
        return {"ret": {"t": "str", "s": cps_of(rng.choice(PO_STRS))}}
    if t == "int":
        return {"ret": {"t": "int", "v": hex_of(rng.choice(PO_INTS))}}
    if t == "intsub":
        return {"ret": {"t": "intsub", "v": hex_of(rng.choice(PO_INTS)), "n": "ISub"}}
    if t == "float":
        return {"ret": {"t": "float", "v": format(float_bits(rng.choice(PCT_FLOATS_PO)), "x")}}
    return {"ret": {"t": "other", "n": rng.choice(sorted(PO_OTHER))}}


PCT_FLOATS_PO = [0.0, -0.0, 1.5, -2.5, 65.0, 1e300, float("inf"), float("-inf"), float("nan"), 0.1]


def po_obj(rng):
    """A class instance: base, value, and which methods it defines."""
    base = rng.choice(["object", "object", "int", "float", "str"])
    o = {"t": "obj", "name": rng.choice(PO_NAMES)}
    if rng.random() < 0.25:
        o["name"], o["mod"], o["q"] = rng.choice(PO_MODN)
    if base == "int":
        o["base"] = {"k": "int", "v": hex_of(rng.choice(PO_INTS[:10]))}
    elif base == "float":
        o["base"] = {"k": "float", "v": format(float_bits(rng.choice(PCT_FLOATS_PO)), "x")}
    elif base == "str":
        o["base"] = {"k": "str", "s": cps_of(rng.choice(PO_STRS))}
    else:
        o["base"] = {"k": "object"}
    for meth, want, p in [("str", "str", 0.4), ("repr", "str", 0.5), ("index", "int", 0.35),
                          ("int", "int", 0.35), ("float", "float", 0.3)]:
        if rng.random() < p:
            o[meth] = po_ret(rng, want)
    if base == "object" and "repr" not in o:
        o["repr"] = po_ret(rng, "str")    # object.__repr__ prints an address
    if base == "str" and "float" in o and "int" not in o and "index" not in o:
        del o["float"]                    # int(str subclass) parsing is out of the model's scope
    return o


def po_any(rng):
    return po_obj(rng) if rng.random() < 0.65 else \
        pct_enc(rng.choice(PCT_OBJS[:30] + [0x10FFFF, 0x110000, -0x110000, 2 ** 64 + 65]))


def po_mapping(rng):
    keys = ["a", "b", "x(y)", ""]
    kind = rng.choice(["cls", "cls", "list", "bytes", "strsub", "str"])
    if kind == "list":
        return {"k": "mapping", "self": {"t": "obj", "name": "list", "base": {"k": "object"},
                                         "repr": {"ret": {"t": "str", "s": cps_of("[1, 2]")}}},
                "items": [], "missing": {"exc": "TypeError", "msg": "list indices must be integers or slices, not str"},
                "py": "list"}
    if kind == "bytes":
        return {"k": "mapping", "self": {"t": "obj", "name": "bytes", "base": {"k": "object"},
                                         "repr": {"ret": {"t": "str", "s": cps_of("b'ab'")}}},
                "items": [], "missing": {"exc": "TypeError", "msg": "byte indices must be integers or slices, not str"},
                "py": "bytes"}
    if kind in ("strsub", "str"):
        s = rng.choice(PO_STRS)
        self = {"t": "str", "s": cps_of(s)} if kind == "str" else \
            {"t": "obj", "name": "S", "base": {"k": "str", "s": cps_of(s)}}
        return {"k": "mapping", "self": self, "items": [],
                "missing": {"exc": "TypeError", "msg": "string indices must be integers, not 'str'"},
                "py": kind}
    items = []
    for k in rng.sample(keys, rng.randint(0, 3)):
        items.append([cps_of(k), {"raise": po_exc(rng)} if rng.random() < 0.2 else {"ok": po_any(rng)}])
    self = po_obj(rng)
    self["name"] = "Map"
    miss = None if rng.random() < 0.6 else po_exc(rng)
    return {"k": "mapping", "self": self, "items": items, "missing": miss, "py": "cls"}


PO_CONVS = "sradiuoxXcfegsdxc"


def po_directive(rng, key=None):
    flags = "".join(rng.choice("-+ #0") for _ in range(rng.choice([0, 0, 1, 2])))
    width = rng.choice(["", "", "", "3", "8"] + ([] if key else ["*"]))
    prec = rng.choice(["", "", "", ".0", ".2"] + ([] if key else [".*"]))
    typ = rng.choice(PO_CONVS) if rng.random() < 0.93 else rng.choice(["q", "%", "\xe9", ""])
    return "%" + ("(" + key + ")" if key is not None else "") + flags + width + prec + typ


@gen("format", 6)
@gen("percent", 10)
def gen_fmt_percent_obj(rng):
    r = rng.random()
    if r < 0.55:      # a tuple, or one object, of class instances
        fmt = rng.choice(["", "x"]) + "".join(po_directive(rng) + rng.choice(["", " "])
                                              for _ in range(rng.randint(1, 2)))
        count = fmt.count("%") - 2 * fmt.count("%%") + fmt.count("*")
        count = max(0, count + rng.choice([0, 0, 0, 0, 1, -1]))
        items = [po_any(rng) if rng.random() < 0.85 else pct_enc(rng.choice([3, -3, 2 ** 63, -2 ** 63, 12]))
                 for _ in range(count)]
        if len(items) == 1 and rng.random() < 0.3:
            args = {"k": "single", "item": items[0]}
        else:
            args = {"k": "tuple", "items": items}
    elif r < 0.85:    # an args with __getitem__
        args = po_mapping(rng)
        key = rng.choice(["a", "b", "x(y)", "", "zz"])
        fmt = rng.choice([po_directive(rng, key), po_directive(rng, key) + " " + po_directive(rng, "a"),
                          po_directive(rng), "x", "", "%(" + key, po_directive(rng, key) + "%d"])
    else:             # sizes: the writer's limits
        w = rng.choice([2 ** 47, 2 ** 47 + 1, 2 ** 62, sys.maxsize, sys.maxsize + 1, 5])
        fmt = rng.choice(["", "ab"]) + "%" + rng.choice(["", "-", "0", "+"]) + str(w) + rng.choice("sdxcfr")
        args = {"k": "tuple", "items": [po_any(rng) if rng.random() < 0.5 else pct_enc(7)]}
    return {"mod": "unicodeobj", "fn": "fmt_percent_obj", "fmt": cps_of(fmt), "args": args}


def po_exc_dec(e):
    cls = {"TypeError": TypeError, "ValueError": ValueError, "LookupError": LookupError,
           "OverflowError": OverflowError, "KeyError": KeyError}[e["exc"]]
    msg = e["msg"]
    if cls is KeyError:
        msg = eval(msg)  # the model carries str(KeyError(k)), which is repr(k)
    return cls(msg)


def po_ret_dec(r):
    if "raise" in r:
        e = r["raise"]

        def f(self):
            raise po_exc_dec(e)
        return f
    t = r["ret"]
    if t["t"] == "str":
        v = s_of(t["s"])
    elif t["t"] == "int":
        v = pct_dec({"t": "int", "v": t["v"]})
    elif t["t"] == "intsub":
        v = ISub(pct_dec({"t": "int", "v": t["v"]}))
    elif t["t"] == "float":
        v = float_of(t["v"])
    else:
        v = PO_OTHER[t["n"]]
    return lambda self: v


def po_dec(o, getitem=None):
    if o["t"] != "obj":
        return pct_dec(o)
    b = o["base"]
    pybase = {"object": object, "int": int, "float": float, "str": str}[b["k"]]
    ns = {}
    for meth in ["str", "repr", "index", "int", "float"]:
        if o.get(meth) is not None:
            ns["__" + meth + "__"] = po_ret_dec(o[meth])
    if getitem is not None:
        ns["__getitem__"] = getitem
    if "mod" in o:
        ns["__module__"], ns["__qualname__"] = o["mod"], o["q"]
    cls = type(o["name"], (pybase,), ns)
    if b["k"] == "int":
        return cls(pct_dec({"t": "int", "v": b["v"]}))
    if b["k"] == "float":
        return cls(float_of(b["v"]))
    if b["k"] == "str":
        return cls(s_of(b["s"]))
    return cls()


def po_args(a):
    if a["k"] == "tuple":
        return tuple(po_dec(o) for o in a["items"])
    if a["k"] == "single":
        return po_dec(a["item"])
    if a["k"] == "dict":
        return {s_of(k): po_dec(v) for k, v in a["items"]}
    if a["k"] == "tuplesub":
        # __getitem__ is never called: PyTuple_GetItem reads the items
        ns = {"__getitem__": lambda self, i: "overridden"} if a.get("gi") else {}
        return type(a["name"], (tuple,), ns)(po_dec(o) for o in a["items"])
    py = a["py"]
    if py == "dictsub":
        miss = a["missing"]
        ns = {}
        if miss is not None:
            def __missing__(self, k):
                raise po_exc_dec(miss)
            ns["__missing__"] = __missing__
        return type("D", (dict,), ns)({s_of(k): po_dec(v["ok"]) for k, v in a["items"]})
    if py == "list":
        return [1, 2]
    if py == "bytes":
        return b"ab"
    if py == "str":
        return s_of(a["self"]["s"])
    if py == "strsub":
        return po_dec(a["self"])
    table = {s_of(k): v for k, v in a["items"]}
    miss = a["missing"]
    built = {}

    def getitem(self, k):
        if k in table:
            v = table[k]
            if "raise" in v:
                raise po_exc_dec(v["raise"])
            if k not in built:
                built[k] = po_dec(v["ok"])
            return built[k]
        if miss is not None:
            raise po_exc_dec(miss)
        raise KeyError(k)
    return po_dec(a["self"], getitem)


# The parser of unicode_format_arg_parse at its edges (fn fmt_percent_obj): keys with nested and
# unbalanced parentheses, '*' anywhere, the format ending inside a directive or right after '%',
# widths and precisions at Py_ssize_t / INT_MAX, length modifiers; args a tuple subclass (with and
# without __getitem__), a dict subclass (with and without __missing__), a dict, a class with
# __getitem__, a str, one object. No size between 2**20 and 2**47 is ever asked for.
PP_KEYS = ["(a)", "(a)", "(a", "((a))", "(a(b)c)", "(()", "())", "(", "()", "(x)y)", "(€)", "((a)"]
PP_DKEYS = ["a", "(a)", "a(b)c", "", "()", "x", "€", "(a"]
PP_WIDTHS = ["", "", "*", "5", "0", "12", "1", "140737488355328", "9223372036854775807",
             "9223372036854775808", "99999999999999999999", "**"]
PP_PRECS = ["", "", ".", ".*", ".0", ".3", ".2147483647", ".2147483648", ".99999999999", "..", ".*.*"]
PP_MODS = ["", "", "", "h", "l", "L", "ll", "hd"]
PP_CONVS = list("sdrxcfaiXoeEgGu") + ["%", "q", "", "*", "(", ")", ".", "\xe9", "\x00", "'", " "]
PP_STAR = [0, 1, -1, 3, -4, 2 ** 47, -2 ** 47, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 + 1,
           "s", 2.5, True, None]


def pp_directive(rng):
    parts = ["(" + rng.choice(PP_DKEYS) + ")" if rng.random() < 0.2 else rng.choice(PP_KEYS)
             if rng.random() < 0.3 else "",
             "".join(rng.choice("-+ #0") for _ in range(rng.choice([0, 0, 1, 2, 3]))),
             rng.choice(PP_WIDTHS), rng.choice(PP_PRECS), rng.choice(PP_MODS), rng.choice(PP_CONVS)]
    if rng.random() < 0.2:      # a '*', '%', paren or dot inserted between two parts
        k = rng.randint(0, len(parts))
        parts.insert(k, rng.choice(["*", "%", "(", ")", "."]))
    if rng.random() < 0.15:     # the format ends inside the directive
        parts = parts[:rng.randint(0, len(parts) - 1)]
    return "%" + "".join(parts)


def pp_obj(rng):
    r = rng.random()
    if r < 0.4:
        return pct_enc(rng.choice(PP_STAR))
    if r < 0.6:
        return po_obj(rng)
    return pct_enc(rng.choice(PCT_OBJS[:30]))


def pp_args(rng, nconv):
    r = rng.random()
    n = max(0, nconv + rng.choice([0, 0, 1, -1]))
    if r < 0.3:
        return {"k": "tuple", "items": [pp_obj(rng) for _ in range(n)]}
    if r < 0.42:
        return {"k": "tuplesub", "name": rng.choice(["T", "Tup", "\xc9t"]), "gi": rng.random() < 0.5,
                "items": [pp_obj(rng) for _ in range(n)]}
    if r < 0.6:
        return {"k": "dict", "items": [[cps_of(k), pp_obj(rng)] for k in rng.sample(PP_DKEYS, rng.randint(0, 4))]}
    if r < 0.72:
        items = [[cps_of(k), {"ok": pct_enc(rng.choice([0, 1, -1, 7, "a", "", 2.5, None, True, 2 ** 63]))}]
                 for k in rng.sample(PP_DKEYS, rng.randint(0, 4))]
        shown = repr({s_of(k): pct_dec(v["ok"]) for k, v in items})
        miss = po_exc(rng) if rng.random() < 0.4 else None
        return {"k": "mapping", "py": "dictsub", "items": items, "missing": miss,
                "self": {"t": "obj", "name": "D", "base": {"k": "object"},
                         "repr": {"ret": {"t": "str", "s": cps_of(shown)}}}}
    if r < 0.82:
        m = po_mapping(rng)
        if m["py"] == "cls" and rng.random() < 0.6:
            m["items"] = [[cps_of(k), {"ok": pp_obj(rng)}] for k in rng.sample(PP_DKEYS, rng.randint(0, 3))]
        return m
    return {"k": "single", "item": pp_obj(rng)}


@gen("percent", 10)
def gen_fmt_percent_parse(rng):
    fmt = rng.choice(["", "", "ab", "€"])
    for _ in range(rng.randint(1, 3)):
        fmt += pp_directive(rng) + rng.choice(["", "", " ", "%%", "x"])
    if rng.random() < 0.15:
        fmt += "%"
    nconv = fmt.count("%") - 2 * fmt.count("%%") + fmt.count("*")
    return {"mod": "unicodeobj", "fn": "fmt_percent_obj", "fmt": cps_of(fmt), "args": pp_args(rng, nconv)}


@run("fmt_percent_obj")
def run_fmt_percent_obj(c):
    return cps_of(s_of(c["fmt"]) % po_args(c["args"]))


# Subclasses of str, int, float and complex: the type name shows in the errors (cut to 200 bytes of
# UTF-8), an empty spec goes through str(obj), and float(obj) of an int subclass through __float__.
SUB_NAMES = ["S", "MyNumber", "\xdcn\xefc\xf6d\xe9", "A" * 250, "\xe9" * 150, "a" + "\xe9" * 150,
             "€" * 70, "b" + "\U0001f600" * 60]
SUB_STR = [None, None, {"k": "ok", "s": "S!"}, {"k": "ok", "s": ""}, {"k": "raise"}]
SUB_FLT = [None, None, {"k": "ok", "x": 2.5}, {"k": "ok", "x": -0.0}, {"k": "raise"}, {"k": "int"}]


def sub_enc(o):
    if o is None:
        return None
    if o["k"] == "ok" and "s" in o:
        return {"k": "ok", "s": cps_of(o["s"])}
    if o["k"] == "ok":
        return {"k": "ok", "x": format(float_bits(o["x"]), "x")}
    return o


@gen("format", 4)
def gen_fmt_sub(rng):
    kind = rng.choice(["str", "int", "float", "complex"])
    spec = "" if rng.random() < 0.3 else (fmt_spec(rng) if kind in ("str", "int") else float_spec(rng))
    c = {"mod": "unicodeobj", "spec": cps_of(spec), "tn": rng.choice(SUB_NAMES),
         "str": sub_enc(rng.choice(SUB_STR))}
    if kind == "str":
        c.update(fn="fmt_str", s=cps_of(rng.choice(["", "abc", "\xe9t\xe9", "\U0001f600x"])))
    elif kind == "int":
        v = rng.choice(FMT_INTS) if rng.random() < 0.5 else rng.randint(-10 ** 6, 10 ** 6)
        c.update(fn="fmt_int", v=hex_of(v), name="int", flt=sub_enc(rng.choice(SUB_FLT)))
    elif kind == "float":
        c.update(fn="fmt_float", x=format(float_bits(rand_float(rng)), "x"))
    else:
        c.update(fn="fmt_complex", re=format(float_bits(rand_float(rng)), "x"),
                 im=format(float_bits(rand_float(rng)), "x"))
    return c


def sub_value(c, base, value):
    """`value` as an instance of a subclass of `base` named c['tn'], with the case's __str__ and
    __float__."""
    if "tn" not in c:
        return value
    ns = {}
    st = c.get("str")
    if st is not None:
        if st["k"] == "raise":
            def __str__(self):
                raise ValueError("boom")
        else:
            text = s_of(st["s"])

            def __str__(self):
                return text
        ns["__str__"] = __str__
    fl = c.get("flt")
    if fl is not None:
        if fl["k"] == "raise":
            def __float__(self):
                raise ValueError("boom")
        elif fl["k"] == "int":
            def __float__(self):
                return 1
        else:
            x = float_of(fl["x"])

            def __float__(self):
                return x
        ns["__float__"] = __float__
    return type(c["tn"], (base,), ns)(value)


@run("fmt_int")
def run_fmt_int(c):
    s = c["v"]
    v = -int(s[1:], 16) if s.startswith("-") else int(s, 16)
    if c["name"] == "bool":
        v = bool(v)
    return with_loc(c, lambda: cps_of(format(sub_value(c, int, v), s_of(c["spec"]))))


@run("fmt_str")
def run_fmt_str(c):
    return cps_of(format(sub_value(c, str, s_of(c["s"])), s_of(c["spec"])))


@run("fmt_float")
def run_fmt_float(c):
    return with_loc(c, lambda: cps_of(format(sub_value(c, float, float_of(c["x"])), s_of(c["spec"]))))


@run("fmt_complex")
def run_fmt_complex(c):
    return with_loc(c, lambda: cps_of(format(
        sub_value(c, complex, complex(float_of(c["re"]), float_of(c["im"]))), s_of(c["spec"]))))

# ---- fmt_loc: int, float and complex formatting under a current locale (get_locale_info) ----
#
# Locales are built at start-up in a temporary LOCPATH: LC_CTYPE from C.utf8 (UTF-8) or from
# `localedef -i en_US -f ISO-8859-1` (Latin-1), LC_NUMERIC written by hand with any decimal point,
# separator and grouping bytes. The case records what the model takes as input: localeconv()'s three
# fields (read with ctypes), whether LC_NUMERIC names another locale than LC_CTYPE, and what
# PyUnicode_DecodeLocale gives for the two fields under LC_CTYPE and under the LC_NUMERIC locale.

import ctypes as _ct
import shutil as _sh
import subprocess as _sp
import tempfile as _tf

LOC = {"dir": None, "pool": [], "ctypes": []}


class _Lconv(_ct.Structure):
    _fields_ = [("decimal_point", _ct.c_char_p), ("thousands_sep", _ct.c_char_p),
                ("grouping", _ct.c_char_p)]


def _lc_numeric(dp, ts, gr, codeset):
    strs = [dp + b"\0", ts + b"\0", gr + b"\0"]
    base, body, offs = 8 + 4 * 6, b"", []
    for x in strs:
        offs.append(base + len(body))
        body += x
    while (base + len(body)) % 4:
        body += b"\0"
    for wc in (0x2e, 0x2c):
        offs.append(base + len(body))
        body += struct.pack("<I", wc)
    offs.append(base + len(body))
    body += codeset + b"\0"
    return struct.pack("<II", 0x20031114, 6) + b"".join(struct.pack("<I", o) for o in offs) + body


LOC_DP = [b".", b",", b"ab", b"\xd9\xab", b"\xc2\xb7", b"\xa0", b"\xff\xfe", b"", b"..", b"\x7f"]
LOC_TS = [b",", b".", b"", b"'", b"..", b"_", b"\xe2\x80\xaf", b"\xc2\xa0", b"\xa0", b"\xd9\xac", b"abc"]
LOC_GR = [b"", b"\x03", b"\x03\x02", b"\x02\x01", b"\x01", b"\x7f", b"\x03\x7f", b"\x01\x02\x7f",
          b"\x04\x01", b"\x02\xc8\x01", b"\x80", b"\x03\xff\x02", b"\x05\x05\x05", b"\x7e",
          b"\x00", b"\x01\x00\x02"]


def loc_setup(rng):
    if LOC["dir"] is not None:
        return
    d = _tf.mkdtemp(prefix="uo_loc_")
    LOC["dir"] = d
    import atexit
    atexit.register(_sh.rmtree, d, True)
    utf = os.path.join(d, "u8ctype")
    os.makedirs(utf)
    _sh.copy("/usr/lib/locale/C.utf8/LC_CTYPE", os.path.join(utf, "LC_CTYPE"))
    with open(os.path.join(utf, "LC_NUMERIC"), "wb") as f:
        f.write(_lc_numeric(b".", b"", b"", b"UTF-8"))
    srcs = [(utf, b"UTF-8")]
    lat = os.path.join(d, "latbase")
    _sp.run(["localedef", "-c", "-i", "en_US", "-f", "ISO-8859-1", lat], capture_output=True)
    if os.path.exists(os.path.join(lat, "LC_CTYPE")):
        srcs.append((lat, b"ISO-8859-1"))
    for i in range(160):
        src, cs = rng.choice(srcs)
        dp = rng.choice(LOC_DP) if rng.random() < 0.6 else b"."
        ts = rng.choice(LOC_TS)
        gr = (rng.choice(LOC_GR) if rng.random() < 0.8
              else bytes(rng.randint(1, 255) for _ in range(rng.randint(1, 4))))
        name = "lc%d" % i
        os.makedirs(os.path.join(d, name))
        _sh.copy(os.path.join(src, "LC_CTYPE"), os.path.join(d, name, "LC_CTYPE"))
        with open(os.path.join(d, name, "LC_NUMERIC"), "wb") as f:
            f.write(_lc_numeric(dp, ts, gr, cs))
        LOC["pool"].append(name)
    LOC["ctypes"] = [None, "u8ctype"] + (["latbase"] if len(srcs) > 1 else [])


class loc_in:
    """LC_CTYPE and LC_NUMERIC set for the block, from the temporary LOCPATH; restored after."""

    def __init__(self, num, ctype):
        self.num, self.ctype = num, ctype

    def __enter__(self):
        import locale
        self.old = (locale.setlocale(locale.LC_CTYPE), locale.setlocale(locale.LC_NUMERIC))
        os.environ["LOCPATH"] = LOC["dir"]
        if self.ctype:
            locale.setlocale(locale.LC_CTYPE, self.ctype)
        locale.setlocale(locale.LC_NUMERIC, self.num)

    def __exit__(self, *a):
        import locale
        os.environ.pop("LOCPATH", None)
        locale.setlocale(locale.LC_NUMERIC, self.old[1])
        locale.setlocale(locale.LC_CTYPE, self.old[0])


def _decoded(b):
    f = _ct.pythonapi.PyUnicode_DecodeLocale
    f.restype = _ct.py_object
    f.argtypes = [_ct.c_char_p, _ct.c_char_p]
    return common.py_result(lambda: cps_of(f(b, None)))


def loc_env(num, ctype):
    import locale
    libc = _ct.CDLL(None)
    libc.localeconv.restype = _ct.POINTER(_Lconv)
    with loc_in(num, ctype):
        lc = libc.localeconv().contents
        dp, ts, gr = lc.decimal_point, lc.thousands_sep, lc.grouping
        cur, numname = locale.setlocale(locale.LC_CTYPE), locale.setlocale(locale.LC_NUMERIC)
        under_ctype = {"dp": _decoded(dp), "ts": _decoded(ts)}
        locale.setlocale(locale.LC_CTYPE, numname)
        under_num = {"dp": _decoded(dp), "ts": _decoded(ts)}
        try:
            locale.setlocale(locale.LC_CTYPE, cur)
        except locale.Error:  # a system locale, from the archive, which LOCPATH hides
            os.environ.pop("LOCPATH", None)
            locale.setlocale(locale.LC_CTYPE, cur)
            os.environ["LOCPATH"] = LOC["dir"]
    return {"dp": list(dp), "ts": list(ts), "gr": list(gr), "differs": numname != cur,
            "ctype": under_ctype, "numeric": under_num}


def loc_spec(rng):
    if rng.random() < 0.15:
        return float_spec(rng)
    fill = rng.choice(["", "", "", "*", "0", "\xe9"])
    align = rng.choice(["", "", "<", ">", "=", "^"]) if fill == "" else rng.choice("<>=^")
    sign = rng.choice(["", "", "+", " "])
    z = rng.choice(["", "", "", "z"])
    alt = rng.choice(["", "", "", "#"])
    zero = rng.choice(["", "", "0"])
    width = rng.choice(["", "", "1", "8", "12", "20", "30"])
    group = rng.choice(["", "", "", "", "", ",", "_"])
    prec = rng.choice(["", "", "", ".0", ".1", ".3", ".6", ".10", ".17", ".25", ".,"])
    typ = rng.choice(["n", "n", "n", "n", "", "d", "g", "f", "e", "x", "%"])
    return fill + align + sign + z + alt + zero + width + group + prec + typ


@gen("format", 6)
def gen_fmt_loc(rng):
    loc_setup(rng)
    num, ctype = rng.choice(LOC["pool"]), rng.choice(LOC["ctypes"] + ["same"])
    if ctype == "same":
        ctype = num  # LC_NUMERIC names the LC_CTYPE locale: no switch while decoding
    k = rng.choice(["int", "int", "float", "complex"])
    spec = loc_spec(rng)
    if k == "int" and rng.random() < 0.8:
        spec = spec.replace(".", "x.").split("x.")[0] + "n" if "." in spec else spec
    c = {"mod": "unicodeobj", "spec": cps_of(spec), "loc": num, "lct": ctype,
         "env": loc_env(num, ctype)}
    if k == "int":
        v = (rng.choice(FMT_INTS[:24]) if rng.random() < 0.5
             else rng.randint(-10 ** rng.randint(1, 30), 10 ** 30))
        c.update(fn="fmt_int", v=hex_of(v), name="int")
    elif k == "float":
        c.update(fn="fmt_float", x=format(float_bits(rand_float(rng)), "x"))
    else:
        c.update(fn="fmt_complex", re=format(float_bits(rand_float(rng)), "x"),
                 im=format(float_bits(rand_float(rng)), "x"))
    return c


def with_loc(c, thunk):
    if c.get("loc") is None:
        return thunk()
    with loc_in(c["loc"], c["lct"]):
        return thunk()



# ---- fmt_float_method (UO_SLICE=fltfmt): float.__format__(self, arg), the method itself ----
#
# Any spec string, in the documented grammar or not: options out of place, a character left over that is
# an option elsewhere ('10<', '+-', ',5', '.3.'), more than one of them. Any locale; exact floats and
# subclass instances with a __str__ that raises; and arguments that are not a str, their type names cut to
# 50 bytes of UTF-8.

class StrSub(str):
    pass


def mangled_spec(rng):
    """A spec with a character inserted, doubled, dropped or swapped, or a run of option characters."""
    if rng.random() < 0.3:
        return "".join(rng.choice("<>=^+- z#0123,_.efgn%\x00") for _ in range(rng.randint(1, 5)))
    s = list(rng.choice([float_spec, loc_spec])(rng))
    if rng.random() < 0.1:  # lone surrogates: the fill, the type, or in an invalid specifier
        s.insert(rng.randint(0, len(s)), rng.choice("\ud800\udfff\udc80"))
    for _ in range(rng.randint(1, 2)):
        i = rng.randint(0, len(s))
        k = rng.randint(0, 3)
        if k == 0:
            s.insert(i, rng.choice(SPEC_CHARS))
        elif k == 1 and s:
            s.insert(i, s[i - 1])
        elif k == 2 and s:
            del s[i - 1]
        elif len(s) > 1:
            i = rng.randint(1, len(s) - 1)
            s[i - 1], s[i] = s[i], s[i - 1]
    return "".join(s)


def spec_fits(spec):
    """No width or precision that makes CPython (or the model) write more than a few thousand characters."""
    for m in re.finditer(r"(\.?)(\d+)", spec):
        v = int(m[2])
        if v > 3000 and v < 2 ** 63 and not (m[1] and v > DTS_MAX):
            return False
    return True


@gen("fltfmt", 6)
def gen_fmt_float_method(rng):
    c = {"mod": "unicodeobj", "fn": "fmt_float_method", "x": format(float_bits(rand_float(rng)), "x"),
         "arg": "str"}
    if rng.random() < 0.05:
        c["arg"] = rng.choice(["none", "other", "other"])
        if c["arg"] == "other":
            c["argtn"] = rng.choice(["int", "bytes", "float", "NotImplementedType"] + SUB_NAMES)
    else:
        spec = rng.choice([mangled_spec, mangled_spec, float_spec, loc_spec])(rng) if rng.random() < 0.96 else ""
        if not spec_fits(spec):
            return None
        c.update(spec=cps_of(spec), strsub=rng.random() < 0.1)
    if rng.random() < 0.2:
        c.update(tn=rng.choice(SUB_NAMES), str=sub_enc(rng.choice(SUB_STR)))
    if rng.random() < 0.3:
        loc_setup(rng)
        num, ctype = rng.choice(LOC["pool"]), rng.choice(LOC["ctypes"] + ["same"])
        ctype = num if ctype == "same" else ctype
        c.update(loc=num, lct=ctype, env=loc_env(num, ctype))
    return c


@run("fmt_float_method")
def run_fmt_float_method(c):
    self = sub_value(c, float, float_of(c["x"]))
    if c["arg"] == "none":
        arg = None
    elif c["arg"] == "other":
        builtin = {"int": 1, "bytes": b"", "float": 1.5, "NotImplementedType": NotImplemented}
        arg = builtin[c["argtn"]] if c["argtn"] in builtin else type(c["argtn"], (), {})()
    else:
        arg = s_of(c["spec"])
        arg = StrSub(arg) if c["strsub"] else arg

    def call():
        # The message as code points: `Invalid format specifier '%U' ...` copies a lone surrogate.
        try:
            return {"v": cps_of(self.__format__(arg))}
        except Exception as e:
            return {"exc": type(e).__name__, "cps": cps_of(str(e))}
    return with_loc(c, call)

# ==== end format slice ====


# ==== text slice (fn names text_*) ====

import ctypes
import subprocess
import textwrap
import unicodedata

import _sre

TEXT_ALPH = [65, 90, 97, 122, 48, 57, 95, 32, 39, 34, 92, 46, 45, 9, 10, 13, 11, 12, 0x1c, 0x1f,
             0x7f, 0x80, 0x85, 0xa0, 0xaa, 0xad, 0xb5, 0xb7, 0xbd, 0xdf, 0xe9, 0xff, 0x130, 0x131,
             0x149, 0x17f, 0x1c4, 0x1c5, 0x1c6, 0x1f0, 0x2b0, 0x2bc, 0x300, 0x301, 0x345, 0x37a,
             0x390, 0x391, 0x3a3, 0x3c2, 0x3c3, 0x2019, 0x2028, 0x2029, 0x3000, 0x660, 0x663,
             0xbf0, 0x1e9e, 0x1f80, 0x1f88, 0x1fb3, 0x1fb7, 0x2160, 0x2170, 0x2460, 0xfb00,
             0xfb03, 0xd800, 0xdfff, 0xfffe, 0xffff, 0x10000, 0x10400, 0x10428, 0x1d7ce, 0x10ffff]
CASE_OPS = ["upper", "lower", "title", "capitalize", "casefold", "swapcase"]
IS_OPS = ["isascii", "islower", "isupper", "istitle", "isspace", "isalpha", "isalnum",
          "isdecimal", "isdigit", "isnumeric", "isprintable", "isidentifier"]
BYTE_OPS = ["isspace", "isalpha", "isalnum", "isdigit", "isascii", "islower", "isupper",
            "istitle", "lower", "upper", "title", "capitalize", "swapcase"]
SWEEP_BLOCK = 0x1000
SWEEP_PRIME = 2 ** 61 - 1


def text_str(rng, maxlen=8):
    n = rng.choice([0, 1, 1, 2, 3, maxlen, rng.randint(0, maxlen)])
    pool = TEXT_ALPH if rng.random() < 0.7 else rng.sample(TEXT_ALPH, 4)
    if rng.random() < 0.2:
        pool = [c for c in TEXT_ALPH if c < 128]
    return [rng.choice(pool) for _ in range(n)]


def text_item(rng):
    r = rng.random()
    if r < 0.25:
        return {"t": "none"}
    if r < 0.6:
        return {"t": "int", "v": rng.choice([97, 65, 0, 127, 128, 255, 256, 0x10ffff, 0x110000,
                                             -1, 2 ** 31, 2 ** 63, 2 ** 64, -2 ** 63])}
    if r < 0.9:
        return {"t": "str", "s": text_str(rng, 3)}
    if r < 0.95:
        return {"t": "wrong"}
    return {"t": "raise"}


@gen("text", 12)
def gen_text_case(rng):
    return {"mod": "unicodeobj", "fn": "text_case", "op": rng.choice(CASE_OPS), "s": text_str(rng)}


@gen("text", 8)
def gen_text_is(rng):
    return {"mod": "unicodeobj", "fn": "text_is", "op": rng.choice(IS_OPS), "s": text_str(rng)}


@gen("text", 6)
def gen_text_bytes(rng):
    alph = [65, 90, 97, 122, 48, 57, 32, 9, 13, 11, 39, 0, 127, 128, 0xe9, 0xff]
    b = [rng.choice(alph) for _ in range(rng.choice([0, 1, 1, 2, 3, 6]))]
    return {"mod": "unicodeobj", "fn": "text_bytes", "op": rng.choice(BYTE_OPS), "s": b}


@gen("text", 4)
def gen_text_repr(rng):
    return {"mod": "unicodeobj", "fn": "text_repr", "s": text_str(rng)}


@gen("text", 6)
def gen_text_translate(rng):
    s = text_str(rng)
    keys = (s + rng.sample(TEXT_ALPH, 2)) if rng.random() < 0.8 else rng.sample(TEXT_ALPH, 3)
    table = {k: text_item(rng) if rng.random() < 0.85 else lk_item(rng) for k in keys if rng.random() < 0.6}
    fn = "text_translate" if rng.random() < 0.8 else "text_translate_strict"
    return {"mod": "unicodeobj", "fn": fn, "s": s, "table": [[k, v] for k, v in table.items()]}


@gen("text", 5)
def gen_text_translate_x(rng):
    s = text_str(rng) if rng.random() < 0.5 else [rng.choice([97, 98, 99, 100]) for _ in range(rng.randint(0, 7))]
    if rng.random() < 0.25:
        s = s + [rng.choice([0xe9, 0x20ac, 0x1f600])]
    keys = list(dict.fromkeys(s + rng.sample(TEXT_ALPH, 2)))
    table = [[k, [text_item(rng) if rng.random() < 0.85 else lk_item(rng) for _ in range(rng.randint(1, 3))]]
             for k in keys if rng.random() < 0.75]
    mode = rng.choice(["ignore", "ignore", "strict", "custom"])
    script = []
    for _ in range(rng.randint(1, 4)):
        r = rng.random()
        if r < 0.1:
            script.append({"t": "raise"})
        elif r < 0.2:
            script.append({"t": "bad", "form": rng.randint(0, 2)})
        else:
            pos, rel = (rng.choice([0, 0, 0, 1, -1]), True) if rng.random() < 0.7 else (rng.choice(CB_POS), False)
            script.append({"t": "ret", "rep": cps_of(rng.choice(["", "x", "\xe9", "\U0001f600"])), "pos": pos, "rel": rel})
    return {"mod": "unicodeobj", "fn": "text_translate_x", "s": s, "table": table, "mode": mode, "script": script}


@gen("text", 3)
def gen_text_maketrans(rng):
    r = rng.random()
    if r < 0.5:
        x = text_str(rng, 5)
        y = text_str(rng, 5)
        if rng.random() < 0.7:
            y = (y + [65] * len(x))[:len(x)]
        z = text_str(rng, 3) if rng.random() < 0.6 else None
        return {"mod": "unicodeobj", "fn": "text_maketrans_str", "x": x, "y": y, "z": z}
    if r < 0.9:
        items = []
        seen = set()
        for _ in range(rng.randrange(4)):
            kr = rng.random()
            k = ({"t": "str", "s": text_str(rng, 2)} if kr < 0.5 else
                 {"t": "int", "v": rng.choice([97, -1, 2 ** 70])} if kr < 0.9 else {"t": "other"})
            if str(k) not in seen:
                seen.add(str(k))
                items.append([k, text_item(rng)])
        return {"mod": "unicodeobj", "fn": "text_maketrans_dict", "x": items, "frozen": rng.random() < 0.4}
    return {"mod": "unicodeobj", "fn": "text_maketrans_other", "y": rng.choice([None, [97]])}


DEDENT_LINES = ["", " ", "  ", "\t", " \t", "    ", "a", " a", "  a", "   b", "\ta", " \ta", "  \tb",
                "    c", "  \x0c", "\x0c", "\r", "  \r", "　", "  　x", "  \xe9"]


@gen("text", 2)
def gen_text_dedent(rng):
    lines = [rng.choice(DEDENT_LINES) for _ in range(rng.randint(0, 5))]
    return {"mod": "unicodeobj", "fn": "text_dedent", "s": cps_of("\n".join(lines))}


@gen("text", 0.02)
def gen_text_dedent_c(rng):
    margin = rng.choice([" ", "  ", "    ", "\t", " \t"])
    body = [rng.choice([margin + "x", margin + " y", margin, " ", "", margin + margin, "\x0c",
                        margin[:1], "\r"]) for _ in range(rng.randint(1, 4))]
    text = margin + 's = """' + "\n".join(body) + "\n" + margin + '"""\n' + margin + "print(ascii(s))"
    return {"mod": "unicodeobj", "fn": "text_dedent_c", "s": cps_of(text)}


@gen("text", 1)
def gen_text_transform(rng):
    return {"mod": "unicodeobj", "fn": "text_transform", "s": text_str(rng)}


for _lo in range(0, 0x110000, SWEEP_BLOCK):
    ONCE.append(("text", {"mod": "unicodeobj", "fn": "text_sweep", "lo": _lo, "hi": _lo + SWEEP_BLOCK}))

RAISE = object()


def conv_item(v):
    if v["t"] == "exc":
        return ("exc", v["e"])
    return {"none": None, "int": v.get("v"), "str": s_of(v.get("s", [])), "raise": RAISE,
            "wrong": 1.5}[v["t"]]


class TextMapping:
    def __init__(self, table):
        self.d = {k: conv_item(v) for k, v in table}

    def __getitem__(self, k):
        v = self.d[k]
        if v is RAISE:
            raise ValueError("boom")
        if isinstance(v, tuple):
            raise LK_EXC[v[1]]("boom")
        return v


UPPER_SIMPLE = ctypes.pythonapi._PyUnicode_ToUppercase
TITLE_SIMPLE = ctypes.pythonapi._PyUnicode_ToTitlecase
for _f in (UPPER_SIMPLE, TITLE_SIMPLE):
    _f.restype = ctypes.c_uint
    _f.argtypes = [ctypes.c_uint]
TRANSLATE = ctypes.pythonapi.PyUnicode_Translate
TRANSLATE.restype = ctypes.py_object
TRANSLATE.argtypes = [ctypes.py_object, ctypes.py_object, ctypes.c_char_p]


@run("text_case")
def run_text_case(c):
    return cps_of(getattr(s_of(c["s"]), c["op"])())


@run("text_is")
def run_text_is(c):
    return getattr(s_of(c["s"]), c["op"])()


@run("text_bytes")
def run_text_bytes(c):
    r = getattr(bytes(c["s"]), c["op"])()
    return r if isinstance(r, bool) else list(r)


@run("text_repr")
def run_text_repr(c):
    return cps_of(repr(s_of(c["s"])))


class ScriptMapping:
    """The n-th lookup of a key gets its n-th answer, and the last answer repeats."""

    def __init__(self, table):
        self.d = {k: [conv_item(v) for v in vs] for k, vs in table}
        self.seen = {}

    def __getitem__(self, k):
        vs = self.d[k]
        n = self.seen.get(k, 0)
        self.seen[k] = n + 1
        v = vs[min(n, len(vs) - 1)]
        if v is RAISE:
            raise ValueError("boom")
        if isinstance(v, tuple):
            raise LK_EXC[v[1]]("boom")
        return v


def tr_handler(script):
    items = list(script)

    def handler(e):
        if not items:
            raise RuntimeError("done")
        r = items.pop(0)
        if r["t"] == "raise":
            raise ValueError("boom")
        if r["t"] == "bad":
            return ["x", ("x",), (b"x", 1)][r["form"]]
        return s_of(r["rep"]), r["pos"] + e.end if r["rel"] else r["pos"]
    return handler


@run("text_translate_x")
def run_text_translate_x(c):
    import codecs
    s, m = s_of(c["s"]), ScriptMapping(c["table"])
    if c["mode"] == "ignore":
        return cps_of(s.translate(m))
    if c["mode"] == "strict":
        return cps_of(TRANSLATE(s, m, None))
    codecs.register_error("uo_tr", tr_handler(c["script"]))
    return cps_of(TRANSLATE(s, m, b"uo_tr"))


@run("text_translate")
def run_text_translate(c):
    return cps_of(s_of(c["s"]).translate(TextMapping(c["table"])))


@run("text_translate_strict")
def run_text_translate_strict(c):
    return cps_of(TRANSLATE(s_of(c["s"]), TextMapping(c["table"]), None))


def enc_item(v):
    if v is None:
        return ["none"]
    if isinstance(v, int):
        return ["int", v]
    if isinstance(v, str):
        return ["str", cps_of(v)]
    return ["raise"] if v is RAISE else ["wrong"]


def enc_trans(d):
    return [[k, enc_item(v)] for k, v in d.items()]


@run("text_maketrans_str")
def run_text_maketrans_str(c):
    args = [s_of(c["x"]), s_of(c["y"])] + ([s_of(c["z"])] if c["z"] is not None else [])
    return enc_trans(str.maketrans(*args))


@run("text_maketrans_dict")
def run_text_maketrans_dict(c):
    d = {}
    for k, v in c["x"]:
        key = s_of(k["s"]) if k["t"] == "str" else k["v"] if k["t"] == "int" else (1, 2)
        d[key] = conv_item(v)
    return enc_trans(str.maketrans(frozendict(d) if c.get("frozen") else d))


@run("text_maketrans_other")
def run_text_maketrans_other(c):
    if c["y"] is None:
        str.maketrans(3)
    else:
        str.maketrans(3, s_of(c["y"]))
    return None


@run("text_dedent")
def run_text_dedent(c):
    return cps_of(textwrap.dedent(s_of(c["s"])))


@run("text_dedent_c")
def run_text_dedent_c(c):
    r = subprocess.run([sys.executable, "-c", s_of(c["s"])], capture_output=True, text=True)
    if r.returncode != 0:
        return -1
    return cps_of(eval(r.stdout))


@run("text_transform")
def run_text_transform(c):
    f = ctypes.pythonapi._PyUnicode_TransformDecimalAndSpaceToASCII
    f.restype = ctypes.py_object
    f.argtypes = [ctypes.py_object]
    return cps_of(f(s_of(c["s"])))


def sweep_values(c):
    ch = chr(c)
    upper, lower, title, fold = ch.upper(), ch.lower(), ch.title(), ch.casefold()
    cased = (ch + "a").title()[-1] == "a"
    if cased:
        ignorable = (ch + "Σ").lower()[-1] == "σ"
    else:
        ignorable = ("A" + ch + "Σ").lower()[-1] == "ς"
    return [int(ch.isalpha()), int(ch.isdecimal()), int(ch.isdigit()), int(ch.isnumeric()),
            int(ch.isprintable()), int(ch.islower()), int(ch.isupper()), int(ch.istitle()),
            int(ch.isspace()), int(ch.isidentifier()), int(("a" + ch).isidentifier()),
            int(len(("a" + ch + "b").splitlines()) > 1), int(cased), int(ignorable),
            unicodedata.decimal(ch, -1) + 1, unicodedata.digit(ch, -1) + 1,
            UPPER_SIMPLE(c), _sre.unicode_tolower(c), TITLE_SIMPLE(c),
            len(upper), *map(ord, upper), len(lower), *map(ord, lower), len(title),
            *map(ord, title), len(fold), *map(ord, fold)]


@run("text_sweep")
def run_text_sweep(c):
    h = 0
    for cp in range(c["lo"], c["hi"]):
        for v in sweep_values(cp):
            h = (h * 1000003 + v + 1) % SWEEP_PRIME
    return h

# ==== end text slice ====


# ==== str method slice (fn names meth_*) ====

import operator

ME_ALPH = [0x20, 0x9, 0xa, 0xd, 0x1c, 0x1f, 0x85, 0xa0, 0x1680, 0x2028, 0x3000, 0x200b, 0x41, 0x61,
           0x62, 0x78, 0x2d, 0x2b, 0x30, 0x31, 0x7f, 0xe9, 0xff, 0x100, 0x141, 0x3a3, 0x20ac, 0xd800,
           0xffff, 0x10000, 0x10041, 0x1f600, 0x10ffff]
ME_INTS = [0, 1, -1, 2, 3, 4, 5, 7, 8, 9, 10, -2, -3, -5, -9, -10, 2 ** 30 - 1, 2 ** 30, -2 ** 30,
           -2 ** 30 - 1, M, M + 1, -M - 1, -M - 2, 2 ** 64, -2 ** 64, 10 ** 30]
ME_OTHER = {"float": 2.5, "list": [], "bytes": b"a", "dict": {}}


class MeIdx:
    """An object whose __index__ answers an int, raises, or returns a non-int."""

    def __init__(self, mode, v=0):
        self.mode, self.v = mode, v

    def __index__(self):
        if self.mode == "ok":
            return self.v
        if self.mode == "raise":
            raise ValueError("boom")
        return "x"


# Type names past the %.Ns cuts of PyErr_Format (unicode_fromformat_write_utf8): 250 ASCII
# characters, and a 2-, 3- or 4-byte character straddling byte 200, 100 or 50 (the cut drops it),
# or ending exactly there (kept).
ME_LONG = ["L" * 250, "L" * 199 + "\u00e9" + "M" * 20, "L" * 198 + "\u20ac" + "M" * 20,
           "L" * 197 + "\U0001F600" + "M" * 20, "L" * 198 + "\u00e9" + "M" * 20,
           "L" * 99 + "\u00e9" + "M" * 120, "L" * 97 + "\U0001F600" + "M" * 120,
           "L" * 49 + "\u00e9" + "M" * 170, "L" * 47 + "\U0001F600" + "M" * 170,
           "L" * 48 + "\u00e9" + "M" * 170]
ME_IDX_CLS = {"MeIdx": MeIdx}
for _n in ME_LONG:
    ME_OTHER[_n] = type(_n, (), {})()
    ME_IDX_CLS[_n] = type(_n, (MeIdx,), {})

# Classes whose %T (module.qualname, no module for builtins and __main__) differs from tp_name
# (__name__): a module, a nested qualname, builtins, and long names cut in tp_name, not in %T.
ME_MODN = {"MeMod": ("pf_mod.sub", "MeMod"), "MeIn": ("__main__", "Outer.MeIn"),
           "MeBi": ("builtins", "Outer.MeBi"), "MeModIn": ("pf_mod", "Outer.MeModIn"),
           "N" * 250: ("pf_mod", "N" * 250),
           "N" * 199 + "\u00e9" + "P" * 5: ("pf_mod", "Q." + "N" * 199 + "\u00e9" + "P" * 5),
           "N" * 49 + "\u00e9" + "P" * 70: ("__main__", "N" * 49 + "\u00e9" + "P" * 70)}
for _n, (_m, _q) in ME_MODN.items():
    ME_OTHER[_n] = type(_n, (), {"__module__": _m, "__qualname__": _q})()
    ME_IDX_CLS[_n] = type(_n, (MeIdx,), {"__module__": _m, "__qualname__": _q})


def me_annot(c):
    """Add `mod` and `q` to every argument of a class in ME_MODN (the Lean side's TpN)."""
    if isinstance(c, dict):
        if c.get("t") in ("other", "index") and isinstance(c.get("tp"), str) and c["tp"] in ME_MODN:
            c["mod"], c["q"] = ME_MODN[c["tp"]]
        for v in c.values():
            me_annot(v)
    elif isinstance(c, list):
        for v in c:
            me_annot(v)


ME_OTHER_BASE = ["float", "list", "bytes", "dict"]


def me_other_tp(rng):
    """The class of an object without __index__: a builtin, or a class with a long name."""
    r = rng.random()
    if r < 0.7:
        return rng.choice(ME_OTHER_BASE)
    return rng.choice(ME_LONG) if r < 0.88 else rng.choice(sorted(ME_MODN))


def me_idx_tp(rng):
    """The class of an __index__ object: MeIdx, or a subclass with a long name."""
    r = rng.random()
    if r < 0.8:
        return "MeIdx"
    return rng.choice(ME_LONG) if r < 0.92 else rng.choice(sorted(ME_MODN))


def me_idx_v(rng, tp, v):
    """For a long class name, often a value outside Py_ssize_t ('cannot fit '%.200s'')."""
    if tp != "MeIdx" and rng.random() < 0.5:
        return rng.choice([2 ** 63, -2 ** 63 - 1, 2 ** 64, 10 ** 30])
    return v


def me_str(rng, maxlen=8):
    k = rng.random()
    if k < 0.3:
        pool = [c for c in ME_ALPH if c < 128]
    elif k < 0.5:
        pool = [c for c in ME_ALPH if c < 256]
    elif k < 0.7:
        pool = [c for c in ME_ALPH if c < 65536]
    else:
        pool = ME_ALPH
    return [rng.choice(pool) for _ in range(rng.randint(0, maxlen))]


def me_int(rng, n=8):
    r = rng.random()
    if r < 0.5:
        return rng.randint(-n - 2, n + 2)
    return rng.choice(ME_INTS)


def me_index_arg(rng, n=8):
    """An argument meant as an index: mostly an int, sometimes another object."""
    r = rng.random()
    if r < 0.75:
        return {"t": "int", "v": me_int(rng, n)}
    if r < 0.85:
        mode = rng.choice(["ok", "ok", "raise", "bad"])
        tp = me_idx_tp(rng)
        v = me_idx_v(rng, tp, me_int(rng, n))
        obj = ME_IDX_CLS[tp](mode, v)
        try:
            res = {"ok": operator.index(obj)}
        except Exception as e:
            res = {"exc": type(e).__name__, "msg": str(e)}
        return {"t": "index", "tp": tp, "r": res, "mode": mode, "v": v}
    if r < 0.9:
        return {"t": "none"}
    if r < 0.95:
        return {"t": "str", "s": me_str(rng, 2)}
    return {"t": "other", "tp": me_other_tp(rng)}


def me_obj(a):
    t = a["t"]
    if t == "int":
        return a["v"]
    if t == "str":
        return s_of(a["s"])
    if t == "none":
        return None
    if t == "tuple":
        return tuple(me_obj(x) for x in a["items"])
    if t == "index":
        return ME_IDX_CLS[a["tp"]](a["mode"], a["v"])
    return ME_OTHER[a["tp"]]


@gen("meth", 6)
def gen_meth_strip(rng):
    s = me_str(rng)
    r = rng.random()
    if r < 0.3:
        chars = {"t": "none"}
    elif r < 0.85:
        pool = s + ME_ALPH if s and rng.random() < 0.6 else ME_ALPH
        chars = {"t": "str", "s": [rng.choice(pool) for _ in range(rng.randint(0, 4))]}
    else:
        chars = rng.choice([{"t": "int", "v": 1}, {"t": "other", "tp": "bytes"},
                            {"t": "other", "tp": "list"}])
    return {"mod": "unicodeobj", "fn": "meth_strip", "s": s, "chars": chars,
            "op": rng.choice(["strip", "lstrip", "rstrip"])}


@run("meth_strip")
def run_meth_strip(c):
    return cps_of(getattr(s_of(c["s"]), c["op"])(me_obj(c["chars"])))


_ME_FINDCHAR = ctypes.pythonapi.PyUnicode_FindChar
_ME_FINDCHAR.argtypes = [ctypes.py_object, ctypes.c_uint32, ctypes.c_ssize_t, ctypes.c_ssize_t,
                         ctypes.c_int]
_ME_FINDCHAR.restype = ctypes.c_ssize_t
_ME_SUBSTRING = ctypes.pythonapi.PyUnicode_Substring
_ME_SUBSTRING.argtypes = [ctypes.py_object, ctypes.c_ssize_t, ctypes.c_ssize_t]
_ME_SUBSTRING.restype = ctypes.py_object
ME_SSIZE = [0, 1, -1, 2, 3, 5, 8, 9, -2, -5, -9, M, -M - 1, M - 1]


def me_ssize(rng):
    return rng.randint(-10, 10) if rng.random() < 0.6 else rng.choice(ME_SSIZE)


@gen("meth", 3)
def gen_meth_findchar(rng):
    s = me_str(rng)
    pool = s + ME_ALPH + [0x10041, 0x1ff41, 0xffff0041, 0xffffffff, 0x110000]
    return {"mod": "unicodeobj", "fn": "meth_findchar", "s": s, "ch": rng.choice(pool),
            "start": me_ssize(rng), "end": me_ssize(rng), "dir": rng.choice([1, -1, 1, -1, 0, 2])}


@run("meth_findchar")
def run_meth_findchar(c):
    return _ME_FINDCHAR(s_of(c["s"]), c["ch"], c["start"], c["end"], c["dir"])


@gen("meth", 2)
def gen_meth_substring(rng):
    return {"mod": "unicodeobj", "fn": "meth_substring", "s": me_str(rng), "start": me_ssize(rng),
            "end": me_ssize(rng)}


@run("meth_substring")
def run_meth_substring(c):
    return cps_of(_ME_SUBSTRING(s_of(c["s"]), c["start"], c["end"]))


@gen("meth", 5)
def gen_meth_pad(rng):
    s = me_str(rng, 6)
    if s and rng.random() < 0.3:
        s[0] = rng.choice([0x2b, 0x2d])
    op = rng.choice(["center", "ljust", "rjust", "zfill"])
    c = {"mod": "unicodeobj", "fn": "meth_pad", "op": op, "s": s,
         "width": me_index_arg(rng, len(s) + 4)}
    if op != "zfill" and rng.random() < 0.6:
        r = rng.random()
        if r < 0.8:
            c["fill"] = {"t": "str", "s": [rng.choice(ME_ALPH)]}
        elif r < 0.9:
            c["fill"] = {"t": "str", "s": me_str(rng, 3)}
        else:
            c["fill"] = rng.choice([{"t": "int", "v": 32}, {"t": "none"}, {"t": "other", "tp": me_other_tp(rng)}])
    return c


@run("meth_pad")
def run_meth_pad(c):
    s = s_of(c["s"])
    args = [me_obj(c["width"])] + ([me_obj(c["fill"])] if "fill" in c else [])
    return cps_of(getattr(s, c["op"])(*args))


def me_affix(rng, s):
    """A str argument that often is a prefix, suffix or middle piece of s."""
    r = rng.random()
    if s and r < 0.6:
        i = rng.randint(0, len(s))
        j = rng.randint(i, len(s))
        piece = s[i:j]
        if rng.random() < 0.2 and piece:
            piece = piece[:-1] + [rng.choice(ME_ALPH)]
        return piece
    return me_str(rng, 3)


@gen("meth", 5)
def gen_meth_startswith(rng):
    s = me_str(rng)
    r = rng.random()
    if r < 0.6:
        sub = {"t": "str", "s": me_affix(rng, s)}
    elif r < 0.9:
        items = [{"t": "str", "s": me_affix(rng, s)} for _ in range(rng.randint(0, 3))]
        if rng.random() < 0.3:
            items.insert(rng.randint(0, len(items)), rng.choice(
                [{"t": "int", "v": 1}, {"t": "none"}, {"t": "other", "tp": me_other_tp(rng)}]))
        sub = {"t": "tuple", "items": items}
    else:
        sub = rng.choice([{"t": "int", "v": 1}, {"t": "none"}, {"t": "other", "tp": me_other_tp(rng)}])
    c = {"mod": "unicodeobj", "fn": "meth_startswith", "op": rng.choice(["startswith", "endswith"]),
         "s": s, "sub": sub}
    if rng.random() < 0.6:
        c["start"] = me_index_arg(rng, len(s) + 2)
        if rng.random() < 0.6:
            c["end"] = me_index_arg(rng, len(s) + 2)
    return c


@run("meth_startswith")
def run_meth_startswith(c):
    args = [me_obj(c["sub"])]
    if "start" in c:
        args.append(me_obj(c["start"]))
        if "end" in c:
            args.append(me_obj(c["end"]))
    return getattr(s_of(c["s"]), c["op"])(*args)


@gen("meth", 3)
def gen_meth_removeaffix(rng):
    s = me_str(rng)
    if rng.random() < 0.9:
        affix = {"t": "str", "s": me_affix(rng, s)}
    else:
        affix = rng.choice([{"t": "int", "v": 1}, {"t": "none"}, {"t": "other", "tp": me_other_tp(rng)}])
    return {"mod": "unicodeobj", "fn": "meth_removeaffix", "s": s, "affix": affix,
            "op": rng.choice(["removeprefix", "removesuffix"])}


@run("meth_removeaffix")
def run_meth_removeaffix(c):
    return cps_of(getattr(s_of(c["s"]), c["op"])(me_obj(c["affix"])))


_ME_TAILMATCH = ctypes.pythonapi.PyUnicode_Tailmatch
_ME_TAILMATCH.argtypes = [ctypes.py_object, ctypes.py_object, ctypes.c_ssize_t, ctypes.c_ssize_t,
                          ctypes.c_int]
_ME_TAILMATCH.restype = ctypes.c_ssize_t


@gen("meth", 3)
def gen_meth_tailmatch(rng):
    s = me_str(rng)
    odd = lambda: rng.choice([{"t": "int", "v": 3}, {"t": "none"}, {"t": "other", "tp": me_other_tp(rng)},
                              {"t": "other", "tp": rng.choice(sorted(ME_MODN))}])
    a = {"t": "str", "s": s} if rng.random() < 0.95 else odd()
    b = {"t": "str", "s": me_affix(rng, s)} if rng.random() < 0.95 else odd()
    return {"mod": "unicodeobj", "fn": "meth_tailmatch", "str": a, "sub": b,
            "start": me_ssize(rng), "end": me_ssize(rng), "dir": rng.choice([1, -1, 0, 2])}


@run("meth_tailmatch")
def run_meth_tailmatch(c):
    return _ME_TAILMATCH(me_obj(c["str"]), me_obj(c["sub"]), c["start"], c["end"], c["dir"])


@gen("meth", 5)
def gen_meth_slice(rng):
    s = me_str(rng)
    form = rng.choice(["binary", "binary", "subscript", "index"])
    c = {"mod": "unicodeobj", "fn": "meth_slice", "form": form, "s": s,
         "a": me_index_arg(rng, len(s) + 2)}
    if form != "index":
        c["b"] = me_index_arg(rng, len(s) + 2)
    if form == "subscript":
        c["c"] = {"t": "none"} if rng.random() < 0.3 else me_index_arg(rng, 3)
    return c


def me_binary_slice(s, a, b):
    return s[a:b]  # BINARY_SLICE, which runs _PyUnicode_BinarySlice for an exact str


@run("meth_slice")
def run_meth_slice(c):
    s = s_of(c["s"])
    a = me_obj(c["a"])
    if c["form"] == "binary":
        return cps_of(me_binary_slice(s, a, me_obj(c["b"])))
    if c["form"] == "subscript":
        return cps_of(s[slice(a, me_obj(c["b"]), me_obj(c["c"]))])
    return cps_of(s[a])


@gen("meth", 4)
def gen_meth_partition(rng):
    s = me_str(rng)
    r = rng.random()
    if r < 0.85:
        sep = {"t": "str", "s": me_affix(rng, s)}
    elif r < 0.92:
        sep = {"t": "str", "s": s + me_str(rng, 2)}
    else:
        sep = rng.choice([{"t": "int", "v": 1}, {"t": "none"}, {"t": "other", "tp": "bytes"},
                          {"t": "other", "tp": me_other_tp(rng)}, {"t": "other", "tp": rng.choice(sorted(ME_MODN))}])
    return {"mod": "unicodeobj", "fn": "meth_partition", "s": s, "sep": sep,
            "op": rng.choice(["partition", "rpartition"])}


@run("meth_partition")
def run_meth_partition(c):
    return [cps_of(x) for x in getattr(s_of(c["s"]), c["op"])(me_obj(c["sep"]))]


def me_width_value(a):
    if a["t"] == "int":
        return a["v"]
    if a["t"] == "index" and "ok" in a["r"]:
        return a["r"]["ok"]
    return 0

# ==== end str method slice ====


# ==== Python/codecs.c and Modules/_codecsmodule.c (fn names codecs_*) ====

def _ucn_getname():
    """`ucnhash_capi->getname(c, buf, 256, with_alias_and_seq)`, the function namereplace
    calls, reached through the capsule unicodedata exports."""
    import ctypes
    get_ptr = ctypes.pythonapi.PyCapsule_GetPointer
    get_ptr.restype = ctypes.c_void_p
    get_ptr.argtypes = [ctypes.py_object, ctypes.c_char_p]
    ptr = get_ptr(unicodedata._ucnhash_CAPI, b"unicodedata._ucnhash_CAPI")
    proto = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_uint32, ctypes.c_char_p, ctypes.c_int, ctypes.c_int)
    fn = proto(ctypes.c_void_p.from_address(ptr).value)
    buf = ctypes.create_string_buffer(256)

    def getname(c, flag=1):
        return buf.value.decode("ascii") if fn(c, buf, 256, flag) else None
    return getname


CAPI_GETNAME = _ucn_getname()


def capi_names(cps):
    return [[c, None if CAPI_GETNAME(c) is None else cps_of(CAPI_GETNAME(c))] for c in sorted(set(cps))]


class SubEnc(UnicodeEncodeError):
    pass


class SubDec(UnicodeDecodeError):
    pass


class SubTr(UnicodeTranslateError):
    pass


class SubVal(ValueError):
    pass


class MroDropEnc(type):
    """A metaclass whose MRO keeps UnicodeEncodeError but drops its bases."""
    def mro(cls):
        return [cls, UnicodeEncodeError, object]


class MroDropDec(type):
    def mro(cls):
        return [cls, UnicodeDecodeError, BaseException, object]


class MroEnc(UnicodeEncodeError, metaclass=MroDropEnc):
    pass


class MroEncSub(MroEnc):
    """tp_base MroEnc has no BaseException in its MRO, so this class lacks the exception flag."""
    pass


class MroDec(UnicodeDecodeError, metaclass=MroDropDec):
    pass


class CheckRaises(type):
    """A metaclass `__subclasscheck__` that raises: `_PyErr_SetObject` asks it before raising."""
    def __subclasscheck__(cls, sub):
        raise RuntimeError("subclasscheck")


class CheckFalse(type):
    def __subclasscheck__(cls, sub):
        return False


class CheckTrue(type):
    def __subclasscheck__(cls, sub):
        return True


ChkRaiseEnc = CheckRaises("ChkRaiseEnc", (UnicodeEncodeError,), {})
ChkRaiseDec = CheckRaises("ChkRaiseDec", (UnicodeDecodeError,), {})
ChkFalseEnc = CheckFalse("ChkFalseEnc", (UnicodeEncodeError,), {})
ChkFalseDec = CheckFalse("ChkFalseDec", (UnicodeDecodeError,), {})
ChkTrueEnc = CheckTrue("ChkTrueEnc", (UnicodeEncodeError,), {})
ChkTrueDec = CheckTrue("ChkTrueDec", (UnicodeDecodeError,), {})


def ch_subcheck(cls):
    """What `issubclass(cls, cls)` does, as the model's oracle sees it."""
    m = type(cls)
    if m is CheckRaises:
        return {"t": "raise"}
    if m is CheckFalse:
        return {"t": "false"}
    return {"t": "true"}


def fqn(t):
    """`PyType_GetFullyQualifiedName`, which `%T` prints: no module for builtins and __main__."""
    return t.__qualname__ if t.__module__ in ("builtins", "__main__") else f"{t.__module__}.{t.__qualname__}"


CH_KINDS = {
    "enc": UnicodeEncodeError, "dec": UnicodeDecodeError, "tr": UnicodeTranslateError,
    "subenc": SubEnc, "subdec": SubDec, "subtr": SubTr,
    "uerr": UnicodeError, "value": ValueError, "subval": SubVal, "int": int, "strobj": str,
    "mroenc": MroEnc, "mroencsub": MroEncSub, "mrodec": MroDec,
    "chkraiseenc": ChkRaiseEnc, "chkraisedec": ChkRaiseDec, "chkfalseenc": ChkFalseEnc,
    "chkfalsedec": ChkFalseDec, "chktrueenc": ChkTrueEnc, "chktruedec": ChkTrueDec,
}
CH_HANDLERS = ["strict", "ignore", "replace", "xmlcharrefreplace", "backslashreplace", "namereplace",
               "surrogatepass", "surrogateescape"]
CH_CHARS = [0x0, 0x9, 0x26, 0x41, 0x5c, 0x7a, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x3400, 0x4e00, 0xac00,
            0x20ac, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdc7f, 0xdc80, 0xdcff, 0xdd00, 0xdfff, 0xe000,
            0xfffd, 0xffff, 0x10000, 0x1f600, 0xe0100, 0xf0000, 0xf0001, 0xf00ff, 0xf01d8, 0xf0200,
            0xf0300, 0xf03a0, 0x10ffff, 9999, 99999, 999999]
CH_BYTES = [0x00, 0x41, 0x5c, 0x7f, 0x80, 0x9f, 0xa0, 0xb0, 0xbf, 0xc0, 0xd8, 0xdc, 0xdf, 0xe0, 0xed,
            0xef, 0xff]
CH_SURR = [0xd800, 0xdbff, 0xdc00, 0xdc80, 0xdcff, 0xdfff]
CH_ENCODINGS = ["utf-8", "UTF8", "utf_8", "utf8", "Utf-8", "cp65001", "CP65001", "utf-16", "utf-16-le",
                "UTF-16BE", "utf_16_le", "utf16le", "utf16-be", "utf-16-", "utf-16-l", "utf-16-lex",
                "utf-16-xe", "utf-32", "utf-32-be", "utf32LE", "utf_32-le", "utf-32-", "utf", "u", "",
                "utf-8\x00junk", "utf-16\x00be", "utf-8-sig", "utf-7", "ascii", "latin-1", "utf-\ud800",
                "\ud800", "utf-16-\xe9e", "\xfctf-8", "utf--8", "utf-1", "utf-3", "utf-16-be\x00",
                "utf-32le", "utf-32_BE"]


def ch_spelling(rng):
    """A name from the grammar get_standard_encoding_impl accepts (codecs.c:1148-1206), or one edit
    away from it: the case of each letter, the separators, the suffix, cp65001."""
    if rng.random() < 0.1:
        s = rng.choice(["cp65001", "CP65001", "Cp65001", "cp6500", "cp650011", "cp65001-", "cp_65001"])
    else:
        s = "".join(rng.choice([ch, ch.upper()]) for ch in "utf") + rng.choice(["", "-", "_"])
        s += rng.choice(["8", "16", "32"])
        if not s.endswith("8") and rng.random() < 0.7:
            s += rng.choice(["", "-", "_"]) + rng.choice("bBlL") + rng.choice("eE")
    if rng.random() < 0.35:
        pool = "-_ 8136xbleBLE\x00\xe9\u0130"
        i = rng.randint(0, len(s))
        op = rng.randrange(3)
        if op == 0:
            s = s[:i] + rng.choice(pool) + s[i:]
        elif op == 1 and s:
            i = min(i, len(s) - 1)
            s = s[:i] + s[i + 1:]
        elif s:
            i = min(i, len(s) - 1)
            s = s[:i] + rng.choice(pool) + s[i + 1:]
    return cps_of(s)


def ch_rand_enc(rng):
    r = rng.random()
    if r < 0.45:
        return cps_of(rng.choice(CH_ENCODINGS))
    if r < 0.8:
        return ch_spelling(rng)
    return cps_of("".join(rng.choice("utfUTF-_81632lebLEB\x00\xe9") for _ in range(rng.randint(0, 9))))


def ch_surr_bytes(rng):
    """A surrogate as one of the five encodings writes it, or a near miss."""
    c = rng.choice(CH_SURR + [0xd7ff, 0xe000, 0x41])
    form = rng.choice(["utf-8", "utf-16-le", "utf-16-be", "utf-32-le", "utf-32-be"])
    b = list(chr(c).encode(form, "surrogatepass"))
    if rng.random() < 0.15 and b:
        b[rng.randrange(len(b))] ^= rng.choice([0x01, 0x40, 0x80])
    return b


def ch_str(rng):
    pool = rng.sample(CH_CHARS, rng.choice([1, 2, 4, len(CH_CHARS)]))
    return [rng.choice(pool) for _ in range(rng.randint(0, 7))]


def ch_bytes(rng):
    out = []
    for _ in range(rng.randint(0, 4)):
        out += ch_surr_bytes(rng) if rng.random() < 0.4 else [rng.choice(CH_BYTES)]
    return out


def ch_slot(rng, want):
    r = rng.random()
    if r < 0.82:
        k = want
    elif r < 0.9:
        k = "bytes" if want == "str" else "str"
    else:
        k = rng.choice(["null", "none", "int"])
    if k == "str":
        return {"k": "str", "v": ch_str(rng)}
    if k == "bytes":
        return {"k": "bytes", "v": ch_bytes(rng)}
    return {"k": k}


def ch_pos(rng, n):
    r = rng.random()
    if r < 0.7:
        return rng.randint(-2, n + 2)
    return rng.choice([-2 ** 63, -2 ** 63 + 1, -5, -1, 0, 1, n - 1, n, n + 1, 2 ** 62, 2 ** 63 - 2,
                       2 ** 63 - 1])


@gen("codecs", 10)
def gen_codecs_handler(rng):
    kind = rng.choices(list(CH_KINDS), weights=[6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])[0]
    cls = CH_KINDS[kind]
    obj_type = "bytes" if issubclass(cls, UnicodeDecodeError) else "str"
    c = {"mod": "unicodeobj", "fn": "codecs_handler", "h": rng.choice(CH_HANDLERS), "kind": kind,
         "cls": fqn(cls), "tp": fqn(cls), "mro": [fqn(t) for t in cls.__mro__],
         "flag": bool(cls.__flags__ & (1 << 30)), "repr": repr(cls), "subcheck": ch_subcheck(cls)}
    if obj_type == "str" and rng.random() < 0.5:
        enc = {"k": "str", "v": ch_rand_enc(rng)}
    else:
        enc = {"k": "str", "v": ch_rand_enc(rng)} if rng.random() < 0.85 else \
            ch_slot(rng, rng.choice(["bytes", "null", "none"]))
    obj = ch_slot(rng, obj_type)
    if obj_type == "bytes" and obj["k"] == "bytes" and rng.random() < 0.5:
        # one surrogate in a chosen encoding, so surrogatepass has something to find
        obj = {"k": "bytes", "v": [rng.choice(CH_BYTES) for _ in range(rng.randint(0, 2))] + ch_surr_bytes(rng)
               + [rng.choice(CH_BYTES) for _ in range(rng.randint(0, 2))]}
    if obj_type == "str" and obj["k"] == "str" and rng.random() < 0.4:
        obj["v"] = obj["v"] + [rng.choice(CH_SURR) for _ in range(rng.randint(1, 3))]
    start = None
    if c["h"] == "surrogatepass" and obj_type == "bytes" and rng.random() < 0.6:
        # a surrogate at start, in the encoding the exception names
        form = rng.choice(["utf-8", "utf-16-le", "utf-16-be", "utf-32-le", "utf-32-be"])
        pre = [rng.choice(CH_BYTES) for _ in range(rng.randint(0, 2))]
        b = list(chr(rng.choice(CH_SURR + [0xe000])).encode(form, "surrogatepass"))
        obj = {"k": "bytes", "v": pre + b + [rng.choice(CH_BYTES) for _ in range(rng.randint(0, 2))]}
        names = {"utf-8": ["utf-8", "UTF8", "cp65001"], "utf-16-le": ["utf-16", "utf_16_LE", "utf16le"],
                 "utf-16-be": ["utf-16-be", "UTF16BE"], "utf-32-le": ["utf-32", "utf-32le"],
                 "utf-32-be": ["utf-32-be", "Utf_32_bE"]}[form]
        enc = {"k": "str", "v": cps_of(rng.choice(names))}
        start = len(pre)
    if c["h"] == "surrogateescape" and obj_type == "str" and rng.random() < 0.4:
        obj = {"k": "str", "v": [rng.randint(0xdc78, 0xdd02) for _ in range(rng.randint(0, 5))]}
    if c["h"] == "surrogatepass" and obj_type == "str" and rng.random() < 0.4:
        obj = {"k": "str", "v": [rng.choice(CH_SURR + [0xe000]) for _ in range(rng.randint(0, 5))]}
        enc = {"k": "str", "v": cps_of(rng.choice(CH_ENCODINGS[:22])) if rng.random() < 0.5 else ch_spelling(rng)}
    n = len(obj.get("v", []))
    c.update({"encoding": enc, "object": obj, "start": ch_pos(rng, n) if start is None else start,
              "end": ch_pos(rng, n)})
    c["names"] = capi_names(obj["v"]) if obj["k"] == "str" else []
    return c


def ch_set(e, attr, slot):
    k = slot["k"]
    if k == "null":
        delattr(e, attr)
    elif k == "str":
        setattr(e, attr, s_of(slot["v"]))
    elif k == "bytes":
        setattr(e, attr, bytes(slot["v"]))
    elif k == "none":
        setattr(e, attr, None)
    else:
        setattr(e, attr, 5)


def ch_build(c):
    cls = CH_KINDS[c["kind"]]
    if issubclass(cls, UnicodeEncodeError):
        e = cls("ascii", "x", 0, 1, "r")
    elif issubclass(cls, UnicodeDecodeError):
        e = cls("ascii", b"x", 0, 1, "r")
    elif issubclass(cls, UnicodeTranslateError):
        e = cls("x", 0, 1, "r")
    elif cls is int:
        return 5
    elif cls is str:
        return "abc"
    else:
        return cls("x")
    ch_set(e, "encoding", c["encoding"])
    ch_set(e, "object", c["object"])
    e.start = c["start"]
    e.end = c["end"]
    return e


@run("codecs_handler")
def run_codecs_handler(c):
    import codecs
    e = ch_build(c)
    h = codecs.lookup_error(c["h"])
    try:
        rep, pos = h(e)
    except:  # noqa: E722 -- a class with a custom mro() may be no Exception
        x = sys.exc_info()[1]
        if x is e:
            return {"raised": "self"}
        if any("Normalization failed" in n for n in getattr(x, "__notes__", [])):
            return {"raised": "normalize"}
        return {"raised": type(x).__name__, "msg": str(x)}
    if isinstance(rep, str):
        return {"rep": ["str", cps_of(rep)], "pos": pos}
    return {"rep": ["bytes", list(rep)], "pos": pos}


@gen("codecs", 2)
def gen_codecs_ucs1_encode(rng):
    s = ch_str(rng)
    return {"mod": "unicodeobj", "fn": "codecs_ucs1_encode", "s": s, "limit": rng.choice([128, 256]),
            "h": rng.choice(CH_HANDLERS), "names": capi_names(s)}


@run("codecs_ucs1_encode")
def run_codecs_ucs1_encode(c):
    return list(s_of(c["s"]).encode("ascii" if c["limit"] == 128 else "latin-1", c["h"]))


# -- the registry: search functions, lookup, encode/decode, the C API, error handlers --

REG_NAMES = ["", "a", "B c", "x-Y_z", "\xc9t\xe9", "a b-C", "Q", "longname" * 30, "€€" * 120]


def reg_names(rng, tag):
    """A few names under the case's tag, so no other case's cache entries interfere."""
    out = []
    for _ in range(rng.randint(1, 3)):
        n = tag + rng.choice(REG_NAMES)
        if rng.random() < 0.3:
            n = n.upper()
        out.append(n)
    return out


def reg_norm(name):
    """normalizestring, for the generator only: which normalized name a rule answers."""
    return "".join("-" if ch == " " else (ch.lower() if ch.isascii() else ch) for ch in name)


def reg_ret(rng, ninfo):
    r = rng.random()
    if r < 0.35 and ninfo:
        return {"t": "info", "i": rng.randrange(ninfo)}
    if r < 0.7:
        return {"t": "none"}
    if r < 0.85:
        return {"t": "bad", "form": rng.randrange(4)}
    return {"t": "raise"}


def reg_ops(rng, nfuncs):
    if rng.random() < 0.8:
        return []
    return [{"t": rng.choice(["reg", "unreg", "unreg"]), "f": rng.randrange(nfuncs)} for _ in range(rng.randint(1, 3))]


def reg_coder(rng):
    r = rng.random()
    if r < 0.45:
        return {"t": "nargs"}
    if r < 0.75:
        v = rng.choice([{"k": "bytes", "v": [120, 255]}, {"k": "str", "v": [233]}, {"k": "bytearray", "v": [1]},
                        {"k": "int", "v": 7}, {"k": "obj", "n": rng.choice(REG_OBJ_NAMES)}])
        return {"t": "pair", "v": v}
    if r < 0.85:
        return {"t": "bad", "form": rng.randrange(3)}
    if r < 0.93:
        return {"t": "echo"}
    return {"t": "raise"}


@gen("codecs", 6)
def gen_codecs_registry(rng):
    tag = "uoc" + "".join(rng.choice("abcdefghij") for _ in range(10))
    names = reg_names(rng, tag) + [tag + "nope"]
    ncoders = rng.randint(1, 4)
    coders = [reg_coder(rng) for _ in range(ncoders)]
    ninfo = rng.randint(0, 3)
    infos = []
    for _ in range(ninfo):
        kind = rng.choice(["ci", "ci", "ci", "tuple", "sub", "cird", "cire"])
        info = {"kind": kind, "items": [rng.randrange(ncoders) for _ in range(4)]}
        if kind in ("ci", "cird", "cire"):
            info["ie"] = rng.choice([None, rng.randrange(ncoders)])
            info["id"] = rng.choice([None, rng.randrange(ncoders)])
            info["text"] = rng.choice([None, None, True, False, False, "raise"])
        infos.append(info)
    nfuncs = rng.randint(1, 3)
    funcs = []
    for _ in range(nfuncs):
        rules = [[cps_of(reg_norm(n)), reg_ret(rng, ninfo), reg_ops(rng, nfuncs)]
                 for n in rng.sample(names, rng.randint(0, len(names)))]
        funcs.append({"rules": rules, "default": {"t": "none"} if rng.random() < 0.8 else reg_ret(rng, ninfo),
                      "dops": reg_ops(rng, nfuncs)})
    steps = []
    for f in range(nfuncs):
        if rng.random() < 0.85:
            steps.append({"t": "register", "f": f})
    for _ in range(rng.randint(1, 7)):
        r = rng.random()
        name = cps_of(rng.choice(names))
        if rng.random() < 0.2:
            # io.TextIOWrapper: _PyCodec_LookupTextEncoding, then _PyCodecInfo_GetIncrementalDecoder
            # and _PyCodecInfo_GetIncrementalEncoder with errors (codecs.c:336-348)
            steps.append({"t": "textio", "name": name, "errors": cps_of(rng.choice(["strict", "uoc\xe9", tag]))})
            continue
        if r < 0.25:
            steps.append({"t": "lookup", "name": name})
        elif r < 0.35:
            steps.append({"t": rng.choice(["register", "unregister"]), "f": rng.randrange(nfuncs)})
        elif r < 0.38:
            steps.append({"t": "register", "bad": True})
        elif r < 0.55:
            steps.append({"t": rng.choice(["encode", "decode"]), "name": name,
                          "errors": rng.choice([None, cps_of("strict"), cps_of("uoc\xe9")])})
        elif r < 0.68:
            steps.append({"t": rng.choice(["strencode", "bytesdecode"]), "name": name,
                          "errors": rng.choice([None, cps_of("strict")])})
        elif r < 0.73:
            steps.append({"t": "known", "name": name})
        elif r < 0.79:
            steps.append({"t": "pyget", "which": rng.choice(["encoder", "decoder", "incenc", "incdec", "reader",
                                                             "writer"]),
                          "name": name, "errors": rng.choice([None, cps_of("strict")])})
        elif r < 0.85:
            steps.append({"t": "capi", "which": rng.choice(["Encoder", "Decoder", "IncrementalEncoder",
                                                            "IncrementalDecoder", "StreamReader", "StreamWriter"]),
                          "name": name, "errors": rng.choice([None, cps_of("strict")])})
        else:
            en = rng.choice(["strict", "ignore", tag, tag + "h", "\xe9" * 250 + tag])
            steps.append({"t": rng.choice(["regerr", "lookuperr", "unregerr"]), "name": en,
                          "h": rng.choice([0, 1, "bad"])})
    return {"mod": "unicodeobj", "fn": "codecs_registry", "tag": tag, "coders": coders, "infos": infos,
            "funcs": funcs, "steps": steps}


class RegBadBool:
    def __bool__(self):
        raise ValueError("bad bool")


class RegTupleSub(tuple):
    pass


# The model's tp_name of a tuple subclass is "CodecInfo" (Val.tpName); TextIOWrapper's
# AttributeError on a missing incremental attribute prints it.
RegTupleSub.__name__ = RegTupleSub.__qualname__ = "CodecInfo"


def _reg_ci_raising(attr):
    import codecs

    class C(codecs.CodecInfo):
        def __getattribute__(self, n):
            if n == attr:
                raise KeyError("gotcha")
            return object.__getattribute__(self, n)
    C.__name__ = C.__qualname__ = "CodecInfo"
    return C


REG_CI_RAISE = {"cird": _reg_ci_raising("incrementaldecoder"), "cire": _reg_ci_raising("incrementalencoder")}


# Classes of a coder's result: tp_name past the %.400s cut of "encoder returned '%.400s'", ASCII or
# with a 2- or 4-byte character straddling byte 400 (dropped), or a 3-byte one ending there (kept).
REG_OBJ_NAMES = ["Rx", "R" * 450, "R" * 399 + "\u00e9" + "S", "R" * 398 + "\U0001f600" + "S" * 10,
                 "R" * 397 + "\u20ac" + "S" * 5]
REG_OBJ_CLS = {n: type(n, (), {}) for n in REG_OBJ_NAMES}


def reg_val(v):
    k = v["k"]
    return {"bytes": lambda: bytes(v["v"]), "str": lambda: s_of(v["v"]), "bytearray": lambda: bytearray(v["v"]),
            "int": lambda: v["v"], "obj": lambda: REG_OBJ_CLS[v["n"]]()}[k]()


@run("codecs_registry")
def run_codecs_registry(c):
    import codecs
    import ctypes
    import _codecs
    import warnings
    ids = []  # (object, id): the identities the model knows

    def make_coder(spec):
        def coder(*args):
            t = spec["t"]
            if t == "nargs":
                return len(args)
            if t == "pair":
                return (reg_val(spec["v"]), 0)
            if t == "bad":
                return ["x", (1,), (1, 2, 3)][spec["form"]]
            if t == "echo":
                raise ValueError("args:" + ",".join(a if type(a) is str else "?" for a in args))
            raise ValueError("boom")
        return coder
    coders = [make_coder(s) for s in c["coders"]]
    for i, f in enumerate(coders):
        ids.append((f, 200 + i))
    infos = []
    for i, info in enumerate(c["infos"]):
        items = [coders[j] for j in info["items"]]
        if info["kind"] in ("ci", "cird", "cire"):
            text = info["text"]
            kw = {} if text is None else {"_is_text_encoding": RegBadBool() if text == "raise" else text}
            obj = REG_CI_RAISE.get(info["kind"], codecs.CodecInfo)(*items, incrementalencoder=None if info["ie"] is None else coders[info["ie"]],
                                   incrementaldecoder=None if info["id"] is None else coders[info["id"]],
                                   name=c["tag"], **kw)
        elif info["kind"] == "tuple":
            obj = tuple(items)
        else:
            obj = RegTupleSub(items)
        infos.append(obj)
        ids.append((obj, 100 + i))
    funcs = []
    live = [True]
    nreg = [0]  # registrations made, so the cleanup can undo every one

    def reg(f):
        codecs.register(f)
        nreg[0] += 1

    def run_ops(ops):
        for op in ops:
            (reg if op["t"] == "reg" else codecs.unregister)(funcs[op["f"]])

    def ret(r):
        t = r["t"]
        if t == "none":
            return None
        if t == "info":
            return infos[r["i"]]
        if t == "bad":
            return [(1, 2, 3), (1, 2, 3, 4, 5), [1, 2, 3, 4], "x"][r["form"]]
        raise ValueError("search failed")

    def make_search(spec):
        def search(name):
            if not live[0]:
                return None
            for rn, r, ops in spec["rules"]:
                if name == s_of(rn):
                    run_ops(ops)
                    return ret(r)
            run_ops(spec["dops"])
            return ret(spec["default"])
        return search
    for i, spec in enumerate(c["funcs"]):
        funcs.append(make_search(spec))
        ids.append((funcs[-1], 1 + i))
    handlers = [lambda e: ("", e.end), lambda e: ("?", e.end)]
    for i, h in enumerate(handlers):
        ids.append((h, 300 + i))

    def enc(v):
        for o, i in ids:
            if v is o:
                return {"id": i}
        if v is None:
            return {"none": 1}
        if isinstance(v, bool):
            return {"int": int(v)}
        if isinstance(v, int):
            return {"int": v}
        if type(v) is str:
            return {"str": cps_of(v)}
        if type(v) is bytes:
            return {"bytes": list(v)}
        if type(v) is bytearray:
            return {"bytearray": list(v)}
        return {"other": type(v).__name__}

    def opt(x):
        return None if x is None else s_of(x)

    api = ctypes.pythonapi
    out = []
    saved = {n: codecs.lookup_error(n) for n in ("strict", "ignore")}
    # a clean cache: unregistering a registered function clears it
    probe = lambda name: None
    codecs.register(probe)
    codecs.unregister(probe)
    try:
        for st in c["steps"]:
            t = st["t"]
            try:
                if t == "register":
                    r = codecs.register(5) if st.get("bad") else reg(funcs[st["f"]])
                elif t == "unregister":
                    r = codecs.unregister(funcs[st["f"]])
                elif t == "lookup":
                    r = codecs.lookup(s_of(st["name"]))
                elif t in ("encode", "decode"):
                    f = codecs.encode if t == "encode" else codecs.decode
                    args = {"encoding": s_of(st["name"])}
                    if st["errors"] is not None:
                        args["errors"] = s_of(st["errors"])
                    r = f("abc", **args)
                elif t in ("strencode", "bytesdecode"):
                    with warnings.catch_warnings():
                        warnings.simplefilter("ignore")
                        if t == "strencode":
                            r = "abc".encode(s_of(st["name"]), *([] if st["errors"] is None else [s_of(st["errors"])]))
                        else:
                            r = b"abc".decode(s_of(st["name"]), *([] if st["errors"] is None else [s_of(st["errors"])]))
                elif t == "known":
                    fn = api.PyCodec_KnownEncoding
                    fn.restype, fn.argtypes = ctypes.c_int, [ctypes.c_char_p]
                    r = fn(s_of(st["name"]).encode())
                elif t == "capi":
                    w = st["which"]
                    fn = getattr(api, "PyCodec_" + w)
                    fn.restype = ctypes.py_object
                    name = s_of(st["name"]).encode()
                    err = None if st["errors"] is None else s_of(st["errors"]).encode()
                    if w in ("Encoder", "Decoder"):
                        fn.argtypes = [ctypes.c_char_p]
                        r = fn(name)
                    elif w.startswith("Incremental"):
                        fn.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
                        r = fn(name, err)
                    else:
                        fn.argtypes = [ctypes.c_char_p, ctypes.py_object, ctypes.c_char_p]
                        r = fn(name, b"stream", err)
                elif t == "pyget":
                    w, name = st["which"], s_of(st["name"])
                    eargs = [] if st["errors"] is None else [s_of(st["errors"])]
                    if w == "encoder":
                        r = codecs.getencoder(name)
                    elif w == "decoder":
                        r = codecs.getdecoder(name)
                    elif w in ("incenc", "incdec"):
                        f = (codecs.getincrementalencoder if w == "incenc" else codecs.getincrementaldecoder)(name)
                        r = f(*eargs)
                    else:
                        f = (codecs.getreader if w == "reader" else codecs.getwriter)(name)
                        r = f(b"stream", *eargs)
                elif t == "regerr":
                    r = codecs.register_error(st["name"], 5 if st["h"] == "bad" else handlers[st["h"]])
                elif t == "lookuperr":
                    r = codecs.lookup_error(st["name"])
                elif t == "textio":
                    import io
                    io.TextIOWrapper(io.BytesIO(), encoding=s_of(st["name"]), errors=s_of(st["errors"]))
                    r = None
                else:
                    r = _codecs._unregister_error(st["name"])
                out.append({"ok": enc(r)})
            except Exception as x:
                out.append({"exc": type(x).__name__,
                            "msg": str(x) if t == "textio" or not isinstance(x, AttributeError) else "~",
                            "notes": getattr(x, "__notes__", [])})
    finally:
        live[0] = False
        for f in funcs:
            for _ in range(nreg[0]):
                codecs.unregister(f)
        for name in (c["tag"], c["tag"] + "h", "\xe9" * 250 + c["tag"]):
            _codecs._unregister_error(name)
        for n, h in saved.items():
            codecs.register_error(n, h)
    return out

@gen("codecs", 1)
def gen_codecs_init(rng):
    """The error registry _PyCodec_InitRegistry fills (codecs.c:1564-1695): each function's
    __name__, __doc__ and the METH_O refusals that name it."""
    name = rng.choice(CH_HANDLERS + ["strict_errors", "Strict", "", "surrogatepass ", "uocinitnope"])
    kw = rng.random() < 0.3
    nargs = rng.choice([0, 1, 2] if kw else [0, 2, 3])
    return {"mod": "unicodeobj", "fn": "codecs_init", "name": name, "nargs": nargs, "kw": kw}


@run("codecs_init")
def run_codecs_init(c):
    import codecs
    try:
        h = codecs.lookup_error(c["name"])
    except LookupError as x:
        return {"exc": type(x).__name__, "msg": str(x)}
    try:
        h(*[5] * c["nargs"], **({"x": 1} if c["kw"] else {}))
        call = {"ran": True}
    except TypeError as x:
        call = {"exc": type(x).__name__, "msg": str(x)}
    return {"tp": type(h).__name__, "name": h.__name__, "doc": h.__doc__, "call": call}


@gen("codecs", 2)
def gen_codecs_normalize(rng):
    pool = list("aZ09._- ;#\x00") + ["\xe9", "\u20ac", "\ud800", "\U0001f600", "\x7f", "\t"]
    s = "".join(rng.choice(pool) for _ in range(rng.randint(0, 9)))
    return {"mod": "unicodeobj", "fn": "codecs_normalize", "s": cps_of(s)}


@run("codecs_normalize")
def run_codecs_normalize(c):
    import _codecs
    return cps_of(_codecs._normalize_encoding(s_of(c["s"])))


@gen("codecs", 2)
def gen_codecs_escape(rng):
    if rng.random() < 0.5:
        b = [rng.randrange(256) for _ in range(rng.randint(0, 8))]
    else:
        b = list(b"".join(rng.choice([b"\\", b"\\x4", b"\\x41", b"\\n", b"\\'", b"a", b"\\7", b"\\777", b"\\q",
                                       b"\\", b"\\xzz", b"\xff"]) for _ in range(rng.randint(0, 5))))
    return {"mod": "unicodeobj", "fn": "codecs_escape", "b": b, "enc": rng.random() < 0.5,
            "errors": rng.choice([None, "strict", "ignore", "replace", "bogus"])}


@run("codecs_escape")
def run_codecs_escape(c):
    import codecs
    import warnings
    if c["enc"]:
        r, n = codecs.escape_encode(bytes(c["b"]))
    else:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            r, n = codecs.escape_decode(bytes(c["b"]), c["errors"])
    return [list(r), n]

# ==== end codecs.c ====


# ==== Lib/codecs.py base classes and helpers (fn names codecspy_*) ====
# Values travel as {"t": kind, ...}. User objects ("obj", id 100 + index into the case's "objs")
# are CpUO instances driven by their spec; their iterators are CpIt. The model's hooks read the
# same specs (lean/PyLean/UnicodeObj/CodecsPyDiff.lean).


class CpUO:
    def __init__(self, spec, oid):
        self.spec = spec
        self.oid = oid

    def _do(self, key):
        r = self.spec[key]
        if "raise" in r:
            raise ValueError(r["raise"])
        return cp_dec(r["v"], self._objs)

    def __add__(self, o):
        return self._do("add")

    def __radd__(self, o):
        return self._do("radd")

    def __index__(self):
        return self._do("index")

    def __bool__(self):
        return self._do("bool")

    def __str__(self):
        return self._do("str")

    def __getitem__(self, k):
        return self._do("getitem")

    def __iter__(self):
        r = self.spec["iter"]
        if "raise" in r:
            raise ValueError(r["raise"])
        return CpIt([cp_dec(v, self._objs) for v in r["items"]], r.get("end"))

    def __hash__(self):
        r = self.spec["hash"]
        if r == "type":
            raise TypeError("cp hash")
        if r == "value":
            raise ValueError("cp hash")
        return self.spec.get("hv", 7)

    def __eq__(self, o):
        # Without an "eq" spec, identity; with one, the next answer of its script ("t", "f",
        # "raise"), counted per object (CodecsPyDiff.uoEq).
        sp = self.spec.get("eq")
        if sp is None:
            return self is o
        n = self.__dict__.get("_eqn", 0)
        self._eqn = n + 1
        r = sp["seq"][n] if n < len(sp["seq"]) else sp["d"]
        if r == "raise":
            raise ValueError("cp eq")
        return r == "t"

    def items(self):
        return self._do("items")


class CpIt:
    def __init__(self, items, end):
        self.items = list(items)
        self.end = end

    def __iter__(self):
        return self

    def __next__(self):
        if self.items:
            return self.items.pop(0)
        if self.end is not None:
            raise ValueError(self.end)
        raise StopIteration


def cp_dec(j, objs):
    t = j["t"]
    if t == "none":
        return None
    if t == "true":
        return True
    if t == "false":
        return False
    if t == "int":
        return j["v"]
    if t == "str":
        return s_of(j["v"])
    if t == "bytes":
        return bytes(j["v"])
    if t == "ba":
        return bytearray(j["v"])
    if t == "tuple":
        return tuple(cp_dec(v, objs) for v in j["v"])
    if t == "obj":
        return objs[j["id"] - 100]
    raise AssertionError(t)


def cp_enc(v):
    import codecs
    if v is None:
        return {"t": "none"}
    if v is True:
        return {"t": "true"}
    if v is False:
        return {"t": "false"}
    if type(v) is int:
        return {"t": "int", "v": v}
    if type(v) is str:
        return {"t": "str", "v": cps_of(v)}
    if type(v) is bytes:
        return {"t": "bytes", "v": list(v)}
    if type(v) is bytearray:
        return {"t": "ba", "v": list(v)}
    if type(v) is tuple:
        return {"t": "tuple", "v": [cp_enc(x) for x in v]}
    if isinstance(v, CpUO):
        return {"t": "obj", "id": v.oid}
    if isinstance(v, tuple):
        return {"t": "tsub", "v": [cp_enc(x) for x in v]}
    return {"t": "other", "tp": type(v).__name__}


def cp_objs(specs):
    objs = []
    for i, s in enumerate(specs):
        o = CpUO(s, 100 + i)
        objs.append(o)
    for o in objs:
        o._objs = objs
    return objs


def cp_res(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def cp_rand_obj_spec(rng, nobj):
    def leaf():
        return cp_leaf(rng, nobj, user=False)

    def act(gen):
        return {"raise": rng.choice(["a", "b"])} if rng.random() < 0.2 else {"v": gen()}
    return {
        "add": act(leaf), "radd": act(leaf),
        "index": act(lambda: {"t": "int", "v": rng.choice([-3, -1, 0, 1, 2, 5, 2 ** 70])}),
        "bool": act(lambda: {"t": rng.choice(["true", "false"])}),
        "str": act(lambda: {"t": "str", "v": cps_of(rng.choice(["", "s", "\xe9x"]))}),
        "getitem": act(leaf),
        "iter": ({"raise": "it"} if rng.random() < 0.15 else
                 {"items": [leaf() for _ in range(rng.randint(0, 4))],
                  "end": rng.choice([None, None, "stop"])}),
        "hash": rng.choice(["ok", "ok", "type", "value"]),
        "items": act(lambda: cp_pairs(rng, nobj)),
    }


def cp_leaf(rng, nobj, user=True, kinds=None):
    k = rng.choice(kinds or ["none", "int", "str", "str", "bytes", "bytes", "ba", "tuple", "true", "false"]
                   + (["obj"] if user and nobj else []))
    if k == "int":
        return {"t": "int", "v": rng.choice([-2, -1, 0, 1, 2, 3, 7, 2 ** 64])}
    if k == "str":
        return {"t": "str", "v": cps_of("".join(rng.choice("ab\xe9€") for _ in range(rng.randint(0, 4))))}
    if k in ("bytes", "ba"):
        return {"t": k, "v": [rng.choice([0, 97, 98, 255]) for _ in range(rng.randint(0, 4))]}
    if k == "tuple":
        return {"t": "tuple", "v": [cp_leaf(rng, 0, False, ["int", "str", "none"])
                                    for _ in range(rng.choice([0, 1, 2, 2, 3]))]}
    if k == "obj":
        return {"t": "obj", "id": 100 + rng.randrange(nobj)}
    return {"t": k}


def cp_pairs(rng, nobj):
    """An items() result: a tuple of pairs, some malformed."""
    out = []
    for _ in range(rng.randint(0, 5)):
        r = rng.random()
        if r < 0.75:
            out.append({"t": "tuple", "v": [cp_leaf(rng, nobj, kinds=["int", "str"]),
                                            cp_leaf(rng, nobj, kinds=["int", "int", "str", "none", "ba", "obj"]
                                                    if nobj else ["int", "int", "str", "none", "ba"])]})
        else:
            out.append(cp_leaf(rng, nobj))
    return {"t": "tuple", "v": out}


@gen("codecspy", 3)
def gen_codecspy_info(rng):
    nobj = rng.randint(0, 2)
    objs = [cp_rand_obj_spec(rng, nobj) for _ in range(nobj)]
    args = [cp_leaf(rng, nobj, kinds=["none", "int", "str", "obj"] if nobj else ["none", "int", "str"])
            for _ in range(7)]
    text = rng.choice([None, None, {"t": "none"}, {"t": "false"}, {"t": "true"}, {"t": "int", "v": 0},
                       {"t": "str", "v": []}])
    return {"mod": "unicodeobj", "fn": "codecspy_info", "objs": objs,
            "cls": rng.choice(["ci", "ci", "sub", "subiter", "tuple", "int", "five", "slotted", "raw",
                               "meta", "none", "plain", "stime", "vinfo", "flags", "nt", "nts"]
                              + CP_SET_KINDS * 2),
            "module": rng.choice(["m", "m", "int"]), "args": args, "text": text,
            "iter": {"items": [cp_leaf(rng, nobj) for _ in range(rng.randint(0, 9))],
                     "end": rng.choice([None, None, "stop"])}}


CP_SET_KINDS = ["ro", "roi", "data", "alldata", "dictdata", "raisedata", "setattr", "setattrraise"]


def cp_set_classes(log):
    """Classes whose stores take the other paths of _PyObject_GenericSetAttrWithDict."""
    import codecs

    class D:
        def __get__(self, o, t=None):
            return 0

        def __set__(self, o, v):
            log.append(["set", cp_enc(v)])

    class R:
        def __set__(self, o, v):
            log.append(["snap", [[k, cp_enc(x)] for k, x in vars(o).items()]])
            raise ValueError("descr")

    class RO(tuple):
        __slots__ = ()

        def name(self):
            pass

    class ROI(tuple):
        __slots__ = ()
        name = 5

    class TD(tuple):
        __slots__ = ()
        name = D()

    class E(tuple):
        __slots__ = ()
        _is_text_encoding = 3

    class AllData(E):
        __slots__ = ()
        name = D()
        encode = D()
        decode = D()
        incrementalencoder = D()
        incrementaldecoder = D()
        streamwriter = D()
        streamreader = D()

    class DictData(codecs.CodecInfo):
        encode = D()
        decode = 7

    class RaiseData(codecs.CodecInfo):
        decode = R()

    class SA(tuple):
        __slots__ = ()

        def __setattr__(self, n, v):
            log.append([n, cp_enc(v)])

    class SAR(tuple):
        __slots__ = ()

        def __setattr__(self, n, v):
            log.append([n, cp_enc(v)])
            if n == "decode":
                raise ValueError("sa")
    return {"ro": RO, "roi": ROI, "data": TD, "alldata": AllData, "dictdata": DictData,
            "raisedata": RaiseData, "setattr": SA, "setattrraise": SAR}


@run("codecspy_info")
def run_codecspy_info(c):
    import codecs
    objs = cp_objs(c["objs"])
    args = [cp_dec(a, objs) for a in c["args"]]
    it = c["iter"]
    if c["cls"] in CP_SET_KINDS:
        log = []
        cls = cp_set_classes(log)[c["cls"]]
        kw = {} if c["text"] is None else {"_is_text_encoding": cp_dec(c["text"], objs)}
        try:
            obj = codecs.CodecInfo.__new__(cls, *args, **kw)
            d = getattr(obj, "__dict__", {})
            res = {"ok": [cp_enc(x) for x in tuple.__iter__(obj)] + [[[k, cp_enc(v)] for k, v in d.items()]]}
        except Exception as e:
            res = {"exc": type(e).__name__, "msg": str(e)}
        return {"new": res, "log": log}

    class Sub(codecs.CodecInfo):
        pass

    class SubIter(codecs.CodecInfo):
        def __iter__(self):
            return CpIt([cp_dec(v, objs) for v in it["items"]], it["end"])

    class Slotted(tuple):
        __slots__ = ()

    for k in (Sub, SubIter):
        k.__qualname__ = k.__name__
        if c["module"] == "int":
            k.__module__ = 5
        else:
            k.__module__ = "m"
    class Plain(tuple):
        pass

    import collections
    import time
    NT = collections.namedtuple("NT", "a b c d")

    class NTS(NT):
        pass
    cls = {"ci": codecs.CodecInfo, "sub": Sub, "subiter": SubIter, "tuple": tuple, "int": int, "five": 5,
           "slotted": Slotted, "raw": codecs.CodecInfo, "meta": type, "none": None, "plain": Plain,
           "stime": time.struct_time, "vinfo": type(sys.version_info), "flags": type(sys.flags),
           "nt": NT, "nts": NTS}[c["cls"]]
    kw = {} if c["text"] is None else {"_is_text_encoding": cp_dec(c["text"], objs)}
    out = {}
    if c["cls"] == "raw":
        obj = tuple.__new__(codecs.CodecInfo, tuple(args[:4]))
        out["new"] = {"ok": [cp_enc(x) for x in tuple.__iter__(obj)] + [[]]}
    else:
        try:
            obj = codecs.CodecInfo.__new__(cls, *args, **kw)
            out["new"] = {"ok": [cp_enc(x) for x in tuple.__iter__(obj)]
                          + [[[k, cp_enc(v)] for k, v in vars(obj).items()]]}
        except Exception as e:
            out["new"] = {"exc": type(e).__name__, "msg": str(e)}
            return out
    if not isinstance(obj, codecs.CodecInfo):
        return out
    out["text"] = cp_res(lambda: cp_enc(obj._is_text_encoding))

    def rep():
        r = codecs.CodecInfo.__repr__(obj)
        return cps_of(r.replace("%#x" % id(obj), "0xabc"))
    out["repr"] = cp_res(rep)
    out["gna"] = cp_res(lambda: cp_enc(obj.__getnewargs__()))
    t = tuple(args[:2])
    out["gna_exact"] = codecs.CodecInfo.__getnewargs__(t) is t
    return out


@gen("codecspy", 5)
def gen_codecspy_buf(rng):
    nobj = rng.randint(0, 2)
    objs = [cp_rand_obj_spec(rng, nobj) for _ in range(nobj)]
    dec = rng.random() < 0.5
    calls = []
    for _ in range(4):
        r = rng.random()
        if r < 0.55:
            ret = {"t": "tuple", "v": [cp_leaf(rng, nobj),
                                       rng.choice([{"t": "int", "v": rng.choice([0, 1, 2, -1, -5, 2 ** 64, -2 ** 64])},
                                                   {"t": "none"}, {"t": "true"}, {"t": "str", "v": []},
                                                   cp_leaf(rng, nobj)])]}
        elif r < 0.8:
            ret = cp_leaf(rng, nobj)
        else:
            ret = None
        call = {"ret": ret} if ret is not None else {"raise": "cb"}
        if rng.random() < 0.2:
            call["set"] = cp_leaf(rng, nobj)
        calls.append(call)
    ops = []
    for _ in range(rng.randint(1, 5)):
        k = rng.choice(["code", "code", "code", "getstate", "setstate", "reset"])
        op = {"op": k}
        if k == "code":
            op["input"] = cp_leaf(rng, nobj, kinds=(["bytes", "bytes", "ba", "str", "int", "none", "obj"] if dec
                                                    else ["str", "str", "bytes", "int", "none", "obj"])
                                  if nobj else (["bytes", "bytes", "ba", "str", "int"] if dec
                                                else ["str", "str", "bytes", "int", "none"]))
            op["final"] = rng.choice([None, {"t": "true"}, {"t": "false"}])
        if k == "setstate":
            op["state"] = cp_leaf(rng, nobj)
        ops.append(op)
    return {"mod": "unicodeobj", "fn": "codecspy_buf", "objs": objs, "dec": dec,
            "init": rng.choice(["init", "init", "init", "none", "base"]),
            "errors": cp_leaf(rng, 0, kinds=["str", "none"]), "calls": calls, "ops": ops,
            "clsbuf": rng.random() < 0.15}


@run("codecspy_buf")
def run_codecspy_buf(c):
    import codecs
    objs = cp_objs(c["objs"])
    dec = c["dec"]
    base = codecs.BufferedIncrementalDecoder if dec else codecs.BufferedIncrementalEncoder
    log = []
    calls = c["calls"]

    class K(base):
        def __init__(self, errors):
            if c["init"] == "init":
                base.__init__(self, errors)
            elif c["init"] == "base":
                (codecs.IncrementalDecoder if dec else codecs.IncrementalEncoder).__init__(self, errors)

        def cb(self, data, errors, final):
            n = len(log)
            log.append([cp_enc(data), cp_enc(errors), cp_enc(final)])
            if n >= len(calls):
                raise ValueError("no more")
            call = calls[n]
            if "set" in call:
                self.buffer = cp_dec(call["set"], objs)
            if "raise" in call:
                raise ValueError(call["raise"])
            return cp_dec(call["ret"], objs)
        _buffer_encode = cb
        _buffer_decode = cb
    if c["clsbuf"]:
        K.buffer = "cls"
    obj = K(cp_dec(c["errors"], objs))
    out = []
    for op in c["ops"]:
        k = op["op"]
        if k == "code":
            args = [cp_dec(op["input"], objs)] + ([] if op["final"] is None else [cp_dec(op["final"], objs)])
            f = obj.decode if dec else obj.encode
            r = cp_res(lambda: cp_enc(f(*args)))
        elif k == "getstate":
            r = cp_res(lambda: cp_enc(obj.getstate()))
        elif k == "setstate":
            r = cp_res(lambda: cp_enc(obj.setstate(cp_dec(op["state"], objs))))
        else:
            r = cp_res(lambda: cp_enc(obj.reset()))
        out.append([r, [[k2, cp_enc(v)] for k2, v in vars(obj).items()]])
    return [out, log]


@gen("codecspy", 4)
def gen_codecspy_iter(rng):
    nobj = rng.randint(0, 2)
    objs = [cp_rand_obj_spec(rng, nobj) for _ in range(nobj)]
    dec = rng.random() < 0.5
    outs = []
    for _ in range(8):
        r = rng.random()
        if r < 0.15:
            outs.append({"raise": "enc"})
        else:
            outs.append({"v": cp_leaf(rng, nobj, kinds=["str", "bytes", "str", "bytes", "none", "int", "obj"]
                                      if nobj else ["str", "bytes", "str", "bytes", "none", "int"])})
    src = rng.random()
    if src < 0.6:
        iterator = {"t": "tuple", "v": [cp_leaf(rng, nobj) for _ in range(rng.randint(0, 6))]}
    elif src < 0.8 and nobj:
        iterator = {"t": "obj", "id": 100 + rng.randrange(nobj)}
    else:
        iterator = cp_leaf(rng, nobj, kinds=["int", "none", "str", "bytes"])
    return {"mod": "unicodeobj", "fn": "codecspy_iter", "objs": objs, "dec": dec,
            "tag": "cpy%d" % rng.randrange(10 ** 9),
            "factory": rng.choice(["ok", "ok", "ok", "ok", "none", "raise", "unknown"]),
            "errors": cp_leaf(rng, 0, kinds=["str", "none", "int"]),
            "kwargs": [["k%d" % i, cp_leaf(rng, 0, kinds=["int", "str"])] for i in range(rng.choice([0, 0, 1, 2]))],
            "iterator": iterator, "outs": outs, "nexts": rng.randint(1, 12)}


@run("codecspy_iter")
def run_codecspy_iter(c):
    import codecs
    objs = cp_objs(c["objs"])
    tag = c["tag"]
    log = []
    outs = c["outs"]

    class Coder:
        def __init__(self, *args, **kwargs):
            log.append(["init", [cp_enc(a) for a in args], [[k, cp_enc(v)] for k, v in kwargs.items()]])

        def code(self, *args):
            n = sum(1 for e in log if e[0] == "code")
            log.append(["code", [cp_enc(a) for a in args]])
            o = outs[n] if n < len(outs) else {"raise": "out"}
            if "raise" in o:
                raise ValueError(o["raise"])
            return cp_dec(o["v"], objs)
        encode = code
        decode = code

    def factory(*args, **kwargs):
        if c["factory"] == "raise":
            raise ValueError("factory")
        return Coder(*args, **kwargs)
    fac = None if c["factory"] == "none" else factory
    info = codecs.CodecInfo(None, None, incrementalencoder=fac, incrementaldecoder=fac, name=tag)

    def search(name):
        return info if name == tag and c["factory"] != "unknown" else None
    codecs.register(search)
    try:
        f = codecs.iterdecode if c["dec"] else codecs.iterencode
        g = f(cp_dec(c["iterator"], objs), tag, cp_dec(c["errors"], objs),
              **{k: cp_dec(v, objs) for k, v in c["kwargs"]})
        steps = [len(log)]
        for _ in range(c["nexts"]):
            try:
                steps.append({"ok": cp_enc(next(g))})
            except StopIteration:
                steps.append({"stop": True})
            except Exception as e:
                steps.append({"exc": type(e).__name__, "msg": str(e)})
        return [steps, log]
    finally:
        codecs.unregister(search)


@gen("codecspy", 4)
def gen_codecspy_maps(rng):
    nobj = rng.randint(0, 3)
    objs = [cp_rand_obj_spec(rng, nobj) for _ in range(nobj)]
    for sp in objs:
        # Hashes that collide with each other, with small int keys and with "" (hash 0);
        # scripted __eq__ answers: non-transitive, raising, changing between calls.
        sp["hv"] = rng.choice([7, 7, 7, 0, 1, 2, 8, -1])
        if rng.random() < 0.7:
            sp["eq"] = {"seq": [rng.choice(["t", "f", "f", "raise"]) for _ in range(rng.randint(0, 4))],
                        "d": rng.choice(["t", "f", "f", "raise"])}
    ident = rng.random() < 0.5
    if ident:
        r = rng.random()
        if r < 0.6:
            arg = {"t": "tuple", "v": [cp_leaf(rng, nobj, kinds=["int", "int", "str", "none", "bytes", "ba", "tuple", "obj"]
                                               if nobj else ["int", "int", "str", "none", "bytes", "ba", "tuple"])
                                       for _ in range(rng.randint(0, 7))]}
        elif r < 0.8 and nobj:
            arg = {"t": "obj", "id": 100 + rng.randrange(nobj)}
        else:
            arg = cp_leaf(rng, nobj, kinds=["int", "none", "str", "bytes"])
    else:
        arg = (cp_leaf(rng, nobj, kinds=["obj", "obj", "obj", "int", "none"]) if nobj
               else {"t": "dict", "v": cp_pairs(rng, 0)["v"]})
    case = {"mod": "unicodeobj", "fn": "codecspy_maps", "objs": objs, "ident": ident, "arg": arg}
    # This process's hashes of the str/bytes/tuple/None values in the case (the probe order, and so
    # which effectful __eq__ calls run, depends on them; str hashes are randomized per process).
    import json
    hashes, seen = [], set()

    def walk(j):
        if isinstance(j, list):
            for x in j:
                walk(x)
        elif isinstance(j, dict):
            if j.get("t") in ("str", "bytes", "tuple", "none"):
                key = json.dumps(j, sort_keys=True)
                if key not in seen:
                    try:
                        hashes.append([j, hash(cp_dec(j, []))])
                        seen.add(key)
                    except Exception:
                        pass
            for x in j.values():
                walk(x)
    walk(case)
    case["hashes"] = hashes
    return case


@run("codecspy_maps")
def run_codecspy_maps(c):
    import codecs
    objs = cp_objs(c["objs"])
    a = c["arg"]
    if a["t"] == "dict":
        arg = CpDictLike([cp_dec(p, objs) for p in a["v"]])
    else:
        arg = cp_dec(a, objs)
    f = codecs.make_identity_dict if c["ident"] else codecs.make_encoding_map
    return [[cp_enc(k), cp_enc(v)] for k, v in f(arg).items()]


class CpDictLike:
    """A mapping whose items() is a list of the given items (pairs or not)."""
    def __init__(self, items):
        self.its = items

    def items(self):
        return tuple(self.its)

# ==== end Lib/codecs.py ====


# The size cap. The model builds its output as a list, so a case that asks for a huge result
# (a large width, a large repeat) can take hundreds of GB in pydiff, where CPython would raise
# MemoryError at once. Every generated case passes through size_ok, and one that could
# produce more than SIZE_CAP characters is dropped. Numbers above sys.maxsize stay in: they fail
# the conversion to Py_ssize_t, which is the behaviour being tested.
SIZE_CAP = 1 << 20


def number_ok(v):
    return abs(v) <= SIZE_CAP or abs(v) > sys.maxsize


def digit_runs(s):
    """The values of the runs of decimal digits in s, with whether a '.' precedes each."""
    runs, cur, dotted = [], "", False
    for i, ch in enumerate(s + " "):
        if unicodedata.decimal(ch, None) is not None:
            if not cur:
                dotted = i > 0 and s[i - 1] == "."
            cur += ch
        elif cur:
            runs.append((int(cur), dotted))
            cur = ""
    return runs


def short_g(spec):
    """A spec or directive whose type keeps no trailing zeros: g, G, n or none, without '#'."""
    t = spec.rstrip(",_")
    return "#" not in spec and (t == "" or t[-1] in "gGn" or unicodedata.decimal(t[-1], None) is not None)


def size_ok(c):
    fn = c["fn"]
    if fn == "meth_pad":
        # Above the cap only widths PyUnicode_New refuses at once (>= sys.maxsize) stay in.
        v = me_width_value(c["width"])
        return v <= SIZE_CAP or v >= sys.maxsize
    if fn == "obj_repeat":
        n, length = c["n"], len(c["s"])
        return n <= 0 or length * n <= SIZE_CAP or (length > 0 and length * n > sys.maxsize)
    if fn in ("fmt_int", "fmt_str", "fmt_float", "fmt_complex"):
        # A precision pads a float, or an int given a float type, with zeros. Above INT_MAX - 1024
        # it is an error (PyOS_double_to_string's, or the caller's above INT_MAX), which is the
        # behaviour being tested; at INT_MAX - 1024 itself only 'g', 'G', 'n' and no type without
        # '#' stay in, which drop the trailing zeros.
        spec = s_of(c["spec"])
        return all(number_ok(v) if not dotted else
                   (v <= SIZE_CAP or v > DTS_MAX or (v == DTS_MAX and short_g(spec)))
                   for v, dotted in digit_runs(spec))
    if fn == "fmt_percent":
        fmt = s_of(c["fmt"])
        # A precision above INT_MAX is refused, and so is one %d cannot pad: nothing gets built.
        # One float directive past INT_MAX - 1024 is refused by PyOS_double_to_string; at it,
        # only %g and %G without '#' build a short text.
        one_float = re.fullmatch(r"x?%[-+#0-9]*\.(\d+|\*)[eEfFgG]", fmt) is not None
        if not all(number_ok(v) if not dotted else
                   v <= SIZE_CAP or v > 2 ** 31 - 1 or (v == 2 ** 31 - 1 and fmt.endswith("d")) or
                   (one_float and (v > DTS_MAX or (v == DTS_MAX and short_g(fmt))))
                   for v, dotted in digit_runs(fmt)):
            return False
        items = c["args"].get("items", [c["args"].get("item")])
        ints = [pct_dec(o) for o in items if c["args"]["k"] == "tuple" and o["t"] == "int"]
        only_prec = fmt.count("*") == fmt.count(".*")
        if "*" in fmt and one_float and ints and ints[0] > SIZE_CAP:
            return ints[0] > DTS_MAX or (ints[0] == DTS_MAX and short_g(fmt))
        return "*" not in fmt or all(number_ok(v) or (only_prec and abs(v) >= 2 ** 31) for v in ints)
    return True


# ==== 3.15 UTF-8 encoder and UTF-7 (slice "utf87", fn names u8e_*, u7_*) ====
# Run with UO_SLICE=utf87 and `python3 -X utf8` (u8e_ex reaches _Py_EncodeUTF8Ex through
# _Py_EncodeLocaleEx, which takes it only in UTF-8 mode).

U8E_ALPH = [0, 0x41, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x7ff, 0x800, 0x20ac, 0xd7ff, 0xd800, 0xdbff, 0xdc00,
            0xdc7f, 0xdc80, 0xdcc3, 0xdcff, 0xdd00, 0xdfff, 0xe000, 0xffff, 0x10000, 0x1f600, 0x10ffff]
U8E_SUR = [0xd800, 0xdbff, 0xdc00, 0xdc7f, 0xdc80, 0xdca9, 0xdcc3, 0xdcff, 0xdd00, 0xdfff]
U8E_NAMES = ["strict", "ignore", "replace", "surrogateescape", "backslashreplace", "surrogatepass",
             "xmlcharrefreplace", "namereplace"]
U8E_EX_CODE = {"strict": 1, "surrogateescape": 2, "replace": 3, "ignore": 4, "backslashreplace": 5,
               "surrogatepass": 6, "xmlcharrefreplace": 7, "namereplace": 8}


def u8e_str(rng):
    pool = rng.sample(U8E_ALPH, rng.choice([1, 2, 3, 5, len(U8E_ALPH)]))
    s = [rng.choice(pool) for _ in range(rng.randint(0, 7))]
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        run = [rng.choice(U8E_SUR) for _ in range(rng.choice([1, 1, 2, 3]))]
        k = rng.randint(0, len(s))
        s[k:k] = run
    return s


def u8e_step(rng, n):
    r = rng.random()
    if r < 0.06:
        return {"t": "raise"}
    if r < 0.1:
        return {"t": "bad", "form": rng.randint(0, 2)}
    if r < 0.13:
        return {"t": "badrep", "pos": rng.choice([0, 1, 2 ** 64])}
    q = rng.random()
    if q < 0.5:
        pos, rel = rng.choice([0, 0, 0, 1, 2, -1]), True
    elif q < 0.8:
        pos, rel = rng.randint(0, n), False          # anywhere, behind the error included
    else:
        pos, rel = rng.choice([-1, -2, -n - 1, n + 1, -n - 2]), False
    if rng.random() < 0.6:
        rep = rng.choice(["", "?", "xy", "abcdefghij" * rng.randint(1, 3), "\xe9", "\u20ac", "\ud800"])
        return {"t": "str", "rep": cps_of(rep), "pos": pos, "rel": rel}
    rep = rng.choice([b"", b"x", b"xy", b"\xff\xfe", b"0123456789" * rng.randint(1, 4)])
    return {"t": "bytes", "rep": list(rep), "pos": pos, "rel": rel}


@gen("utf87", 6)
def gen_u8e_encode(rng):
    s = u8e_str(rng)
    c = {"mod": "unicodeobj", "fn": "u8e_encode", "s": s, "filled": rng.random() < 0.3,
         "api": rng.choice(["str", "codecs"])}
    if rng.random() < 0.5:
        c["errors"] = rng.choice(U8E_NAMES)
    else:
        if rng.random() < 0.25:
            # Many characters of four bytes, then a handler that moves back: the buffer accounting.
            s = [rng.choice([0x10000, 0x1f600, 0x10ffff, 0x800, 0xe9])] * rng.randint(1, 12)
            s += [rng.choice(U8E_SUR) for _ in range(rng.randint(1, 3))] + u8e_str(rng)[:3]
            c["s"] = s
        c["script"] = [u8e_step(rng, len(c["s"])) for _ in range(rng.randint(1, 7))]
        if rng.random() < 0.03:
            c["missing"] = True
    return c


@run("u8e_encode")
def run_u8e_encode(c):
    import codecs
    import ctypes
    s = s_of(c["s"])
    if c["filled"]:
        f = ctypes.pythonapi.PyUnicode_AsUTF8AndSize
        f.restype = ctypes.c_void_p
        f.argtypes = [ctypes.py_object, ctypes.c_void_p]
        try:
            f(s, None)
        except UnicodeEncodeError:
            pass
    if "errors" in c:
        errors = c["errors"]
    else:
        codecs.register_error("uo_cb", enc_handler(c["script"]))
        errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    if c["api"] == "codecs":
        b, n = codecs.utf_8_encode(s, errors)
        return [list(b), n]
    return list(s.encode("utf-8", errors))


@gen("utf87", 2)
def gen_u8e_ex(rng):
    s = u8e_str(rng)
    if rng.random() < 0.2:
        s.insert(rng.randint(0, len(s)), 0)
    return {"mod": "unicodeobj", "fn": "u8e_ex", "s": s, "errors": rng.choice(U8E_NAMES)}


@run("u8e_ex")
def run_u8e_ex(c):
    import ctypes
    assert sys.flags.utf8_mode, "run the utf87 slice with python3 -X utf8"
    f = ctypes.pythonapi._Py_EncodeLocaleEx
    f.restype = ctypes.c_int
    f.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_size_t),
                  ctypes.POINTER(ctypes.c_char_p), ctypes.c_int, ctypes.c_int]
    buf = ctypes.create_unicode_buffer(s_of(c["s"]), len(c["s"]) + 1)
    out, pos, reason = ctypes.c_void_p(), ctypes.c_size_t(12345), ctypes.c_char_p()
    r = f(ctypes.addressof(buf), ctypes.byref(out), ctypes.byref(pos), ctypes.byref(reason), 0,
          U8E_EX_CODE[c["errors"]])
    if r == 0:
        b = ctypes.string_at(out.value)
        ctypes.pythonapi.PyMem_RawFree(out)
        return [0, list(b) + [0]]
    if r == -2:
        assert reason.value == b"encoding error"
        return [-2, pos.value]
    return [r]


U7X_PIECES = [b"+", b"-", b"+-", b"a", b"A", b".", b" ", b"~", b"\\", b"\xff", b"\x80", b"!", b"\x00",
              b"\x7f", b"+AGE-", b"+AGE", b"+2AA", b"+2AA-", b"+2AA.", b"+2AA\xff", b"+2AA+", b"+2D3eAA-",
              b"+3AA-", b"+2AAA", b"+A", b"+AA", b"+AAA", b"+AAB", b"+AAAA", b"+AB-", b"+AC-", b"+//8-",
              b"+2D3cAA", b"+2D3cAA-", b"+ZeVnLIqe-", b"+2D3eAG4-", b"+AGEAYgBj-", b"+AGEAYgBjAGQ-", b"+/"]
U7X_ALPH = [0, 9, 10, 13, 32, 33, 43, 45, 46, 47, 65, 92, 97, 126, 127, 0x80, 0xe9, 0xff, 0x100, 0x20ac,
            0xd800, 0xdbff, 0xdc00, 0xdfff, 0xffff, 0x10000, 0x1f600, 0x10ffff]


def u7x_bytes(rng):
    if rng.random() < 0.35:
        s = [rng.choice(U7X_ALPH) for _ in range(rng.randint(0, 6))]
        b = bytearray(s_of(s).encode("utf-7"))
        for _ in range(rng.choice([0, 0, 1, 2])):
            k = rng.randint(0, len(b))
            if b and rng.random() < 0.4:
                del b[min(k, len(b) - 1)]
            else:
                b[k:k] = rng.choice(U7X_PIECES)
        return list(b)
    return list(b"".join(rng.choice(U7X_PIECES) for _ in range(rng.randint(0, 5))))


def u7x_step(rng, n):
    r = rng.random()
    if r < 0.07:
        return {"t": "raise"}
    if r < 0.11:
        return {"t": "bad", "form": rng.randint(0, 3)}
    o = rng.random()
    if o < 0.8:
        obj = {"k": "keep"}
    elif o < 0.94:
        obj = {"k": "set", "b": u7x_bytes(rng)}
    elif o < 0.97:
        obj = {"k": "wrong"}
    else:
        obj = {"k": "del"}
    q = rng.random()
    if q < 0.55:
        pos, rel = rng.choice([0, 0, 0, 1, 2, -1]), True
    elif q < 0.85:
        pos, rel = rng.randint(0, n), False          # anywhere, behind the error included
    else:
        pos, rel = rng.choice([-1, -2, -n, -n - 1, n + 1]), False
    rep = rng.choice(["", "?", "xy", "\xe9", "\u20ac", "\ud800", "\U0001f600"])
    return {"t": "ret", "rep": cps_of(rep), "pos": pos, "rel": rel, "obj": obj}


@gen("utf87", 6)
def gen_u7_decode(rng):
    b = u7x_bytes(rng)
    c = {"mod": "unicodeobj", "fn": "u7_decode", "b": b, "final": rng.random() < 0.5}
    if rng.random() < 0.45:
        c["handler"] = rng.choice(U8E_NAMES)
    else:
        c["script"] = [u7x_step(rng, len(b)) for _ in range(rng.randint(1, 6))]
        if rng.random() < 0.03:
            c["missing"] = True
    return c


@run("u7_decode")
def run_u7_decode(c):
    import codecs
    if "handler" in c:
        errors = c["handler"]
    else:
        codecs.register_error("uo_cb", dec_handler(c["script"]))
        errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    s, n = codecs.utf_7_decode(bytes(c["b"]), errors, c["final"])
    return cps_of(s) if c["final"] else [cps_of(s), n]


@gen("utf87", 3)
def gen_u7_encode(rng):
    pool = rng.sample(U7X_ALPH, rng.choice([1, 2, 3, 6, len(U7X_ALPH)]))
    s = [rng.choice(pool) for _ in range(rng.randint(0, 9))]
    return {"mod": "unicodeobj", "fn": "u7_encode", "s": s, "errors": rng.choice(U8E_NAMES)}


@run("u7_encode")
def run_u7_encode(c):
    import codecs
    b, n = codecs.utf_7_encode(s_of(c["s"]), c["errors"])
    return [list(b), n]


# ==== 3.15 Latin-1/ASCII and charmap (slice "l1cm", fn names l1_*, cm_*) ====

L1_ALPH = [0, 0x41, 0x7f, 0x80, 0xa9, 0xe9, 0xff, 0x100, 0x7ff, 0x20ac, 0xd800, 0xdbff, 0xdc00, 0xdc7f,
           0xdc80, 0xdcc3, 0xdcff, 0xdd00, 0xdfff, 0xffff, 0x10000, 0x1f600, 0x10ffff]
L1_LOW = [0, 0x41, 0x7f, 0x80, 0xe9, 0xff]


def l1_str(rng):
    pool = rng.sample(L1_ALPH, rng.choice([1, 2, 3, 5, len(L1_ALPH)]))
    s = [rng.choice(pool) for _ in range(rng.randint(0, 8))]
    if rng.random() < 0.3:
        k = rng.randint(0, len(s))
        s[k:k] = [rng.choice([0xdc80, 0xdcc3, 0xdcff]) for _ in range(rng.randint(1, 3))]
    return s


@gen("l1cm", 8)
def gen_l1_encode(rng):
    limit = rng.choice([128, 256])
    s = l1_str(rng)
    api = rng.choice(["str", "str", "codecs", "capi"])
    c = {"mod": "unicodeobj", "fn": "l1_encode", "s": s, "limit": limit, "api": api}
    if api == "capi":
        if rng.random() < 0.15:
            c["api"] = "capi_nonstr"
        c["names"] = []
        return c
    if rng.random() < 0.45:
        c["errors"] = rng.choice(U8E_NAMES)
    else:
        if rng.random() < 0.3:
            # Many encodable characters, then a handler that moves back: the writer accounting.
            s = [rng.choice(L1_LOW[:3] if limit == 128 else L1_LOW)] * rng.randint(1, 14)
            s += [rng.choice([0x100, 0x20ac, 0xdc80, 0x1f600, 0xe9 if limit == 128 else 0x100])
                  for _ in range(rng.randint(1, 3))] + l1_str(rng)[:3]
            c["s"] = s
        c["script"] = [u8e_step(rng, len(c["s"])) for _ in range(rng.randint(1, 7))]
        if rng.random() < 0.03:
            c["missing"] = True
    c["names"] = char_names(c["s"])
    return c


@run("l1_encode")
def run_l1_encode(c):
    import codecs
    import ctypes
    s = s_of(c["s"])
    latin = c["limit"] == 256
    if c["api"] in ("capi", "capi_nonstr"):
        f = ctypes.pythonapi.PyUnicode_AsLatin1String if latin else ctypes.pythonapi.PyUnicode_AsASCIIString
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object]
        return list(f(s if c["api"] == "capi" else 12345))
    if "errors" in c:
        errors = c["errors"]
    else:
        codecs.register_error("uo_cb", enc_handler(c["script"]))
        errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    if c["api"] == "codecs":
        b, n = (codecs.latin_1_encode if latin else codecs.ascii_encode)(s, errors)
        return [list(b), n]
    return list(s.encode("latin-1" if latin else "ascii", errors))


@gen("l1cm", 2)
def gen_l1_decode(rng):
    n = rng.choice([0, 1, 1, 2, 3, 5, 12])
    pool = rng.choice([[0, 0x41, 0x7f], [0x80, 0xe9, 0xff], list(range(256))])
    b = [rng.choice(pool) for _ in range(n)]
    return {"mod": "unicodeobj", "fn": "l1_decode", "b": b,
            "errors": rng.choice(U8E_NAMES + ["uo_nonesuch", "bogusé"])}


@run("l1_decode")
def run_l1_decode(c):
    import codecs
    s, n = codecs.latin_1_decode(bytes(c["b"]), c["errors"])
    return [cps_of(s), s.isascii(), n]


CMD_WIDE = [0x41, 0xe9, 0xff, 0x100, 0x20ac, 0xfffe, 0xfffd, 0xffff, 0x1f600, 0x10ffff]


def cmd_table(rng):
    r = rng.random()
    n = rng.choice([0, 1, 3, 70, 128, 255, 256, 256, 256, 257, 300])
    if r < 0.25:
        pool = [0, 0x41, 0x7f]
    elif r < 0.5:
        pool = [0x41, 0x80, 0xe9, 0xff]
    elif r < 0.8:
        pool = [0x41, 0xe9, 0x100, 0x20ac, 0xfffe, 0xffff]
    else:
        pool = CMD_WIDE
    t = [rng.choice(pool) if rng.random() < 0.3 else i % 256 for i in range(n)]
    if pool[-1] > 0xff and n and rng.random() < 0.5:
        t[rng.randrange(n)] = 0xfffe
    return t


def cmd_item(rng):
    r = rng.random()
    if r < 0.4:
        return {"t": "int", "v": rng.choice([0, 65, 233, 0x20ac, 0xfffe, 0x10ffff, 0x110000, -1, 2 ** 63, 2 ** 70])}
    if r < 0.7:
        return {"t": "str", "s": rng.choice([[], [65], [0xfffe], [0xe9], [0x20ac], [65, 66], [0xfffe, 65], [0x1f600]])}
    if rng.random() < 0.3:
        return lk_item(rng)
    return {"t": rng.choice(["none", "none", "wrong", "raise", "lookuperr", "true"])}


@gen("l1cm", 6)
def gen_cm_decode(rng):
    n = rng.choice([0, 1, 1, 2, 3, 5, 9])
    b = [rng.choice([0, 1, 0x41, 0x7f, 0x80, 0xc8, 0xfe, 0xff, rng.randrange(256)]) for _ in range(n)]
    k = rng.choice(["str", "str", "str", "map", "map", "strsub", "none"])
    c = {"mod": "unicodeobj", "fn": "cm_decode", "b": b, "k": k}
    if k in ("str", "strsub"):
        c["table"] = cmd_table(rng)
    elif k == "map":
        c["items"] = [[x, cmd_item(rng)] for x in sorted(set(b)) if rng.random() < 0.85]
    u8_handler(rng, c)
    return c


class CmdStrSub(str):
    pass


class CmdMap:
    def __init__(self, items):
        self.d = dict(items)

    def __getitem__(self, k):
        v = self.d[k]
        t = v["t"]
        if t == "raise":
            raise ValueError("boom")
        if t == "lookuperr":
            raise IndexError("x")
        if t == "exc":
            raise LK_EXC[v["e"]]("boom")
        return {"none": None, "int": v.get("v"), "str": s_of(v.get("s", [])), "wrong": 1.5, "true": True}[t]


@run("cm_decode")
def run_cm_decode(c):
    import codecs
    k = c["k"]
    m = (None if k == "none" else s_of(c["table"]) if k == "str" else CmdStrSub(s_of(c["table"]))
         if k == "strsub" else CmdMap(c["items"]))
    errors = u8_errors(c).decode()
    s, n = codecs.charmap_decode(bytes(c["b"]), errors, m)
    return [cps_of(s), n]


CME_CHARS = [0x41, 0x42, 0x3f, 0x26, 0x23, 0x3b, 0x30, 0x31, 0x35, 0xe9, 0x20ac, 0xdc80, 0x1f600, 0]


def cme_item(rng):
    r = rng.random()
    if r < 0.45:
        return {"t": "int", "v": rng.choice([0, 63, 65, 255, 256, -1, 2 ** 63, 2 ** 70])}
    if r < 0.75:
        return {"t": "bytes", "s": rng.choice([[], [65], [65, 66], [0xff] * 5, list(range(20))])}
    if rng.random() < 0.3:
        return lk_item(rng)
    return {"t": rng.choice(["none", "none", "wrong", "raise", "lookuperr", "true"])}


@gen("l1cm", 6)
def gen_cm_encode(rng):
    n = rng.choice([0, 1, 2, 3, 5, 9, 16])
    s = [rng.choice(CME_CHARS) for _ in range(n)]
    if rng.random() < 0.2:
        # many encodable characters, then a handler that moves back: the writer accounting
        s = [0x41] * rng.randint(1, 14) + [rng.choice([0x20ac, 0x1f600, 0xdc80])] * rng.randint(1, 3) + s[:3]
    k = rng.choice(["build", "build", "map", "map", "map", "none"])
    c = {"mod": "unicodeobj", "fn": "cm_encode", "s": s, "k": k, "api": "codecs"}
    if k == "build":
        c["table"] = cmd_table(rng) or [0]
        if rng.random() < 0.5:
            t = list(range(256))
            for _ in range(rng.randint(0, 6)):
                t[rng.randrange(256)] = rng.choice([0x41, 0x3f, 0x20ac, 0x1f600, 0xfffe, 0x26])
            c["table"] = t
    elif k == "map":
        keys = sorted(set(s) | {63, 38, 35, 59, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57})
        c["items"] = [[x, cme_item(rng)] for x in keys if rng.random() < 0.8]
    r = rng.random()
    if r < 0.08 and k != "none":
        c["api"] = rng.choice(["capi", "capi_nonstr"])
    elif r < 0.5:
        c["errors"] = rng.choice(U8E_NAMES)
    else:
        c["script"] = [u8e_step(rng, len(s)) for _ in range(rng.randint(1, 7))]
        if rng.random() < 0.03:
            c["missing"] = True
    c["names"] = char_names(s)
    return c


class CmdEncMap:
    def __init__(self, items):
        self.d = dict(items)

    def __getitem__(self, k):
        v = self.d[k]
        t = v["t"]
        if t == "raise":
            raise ValueError("boom")
        if t == "lookuperr":
            raise IndexError("x")
        if t == "exc":
            raise LK_EXC[v["e"]]("boom")
        return {"none": None, "int": v.get("v"), "bytes": bytes(v.get("s", [])), "wrong": 1.5, "true": True}[t]


@run("cm_encode")
def run_cm_encode(c):
    import codecs
    import ctypes
    s = s_of(c["s"])
    k = c["k"]
    m = (None if k == "none" else codecs.charmap_build(s_of(c["table"])) if k == "build"
         else CmdEncMap(c["items"]))
    if c["api"] in ("capi", "capi_nonstr"):
        f = ctypes.pythonapi.PyUnicode_AsCharmapString
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object, ctypes.py_object]
        return list(f(s if c["api"] == "capi" else 12345, m))
    if "errors" in c:
        errors = c["errors"]
    else:
        codecs.register_error("uo_cb", enc_handler(c["script"]))
        errors = "uo_nonesuch" if c.get("missing") else "uo_cb"
    return list(codecs.charmap_encode(s, errors, m)[0])

# ==== end l1cm ====


# ==== codecspy streams (Lib/codecs.py stream wrappers, open, EncodedFile) ====

ST_METHODS = {"read", "write", "seek", "close", "reset", "readline", "readlines", "writelines", "splitlines"}


def st_dec(j, w):
    t = j["t"]
    if t == "none":
        return None
    if t == "true":
        return True
    if t == "false":
        return False
    if t == "int":
        return j["v"]
    if t == "str":
        return s_of(j["v"])
    if t == "bytes":
        return bytes(j["v"])
    if t == "ba":
        return bytearray(j["v"])
    if t == "tuple":
        return tuple(st_dec(v, w) for v in j["v"])
    if t == "p":
        return w.p(j["id"])
    raise AssertionError(t)


def st_enc(v):
    if v is None:
        return {"t": "none"}
    if v is True:
        return {"t": "true"}
    if v is False:
        return {"t": "false"}
    if type(v) is int:
        return {"t": "int", "v": v}
    if type(v) is str:
        return {"t": "str", "v": cps_of(v)}
    if type(v) is bytes:
        return {"t": "bytes", "v": list(v)}
    if type(v) is bytearray:
        return {"t": "ba", "v": list(v)}
    if type(v) is tuple:
        return {"t": "tuple", "v": [st_enc(x) for x in v]}
    if type(v) is list:
        return {"t": "list", "v": [st_enc(x) for x in v]}
    if type(v) is StP:
        return {"t": "p", "id": object.__getattribute__(v, "_id")}
    return {"t": "other", "tp": type(v).__name__}


class StW:
    def __init__(self, script):
        self.script = list(script)
        self.log = []
        self.ps = {}

    def p(self, i):
        if i not in self.ps:
            self.ps[i] = StP(i, self)
        return self.ps[i]

    def resp(self):
        r = self.script.pop(0) if self.script else {"ret": {"t": "none"}}
        if "raise" in r:
            raise ValueError(r["raise"])
        if "stop" in r:
            raise StopIteration
        return st_dec(r["ret"], self)


class StP:
    def __init__(self, i, w):
        object.__setattr__(self, "_id", i)
        object.__setattr__(self, "_w", w)

    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        w = object.__getattribute__(self, "_w")
        i = object.__getattribute__(self, "_id")
        if name in ST_METHODS:
            def m(*args, **kw):
                if kw:
                    w.log.append(["callkw", i, name, [st_enc(a) for a in args],
                                  [[k, st_enc(v)] for k, v in kw.items()]])
                else:
                    w.log.append(["call", i, name, [st_enc(a) for a in args]])
                return w.resp()
            return m
        w.log.append(["getattr", i, name])
        return w.resp()

    def __setattr__(self, name, v):
        self._w.log.append(["setattr", self._id, name, st_enc(v)])
        self._w.resp()

    def __call__(self, *args):
        self._w.log.append(["call", self._id, "__call__", [st_enc(a) for a in args]])
        return self._w.resp()

    def __bool__(self):
        self._w.log.append(["bool", self._id])
        return self._w.resp()

    def __next__(self):
        self._w.log.append(["next", self._id])
        return self._w.resp()

    def __eq__(self, o):
        self._w.log.append(["eq0", self._id])
        return self._w.resp()

    def __contains__(self, x):
        self._w.log.append(["contains", self._id])
        return self._w.resp()

    __hash__ = object.__hash__


ST_OPS = {
    "sw": ["init", "write", "write", "writelines", "writelines", "seek", "seek", "getattr", "getattr", "exit",
           "reduce"],
    "sr": ["init", "init", "reset", "seek", "seek", "next", "readlines", "readlines", "getattr", "exit", "reduce"],
    "srw": ["init", "read", "readline", "readlines", "next", "write", "writelines", "reset", "seek", "seek",
            "getattr", "exit", "reduce"],
    "rec": ["init", "read", "readline", "readline", "readlines", "next", "write", "writelines", "writelines",
            "reset", "seek", "getattr", "exit", "reduce"],
}


def st_val_simple(rng):
    k = rng.choice(["none", "int", "str", "bytes", "p"])
    if k == "int":
        return {"t": "int", "v": rng.choice([0, 3])}
    if k == "str":
        return {"t": "str", "v": cps_of(rng.choice(["", "a", "a\r\nb", "x\n"]))}
    if k == "bytes":
        return {"t": "bytes", "v": rng.choice([[], [97], [97, 13, 10, 98]])}
    if k == "p":
        return {"t": "p", "id": rng.choice([1, 2, 3, 12])}
    return {"t": "none"}


def st_val(rng):
    k = rng.choice(["none", "int", "int", "str", "str", "bytes", "p", "tuple2", "tuple2", "tuple1", "true",
                    "false"])
    if k == "int":
        return {"t": "int", "v": rng.choice([-1, 0, 0, 1, 2, 5])}
    if k == "str":
        return {"t": "str", "v": cps_of("".join(rng.choice("ab\r\n\xe9") for _ in range(rng.randint(0, 5))))}
    if k == "bytes":
        return {"t": "bytes", "v": [rng.choice([97, 10, 13, 255]) for _ in range(rng.randint(0, 4))]}
    if k == "p":
        return {"t": "p", "id": rng.choice([1, 2, 3, 4, 5, 6, 12, 13])}
    if k == "tuple2":
        return {"t": "tuple", "v": [st_val_simple(rng), st_val_simple(rng)]}
    if k == "tuple1":
        return {"t": "tuple", "v": [st_val_simple(rng)]}
    return {"t": k}


def st_resp(rng):
    r = rng.random()
    if r < 0.1:
        return {"raise": "r" + str(rng.randint(0, 9))}
    if r < 0.15:
        return {"stop": 1}
    if r < 0.45:
        return {"ret": rng.choice([{"t": "true"}, {"t": "false"}])}
    return {"ret": st_val(rng)}


def st_seq_arg(rng):
    k = rng.random()
    if k < 0.5:
        return {"t": "tuple", "v": [st_val_simple(rng) for _ in range(rng.randint(0, 3))]}
    if k < 0.7:
        return {"t": "str", "v": cps_of(rng.choice(["", "ab", "a\nb"]))}
    if k < 0.8:
        return {"t": "bytes", "v": [97, 98]}
    return st_val(rng)


@gen("codecspy", 6)
def gen_codecspy_stream(rng):
    kind = rng.choice(["sw", "sr", "srw", "rec", "open", "open", "encfile"])
    case = {"mod": "unicodeobj", "fn": "codecspy_stream", "kind": kind,
            "script": [st_resp(rng) for _ in range(rng.randint(0, 12))]}
    if kind == "open":
        case["warn"] = rng.random() < 0.15
        case["args"] = [{"t": "str", "v": cps_of("f")},
                        rng.choice([{"t": "str", "v": cps_of(m)} for m in ["r", "rb", "w", "", "b"]]
                                   + [{"t": "none"}, {"t": "int", "v": 1}, {"t": "bytes", "v": [114]},
                                      {"t": "p", "id": 6}]),
                        rng.choice([{"t": "none"}, {"t": "str", "v": cps_of("utf-8")},
                                    {"t": "str", "v": cps_of("x")}]),
                        rng.choice([{"t": "str", "v": cps_of("strict")}, {"t": "none"}]),
                        rng.choice([{"t": "int", "v": -1}, {"t": "int", "v": 0}])]
        return case
    if kind == "encfile":
        case["args"] = [{"t": "p", "id": 4}, rng.choice([{"t": "str", "v": cps_of("latin-1")}, {"t": "none"}]),
                        rng.choice([{"t": "none"}, {"t": "str", "v": cps_of("utf-8")}]),
                        {"t": "str", "v": cps_of("strict")}]
        return case
    op = rng.choice(ST_OPS[kind])
    case["op"] = op
    names = {"sw": ["stream", "errors"], "sr": ["stream", "errors", "_empty_charbuffer"],
             "srw": ["stream", "reader", "writer", "errors"],
             "rec": ["stream", "reader", "writer", "errors", "encode", "decode"]}[kind]
    vals = {"stream": {"t": "p", "id": 1}, "reader": {"t": "p", "id": 2}, "writer": {"t": "p", "id": 3},
            "errors": {"t": "str", "v": cps_of("strict")}, "_empty_charbuffer": {"t": "str", "v": []},
            "encode": {"t": "p", "id": 12}, "decode": {"t": "p", "id": 13}}
    d = []
    for n in names:
        r = rng.random()
        if r < 0.85:
            d.append([n, vals[n]])
        elif r < 0.92:
            d.append([n, rng.choice([{"t": "none"}, {"t": "int", "v": 0}]) if n == "stream" else st_val(rng)])
    rng.shuffle(d)
    case["dict"] = d
    case["cls"] = {k: rng.random() < 0.5 for k in ["encode", "reset", "write", "charbuffertype", "readline", "read"]}
    if op == "init":
        case["args"] = [st_val(rng) for _ in range({"sw": 2, "sr": 2, "srw": 4, "rec": 6}[kind])]
        if kind in ("srw", "rec"):
            case["args"][-3] = {"t": "p", "id": 10}
            case["args"][-2] = {"t": "p", "id": 11}
    elif op == "write":
        case["args"] = [st_val(rng)]
    elif op == "writelines":
        case["args"] = [st_seq_arg(rng)]
    elif op == "seek":
        case["args"] = [rng.choice([{"t": "int", "v": 0}, {"t": "int", "v": 3}, {"t": "p", "id": 5}, {"t": "none"}]),
                        rng.choice([{"t": "int", "v": 0}, {"t": "int", "v": 1}, {"t": "p", "id": 6},
                                    {"t": "str", "v": []}])]
    elif op == "getattr":
        case["args"] = [rng.choice([{"t": "str", "v": cps_of(n)} for n in ["foo", "errors", "stream", "closed", "reader"]]
                                   + [{"t": "int", "v": 5}, {"t": "none"}])]
    elif op == "read":
        case["args"] = [rng.choice([{"t": "int", "v": -1}, {"t": "int", "v": 3}, {"t": "none"}])]
    elif op == "readline":
        case["args"] = [rng.choice([{"t": "none"}, {"t": "int", "v": 4}])] + (
            [rng.choice([{"t": "true"}, {"t": "false"}])] if kind == "srw" else [])
    elif op == "readlines":
        case["args"] = ([] if kind == "rec" else [rng.choice([{"t": "none"}, {"t": "int", "v": 2}])]) + (
            [rng.choice([{"t": "true"}, {"t": "false"}, {"t": "int", "v": 0}, {"t": "p", "id": 5}])]
            if kind != "rec" else [])
    else:
        case["args"] = []
    return case


@run("codecspy_stream")
def run_codecspy_stream(c):
    import codecs
    import builtins
    import warnings
    w = StW(c["script"])
    args = [st_dec(a, w) for a in c.get("args", [])]
    kind = c["kind"]
    out = {}
    if kind in ("open", "encfile"):
        saved = (builtins.open, codecs.lookup, codecs.StreamReaderWriter, codecs.StreamRecoder)
        builtins.open = w.p(9)
        codecs.lookup = lambda e: (w.log.append(["lookup", st_enc(e)]), w.resp())[1]
        codecs.StreamReaderWriter = w.p(7)
        codecs.StreamRecoder = w.p(8)
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("error" if c.get("warn") else "ignore")
                if kind == "open":
                    out["res"] = common.py_result(lambda: st_enc(codecs.open(*args)))
                else:
                    out["res"] = common.py_result(lambda: st_enc(codecs.EncodedFile(*args)))
        finally:
            builtins.open, codecs.lookup, codecs.StreamReaderWriter, codecs.StreamRecoder = saved
        out["log"] = w.log
        return out
    base = {"sw": codecs.StreamWriter, "sr": codecs.StreamReader, "srw": codecs.StreamReaderWriter,
            "rec": codecs.StreamRecoder}[kind]
    ca = c["cls"]
    ns = {}
    if ca["encode"] and kind in ("sw", "rec"):
        ns["encode"] = lambda self, *a: w.p(12)(*a)
    if ca["reset"] and kind in ("sw", "sr"):
        ns["reset"] = lambda self, *a: w.p(14)(*a)
    if ca["write"] and kind == "sw":
        ns["write"] = lambda self, *a: w.p(15)(*a)
    if kind == "sr":  # the base readline/read are not part of this slice
        ns["readline"] = lambda self, *a: w.p(16)(*a)
    if kind == "sr":
        ns["read"] = lambda self, *a: w.p(17)(*a)
    if ca["charbuffertype"] and kind == "sr":
        ns["charbuffertype"] = w.p(18)
    K = type("K", (base,), ns)
    obj = K.__new__(K)
    for n, v in c["dict"]:
        obj.__dict__[n] = st_dec(v, w)
    op = c["op"]
    if op == "getattr":
        if isinstance(args[0], str):
            f = lambda: getattr(obj, args[0])
        else:
            f = lambda: obj.__getattr__(args[0])
    elif op == "exit":
        f = lambda: base.__exit__(obj, None, None, None)
    elif op == "reduce":
        f = lambda: base.__reduce_ex__(obj, 2)
    elif op == "init":
        f = lambda: base.__init__(obj, *args)
    else:
        # the base class's method, not a test override of the same name
        f = lambda: getattr(base, {"next": "__next__"}.get(op, op))(obj, *args)
    out["res"] = common.py_result(lambda: st_enc(f()))
    out["log"] = w.log
    out["dict"] = [[k, st_enc(v)] for k, v in obj.__dict__.items()]
    return out



# ---- codecspy_read: StreamReader.read / readline (Lib/codecs.py:457-610) ----

class UDESub(UnicodeDecodeError):
    pass


# UnicodeDecodeError subclasses that shadow the C member `start` (Objects/exceptions.c:3701-3702):
# exc.start at codecs.py:514 then runs user code and may answer any object.
# rb_<k>: an __index__ object that rebinds self.decode (instance __dict__) to `alt` and answers k;
# rbmut: a property that does the same and answers 2. The callee self.decode at :513-514 is loaded
# before its arguments, so the rebinding shows only at the next decode.
RD_STARTK = ["none", "str", "bytes", "float", "idxr", "raise", "mut", "int_0", "int_1", "int_2",
             "int_3", "int_m1", "int_m2", "int_100", "idx_0", "idx_2", "idx_m1", "idx_50",
             "rb_0", "rb_2", "rb_4", "rb_m1", "rb_50", "rbmut", "rbmut"]


def rd_tag(t):
    return -int(t[1:]) if t.startswith("m") else int(t)


RD_ATOMS = ["a", "b", "xy", "\r", "\n", "\r\n", "\r\n", "\x85", " ", " ", "\x0b", "\x0c", "\x1c",
            "\xe9", "€", "\U0001f600", "\r\r", "\n\n"]


def rd_text(rng, latin=False):
    atoms = [a for a in RD_ATOMS if not latin or all(ord(ch) < 256 for ch in a)]
    return "".join(rng.choice(atoms) for _ in range(rng.randint(0, 10)))


def rd_bytes(rng, dec):
    t = rd_text(rng, latin=dec == "latin1")
    if dec in ("utf8", "ident"):
        b = t.encode("utf-8")
        if rng.random() < 0.25:
            i = rng.randint(0, len(b))
            b = b[:i] + rng.choice([b"\xff", b"\xc3", b"\xe2\x82", b"\x80"]) + b[i:]
    elif dec == "utf16le":
        b = t.encode("utf-16-le")
        if rng.random() < 0.25:
            i = 2 * rng.randint(0, len(b) // 2)
            b = b[:i] + rng.choice([b"\x00\xdc", b"\x3d\xd8", b"a"]) + b[i:]
    elif dec == "latin1":
        b = t.encode("latin-1")
    else:
        b = bytes(rng.choice([97, 10, 13, 255]) for _ in range(rng.randint(0, 6)))
    return b


def rd_chunks(rng, b):
    cuts = set(rng.sample(range(1, len(b)), min(len(b) - 1, rng.randint(0, 4)))) if len(b) > 1 else set()
    # cut between '\r' and '\n' on purpose sometimes
    for i in range(1, len(b)):
        if b[i - 1:i + 1] == b"\r\n" and rng.random() < 0.5:
            cuts.add(i)
    out, prev = [], 0
    for c in sorted(cuts) + [len(b)]:
        out.append(b[prev:c])
        prev = c
    return [x for x in out if x] if rng.random() < 0.8 else out


def rd_odd_chunk(rng):
    return rng.choice([{"t": "str", "v": cps_of("a\n")}, {"t": "none"}, {"t": "int", "v": 0},
                       {"t": "ba", "v": [97, 10]}, {"t": "bytes", "v": []}, {"t": "str", "v": []}])


def rd_dscript_entry(rng, hot=False):
    r = rng.random() * (0.3 if hot and rng.random() < 0.5 else 1)
    if r < 0.15:
        n = rng.randint(0, 6)
        start = rng.randint(0, 6)
        end = rng.randint(0, 7)
        sub = rng.random() < 0.3
        msg = str(UnicodeDecodeError("x", bytes(n), start, end, "r"))
        e = {"ude": [n, start, end], "udemsg": msg, "sub": sub}
        if rng.random() < (0.8 if hot else 0.4):
            e["startk"] = rng.choice(RD_STARTK)
        return e
    if r < 0.2:
        return {"uerr": "u" + str(rng.randint(0, 9))}
    if r < 0.25:
        return {"raise": "r" + str(rng.randint(0, 9))}
    if r < 0.3:
        return {"ret": rd_fresh(rng.choice([{"t": "str", "v": cps_of("ab")}, {"t": "none"},
                                            {"t": "tuple", "v": [{"t": "str", "v": []}]}] + RD_ODD_RET))}
    t = rd_text(rng)
    return {"ret": {"t": "tuple", "v": [{"t": "str", "v": cps_of(t)},
                                        {"t": "int", "v": rng.choice([0, 1, 2, 3, -1, 100])}]}}


def rd_lines(rng):
    k = rng.randint(1, 4)
    return [{"t": "str", "v": cps_of(rng.choice(["a\n", "b\r\n", "c\r", "d\x85", "e", "\n", "f "]))}
            for _ in range(k)]


def rd_op(rng):
    if rng.random() < 0.5:
        size = rng.choice([{"t": "int", "v": v} for v in [-1, -1, 0, 1, 2, 3, 5, 72]]
                          + [{"t": "none"}, {"t": "true"}])
        chars = rng.choice([{"t": "int", "v": v} for v in [-1, -1, 0, 1, 2, 3, 10]]
                           + [{"t": "true"}, {"t": "none"}])
        first = rng.choice([{"t": "false"}, {"t": "true"}, {"t": "int", "v": 0}, {"t": "int", "v": 1}])
        n = rng.choice([0, 1, 2, 3, 3])
        return ["read", size, chars, first][:n + 1]
    size = rng.choice([{"t": "none"}, {"t": "none"}] + [{"t": "int", "v": v} for v in [-1, 0, 1, 2, 4, 10]])
    keep = rng.choice([{"t": "true"}, {"t": "false"}, {"t": "int", "v": 0}, {"t": "str", "v": []},
                       {"t": "none"}, {"t": "int", "v": 1}])
    n = rng.choice([0, 1, 2, 2])
    return ["readline", size, keep][:n + 1]


# decoder answers that are no 2-tuple: exact lists and dicts (ceval.c:2414-2421 report "got N"),
# instances of classes with long names (the %.200s cut at :2374), bytearrays
RD_ODD_RET = [
    {"t": "list", "v": [{"t": "str", "v": cps_of("a")}, {"t": "int", "v": 1}, {"t": "int", "v": 2}]},
    {"t": "list", "v": [{"t": "str", "v": cps_of("ab")}, {"t": "int", "v": 1}]},
    {"t": "list", "v": [{"t": "str", "v": cps_of("a")}]},
    {"t": "list", "v": [{"t": "int", "v": k} for k in range(5)]},
    {"t": "dict", "v": [{"t": "str", "v": cps_of("a")}, {"t": "int", "v": 1}, {"t": "int", "v": 2}]},
    {"t": "dict", "v": [{"t": "str", "v": cps_of("q")}, {"t": "int", "v": 7}]},
    {"t": "named", "n": "T" * 250}, {"t": "named", "n": "\u00e9" * 150}, {"t": "named", "n": "N" * 199 + "\u00e9"},
    {"t": "named", "n": "Short"},
    {"t": "tuple", "v": [{"t": "ba", "v": [97, 10, 98]}, {"t": "int", "v": 1}]},
    {"t": "ba", "v": [1, 2]}, {"t": "ba", "v": [1, 2, 3]},
]


def rd_fresh(j):
    """A private copy of a template answer: gen_codecspy_read rewrites a chosen 2-tuple's first item
    in place (rd_sub), which would otherwise change the shared RD_ODD_RET entry for later cases,
    including ones with no subs table."""
    import json
    return json.loads(json.dumps(j))


# instances of a str subclass (SubS in run_codecspy_read): {"t": "sub", "i": k} holds subs[k]
RD_SUBS = ["ab\r", "x\ny", "q", "\n", "a\r", "", "e\r\n", "\r"]


def rd_sub(rng):
    return {"t": "sub", "i": rng.randrange(len(RD_SUBS))}


def rd_lines_sub(rng):
    out = []
    for x in rd_lines(rng):
        r = rng.random()
        if r < 0.3:
            out.append(rd_sub(rng))
        elif r < 0.36:
            out.append(rng.choice([{"t": "int", "v": 3}, {"t": "bytes", "v": [97]}, {"t": "none"}]))
        else:
            out.append(x)
    return out


def rd_jbytes(rng):
    return [rng.choice([97, 98, 10, 13]) for _ in range(rng.randint(0, 3))]


def rd_join_lines(rng, cbt):
    """A linebuffer for b''.join / bytearray.join (:486): bytes, bytearray and bytearray-subclass
    (BAS) items, and MB items whose __buffer__ changes an earlier or later bytearray item (or the
    separator) in place, grows it (BufferError while exported), raises, or answers a view of it.
    Some BAS and MB items get a __release_buffer__ (BASR, MBR: "rel") that logs, then sets
    reader.bytebuffer, changes or grows a bytearray item or the separator, or raises (reported to
    sys.unraisablehook, which logs and may set reader.bytebuffer)."""
    items = []
    for _ in range(rng.randint(1, 5)):
        r = rng.random()
        if r < 0.3:
            items.append({"t": "basr" if rng.random() < 0.3 else "bas", "v": rd_jbytes(rng)})
        elif r < 0.45:
            items.append({"t": "ba", "v": rd_jbytes(rng)})
        elif r < 0.55:
            items.append({"t": "bytes", "v": rd_jbytes(rng)})
        else:
            items.append({"t": "mb"})
    heap = [i for i, x in enumerate(items) if x["t"] in ("ba", "bas", "basr")]
    # a view of a BASR item would run its __release_buffer__ when the memoryview dies (out of scope)
    vheap = [i for i in heap if items[i]["t"] != "basr"]
    for i, x in enumerate(items):
        if x["t"] == "basr" or (x["t"] == "mb" and rng.random() < 0.4):
            rop = rng.choice(["none", "bb", "bb", "set", "set", "grow", "grow", "raise", "raise"])
            rel = {"i": i, "rop": rop, "c": rng.choice([0, 120, 10]), "rb": rd_jbytes(rng)}
            if rop in ("set", "grow"):
                ks = list(heap) + (["sep"] if cbt == "bytearray" else [])
                if ks:
                    rel["rk"] = rng.choice(ks)
                else:
                    rel["rop"] = "raise"
            x["rel"] = rel
        if x["t"] != "mb":
            continue
        ops = ["none", "raise"] + (["set", "set", "grow", "grow", "view", "view"] if heap else [])
        if cbt == "bytearray":
            ops += ["set", "grow"]
        op = rng.choice(ops)
        x.update({"i": i, "op": op, "ans": rd_jbytes(rng), "c": rng.choice([0, 120, 10])})
        if op == "view" and not vheap:
            op = x["op"] = "none"
        if op in ("set", "grow", "view"):
            ks = list(vheap) if op == "view" else list(heap) + (["sep"] if cbt == "bytearray" else [])
            x["k"] = rng.choice(ks) if ks else "sep"
        if op == "view":
            x["off"] = rng.randint(0, 3)
    return items


@gen("codecspy", 6)
def gen_codecspy_read(rng):
    dec = rng.choice(["utf8", "utf8", "utf16le", "latin1", "ident", "script"])
    if dec == "ident":
        cbt = rng.choice(["bytes", "bytes", "bytearray", "bytearray", "bytearray", "str"])
    else:
        cbt = rng.choice(["str"] * 8 + ["bytes", "bytearray"])
    b = rd_bytes(rng, dec)
    chunks = [{"t": "bytes", "v": list(x)} for x in rd_chunks(rng, b)]
    if rng.random() < 0.1:
        chunks.insert(rng.randint(0, len(chunks)), rd_odd_chunk(rng))
    case = {"mod": "unicodeobj", "fn": "codecspy_read", "dec": dec, "cbt": cbt,
            "errors": rng.choice(["strict", "strict", "replace", "ignore"]), "chunks": chunks}
    # decode as a class property: 1 logs each load, 2 also sets self.errors = 'ignore' (:510 loads
    # self.decode before reading self.errors)
    pload = rng.choice([0] * 6 + [1, 2])
    if pload:
        case["pload"] = pload
    hot = dec == "script" and rng.random() < 0.5
    if dec == "script":
        case["dscript"] = [rd_dscript_entry(rng, hot) for _ in range(rng.randint(1 if hot else 0, 6))]
        if hot:
            n, start = rng.randint(0, 6), rng.randint(0, 6)
            case["dscript"][0] = {"ude": [n, start, start + 1], "sub": False, "startk": rng.choice(RD_STARTK),
                                  "udemsg": str(UnicodeDecodeError("x", bytes(n), start, start + 1, "r"))}
            if not chunks:
                case["chunks"] = chunks = [{"t": "bytes", "v": [97, 10, 98]}]
        elif rng.random() < 0.3:
            # a list, dict, long-named instance or bytearray as the decoder's answer (:510)
            case["dscript"].insert(0, {"ret": rd_fresh(rng.choice(RD_ODD_RET))})
            if not chunks:
                case["chunks"] = chunks = [{"t": "bytes", "v": [97, 10, 98]}]
    init = {}
    if rng.random() < 0.1:
        init["bytebuffer"] = rng.choice([{"t": "bytes", "v": [0xc3]}, {"t": "ba", "v": []},
                                         {"t": "str", "v": cps_of("x")}, {"t": "bytes", "v": [13]}])
    if rng.random() < 0.2:
        if cbt == "str":
            init["charbuffer"] = rng.choice([{"t": "str", "v": cps_of(s)} for s in ["ab\r", "x\ny", "\n", "q"]]
                                            + [{"t": "none"}])
        else:
            init["charbuffer"] = rng.choice([{"t": "bytes", "v": [97, 13]}, {"t": "bytes", "v": [10]},
                                             {"t": "ba", "v": [97, 10, 98]}, {"t": "ba", "v": []}])
    if cbt == "bytearray" and rng.random() < 0.2:
        init["linebuffer"] = [rng.choice([{"t": "ba", "v": [97, 10]}, {"t": "bytes", "v": [98, 13, 10]},
                                          {"t": "ba", "v": [99]}]) for _ in range(rng.randint(1, 4))]
    subs = cbt == "str" and rng.random() < 0.3
    if subs:
        case["subs"] = [cps_of(t) for t in RD_SUBS]
        if rng.random() < 0.4:
            init["charbuffer"] = rd_sub(rng)
        for e in case.get("dscript", []):
            if "ret" in e and e["ret"]["t"] == "tuple" and len(e["ret"]["v"]) == 2 and rng.random() < 0.5:
                e["ret"]["v"][0] = rd_sub(rng)
    if cbt == "str" and rng.random() < (0.5 if subs else 0.2):
        init["linebuffer"] = rd_lines_sub(rng) if subs else rd_lines(rng)
    jl = cbt in ("bytes", "bytearray") and rng.random() < 0.35
    if jl:
        init["linebuffer"] = rd_join_lines(rng, cbt)
        if rng.random() < 0.5:
            case["uh"] = True
    case["init"] = init
    case["ops"] = [rd_op(rng) for _ in range(rng.randint(1, 5))]
    if hot and rng.random() < 0.6:
        # exc.start is read only under firstline (readline passes firstline=True)
        case["ops"][0] = rng.choice([["readline"], ["read", {"t": "int", "v": 72}, {"t": "int", "v": -1},
                                                    {"t": "true"}]])
    if subs and rng.random() < 0.3:
        # readline(size=-1) over an empty stream: read(-1, firstline=True) returns the SubS
        # charbuffer itself, so isinstance(data, str) and data.endswith("\r") run (:569-570)
        case["chunks"] = []
        init.pop("linebuffer", None)
        init["charbuffer"] = rd_sub(rng)
        case["ops"][0] = ["readline", {"t": "int", "v": -1}] + rng.choice([[], [{"t": "false"}]])
    if jl:
        # read() merges the linebuffer through the join first; readline would hand the BAS/MB
        # items themselves to splitlines/+= (the harness has no hooks for them)
        case["ops"] = [op if op[0] == "read" else ["read"] for op in case["ops"]]
    return case


@gen("codecspy", 2)
def gen_codecspy_join(rng):
    # read() over a bytes/bytearray reader whose linebuffer is merged by the join at :486
    cbt = rng.choice(["bytes", "bytearray"])
    b = rd_bytes(rng, "ident")
    ops = [rd_op(rng) for _ in range(rng.randint(1, 3))]
    case = {"mod": "unicodeobj", "fn": "codecspy_read", "dec": "ident", "cbt": cbt,
            "errors": "strict", "chunks": [{"t": "bytes", "v": list(x)} for x in rd_chunks(rng, b)],
            "init": {"linebuffer": rd_join_lines(rng, cbt)},
            "ops": [op if op[0] == "read" else ["read"] for op in ops]}
    if rng.random() < 0.5:
        case["uh"] = True
    return case


@run("codecspy_read")
def run_codecspy_read(c):
    import codecs
    log = []
    chunks = [st_dec(x, None) for x in c["chunks"]]

    class Stream:
        def read(self, *a):
            log.append(["read", [st_enc(x) for x in a]])
            return chunks.pop(0) if chunks else b""

    dscript = list(c.get("dscript", []))
    reader = []

    class Idx:
        def __init__(self, k):
            self.k = k

        def __index__(self):
            log.append(["index", self.k])
            return self.k

    class IdxR:
        def __index__(self):
            log.append(["index", "r"])
            raise ValueError("idx")

    def p_raise(self):
        log.append(["start"])
        raise ValueError("prop")

    def p_mut(self):
        log.append(["start"])
        reader[0].errors = "ignore"
        return 2

    def alt(data, errors):
        log.append(["alt", st_enc(data), st_enc(errors)])
        return ("Z", len(data))

    class Rb:
        def __init__(self, k):
            self.k = k

        def __index__(self):
            log.append(["index", self.k])
            reader[0].__dict__["decode"] = alt
            return self.k

    def p_rbmut(self):
        log.append(["start"])
        reader[0].__dict__["decode"] = alt
        return 2

    def start_cls(k):
        if k.startswith("int_"):
            v = rd_tag(k[4:])
        elif k.startswith("idx_"):
            v = Idx(rd_tag(k[4:]))
        elif k.startswith("rb_"):
            v = Rb(rd_tag(k[3:]))
        elif k == "rbmut":
            v = property(p_rbmut)
        else:
            v = {"none": None, "str": "x", "bytes": b"x", "float": 1.5, "idxr": IdxR(),
                 "raise": property(p_raise), "mut": property(p_mut)}[k]
        return type("UDE_" + k, (UnicodeDecodeError,), {"start": v})

    def sdecode(self, data, errors):
        log.append(["decode", st_enc(data), st_enc(errors)])
        if not dscript:
            return ("", 0)
        r = dscript.pop(0)
        if "ude" in r:
            n, start, end = r["ude"]
            cls = start_cls(r["startk"]) if "startk" in r else UDESub if r["sub"] else UnicodeDecodeError
            raise cls("x", bytes(n), start, end, "r")
        if "uerr" in r:
            raise UnicodeError(r["uerr"])
        if "raise" in r:
            raise ValueError(r["raise"])
        return rd_dec(r["ret"])

    def logged(f):
        def d(self, data, errors):
            log.append(["decode", st_enc(data), st_enc(errors)])
            return f(data, errors)
        return d

    subs = [s_of(x) for x in c.get("subs", [])]

    class BAS(bytearray):
        pass

    def rel_run(sp, holder):
        log.append(["release", sp["i"]])
        rop = sp["rop"]
        if rop == "bb":
            reader[0].bytebuffer = bytes(sp["rb"])
        elif rop == "raise":
            raise ValueError("rel")
        elif rop in ("set", "grow"):
            t = reader[0]._empty_charbuffer if sp["rk"] == "sep" else holder[sp["rk"]]
            if rop == "set":
                t[0] = sp["c"]
            else:
                t.append(sp["c"])

    lbhold = []

    class BASR(bytearray):
        def __release_buffer__(self, mv):
            rel_run(self.rel, lbhold)

    class MB:
        def __init__(self, spec, tgt):
            self.spec = spec
            self.tgt = tgt

        def __buffer__(self, flags):
            sp = self.spec
            log.append(["buffer", sp["i"]])
            t = reader[0]._empty_charbuffer if sp.get("k") == "sep" else self.tgt
            op = sp["op"]
            if op == "raise":
                raise ValueError("mb")
            if op == "set":
                t[0] = sp["c"]
            elif op == "grow":
                t.append(sp["c"])
            elif op == "view":
                return memoryview(t)[sp["off"]:]
            return memoryview(bytes(sp["ans"]))

    class MBR(MB):
        def __release_buffer__(self, mv):
            rel_run(self.spec["rel"], lbhold)

    def uhook(u):
        log.append(["unraisable", type(u.exc_value).__name__, u.err_msg])
        if c.get("uh"):
            reader[0].bytebuffer = b"u"

    def exported(x):
        try:
            x.append(0)
        except BufferError:
            return True
        x.pop()
        return False

    class SubS(str):
        def __str__(self):
            raise AssertionError("SubS.__str__")

        def endswith(self, *a):
            log.append(["endswith", st_enc(a[0])])
            return str.endswith(self, *a)

    def rd_dec(j):
        if j["t"] == "sub":
            return SubS(subs[j["i"]])
        if j["t"] == "list":
            return [rd_dec(x) for x in j["v"]]
        if j["t"] == "dict":
            return {rd_dec(x): 0 for x in j["v"]}
        if j["t"] == "named":
            return type(j["n"], (), {})()
        if j["t"] == "tuple":
            return tuple(rd_dec(x) for x in j["v"])
        return st_dec(j, None)

    def rd_enc(v):
        if type(v) in (BAS, BASR):
            return {"t": "bas", "v": list(v)}
        if type(v) is SubS:
            return {"t": "sub", "v": cps_of(str.__str__(v))}
        if type(v) is list:
            return {"t": "list", "v": [rd_enc(x) for x in v]}
        if type(v) is tuple:
            return {"t": "tuple", "v": [rd_enc(x) for x in v]}
        return st_enc(v)

    dec = c["dec"]
    ns = {"decode": {"utf8": logged(codecs.utf_8_decode), "utf16le": logged(codecs.utf_16_le_decode),
                     "latin1": logged(codecs.latin_1_decode),
                     "ident": logged(lambda d, e: (bytes(d), len(d))), "script": sdecode}[dec]}
    pload = c.get("pload", 0)
    if pload:
        orig = ns["decode"]

        def getter(self):
            log.append(["load"])
            if pload == 2:
                self.errors = "ignore"
            d = self.__dict__.get("decode")
            return d if d is not None else orig.__get__(self)
        ns["decode"] = property(getter)
    if c["cbt"] == "bytes":
        ns["charbuffertype"] = bytes
    elif c["cbt"] == "bytearray":
        ns["charbuffertype"] = bytearray
    K = type("K", (codecs.StreamReader,), ns)
    r = K(Stream(), c["errors"])
    reader.append(r)
    init = c["init"]
    if "bytebuffer" in init:
        r.bytebuffer = st_dec(init["bytebuffer"], None)
    if "charbuffer" in init:
        r.charbuffer = rd_dec(init["charbuffer"])
    lbh = []
    if "linebuffer" in init:
        lb = [BAS(x["v"]) if x["t"] == "bas" else BASR(x["v"]) if x["t"] == "basr"
              else None if x["t"] == "mb" else rd_dec(x)
              for x in init["linebuffer"]]
        for k, x in enumerate(init["linebuffer"]):
            if x["t"] == "basr":
                lb[k].rel = x["rel"]
        lbhold.extend(lb)
        for k, x in enumerate(init["linebuffer"]):
            if x["t"] == "mb":
                kk = x.get("k")
                lb[k] = (MBR if "rel" in x else MB)(x, lb[kk] if isinstance(kk, int) else None)
        lbh = [y for y in lb if isinstance(y, bytearray)]
        r.linebuffer = lb
    steps = []
    old_hook = sys.unraisablehook
    sys.unraisablehook = uhook
    try:
        run_codecspy_read_ops(c, r, steps, lbh, rd_enc, exported)
    finally:
        sys.unraisablehook = old_hook
    return {"steps": steps, "log": log}


def run_codecspy_read_ops(c, r, steps, lbh, rd_enc, exported):
    for op in c["ops"]:
        args = [st_dec(x, None) for x in op[1:]]
        f = r.read if op[0] == "read" else r.readline
        got = []

        def call():
            v = f(*args)
            got.append(v)
            return rd_enc(v)
        res = common.py_result(call)
        step = {"res": res, "st": [rd_enc(r.bytebuffer), rd_enc(r.charbuffer), rd_enc(r.linebuffer)]}
        if c["cbt"] == "bytearray":
            # identity: _empty_charbuffer is one object shared with charbuffer and readline's line
            step["al"] = [rd_enc(r._empty_charbuffer), r.charbuffer is r._empty_charbuffer,
                          bool(got) and got[0] is r._empty_charbuffer]
        if lbh:
            step["lbh"] = [[list(y), exported(y)] for y in lbh]
        steps.append(step)


# ==== _PyUnicodeWriter internals (slice writer; fn names uw_core, uw_asciidec) ====
#
# uw_core drives the private writer through ctypes: _PyUnicodeWriter_Init on a struct of ours, or
# PyUnicodeWriter_Create, whose result is a _PyUnicodeWriter. The two macros
# (_PyUnicodeWriter_Prepare, _PyUnicodeWriter_PrepareKind) are header text and are expanded
# here; every function they call is CPython's. min_length and overallocate are set directly, as
# CPython's own callers do. After each call the fields are read back. _PyUnicodeWriter_InitWithBuffer
# is not exported, so uw_asciidec reaches it through bytes.decode('ascii', h), its caller in
# PyUnicode_DecodeASCII, with the handlers that do not call back into Python.

UW_CH = [0, 1, 65, 97, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x20ac, 0xd800, 0xfffd, 0xffff, 0x10000, 0x1f600,
         0x10ffff]
UW_HUGE = [M, M - 1, 2 ** 61, 2 ** 62 + 5]


def uw_str(rng):
    pool = rng.sample(UW_CH, rng.choice([1, 2, 3, 5]))
    n = rng.choice([0, 1, 1, 2, 3, 4, 7, 20])
    return [rng.choice(pool) for _ in range(n)]


def uw_len(rng):
    r = rng.random()
    if r < 0.08:
        return rng.choice(UW_HUGE)
    return rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 8, 16, 17, 31, 100, 1000])


def uw_op(rng):
    r = rng.random()
    if r < 0.12:
        return {"op": "prepare", "n": uw_len(rng), "m": rng.choice([0, 127, 128, 255, 256, 0xffff,
                                                                    0x10000, 0x10ffff])}
    if r < 0.18:
        return {"op": "kind", "k": rng.choice([1, 2, 4])}
    if r < 0.32:
        return {"op": "char", "c": rng.choice(UW_CH)}
    if r < 0.5:
        return {"op": "str", "s": uw_str(rng)}
    if r < 0.62:
        s = uw_str(rng)
        a = rng.randint(0, len(s))
        b = rng.choice([a, len(s), rng.randint(a, len(s))])
        if rng.random() < 0.2:
            a, b = 0, len(s)
        return {"op": "sub", "s": s, "a": a, "b": b}
    if r < 0.74:
        b = [rng.choice([0, 1, 65, 97, 0x7f]) if rng.random() < 0.15 else rng.choice([65, 97, 0x7f, 48])
             for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 12]))]
        return {"op": "ascii", "s": b, "n": rng.choice([-1, -1, len(b), rng.randint(0, len(b))])}
    if r < 0.84:
        b = [rng.choice([0, 65, 0x7f, 0x80, 0xe9, 0xff]) for _ in range(rng.choice([0, 1, 2, 3, 6]))]
        return {"op": "latin1", "s": b, "n": rng.choice([len(b), rng.randint(0, len(b))])}
    if r < 0.93:
        return {"op": "over", "v": rng.random() < 0.5}
    return {"op": "minlen", "n": rng.choice([0, 1, 3, 10, 50]) if rng.random() < 0.95 else 2 ** 61}


@gen("writer", 4)
def gen_uw_core(rng):
    r = rng.random()
    if r < 0.5:
        start = {"t": "init"}
    else:
        start = {"t": "create", "n": rng.choice([0, 0, 1, 2, 5, 16, 100, -1]) if rng.random() < 0.95
                 else rng.choice(UW_HUGE)}
    ops = [uw_op(rng) for _ in range(rng.choice([0, 1, 2, 3, 4, 6, 9]))]
    if rng.random() < 0.25:
        # Readonly shapes: overallocate off, a whole str (or ASCII bytes) first, then more.
        first = rng.choice([{"op": "str", "s": uw_str(rng)}, {"op": "ascii", "s": [97, 98], "n": -1},
                            {"op": "ascii", "s": [97], "n": 1}])
        ops = [{"op": "over", "v": False}, first] + ops
    return {"mod": "unicodeobj", "fn": "uw_core", "start": start, "ops": ops}


@gen("writer", 1)
def gen_uw_asciidec(rng):
    pool = rng.sample([0, 65, 97, 0x7f, 0x80, 0xc3, 0xe9, 0xff], rng.choice([1, 2, 3, 4]))
    b = [rng.choice(pool) for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 9]))]
    return {"mod": "unicodeobj", "fn": "uw_asciidec", "b": b,
            "h": rng.choice(["replace", "surrogateescape", "ignore"])}


_UW = None


def uw_api():
    global _UW
    if _UW is not None:
        return _UW
    import ctypes

    class W(ctypes.Structure):
        _fields_ = [("buffer", ctypes.c_void_p), ("data", ctypes.c_void_p), ("kind", ctypes.c_int),
                    ("maxchar", ctypes.c_uint32), ("size", ctypes.c_ssize_t), ("pos", ctypes.c_ssize_t),
                    ("min_length", ctypes.c_ssize_t), ("min_char", ctypes.c_uint32),
                    ("overallocate", ctypes.c_ubyte), ("readonly", ctypes.c_ubyte)]

    # A handle of our own: ctypes.pythonapi's function objects are shared with the public-writer
    # section above, which sets PyUnicodeWriter_Create's restype to c_void_p.
    api = ctypes.PyDLL("python-uw", handle=ctypes.pythonapi._handle)
    PW, N, I = ctypes.POINTER(W), ctypes.c_ssize_t, ctypes.c_int
    for name, args in [("PrepareInternal", [PW, N, ctypes.c_uint32]), ("PrepareKindInternal", [PW, I]),
                       ("WriteChar", [PW, ctypes.c_uint32]), ("WriteStr", [PW, ctypes.py_object]),
                       ("WriteSubstring", [PW, ctypes.py_object, N, N]),
                       ("WriteASCIIString", [PW, ctypes.c_char_p, N]),
                       ("WriteLatin1String", [PW, ctypes.c_char_p, N])]:
        f = getattr(api, "_PyUnicodeWriter_" + name)
        f.restype, f.argtypes = I, args
    api._PyUnicodeWriter_Init.restype, api._PyUnicodeWriter_Init.argtypes = None, [PW]
    api._PyUnicodeWriter_Finish.restype, api._PyUnicodeWriter_Finish.argtypes = ctypes.py_object, [PW]
    api.PyUnicodeWriter_Create.restype, api.PyUnicodeWriter_Create.argtypes = PW, [N]
    api.PyUnicodeWriter_Finish.restype, api.PyUnicodeWriter_Finish.argtypes = ctypes.py_object, [PW]
    _UW = (W, api)
    return _UW


def uw_tag(addr, args):
    if not addr:
        return "none"
    if addr == id(""):
        return "empty"
    for c in range(256):
        if addr == id(chr(c)):
            return "latin1"
    if any(addr == id(a) for a in args):
        return "arg"
    return "fresh"


def uw_state(w, args):
    return [w.pos, w.size, w.kind, w.maxchar, bool(w.readonly), uw_tag(w.buffer, args)]


def uw_obj(r, args):
    return [cps_of(r), kind_of(r), uw_tag(id(r), args)]


def uw_step(api, p, op, args):
    k = op["op"]
    w = p.contents
    if k == "prepare":
        n, m = op["n"], op["m"]
        if not (m <= w.maxchar and n <= w.size - w.pos) and n != 0:
            api._PyUnicodeWriter_PrepareInternal(p, n, m)
    elif k == "kind":
        if not op["k"] <= w.kind:
            api._PyUnicodeWriter_PrepareKindInternal(p, op["k"])
    elif k == "char":
        api._PyUnicodeWriter_WriteChar(p, op["c"])
    elif k == "str":
        s = s_of(op["s"])
        args.append(s)
        api._PyUnicodeWriter_WriteStr(p, s)
    elif k == "sub":
        s = s_of(op["s"])
        args.append(s)
        api._PyUnicodeWriter_WriteSubstring(p, s, op["a"], op["b"])
    elif k == "ascii":
        api._PyUnicodeWriter_WriteASCIIString(p, bytes(op["s"]), op["n"])
    elif k == "latin1":
        api._PyUnicodeWriter_WriteLatin1String(p, bytes(op["s"]), op["n"])
    elif k == "over":
        w.overallocate = 1 if op["v"] else 0
    else:
        w.min_length = op["n"]


@run("uw_core")
def run_uw_core(c):
    import ctypes
    W, api = uw_api()
    st = c["start"]
    if st["t"] == "init":
        w = W()
        p = ctypes.pointer(w)
        api._PyUnicodeWriter_Init(p)
        fin = api._PyUnicodeWriter_Finish
    else:
        p = api.PyUnicodeWriter_Create(st["n"])
        fin = api.PyUnicodeWriter_Finish
    args = []
    first = uw_state(p.contents, args)
    steps = []
    for op in c["ops"]:
        t = common.py_result(lambda: uw_step(api, p, op, args))
        steps.append([{"ok": None} if "ok" in t else t, uw_state(p.contents, args)])
    saved = [cps_of(a) for a in args]
    r = common.py_result(lambda: uw_obj(fin(p), args))
    # A str the caller still holds must not have been written to.
    assert saved == [cps_of(a) for a in args], "writer mutated a caller's str"
    return [first, steps, r]


@run("uw_asciidec")
def run_uw_asciidec(c):
    return uw_obj(bytes(c["b"]).decode("ascii", c["h"]), [])


# ==== cmtr slice (fn names cmtr_*): PyUnicode_BuildEncodingMap, encoding_map_lookup,
# EncodingMap.size, and str.translate / PyUnicode_Translate with every table and handler ====

CMTR_CH = [0, 1, 65, 97, 127, 128, 255, 256, 0x7ff, 0x800, 0x20ac, 0xd800, 0xfffd, 0xfffe, 0xffff,
           0x10000, 0x10ffff]


def cmtr_table(rng):
    r = rng.random()
    if r < 0.05:
        return []
    if r < 0.3:
        # many distinct rows (c >> 7): 253, 254 or 255 of them, around the dict fallback
        # or far more (300..511), so the 255-row threshold is crossed inside the first 256
        # characters and the rest lies past the 256-character cut
        nrows = rng.choice([253, 254, 254, 255, 255, 300, 400, 511])
        rows = rng.sample(range(1, 512), nrows)
        t = [0] + [k * 128 + rng.randrange(128) for k in rows]
        for _ in range(rng.choice([0, 0, 1, 2])):
            i = rng.randrange(1, len(t))
            t[i] = rng.choice([0xfffe, t[rng.randrange(1, len(t))], 0, 0x10000, rng.randrange(1, 0x10000)])
        if rng.random() < 0.2:
            t += [rng.choice(CMTR_CH) for _ in range(rng.randint(1, 4))]
        return t
    if r < 0.65:
        n = rng.choice([1, 2, 128, 200, 255, 256, 256, 257, 300])
        t = list(range(n)) if rng.random() < 0.6 else [rng.choice(CMTR_CH) for _ in range(n)]
        if rng.random() < 0.7 and t:
            t[0] = 0
        for _ in range(rng.randint(0, 6)):
            if len(t) > 1:
                t[rng.randrange(1, len(t))] = rng.choice(CMTR_CH + [rng.randrange(0x110000)])
        return t
    t = [rng.choice(CMTR_CH) for _ in range(rng.randint(1, 8))]
    if rng.random() < 0.6:
        t[0] = 0
    return t


@gen("cmtr", 3)
def gen_cmtr_build(rng):
    t = cmtr_table(rng)
    pool = list(set(t)) or [0]
    probes = [rng.choice(pool) for _ in range(4)] + rng.sample(CMTR_CH, 4)
    probes += [rng.choice(pool) ^ rng.randrange(1, 128) for _ in range(2)]
    probes = [p for p in probes if 0 <= p <= 0x10ffff]
    c = {"mod": "unicodeobj", "fn": "cmtr_build", "table": t, "probes": probes}
    r = rng.random()
    if r < 0.08:
        # PyUnicode_BuildEncodingMap through the C API with an object that is not a str
        c["arg"] = "other"
        c["obj"] = rng.choice(["int", "bytes", "none", "list"])
    elif r < 0.16:
        c["arg"] = "sub"  # a str subclass passes PyUnicode_Check
    return c


CMTR_TR_ALPH = [97, 98, 99, 32, 0, 127, 0xe9, 0x20ac, 0x1f600]


def cmtr_item(rng):
    r = rng.random()
    if r < 0.2:
        return {"t": "none"}
    if r < 0.5:
        return {"t": "int", "v": rng.choice([0, 65, 120, 127, 128, 255, 0x20ac, 0x10ffff, 0x110000, -1,
                                             2 ** 31, 2 ** 63, 2 ** 64, -2 ** 63])}
    if r < 0.55:
        return {"t": "bool", "v": rng.random() < 0.5}
    if r < 0.8:
        return {"t": "str", "s": rng.choice([[], [120], [0x7f], [0x80], [0xe9], [120, 121], [0x1f600],
                                             [0xe9, 0x20ac, 97]])}
    if r < 0.86:
        return {"t": rng.choice(["bytes", "float"])}
    return {"t": rng.choice(LK_KINDS)}


@gen("cmtr", 4)
def gen_cmtr_tr(rng):
    if rng.random() < 0.6:
        s = [rng.choice([97, 98, 99, 32]) for _ in range(rng.randint(0, 8))]
    else:
        s = [rng.choice(CMTR_TR_ALPH) for _ in range(rng.randint(0, 8))]
    kind = rng.choice(["dict", "list", "custom", "custom"])
    if kind == "list":
        n = rng.choice([0, 1, 98, 100, 128, 256])
        table = [[k, cmtr_item(rng)] for k in range(n)]
        table = [[k, v] for k, v in table if v["t"] not in LK_EXC]
        if len(table) != n:
            kind = "custom"
    else:
        keys = list(dict.fromkeys(s + rng.sample(CMTR_TR_ALPH, 2)))
        table = [[k, cmtr_item(rng)] for k in keys if rng.random() < 0.75]
        if kind == "dict" and any(v["t"] in LK_EXC for _, v in table):
            kind = "custom"
    c = {"mod": "unicodeobj", "fn": "cmtr_tr", "s": s, "table": table, "kind": kind,
         "missing": rng.choice(["LookupError", "KeyError", "IndexError"])}
    if rng.random() < 0.3:
        c["mode"] = "translate"
        return c
    c["mode"] = "api"
    c["arg"] = "str" if rng.random() < 0.95 else "int"
    c["null"] = rng.random() < 0.04
    c["errors"] = rng.choice([None, "strict", "ignore", "replace", "backslashreplace", "xmlcharrefreplace",
                              "surrogateescape", "uo_no_such_handler", "script", "script", "script",
                              "long", "long"])
    if c["errors"] == "long":
        c["errors"] = cmtr_long_name(rng)
    script = []
    for _ in range(rng.randint(1, 4)):
        r = rng.random()
        if r < 0.1:
            script.append({"t": "raise"})
        elif r < 0.2:
            script.append({"t": "bad", "form": rng.randint(0, 2)})
        else:
            pos, rel = (rng.choice([0, 0, 0, 1, -1]), True) if rng.random() < 0.7 else (rng.choice(CB_POS), False)
            script.append({"t": "ret", "rep": cps_of(rng.choice(["", "x", "\xe9", "\U0001f600"])), "pos": pos,
                           "rel": rel})
    c["script"] = script
    return c


CMTR_NAME_CH = ["a", "\xe9", "\u20ac", "\U0001f600"]


def cmtr_long_name(rng):
    """An unregistered handler name of 399/400/401/1000 UTF-8 bytes, or one whose last character
    straddles byte 400 (2, 3 or 4 bytes), or with a NUL (C cuts the name there)."""
    r = rng.random()
    if r < 0.4:
        n = rng.choice([1, 398, 399, 400, 401, 402, 1000])
        return "uo_" + "a" * (n - 3)
    if r < 0.8:
        wide = rng.choice(CMTR_NAME_CH[1:])
        width = len(wide.encode())
        start = rng.randint(400 - width + 1, 400)  # its bytes start..start+width-1 hold byte 400
        if rng.random() < 0.3:
            start = rng.choice([400 - width, 401])  # just fits, or just past
        tail = "".join(rng.choice(CMTR_NAME_CH) for _ in range(rng.randint(0, 3)))
        return "uo_" + "a" * (start - 1 - 3) + wide + tail
    if r < 0.9:
        return "".join(rng.choice(CMTR_NAME_CH) for _ in range(rng.randint(100, 400)))
    return "uo_" + "a" * rng.choice([0, 5, 450]) + "\x00" + "b" * rng.choice([0, 500])


def cmtr_conv(v):
    t = v["t"]
    if t == "none":
        return None
    if t in ("int", "bool"):
        return v["v"]
    if t == "str":
        return s_of(v["s"])
    if t == "bytes":
        return b"x"
    if t == "float":
        return 1.5
    return v


class CmtrMapping:
    def __init__(self, table, missing):
        self.d = {k: cmtr_conv(v) for k, v in table}
        self.missing = {"LookupError": LookupError, "KeyError": KeyError, "IndexError": IndexError}[missing]

    def __getitem__(self, k):
        if k not in self.d:
            raise self.missing(k)
        v = self.d[k]
        if isinstance(v, dict):
            raise LK_EXC[v["t"]]("boom")
        return v


def cmtr_mapping(c):
    if c["kind"] == "dict":
        return {k: cmtr_conv(v) for k, v in c["table"]}
    if c["kind"] == "list":
        return [cmtr_conv(v) for _, v in c["table"]]
    return CmtrMapping(c["table"], c["missing"])


class CmtrStr(str):
    pass


@run("cmtr_build")
def run_cmtr_build(c):
    import codecs
    arg = c.get("arg", "str")
    if arg == "other":
        f = ctypes.pythonapi.PyUnicode_BuildEncodingMap
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object]
        obj = {"int": 5, "bytes": bytes(c["table"][:3]) if all(x < 256 for x in c["table"][:3]) else b"x",
               "none": None, "list": c["table"]}[c["obj"]]
        f(obj)
        raise AssertionError("PyUnicode_BuildEncodingMap accepted a non-str")
    table = s_of(c["table"])
    if arg == "sub":
        table = CmtrStr(table)
    m = codecs.charmap_build(table)
    kind = ["dict", [[k, v] for k, v in m.items()]] if isinstance(m, dict) else ["trie", m.size()]
    probes = [common.py_result(lambda p=p: list(codecs.charmap_encode(chr(p), "strict", m)[0]))
              for p in c["probes"]]
    return [kind, probes]


@run("cmtr_tr")
def run_cmtr_tr(c):
    import codecs
    import ctypes
    s, m = s_of(c["s"]), cmtr_mapping(c)
    if c["mode"] == "translate":
        return cps_of(s.translate(m))
    errors = c["errors"]
    if errors == "script":
        codecs.register_error("uo_cmtr", tr_handler(c["script"]))
        e = b"uo_cmtr"
    else:
        e = None if errors is None else errors.encode()
    arg = s if c["arg"] == "str" else 5
    if c["null"]:
        f = ctypes.pythonapi.PyUnicode_Translate
        f.restype = ctypes.py_object
        f.argtypes = [ctypes.py_object, ctypes.c_void_p, ctypes.c_char_p]
        try:
            return cps_of(f(arg, None, e))
        finally:
            f.argtypes = [ctypes.py_object, ctypes.py_object, ctypes.c_char_p]
    return cps_of(TRANSLATE(arg, m, e))


# ==== scc slice (fn names scc_*): search and comparison of str ====

SCC_ALPH = [0, 0x41, 0x42, 0x61, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x141, 0x142, 0x241, 0x4100,
            0xd800, 0xdfff, 0xfffe, 0xffff, 0x10000, 0x10041, 0x10141, 0x1f600, 0x10ffff]
SCC_KPOOL = {1: [c for c in SCC_ALPH if c < 256], 2: [c for c in SCC_ALPH if c < 65536],
             4: SCC_ALPH, 0: [0x41, 0x42, 0x61, 0x7f, 0]}


def scc_str(rng, maxlen=7, kind=None):
    """A string of a chosen kind (0: ASCII), over a small alphabet so that matches happen."""
    kind = rng.choice([0, 1, 2, 4]) if kind is None else kind
    pool = rng.sample(SCC_KPOOL[kind], min(len(SCC_KPOOL[kind]), rng.choice([1, 2, 3, 6])))
    s = [rng.choice(pool) for _ in range(rng.randint(0, maxlen))]
    # force the kind with one widest character, most of the time
    if kind in (1, 2, 4) and s and rng.random() < 0.8:
        wide = {1: [0x80, 0xe9, 0xff], 2: [0x100, 0x141, 0xd800, 0xffff], 4: [0x10000, 0x1f600, 0x10ffff]}[kind]
        s[rng.randrange(len(s))] = rng.choice(wide)
    return s


def scc_needle(rng, s):
    r = rng.random()
    if s and r < 0.5:
        i = rng.randrange(len(s) + 1)
        return s[i:i + rng.randint(0, 3)]
    if r < 0.6:
        return []
    return scc_str(rng, 3)


def scc_index(rng, n):
    r = rng.random()
    if r < 0.6:
        v = rng.choice([-M - 1, -n - 1, -n, -1, 0, 1, n - 1, n, n + 1, M, rng.randint(-n - 2, n + 2)])
        return {"t": "int", "v": v}
    if r < 0.7:
        return {"t": "int", "v": rng.choice([M + 1, -M - 2, 2 ** 64, -2 ** 64, 10 ** 30, 2 ** 30, -2 ** 30 - 1])}
    return me_index_arg(rng, n)


@gen("scc", 6)
def gen_scc_find(rng):
    s = scc_str(rng)
    sub = scc_needle(rng, s)
    # "argument 1 must be str, not %.50s" (Python/getargs.c:663-666): long names straddle byte 50
    suba = {"t": "str", "s": sub} if rng.random() < 0.95 else rng.choice(
        [{"t": "int", "v": 1}, {"t": "none"}, {"t": "other", "tp": "bytes"},
         {"t": "other", "tp": rng.choice(sorted(ME_MODN))}, {"t": "other", "tp": me_other_tp(rng)}])
    c = {"mod": "unicodeobj", "fn": "scc_find", "op": rng.choice(["find", "rfind", "index", "rindex", "count"]),
         "s": s, "sub": suba}
    k = rng.choice([0, 1, 1, 2, 2])
    if k >= 1:
        c["start"] = scc_index(rng, len(s))
    if k >= 2:
        c["end"] = scc_index(rng, len(s))
    return c


@run("scc_find")
def run_scc_find(c):
    args = [me_obj(c[k]) for k in ("start", "end") if k in c]
    return getattr(s_of(c["s"]), c["op"])(me_obj(c["sub"]), *args)


def scc_capi_obj(rng, s):
    r = rng.random()
    if r < 0.9:
        return {"t": "str", "s": s}
    return rng.choice([{"t": "int", "v": 1}, {"t": "other", "tp": "bytes"}, {"t": "other", "tp": "float"},
                       {"t": "index", "tp": "MeIdx", "r": {"ok": 0}, "mode": "ok", "v": 0},
                       {"t": "other", "tp": me_other_tp(rng)}, {"t": "other", "tp": rng.choice(sorted(ME_MODN))},
                       {"t": "index", "tp": rng.choice(sorted(ME_MODN)), "r": {"ok": 0}, "mode": "ok", "v": 0}])


@gen("scc", 3)
def gen_scc_capi_find(rng):
    s = scc_str(rng)
    sub = scc_needle(rng, s)
    n = len(s)
    pick = lambda: rng.choice([-M - 1, -n - 1, -1, 0, n, n + 1, M, rng.randint(-n - 2, n + 2)])
    return {"mod": "unicodeobj", "fn": "scc_capi_find", "api": rng.choice(["find", "count"]),
            "str": scc_capi_obj(rng, s), "sub": scc_capi_obj(rng, sub), "start": pick(), "end": pick(),
            "dir": rng.choice([1, -1, 0, 2, -2, 2 ** 31 - 1, -2 ** 31])}


@run("scc_capi_find")
def run_scc_capi_find(c):
    import _testlimitedcapi as tl
    a, b = me_obj(c["str"]), me_obj(c["sub"])
    if c["api"] == "find":
        return tl.unicode_find(a, b, c["start"], c["end"], c["dir"])
    return tl.unicode_count(a, b, c["start"], c["end"])


class SccStr(str):
    """A str subclass whose comparisons lie: PyUnicode_* never call them."""

    def __eq__(self, other):
        return True

    def __ne__(self, other):
        return True

    def __lt__(self, other):
        return True

    def __gt__(self, other):
        return True

    def __hash__(self):
        return 0


class SccObj:
    pass


SCC_LONG = type("L" * 120, (), {})
SCC_LONGER = type("M" * 250, (), {})
SCC_OTHER = {"int": (lambda: 7), "bytes": (lambda: b"a"), "float": (lambda: 2.5), "SccObj": SccObj,
             "L" * 120: SCC_LONG, "M" * 250: SCC_LONGER}


def scc_obj(rng, s, other_p=0.15):
    if rng.random() < other_p:
        tp = rng.choice(list(SCC_OTHER))
        return {"k": "other", "tp": tp, "fq": tp}
    return {"k": "str", "s": s, "tp": "SccStr" if rng.random() < 0.2 else "str"}


def scc_build(o):
    if o["k"] == "other":
        return SCC_OTHER[o["tp"]]()
    v = s_of(o["s"])
    return SccStr(v) if o["tp"] == "SccStr" else v


def scc_pair(rng):
    a = scc_str(rng)
    r = rng.random()
    if r < 0.3:
        b = list(a)
    elif r < 0.5 and a:
        b = a[:rng.randint(0, len(a))]
    elif r < 0.7 and a:
        b = list(a)
        b[rng.randrange(len(b))] = rng.choice(SCC_ALPH)
    else:
        b = scc_str(rng)
    return a, b


@gen("scc", 5)
def gen_scc_cmp(rng):
    a, b = scc_pair(rng)
    api = rng.choice(["compare", "equal", "equalpriv", "rich", "rich", "dunder", "contains", "contains"])
    if api == "contains" and rng.random() < 0.5:
        b = scc_needle(rng, a)
    same = rng.random() < 0.15
    oa = scc_obj(rng, a, 0 if api in ("equalpriv", "dunder") else 0.15)
    ob = scc_obj(rng, b, 0 if api == "equalpriv" else 0.15)
    op = rng.choice([0, 1, 2, 3, 4, 5])
    if api == "rich" and same and rng.random() < 0.3:
        op = rng.choice([-1, 6, 7, 2 ** 31 - 1, -2 ** 31])
    return {"mod": "unicodeobj", "fn": "scc_cmp", "api": api, "a": oa, "b": ob, "same": same, "op": op}


SCC_DUNDER = ["__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__"]


@run("scc_cmp")
def run_scc_cmp(c):
    import ctypes
    import _testlimitedcapi as tl
    a = scc_build(c["a"])
    b = a if c["same"] else scc_build(c["b"])
    api = c["api"]
    if api == "compare":
        return tl.unicode_compare(a, b)
    if api == "equal":
        return tl.unicode_equal(a, b)
    if api == "equalpriv":
        f = ctypes.pythonapi._PyUnicode_Equal
        f.argtypes, f.restype = [ctypes.py_object, ctypes.py_object], ctypes.c_int
        return f(a, b)
    if api == "contains":
        return tl.unicode_contains(a, b)
    if api == "dunder":
        r = getattr(str, SCC_DUNDER[c["op"]])(a, b)
    else:
        r = tl.unicode_richcompare(a, b, c["op"])
    return "NI" if r is NotImplemented else r


def scc_cbytes(rng, s, ascii_only=False):
    r = rng.random()
    if r < 0.4:
        b = [c for c in s if c < (128 if ascii_only else 256)]
    elif r < 0.6:
        b = [c for c in s if c < 256][:rng.randint(0, len(s))]
    else:
        pool = [0, 0x41, 0x61, 0x78, 0x7f] + ([] if ascii_only else [0x80, 0xe9, 0xff])
        b = [rng.choice(pool) for _ in range(rng.randint(0, 5))]
    if b and rng.random() < 0.2:
        b.insert(rng.randrange(len(b) + 1), 0)
    return b


@gen("scc", 2)
def gen_scc_cwa(rng):
    s = scc_str(rng)
    if s and rng.random() < 0.3:
        s.insert(rng.randrange(len(s) + 1), 0)
    return {"mod": "unicodeobj", "fn": "scc_cwa", "s": s, "cs": scc_cbytes(rng, s)}


@run("scc_cwa")
def run_scc_cwa(c):
    import _testlimitedcapi as tl
    return tl.unicode_comparewithasciistring(s_of(c["s"]), bytes(c["cs"]))


@gen("scc", 3)
def gen_scc_utf8(rng):
    s = scc_str(rng)
    if s and rng.random() < 0.2:
        s.insert(rng.randrange(len(s) + 1), 0)
    r = rng.random()
    if r < 0.4:
        b = list(s_of(s).encode("utf-8", "surrogatepass"))
    elif r < 0.6:
        b = list(s_of(s).encode("utf-8", "surrogatepass"))
        if b:
            i = rng.randrange(len(b))
            b[i] = rng.choice([0, 0x80, 0xbf, 0xc0, 0xc3, 0xed, 0xf0, 0xff, b[i] ^ 1])
            if rng.random() < 0.3:
                b = b[:rng.randint(0, len(b))]
    elif r < 0.75:
        b = list(s_of(s).encode("utf-8", "surrogatepass")) + [rng.choice([0, 0x41, 0x80])]
    else:
        b = [rng.choice([0, 0x41, 0x80, 0xc3, 0xa9, 0xed, 0xa0, 0xf0, 0x9f, 0xff]) for _ in range(rng.randint(0, 8))]
    size = None
    if rng.random() < 0.6:
        size = rng.choice([len(b), len(b), len(b) - 1, 0, -1, -2, -M - 1, rng.randint(0, len(b))])
        if size == -100 or size > len(b):
            size = len(b)
    return {"mod": "unicodeobj", "fn": "scc_utf8", "s": s, "b": b, "size": size,
            "cache": rng.random() < 0.5}


@run("scc_utf8")
def run_scc_utf8(c):
    import ctypes
    import _testlimitedcapi as tl
    s = s_of(c["s"])
    if len(s) > 1:
        s = s[:1] + s[1:]  # a fresh object, not a cached singleton
    if c["cache"] and not any(0xd800 <= ch <= 0xdfff for ch in c["s"]):
        f = ctypes.pythonapi.PyUnicode_AsUTF8
        f.argtypes, f.restype = [ctypes.py_object], ctypes.c_void_p
        f(s)
    if c["size"] is None:
        return tl.unicode_equaltoutf8(s, bytes(c["b"]))
    return tl.unicode_equaltoutf8andsize(s, bytes(c["b"]), c["size"])


@gen("scc", 1)
def gen_scc_eqascii(rng):
    s = scc_str(rng)
    return {"mod": "unicodeobj", "fn": "scc_eqascii", "s": s, "cs": scc_cbytes(rng, s, ascii_only=True)}


@run("scc_eqascii")
def run_scc_eqascii(c):
    import ctypes
    f = ctypes.pythonapi._PyUnicode_EqualToASCIIString
    f.argtypes, f.restype = [ctypes.py_object, ctypes.c_char_p], ctypes.c_int
    return f(s_of(c["s"]), bytes(c["cs"]))


# ---- concatenation, append, fill, replace_1char_inplace (fn scc_concat, scc_append, scc_fill,
# scc_repl1) ----

def scc_cat_obj(rng, other_p=0.1):
    if rng.random() < 0.15:
        return {"k": "str", "s": [], "tp": "str"}  # the empty singleton
    return scc_obj(rng, scc_str(rng, 5), other_p)


def scc_state_kind(r):
    """PyUnicode_KIND with the ASCII flag, read from the object's state bit field
    (Include/cpython/unicodeobject.h: after ob_refcnt, ob_type, length, hash; interned:2,
    kind:3, compact:1, ascii:1), not from its characters: 0 for ASCII, else 1, 2 or 4."""
    import ctypes
    st = ctypes.c_uint32.from_address(id(r) + 32).value
    return 0 if (st >> 6) & 1 else (st >> 2) & 7


def scc_cat_desc(r, a, b):
    if not isinstance(r, str):
        return {"other": True}
    return {"v": cps_of(r), "exact": type(r) is str, "isLeft": r is a, "isRight": r is b,
            "kind": scc_state_kind(r)}


@gen("scc", 3)
def gen_scc_concat(rng):
    a = scc_cat_obj(rng)
    b = scc_cat_obj(rng)
    api = rng.choice(["capi", "capi", "op"])
    if api == "op" and a["k"] != "str":
        a = {"k": "str", "s": scc_str(rng, 4), "tp": "str"}
    return {"mod": "unicodeobj", "fn": "scc_concat", "api": api, "a": a, "b": b,
            "same": rng.random() < 0.1}


@run("scc_concat")
def run_scc_concat(c):
    import _testlimitedcapi as tl
    a = scc_build(c["a"])
    b = a if c["same"] else scc_build(c["b"])
    r = tl.unicode_concat(a, b) if c["api"] == "capi" else a + b
    return scc_cat_desc(r, a, b)


def scc_raw_str(rng, sub=False):
    """A str of length >= 2 (never a cached 1-character singleton)."""
    s = scc_str(rng, 5)
    while len(s) < 2:
        s.append(rng.choice(SCC_ALPH))
    return {"k": "str", "s": s, "tp": "SccStr" if sub else "str"}


def scc_api(name, argtypes, restype):
    """A private prototype of a C API function: `pythonapi[name]` is a new object each time, so
    the argtypes other slices set on `pythonapi.<name>` do not apply."""
    import ctypes
    f = ctypes.pythonapi[name]
    f.argtypes, f.restype = argtypes, restype
    return f


def scc_incref(addr):
    import ctypes
    scc_api("Py_IncRef", [ctypes.c_void_p], None)(addr)


def scc_decref(addr):
    import ctypes
    scc_api("Py_DecRef", [ctypes.c_void_p], None)(addr)


def scc_raw_ptr(o, mode):
    """A new strong reference to a fresh object, owned by the returned address only."""
    import ctypes
    x = scc_build(o)
    x = type(x)(x[:1] + x[1:]) if type(x) is not str else x[:1] + x[1:]
    addr = id(x)
    scc_incref(addr)
    del x
    if mode == "hashed":
        scc_api("PyObject_Hash", [ctypes.c_void_p], ctypes.c_ssize_t)(addr)
    elif mode == "incref":
        scc_incref(addr)
    return addr


@gen("scc", 3)
def gen_scc_append(rng):
    mode = rng.choice(["capi", "capi", "capi", "fresh", "hashed", "incref", "subclass", "nullp"])
    api = rng.choice(["append", "appendanddel"]) if mode == "capi" else "append"
    if mode == "capi":
        r = rng.random()
        left = None if r < 0.05 else scc_cat_obj(rng)
        if left is not None and left["k"] == "str":  # the wrapper copies through UTF-8
            left["s"] = [0x41 if 0xd800 <= x <= 0xdfff else x for x in left["s"]]
    else:
        left = scc_raw_str(rng, mode == "subclass")
        if mode == "subclass":
            mode = "fresh"
    right = None if rng.random() < 0.05 else scc_cat_obj(rng)
    if right is not None and rng.random() < 0.3 and left is not None and left["k"] == "str":
        right = {"k": "str", "s": [x for x in left["s"] if x < 128][:3], "tp": "str"}
    return {"mod": "unicodeobj", "fn": "scc_append", "api": api, "mode": mode, "left": left,
            "right": right}


@run("scc_append")
def run_scc_append(c):
    import ctypes
    import _testlimitedcapi as tl
    right = None if c["right"] is None else scc_build(c["right"])
    if c["mode"] == "capi":
        left = None if c["left"] is None else scc_build(c["left"])
        f = tl.unicode_append if c["api"] == "append" else tl.unicode_appendanddel
        before = sys.getrefcount(right)
        res = common.py_result(lambda: scc_cat_desc(f(left, right), left, right))
        delta = sys.getrefcount(right) - before
        return {"res": res, "delta": delta} if c["api"] == "appendanddel" else {"res": res}
    f = scc_api("PyUnicode_Append", [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p], None)
    rp = None if right is None else id(right)
    if c["mode"] == "nullp":
        return {"res": common.py_result(lambda: f(None, rp))}
    addr = scc_raw_ptr(c["left"], c["mode"])
    pp = ctypes.c_void_p(addr)
    try:
        f(ctypes.byref(pp), rp)
        res = None
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": str(e)}
    out = None
    if pp.value:
        r = ctypes.cast(pp.value, ctypes.py_object).value
        out = scc_cat_desc(r, None, right)
        out["isLeft"] = pp.value == addr and len(r) == len(c["left"]["s"])
        scc_decref(pp.value)
        del r
    if c["mode"] == "incref":
        scc_decref(addr)
    return {"res": res if res is not None else {"ok": out}}


def scc_kind(r):
    if r.isascii():
        return 0
    return (sys.getsizeof(r) - 56) // (len(r) + 1)  # sizeof(PyCompactUnicodeObject) is 56


SCC_FILL = [0, 0x20, 0x41, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x141, 0xd800, 0xffff, 0x10000, 0x1f600,
            0x10ffff, 0x110000, 2 ** 31, 2 ** 32 - 1]


@gen("scc", 3)
def gen_scc_fill(rng):
    mode = rng.choice(["capi", "capi", "capi", "fresh", "hashed", "incref", "subclass"])
    if mode == "capi":
        r = rng.random()
        to = scc_obj(rng, scc_str(rng, 6), 0.08) if r < 0.9 else {"k": "str", "s": [], "tp": "str"}
    else:
        to = scc_raw_str(rng, mode == "subclass")
        if mode == "subclass":
            mode = "fresh"
    n = len(to.get("s", []))
    pick = lambda: rng.choice([-M - 1, -n - 1, -1, 0, 1, 2, n - 1, n, n + 1, M, rng.randint(-n - 2, n + 2)])
    fill = rng.choice(SCC_FILL) if rng.random() < 0.7 else rng.choice(to.get("s", [0]) or [0])
    return {"mod": "unicodeobj", "fn": "scc_fill", "mode": mode, "to": to, "start": pick(),
            "length": pick(), "fill": fill}


@run("scc_fill")
def run_scc_fill(c):
    import ctypes
    if c["mode"] == "capi":
        import _testcapi
        r, n = _testcapi.unicode_fill(scc_build(c["to"]), c["start"], c["length"], c["fill"])
        return [cps_of(r), scc_kind(r), n]
    f = scc_api("PyUnicode_Fill", [ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_ssize_t, ctypes.c_uint32],
                ctypes.c_ssize_t)
    addr = scc_raw_ptr(c["to"], c["mode"])
    try:
        n = f(addr, c["start"], c["length"], c["fill"])
        r = ctypes.cast(addr, ctypes.py_object).value
        return [cps_of(r), scc_kind(r), n]
    finally:
        if c["mode"] == "incref":
            scc_decref(addr)
        scc_decref(addr)


@gen("scc", 3)
def gen_scc_repl1(rng):
    kind = rng.choice([0, 1, 2, 4])
    pool = rng.sample(SCC_KPOOL[kind], min(len(SCC_KPOOL[kind]), rng.choice([1, 2, 3])))
    c1 = rng.choice(pool) if rng.random() < 0.8 else rng.choice(SCC_ALPH)
    n = rng.choice([0, 1, 3, 8, 15, 30, 45])
    sparse = rng.random() < 0.5
    filler = [x for x in pool if x != c1] or [0x41]
    s = [c1 if (rng.random() < (0.05 if sparse else 0.4)) else rng.choice(filler) for _ in range(n)]
    c2 = rng.choice(SCC_ALPH + [c1])
    count = rng.choice([-1, -1, 0, 1, 2, 3, 5, 11, M, rng.randint(-3, n + 2)])
    return {"mod": "unicodeobj", "fn": "scc_repl1", "s": s, "c1": c1, "c2": c2, "count": count}


@run("scc_repl1")
def run_scc_repl1(c):
    return cps_of(s_of(c["s"]).replace(chr(c["c1"]), chr(c["c2"]), c["count"]))


# ==== end scc slice ====


# ==== rtx slice (fn names rtx_*) ====
# Run with UO_SLICE=rtx. unicode_repeat (operator.mul(s, n), PyNumber_Multiply/sequence_repeat),
# unicode_expandtabs_impl (str.expandtabs through its clinic wrapper), unicode_str (str.__str__),
# unicode_getnewargs, unicode_sizeof_impl (exact and subclass strings, before and after
# PyUnicode_AsUTF8 caches the UTF-8), and str.isspace/isalpha/isalnum/istitle. Strings of every
# kind (ASCII, Latin-1, UCS-2 with lone surrogates, astral), str subclass instances, repeat counts
# at 0, 1, the Py_ssize_t limits and just past sys.maxsize // len (OverflowError) or at it
# (PyUnicode_New's MemoryError), objects whose __index__ answers, raises or returns a non-int,
# tab sizes at 0, negative, 1, INT_MAX, INT_MIN and past them, every line boundary and whitespace
# character. A result is described by its code points, whether it is an exact str, whether it is
# the argument itself, the empty-string singleton or the LATIN1 singleton, and its kind.

class RtxStr(str):
    pass


RTX_ALPH = sorted(set(SCC_ALPH + [9, 10, 11, 12, 13, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x85, 0xa0,
                                  0x1680, 0x2028, 0x2029, 0x3000, 0x200b, 0x30, 0x39, 0xb2, 0xbd,
                                  0x660, 0x1d7ce, 0x2160, 0x1c5, 0x1f88, 0x3a3, 0x3c3, 0xdf, 0xaa,
                                  0xba, 0x5d0, 0x4e00, 0x2d, 0x27, 0x5f, 0x2bb, 0x10400, 0x10428]))
RTX_POOLS = {0: [c for c in RTX_ALPH if c < 128], 1: [c for c in RTX_ALPH if c < 256],
             2: [c for c in RTX_ALPH if c < 65536], 4: RTX_ALPH}
RTX_EMPTY = str()


def rtx_str(rng, maxlen=8):
    kind = rng.choice([0, 1, 2, 4])
    pool = rng.sample(RTX_POOLS[kind], min(len(RTX_POOLS[kind]), rng.choice([1, 2, 3, 5, 40])))
    if rng.random() < 0.3:
        pool = pool + [9] * 3
    return [rng.choice(pool) for _ in range(rng.choice([0, 1, 1, 2, rng.randint(0, maxlen)]))]


def rtx_build(s, sub):
    v = s_of(s)
    return RtxStr(v) if sub else v


def rtx_desc(r, x):
    if not isinstance(r, str):
        return {"other": True}
    empty = r is RTX_EMPTY
    lat = len(r) == 1 and ord(r) < 256 and r is chr(ord(r))
    if empty or lat or r is x:
        kind = 0 if r.isascii() else (1 if max(map(ord, r)) < 256 else
                                      (2 if max(map(ord, r)) < 65536 else 4))
    else:
        kind = scc_kind(r)
    return {"v": cps_of(r), "exact": type(r) is str, "same": r is x, "empty": empty,
            "latin1": lat, "kind": kind}


def rtx_arg(rng, ints):
    r = rng.random()
    if r < 0.8:
        return {"t": "int", "v": rng.choice(ints)}
    if r < 0.93:
        mode = rng.choice(["ok", "ok", "raise", "bad"])
        tp = me_idx_tp(rng)
        v = me_idx_v(rng, tp, rng.choice(ints))
        try:
            res = {"ok": operator.index(ME_IDX_CLS[tp](mode, v))}
        except Exception as e:
            res = {"exc": type(e).__name__, "msg": str(e)}
        return {"t": "index", "tp": tp, "r": res, "mode": mode, "v": v}
    return {"t": "other", "tp": me_other_tp(rng)}


@gen("rtx", 4)
def gen_rtx_repeat(rng):
    s = rtx_str(rng)
    n = len(s)
    ints = [-M - 1, -2 ** 63, -5, -1, 0, 1, 1, 2, 3, 7, rng.randint(0, 40), M, M + 1, 2 ** 64,
            -2 ** 64]
    if n:
        ints += [M // n, M // n + 1, M // n + 2, M // n - 1]
    n_arg = rtx_arg(rng, ints)
    v = n_arg.get("v") if n_arg["t"] == "int" else (n_arg["r"].get("ok") if n_arg["t"] == "index" else None)
    if v is not None and -M - 1 <= v <= M and n * v > SIZE_CAP and n * v <= M:
        # only counts PyUnicode_New refuses at once stay in (no real allocation)
        width = 1 if all(c < 256 for c in s) else (2 if all(c < 65536 for c in s) else 4)
        struct = 40 if all(c < 128 for c in s) else 56
        if n * v <= (M - struct) // width - 1:
            return None
    # n * s: list and bytes have their own sq_repeat, which PyNumber_Multiply tries first
    return {"mod": "unicodeobj", "fn": "rtx_repeat", "s": s, "sub": rng.random() < 0.2,
            "n": n_arg, "swap": n_arg["t"] != "other" and rng.random() < 0.2}


@run("rtx_repeat")
def run_rtx_repeat(c):
    x = rtx_build(c["s"], c["sub"])
    n = me_obj(c["n"])
    # operator.mul is PyNumber_Multiply itself: a `x * n` site specialized to BINARY_OP_EXTEND
    # converts n with PyLong_AsSsize_t instead (bugs/bytesobj-seq-repeat-specialized-overflow-message)
    return rtx_desc(operator.mul(n, x) if c["swap"] else operator.mul(x, n), x)


@gen("rtx", 4)
def gen_rtx_expandtabs(rng):
    s = rtx_str(rng, 12)
    if rng.random() < 0.5:
        s = [rng.choice([9, 9, 10, 13, 0x41, 0x20, 0x85, 0x2028, 0x1c, 0xe9, 0x100, 0x10000])
             for _ in range(rng.randint(0, 12))]
    ints = [-2 ** 31 - 1, -2 ** 31, -7, -1, 0, 1, 2, 3, 4, 5, 8, rng.randint(0, 17),
            2 ** 31 - 1, 2 ** 31, M, 2 ** 64]
    t = None if rng.random() < 0.15 else rtx_arg(rng, ints)
    c = {"mod": "unicodeobj", "fn": "rtx_expandtabs", "s": s, "sub": rng.random() < 0.2,
         "tabsize": t, "kw": rng.random() < 0.3}
    return None if rtx_tab_huge(c) else c


def rtx_tab_huge(c):
    """A tab size that would really build a string of gigabytes."""
    t = c["tabsize"]
    v = t.get("v") if t and t["t"] == "int" else (t["r"].get("ok") if t and t["t"] == "index" else None)
    return v is not None and 2 ** 16 < v <= 2 ** 31 - 1 and 9 in c["s"]


@run("rtx_expandtabs")
def run_rtx_expandtabs(c):
    x = rtx_build(c["s"], c["sub"])
    if c["tabsize"] is None:
        r = x.expandtabs()
    elif c["kw"]:
        r = x.expandtabs(tabsize=me_obj(c["tabsize"]))
    else:
        r = x.expandtabs(me_obj(c["tabsize"]))
    return rtx_desc(r, x)


@gen("rtx", 2)
def gen_rtx_str(rng):
    return {"mod": "unicodeobj", "fn": "rtx_str", "s": rtx_str(rng), "sub": rng.random() < 0.5,
            "op": rng.choice(["str", "getnewargs"])}


@run("rtx_str")
def run_rtx_str(c):
    x = rtx_build(c["s"], c["sub"])
    if c["op"] == "str":
        return rtx_desc(str.__str__(x), x)
    t = x.__getnewargs__()
    assert type(t) is tuple and len(t) == 1
    return rtx_desc(t[0], x)


_RTX_ASUTF8 = ctypes.pythonapi.PyUnicode_AsUTF8AndSize
_RTX_ASUTF8.restype = ctypes.c_void_p
_RTX_ASUTF8.argtypes = [ctypes.py_object, ctypes.c_void_p]


@gen("rtx", 2)
def gen_rtx_sizeof(rng):
    s = rtx_str(rng)
    # a one-character Latin-1 str is the shared LATIN1 singleton, whose UTF-8 cache other code sets
    if len(s) == 1 and 128 <= s[0] < 256:
        s = s + [0x41]
    return {"mod": "unicodeobj", "fn": "rtx_sizeof", "s": s, "sub": rng.random() < 0.4,
            "asked": rng.random() < 0.5}


@run("rtx_sizeof")
def run_rtx_sizeof(c):
    x = rtx_build(c["s"], c["sub"])
    if c["asked"]:
        try:
            _RTX_ASUTF8(x, None)
        except UnicodeEncodeError:
            pass
    return x.__sizeof__()


@gen("rtx", 4)
def gen_rtx_is(rng):
    return {"mod": "unicodeobj", "fn": "rtx_is", "s": rtx_str(rng, 6),
            "op": rng.choice(["isspace", "isalpha", "isalnum", "istitle"])}


@run("rtx_is")
def run_rtx_is(c):
    return getattr(s_of(c["s"]), c["op"])()


# the one-character shortcuts on all of Latin-1 and a sample above it, every predicate
for _cp in list(range(256)) + [0x1c5, 0x1f88, 0x1680, 0x2028, 0x2029, 0x3000, 0x2160, 0x10400,
                               0x10428, 0x1d7ce, 0x10ffff, 0xe0001]:
    for _op in ["isspace", "isalpha", "isalnum", "istitle"]:
        ONCE.append(("rtx", {"mod": "unicodeobj", "fn": "rtx_is", "s": [_cp], "op": _op}))

# ==== end rtx slice ====


# ==== jrs slice (fn names jrs_*) ====
# Run with UO_SLICE=jrs. str.join (unicode_join through PyUnicode_Join/_PyUnicode_JoinArray), str.replace
# and PyUnicode_Replace, str.split/str.rsplit and PyUnicode_Split/PyUnicode_RSplit, str.splitlines and
# PyUnicode_Splitlines. Strings of every kind (ASCII, Latin-1, UCS-2 with lone surrogates, astral), str
# subclass instances as self, items and arguments; join over lists, tuples, generators raising at every
# position, iterators whose __iter__ or __length_hint__ raises (a TypeError from __length_hint__ is
# swallowed), non-str items at every position; replace with old/new the same object, old being self,
# empty old and new, old wider than self, one-character and longer arguments, counts -1, 0, 1, 2, big,
# +-sys.maxsize, +-2**63 and __index__ objects; split with None, every whitespace character, separators
# of every kind and length (empty: ValueError), maxsplit -2..3, big and past Py_ssize_t; splitlines on
# every line boundary (\n \r \r\n \x0b \x0c \x1c-\x1e \x85 \u2028 \u2029) with keepends from objects
# whose __bool__ answers, raises or returns a non-bool. A result is described as in the rtx slice.
# The overflow branches ("join() result is too long", "replace string is too long") need results of
# more than 2**62 characters and are not reached.

class JrsStr(str):
    pass


JRS_WS = [9, 10, 11, 12, 13, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x85, 0xa0, 0x1680, 0x2000, 0x200a, 0x2028,
          0x2029, 0x202f, 0x205f, 0x3000, 0x200b, 0x180e]
JRS_ALPH = [0x61, 0x62, 0x41, 0x2c, 0x30, 0xe9, 0xff, 0x80, 0x100, 0x20ac, 0xd800, 0xffff, 0x10000,
            0x1f600, 0x10ffff] + JRS_WS
JRS_POOLS = {k: [c for c in JRS_ALPH if c < lim] for k, lim in ((0, 128), (1, 256), (2, 65536), (4, 0x110000))}


def jrs_str(rng, maxlen=10, pool=None):
    if pool is None:
        kind = rng.choice([0, 0, 1, 2, 4])
        p = JRS_POOLS[kind]
        pool = rng.sample(p, min(len(p), rng.choice([1, 2, 3, 4, 8])))
    n = rng.choice([0, 1, 1, 2, 3, rng.randint(0, maxlen)])
    out = []
    for _ in range(n):
        if rng.random() < 0.08:
            out += [13, 10]
        else:
            out.append(rng.choice(pool))
    return out


def jrs_build(cps, sub):
    v = s_of(cps)
    return JrsStr(v) if sub else v


def jrs_list(r, x):
    return [rtx_desc(p, x) for p in r]


JRS_INTS = [-1, -1, -2, 0, 0, 1, 1, 2, 3, 5, 100, M, -M - 1, M + 1, -M - 2, 2 ** 64]


def jrs_count_arg(rng):
    return rtx_arg(rng, JRS_INTS)


def jrs_count_obj(a):
    if a is None:
        return None
    if a["t"] == "int":
        return a["v"]
    if a["t"] == "index":
        return ME_IDX_CLS[a["tp"]](a["mode"], a["v"])
    return ME_OTHER[a["tp"]]


JRS_OTHERS = {"int": 1, "NoneType": None, "bytes": b"a", "list": [], "T" * 60: None}


def jrs_marg(rng, cps, allow_none=False):
    r = rng.random()
    if r < 0.9:
        return {"t": "str", "s": cps, "sub": rng.random() < 0.2}
    if allow_none and r < 0.95:
        return {"t": "none"}
    return {"t": "other", "tp": rng.choice(["int", "bytes", "list", "T" * 60])}


def jrs_marg_obj(a):
    if a["t"] == "str":
        return jrs_build(a["s"], a.get("sub", False))
    if a["t"] == "none":
        return None
    return {"int": 1, "bytes": b"a", "list": []}.get(a["tp"]) if a["tp"] != "T" * 60 else type("T" * 60, (), {})()


# --- join ---

def jrs_join_item(rng, bad):
    if rng.random() < bad:
        return {"t": "other", "n": rng.choice(JN_NAMES)}
    return {"t": "sub" if rng.random() < 0.15 else "exact", "s": jrs_str(rng, 4)}


@gen("jrs", 3)
def gen_jrs_join(rng):
    n = rng.choice([0, 1, 1, 2, 2, 3, 4, 7])
    bad = rng.choice([0, 0, 0.1, 0.4])
    r = rng.random()
    if r < 0.5:
        seq = {"t": "array", "kind": rng.choice(["list", "tuple"]), "items": [jrs_join_item(rng, bad) for _ in range(n)]}
    elif r < 0.85:
        steps = [jrs_join_item(rng, bad) for _ in range(n)]
        cls = rng.random() < 0.4
        jn_add_excs(rng, steps, cls)
        seq = {"t": "iter", "steps": steps}
        if cls:
            seq["cls"] = True
        if rng.random() < 0.2:
            seq["hint"] = rng.choice(["ValueError", "TypeError", "TSub"])
    else:
        seq = {"t": "getiter", "exc": rng.choice(JN_ITER_EXC)}
    return {"mod": "unicodeobj", "fn": "jrs_join", "s": jrs_str(rng, 3), "sub": rng.random() < 0.2,
            "seq": seq, "lean_seq": jrs_lean_seq(seq)}


def jrs_lean_seq(q):
    # What the model is given: an iterator whose __length_hint__ raises anything but a TypeError fails
    # before next (PyObject_LengthHint swallows a TypeError or a subclass).
    if q["t"] == "iter" and q.get("hint") == "ValueError":
        return {"t": "extend", "exc": "ValueError"}
    if q["t"] == "iter":
        return {"t": "iter", "steps": q["steps"]}
    return q


class JrsHintIter:
    def __init__(self, gen, exc):
        self.g, self.exc = gen, exc

    def __iter__(self):
        return self

    def __next__(self):
        return next(self.g)

    def __length_hint__(self):
        raise jn_exc(self.exc)


@run("jrs_join")
def run_jrs_join(c):
    x = jrs_build(c["s"], c["sub"])
    q = c["seq"]
    seq, items = jn_seq(q)
    if q["t"] == "iter" and "hint" in q:
        seq = JrsHintIter(seq, q["hint"])
    r = x.join(seq)
    if items is not None and len(items) == 1 and r is items[0]:
        return "itself"
    return {"v": cps_of(r), "kind": scc_kind(r)}


# --- replace ---

@gen("jrs", 4)
def gen_jrs_replace(rng):
    s = jrs_str(rng, 12)
    r = rng.random()
    if r < 0.45 and s:
        i = rng.randrange(len(s) + 1)
        old = s[i:i + rng.choice([0, 1, 1, 2, 3])]
    elif r < 0.6:
        old = []
    else:
        old = jrs_str(rng, 3)
    new = rng.choice([[], old, jrs_str(rng, 3), jrs_str(rng, 3), [rng.choice(JRS_ALPH)]])
    same = rng.random() < 0.1
    oldself = rng.random() < 0.05
    if oldself:
        old = s
    count = None if rng.random() < 0.3 else jrs_count_arg(rng)
    c = {"mod": "unicodeobj", "fn": "jrs_replace", "s": s, "sub": rng.random() < 0.2,
         "old": jrs_marg(rng, old), "new": jrs_marg(rng, new), "same": same, "oldself": oldself,
         "count": count}
    if same:
        c["new"] = c["old"]
    if oldself:
        c["old"] = {"t": "str", "s": s, "sub": c["sub"]}
        c["same"] = False
    # identities: self is 1; '' and one Latin-1 character built as exact str are singletons
    selfa = {"t": "str", "s": s, "sub": c["sub"]}
    c["id1"] = 1 if oldself or jrs_same_obj(c["old"], selfa) else 2
    c["id2"] = c["id1"] if c["same"] or jrs_same_obj(c["new"], c["old"]) else (
        1 if jrs_same_obj(c["new"], selfa) else 3)
    return c


def jrs_same_obj(a, b):
    """Whether building a and b separately gives one object: the empty and LATIN1 singletons."""
    def key(x):
        if x.get("t") != "str" or x.get("sub"):
            return None
        v = x["s"]
        return tuple(v) if len(v) == 0 or (len(v) == 1 and v[0] < 256) else None
    return key(a) is not None and key(a) == key(b)


@run("jrs_replace")
def run_jrs_replace(c):
    x = jrs_build(c["s"], c["sub"])
    old = x if c["oldself"] else jrs_marg_obj(c["old"])
    new = old if c["same"] else jrs_marg_obj(c["new"])
    if c["count"] is None:
        r = x.replace(old, new)
    else:
        r = x.replace(old, new, jrs_count_obj(c["count"]))
    return rtx_desc(r, x)


def jrs_cobj(rng, cps):
    if rng.random() < 0.9:
        return {"t": "str", "s": cps, "sub": rng.random() < 0.2}
    tp, fq = rng.choice([("int", "int"), ("NoneType", "NoneType"), ("bytes", "bytes"), ("JrsOther", "JrsOther")])
    return {"t": "other", "tp": tp, "fq": fq}


class JrsOther:
    pass


def jrs_cobj_obj(a):
    if a["t"] == "str":
        return jrs_build(a["s"], a["sub"])
    return {"int": 1, "NoneType": None, "bytes": b"a", "JrsOther": JrsOther()}[a["tp"]]


@gen("jrs", 2)
def gen_jrs_capi_replace(rng):
    c = gen_jrs_replace(rng)
    a = jrs_cobj(rng, c["s"])
    b = jrs_cobj(rng, c["old"]["s"] if c["old"]["t"] == "str" else [])
    d = jrs_cobj(rng, c["new"]["s"] if c["new"]["t"] == "str" else [])
    same = rng.random() < 0.1
    if same:
        d = b
    n = rng.choice([-1, -1, -5, 0, 1, 2, 3, M, -M - 1])
    id1 = 1 if jrs_same_obj(b, a) else 2
    id2 = id1 if same or jrs_same_obj(d, b) else (1 if jrs_same_obj(d, a) else 3)
    return {"mod": "unicodeobj", "fn": "jrs_capi_replace", "a": a, "b": b, "c": d, "same": same, "n": n,
            "id1": id1, "id2": id2}


@run("jrs_capi_replace")
def run_jrs_capi_replace(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_Replace
    f.restype, f.argtypes = ctypes.py_object, [ctypes.py_object, ctypes.py_object, ctypes.py_object, ctypes.c_ssize_t]
    a, b = jrs_cobj_obj(c["a"]), jrs_cobj_obj(c["b"])
    d = b if c["same"] else jrs_cobj_obj(c["c"])
    return rtx_desc(f(a, b, d, c["n"]), a)


# --- split, rsplit ---

@gen("jrs", 5)
def gen_jrs_split(rng):
    s = jrs_str(rng, 14)
    if rng.random() < 0.35:
        pool = rng.sample(JRS_WS, 3) + [0x61, 0x62, 0xe9, 0x20ac, 0x1f600]
        s = jrs_str(rng, 14, pool)
    r = rng.random()
    if r < 0.35:
        sep = {"t": "none"}
    elif r < 0.4:
        sep = {"t": "other", "tp": rng.choice(["int", "bytes", "list", "T" * 60])}
    else:
        if r < 0.7 and s:
            i = rng.randrange(len(s))
            t = s[i:i + rng.choice([1, 1, 2, 3])]
        else:
            t = rng.choice([[], jrs_str(rng, 3), [rng.choice(JRS_ALPH)], [0x100], [0x1f600]])
        sep = {"t": "str", "s": t, "sub": rng.random() < 0.15}
    m = None if rng.random() < 0.3 else jrs_count_arg(rng)
    return {"mod": "unicodeobj", "fn": "jrs_split", "s": s, "sub": rng.random() < 0.2,
            "rev": rng.random() < 0.5, "sep": sep, "maxsplit": m}


@run("jrs_split")
def run_jrs_split(c):
    x = jrs_build(c["s"], c["sub"])
    f = x.rsplit if c["rev"] else x.split
    sep = jrs_marg_obj(c["sep"])
    if c["maxsplit"] is None:
        r = f(sep) if rng_flip(c) else f(sep=sep)
    else:
        r = f(sep, jrs_count_obj(c["maxsplit"]))
    return jrs_list(r, x)


def rng_flip(c):
    return len(c["s"]) % 2 == 0


@gen("jrs", 2)
def gen_jrs_capi_split(rng):
    c = gen_jrs_split(rng)
    a = jrs_cobj(rng, c["s"])
    sep = None if c["sep"]["t"] != "str" else jrs_cobj(rng, c["sep"]["s"])
    n = rng.choice([-1, -1, -3, 0, 1, 2, 3, M, -M - 1])
    return {"mod": "unicodeobj", "fn": "jrs_capi_split", "a": a, "sep": sep, "rev": c["rev"], "n": n}


@run("jrs_capi_split")
def run_jrs_capi_split(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_RSplit if c["rev"] else ctypes.pythonapi.PyUnicode_Split
    f.restype, f.argtypes = ctypes.py_object, [ctypes.py_object, ctypes.c_void_p, ctypes.c_ssize_t]
    a = jrs_cobj_obj(c["a"])
    sep = None if c["sep"] is None else jrs_cobj_obj(c["sep"])
    return jrs_list(f(a, None if c["sep"] is None else id(sep), c["n"]), a)


# --- splitlines ---

JRS_LB = [10, 13, 11, 12, 0x1c, 0x1d, 0x1e, 0x85, 0x2028, 0x2029, 0x1f, 9, 0x20, 0x2027, 0x202a, 0x0a85]


class JrsBool:
    def __init__(self, mode):
        self.mode = mode

    def __bool__(self):
        if self.mode == "raise":
            raise ValueError("boom")
        if self.mode == "bad":
            return 1
        return self.mode == "true"


@gen("jrs", 3)
def gen_jrs_splitlines(rng):
    pool = rng.sample(JRS_LB, 4) + [0x61, rng.choice([0xe9, 0x100, 0x1f600, 0x62])]
    s = jrs_str(rng, 12, pool)
    r = rng.random()
    if r < 0.3:
        k = None
    elif r < 0.75:
        k = {"t": "val", "v": rng.choice([True, False, 0, 1, 2, "", "x", None, []])}
    else:
        k = {"t": "obj", "mode": rng.choice(["true", "false", "raise", "bad"])}
    return {"mod": "unicodeobj", "fn": "jrs_splitlines", "s": s, "sub": rng.random() < 0.2,
            "k": k, "truth": None if k is None else common.py_result(lambda: bool(jrs_kobj(k)))}


def jrs_kobj(k):
    return k["v"] if k["t"] == "val" else JrsBool(k["mode"])


@run("jrs_splitlines")
def run_jrs_splitlines(c):
    x = jrs_build(c["s"], c["sub"])
    if c["k"] is None:
        r = x.splitlines()
    else:
        r = x.splitlines(jrs_kobj(c["k"]))
    return jrs_list(r, x)


@gen("jrs", 1)
def gen_jrs_capi_splitlines(rng):
    c = gen_jrs_splitlines(rng)
    return {"mod": "unicodeobj", "fn": "jrs_capi_splitlines", "a": jrs_cobj(rng, c["s"]),
            "k": rng.choice([0, 1, -1, 2, 2 ** 31 - 1])}


@run("jrs_capi_splitlines")
def run_jrs_capi_splitlines(c):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_Splitlines
    f.restype, f.argtypes = ctypes.py_object, [ctypes.py_object, ctypes.c_int]
    a = jrs_cobj_obj(c["a"])
    return jrs_list(f(a, c["k"]), a)


# every line boundary alone, doubled, and with \r\n, both keepends
for _cp in JRS_LB:
    for _s in ([_cp], [0x61, _cp], [_cp, 0x61], [_cp, _cp], [13, 10, _cp], [_cp, 13, 10]):
        for _k in (None, {"t": "val", "v": True}):
            ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_splitlines", "s": _s, "sub": False,
                                 "k": _k, "truth": None if _k is None else {"ok": True}}))
# every whitespace character as a separator of the default split, both directions
for _cp in JRS_WS + [0x61, 0xe9]:
    for _rev in (False, True):
        for _m in (None, {"t": "int", "v": 0}, {"t": "int", "v": 1}):
            ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_split", "s": [0x61, _cp, 0x62, _cp], "sub": False,
                                 "rev": _rev, "sep": {"t": "none"}, "maxsplit": _m}))
# every path of split/rsplit/splitlines with self exact and a subclass instance, of every kind: no cut,
# a separator longer than self, of a wider kind (and Latin-1 against ASCII, the same 1-byte kind), empty,
# one cut, None with and without whitespace, maxsplit 0; splitlines with no boundary, a final boundary,
# a boundary inside, empty
JRS_KIND_STRS = [[0x61, 0x62], [0xe9, 0x61], [0x20ac, 0x61], [0x1f600, 0x61], [0x61], [0xe9], [0x100], []]
for _s in JRS_KIND_STRS:
    _seps = [{"t": "str", "s": [0x78], "sub": False}, {"t": "str", "s": _s + [0x78], "sub": False},
             {"t": "str", "s": [0x100], "sub": False}, {"t": "str", "s": [0x1f600], "sub": True},
             {"t": "str", "s": [0xe9], "sub": False}, {"t": "str", "s": [], "sub": False},
             {"t": "str", "s": _s[:1], "sub": False}, {"t": "str", "s": list(_s), "sub": True},
             {"t": "none"}]
    for _sub in (False, True):
        for _rev in (False, True):
            for _sep in _seps:
                for _m in (None, {"t": "int", "v": 0}, {"t": "int", "v": 1}):
                    ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_split", "s": _s, "sub": _sub,
                                         "rev": _rev, "sep": _sep, "maxsplit": _m}))
            ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_split", "s": _s[:1] + [0x20] + _s[1:], "sub": _sub,
                                 "rev": _rev, "sep": {"t": "none"}, "maxsplit": None}))
            for _sep in _seps[:3]:
                if _sep["t"] == "str":
                    ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_capi_split",
                                         "a": {"t": "str", "s": _s, "sub": _sub},
                                         "sep": {"t": "str", "s": _sep["s"], "sub": False}, "rev": _rev, "n": -1}))
            ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_capi_split", "a": {"t": "str", "s": _s, "sub": _sub},
                                 "sep": None, "rev": _rev, "n": -1}))
        for _t in (_s, _s + [10], _s[:1] + [10] + _s[1:], _s + [13, 10]):
            for _k in (None, {"t": "val", "v": True}):
                ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_splitlines", "s": _t, "sub": _sub,
                                     "k": _k, "truth": None if _k is None else {"ok": True}}))
            ONCE.append(("jrs", {"mod": "unicodeobj", "fn": "jrs_capi_splitlines",
                                 "a": {"t": "str", "s": _t, "sub": _sub}, "k": 1}))

# ==== end jrs slice ====


# ==== ffmt slice: PyUnicode_FromFormat, edge-heavy, every argument with its C type ====
# Run with UO_SLICE=ffmt. Cases use fn fmt_fromformat (the Lean model pyUnicodeFromFormat): unicode_from_format
# (NUL-ended format, non-ASCII byte check, literal chunks), unicode_fromformat_arg (flags - 0 #, width and precision
# as digits or '*', 'width/precision too big' at PY_SSIZE_T_MAX, length modifiers l ll z t j on every conversion,
# the first switch's SystemError, unknown conversions and a trailing '%'), unicode_fromformat_write_str (%U %V %S %R
# %A %T %N), unicode_fromformat_write_utf8 (%s, %V with NULL: precision in bytes, straddling and invalid UTF-8,
# embedded NUL) and unicode_fromformat_write_wcstr (%ls, %lV: out of range wchar_t). Every argument is passed with
# the C type va_arg asks for; mismatched varargs are undefined behaviour and never generated. Not generated: a
# negative '*' precision with %U %V(object) %S %R %A %T %N, which copies a negative count (the refuted entry
# unicodeobj-fromformat-no-negative-copy), and widths or precisions that make CPython allocate gigabytes.

FX_INT_EDGES = [0, 1, -1, 2, 7, 9, 10, 15, 16, 127, 128, 255, 256, 2 ** 15, 2 ** 31 - 1, -2 ** 31, 2 ** 31,
                2 ** 32 - 1, 2 ** 32, 2 ** 63 - 1, -2 ** 63, 2 ** 63, 2 ** 64 - 1, -2 ** 31 - 1, 10 ** 18]
FX_CSTR = [b"", b"a", b"ab", b"abc", b"abcdefghij", b"\xc3\xa9", b"a\xc3\xa9", b"\xc3\xa9\xe2\x82\xac",
           b"a\xe2\x82\xac", b"ab\xe2\x82\xacz", b"\xf0\x9f\x98\x80x", b"a\xf0\x9f\x98\x80", b"a\xc3",
           b"a\xe2\x82", b"a\xf0\x9f\x98", b"\xff", b"a\xffb", b"\x80", b"\xc0\x80", b"\xed\xa0\x80",
           b"\xf4\x90\x80\x80", b"a\x00b", b"\x00", b"\xc3\x00\xa9", b"\xe2\x82\xac\xe2\x82\xac",
           b"\xe2\xff", b"x\xf0\x9f"]
FX_WIDE = [[], [97], [97, 98, 99], [233], [0x20ac, 97], [97, 0x1f600], [97, 0, 98], [0], [0x110000],
           [97, 0x110000], [0x110000, 0x110001], [0x110001, 0x110000], [97, 0xffffffff], [0xd800, 97],
           [0x10ffff], [97, 0x80000000], [98, 0, 0x110000]]
FX_STRS = ["", "a", "ab", "abc", "abcdefghij", "\xe9", "a\xe9", "\u20ac", "a\u20ac", "\u20aca", "\U0001f600",
           "a\U0001f600b", "\ud800", "a\x00b", "\xff\u0100"]
FX_TNAMES = [{"k": "static", "s": cps_of("int")}, {"k": "static", "s": cps_of("types.GenericAlias")},
             {"k": "heap", "m": cps_of("mod"), "q": cps_of("Q")}, {"k": "heap", "m": cps_of("a.b"), "q": cps_of("A.B")},
             {"k": "heap", "m": cps_of("builtins"), "q": cps_of("Q")}, {"k": "heap", "m": cps_of("__main__"),
                                                                       "q": cps_of("Q")},
             {"k": "heap", "m": None, "q": cps_of("Q")}, {"k": "nomod", "q": cps_of("C")},
             {"k": "nomod", "q": cps_of("N.Q")}]
FX_BIGNUM = ["9223372036854775807", "9223372036854775808", "9223372036854775810", "18446744073709551616",
             "99999999999999999999", "0009223372036854775808", "922337203685477580"]
SSIZE_MAX = 2 ** 63 - 1


def fx_int(rng, c):
    lo, hi = FF_RANGE[c]
    r = rng.random()
    if r < 0.5:
        return ff_in_range(c, rng.choice(FX_INT_EDGES))
    if r < 0.7:
        return rng.choice([lo, hi, lo + 1, hi - 1, 0])
    return rng.randint(max(lo, -10 ** 6), min(hi, 10 ** 6))


def fx_star(rng, neg_ok):
    v = rng.choice([0, 1, 2, 3, 5, 12, 40] + ([-1, -2, -5, -12, -2 ** 31] if neg_ok else []))
    return {"t": "int", "c": "int", "v": v}


def fx_directive(rng):
    """One conversion specification and its arguments, in the order va_arg takes them."""
    args = []
    flags = "".join(rng.choice("-0#") for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 4])))
    conv = rng.choice(list("ddiiouxXccppsssUVVSRATN") + ["%", "y", "h", "q", "L", "n", "", "l", "z"])
    if conv in ("l", "z"):
        conv = ""  # a length modifier at the end of the format
    big = False
    r = rng.random()
    width, wstar = "", None
    if r < 0.3:
        width = rng.choice(["0", "1", "2", "5", "12", "40", "007", "00"])
    elif r < 0.36:
        width, big = rng.choice(FX_BIGNUM), True
    elif r < 0.52:
        width = "*"
        wstar = fx_star(rng, True)
        if wstar["v"] == -2 ** 31:
            big = True
        args.append(wstar)
    r = rng.random()
    prec, pneg = "", False
    if r < 0.25:
        prec = "." + rng.choice(["0", "1", "2", "3", "4", "5", "7", "00", "12"])
    elif r < 0.31:
        prec = "." + rng.choice(FX_BIGNUM)
        big = big or int(prec[1:]) <= SSIZE_MAX
    elif r < 0.38:
        prec = "."
    elif r < 0.55:
        prec = ".*"
        a = fx_star(rng, True)
        pneg = a["v"] < 0
        args.append(a)
    mod = rng.choice(["", "", "", "l", "ll", "z", "t", "j"])
    if conv in ("s", "V") and rng.random() < 0.5:
        mod = rng.choice(["", "l"])
    if conv in "cp" and rng.random() < 0.7 and conv:
        mod, width, prec = "", "", rng.choice(["", ".*"]) if pneg else ""
        args = [a for a in args if a is not wstar] if wstar is not None else args
        if prec == "":
            args = []
        big = False
    # what the first switch (unicodeobject.c:2806-2819) refuses: no argument is read after it
    p_given = prec.startswith(".") and prec != "." and not (prec == ".*" and pneg)
    w_given = width == "*" or width.strip("0") != ""  # leading zeros are the 0 flag (:2725)
    if conv in "diouxX" and conv:
        bad = False
    elif conv in "cp" and conv:
        bad = bool(mod) or w_given or p_given
    elif conv in ("s", "V"):
        bad = mod not in ("", "l")
    else:
        bad = bool(mod) or conv not in list("UVSRATN")
    text = "%" + flags + width + prec + mod + conv
    if any(p in text for p in FX_BIGNUM) and not bad:
        n = [int(x) for x in re.findall(r"\d+", text[1:])]
        if any(v > SSIZE_MAX for v in n):
            # 'too big' comes before anything is read or written; only the * arguments before it are read
            return text, args, True
    if bad:
        return text, args, True
    if big or (pneg and conv in "USRATN") or (pneg and conv == "V"):
        return None
    if conv in "diouxX":
        ct = ff_ctype(conv, mod)
        args.append({"t": "int", "c": ct, "v": fx_int(rng, ct)})
    elif conv == "c":
        args.append({"t": "int", "c": "int", "v": rng.choice([0, 65, 97, 233, 255, 256, 0x20ac, 0xd800, 0x1f600,
                                                               0x10ffff, 0x110000, -1, -2 ** 31, 2 ** 31 - 1])})
    elif conv == "p":
        args.append({"t": "ptr", "v": rng.choice([0, 1, 15, 255, 0x7fff0000, 2 ** 32, 2 ** 64 - 1, 0xdeadbeef])})
    elif conv == "s":
        if mod == "l":
            args.append({"t": "wstr", "s": rng.choice(FX_WIDE)})
        else:
            args.append({"t": "cstr", "s": list(rng.choice(FX_CSTR))})
    elif conv == "V":
        if rng.random() < 0.5:
            args.append({"t": "null"})
        else:
            args.append({"t": "obj", "o": {"t": "str", "s": cps_of(rng.choice(FX_STRS))}})
        if mod == "l":
            args.append({"t": "wstr", "s": rng.choice(FX_WIDE)})
        else:
            args.append({"t": "cstr", "s": list(rng.choice(FX_CSTR))})
    elif conv == "U":
        args.append({"t": "obj", "o": {"t": "str", "s": cps_of(rng.choice(FX_STRS))}})
    elif conv in "SRA":
        args.append({"t": "obj", "o": sf_obj(rng, 1) if rng.random() < 0.7 else
                     {"t": "str", "s": cps_of(rng.choice(FX_STRS))}})
    elif conv == "T":
        r = rng.random()
        args.append({"t": "inst", "n": rng.choice(FX_TNAMES)} if r < 0.5 else
                    {"t": "type", "n": rng.choice(FX_TNAMES)} if r < 0.65 else {"t": "obj", "o": ff_builtin_obj(rng)})
    elif conv == "N":
        r = rng.random()
        args.append({"t": "type", "n": rng.choice(FX_TNAMES)} if r < 0.7 else
                    {"t": "inst", "n": rng.choice(FX_TNAMES)} if r < 0.85 else {"t": "obj", "o": ff_builtin_obj(rng)})
    return text, args, False


def fx_format(rng):
    fmt, args = b"", []
    for _ in range(rng.randint(0, 5)):
        r = rng.random()
        if r < 0.25:
            fmt += rng.choice([b"a", b"abc", b" ", b"x y", b"0", b"-", b"*", b".", b"l"])
        elif r < 0.33:
            fmt += b"%%"
        else:
            d = None
            while d is None:
                d = fx_directive(rng)
            text, a, stops = d
            fmt += text.encode()
            args += a
            if stops:
                break  # the directive fails: nothing after it is read
    r = rng.random()
    if r < 0.04:
        fmt += bytes([rng.choice([0x80, 0xe9, 0xff, 0xc3])]) + rng.choice([b"", b"abc", b"%d"])
    elif r < 0.07:
        k = rng.randint(0, len(fmt))
        fmt = fmt[:k] + bytes([rng.choice([0x80, 0xe9, 0xff])]) + fmt[k:]
    elif r < 0.1:
        fmt += b"\x00" + rng.choice([b"%d", b"\xe9", b"%y", b"abc"])
    elif r < 0.13:
        fmt += b"%"
    elif r < 0.15:
        tail = rng.choice([b"%l", b"%.", b"%5", b"%-", b"%.*", b"%*", b"%ll", b"%z"])
        fmt += tail
        if b"*" in tail:
            args.append(fx_i(rng.choice([3, -3])))
    return {"mod": "unicodeobj", "fn": "fmt_fromformat", "fmt": list(fmt), "args": args}


@gen("ffmt", 1)
def gen_fx_fromformat(rng):
    return fx_format(rng)


def fx_once(fmt, *args):
    ONCE.append(("ffmt", {"mod": "unicodeobj", "fn": "fmt_fromformat", "fmt": list(fmt), "args": list(args)}))


def fx_i(v, c="int"):
    return {"t": "int", "c": c, "v": v}


def fx_c(b):
    return {"t": "cstr", "s": list(b)}


def fx_u(s):
    return {"t": "obj", "o": {"t": "str", "s": cps_of(s)}}


def fx_w(cps):
    return {"t": "wstr", "s": cps}


# The witnesses that reject the wrong functions of lean/PyLean/UnicodeObj/FromFormatSpec.lean, run on 3.15.2.
# write_str
fx_once(b"%.1U", fx_u("abc"))
fx_once(b"%-5U|", fx_u("ab"))
fx_once(b"%5.1U|", fx_u("abc"))
fx_once(b"%1U", fx_u("abc"))
# write_utf8
fx_once(b"%.2s", fx_c("\xe9\u20ac".encode()))
fx_once(b"%.3s", fx_c(b"a\xe2\x82\xac"))
fx_once(b"%s", fx_c(b"a\x00b"))
fx_once(b"%s", fx_c(b"\xff"))
fx_once(b"%.2s", fx_c(b"a\xc3"))
fx_once(b"%3s|", fx_c("\xe9".encode()))
# write_wcstr
fx_once(b"%ls", fx_w([97, 0, 98]))
fx_once(b"%ls", fx_w([97, 0x110000]))
fx_once(b"%ls", fx_w([0x110000, 0x110001]))
fx_once(b"%.1ls", fx_w([97, 0x110000]))
fx_once(b"%4.1ls|", fx_w([97, 98]))
# fromformat_arg
fx_once(b"%05.3d", fx_i(7))
fx_once(b"%y")
fx_once(b"%+d", fx_i(1))
fx_once(b"%000000000000000000000000001d", fx_i(5))
fx_once(b"%.00000000000000000000001d", fx_i(5))
fx_once(b"%9223372036854775808d", fx_i(5))
fx_once(b"%.9223372036854775808d", fx_i(5))
fx_once(b"%.*s", fx_i(-1), fx_c(b"abc"))
fx_once(b"%.*c", fx_i(-1), fx_i(97))
fx_once(b"%*.*d", fx_i(5), fx_i(3), fx_i(7))
fx_once(b"%*d|", fx_i(-4), fx_i(7))
fx_once(b"%lc", fx_i(97))
fx_once(b"%5c", fx_i(97))
fx_once(b"%tx", fx_i(-1, "ptrdiff"))
fx_once(b"%u", fx_i(2 ** 32 - 1, "uint"))
fx_once(b"%lld", fx_i(-2 ** 63, "longlong"))
fx_once(b"%zu", fx_i(2 ** 64 - 1, "size"))
fx_once(b"%jX", fx_i(2 ** 64 - 1, "uintmax"))
fx_once(b"%p", {"t": "ptr", "v": 0})
fx_once(b"%p", {"t": "ptr", "v": 255})
fx_once(b"%5%")
fx_once(b"%-0#5d|", fx_i(-3))
fx_once(b"%#T", {"t": "inst", "n": {"k": "heap", "m": cps_of("a.b"), "q": cps_of("Q")}})
fx_once(b"%N", {"t": "type", "n": {"k": "nomod", "q": cps_of("C")}})
fx_once(b"%T", {"t": "type", "n": {"k": "heap", "m": cps_of("mod"), "q": cps_of("Q")}})
fx_once(b"%N", {"t": "inst", "n": {"k": "static", "s": cps_of("int")}})
# unicode_from_format, PyUnicode_FromFormatV, PyUnicode_FromFormat
fx_once(b"a\x00\xe9")
fx_once(b"\xe9\xff")
fx_once(b"%y\xe9")
fx_once(b"abc%")
fx_once(b"ab%yc")
fx_once(b"x%.1U", fx_u("a\u20ac"))
fx_once(b"x%.0U", fx_u("\u20ac"))
fx_once(b"%c", fx_i(0xe9))
fx_once(b"")
fx_once(b"a%%b%")

# ==== end ffmt slice ====

# ==== srs slice: unicode_repr, unicode_subscript, str.maketrans, unicode_hash and the C API
# PyUnicode_FromOrdinal/GetLength/ReadChar/WriteChar (fn names sr_*) ====
# Run with UO_SLICE=srs. Strings of every kind with both quotes, backslash, \t \n \r, C0 and C1
# controls, U+007F, U+00A0, U+00AD, U+2028, lone surrogates, private use and unassigned code
# points, astral characters; str subclass receivers. Indices: ints at 0, +-1, +-len, past it,
# +-sys.maxsize, +-2**63, 2**64, 10**30; bool; an int subclass (its __index__ never called); objects
# whose __index__ answers, raises or returns a non-int; a class with a 250-character name whose
# __index__ answers 2**70 (the %.200s cut); objects without __index__. Slices with every field
# None, an int (+-maxsize, +-2**63, steps +-1, +-2, +-3, 0), an __index__ object or a bad object.
# maketrans: exact dict and frozendict (and a dict subclass, refused) with str keys of length 0, 1
# and 2 (exact and subclass), int, bool and int-subclass keys whose __hash__ answers (colliding
# with another key or not) or raises, other keys; one-, two- and three-argument forms with
# repeated characters. Hash: hash(s) against hash of the bytes of its kind's buffer. C API through
# ctypes.pythonapi with typed arguments (c_int, c_ssize_t, c_uint32); WriteChar on PyUnicode_New
# buffers (fresh, after Py_IncRef, after PyObject_Hash), shared literals, subclass instances and
# bytes. A result object is described as in the rtx slice (rtx_desc).

class SrStr(str):
    pass


class SrInt(int):
    pass


SR_HASH_FAIL = [False]


class SrHInt(int):
    """An int subclass whose __hash__ answers `h`; with h None it answers 7 while the dict `x` is
    built and raises KeyError('boom') once SR_HASH_FAIL is set (when maketrans copies it)."""

    def __new__(cls, v, h):
        o = int.__new__(cls, v)
        o.h = h
        return o

    def __hash__(self):
        if self.h is None:
            if SR_HASH_FAIL[0]:
                raise KeyError("boom")
            return 7
        return self.h


SR_LONG = type("L" * 250, (), {"__index__": lambda self: 2 ** 70})
SR_ALPH = [0, 7, 9, 10, 13, 27, 31, 32, 34, 39, 65, 92, 97, 126, 127, 128, 0x85, 0x9f, 0xa0, 0xa1,
           0xad, 0xe9, 0xff, 0x100, 0x378, 0x2028, 0x20ac, 0xd800, 0xdfff, 0xe000, 0xfffe, 0xffff,
           0x10000, 0x1f600, 0xe0001, 0x10fffd, 0x10ffff]
SR_POOLS = {0: [c for c in SR_ALPH if c < 128], 1: [c for c in SR_ALPH if c < 256],
            2: [c for c in SR_ALPH if c < 65536], 4: SR_ALPH}
SR_BIG = [M, -M, M + 1, -M - 1, 2 ** 63, -2 ** 63, 2 ** 64, -2 ** 64, 10 ** 30, -10 ** 30]


def sr_str(rng, maxlen=7):
    kind = rng.choice([0, 1, 2, 4])
    pool = rng.sample(SR_POOLS[kind], min(len(SR_POOLS[kind]), rng.choice([1, 2, 3, 6, 40])))
    if rng.random() < 0.3:
        pool = pool + [34, 39]
    return [rng.choice(pool) for _ in range(rng.choice([0, 1, 1, 2, rng.randint(0, maxlen)]))]


def sr_int(rng, n):
    r = rng.random()
    if r < 0.6:
        return rng.randint(-n - 2, n + 2)
    if r < 0.85:
        return rng.choice(SR_BIG)
    return rng.choice([0, 1, -1, 2, -2, 3, -3])


def sr_idx(rng, n, big=True):
    r = rng.random()
    if r < 0.6:
        return {"t": "int", "v": sr_int(rng, n) if big else rng.randint(-n - 2, n + 2)}
    if r < 0.68:
        b = rng.choice([True, False])
        return {"t": "index", "tp": "bool", "r": {"ok": int(b)}, "mk": "bool", "v": int(b)}
    if r < 0.76:
        v = sr_int(rng, n)
        return {"t": "index", "tp": "SrInt", "r": {"ok": v}, "mk": "sub", "v": v}
    if r < 0.88:
        mode = rng.choice(["ok", "ok", "raise", "bad"])
        v = sr_int(rng, n)
        try:
            res = {"ok": operator.index(MeIdx(mode, v))}
        except Exception as e:
            res = {"exc": type(e).__name__, "msg": str(e)}
        return {"t": "index", "tp": "MeIdx", "r": res, "mk": "me", "mode": mode, "v": v}
    if r < 0.91:
        return {"t": "index", "tp": "L" * 250, "r": {"ok": 2 ** 70}, "mk": "long"}
    if r < 0.95:
        return {"t": "none"}
    if r < 0.97:
        return {"t": "str", "s": [97]}
    return {"t": "other", "tp": me_other_tp(rng)}


def sr_obj(a):
    if a["t"] == "index":
        mk = a["mk"]
        if mk == "bool":
            return bool(a["v"])
        if mk == "sub":
            return SrInt(a["v"])
        if mk == "long":
            return SR_LONG()
        return MeIdx(a["mode"], a["v"])
    return me_obj(a)


@gen("srs", 4)
def gen_sr_repr(rng):
    return {"mod": "unicodeobj", "fn": "sr_repr", "s": sr_str(rng, 12), "sub": rng.random() < 0.2}


@run("sr_repr")
def run_sr_repr(c):
    x = s_of(c["s"])
    r = str.__repr__(SrStr(x) if c["sub"] else x)
    return {"v": cps_of(r), "kind": scc_kind(r)}


@gen("srs", 8)
def gen_sr_sub(rng):
    s = sr_str(rng)
    n = len(s)
    if rng.random() < 0.35:
        item = {"k": "obj", "a": sr_idx(rng, n)}
    else:
        def fld(step):
            r = rng.random()
            if r < 0.3:
                return {"t": "none"}
            if step and r < 0.75:
                return {"t": "int", "v": rng.choice([1, -1, 2, -2, 3, -3, 0, 1, -1, 2, M, -M, -M - 1,
                                                     2 ** 63, -2 ** 63, 10 ** 30])}
            return sr_idx(rng, n)
        item = {"k": "slice", "a": fld(False), "b": fld(False), "c": fld(True)}
    return {"mod": "unicodeobj", "fn": "sr_sub", "s": s, "sub": rng.random() < 0.2, "item": item}


@run("sr_sub")
def run_sr_sub(c):
    x = rtx_build(c["s"], c["sub"])
    it = c["item"]
    if it["k"] == "obj":
        r = x[sr_obj(it["a"])]
    else:
        r = x[slice(sr_obj(it["a"]), sr_obj(it["b"]), sr_obj(it["c"]))]
    return rtx_desc(r, x)


def sr_key(rng):
    r = rng.random()
    if r < 0.4:
        return {"t": "str", "s": [rng.choice([97, 98, 1, 0xe9, 0x20ac, 0x1f600])
                                  for _ in range(rng.choice([1, 1, 1, 0, 2]))], "sub": rng.random() < 0.2}
    if r < 0.85:
        v = rng.choice([97, 98, 1, 0, -1, 0xe9, 2 ** 61, 2 ** 64, -5])
        tp = rng.choice(["int", "int", "bool", "SrInt", "SrHInt"])
        if tp == "bool":
            v = rng.choice([0, 1])
        if tp == "SrHInt":
            h = rng.choice([None, 1, 97, 5, 123456789])
            return {"t": "int", "tp": tp, "v": v, "hh": h}
        return {"t": "int", "tp": tp, "v": v}
    return {"t": "other", "tp": rng.choice(["float", "bytes", "tuple"])}


def sr_key_obj(k):
    if k["t"] == "str":
        v = s_of(k["s"])
        return SrStr(v) if k["sub"] else v
    if k["t"] == "int":
        if k["tp"] == "bool":
            return bool(k["v"])
        if k["tp"] == "SrInt":
            return SrInt(k["v"])
        if k["tp"] == "SrHInt":
            return SrHInt(k["v"], k["hh"])
        return k["v"]
    return {"float": 2.5, "bytes": b"a", "tuple": ()}[k["tp"]]


def sr_key_hash(k):
    if k["tp"] == "SrHInt" and k["hh"] is None:
        return {"exc": "KeyError", "msg": "'boom'"}
    return {"ok": hash(sr_key_obj(k))}


@gen("srs", 5)
def gen_sr_maketrans(rng):
    r = rng.random()
    c = {"mod": "unicodeobj", "fn": "sr_maketrans"}
    if r < 0.55:
        items, seen = [], {}
        for i in range(rng.randint(0, 5)):
            k = sr_key(rng)
            ko = sr_key_obj(k)
            if ko in seen:
                continue  # the dict x holds one item per key
            seen[ko] = i
            if k["t"] == "int":
                k["h"] = sr_key_hash(k)
            items.append([k, i])
        c["x"] = {"t": "dict", "items": items, "how": rng.choice(["dict", "dict", "frozen", "sub"])}
        c["y"] = None
        c["z"] = None
        if rng.random() < 0.1:
            c["y"] = sr_str(rng, 3)
    else:
        xs = sr_str(rng, 5)
        ys = [rng.choice(SR_ALPH) for _ in xs] if rng.random() < 0.85 else sr_str(rng, 5)
        c["x"] = {"t": "str", "s": xs} if rng.random() < 0.9 else {"t": "other"}
        c["y"] = ys if rng.random() < 0.9 else None
        c["z"] = sr_str(rng, 4) if rng.random() < 0.5 and c["y"] is not None else None
    return c


@run("sr_maketrans")
def run_sr_maketrans(c):
    x = c["x"]
    if x["t"] == "dict":
        d = {}
        for k, i in x["items"]:
            d[sr_key_obj(k)] = ("v", i)
        xo = {"dict": lambda: d, "frozen": lambda: frozendict(d),
              "sub": lambda: type("SrDict", (dict,), {})(d)}[x["how"]]()
    elif x["t"] == "str":
        xo = s_of(x["s"])
    else:
        xo = 2.5
    args = [xo] + ([s_of(c["y"])] if c["y"] is not None else []) + ([s_of(c["z"])] if c["z"] is not None else [])
    SR_HASH_FAIL[0] = True
    try:
        res = str.maketrans(*args)
    finally:
        SR_HASH_FAIL[0] = False
    out = []
    for k, v in res.items():
        if isinstance(v, tuple):
            ve = {"obj": v[1]}
        elif v is None:
            ve = {"none": True}
        else:
            ve = {"int": v}
        out.append([type(k).__name__, int(k), ve])
    return out


@gen("srs", 2)
def gen_sr_hash(rng):
    return {"mod": "unicodeobj", "fn": "sr_hash", "s": sr_str(rng, 9), "sub": rng.random() < 0.3}


def sr_kind(o):
    import ctypes
    f = ctypes.pythonapi.PyUnicode_KIND
    f.restype = ctypes.c_int
    f.argtypes = [ctypes.py_object]
    return f(o)


@run("sr_hash")
def run_sr_hash(c):
    x = rtx_build(c["s"], c["sub"])
    k = sr_kind(x)
    buf = str(x).encode({1: "latin-1", 2: "utf-16-le", 4: "utf-32-le"}[k], "surrogatepass")
    return {"buf": list(buf), "eq": hash(x) == hash(buf), "again": hash(x) == hash(x)}


def sr_api():
    import ctypes
    api = ctypes.pythonapi
    api.PyUnicode_FromOrdinal.restype = ctypes.py_object
    api.PyUnicode_FromOrdinal.argtypes = [ctypes.c_int]
    api.PyUnicode_GetLength.restype = ctypes.c_ssize_t
    api.PyUnicode_GetLength.argtypes = [ctypes.py_object]
    api.PyUnicode_ReadChar.restype = ctypes.c_uint32
    api.PyUnicode_ReadChar.argtypes = [ctypes.py_object, ctypes.c_ssize_t]
    return api


def sr_cobj(rng):
    r = rng.random()
    if r < 0.8:
        return {"t": "str", "s": sr_str(rng), "sub": rng.random() < 0.25}
    return {"t": "other", "tp": rng.choice(["bytes", "int", "none"])}


def sr_cobj_build(o):
    if o["t"] == "str":
        return rtx_build(o["s"], o["sub"])
    return {"bytes": b"ab", "int": 5, "none": None}[o["tp"]]


@gen("srs", 2)
def gen_sr_fromord(rng):
    v = rng.choice([0, 65, 127, 128, 255, 256, 0x20ac, 0xd800, 0xffff, 0x10000, 0x10ffff, 0x110000,
                    -1, 2 ** 31 - 1, -2 ** 31, rng.randint(0, 0x10ffff), rng.randint(-2 ** 31, 2 ** 31 - 1)])
    return {"mod": "unicodeobj", "fn": "sr_fromord", "v": v}


@run("sr_fromord")
def run_sr_fromord(c):
    r = sr_api().PyUnicode_FromOrdinal(c["v"])
    return rtx_desc(r, None)


@gen("srs", 2)
def gen_sr_getlen(rng):
    return {"mod": "unicodeobj", "fn": "sr_getlen", "o": sr_cobj(rng)}


@run("sr_getlen")
def run_sr_getlen(c):
    return sr_api().PyUnicode_GetLength(sr_cobj_build(c["o"]))


@gen("srs", 3)
def gen_sr_readchar(rng):
    o = sr_cobj(rng)
    n = len(o.get("s", []))
    i = rng.choice([rng.randint(-n - 1, n + 1), M, -M - 1, 0, -1, n, n - 1])
    return {"mod": "unicodeobj", "fn": "sr_readchar", "o": o, "i": i}


@run("sr_readchar")
def run_sr_readchar(c):
    return sr_api().PyUnicode_ReadChar(sr_cobj_build(c["o"]), c["i"])


SR_UCS4 = [0, 65, 127, 128, 255, 256, 0x20ac, 0xd800, 0xffff, 0x10000, 0x10ffff, 0x110000, 2 ** 31,
           2 ** 32 - 1]


@gen("srs", 3)
def gen_sr_writechar(rng):
    how = rng.choice(["fresh", "fresh", "fresh", "incref", "hashed", "literal", "sub", "other"])
    maxchar = rng.choice([0, 65, 127, 128, 255, 256, 0xffff, 0x10000, 0x10ffff])
    n = rng.randint(0, 3) if how in ("fresh", "incref", "hashed") else 0
    fill = [rng.randint(0, min(maxchar, 127) if maxchar < 128 else maxchar) for _ in range(n)]
    s = sr_str(rng, 3)
    ops = [[rng.choice([-1, 0, 1, 2, 3, M, -M - 1, rng.randint(-1, 3)]), rng.choice(SR_UCS4 + fill + [rng.randint(0, maxchar)])]
           for _ in range(rng.randint(1, 3))]
    return {"mod": "unicodeobj", "fn": "sr_writechar", "how": how, "maxchar": maxchar, "fill": fill,
            "s": s, "ops": ops}


@run("sr_writechar")
def run_sr_writechar(c):
    import ctypes
    api = ctypes.pythonapi
    how = c["how"]
    out = []
    if how in ("fresh", "incref", "hashed"):
        new = api.PyUnicode_New
        new.restype = ctypes.c_void_p
        new.argtypes = [ctypes.c_ssize_t, ctypes.c_uint32]
        w = api.PyUnicode_WriteChar
        w.restype = ctypes.c_int
        w.argtypes = [ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_uint32]
        rd = api.PyUnicode_ReadChar
        rd.restype = ctypes.c_uint32
        rd.argtypes = [ctypes.c_void_p, ctypes.c_ssize_t]
        api.Py_IncRef.argtypes = [ctypes.c_void_p]
        api.Py_DecRef.argtypes = [ctypes.c_void_p]
        api.PyObject_Hash.argtypes = [ctypes.c_void_p]
        api.PyObject_Hash.restype = ctypes.c_ssize_t
        p = new(len(c["fill"]), c["maxchar"])
        for i, ch in enumerate(c["fill"]):
            assert w(p, i, ch) == 0
        if how == "incref":
            api.Py_IncRef(p)
        if how == "hashed":
            api.PyObject_Hash(p)
        for i, ch in c["ops"]:
            out.append(common.py_result(lambda: w(p, i, ch)))
        final = [rd(p, i) for i in range(len(c["fill"]))]
        if how == "incref":
            api.Py_DecRef(p)
        api.Py_DecRef(p)
        return {"ops": out, "final": final}
    w = api.PyUnicode_WriteChar
    w.restype = ctypes.c_int
    w.argtypes = [ctypes.py_object, ctypes.c_ssize_t, ctypes.c_uint32]
    o = {"literal": lambda: s_of(c["s"]), "sub": lambda: SrStr(s_of(c["s"])), "other": lambda: b"ab"}[how]()
    for i, ch in c["ops"]:
        out.append(common.py_result(lambda: w(o, i, ch)))
    return {"ops": out, "final": cps_of(o) if isinstance(o, str) else []}


# The witnesses of the wrong functions in SrWrong.lean, SrApiProps.lean, SrMaketransProps.lean.
def sr_once(c):
    ONCE.append(("srs", dict({"mod": "unicodeobj"}, **c)))


for s in ([39], [0x80], [0x2028], [34], [39, 34], [92, 0x7f, 0xad, 0xa0, 0xe0001, 0xd800]):
    sr_once({"fn": "sr_repr", "s": s, "sub": False})
sr_once({"fn": "sr_sub", "s": [97], "sub": True, "item": {"k": "slice", "a": {"t": "none"}, "b": {"t": "none"}, "c": {"t": "none"}}})
sr_once({"fn": "sr_sub", "s": [97, 98], "sub": False, "item": {"k": "slice", "a": {"t": "none"}, "b": {"t": "none"}, "c": {"t": "int", "v": 2}}})
sr_once({"fn": "sr_sub", "s": [97, 98], "sub": False, "item": {"k": "slice", "a": {"t": "none"}, "b": {"t": "none"}, "c": {"t": "int", "v": 0}}})
sr_once({"fn": "sr_sub", "s": [97, 98], "sub": False, "item": {"k": "obj", "a": {"t": "int", "v": -1}}})
sr_once({"fn": "sr_sub", "s": [97, 98], "sub": False, "item": {"k": "obj", "a": {"t": "index", "tp": "L" * 250, "r": {"ok": 2 ** 70}, "mk": "long"}}})
for v in (0x110000, 0xe9, 0x20ac):
    sr_once({"fn": "sr_fromord", "v": v})
sr_once({"fn": "sr_getlen", "o": {"t": "str", "s": [0x20ac], "sub": False}})
sr_once({"fn": "sr_getlen", "o": {"t": "str", "s": [97, 98], "sub": True}})
sr_once({"fn": "sr_getlen", "o": {"t": "other", "tp": "bytes"}})
sr_once({"fn": "sr_readchar", "o": {"t": "str", "s": [97, 98], "sub": True}, "i": -1})
sr_once({"fn": "sr_readchar", "o": {"t": "str", "s": [97, 98], "sub": True}, "i": 2})
sr_once({"fn": "sr_readchar", "o": {"t": "str", "s": [0x20ac], "sub": False}, "i": 0})
sr_once({"fn": "sr_writechar", "how": "hashed", "maxchar": 127, "fill": [97], "s": [], "ops": [[0, 66]]})
sr_once({"fn": "sr_writechar", "how": "fresh", "maxchar": 255, "fill": [97], "s": [], "ops": [[0, 0x100]]})
sr_once({"fn": "sr_writechar", "how": "literal", "maxchar": 0, "fill": [], "s": [97, 98], "ops": [[5, 66]]})
sr_once({"fn": "sr_maketrans", "x": {"t": "dict", "how": "dict", "items": [[{"t": "int", "tp": "int", "v": 1, "h": {"ok": 1}}, 0], [{"t": "int", "tp": "bool", "v": 1, "h": {"ok": 1}}, 1]]}, "y": None, "z": None})
sr_once({"fn": "sr_maketrans", "x": {"t": "dict", "how": "dict", "items": [[{"t": "int", "tp": "SrHInt", "v": 3, "hh": None, "h": {"exc": "KeyError", "msg": "'boom'"}}, 0], [{"t": "str", "s": [97, 98], "sub": False}, 1]]}, "y": None, "z": None})
sr_once({"fn": "sr_maketrans", "x": {"t": "dict", "how": "dict", "items": [[{"t": "str", "s": [1], "sub": False}, 0], [{"t": "int", "tp": "int", "v": 1, "h": {"ok": 1}}, 1]]}, "y": None, "z": None})
sr_once({"fn": "sr_maketrans", "x": {"t": "str", "s": [97]}, "y": [98], "z": [97]})
sr_once({"fn": "sr_maketrans", "x": {"t": "dict", "how": "dict", "items": []}, "y": [97], "z": None})
sr_once({"fn": "sr_maketrans", "x": {"t": "str", "s": [97]}, "y": [98], "z": None})

# ==== end srs slice ====

active = [(w, f) for s, w, f in GENS if SLICE in (None, s)]
pending = [c for s, c in ONCE if SLICE in (None, s)]
total_weight = sum(w for w, _ in active)


def gen_case(rng):
    if pending:
        return pending.pop()
    r = rng.uniform(0, total_weight)
    for w, f in active:
        r -= w
        if r <= 0:
            c = f(rng)
            break
    else:
        c = active[-1][1](rng)
    if c is not None:
        me_annot(c)
    return c if c is None or size_ok(c) else None


def run_python(case):
    return common.py_result(lambda: RUNS[case["fn"]](case))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
