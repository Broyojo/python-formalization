"""Differential test of the wrappers in Modules/_codecsmodule.c (lean/PyLean/UnicodeObj/CodecsWrap.lean; fn names
wrap_<function>): utf_7_decode ... charmap_decode, readbuffer_encode ... charmap_encode, charmap_build, encode, decode.

Each argument is an object of the case: texts, bytes, bytearrays, memoryviews (also one that is not contiguous), arrays, objects
with __buffer__, __index__ or __bool__ that answer or raise, ints of all sizes, None, classes with long and non-ASCII names. The
model gets what the interpreter says of the object itself: its class, its characters, bytes(memoryview(o)), operator.index(o)
and bool(o). errors is a standard name, a handler from a script that was registered as uo_cb, a name that nobody registered, a
text with a NUL or a surrogate, or no text at all. Any number of arguments is given, also none and too many.

Usage: python3 difftest/unicodeobj_wrap_diff.py [--cases N] [--seed S]
"""

import array
import codecs
import operator
import sys
import warnings

import _codecs
import common
import unicodeobj_diff as U

sys.set_int_max_str_digits(0)  # the cases hold ints of 5000 digits
cps, s_of = U.cps_of, U.s_of


class StrSub(str):
    pass


class BytesSub(bytes):
    pass


def named(name, **methods):
    return type(name, (), methods)


def answer(v):
    """A method that gives v, or raises it"""
    def f(self, *a):
        if isinstance(v, Exception):
            raise v
        return v
    return f


NAMES = ["K", "N" * 60, "é" * 30, "x" * 49 + "é" + "y" * 60, "P" * 99 + "\U0001f600" + "Q" * 160]
ODD = {
    "none": lambda: None, "int": lambda: 5, "zero": lambda: 0, "true": lambda: True, "false": lambda: False, "minus": lambda: -1, "one": lambda: 1,
    "big": lambda: 2 ** 31, "small": lambda: -2 ** 31 - 1, "last": lambda: 2 ** 31 - 1, "first": lambda: -2 ** 31, "huge": lambda: 10 ** 5000, "float": lambda: 1.5, "list": lambda: [], "list1": lambda: [1],
    "text": lambda: "ab", "empty": lambda: "", "surrogate": lambda: "a\ud800", "bytes": lambda: b"ab", "gap": lambda: memoryview(b"abcdef")[::2],
    "array": lambda: array.array("B", [43, 65, 255]), "released": lambda: released(),
    "index": lambda: named("I", __index__=answer(1))(), "index2": lambda: named("I", __index__=answer(-1))(), "indexbad": lambda: named("I", __index__=answer(ValueError("index")))(), "indextext": lambda: named("I", __index__=answer("1"))(),
    "boolbad": lambda: named("B", __bool__=answer(ValueError("bool")))(), "boolno": lambda: named("B", __bool__=answer(False))(), "booltext": lambda: named("B", __bool__=answer("x"))(), "len0": lambda: named("L", __len__=answer(0))(),
    "buffer": lambda: named("F", __buffer__=answer(memoryview(b"+\xe2")))(), "bufferbad": lambda: named("F", __buffer__=answer(ValueError("buffer")))(), "buffertext": lambda: named("F", __buffer__=answer("x"))(),
    **{f"named{i}": (lambda n: lambda: named(n)())(n) for i, n in enumerate(NAMES)},
}


def released():
    m = memoryview(b"ab")
    m.release()
    return m


def build(d):
    """The object of a description"""
    k = d["k"]
    if k in ODD:
        return ODD[k]()
    if k == "map":
        m = d["map"]
        if m["k"] == "build":
            return codecs.charmap_build(s_of(m["table"]))
        return s_of(m["table"]) if m["k"] == "str" else U.CmMapping(m["table"], U.cm_enc_conv if d["enc"] else U.cm_dec_conv)
    return {"str": lambda: s_of(d["v"]), "strsub": lambda: StrSub(s_of(d["v"])), "b": lambda: bytes(d["v"]), "bsub": lambda: BytesSub(d["v"]), "ba": lambda: bytearray(d["v"]),
            "mv": lambda: memoryview(bytes(d["v"])), "mvs": lambda: memoryview(b"xx" + bytes(d["v"]) + b"y")[2:-1]}[k]()


def ask(f, enc=lambda v: v):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return common.py_result(lambda: enc(f()))


def seen(d):
    """What the interpreter says of the object"""
    o, t = build(d), None
    t = type(o)
    j = {"tp": {array.array: "array.array"}.get(t, t.__name__), "none": o is None, "truth": ask(lambda: bool(o)), "kind": d["k"]}
    if isinstance(o, str):
        j["text"] = cps(o)
    if hasattr(t, "__buffer__"):
        j["buf"] = ask(lambda: memoryview(o), lambda m: list(bytes(m)))
        if d["k"] == "gap":
            j["buf"] = {"exc": "BufferError", "msg": "memoryview: underlying buffer is not C-contiguous"}
    if hasattr(t, "__index__"):
        j["index"] = ask(lambda: operator.index(o))
    if d["k"] == "map":
        j["emap" if d["enc"] else "dmap"] = d["map"]
        if t.__name__ == "EncodingMap":
            j.pop("text", None)
    elif not hasattr(t, "__getitem__") or d["k"] == "released":
        j["unmapped"] = ask(lambda: o[0])
    else:
        items = [[i, o[i]] for i in range(len(o))]
        j["dmap"] = {"k": "map", "table": [[i, {"t": "str", "s": [ord(v)]} if type(v) is str else {"t": "int", "v": v}] for i, v in items]}
        j["emap"] = {"k": "map", "table": [[i, {"t": "wrong", "n": "str"} if type(v) is str else {"t": "int", "v": v}] for i, v in items]}
        if t is str:
            j["dmap"] = {"k": "str", "table": cps(o)}
    return j


DECODERS = {"utf_7_decode": "F", "utf_8_decode": "F", "utf_16_decode": "F", "utf_16_le_decode": "F", "utf_16_be_decode": "F", "utf_16_ex_decode": "OF", "utf_32_decode": "F",
            "utf_32_le_decode": "F", "utf_32_be_decode": "F", "utf_32_ex_decode": "OF", "unicode_escape_decode": "F", "raw_unicode_escape_decode": "F", "latin_1_decode": "",
            "ascii_decode": "", "charmap_decode": "M"}
ENCODERS = {"readbuffer_encode": "", "utf_7_encode": "", "utf_8_encode": "", "utf_16_encode": "O", "utf_16_le_encode": "", "utf_16_be_encode": "", "utf_32_encode": "O",
            "utf_32_le_encode": "", "utf_32_be_encode": "", "unicode_escape_encode": "", "raw_unicode_escape_encode": "", "latin_1_encode": "", "ascii_encode": "", "charmap_encode": "M"}
CHARS = [0, 9, 39, 43, 65, 92, 97, 126, 127, 128, 0xe9, 0xff, 0x100, 0x20ac, 0xd7ff, 0xd800, 0xdc80, 0xdcff, 0xdfff, 0xe000, 0xfeff, 0xffff, 0x10000, 0x1f600, 0x10ffff]


def data(rng, fn):
    if fn == "utf_7_decode":
        return list(b"".join(rng.choice(U.U7_PIECES) for _ in range(rng.randrange(5))))
    if "escape" in fn:
        return U.esc_bytes(rng) if rng.random() < .8 else list(rng.choice([b"\\", b"\\u12", b"a\\x4", b"\\777", b"\\q", b"\\N{", b"\\U0001f60"]))
    if "_16" in fn or "_32" in fn:
        order = rng.choice(["little", "big"])
        w = 2 if "_16" in fn else 4
        units = rng.choice([[], [], [0xfeff]]) + [rng.choice([65, 0xe9, 0x20ac, 0xfeff, 0xfffe, 0xd83d, 0xde00, 0xdc80, 0x1f600, 0x110000]) for _ in range(rng.randrange(5))]
        b = b"".join((u if w == 4 else u & 0xffff).to_bytes(w, order) for u in units)
        return list(b) + [rng.randrange(256) for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    if fn == "utf_8_decode":
        return list(b"".join(rng.choice([b"a", b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x98\x80", b"\xff", b"\xe2\x82", b"\xed\xa0\x80", b"\xf0\x9f", b"\x80"]) for _ in range(rng.randrange(5))))
    return [rng.choice([0, 1, 2, 65, 97, 127, 128, 200, 255]) for _ in range(rng.randrange(6))]


def errors(rng):
    r = rng.random()
    if r < .1:
        return {"k": "none"}
    if r < .55:
        return {"k": rng.choice(["str", "str", "str", "strsub"]), "v": cps(rng.choice([*U.ALL_HANDLERS, "namereplace"]))}
    if r < .8:
        return {"k": "str", "v": cps("uo_cb")}
    if r < .9:
        return {"k": "str", "v": rng.choice([cps("uo_nonesuch"), [], [0x20ac] * 200, cps("strict\0"), [0], [0xd800], cps("Strict"), cps("strict "), [97, 0, 0xdfff]])}
    return {"k": rng.choice(list(ODD))}


def gen_call(rng, fn, rest):
    dec = fn in DECODERS
    if dec or fn == "readbuffer_encode":
        first = {"k": rng.choice(["b", "b", "b", "bsub", "ba", "mv", "mvs"]), "v": data(rng, fn)}
        if rng.random() < .1:
            first = {"k": rng.choice(["str", "strsub"]), "v": [rng.choice(CHARS) if rng.random() < .3 else rng.choice([65, 92, 43]) for _ in range(rng.randrange(4))]}
    else:
        first = {"k": rng.choice(["str", "str", "strsub"]), "v": [rng.choice(CHARS) for _ in range(rng.randrange(6))]}
    if rng.random() < .06:
        first = {"k": rng.choice(list(ODD))}
    odd = lambda: {"k": rng.choice(list(ODD))}
    args = [first, errors(rng)]
    for k in rest:
        if rng.random() < .15:
            args.append(odd())
        elif k == "F":
            args.append({"k": rng.choice(["true", "false", "zero", "int", "none", "empty"])})
        elif k == "O":
            args.append({"k": rng.choice(["minus", "zero", "one", "zero", "int", "last", "first", "big", "small", "true", "index", "index2"])})
        else:
            seen_ = first.get("v", [])
            if rng.random() < .15:
                args.append({"k": "none"})
            elif rng.random() < .4:
                args.append({"k": "map", "enc": not dec, "map": {"k": "str" if dec else "build", "table": U.cm_table(rng)}})
            else:
                keys = sorted(set(seen_) | (set() if dec else {63, 38, 35, 59, 48, 49}))
                args.append({"k": "map", "enc": not dec, "map": {"k": "map", "table": [[x, (U.cm_dec_item if dec else U.cm_enc_item)(rng)] for x in keys if rng.random() < .8]}})
    args = args[:rng.choice([1, 2, *[len(args)] * 4])]
    if rng.random() < .02:
        args = []
    elif rng.random() < .03:
        args += [odd() for _ in range(rng.randrange(1, 4))]
    return args


CODE = ["utf-8", "UTF-8", "Utf-8", "uowrap", "UOWRAP", "uowrap", "uo nope", "uo_nope\u20ac", "utf-8\0", "", "\ud800", "x" * 500]


def gen_case(rng):
    r = rng.random()
    c = {"mod": "unicodeobj"}
    if r < .1:
        c["fn"] = "wrap_" + rng.choice(["encode", "decode"])
        name = lambda l: None if rng.random() < .35 else {"k": rng.choice(["str", "strsub"]), "v": cps(rng.choice(l))} if rng.random() < .8 else {"k": rng.choice(list(ODD))}
        if rng.random() < (.8 if c["fn"] == "wrap_encode" else .1):
            c["ostr"] = [rng.choice(CHARS) for _ in range(rng.randrange(4))]
        else:
            c["obytes"] = data(rng, "utf_8_decode")
        raw = [name(CODE), name(["strict", "ignore", "replace", "uo_nonesuch", "a\0", "\udfff"])]
    elif r < .14:
        c["fn"] = "wrap_charmap_build"
        raw = [{"k": rng.choice(["str", "strsub"]), "v": U.cm_table(rng)} if rng.random() < .8 else {"k": rng.choice(list(ODD))}]
    else:
        fn, rest = rng.choice([*DECODERS.items(), *ENCODERS.items()])
        c["fn"] = "wrap_" + fn
        raw = gen_call(rng, fn, rest)
        c["dscript"] = [U.gen_dec_step(rng) for _ in range(rng.randrange(1, 5))]
        c["escript"] = [U.gen_enc_step(rng) for _ in range(rng.randrange(1, 5))]
        c["warn"] = rng.random() < .3
        v = raw[0].get("v", []) if raw else []
        if fn == "unicode_escape_decode" and all(x < 256 for x in v):
            c["names"] = U.name_table(bytes(v))
        elif fn in ENCODERS and raw and raw[0]["k"] != "b":
            c["names"] = U.char_names([x for x in v])
    c["raw"] = raw
    c["args"] = [d and seen(d) for d in raw]
    return c


def value(r):
    if isinstance(r, dict):
        return [[k, v] for k, v in r.items()]
    if not isinstance(r, tuple):
        return r.size()
    return [cps(r[0]) if type(r[0]) is str else list(r[0]), *r[1:]]




def search(name):
    if name == "uowrap":
        def coder(obj, *errors):
            return "errors " + errors[0] if errors else "alone", 0
        return coder, coder, None, None


def run_python(c):
    fn = c["fn"][5:]
    args = [d and build(d) for d in c["raw"]]
    if fn in ("encode", "decode"):
        obj = s_of(c["ostr"]) if "ostr" in c else bytes(c["obytes"])
        kw = {n: a for n, d, a in zip(("encoding", "errors"), c["raw"], args) if d is not None}
        codecs.register(search)
        try:
            r = getattr(_codecs, fn)(obj, **kw)
            return {"ok": {"str": cps(r)} if type(r) is str else {"bytes": list(r)}}
        except Exception as e:
            return {"exc": type(e).__name__, "msg": "|".join([str(e), *getattr(e, "__notes__", [])])}
        finally:
            codecs.unregister(search)
    if "dscript" in c:
        d, e = U.dec_handler(c["dscript"]), U.enc_handler(c["escript"])
        codecs.register_error("uo_cb", lambda x: d(x) if isinstance(x, UnicodeDecodeError) else e(x))
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c.get("warn") else "ignore")
        return common.py_result(lambda: value(getattr(_codecs, fn)(*args)))


if __name__ == "__main__":
    common.main(gen_case, run_python)
