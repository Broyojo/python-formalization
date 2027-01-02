"""Differential test of Lib/encodings/uu_codec.py (lean/PyLean/TextLibs/Uuc/Model.lean), of the methods of rot_13.py (lean/PyLean/TextLibs/Chs/Coders.lean)
and of encodings.normalize_encoding (lean/PyLean/TextLibs/Uuc/Norm.lean).

    python3 difftest/textlibs_uucodec.py --cases 50000 --seed 1

The functions and methods of the real file run with real data: inputs of many kinds, encoded texts that are whole, cut off, or changed at a few places,
errors, file names and modes of every kind. getregentry() is in textlibs_charset_entries.py.
"""

import array

import binascii
import encodings
import encodings.rot_13 as R
import encodings.uu_codec as M
import enum
import pathlib
import warnings


import common


class Bytes(bytes):
    pass


class Str(str):
    pass


class Int(enum.IntEnum):
    A = 0o7644


class Eq:
    def __init__(self, r):
        self.r = r

    def __eq__(self, other):
        if isinstance(self.r, Exception):
            raise self.r
        return self.r


class NoBool:
    def __bool__(self):
        raise ValueError("no bool")


class Bad:
    def __buffer__(self, flags):
        raise BufferError("no buffer")


class Short:
    def __buffer__(self, flags):
        return memoryview(b"ab")


Long = type("Lö" * 60, (), {})
TOKENS = [b"begin 644 x\n", b"begin", b"beginx\r\n", b" begin 1 a\n", b"\n", b"end\n", b"end", b"end\r\n", b" \n", b"`\n", b"#86)C\n", b"#86)C", b"#86)CX\n", b"!80\n", b"!80  \n", b"%86)C9&4\n", b"%86)C9&4 X\n", b"$86)C9\n", b"M\n", b"abc\n", b"\xff\x00\n", b"\"86(\n", b"\"86(X\n", b"\x00\n", b"x"]


def data(rng, enc):
    if enc:
        n = rng.choice([0, 1, 2, 3, 4, 44, 45, 46, 89, 90, 91, 135, rng.randrange(200)])
        return bytes(rng.randrange(256) for _ in range(n)) if rng.random() < .8 else bytes([rng.choice([0, 32, 10, 255])]) * n
    if rng.random() < .35:
        return b"".join(rng.choices(TOKENS, k=rng.randrange(7)))
    b = bytearray(M.uu_encode(data(rng, True), filename=rng.choice(["x", "a\nend\n", ""]))[0])
    if rng.random() < .3:
        b = bytearray(b"".join(rng.choices(TOKENS[4:6] + TOKENS[3:4], k=rng.randrange(3)))) + b
    for _ in range(rng.choice([0, 0, 0, 1, 2, 3])):
        p = rng.randrange(len(b) + 1)
        r = rng.random()
        if r < .25:
            del b[p:]
        elif r < .5:
            b[p:p] = rng.choice([b"\n", b"X", b" ", b"\r", b"end\n", b"`"])
        elif r < .75:
            del b[p:p + 1]
        else:
            b[p:p + 1] = bytes([rng.choice([10, 13, 32, 96, 97, 77, rng.randrange(256)])])
    return bytes(b)


def released(b):
    m = memoryview(b)
    m.release()
    return m


OBJ = {"none": lambda: None, "int": lambda: 5, "str": lambda: "ab", "list": lambda: [1], "bad": Bad, "long": Long, "released": lambda: released(b"ab"), "gaps": lambda: memoryview(b"abcd")[::2], "short": Short,
       "true": lambda: Eq(True), "false": lambda: Eq(False), "one": lambda: Eq(1), "empty": lambda: Eq(""), "raise": lambda: Eq(KeyError("k")), "nobool": lambda: Eq(NoBool()), "bstrict": lambda: b"strict",
       "bytes": lambda: b"x", "bav": lambda: bytearray(b"x"), "path": lambda: pathlib.PurePosixPath("x"), "float": lambda: 1.5, "ienum": lambda: Int.A, "boolv": lambda: True}
DATA = {"b": bytes, "b2": bytes, "bsub": Bytes, "ba": bytearray, "mv": memoryview, "arr": lambda b: array.array("B", b), "arrH": lambda b: array.array("H", b + b"\0" * (len(b) % 2))}


def build(r):
    k = r["k"]
    return DATA[k](bytes(r["v"])) if k in DATA else OBJ[k]() if k in OBJ else r["v"] if k == "intv" else (Str if k == "strsub" else str)("".join(map(chr, r["v"])))


def exc(f):
    try:
        f()
    except Exception as e:
        return {"exc": type(e).__name__, "msg": common.py_result(lambda: (_ for _ in ()).throw(e))["msg"]}


def see_input(r):
    o = build(r)
    if o is None:
        return {"k": "none"}
    try:
        binascii.crc32(o)  # asks for the buffer as BytesIO does, and leaves the exception as it is
    except TypeError:
        return {"k": "other", "cls": type(o).__name__}
    except Exception:
        return {"k": "raises", **exc(lambda: binascii.crc32(o))}
    b = memoryview(o).tobytes()
    return {"k": "b", "v": list(b), **(exc(lambda: len(o)) or {"n": len(o)})}


def see_errors(r):
    o = build(r)
    if isinstance(o, str):
        return {"k": "text", "v": [*map(ord, o)]}
    x = exc(lambda: bool(o == "strict"))
    return {"k": "raises", **x} if x else {"k": "eq", "v": bool(o == "strict")}


def see_name(r):
    o = build(r)
    if isinstance(o, str):
        return {"k": "text", "v": [*map(ord, o)]}
    if not hasattr(o, "replace"):
        return {"k": "other", "cls": type(o).__name__}
    return {"k": "raises", **exc(lambda: o.replace("\n", "\\n"))}


def see_mode(r):
    o = build(r)
    return {"k": "int", "v": int(o)} if isinstance(o, int) else {"k": "other", "cls": type(o).__name__}


FNS = ["encode", "decode", "encode", "decode", "codecEncode", "codecDecode", "incEncode", "incDecode"]


ROT = {"rotEnc": R.Codec.encode, "rotDec": R.Codec.decode, "rotEncI": R.IncrementalEncoder.encode, "rotDecI": R.IncrementalDecoder.decode}


def norm_case(rng):
    k = rng.choice(["text"] * 5 + ["strsub", "b", "b", "bsub", "ba"])
    byte = k in DATA
    chars = [*b"aZ09.._-- \0\n~@[`{/:"] + ([] if rng.random() < .6 else [0x80, 0xff] if byte else [0xe9, 0x661, 0x20ac, 0x1f600, 0xd800, 0x130])
    raw = {"k": k, "v": [rng.choice(chars) for _ in range(rng.randrange(10))] if rng.random() < .8 else [*rng.choice([b"utf-8", b"ISO_8859--1", b"  latin 1 ", b"a.b-c", b"", b"---"])]} if rng.random() < .93 else {"k": rng.choice(["none", "int", "list", "long", "path", "float", "true"])}
    o = build(raw)
    return {"mod": "textlibs", "fn": "uuc.norm", "raw": raw, "raise": rng.random() < .3, "input": {"k": {"text": "text", "strsub": "text", "b": "bytes", "bsub": "bytes", "ba": "bytearray"}.get(raw["k"], "other"), "v": raw.get("v"), "cls": type(o).__name__}}


def run_norm(c):
    o = build(c["raw"])
    with warnings.catch_warnings(record=True) as l:
        warnings.simplefilter("always")
        if c["raise"]:
            warnings.simplefilter("error")
        r = common.py_result(lambda: [*map(ord, encodings.normalize_encoding(o))])
    said = [[str(w.message), w.category.__name__] for w in l]
    assert all(w.filename == __file__ for w in l)
    if c["raise"] and r.get("exc") == "DeprecationWarning":
        said = [[r["msg"], r["exc"]]]
    return {"ok": [said, r]}


def gen_case(rng):
    if rng.random() < .2:
        return norm_case(rng)
    if rng.random() < .2:
        raw = {"k": rng.choice(["text", "text", "strsub"]), "v": [rng.choice([*range(64, 92), *range(96, 124), rng.randrange(256), rng.randrange(0x110000)]) for _ in range(rng.randrange(9))]} if rng.random() < .85 else {"k": rng.choice(["none", "int", "bytes", "bav", "list", "long", "path", "float", "true"])}
        o, op = build(raw), rng.choice(list(ROT))
        return {"mod": "textlibs", "fn": "uuc.rotCode" if op[-1] != "I" else "uuc.rotStep", "op": op, "raw": raw, "more": rng.choice([[], [None], ["ignore"], [5]]), "input": {"k": "text", "v": raw["v"]} if isinstance(o, str) else {"k": "other", "cls": type(o).__name__}}
    fn = rng.choice(FNS)
    c = {"mod": "textlibs", "fn": "uuc." + fn, "cls": rng.choice(["K", "IncrementalEncoder", "é" * 60])}
    c["raw"] = {"k": rng.choice(list(DATA)), "v": list(data(rng, fn.lower().endswith("encode")))} if rng.random() < .93 else {"k": rng.choice(["none", "int", "str", "list", "bad", "long", "short", "gaps"])}
    text = lambda l: {"k": rng.choice(["text", "text", "strsub"]), "v": [*map(ord, rng.choice(l))]}
    c["rawe"] = (None if not fn.startswith("inc") or rng.random() < .1 else text(["strict"])) if rng.random() < .6 else text(["strict"] * 6 + ["ignore", "", "Strict", "strict\0"]) if rng.random() < .8 else {"k": rng.choice(["none", "int", "true", "false", "one", "empty", "raise", "nobool", "bstrict"])}
    c["errors"] = c["rawe"] and see_errors(c["rawe"])
    if fn == "encode":
        c["rawn"] = None if rng.random() < .3 else {"k": rng.choice(["text", "strsub"]), "v": [rng.choice([10, 13, 92, 32, 97, 110, 0]) if rng.random() < .97 else rng.choice([0xe9, 0x20ac, 0x1f600, 0xd800, 255]) for _ in range(rng.randrange(8))]} if rng.random() < .9 else {"k": rng.choice(["none", "int", "bytes", "bav", "path", "long", "list", "float"])}
        c["rawm"] = None if rng.random() < .3 else {"k": "intv", "v": rng.choice([0, 1, 7, 8, 0o644, 0o777, 512, 513, -1, -512, 10 ** 30, -(2 ** 70) + 5, rng.randrange(2000)])} if rng.random() < .9 else {"k": rng.choice(["none", "float", "str", "long", "ienum", "boolv", "list", "bytes"])}
        c["filename"], c["mode"] = c["rawn"] and see_name(c["rawn"]), c["rawm"] and see_mode(c["rawm"])
    if fn.startswith("inc"):
        c["final"] = rng.choice([None, True, False, "nobool"])
    c["input"] = see_input(c["raw"])
    return c


def run_python(c):
    fn = c["fn"][4:]
    if fn == "norm":
        return run_norm(c)
    if "op" in c:
        r = common.py_result(lambda: ROT[c["op"]](None, build(c["raw"]), *c["more"]))
        text = lambda t: [type(t) is str and ord(x) for x in t]
        return {"ok": [text(r["ok"][0]), r["ok"][1]] if fn == "rotCode" else text(r["ok"])} if "ok" in r else r
    i = build(c["raw"])
    k = {n: build(c[r]) for n, r in (("errors", "rawe"), ("filename", "rawn"), ("mode", "rawm")) if c.get(r) is not None}
    pair = lambda r: [list(r[0]), r[1]]
    if fn in ("encode", "decode"):
        return common.py_result(lambda: pair(getattr(M, "uu_" + fn)(i, **k)))
    if fn.startswith("codec"):
        return common.py_result(lambda: pair(getattr(M.Codec(), fn[5:].lower())(i, **k)))
    o = type(c["cls"], (M.IncrementalEncoder if fn == "incEncode" else M.IncrementalDecoder,), {})(k.get("errors"))
    if "errors" not in k:
        del o.errors
    before = {n: id(v) for n, v in vars(o).items()}
    r = common.py_result(lambda: list(getattr(o, fn[3:].lower())(i, *([] if c["final"] is None else [NoBool() if c["final"] == "nobool" else c["final"]]))))
    assert before == {n: id(v) for n, v in vars(o).items()}
    return r


if __name__ == "__main__":
    common.main(gen_case, run_python)
