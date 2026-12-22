"""Differential test: Lean models of C-level decoder entry points of Objects/unicodeobject.c
(lean/PyLean/UnicodeObj/Utf8Ex.lean, Utf8Count.lean, WideWrap.lean) vs. CPython.

Usage: python3 difftest/unicodeobj_cdecode_diff.py [--cases N] [--seed S]

PyUnicode_DecodeUTF16 / PyUnicode_DecodeUTF32 (fn wide_dec) are called through
_testlimitedcapi.unicode_decodeutf16/32(byteorder, data, errors), which return the byteorder
the decoder leaves and the str; the handler is a standard one by name or a scripted callback
(the scripts of difftest/unicodeobj_diff.py: raising, bad returns, any position, replacing
exc.object).

_Py_DecodeUTF8Ex is reached through _testinternalcapi.DecodeLocaleEx(b, 0, errors), which calls
_Py_DecodeLocaleEx, which uses it in UTF-8 mode: the script re-runs itself under -X utf8. The
helper takes a NUL-terminated `y` argument, so those inputs have no NUL byte.

utf8_count_codepoints has no Python-visible result of its own (it sizes the string
unicode_decode_utf8 fills): for UTF-8 input the count must be the length of the decoded str,
which is what the Python side reports, for random start addresses and lengths that cross the
8-byte words and the 255-word chunks.
"""

import os
import sys

if not sys.flags.utf8_mode:
    os.execv(sys.executable, [sys.executable, "-X", "utf8"] + sys.argv)

import codecs

import _testinternalcapi
import _testlimitedcapi

import common
import unicodeobj_diff as U

DEC = getattr(_testinternalcapi, "DecodeLocaleEx", None) or _testinternalcapi.decode_locale

# Every boundary of utf8_decode's branches and of Table 3-7.
EDGE = [0x01, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1,
        0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xF7, 0xF8, 0xFE, 0xFF]
CHARS = [0x41, 0x7F, 0x80, 0xFF, 0x7FF, 0x800, 0xFFF, 0x1000, 0xD7FF, 0xD800, 0xDBFF, 0xDC00,
         0xDFFF, 0xE000, 0xFFFD, 0xFFFF, 0x10000, 0x3FFFF, 0x40000, 0xFFFFF, 0x100000, 0x10FFFF]
ERRORS = ["strict", "surrogateescape", "surrogatepass", "ignore", "replace", "backslashreplace"]


def enc(c):
    return chr(c).encode("utf-8", "surrogatepass")


def overlong(rng):
    c = rng.choice([0x00, 0x2F, 0x41, 0x7F, 0x80, 0x7FF, 0xFFFF, 0x10FFFF + 1])
    n = rng.choice([2, 3, 4])
    if n == 2:
        return bytes([0xC0 | (c >> 6) & 0x1F, 0x80 | c & 0x3F])
    if n == 3:
        return bytes([0xE0 | (c >> 12) & 0x0F, 0x80 | (c >> 6) & 0x3F, 0x80 | c & 0x3F])
    return bytes([0xF0 | (c >> 18) & 0x07, 0x80 | (c >> 12) & 0x3F, 0x80 | (c >> 6) & 0x3F, 0x80 | c & 0x3F])


def piece(rng):
    k = rng.random()
    if k < 0.25:
        return bytes([rng.choice(EDGE)])
    if k < 0.45:
        return enc(rng.choice(CHARS))
    if k < 0.55:
        e = enc(rng.choice(CHARS))
        return e[:rng.randint(1, len(e))]  # truncated at every offset
    if k < 0.65:
        return overlong(rng)
    if k < 0.75:
        return bytes([0xED, rng.choice([0x80, 0x9F, 0xA0, 0xAF, 0xB0, 0xBF]), rng.choice([0x80, 0xBF, 0x41])])
    if k < 0.85:
        return b"a" * rng.choice([1, 7, 8, 9, 15, 16, 17, 31, 32, 33])
    return bytes([rng.randint(1, 255)])


def gen_ex(rng):
    b = b"".join(piece(rng) for _ in range(rng.randint(0, 6)))
    b = b.replace(b"\x00", b"\x01")
    return {"mod": "unicodeobj", "fn": "u8x_ex", "b": list(b), "errors": rng.choice(ERRORS)}


def gen_sp3(rng):
    """The surrogatepass three-byte branch (unicodeobject.c:5534-5543): every lead byte E0..EF with
    two continuation bytes (boundaries and random), alone or between other pieces."""
    x0 = rng.randint(0xE0, 0xEF)
    cont = [0x80, 0x81, 0x9F, 0xA0, 0xBF]
    x1 = rng.choice(cont) if rng.random() < 0.5 else rng.randint(0x80, 0xBF)
    x2 = rng.choice(cont) if rng.random() < 0.5 else rng.randint(0x80, 0xBF)
    b = bytes([x0, x1, x2])
    if rng.random() < 0.4:
        b = b"".join(piece(rng) for _ in range(rng.randint(0, 2))) + b + \
            b"".join(piece(rng) for _ in range(rng.randint(0, 2)))
    b = b.replace(b"\x00", b"\x01")
    return {"mod": "unicodeobj", "fn": "u8x_ex", "b": list(b), "errors": "surrogatepass"}


def gen_count(rng):
    parts = []
    n = rng.choice([0, 1, 3, 7, 8, 9, 20, 300, 2040, 2041, 2047, 2048, 4100])
    total = 0
    while total < n:
        if rng.random() < 0.5:
            s = "a" * rng.randint(1, 64)
        else:
            s = chr(rng.choice([c for c in CHARS if not 0xD800 <= c <= 0xDFFF]))
        e = s.encode()
        parts.append(e)
        total += len(e)
    b = b"".join(parts)
    return {"mod": "unicodeobj", "fn": "u8x_count", "b": list(b), "addr": rng.randint(0, 15)}


WIDE_UNITS16 = [b"\xff\xfe", b"\xfe\xff", b"A\x00", b"\x00A", b"\x00\xd8", b"\xd8\x00", b"\x00\xdc",
                b"\xdc\x00", b"\xff\xdb", b"\xff\xdf", b"\x3d\xd8\x00\xde", b"\xd8\x3d\xde\x00"]
WIDE_UNITS32 = [b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff", b"A\x00\x00\x00", b"\x00\x00\x00A",
                b"\x00\xd8\x00\x00", b"\x00\x00\xd8\x00", b"\xff\xff\x10\x00", b"\x00\x00\x11\x00",
                b"\x00\x00\x00\x80", b"\x00\x11\x00\x00", b"\xff\xff\x10\x00"[::-1]]


def gen_wide(rng):
    w = rng.choice([16, 32])
    units = WIDE_UNITS16 if w == 16 else WIDE_UNITS32
    b = b"".join(rng.choice(units) for _ in range(rng.randint(0, 4)))
    if rng.random() < 0.4:
        b = b[:rng.randint(0, len(b))]  # odd lengths and truncation at every offset
    if rng.random() < 0.2:
        b += bytes(rng.randint(0, 255) for _ in range(rng.randint(1, 3)))
    c = {"mod": "unicodeobj", "fn": "wide_dec", "w": w, "b": list(b),
         "bo": rng.choice([-1, 0, 0, 1, 2, -7])}
    r = rng.random()
    if r < 0.6:
        c["handler"] = rng.choice(["strict", "ignore", "replace", "surrogatepass", "surrogateescape",
                                   "backslashreplace"])
    elif r < 0.97:
        c["script"] = [U.gen_dec_step(rng) for _ in range(rng.randint(1, 5))]
    else:
        c["missing"] = True
    return c


def gen_cm_none(rng):
    """codecs.charmap_decode/encode with mapping None: the NULL branches (Latin-1)."""
    if rng.random() < 0.5:
        b = [rng.choice([0, 0x41, 0x7f, 0x80, 0xa0, 0xff, rng.randint(0, 255)]) for _ in range(rng.randint(0, 6))]
        return {"mod": "unicodeobj", "fn": "cnone_dec", "b": b,
                "errors": rng.choice(["strict", "ignore", "replace", "surrogateescape"])}
    s = [rng.choice([0x41, 0x7f, 0x80, 0xe9, 0xff, 0x100, 0x20ac, 0xd800, 0xdc80, 0xdcff, 0x1f600])
         for _ in range(rng.randint(0, 6))]
    c = {"mod": "unicodeobj", "fn": "cnone_enc", "s": s}
    r = rng.random()
    if r < 0.6:
        c["errors"] = rng.choice(["strict", "ignore", "replace", "surrogateescape", "surrogatepass",
                                  "backslashreplace", "xmlcharrefreplace"])
    elif r < 0.97:
        c["script"] = [U.gen_enc_step(rng) for _ in range(rng.randint(1, 5))]
    else:
        c["missing"] = True
    return c


def gen_case(rng):
    r = rng.random()
    return (gen_ex(rng) if r < 0.4 else gen_sp3(rng) if r < 0.5 else gen_count(rng) if r < 0.6 else gen_wide(rng) if r < 0.8
            else gen_cm_none(rng))


def run_python(case):
    b = bytes(case.get("b", []))
    if case["fn"] == "u8x_ex":
        return common.py_result(lambda: [ord(c) for c in DEC(b, 0, case["errors"])])
    if case["fn"] == "cnone_dec":
        return common.py_result(lambda: (lambda r: [[ord(c) for c in r[0]], r[1]])(
            codecs.charmap_decode(b, case["errors"], None)))
    if case["fn"] == "cnone_enc":
        if "errors" in case:
            errors = case["errors"]
        elif case.get("missing"):
            errors = "uo_nonesuch"
        else:
            codecs.register_error("uo_cb", U.enc_handler(case["script"]))
            errors = "uo_cb"
        return common.py_result(lambda: (lambda r: [list(r[0]), r[1]])(
            codecs.charmap_encode(U.s_of(case["s"]), errors, None)))
    if case["fn"] == "wide_dec":
        if "handler" in case:
            errors = case["handler"]
        elif case.get("missing"):
            errors = "uo_nonesuch"
        else:
            codecs.register_error("uo_cb", U.dec_handler(case["script"]))
            errors = "uo_cb"
        f = _testlimitedcapi.unicode_decodeutf16 if case["w"] == 16 else _testlimitedcapi.unicode_decodeutf32

        def go():
            bo, s = f(case["bo"], b, errors)
            return [bo, [ord(c) for c in s]]
        return common.py_result(go)
    return common.py_result(lambda: len(b.decode("utf-8")))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
