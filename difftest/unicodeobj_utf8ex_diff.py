"""Differential test: Lean model of _Py_DecodeUTF8Ex and utf8_count_codepoints
(Objects/unicodeobject.c, lean/PyLean/UnicodeObj/Utf8Ex.lean, Utf8Count.lean) vs. CPython.

Usage: python3 difftest/unicodeobj_utf8ex_diff.py [--cases N] [--seed S]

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

import _testinternalcapi

import common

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


def gen_case(rng):
    return gen_ex(rng) if rng.random() < 0.85 else gen_count(rng)


def run_python(case):
    b = bytes(case["b"])
    if case["fn"] == "u8x_ex":
        return common.py_result(lambda: [ord(c) for c in DEC(b, 0, case["errors"])])
    return common.py_result(lambda: len(b.decode("utf-8")))


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
