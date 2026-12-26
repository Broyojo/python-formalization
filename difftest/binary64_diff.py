"""Differential test: exact binary64 model and float code vs. the running CPython.

Usage: python3 difftest/binary64_diff.py [--cases N] [--seed S]

Exits non-zero on any mismatch. See difftest/common.py.

A float travels as its 64-bit pattern (an int), and a NaN result as the string
"nan". Generation is edge-heavy: signed zeros, subnormal boundaries, powers of
two and their neighbours, values next to halfway cases, and random patterns.
"""

import array
import ctypes
import fractions
import math
import random
import struct
import sys
import unicodedata

import _testcapi

import common


DTS = ctypes.pythonapi.PyOS_double_to_string
DTS.restype = ctypes.c_void_p
DTS.argtypes = [ctypes.c_double, ctypes.c_char, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
MEM_FREE = ctypes.pythonapi.PyMem_Free
MEM_FREE.restype = None
MEM_FREE.argtypes = [ctypes.c_void_p]


def double_to_string(x, code, p, flags):
    """`PyOS_double_to_string`, the C API function: [text, *type]."""
    t = ctypes.c_int(-1)
    buf = DTS(x, bytes([code]), p, flags, ctypes.byref(t))
    s = ctypes.string_at(buf).decode("ascii")
    MEM_FREE(buf)
    return [s, t.value]


def to_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def of_bits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def enc(x):
    return "nan" if x != x else to_bits(x)


SIGN = 1 << 63
PLAIN = [
    0, 1, 2, 3, (1 << 52) - 1, 1 << 52, (1 << 52) + 1, (1 << 53) - 1, 1 << 53,
    0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001, 0x001fffffffffffff,
    0x0020000000000000, 0x3cb0000000000000, 0x3ca0000000000000, 0x3fe0000000000000,
    0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001, 0x3ff8000000000000,
    0x4000000000000000, 0x4008000000000000, 0x4330000000000000, 0x4330000000000001,
    0x4340000000000000, 0x4340000000000001, 0x7fe0000000000000, 0x7fefffffffffffff,
    0x7ff0000000000000, 0x7ff8000000000000, 0x7ff0000000000001,
]


def edge_bits(rng):
    k = rng.random()
    if k < 0.25:
        b = rng.choice(PLAIN)
    elif k < 0.4:  # a power of two and its neighbours
        b = (rng.randrange(0, 2047) << 52) + rng.choice([0, 1, 2, (1 << 52) - 1])
    elif k < 0.55:  # subnormals with few or many bits
        b = rng.getrandbits(rng.randrange(1, 53))
    elif k < 0.7:  # small integers and simple fractions
        b = to_bits(float(rng.randrange(-4096, 4096)) / rng.choice([1, 2, 3, 4, 8, 10, 16, 1024]))
    elif k < 0.85:  # near 1, so that sums and products land on halfway cases
        b = (rng.randrange(1000, 1046) << 52) | (rng.getrandbits(rng.randrange(1, 53)) << rng.randrange(0, 40)) & ((1 << 52) - 1)
    else:
        b = rng.getrandbits(64)
    if rng.random() < 0.5:
        b ^= SIGN
    return b


def edge_float(rng):
    return edge_bits(rng)


def halfway_pair(rng):
    """Two floats whose exact sum is a halfway case, or close to one."""
    e = rng.randrange(1, 2000)
    m = rng.getrandbits(52) | 1
    a = (e << 52) | m
    d = 53 + rng.choice([0, 0, 1, -1, 2])
    b = ((max(1, e - d)) << 52) | rng.choice([0, 1, (1 << 52) - 1])
    return a, b


def edge_int(rng):
    k = rng.randrange(1, 70)
    n = rng.choice([
        0, 1, 2, 3, 2 ** 53, 2 ** 53 + 1, 2 ** 53 + 2, 2 ** 53 + 3, 2 ** 54 + 2, 2 ** 54 + 6,
        2 ** 63, 2 ** 64, 2 ** 1024, 2 ** 1024 - 2 ** 970, 2 ** 1024 - 2 ** 970 - 1,
        2 ** 1024 - 2 ** 971, 2 ** 1024 - 2 ** 970 + 1,
        rng.getrandbits(k), rng.getrandbits(1100), (1 << k) + 1, (1 << k) - 1,
    ])
    return -n if rng.random() < 0.5 else n


UNARY = ["sqrt", "floor", "ceil", "trunc", "roundAway", "neg", "abs", "ulp", "frexp"]
BINARY = ["add", "sub", "mul", "div", "fmod", "copysign", "nextafter",
          "eq", "ne", "lt", "le", "gt", "ge"]


def gen_case(rng):
    k = rng.random()
    if k < 0.25:
        fn = rng.choice(UNARY)
        return {"mod": "binary64", "fn": fn, "x": edge_float(rng)}
    if k < 0.75:
        fn = rng.choice(BINARY)
        if fn in ("add", "sub") and rng.random() < 0.4:
            a, b = halfway_pair(rng)
            if rng.random() < 0.5:
                a, b = b, a
            return {"mod": "binary64", "fn": fn, "x": a, "y": b}
        x = edge_float(rng)
        y = x if rng.random() < 0.05 else edge_float(rng)
        return {"mod": "binary64", "fn": fn, "x": x, "y": y}
    if k < 0.85:
        return {"mod": "binary64", "fn": "fma", "x": edge_float(rng), "y": edge_float(rng),
                "z": edge_float(rng)}
    if k < 0.9:
        n = rng.choice([0, 1, -1, 2, -2, 52, 53, -52, -53, 1023, 1024, -1022, -1074, -1075,
                        2098, -2098, 2200, -2200, 2201, -2201, rng.randrange(-2300, 2300)])
        return {"mod": "binary64", "fn": "ldexp", "x": edge_float(rng), "n": n}
    if k < 0.95:
        return {"mod": "binary64", "fn": "ofInt", "n": edge_int(rng)}
    return {"mod": "binary64", "fn": "ratio", "n": edge_int(rng),
            "d": abs(edge_int(rng)) or 1}


def run_python(c):
    fn = c["fn"]
    x = of_bits(c["x"]) if "x" in c else None
    y = of_bits(c["y"]) if "y" in c else None
    if fn == "add":
        return {"ok": enc(x + y)}
    if fn == "sub":
        return {"ok": enc(x - y)}
    if fn == "mul":
        return {"ok": enc(x * y)}
    if fn == "div":
        return {"ok": enc(c_div(x, y))}
    if fn == "fma":
        return {"ok": enc(fma(x, y, of_bits(c["z"])))}
    if fn == "sqrt":
        return {"ok": enc(c_sqrt(x))}
    if fn == "fmod":
        return {"ok": enc(c_fmod(x, y))}
    if fn == "eq":
        return {"ok": x == y}
    if fn == "ne":
        return {"ok": x != y}
    if fn == "lt":
        return {"ok": x < y}
    if fn == "le":
        return {"ok": x <= y}
    if fn == "gt":
        return {"ok": x > y}
    if fn == "ge":
        return {"ok": x >= y}
    if fn == "floor":
        return {"ok": enc(c_floor(x))}
    if fn == "ceil":
        return {"ok": enc(c_ceil(x))}
    if fn == "trunc":
        return {"ok": enc(c_trunc(x))}
    if fn == "roundAway":
        return {"ok": enc(c_round(x))}
    if fn == "neg":
        return {"ok": enc(-x)}
    if fn == "abs":
        return {"ok": enc(abs(x))}
    if fn == "copysign":
        return {"ok": enc(math.copysign(x, y))}
    if fn == "nextafter":
        return {"ok": enc(math.nextafter(x, y))}
    if fn == "ulp":
        return {"ok": enc(math.ulp(x))}
    if fn == "frexp":
        m, e = math.frexp(x)
        return {"ok": [enc(m), e]}
    if fn == "ldexp":
        try:
            return {"ok": enc(math.ldexp(x, c["n"]))}
        except OverflowError:  # math.ldexp raises where C ldexp returns an infinity
            return {"ok": enc(math.copysign(math.inf, x))}
    if fn == "ofInt":
        try:
            return {"ok": enc(float(c["n"]))}
        except OverflowError:  # the model has no overflow check at this layer
            return {"ok": enc(math.inf if c["n"] > 0 else -math.inf)}
    if fn == "ratio":
        return {"ok": enc(ratio_float(c["n"], c["d"]))}
    raise ValueError(fn)


def c_div(x, y):
    """x / y with IEEE semantics; Python raises on y == 0."""
    if y == 0.0:
        if x != x or x == 0.0:
            return math.nan
        s = math.copysign(1.0, x) * math.copysign(1.0, y)
        return math.copysign(math.inf, s)
    return x / y


def fma(x, y, z):
    try:
        return math.fma(x, y, z)
    except ValueError:  # invalid operation: NaN in C
        return math.nan
    except OverflowError:  # a finite overflow: the signed infinity in C
        return exact_inf(fractions.Fraction(x) * fractions.Fraction(y) + fractions.Fraction(z))


def exact_inf(q):
    return math.inf if q > 0 else -math.inf


def c_sqrt(x):
    if x != x:
        return math.nan
    if x < 0:
        return math.nan
    return math.sqrt(x)


def c_fmod(x, y):
    if x != x or y != y or math.isinf(x) or y == 0.0:
        return math.nan
    return math.fmod(x, y)


def c_floor(x):
    if x != x or math.isinf(x) or x == 0.0:
        return x
    r = float(math.floor(x))
    return math.copysign(r, x)


def c_ceil(x):
    if x != x or math.isinf(x) or x == 0.0:
        return x
    r = float(math.ceil(x))
    return math.copysign(r, x)


def c_trunc(x):
    if x != x or math.isinf(x) or x == 0.0:
        return x
    return math.copysign(float(math.trunc(x)), x)


def c_round(x):
    """C round(): halfway cases away from zero, sign kept on a zero result."""
    if x != x or math.isinf(x) or x == 0.0:
        return x
    q = abs(fractions.Fraction(x)) + fractions.Fraction(1, 2)
    return math.copysign(float(math.floor(q)), x)


def ratio_float(n, d):
    try:
        return n / d
    except OverflowError:
        return math.inf if n > 0 else -math.inf


# ---------------------------------------------------------------------------
# float object layer
# ---------------------------------------------------------------------------

sys.set_int_max_str_digits(0)


def enc_obj(rng, ints=True):
    k = rng.random()
    if not ints or k < 0.6:
        return {"f": edge_float(rng)}
    if k < 0.97:
        return {"i": edge_int(rng)}
    return {"o": "str"}


class FloatSub(float):
    pass


def make_class(o):
    """A class named as the case says, with the `__float__` and `__index__` it states."""
    ns = {"__module__": "m"}
    if "ff" in o:
        result = py_obj(o["ff"])
        ns["__float__"] = lambda self: result
    if "ix" in o:
        ns["__index__"] = lambda self: o["ix"]
    return type(o["o"], (), ns)()


def py_obj(o):
    if "f" in o:
        return FloatSub(of_bits(o["f"])) if "sub" in o else of_bits(o["f"])
    if "i" in o:
        return o["i"]
    if "fq" in o:
        return make_class(o)
    return "text"


def type_name(rng, default):
    """A class name: usually `default`, else one around the 50- and 200-byte cuts of `%.50s` and
    `%.200s` of tp_name, in ASCII or with 2-, 3- or 4-byte UTF-8 characters, some straddling."""
    if rng.random() < 0.7:
        return default
    c = rng.choice(["A", "\xe9", "\u20ac", "\U0001d538", "\u0436"])
    n = rng.choice([1, 12, 13, 16, 24, 25, 26, 49, 50, 51, 66, 67, 99, 100, 101, 199, 200, 201])
    return rng.choice(["", "x", "ab", "abc", "A" * 49, "A" * 48, "A" * 199, "A" * 198]) + c * n + rng.choice(["", "B", "\xe9"])


def enc_asdouble_obj(rng):
    """An argument of PyFloat_AsDouble: each of its branches, floatobject.c:247-303."""
    k = rng.randrange(7)
    if k == 0:
        return {"f": edge_float(rng), "sub": "FloatSub"}
    nm = type_name(rng, "C")
    obj = {"o": nm, "fq": "m." + nm}
    if k == 1:  # no __float__ and no __index__
        return obj
    if k == 2:
        return {**obj, "ix": edge_int(rng)}
    if k == 3:
        return {**obj, "ff": {"f": edge_float(rng)}}
    if k == 4:  # a strict subclass of float: deprecated, still used
        return {**obj, "ff": {"f": edge_float(rng), "sub": "FloatSub"}}
    if k == 5:
        return {**obj, "ff": {"i": edge_int(rng)}}
    return {**obj, "ff": {"o": "R", "fq": "m.R"}}


def enc_any(r):
    if r is NotImplemented:
        return "NotImplemented"
    if isinstance(r, float):
        return enc(r)
    if isinstance(r, tuple):
        return [enc_any(i) for i in r]
    if isinstance(r, complex):
        return "complex"
    return r


BIN_NAMES = {"f_add": "add", "f_sub": "sub", "f_mul": "mul", "f_div": "truediv", "f_rem": "mod",
             "f_floordiv": "floordiv", "f_divmod": "divmod", "f_pow": "pow"}


def bin_call(fn, v, w):
    name = BIN_NAMES[fn]
    if isinstance(v, float):
        return getattr(float, f"__{name}__")(v, w)
    if isinstance(w, float):
        return getattr(float, f"__r{name}__")(w, v)
    return NotImplemented


HEXCH = "0123456789abcdefABCDEF"
SPACE = [" ", "\t", "\n", "\r", "\x0b", "\x0c", ""]


def hex_string(rng):
    k = rng.random()
    if k < 0.3:
        s = of_bits(edge_bits(rng)).hex()
    elif k < 0.5:
        # around the rounding boundary: more digits than a double holds
        n = rng.randrange(1, 20)
        s = "0x" + "".join(rng.choice(["0", "8", "f", "1", rng.choice(HEXCH)]) for _ in range(n))
        s += "." + "".join(rng.choice(["0", "8", "f", "1", rng.choice(HEXCH)])
                           for _ in range(rng.randrange(0, 20)))
        s += "p" + str(rng.choice([0, 1, -1, 1023, 1024, -1022, -1074, -1075, -1076, 2000, -2000,
                                   971, 970, 972, rng.randrange(-1200, 1200)]))
    elif k < 0.75:
        mant = rng.choice(["1", "1.8", "1.fffffffffffff8", "1.fffffffffffff7", "1.fffffffffffff80001",
                           "0.8", "0.0", "0", ".8", "8.", "10000000000000080", "1000000000000008",
                           "1.00000000000008", "1.00000000000018", "1.000000000000080000001",
                           "0.00000000000000000000001", "ffffffffffffffff", "f" * 40, "1" * 30,
                           "00000000000000000000000000000001", "1." + "0" * 60 + "1"])
        s = rng.choice(["", "0x", "0X"]) + mant
        s += rng.choice(["", "p", "P"]) + rng.choice(["0", "+1", "-1", "1023", "1024", "-1022", "-1074",
                                                     "-1075", "-1076", "-1073", "+2000", "-2000",
                                                     "99999999999999999999", "-99999999999999999999",
                                                     "9223372036854775807", "-9223372036854775808",
                                                     "4611686018427387904", "-4611686018427387905",
                                                     "4611686018427387903", "-4611686018427387904"])
    else:
        s = rng.choice(["inf", "-inf", "+INF", "infinity", "Infinity", "-iNfInItY", "nan", "-nan",
                        "+NaN", "NAN", "in", "na", "infin", "", " ", "-", "+", "0x", "0x.", ".",
                        "p1", "0xp1", "1p", "1p+", "1p-", "1e5", "0x1p", "x1", "1.2.3", "--1", "+-1",
                        "1_0", "1 2", "0xg", "1\x00", "\x001", "1\x00 ", "١", "\xa01", "1\xa0"])
    if rng.random() < 0.3:
        s = ("-" if rng.random() < 0.5 else "+") + s
    if rng.random() < 0.3:
        s = rng.choice(SPACE) + s + rng.choice(SPACE)
    if rng.random() < 0.08:
        i = rng.randrange(0, len(s) + 1)
        s = s[:i] + rng.choice(["x", "p", ".", "_", "0", "-", "\x00", " ", "é"]) + s[i:]
    return s


def decimal_string(rng):
    k = rng.random()
    if k < 0.2:
        return repr(of_bits(edge_bits(rng)))
    if k < 0.45:
        # an exact halfway point between two doubles, or just off it
        x = abs(of_bits(edge_bits(rng) & 0x7fffffffffffffff))
        if x != x or math.isinf(x) or x == sys.float_info.max:
            x = 1.0
        q = (fractions.Fraction(x) + fractions.Fraction(math.nextafter(x, math.inf))) / 2
        e = 0
        d = q.denominator
        while d > 1:
            d >>= 1
            e += 1
        n = q.numerator * 5 ** e
        s = str(n)
        p = rng.random()
        if p < 0.4:
            s = s + "0" * rng.randrange(0, 5)
            e += len(s) - len(str(n))
        elif p < 0.6:
            s = s + "0" * rng.randrange(1, 30) + "1"
            e += len(s) - len(str(n))
        elif p < 0.8:
            s = str(n - 1) + "9" * rng.randrange(1, 30)
            e += len(s) - len(str(n))
        cut = rng.randrange(0, len(s) + 1)
        if rng.random() < 0.5:
            return f"{s[:cut] or '0'}.{s[cut:]}e{-e + len(s) - cut}"
        return f"{s}e{-e}"
    if k < 0.7:
        nd = rng.choice([1, 2, 8, 9, 10, 15, 16, 17, 18, 19, 22, 39, 40, 41, 42, 60, 100, 800])
        digs = "".join(rng.choice("0123456789") for _ in range(nd))
        e = rng.choice([0, 1, -1, 22, 23, 37, -22, -23, 308, 309, -308, -323, -324, -325, -340, 300,
                        -300, -256, -240, 400, -400, rng.randrange(-350, 350)])
        cut = rng.randrange(0, nd + 1)
        return digs[:cut] + rng.choice([".", ""]) + digs[cut:] + rng.choice(["e", "E"]) + str(e)
    if k < 0.85:
        return rng.choice(["1e23", "9007199254740993", "8.41e21", "2.2250738585072012e-308",
                           "2.2250738585072011e-308", "1.7976931348623157e308",
                           "1.7976931348623158e308", "1.7976931348623159e308", "4.9e-324",
                           "2.4703282292062328e-324", "2.4703282292062327e-324", "1e400",
                           "-1e400", "1e-400", "-1e-400", "0e400", "0.0e-400", "00000.000", ".0",
                           "0.", ".", "e5", "1e", "1e+", "1e-", "1.e5", ".5e5", "+.5", "-.5e-5",
                           "1e99999999999999", "1e-99999999999999", "0e99999999999999",
                           "1e1100000000", "1e1100000001", "1e4294967296", "1e4294967297",
                           "1e-4294967297", "1e0000000000000000000000000000001"])
    return rng.choice(["inf", "-inf", "+INF", "infinity", "Infinity", "nan", "-nan", "+NaN", "in",
                       "infinit", "infinityx", "nanx", "1_000", "1__0", "_1", "1_", "1_.5", "1._5",
                       "1.5_5", "1e1_0", "1_e5", "1e_5", "١٢٣", "1٢", "１２", "\U00011de1", "1\U00011de9", "\xa01\xa0", " 1",
                       "1\x00", "\x001", "1\x00_", "é", "1é", "  1  ", "\t1\n", " ", "", "\x0b1",
                       "1 2", "0x10", "١_٢", "1_٢", "\x1f1", "\x851", "1\x7f", "١\x7f"])


ND_ZEROS = [z for z in range(128, 0x110000) if unicodedata.decimal(chr(z), None) == 0]
UNI_SPACE = [chr(c) for c in range(128, 0x3001) if chr(c).isspace()]


def unicode_text(rng, s):
    """`s` with some digits from other scripts, Unicode spaces around it, and sometimes an
    underscore, a NUL, a DEL or a character without an ASCII equivalent put in."""
    s = "".join(chr(rng.choice(ND_ZEROS) + int(ch)) if "0" <= ch <= "9" and rng.random() < 0.4 else ch
                for ch in s)
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        i = rng.randrange(0, len(s) + 1)
        s = s[:i] + rng.choice(["_", "_", "_", "\x00", "\x7f", "?", "é", "\u2460", "\ud800", " ",
                                rng.choice(UNI_SPACE)]) + s[i:]
    pad = SPACE + UNI_SPACE
    return rng.choice(["", rng.choice(pad)]) + s + rng.choice(["", rng.choice(pad)])


def run_float(c):
    fn = c["fn"]
    if fn == "f_pow" and c.get("z"):
        v, w = py_obj(c["v"]), py_obj(c["w"])
        if isinstance(v, float):
            return common.py_result(lambda: enc_any(float.__pow__(v, w, 5)))
        return common.py_result(lambda: enc_any(float.__rpow__(w, v, 5)))
    if fn in BIN_NAMES:
        v, w = py_obj(c["v"]), py_obj(c["w"])
        r = common.py_result(lambda: enc_any(bin_call(fn, v, w)))
        if r.get("msg") == "complex exponentiation":  # complex_pow took over
            return {"ok": "complex"}
        return r
    x = of_bits(c["x"]) if "x" in c else None
    if fn == "f_cmp":
        w = py_obj(c["w"])
        return {"ok": enc_any(getattr(float, f"__{c['op']}__")(x, w))}
    if fn == "f_hash":
        return {"ok": None if x != x else hash(x)}
    if fn == "f_is_integer":
        return {"ok": x.is_integer()}
    if fn == "f_trunc":
        return common.py_result(lambda: math.trunc(x))
    if fn == "f_floor":
        return common.py_result(lambda: math.floor(x))
    if fn == "f_ceil":
        return common.py_result(lambda: math.ceil(x))
    if fn == "f_round0":
        return common.py_result(lambda: round(x))
    if fn == "f_round":
        return common.py_result(lambda: enc(round(x, c["n"])))
    if fn == "f_hex":
        return {"ok": x.hex()}
    if fn == "f_fromhex":
        s = bytes(c["b"]).decode("utf-8")
        return common.py_result(lambda: enc(float.fromhex(s)))
    if fn == "f_ratio":
        return common.py_result(lambda: list(x.as_integer_ratio()))
    if fn in ("pack2", "pack4", "pack8"):
        code = {"pack2": "e", "pack4": "f", "pack8": "d"}[fn]
        e = "<" if c["le"] else ">"
        r = common.py_result(lambda: list(struct.pack(e + code, x)))
        # The C API is the function modelled; struct must not differ from it.
        size = int(fn[-1])
        capi = common.py_result(lambda: list(_testcapi.float_pack(size, x, 0 if not c["le"] else 1)))
        return r if r == capi else {"ok": ["struct and PyFloat_Pack differ", r, capi]}
    if fn in ("unpack2", "unpack4", "unpack8"):
        # Since 3.15 a little-endian struct goes to nu_float and nu_double for its own
        # byte order and never reaches PyFloat_Unpack4/8 (see st_unpack below), so
        # these call the C API that the model mirrors.
        return {"ok": to_bits(_testcapi.float_unpack(bytes(c["b"]), 1 if c["le"] else 0))}
    if fn == "st_unpack":
        return {"ok": to_bits(struct.unpack(c["fmt"], bytes(c["b"]))[0])}
    if fn == "repr":
        return {"ok": repr(x)}
    if fn == "dts_c":
        return common.py_result(lambda: double_to_string(x, c["code"], c["p"], c["flags"]))
    if fn == "fmt_big":
        # Only past the guard: below it the answer is a 2 GiB string.
        spec = f".{c['p']}{chr(c['code'])}"
        if c["via"] == "format":
            return common.py_result(lambda: format(x, spec))
        return common.py_result(lambda: ("%" + spec) % x)
    if fn == "fmt":
        code = chr(c["code"])
        if c["z"]:
            return {"ok": format(x, f"z.{c['p']}{code}")}
        if c["dot0"]:
            return {"ok": format(x, f".{c['p']}")}
        return {"ok": ("%" + ("+" if c["sign"] else "") + ("#" if c["alt"] else "")
                       + f".{c['p']}{code}") % x}
    if fn == "parse":
        a = "".join(map(chr, c["cps"])) if "cps" in c else bytes(c["bytes"])
        return common.py_result(lambda: enc(float(a)))
    if fn == "getformat":
        return common.py_result(lambda: float.__getformat__(c["t"]))
    if fn == "asdouble":
        o = py_obj(c["v"])
        return common.py_result(lambda: enc(math.nextafter(o, o)))
    if fn == "info":
        i = sys.float_info
        return {"ok": [to_bits(i.max), i.max_exp, i.max_10_exp, to_bits(i.min), i.min_exp,
                       i.min_10_exp, i.dig, i.mant_dig, to_bits(i.epsilon), i.radix, i.rounds]}
    raise ValueError(fn)


FLOAT_BIN = list(BIN_NAMES)


def int_for_compare(rng, x):
    """Ints close to the float x, so that the 48-bit and 1024-bit branches get hit."""
    v = of_bits(x)
    if v != v or math.isinf(v):
        return edge_int(rng)
    t = int(v)
    k = rng.random()
    if k < 0.4:
        return t + rng.choice([0, 0, 1, -1, 2, -2])
    if k < 0.6:
        return t * 2 + rng.choice([0, 1])
    if k < 0.8:
        return (1 if v >= 0 else -1) * (2 ** rng.choice([47, 48, 49, 52, 53, 54, 1023, 1024, 1025])
                                        + rng.choice([0, 1, -1]))
    return edge_int(rng)


def dts_case(rng, m):
    """One call of `PyOS_double_to_string` with any code, precision and `int` of flags."""
    limit = 2147483647 - 1024
    code = rng.choice(b"eEfFgGr" * 6 + b"xR%n\0\xff")
    flags = rng.randrange(16) if rng.random() < 0.9 else rng.choice([-1, 16, -16, 1 << 30, -(1 << 31), 0x7fffffff])
    if rng.random() < 0.6:
        x = edge_float(rng)
    else:   # a few digits around the thresholds of 'g' and 'r'
        x = to_bits(rng.choice([1, -1]) * float(f"{rng.randrange(1, 10 ** rng.randrange(1, 6))}e{rng.randrange(-12, 20)}"))
    p = rng.choice([0, 0, 1, 2, 3, 6, 16, 17, 18, 40, 330, 1100, rng.randrange(0, 25), -1, -2, -3,
                    -rng.randrange(1, 330), limit + 1, -limit - 1, 2147483647, -(1 << 31)])
    if code == 114 and rng.random() < 0.9:
        p = 0
    if code in b"eEgG" and rng.random() < 0.02:
        p = -limit
    v = abs(of_bits(x))
    if code in b"gG" and flags & 4 and -limit <= p < 0 and 1e-6 < v < 1:
        p = -p if p > -limit else 1     # not defined in C: binary64-format-negative-precision-assert
    return {**m, "fn": "dts_c", "x": x, "code": code, "p": p, "flags": flags}


def gen_float_case(rng):
    k = rng.random()
    m = {"mod": "binary64"}
    if k < 0.2:
        fn = rng.choice(FLOAT_BIN)
        v, w = enc_obj(rng), enc_obj(rng)
        if "f" not in v and "f" not in w:
            v = {"f": edge_float(rng)}
        if fn == "f_pow" and rng.random() < 0.05:
            return {**m, "fn": fn, "v": v, "w": w, "z": True}
        return {**m, "fn": fn, "v": v, "w": w}
    if k < 0.3:
        x = edge_float(rng)
        return {**m, "fn": "f_cmp", "x": x, "w": {"i": int_for_compare(rng, x)} if rng.random() < .8
                else enc_obj(rng), "op": rng.choice(["lt", "le", "eq", "ne", "gt", "ge"])}
    if k < 0.38:
        return {**m, "fn": rng.choice(["f_hash", "f_is_integer", "f_trunc", "f_floor", "f_ceil",
                                       "f_round0", "f_hex", "f_ratio", "repr"]), "x": edge_float(rng)}
    if k < 0.46:
        x = edge_float(rng)
        n = rng.choice([0, 1, 2, -1, 5, 15, 16, 17, 22, 300, 308, 323, 324, -308, -309, -300,
                        2 ** 63, -2 ** 63, 2 ** 70, -2 ** 70, rng.randrange(-330, 330)])
        return {**m, "fn": "f_round", "x": x, "n": n}
    if k < 0.56:
        return {**m, "fn": "f_fromhex", "b": list(hex_string(rng).encode("utf-8"))}
    if k < 0.62:
        fn = rng.choice(["pack2", "pack4", "pack8"])
        x = edge_float(rng)
        if rng.random() < 0.5:
            # values at the edge of the narrower formats
            p = 11 if fn == "pack2" else 24
            e = rng.choice([-25, -24, -15, -14, 15, 16] if fn == "pack2" else
                           [-150, -149, -127, -126, 127, 128])
            v = (1 << p) + rng.choice([0, 1, 2, -1, -2, 3, (1 << p) - 1, rng.randrange(0, 1 << p)])
            x = to_bits(math.ldexp(v, e - p) + rng.choice([0.0, 2.0 ** (e - 40), -2.0 ** (e - 40)]))
        return {**m, "fn": fn, "x": x, "le": rng.random() < .5}
    if k < 0.66:
        n = rng.choice([2, 4, 8])
        b = [rng.getrandbits(8) for _ in range(n)]
        if rng.random() < 0.4:  # force an all-ones exponent for NaNs and infinities
            b[0] |= {2: 0x7c, 4: 0x7f, 8: 0x7f}[n]
            if n > 2:
                b[1] |= {4: 0x80, 8: 0xf0}[n]
        le = rng.random() < .5
        if le:
            b.reverse()
        if n > 2 and rng.random() < 0.4:
            order = rng.choice("<=@>!") if le else rng.choice(">!")
            return {**m, "fn": "st_unpack", "b": b, "fmt": order + {4: "f", 8: "d"}[n]}
        return {**m, "fn": f"unpack{n}", "b": b, "le": le}
    if k < 0.67:
        limit = 2147483647 - 1024
        return {**m, "fn": "fmt_big", "x": edge_float(rng), "code": rng.choice([101, 69, 102, 70, 103, 71]),
                "p": rng.choice([limit + 1, limit + 2, 2147483646, 2147483647]),
                "via": rng.choice(["format", "percent"])}
    if k < 0.72:
        return dts_case(rng, m)
    if k < 0.8:
        code = rng.choice([101, 69, 102, 70, 103, 71])
        p = rng.choice([0, 1, 2, 3, 5, 6, 12, 14, 15, 16, 17, 18, 20, 30, 100, 350, 1100,
                        rng.randrange(0, 40)])
        q = rng.random()
        if rng.random() < 0.5:
            x = edge_float(rng)
        else:
            x = to_bits(rng.choice([1, -1]) * round(rng.random() * 10 ** rng.randrange(-5, 25),
                                                    rng.randrange(0, 5)))
        flags = {"sign": False, "dot0": False, "alt": False, "z": False}
        if q < 0.15:
            flags["alt"] = True
        elif q < 0.3:
            flags["sign"] = True
        elif q < 0.4:
            flags["z"] = True
            code = 102
        elif q < 0.5:
            flags["dot0"] = True
            code = 103
            p = max(p, 1)
        return {**m, "fn": "fmt", "x": x, "code": code, "p": p, **flags}
    if k < 0.97:
        s = decimal_string(rng)
        q = rng.random()
        if q < 0.1:
            s = rng.choice(["-", "+"]) + s
        elif q < 0.2:
            s = rng.choice(SPACE) + s + rng.choice(SPACE)
        elif q < 0.25:
            i = rng.randrange(0, len(s) + 1)
            s = s[:i] + rng.choice(["x", ".", "_", "0", "-", "e", "\x00", " ", "é"]) + s[i:]
        if rng.random() < 0.3:
            s = unicode_text(rng, s)
            return {**m, "fn": "parse", "cps": [ord(ch) for ch in s]}
        if rng.random() < 0.1:
            return {**m, "fn": "parse", "bytes": list(s.encode("utf-8"))}
        return {**m, "fn": "parse", "cps": [ord(ch) for ch in s]}
    if k < 0.98:
        return {**m, "fn": "getformat", "t": rng.choice(["double", "float", "x", ""])}
    if k < 0.99:
        return {**m, "fn": "info"}
    if rng.random() < 0.7:
        return {**m, "fn": "asdouble", "v": enc_asdouble_obj(rng)}
    return {**m, "fn": "asdouble", "v": enc_obj(rng)}


# ---------------------------------------------------------------------------
# complex
# ---------------------------------------------------------------------------

PART = [0, SIGN, 1, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000, 0xfff0000000000000,
        0x7ff8000000000000, 0x7fefffffffffffff, 0x4000000000000000, 0x3fe0000000000000]


def part(rng):
    return rng.choice(PART) if rng.random() < 0.5 else edge_float(rng)


def c_operand(rng, real=True):
    k = rng.random()
    if not real or k < 0.7:
        return {"c": [part(rng), part(rng)]}
    if k < 0.9:
        return {"f": part(rng)}
    return {"i": rng.choice([0, 1, -1, 2, 3, 10, 2 ** 53 + 1, -2 ** 70, 10 ** 400])}


def py_c(o):
    if "c" in o:
        return complex(of_bits(o["c"][0]), of_bits(o["c"][1]))
    return py_obj(o)


def enc_c(z):
    return [enc(z.real), enc(z.imag)]


NICE_PARTS = ["0", "1", "-1", "1.5", "-2.5e3", "1e400", "-1e400", "inf", "-inf", "nan", "-nan", "infinity",
              ".5", "5.", "1_0", "1e5", "0.0", "-0.0"]


def complex_string(rng):
    k = rng.random()
    a, b = rng.choice(NICE_PARTS), rng.choice(NICE_PARTS)
    sign = rng.choice(["+", "-"])
    s = rng.choice([a, a + "j", a + sign + b.lstrip("+-") + "j", a + sign + "j", sign + "j", "j", "J",
                    a + "J", "", " ", "(", ")", "()", "(" + a + ")", "(" + a + sign + "j", a + "+", a + "j" + b,
                    "1+2", "1+2i", "++1", "1 + 2j", "1\x00", "1_+2j", "١+٢j", "\xa01j\xa0", "1j\x00"])
    if k < 0.3:
        s = rng.choice(SPACE) + s + rng.choice(SPACE)
    elif k < 0.5:
        s = rng.choice(SPACE) + "(" + rng.choice(SPACE) + s + rng.choice(SPACE) + ")" + rng.choice(SPACE)
    return s


# Parts that reach the Annex G recoveries of _Py_c_prod and _Py_c_quot (complexobject.c:94-145,
# :224-243, :294-301): infinities, NaNs of both signs, signed zeros, and values whose products
# or sums overflow.
ANNEX = [0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000, 0, SIGN,
         0x3ff0000000000000, 0xbff0000000000000, 0x7fe1ccf385ebc8a0, 0xffe1ccf385ebc8a0,
         0x7fefffffffffffff, 0x4000000000000000, 0x3fe0000000000000, 0x01a56e1fc2f8f359, 1]


def annex_part(rng):
    return rng.choice(ANNEX) if rng.random() < 0.8 else part(rng)


def pos_finite(rng):
    x = abs(of_bits(edge_float(rng)))
    if x != x or x == float("inf") or x == 0.0:
        x = rng.choice([2.0, 0.5, 10.0, 1e-5, 3.7, 1e200, 1e-300, 1.0])
    return to_bits(x)


import ctypes

LIBM = ctypes.CDLL("libm.so.6")
for _name, _args in (("hypot", 2), ("atan2", 2), ("log", 1)):
    getattr(LIBM, _name).restype = ctypes.c_double
    getattr(LIBM, _name).argtypes = [ctypes.c_double] * _args
LIBM.sincos.restype = None
LIBM.sincos.argtypes = [ctypes.c_double, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double)]


def as_complex(o):
    try:
        z = py_c(o)
        return complex(z)
    except (OverflowError, TypeError, ValueError):
        return None


def with_libm(c):
    """Attach the platform hypot and sincos that the compiled _Py_c_pow and _Py_c_abs call."""
    if c is None or c["fn"] not in ("c_abs", "c_pow"):
        return c
    a = as_complex(c["v"])
    if a is None:
        return c
    vabs = LIBM.hypot(a.real, a.imag)
    c["hy"] = to_bits(vabs)
    if c["fn"] == "c_pow":
        b = as_complex(c["w"])
        if b is not None:
            phase = LIBM.atan2(a.imag, a.real) * b.real
            if b.imag != 0.0:
                phase += b.imag * LIBM.log(vabs)
            sn, cs = ctypes.c_double(), ctypes.c_double()
            LIBM.sincos(phase, ctypes.byref(sn), ctypes.byref(cs))
            c["sc"] = [to_bits(phase), to_bits(cs.value), to_bits(sn.value)]
    return c


def gen_complex_case(rng):
    return with_libm(gen_complex_case_raw(rng))


# Parts for `**`: signed zeros, infinities and NaNs of both signs, the smallest and largest
# subnormals, values whose squares overflow or underflow, and small integers.
POW_PART = [0, SIGN, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000,
            1, SIGN | 1, 0x000fffffffffffff, 0x800fffffffffffff, 0x0010000000000000,
            0x3ff0000000000000, 0xbff0000000000000, 0x4000000000000000, 0xc000000000000000,
            0x3fe0000000000000, 0x3fe6a09e667f3bcd, 0x5fe0000000000000, 0x1ff0000000000000,
            0x7fefffffffffffff, 0xffefffffffffffff, 0x7fe1ccf385ebc8a0, 0x01a56e1fc2f8f359]


def pow_part(rng):
    return rng.choice(POW_PART) if rng.random() < 0.75 else edge_float(rng)


def pow_exponent_part(rng):
    """A real exponent part around the c_powi test of complex_pow (complexobject.c:754):
    integers in and just out of [-100, 100], signed zeros, near-integers, inf and NaN."""
    k = rng.random()
    if k < 0.5:
        return to_bits(float(rng.choice([0, 1, -1, 2, -2, 3, -3, 4, 5, 7, 8, -8, 16, 31, 63, 64, -64, 99, -99,
                                         100, -100, 101, -101, 128, 1000, rng.randrange(-100, 101)])))
    if k < 0.75:
        return rng.choice([0, SIGN, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
                           0xfff8000000000000, to_bits(100.5), to_bits(-100.5), to_bits(0.5), to_bits(-0.5),
                           to_bits(math.nextafter(100.0, 200.0)), to_bits(math.nextafter(-100.0, -200.0)),
                           to_bits(math.nextafter(2.0, 0.0)), to_bits(2.0 ** 63), to_bits(-2.0 ** 63),
                           to_bits(1e300), 1, SIGN | 1])
    return edge_float(rng)


def gen_pow_edge(rng):
    """`**` with edge bases and exponents: zero and negative-zero bases and exponents, integer
    exponents in and out of the c_powi range, infinities, NaNs and subnormals."""
    m = {"mod": "binary64", "fn": "c_pow"}
    k = rng.random()
    if k < 0.8:
        v = {"c": [pow_part(rng), pow_part(rng)]}
    elif k < 0.9:
        v = {"f": pow_part(rng)}
    else:
        v = {"i": rng.choice([0, 1, -1, 2, -2, 10, 2 ** 63, -2 ** 1024])}
    k = rng.random()
    if k < 0.45:
        w = {"c": [pow_exponent_part(rng), rng.choice([0, 0, SIGN])]}
    elif k < 0.6:
        w = {"c": [pow_exponent_part(rng), pow_part(rng)]}
    elif k < 0.8:
        w = {"f": pow_exponent_part(rng)}
    else:
        w = {"i": rng.choice([0, 1, -1, 2, -2, 3, 100, -100, 101, -101, 2 ** 63, -2 ** 63, 2 ** 64, 10 ** 400])}
    if "c" not in v and "c" not in w:
        v = {"c": [pow_part(rng), pow_part(rng)]}
    return with_libm({**m, "v": v, "w": w})


def gen_complex_case_raw(rng):
    m = {"mod": "binary64"}
    k = rng.random()
    if k < 0.15:  # Annex G: infinite, NaN and overflowing parts in * and /
        fn = rng.choice(["c_mul", "c_div", "c_div"])
        v = {"c": [annex_part(rng), annex_part(rng)]}
        w = {"c": [annex_part(rng), annex_part(rng)]} if rng.random() < 0.75 else {"f": annex_part(rng)}
        if rng.random() < 0.3:
            v, w = ({"f": annex_part(rng)} if rng.random() < 0.5 else w), v
            if "c" not in v and "c" not in w:
                w = {"c": [annex_part(rng), annex_part(rng)]}
        return {**m, "fn": fn, "v": v, "w": w}
    if k < 0.22:  # _Py_c_prod and _Py_c_quot called directly, with errno
        fn = rng.choice(["c_prodc", "c_quotc"])
        k2 = rng.random()
        if k2 < 0.2:  # Smith's scaling: parts whose squares overflow or underflow
            pick = lambda r: to_bits(r.choice([1e200, -1e200, 1e-200, 1e300, -1e154, 1e-310, 1.0, -3.0]))
        else:
            pick = annex_part if k2 < 0.7 else part
        w = [pick(rng), pick(rng)]
        if fn == "c_quotc" and rng.random() < 0.1:
            w = [rng.choice([0, SIGN]), rng.choice([0, SIGN])]
        return {**m, "fn": fn, "v": {"c": [pick(rng), pick(rng)]}, "w": {"c": w}}
    if k < 0.25:  # complex(x, 0) ** y for a positive x: the twin of float.__pow__
        x = pos_finite(rng)
        y = rng.choice([0x3fe0000000000000, 0xbfe0000000000000, to_bits(1000.5), to_bits(-0.25),
                        to_bits(1e5 + 0.5), to_bits(150.0), to_bits(-200.0), edge_float(rng)])
        w = {"f": y} if rng.random() < 0.5 else {"c": [y, rng.choice([0, SIGN])]}
        return {**m, "fn": "c_pow", "v": {"c": [x, rng.choice([0, 0, SIGN])]}, "w": w}
    if k < 0.5:
        fn = rng.choice(["c_add", "c_sub", "c_mul", "c_div"])
        v, w = c_operand(rng), c_operand(rng)
        if "c" not in v and "c" not in w:
            v = c_operand(rng, real=False)
        return {**m, "fn": fn, "v": v, "w": w}
    if k < 0.65:
        v, w = c_operand(rng), c_operand(rng)
        if "c" not in v and "c" not in w:
            v = c_operand(rng, real=False)
        if rng.random() < 0.7:
            w = {"f": to_bits(float(rng.randrange(-101, 102)))}
            if "c" not in v:
                v = c_operand(rng, real=False)
        return {**m, "fn": "c_pow", "v": v, "w": w}
    if k < 0.8:
        fn = rng.choice(["c_neg", "c_conj", "c_bool", "c_repr", "c_abs"])
        return {**m, "fn": fn, "v": c_operand(rng, real=False)}
    if k < 0.9:
        return {**m, "fn": "c_eq", "v": c_operand(rng, real=False), "w": c_operand(rng),
                "op": rng.choice(["eq", "ne", "lt", "ge"])}
    return {**m, "fn": "c_parse", "cps": [ord(ch) for ch in complex_string(rng)]}


# Sign taints for the `**` comparison (the section "Where a NaN's sign becomes a zero's sign" in
# Binary64/Complex.lean). A part is tainted when its sign bit may be a NaN's that arithmetic
# made: every made NaN is; copysign passes on the taint of the value whose sign it copies; a
# product or quotient is tainted when an operand is; a zero sum or difference when both operands
# are zeros, one is tainted, and no untainted operand fixes the sign as +0 (x + (+0), x - (-0));
# a nonzero one only through a tainted nonzero operand. Branches
# read no sign of a zero or NaN, so these floats differ from the C ones only in tainted signs.

def _fdiv(x, y):
    try:
        return x / y
    except ZeroDivisionError:
        return math.nan if x == 0.0 or x != x else math.copysign(math.inf, x) * math.copysign(1.0, y)


def _t_mul(x, y, tx, ty):
    return math.isnan(x * y) or tx or ty


def _t_div(x, y, tx, ty):
    return math.isnan(_fdiv(x, y)) or tx or ty


def _t_sum(x, y, r, tx, ty, sub):
    """r is x - y when sub, else x + y. For zeros, x + y is -0 iff both are -0 and x - y is -0
    iff x is -0 and y is +0, so an untainted operand that pushes toward +0 fixes the sign."""
    if math.isnan(r):
        return True
    if r == 0.0:
        if not (x == 0.0 and y == 0.0 and (tx or ty)):
            return False
        x_neg = math.copysign(1.0, x) < 0
        y_neg = (math.copysign(1.0, y) > 0) if sub else (math.copysign(1.0, y) < 0)
        return (tx or x_neg) and (ty or y_neg)
    return (x != 0.0 and tx) or (y != 0.0 and ty)


def _box(x):
    return math.copysign(1.0 if math.isinf(x) else 0.0, x)


def _nan0(x):
    return math.copysign(0.0, x) if math.isnan(x) else x


def prod_taint(z, w, zt, wt):
    """Taints of the parts of _Py_c_prod(z, w), complexobject.c:90-148, op by op."""
    a, b, c, d = z.real, z.imag, w.real, w.imag
    ta, tb, tc, td = zt[0], zt[1], wt[0], wt[1]
    ac, bd, ad, bc = a * c, b * d, a * d, b * c
    rt = (_t_sum(ac, bd, ac - bd, _t_mul(a, c, ta, tc), _t_mul(b, d, tb, td), True),
          _t_sum(ad, bc, ad + bc, _t_mul(a, d, ta, td), _t_mul(b, c, tb, tc), False))
    if not (math.isnan(ac - bd) and math.isnan(ad + bc)):
        return rt
    recalc = False
    if math.isinf(a) or math.isinf(b):  # :101-112, a part keeps its taint through copysign
        a, b, c, d = _box(a), _box(b), _nan0(c), _nan0(d)
        recalc = True
    if math.isinf(c) or math.isinf(d):  # :113-124
        a, b, c, d = _nan0(a), _nan0(b), _box(c), _box(d)
        recalc = True
    if not recalc and any(map(math.isinf, (ac, bd, ad, bc))):  # :125-140
        a, b, c, d = _nan0(a), _nan0(b), _nan0(c), _nan0(d)
        recalc = True
    if not recalc:
        return rt
    s, u = a * c - b * d, a * d + b * c  # :141-144
    ts = _t_sum(a * c, b * d, s, _t_mul(a, c, ta, tc), _t_mul(b, d, tb, td), True)
    tu = _t_sum(a * d, b * c, u, _t_mul(a, d, ta, td), _t_mul(b, c, tb, tc), False)
    return (_t_mul(math.inf, s, False, ts), _t_mul(math.inf, u, False, tu))


def quot_taint(a, b, at, bt):
    """Taints of the parts of _Py_c_quot(a, b), complexobject.c:170-246, op by op; None for
    EDOM (:200-203)."""
    tar, tai, tbr, tbi = at[0], at[1], bt[0], bt[1]
    abr = -b.real if b.real < 0 else b.real
    abi = -b.imag if b.imag < 0 else b.imag
    if abr >= abi:
        if abr == 0.0:
            return None
        ratio = b.imag / b.real
        tr = _t_div(b.imag, b.real, tbi, tbr)
        den = b.real + b.imag * ratio
        tden = _t_sum(b.real, b.imag * ratio, den, tbr, _t_mul(b.imag, ratio, tbi, tr), False)
        nr, ni = a.real + a.imag * ratio, a.imag - a.real * ratio
        tnr = _t_sum(a.real, a.imag * ratio, nr, tar, _t_mul(a.imag, ratio, tai, tr), False)
        tni = _t_sum(a.imag, a.real * ratio, ni, tai, _t_mul(a.real, ratio, tar, tr), True)
    elif abi >= abr:
        ratio = b.real / b.imag
        tr = _t_div(b.real, b.imag, tbr, tbi)
        den = b.real * ratio + b.imag
        tden = _t_sum(b.real * ratio, b.imag, den, _t_mul(b.real, ratio, tbr, tr), tbi, False)
        nr, ni = a.real * ratio + a.imag, a.imag * ratio - a.real
        tnr = _t_sum(a.real * ratio, a.imag, nr, _t_mul(a.real, ratio, tar, tr), tai, False)
        tni = _t_sum(a.imag * ratio, a.real, ni, _t_mul(a.imag, ratio, tai, tr), tar, True)
    if abr >= abi or abi >= abr:
        r = (_fdiv(nr, den), _fdiv(ni, den))
        rt = (_t_div(nr, den, tnr, tden), _t_div(ni, den, tni, tden))
    else:  # :219-222, Py_NAN: a NaN, tainted as all are
        r, rt = (math.nan, math.nan), (True, True)
    if not (math.isnan(r[0]) and math.isnan(r[1])):
        return rt
    fin = math.isfinite
    if (math.isinf(a.real) or math.isinf(a.imag)) and fin(b.real) and fin(b.imag):  # :227-234
        x, y = _box(a.real), _box(a.imag)
        s, u = x * b.real + y * b.imag, y * b.real - x * b.imag
        ts = _t_sum(x * b.real, y * b.imag, s, _t_mul(x, b.real, tar, tbr), _t_mul(y, b.imag, tai, tbi), False)
        tu = _t_sum(y * b.real, x * b.imag, u, _t_mul(y, b.real, tai, tbr), _t_mul(x, b.imag, tar, tbi), True)
        return (_t_mul(math.inf, s, False, ts), _t_mul(math.inf, u, False, tu))
    if (math.isinf(abr) or math.isinf(abi)) and fin(a.real) and fin(a.imag):  # :235-242
        x, y = _box(b.real), _box(b.imag)
        s, u = a.real * x + a.imag * y, a.imag * x - a.real * y
        ts = _t_sum(a.real * x, a.imag * y, s, _t_mul(a.real, x, tar, tbr), _t_mul(a.imag, y, tai, tbi), False)
        tu = _t_sum(a.imag * x, a.real * y, u, _t_mul(a.imag, x, tai, tbr), _t_mul(a.real, y, tar, tbi), True)
        return (_t_mul(0.0, s, False, ts), _t_mul(0.0, u, False, tu))
    return rt


def pow_reads_made_nan(v, w):
    """Scope of the `**` comparison (complexPowReadsMadeNaN in Binary64/Complex.lean): for each
    part of the result, whether complex_pow takes c_powi (test complexobject.c:754, c_powi :755)
    and that part is a tainted zero, that is its sign may come from a NaN that arithmetic made, through
    copysign in _Py_c_prod's recovery (:98-145) or in the boxing of _Py_c_quot's second
    recovery (:235-242). The FPU picks that NaN's sign (x86-64 makes inf - inf negative), so
    such a zero part compares without its sign; everything else, the other part included,
    compares bit for bit. The
    values here are CPython's own: complex.__mul__ is _Py_c_prod, taken in c_powu's order
    (:341-355), and complex.__truediv__ of two complex numbers is _Py_c_quot."""
    a, b = as_complex(v), as_complex(w)
    if a is None or b is None:
        return (False, False)
    if not (b.imag == 0.0 and math.isfinite(b.real) and b.real.is_integer() and abs(b.real) <= 100.0):
        return (False, False)
    n = int(b.real)
    m = abs(n)
    r, p, rt, pt = complex(1.0, 0.0), a, (False, False), (False, False)
    mask = 1
    while mask <= m:
        if m & mask:
            r, rt = r * p, prod_taint(r, p, rt, pt)
        p, pt, mask = p * p, prod_taint(p, p, pt, pt), mask * 2
    if n <= 0:
        t = quot_taint(complex(1.0, 0.0), r, (False, False), rt)
        if t is None:
            return (False, False)
        r, rt = complex(1.0, 0.0) / r, t
    return (r.real == 0.0 and rt[0], r.imag == 0.0 and rt[1])


C_BIN = {"c_add": "add", "c_sub": "sub", "c_mul": "mul", "c_div": "truediv", "c_pow": "pow"}


def run_complex(c):
    fn = c["fn"]
    if fn in C_BIN:
        v, w = py_c(c["v"]), py_c(c["w"])
        name = C_BIN[fn]

        def call():
            if isinstance(v, complex):
                r = getattr(complex, f"__{name}__")(v, w)
            else:
                r = getattr(complex, f"__r{name}__")(w, v)
            if fn == "c_pow":
                # scope: a zero part whose sign is a made NaN's, see pow_reads_made_nan
                blind = pow_reads_made_nan(c["v"], c["w"])
                return ["zero" if bl and u == 0.0 else enc(u) for bl, u in zip(blind, (r.real, r.imag))]
            return enc_c(r)
        return common.py_result(call)
    if fn in ("c_prodc", "c_quotc"):
        f = _testcapi._py_c_prod if fn == "c_prodc" else _testcapi._py_c_quot
        r, e = f(py_c(c["v"]), py_c(c["w"]))
        return {"ok": [enc_c(r), e]}
    if fn == "c_parse":
        s = "".join(map(chr, c["cps"]))
        return common.py_result(lambda: enc_c(complex(s)))
    z = py_c(c["v"])
    if fn == "c_neg":
        return {"ok": enc_c(-z)}
    if fn == "c_conj":
        return {"ok": enc_c(z.conjugate())}
    if fn == "c_bool":
        return {"ok": bool(z)}
    if fn == "c_repr":
        return {"ok": repr(z)}
    if fn == "c_abs":
        abs(1j)  # sets errno to 0: 3.14.7 reads a stale errno on the NaN path
        return common.py_result(lambda: enc(abs(z)))
    if fn == "c_eq":
        r = getattr(complex, f"__{c['op']}__")(z, py_c(c["w"]))
        return {"ok": "NotImplemented" if r is NotImplemented else r}
    raise ValueError(fn)


# ---------------------------------------------------------------------------
# object-level paths: PyFloat_AsDouble, float(), F(), float.from_number,
# float.fromhex on objects, round(x, ndigits), __float__/conjugate/real,
# __getnewargs__ (see FloatObj.lean)
# ---------------------------------------------------------------------------

import warnings

FLOAT_LIMIT = 2 ** 1024 - 2 ** 970


def long_float_slot(n):
    """What int's inherited nb_float (long_float) returns: a new float, id 0."""
    if abs(n) >= FLOAT_LIMIT:
        return {"err": ["OverflowError", "int too large to convert to float"], "inh": True}
    return {"ok": {"id": 0, "k": {"f": to_bits(float(n))}, "ex": True, "tp": "float", "fq": "float"}}


class ObjGen:
    """Builds a case object and, from it, the live Python object."""

    def __init__(self, rng):
        self.rng = rng
        self.next_id = 10

    def fresh_id(self):
        self.next_id += 1
        return self.next_id

    def slot_result(self, depth):
        rng = self.rng
        k = rng.random()
        if k < 0.12:
            return {"err": ["KeyError", "'slot'"]}
        if k < 0.42:
            return {"ok": self.obj(depth + 1, "f", True)}
        if k < 0.55:
            return {"ok": self.obj(depth + 1, "f", False)}
        if k < 0.72:
            return {"ok": self.obj(depth + 1, "i", rng.random() < 0.6)}
        if k < 0.8:
            return {"ok": self.obj(depth + 1, "s", True)}
        return {"ok": self.obj(depth + 1, "p", True)}

    def obj(self, depth=0, kind=None, exact=None):
        rng = self.rng
        if kind is None:
            kind = rng.choice(["f", "f", "i", "i", "s", "b", "ba", "mv", "p", "p", "p"])
        if exact is None:
            exact = rng.random() < 0.5
        o = {"id": self.fresh_id(), "ex": exact}
        slots = depth < 2
        if kind == "f":
            o["k"] = {"f": edge_float(rng)}
            if exact:
                o.update(tp="float", fq="float")
            else:
                o.update(tp="FS", fq="m.FS")
                if slots and rng.random() < 0.4:
                    o["nf"] = self.slot_result(depth)
                else:  # float_float, inherited
                    o["nf"] = {"ok": {"id": 0, "k": o["k"], "ex": True, "tp": "float", "fq": "float"}}
                if slots and rng.random() < 0.2:
                    o["ni"] = self.slot_result(depth)
        elif kind == "i":
            n = edge_int(rng) if rng.random() < 0.7 else rng.randrange(-400, 400)
            o["k"] = {"i": n}
            if exact:
                o.update(tp="int", fq="int")
                o["nf"] = long_float_slot(n)
            else:
                o.update(tp="IS", fq="m.IS")
                o["nf"] = self.slot_result(depth) if slots and rng.random() < 0.3 else long_float_slot(n)
        elif kind == "s":
            o["k"] = {"s": [ord(c) for c in decimal_string(rng)]}
            if exact:
                o.update(tp="str", fq="str")
            else:
                o.update(tp="SS", fq="m.SS")
                if slots and rng.random() < 0.5:
                    o["nf"] = self.slot_result(depth)
        elif kind in ("b", "ba", "mv"):
            o["k"] = {kind: list(decimal_string(rng).encode("utf-8"))}
            o["ex"] = True
            o.update({"b": dict(tp="bytes", fq="bytes"), "ba": dict(tp="bytearray", fq="bytearray"),
                      "mv": dict(tp="memoryview", fq="memoryview")}[kind])
        else:
            o["k"] = {"p": 1}
            nm = type_name(rng, "C")
            o.update(tp=nm, fq="m." + nm)
            if slots and rng.random() < 0.6:
                o["nf"] = self.slot_result(depth)
            if slots and rng.random() < 0.5:
                o["ni"] = self.slot_result(depth)
        return o


def build(o, tracked):
    """The live object for a case object; slot results are tracked by id."""
    k = o["k"]
    ns = {"__module__": "m"}

    def slot_fn(slot):
        if slot.get("inh"):
            return None  # inherited long_float
        if "err" in slot:
            def raiser(self):
                raise KeyError("slot")
            return raiser
        r = slot["ok"]
        if r["id"] == 0:
            return None  # inherited
        val = build(r, tracked)
        return lambda self: val

    for key, dunder in (("nf", "__float__"), ("ni", "__index__")):
        if key in o:
            f = slot_fn(o[key])
            if f is not None:
                ns[dunder] = f
    if "f" in k:
        x = of_bits(k["f"])
        v = x if o["ex"] else type("FS", (float,), ns)(x)
    elif "i" in k:
        v = k["i"] if o["ex"] else type("IS", (int,), ns)(k["i"])
    elif "s" in k:
        s = "".join(map(chr, k["s"]))
        v = s if o["ex"] else type("SS", (str,), ns)(s)
    elif "b" in k:
        v = bytes(k["b"])
    elif "ba" in k:
        v = bytearray(k["ba"])
    elif "mv" in k:
        v = memoryview(bytes(k["mv"]))
    else:
        v = type(o["tp"], (), ns)()
    tracked[o["id"]] = v
    return v


def make_float_cls(c):
    ns = {"__module__": "m"}
    if c["call"] == "str":
        ns["__new__"] = lambda cls, x: "G!"
    elif c["call"] == "err":
        def boom(cls, x):
            raise KeyError("new")
        ns["__new__"] = boom
    return type(c["name"], (float,), ns)


def gen_cls(rng, plain=False):
    if rng.random() < 0.5:
        return {}
    call = "new" if plain else rng.choice(["new", "new", "str", "err"])
    return {"cls": {"name": "F", "call": call}}


def classify(r, arg, tracked, cls, sub):
    if isinstance(r, float) and r is arg and type(r) is float:
        return {"same": to_bits(r)}
    for oid, obj in tracked.items():
        if r is obj:
            return {"obj": oid}
    if type(r) is float:
        return {"fresh": to_bits(r)}
    if sub and cls is not None and type(r) is cls:
        return {"sub": [cls.__name__, to_bits(r)]}
    d = {"tp": type(r).__name__}
    if isinstance(r, float):
        d["f"] = to_bits(r)
    return {"called": d}


def fromstr_value(k, how):
    """The live argument of an `o_fromstr` case, passed to `float()`."""
    if "s" in k:
        s = "".join(map(chr, k["s"]))
        if how == "str":
            return s
        def boom(self):
            raise KeyError("repr")
        return type("SS", (str,), {"__repr__": boom if how == "bad" else lambda self: "<SS>"})(s)
    if "b" in k:
        return bytes(k["b"])
    if "ba" in k:
        return bytearray(k["ba"])
    if "mv" in k:
        return array.array("B", bytes(k["mv"]))
    if how == "strided":
        return memoryview(b"1234")[::2]
    if how == "buffer":
        def boom(self, flags):
            raise KeyError("buffer")
        return type("BB", (), {"__buffer__": boom})()
    return []


def gen_fromstr(rng):
    """`float(v)` that reaches PyFloat_FromString, with the whole text of its errors."""
    s = decimal_string(rng)
    if rng.random() < 0.5:
        s = unicode_text(rng, s)
    kind = rng.choice(["s", "s", "s", "b", "ba", "mv", "p"])
    how, tp = "", {"b": "bytes", "ba": "bytearray", "mv": "array.array"}.get(kind)
    if kind == "s":
        how = rng.choice(["str", "str", "sub", "bad"])
        k, tp = {"s": [ord(ch) for ch in s]}, "str" if how == "str" else "SS"
    elif kind == "p":
        how = rng.choice(["strided", "buffer", "list"])
        k, tp = {"p": 1}, {"strided": "memoryview", "buffer": "BB", "list": "list"}[how]
    else:
        k = {kind: list(s.encode("utf-8", "surrogatepass"))}
    try:
        rep = {"ok": repr(fromstr_value(k, how)) if kind != "p" else ""}
    except KeyError as e:
        rep = {"err": ["KeyError", str(e)]}
    return {"mod": "binary64", "fn": "o_fromstr", "warn": False, "how": how, "rep": rep,
            "v": {"id": 11, "k": k, "ex": how not in ("sub", "bad"), "tp": tp, "fq": tp}}


def gen_obj_case(rng):
    if rng.random() < 0.2:
        return gen_fromstr(rng)
    m = {"mod": "binary64", "warn": rng.random() < 0.3}
    g = ObjGen(rng)
    k = rng.random()
    if k < 0.2:
        return {**m, "fn": "o_asdouble", "v": g.obj()}
    if k < 0.45:
        n = rng.choice([0, 1, 1, 1, 1, 2])
        kw = [] if rng.random() < 0.9 else rng.choice([["x"], ["base"]])
        return {**m, "fn": "o_new", "args": [g.obj() for _ in range(n)], "kw": kw, **gen_cls(rng, True)}
    if k < 0.6:
        return {**m, "fn": "o_from_number", "v": g.obj(), **gen_cls(rng)}
    if k < 0.72:
        if rng.random() < 0.8:
            s = hex_string(rng)
            if rng.random() < 0.1:
                s = s + "\ud800"
            v = {"id": g.fresh_id(), "k": {"s": [ord(c) for c in s]}, "ex": True, "tp": "str", "fq": "str"}
        else:
            v = g.obj()
        return {**m, "fn": "o_fromhex", "v": v, **gen_cls(rng)}
    if k < 0.87:
        c = {**m, "fn": "o_round", "x": edge_float(rng)}
        if rng.random() < 0.85:
            q = rng.random()
            if q < 0.5:
                n = rng.choice([0, 1, 2, -1, 5, 15, 17, 22, 300, 323, 324, -308, -309, 2 ** 63, -2 ** 63,
                                2 ** 70, -2 ** 70, rng.randrange(-330, 330)])
                c["v"] = {"id": g.fresh_id(), "k": {"i": n}, "ex": True, "tp": "int", "fq": "int"}
            else:
                c["v"] = g.obj()
        return c
    if k < 0.95:
        return {**m, "fn": "o_float", "x": edge_float(rng), "exact": rng.random() < 0.5}
    return {**m, "fn": "o_getnewargs", "x": edge_float(rng)}


def run_obj(c):
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["warn"] else "ignore")
        return run_obj_inner(c)


def run_obj_inner(c):
    fn = c["fn"]
    tracked = {}
    if fn == "o_fromstr":
        v = fromstr_value(c["v"]["k"], c["how"])
        return common.py_result(lambda: enc(float(v)))
    if fn == "o_asdouble":
        o = build(c["v"], tracked)
        return common.py_result(lambda: enc(math.nextafter(o, o)))
    if fn == "o_new":
        args = [build(a, tracked) for a in c["args"]]
        kw = {name: 1 for name in c["kw"]}
        cls = make_float_cls(c["cls"]) if "cls" in c else None
        f = cls if cls is not None else float
        arg = args[0] if args else None
        return common.py_result(lambda: classify(f(*args, **kw), arg, tracked, cls, True))
    if fn == "o_from_number":
        o = build(c["v"], tracked)
        cls = make_float_cls(c["cls"]) if "cls" in c else None
        f = cls if cls is not None else float
        return common.py_result(lambda: classify(f.from_number(o), o, tracked, cls, False))
    if fn == "o_fromhex":
        o = build(c["v"], tracked)
        cls = make_float_cls(c["cls"]) if "cls" in c else None
        f = cls if cls is not None else float
        return common.py_result(lambda: classify(f.fromhex(o), o, tracked, cls, False))
    if fn == "o_round":
        x = of_bits(c["x"])
        if "v" not in c:
            return common.py_result(lambda: {"int": round(x)})
        o = build(c["v"], tracked)
        return common.py_result(lambda: {"float": enc(round(x, o))})
    if fn == "o_float":
        x = of_bits(c["x"])
        v = x if c["exact"] else type("FS", (float,), {"__module__": "m"})(x)
        out = []
        for r in (v.__float__(), v.conjugate(), v.real):
            if r is v:
                out.append({"same": to_bits(r)})
            else:
                assert type(r) is float
                out.append({"fresh": to_bits(r)})
        return {"ok": out}
    if fn == "o_getnewargs":
        return {"ok": [to_bits(y) for y in of_bits(c["x"]).__getnewargs__()]}
    raise ValueError(fn)


LOW_LEVEL = set(UNARY + BINARY + ["fma", "ldexp", "ofInt", "ratio"])


# ---------------------------------------------------------------------------
# PyOS_string_to_double, and complex(str) for _Py_string_to_number_with_underscores
# ---------------------------------------------------------------------------

S2D = ctypes.pythonapi.PyOS_string_to_double
S2D.restype = ctypes.c_double
S2D.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
S2D_EXC = {"OverflowError": OverflowError, "ZeroDivisionError": ZeroDivisionError}
UTF8_PIECES = [b"\x80", b"\xbf", b"\xc1", b"\xc3", b"\xc3\xa9", b"\xe2\x82\xac", b"\xe2\x82", b"\xe2", b"\xe0\x9f",
               b"\xe0\xa0", b"\xed\xa0", b"\xed\xa0\x80", b"\xed\x9f", b"\xf0\x9f\x98\x80", b"\xf0\x9f\x98", b"\xf0\x9f",
               b"\xf0", b"\xf0\x8f", b"\xf4\x8f", b"\xf4\x90", b"\xf5", b"\xff", b"a", b"'", b"\x7f"]


def gen_s2d(rng):
    k = rng.random()
    if k < 0.45:
        b = decimal_string(rng).encode()
    elif k < 0.65:
        w = rng.choice(["inf", "infinity", "nan", "infinit", "infini", "in", "na", "infinityy", "infnan"])
        b = "".join(rng.choice([c, c.upper()]) for c in w).encode()
        b = rng.choice([b"", b"+", b"-", b"--", b" "]) + b
    else:
        b = b"".join(rng.choice(UTF8_PIECES) for _ in range(rng.randrange(0, 6)))
        if rng.random() < 0.7:  # around the 200 byte cut
            b = b"x" * rng.randrange(194, 202) + b
        if rng.random() < 0.3:
            b = rng.choice([b"1", b"1e999", b"-1e999", b"inf"]) + b
    if rng.random() < 0.2:
        b += rng.choice([b"\0", b"\0x", b" ", b"x", b"\n", b"e", b"e+", b".", b"5" * 250])
    pre = rng.choice([b"", b"", b"1", b"-", b"ab"])
    return {"mod": "binary64", "fn": "s2d", "b": list(pre + b), "at": len(pre), "end": rng.random() < 0.5,
            "ov": rng.choice(["", "OverflowError", "ZeroDivisionError"])}


def run_s2d(c):
    buf = ctypes.create_string_buffer(bytes(c["b"]))
    base = ctypes.addressof(buf)
    end = ctypes.c_void_p(12345)
    ov = id(S2D_EXC[c["ov"]]) if c["ov"] else None
    ret = exc = msg = None
    try:
        ret = to_bits(S2D(base + c["at"], ctypes.byref(end) if c["end"] else None, ov))
    except Exception as e:
        exc, msg = type(e).__name__, [ord(ch) for ch in str(e)]
    return {"ok": [ret, exc, msg, end.value - base if c["end"] else None]}


def gen_us(rng):
    s = decimal_string(rng)[:60]
    if rng.random() < 0.3:
        s += rng.choice(["j", "+1j", "x", "-1_0j"])
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        i = rng.randrange(0, len(s) + 1)
        s = s[:i] + rng.choice(["_", "_", "_", "_", "\0", "__"]) + s[i:]
    how = rng.choice(["str", "sub", "bad"])
    v = fromstr_value({"s": [ord(ch) for ch in s]}, how)
    return {"mod": "binary64", "fn": "us_c", "cps": [ord(ch) for ch in s], "how": how,
            "rep": {"err": 1} if how == "bad" else {"ok": repr(v)}}


def run_strings(c):
    if c["fn"] == "s2d":
        return run_s2d(c)
    return common.py_result(lambda: enc_c(complex(fromstr_value({"s": c["cps"]}, c["how"]))))


def gen_all(rng):
    if rng.random() < 0.15:
        return gen_s2d(rng) if rng.random() < 0.7 else gen_us(rng)
    k = rng.random()
    if k < 0.22:
        return gen_case(rng)
    if k < 0.32:
        return gen_obj_case(rng)
    if k < 0.80:
        return gen_float_case(rng)
    return gen_complex_case(rng) if k < 0.90 else gen_pow_edge(rng)


def run_all(c):
    if c["fn"] in ("s2d", "us_c"):
        return run_strings(c)
    if c["fn"].startswith("o_"):
        return run_obj(c)
    if c["fn"].startswith("c_"):
        return run_complex(c)
    return run_python(c) if c["fn"] in LOW_LEVEL else run_float(c)


if __name__ == "__main__":
    common.main(gen_all, run_all, default_cases=50000)
