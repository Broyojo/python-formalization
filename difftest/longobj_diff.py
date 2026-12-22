"""Differential test: digit-level Lean model of Objects/longobject.c vs. the running CPython.

Usage: python3 difftest/longobj_diff.py [--cases N] [--seed S]

The generator aims at the branches of the C kernels: operands around every digit
boundary, the compact path, the KARATSUBA_CUTOFF and KARATSUBA_SQUARE_CUTOFF sizes, the
lopsided path, the add-back branch of Algorithm D, the _pylong division switch, every
shift split, and the exponent sizes that select each path of long_pow.

Exits non-zero on any mismatch. See difftest/common.py.
"""

import ctypes
import dis
import struct
import sys
import warnings

sys.set_int_max_str_digits(0)
warnings.simplefilter("ignore", DeprecationWarning)

import common

API = ctypes.pythonapi
for _name, _res in [("PyLong_AsLong", ctypes.c_long), ("PyLong_AsInt", ctypes.c_int),
                    ("PyLong_AsSsize_t", ctypes.c_ssize_t), ("PyLong_AsUnsignedLong", ctypes.c_ulong),
                    ("PyLong_AsSize_t", ctypes.c_size_t), ("PyLong_AsUnsignedLongMask", ctypes.c_ulong),
                    ("PyLong_AsUnsignedLongLongMask", ctypes.c_ulonglong)]:
    getattr(API, _name).restype = _res
    getattr(API, _name).argtypes = [ctypes.py_object]
API.PyBool_FromLong.restype = ctypes.py_object
API.PyBool_FromLong.argtypes = [ctypes.c_long]
API.PyLong_AsLongAndOverflow.restype = ctypes.c_long
API.PyLong_AsLongAndOverflow.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.c_int)]
API.PyLong_AsLongLongAndOverflow.restype = ctypes.c_longlong
API.PyLong_AsLongLongAndOverflow.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.c_int)]
API.PyLong_FromLongLong.restype = ctypes.py_object
API.PyLong_FromLongLong.argtypes = [ctypes.c_longlong]
API.PyLong_FromUnsignedLongLong.restype = ctypes.py_object
API.PyLong_FromUnsignedLongLong.argtypes = [ctypes.c_ulonglong]
for _name, _res in [("PyLong_AsLongLong", ctypes.c_longlong),
                    ("PyLong_AsUnsignedLongLong", ctypes.c_ulonglong),
                    ("PyLong_AsVoidPtr", ctypes.c_void_p)]:
    getattr(API, _name).restype = _res
    getattr(API, _name).argtypes = [ctypes.py_object]
API.PyLong_AsNativeBytes.restype = ctypes.c_ssize_t
API.PyLong_AsNativeBytes.argtypes = [ctypes.py_object, ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_int]
FIXED = {(4, False): ("PyLong_AsInt32", ctypes.c_int32), (8, False): ("PyLong_AsInt64", ctypes.c_int64),
         (4, True): ("PyLong_AsUInt32", ctypes.c_uint32), (8, True): ("PyLong_AsUInt64", ctypes.c_uint64)}
for (_n, _u), (_name, _ct) in FIXED.items():
    getattr(API, _name).restype = ctypes.c_int
    getattr(API, _name).argtypes = [ctypes.py_object, ctypes.POINTER(_ct)]
API.PyLong_FromNativeBytes.restype = ctypes.py_object
API.PyLong_FromNativeBytes.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int]
API.PyLong_FromUnsignedNativeBytes.restype = ctypes.py_object
API.PyLong_FromUnsignedNativeBytes.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int]
API.PyLong_GetSign.restype = ctypes.c_int
API.PyLong_GetSign.argtypes = [ctypes.py_object, ctypes.POINTER(ctypes.c_int)]
FMT_OBJ = ctypes.PYFUNCTYPE(ctypes.py_object, ctypes.py_object, ctypes.c_int)(("_PyLong_Format", API))
FMT_PTR = ctypes.PYFUNCTYPE(ctypes.py_object, ctypes.c_void_p, ctypes.c_int)(("_PyLong_Format", API))
PYLONG_NEW = ctypes.PYFUNCTYPE(ctypes.py_object, ctypes.c_ssize_t)(("_PyLong_New", API))
MAX_LONG_DIGITS = ((1 << 63) - 2) // 30

B = 1 << 30
P63, P64 = 1 << 63, 1 << 64


def digits(rng, n):
    """An n-digit magnitude, biased to all-ones and all-zero digits."""
    v = 0
    style = rng.randrange(4)
    for _ in range(n):
        if style == 0:
            d = rng.randrange(B)
        elif style == 1:
            d = rng.choice([0, 1, B - 1, B - 2, B >> 1, (B >> 1) - 1])
        elif style == 2:
            d = B - 1
        else:
            d = rng.choice([0, 0, 0, 1])
        v = (v << 30) | d
    return v


def edge_nat(rng, kind):
    if kind == "small":
        return rng.choice([0, 1, 2, 3, 4, 5, 256, 257, 258, B - 2, B - 1, B, B + 1, 2 * B - 1,
                           B * B - 1, B * B, P63 - 1, P63, P63 + 1, P64 - 1, P64, P64 + 1,
                           rng.randrange(1 << 20), rng.randrange(B), rng.randrange(1 << 64)])
    if kind == "digits":
        return digits(rng, rng.randrange(1, 12))
    if kind == "kara":
        return digits(rng, rng.choice([69, 70, 71, 72, 139, 140, 141, 142, 200, 300]))
    if kind == "huge":
        return digits(rng, rng.randrange(150, 900))
    raise ValueError(kind)


def edge_int(rng, kinds=("small", "small", "digits", "digits", "kara")):
    v = edge_nat(rng, rng.choice(kinds))
    if rng.random() < 0.1 and v > 0:
        v += rng.choice([-1, 1])
    return -v if rng.random() < 0.4 else v


def knuth_pair(rng):
    """Operands of x_divrem aimed at the q-hat correction and the add-back branch:
    a divisor with a top digit at BASE/2 and low digits at both extremes."""
    n = rng.randrange(2, 8)
    k = rng.randrange(0, 8)
    w = (B >> 1) + rng.choice([0, 0, 1, rng.randrange(B >> 1)])
    for _ in range(n - 1):
        w = (w << 30) | rng.choice([0, 1, B - 1, B - 2, rng.randrange(B)])
    v = rng.randrange(w) if rng.random() < 0.5 else w - 1
    for _ in range(k):
        v = (v << 30) | rng.choice([0, 1, B - 1, B - 2, rng.randrange(B)])
    return v, w


def spec_add(a, b):
    return a + b


def spec_sub(a, b):
    return a - b


def spec_mul(a, b):
    return a * b


SPECIALIZED = {"add": (spec_add, "BINARY_OP_ADD_INT"), "sub": (spec_sub, "BINARY_OP_SUBTRACT_INT"),
               "mul": (spec_mul, "BINARY_OP_MULTIPLY_INT")}


def warmed(op):
    """The function for `op`, specialized: only then does it reach _PyCompactLong_*."""
    f, name = SPECIALIZED[op]
    for _ in range(100):
        if any(i.opname == name for i in dis.get_instructions(f, adaptive=True)):
            return f
        for _ in range(100):
            f(3, 4)
    raise AssertionError(f"{name} was not reached")



def fmt_value(rng):
    """Ints for the formatting entry points: digit and power boundaries, 4300/4301 decimal
    digits, both signs."""
    k = rng.randrange(12)
    if k == 0:
        v = rng.choice([0, 1, 2, 7, 8, 9, 10, 15, 16, 255, 256, B - 1, B, B + 1])
    elif k == 1:
        e = rng.choice([1, 2, 3, 4, 29, 30, 31, 59, 60, 61, 63, 64, 65, 127, 128, 1000, 14283, 14284])
        v = (1 << e) + rng.choice([-1, 0, 1])
    elif k == 2:
        e = rng.choice([1, 9, 10, 18, 19, 639, 640, 641, 4299, 4300, 4301])
        v = 10 ** e + rng.choice([-1, 0, 1])
    elif k == 3:
        v = 10 ** rng.choice([4299, 4300]) - 1 + rng.choice([0, 1])
    elif k == 4:
        v = digits(rng, rng.choice([1, 2, 3, 5, 72, 73, 100, 300, 476, 477, 478]))
    elif k == 5 and rng.random() < 0.05:
        v = digits(rng, rng.choice([1001, 1002, 1100]))
    else:
        v = rng.getrandbits(rng.choice([8, 30, 64, 200, 1000, 2000]))
    return -v if rng.random() < 0.5 else v


def fmt_lim(rng):
    return rng.choice([0, 0, 640, 641, 4300, 4300, 4300, 5000, 10000, rng.randrange(640, 20000)])


def gen_kernel(rng, fn, c):
    if fn == "fmt_c":
        c["base"] = rng.choice([2, 8, 10, 16])
        c["lim"] = fmt_lim(rng)
        kind = rng.choice(["int"] * 8 + ["null", "other"])
        c["kind"] = kind
        if kind == "int":
            c["v"] = fmt_value(rng)
            c["bool"] = rng.random() < 0.05
            if c["bool"]:
                c["v"] = rng.choice([0, 1])
        elif kind == "other":
            c["tp"] = rng.choice(["str", "float"])
    elif fn in ("fmt_w", "fmt_b"):
        c["v"] = fmt_value(rng)
        c["base"] = rng.choice([2, 8, 10, 16]) if fn == "fmt_w" else rng.choice([8, 10, 16])
        c["alt"] = rng.random() < 0.5
        c["lim"] = fmt_lim(rng)
        c["pre"] = rng.choice(["", "a", "ab=", "%%", "x" * rng.randrange(5)]).replace("%%", "%")
        if fn == "fmt_w" and c["base"] == 2:
            c["pre"] = ""
    elif fn == "int_format":
        c["bool"] = rng.random() < 0.1
        c["v"] = rng.choice([0, 1]) if c["bool"] else fmt_value(rng)
        c["spec"] = rng.choice(["", "", "d", "x", "#x", "X", "#X", "o", "#o", "b", "#b", "c", "n",
                                ",", "_", "_x", ",d", "+d", " d", "-d", "10", "<10", ">12x", "^9",
                                "=+12", "08", "#010x", "q", "z", ".2", "s", "+c"])
    elif fn == "xmul":
        c["same"] = rng.random() < 0.3
        c["a"] = digits(rng, rng.randrange(0, 70))
        if not c["same"]:
            c["b"] = digits(rng, rng.randrange(0, 70))
    elif fn == "xdivrem":
        nb = rng.randrange(2, 60)
        na = nb + rng.randrange(0, 40)
        b = 0
        while b.bit_length() <= 30 * (nb - 1):
            b = digits(rng, nb)
        c["b"] = b
        c["a"] = digits(rng, na)
    elif fn == "pylong_new":
        c["n"] = rng.choice([0, MAX_LONG_DIGITS + 1, MAX_LONG_DIGITS + rng.randrange(1, 1 << 40),
                             (1 << 62), (1 << 63) - 1, MAX_LONG_DIGITS, MAX_LONG_DIGITS - 1, 1 << 45,
                             1 << 50, rng.randrange(1 << 45, MAX_LONG_DIGITS)])
    elif fn == "small":
        c["k"] = rng.choice([rng.randrange(-10, 1100), -6, -5, -1, 0, 256, 257, 1024, 1025,
                             rng.randrange(-B, B)])
    elif fn == "bitlen_d":
        c["d"] = rng.choice([0, 1, 2, 3, B - 1, B >> 1, (B >> 1) - 1, 1 << rng.randrange(30),
                             (1 << rng.randrange(30)) - 1, rng.randrange(B)])
    elif fn == "compact_api":
        c["v"] = rng.choice([0, 1, -1, -5, -6, 1024, 1025, B - 1, -(B - 1), B, -B, B + 1,
                             rng.randrange(-B, B), rng.getrandbits(64) - (1 << 63)])
    elif fn == "export":
        if rng.random() < 0.05:
            c["kind"] = "other"
            c["tp"] = rng.choice(["str", "float"])
        else:
            c["kind"] = "int"
            e = rng.choice([0, 1, 30, 62, 63, 64, 65, 100, 1000])
            v = rng.choice([(1 << e) + rng.choice([-1, 0, 1]), rng.getrandbits(max(e, 1)),
                            digits(rng, rng.randrange(1, 8))])
            c["v"] = -v if rng.random() < 0.5 else v
    return c

def gen_case(rng):
    fn = rng.choice(["add", "sub", "mul", "mul", "square", "compact", "compact", "divmod", "divmod", "floordiv", "mod",
                     "rshift", "lshift", "and", "or", "xor", "invert", "neg", "abs", "bool",
                     "pow", "powmod", "lopsided", "balanced", "balanced", "bigsquare", "knuth", "bigdiv",
                     "as_long_overflow", "as_long", "sizeof", "ratio", "int_info", "as_longlong",
                     "as_ulonglong", "void_ptr", "native", "native", "fixed", "int_new", "from_native",
                     "true_div", "true_div", "true_div", "as_double", "as_double", "from_double", "from_double",
                     "as_double_capi",
                     "true_div_round", "as_double_round",
                     "as_int", "as_ssize", "as_ulong", "as_size_t", "as_mask", "from_c", "get_sign",
                     "bit_length", "bit_count", "gcd", "gcd", "gcd", "hash", "bool_repr", "bool_invert", "bool_op", "bool_fromlong",
                     "as_longlong_overflow", "richcmp", "richcmp", "byte_array_w",
                     "fmt_c", "fmt_c", "fmt_c", "fmt_w", "fmt_w", "fmt_w", "fmt_b", "fmt_b", "fmt_b",
                     "int_format", "int_format", "xmul", "xmul", "xdivrem", "xdivrem", "pylong_new",
                     "small", "small", "bitlen_d", "get_info", "compact_api", "compact_api",
                     "export", "export"])
    c = {"mod": "longobj", "fn": fn}
    if fn in KERNEL_FNS:
        return gen_kernel(rng, fn, c)
    if fn == "compact":
        # Compact operands, and results on both sides of the medium range.
        pick = lambda: rng.choice([0, 1, 2, 3, 256, 257, 1024, 1025, 1 << 15, (1 << 15) + 1, B >> 1,
                                   (B >> 1) + 1, B - 2, B - 1, rng.randrange(B), rng.randrange(1 << 16)])
        c["op"] = rng.choice(["add", "sub", "mul"])
        c["a"], c["b"] = pick() * rng.choice([1, -1]), pick() * rng.choice([1, -1])
    elif fn in ("add", "sub", "mul", "and", "or", "xor"):
        c["a"], c["b"] = edge_int(rng), edge_int(rng)
        if fn in ("and", "or", "xor"):
            # long_bitwise swaps on digit counts, then may find an empty result.
            r = rng.random()
            if r < 0.1:
                c["b"] = 0
            elif r < 0.2:
                c["a"] = 0
            elif r < 0.3:
                c["a"] = -digits(rng, rng.randrange(2, 9))
                c["b"] = rng.choice([1, -1]) * digits(rng, rng.randrange(1, 12))
    elif fn == "hash":
        # Multiples of the modulus, at the unrolled two digits and past them.
        M = (1 << 61) - 1
        c["a"] = rng.choice([edge_int(rng), (M * rng.randrange(1 << rng.randrange(1, 70)) + rng.randrange(-2, 3)),
                             digits(rng, 2), digits(rng, 3), (1 << 60) - 1, 1 << 60, M, M + 1, M - 1, 2 * M])
        if rng.random() < 0.4:
            c["a"] = -c["a"]
    elif fn == "gcd":
        # _PyLong_GCD: the two-digit shortcut, size_b == 0, Euclidean steps (k == 0), Lehmer
        # steps with odd and even k, and pairs sharing large factors.
        style = rng.randrange(6)
        if style == 0:
            c["a"], c["b"] = edge_int(rng), edge_int(rng)
        elif style == 1:
            # consecutive Fibonacci numbers (every quotient 1, the longest Lehmer runs), scaled
            f0, f1 = 0, 1
            for _ in range(rng.randrange(40, 900)):
                f0, f1 = f1, f0 + f1
            g = rng.choice([1, 2, 3, digits(rng, rng.randrange(1, 4))])
            c["a"], c["b"] = f1 * g + rng.choice([0, 0, 1, -1]), f0 * g
        elif style == 2:
            g = digits(rng, rng.randrange(1, 8))
            c["a"] = g * digits(rng, rng.randrange(1, 12))
            c["b"] = g * digits(rng, rng.randrange(1, 12))
        elif style == 3:
            # near-equal operands, and one operand much shorter (Euclidean steps)
            a = digits(rng, rng.randrange(3, 20))
            c["a"], c["b"] = a, rng.choice([a, a - 1, a + 1, a - rng.randrange(1, B), rng.randrange(1, B),
                                            digits(rng, 2), 0, a * 2, a // 2])
        elif style == 4:
            # top digits at the extremes of nbits, and powers of two
            n = rng.randrange(3, 12)
            a = rng.choice([1, B - 1, B >> 1]) << (30 * (n - 1))
            a += rng.choice([0, 1, B - 1, rng.randrange(1 << (30 * (n - 1)))])
            c["a"] = a
            c["b"] = rng.choice([a - 1, a >> rng.randrange(1, 60), rng.randrange(a), 1 << rng.randrange(0, 300)])
        else:
            c["a"] = digits(rng, rng.randrange(1, 40))
            c["b"] = digits(rng, rng.randrange(1, 40))
        c["a"] *= rng.choice([1, -1])
        c["b"] *= rng.choice([1, -1])
        if rng.random() < 0.5:
            c["a"], c["b"] = c["b"], c["a"]
    elif fn in ("square", "invert", "neg", "abs", "bool", "get_sign", "bit_length", "bit_count",
                "sizeof", "ratio"):
        c["a"] = edge_int(rng)
    elif fn in ("true_div", "true_div_round"):
        style = rng.randrange(8)
        if style == 0:
            c["a"], c["b"] = edge_int(rng), edge_int(rng)
        elif style == 5:
            # exact halfway quotients and one off, with an odd divisor (the remainder sets inexact)
            # at every exponent from the subnormals to the overflow edge
            b = rng.choice([1, 3, 5, 7, (1 << 30) + 1, (1 << 61) - 1, digits(rng, rng.randrange(1, 4)) | 1])
            m = (1 << rng.choice([52, 52, 53, 1, 20, 51])) + rng.randrange(1 << 20)
            e = rng.choice([rng.randrange(-1140, 1030), -1075, -1074, -1076, -1022, -1023, 970, 971, 1023])
            num = (2 * m + 1) * abs(b) + rng.choice([0, 0, 1, -1])
            if e >= 0:
                c["a"], c["b"] = num << e, b * 2
            else:
                c["a"], c["b"] = num, (b * 2) << -e
        elif style == 6:
            # zero operands and tiny/huge magnitudes on either side
            c["a"] = rng.choice([0, 1, -1, digits(rng, rng.randrange(1, 40))])
            c["b"] = rng.choice([0, 0, 1, -1, digits(rng, rng.randrange(1, 40)), 1 << rng.randrange(1070, 1200)])
        elif style == 7:
            # the fast path edge: both operands below or at 2**53, one digit past it
            c["a"] = rng.choice([(1 << 53) - 1, 1 << 53, (1 << 53) + 1, (1 << 60) - 1, rng.randrange(1, 1 << 53)])
            c["b"] = rng.choice([1, 3, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, rng.randrange(1, 1 << 53)])
        elif style == 1:
            # ties and near-ties at the 53-bit boundary
            k = rng.randrange(54, 70)
            c["a"] = ((1 << 53) + rng.randrange(-3, 4)) << rng.randrange(0, 12)
            c["b"] = (1 << rng.randrange(0, k)) * rng.choice([1, 1, 3, 5])
        elif style == 2:
            # the overflow boundary
            e = rng.randrange(1000, 1100)
            c["a"] = ((1 << 53) - rng.randrange(0, 3)) << rng.randrange(960, 1100)
            c["b"] = (1 << (e - 1000)) + rng.choice([0, 0, 1])
        elif style == 3:
            # the subnormal and underflow boundary, where double rounding would show
            c["a"] = rng.randrange(1, 1 << 60)
            c["b"] = (1 << rng.randrange(1010, 1140)) + rng.choice([0, 0, 1, rng.randrange(1 << 60)])
        else:
            c["a"] = digits(rng, rng.randrange(1, 60)) * rng.choice([1, -1])
            c["b"] = (digits(rng, rng.randrange(1, 60)) + 1) * rng.choice([1, -1])
        if style != 0:
            c["a"] *= rng.choice([1, -1])
            c["b"] *= rng.choice([1, -1])
    elif fn in ("as_double", "as_double_round", "as_double_capi"):
        k = rng.choice([30, 31, 52, 53, 54, 55, 56, 57, 60, 61, 64, 85, 86, 100, 1000, 1022, 1023, 1024, 1025,
                        rng.randrange(31, 1100)])
        v = ((1 << 53) + rng.randrange(-3, 4)) << max(k - 53, 0) if k >= 53 else rng.randrange(1 << (k - 1), 1 << k)
        if k > 54:
            # halfway cases, one ulp either side, and sticky bits far below
            v += rng.choice([0, 0, 1, -1, 1 << (k - 54), -(1 << (k - 54)), (1 << (k - 54)) + 1,
                             (1 << (k - 54)) - 1, 3 << (k - 55), (1 << (k - 54)) + (1 << rng.randrange(0, k - 54))])
        c["a"] = rng.choice([v, -v, v, -v, edge_int(rng), ((1 << 1024) - (1 << 970)) + rng.randrange(-2, 3),
                             -((1 << 1024) - (1 << 970)) + rng.randrange(-2, 3), (1 << 30) - 1, 1 << 30,
                             -(1 << 30), rng.randrange(-(1 << 30), 1 << 30), (1 << 54) + 3, (1 << 53) + 1])
        if fn == "as_double_capi":
            c["kind"] = rng.choice(["int", "int", "int", "null", "other"])
    elif fn == "from_double":
        c["bits"] = rng.choice([
            0, 1 << 63, 0x7ff << 52, (0x7ff << 52) + (1 << 63), (0x7ff << 52) + 1,
            rng.getrandbits(64), (rng.randrange(1023, 1100) << 52) + rng.getrandbits(52),
            ((1023 + 63) << 52) + rng.choice([0, 1]), (((1023 + 63) << 52) | (1 << 63)) + rng.choice([0, 1]),
            ((1023 + 63) << 52) - rng.choice([1, 2]), (((1023 + 63) << 52) | (1 << 63)) - rng.choice([1, 2]),
            ((1023 + rng.randrange(-3, 110)) << 52) + rng.choice([0, 1, (1 << 52) - 1, rng.getrandbits(52)])
            + rng.choice([0, 1 << 63]),
            0x4004000000000000, 0xc004000000000000, rng.getrandbits(52), 0x7fefffffffffffff,
            0xffefffffffffffff, (0x7ff << 52) + (1 << 51) + rng.choice([0, 1 << 63])])
    elif fn == "int_new":
        # the paths that stop before a parser: the parsers have their own cases
        kind = rng.choice(["none", "str", "other"])
        c["kind"] = kind
        c["base"] = rng.choice([None, -(1 << 70), -1, 1, 37, 38, 1 << 70, 0, 2, 10, 36])
        if kind == "str" and c["base"] in (None, 0, 2, 10, 36):
            c["base"] = 1
        if kind == "other":
            c["x"] = edge_int(rng)
    elif fn == "from_native":
        n = rng.randrange(1, 12)
        c["bs"] = [rng.choice([0, 1, 127, 128, 255, rng.randrange(256)]) for _ in range(n)]
        c["flags"] = rng.choice([-1, 0, 1, 2, 3, 4, 5, 6, 7])
        c["unsigned"] = rng.random() < 0.5
    elif fn == "native":
        n = rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17])
        c["n"], c["ub"] = n, rng.random() < 0.5
        k = 8 * n + rng.choice([-2, -1, 0, 1, 2])
        v = (1 << k) + rng.choice([-1, 0, 0, 1])
        c["a"] = rng.choice([v, -v, edge_int(rng, ("small", "digits")), 1 << (8 * n - 1), -(1 << (8 * n - 1))])
    elif fn == "fixed":
        n, u = rng.choice([4, 8]), rng.random() < 0.5
        c["n"], c["ub"] = n, u
        k = 8 * n + rng.choice([-2, -1, 0, 1])
        v = (1 << k) + rng.choice([-1, 0, 1])
        c["a"] = rng.choice([v, -v, edge_int(rng, ("small", "digits"))])
    elif fn == "byte_array_w":
        # PyLong_AsNativeBytes on a non-compact int calls _PyLong_AsByteArray(v, buffer,
        # n, 1, 1, 0) on the caller's buffer (:1406), which starts as 0xAA bytes.
        x = edge_int(rng, ("digits", "digits", "kara"))
        if abs(x) < B:
            x = (B + rng.randrange(0, 3)) * rng.choice([1, -1])
        c["a"] = x
        nb = abs(x).bit_length() // 8
        c["n"] = max(1, rng.choice([1, 2, 7, 8, 9, 16, nb - 1, nb, nb + 1, nb + 2, rng.randrange(1, nb + 3)]))
    elif fn == "richcmp":
        # Equal digit counts with a difference in the top, middle or bottom digit,
        # differing counts, both signs, the compact path, and the same object.
        x = edge_int(rng)
        k = rng.random()
        if k < 0.3:
            y = x + rng.choice([1, -1]) * (1 << (30 * rng.randrange(0, max(1, abs(x).bit_length() // 30 + 1))))
        elif k < 0.5:
            y = rng.choice([x, -x, x + 1, x - 1])
        else:
            y = edge_int(rng)
        c["a"], c["b"] = x, y
        c["same"] = rng.random() < 0.15
        if c["same"]:
            c["b"] = x
        c["other"] = rng.random() < 0.1
    elif fn in ("as_long_overflow", "as_long", "as_int", "as_ssize", "as_ulong", "as_size_t", "as_mask",
                "as_longlong", "as_ulonglong", "void_ptr", "as_longlong_overflow"):
        # Two digits and three: the unrolled digits, then the first test of the loop.
        base = rng.choice([0, 1, B - 1, B, 1 << 31, (1 << 31) - 1, P63, P63 - 1, P64, P64 - 1, 1 << 90,
                           1 << 60, (1 << 60) - 1, 1 << 94, 1 << 120, (1 << 34) << 30, ((1 << 34) - 1) << 30,
                           (((1 << 34) - 1) << 30) | (B - 1)])
        v = base + rng.randrange(-2, 3)
        c["a"] = rng.choice([v, -v, edge_int(rng)])
    elif fn == "from_c":
        v = rng.choice([0, 1, 5, 6, 256, 257, B - 1, B, B + 1, 1 << 31, P63 - 1, rng.randrange(P63)])
        c["a"] = rng.choice([v, -v, P63, P64 - 1, -P63])
    elif fn in ("bool_repr", "bool_invert"):
        c["a"] = rng.random() < 0.5
    elif fn == "bool_fromlong":
        # Every C long; ok > 0, ok & 1 and a 32-bit truncation each differ somewhere here.
        v = rng.choice([0, 1, 2, 3, 255, 256, 1 << 31, 1 << 32, (1 << 32) + 1, 1 << 62, P63 - 1,
                        rng.randrange(P63), rng.randrange(1 << 33)])
        c["a"] = rng.choice([v, -v, -P63])
    elif fn == "bool_op":
        c["op"] = rng.choice(["and", "or", "xor"])
        c["a"] = rng.choice([True, False, edge_int(rng), 0, 1])
        c["b"] = rng.choice([True, False, edge_int(rng), 0, 1])
    elif fn in ("divmod", "floordiv", "mod"):
        c["a"], c["b"] = edge_int(rng), edge_int(rng)
    elif fn == "lopsided":
        c["fn"] = "mul"
        n = rng.randrange(71, 110)
        c["a"] = digits(rng, n) * rng.choice([1, -1])
        c["b"] = digits(rng, rng.randrange(2 * n, 5 * n)) * rng.choice([1, -1])
    elif fn == "balanced":
        # the Karatsuba split itself: both operands above the cutoff, within a factor of two
        c["fn"] = "mul"
        n = rng.randrange(71, 320)
        c["a"] = digits(rng, n) * rng.choice([1, -1])
        c["b"] = digits(rng, rng.randrange(n, 2 * n)) * rng.choice([1, -1])
    elif fn == "bigsquare":
        c["fn"] = "square"
        c["a"] = digits(rng, rng.randrange(139, 420)) * rng.choice([1, -1])
    elif fn == "knuth":
        v, w = knuth_pair(rng)
        c["fn"] = rng.choice(["divmod", "floordiv", "mod"])
        c["a"], c["b"] = v * rng.choice([1, -1]), w * rng.choice([1, -1])
    elif fn == "bigdiv":
        c["fn"] = rng.choice(["divmod", "floordiv", "mod"])
        c["a"] = digits(rng, rng.randrange(450, 700)) * rng.choice([1, -1])
        c["b"] = (digits(rng, rng.randrange(290, 320)) + 1) * rng.choice([1, -1])
    elif fn == "rshift":
        c["a"] = edge_int(rng)
        c["b"] = rng.choice([0, 1, 29, 30, 31, 59, 60, 61, 90, rng.randrange(400), rng.randrange(-3, 3),
                             P63 - 1, P63, P64, 1 << 70])
    elif fn == "lshift":
        c["a"] = edge_int(rng)
        c["b"] = rng.choice([0, 1, 29, 30, 31, 59, 60, 61, 90, rng.randrange(400), rng.randrange(-3, 3)])
        if rng.random() < 0.05 and c["a"]:
            c["b"] = rng.choice([P63, P64, 1 << 70])
    elif fn == "pow":
        c["a"] = rng.choice([0, 1, -1, 2, -2, 3, 10, B - 1, rng.randrange(-50, 50)])
        c["b"] = rng.choice([0, 1, 2, 3, 4, 5, 7, 31, 32, 63, 64, 65, rng.randrange(120)])
    elif fn == "powmod":
        c["a"] = edge_int(rng, ("small", "digits"))
        c["c"] = rng.choice([0, 1, -1, 2, -2, 3, 7, B - 1, B, B + 1,
                             edge_int(rng, ("small", "digits")),
                             edge_int(rng, ("small", "digits"))])
        c["b"] = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, B - 1, B, B + 1, B * B - 1, B * B, B * B + 1,
                             digits(rng, 3), digits(rng, 4), rng.randrange(-5, 0),
                             digits(rng, rng.randrange(1, 4))])
    return c


KERNEL_FNS = {"fmt_c", "fmt_w", "fmt_b", "int_format", "xmul", "xdivrem", "pylong_new", "small",
              "bitlen_d", "get_info", "compact_api", "export"}


def with_limit(lim, f):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(lim)
    try:
        return f()
    finally:
        sys.set_int_max_str_digits(old)


def run_kernel(c):
    fn = c["fn"]
    if fn == "fmt_c":
        kind = c["kind"]
        if kind == "null":
            return with_limit(c["lim"], lambda: FMT_PTR(None, c["base"]))
        if kind == "other":
            arg = {"str": "x", "float": 1.5}[c["tp"]]
        else:
            arg = bool(c["v"]) if c["bool"] else c["v"]
        return with_limit(c["lim"], lambda: FMT_OBJ(arg, c["base"]))
    if fn == "fmt_w":
        v, base, alt, pre = c["v"], c["base"], c["alt"], c["pre"]
        if base == 2:
            return with_limit(c["lim"], lambda: format(v, "#b" if alt else "b"))
        ch = {8: "o", 10: "d", 16: "x"}[base]
        pat = pre.replace("%", "%%") + "%" + ("#" if alt else "") + ch
        return with_limit(c["lim"], lambda: pat % v)
    if fn == "fmt_b":
        v, base, alt, pre = c["v"], c["base"], c["alt"], c["pre"]
        ch = {8: "o", 10: "d", 16: "x"}[base]
        pat = (pre.replace("%", "%%") + "%" + ("#" if alt else "") + ch).encode()
        return with_limit(c["lim"], lambda: list(pat % v))
    if fn == "int_format":
        v = bool(c["v"]) if c["bool"] else c["v"]
        return with_limit(4300, lambda: format(v, c["spec"]))
    if fn == "xmul":
        a = c["a"]
        return a * a if c["same"] else a * c["b"]
    if fn == "xdivrem":
        return list(divmod(c["a"], c["b"]))
    if fn == "pylong_new":
        r = PYLONG_NEW(c["n"])
        assert c["n"] == 0
        return r
    if fn == "small":
        k = c["k"]
        x = 1 << 40
        y = x + k
        r = y - x
        return [r, r is int(str(k))]
    if fn == "bitlen_d":
        return c["d"].bit_length()
    if fn == "get_info":
        return [[n, getattr(sys.int_info, n)] for n in
                ("bits_per_digit", "sizeof_digit", "default_max_str_digits", "str_digits_check_threshold")]
    if fn == "compact_api":
        import _testcapi
        return list(_testcapi.call_long_compact_api(c["v"]))
    if fn == "export":
        import _testcapi
        arg = c["v"] if c["kind"] == "int" else {"str": "x", "float": 1.5}[c["tp"]]
        r = _testcapi.pylong_export(arg)
        if isinstance(r, tuple):
            return ["d", r[0], list(r[1]), len(r[1])]
        return ["v", r]
    raise ValueError(fn)


def inf_bits(negative):
    return (0x7ff << 52) + ((1 << 63) if negative else 0)


def run_python(c):
    fn = c["fn"]
    a = c.get("a")
    b = c.get("b")

    if fn in KERNEL_FNS:
        return common.py_result(lambda: run_kernel(c))

    def thunk():
        if fn == "compact":
            f = warmed(c["op"])
            return f(a, b)
        if fn == "add":
            return a + b
        if fn == "sub":
            return a - b
        if fn == "mul":
            return a * b
        if fn == "square":
            return a * a
        if fn == "divmod":
            return list(divmod(a, b))
        if fn == "floordiv":
            return a // b
        if fn == "mod":
            return a % b
        if fn == "rshift":
            return a >> b
        if fn == "lshift":
            return a << b
        if fn == "and":
            return a & b
        if fn == "or":
            return a | b
        if fn == "xor":
            return a ^ b
        if fn == "invert":
            return ~a
        if fn == "neg":
            return -a
        if fn == "abs":
            return abs(a)
        if fn == "bool":
            return bool(a)
        if fn == "pow":
            return a ** b
        if fn == "powmod":
            return pow(a, b, c["c"])
        if fn == "as_long_overflow":
            o = ctypes.c_int(0)
            r = API.PyLong_AsLongAndOverflow(a, ctypes.byref(o))
            return [r, o.value]
        if fn == "as_longlong_overflow":
            o = ctypes.c_int(0)
            r = API.PyLong_AsLongLongAndOverflow(a, ctypes.byref(o))
            return [r, o.value]
        if fn == "byte_array_w":
            n = c["n"]
            buf = (ctypes.c_ubyte * n)(*([0xAA] * n))
            API.PyLong_AsNativeBytes(a, buf, n, 1)
            return int.from_bytes(bytes(buf), "little")
        if fn == "richcmp":
            y = "s" if c["other"] else (a if c["same"] else b)
            ops = (int.__lt__, int.__le__, int.__eq__, int.__ne__, int.__gt__, int.__ge__)
            rs = [f(a, y) for f in ops]
            if c["same"] and not c["other"]:
                assert y is a
            return ["NI" if r is NotImplemented else r for r in rs]
        if fn == "as_long":
            return API.PyLong_AsLong(a)
        if fn == "as_int":
            return API.PyLong_AsInt(a)
        if fn == "as_ssize":
            return API.PyLong_AsSsize_t(a)
        if fn == "as_ulong":
            return API.PyLong_AsUnsignedLong(a)
        if fn == "as_size_t":
            return API.PyLong_AsSize_t(a)
        if fn == "as_mask":
            x, y = API.PyLong_AsUnsignedLongMask(a), API.PyLong_AsUnsignedLongLongMask(a)
            assert x == y
            return x
        if fn == "true_div_round":
            # the statement FloatConv.trueDivSpec, against / itself
            return struct.unpack("<Q", struct.pack("<d", a / b))[0]
        if fn == "as_double_round":
            try:
                return struct.unpack("<Q", struct.pack("<d", float(a)))[0]
            except OverflowError:
                return inf_bits(a < 0)
        if fn == "true_div":
            return struct.unpack("<Q", struct.pack("<d", a / b))[0]
        if fn == "as_double":
            return struct.unpack("<Q", struct.pack("<d", float(a)))[0]
        if fn == "as_double_capi":
            import _testlimitedcapi
            arg = {"null": None, "other": "x", "int": a}[c["kind"]]
            return struct.unpack("<Q", struct.pack("<d", _testlimitedcapi.pylong_asdouble(arg)))[0]
        if fn == "from_double":
            return int(struct.unpack("<d", struct.pack("<Q", c["bits"]))[0])
        if fn == "int_new":
            kind, base = c["kind"], c["base"]
            kw = {} if base is None else {"base": max(min(base, sys.maxsize), -sys.maxsize - 1)}
            return int(**kw) if kind == "none" else int("0" if kind == "str" else c["x"], **kw)
        if fn == "from_native":
            raw = bytes(c["bs"])
            call = API.PyLong_FromUnsignedNativeBytes if c["unsigned"] else API.PyLong_FromNativeBytes
            return call(raw, len(raw), c["flags"])
        if fn == "as_longlong":
            return API.PyLong_AsLongLong(a)
        if fn == "as_ulonglong":
            return API.PyLong_AsUnsignedLongLong(a)
        if fn == "void_ptr":
            return API.PyLong_AsVoidPtr(a) or 0
        if fn == "native":
            n = c["n"]
            buf = (ctypes.c_ubyte * n)()
            r = API.PyLong_AsNativeBytes(a, buf, n, 1 | (4 if c["ub"] else 0))
            return [r, int.from_bytes(bytes(buf), "little")]
        if fn == "fixed":
            name, ct = FIXED[(c["n"], c["ub"])]
            out = ct(0)
            getattr(API, name)(a, ctypes.byref(out))
            return out.value
        if fn == "from_c":
            return API.PyLong_FromUnsignedLongLong(a) if a >= 0 else API.PyLong_FromLongLong(a)
        if fn == "get_sign":
            o = ctypes.c_int(9)
            API.PyLong_GetSign(a, ctypes.byref(o))
            return o.value
        if fn == "gcd":
            import math
            return math.gcd(a, b)
        if fn == "bit_length":
            return a.bit_length()
        if fn == "bit_count":
            return a.bit_count()
        if fn == "hash":
            return hash(a)
        if fn == "sizeof":
            return a.__sizeof__()
        if fn == "ratio":
            r = a.as_integer_ratio()
            return [r[0], r[1], a.real, a.imag, a.numerator, a.denominator, a.conjugate(),
                    a.__getnewargs__()[0], a.is_integer()]
        if fn == "int_info":
            return list(sys.int_info)
        if fn == "bool_repr":
            return repr(a)
        if fn == "bool_fromlong":
            r = API.PyBool_FromLong(a)
            assert r is True or r is False
            return [r, repr(r)]
        if fn == "bool_invert":
            return ~a
        if fn == "bool_op":
            return {"and": a & b, "or": a | b, "xor": a ^ b}[c["op"]]
        raise ValueError(fn)

    return common.py_result(thunk)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
