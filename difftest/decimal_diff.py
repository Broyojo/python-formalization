"""Differential test: Lean model of decimal vs. the running CPython's two twins.

Usage: python3 difftest/decimal_diff.py [--cases N] [--seed S]

Exits non-zero on any mismatch. See difftest/common.py.

`fn` names ending in `_py` run against `_pydecimal`, `_c` against `_decimal`;
`op` cases carry `"impl": "py" | "c"`. A decimal travels as
["F", neg, "<coeff digits>", exp] | ["I", neg] | ["N", neg, signaling, "<payload>"]
and is rebuilt on the Python side from a tuple (which neither twin limits).
Ints travel as hex(i). Strings and format specs travel as code point lists.
"""

import fractions
import math
import random
import struct
import sys
import warnings

try:
    import _decimal as C
except ImportError:  # an interpreter built without libmpdec: only the _pydecimal-only modes run
    C = None
import _pydecimal as P

import common
import os

ONLY = os.environ.get("DECIMAL_DIFF_ONLY", "")

warnings.simplefilter("ignore")

MODS = {"py": P, "c": C} if C is not None else {"py": P}
ROUNDINGS = ["ROUND_UP", "ROUND_DOWN", "ROUND_CEILING", "ROUND_FLOOR", "ROUND_HALF_UP",
             "ROUND_HALF_DOWN", "ROUND_HALF_EVEN", "ROUND_05UP"]
SIGNALS = ["Clamped", "InvalidOperation", "DivisionByZero", "Inexact", "Rounded",
           "Subnormal", "Overflow", "Underflow"]
ND_ZEROS = [0x30, 0x660, 0x6f0, 0x966, 0xff10, 0x1d7ce, 0x104a0, 0x1e950, 0x11de0]  # 0x11de0: Unicode 17
SPACES = [0x20, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x1c, 0x1f, 0x85, 0xa0, 0x1680, 0x2000,
          0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000]
FOLDS = {"i": ["I", "İ", "ı"], "s": ["S", "ſ"]}


# ---------------------------------------------------------------- encodings

def enc_dec(d):
    t = d.as_tuple()
    digits = "".join(map(str, t.digits))
    if t.exponent == "F":
        return ["I", t.sign == 1]
    if t.exponent in ("n", "N"):
        return ["N", t.sign == 1, t.exponent == "N", digits.lstrip("0") or "0"]
    return ["F", t.sign == 1, digits or "0", t.exponent]


def build(M, j):
    if j[0] == "I":
        return M.Decimal((int(j[1]), (0,), "F"))
    if j[0] == "N":
        p = j[3] if j[3] != "0" else ""
        return M.Decimal((int(j[1]), tuple(map(int, p)), "N" if j[2] else "n"))
    if j[0] == "Fh":
        return M.Decimal((int(j[1]), tuple(map(int, j[2])), int(j[3], 16)))
    return M.Decimal((int(j[1]), tuple(map(int, j[2])), j[3]))


def hexint(i):
    return ("-" if i < 0 else "") + "0x" + format(abs(i), "x")


def cps(s):
    return [ord(c) for c in s]


def pyval(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return {"b": v}
    if isinstance(v, int):
        return {"i": v}
    return {"s": v}


def unpyval(j):
    if j is None:
        return None
    if "b" in j:
        return j["b"]
    if "i" in j:
        return j["i"]
    return j["s"]


# ---------------------------------------------------------------- generators

def gen_coeff(rng, huge=False):
    k = rng.random()
    if huge and k < 0.05:
        n = rng.choice([4299, 4300, 4301, 4302, 5000, 2200])
        return str(rng.randrange(1, 10)) + "".join(rng.choice("0123456789") for _ in range(n - 1))
    if k < 0.15:
        return rng.choice(["0", "1", "5", "9", "10", "15", "25", "50", "95", "99", "100", "105", "999",
                           "1000", "9999999999999999999999999999", "5000000000000000000000000000",
                           "4999999999999999999999999999", "10000000000000000000000000000"])
    nd = rng.choice([1, 1, 2, 3, 4, 5, 9, 18, 19, 20, 27, 28, 29, 30, 40, 60])
    if rng.random() < 0.3:
        body = rng.choice(["9", "5", "0", "4"]) * nd
        return str(int(rng.choice(["1", "2", "5", "9"]) + body))
    return str(rng.randrange(0, 10 ** nd))


def gen_exp(rng, wide=False):
    choices = [0, 0, 0, -1, -2, 1, 2, -3, 3, -5, 5, -6, -7, -10, 10, -28, -30, 28, rng.randint(-40, 40),
               rng.randint(-12, 12)]
    if wide:
        choices += [rng.randint(-1100, 1100), 999, -999, 1000, -1010, -1020, 999999, -999999,
                    -1000026, 10 ** 18 - 1, -(10 ** 18) + 1, 2 * 10 ** 18, -2 * 10 ** 18]
    return rng.choice(choices)


def gen_dec(rng, huge=False, wide=False, special=0.08):
    if rng.random() < special:
        k = rng.randrange(4)
        neg = rng.random() < 0.5
        if k == 0:
            return ["I", neg]
        p = rng.choice(["0", "0", "1", "12", "123456789", "9" * 30])
        return ["N", neg, k == 1, p]
    return ["F", rng.random() < 0.4, gen_coeff(rng, huge), gen_exp(rng, wide)]


def rand_digit_char(rng, ascii_only=False):
    d = rng.randrange(10)
    if ascii_only or rng.random() < 0.8:
        return chr(0x30 + d)
    return chr(rng.choice(ND_ZEROS) + d)


def rand_word(rng, w):
    out = []
    for ch in w:
        r = rng.random()
        if ch in FOLDS and r < 0.08:
            out.append(rng.choice(FOLDS[ch]))
        elif r < 0.5:
            out.append(ch.upper())
        else:
            out.append(ch)
    return "".join(out)


def gen_numeric_string(rng):
    parts = []
    if rng.random() < 0.3:
        parts.append(rng.choice("+-"))
    k = rng.random()
    if k < 0.12:
        parts.append(rand_word(rng, rng.choice(["inf", "infinity", "infinit", "infinityy", "in"])))
    elif k < 0.24:
        if rng.random() < 0.5:
            parts.append(rand_word(rng, "s"))
        parts.append(rand_word(rng, rng.choice(["nan", "nan", "na"])))
        parts.append("".join(rand_digit_char(rng) for _ in range(rng.choice([0, 0, 1, 2, 5, 30]))))
    else:
        n_int = rng.choice([0, 1, 1, 2, 3, 5, 10, 28, 30])
        if rng.random() < 0.01:
            n_int = rng.choice([4299, 4300, 4301])
        lead0 = rng.choice([0, 0, 0, 1, 2])
        parts.append("0" * lead0 + "".join(rand_digit_char(rng) for _ in range(n_int)))
        if rng.random() < 0.4:
            parts.append(".")
            parts.append("".join(rand_digit_char(rng) for _ in range(rng.choice([0, 1, 2, 3, 7, 30]))))
        if rng.random() < 0.4:
            parts.append(rng.choice("eE"))
            if rng.random() < 0.5:
                parts.append(rng.choice("+-"))
            nd = rng.choice([0, 1, 1, 2, 3, 18, 19, 20])
            if rng.random() < 0.005:
                nd = 4301
            parts.append("".join(rand_digit_char(rng) for _ in range(nd)))
    s = "".join(parts)
    # underscores, junk, whitespace
    if rng.random() < 0.2 and s:
        i = rng.randrange(len(s) + 1)
        s = s[:i] + "_" * rng.choice([1, 1, 2]) + s[i:]
    if rng.random() < 0.05 and s:
        i = rng.randrange(len(s) + 1)
        s = s[:i] + rng.choice(["x", "\x00", ".", "e", "+", "é", " ", " ", "ı", "ſ"]) + s[i:]
    if rng.random() < 0.2:
        s = "".join(chr(rng.choice(SPACES)) for _ in range(rng.randrange(1, 3))) + s
    if rng.random() < 0.2:
        s = s + "".join(chr(rng.choice(SPACES)) for _ in range(rng.randrange(1, 3)))
    return s


def gen_tuple_item_digit(rng):
    k = rng.random()
    if k < 0.85:
        return {"i": rng.randrange(10)}
    if k < 0.9:
        return {"b": rng.random() < 0.5}
    return rng.choice([{"i": 10}, {"i": -1}, {"i": 2 ** 64}, {"s": "1"}, None])


def gen_tuple(rng):
    sign = rng.choice([{"i": 0}, {"i": 1}, {"i": 0}, {"i": 1}, {"b": True}, {"b": False}, {"i": 2},
                       {"i": -1}, {"i": 2 ** 64}, {"s": "0"}, None])
    if rng.random() < 0.05:
        digits = None
    else:
        digits = [gen_tuple_item_digit(rng) if rng.random() < 0.3 else {"i": rng.randrange(10)}
                  for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 20, 30]))]
        if rng.random() < 0.3 and digits:
            digits[0] = {"i": 0}
    exp = rng.choice([{"i": gen_exp(rng, True)}, {"i": gen_exp(rng)}, {"i": gen_exp(rng)},
                      {"s": "F"}, {"s": "n"}, {"s": "N"}, {"s": "x"}, {"b": True}, None,
                      {"i": 2 ** 63}, {"i": -(2 ** 63) - 1}])
    return sign, digits, exp


def gen_spec(rng):
    s = ""
    if rng.random() < 0.3:
        if rng.random() < 0.5:
            s += rng.choice(["x", "*", "0", " ", "é", "{", "\x00", "<", "\n", "1", "_", ",",
                             ".", "\ud800", "\U0001F600", "z"])
        s += rng.choice("<>=^")
    if rng.random() < 0.3:
        s += rng.choice("+- ")
    if rng.random() < 0.15:
        s += "z"
    if rng.random() < 0.15:
        s += "#"
    if rng.random() < 0.2:
        s += "0"
    if rng.random() < 0.4:
        s += rng.choice(["0", "1", "5", "10", "20", "007", "١٠"])
    if rng.random() < 0.3:
        s += rng.choice(",_")
    if rng.random() < 0.4:
        s += "."
        if rng.random() < 0.85:
            s += rng.choice(["0", "1", "2", "5", "28", "٢"])
        if rng.random() < 0.2:
            s += rng.choice(",_")
    if rng.random() < 0.8:
        s += rng.choice("eEfFgG%nN") if rng.random() < 0.95 else rng.choice("dxbs")
    if rng.random() < 0.08:
        i = rng.randrange(len(s) + 1)
        s = s[:i] + rng.choice(["\x00", "\x00junk", "\ud800", "\udfff"]) + s[i:]
    if rng.random() < 0.01:
        s = rng.choice(["00", "0>", "00>5", ".", ",_", "_,", ",,", ".,_", "0,", "+0", "z0", "#0",
                        "\x00", "\x00\x00", "\x00<5", "5\x00", "\x00>10\x00x", "1" * 4301, ".1" + "0" * 4300])
    return s


def gen_ctx(rng):
    return {"prec": rng.choice([1, 2, 3, 5, 9, 16, 28, 30]),
            "rounding": rng.choice(ROUNDINGS),
            "emin": rng.choice([-999999, -999, -30, -5, -1, 0]),
            "emax": rng.choice([999999, 999, 30, 5, 1, 0]),
            "clamp": rng.choice([0, 1]), "capitals": rng.choice([0, 1, 1]),
            "traps": [t for t in SIGNALS if rng.random() < 0.15]}


# Methods checked generically, name -> how the Python side calls them.
METHODS = {
    "neg": lambda M, a, b, t: -a, "pos": lambda M, a, b, t: +a, "abs": lambda M, a, b, t: abs(a),
    "copy_abs": lambda M, a, b, t: a.copy_abs(), "copy_negate": lambda M, a, b, t: a.copy_negate(),
    "bool": lambda M, a, b, t: bool(a), "adjusted": lambda M, a, b, t: a.adjusted(),
    "is_nan": lambda M, a, b, t: a.is_nan(), "is_qnan": lambda M, a, b, t: a.is_qnan(),
    "is_snan": lambda M, a, b, t: a.is_snan(), "is_infinite": lambda M, a, b, t: a.is_infinite(),
    "is_finite": lambda M, a, b, t: a.is_finite(), "is_signed": lambda M, a, b, t: a.is_signed(),
    "is_zero": lambda M, a, b, t: a.is_zero(), "is_canonical": lambda M, a, b, t: a.is_canonical(),
    "is_normal": lambda M, a, b, t: a.is_normal(), "is_subnormal": lambda M, a, b, t: a.is_subnormal(),
    "number_class": lambda M, a, b, t: a.number_class(), "same_quantum": lambda M, a, b, t: a.same_quantum(b),
    "radix": lambda M, a, b, t: a.radix(), "canonical": lambda M, a, b, t: a.canonical(),
    "conjugate": lambda M, a, b, t: a.conjugate(), "real": lambda M, a, b, t: a.real,
    "imag": lambda M, a, b, t: a.imag,
    "eq": lambda M, a, b, t: a == b, "lt": lambda M, a, b, t: a < b, "le": lambda M, a, b, t: a <= b,
    "gt": lambda M, a, b, t: a > b, "ge": lambda M, a, b, t: a >= b,
    "compare": lambda M, a, b, t: a.compare(b), "compare_signal": lambda M, a, b, t: a.compare_signal(b),
    "compare_total_mag": lambda M, a, b, t: int(a.compare_total_mag(b)),
    "max": lambda M, a, b, t: a.max(b), "min": lambda M, a, b, t: a.min(b),
    "max_mag": lambda M, a, b, t: a.max_mag(b), "min_mag": lambda M, a, b, t: a.min_mag(b),
    "logb": lambda M, a, b, t: a.logb(), "logical_and": lambda M, a, b, t: a.logical_and(b),
    "logical_or": lambda M, a, b, t: a.logical_or(b), "logical_xor": lambda M, a, b, t: a.logical_xor(b),
    "logical_invert": lambda M, a, b, t: a.logical_invert(), "rotate": lambda M, a, b, t: a.rotate(b),
    "shift": lambda M, a, b, t: a.shift(b), "scaleb": lambda M, a, b, t: a.scaleb(b),
    "next_minus": lambda M, a, b, t: a.next_minus(), "next_plus": lambda M, a, b, t: a.next_plus(),
    "next_toward": lambda M, a, b, t: a.next_toward(b), "fma": lambda M, a, b, t: a.fma(b, t),
    "to_eng_string": lambda M, a, b, t: cps(a.to_eng_string()), "repr": lambda M, a, b, t: cps(repr(a)),
    "truediv": lambda M, a, b, t: a / b, "floordiv": lambda M, a, b, t: a // b,
    "mod": lambda M, a, b, t: a % b, "divmod": lambda M, a, b, t: divmod(a, b),
    "remainder_near": lambda M, a, b, t: a.remainder_near(b),
}
LOGICAL = {"logical_and", "logical_or", "logical_xor", "logical_invert"}
SMALL_INT = {"rotate", "shift", "scaleb"}


def gen_method(rng):
    name = rng.choice(list(METHODS))
    impl = rng.choice(["py", "c"])
    a, b, t = gen_dec(rng, wide=True), gen_dec(rng, wide=True), gen_dec(rng, wide=True, special=0.15)
    ctx = gen_ctx(rng)
    if rng.random() < 0.25:
        b = a if rng.random() < 0.5 else (["F", not a[1], a[2], a[3]] if a[0] == "F" else b)
    if name in LOGICAL and rng.random() < 0.9:
        n = rng.choice([1, 2, 3, 5, 9, 30])
        a = ["F", False, str(int("".join(rng.choice("01") for _ in range(n)))), 0]
        b = ["F", False, str(int("".join(rng.choice("01") for _ in range(n)))), 0]
    if name in SMALL_INT and rng.random() < 0.9:
        n = rng.randint(-35, 35)
        b = ["F", n < 0, str(abs(n)), 0]
    if name == "scaleb" and rng.random() < 0.15:
        # int(other) of an integral second operand: the 4300-digit limit, before the range test.
        impl = "py"
        b = ["F", rng.random() < 0.5, "1" + "0" * rng.choice([4298, 4299, 4300, 5000]), 0]
        if rng.random() < 0.3:
            a = ["I", rng.random() < 0.5]
    if name == "remainder_near" and rng.random() < 0.15:
        # _WorkRep's int(self._int) on a coefficient around the limit, with expdiff in range.
        impl = "py"
        la, lb = rng.choice([1, 4299, 4300, 4301]), rng.choice([1, 4300, 4301])
        da = str(rng.randint(1, 9)) + "".join(rng.choice("0123456789") for _ in range(la - 1))
        db = str(rng.randint(1, 9)) + "".join(rng.choice("0123456789") for _ in range(lb - 1))
        ea = rng.randint(-5, 5) - la
        eb = ea + la - lb + rng.choice([-1, 0, 1, 2])
        a, b = ["F", rng.random() < 0.5, da, ea], ["F", rng.random() < 0.5, db, eb]
    if name == "logb" and rng.random() < 0.3:
        # Decimal(self.adjusted()) takes str(abs(adjusted)): the 4300-digit limit.
        impl = "py"
        d = a[2] if a[0] == "F" and a[2] != "0" else str(rng.randint(1, 10 ** rng.randint(1, 40)))
        adj = rng.choice([1, -1]) * (10 ** 4300 + rng.choice([-2, -1, 0, 1]))
        adj = rng.choice([adj, rng.choice(HUGE_INTS)])
        a = ["Fh", rng.random() < 0.5, d, hex(adj - len(d) + 1)]
    if name in ("next_plus", "next_minus", "next_toward") and rng.random() < 0.15:
        # __add__'s int(self._int) and str(result.int) limits, and _fix's on a large prec.
        impl = "py"
        n = rng.choice([1, 2, 4290, 4295, 4297, 4298, 4299, 4300, 4301])
        d = rng.choice(["1" + "0" * (n - 1), "9" * n,
                        str(rng.randint(1, 9)) + "".join(rng.choice("0123456789") for _ in range(n - 1))])
        a = ["F", rng.random() < 0.5, d, rng.choice([0, -n + 1, -n, 5, -40])]
        ctx = dict(ctx, prec=rng.choice([1, 28, 4296, 4298, 4300, 5000]))
    return {"mod": "decimal", "fn": "m", "m": name, "impl": impl, "ctx": ctx, "a": a, "b": b, "t": t}


# Context methods: name -> number of operands.
CMETHODS = dict.fromkeys(
    ["add", "subtract", "multiply", "divide", "divide_int", "divmod", "remainder", "compare",
     "compare_signal", "max", "max_mag", "min", "min_mag", "next_toward", "quantize", "remainder_near",
     "rotate", "scaleb", "shift", "compare_total", "compare_total_mag", "copy_sign", "same_quantum",
     "logical_and", "logical_or", "logical_xor"], 2)
CMETHODS.update(dict.fromkeys(
    ["abs", "logb", "logical_invert", "minus", "plus", "next_minus", "next_plus", "normalize",
     "to_integral_exact", "to_integral_value", "number_class", "is_normal", "is_subnormal",
     "to_eng_string", "to_sci_string", "copy_abs", "copy_negate", "copy_decimal", "is_finite",
     "is_infinite", "is_nan", "is_qnan", "is_signed", "is_snan", "is_zero", "canonical",
     "is_canonical"], 1))
CMETHODS["fma"] = 3
CMETHODS["radix"] = 0
ROPS = ["__rsub__", "__rtruediv__", "__rmod__", "__rfloordiv__", "__rdivmod__"]
ALL_SIGNALS = SIGNALS + ["FloatOperation"]
TMPL_DEFAULT = {"prec": "28", "rounding": "ROUND_HALF_EVEN", "Emin": "-999999", "Emax": "999999",
                "capitals": "1", "clamp": "0", "flags": [],
                "traps": ["DivisionByZero", "InvalidOperation", "Overflow"]}
ACTS = ["div00", "conv", "impossible", "invalid", "inexact", "divzero"]
INT_EDGES = [0, 1, -1, 2, 9, 10, 28, 999999, -999999, 2 ** 31 - 1, 2 ** 31, -2 ** 31, -2 ** 31 - 1,
             2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 999999999999999999,
             1000000000000000000, -999999999999999999, -1000000000000000000]


def gen_arg(rng, wide=True, fancy=False):
    k = rng.random()
    if k < 0.70:
        return ["dec", gen_dec(rng, wide=wide)]
    if k < 0.92:
        return ["int", str(rng.choice([0, 1, -1, 2, 7, 10, -10, 123, 10 ** 20, -10 ** 20]))]
    if fancy and rng.random() < 0.6:
        # str() of the operand raises: [10**5000] or Fraction(10**5000) (the int/str limit), or an
        # object whose __str__ raises (_pydecimal formats the operand; _decimal does not).
        return rng.choice([["other", "h", "list"], ["other", "h", "frac"], ["other", "r"]])
    return ["other"]


def gen_strkinds(rng, n):
    """Tuple elements: i(nt that prints), h(uge int, the limit), r(aising __str__)."""
    return [rng.choice("iiiihr") for _ in range(n)]


def gen_cm(rng):
    name = rng.choice(list(CMETHODS))
    impl = rng.choice(["py", "c"])
    a, b, t = (gen_arg(rng, fancy=impl == "py") for _ in range(3))
    if name in ("rotate", "shift", "scaleb") and rng.random() < 0.8:
        b = ["int", str(rng.randint(-35, 35))]
    if name.startswith("logical") and rng.random() < 0.9:
        n = rng.choice([1, 2, 3, 5, 9])
        a = ["int", str(int("".join(rng.choice("01") for _ in range(n))))]
        b = ["int", str(int("".join(rng.choice("01") for _ in range(n))))]
    if impl == "py" and rng.random() < 0.05:
        # "Unable to convert %s to Decimal" % () formats the tuple's items (_pydecimal only)
        tup = ["tuple", gen_strkinds(rng, rng.choice([0, 1, 1, 2, 3]))]
        k = rng.choice(["a", "b", "t"])
        a, b, t = (tup if k == "a" else a), (tup if k == "b" else b), (tup if k == "t" else t)
    return {"mod": "decimal", "fn": "cm", "m": name, "impl": impl, "ctx": gen_ctx(rng),
            "a": a, "b": b, "t": t}


def gen_div_band(rng):
    """Both sides of 10**prec, for _is_less_than_pow10a_use_str: at small precisions, and past
    the 4300-digit limit, where its str(q) raises in the band it cannot decide."""
    ctx = gen_ctx(rng)
    ctx.update(emin=-999999, emax=999999)
    if rng.random() < 0.4:
        ctx["prec"] = rng.choice([4299, 4300, 4301, 4302, 5000, 6000, 9000])
        coeff = rng.choice(["1", "2", "5", "9", "99", "101", "999"])
        a = ["F", False, coeff, ctx["prec"] + rng.randrange(-3, 3) - len(coeff) + 1]
    else:
        a = ["F", False, str(max(10 ** ctx["prec"] + rng.randrange(-3, 4), 1)), 0]
    b = ["F", False, "1", 0]
    impl = rng.choice(["py", "c"])
    # The model has no C remainder of its own: past the limit it would apply _pydecimal's.
    names = (["divide_int", "divmod", "remainder", "remainder_near"] if impl == "py" or ctx["prec"] < 4000
             else ["divide_int", "divmod"])
    return {"mod": "decimal", "fn": "cm", "m": rng.choice(names), "impl": impl, "ctx": ctx,
            "a": ["dec", a], "b": ["dec", b], "t": ["dec", b]}


def gen_rop(rng):
    return {"mod": "decimal", "fn": "rop", "m": rng.choice(ROPS), "impl": rng.choice(["py", "c"]),
            "ctx": gen_ctx(rng), "a": gen_dec(rng, wide=True), "b": gen_arg(rng)}


def gen_tmpl(rng):
    t = dict(TMPL_DEFAULT)
    if rng.random() < 0.5:
        t["prec"] = str(rng.choice([1, 9, 28, 100]))
        t["rounding"] = rng.choice(ROUNDINGS)
        t["Emin"] = str(rng.choice([-999999, -30, 0]))
        t["Emax"] = str(rng.choice([999999, 30, 0]))
        t["clamp"] = rng.choice(["0", "1"])
        t["traps"] = [x for x in ALL_SIGNALS if rng.random() < 0.3]
    if rng.random() < 0.4:
        t["capitals"] = rng.choice(["0", "1"])
    if rng.random() < 0.4:
        t["flags"] = [x for x in ALL_SIGNALS if rng.random() < 0.3]
    return t


# Ints around the 4300-digit int/str limit: `%s` of one in an error message raises.
HUGE_INTS = [10 ** 4299, -10 ** 4299, 10 ** 4300 - 1, -(10 ** 4300 - 1), 10 ** 4300, -10 ** 4300,
             10 ** 5000, -10 ** 5000]


def gen_int_arg(rng):
    r = rng.random()
    if r < 0.12:
        return ["hint", hex(rng.choice(HUGE_INTS))]
    if r < 0.2:
        return ["bool", rng.random() < 0.5]
    return ["int", str(rng.choice(INT_EDGES))]


def gen_eqobj(rng):
    """An object whose __eq__ answers the eight modes of _rounding_modes: y(es), n(o), r(aise),
    i (NotImplemented)."""
    n = rng.choice([0, 1, 3, 5, 8, 8])
    return ["eqobj", [rng.choice("nnnnyri") for _ in range(n)], rng.choice("iiihr")]


def gen_eqkey(rng):
    """An object whose __eq__ answers the nine signals of _signals: y(es), n(o), r(aise),
    i (NotImplemented); hashable by identity."""
    n = rng.choice([0, 1, 3, 5, 9, 9, 9])
    return ["eq", "".join(rng.choice("nnnnnyyri") for _ in range(n))]


def add_cross(rng, names):
    """Give some EqKey elements a hash shared with others and answers against the EqKeys before
    them (`x == k` in `k in traps`, :3994, and the dict's comparison of equal hashes)."""
    out = []
    for i, x in enumerate(names):
        if isinstance(x, list) and x[0] == "eq" and rng.random() < 0.6:
            hv = rng.choice([100, 100, 101, None])
            x = ["eq", x[1], hv, "".join(rng.choice("nnnyyri") for _ in range(i))]
        out.append(x)
    return out


def plain_keys(names):
    """List elements as dict keys: no positions, so no cross answers or shared hashes."""
    return [x[:2] if isinstance(x, list) else x for x in names]


def gen_sig_list(rng):
    names = [x for x in ALL_SIGNALS if rng.random() < 0.3]
    if rng.random() < 0.3:
        # 5; 10**5000 (repr raises the limit); [] (unhashable); an object whose repr raises;
        # an object with its own __eq__ against the signals
        for _ in range(rng.choice([1, 1, 2, 3])):
            k = rng.choice(["other", "other", "hugeint", "unhash", "badrepr", "eq", "eq", "eq"])
            names.insert(rng.randrange(len(names) + 1), gen_eqkey(rng) if k == "eq" else k)
    return ["list", add_cross(rng, names)]


def gen_sig_dict(rng):
    keys = list(ALL_SIGNALS)
    r = rng.random()
    if r < 0.1:
        keys.remove(rng.choice(keys))
    elif r < 0.25:
        keys.insert(rng.randrange(len(keys) + 1), rng.choice(["other", "other", "hugeint", "badrepr"]))
    elif r < 0.4:
        for _ in range(rng.choice([1, 1, 2])):
            keys.insert(rng.randrange(len(keys) + 1), gen_eqkey(rng))
        if rng.random() < 0.2:
            keys.remove(rng.choice([k for k in keys if isinstance(k, str)]))
    # a value of 10**5000: true, and its repr raises the limit
    return ["dict", [[k, "huge" if rng.random() < 0.05 else rng.random() < 0.3] for k in keys]]


def frozen(v, impl):
    """A signal dict as a frozendict: dict_as_flags takes one since 3.15, `_pydecimal` does not."""
    return ["frozendict" if impl == "c" else "frozendict_py", v[1]]


def gen_attr(rng, name):
    r = rng.random()
    if name in ("prec", "Emin", "Emax", "capitals", "clamp"):
        if r < 0.85:
            return gen_int_arg(rng)
        return rng.choice([["str", "1"], ["obj"], gen_obj(rng)])
    if name == "rounding":
        if r < 0.8:
            return ["str", rng.choice(ROUNDINGS)]
        return rng.choice([["str", "ROUND_NOPE"], ["int", "1"], ["obj"], gen_obj(rng), gen_eqobj(rng),
                           gen_eqobj(rng), ["hint", hex(rng.choice(HUGE_INTS))], ["bool", rng.random() < 0.5],
                           ["tuple", gen_strkinds(rng, rng.choice([0, 1, 2, 3]))], ["none"],
                           gen_sig_dict(rng), gen_sig_list(rng)])
    if name == "_ignored_flags":
        return gen_sig_list(rng)
    if r < 0.6:
        return gen_sig_dict(rng)
    if r < 0.85:
        return gen_sig_list(rng)
    if r < 0.93:
        return ["tuple", gen_strkinds(rng, rng.choice([0, 1, 2, 3]))]
    return rng.choice([["obj"], gen_obj(rng), ["hint", hex(rng.choice(HUGE_INTS))]])


def gen_obj(rng):
    """A plain object whose str() raises: h, Fraction(10**5000) (the limit); r, a raising __str__."""
    return ["obj", rng.choice("hr")]


def gen_sig_focus(rng, impl):
    """Context(flags=..., traps=...) or an assignment to flags/traps, with valid ints, heavy on
    elements and keys whose __eq__ answers the signals (_pydecimal.py:3994, :4023)."""
    def arg():
        if rng.random() < 0.55:
            names = [x for x in ALL_SIGNALS if rng.random() < 0.3]
            for _ in range(rng.choice([1, 1, 2, 3])):
                names.insert(rng.randrange(len(names) + 1), gen_eqkey(rng))
            if rng.random() < 0.2:
                names.insert(rng.randrange(len(names) + 1), rng.choice(["unhash", "badrepr", "hugeint"]))
            if rng.random() < 0.3:
                names.insert(rng.randrange(len(names) + 1), rng.choice(["other", "hugeint", "unhash"]))
            return ["list", add_cross(rng, names)]
        keys = list(ALL_SIGNALS)
        for _ in range(rng.choice([0, 1, 1, 2])):
            keys.insert(rng.randrange(len(keys) + 1), gen_eqkey(rng))
        if rng.random() < 0.15:
            keys.remove(rng.choice([x for x in keys if isinstance(x, str)]))
        return ["dict", [[x, rng.random() < 0.3] for x in keys]]
    if rng.random() < 0.6:
        init = {n: arg() for n in ("flags", "traps") if rng.random() < 0.7}
        return {"mod": "decimal", "fn": "ctxnew", "impl": impl, "tmpl": gen_tmpl(rng), "init": init}
    val = arg()
    if val[0] == "list":
        val = ["dict", [[x, True] for x in plain_keys(val[1]) if x != "unhash"]]
    return {"mod": "decimal", "fn": "ctxset", "impl": impl, "tmpl": gen_tmpl(rng),
            "name": rng.choice(["flags", "traps"]), "val": val}


def gen_ctxobj(rng):
    impl = rng.choice(["py", "c"])
    if rng.random() < 0.2:
        return gen_sig_focus(rng, impl)
    k = rng.random()
    if k < 0.3:
        init = {}
        for n in ["prec", "rounding", "Emin", "Emax", "capitals", "clamp", "flags", "traps"]:
            if rng.random() < 0.3:
                init[n] = gen_attr(rng, n)
        for n, v in list(init.items()):
            if n in ("flags", "traps") and v[0] == "dict" and rng.random() < 0.3:
                init[n] = frozen(v, impl)
        return {"mod": "decimal", "fn": "ctxnew", "impl": impl, "tmpl": gen_tmpl(rng), "init": init}
    if k < 0.5:
        name = rng.choice(["prec", "rounding", "Emin", "Emax", "capitals", "clamp", "flags", "traps", "nope",
                           "_ignored_flags"])
        val = gen_attr(rng, name) if name != "nope" else ["int", "1"]
        if name in ("flags", "traps") and val[0] == "list":
            val = gen_sig_dict(rng)
        if val[0] == "dict" and rng.random() < 0.3:
            val = frozen(val, impl)
        return {"mod": "decimal", "fn": "ctxset", "impl": impl, "tmpl": gen_tmpl(rng), "name": name, "val": val}
    if k < 0.55:
        return {"mod": "decimal", "fn": "ctxdel", "impl": impl,
                "name": rng.choice(["prec", "flags", "traps", "nope"])}
    acts = [rng.choice(ACTS) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    if k < 0.7:
        return {"mod": "decimal", "fn": "ctxrepr", "impl": impl, "acts": acts}
    if k < 0.85:
        return {"mod": "decimal", "fn": "sd", "impl": "c", "acts": acts,
                "acts2": [rng.choice(ACTS) for _ in range(rng.choice([0, 1, 2]))],
                "op": rng.choice(["len", "iter", "get", "set", "clear", "del", "repr", "copy", "eq", "ne"]),
                "key": rng.choice(ALL_SIGNALS + ["other"]), "bound": rng.random() < 0.9,
                "w": rng.choice(["copy", "copy_frozen", "self", "unbound", "other_ctx", "bad_dict",
                                 "bad_frozen", "none"])}
    if k < 0.92:
        bits = rng.choice([0, 32, 64, 128, 160, 256, 512, 544, 33, -32, 1024, 2 ** 31, 2 ** 63])
        arg = ["int", str(bits)]
        c = {"mod": "decimal", "fn": "ieee", "impl": impl, "tmpl": gen_tmpl(rng)}
        if impl == "c":
            # The clinic Py_ssize_t converter of 3.15: __index__ and its refusals.
            bits = rng.choice([bits, bits, -1, 2 ** 63 - 1, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 2 ** 31 - 32])
            arg = rng.choice([["int", str(bits)], ["int", str(bits)], ["idx", str(bits)], ["idxsub", str(bits)],
                              ["idxflt"], ["idxbad"], ["bool", rng.random() < 0.5], ["none"],
                              ["str", "x"], ["str", "64"], ["obj"], ["obj", "r"]])
            c["werr"] = rng.random() < 0.3
        c["bits"] = arg
        return c
    kw = []
    for n in rng.sample(["prec", "rounding", "Emin", "Emax", "capitals", "clamp", "flags", "traps", "nope"],
                        rng.choice([0, 1, 1, 2, 3])):
        val = ["null"] if rng.random() < 0.1 else (gen_attr(rng, n) if n != "nope" else ["int", "1"])
        if n in ("flags", "traps") and val[0] == "list":
            val = gen_sig_dict(rng)
        kw.append([n, None if val == ["null"] else val])
    return {"mod": "decimal", "fn": "local", "impl": impl, "tmpl": gen_tmpl(rng), "kw": kw}


OPS = ["add", "sub", "mul", "quantize", "quantize", "tiv", "tie", "roundn", "normalize", "fix"]


MAX_PREC = MAX_EMAX = 999999999999999999
MIN_ETINY = -999999999999999999 - (MAX_PREC - 1)


def in_c_limits(j):
    """The value is representable by _decimal (InCLimits in Basic.lean)."""
    if j[0] == "F":
        n = len(j[2].lstrip("0") or "0")
        return n <= MAX_PREC and j[3] + n - 1 <= MAX_EMAX and j[3] >= MIN_ETINY
    return True



# ---------------------------------------------------------------- conversions and comparisons

FLOAT_EDGES = [0.0, -0.0, 1.0, -1.0, 0.1, 0.5, 1.5, 2.5, -2.5, 1e-300, 5e-324, -5e-324, 1.7976931348623157e308,
               2.0 ** 53, 2.0 ** 63, -2.0 ** 64, 1e22, 1e23, 123.456, float("inf"), float("-inf"),
               float("nan"), -float("nan")]


def fbits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def ffrom(b):
    return struct.unpack("<d", struct.pack("<Q", int(b)))[0]


def gen_float(rng):
    r = rng.random()
    if r < 0.5:
        return fbits(rng.choice(FLOAT_EDGES))
    if r < 0.8:
        return fbits(rng.choice([1, -1]) * rng.random() * 10.0 ** rng.randint(-30, 30))
    return str(rng.getrandbits(64))


def gen_cmparg(rng, a):
    r = rng.random()
    if r < 0.2:
        return ["dec", gen_dec(rng, wide=True)]
    if r < 0.45:
        n = rng.choice([0, 1, -1, 2, 5, 10, -7, 123, 10 ** 20, -10 ** 20, rng.randint(-10 ** 6, 10 ** 6)])
        if a[0] == "F" and len(a[2]) < 40 and -1 < a[3] < 30 and rng.random() < 0.3:
            n = (-1 if a[1] else 1) * int(a[2]) * 10 ** max(a[3], 0)
        return ["rat", str(n), "1"]
    if r < 0.65:
        d = rng.choice([2, 3, 4, 7, 10, 1000, 3 ** 20])
        n = rng.randint(-10 ** 6, 10 ** 6)
        g = math.gcd(n, d)
        return ["rat", str(n // g), str(d // g)]
    if r < 0.85:
        return ["float", gen_float(rng)]
    if r < 0.95:
        im = fbits(rng.choice([0.0, -0.0, 1.0, float("nan")]))
        return ["complex", gen_float(rng), im]
    return ["other"]


def gen_rich(rng):
    a = gen_dec(rng, wide=True, special=0.15)
    ctx = gen_ctx(rng)
    if rng.random() < 0.3:
        ctx["traps"] = ctx["traps"] + ["FloatOperation"]
    return {"mod": "decimal", "fn": "rich", "op": rng.choice(["eq", "lt", "le", "gt", "ge"]),
            "ctx": ctx, "a": a, "b": gen_cmparg(rng, a)}


def gen_new(rng):
    ctx = gen_ctx(rng)
    if rng.random() < 0.3:
        ctx["traps"] = ctx["traps"] + ["FloatOperation"]
    if rng.random() < 0.3:
        ctx["traps"] = [t for t in ctx["traps"] if t != "InvalidOperation"]
    # other: object(); badrepr: a __repr__ that raises; hugeset: {10**5000}, whose repr raises the
    # int/str limit, both in "Cannot convert %r to Decimal" (_pydecimal.py:700)
    k = rng.choice(["str", "str", "int", "float", "float", "other", "badrepr", "hugeset"])
    c = {"mod": "decimal", "fn": "new_py", "ctx": ctx, "k": k}
    if k == "str":
        c["s"] = cps(gen_numeric_string(rng) if rng.random() < 0.7 else rng.choice(["xyz", "", "1e", "--1", "nan1x", " 1 2"]))
    elif k == "int":
        c["n"] = str(rng.choice([0, 1, -1, 10 ** 30, -12345, rng.randint(-10 ** 9, 10 ** 9)]))
    elif k == "float":
        c["bits"] = gen_float(rng)
    return c


def gen_create(rng):
    """Context.create_decimal for str, int, float, tuple (raw attributes) and Decimal arguments."""
    ctx = gen_ctx(rng)
    if rng.random() < 0.3:
        ctx["traps"] = ctx["traps"] + ["FloatOperation"]
    if rng.random() < 0.5:
        ctx["traps"] = [t for t in ctx["traps"] if t != "InvalidOperation"]
    k = rng.choice(["str", "str", "int", "float", "tuple", "tuple", "tuple", "dec", "other"])
    c = {"mod": "decimal", "fn": "create", "ctx": ctx, "k": k}
    if k == "str":
        if rng.random() < 0.6:
            c["s"] = cps(gen_numeric_string(rng))
        else:
            c["s"] = cps(rng.choice([" 1", "1 ", "1_0", "\u30001", "1\x85", "NaN1234", "sNaN0001", "NaN",
                                     "nan" + "9" * rng.randint(0, 40), "-sNaN" + str(rng.randint(0, 10 ** 6)),
                                     "xyz", "", "_", "1e9999999", "-0E-1000000", "12345", "9999.5"]))
    elif k == "int":
        c["n"] = str(rng.choice([0, 1, -1, 10 ** 30, -12345, 99999, rng.randint(-10 ** 12, 10 ** 12)]))
    elif k == "float":
        c["bits"] = gen_float(rng)
    elif k == "tuple":
        c["sign"], c["digits"], c["exp"] = gen_tuple(rng)
        if rng.random() < 0.5 and c["digits"]:
            # bool digits reach _fix's string slicing and int(coeff)
            c["digits"] = [d if rng.random() < 0.6 else {"b": rng.random() < 0.6} for d in c["digits"]]
        c["lst"] = rng.random() < 0.3
        r = rng.random()
        if r < 0.1:
            # a list or tuple of other than three items (:644-647)
            c["len"] = rng.choice([0, 1, 2, 4, 5])
        elif r < 0.25 and c["digits"] is not None:
            # the digits come from an iterator that raises after yielding them
            c["raise"] = True
    elif k == "dec":
        c["d"] = gen_dec(rng, wide=True, special=0.2)
    return c


def run_create(case):
    ctx = make_ctx(P, case["ctx"])
    k = case["k"]
    if k == "tuple":
        ds = case["digits"]
        dv = None if ds is None else tuple(unpyval(d) for d in ds)
        if case.get("raise"):
            def it(items):
                yield from items
                raise RuntimeError("boom")
            dv = it(dv)
        v = [unpyval(case["sign"]), dv, unpyval(case["exp"])]
        n = case.get("len", 3)
        v = v[:n] + [0] * (n - 3)
        if not case.get("lst"):
            v = tuple(v)
    else:
        v = {"str": lambda: "".join(map(chr, case["s"])), "int": lambda: int(case["n"]),
             "float": lambda: ffrom(case["bits"]), "dec": lambda: build(P, case["d"]),
             "other": lambda: object()}[k]()
    d = ctx.create_decimal(v)
    e = d._exp
    return [[bool(d._sign), d._int, str(int(e)) if isinstance(e, int) else e],
            sorted(s2 for s2 in ALL_SIGNALS if ctx.flags[getattr(P, s2)])]


def gen_from2(rng):
    """from_float for every argument kind, from_number, create_decimal_from_float, Context._apply."""
    m = rng.choice(["ff", "fn", "cdf", "apply"])
    if m == "apply":
        a = {"k": "dec", "d": gen_dec(rng, wide=True, special=0.15)} if rng.random() < 0.9 else {"k": "int", "n": "5"}
    else:
        k = rng.choice(["int", "float", "float", "float", "str", "dec", "other"])
        a = {"k": k}
        if k == "int":
            if rng.random() < 0.15:
                # +-10**4300 (4301 digits: the limit) or +-(10**4300 - 1) (4300 digits)
                a.update({"p10": 4300, "neg": rng.random() < 0.5, "nines": rng.random() < 0.5})
            else:
                a["n"] = str(rng.choice([0, 1, -1, 12345, -10 ** 30, rng.randint(-10 ** 9, 10 ** 9)]))
        elif k == "float":
            a["bits"] = gen_float(rng)
        elif k == "str":
            a["s"] = cps(rng.choice(["1", "1.5", "nan", "abc"]))
        elif k == "dec":
            a["d"] = gen_dec(rng, special=0.1)
    ctx = gen_ctx(rng)
    if rng.random() < 0.3:
        ctx["traps"] = ctx["traps"] + ["FloatOperation"]
    return {"mod": "decimal", "fn": "from2", "m": m, "arg": a, "ctx": ctx, "gcaps": rng.random() < 0.5}


def run_from2(case):
    a = case["arg"]
    k = a["k"]
    v = {"int": lambda: int(a["n"]) if "n" in a else (-1 if a["neg"] else 1) * (10 ** a["p10"] - (1 if a["nines"] else 0)),
         "float": lambda: ffrom(a["bits"]), "str": lambda: "".join(map(chr, a["s"])),
         "dec": lambda: build(P, a["d"]), "other": lambda: object()}[k]()
    m = case["m"]
    if m == "ff":
        return enc_dec(P.Decimal.from_float(v))
    ctx = make_ctx(P, case["ctx"])
    flags = lambda c: sorted(s2 for s2 in ALL_SIGNALS if c.flags[getattr(P, s2)])
    if m == "fn":
        import contextvars

        def body():
            P.setcontext(ctx)
            d = P.Decimal.from_number(v)
            try:
                s = cps(d.__str__(False, P.Context(capitals=1)))
            except ValueError:
                s = None
            return [s, flags(ctx)]
        return contextvars.Context().run(body)
    if m == "cdf":
        return [enc_dec(ctx.create_decimal_from_float(v)), flags(ctx)]
    import contextvars

    def body2():
        P.setcontext(P.Context(capitals=int(case["gcaps"])))
        return [ctx._apply(v), flags(ctx)]
    return contextvars.Context().run(body2)


LOG2_10 = math.log2(10)


def gen_pow10(rng):
    r = rng.random()
    if r < 0.05:
        a = rng.choice([2 ** 1024, 2 ** 1024 - 2 ** 970 - 1, 2 ** 1024 - 2 ** 970, 2 ** 1100])
        return {"mod": "decimal", "fn": "pow10", "q": str(rng.choice([0, 1, 10 ** 30])), "a": str(a)}
    a = rng.choice([1, 2, 3, rng.randint(1, 60), rng.randint(1, 3000)])
    if r < 0.5:
        q = 10 ** a + rng.randint(-3, 3)
    elif r < 0.8:
        bl = int(a * LOG2_10) + rng.randint(-2, 2)
        q = (1 << max(bl, 0)) + rng.randint(0, 3)
    else:
        q = rng.getrandbits(rng.randint(0, int(a * 3.4) + 4))
    return {"mod": "decimal", "fn": "pow10", "q": str(max(q, 0)), "a": str(a)}


def build_cmparg(j):
    if j[0] == "dec":
        return build(P, j[1])
    if j[0] == "rat":
        n, d = int(j[1]), int(j[2])
        return n if d == 1 else fractions.Fraction(n, d)
    if j[0] == "float":
        return ffrom(j[1])
    if j[0] == "complex":
        return complex(ffrom(j[1]), ffrom(j[2]))
    return "x"


def run_rich(case):
    ctx = make_ctx(P, case["ctx"])
    a = build(P, case["a"])
    b = build_cmparg(case["b"])
    with P.localcontext(ctx) as cx:
        r = getattr(a, "__%s__" % case["op"])(b)
        flags = sorted(s for s in ALL_SIGNALS if cx.flags[getattr(P, s)])
    return [None if r is NotImplemented else r, flags]


def run_new(case):
    ctx = make_ctx(P, case["ctx"])
    k = case["k"]
    v = {"str": lambda: "".join(map(chr, case["s"])), "int": lambda: int(case["n"]),
         "float": lambda: ffrom(case["bits"]), "other": lambda: object(), "badrepr": lambda: BadStr(),
         "hugeset": lambda: {10 ** 5000}}[k]()
    d = P.Decimal(v, context=ctx)
    try:
        s = cps(str(d))
    except ValueError:
        s = None
    return [s, sorted(s2 for s2 in ALL_SIGNALS if ctx.flags[getattr(P, s2)])]


# ---------------------------------------------------------------- context plumbing by identity

SIGNAMES = ["Clamped", "DivisionByZero", "Inexact", "Overflow", "Rounded", "Underflow",
            "InvalidOperation", "Subnormal", "FloatOperation"]
RNAMES = ["ROUND_UP", "ROUND_DOWN", "ROUND_CEILING", "ROUND_FLOOR", "ROUND_HALF_UP",
          "ROUND_HALF_DOWN", "ROUND_HALF_EVEN", "ROUND_05UP"]


def gen_plval(rng, name):
    if name == "rounding":
        return rng.choice(RNAMES + ["bogus"])
    if rng.random() < 0.1:
        return "7"
    if name == "prec":
        return rng.choice([1, 2, 9, 28, 0, -1])
    if name == "Emin":
        return rng.choice([-99, -1, 0, 1])
    if name == "Emax":
        return rng.choice([99, 1, 0, -1])
    return rng.choice([0, 1, 2, -1])


def gen_sigs(rng):
    return rng.sample(SIGNAMES, rng.randint(0, 3))


def gen_plumb(rng):
    """A program of context and manager operations on _pydecimal (Plumbing.lean)."""
    ops = []
    for _ in range(rng.randint(1, 10)):
        k = rng.randint(0, 12)
        op = rng.choice(["ctx", "get", "set", "shallow", "copy", "clearf", "cleart", "ignall", "ign",
                         "reg", "setflag", "attr", "round", "local", "local", "enter", "enter", "exit",
                         "repr", "reduce", "del"])
        if op == "ctx":
            kw = []
            for n in ("prec", "rounding", "Emin", "Emax", "capitals", "clamp"):
                if rng.random() < 0.3:
                    kw.append([n, gen_plval(rng, n)])
            for n in ("flags", "traps"):
                if rng.random() < 0.4:
                    kw.append([n, gen_sigs(rng)])
            ops.append([op, kw])
        elif op == "get":
            ops.append([op])
        elif op == "ign":
            ops.append([op, k, gen_sigs(rng)])
        elif op == "reg":
            fl = [rng.choice(SIGNAMES) for _ in range(rng.randint(0, 3))]
            if rng.random() < 0.2:
                fl = [gen_sigs(rng)] + fl
            ops.append([op, k, fl])
        elif op == "setflag":
            v = "boom" if rng.random() < 0.15 else rng.random() < 0.7
            ops.append([op, k, rng.choice(SIGNAMES), v])
        elif op == "attr":
            n = rng.choice(["prec", "rounding", "Emin", "Emax", "capitals", "clamp", "bogus"])
            ops.append([op, k, n, gen_plval(rng, n if n != "bogus" else "prec")])
        elif op == "round":
            ops.append([op, k, gen_plval(rng, "rounding")])
        elif op == "local":
            ctx = None if rng.random() < 0.4 else k
            kw = []
            for n in ("prec", "rounding", "bogus"):
                if rng.random() < 0.35:
                    kw.append([n, gen_plval(rng, n if n != "bogus" else "prec")])
            if ctx is None:
                # Scope limit: on an exception the model keeps no heap, so the context getcontext()
                # creates before a refused keyword is not tracked; only valid keywords here.
                kw = [[n, v] for n, v in kw if n == "prec" and isinstance(v, int) and v >= 1]
            ops.append([op, ctx, kw])
        elif op in ("enter", "exit"):
            ops.append([op, rng.randint(0, 3)])
        elif op == "del":
            ops.append([op, rng.choice(["prec", "flags", "x"])])
        else:
            ops.append([op, k])
    if any(o[0] == "setflag" and o[3] == "boom" for o in ops):
        # Scope: __reduce__'s `if v` is not modelled as fallible (only __repr__'s is).
        ops = [o for o in ops if o[0] != "reduce"]
    return {"mod": "decimal", "fn": "plumb", "ops": ops}


class Boom:
    """A flag value whose __bool__ raises: Context.__repr__ must propagate it."""

    def __bool__(self):
        raise ZeroDivisionError("boom")


def run_plumb(case):
    import contextvars
    saved = (P.DefaultContext, P.BasicContext, P.ExtendedContext)
    S = {n: getattr(P, n) for n in SIGNAMES}

    def sigs(l):
        return [S[n] for n in l]

    def body():
        P.DefaultContext = P.Context(prec=28, rounding="ROUND_HALF_EVEN", Emin=-999999, Emax=999999,
                                     capitals=1, clamp=0, flags=[],
                                     traps=sigs(["DivisionByZero", "Overflow", "InvalidOperation"]))
        P.BasicContext = P.Context(prec=9, rounding="ROUND_HALF_UP", flags=[],
                                   traps=sigs(["DivisionByZero", "Overflow", "InvalidOperation",
                                               "Clamped", "Underflow"]))
        P.ExtendedContext = P.Context(prec=9, rounding="ROUND_HALF_EVEN", flags=[], traps=[])
        objs = [P.DefaultContext, P.BasicContext, P.ExtendedContext]
        mgrs = []
        out = []

        def hold(c):
            for i, o in enumerate(objs):
                if o is c:
                    return ["old", i]
            objs.append(c)
            return ["new", len(objs) - 1]

        def val(v):
            return sigs(v) if isinstance(v, list) else v

        def ob(i):
            return objs[i % len(objs)]

        for op in case["ops"]:
            n = op[0]

            def step():
                if n == "ctx":
                    return hold(P.Context(**{k: val(v) for k, v in op[1]}))
                if n == "get":
                    return hold(P.getcontext())
                if n == "set":
                    return P.setcontext(ob(op[1]))
                if n == "shallow":
                    return hold(ob(op[1])._shallow_copy())
                if n == "copy":
                    return hold(ob(op[1]).copy())
                if n == "clearf":
                    return ob(op[1]).clear_flags()
                if n == "cleart":
                    return ob(op[1]).clear_traps()
                if n == "ignall":
                    return [f.__name__ for f in ob(op[1])._ignore_all_flags()]
                if n == "ign":
                    return [f.__name__ for f in ob(op[1])._ignore_flags(*sigs(op[2]))]
                if n == "reg":
                    return ob(op[1])._regard_flags(
                        *[tuple(sigs(f)) if isinstance(f, list) else S[f] for f in op[2]])
                if n == "setflag":
                    ob(op[1]).flags[S[op[2]]] = Boom() if op[3] == "boom" else op[3]
                    return None
                if n == "attr":
                    return setattr(ob(op[1]), op[2], op[3])
                if n == "round":
                    return ob(op[1])._set_rounding(op[2])
                if n == "local":
                    m = P.localcontext(None if op[1] is None else ob(op[1]), **{k: v for k, v in op[2]})
                    mgrs.append(m)
                    return len(mgrs) - 1
                if n == "enter":
                    return hold(mgrs[op[1] % len(mgrs)].__enter__()) if mgrs else None
                if n == "exit":
                    return mgrs[op[1] % len(mgrs)].__exit__(None, None, None) if mgrs else None
                if n == "repr":
                    return repr(ob(op[1]))
                if n == "reduce":
                    a = ob(op[1]).__reduce__()[1]
                    return [a[0], a[1], a[2], a[3], a[4], a[5], [f.__name__ for f in a[6]],
                            [f.__name__ for f in a[7]]]
                if n == "del":
                    return delattr(objs[0], op[1])
                raise SystemExit("bad op " + n)

            out.append(common.py_result(step))

        def first(attr, x):
            for i, o in enumerate(objs):
                if getattr(o, attr) is x:
                    return i

        dump = []
        for o in objs:
            dump.append([o.prec, o.rounding, o.Emin, o.Emax, o.capitals, o.clamp,
                         [f.__name__ for f, v in o.flags.items() if not isinstance(v, Boom) and v],
                         [f.__name__ for f, v in o.traps.items() if not isinstance(v, Boom) and v],
                         [f.__name__ for f in o._ignored_flags],
                         first("flags", o.flags), first("traps", o.traps),
                         first("_ignored_flags", o._ignored_flags)])
        cur = P._current_context_var.get(None)
        ci = -1 if cur is None else next((i for i, o in enumerate(objs) if o is cur), -2)
        return [out, [dump, ci]]

    try:
        return contextvars.Context().run(body)
    finally:
        P.DefaultContext, P.BasicContext, P.ExtendedContext = saved


def gen_misc(rng):
    """float/complex/__reduce__ of a Decimal, _dec_from_triple, _WorkRep.__repr__, __getattr__."""
    m = rng.choice(["float", "float", "complex", "reduce", "triple", "workrep", "getattr", "isint",
                    "iseven", "iseven"] + (["cgetattr", "cgetattr"] if C is not None else []))
    c = {"mod": "decimal", "fn": "misc", "m": m}
    if m in ("isint", "iseven") and rng.random() < 0.5:
        co = rng.choice(["0", "1", "5", "10", "120", "125", "1000", "7" * rng.randint(1, 30)])
        c["a"] = ["F", rng.random() < 0.5, co + "0" * rng.randint(0, 5), rng.randint(-12, 3)]
    elif m in ("float", "complex", "reduce", "isint", "iseven"):
        c["a"] = gen_dec(rng, huge=True, wide=rng.random() < 0.2, special=0.2)
    elif m == "triple":
        c["sign"] = rng.random() < 0.5
        c["co"] = "".join(rng.choice("0123456789") for _ in range(rng.randint(1, 8)))
        c["e"] = 0
    elif m == "workrep":
        def v():
            r = rng.random()
            if r < 0.15:
                return None
            if r < 0.3:
                return ["str", rng.choice(["F", "n", "N", "it's", "a\"b"])]
            if r < 0.35:
                return ["pow", rng.choice([1, -1]), rng.choice([4298, 4299, 4300])]
            return ["int", str(rng.randint(-10 ** 6, 10 ** 6))]
        c["s"], c["i"], c["x"] = v(), v(), v()
    elif m == "cgetattr":
        # _decimal.__getattr__(*args): the arity check, str subclasses (an __eq__ that always
        # answers True, a __repr__ that returns or raises), non-str objects.
        def a():
            k = rng.choice(["str", "str", "sub", "subrepr", "subbad", "int", "badrepr"])
            if k == "int":
                return ["int", str(rng.choice([0, -1, 7, 10 ** 30]))]
            if k == "badrepr":
                return ["badrepr"]
            return [k, rng.choice(["__version__", "__version__", "nope", "nope'x", "a\"b'", "__version__ ",
                                   "xé", "", "__VERSION__"])]
        c["args"] = [a() for _ in range(rng.choice([1, 1, 1, 1, 0, 2, 3]))]
        c["raise"] = rng.random() < 0.5
    else:
        c["name"] = rng.choice(["__version__", "nope", "nope'x", "a\"b'", "__all__x", "xé"])
        c["raise"] = rng.random() < 0.5
    return c


def run_misc(case):
    m = case["m"]
    if m in ("float", "complex", "reduce", "isint", "iseven"):
        d = build(P, case["a"])
        if m == "isint":
            return d._isinteger()
        if m == "iseven":
            return d._iseven()
        if m == "float":
            return fbits(float(d))
        if m == "complex":
            z = complex(d)
            return [fbits(z.real), fbits(z.imag)]
        return d.__reduce__()[1][0]
    if m == "triple":
        return str(P._dec_from_triple(int(case["sign"]), case["co"], case["e"]))
    if m == "workrep":
        w = P._WorkRep()

        def v(x):
            if x is None:
                return None
            if x[0] == "pow":
                return x[1] * 10 ** x[2]
            return x[1] if x[0] == "str" else int(x[1])
        w.sign, w.int, w.exp = v(case["s"]), v(case["i"]), v(case["x"])
        return repr(w)
    if m == "cgetattr":
        args = [getattr_arg(x) for x in case["args"]]
        with warnings.catch_warnings():
            warnings.simplefilter("error" if case["raise"] else "ignore")
            return C.__getattr__(*args)
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["raise"] else "ignore")
        return P.__getattr__(case["name"])


class EqStr(str):
    """A str subclass whose __eq__ always answers True (C compares code points)."""
    def __eq__(self, other):
        return True
    __hash__ = str.__hash__


class ReprStr(str):
    def __repr__(self):
        return "R!"


class BadReprStr(str):
    def __repr__(self):
        raise ValueError("boom")


class BadRepr:
    def __repr__(self):
        raise ValueError("boom")


def getattr_arg(x):
    k = x[0]
    if k == "str":
        return x[1]
    if k == "sub":
        return EqStr(x[1])
    if k == "subrepr":
        return ReprStr(x[1])
    if k == "subbad":
        return BadReprStr(x[1])
    if k == "int":
        return int(x[1])
    return BadRepr()


# ---------------------------------------------------------------- SignalDict and Context on one heap (CHeapDiff.lean)

SDH_OPS = ["eq", "eq", "eq", "ne", "ne", "lt", "le", "gt", "ge"]
SDH_OTHER = {"[]": [], "[1]": [1], "0.0": 0.0, "1.5": 1.5, "''": "", "'abc'": "abc", "()": (), "(1,)": (1,), "7": 7}
SDH_NUM = ["prec", "Emin", "Emax", "capitals", "clamp"]


def sdh_truth(rng, live):
    r = rng.random()
    if r < 0.5:
        return "f"
    if r < 0.85:
        return "t"
    if r < 0.93 or not live:
        return "r"
    return ["e", rng.choice(live), rng.choice(ALL_SIGNALS), rng.random() < 0.6, rng.choice("ttffr")]


def sdh_dict(rng, live, calm=False):
    keys = list(ALL_SIGNALS)
    rng.shuffle(keys)
    r = rng.random()
    if r < 0.08:
        keys = []
    elif r < 0.16:
        keys.pop()
    elif r < 0.24:
        keys[rng.randrange(9)] = "other"
    elif r < 0.3:
        keys.append(rng.choice(["other", "hugeint"]))
    quiet = calm or rng.random() < 0.6
    return ["sdict", [[k, rng.choice("tf") if quiet else sdh_truth(rng, live)] for k in keys], rng.random() < 0.3]


def sdh_val(rng, name, live):
    if name in ("traps", "flags"):
        r = rng.random()
        if r < 0.3 and live:
            return ["sd", 2 * rng.choice(live) + rng.randrange(2)]
        if r < 0.75:
            return sdh_dict(rng, live)
    return gen_attr(rng, name)


def gen_sdh(rng):
    n = rng.choice([1, 2, 2, 3])
    live = list(range(n))
    steps = [["new", rng.randrange(3)] for _ in range(n)]
    for _ in range(rng.choice([1, 2, 4, 8])):
        r = rng.random()
        sds = [100] + [x for i in range(n) for x in (2 * i, 2 * i + 1)] * 3
        if r < 0.04:
            steps.append(["new", rng.randrange(3)])
            live.append(n)
            n += 1
        elif r < 0.08 and len(live) > 1:
            steps.append(["dealloc", live.pop(rng.randrange(len(live)))])
        elif r < 0.22:
            kw = {}
            for k in ["prec", "rounding", "Emin", "Emax", "capitals", "clamp", "flags", "traps"]:
                if rng.random() < 0.35:
                    good = {"prec": "5", "Emin": "-7", "Emax": "9", "capitals": "0", "clamp": "1"}
                    kw[k] = ["int", good[k]] if k in good and rng.random() < 0.6 else (
                        None if rng.random() < 0.1 else sdh_val(rng, k, live))
            steps.append(["init", rng.choice(live), kw])
        elif r < 0.42:
            name = rng.choice(SDH_NUM + ["rounding", "traps", "traps", "flags", "flags", "nope", "copy", None])
            v = ["int", "1"] if name in ("nope", "copy", None) else sdh_val(rng, name, live)
            steps.append(["attr", rng.choice(live), name, v])
        elif r < 0.45:
            steps.append(["del", rng.choice(live), rng.choice(["prec", "traps", "flags", "nope", None])])
        elif r < 0.47:
            steps.append(["null", rng.choice(live), rng.choice(SDH_NUM)])
        elif r < 0.55:
            steps.append(["act", rng.choice(live), rng.choice(ACTS)])
        elif r < 0.65:
            steps.append(["get", rng.choice(sds), rng.choice(ALL_SIGNALS + ["other", "unhash", "hugeint"])])
        elif r < 0.8:
            steps.append(["set", rng.choice(sds), rng.choice(ALL_SIGNALS * 3 + ["other", "unhash"]), sdh_truth(rng, live)])
        elif r < 0.82:
            steps.append(["dels", rng.choice(sds), rng.choice(ALL_SIGNALS + ["other"])])
        else:
            w = rng.random()
            rhs = ["sd", rng.choice(sds)] if w < 0.45 else sdh_dict(rng, live) if w < 0.85 else [
                "other", rng.choice(sorted(SDH_OTHER))]
            steps.append(["cmp", rng.choice(sds), rng.choice(SDH_OPS), rhs])
    return {"mod": "decimal", "fn": "sdh", "impl": "c", "tmpl": gen_tmpl(rng), "steps": steps}


class SdhTruth:
    def __init__(self, t, ctxs):
        self.t, self.ctxs = t, ctxs

    def __bool__(self):
        t = self.t
        if isinstance(t, list):
            self.ctxs[t[1]].flags[getattr(C, t[2])] = t[3]
            t = t[4]
        if t == "r":
            raise RuntimeError("boom")
        return t == "t"


def run_sdh(case):
    ctxs, sds = [], {100: type(C.Context().flags)()}

    def dict_of(v):
        d = {key_obj(C, k): SdhTruth(t, ctxs) for k, t in v[1]}
        return frozendict(d) if v[2] else d

    def val(v):
        if v is not None and v[0] == "sd":
            return sds[v[1]]
        return dict_of(v) if v is not None and v[0] == "sdict" else ctx_val(C, v)

    def step(s):
        op, T = s[0], C.Context
        if op == "new":
            c = [lambda: T.__new__(T), lambda: T.__new__(T, 1, "x"), lambda: T.__new__(T, prec=3, zz=4)][s[1]]()
            i = len(ctxs)
            ctxs.append(c)
            sds[2 * i], sds[2 * i + 1] = c.traps, c.flags
        elif op == "init":
            ctxs[s[1]].__init__(**{k: val(v) for k, v in s[2].items()})
        elif op == "attr":
            T.__setattr__(ctxs[s[1]], 5 if s[2] is None else s[2], val(s[3]))
        elif op == "del":
            T.__delattr__(ctxs[s[1]], 5 if s[2] is None else s[2])
        elif op == "null":
            getattr(T, s[2]).__delete__(ctxs[s[1]])
        elif op == "act":
            c, keep = ctxs[s[1]], C.Context()
            saved = (c.prec, c.Emin, c.Emax, c.clamp, c.rounding)
            keep.traps = c.traps            # the raw words, copied through the SignalDicts
            keep.flags = c.flags
            c.clear_traps()
            c.prec, c.Emin, c.Emax, c.clamp, c.rounding = 28, -999999, 999999, 0, "ROUND_HALF_EVEN"
            do_act(C, c, s[2])
            c.traps = keep.traps
            c.prec, c.Emin, c.Emax, c.clamp, c.rounding = saved
        elif op == "get":
            return sds[s[1]][key_obj(C, s[2])]
        elif op == "set":
            sds[s[1]][key_obj(C, s[2])] = SdhTruth(s[3], ctxs)
        elif op == "dels":
            del sds[s[1]][key_obj(C, s[2])]
        elif op == "cmp":
            w = s[3]
            rhs = SDH_OTHER[w[1]] if w[0] == "other" else val(w)
            r = getattr(type(sds[100]), "__%s__" % s[2])(sds[s[1]], rhs)
            return "NotImplemented" if r is NotImplemented else r
        elif op == "dealloc":
            ctxs[s[1]] = None
        return None

    def one(s):
        r = common.py_result(lambda: step(s))
        if r.get("exc") == "SystemError" and r["msg"].endswith("bad argument to internal function"):
            r["msg"] = "~bad argument to internal function"   # the text holds the C file and line
        return r

    out = with_template(C, case["tmpl"], lambda: [one(s) for s in case["steps"]])
    words = [d for i, c in enumerate(ctxs) if c is not None for d in (sds[2 * i], sds[2 * i + 1])]
    return [out, [None if c is None else enc_ctx(C, c) for c in ctxs], [[a == b for b in words] for a in words]]


# ---------------------------------------------------------------- int conversions of the C Decimal (CLongConv.lean)

WORDS = [2 ** 30, 2 ** 60, 2 ** 62, 2 ** 63, 2 ** 64, 2 ** 90, 10 ** 18, 10 ** 19, 10 ** 20, 2 ** 200]


def gen_lconv(rng):
    m = rng.choice(["trunc", "floor", "ceil", "ratio", "round", "round", "round", "from", "create"])
    case = {"mod": "decimal", "fn": "lconv", "impl": "c", "m": m, "cur": gen_tmpl(rng)}
    word = rng.choice(WORDS) + rng.randint(-2, 2)
    if m in ("from", "create"):
        n = rng.choice([word, word, rng.randrange(2 ** rng.choice([1, 29, 31, 64, 121, 500])), 0, 1, 10 ** 4500 + 1])
        if m == "create" and n > 10 ** 400:
            n = word
        case["n"] = hex(n * rng.choice([1, -1]))
        return case
    nd = None
    if m == "round" and rng.random() < 0.7:
        nd = rng.choice([["int", str(rng.randint(-5, 12))], ["int", str(rng.randint(-5, 12))], ["int", str(rng.randint(-40, 40))],
                         ["int", str(rng.choice([2 ** 63, 2 ** 63 - 1, -2 ** 63, 1 - 2 ** 63, -2 ** 63 - 1, 2 ** 70, -2 ** 64]))],
                         ["bool", rng.random() < 0.5], ["none"], ["str", "1"], ["obj"], ["hint", hex(10 ** 5000)]])
    r = rng.random()
    if r < 0.4:
        k = rng.choice([0, 0, 1, 2, 5, 19, 25])
        c = word * 10 ** k + rng.choice([0, 1, 5 * 10 ** (k - 1) if k else 0, -1])
        a = ["F", rng.random() < 0.5, str(c), rng.choice([-k, -k, 0, 1, 2])]
    elif r < 0.55:
        a = ["F", rng.random() < 0.5, str(rng.randrange(400)), rng.choice([-1, -1, -2, -3])]
    elif r < 0.6:
        a = ["F", rng.random() < 0.5, "0", rng.choice([0, 5, -5, 10 ** 17, -10 ** 17])]
    else:
        a = gen_dec(rng, huge=m != "round" or nd is None, wide=nd is not None, special=0.15)
    case["a"] = a
    case["nd"] = nd
    return case


def run_lconv(case):
    cur, m = tmpl_ctx(C, case["cur"]), case["m"]
    a = build(C, case["a"]) if "a" in case else None
    n = int(case["n"], 16) if "n" in case else None

    def body():
        if m == "from":
            return enc_dec(C.Decimal(n))
        if m == "create":
            return enc_dec(C.getcontext().create_decimal(n))
        if m == "ratio":
            return [hexint(x) for x in a.as_integer_ratio()]
        if m == "round":
            r = a.__round__() if case["nd"] is None else a.__round__(ctx_val(C, case["nd"]))
            return hexint(r) if type(r) is int else enc_dec(r)
        return hexint(getattr(a, "__%s__" % m)())

    with C.localcontext(cur) as c:
        r = common.py_result(body)
        if r.get("exc") in SIGNALS:
            r["msg"] = None            # the text holds a formatted list of signals
        return [r, sorted(s.__name__ for s in ALL_SIG_OBJ[C] if c.flags[s])]


# ---------------------------------------------------------------- the text of the C Decimal.__format__ (CFmtText.lean)

OV_KEYS = ["decimal_point", "thousands_sep", "grouping"]


class Clash:
    """A dict key with the hash of `k` whose __eq__ raises."""
    def __init__(self, k):
        self.h = hash(k)

    def __hash__(self):
        return self.h

    def __eq__(self, other):
        raise RuntimeError("boom")


def gen_fmtc(rng):
    r = rng.random()
    if r < 0.5:       # specs libmpdec takes
        s = ""
        if rng.random() < 0.5:
            if rng.random() < 0.75:
                s += rng.choice(["*", " ", "0", "_", ",", "\x00", "\x00", "\u00e9", "\u20ac", "\U0001F600", "<", "\x7f", "\ud7ff", "\ue000"])
            s += rng.choice("<>=^")
        elif rng.random() < 0.3:
            s = "0"
        if s != "0" or rng.random() < 0.5:
            s = s if s != "0" else ""
            s += rng.choice(["", "+", "-", " "])
            if s.strip("+- ") == "" and rng.random() < 0.3:
                s += "0"
        if rng.random() < 0.7:
            s += str(rng.choice([1, 3, 5, 8, 10, 13, 20, 21, 22, 23, 24, 40, rng.randint(1, 60)]))
        loc = rng.random() < 0.35
        if not loc and rng.random() < 0.4:
            s += ","
        if rng.random() < 0.6:
            s += "." + str(rng.choice([0, 0, 1, 2, 3, 5, 6, 10, 28, rng.randint(0, 40)]))
        s += rng.choice("nnnN") if loc else rng.choice(["e", "E", "f", "F", "g", "G", "%", "", "f"])
        if rng.random() < 0.03:
            s += rng.choice(["\x00junk", "x", "\ud800", "N"])
    elif r < 0.95:
        s = gen_fmt_spec(rng)
    else:
        s = rng.choice(["1000000000000000000", "1000000000000000000f", ".1000000000000000000f", ".1000000000000000000%",
                        ".999999999999999999g", "007", "\x00N", "N", "xN", "\x00<9N", "<05", "\x005", "\x00\x005"])
    if rng.random() < 0.15:
        a = gen_dec(rng, special=1.0)
    else:
        co = gen_coeff(rng) + ("0" * rng.randint(0, 8) if rng.random() < 0.3 else "")
        if rng.random() < 0.15:
            co = "9" * rng.randint(1, 12)
        a = ["F", rng.random() < 0.5, str(int(co)), rng.choice([0, 0, -1, -2, 1, 2, -3, 3, -5, -6, -7, -8, 5, 6, -10, 10, -20, 20,
                                                               rng.randint(-60, 60), rng.randint(-400, 400)])]
    if a[0] != "F" and s and ord(s[0]) > 0x7f:
        # An interpreter built with assertions aborts here: mpd_qformat_spec asserts, falsely, that the
        # fill of an infinity or NaN is one byte (io.c:1292).
        s = "*" + s[1:]
    ov = None
    r = rng.random()
    if r < 0.04:
        ov = "other"
    elif r < 0.5:
        ov = {}
        for k in OV_KEYS:
            t = rng.random()
            if t < 0.03:
                ov[k] = ["o"]
            elif t < 0.06:
                ov[k] = ["raise"]
            elif t < 0.9:
                if k == "decimal_point":
                    v = rng.choice([".", ",", "\u066b", "::", "\U0001F600", ".", ".", "", "abcde", "\ud800", "\u066b\u066b", "\x00", ".\x00z"])
                elif k == "thousands_sep":
                    v = rng.choice([",", ".", "\u202f", "\u00a0", "\U0001F600", ",", "'", "", "abcde", "ab", "\udfff"])
                else:
                    v = rng.choice(["\x03", "\x03\x03", "\x01", "\x02\x01", "\x03\x7f", "\x7f", "", "\x02\x03\x04", "\x05",
                                    "\x03\x03", "\x80", "\x01\x02\x7f"])
                ov[k] = ["s", cps(v)]
    return {"mod": "decimal", "fn": "fmtc", "impl": "c", "a": a, "spec": cps(s), "ov": ov, "cur": gen_tmpl(rng),
            "werr": rng.random() < 0.2}


def run_fmtc(case):
    a, ov, args = build(C, case["a"]), case["ov"], ()
    if ov == "other":
        args = (random.Random(str(case["spec"])).choice([None, 5, frozendict(decimal_point=","), [("decimal_point", ",")]]),)
    elif ov is not None:
        args = ({(Clash(k) if v[0] == "raise" else k): 5 if len(v) < 2 else "".join(map(chr, v[1])) for k, v in ov.items()},)
    with C.localcontext(tmpl_ctx(C, case["cur"])), warnings.catch_warnings():
        warnings.simplefilter("error" if case["werr"] else "ignore")
        return cps(a.__format__("".join(map(chr, case["spec"])), *args))


# Without the C module these cases, which run it or compare with it, are not generated.
C_ONLY = {"quantspec", "mulspec"}


def gen_case(rng):
    while True:
        c = gen_case1(rng)
        if C is None and (c["fn"].endswith("_c") or c.get("impl") == "c" or c["fn"] in C_ONLY):
            continue
        if c["fn"].endswith("_c") or c.get("impl") == "c":
            vals = [c[k] for k in ("a", "b", "t") if k in c]
            vals = [v[1] if v and v[0] == "dec" else v for v in vals]
            if not all(in_c_limits(v) for v in vals if v and v[0] in ("F", "I", "N")):
                continue
        return c


# ---------------------------------------------------------------- __format__ output (FormatOut.lean)

LC_SEPS = ["", ",", ".", "..", "'", "\u00a0", "\u202f", "ab", "5"]
LC_GROUPINGS = [[], [3, 0], [3, 0], [2, 1, 0], [3, 127], [1, 2, 127], [0, 0], [5], [2, -1, 0], [127],
                [0], [3, 3, 0], [4, 0], [1, 0], [2, 127], [3, 255], [-1, 0], [3, 0, 2]]


def gen_fmt_spec(rng):
    if rng.random() < 0.5:
        return gen_spec(rng)
    s = ""
    if rng.random() < 0.4:
        if rng.random() < 0.6:
            s += rng.choice(["*", " ", "0", "x", "\u00e9", "\U0001F600", "\ud800", "<", "\x00"])
        s += rng.choice("<>=^")
    if rng.random() < 0.4:
        s += rng.choice("+- ")
    if rng.random() < 0.2:
        s += "z"
    if rng.random() < 0.2:
        s += "#"
    if rng.random() < 0.25:
        s += "0"
    if rng.random() < 0.5:
        s += str(rng.choice([1, 2, 3, 5, 7, 8, 9, 10, 12, 15, 20, 25, 40, rng.randint(0, 60)]))
    if rng.random() < 0.3:
        s += rng.choice(",_")
    if rng.random() < 0.6:
        s += "."
        if rng.random() < 0.85:
            s += str(rng.choice([0, 0, 1, 2, 3, 5, 6, 10, 28, rng.randint(0, 40)]))
        if rng.random() < 0.3:
            s += rng.choice(",_")
    if rng.random() < 0.85:
        s += rng.choice("eEfFgGn%")
    return s


def gen_fmtout(rng):
    spec = gen_fmt_spec(rng)
    if rng.random() < 0.1:
        a = gen_dec(rng, special=1.0)
    else:
        co = gen_coeff(rng)
        if rng.random() < 0.3:
            co = co + "0" * rng.randint(0, 8)
        co = str(int(co))
        if rng.random() < 0.05 and not any(t in spec for t in "fF%"):
            e = rng.choice([1, -1]) * rng.choice([10 ** 4300 - 1, 10 ** 4300, 10 ** 4299, 10 ** 4300 + 5])
            e -= rng.randint(0, 3)
            a = ["Fh", rng.random() < 0.5, co, hexint(e)]
        else:
            e = rng.choice([0, 0, -1, -2, 1, 2, -3, 3, -5, -6, -7, -8, 5, 6, -10, 10, -20, 20,
                            rng.randint(-60, 60), rng.randint(-400, 400)])
            a = ["F", rng.random() < 0.5, co, e]
    lc = {"thousands_sep": cps(rng.choice(LC_SEPS)), "grouping": rng.choice(LC_GROUPINGS),
          "decimal_point": cps(rng.choice([".", ",", "::", "\u066b", ""]))}
    return {"mod": "decimal", "fn": "fmtout", "a": a, "spec": cps(spec), "caps": rng.random() < 0.5,
            "rounding": rng.choice(ROUNDINGS), "lc": lc}


def run_fmtout(case):
    d = build(P, case["a"])
    ctx = P.Context(rounding=getattr(P, case["rounding"]), capitals=int(case["caps"]))
    lc = {"thousands_sep": "".join(map(chr, case["lc"]["thousands_sep"])), "grouping": case["lc"]["grouping"],
          "decimal_point": "".join(map(chr, case["lc"]["decimal_point"]))}
    return cps(d.__format__("".join(map(chr, case["spec"])), ctx, lc))


def gen_lc(rng):
    return {"thousands_sep": cps(rng.choice(LC_SEPS)), "grouping": rng.choice(LC_GROUPINGS),
            "decimal_point": cps(rng.choice([".", ",", "::", "٫", ""]))}


def lc_of(case):
    return {"thousands_sep": "".join(map(chr, case["lc"]["thousands_sep"])), "grouping": case["lc"]["grouping"],
            "decimal_point": "".join(map(chr, case["lc"]["decimal_point"]))}


def gen_fmtnum(rng):
    # _format_number on its own: the spec a valid specifier parses to, its type optionally None
    ip = rng.choice(["0", "1", "12", "1234", "1234567", "".join(rng.choice("0123456789") for _ in range(rng.randint(1, 12)))])
    fp = rng.choice(["", "", "5", "123", "1234", "0000000"])
    exp = rng.choice([0, 0, 1, -1, -2, 7, -30, rng.randint(-500, 500)])
    return {"mod": "decimal", "fn": "fmtnum", "spec": cps(gen_fmt_spec(rng)), "lc": gen_lc(rng),
            "tnone": rng.random() < 0.3, "neg": rng.random() < 0.5, "ip": cps(ip), "fp": cps(fp), "exp": exp}


def run_fmtnum(case):
    spec = P._parse_format_specifier("".join(map(chr, case["spec"])), lc_of(case))
    if case["tnone"]:
        spec["type"] = None
    return cps(P._format_number(case["neg"], "".join(map(chr, case["ip"])), "".join(map(chr, case["fp"])),
                                case["exp"], spec))


ITS_GROUPINGS = [[3, 0, 0], [3, -1, 127], [2, 0], [1, 2, 127], [0], [], [3, 0], [-1], [2, 2, 0, 0],
                 [1, 0, 5], [3, 127], [4, -2, 0], [127]]


def gen_its(rng):
    digits = "".join(rng.choice("0123456789") for _ in range(rng.randint(0, 10)))
    return {"mod": "decimal", "fn": "its", "digits": cps(digits), "sep": cps(rng.choice(["", ",", "..", "abc"])),
            "grouping": rng.choice(ITS_GROUPINGS), "mw": rng.randint(-3, 14)}


def run_its(case):
    spec = {"thousands_sep": "".join(map(chr, case["sep"])), "grouping": case["grouping"]}
    return cps(P._insert_thousands_sep("".join(map(chr, case["digits"])), spec, case["mw"]))


def ih_int(rng):
    return rng.choice([0, 1, -1, 2, -2, 3, 5, -5, 9, 10, -10, 99, 100, 2 ** 63, -(2 ** 63), 2 ** 64, 10 ** 18,
                       rng.randint(-1000, 1000), rng.randint(-10 ** 6, 10 ** 6), rng.randint(-10 ** 40, 10 ** 40),
                       rng.randint(1, 10 ** 80) * 10 ** rng.randint(0, 30)])


def gen_ih(rng):
    # the integer helpers at the end of _pydecimal (:5755-6092)
    op = rng.choice(["lshift", "sqrt", "rshift", "div", "log10lb"])
    a, b = ih_int(rng), ih_int(rng)
    if op == "lshift":
        b = rng.choice([rng.randint(-50, 50), rng.randint(-400, 400), -1, -2, 0, -(2 ** 70)])
        if rng.random() < 0.02:
            a = rng.choice([10 ** 4300, 10 ** 4299 * 7, -(10 ** 4301)])
    elif op == "rshift":
        b = rng.choice([rng.randint(-3, 70), 0, 1, -1, 200])
    elif op == "log10lb" and rng.random() < 0.02:
        a = rng.choice([10 ** 4299, 10 ** 4300, 10 ** 4300 - 1])
    return {"mod": "decimal", "fn": "ih", "op": op, "a": hexint(a), "b": hexint(b)}


def run_ih(case):
    a, b = int(case["a"], 16), int(case["b"], 16)
    op = case["op"]
    if op == "lshift":
        r = P._decimal_lshift_exact(a, b)
        return None if r is None else hexint(r)
    if op == "sqrt":
        return hexint(P._sqrt_nearest(a, b))
    if op == "rshift":
        return hexint(P._rshift_nearest(a, b))
    if op == "div":
        return hexint(P._div_nearest(a, b))
    return hexint(P._log10_lb(a))


_EL_MEMO = P._Log10Memoize()
_EL_MEMO.getdigits(420)
EL_TRUE = _EL_MEMO.digits  # correct digits of log(10), as the cache keeps them


def el_state(rng):
    r = rng.random()
    if r < 0.4:
        return "23025850929940456840179914546843642076011014886"
    if r < 0.6:
        return EL_TRUE
    return EL_TRUE[:rng.randint(0, 120)]


def el_L(rng):
    return rng.choice([8] * 12 + [0, 1, 2, 3, -1, -2, -3, -100, 20])


def el_int(rng, lo, hi):
    return rng.choice([rng.randint(lo, hi), rng.randint(lo, hi), lo, hi, 0, 1, -1])


def gen_el(rng):
    # the exp/log helpers of _pydecimal (:5807-6083), called directly
    op = rng.choice(["ilog", "ilog", "iexp", "iexp", "getdigits", "dlog10", "dlog", "dexp", "dpower"])
    st = el_state(rng)
    a = b = c = d = e = 0
    if op == "ilog":
        M = rng.choice([1, 2, 3, 7, 10, 100, 10 ** rng.randint(1, 60), rng.randint(1, 10 ** 30)])
        if rng.random() < 0.08:
            M = rng.choice([0, -1, -7, -(10 ** 20)])
        x = rng.choice([M, M + 1, M - 1, 2 * M, 10 * M, M // 10, rng.randint(1, 10 ** 40),
                        rng.randint(1, max(1, 20 * abs(M))), 1])
        if rng.random() < 0.08:
            x = rng.choice([0, -1, -M, -(10 ** 30)])
        a, b, c = x, M, el_L(rng)
    elif op == "iexp":
        M = rng.choice([1, 2, 10, 10 ** rng.randint(1, 60), rng.randint(1, 10 ** 30)])
        if rng.random() < 0.08:
            M = rng.choice([0, -1, -(10 ** 10)])
        x = rng.choice([0, 1, -1, rng.randint(-3 * abs(M), 3 * abs(M)), rng.randint(0, 24 * abs(M) // 10),
                        rng.randint(-abs(M), abs(M))])
        a, b, c = x, M, el_L(rng)
    elif op == "getdigits":
        a = rng.choice([rng.randint(-3, 130), rng.randint(0, 50), -1, 0, len(st) - 1, len(st), len(st) + 1])
        if rng.random() < 0.004:
            a = rng.choice([4294, 4295, 4296])
            st = el_state(rng)
    elif op in ("dlog10", "dlog"):
        a = rng.choice([rng.randint(1, 10 ** rng.randint(1, 40)), 1, 9, 10, 11, 99, 10 ** rng.randint(0, 30)])
        if rng.random() < 0.06:
            a = rng.choice([0, -1, -5, -(10 ** 9)])
        b = el_int(rng, -60, 60)
        c = el_int(rng, -6, 60)
    elif op == "dexp":
        a = rng.choice([rng.randint(-10 ** rng.randint(1, 30), 10 ** rng.randint(1, 30)), 1, -1, 0, 5, -5])
        b = el_int(rng, -40, 4)
        c = el_int(rng, -2, 50)
    else:
        a = rng.choice([rng.randint(2, 10 ** rng.randint(1, 30)), 2, 3, 10, 99, 10 ** rng.randint(1, 20) + 1])
        b = el_int(rng, -20, 20)
        if rng.random() < 0.05:
            a = rng.choice([1, 0, -3])
        cc = rng.choice([rng.randint(1, 10 ** rng.randint(1, 12)), 1, 2, 3, 5])
        c = cc if rng.random() < 0.5 else -cc
        if rng.random() < 0.03:
            c = 0
        d = el_int(rng, -12, 4)
        e = rng.randint(1, 40)
    return {"mod": "decimal", "fn": "el", "op": op, "st": st, "a": hexint(a), "b": hexint(b),
            "c": hexint(c), "d": hexint(d), "e": hexint(e)}


def run_el(case):
    m = P._log10_digits.__self__
    m.digits = case["st"]
    a, b, c, d, e = (int(case[k], 16) for k in "abcde")
    op = case["op"]
    try:
        if op == "ilog":
            r = hexint(P._ilog(a, b, c))
        elif op == "iexp":
            r = hexint(P._iexp(a, b, c))
        elif op == "getdigits":
            r = hexint(P._log10_digits(a))
        elif op == "dlog10":
            r = hexint(P._dlog10(a, b, c))
        elif op == "dlog":
            r = hexint(P._dlog(a, b, c))
        elif op == "dexp":
            r = [hexint(v) for v in P._dexp(a, b, c)]
        else:
            r = [hexint(v) for v in P._dpower(a, b, c, d, e)]
        res = {"ok": r}
    except Exception as ex:
        res = {"exc": type(ex).__name__, "msg": str(ex)}
    return [res, m.digits]


def gen_rsig(rng):
    return {"mod": "decimal", "fn": "rsig", "a": gen_dec(rng, special=0.1), "places": rng.randint(-2, 40),
            "rounding": rng.choice(ROUNDINGS)}


# ---------------------------------------------------------------- 3.15.2 _decimal wrappers (CMethods.lean)

C315_DEC = ["as_tuple", "adjusted", "copy_abs", "copy_negate", "number_class", "to_eng_string",
            "copy_sign", "same_quantum", "complex", "dec_reduce"]
C315_CTX = ["etiny", "etop", "ctx_reduce"]
C315_CM = ["c_copy_abs", "c_copy_negate", "c_copy_decimal", "c_copy_sign", "c_number_class",
           "c_to_sci_string", "c_to_eng_string", "c_same_quantum", "c_is_canonical", "c_canonical"]
C_BIG = 999999999999999999


def gen_c315(rng):
    m = rng.choice(C315_DEC + C315_CTX + C315_CM)
    cur = gen_tmpl(rng)
    if m in ("etiny", "etop") and rng.random() < 0.7:
        cur["prec"] = str(rng.choice([1, 2, 28, 10 ** 9, C_BIG, rng.randint(1, C_BIG)]))
        cur["Emin"] = str(rng.choice([0, -1, -999999, -C_BIG, -rng.randint(0, C_BIG)]))
        cur["Emax"] = str(rng.choice([0, 1, 999999, C_BIG, rng.randint(0, C_BIG)]))
    if m == "number_class" and rng.random() < 0.5:
        cur["Emin"] = str(rng.choice([-5, -3, -1, 0]))
    r = rng.random()
    sel = None if r < 0.4 else "other" if r < 0.5 else gen_tmpl(rng)
    if isinstance(sel, dict) and rng.random() < 0.5:
        sel["Emin"] = str(rng.choice([-5, -3, -1, 0]))
    a = ["dec", gen_dec(rng, wide=True, special=0.25)] if m in C315_DEC else gen_arg(rng)
    if m in ("c_is_canonical", "c_canonical") and rng.random() < 0.3:
        a = ["int", str(rng.choice([0, 5, -7]))]
    b = gen_arg(rng)
    return {"mod": "decimal", "fn": "c315", "impl": "c", "m": m, "cur": cur, "sel": sel, "a": a, "b": b}


def tmpl_ctx(M, t):
    return M.Context(prec=int(t["prec"]), rounding=t["rounding"], Emin=int(t["Emin"]),
                     Emax=int(t["Emax"]), capitals=int(t["capitals"]), clamp=int(t["clamp"]),
                     flags=[getattr(M, x) for x in t["flags"]],
                     traps=[getattr(M, x) for x in t["traps"]])


def run_c315(case):
    M = C
    cur = tmpl_ctx(M, case["cur"])
    sel = case["sel"]
    selo = None if sel is None else 5 if sel == "other" else tmpl_ctx(M, sel)
    a, b = build_arg(M, case["a"]), build_arg(M, case["b"])
    m = case["m"]
    if m == "etiny":
        return cur.Etiny()
    if m == "etop":
        return cur.Etop()
    if m == "ctx_reduce":
        r = cur.__reduce__()[1]
        return list(r[:6]) + [[x.__name__ for x in r[6]], [x.__name__ for x in r[7]]]
    if m.startswith("c_"):
        args = [a, b] if m in ("c_copy_sign", "c_same_quantum") else [a]
        r = getattr(cur, m[2:])(*args)
        if m in ("c_to_sci_string", "c_to_eng_string"):
            return cps(r)
        return enc_val(M, r)
    with M.localcontext(cur):
        if m == "as_tuple":
            t = a.as_tuple()
            pv = lambda x: {"s": x} if isinstance(x, str) else {"i": x}
            return [pv(t.sign), [pv(x) for x in t.digits], pv(t.exponent)]
        if m == "adjusted":
            return a.adjusted()
        if m == "copy_abs":
            return enc_dec(a.copy_abs())
        if m == "copy_negate":
            return enc_dec(a.copy_negate())
        if m == "number_class":
            return a.number_class(context=selo)
        if m == "to_eng_string":
            return cps(a.to_eng_string(context=selo))
        if m == "copy_sign":
            return enc_dec(a.copy_sign(b, context=selo))
        if m == "same_quantum":
            return a.same_quantum(b, context=selo)
        if m == "complex":
            z = complex(a)
            return [fbits(z.real), fbits(z.imag)]
        if m == "dec_reduce":
            return cps(a.__reduce__()[1][0])
    raise SystemExit("unknown c315 " + m)


# ---------------------------------------------------------------- 3.15.2 _decimal slots (CRich.lean, CFmtHelpers.lean)

CR_OPS = ["eq", "ne", "lt", "le", "gt", "ge"]
CR_FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, 2.5, 0.1, 1e300, 5e-324, 2.0 ** 63, float("inf"), float("-inf"),
             float("nan"), -float("nan")]


def cr_tmpl(rng):
    t = gen_tmpl(rng)
    r = rng.random()
    if r < 0.3:
        t["traps"] = sorted(set(t["traps"]) | {"FloatOperation"})
    elif r < 0.5:
        t["traps"] = [x for x in t["traps"] if x != "InvalidOperation"]
    return t


def cr_float(rng):
    return fbits(rng.choice(CR_FLOATS)) if rng.random() < 0.6 else gen_float(rng)


def cr_attr(rng):
    r = rng.random()
    if r < 0.7:
        return ["int", hexint(rng.choice([0, 1, -1, 2, 3, 7, -7, 10, 1000, 3 ** 30, -(10 ** 25)]))]
    if r < 0.85:
        return ["float", fbits(rng.choice([1.5, 2.0]))]
    return ["raise"]


def cr_operand(rng, a):
    r = rng.random()
    if r < 0.2:
        return ["dec", gen_dec(rng, wide=True, special=0.3)]
    if r < 0.35:
        n = rng.choice([0, 1, -1, 2, 10, -7, 123, 10 ** 20, -10 ** 20, rng.randint(-10 ** 6, 10 ** 6)])
        if a[0] == "F" and len(a[2]) < 40 and -1 < a[3] < 30 and rng.random() < 0.3:
            n = (-1 if a[1] else 1) * int(a[2]) * 10 ** max(a[3], 0)
        return ["int", hexint(n)]
    if r < 0.55:
        return ["float", cr_float(rng)]
    if r < 0.67:
        im = fbits(rng.choice([0.0, -0.0, 1.0, float("nan"), 5e-324]))
        return ["complex", cr_float(rng), im]
    if r < 0.82:
        d = rng.choice([1, 2, 3, 4, 7, 10, 1000, 3 ** 20])
        n = rng.randint(-10 ** 6, 10 ** 6)
        if a[0] == "F" and len(a[2]) < 30 and -10 < a[3] < 10 and rng.random() < 0.3:
            n = (-1 if a[1] else 1) * int(a[2]) * 10 ** max(a[3], 0) * d // 10 ** max(-a[3], 0)
        g = math.gcd(n, d)
        return ["frac", hexint(n // g), hexint(d // g)]
    if r < 0.95:
        return ["rv", rng.choice(["t", "t", "t", "f", "r"]), cr_attr(rng), cr_attr(rng)]
    return ["other"]


POW_BASES = ["0", "1", "-1", "2", "-2", "3", "5", "10", "0.5", "2.5", "-0.25", "1E+2", "7", "12"]


def cr_powdec(rng, choices):
    if rng.random() < 0.15:
        return rng.choice([["I", False], ["I", True], ["N", False, False, "0"], ["N", True, True, "5"]])
    return enc_dec(P.Decimal(rng.choice(choices)))


def cr_powarg(rng, choices, ints):
    r = rng.random()
    if r < 0.55:
        return ["dec", cr_powdec(rng, choices)]
    if r < 0.85:
        return ["int", str(rng.choice(ints))]
    return ["other"]


PYFMT_SPECS = ["_", ",_", "_f", "_.2f", ">12_", "<15_.3e", "z", "zf", "z.1f", "z.3e", "+z.2f", "z%",
               ".3_f", ".2,f", "10.4_f", "_g", "_n", "x", "10x", ".f", "_d", "%_", "<<_", "\u00e9^9_"]
NUL_TAILS = ["<5", ">12", "^9", "=10", ">20,.2f", "<12.3e", "^15,", ">25n", "=14,.1f", ">8%", "<", "^30n", "<10.3n"]
OVERRIDES = [None, None, {"decimal_point": "\u00e9", "thousands_sep": "\u00a0", "grouping": "\x03"},
             {"decimal_point": "\u066b", "thousands_sep": "\u202f", "grouping": "\x03"},
             {"thousands_sep": "a\x00b", "grouping": "\x03"}, {"decimal_point": "x\x00yz"},
             {"thousands_sep": ["obj"]}, {"decimal_point": ["sur"]}, {}]


def gen_cr(rng):
    m = rng.choice(["rich"] * 6 + ["hash", "hashf", "int", "bool", "pow", "pow", "pyfmt", "nulfill", "nulfill"])
    cur = cr_tmpl(rng)
    c = {"mod": "decimal", "fn": "cr", "impl": "c", "m": m, "cur": cur}
    if m == "rich":
        a = gen_dec(rng, wide=True, special=0.25)
        c.update(a=a, op=rng.choice(CR_OPS), b=cr_operand(rng, a))
    elif m in ("hash", "int", "bool"):
        # int() of a wide exponent is a huge int (or 10**k with a huge k in the model): narrow ones
        c["a"] = gen_dec(rng, wide=(m != "int"), special=0.25)
        if m == "hash" and rng.random() < 0.2:
            c["a"] = enc_dec(P.Decimal(rng.choice([-1, -2, 1, 0, 2 ** 61 - 2, -(2 ** 61) + 1, 2 ** 61 - 1])))
    elif m == "hashf":
        c["bits"] = cr_float(rng)
    elif m == "pow":
        c["a"] = cr_powdec(rng, POW_BASES)
        c["b"] = cr_powarg(rng, ["0", "1", "2", "3", "5", "7", "12", "15", "-1", "0.5", "1E+1"],
                           [0, 1, 2, 3, 5, 9, 15, -1, -2])
        r = rng.random()
        c["md"] = None if r < 0.4 else (["float"] if r < 0.45 else
                                        cr_powarg(rng, ["7", "10", "-3", "0", "1", "0.5", "1000"], [7, 10, -3, 0, 1, 97, 1000]))
        if c["md"] is not None and c["md"] != ["float"]:
            c["a"] = cr_powdec(rng, ["0", "1", "-1", "2", "-2", "3", "5", "10", "7", "12", "2.5", "1E+2"])
    elif m == "pyfmt":
        c["a"] = gen_dec(rng, huge=True, wide=rng.random() < 0.2, special=0.15)
        if rng.random() < 0.1:
            c["a"] = ["F", False, "1" + "0" * rng.choice([4290, 4293, 4294, 4300, 4301]), 0]
        c["spec"] = cps(rng.choice(PYFMT_SPECS))
    else:
        c["a"] = gen_dec(rng, special=0.15)
        tail = rng.choice(NUL_TAILS)
        c["spec"] = [0] + cps(tail)
        ov = rng.choice(OVERRIDES)
        # libmpdec applies an override to every type, _pydecimal's formatter only to 'n'
        c["ov"] = ov if ("n" in tail or (ov and ["obj"] in ov.values() or ov and ["sur"] in ov.values())) else None
    return c


class CRRational:
    def __init__(self, num, den):
        self._n, self._d = num, den

    @property
    def numerator(self):
        return cr_attr_val(self._n)

    @property
    def denominator(self):
        return cr_attr_val(self._d)


class CRRaisingClass:
    @property
    def __class__(self):
        raise RuntimeError("boom")


def cr_attr_val(j):
    if j[0] == "int":
        return int(j[1], 16)
    if j[0] == "float":
        return ffrom(j[1])
    raise RuntimeError("boom")


_CR_REGISTERED = []


def cr_build_operand(j):
    k = j[0]
    if k == "dec":
        return build(C, j[1])
    if k == "int":
        return int(j[1], 16)
    if k == "float":
        return ffrom(j[1])
    if k == "complex":
        return complex(ffrom(j[1]), ffrom(j[2]))
    if k == "frac":
        return fractions.Fraction(int(j[1], 16), int(j[2], 16))
    if k == "rv":
        if j[1] == "r":
            return CRRaisingClass()
        if not _CR_REGISTERED:
            import numbers
            numbers.Rational.register(CRRational)
            _CR_REGISTERED.append(1)
        if j[1] == "t":
            return CRRational(j[2], j[3])
        return object()
    return "x"


def cr_ov(ov):
    if ov is None:
        return None
    out = {}
    for k, v in ov.items():
        if v == ["obj"]:
            out[k] = 1
        elif v == ["sur"]:
            out[k] = "\ud800"
        else:
            out[k] = v
    return out


def run_cr(case):
    cur = tmpl_ctx(C, case["cur"])
    m = case["m"]
    old = C.getcontext()
    C.setcontext(cur)
    try:
        flags = lambda: sorted(s for s in ALL_SIGNALS if cur.flags[getattr(C, s)])
        if m == "rich":
            a = build(C, case["a"])
            r = getattr(a, "__%s__" % case["op"])(cr_build_operand(case["b"]))
            return [None if r is NotImplemented else r, flags()]
        if m == "hash":
            x = build(C, case["a"])

            def one():
                try:
                    h = hash(x)
                except TypeError as e:
                    return ["TypeError", str(e)]
                return "id" if x.is_qnan() and h == object.__hash__(x) else h
            fr = (hash(fractions.Fraction(*x.as_integer_ratio()))
                  if x.is_finite() and abs(x.as_tuple().exponent) < 10000 else None)
            return [one(), one(), fr]
        if m == "hashf":
            f = ffrom(case["bits"])
            x = C.Decimal.from_float(f)
            h = hash(x)
            hd = "id" if x.is_qnan() and h == object.__hash__(x) else h
            hf = hash(f)
            return [hd, "id" if f != f and hf == object.__hash__(f) else hf]
        if m == "int":
            return hexint(int(build(C, case["a"])))
        if m == "bool":
            return bool(build(C, case["a"]))
        if m == "pow":
            a = build(C, case["a"])
            b = build_arg(C, case["b"])
            md = case["md"]
            if md is None:
                r = a.__pow__(b)
            else:
                r = a.__pow__(b, 1.5 if md == ["float"] else build_arg(C, md))
            return [None if r is NotImplemented else enc_dec(r), flags()]
        if m == "pyfmt":
            return cps(format(build(C, case["a"]), "".join(map(chr, case["spec"]))))
        x = build(C, case["a"])
        spec = "".join(map(chr, case["spec"]))
        ov = cr_ov(case["ov"])
        s = x.__format__(spec) if ov is None else x.__format__(spec, ov)
        return list(s.encode("utf-8", "surrogatepass"))
    finally:
        C.setcontext(old)


# ---------------------------------------------------------------- 3.15.2 _decimal constructors (CNew.lean)

CNEW_STRS = [" 1", "1 ", "1_0", "_1", "1\x00", "\x001", "1\x002", "\u0661\u0662\u0663", "\u0661.5e\u0662",
             "1\u2003", "\u30001", "1\x85", "1e999999999999999999", "1e-999999999999999999",
             "0E+999999999999999999", "9e999999999999999998", "1e-1999999999999999997", "",
             "Infinity", "-inf", "sNaN", "-NaN", "NaN0", "NaN000123", "1" * 30, "xyz", "1.5e+", "\uff11\uff10",
             "\U0001d7ce\U0001d7cf", "+\u0e51", "1e1_0", "NaN1_2"]
CNEW_INTS = [0, 1, -1, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64 - 1, 2 ** 64, -2 ** 64,
             10 ** 30, -10 ** 30, 10 ** 4300, -10 ** 5000, 999999999999999999, 10 ** 18]
CNEW_OTHER = ["none", "complex", "bytes", "object", "frac"]


class CSub(C.Decimal if C is not None else object):
    pass


def gen_cnew_dec(rng):
    while True:
        j = gen_dec(rng, wide=True, special=0.3)
        if rng.random() < 0.1:
            j = ["N", rng.random() < 0.5, rng.random() < 0.5, rng.choice(["1", "12", "123", "1" * 9, "9" * 28, "9" * 40])]
        if in_c_limits(j):
            return j


def gen_cnew_seq(rng):
    sign, digits, exp = gen_tuple(rng)
    if rng.random() < 0.15:
        digits = [rng.choice([{"i": rng.randrange(10)}, {"i": 10}, {"i": -1}, {"i": 2 ** 63}, {"b": True}, None])
                  for _ in range(rng.randint(0, 4))]
    items = [["v", sign], ["v", None] if digits is None else ["s", digits, rng.random() < 0.3], ["v", exp]]
    if rng.random() < 0.08:
        items[0] = ["s", [{"i": 0}], False]
    if rng.random() < 0.05:
        items[2] = ["s", [{"i": 1}], rng.random() < 0.5]
    if rng.random() < 0.05:
        items[1] = ["v", rng.choice([{"i": 1}, {"s": "12"}, None])]
    if rng.random() < 0.08:
        n = rng.choice([0, 1, 2, 4])
        items = (items + [["v", {"i": 0}]])[:n]
    return ["seq", items, rng.random() < 0.3]


def gen_cnew_val(rng, kinds):
    k = rng.choice(kinds)
    if k == "absent":
        return ["absent"]
    if k == "dec":
        return ["dec", gen_cnew_dec(rng), rng.random() < 0.7]
    if k == "str":
        s = gen_numeric_string(rng) if rng.random() < 0.6 else rng.choice(CNEW_STRS)
        if rng.random() < 0.05:
            s = "NaN" + "".join(rng.choice("0123456789") for _ in range(rng.randint(0, 40)))
        return ["str", cps(s)]
    if k == "int":
        n = rng.choice(CNEW_INTS) if rng.random() < 0.6 else rng.randint(-10 ** rng.randint(1, 40), 10 ** rng.randint(1, 40))
        return ["int", hexint(n)]
    if k == "seq":
        return gen_cnew_seq(rng)
    if k == "float":
        return ["float", gen_float(rng)]
    return ["other", rng.choice(CNEW_OTHER)]


def gen_cnew(rng):
    m = rng.choice(["new", "new", "new", "create", "create", "create", "cdf", "ff", "fn", "imag", "repr",
                    "radix", "tmpl"])
    cur = gen_tmpl(rng)
    if rng.random() < 0.3:
        cur["prec"] = str(rng.choice([1, 2, 3, 9]))
        cur["clamp"] = rng.choice(["0", "1"])
    if rng.random() < 0.3:
        cur["traps"] = [x for x in cur["traps"] if x != "InvalidOperation"]
    if rng.random() < 0.25 and "FloatOperation" not in cur["traps"]:
        cur["traps"] = cur["traps"] + ["FloatOperation"]
    kinds = {"new": ["absent", "dec", "str", "str", "int", "seq", "seq", "float", "other"],
             "create": ["absent", "dec", "dec", "str", "str", "int", "seq", "seq", "float", "other"],
             "cdf": ["float", "float", "float", "int", "str", "dec", "other"],
             "ff": ["float", "float", "float", "int", "str", "dec", "other"],
             "fn": ["dec", "int", "float", "float", "str", "seq", "other"],
             "imag": ["dec"], "repr": ["dec"], "radix": ["dec"], "tmpl": ["absent"]}[m]
    c = {"mod": "decimal", "fn": "cnew", "impl": "c", "m": m, "cur": cur, "v": gen_cnew_val(rng, kinds),
         "cls": rng.choice([0, 0, 1])}
    if m == "new":
        r = rng.random()
        c["sel"] = None if r < 0.5 else "other" if r < 0.6 else gen_tmpl(rng)
    return c


ABSENT = object()


def cnew_val(j):
    k = j[0]
    if k == "absent":
        return ABSENT
    if k == "dec":
        d = build(C, j[1])
        return d if j[2] else CSub(d)
    if k == "str":
        return "".join(map(chr, j[1]))
    if k == "int":
        return int(j[1], 16)
    if k == "seq":
        items = []
        for it in j[1]:
            if it[0] == "s":
                inner = [unpyval(x) for x in it[1]]
                items.append(inner if it[2] else tuple(inner))
            else:
                items.append(unpyval(it[1]))
        return items if j[2] else tuple(items)
    if k == "float":
        return ffrom(j[1])
    return {"none": None, "complex": 1j, "bytes": b"1", "object": object(),
            "frac": fractions.Fraction(1, 3)}[j[1]]


def run_cnew(case):
    M = C
    cur = tmpl_ctx(M, case["cur"])
    v = cnew_val(case["v"])
    cls = M.Decimal if case["cls"] == 0 else CSub
    m = case["m"]
    used = cur

    def enc_new(r):
        if r is v:
            return ["same"]
        return ["new", 0 if type(r) is M.Decimal else 1, enc_dec(r)]

    old = M.getcontext()
    M.setcontext(cur)
    try:
        try:
            if m == "new":
                sel = case["sel"]
                selo = None if sel is None else 5 if sel == "other" else tmpl_ctx(M, sel)
                if isinstance(selo, M.Context):
                    used = selo
                r = cls(context=selo) if v is ABSENT else cls(v, selo)
                res = {"ok": enc_new(r)}
            elif m == "create":
                r = cur.create_decimal() if v is ABSENT else cur.create_decimal(v)
                res = {"ok": enc_dec(r)}
            elif m == "cdf":
                res = {"ok": enc_dec(cur.create_decimal_from_float(v))}
            elif m == "ff":
                res = {"ok": enc_new(cls.from_float(v))}
            elif m == "fn":
                res = {"ok": enc_new(cls.from_number(v))}
            elif m == "imag":
                res = {"ok": enc_new(v.imag)}
            elif m == "radix":
                res = {"ok": enc_dec(v.radix())}
            elif m == "tmpl":
                res = {"ok": [cps(repr(M.BasicContext)), cps(repr(M.ExtendedContext))]}
            else:
                res = {"ok": cps(repr(v))}
        except Exception as e:
            fmt = isinstance(e, M.DecimalException) or str(e).startswith("conversion from ")
            res = {"exc": type(e).__name__, "msg": None if fmt else str(e)}
    finally:
        M.setcontext(old)
    return [res, sorted(x for x in ALL_SIGNALS if used.flags[getattr(M, x)])]


def gen_case1(rng):
    if ONLY == "fmtout":
        r = rng.random()
        return gen_fmtout(rng) if r < 0.6 else gen_rsig(rng) if r < 0.7 else gen_fmtnum(rng) if r < 0.85 else gen_its(rng)
    if ONLY == "ih":
        return gen_ih(rng)
    if ONLY == "ctxobj":
        return gen_ctxobj(rng)
    if ONLY == "misc":
        return gen_misc(rng)
    if ONLY == "el":
        return gen_el(rng)
    if ONLY == "plumb":
        return gen_plumb(rng) if rng.random() < 0.5 else gen_misc(rng)
    if ONLY == "from2":
        return gen_from2(rng)
    if ONLY == "create":
        return gen_create(rng)
    if ONLY == "c315":
        return gen_c315(rng)
    if ONLY == "cnew":
        return gen_cnew(rng)
    if ONLY == "cr":
        return gen_cr(rng)
    if ONLY == "sdh":
        return gen_sdh(rng)
    if ONLY == "lconv":
        return gen_lconv(rng)
    if ONLY == "fmtc":
        return gen_fmtc(rng)
    r1 = rng.random()
    if C is not None and r1 > 0.93:
        r2 = rng.random()
        return (gen_c315(rng) if r2 < 0.2 else gen_cnew(rng) if r2 < 0.35 else gen_cr(rng) if r2 < 0.5 else
                gen_sdh(rng) if r2 < 0.65 else gen_lconv(rng) if r2 < 0.8 else gen_fmtc(rng))
    if r1 < 0.01:
        return gen_ih(rng) if rng.random() < 0.5 else gen_el(rng)
    if r1 < 0.03:
        return gen_fmtout(rng) if rng.random() < 0.85 else gen_rsig(rng)
    if r1 < 0.05:
        return gen_plumb(rng)
    if r1 < 0.09:
        return gen_misc(rng)
    if rng.random() < 0.04:
        return gen_div_band(rng)
    r0 = rng.random()
    if r0 < 0.05:
        return gen_rich(rng)
    if r0 < 0.07:
        return {"mod": "decimal", "fn": "fromfloat", "bits": gen_float(rng)}
    if r0 < 0.09:
        r = rng.random()
        return gen_new(rng) if r < 0.5 else gen_from2(rng) if r < 0.75 else gen_create(rng)
    if r0 < 0.11:
        return gen_pow10(rng)
    if rng.random() < 0.01:
        # The clinic `unicode` converter of Decimal.__format__, new in 3.15.
        return {"mod": "decimal", "fn": "fmtarg_c", "arg": rng.choice(["int", "NoneType", "float", "bytes"])}
    r = rng.random()
    if r < 0.25:
        return gen_method(rng)
    if r < 0.40:
        return gen_cm(rng)
    if r < 0.45:
        return gen_rop(rng)
    if r < 0.55:
        return gen_ctxobj(rng)
    k = rng.random()
    if k < 0.18:
        return {"mod": "decimal", "fn": rng.choice(["parse_py", "parse_c"]),
                "s": cps(gen_numeric_string(rng))}
    if k < 0.21:
        return {"mod": "decimal", "fn": rng.choice(["strrt_py", "strrt_c"]),
                "a": gen_dec(rng, huge=True, wide=True, special=0.15)}
    if k < 0.24:
        return {"mod": "decimal", "fn": rng.choice(["str_py", "str_c"]),
                "a": gen_dec(rng, huge=True, wide=True, special=0.15)}
    if k < 0.255:
        # to_eng_string; for _pydecimal also exponents around the 4300-digit limit of "%+d"
        fn = rng.choice(["eng_py", "eng_c"])
        a = gen_dec(rng, huge=True, wide=True, special=0.15)
        if fn == "eng_py" and rng.random() < 0.2:
            big = 10 ** rng.choice([4299, 4300, 4301]) + rng.randint(-3, 3)
            a = ["Fh", rng.random() < 0.5, rng.choice(["0", "1", "12", "123", "5000"]),
                 hex(rng.choice([1, -1]) * big)]
        return {"mod": "decimal", "fn": fn, "a": a}
    if k < 0.30:
        s, d, e = gen_tuple(rng)
        return {"mod": "decimal", "fn": rng.choice(["tuple_py", "tuple_c"]), "sign": s, "digits": d, "exp": e}
    if k < 0.33:
        return {"mod": "decimal", "fn": "as_tuple", "impl": rng.choice(["py", "c"]),
                "a": gen_dec(rng, wide=True, special=0.3)}
    if k < 0.37:
        return {"mod": "decimal", "fn": rng.choice(["hash_py", "hash_c"]),
                "a": gen_dec(rng, huge=True, wide=rng.random() < 0.3, special=0.1)}
    if k < 0.43:
        return {"mod": "decimal", "fn": rng.choice(["int_py", "int_c"]),
                "mode": rng.choice(["int", "floor", "ceil", "round"]),
                "a": gen_dec(rng, huge=True, special=0.05)}
    if k < 0.46:
        return {"mod": "decimal", "fn": rng.choice(["ratio_py", "ratio_c"]),
                "a": gen_dec(rng, huge=True, special=0.05)}
    if k < 0.48:
        n = gen_coeff(rng)
        n = int(n) if rng.random() < 0.9 else rng.randrange(10 ** rng.choice([4298, 4299, 4300, 4301]), 10 ** 4302)
        return {"mod": "decimal", "fn": rng.choice(["fromint_py", "fromint_c"]), "n": hex(n)[2:],
                "neg": rng.random() < 0.5}
    if k < 0.58:
        return {"mod": "decimal", "fn": rng.choice(["fmt_py", "fmt_c"]), "spec": cps(gen_spec(rng)),
                "libmpdec": C.__libmpdec_version__.split(".")[0] if C is not None else "4"}
    if k < 0.62:
        return {"mod": "decimal", "fn": rng.choice(["compare_total", "copy_sign"]),
                "impl": rng.choice(["py", "c"]),
                "a": gen_dec(rng, special=0.3), "b": gen_dec(rng, special=0.3)}
    if k < 0.66:
        # quantSpec, the specification the quantize property uses, against _decimal itself.
        return {"mod": "decimal", "fn": "quantspec", "rounding": rng.choice(ROUNDINGS),
                "neg": rng.random() < 0.5, "c": gen_coeff(rng), "e": gen_exp(rng), "qe": gen_exp(rng)}
    if k < 0.68:
        # roundPrec, the specification the multiplication property uses, against _decimal itself.
        return {"mod": "decimal", "fn": "mulspec", "rounding": rng.choice(ROUNDINGS),
                "neg": rng.random() < 0.5, "prec": rng.choice([1, 2, 3, 5, 9, 16, 28]),
                "c1": str(int(gen_coeff(rng)) + 1), "c2": str(int(gen_coeff(rng)) + 1),
                "e1": gen_exp(rng), "e2": gen_exp(rng)}
    impl = rng.choice(["py", "c"])
    op = rng.choice(OPS)
    case = {"mod": "decimal", "fn": "op", "impl": impl, "op": op, "ctx": gen_ctx(rng),
            "a": gen_dec(rng, wide=True), "b": gen_dec(rng, wide=True),
            "n": rng.choice([0, 1, -1, 2, -2, 5, -5, 30, -30, 1000, -1000, 10 ** 6, -10 ** 6])}
    if rng.random() < 0.5:
        case["rounding2"] = rng.choice(ROUNDINGS)
    if op == "quantize" and rng.random() < 0.7:
        case["b"] = ["F", False, "1", rng.randint(-12, 12)]
    if op == "fix" and case["a"][0] == "N":
        case["a"] = ["I", False]
    if impl == "py" and op in ("add", "mul") and rng.random() < 0.03:
        case["a"] = ["F", False, gen_coeff(rng, huge=True), 0]
        case["b"] = ["F", False, gen_coeff(rng, huge=True), 0]
    return case


# ---------------------------------------------------------------- python side

def run_op(M, case):
    c = case["ctx"]
    ctx = M.Context(prec=c["prec"], rounding=getattr(M, c["rounding"]), Emin=c["emin"],
                    Emax=c["emax"], clamp=c["clamp"], capitals=c.get("capitals", 1), traps=[getattr(M, t) for t in c["traps"]],
                    flags=[])
    a, b = build(M, case["a"]), build(M, case["b"])
    r2 = getattr(M, case["rounding2"]) if "rounding2" in case else None
    with M.localcontext(ctx) as cx:
        op = case["op"]
        if op == "add":
            r = cx.add(a, b)
        elif op == "sub":
            r = cx.subtract(a, b)
        elif op == "mul":
            r = cx.multiply(a, b)
        elif op == "quantize":
            r = a.quantize(b, rounding=r2)
        elif op == "tiv":
            r = a.to_integral_value(rounding=r2)
        elif op == "tie":
            r = a.to_integral_exact(rounding=r2)
        elif op == "roundn":
            r = round(a, case["n"])
        elif op == "normalize":
            r = a.normalize()
        elif op == "fix":
            r = cx.create_decimal(a)
        flags = sorted(s for s in SIGNALS if cx.flags[getattr(M, s)])
    return [enc_dec(r), flags]


def enc_val(M, v):
    if isinstance(v, M.Decimal):
        return enc_dec(v)
    if isinstance(v, tuple):
        return [enc_val(M, x) for x in v]
    if v is NotImplemented:
        return None
    if isinstance(v, str) and getattr(enc_val, "str_cps", False):
        return cps(v)
    return v


def make_ctx(M, c):
    return M.Context(prec=c["prec"], rounding=getattr(M, c["rounding"]), Emin=c["emin"],
                     Emax=c["emax"], clamp=c["clamp"], capitals=c.get("capitals", 1), traps=[getattr(M, t) for t in c["traps"]],
                     flags=[])


def build_arg(M, j):
    if j[0] == "dec":
        return build(M, j[1])
    if j[0] == "int":
        return int(j[1])
    if j[0] == "tuple":
        return tuple(str_kind_obj(k) for k in j[1])
    if len(j) > 1 and j[1] == "h":
        return [10 ** 5000] if j[2] == "list" else fractions.Fraction(10 ** 5000)
    if len(j) > 1 and j[1] == "r":
        return BadStr()
    return "x"


class BadStr:
    """str() and repr() raise RuntimeError("boom"); hashable."""
    def __str__(self):
        raise RuntimeError("boom")

    __repr__ = __str__
    __hash__ = object.__hash__


def str_kind_obj(k):
    return {"i": 7, "h": 10 ** 5000, "r": BadStr()}[k]


def run_cm(M, case):
    ctx = make_ctx(M, case["ctx"])
    name = case["m"]
    args = [build_arg(M, case[k]) for k in ("a", "b", "t")][:CMETHODS[name]]
    r = getattr(ctx, name)(*args)
    flags = sorted(s for s in SIGNALS if ctx.flags[getattr(M, s)])
    if name in ("to_eng_string", "to_sci_string"):
        r = cps(r)
    return [enc_val(M, r), flags]


def run_rop(M, case):
    ctx = make_ctx(M, case["ctx"])
    a, b = build(M, case["a"]), build_arg(M, case["b"])
    with M.localcontext(ctx) as cx:
        r = getattr(a, case["m"])(b)
        flags = sorted(s for s in SIGNALS if cx.flags[getattr(M, s)])
    return [enc_val(M, r), flags]


class EqKey:
    """Answers `self == signal` (and the reflected `signal == self`) from a string indexed by
    `_signals` order. As an element of a list at position `pos`, it answers `self == x` for an
    `EqKey` x at an earlier position from `prev[x.pos]` (and NotImplemented to `x == self` itself,
    so that comparison reaches the reflected one); NotImplemented for anything else. It hashes to
    `hv`, or by identity."""

    def __init__(self, answers, pos=None, hv=None, prev=""):
        self.answers = answers
        self.pos = pos
        self.hv = hv
        self.prev = prev

    def __eq__(self, other):
        for M in MODS.values():
            for i, s in enumerate(PY_SIGNAL_ORDER):
                if other is getattr(M, s):
                    a = self.answers[i] if i < len(self.answers) else "n"
                    if a == "r":
                        raise RuntimeError("boom")
                    if a == "i":
                        return NotImplemented
                    return a == "y"
        if (isinstance(other, EqKey) and self.pos is not None and other.pos is not None
                and other.pos < self.pos):
            a = self.prev[other.pos] if other.pos < len(self.prev) else "n"
            if a == "r":
                raise RuntimeError("boom")
            if a == "i":
                return NotImplemented
            return a == "y"
        return NotImplemented

    def __hash__(self):
        return object.__hash__(self) if self.hv is None else self.hv

    def __repr__(self):
        return "EqKey"


PY_SIGNAL_ORDER = ["Clamped", "DivisionByZero", "Inexact", "Overflow", "Rounded", "Underflow",
                   "InvalidOperation", "Subnormal", "FloatOperation"]


def key_obj(M, k, pos=None):
    if isinstance(k, list) and k[0] == "eq":
        if pos is None:
            return EqKey(k[1])
        return EqKey(k[1], pos, k[2] if len(k) > 2 else None, k[3] if len(k) > 3 else "")
    if k == "other":
        return 5
    if k == "hugeint":
        return 10 ** 5000
    if k == "unhash":
        return []
    if k == "badrepr":
        return BadStr()
    return getattr(M, k)


def val_obj(b):
    return 10 ** 5000 if b == "huge" else b


def ctx_val(M, v):
    if v is None:
        return None
    t = v[0]
    if t == "int":
        return int(v[1])
    if t == "hint":
        return int(v[1], 16)
    if t == "bool":
        return v[1]
    if t == "none":
        return None
    if t == "eqobj":
        return EqObj(v[1], v[2] if len(v) > 2 else "i")
    if t == "str":
        return v[1]
    if t == "list":
        return [key_obj(M, k, i) for i, k in enumerate(v[1])]
    if t == "dict":
        return {key_obj(M, k): val_obj(b) for k, b in v[1]}
    if t in ("frozendict", "frozendict_py"):
        return frozendict({key_obj(M, k): val_obj(b) for k, b in v[1]})
    if t == "idx":
        return Idx(int(v[1]))
    if t == "idxsub":
        return Idx(IntSub(int(v[1])))
    if t == "idxflt":
        return Idx(1.5)
    if t == "idxbad":
        return BadIdx()
    if t == "tuple":
        return tuple(str_kind_obj(k) for k in v[1])
    if len(v) > 1 and v[1] == "h":
        return fractions.Fraction(10 ** 5000)
    if len(v) > 1 and v[1] == "r":
        return BadStr()
    return object()


class EqObj:
    """Answers `mode == self` (the reflected __eq__) from a list indexed by _rounding_modes."""
    MODES = ["ROUND_DOWN", "ROUND_HALF_UP", "ROUND_HALF_EVEN", "ROUND_CEILING", "ROUND_FLOOR",
             "ROUND_UP", "ROUND_HALF_DOWN", "ROUND_05UP"]

    def __init__(self, answers, strkind="i"):
        self.answers = answers
        self.strkind = strkind

    def __str__(self):
        if self.strkind == "h":
            return str(10 ** 5000)
        if self.strkind == "r":
            raise RuntimeError("boom")
        return "EqObj"

    def __eq__(self, other):
        if not isinstance(other, str) or other not in self.MODES:
            return NotImplemented
        i = self.MODES.index(other)
        a = self.answers[i] if i < len(self.answers) else "n"
        if a == "r":
            raise RuntimeError("boom")
        if a == "i":
            return NotImplemented
        return a == "y"

    __hash__ = object.__hash__


class Idx:
    def __init__(self, v):
        self.v = v

    def __index__(self):
        return self.v


class IntSub(int):
    pass


class BadIdx:
    def __index__(self):
        raise ValueError("idx")


def enc_ctx(M, c):
    names = lambda d: sorted(k.__name__ for k in ALL_SIG_OBJ[M] if d[k])
    # keys that are not signals, which _pydecimal stores when their __eq__ accepts them (by
    # identity, so no __eq__ runs here)
    extra = lambda d: sum(1 for k in d if not any(k is s for s in ALL_SIG_OBJ[M]))
    return {"prec": hex(c.prec), "rounding": c.rounding if isinstance(c.rounding, str) else "obj",
            "Emin": hex(c.Emin), "Emax": hex(c.Emax),
            "capitals": hex(c.capitals), "clamp": hex(c.clamp), "flags": names(c.flags),
            "traps": names(c.traps), "xf": extra(c.flags), "xt": extra(c.traps)}


ALL_SIG_OBJ = {M: [getattr(M, s) for s in ALL_SIGNALS] for M in MODS.values()}


def with_template(M, t, f):
    D = M.DefaultContext
    saved = (D.prec, D.rounding, D.Emin, D.Emax, D.capitals, D.clamp, dict(D.flags), dict(D.traps))
    try:
        D.prec, D.rounding = int(t["prec"]), t["rounding"]
        D.Emin, D.Emax = int(t["Emin"]), int(t["Emax"])
        D.capitals, D.clamp = int(t["capitals"]), int(t["clamp"])
        for s in ALL_SIG_OBJ[M]:
            D.flags[s] = s.__name__ in t["flags"]
            D.traps[s] = s.__name__ in t["traps"]
        return f()
    finally:
        D.prec, D.rounding, D.Emin, D.Emax, D.capitals, D.clamp = saved[:6]
        D.flags, D.traps = saved[6], saved[7]


def do_act(M, ctx, a):
    D = M.Decimal
    if a == "div00":
        ctx.divide(D(0), D(0))
    elif a == "conv":
        ctx.create_decimal("xyz")
    elif a == "impossible":
        ctx.divide_int(D("1E+30"), D(1))
    elif a == "invalid":
        ctx.sqrt(D(-1))
    elif a == "inexact":
        ctx.divide(D(1), D(3))
    elif a == "divzero":
        ctx.divide(D(1), D(0))


def acted(M, acts):
    ctx = M.Context(prec=28, traps=[], flags=[])
    for a in acts:
        do_act(M, ctx, a)
    return ctx


def run_sd(case):
    ctx = acted(C, case["acts"])
    ctx2 = acted(C, case["acts2"])      # kept alive: a SignalDict dies with its context
    sd = ctx.flags if case["bound"] else type(ctx.flags)()
    key = key_obj(C, case["key"])
    op = case["op"]
    if op == "len":
        return len(sd)
    if op == "iter":
        return [k.__name__ for k in sd]
    if op == "get":
        return sd[key]
    if op in ("set", "clear"):
        sd[key] = op == "set"
        return [s.__name__ for s in ctx2.flags if sd[s]]
    if op == "del":
        del sd[key]
        return None
    if op == "repr":
        return repr(sd)
    if op == "copy":
        d = sd.copy()
        return [k.__name__ for k, v in d.items() if v]
    w = case["w"]
    other = {"copy": lambda: sd.copy(), "self": lambda: sd, "unbound": lambda: type(ctx.flags)(),
             "other_ctx": lambda: ctx2.flags, "bad_dict": lambda: {5: True},
             "copy_frozen": lambda: frozendict(ctx.flags.copy()),
             "bad_frozen": lambda: frozendict({5: True}),
             "none": lambda: 7}[w]()
    r = sd.__eq__(other) if op == "eq" else sd.__ne__(other)
    return "NotImplemented" if r is NotImplemented else r


def run_local(M, case):
    t = case["tmpl"]
    base = with_template(M, t, lambda: M.Context())
    def body():
        kw = {k: ctx_val(M, v) for k, v in case["kw"]}
        M.setcontext(base)
        with M.localcontext(**kw) as nc:
            inner = enc_ctx(M, nc)
        return [inner, M.getcontext() is base]
    saved = M.getcontext()
    try:
        return with_template(M, t, body)
    finally:
        M.setcontext(saved)


def run_method(M, case):
    c = case["ctx"]
    ctx = M.Context(prec=c["prec"], rounding=getattr(M, c["rounding"]), Emin=c["emin"],
                    Emax=c["emax"], clamp=c["clamp"], capitals=c.get("capitals", 1), traps=[getattr(M, t) for t in c["traps"]],
                    flags=[])
    a, b, t = build(M, case["a"]), build(M, case["b"]), build(M, case["t"])
    with M.localcontext(ctx) as cx:
        r = METHODS[case["m"]](M, a, b, t)
        flags = sorted(s for s in SIGNALS if cx.flags[getattr(M, s)])
    return [enc_val(M, r), flags]


def run_python(case):
    fn = case["fn"]

    def thunk():
        if fn in ("parse_py", "parse_c"):
            M = P if fn == "parse_py" else C
            return enc_dec(M.Decimal("".join(map(chr, case["s"]))))
        if fn in ("str_py", "str_c"):
            M = P if fn == "str_py" else C
            return cps(str(build(M, case["a"])))
        if fn in ("eng_py", "eng_c"):
            M = P if fn == "eng_py" else C
            return cps(build(M, case["a"]).to_eng_string())
        if fn in ("strrt_py", "strrt_c"):
            M = P if fn == "strrt_py" else C
            return enc_dec(M.Decimal(str(build(M, case["a"]))))
        if fn in ("tuple_py", "tuple_c"):
            M = P if fn == "tuple_py" else C
            digits = case["digits"]
            t = (unpyval(case["sign"]), None if digits is None else tuple(unpyval(x) for x in digits),
                 unpyval(case["exp"]))
            return cps(str(M.Decimal(t)))
        if fn == "as_tuple":
            t = build(MODS[case["impl"]], case["a"]).as_tuple()
            return [pyval(t.sign), [pyval(x) for x in t.digits], pyval(t.exponent)]
        if fn in ("hash_py", "hash_c"):
            d = build(P if fn == "hash_py" else C, case["a"])
            if d.is_qnan():
                return None
            return hash(d)
        if fn in ("int_py", "int_c"):
            d = build(P if fn == "int_py" else C, case["a"])
            f = {"int": int, "floor": math.floor, "ceil": math.ceil, "round": round}[case["mode"]]
            return hexint(f(d))
        if fn in ("ratio_py", "ratio_c"):
            n, d = build(P if fn == "ratio_py" else C, case["a"]).as_integer_ratio()
            return [hexint(n), hexint(d)]
        if fn in ("fromint_py", "fromint_c"):
            M = P if fn == "fromint_py" else C
            n = int(case["n"], 16)
            return enc_dec(M.Decimal(-n if case["neg"] else n))
        if fn in ("fmt_py", "fmt_c"):
            M = P if fn == "fmt_py" else C
            try:
                format(M.Decimal("1.5"), "".join(map(chr, case["spec"])))
                return "ok"
            except UnicodeEncodeError:
                return "UnicodeEncodeError"
            except ValueError:
                return "ValueError"
        if fn == "quantspec":
            d = C.Decimal((int(case["neg"]), tuple(map(int, case["c"])), case["e"]))
            big = C.Context(prec=5000, Emin=-(10 ** 6), Emax=10 ** 6, traps=[])
            r = d.quantize(C.Decimal((0, (1,), case["qe"])), rounding=getattr(C, case["rounding"]), context=big)
            return "".join(map(str, r.as_tuple().digits))
        if fn == "mulspec":
            ctx = C.Context(prec=case["prec"], rounding=getattr(C, case["rounding"]), Emin=-(10 ** 6),
                            Emax=10 ** 6, traps=[])
            a = C.Decimal((int(case["neg"]), tuple(map(int, case["c1"])), case["e1"]))
            b = C.Decimal((0, tuple(map(int, case["c2"])), case["e2"]))
            t = ctx.multiply(a, b).as_tuple()
            return ["".join(map(str, t.digits)), t.exponent]
        if fn == "compare_total":
            M = MODS[case["impl"]]
            return int(build(M, case["a"]).compare_total(build(M, case["b"])))
        if fn == "copy_sign":
            M = MODS[case["impl"]]
            return enc_dec(build(M, case["a"]).copy_sign(build(M, case["b"])))
        if fn == "rich":
            return run_rich(case)
        if fn == "fromfloat":
            return enc_dec(P.Decimal.from_float(ffrom(case["bits"])))
        if fn == "new_py":
            return run_new(case)
        if fn == "from2":
            return run_from2(case)
        if fn == "create":
            return run_create(case)
        if fn == "pow10":
            v, st = P._is_less_than_pow10a_use_str(int(case["q"]), int(case["a"]))
            return [v, st is not None]
        if fn == "op":
            return run_op(MODS[case["impl"]], case)
        if fn == "m":
            return run_method(MODS[case["impl"]], case)
        if fn == "cm":
            return run_cm(MODS[case["impl"]], case)
        if fn == "rop":
            return run_rop(MODS[case["impl"]], case)
        if fn == "ctxnew":
            M = MODS[case["impl"]]
            init = {k: ctx_val(M, v) for k, v in case["init"].items()}
            return enc_ctx(M, with_template(M, case["tmpl"], lambda: M.Context(**init)))
        if fn == "ctxset":
            M = MODS[case["impl"]]
            c = with_template(M, case["tmpl"], lambda: M.Context(
                prec=int(case["tmpl"]["prec"]), rounding=case["tmpl"]["rounding"],
                Emin=int(case["tmpl"]["Emin"]), Emax=int(case["tmpl"]["Emax"]),
                capitals=int(case["tmpl"]["capitals"]), clamp=int(case["tmpl"]["clamp"]),
                flags=[getattr(M, s) for s in case["tmpl"]["flags"]],
                traps=[getattr(M, s) for s in case["tmpl"]["traps"]]))
            setattr(c, case["name"], ctx_val(M, case["val"]))
            return enc_ctx(M, c)
        if fn == "ctxdel":
            M = MODS[case["impl"]]
            delattr(M.Context(), case["name"])
            return None
        if fn == "ctxrepr":
            M = MODS[case["impl"]]
            return repr(acted(M, case["acts"]))
        if fn == "sd":
            return run_sd(case)
        if fn == "ieee":
            M = MODS[case["impl"]]
            with warnings.catch_warnings():
                warnings.simplefilter("error" if case.get("werr") else "ignore")
                return enc_ctx(M, with_template(M, case["tmpl"], lambda: M.IEEEContext(ctx_val(M, case["bits"]))))
        if fn == "fmtarg_c":
            return C.Decimal(1).__format__({"int": 5, "NoneType": None, "float": 1.5, "bytes": b"f"}[case["arg"]])
        if fn == "local":
            return run_local(MODS[case["impl"]], case)
        if fn == "plumb":
            return run_plumb(case)
        if fn == "c315":
            return run_c315(case)
        if fn == "cnew":
            return run_cnew(case)
        if fn == "cr":
            return run_cr(case)
        if fn == "sdh":
            return run_sdh(case)
        if fn == "lconv":
            return run_lconv(case)
        if fn == "fmtc":
            return run_fmtc(case)
        if fn == "misc":
            return run_misc(case)
        if fn == "fmtout":
            return run_fmtout(case)
        if fn == "ih":
            return run_ih(case)
        if fn == "el":
            return run_el(case)
        if fn == "fmtnum":
            return run_fmtnum(case)
        if fn == "its":
            return run_its(case)
        if fn == "rsig":
            return enc_dec(build(P, case["a"])._round(case["places"], getattr(P, case["rounding"])))
        raise SystemExit("unknown fn " + fn)

    return common.py_result(thunk)


if __name__ == "__main__":
    sys.set_int_max_str_digits(4300)
    common.main(gen_case, run_python, default_cases=20000)
