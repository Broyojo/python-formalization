"""Differential test: Lean model of fractions vs. the running CPython.

Usage: python3 difftest/fractions_diff.py [--cases N] [--seed S]

Exits non-zero on any mismatch. See difftest/common.py.

A Fraction travels as [numerator, denominator] and is rebuilt on both sides
with Fraction(n, d). Ints of 1000+ digits travel as {"hex": hex(i)}, since
json cannot print ints past the int string-conversion limit.
"""

import fractions
import itertools
import math
import numbers
import re
import sys
import types
import unicodedata
from decimal import Decimal
from fractions import Fraction

import common

P = sys.hash_info.modulus
BIG = 10 ** 1000

FNS_UNARY = ["str", "format", "format", "format", "format", "floor", "ceil", "trunc", "int",
             "round", "round_nd", "hash", "limit", "limit", "is_integer", "ratio", "pow",
             "neg", "abs"]
FNS_BINARY = ["add", "sub", "mul", "truediv", "floordiv", "mod", "divmod",
              "eq", "lt", "le", "gt", "ge"]
FNS_OTHER = ["rte", "rte", "rtf", "rtf", "rtf", "ctor", "ctor1", "ctor1", "parse", "parse", "parse", "decimal", "dechash"]


def enc(i):
    return {"hex": hex(i)} if abs(i) >= BIG else i


def dec(j):
    return int(j["hex"], 16) if isinstance(j, dict) else j


def edge_int(rng, huge=False):
    k = rng.randrange(1, 40)
    choices = [0, 1, -1, 2, -2, 3, 5, 7, 10, -10, 12, 100, 999, 1000,
               rng.randrange(-20, 21), rng.randrange(-1000, 1001),
               rng.randrange(-10 ** k, 10 ** k), 10 ** k, -(10 ** k), 2 ** k, 10 ** k + 1,
               P, P - 1, P + 1, 2 * P, -P, P * rng.randrange(1, 5), 2 ** 61, 2 ** 63, -2 ** 63,
               2 ** 64, sys.maxsize, rng.randrange(-2 ** 64, 2 ** 64)]
    if huge:
        choices += [10 ** 4299, 10 ** 4300, -10 ** 4300, 10 ** 4299 + 7, 3 ** 9000,
                    10 ** 4300 + 1]
    return rng.choice(choices)


def edge_frac(rng, huge=False):
    n = edge_int(rng, huge and rng.random() < 0.1)
    d = edge_int(rng, huge and rng.random() < 0.1)
    if d == 0:
        d = 1
    if rng.random() < 0.2:
        d = rng.choice([1, 2, 3, 4, 8, 10, 100, 1000, 7, 6])
    return [n, d]


DIGITS = "0123456789"
# every Unicode decimal digit
UDIGITS = [chr(_c) for _c in range(128, 0x110000) if unicodedata.category(chr(_c)) == "Nd"]
WS = [" ", "\t", "\n", "\x0b", "\x0c", "\r", "\x1c", "\x1f", "\x85", "\xa0", " ",
      " ", " ", " ", " ", " ", " ", "　", "​"]


def rand_digits(rng, allow_us=True):
    out = []
    for _ in range(rng.randrange(1, 6)):
        out.append(rng.choice(DIGITS) if rng.random() < 0.9 else rng.choice(UDIGITS))
    s = "".join(out)
    if allow_us and rng.random() < 0.2:
        pos = rng.randrange(0, len(s) + 1)
        s = s[:pos] + rng.choice(["_", "_", "_", "__"]) + s[pos:]
    return s


def rand_ws(rng):
    if rng.random() < 0.6:
        return ""
    return "".join(rng.choice(WS) for _ in range(rng.randrange(1, 3)))


def rand_numstr(rng):
    s = rand_ws(rng) + rng.choice(["", "", "", "+", "-", "-", "--"])
    form = rng.randrange(4)
    if form == 0:
        s += rand_digits(rng) + rand_ws(rng) + rng.choice(["/", "/", "/", "//", ""]) + rand_ws(rng) + rand_digits(rng)
    else:
        s += rng.choice(["", rand_digits(rng)])
        if rng.random() < 0.7:
            s += "." + rng.choice(["", rand_digits(rng)])
        if rng.random() < 0.5:
            s += rng.choice("eE") + rng.choice(["", "+", "-"]) + rng.choice(["", rand_digits(rng)])
    s += rand_ws(rng)
    r = rng.random()
    if r < 0.05:
        s = "".join(rng.choice("0123456789_./eE+- x١") for _ in range(rng.randrange(0, 8)))
    elif r < 0.08:
        k = rng.choice([4299, 4300, 4301])
        pre = rng.choice(["", "-", "0.", "1/", "1e"])
        if pre == "1e":
            k = 4301  # a smaller exponent this long would make 10**exp run forever
        s = pre + "1" * k + rng.choice(["", "/7", ".5", "e2"])
    elif r < 0.1:
        s = rng.choice(["inf", "nan", "1e", ".", "", " ", "_1", "1_", "0x10", "1.2.3", "1/0",
                        "-0/5", "+.5e-3", "1 / 2", "1/2e3", "1.5/2", "١/٣"])
    return s


def rand_spec(rng):
    if rng.random() < 0.35:
        # general (no presentation type)
        s = ""
        if rng.random() < 0.4:
            if rng.random() < 0.5:
                s += rng.choice("*0x <>")
            s += rng.choice("<>=^")
        s += rng.choice(["", "", "+", "-", " "])
        if rng.random() < 0.3:
            s += "#"
        if rng.random() < 0.5:
            s += rng.choice(["0", "5", "12", "25", "00", "05"])
        if rng.random() < 0.3:
            s += rng.choice(",_")
        if rng.random() < 0.05:
            s += rng.choice(["z", "n", "d", "x", ".2"])
        return s
    s = ""
    if rng.random() < 0.4:
        if rng.random() < 0.5:
            s += rng.choice("*0x <>.")
        s += rng.choice("<>=^")
    s += rng.choice(["", "", "+", "-", " "])
    if rng.random() < 0.3:
        s += "z"
    if rng.random() < 0.3:
        s += "#"
    if rng.random() < 0.3:
        s += "0"
    if rng.random() < 0.6:
        s += str(rng.randrange(0, 30))
    if rng.random() < 0.3:
        s += rng.choice(",_")
    if rng.random() < 0.7:
        s += "." + rng.choice(["", str(rng.randrange(0, 25))])
        if rng.random() < 0.15:
            s += rng.choice(",_")
    s += rng.choice("eEfFgG%" if rng.random() < 0.97 else "nxd")
    return s


MAX = sys.maxsize


def huge_spec(rng, x):
    """A format spec that meets a Py_ssize_t or 4300-digit limit for the Fraction x. A count that
    stays just below sys.maxsize would be a MemoryError, so none is generated."""
    if rng.random() < 0.4:
        # a precision; only a zero with e or g gets past 10**precision
        if x == 0:
            t = rng.choice("eEgG")
            p = rng.choice([str(MAX + (t in "gG")), str(MAX + 1), str(MAX + 2), str(2 ** 64), "9" * 20,
                            "1" + "0" * 4299, "9" * 4300, "9" * 4299 + "8", "0" * 30 + str(2 ** 63), "0" * 4300 + "1",
                            "1" + "0" * 4300, "4300", "4999", "5000", "5001"])
        else:
            t, p = rng.choice("eEfFgG%"), rng.choice(["4298", "4299", "4300", "4301", "4400"])
        return (rng.choice(["", "", "+", " ", "z", "#", "+z#"]) + rng.choice(["", "", "7", "012", "9" * 25, "09" + "9" * 24]) +
                rng.choice(["", ",", "_"]) + "." + p + rng.choice(["", "", ",", "_"]) + t)
    fixed = rng.random() < 0.7
    sign, alt = rng.choice(["", "+", " ", "-"]), rng.choice(["", "#"])
    sep = rng.choice(["", "", ",", "_"])
    tail = "." + str(rng.randrange(0, 9)) + rng.choice(["", "", ",", "_"]) + rng.choice("eEfFgG%") if fixed else ""
    zero = fixed and rng.random() < 0.5
    align = "" if zero else rng.choice(["", "<", ">", "^", "=", "*<", "0^", "é=", "x>"])
    if zero and rng.random() < 0.3:
        zero, align = False, "0="
    text = format(x, sign + alt + sep + tail)
    if zero or align == "0=" and fixed:
        # the zfill argument: the width less the sign and what follows the integer part
        room = len(re.sub(r"^([-+ ]?)[0-9,_]+", r"\1", text))
        least = (4 * MAX + 2) // 3 + room if sep else MAX + 1 + room
    else:
        least = MAX + 1 + len(text)
    w = rng.choice([least, least, least + 1, least + rng.randrange(100), 2 * least, 10 ** 25, 10 ** 4299,
                    10 ** 4300 // 9 * 9, 10 ** 4300])
    w = "9" * 4300 if w == 10 ** 4300 // 9 * 9 else "1" + "0" * 4300 if w == 10 ** 4300 else \
        "1" + "0" * 4299 if w == 10 ** 4299 else str(w)
    return align + sign + alt + ("0" if zero else "") + w + sep + tail


FMT_HELPERS = {k: getattr(Fraction, k) for k in ("_format_general", "_format_float_style")}


def with_fresh_format(warm, thunk):
    """Run thunk with new copies of the two helpers, whose bytecode has not been specialized, or
    (warm) has run often enough to be. The text of `str * int`'s OverflowError depends on it."""
    try:
        for k, f in FMT_HELPERS.items():
            setattr(Fraction, k, types.FunctionType(f.__code__.replace(co_name=k), f.__globals__, k))
        if warm:
            for _ in range(200):
                format(Fraction(1, 3), "9")
                format(Fraction(1, 3), "9.2f")
        return thunk()
    finally:
        for k, f in FMT_HELPERS.items():
            setattr(Fraction, k, f)


class Rat(numbers.Rational):
    """A Rational that is not a Fraction, with no as_integer_ratio."""

    def __init__(self, n, d):
        self.n, self.d = n, d

    numerator = property(lambda self: self.n)
    denominator = property(lambda self: self.d)
    __hash__ = None


for _name in Rat.__abstractmethods__ - {"numerator", "denominator"}:
    setattr(Rat, _name, lambda self, *a: NotImplemented)
Rat.__abstractmethods__ = frozenset()


class RatRatio(Rat):
    """A Rational whose as_integer_ratio disagrees with numerator and denominator:
    3.15 reads the method, 3.14 read the attributes."""

    def __init__(self, n, d, a, b):
        super().__init__(n, d)
        self.a, self.b = a, b

    def as_integer_ratio(self):
        return self.a, self.b


class IntNum(int):
    """Overrides numerator, which 3.14 read and 3.15 no longer does."""

    numerator = property(lambda self: int(self) + 1)


class FracRatio(Fraction):
    def as_integer_ratio(self):
        return self.numerator + 1, self.denominator + 1


class StrRational(str):
    """A str registered as Rational: 3.14 read numerator, 3.15 parses it."""

    numerator = 7
    denominator = 9


numbers.Rational.register(StrRational)


class StrRatio(str):
    def as_integer_ratio(self):
        return 5, 6


class HasRatio:
    def __init__(self, r):
        self.r = r

    def as_integer_ratio(self):
        if isinstance(self.r, str):
            raise RuntimeError(self.r)
        return self.r


class RatioType:
    """A class object has the attribute, but `isinstance(x, type)` keeps it out."""

    def as_integer_ratio(self):
        return 1, 2


class RationalMeta(type):
    numerator = 3
    denominator = 4


numbers.Rational.register(RationalMeta)


class RationalType(metaclass=RationalMeta):
    def as_integer_ratio(self):
        return 1, 2


def make_obj(sp):
    k, a = sp[0], [dec(v) if isinstance(v, (int, dict)) else v for v in sp[1:]]
    return {
        "int": lambda: a[0], "bool": lambda: bool(a[0]), "intnum": lambda: IntNum(a[0]),
        "float": lambda: float.fromhex(a[0]), "decimal": lambda: Decimal(a[0]),
        "rat": lambda: Rat(a[0], a[1]), "ratratio": lambda: RatRatio(*a),
        "frac": lambda: Fraction(a[0], a[1]), "fracratio": lambda: FracRatio(a[0], a[1]),
        "str": lambda: a[0], "strrational": lambda: StrRational(a[0]), "strratio": lambda: StrRatio(a[0]),
        "ratio": lambda: HasRatio(tuple(a)), "ratioraises": lambda: HasRatio(a[0]),
        "ratiotype": lambda: RatioType, "rationaltype": lambda: RationalType, "inttype": lambda: int,
        "none": lambda: None, "object": lambda: object(),
    }[k]()


def describe(x):
    """What Fraction.__new__ asks of x, by the source's own tests."""
    d = {"int": enc(x) if type(x) is int else None, "float": isinstance(x, float),
         "type": isinstance(x, type), "ratio": None, "rational": None}
    if hasattr(x, "as_integer_ratio") and not isinstance(x, type):
        try:
            n, m = x.as_integer_ratio()
            d["ratio"] = [enc(n), enc(m)]
        except Exception as e:
            d["ratio"] = {"exc": type(e).__name__, "msg": str(e)}
    elif hasattr(x, "as_integer_ratio"):
        d["ratio"] = {"exc": "NotCalled", "msg": "x is a type"}
    if isinstance(x, str):
        d["str"] = str(x)
    if isinstance(x, numbers.Rational):
        d["rational"] = [enc(x.numerator), enc(x.denominator)]
    return d


def rand_ctor_obj(rng):
    a, b, c, d = (edge_int(rng) for _ in range(4))
    return rng.choice([
        ["int", enc(a)], ["bool", rng.randrange(2)], ["intnum", enc(a)],
        ["float", rng.choice([1.5, 0.1, -0.0, 2.0 ** 70, 2.0 ** -70, float(a % 1000), float("nan"),
                              float("inf"), float("-inf")]).hex()],
        ["decimal", rng.choice(["1.47", "-0", "1E+3", "NaN", "Infinity", str(a % 1000)])],
        ["rat", enc(a), enc(b or 1)], ["ratratio", enc(a), enc(b or 1), enc(c), enc(d or 1)],
        ["frac", enc(a), enc(b or 1)], ["fracratio", enc(a), enc(b or 1)],
        ["str", rand_numstr(rng)], ["strrational", rand_numstr(rng)], ["strratio", rand_numstr(rng)],
        ["ratio", enc(a), enc(b)], ["ratio", enc(a), enc(b), enc(c)], ["ratioraises", "from callback"],
        ["ratiotype"], ["rationaltype"], ["inttype"], ["none"], ["object"]])

# ---------------------------------------------------------------------------
# Object-level cases ("o_*"): which object comes back, of which class, and what the
# other operand is asked. An operand that is not an exact builtin travels as its answers
# to every question the source can ask (computed here by asking the real object), and
# the Lean side answers from that table (Fractions/ObjDiff.lean). Calls and operators the
# model leaves to the operand travel the same way, keyed by their arguments.

import operator
import struct
from abc import abstractmethod
import decimal as _decimal_mod

try:
    import _decimal
    C_DEC = _decimal_mod.Decimal is _decimal.Decimal
except ImportError:
    C_DEC = False


class Sub(Fraction):
    pass


class Abs1(Fraction):
    @abstractmethod
    def zz(self): ...

    @abstractmethod
    def aa(self): ...


class Abs2(Fraction):
    @abstractmethod
    def zz(self): ...


class RC(Fraction):
    def _richcmp(self, other, op):
        return "rc:" + op.__name__


CLASSES = [Fraction, Sub, Abs1, Abs2, RC]


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


EXC = {"RuntimeError": RuntimeError, "ValueError": ValueError, "TypeError": TypeError,
       "AttributeError": AttributeError}


def answer(spec):
    """An answer spec is a value, or ["raise", cls, msg]."""
    if isinstance(spec, list) and spec and spec[0] == "raise":
        raise EXC[spec[1]](spec[2])
    if isinstance(spec, dict) and "fl" in spec:
        return unbits(spec["fl"])
    if isinstance(spec, dict) and "tup" in spec:
        return tuple(spec["tup"])
    if isinstance(spec, dict) and "cnt" in spec:
        return Cnt(*spec["cnt"])
    return dec(spec) if isinstance(spec, dict) else spec


class Cnt:
    """A number that is not an int: every operator gives another one, comparisons too with mode
    "obj", and the operator called `mode` raises. With mode "inplace", `//=` is not `//`. It
    travels as its value and mode, so two equal ones are the same value to the model."""

    def __init__(self, v, mode=""):
        self.v, self.mode = v, mode

    def name(self):
        return "Cnt:%s:%s" % (hex(self.v) if isinstance(self.v, int) else self.v, self.mode)

    def hit(self, name):
        if self.mode == name:
            raise RuntimeError("from %s of %s" % (name, self.name()))

    def __index__(self):
        self.hit("index")
        return operator.index(self.v)

    def __int__(self):
        self.hit("int")
        return int(self.v)

    def __bool__(self):
        self.hit("truth")
        return bool(self.v)

    def __str__(self):
        self.hit("str")
        # the text the model has for a value that travels by name
        return "\0opaque:" + self.name()

    def __neg__(self):
        self.hit("neg")
        return Cnt(-self.v, self.mode)

    def __ifloordiv__(self, other):
        self.hit("ifloordiv")
        if self.mode != "inplace" or type(other) is not int:
            return NotImplemented
        return Cnt(1000 + self.v // other, self.mode)

    __hash__ = None


def _cnt_ops():
    def make(name, op, cmp, refl):
        def f(self, other):
            if type(other) not in (Cnt, int, float, bool):
                return NotImplemented
            self.hit(name)
            o = other.v if type(other) is Cnt else other
            r = op(o, self.v) if refl else op(self.v, o)
            return r if cmp and self.mode != "obj" else Cnt(r, self.mode)
        return f

    for n in ("eq", "lt", "gt", "le", "ge"):
        setattr(Cnt, "__%s__" % n, make(n, getattr(operator, n), True, False))
    for n in ("add", "sub", "mul", "floordiv", "pow"):
        setattr(Cnt, "__%s__" % n, make(n, getattr(operator, n), False, False))
        setattr(Cnt, "__r%s__" % n, make(n, getattr(operator, n), False, True))


_cnt_ops()

CNT_IDS = {}
CNT_MODES = [""] * 8 + ["obj"] * 5 + ["inplace"] * 2 + ["ifloordiv", "index", "int", "truth", "str", "neg", "eq", "lt", "gt", "le", "ge", "add",
                                      "sub", "mul", "floordiv", "pow"]


def rand_cnt(rng, v):
    return [v, rng.choice(CNT_MODES)]


class Named:
    def __repr__(self):
        return type(self).__name__ + "()"


class RatObj(Named, numbers.Rational):
    def __init__(self, n, d):
        self.n, self.d = n, d

    numerator = property(lambda self: answer(self.n))
    denominator = property(lambda self: answer(self.d))
    __hash__ = None


for _name in RatObj.__abstractmethods__ - {"numerator", "denominator"}:
    setattr(RatObj, _name, lambda self, *a: NotImplemented)
RatObj.__abstractmethods__ = frozenset()


def _payload(p):
    p = answer(p)
    return tuple(dec(t) for t in p) if isinstance(p, list) else p


class RatioObj(Named):
    def __init__(self, p, how="tuple"):
        self.p, self.how = p, how

    def as_integer_ratio(self):
        r = _payload(self.p)
        if self.how == "list" and isinstance(r, tuple):
            return list(r)
        if self.how == "iter" and isinstance(r, tuple):
            return iter(r)
        return r


class StrSub(str):
    pass


class ComplexSub(complex):
    pass


class ComplexObj(Named):
    """A numbers.Complex whose answers are given."""

    def __init__(self, im, re, fl, cx):
        self.im, self.re, self.fl, self.cx = im, re, fl, cx

    imag = property(lambda self: answer(self.im))
    real = property(lambda self: answer(self.re))

    def __float__(self):
        return answer(self.fl)

    def __complex__(self):
        return complex(answer(self.cx), 1.0)


numbers.Complex.register(ComplexObj)


class RealObj(ComplexObj):
    """The same registered as numbers.Real."""


numbers.Real.register(RealObj)


class BoundObj(Named):
    """A max_denominator that behaves like an int, or raises from one comparison."""

    def __init__(self, v, bad):
        self.v, self.bad = v, bad

    def _cmp(name, op):
        def f(self, other):
            if self.bad == name:
                raise RuntimeError("from " + name)
            return op(self.v, other)
        return f

    __lt__ = _cmp("lt", lambda a, b: a < b)
    __gt__ = _cmp("gt", lambda a, b: a > b)
    __ge__ = _cmp("ge", lambda a, b: a >= b)
    __le__ = _cmp("le", lambda a, b: a <= b)
    __sub__ = _cmp("sub", lambda a, b: a - b)


class FloatSub(float):
    pass


class FloatSubRatio(float):
    def __new__(cls, v, p):
        o = float.__new__(cls, v)
        o.p = p
        return o

    def as_integer_ratio(self):
        return _payload(self.p)


class DecSub(Decimal):
    pass


class DecSubRatio(Decimal):
    def __new__(cls, v, p):
        o = Decimal.__new__(cls, v)
        o.p = p
        return o

    def as_integer_ratio(self):
        return _payload(self.p)


class IntSub(int):
    pass


class IntegralObj:
    def __init__(self, i, r):
        self.i, self.r = i, r

    def __int__(self):
        return answer(self.i)

    def __repr__(self):
        return answer(self.r)


numbers.Integral.register(IntegralObj)


class BadClass:
    @property
    def __class__(self):
        raise RuntimeError("no class")

    def __repr__(self):
        return "BadClass()"


class Num:
    """A slot value that is not an int."""

    def __init__(self, s, t, n, a):
        self.s, self.t, self.n, self.a = s, t, n, a

    def __str__(self):
        return answer(self.s)

    __repr__ = __str__

    def __bool__(self):
        return answer(self.t)

    def __neg__(self):
        return answer(self.n)

    def __abs__(self):
        return answer(self.a)


class Opaque(Named):
    pass


def make_val(sp, objs, ins):
    """Build the Python value of a spec. Objects are numbered in `objs`, Fraction inputs in
    `ins`, in the order the Lean side allocates them."""
    k, a = sp[0], sp[1:]
    if k == "int":
        return dec(a[0])
    if k == "bool":
        return bool(a[0])
    if k == "float":
        return unbits(a[0])
    if k == "complex":
        return complex(unbits(a[0]), unbits(a[1]))
    if k == "dec":
        return Decimal(a[0])
    if k == "str":
        return a[0]
    if k == "none":
        return None
    if k == "cnt":
        return Cnt(*a)
    if k == "cls":
        return CLASSES[a[0]]
    if k == "frac":
        f = CLASSES[a[0]]._from_coprime_ints(make_val(a[1], objs, ins), make_val(a[2], objs, ins))
        ins.append(f)
        return f
    o = {"rat": lambda: RatObj(a[0], a[1]), "ratio": lambda: RatioObj(*a),
         "strsub": lambda: StrSub(a[0]), "complexsub": lambda: ComplexSub(unbits(a[0]), unbits(a[1])),
         "complexobj": lambda: ComplexObj(*a), "realobj": lambda: RealObj(*a),
         "bound": lambda: BoundObj(dec(a[0]), a[1]),
         "intsub": lambda: IntSub(dec(a[0])), "floatsub": lambda: FloatSub(unbits(a[0])),
         "floatsubratio": lambda: FloatSubRatio(unbits(a[0]), a[1]),
         "decsub": lambda: DecSub(a[0]), "decsubratio": lambda: DecSubRatio(a[0], a[1]),
         "integral": lambda: IntegralObj(a[0], a[1]), "badclass": lambda: BadClass(),
         "num": lambda: Num(*a), "opaque": lambda: Opaque(), "inttype": lambda: int}[k]()
    objs.append(o)
    return o


def encdec(v):
    t = v.as_tuple()
    coeff = int("".join(map(str, t.digits)) or "0")
    if t.exponent == "F":
        return {"dec": ["inf", t.sign]}
    if t.exponent in ("n", "N"):
        return {"dec": ["nan", t.sign, t.exponent == "N", coeff]}
    return {"dec": ["fin", t.sign, coeff, t.exponent]}


def encv(v, objs, ins):
    """The model's encoding of a Python value."""
    if v is None:
        return None
    if v is NotImplemented:
        return "NI"
    if type(v) is bool:
        return {"bool": v}
    if type(v) is int:
        return {"int": enc(v)}
    if type(v) is float:
        return {"float": bits(v)}
    if type(v) is complex:
        return {"complex": [bits(v.real), bits(v.imag)]}
    if type(v) is str:
        return {"str": v}
    if type(v) is Cnt and v.mode == "str":
        # by number, since the model takes the text of a name as given
        return {"obj": CNT_IDS.setdefault(v.name(), 10 ** 6 + len(CNT_IDS))}
    if type(v) is Cnt:
        return {"opaque": v.name()}
    if type(v) is Decimal:
        return encdec(v)
    if issubclass(type(v), Fraction):
        idx = next((i for i, f in enumerate(ins) if f is v), "new")
        return {"frac": [type(v).__name__, encv(v._numerator, objs, ins),
                         encv(v._denominator, objs, ins)], "id": idx}
    if type(v) is tuple and len(v) == 2:
        return {"pair": [encv(v[0], objs, ins), encv(v[1], objs, ins)]}
    if issubclass(type(v), type) and v in CLASSES:
        return {"cls": CLASSES.index(v)}
    for i, o in enumerate(objs):
        if o is v:
            return {"obj": i}
    return {"opaque": type(v).__name__}


def ask(thunk, conv=lambda v: v):
    try:
        return {"ok": conv(thunk())}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def describe_obj(x, objs, ins):
    """Every answer the source can ask of an object the model does not compute."""
    ev = lambda v: encv(v, objs, ins)

    def ratio():
        r = x.as_integer_ratio()
        try:
            it = iter(r)
        except TypeError:
            return {"noniter": type(r).__name__}
        return {"items": [ev(t) for t in it]}

    def ratio_seq():
        r = x.as_integer_ratio()
        try:
            it = iter(r)
        except TypeError:
            return {"noniter": type(r).__name__}
        sized = type(r) in (tuple, list, dict)
        return {"items": [ev(t) for t in (it if sized else itertools.islice(it, 3))], "sized": sized}

    return {
        "isFraction": ask(lambda: isinstance(x, Fraction)),
        "isIntTy": ask(lambda: isinstance(x, int)),
        "isComplexTy": ask(lambda: isinstance(x, complex)),
        "isReal": ask(lambda: isinstance(x, numbers.Real)),
        "isComplexABC": ask(lambda: isinstance(x, numbers.Complex)),
        "strOf": ask(lambda: str.__str__(x) if isinstance(x, str) else None),
        "imag": ask(lambda: x.imag, ev),
        "real": ask(lambda: x.real, ev),
        "toFloat": ask(lambda: bits(float(x))),
        "toComplex": ask(lambda: complex(x), ev),
        "ratioSeq": ask(ratio_seq),
        "index": ask(lambda: operator.index(x), ev),
        "isRational": ask(lambda: isinstance(x, numbers.Rational)),
        "isIntegral": ask(lambda: isinstance(x, numbers.Integral)),
        "floatOf": ask(lambda: bits(x) if isinstance(x, float) else None),
        "isDecimal": ask(lambda: isinstance(x, Decimal)),
        "isType": ask(lambda: isinstance(x, type)),
        "hasRatio": ask(lambda: hasattr(x, "as_integer_ratio")),
        "ratio": ask(ratio),
        "numerator": ask(lambda: x.numerator, ev),
        "denominator": ask(lambda: x.denominator, ev),
        "typeName": type(x).__name__,
        "repr": ask(lambda: repr(x)),
        "str": ask(lambda: str(x)),
        "truth": ask(lambda: bool(x)),
        "toInt": ask(lambda: enc(int(x))),
        "neg": ask(lambda: -x, ev),
        "abs": ask(lambda: abs(x), ev),
    }


def rand_answer(rng, gen):
    if rng.random() < 0.12:
        return ["raise", rng.choice(list(EXC)), "from callback"]
    return gen()


FLOATS = [0.0, -0.0, 0.5, 1.5, -2.25, 0.1, 1e300, -1e-300, 5e-324, 2.0 ** 1023 * 1.5, 2.0 ** -1074,
          3.0, -7.0, 1e16, 2.0 ** 60, float("inf"), float("-inf"), float("nan")]


def rand_float_bits(rng):
    r = rng.random()
    if r < 0.7:
        return bits(rng.choice(FLOATS))
    if r < 0.8:
        return bits(float("nan")) | rng.randrange(1, 2 ** 51)
    if r < 0.9:
        return bits(float(rng.randrange(-1000, 1000)) / rng.choice([1, 2, 4, 8, 3, 10]))
    return rng.randrange(0, 2 ** 64)


DECS = ["1.47", "-0", "0", "1E+3", "-12.5E-7", "NaN", "-sNaN", "Infinity", "-Infinity", "7",
        "123456789012345678901234567890.5", "1E-40", "NaN123"]


def rand_payload(rng):
    a, b, c = edge_int(rng), edge_int(rng) or 1, edge_int(rng)
    return rand_answer(rng, lambda: rng.choice([[enc(a), enc(b)], [enc(a), enc(b)], [enc(a)], [],
                                                 [enc(a), enc(b), enc(c)], enc(a)]))


def rand_complexobj(rng):
    num = lambda: rand_answer(rng, lambda: rng.choice([0, 0, {"fl": 0}, 1, {"fl": rand_float_bits(rng)}]))
    fl = lambda: rand_answer(rng, lambda: {"fl": rand_float_bits(rng)})
    return [rng.choice(["complexobj", "realobj"]), num(), num(), fl(), fl()]


def rand_operand(rng):
    a, b = edge_int(rng), edge_int(rng)
    ans_int = lambda v: rand_answer(rng, lambda: enc(v))
    return rng.choice([
        ["int", enc(a)], ["int", enc(rng.randrange(-5, 6))], ["bool", rng.randrange(2)],
        ["float", rand_float_bits(rng)], ["float", rand_float_bits(rng)],
        ["dec", rng.choice(DECS)], ["str", rng.choice(["1.5", "x", ""])], ["none"],
        ["cls", rng.randrange(2)],
        ["frac", rng.choice([0, 1]), ["int", enc(a)], ["int", enc(abs(b) or 1)]],
        ["rat", ans_int(a), ans_int(b or 1)],
        ["ratio", rand_payload(rng), rng.choice(["tuple", "list", "iter"])],
        ["complex", rand_float_bits(rng), rng.choice([0, bits(-0.0), rand_float_bits(rng)])],
        ["complexsub", rand_float_bits(rng), rng.choice([0, rand_float_bits(rng)])],
        ["strsub", rand_numstr(rng)],
        rand_complexobj(rng),
        ["intsub", enc(a)], ["floatsub", rand_float_bits(rng)],
        ["floatsubratio", rand_float_bits(rng), rand_payload(rng)],
        ["decsub", rng.choice(DECS)], ["decsubratio", rng.choice(DECS), rand_payload(rng)],
        ["integral", ans_int(a), rand_answer(rng, lambda: "Integral()")],
        ["badclass"], ["opaque"], ["inttype"],
    ])


def rand_slot(rng, allow_obj):
    if allow_obj and rng.random() < 0.3:
        return ["num", rand_answer(rng, lambda: rng.choice(["N", "", "big"])),
                rand_answer(rng, lambda: rng.random() < 0.5),
                rand_answer(rng, lambda: enc(edge_int(rng))),
                rand_answer(rng, lambda: enc(edge_int(rng)))]
    return ["int", enc(edge_int(rng, rng.random() < 0.05))]


def rand_self(rng, allow_obj=False):
    n = rand_slot(rng, allow_obj)
    d = rand_slot(rng, allow_obj)
    if d[0] == "int":
        d = ["int", enc(abs(dec(d[1])) or 1)]
    if rng.random() < 0.3:
        d = ["int", 1]
    if rng.random() < 0.1:
        n = ["int", 0]
    return ["frac", rng.choice([0, 0, 1, 4]), n, d]


O_FNS = ["o_from_number", "o_from_number", "o_from_float", "o_from_float", "o_from_decimal",
         "o_from_decimal", "o_fci", "o_repr", "o_bool", "o_reduce", "o_copy", "o_deepcopy",
         "o_pos", "o_neg", "o_abs", "o_cmp", "o_cmp", "o_cmp", "o_rpow", "o_rpow", "o_rpow"] + \
    ["o_new"] * 9 + ["o_eq"] * 6 + ["o_pow"] * 6 + ["o_fb"] * 8 + ["o_limit"] * 5 + \
    ["o_int"] * 3 + ["o_ratio", "o_hash", "o_format", "o_format", "o_format"]

OPS = {"lt": "__lt__", "gt": "__gt__", "le": "__le__", "ge": "__ge__"}
ORDER = ("self", "x", "y", "n", "d", "modulo")


class Table:
    """Records every operator the model leaves to the operands, by running the statements of
    fractions.py that use them. The recorded answers are inputs of the model; the expected
    result always comes from fractions.py itself."""

    def __init__(self, objs, ins):
        self.objs, self.ins, self.rows = objs, list(ins), []

    def ev(self, v):
        return encv(v, self.objs, self.ins)

    def rec(self, name, f, *args):
        key = [name] + [self.ev(v) for v in args]
        try:
            v = f(*args)
        except Exception as e:
            self.rows.append([key, {"exc": type(e).__name__, "msg": str(e)}])
            raise
        conv = v if name in ("str", "truth") else enc(v) if name == "int" else self.ev(v)
        self.rows.append([key, {"ok": conv}])
        if issubclass(type(v), Fraction) and not any(v is i for i in self.ins):
            self.ins.append(v)
        return v

    def op(self, name, *args):
        f = {"add": operator.add, "sub": operator.sub, "mul": operator.mul, "pow": operator.pow,
             "floordiv": operator.floordiv, "ifloordiv": operator.ifloordiv, "eq": operator.eq, "ge": operator.ge, "lt": operator.lt,
             "gt": operator.gt, "le": operator.le, "neg": operator.neg, "gcd": math.gcd,
             "index": operator.index, "str": str, "int": int}[name]
        if all(type(v) is int for v in args):
            return f(*args)
        return self.rec(name, f, *args)

    def truth(self, v):
        return bool(v) if type(v) in (bool, int) else self.rec("truth", bool, v)

    def float(self, a):
        return self.op("int", a._numerator) / self.op("int", a._denominator)

    def new2(self, x, y):
        op, truth = self.op, self.truth
        if not (isinstance(x, numbers.Rational) and isinstance(y, numbers.Rational)):
            return
        n, d = op("mul", x.numerator, y.denominator), op("mul", y.numerator, x.denominator)
        if truth(op("eq", d, 0)):
            op("str", n)
            return
        g = op("gcd", n, d)
        if truth(op("lt", d, 0)):
            g = op("neg", g)
        op("ifloordiv", n, g)
        op("ifloordiv", d, g)

    def eq(self, a, b):
        op, truth = self.op, self.truth
        if type(b) is int or isinstance(b, numbers.Rational):
            if truth(op("eq", a._numerator, b.numerator)):
                op("eq", a._denominator, b.denominator)
            return
        if isinstance(b, numbers.Complex) and truth(op("eq", b.imag, 0)):
            b = b.real
        if isinstance(b, float):
            op("eq", 0.0, b)
            self.eq(a, Fraction.from_float(b))

    def pow(self, a, b):
        op, truth = self.op, self.truth
        if isinstance(b, numbers.Rational):
            if truth(op("eq", b.denominator, 1)):
                p = b.numerator
                if truth(op("ge", p, 0)):
                    op("pow", a._numerator, p)
                    op("pow", a._denominator, p)
                elif truth(op("gt", a._numerator, 0)):
                    op("pow", a._denominator, op("neg", p))
                    op("pow", a._numerator, op("neg", p))
                elif truth(op("eq", a._numerator, 0)):
                    op("str", op("pow", a._denominator, op("neg", p)))
                else:
                    op("pow", op("neg", a._denominator), op("neg", p))
                    op("pow", op("neg", a._numerator), op("neg", p))
            else:
                x = self.float(a)
                op("pow", x, self.float(b) if isinstance(b, Fraction) else float(b))
        elif isinstance(b, (float, complex)):
            op("pow", self.float(a), b)

    def int(self, a, index):
        op = self.op
        if op("lt", a._numerator, 0):
            v = op("neg", op("floordiv", op("neg", a._numerator), a._denominator))
        else:
            v = op("floordiv", a._numerator, a._denominator)
        if index:
            op("index", v)

    def limit(self, a, m):
        op, truth = self.op, self.truth
        if truth(op("lt", m, 1)) or truth(op("le", a._denominator, m)):
            return
        p0, q0, p1, q1 = 0, 1, 1, 0
        n, d = a._numerator, a._denominator
        while True:
            e = n // d
            q2 = q0 + e * q1
            if truth(op("gt", q2, m)):
                break
            p0, q0, p1, q1 = p1, q1, p0 + e * p1, q2
            n, d = d, n - e * d
        k = op("floordiv", op("sub", m, q0), q1)
        if not truth(op("le", op("mul", 2 * d, op("add", q0, op("mul", k, q1))), a._denominator)):
            op("add", p0, op("mul", k, p1))
            op("add", q0, op("mul", k, q1))


def table(objs, ins, thunk):
    t = Table(objs, ins)
    try:
        thunk(t)
    except Exception:
        pass
    return t.rows


REAL_OPS = {"add": ("__add__", "__radd__"), "sub": ("__sub__", "__rsub__"), "mul": ("__mul__", "__rmul__"),
            "truediv": ("__truediv__", "__rtruediv__")}


def mono(a, b):
    """mono doc"""
    return ("mono", (a, b))


def fb(a, b):
    return ("fb", (a, b))


def fb_method(c):
    if c.get("real"):
        return getattr(Fraction, REAL_OPS[c["real"]][c["rev"]])
    pair = Fraction._operator_fallbacks(mono, fb) if c["hc"] is None else \
        Fraction._operator_fallbacks(mono, fb, c["hc"])
    return pair[c["rev"]]


def rand_pow_operand(rng):
    small = lambda: rng.randrange(-6, 7)
    r = rng.random()
    if r < 0.12:
        c = lambda: {"cnt": rand_cnt(rng, small())}
        return rng.choice([["rat", c(), 1], ["rat", c(), {"cnt": rand_cnt(rng, 1)}], ["rat", small(), {"cnt": rand_cnt(rng, 1)}],
                           ["frac", 0, ["cnt", *c()["cnt"]], ["int", 1]],
                           ["frac", 0, ["float", bits(float(small()))], ["float", bits(rng.choice([1.0, 1.0, 2.0]))]],
                           ["frac", 0, ["cnt", *c()["cnt"]], ["cnt", *rand_cnt(rng, rng.choice([1, 1, 2]))]]])
    if r < 0.25:
        return rng.choice([["int", rng.randrange(-8, 9)], ["bool", rng.randrange(2)], ["intsub", small()]])
    if r < 0.45:
        return ["frac", rng.choice([0, 1]), ["int", small()], ["int", rng.choice([1, 1, 2, 3])]]
    if r < 0.6:
        return ["rat", rand_answer(rng, lambda: rng.choice([small(), {"fl": bits(2.0)}, {"fl": bits(-0.5)}])),
                rand_answer(rng, lambda: rng.choice([1, 1, 2, {"fl": bits(1.0)}, {"fl": bits(2.0)}]))]
    while True:
        sp = rand_operand(rng)
        if sp[0] not in ("int", "frac", "rat", "intsub"):
            return sp


def rand_new_operand(rng):
    if rng.random() < 0.3:
        return [rng.choice(["str", "str", "str", "strsub"]), rand_numstr(rng)]
    return rand_operand(rng)


def rand_new_pair(rng):
    a, b = edge_int(rng, rng.random() < 0.03), edge_int(rng, rng.random() < 0.03)
    if rng.random() < 0.25:
        # products that are not ints
        v = lambda: rng.choice([0, 1, -1, 2, -6, 12, rng.randrange(-99, 100)])
        c = lambda: rng.choice([{"cnt": rand_cnt(rng, v())}, {"cnt": rand_cnt(rng, v())}, v(), {"fl": bits(float(v()))}])
        r = rng.random()
        if r < 0.1:
            return ["rat", {"tup": [v(), v()]}, 1], rng.choice([["int", 0], ["rat", 0, 1], ["intsub", 0]])
        if r < 0.3:
            return ["frac", 0, ["cnt", *rand_cnt(rng, v())], ["int", 3]], ["int", v()]
        return ["rat", c(), c()], rng.choice([["rat", c(), c()], ["int", v()], ["bool", 1], ["frac", 0, ["int", v()], ["int", 5]]])
    slot = lambda v: rand_answer(rng, lambda: rng.choice([enc(v), enc(v), {"fl": rand_float_bits(rng)}]))
    one = lambda v: rng.choice([["int", enc(v)], ["int", enc(v)], ["bool", v % 2], ["intsub", enc(v)],
                                ["frac", rng.choice([0, 1]), ["int", enc(v)], ["int", rng.randrange(1, 9)]],
                                ["rat", slot(v), slot(edge_int(rng) or 1)]])
    x = one(a) if rng.random() < 0.85 else rand_operand(rng)
    y = one(rng.choice([b, b, b, 0])) if rng.random() < 0.85 else rand_operand(rng)
    return x, y


def rand_bound(rng, d):
    v = rng.choice([1, 2, 3, 10, 100, rng.randrange(1, 1000), abs(d), max(abs(d) - 1, 1), abs(d) // 2 + 1,
                    0, -1, rng.randrange(1, 10 ** 12)])
    small = min(abs(v), 10 ** 15)
    return rng.choice([
        ["int", enc(v)], ["int", enc(v)], ["bool", rng.randrange(2)], ["intsub", enc(v)],
        ["float", bits(small + rng.choice([0.0, 0.5, 0.25]))], ["float", rand_float_bits(rng)],
        ["frac", rng.choice([0, 0]), ["int", enc(rng.choice([2 * v + 1, 3 * v + 1]))], ["int", rng.choice([2, 3])]],
        ["bound", enc(v), rng.choice(["", "", "lt", "ge", "sub", "le", "gt"])],
        ["cnt", *rand_cnt(rng, min(abs(v), 10 ** 15))], ["cnt", *rand_cnt(rng, rng.randrange(1, 9))],
        ["float", bits(float("nan"))], ["none"], ["str", "7"], ["opaque"]])


def rand_int_slot(rng):
    r = rng.random()
    if r < 0.15:
        return ["float", rand_float_bits(rng)]
    if r < 0.25:
        return ["intsub", enc(edge_int(rng))]
    if r < 0.3:
        return ["bool", rng.randrange(2)]
    return ["int", enc(edge_int(rng))]


def o_build(c):
    objs, ins, vals = [], [], {}
    for key in ORDER:
        if key in c["specs"]:
            vals[key] = make_val(c["specs"][key], objs, ins)
    return objs, ins, vals


def o_gen(rng, fn):
    c = {"mod": "fractions", "fn": fn, "cdec": C_DEC}
    specs = {}
    if fn in ("o_from_number", "o_from_float", "o_from_decimal"):
        c["cls"] = rng.choice([0, 0, 1, 2, 3])
        specs["x"] = rand_operand(rng)
    elif fn == "o_new":
        c["cls"] = rng.choice([0, 0, 0, 1, 1, 2, 3])
        r = rng.random()
        if r < 0.55:
            specs["x"] = rand_new_operand(rng)
        elif r < 0.97:
            specs["x"], specs["y"] = rand_new_pair(rng)
    elif fn == "o_eq":
        specs["self"] = rand_self(rng)
        specs["x"] = rand_operand(rng)
        if rng.random() < 0.3:
            # slots that are not ints, on either side
            n, d = rng.choice([0, 1, -3, 8]), rng.choice([1, 1, 2])
            sl = lambda v: rng.choice([["cnt", *rand_cnt(rng, v)], ["cnt", *rand_cnt(rng, v)], ["float", bits(float(v))], ["int", v]])
            near = lambda v: v if rng.random() < 0.8 else v + 1
            specs["self"] = ["frac", rng.choice([0, 1]), sl(n), sl(d)]
            specs["x"] = rng.choice([["frac", rng.choice([0, 1]), sl(near(n)), sl(near(d))], ["int", near(n)], ["bool", 1],
                                     ["float", bits(near(n) / d)], ["float", bits(near(n) / d)], ["float", rand_float_bits(rng)],
                                     ["floatsub", bits(n / d)], ["complex", bits(n / d), 0],
                                     ["rat", {"cnt": rand_cnt(rng, near(n))}, near(d)]])
        elif rng.random() < 0.4:
            # an operand that is often equal, from a value that both can hold
            n, d = rng.randrange(-20, 21), rng.choice([1, 1, 2, 4])
            f = Fraction(n, d)
            n, d, v = f.numerator, f.denominator, f.numerator / f.denominator
            specs["self"] = ["frac", rng.choice([0, 1, 4]), ["int", n], ["int", d]]
            specs["x"] = rng.choice([["float", bits(v)], ["complex", bits(v), 0], ["int", n], ["floatsub", bits(v)],
                                     ["rat", n, d], ["rat", {"fl": bits(float(n))}, d], ["complexsub", bits(v), 0],
                                     ["complexobj", 0, {"fl": bits(v)}, 0, 0], ["frac", 1, ["int", n], ["int", d]]])
    elif fn == "o_pow":
        big = rng.random() < 0.08
        specs["self"] = ["frac", rng.choice([0, 1]),
                         ["int", enc(rng.choice([0, 0, rng.randrange(-30, 31), 10 ** 400 if big else 1]))],
                         ["int", enc(rng.choice([1, 2, 3, rng.randrange(1, 40), 10 ** 1000 if big else 1]))]]
        specs["x"] = rand_pow_operand(rng)
        if rng.random() < 0.4:
            sl = lambda v: rng.choice([["cnt", *rand_cnt(rng, v)], ["cnt", *rand_cnt(rng, v)], ["float", bits(float(v))], ["int", v]])
            specs["self"] = ["frac", 0, sl(rng.randrange(-4, 5)), sl(rng.randrange(1, 5))]
            if rng.random() < 0.3:
                # both slots raise in the same operator, so the message tells which ran first
                m = rng.choice(["pow", "neg", "int", "obj"])
                specs["self"][2:] = [["cnt", rng.randrange(-4, 5), m], ["cnt", rng.randrange(5, 9), m]]
        if rng.random() < 0.05:
            specs["modulo"] = ["int", 3]
    elif fn == "o_fb":
        specs["self"] = rand_self(rng)
        specs["x"] = rand_operand(rng)
        c["rev"] = rng.random() < 0.5
        c["hc"] = rng.choice([None, True, False])
        if rng.random() < 0.3:
            c["real"], c["hc"] = rng.choice(list(REAL_OPS)), None
    elif fn == "o_limit":
        s = rand_self(rng)
        s[0:2] = ["frac", rng.choice([0, 0, 1])]
        specs["self"] = s
        if rng.random() < 0.95:
            specs["x"] = rand_bound(rng, dec(s[3][1]))
    elif fn == "o_int":
        specs["self"] = ["frac", rng.choice([0, 1]), rand_int_slot(rng), rand_int_slot(rng)]
        c["custom"] = rng.random() < 0.4
    elif fn in ("o_hash", "o_format"):
        specs["self"] = rand_self(rng)
        if fn == "o_format":
            c["spec"] = rand_spec(rng)
            if rng.random() < 0.03:
                k = rng.choice([4300, 4301])
                c["spec"] = rng.choice(["0" * k + "1f", "." + "0" * k + "f", "." + "0" * (k - 1) + "3g", "1" * 4301])
            if rng.random() < 0.1:
                f = Fraction(rng.choice([0, 0, 1, -7, 12345678]), rng.choice([1, 3, 1000]))
                specs["self"] = ["frac", rng.choice([0, 1]), ["int", f.numerator], ["int", f.denominator]]
                c["spec"] = huge_spec(rng, f)
                c["warm"] = rng.random() < 0.5
            elif rng.random() < 0.05:
                c["spec"] = rng.choice(["é<5", "'", "<<<", "\\n", "=05f", "*>010.2e"])
    elif fn == "o_fci":
        c["cls"] = rng.choice([0, 1, 2, 3])
        specs["n"] = rand_slot(rng, True) if rng.random() < 0.5 else rand_operand(rng)
        specs["d"] = rand_slot(rng, False)
    elif fn in ("o_cmp", "o_rpow"):
        specs["self"] = rand_self(rng)
        if fn == "o_rpow":
            # keep `x ** numerator` cheap
            specs["self"][2] = ["int", rng.randrange(-6, 7)]
        specs["x"] = rand_operand(rng)
        if fn == "o_cmp":
            c["op"] = rng.choice(list(OPS))
        elif rng.random() < 0.1:
            specs["modulo"] = ["int", 3]
    else:
        specs["self"] = rand_self(rng, allow_obj=fn != "o_deepcopy")
    c["specs"] = specs
    objs, ins, vals = o_build(c)
    ev = lambda v: encv(v, objs, ins)

    def inenc(v):
        if issubclass(type(v), Fraction):
            return {"newfrac": [CLASSES.index(type(v)), ev(v._numerator), ev(v._denominator)]}
        return ev(v)

    c["inputs"] = [[k, inenc(vals[k])] for k in ORDER if k in vals]
    c["objs"] = [describe_obj(o, objs, ins) for o in objs]
    calls, binops = [], []
    x, s = vals.get("x"), vals.get("self")
    if fn == "o_from_float":
        calls.append([[c["cls"], [ev(x)]], ask(lambda: CLASSES[c["cls"]](x), ev)])
    if fn in ("o_copy", "o_deepcopy") and type(s) is not Fraction:
        calls.append([[CLASSES.index(type(s)), [ev(s._numerator), ev(s._denominator)]],
                      ask(lambda: type(s)(s._numerator, s._denominator), ev)])
    if fn == "o_cmp":
        op = getattr(operator, c["op"])
        binops.append([[c["op"], ev(0.0), ev(x)], ask(lambda: op(0.0, x), ev)])
    if fn == "o_rpow":
        binops.append([["pow", ev(x), ev(s._numerator)], ask(lambda: x ** s._numerator, ev)])
        try:
            fb = float(s)
        except Exception:
            fb = None
        if fb is not None:
            binops.append([["pow", ev(x), ev(fb)], ask(lambda: x ** fb, ev)])
            try:
                fa = float(Fraction(x.numerator, x.denominator))
                binops.append([["pow", ev(fa), ev(fb)], ask(lambda: fa ** fb, ev)])
            except Exception:
                pass
    y = vals.get("y")
    if fn == "o_new" and y is not None:
        binops += table(objs, ins, lambda t: t.new2(x, y))
    if fn == "o_eq":
        binops += table(objs, ins, lambda t: t.eq(s, x))
    if fn == "o_pow" and "modulo" not in vals:
        binops += table(objs, ins, lambda t: t.pow(s, x))
    if fn == "o_int":
        binops += table(objs, ins, lambda t: t.int(s, not c["custom"]))
    if fn == "o_limit" and "x" in vals:
        binops += table(objs, ins, lambda t: t.limit(s, x))
    if fn == "o_fb" and c.get("real"):
        o = getattr(operator, c["real"])

        def fallback(t):
            fs = s._numerator / s._denominator
            if not c["rev"]:
                t.rec("fb", o, fs, x)
            elif isinstance(x, numbers.Real):
                t.rec("fb", o, float(x), fs)
            else:
                t.rec("fb", o, complex(x), fs)
        binops += table(objs, ins, fallback)
    c["calls"], c["binops"] = calls, binops
    if "x" in vals:
        c["reprs"] = [[ev(x), ask(lambda: repr(x))]]
    if fn == "o_format":
        c["reprs"] = [[{"str": t}, {"ok": repr(t)}] for t in (c["spec"], type(s).__name__)]
    return c


def o_run(c):
    objs, ins, vals = o_build(c)
    fn = c["fn"]
    ev = lambda v: encv(v, objs, ins)
    s, x = vals.get("self"), vals.get("x")

    def go():
        if fn == "o_from_number":
            return ev(CLASSES[c["cls"]].from_number(x))
        if fn == "o_from_float":
            return ev(CLASSES[c["cls"]].from_float(x))
        if fn == "o_from_decimal":
            return ev(CLASSES[c["cls"]].from_decimal(x))
        if fn == "o_fci":
            return ev(CLASSES[c["cls"]]._from_coprime_ints(vals["n"], vals["d"]))
        if fn == "o_repr":
            return Fraction.__repr__(s)
        if fn == "o_bool":
            return ev(Fraction.__bool__(s))
        if fn == "o_reduce":
            return ev(Fraction.__reduce__(s))
        if fn == "o_copy":
            return ev(Fraction.__copy__(s))
        if fn == "o_deepcopy":
            return ev(Fraction.__deepcopy__(s, {}))
        if fn == "o_pos":
            return ev(Fraction.__pos__(s))
        if fn == "o_neg":
            return ev(Fraction.__neg__(s))
        if fn == "o_abs":
            return ev(Fraction.__abs__(s))
        if fn == "o_cmp":
            return ev(getattr(Fraction, OPS[c["op"]])(s, x))
        if fn == "o_new":
            return ev(CLASSES[c["cls"]](*(vals[k] for k in ("x", "y") if k in vals)))
        if fn == "o_ratio":
            return ev(Fraction.as_integer_ratio(s))
        if fn == "o_hash":
            return ev(Fraction.__hash__(s))
        if fn == "o_int":
            return ev(Fraction.__int__(s, lambda v: ("idx", v)) if c["custom"] else Fraction.__int__(s))
        if fn == "o_limit":
            return ev(Fraction.limit_denominator(s, *([x] if "x" in vals else [])))
        if fn == "o_eq":
            return ev(Fraction.__eq__(s, x))
        if fn == "o_pow":
            return ev(Fraction.__pow__(s, x, *([vals["modulo"]] if "modulo" in vals else [])))
        if fn == "o_format" and "warm" in c:
            return with_fresh_format(c["warm"], lambda: Fraction.__format__(s, c["spec"]))
        if fn == "o_format":
            return Fraction.__format__(s, c["spec"])
        if fn == "o_fb":
            m = fb_method(c)
            return [m.__name__, m.__doc__, ev(m(s, x))]
        if fn == "o_rpow":
            if "modulo" in vals:
                return ev(Fraction.__rpow__(s, x, vals["modulo"]))
            return ev(Fraction.__rpow__(s, x))
        raise AssertionError(fn)

    return ask(go)


def gen_case(rng):
    if rng.random() < 0.5:
        return o_gen(rng, rng.choice(O_FNS))
    fn = rng.choice(FNS_UNARY + FNS_BINARY + FNS_OTHER)
    c = {"mod": "fractions", "fn": fn}
    if fn == "ctor1":
        sp = rand_ctor_obj(rng)
        c.update(obj=sp, arg=describe(make_obj(sp)))
    elif fn == "rte":
        c.update(n=enc(edge_int(rng)), d=enc(abs(edge_int(rng)) or 1), e=rng.randrange(-30, 31), z=rng.random() < 0.5)
        if rng.random() < 0.3:
            # ties
            k = rng.randrange(0, 5)
            c.update(n=(2 * rng.randrange(-20, 21) + 1) * 10 ** k, d=2, e=k)
    elif fn == "rtf":
        n, d, f = edge_int(rng, rng.random() < 0.1), abs(edge_int(rng, rng.random() < 0.1)) or 1, rng.randrange(1, 25)
        r = rng.random()
        if r < 0.3:
            k, u = rng.randrange(0, 12), rng.randrange(1, 9)
            n, d = rng.choice([(10 ** k * u, u), (u, 10 ** k * u), (10 ** k * u - 1, u), (-(10 ** k) * u + 1, 10 ** 5)])
            n = n or 1
        elif r < 0.5:
            n, d, f = rng.randrange(-10 ** 6, 10 ** 6), 2 * 10 ** rng.randrange(0, 5), rng.randrange(1, 7)
        elif r < 0.55:
            f = rng.choice([4299, 4300, 4301])
            n, d = rng.choice([(1, 1), (1, 10), (10, 1), (2, 3), (0, 1), (1, 3)])
        c.update(n=enc(n), d=enc(d), f=f)
    elif fn == "ctor":
        n, d = edge_int(rng, rng.random() < 0.1), edge_int(rng, rng.random() < 0.1)
        if rng.random() < 0.1:
            d = 0
        c.update(n=enc(n), d=enc(d))
    elif fn == "parse":
        c.update(s=rand_numstr(rng))
    elif fn in ("decimal", "dechash"):
        c.update(neg=rng.random() < 0.5, coeff=abs(edge_int(rng)), exp=rng.randrange(-60, 60))
    elif fn in FNS_UNARY:
        a = edge_frac(rng, huge=fn in ("str", "format", "hash", "limit"))
        c.update(a=[enc(v) for v in a])
        if fn == "format":
            c.update(spec=rand_spec(rng))
            if rng.random() < 0.08:
                a = [rng.choice([0, 0, 1, -7, 10 ** 30, 12345678]), rng.choice([1, 3, 1000, 7 ** 9])]
                c.update(a=a, spec=huge_spec(rng, Fraction(*a)), warm=rng.random() < 0.5)
        elif fn == "round_nd":
            c.update(nd=rng.randrange(-8, 9))
        elif fn == "limit":
            c.update(m=enc(rng.choice([1, 2, 3, 10, 100, 10 ** 6, rng.randrange(1, 1000), abs(a[1]),
                                       abs(a[1]) - 1, abs(a[1]) + 1, 0, -1, rng.randrange(1, 10 ** 20)])))
        elif fn == "pow":
            a = [rng.randrange(-30, 31), rng.randrange(1, 30)]
            c.update(a=a, e=rng.randrange(-12, 13))
    else:
        a, b = edge_frac(rng), edge_frac(rng)
        if rng.random() < 0.3:
            a[1] = 1
            c.update(aint=True)
        if rng.random() < 0.3 and not c.get("aint"):
            b[1] = 1
            c.update(bint=True)
        if rng.random() < 0.1:
            b[0] = 0
        c.update(a=[enc(v) for v in a], b=[enc(v) for v in b])
    return c


def enc_frac(x):
    return [enc(x.numerator), enc(x.denominator)]


def run_python(c):
    fn = c["fn"]
    if fn.startswith("o_"):
        return o_run(c)
    try:
        if fn == "ctor":
            v = enc_frac(Fraction(dec(c["n"]), dec(c["d"])))
        elif fn == "rte":
            sg, q = fractions._round_to_exponent(dec(c["n"]), dec(c["d"]), c["e"], c["z"])
            v = [sg, enc(q)]
        elif fn == "rtf":
            sg, q, e = fractions._round_to_figures(dec(c["n"]), dec(c["d"]), c["f"])
            v = [sg, enc(q), enc(e)]
        elif fn == "ctor1":
            v = enc_frac(Fraction(make_obj(c["obj"])))
        elif fn == "parse":
            v = enc_frac(Fraction(c["s"]))
        elif fn in ("decimal", "dechash"):
            digits = tuple(int(ch) for ch in str(c["coeff"]))
            d = Decimal((1 if c["neg"] else 0, digits, c["exp"]))
            v = enc_frac(Fraction(d)) if fn == "decimal" else hash(d)
        else:
            a = Fraction(dec(c["a"][0]), dec(c["a"][1]))
            if c.get("aint"):
                a = int(a)
            if fn == "str":
                v = str(a)
            elif fn == "format":
                v = with_fresh_format(c["warm"], lambda: format(a, c["spec"])) if "warm" in c else format(a, c["spec"])
            elif fn == "floor":
                v = enc(a.__floor__())
            elif fn == "ceil":
                v = enc(a.__ceil__())
            elif fn == "trunc":
                v = enc(a.__trunc__())
            elif fn == "int":
                v = enc(int(a))
            elif fn == "round":
                v = enc(round(a))
            elif fn == "round_nd":
                v = enc_frac(round(a, c["nd"]))
            elif fn == "hash":
                v = enc(hash(a))
            elif fn == "limit":
                v = enc_frac(a.limit_denominator(dec(c["m"])))
            elif fn == "is_integer":
                v = a.is_integer()
            elif fn == "ratio":
                v = [enc(t) for t in a.as_integer_ratio()]
            elif fn == "pow":
                v = enc_frac(a ** c["e"])
            elif fn == "neg":
                v = enc_frac(-a)
            elif fn == "abs":
                v = enc_frac(abs(a))
            else:
                b = Fraction(dec(c["b"][0]), dec(c["b"][1]))
                if c.get("bint"):
                    b = int(b)
                if fn == "add":
                    v = enc_frac(a + b)
                elif fn == "sub":
                    v = enc_frac(a - b)
                elif fn == "mul":
                    v = enc_frac(a * b)
                elif fn == "truediv":
                    v = enc_frac(a / b)
                elif fn == "floordiv":
                    v = enc(a // b)
                elif fn == "mod":
                    v = enc_frac(a % b)
                elif fn == "divmod":
                    q, r = divmod(a, b)
                    v = [enc(q), enc_frac(r)]
                elif fn == "eq":
                    v = a == b
                elif fn == "lt":
                    v = a < b
                elif fn == "le":
                    v = a <= b
                elif fn == "gt":
                    v = a > b
                elif fn == "ge":
                    v = a >= b
        return {"ok": v}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


if __name__ == "__main__":
    common.main(gen_case, run_python)
