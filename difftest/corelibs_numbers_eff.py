"""The mixins of Lib/numbers.py on scripted objects, for the misc area of corelibs_diff.py (`"k": "eff"`).

Objects are numbers `8 * v + tag`, as in lean/PyLean/CoreLibs/Misc/Numbers/EffTape.lean: a scripted object's class defines the
special methods in the bits of `v`; each call of one writes a line to a log and takes its outcome, an object or an
exception, from a tape."""

import math
import numbers
import struct
import warnings

BITS = ["__ne__", "__pos__", "__neg__", "__int__", "__index__", "__float__"]
NONE, NI, TRUE, FALSE, S12, SX = 6, 14, 22, 30, 38, 46
CONST = {NONE: None, NI: NotImplemented, TRUE: True, FALSE: False, S12: "12", SX: "x"}
ERR = {"ValueError": ValueError, "TypeError": TypeError, "OverflowError": OverflowError, "KeyError": KeyError,
       "ArithmeticError": ArithmeticError, "StopIteration": StopIteration}


class ISub(int):
    __module__ = "m"


class FSub(float):
    __module__ = "m"


ISub.__qualname__, FSub.__qualname__ = "ISub", "FSub"


def of_int(n):
    return 8 * n + 1 if n >= 0 else 8 * (-n - 1) + 2


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def of_float(x):
    return 8 * bits(x) + 4


INTS = [0, 1, -1, 2, 3, -7, 2**53 + 1, 2**63, -2**64, 10**30, 2**1023, 2**1024 - 2**970 - 1, 2**1024 - 2**970, 2**1024,
        -2**1100, 3**700]
FLOATS = [0.0, -0.0, 1.5, -2.5, math.inf, -math.inf, math.nan, 1e300, 5e-324]


class State:
    def __init__(self, case):
        self.tape = list(case["tape"])
        self.log = []
        self.objs = {}

    def ref(self, o):
        for r, p in self.objs.items():
            if p is o:
                return r
        for r, p in CONST.items():
            if p is o:
                return r
        if type(o) is int:
            return of_int(o)
        if type(o) is ISub:
            return 8 * int(o) + 3
        if type(o) is float:
            return "nan" if o != o else of_float(o)
        if type(o) is FSub:
            return 8 * bits(float(o)) + 5
        return "?" + type(o).__name__

    def obj(self, r):
        if r in CONST:
            return CONST[r]
        v, tag = divmod(r, 8)
        if r not in self.objs:
            if tag == 0:
                self.objs[r] = self.scripted(v)
            elif tag == 1:
                return v
            elif tag == 2:
                return -v - 1
            else:
                x = struct.unpack("<d", struct.pack("<Q", v))[0] if tag > 3 else v
                self.objs[r] = (ISub if tag == 3 else FSub if tag == 5 else float)(x)
        return self.objs[r]

    def pop(self):
        if not self.tape:
            return 1
        x = self.tape.pop(0)
        if isinstance(x, list):
            raise ERR[x[0]](x[1])
        return self.obj(x)

    def scripted(self, v):
        st, me = self, 8 * v

        def method(name):
            def f(self, *args):
                st.log.append(f"{name} {me} [{', '.join(str(st.ref(a)) for a in args)}]")
                return st.pop()
            return f

        def line(text):
            st.log.append(text)
            return st.pop()

        ns = {"__module__": "m", "__hash__": None, "__eq__": method("__eq__"),
              "__add__": lambda s, o: line(f"add {me} {st.ref(o)}"), "__radd__": lambda s, o: line(f"add {st.ref(o)} {me}"),
              "__bool__": lambda s: line(f"truth {me}") is not False,
              "numerator": property(lambda s: line(f"get {me} numerator")),
              "denominator": property(lambda s: line(f"get {me} denominator"))}
        for i, name in enumerate(BITS):
            if v >> i & 1:
                ns[name] = method(name)
        return type(f"N{v}", (), ns)()


def gen(rng):
    m = rng.choice(["Complex.__bool__", "Complex.__bool__", "bool", "bool", "Complex.__sub__", "Complex.__rsub__",
                    "Real.__complex__", "Real.__complex__", "Real.real", "Real.conjugate", "Integral.numerator",
                    "Rational.__float__", "Rational.__float__", "Rational.__float__", "Integral.__index__",
                    "Integral.__float__", "Integral.__float__"])

    def scripted():
        return 8 * (rng.choice([63, 62, 61, 59, 56, 48, 40, 32, 24, 16, 8, 0]) if rng.random() < 0.7 else rng.randrange(64))

    def integer():
        n = rng.choice(INTS)
        if rng.random() < 0.3 and n >= 0:
            return 8 * n + 3
        return of_int(n)

    def anything(ni):
        k = rng.random()
        if k < 0.3:
            return scripted()
        if k < 0.6:
            return integer()
        if "sub" in m:  # the model of `+` between built-in objects has the ints only
            return rng.choice([NONE, TRUE, FALSE])
        if k < 0.75:
            # which nan a float is does not show, so none where the object itself comes back
            x = rng.choice(FLOATS if "float" in m or "complex" in m else [x for x in FLOATS if x == x])
            return 8 * bits(x) + rng.choice([4, 4, 5])
        return rng.choice([NONE, TRUE, FALSE, S12, SX] + [NI] * ni)

    def outcome():
        if rng.random() < 0.15:
            return [rng.choice(list(ERR)[:-1]), rng.choice(["e1", "e2"])]
        if "float" in m or "complex" in m or "index" in m:
            return rng.choice([integer, integer, scripted, lambda: anything(1)])()
        return anything(3 if "bool" in m else 0)

    x = rng.choice([scripted, scripted, scripted, integer])()
    # `0` itself is no instance of a class of numbers.py; a scripted `self` of `-` and `+` may lack the method
    return {"fn": "misc.numbers", "k": "eff", "m": m, "x": x, "y": rng.choice([scripted, integer, lambda: anything(0)])(),
            "tape": [outcome() for _ in range(rng.randint(0, 6))], "werr": rng.random() < 0.3}


def result(st, thunk):
    try:
        return ["ok", thunk()]
    except Warning as e:
        return ["exc", "DeprecationWarning", str(e)]
    except AttributeError:
        return ["exc", "AttributeError", "~"]
    except Exception as e:
        t = str(e.args[0]) if isinstance(e, KeyError) else str(e)
        if t.startswith(("unsupported operand type(s) for +", "can only concatenate")):
            t = "~+"
        return ["exc", type(e).__name__, t]


def run(case):
    st = State(case)
    x, y = st.obj(case["x"]), st.obj(case["y"])
    m = case["m"]

    def enc_f(v):
        assert type(v) is float
        return "nan" if v != v else bits(v)

    def call():
        if m == "bool":
            if type(x).__module__ != "m" or type(x) is ISub:
                # a built-in int has its own __bool__: go through a class with the mixin only
                return bool_of(st, x)
            scripted = type(x).__bool__

            def first(self):
                # a truth test of `self` inside the mixin is scripted again
                type(self).__bool__ = scripted
                return numbers.Complex.__bool__(self)
            first.__name__ = "__bool__"
            type(x).__bool__ = first
            return bool(x)
        cls, name = m.split(".")
        f = getattr(numbers, cls).__dict__[name]
        f = f.fget if isinstance(f, property) else f
        v = f(x, y) if name in ("__sub__", "__rsub__") else f(x)
        if name == "__float__":
            return enc_f(v)
        if name == "__complex__":
            assert type(v) is complex
            return [enc_f(v.real), enc_f(v.imag)]
        if name == "__index__":
            assert type(v) is int
            return v
        r = st.ref(v)
        return bits(v) if type(v) is float and v == v else r

    def show(message, category, filename, lineno, file=None, line=None):
        st.log.append("warn " + str(message))

    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["werr"] else "always")
        warnings.showwarning = show
        r = result(st, call)
    return {"ok": [r, st.log]}


def bool_of(st, x):
    v = numbers.Complex.__bool__(x)
    assert type(v) is bool
    return v
