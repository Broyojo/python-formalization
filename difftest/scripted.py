"""Scripted objects for the difftests of bodies that take any object.

Every operation on an `Ext` writes a line to a log and takes its outcome from a tape: a value, `StopIteration` with any value,
an exception of a built-in class, or a private one. An empty tape gives None. The result of a case is the outcome, exceptions
included, and the log, as in lean/PyLean/JsonMod/AnyTape.lean, which also says what the operations on the built-in types give."""

import re
import sys
import warnings

warnings.simplefilter("ignore", DeprecationWarning)  # an `__index__` that returns a bool
EXC = {c.__name__: c for c in (ValueError, TypeError, IndexError, KeyError, AttributeError, OSError, RecursionError, UnicodeError,
                               RuntimeError, OverflowError, EOFError)}
CLASSES = {"str": str, "bytes": bytes, "int": int, "RegexFlag": re.RegexFlag}


class Boom(BaseException):
    def __init__(self, n):
        self.n = n


class VBoom(ValueError):
    def __init__(self, n):
        self.n = n


class State:
    def __init__(self, tape):
        self.tape, self.log = list(tape), []


ST = None


def step(op, *args):
    ST.log.append([{"g": op}] + [enc(a) for a in args])
    act = ST.tape.pop(0) if ST.tape else {"ret": None}
    if "ret" in act:
        return dec(act["ret"])
    if "stop" in act:
        raise StopIteration(dec(act["stop"]))
    if "exc" in act:
        raise EXC[act["exc"][0]](act["exc"][1])
    raise (Boom if act["err"] < 50 else VBoom)(act["err"])


class Base:
    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattribute__(self, k):
        return step("get", self, G(k))

    def __setattr__(self, k, v):
        step("set", self, G(k), v)

    def __eq__(self, o):
        return step("eq", self, o)

    def __add__(self, o):
        return step("add", self, o)

    def __sub__(self, o):
        return step("sub", self, o)

    def __getitem__(self, k):
        if type(k) is slice:
            return step("slice", self, k.start, k.stop)
        return step("item", self, k)

    def __contains__(self, o):
        return step("contains", self, o)

    def __iter__(self):
        return step("iter", self)

    def __next__(self):
        return step("next", self)

    def __str__(self):
        return step("str", self)

    def __bool__(self):
        return step("bool", self)


class Ext3(Base):
    pass


class Ext2(Base):
    def __call__(self, *args):
        return step("call", self, *args)


class Ext(Ext2):
    def __index__(self):
        return step("index", self)

    def __int__(self):
        return step("int", self)


class G:
    """A name."""

    def __init__(self, name):
        self.name = name

    def __call__(self, *args):
        return step("call", self, *args)


for _c in (Ext, Ext2, Ext3, G):
    _c.__module__ = "builtins"  # messages name the class without its module


def ext(n):
    return (Ext if n < 100 else Ext2 if n < 200 else Ext3)(n)


NAMES = []  # pairs of an object and its name


def cps(s):
    return [ord(c) for c in s]


def enc(v):
    t = type(v)
    for o, name in NAMES:
        if v is o:
            return {"g": name}
    if v is None or t is bool:
        return v
    if t is int:
        return {"i": big(str, v)}
    if t is str:
        return {"s": cps(v)}
    if t is bytes:
        return {"b": list(v)}
    if t is re.RegexFlag:
        return {"f": v.value}
    if t in (Ext, Ext2, Ext3):
        return {"e": object.__getattribute__(v, "n")}
    if t is G:
        return {"g": v.name}
    if t is tuple:
        return {"t": [enc(x) for x in v]}
    if t is list:
        return {"l": [enc(x) for x in v]}
    if t.__name__ == "builtin_function_or_method" and type(v.__self__) in (str, bytes, list):
        return {"m": [enc(v.__self__), v.__name__]}
    if t.__name__ in ("tuple_iterator", "list_iterator", "str_iterator", "str_ascii_iterator", "bytes_iterator"):
        return {"it": True}
    if t.__name__ == "function" and v.__name__ in CLOSURES:
        return {"g": v.__name__}
    return {"?": t.__name__}


CLOSURES = {"_scan_once"}


def dec(j):
    if j is None or type(j) is bool:
        return j
    (k, v), = j.items()
    if k == "i":
        return big(int, v)
    if k == "s":
        return "".join(map(chr, v))
    if k == "b":
        return bytes(v)
    if k == "f":
        return re.RegexFlag(v)
    if k == "e":
        return ext(v)
    if k == "g":
        return CLASSES.get(v) or G(v)
    return (tuple if k == "t" else list)(dec(x) for x in v)


def big(f, x):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return f(x)
    finally:
        sys.set_int_max_str_digits(old)


def exn(e):
    if isinstance(e, (Boom, VBoom)):
        return {"err": {"e": e.n}}
    if type(e) is StopIteration:
        return {"stop": enc(e.value)}
    return {"exc": type(e).__name__, "msg": str(e)}


def run(c, thunk, encode=enc):
    global ST
    ST = State(c["tape"])
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(c["lim"])
    try:
        try:
            out = {"ret": encode(thunk())}
        except SystemExit as e:
            out = {"exit": exn(e.code)}
        except (Exception, Boom) as e:
            out = exn(e)
        return {"ok": [out, ST.log]}
    finally:
        sys.set_int_max_str_digits(old)


# --- generation ---

HUGE = [2 ** 63 - 2, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 10 ** 20]


def I(n):
    return {"i": big(str, n)}


def T(s):
    return {"s": cps(s)}


def g_val(rng):
    r = rng.random()
    if r < 0.5:
        return {"e": rng.choice([1, 2, 3, 4, 5, 6, 7, 100, 101, 200])}
    return rng.choice([None, True, False, I(rng.randint(-3, 9)), T(rng.choice(["", "a", "xyz"])), I(rng.choice(HUGE)),
                       {"t": []}, {"t": [I(1), T("b")]}, {"l": [None]}, {"b": [97]}])


def g_raise(rng):
    return rng.choice([{"stop": None}, {"stop": g_val(rng)}, {"exc": [rng.choice(sorted(set(EXC) - {"KeyError"})), "boom"]},
                       {"exc": ["IndexError", "ix"]}, {"exc": ["AttributeError", "at"]}, {"err": rng.randint(1, 9)},
                       {"err": rng.randint(50, 59)}])


def g_act(rng, p=0.9):
    return {"ret": g_val(rng)} if rng.random() < p else g_raise(rng)
