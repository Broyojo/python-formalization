"""C functions with a small body vs. CoreLibs/Easy/CObj.lean, each through the attribute, method or exported function that reaches it.

A case gives the fields that the function reads and the call that reaches it. The Decimal rows need the C module _decimal (put it on PYTHONPATH);
without it they are left out, and the last line says so. Not reachable from Python and so not here: get_sre_module_state, get_interned_dict,
_PyPegen_dummy_name, _PyPegen_seq_first_item, warnings_get_state.
"""

import array
import collections
import copy
import ctypes
import datetime
import functools
import gc
import io
import operator
import pickle
import pickletools
import re
import struct
import sys
import types
import warnings

import _io
import _operator
import _sre

from common import main

try:
    import _decimal
except ImportError:
    _decimal = None

spec = sys.modules.pop("operator")
sys.modules["_operator"] = None
import operator as pyop  # the Python bodies
sys.modules["_operator"] = _operator
sys.modules["operator"] = spec

API = ctypes.pythonapi
RUN = {}
NO_ITEMS, NO_TEXT = (), ""
CASES = {}


def case(name):
    def deco(f):
        RUN[name] = f
        return f
    return deco


def field(o, k):
    """The pointer-sized field k of an object."""
    return ctypes.c_ssize_t.from_address(id(o) + 8 * k).value


# each maker gives: fields {"i": .., "p": .., "t": ..} as lists of [address, name, value], args, and a thunk with the outcome in the form of the model
def I(name, v, thunk, a=1):
    return dict(i=[[a, name, v]]), [], thunk


def cint(f):
    return lambda: ["c", f()]


def pint(f):
    def g():
        v = f()
        assert type(v) is int
        return ["int", v]
    return g


def pstr(f):
    def g():
        v = f()
        assert type(v) is str
        return ["str", v]
    return g


def static(f):
    return lambda: ["static", repr(f())]


def same(x, f):
    return {}, [], lambda: ["ptr", 1 if f(x) is x else 0]


def size(rng):
    return rng.choice([0, 1, 2, 3, 7, 8, 63, 64, 65, 200, rng.randrange(1500)])


@case("collectionsmodule_deque_len")
def _(rng):
    n = size(rng)
    d = collections.deque(range(n), rng.choice([None, 10**6]))
    d.rotate(rng.randrange(5))
    return I("ob_size", n, cint(lambda: len(d)))


@case("collectionsmodule_dequeiter_len")
def _(rng):
    n = size(rng)
    it = rng.choice([iter, reversed])(collections.deque(range(n)))
    k = rng.randrange(n + 1)
    for _ in range(k):
        next(it)
    return I("counter", n - k, pint(it.__length_hint__))


def stamp(rng):
    return [rng.choice([1, 12, rng.randint(1, 12)]), rng.choice([1, 28, rng.randint(1, 28)]), rng.choice([0, 23, rng.randrange(24)]), rng.choice([0, 59, rng.randrange(60)]), rng.choice([0, 59, rng.randrange(60)])]


def dated(name, kind, attr):
    @case("datetimemodule_" + name)
    def _(rng):
        y, (mo, d, h, mi, s), us, fold = rng.randint(1, 9999), stamp(rng), rng.randrange(10**6), rng.randrange(2)
        tail = [us >> 16, us >> 8 & 255, us & 255]
        tz = rng.choice([None, datetime.UTC])
        if kind == "date":
            o, data = datetime.date(y, mo, d), [y >> 8, y & 255, mo, d]
        elif kind == "time":
            o, data = datetime.time(h, mi, s, us, tz, fold=fold), [h, mi, s] + tail
        else:
            o, data = datetime.datetime(y, mo, d, h, mi, s, us, tz, fold=fold), [y >> 8, y & 255, mo, d, h, mi, s] + tail
        return dict(i=[[1, f"data[{k}]", b] for k, b in enumerate(data)] + [[1, "fold", fold]]), [], pint(lambda: getattr(o, attr))


for n, k, a in [("date_month", "date", "month"), ("date_day", "date", "day"), ("time_hour", "time", "hour"), ("time_minute", "time", "minute"), ("py_time_second", "time", "second"),
                ("time_fold", "time", "fold"), ("datetime_hour", "dt", "hour"), ("datetime_minute", "dt", "minute"), ("datetime_second", "dt", "second"), ("datetime_fold", "dt", "fold")]:
    dated(n, k, a)

if _decimal:
    def dec(rng):
        return _decimal.Decimal(rng.choice(["0", "-0", "NaN", "sNaN", "-Infinity", "1E+9", str(rng.randrange(-10**20, 10**20))]))

    @case("decimal_context_getcapitals")
    def _(rng):
        n = rng.randrange(2)
        c = _decimal.Context(capitals=n)
        return I("capitals", n, pint(lambda: c.capitals))

    for n, f in [("_decimal_Decimal_canonical_impl", lambda x: x.canonical()), ("_decimal_Decimal_conjugate_impl", lambda x: x.conjugate()), ("_decimal_Decimal___copy___impl", copy.copy),
                 ("_decimal_Decimal___deepcopy__", copy.deepcopy), ("dec_real", lambda x: x.real)]:
        case("decimal_" + n)(lambda rng, f=f: same(dec(rng), f))

    def ten(f):
        def g():
            v = f()
            assert type(v) is _decimal.Decimal
            t = v.as_tuple()
            return ["dec", t.sign, int("".join(map(str, t.digits))), t.exponent]
        return g
    for n, f in [("_dec_mpd_radix", lambda x: x.radix()), ("_decimal_Decimal_radix_impl", lambda x: x.radix()), ("_decimal_Context_radix_impl", lambda x: _decimal.Context().radix())]:
        case("decimal_" + n)(lambda rng, f=f: ({}, [], ten(functools.partial(f, dec(rng)))))

case("functoolsmodule_placeholder_repr")(lambda rng: ({}, [], pstr(lambda: repr(functools.Placeholder))))
case("functoolsmodule_keyobject_text_signature")(lambda rng: ({}, [], pstr(lambda: functools.cmp_to_key(rng.choice([len, int]))(3).__text_signature__)))
case("functoolsmodule_lru_cache_copy")(lambda rng: same(functools.lru_cache(rng.choice([None, 0, 3]))(lambda: 1), copy.copy))
case("functoolsmodule_lru_cache_deepcopy")(lambda rng: same(functools.lru_cache(rng.choice([None, 0, 3]))(lambda: 1), copy.deepcopy))
for n in ("seekable", "readable", "writable"):
    case(f"iobase__io__IOBase_{n}_impl")(lambda rng, n=n: ({}, [], static(lambda: getattr(_io._IOBase, n)(_io._IOBase()))))
for n in ("encoding", "errors"):
    case(f"textio__io__TextIOBase_{n}_get_impl")(lambda rng, n=n: ({}, [], static(lambda: getattr(_io._TextIOBase(), n))))


class Eq:
    def __eq__(self, other):
        return True
    __hash__ = None


def identity(name, f, two, first_is_self):
    @case(name)
    def _(rng):
        objs = [None, Eq(), Eq(), 2**80, 2**79 * 2, [], [], "a"]
        ad = [1000, 1, 2, 3, 4, 5, 6, 7]
        a = rng.randrange(8)
        b = a if rng.random() < 0.4 else rng.randrange(8)
        args = [ad[a]] + ([ad[b]] if two else [])
        out = dict(self=args.pop(0)) if first_is_self else {}
        return out, args, static(lambda: f(objs[a], objs[b]) if two else f(objs[a]))


identity("operator__operator_is__impl", _operator.is_, True, False)
identity("operator__operator_is_not_impl", _operator.is_not, True, False)
identity("operator__operator_is_none", _operator.is_none, False, False)
identity("operator__operator_is_not_none", _operator.is_not_none, False, False)
for n, two in [("is_", 1), ("is_not", 1), ("is_none", 0), ("is_not_none", 0)]:
    f = getattr(pyop, n)
    assert type(f) is types.FunctionType
    identity("py_" + n, f, two, True)
case("operator_text_signature")(lambda rng: ({}, [], pstr(lambda: rng.choice([_operator.itemgetter(1), _operator.attrgetter("a"), _operator.methodcaller("a")]).__text_signature__)))


@case("pickle_PyMemoTable_Size")
def _(rng):
    n = rng.randrange(1, 300)  # the list and the strs before the last one are in the memo when it is put there
    s = pickle.dumps([f"s{i}" for i in range(n)], 2)
    return I("mt_used", n, cint(lambda: [a for o, a, _ in pickletools.genops(s) if o.name in ("BINPUT", "LONG_BINPUT")][-1]))


case("sre__sre_getcodesize_impl")(lambda rng: ({}, [], cint(_sre.getcodesize)))
for w in ("Pattern", "Match"):
    for n, f in [("copy", copy.copy), ("deepcopy", copy.deepcopy)]:
        case(f"sre__sre_SRE_{w}___{n}___impl")(lambda rng, w=w, f=f: same(re.compile(rng.choice("abc")) if w == "Pattern" else re.match(".", rng.choice("abc")), f))
CODES = [("b", 1), ("B", 1), ("u", 4), ("w", 4), ("h", 2), ("H", 2), ("i", 4), ("I", 4), ("l", 8), ("L", 8), ("q", 8), ("Q", 8), ("f", 4), ("d", 8), ("e", 2), ("Zf", 8), ("Zd", 16)]


def arr(rng):
    c, k = rng.choice(CODES)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        n = rng.randrange(30)
        return array.array(c, bytes(k * n)), c, k, n


@case("arraymodule_array_length")
def _(rng):
    a, c, k, n = arr(rng)
    return I("ob_size", n, cint(lambda: len(a)))


@case("arraymodule_array_get_typecode")
def _(rng):
    a, c, k, n = arr(rng)
    return dict(p=[[1, "ob_descr", 2]], t=[[2, "typecode", c]]), [], pstr(lambda: a.typecode)


@case("arraymodule_array_get_itemsize")
def _(rng):
    a, c, k, n = arr(rng)
    return dict(p=[[1, "ob_descr", 2]], i=[[2, "itemsize", k]]), [], pint(lambda: a.itemsize)


def capi(name, res, *args):
    f = API[name]
    f.restype, f.argtypes = res, args
    return f


@case("bytearrayobject_PyByteArray_Size")
def _(rng):
    n = size(rng)
    b = bytearray(n + 3)
    del b[:3]
    return I("ob_size", n, cint(lambda: capi("PyByteArray_Size", ctypes.c_ssize_t, ctypes.py_object)(b)))


@case("bytesobject_PyBytesWriter_GetSize")
def _(rng):
    n = size(rng)

    def f():
        w = capi("PyBytesWriter_Create", ctypes.c_void_p, ctypes.c_ssize_t)(n)
        k = capi("PyBytesWriter_GetSize", ctypes.c_ssize_t, ctypes.c_void_p)(w)
        capi("PyBytesWriter_Discard", None, ctypes.c_void_p)(w)
        return k
    return I("size", n, cint(f))


def lengths(name, fld, make):
    @case(name)
    def _(rng):
        n = size(rng)
        x = make(n, rng)
        return I(fld, n, cint(lambda: len(x)))


lengths("bytesobject_bytes_length", "ob_size", lambda n, rng: bytes(n))
lengths("dictobject_dict_length", "ma_used", lambda n, rng: dict.fromkeys(range(n)))
lengths("dictobject_frozendict_length", "ma_used", lambda n, rng: frozendict.fromkeys(range(n)))
lengths("setobject_set_len", "used", lambda n, rng: rng.choice([set, frozenset])(range(n)))
lengths("tupleobject_tuple_length", "ob_size", lambda n, rng: tuple(range(n)))
lengths("unicodeobject_unicode_length", "length", lambda n, rng: rng.choice(["a", "\xe9", "\u20ac", "\U0001f600"]) * n)


@case("dictobject_set_keys")
def _(rng):  # clear() gives a dict the empty keys, by set_keys
    d = dict.fromkeys(range(size(rng) + 1))
    old = field(d, 4)
    empty = field({}, 4)
    ids = {old: 2, empty: 3}

    def f():
        d.clear()
        assert field(d, 2) == 0
        return "void", [ids[field(d, 4)], 4]
    return dict(p=[[1, "ma_keys", 2], [1, "ma_values", 4]]), [3], f


@case("dictobject_set_values")
def _(rng):  # a split dict that is resized gets the values NULL, by set_values
    class C:
        pass
    x, y = C(), C()
    for o in (x, y):
        o.a = 1
    d = y.__dict__
    split = field(d, 5) != 0

    def f():
        assert split
        d.clear()
        return "void", [field(d, 5) or None]
    return dict(p=[[1, "ma_values", 2]]), [0], f


@case("dictobject_load_keys_nentries")
def _(rng):  # the order of a dict that was changed: the field after dk_usable of the keys, as the C code reads it
    n = rng.randrange(1, 200)
    d = dict.fromkeys(range(n))
    k = rng.randrange(n)
    for i in range(k):
        del d[i]
    return dict(p=[[1, "ma_keys", 2]], i=[[2, "dk_nentries", n]]), [], cint(lambda: ctypes.c_ssize_t.from_address(field(d, 4) + 24).value)


@case("dictobject_unicode_get_hash")
def _(rng):  # the cached hash of a str: -1 before, and what hash() gives after
    s = "".join(rng.choice("abc\xe9\u20ac") for _ in range(rng.randrange(2, 9))) + str(rng.random())
    h = hash(str(s.encode(), "utf-8"))
    if rng.random() < 0.7:
        {s: 1}
        return I("hash", h, cint(lambda: capi("PyUnstable_Unicode_GET_CACHED_HASH", ctypes.c_ssize_t, ctypes.py_object)(s) if hasattr(API, "PyUnstable_Unicode_GET_CACHED_HASH") else field(s, 3)))
    return I("hash", -1, cint(lambda: field(s, 3)))


def excs(name, fld, attr):
    @case("exceptions_" + name)
    def _(rng):
        e = rng.choice([ValueError, OSError, KeyError, SystemExit])(*range(rng.randrange(3)))
        v = None
        if fld == "traceback":
            if rng.random() < 0.6:
                try:
                    raise e
                except BaseException:
                    v = e.__traceback__
        elif fld == "args":
            v = e.args
        elif rng.random() < 0.6:
            v = KeyError(1)
            setattr(e, attr, v)

        def f():
            try:
                r = capi(name, ctypes.py_object, ctypes.py_object)(e)
            except ValueError as x:
                assert "NULL" in str(x)
                return ["ptr", None]
            return ["ptr", 2 if r is v else 0]
        return dict(p=[[1, fld, None if v is None else 2]]), [], f


excs("PyException_GetTraceback", "traceback", "__traceback__")
excs("PyException_GetCause", "cause", "__cause__")
excs("PyException_GetContext", "context", "__context__")
excs("PyException_GetArgs", "args", "args")


@case("exceptions_PyExceptionClass_Name")
def _(rng):
    c, n = rng.choice([(ValueError, "ValueError"), (type("E", (KeyError,), {}), "E"), (ExceptionGroup, "ExceptionGroup"), (re.PatternError, "PatternError"), (struct.error, "error")])
    return dict(t=[[1, "tp_name", n]]), [], lambda: ["chars", capi("PyExceptionClass_Name", ctypes.c_char_p, ctypes.py_object)(c).decode()]


def bits(x):
    assert type(x) is float
    return struct.unpack("<q", struct.pack("<d", x))[0]


@case("floatobject_float___getnewargs___impl")
def _(rng):
    b = rng.choice([0, -2**63, bits(1.5), bits(float("inf")), rng.randrange(-2**63, 2**63)])
    x = struct.unpack("<d", struct.pack("<q", b))[0]

    def f():
        t = x.__getnewargs__()
        assert type(t) is tuple and len(t) == 1
        return ["tuple", ["float", bits(t[0])]]
    return dict(i=[[1, "ob_fval", b]]), [], f


case("floatobject_float_getimag")(lambda rng: ({}, [], lambda: ["float", bits(rng.choice([1.5, -0.0, float("nan"), float("-inf")]).imag)]))


def generator(rng):
    def g():
        yield 1

    async def c():
        yield 1
    return rng.choice([g, c])


for n in ("_PyGen_GetCode", "PyGen_GetCode"):
    @case("genobject_" + n)
    def _(rng, n=n):
        f = generator(rng)
        o = f()

        def run():
            if n == "PyGen_GetCode" and type(o) is types.GeneratorType:
                r = capi(n, ctypes.py_object, ctypes.py_object)(o)
            else:
                r = o.gi_code if type(o) is types.GeneratorType else o.ag_code
            return ["ptr", 2 if r is f.__code__ else 0]
        return dict(p=[[1, "gi_iframe.f_executable", 2]]), [], run
for n, fld, attr in [("gen_get_name", "gi_name", "__name__"), ("gen_get_qualname", "gi_qualname", "__qualname__")]:
    @case("genobject_" + n)
    def _(rng, fld=fld, attr=attr):
        o = generator(rng)()
        v = getattr(o, attr)
        if rng.random() < 0.6:
            v = "n" + str(rng.random())
            setattr(o, attr, v)
        return dict(p=[[1, fld, 2]]), [], lambda: ["ptr", 2 if getattr(o, attr) is v else 0]


def ints(rng):
    return rng.choice([0, 1, -1, 2**30, -2**64, rng.randrange(-10**30, 10**30)])


case("longobject_long_get0")(lambda rng: ({}, [], pint(lambda: ints(rng).imag)))
case("longobject_long_get1")(lambda rng: ({}, [], pint(lambda: ints(rng).denominator)))
case("longobject_int_is_integer_impl")(lambda rng: ({}, [], static(lambda: ints(rng).is_integer())))
case("sliceobject_ellipsis_repr")(lambda rng: ({}, [], pstr(lambda: repr(...))))
case("sliceobject_ellipsis_reduce")(lambda rng: ({}, [], pstr(lambda: (...).__reduce__())))
case("tupleobject_tuple_get_empty")(lambda rng: ({}, [], lambda: ["static", "tuple_empty" if rng.choice([lambda: tuple([]), lambda: (1, 2)[2:], lambda: (1,) * 0])() is NO_ITEMS else "other"]))
case("unicodeobject__PyUnicode_GetEmpty")(lambda rng: ({}, [], lambda: ["static", "str_empty" if rng.choice([lambda: "ab"[2:], lambda: "".join([]), lambda: "ab" * 0, lambda: str(b"", "utf-8")])() is NO_TEXT else "other"]))
case("unicodeobject_PyUnicode_GetDefaultEncoding")(lambda rng: ({}, [], lambda: ["chars", capi("PyUnicode_GetDefaultEncoding", ctypes.c_char_p)().decode()]))


@case("tupleobject_maybe_tracked")
def _(rng):
    x = rng.choice([1, "a", None, 1.5, b"", [], {}, set(), int, len, (1,), object(), Eq(), range(3), slice(1), iter([])])
    return dict(p=[[1, "ob_type", 2]], i=[[2, "tp_flags", type(x).__flags__]]), [], cint(lambda: int(gc.is_tracked(tuple([x]))))


@case("unicodeobject_unicode_isascii_impl")
def _(rng):
    s = "".join(rng.choice("ab\x7f\x80\xe9\u20ac" if rng.random() < 0.5 else "ab\x00\x7f") for _ in range(rng.randrange(6)))
    return I("state.ascii", int(all(ord(c) < 128 for c in s)), static(s.isascii))


@case("warnings_get_frame_filename")
def _(rng):  # the file name of a warning is the co_filename of the frame that is warned about
    name = f"dir/f{rng.randrange(10**6)}.py"
    code = compile("import warnings\nwarnings.warn('w')", name, "exec")

    def f():
        with warnings.catch_warnings(record=True) as l:
            warnings.simplefilter("always")
            exec(code, {"__name__": "m"})
        return ["ptr", 3 if l[0].filename == code.co_filename == name else 0]
    return dict(p=[[1, "f_frame.f_executable", 2], [2, "co_filename", 3]]), [], f


NAMES = []
SKIP = set("-+._")


def space(rng):
    """Decimal(ch + digits) strips ch only if is_space: the sign, digits, '.' and '_' are left out, as they are part of a number."""
    white = [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 0x85, 0xA0, 0x1680, *range(0x2000, 0x200B), 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]
    r = rng.random()
    c = rng.choice(white) + (rng.randrange(-2, 3) if r < 0.3 else 0) if r < 0.8 else rng.choice([rng.randrange(256), rng.randrange(65536), rng.randrange(0x110000)])
    ch = chr(c)
    if ch in SKIP or ch.isdecimal():
        return None
    s = ch + rng.choice(["1", "\u0661", "\U0001d7cf"])
    pos = 0
    if rng.random() < 0.5:
        s, pos = s[::-1], 1
    k = 1 if max(map(ord, s)) < 256 else 2 if max(map(ord, s)) < 65536 else 4
    CASES[len(CASES)] = lambda: _decimal_ok(s)
    return {"mod": "corelibs", "fn": "easy.space", "kind": k, "data": [b for x in s for b in ord(x).to_bytes(k, "little")], "pos": pos, "n": len(CASES) - 1}


def _decimal_ok(s):
    try:
        return int(_decimal.Decimal(s) == 1)
    except _decimal.InvalidOperation:
        return 0


def gen(rng):
    if not NAMES:
        NAMES.extend(list(RUN) + ["space"] * (6 if _decimal else 0))
        rng.shuffle(NAMES)
    n = NAMES.pop()
    if n == "space":
        return space(rng)
    fields, args, thunk = RUN[n](rng)
    k = len(CASES)
    CASES[k] = thunk
    return {"mod": "corelibs", "fn": "easy.c", "f": n, "self": fields.get("self", 1), "i": fields.get("i", []), "p": fields.get("p", []), "t": fields.get("t", []), "args": args, "n": k}


def run_python(c):
    r = CASES[c["n"]]()
    if c["fn"] == "easy.space":
        return {"ok": r}
    return {"ok": [r[0], r[1]] if isinstance(r, tuple) else [r, [v for _, _, v in c["p"]]]}


if __name__ == "__main__":
    if not _decimal:
        print("no C _decimal: its rows are left out")
    main(gen, run_python)
