"""Differential test of Lib/xmlrpc/client.py.

    python3 difftest/textlibs_xmlrpc.py --cases 20000 --seed 1

As in textlibs_os.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of the module. No connection is opened."""

import builtins
import collections
import importlib.util
import sys
import types
import xmlrpc.client

import common
import textlibs_os as Q0
import textlibs_pdbout as P
from textlibs_os import Q, truth
from textlibs_pdbout import Patch

SPEC = importlib.util.spec_from_file_location("client_again", xmlrpc.client.__file__)
C = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(C)
me = object()
SEEN = collections.Counter()
os_val = Q0.val
SELVES = (C.ProtocolError, C.Fault, C.DateTime, C.Binary)


def val(x):
    if type(x) is Box:
        return val(x.held)
    if type(x) is Thing:
        return {"o": x.n}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if type(x) is New:
        return [{"m": x.cls}, val(x.held)]
    if isinstance(x, SELVES):
        return {"m": "self"}
    if isinstance(x, bytearray):
        return [{"m": "bytearray"}, x.decode("latin-1")]
    if isinstance(x, tuple) and type(x) is not Q0.Tup:
        return os_val(Q0.Tup(x))
    return os_val(x)


P.val = Q0.val = val


class New:
    """An object that _datetime or _binary has made, by what it holds"""

    def __init__(self, x):
        assert len(vars(x)) == 1
        self.cls, self.held = type(x).__name__, *vars(x).values()


WORDS = ["", "a", "&", "<", ">", "&amp;", "a<b>&c", "&&lt;", "é", " 2024-01-02T03:04:05\n", "20240102T03:04:05", "20240102T03:04:06", "\x1f x\u2003", "\ud800", "-", "2024-01-02", "'\""]


class Thing(Q):
    """An object whose attributes and methods are calls"""

    def replace(self, *a, **k):
        return self.w.call("replace", (self, *a), k, word)

    def isoformat(self, **k):
        return self.w.call("isoformat", (self,), k, word)

    def timetuple(self):
        return self.w.call("timetuple", (self,), {}, thing)

    def write(self, v):
        return self.w.call("write", (self, v))

    def decode(self, *a):
        return self.w.call("decode", (self, *a), {}, word)

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: w.rng.choice(WORDS))

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: w.rng.choice(WORDS))

    def __int__(self):
        return self.w.call("%d", (self,), {}, lambda w: number(w), [ValueError])

    def __getitem__(self, i):
        assert i == slice(None, 6)
        return self.w.call("[:6]", (self,), {}, six)

    def compare(self, sign, o):
        """The log has the comparison as it stands in the source: Python asks the right side, by the mirrored sign, when the left one is a plain value."""
        if sign == "==" and self.w.exact and type(self) is Box and not isinstance(o, P.Obj):
            return self.held == o
        if self.w.left is not me and self.w.left is not self:
            return self.w.call({"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "=="}[sign], (o, self), {}, truth)
        return self.w.call(sign, (self, o), {}, truth)

    __eq__ = lambda self, o: self.compare("==", o)
    __lt__ = lambda self, o: self.compare("<", o)
    __le__ = lambda self, o: self.compare("<=", o)
    __gt__ = lambda self, o: self.compare(">", o)
    __ge__ = lambda self, o: self.compare(">=", o)
    __hash__ = None
    __class__ = property(lambda self: ClassOf(self))
    tzinfo = property(lambda self: self.w.call(".tzinfo", (self,), {}, lambda w: None if w.rng.random() < .5 else thing(w)))
    value = property(lambda self: self.w.call(".value", (self,), {}, thing))
    data = property(lambda self: self.w.call(".data", (self,), {}, held))


class ClassOf:
    """The class of a Thing: its name is a call"""

    def __init__(self, x):
        self.x = x

    __name__ = property(lambda self: self.x.w.call(".__class__.__name__", (self.x,), {}, lambda w: w.rng.choice(["str", "é"]) if w.rng.random() < .7 else Thing(w)))


class Box(Thing):
    """A container whose comparison and text are calls"""

    def __init__(self, w, held):
        self.w, self.held = w, held


def boxed(w, x):
    return x if x is None or isinstance(x, (int, str, P.Obj)) else Box(w, x)


def number(w):
    r = w.rng
    return r.choice([0, 1, 9, 12, 2024, 99999, -1, -5, -123, True, False, 10 ** 4299, 10 ** 4300, -10 ** 4300]) if r.random() < .2 else r.randrange(1, 60)


def six(w):
    r = w.rng
    if r.random() < .8:
        return tuple(number(w) for _ in range(6))
    return tuple(number(w) if r.random() < .8 else r.choice([None, "a", [], {}, (1,), Thing(w), b"a"]) for _ in range(r.randrange(7)))


def word(w):
    r = w.rng
    return r.choice(WORDS) if r.random() < .7 else thing(w)


def raw(w):
    r = w.rng
    return r.choice([b"", b"a", b"\xe9\x00", b"abc"]) if r.random() < .6 else bytearray(r.choice([b"", b"a", b"abc"])) if r.random() < .5 else thing(w)


def held(w):
    x = raw(w)
    return x if isinstance(x, (bytes, bytearray)) else boxed(w, x)


def thing(w):
    r = w.rng
    k = r.random()
    if k < .3:
        return r.choice(WORDS)
    if k < .6:
        return Thing(w)
    return r.choice([None, True, False, 0, 1, -7, 10 ** 30, 10 ** 4300, "", [], ["a"], {}, (), (1,), (1, 2), b"a", b"", bytearray(b"a")])


def coded(w):
    r = w.rng
    return r.choice([b"", b"YQ==\n", b"\x7f\n", b"a\x80b\xff", bytearray(b"YQ"), "a", None]) if r.random() < .6 else Thing(w)


def outside(w, *more):
    """isinstance and hasattr are calls for objects; so is the class name of one"""
    r = w.rng
    real = isinstance
    is_ = lambda x, c: real(x.held, c) if type(x) is Box else w.call("isinstance", (x, c), {}, lambda w: real(x, SELVES) or w.rng.random() < .4) if real(x, (P.Obj, SELVES)) else real(x, c)
    has = lambda x, n: w.call("hasattr", (x, n), {}, lambda w: w.rng.random() < .6) if real(x, P.Obj) or real(x, SELVES) else hasattr(x, n)
    clock = types.SimpleNamespace(time=w.fn("time.time", lambda w: r.choice([5, Thing(w)])), localtime=w.fn("time.localtime", lambda w: six(w) if r.random() < .5 else Thing(w)), strptime=w.fn("time.strptime"), struct_time=C.time.struct_time)
    b64 = types.SimpleNamespace(decodebytes=w.fn("base64.decodebytes", raw), encodebytes=w.fn("base64.encodebytes", coded))
    return Patch((C, "isinstance", is_), (C, "hasattr", has), (C, "time", clock), (C, "base64", b64), (C, "id", w.fn("id", lambda w: r.choice([0, 1, 15, 16, 255, 0x7f00dead, 2 ** 70, -26]))), *more)


def start(w):
    w.left, w.exact = me, False
    w.bad = w.rng.choice([0, 0, .03, .1])


def new(w, c, kind=None):
    """An object with its attributes, some of which are missing now and then, and may change at a call"""
    r = w.rng
    cl = type(r.choice([c.__name__, "Sub", "é"]), (c,), {}) if r.random() < .3 else c
    o = cl.__new__(cl)
    fields = {C.ProtocolError: ["url", "errcode", "errmsg", "headers"], C.Fault: ["faultCode", "faultString"], C.DateTime: ["value"], C.Binary: ["data"]}[c]
    make = held if c is C.Binary else lambda w: boxed(w, (word if c is C.DateTime and r.random() < .7 else thing)(w))
    for n in fields:
        if r.random() < .97:
            setattr(o, n, make(w))
    if r.random() < .3:
        w.sets = [(o, "self.", [lambda w: (r.choice(fields), make(w))])]
    attrs = [["self.__class__.__name__", cl.__name__], *(["self." + n, val(v)] for n, v in vars(o).items())]
    return o, attrs, fields


def on(c, f, args=lambda w: [], fields=True):
    def op(w):
        start(w)
        o, attrs, names = new(w, c)
        a = args(w)
        a = [o if x is me else x for x in a]

        def run():
            with outside(w):
                return f(w, o, *a)
        return a, run, attrs, [], (o, names)
    return op


self_or = lambda give: lambda w: [me if w.rng.random() < .1 else give(w)]


def plain(f, give):
    def op(w):
        start(w)
        a = [give(w)]

        def run():
            with outside(w):
                return f(*a)
        return a, run, [], []
    return op


def op_init(c, names, give):
    def op(w):
        start(w)
        o = c.__new__(c)
        left = [None if w.rng.random() < .15 else [give(w)]]
        a = left[0] or []

        def run():
            with outside(w, (C, "bytes", Maker(w))):
                return o.__init__(*a)
        return [], run, [], left, (o, names)
    return op


class Kind(type):
    def __instancecheck__(cls, x):
        return isinstance(x, bytes)


def Maker(w):
    """bytes(): a call for an object"""
    return Kind("bytes", (), {"__new__": lambda cls, x: w.call("bytes", (x,), {}, raw) if isinstance(x, P.Obj) else bytes(x)})


def op_protocolInit(w):
    o = C.ProtocolError.__new__(C.ProtocolError, 1, 2)
    a = [thing(w) for _ in range(4)]
    return a, lambda: o.__init__(*a), [], [], (o, ["args", "url", "errcode", "errmsg", "headers"])


def op_faultInit(w):
    o = C.Fault.__new__(C.Fault, 1, 2)
    a = [thing(w) for _ in range(2)]
    k = {"x": 1, "url": 2} if w.rng.random() < .5 else {}
    return a, lambda: o.__init__(*a, **k), [], [], (o, ["args", "faultCode", "faultString", "x"])


def pair(w):
    r = w.rng
    a, b = (word(w), word(w)) if r.random() < .7 else (thing(w), thing(w))
    a, b = boxed(w, a), boxed(w, b)
    w.left = a
    return (a, a) if r.random() < .1 else (a, NotImplemented) if r.random() < .15 else (a, b)


def op_compare(w):
    start(w)
    n = w.rng.choice(["lt", "le", "gt", "ge", "eq"])
    o = C.DateTime.__new__(C.DateTime)
    o.make_comparable = w.fn("self.make_comparable", pair)
    x = thing(w)
    return [n, x], lambda: getattr(C.DateTime, "__%s__" % n)(o, x), [], []


def comparable(w, o, x):
    c = type(o)
    keep = c.__dict__.get("timetuple", me)
    c.timetuple = lambda self: w.call("self.timetuple", (), {}, thing)
    try:
        return C.DateTime.make_comparable(o, x)
    finally:
        if keep is me:
            del c.timetuple
        else:
            c.timetuple = keep


def binary_eq(w, o, x):
    class Side:
        """The left side is the data at the time of the comparison"""
        __get__ = lambda self, w, c: vars(o).get("data")
    w.__class__ = type("World", (type(w),), {"left": Side()})
    vars(w).pop("left")
    w.exact = True  # a container beside bytes, None, a number or a text is compared by Python
    return C.Binary.__eq__(o, x)


def binary_str(w, o):
    with Patch((C, "str", lambda *a: w.call("str", a, {}, word) if type(a[0]) is Thing else str(getattr(a[0], "held", a[0]), *a[1:]))):
        return C.Binary.__str__(o)


def new_of(f):
    return lambda x: New(f(x))


def stream(w):
    return [Thing(w) if w.rng.random() < .9 else thing(w)]


OPS = {
    "escape": plain(C.escape, word), "isoFormat": plain(C._iso8601_format, lambda w: Thing(w) if w.rng.random() < .9 else thing(w)), "strftime": plain(C._strftime, lambda w: thing(w) if w.rng.random() < .5 else six(w) + ((1,) if w.rng.random() < .3 else ())),
    "protocolInit": op_protocolInit, "faultInit": op_faultInit, "protocolRepr": on(C.ProtocolError, lambda w, o: C.ProtocolError.__repr__(o)), "faultRepr": on(C.Fault, lambda w, o: C.Fault.__repr__(o)),
    "dateInit": op_init(C.DateTime, ["value"], thing), "binaryInit": op_init(C.Binary, ["data"], raw), "compare": op_compare, "comparable": on(C.DateTime, comparable, self_or(thing)),
    "timetuple": on(C.DateTime, lambda w, o: C.DateTime.timetuple(o)), "dateStr": on(C.DateTime, lambda w, o: C.DateTime.__str__(o)), "dateRepr": on(C.DateTime, lambda w, o: C.DateTime.__repr__(o)),
    "dateDecode": on(C.DateTime, lambda w, o, x: C.DateTime.decode(o, x), lambda w: [plain_or_object(w)]), "dateEncode": on(C.DateTime, lambda w, o, x: C.DateTime.encode(o, x), stream),
    "makeDate": plain(new_of(C._datetime), lambda w: plain_or_object(w)), "makeBinary": plain(new_of(C._binary), raw),
    "binaryStr": on(C.Binary, binary_str), "binaryEq": on(C.Binary, binary_eq, self_or(held)),
    "binaryDecode": on(C.Binary, lambda w, o, x: C.Binary.decode(o, x), lambda w: [raw(w)]), "binaryEncode": on(C.Binary, lambda w, o, x: C.Binary.encode(o, x), stream),
}
WEIGHTS = {"compare": 4, "comparable": 3, "strftime": 5, "dateInit": 2, "binaryInit": 2, "binaryEq": 2}


def plain_or_object(w):
    """What str() writes without a call, or an object that is asked"""
    r = w.rng
    return r.choice(WORDS) if r.random() < .6 else r.choice([None, True, 5, -10 ** 4300, Box(w, ["a"]), Thing(w), Thing(w)])


def op_dateType(w):
    start(w)
    x = thing(w)
    f = w.fn("datetime.strptime")

    def run():
        with Patch((C, "datetime", types.SimpleNamespace(strptime=f))):
            return C._datetime_type(x)
    return [x], run, [], []


OPS["dateType"] = op_dateType


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, run, attrs, left, *holder = OPS[name](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left]
    sys.set_int_max_str_digits(4300)  # its usual value; without a limit elsewhere, for the JSON of the cases
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except BaseException as e:
        r = ["exc", type(e).__name__, val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    names, now = [], []
    for o, fields in holder:
        names += ["self." + n for n in fields]
        now += [[val(getattr(o, n))] if n in vars(o) or n == "args" else None for n in fields]
    return {"mod": "textlibs", "fn": "xr.run", "op": name, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [r, w.log, now]}


def written(x):
    """The answer of the model has ints of more than 100 digits in base 16"""
    if isinstance(x, dict):
        return {k: ("-" if v < 0 else "+") + "%x" % abs(v) if k == "i" and type(v) is int and abs(v) >= 10 ** 100 else written(v) for k, v in x.items()}
    return [written(v) for v in x] if isinstance(x, list) else x


def run_python(case):
    return {"ok": written(case["_py"])}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
