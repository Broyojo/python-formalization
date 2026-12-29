"""Differential test of Lib/xmlrpc/client.py.

    python3 difftest/textlibs_xmlrpc.py --cases 20000 --seed 1

As in textlibs_os.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of the module. No connection is opened."""

import builtins
import collections
import importlib.util
import operator
import sys
import types
import xmlrpc.client

import common
import textlibs_os as Q0
import textlibs_pdbout as P
from textlibs_os import Q, truth as os_truth
from textlibs_pdbout import Patch

SPEC = importlib.util.spec_from_file_location("client_again", xmlrpc.client.__file__)
C = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(C)
me = object()


def is_a(x, c):
    """isinstance by the type alone, as a Thing answers __class__ by a call"""
    return issubclass(type(x), c)


SEEN = collections.Counter()


def truth(w):
    """What a comparison gives; an empty tuple and an empty bytearray are false too"""
    return w.rng.choice([(), bytearray(), ("a",), {}]) if w.rng.random() < .1 else os_truth(w)


os_val = Q0.val
SELVES = (C.ProtocolError, C.Fault, C.DateTime, C.Binary, C.ExpatParser, C.Marshaller, C.Unmarshaller, C.GzipDecodedResponse, C.MultiCall)
PROXY = C.ServerProxy
SELVES += (PROXY,)
MADE_OF = (C._MultiCallMethod, C._Method, C.MultiCallIterator)
STACK, MADE = [None], [False]


def val(x):
    if is_a(x, Made):
        return [{"m": x.real.__name__}, val(x.held)]
    if is_a(x, Box):
        return val(x.held)
    if type(x) is type([].append):
        return {"m": "self._stack.append" if x.__self__ is STACK[0] else "out.append"}
    if issubclass(type(x), Thing):
        return {"o": x.n}
    if MADE[0] and type(x) in (C.DateTime, C.Binary):
        return val(New(x))
    if type(x) in MADE_OF:
        return [{"m": type(x).__name__}, *(val(v) for v in vars(x).values())]
    if type(x) is Function:
        return {"m": x.name}
    if type(x) is types.MethodType and type(x.__self__).__mro__[-2] is PROXY:
        return {"m": "self._ServerProxy" + x.__name__}
    if type(x) is Module:
        return {"m": "gzip"}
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


MIRROR = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "=="}
SIGNS = {"<": operator.lt, ">": operator.gt, "<=": operator.le, ">=": operator.ge, "==": operator.eq}


class Thing(Q):
    """An object whose attributes and methods are calls"""

    def replace(self, *a, **k):
        return self.w.call("replace", (self, *a), k, safe if self.w.marsh else word)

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
        t = type(self)  # an error of `%d` has the whole name of the type
        self.w.more.append(["full type of %d" % self.n, ("" if t.__module__ in ("__main__", "builtins") else t.__module__ + ".") + t.__qualname__])
        return self.w.call("%d", (self,), {}, lambda w: number(w), [ValueError, TypeError])

    def __getitem__(self, i):
        if is_a(i, str):
            return self.map[i]
        assert i == slice(None, 6)
        return self.w.call("[:6]", (self,), {}, six)

    def compare(self, sign, o):
        """The log has the comparison as it stands in the source: Python asks the right side, by the mirrored sign, when the left one is a plain value. A container beside a plain value is compared by Python."""
        a, b, sign = (o, self, MIRROR[sign]) if self.w.left is not me and self.w.left is not self else (self, o, sign)
        if is_a(self, Box) and not is_a(o, P.Obj):
            return SIGNS[sign](*(x.held if is_a(x, Box) else x for x in (a, b)))
        return self.w.call(sign, (a, b), {}, truth)

    __eq__ = lambda self, o: self.compare("==", o)
    __lt__ = lambda self, o: self.compare("<", o)
    __le__ = lambda self, o: self.compare("<=", o)
    __gt__ = lambda self, o: self.compare(">", o)
    __ge__ = lambda self, o: self.compare(">=", o)

    def hashed(self, give):
        """A dict tells a TypeError again, with the name of the type"""
        try:
            return self.w.call("hash", (self,), {}, give)
        except TypeError as e:
            if type(e) is TypeError and self.w.unm:
                t = type(self)
                self.w.log.append(["%T", [val(self)], []])
                self.w.script.append(["ok", t.__name__ if t.__module__ in ("__main__", "builtins") else t.__module__ + "." + t.__qualname__, []])
            raise

    __hash__ = lambda self: self.hashed(lambda w: 10 ** 6 + self.n)

    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: Iter(w, w.rng.choice([.3, .5, .9]), getattr(self, "pairs", False)))

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, safe)

    def items(self):
        return self.w.call("items", (self,), {}, items)

    def encode(self, m):
        """What the wrapper writes is in the list when the call is over"""
        v = self.w.call("encode", (self, m), {}, thing)
        out = getattr(getattr(m, "write", None), "__self__", None)
        if type(out) is list and self.w.rng.random() < .8:
            for _ in range(self.w.rng.randrange(4)):
                m.write(self.w.rng.choice(WORDS))
            self.w.script[-1][2].append(["out", val(out)])
        return v

    def Parse(self, *a):
        return self.w.call("Parse", (self, *a))

    def xml(self, *a):
        return self.w.call("xml", (self, *a))

    def keys(self):
        """The mapping behind **, as one call that does not raise: Python makes a TypeError of an AttributeError here"""
        bad, self.w.bad = self.w.bad, 0
        self.map = self.w.call("**", (self,), {}, lambda w: {as_text(w, k): tree(w) for k in w.rng.sample(["faultCode", "faultString", "faultCode", "faultString", "self", "x"], w.rng.randrange(5))})
        self.w.bad = bad
        return list(self.map)

    start = property(lambda self: self.w.call(".start", (self,), {}, thing))
    end = property(lambda self: self.w.call(".end", (self,), {}, thing))
    faultCode = property(lambda self: self.w.call(".faultCode", (self,), {}, tree))
    faultString = property(lambda self: self.w.call(".faultString", (self,), {}, tree))
    __dict__ = property(lambda self: self.w.call(".__dict__", (self,), {}, table))
    __class__ = property(lambda self: self.w.call(".__class__", (self,), {}, lambda w: w.rng.choice([C.DateTime, C.Binary, int, Cls(w), Cls(w), Cls(w)])) if self.w.marsh else ClassOf(self))
    tzinfo = property(lambda self: self.w.call(".tzinfo", (self,), {}, lambda w: None if w.rng.random() < .5 else thing(w)))
    value = property(lambda self: self.w.call(".value", (self,), {}, thing))
    data = property(lambda self: self.w.call(".data", (self,), {}, held))


class Made(Thing):
    """A DateTime or a Binary that the module has made: the model knows its class and what it holds, and asks it for all else"""

    def __init__(self, w, held):
        super().__init__(w)
        self.held = held

    __bool__ = lambda self: True
    __class__ = property(lambda self: self.real if self.w.marsh else ClassOf(self))
    value = property(lambda self: self.w.call(".value", (self,), {}, lambda w: self.held))
    data = property(lambda self: self.w.call(".data", (self,), {}, lambda w: self.held))


MADE_NOW = [type(c.__name__, (Made,), {"real": c, "__module__": "xmlrpc.client", "__int__": None}) for c in (C.DateTime, C.Binary)]


def made_now(w):
    r = w.rng
    c = r.choice(MADE_NOW)
    return c(w, r.choice(WORDS) if c.real is C.DateTime else r.choice([b"", b"a", b"\xe9\x00"]))


class Text(Thing, str):
    """An object of a subclass of str, for a key of a dict: it has the hash and the == of its text, which is in the state"""

    def __new__(cls, w, t):
        return str.__new__(cls, t)

    def __init__(self, w, t):
        super().__init__(w)
        w.more.append(["text of %d" % self.n, os_val(str.__str__(self))])

    __eq__, __str__ = str.__eq__, str.__str__
    __hash__ = lambda self: self.hashed(lambda w: str.__hash__(self)) if self.w.hashes else str.__hash__(self)


class Members(Thing, tuple):
    """An object of a subclass of tuple, whose members are in the state"""

    def __new__(cls, w, *a):
        return tuple.__new__(cls, a)

    def __init__(self, w, *a):
        super().__init__(w)
        w.more.append(["members of %d" % self.n, val(list(a))])


def as_text(w, t):
    return Text(w, t) if w.rng.random() < .15 else t


class World(P.World):
    """more has what the state gets for new objects, with the answer that brings them"""

    def __init__(self, rng):
        super().__init__(rng)
        self.more, self.hashes, self.formers = [], False, []

    def swap(self, p, old, new):
        """Another dict takes the place of old under the name p; what has loaded old goes on with it"""
        i = len(self.formers) + 1
        was = next((k for q, k, _ in reversed(self.formers) if q == p), None)
        name = "the former %s %s" % (p, "" if was is None else was)
        self.formers.append((p, i, (name, old)))
        self.more += [["the dict " + p, val(i)], [name, val(old)]]

    def ends_of(self):
        """The dicts that were replaced, as they are at the end"""
        return [n for _, _, (n, _) in self.formers], [[val(d)] for _, _, (_, d) in self.formers]

    def call(self, *a, **k):
        n = len(self.script)
        try:
            return super().call(*a, **k)
        finally:
            self.script[-1][2] += self.more
            self.more = []


class Iter(Thing):
    """An iterator, which ends with the probability end"""

    def __init__(self, w, end, pairs):
        super().__init__(w)
        self.ends, self.pairs = end, pairs

    def member(self, w):
        return (key(w), tree(w)) if self.pairs else tree(w)

    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, self.ends
        try:
            return w.call("next", (self,), {}, self.member, [StopIteration])
        finally:
            w.bad = bad


class Parser(Thing):
    def __setattr__(self, n, v):
        if n.endswith("Handler"):
            self.w.call("setattr", (self, n, v))
        else:
            super().__setattr__(n, v)


class Cls(Thing):
    """A class that is not in the table"""
    __hash__ = object.__hash__
    __eq__ = object.__eq__
    __mro__ = property(lambda self: self.w.call(".__mro__", (self,), {}, lambda w: Iter(w, .5, False) if w.rng.random() < 0 else tuple(w.rng.choice([self, Cls(w), object, object, C.Fault, w.rng.choice([int, str, C.Binary])]) for _ in range(w.rng.randrange(4)))))


TABLE = [type(None), bool, int, float, str, bytes, bytearray, tuple, list, dict, C.datetime, C.DateTime, C.Binary]


def safe(w):
    """A text, an object, or a tuple, which % takes for its arguments"""
    r = w.rng
    return r.choice(WORDS) if r.random() < .6 else Thing(w) if r.random() < .5 else Members(w, *r.choice([(), ("a",), ("a",), (1, "b"), (Thing(w),)])) if r.random() < .3 else r.choice([5, None, (), ("a",), (1, "b")])


def key(w):
    return w.rng.choice(WORDS) if w.rng.random() < .85 else w.rng.choice([1, None, Thing(w)])


def table(w):
    return {k: tree(w) for k in w.rng.sample([*WORDS, *WORDS, 1, None], w.rng.randrange(3))} if w.rng.random() < .8 else thing(w)


def items(w):
    r = w.rng
    if r.random() < .3:
        x = Thing(w)
        x.pairs = True
        return x
    return [(key(w), tree(w)) for _ in range(r.randrange(3))]


def tree(w, depth=2):
    """A value to marshal"""
    r = w.rng
    k = r.random()
    if depth and k < .35:
        l = [tree(w, depth - 1) for _ in range(r.randrange(3))]
        return l if k < .1 else tuple(l) if k < .2 else dict(zip(r.sample([*WORDS, *range(3)], 3), l))
    if k < .45:
        return Thing(w) if r.random() < .85 else made_now(w)
    return r.choice([None, True, False, 0, -1, 2 ** 31 - 1, 2 ** 31, -2 ** 31, -2 ** 31 - 1, 10 ** 4300, 77, b"a", bytearray(b"")]) if k < .8 else r.choice(WORDS)


class ClassOf:
    """The class of a Thing: its name is a call"""

    def __init__(self, x):
        self.x = x

    __name__ = property(lambda self: self.x.w.call(".__class__.__name__", (self.x,), {}, lambda w: w.rng.choice(["str", "é"]) if w.rng.random() < .7 else Thing(w)))


class Box(Thing):
    """A container whose comparison and text are calls"""

    def __init__(self, w, held):
        self.w, self.held = w, held

    @property
    def encode(self):
        return self.held.encode


def boxed(w, x):
    return x if x is None or is_a(x, (int, str, P.Obj)) else Box(w, x)


def number(w):
    r = w.rng
    return r.choice([0, 1, 9, 12, 2024, 99999, -1, -5, -123, True, False, 10 ** 4299, 10 ** 4300, -10 ** 4300]) if r.random() < .2 else r.randrange(1, 60)


def six(w):
    r = w.rng
    if r.random() < .8:
        return tuple(number(w) for _ in range(6))
    return tuple(number(w) if r.random() < .8 else r.choice([None, "a", [], {}, (1,), Thing(w), b"a", made_now(w)]) for _ in range(r.randrange(7)))


def word(w):
    r = w.rng
    return r.choice(WORDS) if r.random() < .7 else thing(w)


def raw(w):
    r = w.rng
    return r.choice([b"", b"a", b"\xe9\x00", b"abc"]) if r.random() < .6 else bytearray(r.choice([b"", b"a", b"abc"])) if r.random() < .5 else thing(w)


def held(w):
    x = raw(w)
    return x if is_a(x, (bytes, bytearray)) else boxed(w, x)


def thing(w):
    r = w.rng
    k = r.random()
    if k < .3:
        return r.choice(WORDS)
    if k < .6:
        return Thing(w) if r.random() < .85 else made_now(w)
    return r.choice([None, True, False, 0, 1, -7, 10 ** 30, 10 ** 4300, "", [], ["a"], {}, (), (1,), (1, 2), b"a", b"", bytearray(b"a")])


def coded(w):
    r = w.rng
    return r.choice([b"", b"YQ==\n", b"\x7f\n", b"a\x80b\xff", bytearray(b"YQ"), "a", None]) if r.random() < .6 else Thing(w)


def outside(w, *more):
    """isinstance and hasattr are calls for objects; so is the class name of one"""
    r = w.rng
    real = is_a
    is_ = lambda x, c: isinstance(x.held, c) if is_a(x, Box) else w.call("isinstance", (x, c), {}, lambda w: issubclass(x.real, c) if real(x, Made) else real(x, SELVES) or w.rng.random() < .4) if real(x, (P.Obj, *SELVES)) else isinstance(x, c)
    has = lambda x, n: w.call("hasattr", (HTTP, n), {}, lambda w: w.rng.random() < .8) if x is getattr(C.http, "client", None) else w.call("hasattr", (x, n), {}, lambda w: w.rng.random() < .6) if real(x, P.Obj) or real(x, SELVES) else hasattr(x, n)
    clock = types.SimpleNamespace(time=w.fn("time.time", lambda w: r.choice([5, Thing(w)])), localtime=w.fn("time.localtime", lambda w: six(w) if r.random() < .5 else Thing(w)), strptime=w.fn("time.strptime"), struct_time=C.time.struct_time)
    b64 = types.SimpleNamespace(decodebytes=w.fn("base64.decodebytes", raw), encodebytes=w.fn("base64.encodebytes", coded))
    def kind(x):
        """type(): a call for an object, with the same answer each time"""
        if is_a(x, Made):
            return x.real
        if not issubclass(type(x), Thing):
            return type(x)

        def give(w):
            if not hasattr(x, "kind"):
                x.kind = r.choice(TABLE) if r.random() < .6 else Cls(w)
            return x.kind
        bad, w.bad = w.bad, 0  # type() of an object does not raise
        try:
            return w.call("type", (x,), {}, give)
        finally:
            w.bad = bad
    if w.marsh and not w.unm:
        more += ((C, "type", kind), (C, "int", lambda x: w.call("int", (x,), {}, lambda w: int(number(w))) if issubclass(type(x), Thing) else int(x)), (C, "expat", types.SimpleNamespace(ParserCreate=w.fn("expat.ParserCreate", Parser))))
        b64.decodebytes, b64.encodebytes = b64.decodebytes, w.fn("base64.encodebytes", coded)
    return Patch((C, "isinstance", is_), (C, "hasattr", has), (C, "time", clock), (C, "base64", b64), (C, "id", w.fn("id", lambda w: r.randrange(9) if w.marsh else r.choice([0, 1, 15, 16, 255, 0x7f00dead, 2 ** 70, -26]))), *more)


def start(w):
    w.left, w.marsh, w.unm = me, False, False
    w.bad = w.rng.choice([0, 0, .03, .1])


LONG = ["a" * 99, "a" * 100, "a" * 101, "Sub" * 50, "\xe9" * 50, "a" + "\xe9" * 60, "a" * 98 + "\u4e2d\u6587", "a" * 97 + "\u4e2d\u6587", "a" * 99 + "\U00010400", "a" * 96 + "\U00010400b", "\U00010400" * 40]


def subclass(w, c, p=.3):
    """c, or a subclass of it; CPython cuts its name at 100 bytes of UTF-8 in the text of an AttributeError, but not in __name__"""
    r = w.rng
    return type(c.__name__ if (k := r.random()) < .2 else r.choice(["Sub", "\xe9"]) if k < .5 else r.choice(LONG), (c,), {}) if r.random() < p else c


def there(w, o, p):
    """Is an attribute there? One that is missing shows the name of the class, so that this is more frequent for a long name."""
    return w.rng.random() < (p if len(type(o).__name__) < 50 else min(p, .85))


def named(o):
    return [["self.__class__.__name__", type(o).__name__]]


def new(w, c, kind=None):
    """An object with its attributes, some of which are missing now and then, and may change at a call"""
    r = w.rng
    cl = subclass(w, c)
    o = cl.__new__(cl)
    fields = {C.ProtocolError: ["url", "errcode", "errmsg", "headers"], C.Fault: ["faultCode", "faultString"], C.DateTime: ["value"], C.Binary: ["data"]}[c]
    make = held if c is C.Binary else lambda w: boxed(w, (word if c is C.DateTime and r.random() < .7 else thing)(w))
    for n in fields:
        if there(w, o, .97):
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
    return C.Binary.__eq__(o, x)


def binary_str(w, o):
    with Patch((C, "str", lambda *a: w.call("str", a, {}, word) if is_a(a[0], Thing) and not is_a(a[0], Box) else str(getattr(a[0], "held", a[0]), *a[1:]))):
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


def op_expatInit(w):
    start(w)
    w.marsh = True
    o = C.ExpatParser.__new__(C.ExpatParser)
    a = [Thing(w) if w.rng.random() < .9 else thing(w)]

    def run():
        with outside(w):
            return o.__init__(*a)
    return a, run, [], [], (o, ["_parser", "_target"])


def expat(f):
    def op(w):
        start(w)
        w.marsh = True
        cl = subclass(w, C.ExpatParser)
        o = cl.__new__(cl)
        for n in ("_parser", "_target"):
            if w.rng.random() < .85:
                setattr(o, n, Thing(w) if w.rng.random() < .9 else thing(w))
        a = [thing(w)] if f == "feed" else []
        return a, lambda: getattr(o, f)(*a), named(o) + [["self." + n, val(v)] for n, v in vars(o).items()], [], (o, ["_parser", "_target"])
    return op


def op_marshInit(w):
    o = C.Marshaller.__new__(C.Marshaller)
    a = [None if w.rng.random() < .3 else [thing(w)] for _ in range(2)]
    k = {n: x[0] for n, x in zip(("encoding", "allow_none"), a) if x}
    return [], lambda: o.__init__(**k), [], a, (o, MARSH)


MARSH = ["memo", "data", "encoding", "allow_none", "write"]


def with_own(w, c, name):
    """A subclass of c with a method of its own under this name, whose call is told"""
    return type(c.__name__, (c,), {name: lambda self, *a: w.call("self." + name, a, {}, thing)})


def marsh(method, give, own=False):
    """A method of a Marshaller, with a list or an object that is written to; own says whether escape is a parameter"""
    def op(w):
        start(w)
        w.marsh = True
        r = w.rng
        cl = subclass(w, C.Marshaller)
        of_sub = method in ("dump_instance", "_Marshaller__dump", "dumps") and r.random() < .25
        if of_sub:
            cl = with_own(w, cl, "dump_struct")
        o = cl.__new__(cl)
        new = {"memo": lambda w: {i: None for i in r.sample(range(9), r.choice([0, 0, 1, 3]))}, "allow_none": lambda w: r.choice([True, True, False, Thing(w), 0])}
        for n, f in new.items():
            if there(w, o, .98):
                setattr(o, n, f(w))
        if r.random() < .05:
            o.write = 5
        if r.random() < .2:
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, new[n](w)))(r.choice(list(new)))])]
        attrs = named(o) + [["self." + n, val(v)] for n, v in vars(o).items()] + ([["own self.dump_struct", True]] if of_sub else [])
        v, args, left, extra = give(w), [], [], []
        out = [r.choice(WORDS) for _ in range(r.randrange(3))]
        if method == "dumps":
            args, holder = [v], (o, MARSH)
        else:
            k = r.random()
            write = out.append if k < .7 else Thing(w) if k < .96 else r.choice([None, 5, "a", (), b"a"])
            args, holder = [v, write], (o, MARSH, out)
            attrs.append(["out", val(out)])
            if own:
                left = [None if r.random() < .5 else [Thing(w) if r.random() < .9 else 5]]
                extra = left[0] or []

        def run():
            with outside(w):
                try:
                    return getattr(o, method)(*args, *extra)
                except TypeError as e:
                    if method == "dumps" and str(e).startswith("sequence item") and str(e).endswith(("Thing found", "Members found")):  # join, which has no hook, is told as a call that raised
                        t = e.__traceback__
                        while t.tb_frame.f_code.co_name != "dumps":
                            t = t.tb_next
                        w.log.append(["join", ["", val(t.tb_frame.f_locals["out"])], []])
                        w.script.append(["exc", [["TypeError", "Exception", "BaseException", "object"], str(e)], []])
                    raise
        return args, run, attrs, left, holder
    return op


class U(C.Unmarshaller):
    """One whose _stack stays the same list when it changes at a call"""

    def __setattr__(self, n, v):
        if n == "_stack" and "_stack" in vars(self):
            self._stack[:] = v
        else:
            super().__setattr__(n, v)


U.__name__ = "Unmarshaller"
UNM = ["_type", "_stack", "_marks", "_data", "_value", "_methodname", "_encoding", "append", "_use_datetime", "_use_bytes"]
TAGS = ["nil", "boolean", "i1", "i2", "i4", "i8", "int", "biginteger", "double", "float", "bigdecimal", "string", "name", "array", "struct", "base64", "dateTime.iso8601", "value", "params", "fault", "methodName"]


def tag(w):
    r = w.rng
    t = r.choice(TAGS) if r.random() < .6 else r.choice(["array", "struct", "value", "boolean", "base64"]) if r.random() < .8 else r.choice(["", "x", "it's", "Value", "params "])
    return t if r.random() < .75 else r.choice(["ex:", ":", "a:b:", "nil:"]) + t if r.random() < .8 else t + r.choice([":", ":x"])


def on_stack(w):
    if w.rng.random() < .06:
        return Text(w, w.rng.choice(["a", "b", "\ud800"]))
    x = tree(w) if w.rng.random() < .6 else w.rng.choice(["a", "b", 1, True, 0, None, b"a"])
    return list(x) if type(x) is tuple else x


def fault(w):
    r = w.rng
    return {as_text(w, k): tree(w) for k in r.sample(["faultCode", "faultString"], r.choice([2, 2, 2, 1, 0]))} | ({r.choice(["x", 1, as_text(w, "self"), "self", "é"]): 1} if r.random() < .2 else {}) if r.random() < .8 else tree(w)


def data(w):
    r = w.rng
    return r.choice(WORDS) if r.random() < .4 else r.choice(["0", "1", "0", "1", "", " 1", "YQ==\n", "aé€b", "é", "\U00010000", "a\ud800\xff"]) if r.random() < .7 else r.choice([Thing(w), Thing(w), Box(w, b"a"), None, 0, True, 5])


def unm(f, give):
    def op(w):
        start(w)
        w.marsh = w.unm = MADE[0] = True
        r = w.rng
        cl = subclass(w, U)
        of_sub = f in ("end", "end_dispatch") and r.random() < .25
        if of_sub:
            cl = with_own(w, cl, "end_string")
        o = cl.__new__(cl)
        stack = [on_stack(w) for _ in range(r.randrange(7))]
        STACK[0] = stack
        n = len(stack)
        if f == "close" and r.random() < .8:
            stack[:1] = [fault(w)]
        new = {"_type": lambda w: r.choice([None, "params", "fault", "fault", "methodName", Thing(w)]), "_value": lambda w: r.choice([False, True, 0, Thing(w)]), "_encoding": lambda w: r.choice([None, None, None, "", "utf-8", Thing(w)]), "_methodname": lambda w: r.choice([None, "m"]),
               "_use_datetime": lambda w: r.choice([False, True, Thing(w)]), "_use_bytes": lambda w: r.choice([False, True, Thing(w)]), "_marks": lambda w: [r.randrange(n + 1) if r.random() < .9 else r.choice([-1, n + 2, -9]) for _ in range(r.randrange(3) if f != "close" or r.random() < .2 else 0)],
               "_data": lambda w: [r.choice(WORDS + ["0", "1"]) if r.random() < .97 else r.choice([Thing(w), 5, b"a"]) for _ in range(r.choice([0, 1, 1, 1, 2]))]}
        for k, g in new.items():
            if there(w, o, .99):
                setattr(o, k, g(w))
        if there(w, o, .99):
            o._stack = stack
        if there(w, o, .99):
            o.append = stack.append if r.random() < .93 and "_stack" in vars(o) else r.choice([Thing(w), 5])  # when there is a _stack, append is that of this list
        attrs = named(o) + [["self." + k, val(v)] for k, v in vars(o).items()] + ([["own self.end_string", True]] if of_sub else [])
        if r.random() < .15:
            new["_stack"] = lambda w: [on_stack(w) for _ in range(r.randrange(4))]
            w.sets = [(o, "self.", [lambda w: (lambda k: (k, new[k](w)))(r.choice([*new, "_stack"]))])]
        a = give(w)

        def run():
            class datetime(C.datetime):
                strptime = w.fn("datetime.strptime")
            with outside(w, (C, "datetime", datetime), (C, "int", w.fn("int")), (C, "float", w.fn("float")), (C, "Decimal", w.fn("Decimal"))):
                try:
                    w.hashes = f in ("end", "end_dispatch")
                    return getattr(o, f)(*a)
                except C.Fault as e:
                    w.raised = e
                    raise
                except TypeError as e:
                    if str(e).startswith("sequence item") and str(e).endswith(("Thing found", "Members found")):
                        w.log.append(["join", ["", val(o._data)], []])
                        w.script.append(["exc", [["TypeError", "Exception", "BaseException", "object"], str(e)], []])
                    raise
        return a, run, attrs, [], (o, UNM)
    return op


def op_initU(w):
    start(w)
    o = C.Unmarshaller.__new__(C.Unmarshaller)
    a = [None if w.rng.random() < .3 else [thing(w)] for _ in range(2)]
    k = {n: x[0] for n, x in zip(("use_datetime", "use_builtin_types"), a) if x}

    def run():
        STACK[0] = None
        try:
            return o.__init__(**k)
        finally:
            STACK[0] = o._stack
    return [], run, [], a, (o, UNM)


OPS |= {"initU": op_initU, "closeU": unm("close", lambda w: []), "methodName": unm("getmethodname", lambda w: []), "xmlU": unm("xml", lambda w: [thing(w), thing(w)]), "startU": unm("start", lambda w: [tag(w), thing(w)]), "dataU": unm("data", lambda w: [data(w)]),
        "endU": unm("end", lambda w: [tag(w)]), "endDispatch": unm("end_dispatch", lambda w: [tag(w), data(w)])}
WEIGHTS |= {"closeU": 4, "startU": 4, "endU": 12, "endDispatch": 12}


class Tool(Thing):
    """A parser, a marshaller, a file or a response"""

    def method(name, give=None):
        return lambda self, *a, **k: self.w.call(name, (self, *a), k, give and (lambda w: give(w, self)))

    __call__ = method("call", lambda w, me: tool(w))
    feed, close, dumps, getmethodname = method("feed"), method("close"), method("dumps", lambda w, me: w.rng.choice(WORDS) if w.rng.random() < .85 else thing(w)), method("getmethodname")
    getvalue, __enter__ = method("getvalue"), method("__enter__", lambda w, me: me if w.rng.random() < .8 else tool(w))
    __add__ = method("+", lambda w, me: thing(w))

    def read(self, *n):
        size = n[0] if n and type(n[0]) is int and 0 <= n[0] < 99 else 5
        return self.w.call("read", (self, *n), {}, lambda w: w.rng.choice([bytes, bytes, bytes, bytearray])(b"\xff" * w.rng.randrange(size + 1)) if w.rng.random() < .8 else thing(w), [OSError, OSError, EOFError])

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0]))


class Function:
    def __init__(self, name):
        self.name = name


class Module:
    """gzip, which is true, or a None in its place"""

    def __init__(self, w):
        f = w.fn("gzip.GzipFile", Tool)
        self.GzipFile = type("GzipFile", (), {"__call__": lambda self, *a, **k: f(*a, **k)})()
        self.GzipFile.__init__, self.GzipFile.close = w.fn("gzip.GzipFile.__init__"), w.fn("gzip.GzipFile.close")


class Held(Box):
    """A container that is compared by itself and written by a call"""
    __bool__ = lambda self: bool(self.held)


def held_in(w, x):
    return x if x is None or is_a(x, (int, str, P.Obj)) else Held(w, x)


def kit(w):
    x = thing(w)
    return Tool(w) if type(x) is Thing or is_a(x, Made) else x


def tool(w):
    x = thing(w)
    return Tool(w) if type(x) is Thing or is_a(x, Made) or w.rng.random() < .9 else x


def with_globals(w, f, n, names, holder=None, more=()):
    """n default arguments; names are the globals of the module that f reads"""
    r = w.rng
    left = [None if r.random() < .35 else [g(w)] for g in n]
    fast = lambda w: None if r.random() < .4 else Tool(w) if r.random() < .85 else kit(w)
    give = {"gzip": lambda w: None if r.random() < .1 else Module(w)}
    now = {k: give.get(k, fast)(w) for k in names if r.random() < .98}
    attrs = [["client." + k, val(v)] for k, v in now.items()]

    def size(x):
        n = len(x) if is_a(x, (bytes, bytearray) if names == ["gzip"] else tuple) else w.call("len", (x,), {}, lambda w: r.randrange(3))
        if names == ["gzip"]:
            w.left = n  # what comes next is n > max_decode
        return n

    def run():
        old = {k: getattr(C, k) for k in names}
        b64 = types.SimpleNamespace(decodebytes=Function("base64.decodebytes"))
        with outside(w, *((C, k, now.get(k)) for k in names), (C, "len", size), (C, "BytesIO", w.fn("BytesIO", tool)), *more):
            C.base64 = b64
            for k in names:
                if k not in now:
                    delattr(C, k)
            try:
                return f({k: x[0] for k, x in zip(NAMES[len(n)], left) if x})
            finally:
                for k in names:
                    setattr(C, k, old[k])
    if r.random() < .3:
        w.sets = [(C, "client.", [lambda w: (lambda k: (k, give.get(k, fast)(w)))(r.choice([k for k in names if k in now] or names))])]
        if not [k for k in names if k in now]:
            w.sets = []
    return run, attrs, left


NAMES = {1: ["max_decode"], 2: ["use_datetime", "use_builtin_types"], 4: ["methodname", "methodresponse", "encoding", "allow_none"], 0: []}


def op_getparser(w):
    start(w)
    w.marsh = True
    run, attrs, left = with_globals(w, lambda k: C.getparser(**k), [thing] * 2, ["FastParser", "FastUnmarshaller"], more=((C, "Unmarshaller", w.fn("Unmarshaller", tool)), (C, "ExpatParser", w.fn("ExpatParser", tool)), (C, "_binary", Function("_binary")), (C, "_datetime", Function("_datetime")), (C, "_datetime_type", Function("_datetime_type"))))
    return [], run, attrs, left


def op_dumpsG(w):
    start(w)
    w.marsh = True
    r = w.rng
    p = tuple(thing(w) for _ in range(r.choice([0, 1, 1, 1, 2]))) if r.random() < .6 else Tool(w) if r.random() < .6 else C.Fault(1, "m") if r.random() < .5 else thing(w)

    def f(k):
        try:
            return C.dumps(p, **k)
        except TypeError as e:
            tb = e.__traceback__
            while tb.tb_next:
                tb = tb.tb_next
            data = tb.tb_frame.f_locals.get("data")
            if str(e).startswith("sequence item") and str(e).endswith(("Thing found", "Members found")) | str(e).endswith("Tool found") | str(e).endswith("Members found"):
                w.log.append(["join", ["", val(list(data))], []])
                w.script.append(["exc", [["TypeError", "Exception", "BaseException", "object"], str(e)], []])
            raise
    names = lambda w: r.choice(WORDS + ["m.n"]) if r.random() < .6 else thing(w)
    enc = lambda w: r.choice(["utf-8", "UTF-8", "latin-1", "", "a'"]) if r.random() < .6 else held_in(w, thing(w))
    run, attrs, left = with_globals(w, f, [names, thing, enc, thing], ["FastMarshaller"], more=((C, "Marshaller", w.fn("Marshaller", tool)),))
    if r.random() < .4:
        left[0] = None
    return [p], run, attrs, left


def op_loads(w):
    start(w)
    a = thing(w)
    run, attrs, left = with_globals(w, lambda k: C.loads(a, **k), [thing] * 2, [], more=((C, "getparser", w.fn("getparser", lambda w: (tool(w), tool(w)))),))
    return [a], run, attrs, left


def op_gzip(f, n):
    def op(w):
        start(w)
        a = thing(w)
        limit = lambda w: w.rng.choice([0, 1, 2, 3, 4, 5, -1, -9, True, False, 10 ** 4300, 20971520]) if w.rng.random() < .75 else Tool(w) if w.rng.random() < .7 else held_in(w, kit(w))
        run, attrs, left = with_globals(w, lambda k: f(a, **k), [limit] * n, ["gzip"])
        return [a], run, attrs, left
    return op


Response = type("GzipDecodedResponse", (C.GzipDecodedResponse,), {"__del__": lambda self: None})


def op_response(f, own):
    def op(w):
        start(w)
        cl = subclass(w, Response)
        o = cl.__new__(cl)
        a = [] if own else [tool(w)]
        run, attrs, left = with_globals(w, lambda k: f(o, *a), [], ["gzip"])
        attrs = attrs + named(o)
        if own and there(w, o, .95):
            o.io = tool(w)
            attrs += [["self.io", val(o.io)]]
        if own and w.rng.random() < .3:
            w.sets = [(o, "self.", [lambda w: ("io", tool(w))])]
        return a, run, attrs, left, (o, ["io"])
    return op


OPS |= {"getparser": op_getparser, "dumpsG": op_dumpsG, "loads": op_loads, "gzipEncode": op_gzip(C.gzip_encode, 0), "gzipDecode": op_gzip(C.gzip_decode, 1), "responseInit": op_response(C.GzipDecodedResponse.__init__, False), "responseClose": op_response(C.GzipDecodedResponse.close, True)}
WEIGHTS |= {"getparser": 4, "dumpsG": 12, "loads": 2, "gzipDecode": 8}


class Server(Tool):
    """A server, or the results, which are asked for a member"""
    system = property(lambda self: self.w.call(".system", (self,), {}, lambda w: Server(w) if w.rng.random() < .9 else part(w)))
    append = Tool.method("append")

    def multicall(self, *a):
        return self.w.call("multicall", (self, *a), {}, results)

    def __getitem__(self, i):
        return self.w.call("[]", (self, i), {}, lambda w: item(w) if type(i) is not str else part(w))


ITEM = ["results"]


def part(w):
    x = thing(w)
    return Server(w) if type(x) is Thing or is_a(x, Made) else x


def item(w):
    r = w.rng
    if r.random() < .4:
        return {as_text(w, k): thing(w) for k in r.sample(["faultCode", "faultString", "faultCode", "faultString", "x"], r.randrange(1, 5))} | ({"faultCode": 1, "faultString": "m"} if r.random() < .5 else {})
    return [thing(w) for _ in range(r.choice([0, 1, 1, 1, 2]))] if r.random() < .7 else Server(w) if r.random() < .6 else part(w)


def results(w):
    r = w.rng
    l = [item(w) for _ in range(r.randrange(5))]
    return l if r.random() < .6 else tuple(l) if r.random() < .5 else Server(w) if r.random() < .8 else r.choice([None, True, 5])


def name(w):
    return w.rng.choice(["a", "b.c", "", "é", "__len__"]) if w.rng.random() < .6 else held_in(w, thing(w))


def calls(w):
    """What __call_list is: a list of pairs, now and then something else"""
    r = w.rng
    return [(thing(w), tuple(thing(w) for _ in range(r.randrange(3)))) for _ in range(r.randrange(4))] if r.random() < .85 else Server(w) if r.random() < .6 else r.choice([None, 5, "a", {}, ()])


def multi(c, fields, f, args, start_with=True):
    """fields: the attributes, and what makes them"""
    names = [n if n[0] != "_" else "_%s%s" % (c.__name__.lstrip("_"), n) for n in fields]

    def op(w):
        start(w)
        r = w.rng
        cl = subclass(w, c, .5) if c in (C.MultiCall, C.MultiCallIterator) else c
        o = cl.__new__(cl)
        if start_with:
            for n, g in zip(names, fields.values()):
                if n != "results" or there(w, o, .97):
                    setattr(o, n, g(w))
            if r.random() < .15:
                w.sets = [(o, "self.", [lambda w: (lambda n, g: (n, g(w)))(*r.choice(list(zip(names, fields.values()))))])]
        attrs = [["self.__class__.__name__", cl.__name__], *(["self." + n, val(v)] for n, v in vars(o).items())]
        a = args(w)
        kept = vars(o).get("_%s__call_list" % c.__name__.lstrip("_"))

        def run():
            with outside(w):
                try:
                    x = f(o, *a)
                except C.Fault as e:
                    if not getattr(e, "known", False):
                        w.raised = e
                    raise
            if type(x) is C._MultiCallMethod and not w.sets:
                assert vars(x)["_MultiCallMethod__call_list"] is kept  # the same list, not a copy
            return x
        return a, run, attrs, [], (o, ITEM if names == ITEM else names)
    return op


one_thing, two_things, some_things = lambda w: [part(w)], lambda w: [part(w), part(w)], lambda w: [part(w) for _ in range(w.rng.randrange(4))]
MM, MC, ME = {"__call_list": calls, "__name": name}, {"__server": lambda w: Server(w) if w.rng.random() < .9 else part(w), "__call_list": lambda w: [(name(w), (part(w),) * w.rng.randrange(3)) for _ in range(w.rng.randrange(4))]}, {"__send": tool, "__name": name}
index = lambda w: [w.rng.choice([0, 0, 1, 1, 2, 3, 4, -1, -2, -4, -5, True, False, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 10 ** 30, None, "a", (0,), b"a"])]
OPS |= {"mmInit": multi(C._MultiCallMethod, MM, C._MultiCallMethod.__init__, two_things, False), "mmGetattr": multi(C._MultiCallMethod, MM, C._MultiCallMethod.__getattr__, lambda w: [name(w)]), "mmCall": multi(C._MultiCallMethod, MM, lambda o, *a: o(*a), some_things),
        "iterInit": multi(C.MultiCallIterator, {"results": results}, C.MultiCallIterator.__init__, one_thing, False), "iterItem": multi(C.MultiCallIterator, {"results": results}, C.MultiCallIterator.__getitem__, index),
        "multiInit": multi(C.MultiCall, MC, C.MultiCall.__init__, one_thing, False), "multiRepr": multi(C.MultiCall, MC, repr, lambda w: []), "multiGetattr": multi(C.MultiCall, MC, C.MultiCall.__getattr__, lambda w: [name(w)]), "multiCall": multi(C.MultiCall, MC, lambda o: o(), lambda w: []),
        "methodInit": multi(C._Method, ME, C._Method.__init__, two_things, False), "methodGetattr": multi(C._Method, ME, C._Method.__getattr__, lambda w: [name(w)]), "methodCall": multi(C._Method, ME, lambda o, *a: o(*a), some_things)}
WEIGHTS |= {"iterItem": 10, "multiCall": 6, "mmCall": 3, "methodCall": 2, "mmGetattr": 2, "methodGetattr": 2}


HTTP = Function("http.client")


class Conn(Tool):
    """A connection, a response, a transport or the headers"""
    method = Tool.method
    getheader, putrequest, putheader, endheaders = method("getheader", lambda w, me: w.rng.choice(["gzip", "gzip", "", "GZIP", "7", "0"]) if w.rng.random() < .8 else bit(w)), method("putrequest"), method("putheader"), method("endheaders")
    getresponse, getheaders, set_debuglevel, append = method("getresponse", lambda w, me: conn(w)), method("getheaders", lambda w, me: pairs(w)), method("set_debuglevel"), method("append")
    encode, request = method("encode", lambda w, me: bit(w)), method("request", lambda w, me: answer(w))
    status = property(lambda self: self.w.call(".status", (self,), {}, lambda w: w.rng.choice([200, 200, 200, 404, 500, "200", None]) if w.rng.random() < .85 else bit(w)))
    reason = property(lambda self: self.w.call(".reason", (self,), {}, bit))
    map = {}
    __radd__, __add__ = lambda self, o: self.w.call("+", (o, self), {}, bit), method("+", lambda w, me: bit(w))

    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: Conns(w, w.rng.choice([.3, .5, .9]), w.rng.random() < .7))

    def keys(self):
        bad, self.w.bad = self.w.bad, 0
        self.map = self.w.call("**", (self,), {}, options)
        self.w.bad = bad
        return list(self.map)

    def __getitem__(self, i):
        return self.map[i] if is_a(i, str) or i in self.map else self.w.call("[]", (self, i), {}, lambda w: bit(w) if w.left is me else held_in(w, bit(w)))


class Conns(Iter):
    """The iterator of a connection, an answer or a pair; an object that it gives can be used as one of these again"""

    def member(self, w):
        return (key(w), tree(w)) if self.pairs else Conn(w) if type(x := tree(w)) is Thing else x


def options(w):
    """The x509 values, by the names of arguments"""
    return {as_text(w, k): thing(w) for k in w.rng.sample(["key_file", "cert_file", "timeout", "host", "é", ""] + (["context"] if w.rng.random() < .2 else []), w.rng.randrange(4))} | ({w.rng.choice([1, None, ()]): 1} if w.rng.random() < .1 else {})


def bit(w):
    x = thing(w)
    return Conn(w) if is_a(x, Thing) else x


def conn(w):
    return Conn(w) if w.rng.random() < .93 else bit(w)


def pairs(w):
    """Headers"""
    r = w.rng
    l = [(r.choice(["a", "b", "content-length", "é"]), bit(w)) if r.random() < .9 else r.choice([["a", 1], ("a",), ("a", 1, 2), (1, 2), "ab", "abc", "a", {"a": 1, "b": 2}, {"a": 1}, b"ab", None, 5, (), bit(w)]) for _ in range(r.randrange(4))]
    return l if r.random() < .6 else tuple(l) if r.random() < .5 else bit(w)


def answer(w):
    r = w.rng
    l = [bit(w) for _ in range(r.choice([0, 1, 1, 1, 2]))]
    return l if r.random() < .2 else tuple(l) if r.random() < .5 else Conn(w) if r.random() < .5 else r.choice([None, 5, "a", "", "ab", b"a", b"ab", bytearray(b"\xff"), {}, {0: 1}, {False: 2}, {1: 3}, {"a": 1}, {(): 1}, {0: 1, 1: 2}])


def host(w):
    return held_in(w, w.rng.choice(["a:1", "b", "u:p@a", ("a:1", {}), ("a:1", {"context": 1}), "a:1"]) if w.rng.random() < .8 else bit(w))


def few(w, give, n):
    """Mostly n values, for an unpacking"""
    r = w.rng
    if r.random() < .85:
        return tuple(give(w))
    return r.choice([list, tuple])(give(w)[:r.randrange(n + 1)] + [bit(w)] * r.randrange(4)) if r.random() < .6 else bit(w)


WIRE = ["_use_datetime", "_use_builtin_types", "_connection", "_headers", "_extra_headers", "verbose", "context", "user_agent", "accept_gzip_encoding", "encode_threshold"]
FaultNow = type("Fault", (C.Fault,), {"__repr__": lambda self: "f"})
WIRE_EXC = [FaultNow, FaultNow, OSError, ValueError, C.http.client.RemoteDisconnected, KeyboardInterrupt, C.ResponseError]
ERRNO = ["ECONNRESET", "ECONNABORTED", "EPIPE"]


def wire(f, args, n=(), names=(), c=None):
    """A method of a Transport, whose other methods are calls; n and names are the arguments that have a default"""
    def op(w):
        start(w)
        r = w.rng
        base = c or r.choice([C.Transport, C.Transport, C.SafeTransport])
        cl = subclass(w, base, .5)
        o = cl.__new__(cl)
        new = {"_use_datetime": thing, "_use_builtin_types": thing, "_connection": lambda w: (host(w), conn(w) if r.random() < .8 else None) if r.random() < .9 else r.choice([None, (), (1,), (1, 2, 3), [1, 2], 5, Conn(w), Conn(w)]),
               "_headers": pairs, "_extra_headers": pairs, "verbose": thing, "context": bit, "user_agent": bit, "accept_gzip_encoding": lambda w: r.choice([True, True, False, Thing(w)]), "encode_threshold": lambda w: held_in(w, r.choice([None, 0, 1, 2, 3, -1, True, 10 ** 30]) if r.random() < .8 else bit(w))}
        inits = f in ("tInit", "safeInit")
        for k, g in new.items():
            if (there(w, o, .97) if k in WIRE[:5] else k == "verbose" and r.random() < .8 or k == "context" and base is C.SafeTransport and r.random() < .95 or k in WIRE[7:] and r.random() < .6) and not inits:
                setattr(o, k, g(w))
        attrs = [["self.__class__.__name__", cl.__name__], *(["self." + k, val(getattr(o, k))] for k in WIRE if hasattr(o, k)), *(["errno." + k, val(getattr(C.errno, k))] for k in ERRNO)]
        gz = r.choice([None, Module(w), Module(w), Module(w)])
        attrs.append(["client.gzip", val(gz)])
        if r.random() < .15 and not inits:
            w.sets = [(o, "self.", [lambda w: (lambda k: (k, new[k](w)))(r.choice(WIRE[:6] + WIRE[7:]))])]
        a = args(w)
        left = [None if r.random() < .35 else [g(w)] for g in n]
        kw = {k: x[0] for k, x in zip(names, left) if x}

        def single(*a, **k):
            try:
                return w.call("self.single_request", a, k, bit, [OSError, OSError, OSError, ConnectionResetError, BrokenPipeError, C.http.client.RemoteDisconnected, ValueError])
            except OSError as e:
                e.errno = r.choice([104, 103, 32]) if r.random() < .6 else r.choice([None, 0, 111, "a", True, (104,), Thing(w)])
                w.script[-1][2].append(["error.errno", val(e.errno)])
                w.left = 104
                raise

        if f != "safeInit" and f != "tInit":
            hooks = {"get_host_info": lambda w: few(w, lambda w: [bit(w), bit(w), bit(w) if r.random() < .4 else options(w)], 3), "make_connection": conn, "send_request": conn, "send_headers": bit, "send_content": bit, "parse_response": bit, "close": bit,
                     "getparser": lambda w: few(w, lambda w: [conn(w), conn(w)], 2)}
            for k, g in hooks.items():
                if k != NAME_OF[f]:
                    o.__dict__[k] = w.fn("self." + k, g, WIRE_EXC)
            if f != "singleRequest":
                o.__dict__["single_request"] = single
        if f == "request":
            w.bad = r.choice([.2, .7, .9])
        if f in ("makeConnection", "safeConnection"):
            w.left = a[0]

        def dictionary(*a):
            v = a[0]
            flat = type(v) in (list, tuple, str, bytes, bytearray) and all(type(p) is tuple and len(p) == 2 and type(p[0]) is str for p in v)
            return dict(v) if flat else w.call("dict", (v,), {}, table)

        def run():
            https = w.fn("http.client.HTTPSConnection", conn)
            https.__module__, https.__qualname__ = "http.client", "HTTPSConnection"
            client = types.SimpleNamespace(RemoteDisconnected=C.http.client.RemoteDisconnected, HTTPConnection=w.fn("http.client.HTTPConnection", conn), HTTPSConnection=https)
            parse = types.SimpleNamespace(_splituser=w.fn("urllib.parse._splituser", lambda w: few(w, lambda w: [r.choice([None, "", "u:p", "u:p", "u%3A", bit(w)]), bit(w)], 2)), unquote_to_bytes=w.fn("urllib.parse.unquote_to_bytes", raw))
            plain = lambda x: x is None or is_a(x, (int, str, P.Obj))
            with outside(w, (C, "http", types.SimpleNamespace(client=client)), (C, "urllib", types.SimpleNamespace(parse=parse)), (C, "gzip", gz), (C, "gzip_encode", w.fn("gzip_encode", raw)), (C, "GzipDecodedResponse", w.fn("GzipDecodedResponse", Conn)), (C, "print", w.fn("print")),
                         (C, "len", lambda x: w.call("len", (x,), {}, lambda w: r.randrange(4)) if is_a(x, P.Obj) else len(x)), (C, "list", lambda x: w.call("list", (x,), {}, lambda w: [bit(w)] * r.randrange(3)) if is_a(x, P.Obj) else list(x)), (C, "getparser", w.fn("getparser")),
                         (C, "repr", lambda x: repr(x) if plain(x) else w.call("repr", (x,), {}, lambda w: r.choice(WORDS)))):
                C.base64.encodebytes = w.fn("base64.encodebytes", lambda w: r.choice([b"", b"YQ==\n", b"a b\t\x1c\x1f\x0bc\n", bytearray(b"YQ\r\n")]))
                try:
                    if f == "singleRequest":
                        C.dict = dictionary
                    x = getattr(o, NAME_OF[f])(*a, **kw)
                except C.ProtocolError as e:
                    w.raised = e
                    raise
                finally:
                    vars(C).pop("dict", None)
            if inits:
                assert o._extra_headers is not C.Transport()._extra_headers and o._headers is not kw.get("headers")
            return x
        return a, run, attrs, left, (o, WIRE)
    return op


NAME_OF = {"tInit": "__init__", "safeInit": "__init__", "tGetparser": "getparser", "tClose": "close", "hostInfo": "get_host_info", "makeConnection": "make_connection", "safeConnection": "make_connection", "sendRequest": "send_request", "sendHeaders": "send_headers", "sendContent": "send_content",
           "request": "request", "singleRequest": "single_request", "parseResponse": "parse_response"}
WIRES = {"tInit": (lambda w: [], [thing, thing, pairs], NAMES[2] + ["headers"], C.Transport), "safeInit": (lambda w: [], [thing, thing, pairs, bit], NAMES[2] + ["headers", "context"], C.SafeTransport), "tGetparser": (lambda w: [],), "tClose": (lambda w: [],),
         "hostInfo": (lambda w: [w.rng.choice(["a:1", "u:p@b"]) if w.rng.random() < .4 else few(w, lambda w: [bit(w), options(w)], 2) if w.rng.random() < .7 else Members(w, "a", {})],), "makeConnection": (lambda w: [host(w)], (), (), C.Transport), "safeConnection": (lambda w: [host(w)], (), (), C.SafeTransport),
         "sendRequest": (lambda w: [bit(w) for _ in range(4)],), "sendHeaders": (lambda w: [conn(w), pairs(w)],), "sendContent": (lambda w: [conn(w), bit(w)],), "request": (lambda w: [bit(w) for _ in range(3)], [bit], ["verbose"]),
         "singleRequest": (lambda w: [w.rng.choice(WORDS) if w.rng.random() < .7 else bit(w), w.rng.choice(WORDS) if w.rng.random() < .7 else bit(w), bit(w)], [bit], ["verbose"]), "parseResponse": (lambda w: [conn(w)],)}
OPS |= {k: wire(k, *v) for k, v in WIRES.items()}
WEIGHTS |= {"hostInfo": 5, "makeConnection": 4, "safeConnection": 6, "sendRequest": 5, "sendHeaders": 5, "sendContent": 5, "request": 5, "singleRequest": 8, "parseResponse": 7, "tClose": 2}


class Page(str):
    """What dumps gives"""

    def __new__(cls, w, t):
        self = str.__new__(cls, t)
        self.w = w
        return self

    def encode(self, *a):
        return self.w.call("encode", (str(self), *a), {}, bit)


Split = collections.namedtuple("Split", "scheme netloc path query fragment")
PRIVATE = ["_ServerProxy__" + n for n in ("host", "handler", "transport", "encoding", "verbose", "allow_none")]


def proxy(f, args, inits=False):
    def op(w):
        start(w)
        r = w.rng
        cl = subclass(w, PROXY, .4)
        o = cl.__new__(cl)
        new = lambda k: held_in(w, bit(w)) if f == "pRepr" else conn(w) if k.endswith("transport") else bit(w)
        if not inits:
            for k in PRIVATE:
                setattr(o, k, new(k))
            if r.random() < .15:
                w.sets = [(o, "self.", [lambda w: (lambda k: (k, new(k)))(r.choice(PRIVATE))])]
        attrs = [["self.__class__.__name__", cl.__name__], *(["self." + k, val(v)] for k, v in vars(o).items())]
        a = args(w)
        left = [None if r.random() < .4 else [None if g is bit and r.random() < .2 else g(w)] for g in ([lambda w: None if r.random() < .5 else bit(w), bit, bit, bit, bit, bit, pairs, bit] if inits else [])]
        kw = {k: x[0] for k, x in zip(["transport", "encoding", "verbose", "allow_none", "use_datetime", "use_builtin_types", "headers", "context"], left) if x}

        def split(w):
            w.left = "http"
            return Split(r.choice(["http", "https"]) if r.random() < .8 else r.choice(["", "ftp", "HTTP", b"http", None, Thing(w), Thing(w)]), *(bit(w) for _ in range(4)))

        def join(w):
            w.left = me
            return r.choice(["", "/", "/RPC2", "/a?b#c"]) if r.random() < .7 else bit(w)

        def run():
            parse = types.SimpleNamespace(urlsplit=w.fn("urllib.parse.urlsplit", split), urlunsplit=w.fn("urllib.parse.urlunsplit", join))
            with outside(w, (C, "urllib", types.SimpleNamespace(parse=parse)), (C, "Transport", w.fn("Transport", conn)), (C, "SafeTransport", w.fn("SafeTransport", conn)), (C, "dumps", w.fn("dumps", lambda w: (lambda x: Page(w, x) if type(x) is str else x)(r.choice(WORDS) if r.random() < .8 else bit(w)))),
                         (C, "len", lambda x: w.call("len", (x,), {}, lambda w: r.randrange(3)) if is_a(x, P.Obj) else len(x))):
                return PROXIES[f](o, *a, **kw)
        return a, run, attrs, left, (o, PRIVATE)
    return op


PROXIES = {"pInit": PROXY.__init__, "pClose": PROXY._ServerProxy__close, "pRequest": PROXY._ServerProxy__request, "pRepr": PROXY.__repr__, "pGetattr": PROXY.__getattr__, "pCall": PROXY.__call__, "pEnter": PROXY.__enter__, "pExit": PROXY.__exit__}
OPS |= {"pInit": proxy("pInit", lambda w: [bit(w)], True), "pClose": proxy("pClose", lambda w: []), "pRequest": proxy("pRequest", lambda w: [bit(w), bit(w)]), "pRepr": proxy("pRepr", lambda w: []), "pGetattr": proxy("pGetattr", lambda w: [bit(w)]),
        "pCall": proxy("pCall", lambda w: [w.rng.choice(["close", "transport", "Close", ""]) if w.rng.random() < .6 else held_in(w, bit(w))]), "pEnter": proxy("pEnter", lambda w: []), "pExit": proxy("pExit", lambda w: [bit(w) for _ in range(w.rng.choice([0, 3]))])}
WEIGHTS |= {"pInit": 8, "pRequest": 7, "pRepr": 2, "pCall": 3}


def with_repr(w):
    return boxed(w, tree(w))


def for_time(w):
    return six(w) if w.rng.random() < .3 else thing(w)


OPS |= {"expatInit": op_expatInit, "expatFeed": expat("feed"), "expatClose": expat("close"), "marshInit": op_marshInit,
        "dumpNil": marsh("dump_nil", tree), "dumpBool": marsh("dump_bool", tree), "dumpLong": marsh("dump_long", tree), "dumpDouble": marsh("dump_double", with_repr), "dumpUnicode": marsh("dump_unicode", tree, True), "dumpBytes": marsh("dump_bytes", tree),
        "dumpDatetime": marsh("dump_datetime", for_time), "dumpArray": marsh("dump_array", tree), "dumpStruct": marsh("dump_struct", lambda w: tree(w) if w.rng.random() < .3 else table(w), True), "dumpInstance": marsh("dump_instance", lambda w: Thing(w) if w.rng.random() < .8 else tree(w)),
        "dump": marsh("_Marshaller__dump", lambda w: tree(w) if w.rng.random() < .7 else Thing(w)), "dumps": marsh("dumps", lambda w: tree(w) if w.rng.random() < .3 else tuple(tree(w) for _ in range(w.rng.randrange(4))))}
WEIGHTS |= {"dump": 6, "dumps": 6, "dumpStruct": 3, "dumpArray": 3, "dumpInstance": 3, "dumpLong": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = World(rng)
    MADE[0] = False
    args, run, attrs, left, *holder = OPS[name](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left]
    attrs, w.more = attrs + w.more, []
    sys.set_int_max_str_digits(4300)  # its usual value; without a limit elsewhere, for the JSON of the cases
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except BaseException as e:
        if name == "tClose" and type(e) is AttributeError and str(e) in ("'Binary' object has no attribute 'close'", "'DateTime' object has no attribute 'close'"):
            return None  # a Binary or a DateTime as the connection, which is a limit of the entry
        r = ["exc", [k.__name__ for k in type(e).__mro__], "" if e is getattr(w, "raised", None) else val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    names, now = [], []
    for o, fields, *out in holder:
        names += ["self." + n for n in fields]
        now += [[val(getattr(o, n))] if n in vars(o) or n == "args" or n in WIRE[7:] else None for n in fields]
        if fields is UNM or fields is ITEM or fields is WIRE:
            e = getattr(w, "raised", None)
            for n in ("faultCode", "faultString") if fields is not WIRE else ("url", "errcode", "errmsg", "headers"):
                names.append("raised." + n)
                now.append(e and [val(getattr(e, n))])
        if out:
            names.append("out")
            now.append([val(out[0])])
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
