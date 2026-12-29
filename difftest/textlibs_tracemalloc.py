"""Differential test of Lib/tracemalloc.py.

    python3 difftest/textlibs_tracemalloc.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_smtplib.py: each function runs as it is with objects of the test, whose attributes, methods and operators the outside gives. The names that a body finds in its module
(_format_size, the classes, isinstance, hash, reversed, tuple, linecache, fnmatch, os, pickle, open and those of _tracemalloc) are calls of the outside there. No memory is traced and no file is opened.
"""

import struct
import sys
import tracemalloc as T
import types

import common
import textlibs_http_files as F
import textlibs_smtplib as L
import textlibs_unittest as U
from textlibs_pdbout import Patch
from textlibs_smtplib import Token, meth
from textlibs_unittest import boolish as old_boolish

NS = types.SimpleNamespace
before = U.val
F.OPS.clear()
F.WEIGHTS.clear()


def val(x):
    if type(x) in (float, Flt):
        return {"d": [{"m": "float"}, {"i": struct.unpack("<Q", struct.pack("<d", x))[0]}]}
    if type(x) is slice:
        return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)]
    if type(x) is Lis:
        return {"d": {"d": [val(v) for v in x]}}
    if type(x) in (Tup, tuple, Shown):
        return [val(v) for v in x]
    if isinstance(x, Class):
        return {"m": x.name}
    return before(x)


class Class:
    """A class of the module, by its name; a call of it is a call of the outside"""

    def __init__(self, w, name, give=None):
        self.w, self.name, self.give = w, name, give

    def __call__(self, *a, **k):
        return self.w.call(self.name, a, k, self.give)


U.val = U.P.val = L.val = val


def boolish(w):
    """What bool() takes, floats too"""
    return w.rng.choice([0.0, -0.0, 1.5, 5e-324, float("nan"), float("inf"), b"", b"x"]) if w.rng.random() < .15 else old_boolish(w)


def truths(w):
    """What `==` gives; `^` with a list, a tuple or bytes is a limit of the entry."""
    return w.rng.choice([True, True, False, 0, 1, 6, -1, -4, None, "x", X(w)]) if w.for_xor else boolish(w)


def two(name, back=None):
    """An operator; the attribute that was read last is the right side."""
    def f(self, other):
        if self.w.read and self.w.read[-1] is self and other is not self:
            return self.w.call(back or name, (other, self), {}, truths, [TypeError])
        return self.w.call(name, (self, other), {}, truths, [TypeError])
    return f


class X(L.X):
    def __getattribute__(self, n):
        v = super().__getattribute__(n)
        if str.__str__(n) not in U.OWN and n != "items_":
            self.w.read.append(v)
        return v

    __eq__, __lt__, __gt__ = two("=="), two("<", ">"), two(">", "<")
    __sub__, __rsub__, __truediv__, __rtruediv__ = L.binary("-"), L.binary("-", True), L.binary("/"), L.binary("/", True)
    __xor__, __rxor__ = L.binary("^"), L.binary("^", True)
    __ne__ = two("!=")
    __neg__, __abs__ = lambda self: self.w.call("neg", (self,)), lambda self: self.w.call("abs", (self,))
    __hash__ = object.__hash__


X.__name__ = "AnObject"


class Tup(tuple):
    """A tuple whose comparisons are asked"""
    __eq__, __lt__, __gt__ = two("=="), two("<", ">"), two(">", "<")
    __hash__ = tuple.__hash__

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish)


class Lis(U.Lis):
    """A list likewise"""
    __eq__, __lt__, __gt__, __contains__ = two("=="), two("<", ">"), two(">", "<"), Tup.__contains__
    __hash__ = None


for c, n in ((Lis, "list"), (Tup, "tuple")):
    c.__name__ = c.__qualname__ = n
    c.__module__ = "builtins"


def seq(w, *l):
    return U.with_w(w.rng.choice([Tup, Tup, Tup, Lis])(l), w)


class World(L.World):
    for_xor = False

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.read = []

    made = None      # how many calls there were when the body made its lists or dicts

    def born(self, x):
        """A list or dict that the body made, by the number of the calls before it and its place among those made then. Without `made` the body makes it first."""
        if type(x) in (list, dict) and id(x) not in U.NEW and id(x) not in self.mine and not (type(x) is dict and self.made is None):
            if self.made is None:
                U.NEW[id(x)] = 0, 0, x
            elif self.last == "Snapshot":
                U.NEW[id(x)] = len(self.log) - 1, 0, x      # before traceback_limit was read
            else:
                U.NEW[id(x)] = self.made, self.count, x
                self.count += 1
        return x

    last, count = "", 0

    def call(self, name, args=(), kw={}, give=None, exc=None):
        self.last = name
        return super().call(name, args, kw, give, exc)

    def obj(self):
        return X(self)

    def some(self):
        r = self.rng
        return r.choice([None, True, False, 0, 1, -7, 10 ** 4300, "", "x", "é\n", X(self), X(self), X(self), L.K.kinded(X, self)])


U.World = World
some = lambda w: w.some()
HUGE = [2 ** 1024, 2 ** 1024 - 2 ** 970, 2 ** 1024 - 2 ** 970 - 1, 10 ** 400, 2 ** 1034, 2 ** 1034 - 2 ** 980 - 1]


def size(w):
    r = w.rng
    return r.choice([0, 1, 99, 100, 1023, 1024, 10239, 10240, 5 * 1024 + 51, r.randrange(1 << r.randrange(1, 70)), -r.randrange(1 << r.randrange(1, 70)), r.randrange(100) * 1024 + r.choice([0, 512, 256, 1]), 10 ** 4300, True, False])


def floats(w):
    r = w.rng
    return r.choice([0.0, -0.0, .5, 1.5, 2.5, -2.5, .05, .25, .35, 99.95, 99.96, 1e300, float("inf"), -float("inf"), float("nan"), -float("nan"), 5e-324, r.random() * 10 ** r.randrange(-5, 25), -r.random() * 10 ** r.randrange(25), r.randrange(4000) / 4, r.randrange(4000) / 20])


def bytes_(w):
    r = w.rng
    return r.choice([size(w), size(w), floats(w), floats(w), r.choice([1, -1]) * r.choice(HUGE), 1024 ** r.randrange(6) * r.randrange(1, 11000), None, "x", (1,), U.lis(w), b"x", bytearray(b""), {}, {1: 2}, ""]) if r.random() < .9 else r.choice([99, 100, 101, 10239, 10240, 10241]) * 1024 ** r.randrange(5) + r.randrange(-60, 60)


number = lambda w: w.rng.choice([size(w), size(w), size(w), w.rng.choice([1, -1]) * w.rng.choice(HUGE), 0, w.some()])
short = lambda w: w.rng.choice(["1.0 KiB", "0 B", "é", w.some()])
frame = lambda w: seq(w, *[w.rng.choice(["a.py", "é", w.some()]), w.rng.choice([1, 7, w.some()])][:w.rng.choice([2, 2, 2, 2, 2, 1, 0])])


def odd(f):
    return lambda w: f(w) if w.rng.random() < .85 else w.rng.choice([None, 5, "xyz", "x", "", X(w), X(w)])


frames = odd(lambda w: seq(w, *[frame(w) for _ in range(w.rng.randrange(4))]))
trace = odd(lambda w: seq(w, *[0, size(w), frames(w), 3][:w.rng.choice([4, 4, 4, 2, 1, 0])]))
traces = odd(lambda w: seq(w, *[trace(w) for _ in range(w.rng.randrange(4))]))
ATTRS = {"traceback": some, "size": number, "count": number, "size_diff": number, "count_diff": number, "_frame": odd(frame), "filename": lambda w: w.rng.choice(["a.py", "é", w.some()]), "lineno": lambda w: w.rng.choice([1, 7, w.some()]),
         "_frames": frames, "_total_nframe": lambda w: w.rng.choice([None, 3, w.some()]), "total_nframe": some, "_trace": trace, "_traces": traces, "domain": some}


def me(w, gives={}):
    return X(w, {**ATTRS, **gives})


def isinstance_(w):
    def f(x, c):
        if c is T.Iterable:
            w.made = len(w.log) + 1 + isinstance(x, X)      # behind this call and the truth of x
            return w.call("isinstance", (x, c), {}, lambda w: isinstance(x, (tuple, list, str)) or type(x) is X and w.rng.random() < .8)
        return w.call("isinstance", (x, c), {}, lambda w: isinstance(x, slice) if c is slice else w.rng.random() < .85)
    return f


def outside(w):
    def back(x):
        return w.call("reversed", (x,), {}, some_frames) if isinstance(x, X) else reversed(x)
    named = lambda w: w.rng.choice(["a.py", "a.pyc", ".pyc", "pyc", "é.PYC", "a.pyc.pyc", "", w.some()])
    return Patch((T, "os", NS(path=NS(normcase=w.fn("os.path.normcase", named, [TypeError])))), (T, "_normalize_filename", w.fn("_normalize_filename", named)), (T, "fnmatch", NS(fnmatch=w.fn("fnmatch.fnmatch", boolish))),
                 (T.BaseFilter, "__init__", lambda *a, **k: w.call("super().__init__", a, k)), (T, "isinstance", isinstance_(w)), (T, "hash", w.fn("hash", None, [TypeError])), (T, "_format_size", w.fn("_format_size", short)), (T, "Sequence", NS(__init__=w.fn("Sequence.__init__"))),
                 *[(T, n, Class(w, n)) for n in ("Statistic", "StatisticDiff", "Frame", "Traceback", "Trace", "_Traces")], (T, "reversed", back),
                 (T, "tuple", lambda x: w.call("tuple", (x,), {}, lambda w: w.rng.choice([w.some(), *[tuple(w.some() for _ in range(w.rng.randrange(4)))] * 5])) if isinstance(x, X) else tuple(x)),
                 (T, "linecache", NS(getline=w.fn("linecache.getline", lambda w: w.rng.choice(["", " x = 1\n", "\u2003é\x85", "  ", "y", X(w, {"strip": meth(short)}), None])))),
                 (T, "_get_object_traceback", w.fn("_get_object_traceback", lambda w: w.rng.choice([None, frames(w)]))))


def some_frames(w):
    return tuple(me(w) for _ in range(w.rng.randrange(4)))


def op(name, f, *fixed, **k):
    F.op(name, f, *fixed, outside=k.pop("outside", outside), self_=k.pop("self_", me), **k)


getter = lambda p: lambda o: p.fget(o)
other = lambda w: w.rng.choice([me(w)] * 9 + [w.some()])
S, D, Fr, Tb, Tr, Ts = T.Statistic, T.StatisticDiff, T.Frame, T.Traceback, T.Trace, T._Traces
op("formatSize", T._format_size, bytes_, boolish, self_=None, outside=lambda w: Patch(), weight=6)
op("statInit", S.__init__, some, number, number)
op("statHash", S.__hash__)
op("statEq", S.__eq__, other, weight=2)
op("statStr", S.__str__, weight=3)
op("statRepr", S.__repr__, weight=2)
op("statKey", S._sort_key)
op("diffInit", D.__init__, some, number, number, number, number)
op("diffHash", D.__hash__)
op("diffEq", D.__eq__, other, weight=2)
op("diffStr", D.__str__, weight=4)
op("diffRepr", D.__repr__, weight=3)
op("diffKey", D._sort_key, weight=2)


def group(w):
    pairs = lambda w: tuple(w.rng.choice([(w.some(), me(w))] * 30 + [(1,), (1, 2, 3), 5, None, "ab", X(w)]) for _ in range(w.rng.randrange(4)))
    return X(w, {"items": meth(lambda w: w.rng.choice([pairs(w)] * 9 + [w.some()])), "pop": meth(lambda w: w.rng.choice([None, me(w)]))})


op("compareStats", T._compare_grouped_stats, group, self_=lambda w, g: group(w), weight=5)
op("frameInit", Fr.__init__, frame)
op("frameFile", getter(Fr.filename))
op("frameLine", getter(Fr.lineno))
op("frameEq", Fr.__eq__, other)
op("frameLt", Fr.__lt__, other)
op("frameHash", Fr.__hash__)
op("frameStr", Fr.__str__)
op("frameRepr", Fr.__repr__)
end = lambda w: w.rng.choice([None, None, 0, 1, 2, 3, 4, -1, -2, -3, -4, True, 10 ** 30, -10 ** 30, "x", X(w)])
slices = lambda w: slice(end(w), end(w), w.rng.choice([None, None, 1, 2, -1, -2, 0, end(w)]))
index = lambda w: w.rng.choice([0, 1, 2, 3, -1, -2, -3, -4, True, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, None, "x", (1, 2), 1.5, 1.0, 0.0, float("nan"), b"x", bytearray(b"x"), {}, {1: 2}, U.lis(w), X(w), L.K.kinded(X, w), L.K.kinded(X, w), slices(w), slices(w), slices(w), slices(w), slices(w), slices(w)])
op("tbInit", Tb.__init__, frames, left=("total_nframe",), some={"total_nframe": some})
op("tbTotal", getter(Tb.total_nframe), weight=.5)
op("tbLen", Tb.__len__)
op("tbItem", Tb.__getitem__, index, weight=4)


def holder(f):
    """`in` for a text with a tuple on the left is a limit of the entry."""
    def g(w):
        x = f(w)
        return g(w) if type(x) is str else x
    return g


op("tbHas", Tb.__contains__, other, gives={"_frames": holder(frames)})
op("tbHash", Tb.__hash__)
op("tbEq", Tb.__eq__, other)
op("tbLt", Tb.__lt__, other)
op("tbStr", Tb.__str__, gives={})
op("tbRepr", Tb.__repr__, weight=2)


def framed(w, gives):
    o = me(w)
    object.__setattr__(o, "items_", lambda w: w.rng.choice([some_frames(w)] * 5 + [w.some()]))
    return o


op("tbFormat", Tb.format, self_=framed, left=("limit", "most_recent_first"), some={"limit": lambda w: w.rng.choice([None, 0, 1, 2, -1, -2, True, 10 ** 30, "x", X(w)]), "most_recent_first": boolish}, weight=5)
op("objTb", T.get_object_traceback, self_=lambda w, g: w.some())
op("trInit", Tr.__init__, trace)
op("trDomain", getter(Tr.domain))
op("trSize", getter(Tr.size))
op("trTb", getter(Tr.traceback), weight=2)
op("trEq", Tr.__eq__, other)
op("trHash", Tr.__hash__)
op("trStr", Tr.__str__)
op("trRepr", Tr.__repr__, weight=2)
op("tsInit", Ts.__init__, traces)
op("tsLen", Ts.__len__)
op("tsItem", Ts.__getitem__, index, weight=4)
op("tsHas", Ts.__contains__, other, gives={"_traces": holder(traces)})
op("tsEq", Ts.__eq__, other)
op("tsRepr", Ts.__repr__)



# ---- the filters
class Sifter(X, T.Filter):
    """An object that super() can be asked for"""


class Domains(X, T.DomainFilter):
    """The same"""


Sifter.__name__ = Domains.__name__ = "AnObject"
FILTER = {"inclusive": boolish, "_filename_pattern": some, "lineno": lambda w: w.rng.choice([None, 7, w.some()]), "all_frames": boolish, "domain": lambda w: w.rng.choice([None, 0, w.some()]), "_domain": some,
          "_match_traceback": meth(boolish)}


def bits(w):
    return w.rng.choice([True, True, False, False, 0, 1, 6, -1, -4, 10 ** 30, None, "x", X(w)])


def sifter(cls=Sifter):
    def make(w, gives):
        w.for_xor = cls is Domains
        return cls(w, {**FILTER, "_match_frame_impl": meth(bits if gives else boolish), "_match_frame": meth(boolish)})
    return make


line_no = lambda w: w.rng.choice([1, 7, None, w.some()])
op("normName", T._normalize_filename, some, self_=None)
op("baseInit", T.BaseFilter.__init__, some, weight=.5, outside=lambda w: Patch())
op("baseMatch", T.BaseFilter._match, some, weight=.2)
op("filterInit", T.Filter.__init__, some, some, left=("lineno", "all_frames", "domain"), some=dict.fromkeys(("lineno", "all_frames", "domain"), some), self_=sifter())
op("filterPattern", getter(T.Filter.filename_pattern), weight=.5, self_=sifter())
op("matchImpl", T.Filter._match_frame_impl, some, line_no, self_=sifter(), weight=2)
op("matchFrame", T.Filter._match_frame, some, line_no, self_=lambda w, g: sifter()(w, True), weight=2)
op("matchTb", T.Filter._match_traceback, frames, self_=sifter(), weight=4)
op("filterMatch", T.Filter._match, trace, self_=sifter(), weight=4)
op("domInit", T.DomainFilter.__init__, some, some, self_=sifter(Domains))
op("domGet", getter(T.DomainFilter.domain), weight=.5, self_=sifter(Domains))
op("domMatch", T.DomainFilter._match, trace, self_=sifter(Domains), weight=2)

# ---- the snapshots
class Key(X):
    """A Traceback, whose hash and == are asked; its hash stays the same, which is a limit of the entry."""

    def __hash__(self):
        return self.w.call("hash", (self,), {}, lambda w: [0, 1, 1, 2, 5][object.__getattribute__(self, "n") % 5], [TypeError, KeyError])

    __eq__ = two("==")


class Shot(X):
    """self of _group_by, which makes its dicts before the second truth of cumulative and the reading of traces"""

    def __getattribute__(self, n):
        if n == "traces" and self.w.made is None:
            self.w.made = len(self.w.log) - self.w.asked
        return super().__getattribute__(n)


Key.__name__ = Shot.__name__ = "AnObject"
Key.__qualname__ = "AKey"
old_hash = L.K.hash_of
L.K.hash_of = lambda x: None if type(x) is Key else old_hash(x)     # the table of the names of the classes asks no hash of these
FEW = ["a.py", "a.py", "b.py", "é"]
real_frame = lambda w: w.rng.choice([(w.rng.choice(FEW), w.rng.choice([1, 1, 2, True, 1.0, 2.0]))] * 40 + [(X(w), 1), (), "a", 5, None, Lis(["a.py", 1]), X(w), L.K.bad_hash(X, w)])


def real_trace(w):
    r = w.rng
    tb = r.choice([tuple(real_frame(w) for _ in range(r.choice([1, 1, 1, 2, 2, 3, 0])))] * 40 + [None, 5, "ab", X(w), Lis([real_frame(w)]), L.K.bad_hash(X, w)])
    t = (r.choice([0, 1]), r.choice([1, 8, 100, number(w)]), tb, 1)
    return r.choice([t] * 40 + [t[:3], t + (1,), None, "abcd", X(w)])


def kept(f):
    """The same few members come again."""
    def g(w):
        l = [f(w) for _ in range(w.rng.randrange(1, 4))]
        return tuple(w.rng.choice(l) for _ in range(w.rng.randrange(6)))
    return g


real_traces = lambda w: w.rng.choice([kept(real_trace)(w)] * 15 + [None, 5, X(w)])
one_filter = lambda w: w.rng.choice([X(w, {"_match": meth(boolish), "inclusive": boolish})] * 20 + [None, 5])
sieve = lambda w: w.rng.choice([tuple(one_filter(w) for _ in range(w.rng.randrange(4)))] * 9 + [w.some(), None, 5, X(w)])
some_sum = lambda w: w.rng.choice([1, 8, 2 ** 70, True, None, "x", X(w)])


def shot(w, gives={}):
    return Shot(w, {"traces": lambda w: X(w, {"_traces": gives.get("_traces", lambda w: w.rng.choice([real_traces(w), U.with_w(Lis(kept(real_trace)(w)), w), X(w, {"copy": meth()})]))}), "traceback_limit": some, "_filter_trace": meth(boolish),
                    "_group_by": meth(lambda w: X(w, {"values": meth()}))})


def grouping(w, gives):
    return shot(w, {"_traces": real_traces})


def cumulative(w):
    x = w.rng.choice([True, True, False, False, 1, 0, None, X(w), X(w)])
    w.asked = isinstance(x, X)
    return x


World.asked = 0
SORTED = lambda w: X(w, {"sort": meth()})


def with_file(w):
    return Patch((T, "open", w.fn("open", lambda w: Ctx(w), [OSError])), (T, "pickle", NS(dump=w.fn("pickle.dump"), load=w.fn("pickle.load"), HIGHEST_PROTOCOL=Token("pickle.HIGHEST_PROTOCOL"))))


class Ctx(X):
    __enter__ = lambda self: self.w.call("__enter__", (self,))
    __exit__ = lambda self, *a: self.w.call("__exit__", (self, *a), {}, boolish)


Ctx.__name__ = "AnObject"


def snap_outside(w):
    stat, diff = Class(w, "Statistic", lambda w: X(w, {"size": some_sum, "count": some_sum})), Class(w, "StatisticDiff")
    stat._sort_key, diff._sort_key = Token("Statistic._sort_key"), Token("StatisticDiff._sort_key")
    return Patch((T, "_Traces", Class(w, "_Traces")), (T, "Snapshot", Class(w, "Snapshot")), (T, "isinstance", isinstance_(w)), (T, "Traceback", Class(w, "Traceback", lambda w: Key(w))), (T, "Statistic", stat), (T, "StatisticDiff", diff),
                 (T, "list", w.fn("list", SORTED)), (T, "_compare_grouped_stats", w.fn("_compare_grouped_stats", SORTED)), (T, "is_tracing", w.fn("is_tracing", boolish)), (T, "_get_traces", w.fn("_get_traces")),
                 (T, "get_traceback_limit", w.fn("get_traceback_limit")))


Sn = T.Snapshot
KEYS = ["traceback", "traceback", "lineno", "lineno", "lineno", "filename", "filename", "filename"]
class KeyTuple(L.K.Tuples):
    """An instance of a subclass of tuple whose == is asked; `%` takes its members"""
    __eq__ = lambda self, other: self.w.call("==", (self, other), {}, lambda w: w.rng.choice([True, True, False, 0, 0.0, X(w)]), [TypeError])
    __hash__ = tuple.__hash__
    __repr__ = lambda self: self.w.call("repr", (self,), {}, short_text)


class Shown(tuple):
    """A tuple whose text is asked, as the entry says of a value that is no object but has members"""
    __repr__ = KeyTuple.__repr__


class Flt(float):
    """A float likewise"""
    __repr__ = KeyTuple.__repr__


Shown.__name__ = Shown.__qualname__ = "tuple"
Flt.__name__ = Flt.__qualname__ = "float"
Shown.__module__ = Flt.__module__ = "builtins"
short_text = lambda w: w.rng.choice(["", "x", "é"])
KeyTuple.__name__ = "AnObject"
key_tuple = lambda w: KeyTuple(w, tuple(w.some() for _ in range(w.rng.choice([0, 1, 1, 1, 2, 3]))))
key_type = lambda w: w.rng.choice(KEYS * 4 + ["", "é'", "Lineno", None, 5, U.with_w(Flt(1.5), w), U.with_w(Shown(), w), U.with_w(Shown(("lineno",)), w), X(w), X(w), X(w), *[key_tuple(w)] * 4])
few_bad = (0, 0, 0, .01, .03)
op("snapInit", Sn.__init__, some, some, self_=lambda w, g: X(w), outside=snap_outside)
op("dump", Sn.dump, some, self_=lambda w, g: X(w), outside=with_file, bad=(0, .1, .3))
op("load", Sn.load, some, self_=None, outside=with_file, bad=(0, .1, .3))
op("filterTrace", Sn._filter_trace, sieve, sieve, some, self_=lambda w, g: X(w), weight=4, bad=few_bad)
op("filterTraces", Sn.filter_traces, sieve, self_=lambda w, g: shot(w), weight=5, outside=snap_outside, bad=few_bad)
op("groupBy", Sn._group_by, key_type, cumulative, self_=grouping, weight=14, outside=snap_outside, bad=few_bad)
op("statistics", Sn.statistics, some, left=("cumulative",), some={"cumulative": some}, self_=lambda w, g: shot(w), weight=1.5, outside=snap_outside)
op("compareTo", Sn.compare_to, lambda w: shot(w), some, left=("cumulative",), some={"cumulative": some}, self_=lambda w, g: shot(w), weight=1.5, outside=snap_outside)
op("takeSnapshot", T.take_snapshot, self_=None, outside=snap_outside)

U.OPS.clear()
U.OPS.update(F.OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "tracemalloc.run"
    return c


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
