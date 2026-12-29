"""Lib/shelve.py, in the way of textlibs_ftplib.py: its functions run unchanged, and the dict-like object, the two functions for the values,
the other methods of self and the questions to an object are calls that are written down and answered at random. No file is opened.

The cache is a dict of the module itself. A call may change it in place or put another dict there; the state has the pairs of both.
"""

import collections
import importlib.util
import shelve
import sys
import types

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

SPEC = importlib.util.spec_from_file_location("shelve_again", shelve.__file__)
V = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(V)
old_val = F.val
thing, known = I.thing, I.known
SEEN = collections.Counter()


def val(x):
    if V.Shelf in type(x).__mro__:  # issubclass would ask each subclass that was made here
        return {"m": "self"}
    if x is V.dumps or x is V.loads:
        return {"m": x.__name__}
    if isinstance(x, KeyError) and not hasattr(x, "known"):
        return [[k.__name__ for k in type(x).__mro__], ""]
    return old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = val


def method(name, give=None, exc=None):
    return lambda self, *a, **k: self.w.call(name, (self, *a), k, give or thing, exc)


def raw(w):
    r = w.rng
    return r.choice([b"a", b"", b"\xc3\xa9", b"\xe9", b"a\xff", b"\xe2\x82", b"\xed\xa0\x80", b"\xf0\x9f\x98\x80", bytearray(b"b"), "a", None, 5, ["a"]]) if r.random() < .85 else thing(w)


def keys(w):
    r = w.rng
    k = r.random()
    l = [raw(w) for _ in range(r.randrange(5))]
    return l if k < .5 else tuple(l) if k < .6 else r.choice([None, 5, b"ab", "ab", {b"a": 1}, bytearray(b"a")]) if k < .7 else Many(w)


def pair(w):
    r = w.rng
    k = r.random()
    return (raw(w), thing(w)) if k < .85 else r.choice([(), (b"a",), [b"a", b"x"], (b"a", 1, 2), None, 5, "ab", b"ab", {}]) if k < .95 else thing(w)


I.It.decode = X.Asked.decode = M.Thing.decode = property(lambda self: self.w.call(".decode", (self,), {}, F.wrapper, [AttributeError]))


class Steps(X.Steps):
    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, w.ends
        try:
            return w.call("next", (self,), {}, raw, [StopIteration])
        finally:
            w.bad = bad


class Many(I.It):
    """What keys() gives, as an object"""
    __iter__ = method("iter", Steps)


class Db(I.It):
    """The dict-like object, of which all is asked"""
    keys, close, sync, reorganize, clear = method("keys", keys), method("close", None, [AttributeError, OSError]), method("sync"), method("reorganize"), method("clear")
    set_location, previous, first, last, __next__ = (method(n, pair, [KeyError]) for n in ("set_location", "previous", "first", "last", "next"))
    __len__ = method("len", lambda w: w.rng.randrange(9))
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, lambda w: w.rng.random() < .6)
    __getitem__ = method("[]", thing, [KeyError])
    __setitem__, __delitem__ = method("[]="), method("del []", None, [KeyError])


class Function(I.It):
    """serializer and deserializer"""
    __call__ = method("call")


class Key(I.It):
    """A key of the cache; the test itself may hash it without a call"""
    __hash__ = lambda self: I.It.__hash__(self) if self.w.hashes else 10 ** 6 + self.n


def key(w):
    r = w.rng
    return r.choice(["a", "a", "b", "é", "", "\ud800", "\u20ac"]) if r.random() < .75 else r.choice([None, 1, True, 0, b"a", ("a",), ["a"], {}, bytearray(b"a"), I.Word(w, "a"), I.Word(w, "b")]) if r.random() < .6 else Key(w) if r.random() < .5 else type(r.choice(I.NAMES), (Key,), {})(w)


def cache(w):
    r = w.rng
    old, w.hashes = w.hashes, False
    d = {}
    for _ in range(r.choice([0, 1, 2, 2, 3])):
        k = r.choice(["a", "a", "b", "é", "", 1, None, b"a", ("a",)]) if r.random() < .93 else I.Word(w, r.choice("ab")) if r.random() < .6 else Key(w)
        d[k] = thing(w)
    w.hashes = old
    return d


def again(w, o):
    """The cache with the same keys and other values, or another one"""
    d = vars(o).get("cache")
    if type(d) is not dict or w.rng.random() < .4:
        return cache(w)
    old, w.hashes = w.hashes, False
    d = {k: thing(w) if w.rng.random() < .5 else v for k, v in d.items()}
    w.hashes = old
    return d


FUNCTION = lambda w: Function(w) if w.rng.random() < .93 else known(w)
CODING = lambda w: w.rng.choice(["utf-8", "utf-8", "latin-1", "ascii", I.spelled(w), I.spelled(w)]) if w.rng.random() < .93 else w.rng.choice([None, 5, b"utf-8", ["utf-8"]])
STATE = {"dict": Db, "_protocol": lambda w: w.rng.choice([5, 0, None, "x"]), "writeback": X.truth, "cache": cache, "keyencoding": CODING, "serializer": FUNCTION, "deserializer": FUNCTION}
KEPT = list(STATE)


def exchange(w, o, new):
    """Another dict takes the place of the cache; what has loaded the old one goes on with it"""
    i = len(w.formers) + 1
    name = "the former self.cache %s" % (w.which if type(w.which) is int else "")
    w.formers.append((name, o.cache))
    w.more += [["the dict self.cache", val(i)], [name, val(o.cache)]]
    w.which = i


class Own:
    """What is the same in the three classes under test"""

    def __setattr__(self, n, v):
        w = X.NOW[0]
        if n == "cache":
            if sys._getframe(1).f_code.co_filename == V.__file__:
                w.which = types.SimpleNamespace  # one that the module has made
            elif "cache" in vars(self):
                if w.rng.random() < .5:
                    old, w.hashes = w.hashes, False
                    v = dict(v)
                    self.cache.clear()
                    self.cache.update(v)
                    w.hashes = old
                    return
                exchange(w, self, v)
        object.__setattr__(self, n, v)

    __del__ = lambda self: None
    sync, close = I.called("sync"), I.called("close")
    __getitem__, __setitem__ = I.called("__getitem__"), I.called("__setitem__")


class World(M.World):
    def gives(self, o, n, a, k):
        return self.call("self." + n, a, k, thing, [KeyError, ValueError, OSError])


none = lambda w: []
KEY = lambda w: [key(w)]
WAY = [("protocol", lambda w: w.rng.choice([None, 0, 4, 5, "x"])), ("writeback", X.truth)]
TWO = [("serializer", lambda w: None if w.rng.random() < .3 else thing(w)), ("deserializer", lambda w: None if w.rng.random() < .3 else thing(w))]
NAME = lambda w: [w.rng.choice(["f", "", None, 5, b"f"]) if w.rng.random() < .8 else thing(w)]
FLAG = ("flag", lambda w: w.rng.choice(["r", "w", "c", "n", None, 5]))
S, B, D = V.Shelf, V.BsdDbShelf, V.DbfilenameShelf
OPS = {"closed": (V._ClosedDict, None, lambda w: [thing(w) for _ in range(w.rng.randrange(4))], []), "closedRepr": (V._ClosedDict, "__repr__", none, []),
       "init": (S, "__init__", lambda w: [Db(w)], [*WAY, ("keyencoding", CODING), *TWO]), "bsdInit": (B, "__init__", lambda w: [Db(w)], [*WAY, ("keyencoding", CODING), *TWO]),
       "enter": (S, "__enter__", none, []), "iter": (S, "__iter__", none, []), "len": (S, "__len__", none, []), "contains": (S, "__contains__", KEY, []), "get": (S, "get", KEY, [("default", thing)]),
       "getitem": (S, "__getitem__", KEY, []), "setitem": (S, "__setitem__", lambda w: [key(w), thing(w)], []), "delitem": (S, "__delitem__", KEY, []),
       "exit": (S, "__exit__", lambda w: [thing(w) for _ in range(3)], []), "close": (S, "close", none, []), "del": (S, "__del__", none, []), "sync": (S, "sync", none, []), "reorganize": (S, "reorganize", none, []),
       "set_location": (B, "set_location", KEY, []), **{n: (B, n, none, []) for n in ("next", "previous", "first", "last")},
       "fileInit": (D, "__init__", NAME, [FLAG, *WAY, *TWO]), "clear": (D, "clear", none, []), "open": (None, V.open, NAME, [FLAG, *WAY, *TWO])}
WEIGHTS = {"getitem": 12, "setitem": 10, "delitem": 10, "sync": 14, "close": 6, "iter": 7, "closedRepr": 1, "enter": 1, "exit": 2, "closed": 2, "set_location": 4}
CHOICES = [o for o in OPS for _ in range(WEIGHTS.get(o, 3))]
RECORDS = {"next", "previous", "first", "last"}


def loop(w, g):
    """All that a loop over the generator does; what the loop raises goes into it"""
    while True:
        try:
            v = next(g)
        except StopIteration:
            return None
        try:
            w.call("yield", (v,), {}, None)
        except BaseException as e:
            g.throw(e)


def gen_case(rng):
    op = rng.choice(CHOICES)
    cls, f, args, options = OPS[op]
    sys.set_int_max_str_digits(0)
    w = X.NOW[0] = World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    o, attrs = None, []
    if cls is V._ClosedDict:
        o = cls()
        f = f or rng.choice(["closed", "__iter__", "__len__", "__getitem__", "__setitem__", "__delitem__", "keys"])
    elif cls:
        base = M.subclass(w, cls)
        c = type(base.__name__, (Own, cls), {})
        o = c.__new__(c)
        object.__setattr__(o, "w", w)
        if not f == "__init__":
            for n in KEPT:
                if M.there(w, o, .8 if op == "del" and n == "writeback" else .97):
                    object.__setattr__(o, n, None if n == "dict" and op == "close" and rng.random() < .1 else STATE[n](w))
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
    a = args(w)
    left = [None if rng.random() < .4 else [g(w)] for _, g in options]
    kw = {n: x[0] for (n, _), x in zip(options, left) if x}
    if o is not None and cls is not V._ClosedDict and f != "__init__" and rng.random() < .35:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, again(w, o) if n == "cache" else STATE[n](w)))("cache" if rng.random() < .5 else rng.choice(KEPT))])]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    is_there = w.fn("hasattr", lambda w: rng.random() < .7)
    names = [(V, "hasattr", lambda x, n: hasattr(x, n) if x is o else is_there(x, n)), (V, "_ClosedDict", w.fn("_ClosedDict", thing)), (V, "DbfilenameShelf", w.fn("DbfilenameShelf", thing))]
    dbm = sys.modules.get("dbm")
    sys.modules["dbm"] = types.SimpleNamespace(open=w.fn("dbm.open", Db, [OSError]))
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            x = f(*a, **kw) if cls is None else getattr(cls, f)(o, *a, **kw)
            if op == "iter":
                assert not w.log  # a generator does nothing before it is asked
                x = loop(w, x)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
        if dbm is None:
            del sys.modules["dbm"]
        else:
            sys.modules["dbm"] = dbm
    last = dict(w.formers)
    which = None if w.which is None else [val(w.which)] if type(w.which) is int else [{"m": "a new dict"}]
    now = [[val(vars(o)[n])] if cls not in (None, V._ClosedDict) and n in vars(o) else None for n in KEPT] + [which] + [[val(d)] for d in last.values()]
    if op in RECORDS:
        op, given = "record", [op]
    return {"mod": "textlibs", "fn": "sv.run", "op": "init" if op == "bsdInit" else op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in KEPT] + ["the dict self.cache", *last], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
