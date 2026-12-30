"""Differential test of Lib/wsgiref/headers.py, util.py and types.py.

    python3 difftest/textlibs_wsgimod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_wsgiref.py: each function runs as it is with objects of the test, whose attributes, methods and operators the outside gives.
"""

import sys
import types
from wsgiref import headers as HD, types as TY, util as UT

import common
import textlibs_wsgiref as W
from textlibs_wsgiref import F, K, L, M, NS, P, S, U, Deaf, Patch, X, boolish, flt, meth, some

F.OPS.clear()
F.WEIGHTS.clear()
HE = HD.Headers
before = U.val


def sided(name):
    """== or !=, with the name of the header, which the first call gave, as the right side"""
    def f(self, other):
        return self.w.call(name, (other, self) if self is self.w.right else (self, other), {}, boolish, [TypeError])
    return f


class Methods:
    """The methods of a value and == and != are asked of the outside."""
    __eq__, __ne__, __hash__ = sided("=="), sided("!="), None

    def __getattribute__(self, n):
        if n.startswith("_") or n in ("w", "n"):
            return super().__getattribute__(n)
        return self.w.call("getattr", (self, n), {}, meth(F.text), [AttributeError])


class Asked(S.Shown, Methods):
    """So are the text and the repr of a container."""


class Held(Asked, list):
    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v))


BOX = {c: type(c.__name__, (Asked, c), {"__module__": "builtins"}) for c in (tuple, dict)}
BOX.update({c: type(c.__name__, (Methods, c), {"__module__": "builtins"}) for c in (bytes, bytearray)})
BOX[list] = Held
real = type("float", (Methods, F.Flt), {"__module__": "builtins"})
flt = lambda w, x: U.with_w(real(x), w)
Loose = type("AnObject", (X,), {"__eq__": sided("=="), "__ne__": sided("!="), "__hash__": object.__hash__})

Held.__name__ = "list"
box = lambda w, x: U.with_w(BOX[type(x)](x), w)


class Sub(Methods, K.Texts):
    """An instance of a subclass of str, whose methods and length are asked"""
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(3))
    __str__ = lambda self: self.w.call("str", (self,), {}, F.text)


Sub.__name__ = "Texts"
GIVEN = {}      # the real lists that the test gives


SETS = {}


class SetMark:
    """What the model sees of a set: that it is one"""


class Bag(set):
    """An instance of a subclass of set"""


def a_set(w):
    w.n += 1
    x = w.rng.choice([set, Bag])(w.rng.choice([(), ("te",), ("te", "x")]))
    w.kinds[w.n], SETS[id(x)] = (x, SetMark), (w.n, x)
    return x


def val(x):
    if id(x) in SETS:
        return {"o": SETS[id(x)][0]}
    if type(x) is real:
        return before(float.__pos__(x))
    if type(x) is Held or type(x) is list and id(x) in GIVEN:
        return {"d": {"d": [val(v) for v in x]}}
    if type(x) is BOX[tuple]:
        return [val(v) for v in x]
    if type(x) is Asked:
        return before(str.__str__(x))
    if type(x) is BOX[dict]:
        return before(dict(dict.items(x)))
    if type(x) in (BOX[bytes], BOX[bytearray]):
        return before(type(x).__mro__[2](memoryview(x)))
    return before(x)


U.val = U.P.val = F.B.val = M.val = val


class World(W.World):
    op, right = "", None

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        more = self.more
        self.more = lambda: {n: [[[{"d": [{"m": "set"}, ""]}] if c == [{"m": "SetMark"}] else c for c in k] for k in l] if n == "kinds" else l for n, l in more().items()}

    def call(self, name, args=(), kw={}, give=None, exc=None):
        for x in args:
            if type(x) is list and id(x) not in GIVEN:
                self.named(x)
        r = super().call(name, args, kw, give, exc)
        if "name" in kw and self.op in ("getAll", "hGet", "hDel"):
            self.right = r
        return r

    def born(self, x):
        if self.op == "readEnv" and type(x) is dict:
            U.NEW[id(x)] = 1, 0, x
        return self.named(x) if type(x) is list and id(x) not in GIVEN else x


U.World = World


class Self(X):
    """self; `self.__class__` in a body is a call too."""

    def __getattribute__(self, n):
        if n == "__class__":
            if sys._getframe(1).f_code.co_filename == HD.__file__:
                return self.w.call("getattr", (self, n), {}, lambda w: Loose(w, {"__name__": lambda w: w.rng.choice(["C", "é", w.some(), box(w, (1,)), box(w, b"x")])}), [AttributeError])
            return Self
        return super().__getattribute__(n)


Self.__name__ = "AnObject"
word = lambda w: w.rng.choice(["a", "A", "b", "B", "X-Y", "", "é", "É", "a b", "\u0130", "a_b"])
thing = lambda w: w.rng.choice([*[word(w)] * 14, None, 5, True, 10 ** 4300, flt(w, 1.0), Loose(w), Loose(w), Sub(w, "a"), box(w, ("a", 1)), box(w, ()), box(w, ["a"]), box(w, {}), box(w, b"a"), box(w, bytearray())])
lows = lambda w: Loose(w, {"lower": meth(lambda w: w.rng.choice(["a", "b", Loose(w), None]))})
name = lambda w: w.rng.choice([*[word(w)] * 8, lows(w), None, 5, Sub(w, "a"), box(w, b"a")])


def known(l):
    GIVEN[id(l)] = l
    return l


def pair(w):
    r = w.rng
    k = lows(w) if r.random() < .1 else thing(w)
    o = w.op
    b = box if o == "hStr" else lambda w, x: known(x) if type(x) is list else x
    return r.choice([(k, thing(w))] * 16 + [b(w, [k, thing(w)]), b(w, [k, thing(w)]), b(w, [k]), b(w, []), b(w, [k, 1, 2]), b(w, (k,)), b(w, ()), b(w, (k, 1, 2)), b(w, (k, 1, 2, 3)), "ab", "a", "", "abc", None, 5, *([b"ab", b"", bytearray(b"a")] if o in ("getAll", "hDel", "hStr") else []), *([] if o in ("getAll", "hDel") else [b(w, {}), b(w, {0: "a", 1: "b"})]), *([flt(w, 1.0)] if o == "hStr" else []), Loose(w, items=thing), *([K.Tuples(w, (k, "x")), K.Tuples(w, ()), K.Tuples(w, (1, 2, 3))] if w.op == "hStr" else [])])


table = lambda w: w.rng.choice([*([{}, F.Flt(1.5), b"ab", bytearray(b"ab")] if w.op == "itemsM" else []), box(w, [pair(w) for _ in range(w.rng.choice([0, 1, 2, 3, 3, 4]))])] * 14 + [None, box(w, ()), box(w, (("a", "b"),)), "ab", "", 5, Loose(w), Loose(w)])
ATTRS = {"_headers": table, "get": meth(lambda w: w.rng.choice([None, None, None, "", "x", Loose(w)])), "_convert_string_type": lambda w: Loose(w, {}, lambda w: w.rng.choice(["a", "b", "a", "b", "a_b_", thing(w)]))}
me = lambda w, gives={}: Self(w, {**ATTRS, **{n: g for n, g in gives.items() if n not in W.ATTRS and n not in F.B.ATTRS}})


def out(w):
    w.read = Deaf()
    return Patch((HD, "_formatparam", w.fn("_formatparam", lambda w: w.rng.choice(["a=\"b\"", "x", "é", thing(w)]))) if w.op == "hAdd" else (HD, "K_", 0))


def op(name, f, *fixed, **k):
    def outside(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .05), "self_": me, **k})


def convert(self, value, name):
    return HE._convert_string_type(self, value, name=name)


def real_list(w):
    l = w.rng.choice([[pair(w) for _ in range(w.rng.randrange(4))]] * 6 + [None, (), "ab", Loose(w), {}, box(w, (("a", "b"),))])
    return known(l) if type(l) is list else l


chars = lambda w: "".join(w.rng.choice(["a", "b", '"', "\\", " ", "=", "é", "\t", "/", "?", "[", "]", ":", ";", ",", "@", "(", ")", "<", ">", "\n", "-", "\ud800"]) for _ in range(w.rng.randrange(5)))
param = lambda w: w.rng.choice([*[chars(w)] * 8, None, 5, Loose(w), Loose(w, {"replace": meth(lambda w: Loose(w, {"replace": meth(some)}))}), Sub(w, "a b"), Sub(w, "a"), Sub(w, ""), box(w, b"a"), box(w, b""), box(w, bytearray()), box(w, ()), box(w, ("a",)), box(w, ["a"])])
op("formatM", HD._formatparam, thing, left=("value", "quote"), some={"value": param, "quote": boolish}, self_=None, weight=5)
op("headInit", HE.__init__, left=("headers",), some={"headers": real_list}, weight=5)
op("convertH", convert, lambda w: w.rng.choice([thing(w), *["".join(w.rng.choice("a\tb\x00\x1f \x7f\x80\n\xa0é") for _ in range(w.rng.randrange(4)))] * 6]), boolish, weight=4)
op("hLen", HE.__len__)
op("hItem", HE.__getitem__, thing, weight=.5)
op("hHas", HE.__contains__, thing)
op("getAll", HE.get_all, name, weight=4)
op("hGet", HE.get, name, left=("default",), some={"default": some}, weight=4)
op("keysM", HE.keys, weight=2)
op("valuesM", HE.values, weight=2)
op("itemsM", HE.items, weight=2)
op("hRepr", HE.__repr__, weight=2, self_=lambda w, gives={}: me(w, gives) if w.rng.random() < .8 else w.rng.choice([None, 5, True, "x", "", 10 ** 4300]))
op("hStr", HE.__str__, weight=6)
op("hBytes", HE.__bytes__, weight=1)
op("hSet", HE.__setitem__, thing, thing, weight=3)
op("hDel", HE.__delitem__, name, weight=4)
op("hDefault", HE.setdefault, thing, thing, weight=3)


def add_op(w):
    n = w.rng.randrange(4)
    ks = w.rng.sample(["a", "a_b", "__", "é", "", "x y"], n)
    f = lambda self, a, v, *l: HE.add_header(self, a, v, **dict(l))
    F.op("hAdd", f, thing, thing, *[(lambda k: lambda w: (k, thing(w)))(k) for k in ks], outside=lambda w: (setattr(w, "op", "hAdd"), out(w))[1], bad=(0, 0, 0, .02, .05), self_=me)
    made = F.OPS.pop("hAdd")
    F.OPS["hAdd"] = add_op
    return made(w)


F.OPS["hAdd"], F.WEIGHTS["hAdd"] = add_op, 6



# util.py, types.py, and the two functions of handlers.py
class Env(X):
    """An environ of the outside; what it holds for a key is mostly the same at each reading."""

    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, lambda w: held(w, k), [KeyError])

    def __contains__(self, k):
        return self.w.call("in", (k, self), {}, boolish)


Env.__name__ = "AnObject"
VALUES = {"wsgi.url_scheme": ["http", "https", "http", "https", "ftp"], "HTTP_HOST": ["h", "h:80", "", None], "SERVER_NAME": ["s", "é"], "SERVER_PORT": ["80", "443", "8080", 80, ""], "SCRIPT_NAME": ["", "/s", "/s/", "/", "s", None],
          "PATH_INFO": ["", "/", "/a", "/a/b", "//a//b", "/./a", "/.", "/a/", "a", ".", "/a/./b/../", "./.", "/é", "///", "a//", "/ /x"], "QUERY_STRING": ["", "a=b", None], "HTTPS": ["on", "yes", "1", "off", "ON", "", None]}
odds = lambda w: w.rng.choice([None, 5, True, "x", "", Loose(w), Loose(w), ("a", 1), (), known(["a"]), {}, b"a/", bytearray(b"/"), F.Flt(1.5), 10 ** 400])


def compared(w, x):
    """x, whose == with a text is asked when it is a container or a float"""
    return box(w, x) if type(x) in BOX else flt(w, x) if type(x) is F.Flt else x


def held(w, k):
    v = w.rng.choice(VALUES.get(k, ["x"])) if w.rng.random() < .9 else compared(w, odds(w)) if k in ("HTTPS", "wsgi.url_scheme", "SERVER_PORT") else (odds(w) if k != "PATH_INFO" or w.op != "shiftM" else w.rng.choice([None, 5, True, ("a",), (), known(["a"]), {}, b"a/", bytearray(b"/"), bytearray(), F.Flt(1.5), *[F.L.K.Texts(w, w.rng.choice(["/a/b", "", "/", "a", "//a/", "/./é", "/."]))] * 9]))
    return w.keep.setdefault(k, v) if w.rng.random() < .9 else v


class Get(X):
    """environ.get and environ.setdefault"""

    def __call__(self, /, *a, **k):
        return self.w.call("()", (self, *a), k, lambda w: held(w, a[0]))


Get.__name__ = "AnObject"


def environ(w):
    if w.rng.random() < .06:
        return w.rng.choice([None, 5, True, "x"])
    w.keep = {}
    return Env(w, {"get": lambda w: Get(w), "setdefault": lambda w: Get(w)})


def util_out(w):
    w.read = Deaf()
    quoted = lambda w: w.rng.choice(["/q", "/", "", "q/x", "%C3%A9"] * 3 + [odds(w)])
    parse = M.Class(w, "urllib.parse")
    parse.quote = w.fn("quote", quoted, [TypeError, UnicodeEncodeError])
    io_ = M.Class(w, "io")
    io_.BytesIO, io_.StringIO = w.fn("BytesIO"), w.fn("StringIO")
    names = [("posixpath", NS(normpath=w.fn("posixpath.normpath", lambda w: w.rng.choice(["/s", "/s/", "/", "//", ".", "", "/s/a", "s"] * 2 + [w.rng.choice([None, 5, Loose(w), Loose(w)])]))))]
    if w.op != "guessM":
        names.append(("guess_scheme", w.fn("guess_scheme")))
    if w.op != "appUri":
        names.append(("application_uri", w.fn("application_uri", lambda w: w.rng.choice(["http://h/", "http://h/s", ""] * 5 + [odds(w)]))))
    return Patch(*((UT, n, v) for n, v in names), F.importing(w, "io" if w.op == "setupTest" else "urllib.parse", lambda w: io_ if w.op == "setupTest" else parse))


few = (0, 0, 0, .02, .05)
uop = lambda name, f, *fixed, **k: op_with(util_out, name, f, *fixed, **{"self_": None, "bad": few, **k})


def op_with(patch, name, f, *fixed, **k):
    F.op(name, f, *fixed, **{"outside": lambda w: (setattr(w, "op", name), patch(w))[1], **k})


FW = UT.FileWrapper
wrap = lambda w, gives={}: X(w, {"filelike": lambda w: w.rng.choice([X(w, {"read": meth(lambda w: w.rng.choice([box(w, b"ab"), box(w, b""), odds(w)]))})] * 9 + [None, "x"]), "blksize": some})
file_ = lambda w: w.rng.choice([X(w), X(w), X(w), X(w), None, 5, "x"])
uop("wrapInit", FW.__init__, file_, left=("blksize",), some={"blksize": some}, self_=wrap, weight=2, bad=(0, .1, .3))
uop("wrapIter", FW.__iter__, self_=wrap, weight=.3)
uop("wrapNext", FW.__next__, self_=wrap, weight=2)
uop("guessM", UT.guess_scheme, environ, weight=2)
uop("appUri", UT.application_uri, environ, weight=8)
uop("reqUri", UT.request_uri, environ, left=("include_query",), some={"include_query": boolish}, weight=8)
uop("shiftM", UT.shift_path_info, environ, weight=10)
uop("setupTest", UT.setup_testing_defaults, environ, weight=6)
uop("hopM", UT.is_hop_by_hop, lambda w: w.rng.choice([w.rng.choice(["Connection", "keep-alive", "TE", "te", "Trailers", "Upgrade", "UPGRADE-x", "", "x", "Proxy-Authenticate", "Proxy-Authorization", "Transfer-Encoding", "proxy", "\u212aeep-alive"]), None, 5,
                                                     X(w, {"lower": meth(lambda w: w.rng.choice(["te", "upgrade", "x", None, 5, F.Flt(1.0), K.Texts(w, "te"), ("te",), K.bad_hash(X, w), K.bad_hash(K.Texts, w, "te"), (1, K.bad_hash(X, w)), known(["te"]), {}, bytearray(b"te"), b"te", X(w), a_set(w), a_set(w), (1, a_set(w))]))})]), weight=5)
STUBS = {TY.StartResponse.__call__: (2, 1), TY.InputStream.read: (0, 1), TY.InputStream.readline: (0, 1), TY.InputStream.readlines: (0, 1), TY.InputStream.__iter__: (0, 0), TY.ErrorStream.flush: (0, 0), TY.ErrorStream.write: (1, 0),
         TY.ErrorStream.writelines: (1, 0), TY._Readable.read: (0, 1), TY.FileWrapper.__call__: (1, 1)}
for i, (f, (n, more)) in enumerate(STUBS.items()):
    for k in range(more + 1):
        uop("stub%d%d" % (i, k), f, *[some] * (1 + n + k), weight=.1)
H = W.H
number = lambda w: w.rng.choice([0, 1, 2, 5, 6, 7, 9, 10, 11, 12, 13, 59, 60, 99, -1, -7, -8, 100, 999, 1970, 12345, True, -13, -14, 10 ** 4300])
gm = lambda w: tuple(w.rng.choice([w.rng.randrange(1, 7), number(w)]) for _ in range(9)) if w.rng.random() < .8 else w.rng.choice([(1970, 1, 1, 0, 0, 0, 3, 1, 0), (2026, 12, 31, 23, 59, 59, 3, 365, 0), (1, 2), (), None, 5, "abc", (1,) * 10])
op_with(lambda w: (setattr(w, "read", Deaf()), Patch((H, "time", NS(gmtime=w.fn("time.gmtime", gm, [OverflowError, OSError])))))[1], "dateM", H.format_date_time, some, self_=None, bad=few, weight=4)


class Made(dict):
    pass


class Platform:
    """The module sys: its platform is read for each value that is decoded."""

    def __init__(self, w):
        self.w, self.getfilesystemencoding = w, w.fn("sys.getfilesystemencoding", lambda w: w.rng.choice(["utf-8", "utf-8", "ascii", "latin-1", "iso8859-1", "koi8-r", "euc_jp"]))

    @property
    def platform(self):
        return self.w.call("getattr", (M.Class(self.w, "sys"), "platform"), {}, lambda w: w.rng.choice(["win32"] * 8 + ["linux"] * 5 + ["darwin", "cygwin", "win", "win64", "", None, X(w), X(w)]))


class Asked(str):
    """A text whose encode() is a call of the outside for a codec that the model does not compute"""

    def __new__(cls, w, t):
        x = str.__new__(cls, t)
        x.w = w
        return x

    def encode(self, enc="utf-8", errors="strict"):
        if enc in ("utf-8", "ascii", "latin-1", "iso8859-1"):
            return super().encode(enc, errors)
        return self.w.call("str.encode", (self, enc, errors), {}, lambda w: w.rng.choice([X(w, {"decode": meth(some)})] * 9 + [None, 5]), [ValueError])



def env_out(w):
    w.read = Deaf()
    texts = lambda w: "".join(w.rng.choice(["a", "é", "\u20ac", "\udce9", "\udcff", "\ud800", "\udc7f", "\udd00", "\xff", "\U0001f600"] if w.rng.random() < .7 else ["a", "é"]) for _ in range(w.rng.randrange(4)))
    texts = lambda w, plain=texts: Asked(w, plain(w))
    items = lambda w: known([(w.rng.choice(["PATH_INFO", "HOME", "HTTP_X", "a", "é"]), texts(w)) for _ in range(w.rng.randrange(5))])
    soft = lambda w: w.rng.choice(["Microsoft-IIS/10", "microsoft-iis/", "Apache/2", "SimpleHTTP/0.6 Python/3.15", "simplehttp/0.6 python/2", "SimpleHTTP/0.6", "", "x", "python/3", "x apache/"])
    return Patch((H, "os", NS(environ=NS(items=w.fn("os.environ.items", items), get=w.fn("os.environ.get", soft)))), (H, "sys", Platform(w)),
                 (H, "_needs_transcode", w.fn("_needs_transcode", boolish)))


def env_op(w):
    F.op("readEnv", H.read_environ, self_=None, bad=few, outside=lambda w: (setattr(w, "op", "readEnv"), env_out(w))[1])
    made = F.OPS.pop("readEnv")
    F.OPS["readEnv"] = env_op
    return made(w)


F.OPS["readEnv"], F.WEIGHTS["readEnv"] = env_op, 6

U.OPS.clear()
U.OPS.update(F.OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(rng):
    GIVEN.clear()
    SETS.clear()
    c = U.gen_case(rng)
    c["fn"] = "wsgiref.run"
    if c["op"].startswith("stub"):
        c["op"] = "stub"
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
