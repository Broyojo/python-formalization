"""Differential test of Lib/pydoc.py.

    python3 difftest/textlibs_pydoc.py --cases 20000 --seed 1

As in textlibs_doctest.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments and have the same outcome."""

import __future__
import collections
import contextlib
import importlib
import inspect
import email.message
import getopt
import http.server
import select
import threading
import tokenize
import types
import urllib.request
import warnings
import webbrowser
from annotationlib import Format

import pydoc as D

import common
import textlibs_doctest as DT
import textlibs_pdbout as P
from textlibs_doctest import Ob, module, pieces, thing
from textlibs_pdbout import Left, Patch, given

SEEN = collections.Counter()
doc_val = DT.val


class Stop2(StopIteration):
    pass


P.EXC = [*P.EXC, StopIteration, Stop2]


KNOWN = []  # objects that the model knows by a name


def val(x):
    for o, n in KNOWN:
        if x is o:
            return {"m": n}
    if "known" in vars(type(x)):  # before all questions about its class, which are calls
        return {"m": x.known} if x.known else {"o": x.n}
    if type(x) is Row:
        return [{"m": "tuple"}, *(val(v) for v in x)]
    if x is Format.STRING:
        return {"m": "Format.STRING"}
    if x is GO:
        return {"m": "_GoInteractive"}
    if type(x) is Marks:
        return {"m": x.mark}
    if isinstance(x, Scan):
        return [[[{"m": e[0]}, *(val(v) for v in e[1:])] for e in x.events], val(x.last)]
    if isinstance(x, Walk):
        return [[val(v) for v in x.items], val(x.last)]
    if isinstance(x, Tokens):
        return [[[val(k), t] for k, t, *_ in x.tokens], val(x.last)]
    if x is __future__:
        return {"m": "__future__"}
    return doc_val(x)


DT.val = P.val = val
NONTEXT = [None, True, False, 0, 7, -1]


def textish(w, t, odd=.06):
    """The text, or now and then a value that is none"""
    return w.rng.choice(NONTEXT) if w.rng.random() < odd else t


def once(n):
    """A name that every class has: it must not hide the one that is asked for, and is asked once, also when that raises AttributeError"""
    def get(self):
        try:
            return self.w.call("getattr", (self, n), {}, self.gives.get(n, Ob), [AttributeError])
        except AttributeError as e:
            self.gives["lost"] = e
            raise
    return property(get)


class Kept(Ob):
    __module__, __doc__ = once("__module__"), once("__doc__")

    def __getattr__(self, n):
        if n in ("__module__", "__doc__", "__dict__"):
            raise self.gives.pop("lost")
        return super().__getattr__(n)


class Mod(Ob):
    """A name for a module: it is compared by a call, from both sides"""

    def __ne__(self, other):
        return self.w.call("!=", (other, self))


WORDS = ["\n", "\n", " ", "  ", "a", "x y", "\t", "\r", "\n\n", "é", "\u3000", "\x0c", "\x1f", "\xa0", "\u2028", "."]


def op_pathDirs(w):
    r = w.rng
    w.bad = r.choice([0, .02, .1])
    dirs = ["", "/a", "/A", "/a/", "é", None, False, 0]
    path = types.SimpleNamespace(abspath=w.fn("os.path.abspath", lambda w: r.choice(["/a", "/A", "/b", "/a b"])), normcase=w.fn("os.path.normcase", lambda w: r.choice(["/a", "/b", "/c"])), isdir=w.fn("os.path.isdir", lambda w: r.choice([True, True, True, False, 0, 1])))
    s = module("sys", rng=r, path=[r.choice([*dirs, Ob(w)]) for _ in range(r.randrange(6))])

    def run():
        with Patch((D, "sys", s), (D, "os", types.SimpleNamespace(path=path))):
            return D.pathdirs()
    return [], None, [], run, [["sys." + n, val(v)] for n, v in vars(s).items() if n == "path"]


def inspecting(w, give, *names):
    return Patch((D, "inspect", types.SimpleNamespace(**{n: w.fn("inspect." + n, give) for n in names})))


def doc_text(w):
    return w.rng.choice([pieces(w.rng, WORDS, 8), pieces(w.rng, WORDS, 8), pieces(w.rng, WORDS, 4), None, None, "", 0])


def op_docOf(w):
    o = thing(w)

    def run():
        with inspecting(w, None, "getdoc"):
            return D._getdoc(o)
    return [o], None, [], run


def op_getDoc(w):
    o = thing(w)

    def run():
        with inspecting(w, doc_text, "getdoc", "getcomments"):
            return D.getdoc(o)
    return [o], None, [], run


def op_splitDoc(w):
    t = textish(w, pieces(w.rng, WORDS, 10))
    return [t], None, [], lambda: D.splitdoc(t)


class Sig(Ob):
    def format(self, **k):
        return self.w.call("signature.format", (self,), k)


def op_argSpec(w):
    r = w.rng
    o = thing(w)
    w.bad = r.choice([.02, .3])
    P.EXC, old = [ValueError, UnicodeDecodeError, TypeError, *P.EXC], P.EXC
    spec = lambda w: r.choice([None, "", "(self)", "($self, /)", "($self, /, x)", r.choice(["(", "($", "", "(("]) + r.choice(["self", "é", "²", "a.b", "", "x_1", "$module"]) + pieces(r, [",", " ", "/", ")", "x", "\n", "*", "=", "$", ", ", "/, ", "\u3000"], 8)])
    asked = {"__name__": lambda w: r.choice(["", "f", "<lambda>", "<lambda> ", "é" * 90, "x" * 79, None, True, 3, Named(w)]), "__text_signature__": spec, "__self__": lambda w: r.choice([None, None, 0, False, "", "x", Ob(w), Ob(w)])}

    def run():
        try:
            with Patch((D, "getattr", lambda *a: w.call("getattr", a, {}, asked[a[1]], [AttributeError, TypeError])), (D, "inspect", types.SimpleNamespace(signature=w.fn("inspect.signature", lambda w: r.choice([None, 0, "", False]) if r.random() < .1 else Sig(w), [ValueError, TypeError])))):
                return D._getargspec(o)
        finally:
            P.EXC = old
    return [o], None, [], run


class Named(Ob):
    """A name that is no text"""

    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.choice([0, 1, 80, 200]), [TypeError])

    def __radd__(self, t):
        return self.w.call("+", (t, self))


def of_module(w, quals):
    """An object with a name and a module, and the name of a module"""
    r = w.rng
    o = Kept(w)
    w.bad = r.choice([0, .05])
    mods = ["m", "m", "a.b", "", "é", None, None, 1, True]
    o.gives = {"__name__": lambda w: r.choice(["f", "", "é", "f", "A.f", None, 3, Named(w)]), "__module__": lambda w: r.choice(mods), "__qualname__": lambda w: r.choice(quals)}
    if r.random() < .7:  # the same module each time that it is asked
        m = r.choice(mods)
        o.gives["__module__"] = lambda w: m
    if r.random() < .05:
        o = r.choice(NONTEXT + ["x"])
    return o, Mod(w) if r.random() < .15 else r.choice(mods)


def op_className(w):
    a = of_module(w, [])
    return a, None, [], lambda: D.classname(*a)


def op_parentName(w):
    a = of_module(w, ["f", "A.f", "A.B.f", "A.B.f", "A..f", ".", ".f", "f.", "g.<locals>.f", "", "é.f", None, 5] if w.rng.random() < .5 else ["A.f", "é.B.f"])
    return a, None, [], lambda: D.parentname(*a)


def op_replace(w):
    r = w.rng
    small = lambda n=3: pieces(r, ["a", "b", "aa", "ab", "&", "<", " "], n)
    a = [textish(w, pieces(r, ["a", "b", "aa", "ab", "&", "&amp;", " ", "\n", "\x1f"], 9), .03)]
    for _ in range(r.choice([0, 1, 2, 2, 3, 4, 5, 6])):
        a.append(textish(w, small() or r.choice(["a", "b", ""]), .05))
    return a, None, [], lambda: D.replace(*a)


def op_cram(w):
    r = w.rng
    a = [textish(w, "".join(r.choice("abcdé\n") for _ in range(r.randrange(14)))), r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, -1, -7, True, False, 10 ** 4300, -10 ** 4300, 2 ** 63, None, "5"])]
    return a, None, [], lambda: D.cram(*a)


def op_stripId(w):
    r = w.rng
    t = "<x" + r.choice([" at 0x", " at 0x", " at 0x", " AT 0X", " At 0x", " at 0x1 at 0x", " at  0x", "at 0x", " at 0y"]) + "".join(r.choice("0123456789abcdefABCDEF") for _ in range(r.choice([0, 1, 5, 6, 7, 12, 16, 17, 18]))) + r.choice([">", ">", ">>", ">>>", "", "g>", " >", "é>"]) + r.choice(["", "", "", "\n", "\n\n", " ", "x", "\r"])
    if r.random() < .15:
        t += " at 0x123456>"
    t = textish(w, t)
    return [t], None, [], lambda: D.stripid(t)


YES = [True, True, 1, "x", False, False, False, 0, None, ""]


def truth(w):
    return w.rng.choice([*YES, Ob(w)])


def asking(w, *names, give=truth, exc=None):
    """The functions of inspect, each with its own name"""
    return Patch((D, "inspect", types.SimpleNamespace(**{n: w.fn("inspect." + n, give, exc) for n in names})))


def op_isData(w):
    o = thing(w)
    w.bad = .03
    rare = lambda w: w.rng.random() < .2 and truth(w)

    def run():
        with asking(w, "ismodule", "isclass", "isroutine", "isframe", "istraceback", "iscode", give=rare):
            return D.isdata(o)
    return [o], None, [], run


def op_isBound(w):
    o = thing(w)

    def run():
        with asking(w, "ismethod", "isbuiltin", "ismodule"), Patch((D, "getattr", w.fn("getattr", thing))):
            return D._is_bound_method(o)
    return [o], None, [], run


KEYS = ["a", "b", "__init__", "é", "", "x" * 90, "c"]


def op_allMethods(w):
    r = w.rng
    o = thing(w) if r.random() < .1 else Ob(w)
    w.bad = r.choice([0, 0, .05])
    if isinstance(o, Ob):
        o.gives = {"__bases__": lambda w: tuple(Ob(w) for _ in range(r.randrange(4)))}
    some = lambda w: r.sample(KEYS, r.randrange(5))

    def run():
        # the function asks for itself by its global name
        real = D.allmethods
        with Patch((D, "inspect", types.SimpleNamespace(isroutine=inspect.isroutine, getmembers=w.fn("inspect.getmembers", lambda w: [(n, thing(w)) for n in sorted(some(w))]))), (D, "getattr", w.fn("getattr", thing, [AttributeError])), (D, "allmethods", w.fn("allmethods", lambda w: {n: thing(w) for n in some(w)}))):
            return real(o)
    return [o], None, [], run


def op_splitList(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    l, p = [thing(w) for _ in range(r.randrange(7))], w.obj()
    f = lambda x: w.call("call", (p, x), {}, truth)
    return [l, p], None, [], lambda: D._split_list(l, f)


HIDDEN = ["__author__", "__builtins__", "__credits__", "__date__", "__doc__", "__file__", "__spec__", "__loader__", "__module__", "__name__", "__package__", "__path__", "__qualname__", "__slots__", "__version__", "__static_attributes__", "__firstlineno__", "__annotate_func__", "__annotations_cache__"]
SHOWN = ["__init__", "__all__", "__annotations__", "__dict__", "__", "___", "_", "_x", "__x", "x__", "x", "", "é", "_fields", "_asdict", "__x_", "annotations_", "__doc", "__Doc__"]
FEATURES = ["nested_scopes", "generators", "division", "absolute_import", "with_statement", "print_function", "unicode_literals", "barry_as_FLUFL", "generator_stop", "annotations"]


class Holder(Ob):
    """An `__all__` that is asked for its members"""

    def __contains__(self, x):
        return bool(self.w.call("in", (x, self), {}, lambda w: w.rng.random() < .5))


def op_visible(w):
    r = w.rng
    name = textish(w, r.choice(r.choice([HIDDEN, SHOWN, SHOWN, FEATURES])))
    names = [n for n in [name] if r.random() < .5] + r.sample([*SHOWN, *FEATURES, None, 1], r.randrange(5))

    def some(w, n):
        if n == "obj":
            return r.choice([None, __future__, w.obj(), w.obj(), w.obj()])
        return r.choice([None, names, names, names, tuple(names), "xy annotations _x __x", 5, True, Holder(w)])
    left, call = given(w, "all", "obj", some=some)

    def run():
        with Patch((D, "hasattr", w.fn("hasattr", lambda w: r.random() < .5)), (D, "getattr", w.fn("getattr", thing)), (D, "isinstance", lambda a, b: w.call("isinstance", (a, b), {}, lambda w: r.random() < .5))):
            return call(D.visiblename, name)
    return Left([name], *left), None, [], run


KINDS = ["method", "method", "data", "data descriptor", "property", "class method", "static method", "readonly property", ""]


def op_classify(w):
    r = w.rng
    o = thing(w)
    w.bad = r.choice([0, 0, .05])

    def value(w):
        v = thing(w)
        if isinstance(v, Ob):
            v.gives = {"fset": lambda w: r.choice([None, None, thing(w)])}
        return v

    def run():
        with Patch((D, "inspect", types.SimpleNamespace(classify_class_attrs=w.fn("inspect.classify_class_attrs", lambda w: [(r.choice(KEYS), r.choice(KINDS), thing(w), value(w)) for _ in range(r.randrange(6))]), isdatadescriptor=w.fn("inspect.isdatadescriptor", truth))),
                   (D, "isinstance", lambda a, b: w.call("isinstance", (a, b), {}, truth)), (D, "_is_bound_method", w.fn("_is_bound_method", truth))):
            return D.classify_class_attrs(o)
    return [o], None, [], run


def op_sortAttrs(w):
    r = w.rng
    names = ["a", "b", "c", "B", "ab", "", "é", "_x", "a", "b"]
    attrs = [(r.choice(names), r.choice(KINDS), i, thing(w)) for i in range(r.randrange(8))]
    before = list(attrs)
    fields = lambda w: r.choice([None, 5, True, "", "cab", "aba", Ob(w), []] if r.random() < .3 else [[r.choice([*names, "z", None, 1, *([[], {}] if r.random() < .1 else [])]) for _ in range(r.randrange(7))]])

    def run():
        with Patch((D, "getattr", w.fn("getattr", fields))):
            return D.sort_attributes(attrs, o), attrs
    o = thing(w)
    return [before, o], None, [], run


def fake(**names):
    return types.SimpleNamespace(**names)


def op_isPackage(w):
    p = w.rng.choice(["/a", "", "é", w.obj()])
    w.bad = w.rng.choice([0, .1])

    def run():
        with Patch((D, "warnings", fake(warn=w.fn("warnings.warn"))), (D, "os", fake(path=fake(join=w.fn("os.path.join", lambda w: "/a/x"), isdir=w.fn("os.path.isdir", lambda w: w.rng.choice([True, True, 1, False])), isfile=w.fn("os.path.isfile", truth))))):
            return D.ispackage(p)
    return [p], None, [], run


class Kind(int):
    """The number of a kind of token, written down by its name"""


KIND = {n: type(n, (Kind,), {"mark": n})(getattr(tokenize, n)) for n in ["STRING", "NEWLINE", "OP", "COMMENT", "NL", "ENCODING", "NAME", "INDENT", "NUMBER", "FSTRING_START", "ENDMARKER"]}


class Tokens:
    """What the tokenizer gives: the tokens, and the exception behind them"""

    def __init__(self, tokens, last):
        self.tokens, self.last = tokens, last

    def __iter__(self):
        yield from self.tokens
        if self.last is not None:
            raise self.last


class Exits(Ob):
    """A context whose exit hides nothing"""

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, None if c is None else c.__name__), {}, lambda w: w.rng.choice([None, False]))


ERRORS = [tokenize.TokenError, UnicodeDecodeError, SyntaxError, IndentationError, ValueError, OSError]


def op_sourceSynopsis(w):
    r = w.rng
    f = r.choice(NONTEXT) if r.random() < .03 else Ob(w)
    w.bad = r.choice([0, 0, .05, .2])
    P.EXC, old = [*ERRORS, *P.EXC], P.EXC

    def tokens(w):
        l = []
        for _ in range(r.choice([0, 1, 2, 3, 5, 8])):
            k = r.choice(["STRING", "STRING", "STRING", "NEWLINE", "OP", "OP", "COMMENT", "NL", "ENCODING"] if r.random() < .93 else list(KIND))
            t = r.choice({"STRING": ["'a'", '"""b\n c"""', 'r"é"'], "OP": ["(", ")", "(", ")", "(", ")", ",", "=", "()"]}.get(k, ["\n", "#x", "x", "(", ""]))
            l.append((KIND[k], t, None, None, None))
        if r.random() < .5:
            l.append((KIND["NEWLINE"], "\n", None, None, None))
        return Tokens(l, P.make(r.choice(ERRORS), "m") if r.random() < .2 else None)

    def run():
        try:
            with Patch((D, "tokenize", fake(generate_tokens=w.fn("tokenize.generate_tokens", tokens), TokenError=tokenize.TokenError, **{n: getattr(tokenize, n) for n in KIND})), (D, "warnings", fake(catch_warnings=w.fn("warnings.catch_warnings", Exits), simplefilter=w.fn("warnings.simplefilter"))),
                       (D, "ast", fake(literal_eval=w.fn("ast.literal_eval", lambda w: r.choice([pieces(r, WORDS, 8), pieces(r, WORDS, 8), pieces(r, WORDS, 8), "", None, b"x", 3]))))):
                return D.source_synopsis(f)
        finally:
            P.EXC = old
    return [f], None, [], run


class Clock(Ob):
    """A time that is no int, such as a float"""

    def __lt__(self, other):
        return self.w.call("<", (self, other), {}, truth, [TypeError])

    def __gt__(self, other):
        return self.w.call("<", (other, self), {}, truth, [TypeError])


class Cache(P.Obj):
    """The cache of a function, asked by calls"""

    def __init__(self, w, get=None):
        super().__init__(w.obj().n)
        self.w, self.give = w, get

    def get(self, *a):
        return self.w.call("cache.get", (self, *a), {}, self.give)

    def __setitem__(self, k, v):
        self.w.call("setitem", (self, k, v))


class Default(Cache):
    pass


class Table(P.Obj):
    """sys.modules, or the names of the built-in modules, asked by calls"""

    def __init__(self, w, name, has, get=None, keys=None):
        self.w, self.name, self.has, self.give, self.keys = w, name, has, get, keys

    def __contains__(self, k):
        return bool(self.w.call("in " + self.name, (k,), {}, self.has))

    def __getitem__(self, k):
        return self.w.call(self.name + "[]", (k,), {}, self.give, [KeyError])

    def __delitem__(self, k):
        self.w.call("del " + self.name, (k,), {}, None, [KeyError])

    def __iter__(self):
        return iter(self.w.call("iter " + self.name, (), {}, self.keys))


@contextlib.contextmanager
def defaults(f, c, name):
    """f with the cache c as the default that is kept from call to call"""
    c.__class__ = type("Default", (type(c),), {"mark": name + ".cache"})
    old = f.__defaults__
    f.__defaults__ = (*old[:-1], c)
    try:
        yield
    finally:
        f.__defaults__ = old


def op_synopsis(w):
    r = w.rng
    name = textish(w, r.choice(["m.py", "m.py", "m.pyc", "m.so", "m.cpython.so", ".pyc", "é", "m.pyc.py", ""]), .03)
    w.bad = r.choice([0, 0, .06])
    time = lambda w: r.choice([None, 0, 1, 2, 3, 10 ** 20, Clock(w), Clock(w)])
    c = Cache(w, lambda w: r.choice([(None, None), (None, None), (time(w), thing(w))]))
    left = r.random() < .5
    machinery = module("importlib.machinery", rng=r, lack=.02, BYTECODE_SUFFIXES=[".pyc"], EXTENSION_SUFFIXES=r.choice([[".cpython.so", ".so"], [".so"], []]))
    for n in ("SourcelessFileLoader", "ExtensionFileLoader"):
        setattr(machinery, n, w.fn("importlib.machinery." + n))

    def loaded(w):
        m = Kept(w)
        m.gives["__doc__"] = lambda w: r.choice([None, "", "a", "a\nb", "\n", "é\u2028x", "a b\x1cc", "x\r\ny", "one"])
        return m

    def st(w):
        o = Ob(w)
        o.gives["st_mtime"] = lambda w: r.choice([0, 1, 2, 3, Clock(w), Clock(w)])
        return o

    def run():
        with Patch((D, "os", fake(stat=w.fn("os.stat", st, [OSError, FileNotFoundError]))), (D, "importlib", fake(machinery=machinery, util=fake(spec_from_file_location=w.fn("importlib.util.spec_from_file_location")), _bootstrap=fake(_load=w.fn("importlib._bootstrap._load", loaded)))),
                   (D, "tokenize", fake(open=w.fn("tokenize.open", Exits, [OSError, FileNotFoundError, SyntaxError]))), (D, "sys", fake(modules=Table(w, "sys.modules", truth))), (D, "source_synopsis", w.fn("source_synopsis", lambda w: r.choice([None, "x", ""])))):
            if left:
                with defaults(D.synopsis, c, "synopsis"):
                    return D.synopsis(name)
            return D.synopsis(name, c)
    return Left([name], P.LEFT if left else c), None, [], run, [["importlib.machinery." + n, val(v)] for n, v in vars(machinery).items() if n.endswith("SUFFIXES")]


class Traceback(Exception):
    """An exception whose traceback is known by it"""


def op_importErr(w):
    r = w.rng
    e = D.ErrorDuringImport.__new__(D.ErrorDuringImport)
    f = thing(w)
    x = P.make(r.choice(P.EXC), r.choice(["", "m", "é %s"]))
    i = r.choice([x, x, x, DT.Tup.of(w, *(thing(w) for _ in range(r.choice([3, 3, 3, 0, 1, 2, 4, 12])))), None, "x", 3, w.obj()])
    w.bad = .1

    def run():
        with Patch((D, "warnings", fake(warn=w.fn("warnings.warn", None, [DeprecationWarning])))):
            r = e.__init__(f, tuple(i) if type(i) is DT.Tup else i)
        if i is x and e.tb is x.__traceback__:
            e.tb = [Kept_(), x]
        return r
    return [f, i], e, ["exc", "value", "tb", "filename"], run


class Kept_:
    mark = "traceback"


def told(w):
    """A value that is written by a call of str"""
    o = w.rng.choice([None, True, 7, "x.py", "é", "", Said(w), Said(w)])
    return o


class Said(Ob):
    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng))

    def __format__(self, spec):
        return str(self)


def op_importErrStr(w):
    r = w.rng
    e = D.ErrorDuringImport.__new__(D.ErrorDuringImport)
    c = Kept(w)
    c.gives["__name__"] = told
    for n, v in (("exc", r.choice([ValueError, KeyError, c, c, c, None])), ("filename", told(w)), ("value", told(w))):
        if r.random() < .97:
            setattr(e, n, v)
    return [], e, ["exc", "filename", "value"], lambda: str.__str__(e.__str__())


def edi(w, f=None):
    """The constructor of ErrorDuringImport"""
    return w.fn("ErrorDuringImport", lambda w: P.make(EDI, w.rng.choice(["", "problem"])))


class EDI(Exception):
    pass


EDI.__name__ = "ErrorDuringImport"


def op_importFile(w):
    r = w.rng
    p = r.choice(["/a/m.py", "", "é", w.obj()])
    w.bad = r.choice([0, 0, .06])
    magic = b"\x2b\x0e\r\n"

    class File(Exits):
        def __enter__(self):
            return self.w.call("__enter__", (self,), {}, File)

        def read(self, n):
            return self.w.call("read", (self, n), {}, lambda w: r.choice([magic, magic, b"", b"abcd", magic[:3], magic + b"x"]))
    util = module("importlib.util", rng=r, lack=.03, MAGIC_NUMBER=magic)
    util.spec_from_file_location = w.fn("importlib.util.spec_from_file_location")
    ext = fake(SourcelessFileLoader=w.fn("importlib._bootstrap_external.SourcelessFileLoader"), SourceFileLoader=w.fn("importlib._bootstrap_external.SourceFileLoader"))

    def load(spec):
        w.bad = max(w.bad, .4)
        try:
            return w.call("importlib._bootstrap._load", (spec,))
        finally:
            w.bad = .05

    def run():
        with Patch((D, "open", w.fn("open", File, [OSError, FileNotFoundError])), (D, "importlib", fake(util=util, _bootstrap=fake(_load=load), _bootstrap_external=ext)),
                   (D, "os", fake(path=fake(basename=w.fn("os.path.basename", P.anystr), splitext=w.fn("os.path.splitext", lambda w: (r.choice(["m", "é", ""]), r.choice([".py", ""])))))), (D, "ErrorDuringImport", edi(w))):
            return D.importfile(p)
    return [p], None, [], run, [["importlib.util." + n, val(v)] for n, v in vars(util).items() if n == "MAGIC_NUMBER"]


def asked_error(name, base, attr):
    """An exception class of this name whose attribute is asked for by a call"""
    def get(self):
        return self.asks.call("getattr", (self, attr), {}, self.gives)
    return type(name, (base,), {attr: property(get)})


def op_safeImport(w):
    r = w.rng
    path = r.choice(["a", "a.b", "é", "", "a.b.c"])
    SE, IE = asked_error("SyntaxError", Exception, "filename"), asked_error("ImportError", Exception, "name")
    IndE, MNF = type("IndentationError", (SE,), {}), type("ModuleNotFoundError", (IE,), {})
    for c in (SE, IE):
        c.asks = w
    SE.gives = staticmethod(lambda w: r.choice([None, "f.py", ""]))
    IE.gives = staticmethod(lambda w: r.choice([path, path, path, "a", None, "b"]))
    old, P.EXC = P.EXC, [SE, SE, IndE, IE, MNF, MNF, KeyboardInterrupt, SystemExit, ValueError, AttributeError, KeyError]
    c = Cache(w)
    w.bad = r.choice([0, .03])
    left = r.choice([0, 1, 2])
    force = r.choice([0, 1, True, "", "x"])

    def file(w):
        o = Ob(w)
        o.gives["__file__"] = lambda w: r.choice([None, "f.py"])
        return r.choice([o, o, o, None])
    mods = Table(w, "sys.modules", truth, file, lambda w: r.sample(["a", "a.b", "a.b.c", "a.bc", "ab", "é.x", "", ".x", "a.b.c.d", "é"], r.randrange(8)))

    def load(*a):
        bad, w.bad = w.bad, .6
        try:
            return w.call("importlib.import_module", a)
        finally:
            w.bad = bad

    def run():
        try:
            with Patch((D, "sys", fake(modules=mods, builtin_module_names=Table(w, "sys.builtin_module_names", lambda w: r.random() < .3))), (D, "importlib", fake(import_module=load)), (D, "ErrorDuringImport", edi(w)), (D, "SyntaxError", SE), (D, "ImportError", IE)):
                if left:
                    with defaults(D.safeimport, c, "safeimport"):
                        return D.safeimport(path) if left == 2 else D.safeimport(path, force)
                return D.safeimport(path, force, c)
        finally:
            P.EXC = old
    return Left([path], P.LEFT if left == 2 else force, P.LEFT if left else c), None, [], run


def op_describe(w):
    r = w.rng
    w.bad = r.choice([0, 0, .04])
    name = lambda w: r.choice(["f", "é", "", None, 3, "x" * 90, Plus(w)])

    def Thing(w):
        t = Kept(w)
        t.gives = {"__module__": told, "__name__": told}
        return t
    o = Kept(w)
    o.gives = {"__name__": name, "__objclass__": Thing, "__module__": told}
    if r.random() < .5:
        o.gives["__name__"] = lambda w: "f"
    if r.random() < .06:
        o = r.choice([*NONTEXT, "x"])
    kinds = ["ismodule", "isbuiltin", "isgetsetdescriptor", "ismemberdescriptor", "isclass", "isfunction", "ismethod", "ismethodwrapper", "ismethoddescriptor"]
    one = r.choice(kinds + [None])

    def run():
        with Patch((D, "inspect", fake(**{n: w.fn("inspect." + n, lambda w, n=n: n == one if r.random() < .97 else truth(w)) for n in kinds})), (D, "sys", fake(builtin_module_names=Table(w, "sys.builtin_module_names", lambda w: r.random() < .3))),
                   (D, "hasattr", w.fn("hasattr", truth)), (D, "type", w.fn("type", Thing))):
            return D.describe(o)
    return [o], None, [], run


class Plus(Said):
    def __radd__(self, t):
        return self.w.call("+", (t, self), {}, None, [TypeError])


def op_locate(w):
    r = w.rng
    path = textish(w, r.choice(["a", "a.b", "a.b.c", "a..b", ".", "", ".a.b.", "é.x", "a.b.c.d", "..."]), .04)
    w.bad = r.choice([0, .05])
    good = r.choice([.3, .6, .9])
    left, call = given(w, "forceload")

    def run():
        with Patch((D, "safeimport", w.fn("safeimport", lambda w: thing(w) if r.random() < good else None)), (D, "getattr", lambda o, n: w.call("getattr", (BUILT() if o is D.builtins else o, n), {}, thing, [AttributeError])), (D, "ImportError", ImportError)):
            x = call(D.locate, path)
            return BUILT() if x is D.builtins else x
    return Left([path], *left), None, [], run


class BUILT:
    mark = "builtins"


def op_resolve(w):
    r = w.rng
    t = r.choice(["a.b", "", "it's", "é\n", "\x7f", "a'\"", thing(w), thing(w), thing(w)])
    left, call = given(w, "forceload")

    def run():
        with Patch((D, "locate", w.fn("locate", thing)), (D, "getattr", w.fn("getattr", lambda w: r.choice([None, "f", "", 3, w.obj()])))):
            return call(D.resolve, t)
    return Left([t], *left), None, [], run


# ---- HTMLRepr and HTMLDoc


class Fn(Ob):
    """An object that is called"""

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, self.gives.get("()"))


class Classy(Kept):
    """An object that is asked for its class, and whose attributes are never those of its type"""
    known = None
    __module__, __doc__ = once("__module__"), once("__doc__")
    __class__, __dict__ = once("__class__"), once("__dict__")

    def __getattr__(self, n):
        if n == "__class__":
            raise self.gives.pop("lost")
        return super().__getattr__(n)


def marked(name, f):
    """The function f under this name"""
    return type("F", (), {"known": name, "n": 0, "__call__": lambda self, *a, **k: f(*a, **k)})()


def make_self(base, w, gives):
    """An instance whose methods with a name in gives are calls"""
    c = type(base.__name__, (base,), {"known": "self"})
    h = c.__new__(c)
    for n, g in gives.items():
        setattr(h, n, marked("self." + n, w.fn("self." + n, g)))
    return h


MARKUP = ["<b>", "&amp;", "a", "é", "", "x\ny", "<a href='#'>q</a>"]


def text_(w):
    return w.rng.choice(MARKUP)


def echo(w, name, odd=.2):
    """A method that mostly gives its text back"""
    return marked(name, lambda t: w.call(name, (t,), {}, lambda w: t if isinstance(t, str) and w.rng.random() > odd else text_(w)))


class Row(DT.Tup):
    """A tuple whose text is a call of str"""

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng))


def lines_(w):
    """What indent gives"""
    return w.rng.choice(["    x", "    x\n   ", "", "  ", " |  é\n |  ", "a\n\n\n", "\u3000", "<b>"])


def some_text(w):
    """A value for a place in a text, now and then a tuple"""
    if w.rng.random() < .06:
        t = Row(told(w) for _ in range(w.rng.choice([0, 1, 1, 2])))
        t.w = w
        return t
    return told(w) if w.rng.random() < .5 else text_(w)


def html(w, **gives):
    return make_self(D.HTMLDoc, w, gives)


def small_limits(w, h, *names):
    for n in names:
        if w.rng.random() < .97:
            setattr(h, n, w.rng.choice([100, 100, 7, 5, 0, True, None]))


def op_htmlReprInit(w, R=D.HTMLRepr):
    h = make_self(R, w, {})

    class Base:
        __init__ = staticmethod(w.fn("Repr.__init__"))

    def run():
        with Patch((D, "Repr", Base)):
            return R.__init__(h)
    return [], h, ["maxlist", "maxtuple", "maxdict", "maxstring", "maxother"], run


def op_escape(w):
    t = textish(w, pieces(w.rng, ["&", "<", ">", "&amp;", "a", " ", "\n", '"', "&lt;", "é"], 9))
    return [t], None, [], lambda: D.HTMLRepr.escape(make_self(D.HTMLRepr, w, {}), t)


def op_htmlRepr(w):
    x, h = thing(w), make_self(D.HTMLRepr, w, {})

    def run():
        with Patch((D, "Repr", fake(repr=w.fn("Repr.repr")))):
            return D.HTMLRepr.repr(h, x)
    return [x], None, [], run


class Long(Ob):
    """An object with an id in its repr"""

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: w.rng.choice(["<a.B object at 0x7f0012345678>", "<x at 0x123>", "é", "<" + "q" * 120 + " at 0xABCDEF012>>"]))


def op_repr1(w, R=D.HTMLRepr):
    r = w.rng
    x, level = r.choice([thing(w), thing(w), Long(w), Long(w)]), r.choice([6, 0, None])
    h = make_self(R, w, {})
    h.escape = echo(w, "self.escape")
    small_limits(w, h, "maxother")

    def cls(w):
        c = Kept(w)
        c.gives["__name__"] = lambda w: r.choice(["str", "a b", " a  b\tc ", "", "é", " ", None, 3] if r.random() < .8 else ["\x1f", "a\u3000b"])
        return c

    def run():
        with Patch((D, "type", w.fn("type", cls)), (D, "hasattr", w.fn("hasattr", truth)), (D, "getattr", w.fn("getattr", Fn, [AttributeError]))):
            return R.repr1(h, x, level)
    return [x, level], h, ["maxother"], run


def op_reprString(w, R=D.HTMLRepr):
    r = w.rng
    x = textish(w, pieces(r, ["\\", "\\", "\\\\", "\\n", "\n", "\t", "'", '"', "\x00", "\x1f", "x41", "é", "\u2028", "\ud800", "a", "1", "u0041", "\U0001f600", "\U0010ffff", "\x7f", "&"], 10))
    h = make_self(R, w, {})
    odd = lambda w: pieces(r, ["\\", "\\", "\\x", "\\u", "1", "12", "\n", "n", "a", "\\\\", "'", "é", "\\0", "\\٣"], 9)
    h.escape = marked("self.escape", lambda t: w.call("self.escape", (t,), {}, lambda w: t if r.random() < .6 else odd(w)))
    small_limits(w, h, "maxstring")
    return [x], h, ["maxstring"], lambda: R.repr_string(h, x, 0)


def op_reprInstance(w, R=D.HTMLRepr):
    r = w.rng

    class Both(Classy, Long):
        known = None
        __module__, __doc__ = once("__module__"), once("__doc__")
    x = thing(w)
    if isinstance(x, Ob) or r.random() < .5:
        x = Both(w)
    if isinstance(type(x), type) and type(x) is Both:
        def cls(w):
            c = Kept(w)
            c.gives["__name__"] = some_text
            return c
        x.gives["__class__"] = cls
    h = make_self(R, w, {})
    h.escape = echo(w, "self.escape")
    small_limits(w, h, "maxstring")
    w.bad = r.choice([.02, .3])
    return [x], h, ["maxstring"], lambda: R.repr_instance(h, x, 0)


def op_page(w):
    a = [some_text(w), some_text(w)]
    return a, None, [], lambda: D.HTMLDoc.page(html(w), *a)


def op_heading(w):
    t = some_text(w)
    left, call = given(w, "extras", some=lambda w, n: w.rng.choice(["", None, 0, "x", some_text(w)]))
    return Left([t], *left), None, [], lambda: call(D.HTMLDoc.heading, html(w), t)


def op_section(w):
    r = w.rng
    a = [some_text(w) for _ in range(3)]

    def some(w, n):
        if n == "width":
            return r.choice([0, 1, 3, 6, -1, True, None, "x"]) if r.random() < .7 else r.choice([10 ** 30, -10 ** 30, 2 ** 63, 2 ** 63 - 1, -2 ** 63, -2 ** 63 - 1, 2 ** 62, 2 ** 63 // 6 + 1, 10 ** 4300])
        return r.choice([None, "", 0, some_text(w), some_text(w), some_text(w)])
    left, call = given(w, "width", "prelude", "marginalia", "gap", some=some)
    path = ["specialized *", False]

    def run():
        try:
            return call(D.HTMLDoc.section, html(w), *a)
        except OverflowError as e:  # which of the two texts it is depends on how often the line has run
            path[1] = str(e).startswith("Python int")
            raise
    return Left(a, *left), None, [], run, [path]


def op_bigSection(w):
    a = [some_text(w), *(thing(w) for _ in range(w.rng.randrange(4)))]
    h = html(w, section=text_)
    return a, None, [], lambda: D.HTMLDoc.bigsection(h, *a)


def op_preformat(w):
    t = textish(w, pieces(w.rng, ["\t", "\t", " ", "\n", "\n", "\n\n", "a", "abcdefg", "\r", "é", "&", "\u3000"], 10))
    h = html(w)
    h.escape = echo(w, "self.escape")
    return [t], None, [], lambda: D.HTMLDoc.preformat(h, t)


def op_multicolumn(w):
    l, p = [thing(w) for _ in range(w.rng.choice([0, 1, 2, 3, 4, 5, 6, 8, 9, 13]))], w.obj()
    w.bad = w.rng.choice([0, 0, .05])
    f = lambda x: w.call("call", (p, x), {}, text_)
    return [l, p], None, [], lambda: D.HTMLDoc.multicolumn(html(w), l, f)


def op_grey(w):
    t = some_text(w)
    return [t], None, [], lambda: D.HTMLDoc.grey(html(w), t)


class Links(Ob):
    """A mapping that is asked"""

    def __contains__(self, k):
        return bool(self.w.call("in", (k, self), {}, lambda w: w.rng.random() < .4))

    def __getitem__(self, k):
        return self.w.call("getitem", (self, k), {}, told, [KeyError])


def op_nameLink(w):
    r = w.rng
    n = r.choice(["a", "b", "é", "", "x" * 90])
    ds = [Links(w) if r.random() < .3 else {k: told(w) for k in r.sample(["a", "b", "c", "é", ""], r.randrange(4))} for _ in range(r.randrange(5))]
    return [n, *ds], None, [], lambda: D.HTMLDoc.namelink(html(w), n, *ds)


def mods(w, give):
    return fake(modules=fake(get=w.fn("sys.modules.get", give)))


def a_module(w):
    m = Kept(w)
    m.gives["__name__"] = told
    return w.rng.choice([m, m, m, m, None])


def op_classLink(w):
    r = w.rng
    o, m = of_module(w, [])
    if isinstance(o, Kept):
        o.gives["__name__"] = told

    def run():
        with Patch((D, "sys", mods(w, a_module)), (D, "hasattr", w.fn("hasattr", truth)), (D, "getattr", w.fn("getattr", lambda w: r.choice([o, o, o, thing(w)]))), (D, "classname", w.fn("classname", told))):
            return D.HTMLDoc.classlink(html(w), o, m)
    return [o, m], None, [], run


def op_parentLink(w):
    r = w.rng
    o, m = of_module(w, ["f", "A.f", "A.B.f", "g.<locals>.f", ".f", "f.", "é.f", "", None])

    def run():
        with Patch((D, "sys", mods(w, a_module)), (D, "hasattr", w.fn("hasattr", lambda w: r.random() < .8)), (D, "getattr", w.fn("getattr", lambda w: r.choice([o, o, o, o, thing(w)]))), (D, "parentname", w.fn("parentname", told))):
            return D.HTMLDoc.parentlink(html(w), o, m)
    return [o, m], None, [], run


def op_moduleLink(w):
    o = Kept(w)
    o.gives["__name__"] = told
    o = w.rng.choice([o, o, o, o, None, 3, "x"])
    return [o], None, [], lambda: D.HTMLDoc.modulelink(html(w), o)


def op_modPkgLink(w):
    r = w.rng
    i = [some_text(w), r.choice(["", "", None, "p", "é.q", Said(w)]), truth(w), truth(w)]
    h = html(w, grey=text_)
    return [i], None, [], lambda: D.HTMLDoc.modpkglink(h, i)


def op_fileLink(w):
    a = [told(w), told(w)]
    return a, None, [], lambda: D.HTMLDoc.filelink(html(w), *a)


MARKS = ["http://", "https://", "ftp://", "http://a.b/c", "https://x.y", "https://é/_", "http:/", "httpx://a", "://", "RFC", "RFC ", "RFC-", "RFC 12", "RFC0012", "RFC-0", "PEP 8", "PEP-0008", "PEP", "PEP 12345", "PEP \u0661\u0662", "self.", "self.x", "self.f(", "self", "f(", "f (", "(", ")", ".", ",", " ", " ", " ", "\n", "x", "ab", "é", "²", "/", "_", "1", "12", "-", "\u3000", "\xa0", '"', "&", "<", "~", "'"]


def op_markup(w):
    r = w.rng
    t = pieces(r, MARKS, 12)
    if r.random() < .01:
        t += r.choice([" RFC ", " PEP-"]) + r.choice("019") * r.choice([4299, 4300, 4301, 5000])
    t = textish(w, t, .03)
    w.bad = r.choice([0, 0, .03])
    h = html(w, namelink=text_)
    h.escape = echo(w, "self.escape")

    def some(w, n):
        if n == "escape":
            f = Fn(w)
            f.gives["()"] = lambda w: r.choice([*MARKUP, 'a"b"'])
            return r.choice([None, 0, "", f, f, f])
        return r.choice([{}, {"a": "#a"}, w.obj()])
    left, call = given(w, "escape", "funcs", "classes", "methods", some=some)
    return Left([t], *left), None, [], lambda: call(D.HTMLDoc.markup, h, t)


def op_formatTree(w):
    r = w.rng
    obs = [w.obj() for _ in range(3)]
    parent = r.choice([None, *obs])

    def entry():
        k = r.random()
        if k < .65:
            return DT.Tup.of(w, r.choice([*obs, thing(w)]), DT.Tup.of(w, *r.choice([[], [parent], [parent], [r.choice(obs)], [parent, obs[0]], obs])))
        return [w.obj() for _ in range(r.randrange(3))] if k < .92 else r.choice([None, 3, "x", w.obj()])
    tree = [entry() for _ in range(r.randrange(6))]
    if tree and r.random() < .7:
        tree[0] = DT.Tup.of(w, obs[1], DT.Tup.of(w))
    m = thing(w)
    left, call = given(w, "parent", some=lambda w, n: parent)
    h = html(w, classlink=text_, formattree=text_)
    return Left([tree, m], *left), None, [], lambda: call(D.HTMLDoc.formattree, h, tree, m)


def op_formatValue(w):
    o = thing(w)
    h = html(w, repr=text_, grey=text_)
    return [o], None, [], lambda: D.HTMLDoc.formatvalue(h, o)


def ignoring(w, *names, some):
    """As given; when all are given by place there may be further arguments, which are given too"""
    left, call = given(w, *names, some=some)
    more = [thing(w) for _ in range(w.rng.randrange(3))] if P.LEFT not in left else []
    if more:
        return left, more, lambda f, *first: f(*first, *left, *more)
    return left, more, call


def a_name(w, n):
    return w.rng.choice([None, "", some_text(w), some_text(w)]) if n == "name" else thing(w)


def op_docData(w):
    o = thing(w)
    left, more, call = ignoring(w, "name", "mod", "cl", some=a_name)
    h = html(w, markup=text_)
    h.preformat = marked("self.preformat", None)

    def run():
        with Patch((D, "getdoc", w.fn("getdoc", doc_text))):
            return call(D.HTMLDoc.docdata, h, o)
    return Left([o, *more], *left), None, [], run


def op_docOther(w):
    o = thing(w)
    left, more, call = ignoring(w, "name", "mod", some=a_name)
    h = html(w, repr=text_)
    return Left([o, *more], *left), None, [], lambda: call(D.HTMLDoc.docother, h, o)


def a_class(w, names=("A", "B", "é")):
    """A class: its name is a text"""
    c = Classy(w)
    r = w.rng
    c.gives = {"__name__": lambda w: r.choice(names), "__qualname__": lambda w: r.choice(["A", "g.<locals>.A"]), "__module__": lambda w: r.choice(["m", "m", "n", None])}
    return c


def op_docRoutine(w, plain=False):
    r = w.rng
    w.bad = r.choice([0, 0, 0, .05])
    real = r.choice(["f", "f", "é", "<lambda>", "<lambda>"])
    cl = r.choice([None, a_class(w), a_class(w)])
    o = Kept(w)

    def its_self(w):
        c = Classy(w)
        c.gives["__class__"] = Ob
        return r.choice([cl, cl, c, c, None, 3, "x", True])
    o.gives = {"__name__": lambda w: real, "__self__": its_self, "__objclass__": lambda w: r.choice([cl, home, Ob(w)]), "__module__": lambda w: r.choice(["m", "m", "n", None]), "__qualname__": lambda w: r.choice(["A." + real, "A." + real, real, None]),
               "__annotations__": lambda w: r.choice([{}, {"return": 1}, None])}
    home = r.choice([None, cl, a_class(w)])
    if r.random() < .03:
        o = r.choice([None, 3, "x"])

    def some(w, n):
        return {"name": lambda: r.choice([None, "", real, real, "g", "é"]), "mod": lambda: thing(w), "cl": lambda: cl, "homecls": lambda: home}.get(n, lambda: r.choice([{}, {"a": "#a"}, w.obj()]))()
    left, call = given(w, "name", "mod", *([] if plain else ["funcs", "classes", "methods"]), "cl", "homecls", some=some)
    parent = lambda w: r.choice([None, "", "x", "é", Said(w), 3])
    h = make_self(D.TextDoc, w, {"bold": text_, "indent": lines_}) if plain else html(w, classlink=text_, parentlink=parent, grey=text_, markup=text_)
    h.escape = echo(w, "self.escape")
    h.preformat = marked("self.preformat", None)
    yes = lambda p: lambda w: r.random() < p if r.random() < .9 else truth(w)
    ins = fake(**{n: w.fn("inspect." + n, yes(p)) for n, p in {"isclass": .4, "ismethoddescriptor": .3, "ismethodwrapper": .1, "isfunction": .8, "iscoroutinefunction": .1, "isasyncgenfunction": .1, "isroutine": .9}.items()}, getattr_static=w.fn("inspect.getattr_static", lambda w: r.choice([o, o, [], Ob(w)])))
    func = Kept(w)
    if isinstance(o, Kept):
        func.gives = o.gives

    def run():
        with Patch((D, "inspect", ins), (D, "_is_bound_method", w.fn("_is_bound_method", yes(.4))), (D, "getattr", w.fn("getattr", lambda w: r.choice([None, func, func]))), (D, "getdoc", w.fn("getdoc", doc_text)),
                   (D, "_getargspec", w.fn("_getargspec", lambda w: r.choice([None, "", "()", "(a, b)", "(a, b)", "(", "x<y>"]))), (D, "classname", w.fn("classname", text_)), (D, "parentname", w.fn("parentname", parent))):
            return call((D.TextDoc if plain else D.HTMLDoc).docroutine, h, o)
    return Left([o], *left), None, [], run


def names_of(w, n=4):
    return [w.rng.choice(["a", "b", "c", "é", "__x__", "A", "q" * 90]) for _ in range(w.rng.randrange(n))]


def inspecting_module(w, o, members):
    ins = {n: marked("inspect." + n, w.fn("inspect." + n, truth)) for n in ("ismodule", "isclass", "isroutine", "isbuiltin", "isfunction")}

    def getmembers(x, p):
        return w.call("inspect.getmembers", (x, p), {}, lambda w: members(w, val(p)["m"]))
    return ins | {"getmembers": getmembers}


def op_docModule(w, plain=False):
    r = w.rng
    w.bad = r.choice([0, 0, 0, .02])
    o = Kept(w)
    name = r.choice(["m", "a.b", "a.b.c", "", "a..b", "é"])
    many = r.choice([0, .5, 1])

    def base(w):
        b = Kept(w)
        b.gives = {"__name__": lambda w: r.choice(["a", "B", "é"]), "__module__": lambda w: r.choice([name, "n", "n", "é.x"])}
        bases.append(b)
        return b
    bases = []

    def value(w):
        c = Kept(w)
        c.gives["__name__"] = lambda w: r.choice([name + ".x", name + ".", name + ".x.y", name, "é", *([None] if r.random() < .1 else [])])
        c.gives["__bases__"] = lambda w: tuple(r.choice([*bases, base(w)]) for _ in range(r.randrange(3)))
        return c
    kept = []

    def members(w, kind):
        if kind == "isdata":
            return [(n, thing(w)) for n in names_of(w)]
        l = [(n, value(w)) for n in names_of(w)] if r.random() < many else []
        if kind == "inspect.isroutine" and r.random() < .1:
            l += [("z", r.choice([1, True, "a", "z", None])) for _ in range(r.randrange(3))]
        if l and r.random() < .2:  # one object under two names
            l.append(("zz", l[0][1]))
        kept.extend(l)
        return l
    o.gives = {"__name__": lambda w: name if r.random() < .98 else r.choice([None, 3]), "__all__": lambda w: r.choice([None, None, ["a", "b"], []]), "__date__": told, "__path__": thing, "__author__": told, "__credits__": told}
    h = html(w, _get_version=lambda w: r.choice([None, None, "", 0, "1.2", "é", "$Revision: 1.2 $", "$Revision: $", "$Revision:  \t3\n$", "$Revision: 1", "x$", 3, True, ["1", "2"]]), getdocloc=lambda w: r.choice([None, None, "", "u", Said(w)]), filelink=text_, heading=text_,
             markup=text_, multicolumn=text_, bigsection=text_, formattree=text_, document=text_)
    if plain:
        h = make_self(D.TextDoc, w, {"_get_version": lambda w: r.choice([None, "", 0, "1.2", "$Revision: 1.2 $", "$Revision: $", "$Revision:  \t3\n$", "$Revision: 1", 3, ["1", "2"]]), "getdocloc": lambda w: r.choice([None, None, "", "u", "http://x/é"]),
                                     "section": text_, "formattree": text_, "document": text_, "docother": text_})
    h.escape = marked("self.escape", lambda t: w.call("self.escape", (t,), {}, lambda w: t if isinstance(t, str) else text_(w)))
    h.preformat, h.modpkglink = marked("self.preformat", None), marked("self.modpkglink", None)

    def get(x, n, *d):
        if plain:
            return w.call("getattr", (x, n, *d), {}, lambda w: r.choice([None, None, ["a", "b"], [], "ab"]))
        return w.call("getattr", (x, n), {}, lambda w: r.choice([*bases, *bases, thing(w)]) if bases else thing(w))
    ins = inspecting_module(w, o, members) | {"getabsfile": w.fn("inspect.getabsfile", lambda w: "/a/b.py", [TypeError]), "getmodule": w.fn("inspect.getmodule", lambda w: r.choice([o, o, o, None, 0, Ob(w)])), "getclasstree": w.fn("inspect.getclasstree", lambda w: [Ob(w)])}
    pack = lambda w: [(Ob(w), r.choice(["a", "b", "ab", "", "é", "B"]), r.random() < .5) for _ in range(r.randrange(6))]
    left, more, call = ignoring(w, "name", "mod", some=lambda w, n: thing(w))

    def run():
        with Patch((D, "inspect", fake(**ins)), (D, "hasattr", w.fn("hasattr", truth)), (D, "getattr", get), (D, "getdoc", w.fn("getdoc", doc_text)), (D, "visiblename", w.fn("visiblename", lambda w: r.choice([True, True, True, 1, False, 0]))), (D, "sys", mods(w, lambda w: r.choice([Ob(w), Ob(w), Ob(w), None]))),
                   (D, "pkgutil", fake(iter_modules=w.fn("pkgutil.iter_modules", pack))), (urllib.request, "pathname2url", w.fn("urllib.request.pathname2url", lambda w: "/a/b.py", [TypeError, OSError])), (D, "splitdoc", w.fn("splitdoc", lambda w: [r.choice(["", "", "a", "é x"]), r.choice(["", None, "d", "d\n\ne", Said(w)])]))):
            return call((D.TextDoc if plain else D.HTMLDoc).docmodule, h, o)
    return Left([o, *more], *left), None, [], run


def the_lambda(h):
    """The function that docmodule gives to multicolumn for the modules of a module"""
    got = []
    o = fake(__name__="m")
    page = type("H", (D.HTMLDoc,), {"multicolumn": lambda self, l, f: got.append(f) or "", "modulelink": lambda self, o: h.modulelink(o)})()
    with Patch((D, "inspect", fake(getabsfile=lambda o: "f", ismodule=0, isclass=1, isroutine=2, getmembers=lambda o, p: [("x", o)] if p == 0 else [])), (D, "getdoc", lambda o: "")):
        page.docmodule(o)
    return got[0]


def op_moduleItem(w):
    t = [thing(w), thing(w)]
    f = the_lambda(html(w, modulelink=text_))
    return [t], None, [], lambda: f(t)


class Hashed(Kept):
    """An object that is asked for its hash"""
    known = None
    __module__, __doc__ = once("__module__"), once("__doc__")

    def __hash__(self):
        self.w.call("hash", (self,), {}, 1, [TypeError])
        return self.n


class Root(Kept):
    """The class object"""
    known = "object"
    __module__, __doc__, __dict__ = once("__module__"), once("__doc__"), once("__dict__")


class Mapped(Ob):
    """The dict of a class"""

    def __getitem__(self, k):
        return self.w.call("getitem", (self, k), {}, thing, [KeyError])


def op_docClass(w, plain=False):
    r = w.rng
    w.bad = r.choice([0, 0, 0, .03])
    root = Root(w)
    o = root if r.random() < .08 else a_class(w)
    real = r.choice(["A", "é", "a"])
    links = [a_class(w) for _ in range(3)]
    o.gives = {"__name__": lambda w: real, "__module__": lambda w: r.choice(["m", "n"]), "__bases__": lambda w: tuple(r.choice([*links, root]) for _ in range(r.randrange(3)))}
    line = r.choice([[o, root], [o, root], [o, links[0], root], [o, *links, root], [o], [o, root, links[1]], []])
    odd = r.random() < .05

    def value(w):
        k = r.random()
        if k < .3:
            return Hashed(w)
        if k < .4:
            return DT.Tup.of(w, *(r.choice([1, "a", Hashed(w), [], DT.Tup.of(w, Hashed(w))]) for _ in range(r.randrange(3))))
        return r.choice([None, 0, 1, True, False, "a", "b", "é", [], [1], {}, {"a": 1}])

    def attrs(w):
        return [(r.choice(["a", "b", "c", "é", "_x", "B"]), r.choice(["method", "class method", "static method", "readonly property", "data descriptor", "data"] + ["other", ""] * odd), r.choice([o, o, *(line or [o]), root, links[2]]), value(w)) for _ in range(r.choice([0, 1, 2, 4, 7]))]

    for c in [o, root, *links]:
        c.gives["__dict__"] = Mapped

    def sub(w):
        c = Kept(w)
        c.gives["__name__"] = lambda w: r.choice(["_x", "B", "b", "a", "A", "ab", "é", "É", "a", "\u0130", "ß", *([None, 3] if r.random() < .05 else [])])
        return c
    subs = [sub(w) for _ in range(r.choice([0, 0, 1, 3, 5, 6, 9]))]

    def get(x, n, *d):
        if plain and n == "__module__":
            return w.call("getattr", (x, n, *d), {}, lambda w: r.choice(["builtins"] * 5 + ["m", "", None]))
        if plain and n != "_fields":
            return w.call("getattr", (x, n, *d), {}, value, [AttributeError, AttributeError, ValueError])
        return w.call("getattr", (x, n, *d), {}, (lambda w: r.choice([[], [], ["b", "a"], None])) if n == "_fields" else value)

    def some(w, n):
        return {"name": lambda: r.choice([None, "", real, real, "g", "é"]), "mod": lambda: thing(w)}.get(n, lambda: r.choice([{}, {"a": "#a"}, w.obj()]))()
    left, more, call = ignoring(w, "name", "mod", *([] if plain else ["funcs", "classes"]), some=some)
    h = html(w, classlink=text_, docdata=text_, document=text_, docother=text_, markup=text_, section=text_)
    if plain:
        h = make_self(D.TextDoc, w, dict.fromkeys(["bold", "docdata", "document", "docother"], text_) | {"indent": lines_})
    h.escape = echo(w, "self.escape")
    h.preformat = marked("self.preformat", None)

    def run():
        with Patch((D, "inspect", fake(getmro=w.fn("inspect.getmro", lambda w: tuple(line)))), (D, "builtins", fake(object=root)), (D, "getattr", get), (D, "getdoc", w.fn("getdoc", doc_text)), (D, "visiblename", w.fn("visiblename", lambda w: r.choice([True, True, True, 1, False, 0]))),
                   (D, "classify_class_attrs", w.fn("classify_class_attrs", attrs)), (D, "_getargspec", w.fn("_getargspec", lambda w: r.choice([None, "", "()", "(a, b)", "(a)"]))), (D, "classname", w.fn("classname", text_)), *([(D, "type", fake(__subclasses__=w.fn("type.__subclasses__", lambda w: subs)))] if plain else [])):
            return call((D.TextDoc if plain else D.HTMLDoc).docclass, h, o)
    return Left([o, *more], *left), None, [], run


class Shadow(Ob):
    """The dict of the names that are hidden"""

    def __contains__(self, k):
        return bool(self.w.call("in", (k, self), {}, truth))

    def __setitem__(self, k, v):
        self.w.call("setitem", (self, k, v))


def op_index(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    d = some_text(w)
    left, call = given(w, "shadowed", some=lambda w, n: r.choice([None, Shadow(w), Shadow(w), Shadow(w)]))
    h = html(w, multicolumn=text_, bigsection=text_)
    h.modpkglink = marked("self.modpkglink", None)
    pack = lambda w: [(Ob(w), r.choice(["a", "b", "ab", "", "é", "B", "\ud800", "a\udfff", "\ud7ff", "\ue000", "a", "b"]), r.random() < .5) for _ in range(r.randrange(8))]

    def run():
        with Patch((D, "pkgutil", fake(iter_modules=w.fn("pkgutil.iter_modules", pack)))):
            return call(D.HTMLDoc.index, h, d)
    return Left([d], *left), None, [], run


# TextRepr and TextDoc
def op_textReprInit(w):
    return op_htmlReprInit(w, D.TextRepr)


def op_textRepr1(w):
    return op_repr1(w, D.TextRepr)


def op_textReprString(w):
    return op_reprString(w, D.TextRepr)


def op_textReprInstance(w):
    return op_reprInstance(w, D.TextRepr)


def op_textRoutine(w):
    return op_docRoutine(w, True)


def op_textModule(w):
    return op_docModule(w, True)


def op_textClass(w):
    return op_docClass(w, True)


def plain(w, **gives):
    return make_self(D.TextDoc, w, gives)


def op_bold(w):
    t = textish(w, pieces(w.rng, ["a", "\b", "é", "\n", " ", "\U0001f600"]), .2)
    return [t], None, [], lambda: D.TextDoc.bold(plain(w), t)


def op_plainBold(w):
    t = thing(w)
    return [t], None, [], lambda: D._PlainTextDoc.bold(plain(w), t)


def op_indent(w):
    r = w.rng
    t = textish(w, pieces(r, ["\n", "\n", " ", "a", "\t", "é", "\u3000", "\x0c", "\r", "x  ", "\x1f"], 10), .15)
    left, call = given(w, "prefix", some=lambda w, n: r.choice(["", " |  ", "    ", "\n", "a\n ", "é", None, 3, True]))
    return Left([t], *left), None, [], lambda: call(D.TextDoc.indent, plain(w), t)


def op_textSection(w):
    t, c = thing(w), thing(w)
    h = plain(w, indent=lines_, bold=text_)
    return [t, c], None, [], lambda: D.TextDoc.section(h, t, c)


def op_textTree(w):
    r = w.rng
    obs = [w.obj() for _ in range(3)]
    parent = r.choice([None, *obs])

    def entry():
        k = r.random()
        if k < .65:
            return DT.Tup.of(w, r.choice([*obs, thing(w)]), DT.Tup.of(w, *r.choice([[], [parent], [parent], [r.choice(obs)], [parent, obs[0]], obs])))
        return [w.obj() for _ in range(r.randrange(3))] if k < .92 else r.choice([None, 3, "x", w.obj()])
    tree = [entry() for _ in range(r.randrange(6))]
    if tree and r.random() < .7:
        tree[0] = DT.Tup.of(w, obs[1], DT.Tup.of(w))
    m = thing(w)
    left, call = given(w, "parent", "prefix", some=lambda w, n: parent if n == "parent" else r.choice(["", "  ", "    ", "é"]))
    h = plain(w, formattree=text_)

    def run():
        with Patch((D, "classname", w.fn("classname", text_))):
            return call(D.TextDoc.formattree, h, tree, m)
    return Left([tree, m], *left), None, [], run


def op_textValue(w):
    o = thing(w)
    h = plain(w, repr=text_)
    return [o], None, [], lambda: D.TextDoc.formatvalue(h, o)


def op_textData(w):
    o = thing(w)
    left, more, call = ignoring(w, "name", "mod", "cl", some=a_name)
    h = plain(w, bold=text_, indent=lines_)

    def run():
        with Patch((D, "getdoc", w.fn("getdoc", doc_text))):
            return call(D.TextDoc.docdata, h, o)
    return Left([o, *more], *left), None, [], run


def op_textOther(w):
    r = w.rng
    o = thing(w)
    left, more, call = ignoring(w, "name", "mod", "parent", some=lambda w, n: r.choice([None, "", 0, "a", "é", "abc"]) if n == "name" else thing(w))
    kw = {"maxlen": r.choice([None, 0, 1, 2, 5, 8, 10, 70, -3, True, False]), "doc": r.choice([None, "", some_text(w), some_text(w)])}
    kw = {n: v for n, v in kw.items() if r.random() < .8}
    h = plain(w, repr=lambda w: r.choice([text_(w), "0123456789", "q" * 90, "'abc'"]), bold=text_, indent=lines_)

    def run():
        with Patch((D, "getdoc", w.fn("getdoc", doc_text))):
            return call(lambda *a, **k: D.TextDoc.docother(*a, **k, **kw), h, o)
    return Left([o, *more], *left, *(kw.get(n, P.LEFT) for n in ("maxlen", "doc"))), None, [], run


# ---- Doc


def doc_self(w, **gives):
    """An object of Doc whose methods with a name in gives are calls, with its two attributes"""
    h = make_self(D.Doc, w, gives)
    h.STDLIB_DIR, h.PYTHONDOCS = w.rng.choice(["/lib", "/lib", "", None, 5]), w.rng.choice(["https://docs/3.15/library", "http://d//", "/d"])
    return h


def named_thing(w, *names, odd=lambda w: None):
    """An object, or a plain value, whose name is one of these, or now and then a value that is no text"""
    o = Kept(w)
    o.gives["__name__"] = lambda w: w.rng.choice([*names, None, 3, odd(w)]) if w.rng.random() < .1 else w.rng.choice(names)
    return o if w.rng.random() < .95 else w.rng.choice([None, 0, "a", True, 10 ** 4300])


def op_document(w):
    r = w.rng
    o = thing(w)
    left, more, call = ignoring(w, "name", some=lambda w, n: thing(w))
    old, P.EXC = P.EXC, [AttributeError, AttributeError, *P.EXC[:9], KeyError, TypeError]
    w.bad = r.choice([0, .1, .3])
    one = r.choice(["ismodule", "isclass", "isroutine", "isdatadescriptor", None])
    h = doc_self(w, docmodule=thing, docclass=thing, docroutine=thing, docdata=thing, docother=thing)

    def run():
        try:
            with Patch((D, "inspect", fake(**{n: w.fn("inspect." + n, lambda w, n=n: n == one if r.random() < .95 else truth(w)) for n in ("ismodule", "isclass", "isroutine", "isdatadescriptor")}))):
                return call(D.Doc.document, h, o)
        finally:
            P.EXC = old
    return Left([o, *more], *left), None, [], run


def type_of(w):
    return D, "type", w.fn("type", lambda w: named_thing(w, "int", "é", "x" * 90, "", odd=Said))


def op_fail(w):
    o = thing(w)
    left, more, call = ignoring(w, "name", some=lambda w, n: w.rng.choice([thing(w), Said(w), Said(w), "", 0, "it's", 10 ** 4300]))
    f = w.rng.choice([D.Doc.fail, D.Doc.docmodule, D.Doc.docother, D.Doc.docproperty])

    def run():
        with Patch(type_of(w)):
            return call(f, doc_self(w), o)
    return Left([o, *more], *left), None, [], run


class Pages(Holder):
    """The table of the pages"""

    def __contains__(self, x):
        return bool(self.w.call("in", (x, self), {}, lambda w: w.rng.random() < .9))

    def __getitem__(self, x):
        return self.w.call("getitem", (self, x), {}, lambda w: w.rng.choice(["os.html#module-os", "os", "", "é", None, 5, Ob(w)]), [KeyError])


def importing(w, **names):
    """`from pydoc_data import x` and `import pydoc_data.x` in pydoc, as calls; names has for each x a function that gives it"""
    def get(name, globals=None, locals=None, fromlist=(), level=0):
        if globals and globals.get("__name__") == "pydoc" and name.split(".")[0] == "pydoc_data":
            x = name.split(".")[1] if "." in name else fromlist[0]
            v = w.call("import " + name if "." in name else "from pydoc_data import " + x, (), {}, names[x], [ImportError, ModuleNotFoundError])
            return v if "." in name else fake(**{x: v})
        return P.IMPORT(name, globals, locals, fromlist, level)
    return P.BUILTINS, "__import__", get


def op_getDocLoc(w):
    r = w.rng
    w.bad = r.choice([0, 0, .06])
    o = named_thing(w, *(["os", "os", "xml", "é", "xml.etree", "test.test_pydoc.pydoc_mod"] if r.random() < .3 else ["os", "xml.dom"]))
    left, call = given(w, "basedir", some=lambda w, n: r.choice([None, "/x", "", w.obj()]))
    h = doc_self(w, _is_stdlib_module=lambda w: r.random() < .9)
    place = lambda w: textish(w, r.choice(["https://docs.python.org/3.15/library", "https://d/", "http://d///", "http://", "https://", "httpS://d", "http:/d", "/usr/doc", "/usr/doc/", "", " http://d"]))

    def docs(w):
        m = Ob(w)
        m.gives["module_docs"] = Pages
        return m if r.random() < .95 else r.choice([None, 0, 1, ""])

    def run():
        with Patch((D, "os", fake(environ=fake(get=w.fn("os.environ.get", place)), path=fake(join=w.fn("os.path.join", P.anystr)))), importing(w, module_docs=docs)):
            return call(D.Doc.getdocloc, h, o)
    return Left([o], *left), h, ["STDLIB_DIR", "PYTHONDOCS"], run


def quiet(w):
    """warnings.catch_warnings, whose exit hides nothing"""
    return D, "warnings", fake(catch_warnings=w.fn("warnings.catch_warnings", Exits), simplefilter=w.fn("warnings.simplefilter"), filterwarnings=w.fn("warnings.filterwarnings"), warn=w.fn("warnings.warn"))


def op_getVersion(w):
    o, h = thing(w), doc_self(w, _is_stdlib_module=truth)
    w.bad = w.rng.choice([0, .06])

    def run():
        with Patch(quiet(w), (D, "getattr", w.fn("getattr", lambda w: w.rng.choice([None, "", "1.0", 3, 10 ** 4300, True, Said(w), Said(w)]), [AttributeError]))):
            return D.Doc._get_version(h, o)
    return [o], None, [], run


def op_isStdlib(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    bare = ["errno", "exceptions", "gc", "marshal", "posix", "signal", "sys", "_thread", "zipimport"]
    o = named_thing(w, *(["os", "sys", "posixpath", "", "é", *bare] if r.random() < .4 else ["os", "xml.dom"]))
    left, call = given(w, "basedir", some=lambda w, n: r.choice([None, "/x", "", w.obj()]))
    lib = r.choice(["/lib", "/lib", "", "/src/Lib"])
    files = lambda w: textish(w, r.choice([lib + "/os.py", lib + "/os.py", lib + "/site-packages/x.py", lib + "/site-packages", "/lib", "/libx/a.py", "/x/os.py", ""]), .04)
    path = fake(join=w.fn("os.path.join", lambda w: textish(w, lib + "/site-packages", .04)), normcase=w.fn("os.path.normcase", lambda w: textish(w, lib, .04)))
    h = doc_self(w)

    def abs_(o):
        old, w.bad = w.bad, .25
        try:
            return w.call("inspect.getabsfile", (o,), {}, files, [TypeError, TypeError, AttributeError])
        finally:
            w.bad = old

    def run():
        with Patch((D, "inspect", fake(getabsfile=abs_)), (D, "sysconfig", fake(is_python_build=w.fn("sysconfig.is_python_build", truth), get_config_var=w.fn("sysconfig.get_config_var", lambda w: r.choice([None, "", "/src", "/src"])))),
                   (D, "os", module("os", path=path)), (D, "isinstance", lambda a, b: w.call("isinstance", (a, b), {}, lambda w: r.random() < .9))):
            return call(D.Doc._is_stdlib_module, h, o)
    return Left([o], *left), h, ["STDLIB_DIR"], run


# ---- render_doc, doc, writedoc


class Global(Kept):
    """An object that a global name has: it is written down by this name, and its methods are asked for by calls"""
    known = None

    def __init__(self, w, name, *methods):
        super().__init__(w)
        self.known = name
        self.gives.update({m: Fn for m in methods})


def op_pager(w):
    t = thing(w)
    left, call = given(w, "title", some=lambda w, n: thing(w))
    s = fake()
    f = D.pager

    def run():
        with Patch((D, "get_pager", w.fn("get_pager", Fn)), (D, "pager", f)):
            try:
                return call(f, t)
            finally:
                if D.pager is not f:
                    s.pager = D.pager
    return Left([t], *left), None, [], run, [], [("pydoc.", s, "pager")]


class Percent(Ob):
    """A title that is no text"""

    def __mod__(self, x):
        return self.w.call("%", (self, x), {}, text_)


TITLES = ["Help on %s:", "%s", "", "a", "%%", "%", "%s%", "100%% %s", "%%s", "%s%s", "%s %% %s", "é%s\n", "%%%s%%", "x %", "%s%%%", "abc%%%", "%s\udc80"]


def op_renderDoc(w):
    r = w.rng
    w.bad = r.choice([0, 0, .03])
    o = thing(w)
    if isinstance(o, Ob):
        o = Kept(w)
        o.gives["__origin__"] = lambda w: thing(w)
    name = r.choice([None, None, "", "f", "a.b", "a.b.c", ".", "a.", ".a", "é.x"])

    def some(w, n):
        if n == "title":
            return r.choice([None, 5, True, Percent(w), Percent(w)]) if r.random() < .1 else r.choice(TITLES)
        if n == "renderer":
            x = Ob(w)
            x.gives["document"] = Fn
            return r.choice([None, x, x, x, 0, "a"])
        return thing(w)
    left, call = given(w, "title", "forceload", "renderer", some=some)
    rare = lambda w: r.random() < .12 and truth(w)
    said = lambda w: r.choice(["doc", "", "é\n", None, 3, Named(w)] if r.random() < .3 else ["doc\n"])

    class Doc(Fn):
        def __call__(self, *a):
            return self.w.call("call", (self, *a), {}, said)

    def module_(w):
        m = o if r.random() < .15 else None if r.random() < .2 else named_thing(w, "m", "a.b", "é", "")
        return o if type(m) is int and m == o else m  # equal ints are one value of the model, and here one object
    t = Global(w, "text")
    t.gives["document"] = Doc
    if left[2] is not P.LEFT and isinstance(left[2], Ob):
        left[2].gives["document"] = Doc

    def run():
        with Patch((D, "resolve", w.fn("resolve", lambda w: (o, name))), (D, "describe", w.fn("describe", lambda w: r.choice(["class C", "", "%s", "é"]))), (D, "text", t), (D, "_getdoc", w.fn("_getdoc", rare)), (D, "type", w.fn("type", Ob)), (D, "hasattr", w.fn("hasattr", lambda w: r.random() < .4)),
                   (D, "inspect", fake(getmodule=w.fn("inspect.getmodule", module_), **{n: w.fn("inspect." + n, rare) for n in ("ismodule", "isclass", "isroutine", "isdatadescriptor")}))):
            return call(D.render_doc, thing_)
    thing_ = thing(w)
    return Left([thing_], *left), None, [], run


class Gone(ModuleNotFoundError):
    pass


class Writer(Ob):
    def __init__(self, w):
        super().__init__(w)
        self.gives["write"] = Fn


def op_doc(w):
    r = w.rng
    w.bad = r.choice([0, .1, .3])
    t = r.choice([thing(w), thing(w), "a.b", ""])
    left, call = given(w, "title", "forceload", "output", "is_cli", some=lambda w, n: r.choice([None, Writer(w), Writer(w), 0, "a"]) if n == "output" else truth(w) if n == "is_cli" else thing(w))
    old, P.EXC = P.EXC, [*[ImportError, ModuleNotFoundError, Gone] * 5, *P.EXC]
    names = lambda w: r.choice([None, None, 3, Ob(w), "", "A.f", "é"])

    def type__(w):
        o = Kept(w)
        o.gives["__name__"] = lambda w: r.choice(["int", "é", ""])
        return o

    def run():
        try:
            with Patch((D, "getattr", w.fn("getattr", names)), (D, "type", w.fn("type", type__)), (D, "render_doc", w.fn("render_doc", thing)), (D, "pager", w.fn("pager", thing)), (D, "print", w.fn("print")), (D, "plaintext", Global(w, "plaintext"))):
                return call(D.doc, t)
        finally:
            P.EXC = old
    return Left([t], *left), None, [], run


class Opened(Exits):
    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, Writer)


def op_writeDoc(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    t = thing(w)
    left, call = given(w, "forceload")
    name = r.choice([None, "m", "m", "a.b", "", "é", "/x"])

    def run():
        with Patch((D, "resolve", w.fn("resolve", lambda w: (thing(w), name))), (D, "html", Global(w, "html", "page", "document")), (D, "describe", w.fn("describe", text_)), (D, "open", w.fn("open", Opened)), (D, "print", w.fn("print"))):
            return call(D.writedoc, t)
    return Left([t], *left), None, [], run


class Walk:
    """What an iterator gives, and the exception behind it"""

    def __init__(self, items, last=None):
        self.items, self.last = items, last

    def __iter__(self):
        yield from self.items
        if self.last is not None:
            raise self.last


def walking(w):
    r = w.rng
    last = P.make(r.choice([OSError, ImportError, KeyboardInterrupt, SystemExit, KeyError]), "l") if r.random() < .15 else None
    return Walk([(thing(w), r.choice(["a", "a.b", "é", "__main__", "p.__init__"]), r.random() < .5) for _ in range(r.randrange(5))], last)


def op_writeDocs(w):
    d = thing(w)
    left, call = given(w, "pkgpath", "done", some=lambda w, n: thing(w))

    def run():
        with Patch((D, "pkgutil", fake(walk_packages=w.fn("pkgutil.walk_packages", walking))), (D, "writedoc", w.fn("writedoc", thing))):
            return call(D.writedocs, d)
    return Left([d], *left), None, [], run


# ---- Helper


def op_introDoc(w):
    r = w.rng
    info = (r.choice([3, 3, 0, -4, 10 ** 4300]), r.choice([15, 15, 0, 100]), 2, "final", 0)
    env = lambda w: r.choice([None, None, "", "1", "0"])

    def run():
        with Patch((D, "sys", fake(version_info=info)), (D, "os", fake(environ=fake(get=w.fn("os.environ.get", env))))):
            return D._introdoc()
    return [], None, [], run, [["sys.version_info", val(list(info))]]


class Stream(Ob):
    def __init__(self, w):
        super().__init__(w)
        self.gives.update({n: Fn for n in ("write", "flush", "readline")})


GO = D.Helper.__dict__["_GoInteractive"]


def helper(w, *called, own={}, **gives):
    """A Helper: the methods in called and in gives are calls, and so are its properties input and output unless they are the ones that are tested"""
    ns = {"known": "self", **{n: property(lambda self, n=n: w.call("self." + n, (), {}, Stream)) for n in ("input", "output")}, "__call__": lambda self: w.call("self()", (), {}), **own}
    c = type("Helper", (D.Helper,), ns)
    h = c.__new__(c)
    for n in called:
        gives[n] = None
    for n, g in gives.items():
        setattr(h, n, marked("self." + n, w.fn("self." + n, g)))
    return h


def op_helperInit(w):
    left, call = given(w, "input", "output", some=lambda w, n: thing(w))
    h = helper(w)
    return Left([], *left), h, ["_input", "_output"], lambda: call(D.Helper.__init__, h)


def stream_op(name):
    def op(w):
        h = helper(w)
        if w.rng.random() < .97:
            setattr(h, "_" + name, w.rng.choice([None, None, 0, "", w.obj(), w.obj(), "x"]))
        s = fake(stdin=w.obj(), stdout=w.obj(), stderr=w.obj())

        def run():
            with Patch((D, "sys", s)):
                return getattr(D.Helper, name).fget(h)
        return [], h, ["_" + name], run, [["sys." + n, val(v)] for n, v in vars(s).items()]
    return op


op_helperInput, op_helperOutput = stream_op("input"), stream_op("output")


def op_helperRepr(w):
    r = w.rng
    row = lambda: r.choice([[1, 2, 3, "?", 5], ["a", "b", "c", "f", 0], [0, 0, 0, None], ["?", "?"], [], [1, 2, 3, r.choice(["?", "<module>", "??"])]] if r.random() < .5 else [[1, 2, 3, "?"], [1, 2, 3, "f"]])
    frames = lambda w: [tuple(row()) for _ in range(r.choice([0, 1, 2, 2, 3, 3, 4]))]
    h = helper(w, own={"__class__": property(lambda self: vars(self)["__class__"])})
    c = Kept(w)
    c.gives.update({n: lambda w: r.choice(["pydoc", "", "é", None, 3, Said(w)]) for n in ("__module__", "__qualname__")})
    vars(h)["__class__"] = c

    def run():
        with Patch((D, "inspect", fake(stack=w.fn("inspect.stack", frames)))):
            return D.Helper.__repr__(h)
    return [], h, ["__class__"], run


def op_helperCall(w):
    r = w.rng
    w.bad = r.choice([0, .1, .4])
    old, P.EXC = P.EXC, [*[ImportError, ModuleNotFoundError, Gone] * 8, *P.EXC]
    h = helper(w, "help", "intro", "interact")
    h._GoInteractive = GO if r.random() < .9 else w.obj()
    left, call = given(w, "request", some=lambda w, n: r.choice([thing(w), "a", GO, h._GoInteractive]))

    def run():
        try:
            return call(D.Helper.__call__, h)
        finally:
            P.EXC = old
    return Left([], *left), h, ["_GoInteractive"], run


REQUESTS = ["help", "HELP", "'help'", '"help"', "q", "Q", "'q'", "quit", "Exit", "exit ", " quit\n", "'" * 2, "'" * 3, '"' * 3, "'" * 2 + "q" + "'" * 2, "'a'b'", "'a\"", "", "  ", "\n", "os.path", "'os'", "modules spam", "\u212a", "'\u3000'", "' q '", "'" * 4, "'\udc80'", "\x1fquit\x1f", "+", "'+'", "İ"]


def op_interact(w):
    r = w.rng
    old, P.EXC = P.EXC, [*[KeyboardInterrupt, EOFError, P.EOF2, P.KI2] * 3, *P.EXC]
    w.bad = r.choice([.03, .1])
    n = [0]

    def line(w):
        n[0] += 1
        if n[0] > 25:
            return "quit"
        return r.choice([None, 0, 5, True]) if r.random() < .02 else r.choice(REQUESTS)
    h = helper(w, "help", "intro", getline=line)

    def run():
        try:
            return D.Helper.interact(h)
        finally:
            P.EXC = old
    return [], h, [], run


def op_getLine(w):
    t = thing(w)
    h = helper(w)
    s = fake(stdin=Stream(w))
    type(h).input = property(lambda self: w.call("self.input", (), {}, lambda w: s.stdin if w.rng.random() < .4 else Stream(w)))

    def run():
        with Patch((D, "sys", s), (D, "input", w.fn("input", text_))):
            return D.Helper.getline(h, t)
    return [t], h, [], run, [["sys.stdin", val(s.stdin)]]


def op_helperIntro(w):
    h = helper(w)

    def run():
        with Patch((D, "_introdoc", w.fn("_introdoc", thing))):
            return D.Helper.intro(h)
    return [], h, [], run


REAL = {n: getattr(D.Helper, n) for n in ("symbols", "keywords", "topics")}


def tables(w, h):
    """The tables of the class, or small ones, with other values too"""
    r = w.rng
    if r.random() < .6:
        for n, v in REAL.items():
            setattr(h, n, v)
    else:
        value = lambda: r.choice([None, "", 0, "B", "a", ("l", "a B"), ("l", ""), ("l", None), ("é", " x  y\n"), ("l", "p\u3000q")])
        for n in REAL:
            setattr(h, n, {k: value() if n != "symbols" else r.choice(["B", "a b", "", " a", "a  b", None, 3]) for k in r.sample(["a", "B", "", "+", "None", "é", "x y"], r.randrange(6))})
    return h


def topic_name(w):
    r = w.rng
    return r.choice([*r.sample(list(REAL["keywords"]), 3), *r.sample(list(REAL["topics"]), 3), *r.sample(list(REAL["symbols"]), 2), "a", "B", "", "+", "x y", "é"]) if r.random() < .9 else thing(w)


def op_helperHelp(w):
    r = w.rng
    w.bad = r.choice([0, .05])
    h = tables(w, helper(w, "listkeywords", "listsymbols", "listtopics", "listmodules", "showsymbol", "showtopic"))
    h._output = r.choice([None, w.obj()])
    t = topic_name(w) if r.random() < .4 else thing(w) if r.random() < .3 else r.choice(["keywords", "symbols", "topics", "modules", "modules a", "modules  a b", "modules\ta", "modules \u3000é b", "modulesa", "Modules a", "keyword", "", " ", "True", "False", "None", "true", "os.path", "é"])
    if isinstance(t, str) and r.random() < .4:
        t = r.choice([" ", "\n", "\u3000", "\x1f"]) + t + r.choice(["", " ", "\n"])
    left, call = given(w, "is_cli", some=lambda w, n: truth(w))

    def run():
        with Patch((D, "doc", w.fn("doc", thing)), (D, "isinstance", lambda a, b: isinstance(a, b) if b is str else w.call("isinstance", (a, b), {}, lambda w: r.random() < .3))):
            return call(D.Helper.help, h, t)
    return Left([t], *left), h, ["_output", *REAL], run


def op_helperList(w):
    r = w.rng
    w.bad = r.choice([0, 0, .01])
    items = [r.choice(["a", "b", "ab", "B", "é", "", "x" * 25, "x" * 19, "x" * 20, "z", "zz", "\udc80"]) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 13]))]
    left, call = given(w, "columns", "width", some=lambda w, n: r.choice([1, 2, 3, 4, 5, 7, 0, -1, -2, True, 40]) if n == "columns" else r.choice([80, 79, 10, 3, 0, -5, True, 40, 17, -2 ** 70, 2 ** 70]))
    h = helper(w)
    path = ["specialized *", False]

    def run():
        try:
            return call(D.Helper.list, h, items)
        except OverflowError as e:
            path[1] = "C ssize_t" in str(e)
            raise
    return Left([list(items)], *left), h, [], run, [path]


def names_op(name):
    def op(w):
        h = tables(w, helper(w, "list"))
        return [], h, list(REAL), lambda: getattr(D.Helper, name)(h)
    return op


op_listKeywords, op_listSymbols, op_listTopics = map(names_op, ["listkeywords", "listsymbols", "listtopics"])


class Items(Holder):
    def __getitem__(self, x):
        old, self.w.bad = self.w.bad, self.w.rng.choice([0, 0, .5])
        try:
            return self.w.call("getitem", (self, x), {}, lambda w: textish(w, w.rng.choice(["text", "\n a \n\n", "", "é\x1f", "a\nb"]), .04), [KeyError, KeyError, IndexError])
        finally:
            self.w.bad = old


def topic_texts(w):
    m, t = Ob(w), Ob(w)
    m.gives["topics"], t.gives["topics"] = lambda w: t, Items
    return m


def topic_op(name):
    def op(w):
        r = w.rng
        w.bad = r.choice([0, 0, .05])
        t = topic_name(w)
        h = tables(w, helper(w, name))
        h._output = r.choice([None, w.obj()])
        left, call = given(w, "more_xrefs", some=lambda w, n: r.choice(["", "x", "a B", None, 0, 5, True]))
        wrap = lambda w: [r.choice(["Related", "é", "", "x y"]) for _ in range(r.randrange(4))]

        def run():
            with Patch(importing(w, topics=topic_texts), (D, "textwrap", fake(wrap=w.fn("textwrap.wrap", wrap))), (D, "pager", w.fn("pager", thing))):
                return call(getattr(D.Helper, name), h, t)
        return Left([t], *left), h, ["_output", "topics", "keywords"], run
    return op


op_showTopic, op_getTopic = topic_op("showtopic"), topic_op("_gettopic")


def op_showSymbol(w):
    h = tables(w, helper(w, "showtopic"))
    t = topic_name(w) if w.rng.random() < .3 else w.rng.choice([*h.symbols, "a"])

    def run():
        try:
            return D.Helper.showsymbol(h, t)
        except KeyError as e:
            if e.args and e.args[0] is t and (isinstance(t, Ob) or isinstance(t, int) and abs(t) >= 10 ** 4300):  # the text of the exception asks for the repr of the key
                raise Keyed(t) from None
            raise
    return [t], h, ["symbols"], run


Keyed = type("KeyError", (KeyError,), {"__str__": lambda self: "<key>"})


class Scan:
    """What a scanner calls, and the exception behind it"""

    def __init__(self, w):
        r = w.rng
        names = ["a", "b", "a.b", "a.__init__", "a.b.__init__", ".__init__", "__init__", "é", "", "x.", "a (package)", "a.__init__x"]
        name = lambda: r.choice([None, 0, 5, -1, True, False]) if r.random() < .04 else r.choice(names)
        self.events = [("callback", r.choice([None, "/x"]), name(), r.choice(["", "about a", "é", None, 5])) if r.random() < .8 else ("onerror", name()) for _ in range(r.randrange(7))]
        self.last = P.make(r.choice([OSError, ImportError, KeyboardInterrupt]), "l") if r.random() < .1 else None


class Scanner(Ob):
    """A ModuleScanner whose run is a call that calls the functions that it gets"""

    @property
    def run(self):
        try:
            f = self.w.call("getattr", (self, "run"), {}, Fn)
        except AttributeError as e:
            self.gives["lost"] = e
            raise
        return lambda *a, **k: self.go(f, a, k)

    def __getattr__(self, n):
        if n == "run":  # the property has raised AttributeError
            raise self.gives.pop("lost")
        return super().__getattr__(n)

    def go(self, f, a, k):
        s = self.w.call("call", (f, *a), k, Scan)
        for e in s.events:
            {"callback": a[0], **k}[e[0]](*e[1:])
        if s.last is not None:
            raise s.last


def op_listModules(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    left, call = given(w, "key", some=lambda w, n: r.choice(["", None, 0, "spam", "é{}", 5, True, 10 ** 4300, "a'b"]))
    h = helper(w, "list")

    def run():
        with Patch((D, "ModuleScanner", w.fn("ModuleScanner", Scanner)), (D, "apropos", w.fn("apropos", thing))):
            return call(D.Helper.listmodules, h)
    return Left([], *left), h, [], run


KEYWORDS = ["", "A", "a", " - ", "É", "x - ", "É SPAM", "İ", "ß", "zz", None, None, None, 0, False, 5, True, "\n"]
DOCS = [None, "", "About A", "É spam\nmore", "\n", "\nx", "a\rb", "x\u2028y", "0", 0, True]


def op_scanRun(w):
    r = w.rng
    w.bad = r.choice([0, 0, .03, .1])
    key = r.choice(KEYWORDS)
    left, call = given(w, "key", "completer", "onerror", some=lambda w, n: key if n == "key" else r.choice([None, 0, "", Fn(w), Fn(w), Fn(w)]))
    scanner, callback = D.ModuleScanner(), Fn(w)
    if r.random() < .5:
        w.sets = [(scanner, "self.", [lambda w: ("quit", w.rng.choice([True, True, 1, "x", False, 0, None]))])]
    names = r.choice([["_abc", "__main__", "É"], ["a"], [], ["__main__"], ["A", "A", ""]])

    def documented(w):
        m = Kept(w)
        m.gives["__doc__"] = lambda w: r.choice(DOCS)
        return m

    def found(w):
        o = Ob(w)
        o.gives["loader"] = lambda w: r.choice([Loader(w), Loader(w), Loader(w), Loader(w), None])
        return r.choice([o, o, o, o, o, None])

    def importer(w):
        o = Ob(w)
        o.gives["find_spec"] = lambda w: giving(w, found)
        return o

    def walk(w):
        l = walking(w)
        l.items = [(importer(w), r.choice(["a", "A.b", "é", "__main__", "p.__init__", ""]), r.random() < .5) for _ in l.items]
        return l

    sys_ = module("sys", rng=r, builtin_module_names=tuple(names))

    def run():
        with Patch((D, "sys", sys_), (D, "__import__", w.fn("__import__", documented)), (D, "pkgutil", fake(walk_packages=w.fn("pkgutil.walk_packages", walk))), (D, "hasattr", w.fn("hasattr", lambda w: r.choice([True, True, False]))),
                   (D, "io", fake(StringIO=w.fn("io.StringIO"))), (D, "source_synopsis", w.fn("source_synopsis", lambda w: r.choice(["About A", "É", None, "", 0, 5, "spam"]))),
                   (D, "importlib", fake(_bootstrap=fake(_load=w.fn("importlib._bootstrap._load", documented, [ImportError, ModuleNotFoundError])))), (D, "getattr", w.fn("getattr", lambda w: r.choice([None, "/a"])))):
            return call(scanner.run, callback)
    return Left([callback], *left), scanner, ["quit"], run, [["sys." + n, val(list(v))] for n, v in vars(sys_).items() if n == "builtin_module_names"]


def giving(w, give):
    """A function whose calls give this"""
    f = Fn(w)
    f.gives["()"] = give
    return f


class Loader(Ob):
    def __init__(self, w):
        super().__init__(w)
        self.gives.update(get_source=lambda w: giving(w, lambda w: w.rng.choice(["", "x", None, Ob(w)])), get_filename=lambda w: giving(w, lambda w: w.rng.choice(["/x.py", None])))


def op_apropos(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    key = r.choice(["a", "", None, 0, 5, w.obj()])

    def run():
        with Patch((D, "warnings", fake(catch_warnings=w.fn("warnings.catch_warnings", Exits), filterwarnings=w.fn("warnings.filterwarnings"))), (D, "ModuleScanner", w.fn("ModuleScanner", Scanner)), (D, "print", w.fn("print"))):
            return D.apropos(key)
    return [key], None, [], run


# ---- the server
def html_stub(w):
    """A class in the place of HTMLDoc: its methods are calls, and a function that is handed over stands there by what it gives"""
    text = lambda w: w.rng.choice(["", "<b>", "é", "T\n", "a=b"])  # always a text: a limit of the entry
    seen = []

    def index(self, dir, shadowed):
        assert not seen and shadowed == {} or seen and shadowed is seen[0]
        seen[:] = [shadowed]
        shadowed["x"] = 1  # a fresh dictionary for the next directory would be found out
        return w.call("html.index", (dir, Marks("seen")), {}, text)
    call = lambda n: lambda self, *a: w.call("html." + n, a, {}, text)
    return type("HTMLDoc", (), {**{n: call(n) for n in ("heading", "bigsection", "section", "markup", "escape")}, "index": index, "multicolumn": lambda self, l, f: w.call("html.multicolumn", (l, [f(x) for x in l]), {}, text), "document": lambda self, *a: w.call("html.document", a, {}, lambda w: w.rng.choice([text(w), Said(w), None]))})


class Marks:
    """Stands for a value that the model knows by a name"""

    def __init__(self, n):
        self.mark = n


URLS = ["", "index", "topics", "keywords", "a.b", "None", "search?key=a", "search?key=", "topic?key=if", "topic?key=a=b", "topic?key=", "get?key=if", "get?key=index", "get?key=", "get?key=a.b", "get?key=None", "x?key=a", "=", "a=b", "é", "index.html=", ".html", "topics.htm"]


def op_urlHandler(w):
    r = w.rng
    w.bad = r.choice([0, 0, .03, .08])
    P.EXC, old = [ValueError, UnicodeDecodeError, *P.EXC], P.EXC
    url = textish(w, r.choice(["/", "/", "", "//"]) + r.choice(URLS) + r.choice(["", "", ".html", ".html.html"]), .02)
    left, call = given(w, "content_type", some=lambda w, n: r.choice(["text/html", "text/html", "text/css", "text/css", "", None, 5, True, "é'", Ob(w), Ob(w), "text/HTML"]))
    sys_ = module("sys", rng=r, builtin_module_names=("b", "__main__", "a"), path=[r.choice(["/a", "", None, 5]) for _ in range(r.randrange(4))])
    some = lambda: r.sample(["if", "b", "a", "a.b", "é", "None", ""], r.randrange(6))
    tables = {n: dict.fromkeys(some(), "") for n in ("topics", "keywords")}

    class Fake:
        topics, keywords = tables["topics"], tables["keywords"]

        def __new__(cls, *a):
            return w.call("Helper", a, {}, made)

    def made(w):
        h = Ob(w)
        h.gives.update(_gettopic=lambda w: giving(w, lambda w: (thing(w), r.choice(["", "", "b a  c\n", "if", " ", None, 0, 5]))), keywords=lambda w: {n: "" for n in [*some(), *(["if"] if r.random() < .5 else [])]})
        return h

    def lines(w):
        return r.choice([["E: x\n"], [], ["a\n", "<b>"]])

    def opened(w):
        f = Exits(w)
        f.gives["readlines"] = lambda w: giving(w, lines)
        return f

    class File(Exits):
        def __enter__(self):
            return self.w.call("__enter__", (self,), {}, opened)
    some_text = lambda w: r.choice(["3.15.2", "é", "", None, 3, Said(w)])

    def formatted(c, e):
        assert c is type(e)
        return w.call("format_exception_only", (Marks("type"), e), {}, lines)

    def run():
        try:
            with Patch((D, "HTMLDoc", html_stub(w)), (D, "sys", sys_), (D, "Helper", Fake), (D, "io", fake(StringIO=w.fn("io.StringIO"))), (D, "locate", w.fn("locate", lambda w: r.choice([None, thing(w), Ob(w)]))), (D, "describe", w.fn("describe", lambda w: r.choice(["module a", "é", None, 5, Said(w)]))),
                       (D, "warnings", fake(catch_warnings=w.fn("warnings.catch_warnings", Exits), filterwarnings=w.fn("warnings.filterwarnings"))), (D, "ModuleScanner", w.fn("ModuleScanner", Scanner)), (D, "format_exception_only", formatted), (D, "__file__", "/lib/pydoc.py"), (D, "open", w.fn("open", File)),
                       (D, "platform", fake(python_version=w.fn("platform.python_version", some_text), python_compiler=w.fn("platform.python_compiler", some_text), platform=w.fn("platform.platform", some_text), python_build=w.fn("platform.python_build", lambda w: r.choice([("main", "x"), ("main", "x"), (None,), (Said(w), ""), ()])))),
                       (D, "os", fake(path=fake(realpath=w.fn("os.path.realpath"), dirname=w.fn("os.path.dirname"), join=w.fn("os.path.join"))))):
                return call(D._url_handler, url)
        finally:
            P.EXC = old
    attrs = [["sys." + n, val(list(v))] for n, v in vars(sys_).items() if n in ("builtin_module_names", "path")] + [["Helper." + n, val(v)] for n, v in tables.items()] + [["pydoc.__file__", "/lib/pydoc.py"]]
    return Left([url], *left), None, [], run, attrs


class Waiting:
    """In the place of threading.Thread, whose start would open a socket"""
    w = None

    def __init__(self):
        if self.w:
            self.w.begin(self)

    def start(self):
        if self.w:
            return self.w.call("thread.start")
        self.serving = self.docserver = True


with Patch((threading, "Thread", Waiting)):
    THREAD = type(D._start_server(None, "h", 0))
CELLS = dict(zip(THREAD.run.__code__.co_freevars, THREAD.run.__closure__))
SERVER, HANDLER = CELLS["DocServer"].cell_contents, CELLS["DocHandler"].cell_contents
KNOWN += [(D._url_handler, "_url_handler"), (http.server.HTTPServer, "http.server.HTTPServer"), (email.message.Message, "email.message.Message")]


def made(w, cls, prefix, methods=(), give=None, **attrs):
    """An object of the class without its __init__: these attributes, and calls in the place of its methods"""
    o = cls.__new__(cls)
    KNOWN[3:] = [(o, prefix)]
    for n in methods:
        setattr(o, n, w.fn(prefix + "." + n, give))
    for n, v in attrs.items():
        if w.rng.random() < .98:
            setattr(o, n, v)
    return o, [[prefix + "." + n, val(v)] for n, v in vars(o).items() if n in attrs]


class Bytes(str):
    """A text whose encode is a call"""


def op_doGet(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    path = lambda w: textish(w, r.choice(["/a.css", ".css", "/a.html", "", "/a.css?", "/x.CSS", "css", "/\udc80.css"]), .02)

    def page(w):
        t = Bytes(r.choice(["", "<b>", "é", "\udc80", "\U0001f600"]))
        t.encode = lambda *a: w.call("encode", (t, *a))
        o = Ob(w)
        o.gives["encode"] = Fn
        return r.choice([t, t, t, None, 5, o])
    h, attrs = made(w, HANDLER, "handler", ["send_response", "send_header", "end_headers"], path=path(w), wfile=r.choice([Stream(w), Stream(w), Stream(w), None]), urlhandler=giving(w, page))
    if r.random() < .3:
        w.sets = [(h, "handler.", [lambda w: ("path", path(w))])]
    return [], None, [], h.do_GET, attrs


def op_logMessage(w):
    a = [thing(w) for _ in range(w.rng.randrange(4))]
    h, _ = made(w, HANDLER, "handler")
    return a, None, [], lambda: h.log_message(*a)


def op_serverInit(w):
    a = [thing(w) for _ in range(3)]
    s, attrs = made(w, SERVER, "server", handler=w.obj())
    s.base = fake(__init__=w.fn("server.base.__init__"))
    return a, None, [], lambda: SERVER.__init__(s, *a), attrs, [("server.", s, n) for n in ("host", "address", "callback", "quit")]


def ending(w, give, n=25):
    """A function that raises something when it is called too often"""
    left = [n]

    def f(w):
        left[0] -= 1
        if left[0] == 0:
            w.bad = 1
        return give(w)
    return f


def op_serveUntil(w):
    r = w.rng
    w.bad = r.choice([0, 0, .02])
    s, attrs = made(w, SERVER, "server", ["handle_request", "server_close"], quit=r.choice([False, False, False, None, 0, True, "x"]))
    s.socket = fake(fileno=w.fn("server.socket.fileno", lambda w: r.randrange(9)))
    w.sets = [(s, "server.", [lambda w: ("quit", r.choice([True, True, 1, 0, None, w.obj()]))])]

    def run():
        with Patch((select, "select", w.fn("select.select", ending(w, lambda w: ([3] if r.random() < .5 else [], [], []))))):
            return s.serve_until_quit()
    return [], None, [], run, attrs, [("server.", s, "quit")]


def op_activate(w):
    r = w.rng
    s, attrs = made(w, SERVER, "server", callback=r.choice([None, 0, w.fn("server.callback"), w.fn("server.callback"), w.fn("server.callback")]))
    s.base = fake(server_activate=w.fn("server.base.server_activate"))
    attrs = [[n, {"m": "server.callback"} if callable(vars(s).get("callback")) else v] for n, v in attrs]
    return [], None, [], s.server_activate, attrs


class Named_(types.SimpleNamespace):
    """A class to which attributes are given"""


def op_threadRun(w):
    r = w.rng
    w.bad = r.choice([0, 0, .1, .3])
    t, attrs = made(w, THREAD, "thread", urlhandler=thing(w), host=thing(w), port=r.choice([0, 80, None]))
    t.ready = Marks("thread.ready")
    old = {n: c.cell_contents for n, c in CELLS.items()}

    def server(w):
        o = Ob(w)
        o.gives["serve_until_quit"] = Fn
        return r.choice([o, o, o, o, None])

    class Server(Named_):
        def __call__(self, *a):
            return w.call("DocServer", a, {}, server)
    s, h = Server(), Named_()
    KNOWN.append((h, "DocHandler"))

    def run():
        CELLS["DocServer"].cell_contents, CELLS["DocHandler"].cell_contents = s, h
        try:
            with Patch((D, "staticmethod", lambda f: [Marks("staticmethod"), f])):
                return t.run()
        finally:
            for n, c in CELLS.items():
                c.cell_contents = old[n]
    return [], None, [], run, attrs, [("thread.", t, "docserver"), ("thread.", t, "error"), ("DocServer.", s, "base"), ("DocServer.", s, "handler"), ("DocHandler.", h, "MessageClass"), ("DocHandler.", h, "urlhandler")]


def op_ready(w):
    r = w.rng
    w.bad = r.choice([0, 0, .1])
    s = Ob(w)
    host = lambda w: r.choice(["localhost", "", "é", None, 5, 10 ** 4300, Said(w)])
    port = lambda w: r.choice([80, 80, 0, -1, True, False, None, "80", 10 ** 4300])
    s.gives.update(host=host, server_port=port)
    t, _ = made(w, THREAD, "thread")
    if r.random() < .3:
        w.sets = [(t, "thread.", [lambda w: ("host", host(w)), lambda w: ("port", port(w))])]
    s = s if r.random() < .95 else r.choice(NONTEXT + ["x"])
    return [s], None, [], lambda: t.ready(s), [], [("thread.", t, n) for n in ("serving", "host", "port", "url")]


class Set(Ob):
    def __setattr__(self, n, v):
        if n == "quit":
            return self.w.call("setattr", (self, n, v))
        super().__setattr__(n, v)


def op_stop(w):
    r = w.rng
    t, attrs = made(w, THREAD, "thread", ["join"], docserver=r.choice([Set(w), Set(w), Set(w), None, 0, "x", True]), serving=True, url="u")
    w.sets = [(t, "thread.", [lambda w: ("serving", r.choice([True, False]))])]
    return [], None, [], t.stop, attrs, [("thread.", t, n) for n in ("docserver", "serving", "url")]


def op_startServer(w):
    r = w.rng
    w.bad = r.choice([0, 0, .02])
    a = [thing(w), thing(w), r.choice([0, 80, "80", "x", None, True])]
    also = []

    def begin(t):
        KNOWN[3:] = [(t, "thread")]
        also.extend(("thread.", t, n) for n in ("urlhandler", "host", "port", "serving", "error", "docserver"))
        w.sets = [(t, "thread.", [lambda w: ("serving", r.choice([True, True, True, False])), lambda w: ("docserver", r.choice([w.obj(), w.obj(), w.obj(), None])), lambda w: ("error", r.choice([None, w.obj(), ""]))])]
        w.call("threading.Thread.__init__", (t,))
    w.begin = begin

    def run():
        Waiting.w = w
        try:
            with Patch((threading, "Thread", Waiting), (D, "int", w.fn("int", lambda w: r.choice([0, 80]), [ValueError, TypeError])), (D, "time", fake(sleep=w.fn("time.sleep", ending(w, lambda w: None, 45))))):
                return D._start_server(*a)
        finally:
            Waiting.w = None
    return a, None, [], run, [], also


def op_browse(w):
    r = w.rng
    old, P.EXC = P.EXC, [*[KeyboardInterrupt, EOFError, P.EOF2, P.KI2] * 3, *P.EXC]
    w.bad = r.choice([0, 0, .03, .1])
    k = {n: v for n, v in (("port", thing(w)), ("open_browser", thing(w)), ("hostname", thing(w))) if r.random() < .5}
    n = [0]

    def line(w):
        n[0] += 1
        return "q" if n[0] > 25 else r.choice([None, 0, 5, True]) if r.random() < .02 else r.choice(["b", "B", "", "x", "quit", " q", "b ", "Q", "q", "é"])

    def thread(w):
        t = Ob(w)
        t.gives.update(error=lambda w: r.choice([None, None, None, None, None, "", w.obj(), "e"]), serving=lambda w: r.choice([True] * 12 + [1, w.obj(), False, None]), stop=Fn, url=lambda w: r.choice(["http://h:1/", None]))
        return t if r.random() < .98 else None

    def run():
        try:
            with Patch((D, "_start_server", w.fn("_start_server", thread)), (D, "print", w.fn("print")), (D, "input", w.fn("input", line)), (webbrowser, "open", w.fn("webbrowser.open"))):
                return D.browse(k["port"], **{n: v for n, v in k.items() if n != "port"}) if "port" in k and r.random() < .5 else D.browse(**k)
        finally:
            P.EXC = old
    return Left([], *(k.get(n, P.LEFT) for n in ("port", "open_browser", "hostname"))), None, [], run


# ---- the command line
def op_isPath(w):
    r = w.rng
    x = thing(w) if r.random() < .3 else r.choice(["/", "a/b", "a", "", "a\\b", "//", "é/", "a:b"])
    o = module("os", rng=r, sep=r.choice(["/", "/", "\\", "a/", ""]))

    def run():
        with Patch((D, "os", o)):
            return D.ispath(x)
    return [x], None, [], run, [["os." + n, val(v)] for n, v in vars(o).items() if n == "sep"]


DIRS = ["/a", "/b", "/lib", "/a/", "é", ".", ""]


class Lst(list):
    """A list that is known by its number; a copy of it is a new one, whose number the world gives"""
    known = None

    def copy(self):
        o = self.w.call("new list", (), {}, lambda w: w.obj())
        return self.lists.add(self, o.n)


class Lists:
    """All such lists, as attributes with their numbers as names; one that is set gets other members"""

    def __init__(self, w):
        object.__setattr__(self, "all", {})
        object.__setattr__(self, "w", w)

    def add(self, items, n=None):
        l = Lst(items)
        l.n, l.w, l.lists = n or self.w.obj().n, self.w, self
        self.all[str(l.n)] = l
        return l

    def __setattr__(self, n, v):
        self.all[n][:] = v

    @property
    def __dict__(self):
        return {n: list(l) for n, l in self.all.items()}

    def attrs(self):
        return [["list " + n, val(v)] for n, v in vars(self).items()]


class All(list):
    """What is compared at the end: the lists that are there then"""

    def __init__(self, lists, *more):
        super().__init__(more)
        self.lists = lists

    def __iter__(self):
        return iter([*list.__iter__(self), *(("list ", self.lists, n) for n in self.lists.all)])


def changing(lists, w, give):
    """Now and then a call changes the members of a list that is there"""
    return (lists, "list ", [lambda w: (w.rng.choice(list(lists.all)), [give() for _ in range(w.rng.randrange(4))])])


def op_revisedPath(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05])
    lists = Lists(w)
    l = lists.add(r.choice(DIRS[:5] if r.random() < .93 else [*DIRS, None, w.obj()]) for _ in range(r.randrange(7)))
    before = lists.attrs()
    if r.random() < .3:
        w.sets = [changing(lists, w, lambda: r.choice(["/a", "/b", "/c", "/d", "é", ""]))]
    a = thing(w)
    place = lambda w: r.choice(["/a", "/b", "/c", "/lib", "/c", None if r.random() < .1 else "/d"])
    o = module("os", rng=r, curdir=".")
    o.getcwd, o.path = w.fn("os.getcwd", place), fake(dirname=w.fn("os.path.dirname", place), samefile=w.fn("os.path.samefile", truth, [OSError, FileNotFoundError]))

    def run():
        with Patch((D, "os", o), (D, "__file__", "/lib/pydoc.py")):
            return D._get_revised_path(l, a)
    return [l, a], None, [], run, [["os." + n, val(v)] for n, v in vars(o).items() if n == "curdir"] + [["pydoc.__file__", "/lib/pydoc.py"]] + before, All(lists)


def op_adjustPath(w):
    r = w.rng
    lists = Lists(w)
    path, *others = [lists.add(r.choice(DIRS) for _ in range(r.randrange(4))) for _ in range(4)]
    s = module("sys", rng=r, path=path, argv=[thing(w) for _ in range(r.randrange(3))])
    before = lists.attrs()
    w.sets = [changing(lists, w, lambda: r.choice(DIRS)), (s, "sys.", [lambda w: ("path", r.choice([path, *others]))])]

    def run():
        with Patch((D, "sys", s), (D, "_get_revised_path", w.fn("_get_revised_path", lambda w: r.choice([None, path, *others, *others])))):
            return D._adjust_cli_sys_path()
    return [], None, [], run, [["sys." + n, val(v)] for n, v in vars(s).items() if n in ("path", "argv")] + before, All(lists, ("sys.", s, "path"))


class BadOption(getopt.GetoptError):
    __str__ = Exception.__str__


class Broken(D.ErrorDuringImport):
    __init__, __str__ = Exception.__init__, Exception.__str__


def op_cli(w):
    r = w.rng
    w.bad = r.choice([0, 0, .05, .15])
    P.EXC, old = [BadOption, Broken, ImportError, ModuleNotFoundError, SystemExit, *P.EXC], P.EXC
    names = ["a", "a.b", "x/y.py", "é/", "é'", "-b", "keywords", ""]
    options = ["-b", "-w", "-w", "-w", "-p", "80", "-n", "h", "-k", "é", "-n1", "-px", "-bw", "-z", "-"]
    argv = ["/usr/bin/pydoc.x.py", *(r.choice(options) for _ in range(r.randrange(4) if r.random() < .6 else 0)), *(r.choice(names) for _ in range(r.randrange(4)))][r.random() < .02:]

    def parsed(w):
        if r.random() < .6:
            try:
                return real(argv[1:], "bk:n:p:w")
            except getopt.GetoptError:
                return [], []
        return [(r.choice(["-b", "-w", "-w", "-w", "-p", "-n", "-k", "--x"]), r.choice(["", "é", "80"])) for _ in range(r.randrange(4))], [r.choice([*names, None, 5]) for _ in range(r.randrange(4))]
    real = getopt.getopt
    some = lambda w: r.random() < .6
    s = module("sys", rng=r, lack=.01, argv=argv)
    s.exit = w.fn("sys.exit", None, [SystemExit] * 5) if r.random() < .3 else lambda *a: leaving(w, a)
    o = module("os", rng=r, lack=.02, sep=r.choice(["/", "\\"]))
    o.path = fake(basename=w.fn("os.path.basename", lambda w: r.choice(["pydoc.py", "é", ""])), splitext=w.fn("os.path.splitext", lambda w: r.choice([("pydoc", ".py"), ("pydoc", ".py"), ("é", ""), ()])), exists=w.fn("os.path.exists", some), isfile=w.fn("os.path.isfile", some), isdir=w.fn("os.path.isdir", some))

    def run():
        try:
            with Patch((getopt, "getopt", w.fn("getopt.getopt", parsed)), (D, "sys", s), (D, "os", o), (D, "help", fake(help=w.fn("help.help"))), *((D, n, w.fn(n)) for n in ("_adjust_cli_sys_path", "apropos", "browse", "importfile", "writedocs", "writedoc", "print")),
                       (D, "ispath", w.fn("ispath", some))):
                return D.cli()
        finally:
            P.EXC = old
    return [], None, [], run, [["sys.argv", argv]] * ("argv" in vars(s)) + [["os." + n, v] for n, v in vars(o).items() if n == "sep"]


def leaving(w, a):
    """sys.exit as it is: it raises SystemExit"""
    old, w.bad = w.bad, 1
    rng, w.rng = w.rng, Least()
    try:
        w.call("sys.exit", a, {}, None, [SystemExit])
    finally:
        w.bad, w.rng = old, rng


class Least:
    """Chooses the first of all"""

    def random(self):
        return 0

    def choice(self, l):
        return l[0]


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"browse": 6, "cli": 10, "startServer": 4, "serveUntil": 3, "threadRun": 3, "ready": 3, "revisedPath": 4, "doGet": 3, "urlHandler": 20, "scanRun": 12, "apropos": 3, "interact": 5, "helperHelp": 6, "helperList": 4, "showTopic": 7, "getTopic": 4, "listModules": 4, "helperCall": 2, "helperRepr": 2, "renderDoc": 10, "doc": 6, "writeDoc": 3, "document": 5, "getDocLoc": 6, "isStdlib": 6, "getVersion": 2, "fail": 2, "textModule": 14, "textClass": 16, "textRoutine": 14, "textTree": 4, "textOther": 6, "indent": 4, "textData": 2, "textReprString": 4, "textRepr1": 4, "textReprInstance": 2, "textSection": 2, "docModule": 14, "docClass": 14, "docRoutine": 14, "markup": 12, "reprString": 5, "repr1": 4, "section": 4, "classLink": 3, "parentLink": 5, "formatTree": 4, "index": 3, "modPkgLink": 2, "multicolumn": 2, "nameLink": 2, "docData": 2, "reprInstance": 2, "sourceSynopsis": 7, "synopsis": 10, "importErr": 2, "importErrStr": 2, "importFile": 4, "safeImport": 9, "describe": 6, "locate": 5, "resolve": 2, "visible": 6, "allMethods": 2, "classify": 3, "sortAttrs": 4, "argSpec": 5, "getDoc": 3, "splitDoc": 3, "parentName": 3, "replace": 3, "stripId": 3, "cram": 2, "className": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, holder, names, run, *more = OPS[name](w)
    attrs = [["self." + n, val(v)] for n, v in vars(holder).items() if n in names] if holder is not None else []
    args_ = [val(a) for a in args]
    left = [None if x is None else [val(x[0])] for x in getattr(args, "left", [])]
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except P.Shape:
        raise
    except BaseException as e:
        r = ["exc", type(e).__name__, val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    attrs += more[0] if more else []
    also = more[1] if more[1:] else []
    now = [([val(vars(holder)[n])] if n in vars(holder) else None) for n in names] + [[val(vars(o)[n])] if n in vars(o) else None for _, o, n in also]
    return {"mod": "textlibs", "fn": "pyd.run", "op": name, "args": args_, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in names] + [p + n for p, _, n in also], "_py": [r, w.log, now]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    warnings.simplefilter("ignore")
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
