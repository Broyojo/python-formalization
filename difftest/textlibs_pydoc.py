"""Differential test of Lib/pydoc.py.

    python3 difftest/textlibs_pydoc.py --cases 20000 --seed 1

As in textlibs_doctest.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The model gets the arguments, the attributes and what each call gave, and must make the same calls with the same arguments and have the same outcome."""

import __future__
import collections
import contextlib
import importlib
import inspect
import tokenize
import types
import warnings
from annotationlib import Format

import pydoc as D

import common
import textlibs_doctest as DT
import textlibs_pdbout as P
from textlibs_doctest import Ob, module, pieces, thing
from textlibs_pdbout import Left, Patch, given

SEEN = collections.Counter()
doc_val = DT.val


def val(x):
    if x is Format.STRING:
        return {"m": "Format.STRING"}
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
            self.__dict__["lost"] = e
            raise
    return property(get)


class Kept(Ob):
    __module__, __doc__ = once("__module__"), once("__doc__")

    def __getattr__(self, n):
        if n in ("__module__", "__doc__"):
            raise self.__dict__.pop("lost")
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


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"sourceSynopsis": 7, "synopsis": 10, "importErr": 2, "importErrStr": 2, "importFile": 4, "safeImport": 9, "describe": 6, "locate": 5, "resolve": 2, "visible": 6, "allMethods": 2, "classify": 3, "sortAttrs": 4, "argSpec": 5, "getDoc": 3, "splitDoc": 3, "parentName": 3, "replace": 3, "stripId": 3, "cram": 2, "className": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, holder, names, run, *more = OPS[name](w)
    attrs = [["self." + n, val(v)] for n, v in vars(holder).items() if n in names] if holder is not None else []
    attrs += more[0] if more else []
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
