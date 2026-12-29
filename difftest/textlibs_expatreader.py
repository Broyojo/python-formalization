"""Lib/xml/sax/expatreader.py and the four functions of Lib/xml/sax/__init__.py, in the way of textlibs_sax.py.

The parser of pyexpat is an object of the outside, whose methods, attributes and settings are calls; no document is parsed, and no file or URL is opened.
"""

import collections
import inspect
import io
import sys
import types
import warnings
import xml.sax as Z
import xml.sax.expatreader as E
import xml.sax.saxutils as U
import xml.sax.xmlreader as R
from xml.parsers import expat

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_sax as A
import textlibs_shelve as S
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

thing, method = I.thing, S.method
SEEN = collections.Counter()
REFS, PLAIN = [], []  # the lists and dicts that the reader has made, and those that it was given
old_val = A.val
ClosedParser, BOUND = E._ClosedParser, types.MethodType
DEFAULTS = [inspect.signature(f).parameters["errorHandler"].default for f in (Z.parse, Z.parseString)]


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]} if type(x) is dict else [val(v) for v in x]


def val(x):
    if type(x) in (dict, list):
        for i, y in enumerate(REFS):
            if x is y:
                return [{"m": "the object"}, {"i": i}]
    if isinstance(type(x), type) and issubclass(type(x), ClosedParser):
        return [{"m": "_ClosedParser"}, val(vars(x)["ErrorColumnNumber"]), val(vars(x)["ErrorLineNumber"])]
    if type(x) is BOUND and x.__self__ is A.SELF[0]:
        return {"m": "self." + x.__func__.__name__}
    if any(x is y for y in DEFAULTS):
        return {"m": "the default ErrorHandler"}
    return old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = A.val = val


class ExpatError(expat.ExpatError):
    code = property(lambda self: X.NOW[0].call(".code", (self,), {}, lambda w: w.rng.randrange(40) if w.rng.random() < .8 else thing(w)))


class NotAvailable(Z.SAXReaderNotAvailable):
    _msg = property(lambda self: self.args[0])


ExpatError.__name__, NotAvailable.__name__ = "ExpatError", "SAXReaderNotAvailable"


IN = {A.H.feature_validation, A.H.feature_external_pes, A.H.feature_namespace_prefixes}


def compare(self, sign, o):
    """`name in (a, b, c)` has the name on the right, `name == a` on the left."""
    return self.w.call(sign, (o, self) if self.w.op == "ExpatParser.getFeature" and o in IN else (self, o), {}, X.truth)


I.It.compare = compare
A.Name.__eq__ = lambda self, o: compare(self, "==", o)


class Function(I.It):
    __call__ = method("call")


def function(w):
    return Function(w) if w.rng.random() < .95 else I.known(w)


SPLIT = {"ExpatParser.parse": ["setDocumentLocator"], "ExpatParser.start_element": ["startElement"], "ExpatParser.start_element_ns": ["startElementNS"], "ExpatParser._reset_cont_handler": ["processingInstruction", "characters"],
         "ExpatParser._reset_lex_handler_prop": ["comment", "startCDATA", "endCDATA", "endDTD"], "sax.parseString": ["setCharacterStream", "setByteStream"], "ExpatParser.prepareParser": ["SetBase"]}


def part(n, give=None, exc=None):
    """A method, whose lookup is a call of its own in the functions where something happens between the two"""
    def get(self):
        w = self.w
        return w.call("." + n, (self,), {}, function, [AttributeError]) if n in SPLIT.get(w.op, ()) else lambda *a, **k: w.call(n, (self, *a), k, give or thing, exc)
    return property(get)


def looked(n, give):
    return property(lambda self: self.w.call("." + n, (self,), {}, give, [AttributeError, OSError]))


class Obj(I.It):
    """A handler, a source, a locator, a reader or a module"""
    split = method("split", lambda w: w.rng.choice([list, list, tuple])(w.rng.choice(WORDS) for _ in range(w.rng.randrange(5))))
    _parser = looked("_parser", lambda w: parser(w))
    _source = looked("_source", lambda w: outside(w))


for _c in [*A.CLASSES, E.ExpatParser]:
    for _n in vars(_c):
        if not _n.startswith("_"):
            setattr(Obj, _n, part(_n))
Obj.getCharacterStream, Obj.getByteStream = (part(n, lambda w: None if w.rng.random() < .4 else A.stream(w)) for n in ("getCharacterStream", "getByteStream"))
Obj.getSystemId = part("getSystemId", lambda w: None if w.rng.random() < .3 else A.name(w))
Obj.create_parser, Obj.close = part("create_parser"), part("close")
A.Stream.close = part("close")
Obj.items = method("items", lambda w: pairs(w))


def kinds(c):
    return [c, *(d for k in c.__subclasses__() for d in kinds(k))]


for _c in kinds(P.Obj):
    if "split" in vars(_c):
        _c.split = Obj.split  # words, and no bytes, which are a limit in an attribute name, as is an object
    if "items" in vars(_c):
        _c.items = Obj.items


class Parser(I.It):
    """What ParserCreate gives; what is set in it is a call"""
    ErrorColumnNumber, ErrorLineNumber = (looked(n, lambda w: w.rng.randrange(9) if w.rng.random() < .8 else thing(w)) for n in ("ErrorColumnNumber", "ErrorLineNumber"))
    Parse = part("Parse", None, [ExpatError])
    SetBase, GetInputContext, GetReparseDeferralEnabled, SetParamEntityParsing = (part(n) for n in ("SetBase", "GetInputContext", "GetReparseDeferralEnabled", "SetParamEntityParsing"))
    SetReparseDeferralEnabled = part("SetReparseDeferralEnabled", None, [ExpatError, AttributeError])
    ExternalEntityParserCreate = part("ExternalEntityParserCreate", lambda w: parser(w))
    ready = False

    def __init__(self, w):
        super().__init__(w)
        vars(self)["ready"] = True

    def __setattr__(self, n, v):
        if not self.ready or n == "held":
            return object.__setattr__(self, n, v)
        self.w.call("setattr", (self, n, v), {}, None, [AttributeError, TypeError])


class Closed(ClosedParser):
    """A _ClosedParser that is there before the function runs"""

    def __setattr__(self, n, v):
        X.NOW[0].call("setattr", (self, n, v), {}, None, [AttributeError, TypeError])


Closed.__name__ = Closed.__qualname__ = "_ClosedParser"


def simple(w):
    """A value that is no list and no dict"""
    while type(x := thing(w)) in (list, dict):
        pass
    return x


def parser(w):
    r = w.rng
    k = r.random()
    if k < .75:
        return Parser(w)
    if k < .87:
        c = Closed()
        vars(c).update(ErrorColumnNumber=simple(w), ErrorLineNumber=simple(w))
        return c
    return None if k < .96 else I.known(w)


def maybe(w):
    return None if w.rng.random() < .2 else parser(w)


def outside(w):
    return Obj(w) if w.rng.random() < .93 else I.known(w)


def stack(w):
    """A new list, or the old one with one more pair"""
    l = vars(w.o).get("_entity_stack")
    one = lambda: (parser(w), outside(w)) if w.rng.random() < .85 else w.rng.choice([(1,), (1, 2, 3), "ab", None, 5, ["a", "b"]])
    if type(l) is list and w.rng.random() < .6:
        if l and w.rng.random() < .5:
            l.clear()
        else:
            l.append(one())
        w.more.append(["object %d" % next(i for i, y in enumerate(REFS) if y is l), holds(l)])
        return l
    l = [one() for _ in range(w.rng.choice([0, 0, 0, 1, 2]))]
    w.more += note(l)
    return l


def note(x):
    if not any(x is y for y in REFS):
        REFS.append(x)
        return [["object %d" % (len(REFS) - 1), holds(x)], ["the next object", {"i": len(REFS)}]]
    return []


def scan(o):
    for n in "_entity_stack", "_interning":
        x = vars(o).get(n)
        if type(x) in (list, dict) and not any(x is y for y in PLAIN):
            note(x)


def given_(w, x):
    if type(x) in (list, dict):
        PLAIN.append(x)
    return x


STATE = {"_source": outside, "_parser": maybe, "_namespaces": X.truth, "_lex_handler_prop": lambda w: None if w.rng.random() < .4 else outside(w), "_parsing": X.truth, "_entity_stack": stack, "_external_ges": lambda w: w.rng.random() < .7 if w.rng.random() < .8 else thing(w),
         "_interning": lambda w: None if w.rng.random() < .5 else given_(w, thing(w)), "_cont_handler": outside, "_dtd_handler": outside, "_ent_handler": outside, "_err_handler": outside, "_bufsize": A.SIZE, "_decl_handler_prop": thing}
URLS = [v for n, v in vars(A.H).items() if n.startswith(("feature_", "property_")) and type(v) is str]
WORDS = ["u", "a", "p", "http://x/y", "\xe9", "x:y"]


def url(w):
    r = w.rng
    k = r.random()
    return r.choice(URLS) if k < .8 else r.choice(URLS) + "/" if k < .83 else A.Name(w, r.choice(URLS)) if k < .86 else Obj(w) if k < .93 else r.choice([("a",), (), ("a", "b"), None, 5, b"a", "", "a", ["a"], {}])


def expat_name(w, key=False):
    """`name`, `uri name`, `uri name prefix`, and less often what expat never gives; bytes for an attribute are a limit of the entry"""
    r = w.rng
    k = r.random()
    if k < .8:
        return r.choice([" ", " ", "  ", "\u3000", "\n"]).join(r.choice(WORDS) for _ in range(r.choice([1, 1, 2, 2, 3, 3, 3, 4, 0])))
    if k < .86:
        return " " + r.choice(WORDS) + r.choice(["", " "])
    if k < .92:
        return r.choice([b"u a", b"u a p", b"a", b"", bytearray(b"u a p"), bytearray(b"a"), b"u\x1ca"]) if not key else r.choice(WORDS)
    return r.choice([None, 5, (), ("a",), ["a"], {}]) if k < .96 or key else Obj(w)


def pair(w):
    r = w.rng
    return (expat_name(w, True), thing(w)) if r.random() < .94 else r.choice([(), (1,), ["a", "b"], (1, 2, 3), "ab", b"ab", None, 5])


class Pair(S.Steps):
    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, w.ends
        try:
            return w.call("next", (self,), {}, pair, [StopIteration])
        finally:
            w.bad = bad


class Pairs(I.It):
    __iter__ = method("iter", Pair)


def pairs(w):
    r = w.rng
    l = [pair(w) for _ in range(r.randrange(4))]
    k = r.random()
    return l if k < .5 else tuple(l) if k < .6 else r.choice([None, 5, "ab", {}]) if k < .66 else Pairs(w)


def attributes(w):
    r = w.rng
    if r.random() < .7:
        return {k: thing(w) for _ in range(r.randrange(5)) if type(k := expat_name(w, True)) not in (list, dict)}
    return Obj(w) if r.random() < .8 else thing(w)


def names(w):
    r = w.rng
    l = [r.choice(["xml.sax.expatreader", "drv", "sys", "", 5, None]) if r.random() < .9 else thing(w) for _ in range(r.randrange(3))]
    k = r.random()
    return l if k < .5 else tuple(l) if k < .8 else Obj(w) if k < .93 else r.choice([None, 5, "ab", {"a": 1, "b": 2}, b"a"])


def is_a(x, c):
    if issubclass(type(x), P.Obj):
        return X.NOW[0].call("isinstance", (x, c), {}, lambda w: w.rng.random() < .25)
    return isinstance(x, c)


CLASSES = [E.ExpatLocator, E.ExpatParser]
FUNCTIONS = {c.__name__ + "." + n: (c, n) for c in CLASSES for n, f in vars(c).items() if inspect.isfunction(f)}
FUNCTIONS |= {"create_parser": (None, E.create_parser), "expatreader.__getattr__": (None, E.__getattr__), **{"sax." + n: (None, vars(Z)[n]) for n in ("parse", "parseString", "make_parser", "_create_parser")}}
MORE = {"ExpatParser." + n: k for n, k in dict(parse=10, getFeature=8, setFeature=14, getProperty=10, setProperty=8, feed=8, flush=8, _close_source=5, close=14, reset=12, start_element_ns=16, end_element_ns=6, external_entity_ref=16, _reset_lex_handler_prop=5).items()} | {"sax.make_parser": 10, "sax.parseString": 7}
CHOICES = [o for o in FUNCTIONS for _ in range(MORE.get(o, 3))]
OWN = ["reset", "feed", "close", "prepareParser", "_close_source", "_reset_cont_handler", "_reset_lex_handler_prop"]
GIVE = {"attrs": attributes, "is_pe": X.truth, "state": X.truth, "is_final": X.truth, "parser_list": names}


def argument(w, op, n):
    if n == "name":
        return url(w) if "Feature" in op or "Property" in op else expat_name(w) if op.endswith("_ns") else w.rng.choice(["version", "version", "x", "a'", A.Name(w, "version")]) if op.endswith("getattr__") and w.rng.random() < .8 else A.name(w) if op.startswith("ExpatParser.skip") else thing(w)
    if n == "string":
        return w.rng.choice(["", "<a/>", b"<a/>", b"", bytearray(b"a"), None, 5, I.Word(w, "<a/>")]) if w.rng.random() < .85 else thing(w)
    if n == "source" and op == "ExpatParser.prepareParser":
        return outside(w)
    if n == "errorHandler":
        return None if w.rng.random() < .5 else thing(w)
    return GIVE.get(n, thing)(w)


class World(M.World):
    o = None

    def call(self, *a, **k):
        if self.o is not None:
            scan(self.o)
        return super().call(*a, **k)

    def gives(self, o, n, a, k):
        return self.call("self." + n, a, k)


class Modules:
    def __contains__(self, k):
        return X.NOW[0].call("in sys.modules", (k,), {}, X.truth)


def gen_case(rng):
    op = rng.choice(CHOICES)
    cls, f = FUNCTIONS[op]
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    PLAIN.clear()
    w = X.NOW[0] = World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.2, .3, .5])
    o, attrs, kept = None, [], []
    function_ = getattr(cls, f) if cls else f
    if cls:
        kept = list(STATE) if cls is E.ExpatParser else ["_ref"]
        make = STATE if cls is E.ExpatParser else {"_ref": outside}
        base = M.subclass(w, cls)
        c = type(base.__name__, (base,), {n: I.called(n) for n in OWN if n != f} if cls is E.ExpatParser else {})
        o = w.o = c.__new__(c)
        object.__setattr__(o, "w", w)
        if f != "__init__" or rng.random() < .3:
            for n in kept:
                if M.there(w, o, .97):
                    object.__setattr__(o, n, make[n](w))
        w.more = [x for x in w.more if not x[0].startswith("object ") and x[0] != "the next object"]
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w"), *(["object %d" % i, holds(x)] for i, x in enumerate(REFS)), ["the next object", {"i": len(REFS)}]]
        A.SELF[0] = o
        if rng.random() < .3:
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, make[n](w)))(rng.choice(kept))])]
    default = given_(w, [rng.choice(["xml.sax.expatreader", "other", 5]) for _ in range(rng.randrange(3))])
    if op == "sax.make_parser":
        attrs = [["default_parser_list", val(default)]]
    a, kw, left, given = [], {}, [], []
    place = rng.random() < .7
    if op == "create_parser":
        a, kw = [thing(w) for _ in range(rng.randrange(3))], {k: thing(w) for k in ("bufsize", "x") if rng.random() < .4}
        given = [kw, *a]
    else:
        for p in list(inspect.signature(function_).parameters.values())[1 if cls else 0:]:
            if p.default is not p.empty and rng.random() < .45:
                left.append(None)
                place = False
                continue
            v = given_(w, argument(w, op, p.name))
            (left if p.default is not p.empty else given).append([v] if p.default is not p.empty else v)
            if place:
                a.append(v)
            else:
                kw[p.name] = v
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in given], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    has = lambda x, n: w.call("hasattr", (x, n), {}, X.truth) if issubclass(type(x), P.Obj) else hasattr(x, n)
    pyexpat = types.SimpleNamespace(error=expat.error, ErrorString=w.fn("expat.ErrorString", thing), ParserCreate=w.fn("expat.ParserCreate", parser, [ValueError, TypeError]), XML_PARAM_ENTITY_PARSING_UNLESS_STANDALONE=expat.XML_PARAM_ENTITY_PARSING_UNLESS_STANDALONE)
    names_ = [(E, "isinstance", is_a), (E, "hasattr", has), (E, "expat", pyexpat), (E, "_mkproxy", w.fn("_mkproxy", outside)), (E, "ExpatLocator", w.fn("ExpatLocator", thing)), (E, "ExpatParser", w.fn("ExpatParser", thing)), (E, "SAXParseException", w.fn("SAXParseException", thing)),
              (E, "AttributesImpl", w.fn("AttributesImpl", thing)), (E, "AttributesNSImpl", w.fn("AttributesNSImpl", thing)), (warnings, "_deprecated", w.fn("_deprecated", thing, [DeprecationWarning, RuntimeError])),
              (U, "prepare_input_source", w.fn("saxutils.prepare_input_source", outside)), (R, "InputSource", w.fn("xmlreader.InputSource", outside)),
              (R, "handler", types.SimpleNamespace(**{n: w.fn("handler." + n, outside) for n in ("ContentHandler", "DTDHandler", "EntityResolver", "ErrorHandler")}))]
    if op.startswith("sax."):
        names_ += [(Z, "isinstance", is_a), (Z, "InputSource", w.fn("InputSource", outside)), (Z, "ErrorHandler", w.fn("ErrorHandler", thing)), (Z, "default_parser_list", default), (Z, "__import__", w.fn("__import__", outside, [ImportError, ModuleNotFoundError])),
                   (Z, "list", lambda x: w.call("list", (x,), {}, lambda w: [thing(w) for _ in range(rng.randrange(3))]) if issubclass(type(x), P.Obj) else list(x))]
        names_ += [(Z, "_create_parser", w.fn("_create_parser", thing, [ImportError, ModuleNotFoundError, NotAvailable, NotAvailable]))] if f is Z.make_parser else []
        names_ += [(Z, "make_parser", w.fn("make_parser", outside))] if f is not Z.make_parser else []
        if f is Z.make_parser:
            w.bad = max(w.bad, rng.choice([.3, .6]))
    modules = {"sys": types.SimpleNamespace(modules=Modules()), "io": types.SimpleNamespace(StringIO=w.fn("io.StringIO", thing), BytesIO=w.fn("io.BytesIO", thing))} if op.startswith("sax.") else {}
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names_):
            old = {n: sys.modules[n] for n in modules}
            sys.modules.update(modules)
            try:
                x = function_(o, *a, **kw) if cls else function_(*a, **kw)
            finally:
                sys.modules.update(old)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(e.args[0] if isinstance(e, Z.SAXException) and e.args else str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if cls:
        scan(o)
    now = [[val(vars(o)[n])] if n in vars(o) else None for n in kept] + [[holds(x)] for x in REFS]
    return {"mod": "textlibs", "fn": "sx.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in kept] + ["object %d" % i for i in range(len(REFS))], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
