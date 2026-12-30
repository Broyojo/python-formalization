"""Lib/xml/sax: handler.py, _exceptions.py, xmlreader.py and XMLFilterBase of saxutils.py, in the way of textlibs_shelve.py: the functions run
unchanged, and the handlers, the locator, the sources, the mappings, the other methods of self and the questions to an object are calls that are
written down and answered at random.
"""

import collections
import inspect
import sys
import types
import warnings
import xml.sax._exceptions as E
import xml.sax.handler as H
import xml.sax.saxutils as U
import xml.sax.xmlreader as R

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_shelve as S
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

thing, known, method = I.thing, I.known, S.method
SEEN = collections.Counter()
CLASSES = [H.ErrorHandler, H.ContentHandler, H.DTDHandler, H.EntityResolver, H.LexicalHandler, E.SAXException, E.SAXParseException, R.XMLReader, R.IncrementalParser, R.Locator, R.InputSource, R.AttributesImpl, R.AttributesNSImpl, U.XMLFilterBase]
SELF = [None]
old_val = S.val


def val(x):
    return {"m": "self"} if x is SELF[0] and x is not None else old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = val


def compare(self, sign, o):
    """The log has the two sides as they stand in the source; right is the argument that stands on the right."""
    return self.w.call(sign, (o, self) if self is self.w.right else (self, o), {}, X.truth)


def no_buffer(self, flags):
    """A bytearray before == asks an object on the other side for the buffer first, which the entry leaves out"""
    raise BufferError


I.It.compare, I.It.__buffer__ = compare, no_buffer


class Name(I.Word):
    """An instance of a subclass of str that has its own == and its own hash"""
    __eq__ = lambda self, o: compare(self, "==", o)
    __hash__ = I.Word.__hash__


def held(x):
    return type(x) in (tuple, list, dict, bytes, bytearray)


def qname(w):
    """No container beside a container, as == between two of them is a limit of the entry"""
    while held(x := name(w)) and held(w.right):
        pass
    return x


class Pair(S.Steps):
    """An iterator over the names"""

    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, w.ends
        try:
            return w.call("next", (self,), {}, pair, [StopIteration])
        finally:
            w.bad = bad


class Pairs(I.It):
    __iter__ = method("iter", Pair)


NAMES = ["p:a", "a", "", "\xe9"]


class Bunch(I.It, M.Members):
    """An instance of a subclass of tuple: % takes it apart"""

    def __init__(self, w, *a):
        super().__init__(w)
        w.more = [x for x in w.more if x[0] != "members of %d" % self.n] + [["members of %d" % self.n, val(list(a))]]


def group(w):
    l = w.rng.choice([(), ("a",), ("a", "b"), (5,), (None, "x"), (("a", 1),)])
    return Bunch(w, *l, *([group(w)] if w.rng.random() < .25 else []))


def deep(w):
    """Lists, tuples and dicts, one in the other"""
    x = w.rng.choice([5, "a'", None, b"a", ()])
    for _ in range(w.rng.randrange(8, 24)):
        x = w.rng.choice([[x], (x,), [x, 1], {"k": x}, {5: x}])
    return x


def name(w):
    r = w.rng
    if r.random() < .06:
        return group(w) if r.random() < .6 else deep(w)
    return r.choice(NAMES) if r.random() < .7 else r.choice([("u", "a"), (None, "a"), ("a",), (), 5, None, b"a", ["a"], bytearray(b"a"), Name(w, "a"), 10 ** 4300, {}, "\ud800", True]) if r.random() < .6 else thing(w)


def pair(w):
    r = w.rng
    k = r.random()
    return (r.choice([("u", "a"), (None, "a"), "x", 5]), qname(w)) if k < .9 else r.choice([(), (1,), ["a", "p:a"], (1, 2, 3), "ab", b"ab", None, 5, {1: 2, 3: 4}]) if k < .96 else thing(w)


def pairs(w):
    r = w.rng
    l = [pair(w) for _ in range(r.randrange(5))]
    k = r.random()
    return l if k < .5 else tuple(l) if k < .6 else r.choice([None, 5, "ab", b"ab", {}]) if k < .66 else Pairs(w)


class Map(I.It):
    """A mapping, of which all is asked"""
    __len__ = method("len", lambda w: w.rng.randrange(9))
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, lambda w: w.rng.random() < .6)
    __getitem__ = method("[]", thing, [KeyError])
    get, items, keys, values = method("get"), method("items", pairs), method("keys"), method("values")


def step(n, give=None):
    """A method of an outside object: its lookup and its call cannot be told apart"""
    return method(n, give)


class Outside(I.It):
    """A handler, a parent, a locator or a source"""
    prepareParser = step("prepareParser")


for _c in CLASSES:
    for _n in vars(_c):
        if not _n.startswith("_"):
            setattr(Outside, _n, step(_n))


class Stream(I.It):
    read = property(lambda self: self.w.call(".read", (self,), {}, reader, [AttributeError]))


class Reader(I.It):
    __call__ = method("call", lambda w: w.rng.choice([b"ab", "ab", b"", "", bytearray(b""), None, 5, b"ab", b"ab"]) if w.rng.random() < .8 else thing(w))


def reader(w):
    return Reader(w) if w.rng.random() < .93 else known(w)


def stream(w):
    return Stream(w) if w.rng.random() < .85 else known(w)


Outside.getCharacterStream, Outside.getByteStream = step("getCharacterStream", lambda w: None if w.rng.random() < .5 else stream(w)), step("getByteStream", stream)


def outside(w):
    return Outside(w) if w.rng.random() < .92 else known(w)


def mapping(w):
    return Map(w)


def error(w):
    return I.Thrown(w) if w.rng.random() < .7 else type(w.rng.choice(["SAXParseException", "Sub"]), (I.Thrown,), {})(w) if w.rng.random() < .6 else thing(w)


HANDLERS = {n: outside for n in ("_cont_handler", "_dtd_handler", "_ent_handler", "_err_handler")}
SIZE = lambda w: w.rng.choice([1, 65536, 0, -1, None, "a"]) if w.rng.random() < .9 else thing(w)
SAX = {"_msg": name, "_exception": thing}
STATE = {H.ContentHandler: {"_locator": thing}, E.SAXException: SAX, E.SAXParseException: {**SAX, "_locator": outside, "_systemId": thing, "_colnum": thing, "_linenum": thing}, R.XMLReader: HANDLERS, R.IncrementalParser: {**HANDLERS, "_bufsize": SIZE},
         R.InputSource: {"_InputSource__" + n: thing for n in ("system_id", "public_id", "encoding", "bytefile", "charfile")}, R.AttributesImpl: {"_attrs": mapping}, R.AttributesNSImpl: {"_attrs": mapping, "_qnames": mapping}, U.XMLFilterBase: {**HANDLERS, "_parent": outside}}
FUNCTIONS = {c.__name__ + "." + n: (c, n) for c in CLASSES for n, f in vars(c).items() if inspect.isfunction(f)}
FUNCTIONS |= {"__getattr__": (None, H.__getattr__), "_test": (None, R._test)}
FIRST = {"ErrorHandler": error, "XMLReader": name, "AttributesImpl": name, "AttributesNSImpl": name}
MORE = {"IncrementalParser.parse": 14, "SAXParseException.__str__": 10, "SAXParseException.__init__": 5, "__getattr__": 6, "AttributesNSImpl.getValueByQName": 14, "AttributesNSImpl.getNameByQName": 10, "ErrorHandler.error": 3, "ErrorHandler.fatalError": 3, "XMLFilterBase.parse": 5,
        "AttributesImpl.getNameByQName": 4, "AttributesImpl.getQNameByName": 4, **{"XMLReader." + n: 3 for n in ("getFeature", "setFeature", "getProperty", "setProperty")}}
CHOICES = [o for o in FUNCTIONS for _ in range(MORE.get(o, 2))]
OWN = {R.IncrementalParser: ["feed", "close", "prepareParser"], E.SAXParseException: ["getSystemId", "getLineNumber", "getColumnNumber"]}


def some_id(w):
    return None if w.rng.random() < .4 else name(w)


class World(M.World):
    def gives(self, o, n, a, k):
        return self.call("self." + n, a, k, some_id)


def in_sax(depth=2):
    return sys._getframe(depth).f_code.co_filename in (E.__file__, R.__file__, U.__file__, H.__file__)


def own_class(w):
    return property(lambda self: (lambda *a, **k: w.call("self.__class__", a, k)) if in_sax() else type(self))


def gen_case(rng):
    op = rng.choice(CHOICES)
    cls, f = FUNCTIONS[op]
    sys.set_int_max_str_digits(0)
    SELF[0] = None
    w = X.NOW[0] = World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, qname
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.2, .3, .5])
    o, attrs, missing, kept = None, [], None, list(STATE.get(cls, {}))
    function = getattr(cls, f) if cls else f
    signature = list(inspect.signature(function).parameters.values())[1 if cls else 0:]
    if cls:
        base = M.subclass(w, cls)
        body = {n: I.called(n) for n in OWN.get(cls, []) if n != f}
        c = type(base.__name__, (base,), {**body, "__class__": own_class(w)})
        o = c.__new__(c)
        object.__setattr__(o, "w", w)
        if f != "__init__" or rng.random() < .3:
            for n in kept:
                if M.there(w, o, .95):
                    object.__setattr__(o, n, STATE[cls][n](w))
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w")]
        SELF[0] = o
    elif f is H.__getattr__:
        FIRST[""] = lambda w: rng.choice(["version", "version", "Version", "x", "__path__", "a'", Name(w, "version")]) if rng.random() < .8 else thing(w) if rng.random() < .6 else group(w) if rng.random() < .5 else deep(w)
    a, kw, left, given = [], {}, [], []
    place = rng.random() < .7
    for p in signature:
        if p.default is p.empty:
            first = FIRST.get(cls.__name__ if cls else "", thing) if not given else thing
            v = mapping(w) if p.name in ("attrs", "qnames") else outside(w) if p.name == "locator" else first(w)
            given.append(v)
        elif rng.random() < .45:
            left.append(None)
            place = False
            continue
        else:
            v = SIZE(w) if p.name == "bufsize" else thing(w)
            left.append([v])
        if place:
            a.append(v)
        else:
            kw[p.name] = v
    if o is not None and kept and rng.random() < .35:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[cls][n](w)))(rng.choice(kept))])]
    if op.startswith("AttributesNSImpl.get") and "name" in inspect.signature(function).parameters:
        w.right = [*a, *kw.values()][0]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in given], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    names = [(R, "list", w.fn("list")), (H, "print", w.fn("print", thing)), (warnings, "_deprecated", w.fn("_deprecated", thing, [DeprecationWarning, DeprecationWarning, RuntimeError]))]
    names += [(U, "prepare_input_source", w.fn("saxutils.prepare_input_source", outside))]
    names += [(R, "handler", types.SimpleNamespace(**{n: w.fn("handler." + n, outside) for n in ("ContentHandler", "DTDHandler", "EntityResolver", "ErrorHandler")}))]
    if op == "_test":
        names += [(R, n, w.fn(n, thing)) for n in ("XMLReader", "IncrementalParser", "Locator")]
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            x = function(o, *a, **kw) if cls else function(*a, **kw)
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        missing = e if isinstance(e, KeyError) and not hasattr(e, "known") else None
        r = ["exc", *val(e)] if missing else ["exc", [k.__name__ for k in type(e).__mro__], val(e.args[0] if isinstance(e, E.SAXException) and e.args else str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if issubclass(cls or int, E.SAXException):
        kept = kept + ["args"]
        there = {**vars(o), **({"args": Q0.Tup(o.args)} if f == "__init__" else {})}
    else:
        there = vars(o) if cls else {}
    now = [[val(there[n])] if n in there else None for n in kept] + [[val(missing.args[0])] if missing else None]
    return {"mod": "textlibs", "fn": "sx.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in kept] + ["the missing key"], "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
