"""Lib/xml/sax/saxutils.py: escape, unescape, quoteattr, _gettextwriter, XMLGenerator and prepare_input_source, in the way of textlibs_sax.py.

The dicts and lists of an XMLGenerator are known by numbers: REFS has them in the order in which they came, and the state has what each holds.
No file is opened, and no URL.
"""

import collections
import codecs
import encodings.aliases
import inspect
import io
import os
import struct
import sys
import types
import xml.sax.saxutils as U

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
REFS = []
old_val = A.val


NANS = [float("nan"), float("nan"), -float("nan")]


def number_of(x):
    """Each nan is equal to itself only: its number stands above its 64 bits"""
    if not any(x is y for y in NANS):
        NANS.append(x)
    return next(i for i, y in enumerate(NANS) if x is y)


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]} if type(x) is dict else [val(v) for v in x]


def val(x):
    if type(x) in (dict, list):
        for i, y in enumerate(REFS):
            if x is y:
                return [{"m": "the object"}, {"i": i}]
    if type(x) is io.BufferedIOBase:
        return [{"m": "BufferedIOBase"}, {"d": [[k, val(v)] for k, v in vars(x).items()]}]
    if type(x).__name__ == "_wrapper":
        out = next(c.cell_contents for c in type(x).__getattr__.__closure__)
        return [{"m": "_wrapper"}, val(out), val(type(x).__dict__["__class__"]), val(vars(x)["close"])]
    if type(x) is types.FunctionType and x.__name__ == "<lambda>":
        return {"m": "lambda: %r" % x()}  # what a call of it gives
    if x is STR:
        return {"m": "str"}
    if type(x) is float:
        return {"d": [{"m": "float"}, {"i": int.from_bytes(struct.pack(">d", x)) + (number_of(x) << 64 if x != x else 0)}]}
    return old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = A.val = val


class Str:
    """The name str in the module: a call when an object is among the arguments"""

    def __call__(self, *a):
        w = X.NOW[0]
        if len(a) > 1 and not issubclass(type(a[1]), (P.Obj, str)):
            return str(*a)  # the TypeError for the encoding comes first
        return w.call("str", a, {}, lambda w: data(w)) if any(isinstance(type(x), type) and issubclass(type(x), P.Obj) for x in a) else str(*a)


STR = Str()


def is_a(x, c):
    if issubclass(type(x), P.Obj):
        return X.NOW[0].call("isinstance", (x, c), {}, lambda w: w.rng.random() < (.7 if c is STR and issubclass(type(x), str) else .35))
    return isinstance(x, str if c is STR else c)


def looked(n, give, exc=(AttributeError, AttributeError, OSError)):
    return property(lambda self: self.w.call("." + n, (self,), {}, give, list(exc)))


class Function(I.It):
    __call__ = method("call")


def function(w):
    return Function(w) if w.rng.random() < .95 else I.known(w)


class Obj(I.It):
    """What stands for a text, a file, a dict or a source"""
    compare = lambda self, sign, o: self.w.call(sign, (o, self), {}, X.truth)
    replace = method("replace", lambda w: again(w))
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, X.truth_bool)
    write, flush, seekable, tell = (looked(n, function) for n in ("write", "flush", "seekable", "tell"))
    read = method("read", lambda w: w.rng.choice(["", b"", "a", None]) if w.rng.random() < .8 else thing(w))
    name = looked("name", lambda w: w.rng.choice(["f.xml", "", b"f", 5, None]) if w.rng.random() < .7 else some(w))
    items = method("items", lambda w: pairs(w))
    __class__ = property(lambda self: self.w.call(".__class__", (self,), {}, thing) if A.in_sax() else type(self))
    getCharacterStream = method("getCharacterStream", lambda w: None if w.rng.random() < .8 else thing(w))
    getByteStream = method("getByteStream", lambda w: None if w.rng.random() < .8 else thing(w))
    getSystemId, setCharacterStream, setByteStream = method("getSystemId", lambda w: data(w)), method("setCharacterStream"), method("setByteStream")

    @property
    def setSystemId(self):
        """The lookup is a call of its own where the arguments are made by calls behind it"""
        line = sys._getframe(1).f_lineno
        w = self.w
        return w.call(".setSystemId", (self,), {}, function, [AttributeError]) if line in SPLIT else lambda *a: w.call("setSystemId", (self, *a), {})

    def keys(self):
        """The mapping behind **, as one call"""
        w = self.w
        bad, w.bad = w.bad, 0
        old, w.hashes = w.hashes, False
        self.map = w.call("**", (self,), {}, lambda w: {k: v for k, v in entities(w).items() if type(k) is not Word})
        w.bad, w.hashes = bad, old
        return list(self.map)

    def __getitem__(self, i):
        return self.map[i] if self.w.op == "quoteattr" else super().__getitem__(i)


X.truth_bool = lambda w: w.rng.random() < .5
LINES, FIRST_LINE = inspect.getsourcelines(U.prepare_input_source)
SPLIT = {FIRST_LINE + i for i, x in enumerate(LINES) if "setSystemId(f.name)" in x or "urljoin" in x}


class Word(I.Word):
    """An instance of a subclass of str, which has the == of str among the keys of a dict"""
    __eq__ = lambda self, o: self.w.call("==", (o, self), {}, X.truth) if type(o) is str and o == XML else str.__eq__(self, o)
    __hash__ = I.Word.__hash__
    __getitem__ = method("[]", lambda w: w.member(w))
    replace, __contains__ = Obj.replace, Obj.__contains__

    def __init__(self, w, t):
        super().__init__(w, t)
        w.more.append(["type of %d" % self.n, type(self).__name__])  # a message names the class


I.It.compare = Obj.compare
for _n in "write flush seekable tell read name items getCharacterStream getByteStream getSystemId setCharacterStream setByteStream setSystemId".split():
    setattr(Word, _n, vars(Obj)[_n])


class Buffered(Word):
    """One whose class has a __buffer__: the replace of bytes that asks for it is the call that the state is asked for"""

    def __init__(self, w, t):
        super().__init__(w, t)
        w.more.append(["buffer of %d" % self.n, True])

    def __buffer__(self, flags):
        at, w = sys._getframe(1).f_locals, self.w
        s, k, v = at["s"], at["key"], at["value"]
        own = str.__str__(self).encode("latin-1")
        if self is v and type(k) is Buffered or self is k and isinstance(v, I.It) and type(v) is not Buffered:
            return memoryview(own)  # the key was asked before, or an object as value is asked next
        plain_ = lambda x: str.__str__(x).encode("latin-1") if type(x) is Buffered else x
        try:
            r = s.replace(plain_(k), plain_(v))
        except TypeError as e:
            w.log.append(["replace", [val(x) for x in (s, k, v)], []])
            w.script.append(["exc", [[c.__name__ for c in type(e).__mro__], str(e)], []])
        else:
            w.call("replace", (s, k, v), {}, lambda w: r)
        return memoryview(own)


class Crowd(Obj, A.Bunch):
    """An instance of a subclass of tuple: % takes it apart"""


class Mark(Word):
    """A key that has the hash of one of the three characters and an == of its own, which says what it wants.

    The search in the table of the dict can meet a key again after it said no, which depends on the seed of the hashes; it says no again then, and the log has the first question, a limit of the entry"""
    asked = False

    def __init__(self, w, t):
        super().__init__(w, t)
        self.of = w.rng.choice("\n\r\t")
        w.more.append(["hash of %d" % self.n, self.of])

    __hash__ = lambda self: hash(self.of)

    def __eq__(self, o):
        if type(o) is not str or o == XML:
            return Word.__eq__(self, o)
        if self.asked:
            return False
        self.asked = True
        return self.w.call("==", (self, o), {}, X.truth)


PIECES = ["&", "<", ">", '"', "'", "\n", "\r", "\t", "a", "ab", "&amp;", "&lt;", "&gt;", "&#10;", "\xe9", "%s", "&&", "aa"]


def text(w):
    return "".join(w.rng.choice(PIECES) for _ in range(w.rng.randrange(6)))


def crowd(w, depth=0):
    """Its members can be instances of a subclass of str or of tuple again"""
    r = w.rng
    l = r.choice([(), ("a",), ("a", "b"), (5,), (("a", 1),), ("u",)])
    if depth < 3 and r.random() < .5:
        l = (*l, crowd(w, depth + 1) if r.random() < .5 else Word(w, r.choice(["a", "u"])))
    return Crowd(w, *l)


def some(w):
    return Obj(w) if w.rng.random() < .55 else crowd(w) if w.rng.random() < .25 else Word(w, text(w))


def data(w, answer=False):
    """The answer of a call for __dict_replace is no bytes, as an object beside them is a limit"""
    r = w.rng
    k = r.random()
    if k < .7:
        return text(w)
    if k < .74 and w.op not in TEXTED:
        return FLOAT(w)
    if k < .88:
        return some(w)
    while type(x := I.known(w)) in (bytes, bytearray) and answer and w.op == "__dict_replace":
        pass
    return x


def again(w):
    """What the replace of an object gives: often an object again, so that the last one of the six is reached, and a container or a float now and then"""
    r = w.rng
    k = r.random()
    if k < .6:
        return Obj(w)
    if k < .8 or w.op == "__dict_replace":
        while type(x := data(w, True)) is float and w.log[-1][1][1:2] == ['"']:
            pass
        return x
    # A float is no answer to the replace that comes last, .replace('"', "&quot;"), as the entry says: its text would be asked for.
    return r.choice([[], ["a", '"'], ("a",), ('"',), ('"', "'"), (), {}, {'"': 1}, {"a": ["'"]}, 5, None, b'"', b"a"] + ([] if w.log[-1][1][1:2] == ['"'] else [1.5, 0.0]))


def plain(d):
    return type(d) is dict and not any(issubclass(type(x), P.Obj) for p in d.items() for x in p)


def refused(self, flags):
    """An object beside bytes in the replace of __dict_replace: the replace is one call, which raises here"""
    at = sys._getframe(1).f_locals
    if all(n in at for n in ("s", "key", "value")) and type(at["s"]) in (bytes, bytearray) and (self is at["key"] or self is at["value"]):
        self.w.log.append(["replace", [val(at[x]) for x in ("s", "key", "value")], []])
        self.w.script.append(["exc", [[c.__name__ for c in BufferError.__mro__], ""], []])
    raise BufferError


I.It.__buffer__ = refused


def part(w):
    r = w.rng
    return r.choice(["", "&", "<", "a", "aa", "\n", "b", "&amp;", "xyz", "ab"]) if r.random() < .93 else some(w) if r.random() < .5 else FLOAT(w) if r.random() < .3 and w.op not in TEXTED else I.known(w)


def beside_bytes(w):
    """Bytes with a dict of bytes, texts and instances of subclasses of str, with a __buffer__ and without; any other object beside bytes may have one too, and is a limit"""
    r = w.rng
    one = lambda: b"a" if (k := r.random()) < .35 else bytearray(b"bc") if k < .4 else Buffered(w, r.choice(["a", "b", "\xe9", ""])) if k < .75 else Word(w, "a") if k < .9 else r.choice(["a", None, 5, 1.5])
    return r.choice([bytes, bytearray])(r.choice([b"abab", b"", b"\xe9a", b"&"])), {k: one() for _ in range(r.randrange(1, 4)) if type(k := one()) is not bytearray}


def entities(w):
    r = w.rng
    old, w.hashes = w.hashes, False
    d = {k: part(w) for _ in range(r.randrange(4)) if type(k := r.choice(["", "\n", "\t", "a", "aa", "ab", "&", "&amp;", "b", None, 5, b"a"]) if r.random() < .93 else Word(w, r.choice(["a", "\n"]))) is not None or r.random() < .1}
    if w.op == "quoteattr" and r.random() < .15:
        # two keys with one hash are a limit of the entry
        k = Mark(w, r.choice(["a", "&", "\n", "\t"]))
        d = {q: v for q, v in d.items() if (q.of if type(q) is Mark else str.__str__(q) if isinstance(q, str) else q) != k.of}
        l = list(d.items())
        l.insert(r.randrange(len(l) + 1), (k, part(w)))
        d = dict(l)
    w.hashes = old
    return d


def pair(w):
    r = w.rng
    k = r.random()
    return (part(w), part(w)) if k < .9 else r.choice([(), (1,), ["a", "b"], (1, 2, 3), "ab", b"ab", None, 5]) if k < .96 else thing(w)


class Pair(S.Steps):
    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, w.ends
        try:
            return w.call("next", (self,), {}, w.pairing, [StopIteration])
        finally:
            w.bad = bad


class Pairs(I.It):
    __iter__ = method("iter", Pair)


def pairs(w):
    r = w.rng
    l = [w.pairing(w) for _ in range(r.randrange(4))]
    k = r.random()
    return l if k < .5 else tuple(l) if k < .6 else r.choice([None, 5, "ab", b"ab", {}]) if k < .66 else Pairs(w)


def mapping(w):
    r = w.rng
    return entities(w) if r.random() < .75 else Obj(w) if r.random() < .7 else I.known(w)


XML = "http://www.w3.org/XML/1998/namespace"


TEXTED = "XMLGenerator.startElementNS", "XMLGenerator.endElementNS", "XMLGenerator.startElement", "XMLGenerator.endElement", "XMLGenerator.startDocument", "XMLGenerator.processingInstruction"  # these can write what they get in a text: that of a float is a limit
FLOAT = lambda w: w.rng.choice([0.0, -0.0, 1.5, 2.0 ** 70, float("inf"), 5.0, *NANS[:3], float("nan")])
NUMBERS = [5, 5.0, 1, True, 1.0, 0, 0.0, -0.0, False, float("inf"), 2.0 ** 70, 2 ** 70, 0.5, ("u", 5), ("u", 5.0), (1,), (True,), (1.0,), ((0,), "a"), ((0.0,), "a"), (["u"],), ("u", {}), (b"u", bytearray(b"u"))]


def uri(w, written=False):
    r = w.rng
    if not written and r.random() < .3:
        return FLOAT(w) if r.random() < .3 else (FLOAT(w),) if r.random() < .1 else r.choice(NUMBERS)
    return r.choice(["u", "v", "u", XML, "", None, 'q"<']) if r.random() < .93 else r.choice([0, 5, b"u", ("u",), ["u"], (), bytearray(b"u"), some(w), some(w)])


def nsname(w):
    r = w.rng
    k = r.random()
    return (uri(w), data(w) if r.random() < .2 else r.choice(["a", "b", ""])) if k < .85 else r.choice([(), ("u",), ["u", "a"], "ab", "", None, 5, "a", ("u", "a", 1)]) if k < .95 else some(w)


def attribute(w):
    key = nsname if "NS" in w.op else data
    return pair(w) if w.rng.random() < .06 else (key(w), data(w))


def attributes(w):
    r = w.rng
    if r.random() < .5:
        old, w.hashes = w.hashes, False
        d = {(r.choice([("u", "a"), (None, "b"), (XML, "c")]) if "NS" in w.op else r.choice(["a", "b", "c d", ""])): data(w) for _ in range(r.randrange(4))}
        w.hashes = old
        return d
    return Obj(w) if r.random() < .8 else thing(w)


def note(w, x):
    """x, which has just come, gets the next number"""
    if not any(x is y for y in REFS):
        REFS.append(x)
        return [["object %d" % (len(REFS) - 1), holds(x)], ["the next object", {"i": len(REFS)}]]
    return []


def scan(o):
    """The numbers of what the module itself has made"""
    v = vars(o)
    for l in v.get("_ns_contexts"), v.get("_undeclared_ns_maps"):
        if type(l) is list:
            for x in l:
                if type(x) is dict:
                    note(None, x)
            note(None, l)


def prefixes(w):
    r = w.rng
    old, w.hashes = w.hashes, False
    d = {uri_: r.choice(["p", "q", "", None]) if r.random() < .9 else FLOAT(w) if r.random() < .4 else some(w) for uri_ in r.sample(["u", "v", "", None, 'q"<', 0, NANS[0], NANS[1], NANS[2], 1.5, ("a", "u"), ("a", ("a", "u")), (NANS[0],)], r.randrange(7))}
    w.hashes = old
    return d


def current(w):
    d = prefixes(w)
    w.more += note(w, d)
    return d


def contexts(w):
    c = vars(w.o).get("_current_context")
    l = []
    for _ in range(w.rng.randrange(4)):
        l.append(c if type(c) is dict and w.rng.random() < .3 else current(w))
    w.more += note(w, l)
    return l


def maps(w):
    """A new list, or the old one with one more pair"""
    l = vars(w.o).get("_undeclared_ns_maps")
    one = lambda: (w.rng.choice(["p", "", None, "q", 0.0, -0.0]) if w.rng.random() < .9 else data(w), uri(w, w.op in TEXTED) if w.rng.random() < .9 else data(w))
    if type(l) is list and w.rng.random() < .6:
        l.append(one())
        w.more.append(["object %d" % next(i for i, y in enumerate(REFS) if y is l), holds(l)])
        return l
    l = [one() for _ in range(w.rng.randrange(4))]
    w.more += note(w, l)
    return l


ALIASES = [n for n, m in encodings.aliases.aliases.items() if m in ("utf_8", "ascii", "latin_1")] + ["utf_8", "ascii", "latin_1", "cp65001", "utf"]


def alias(w):
    """A name of one of the three codecs, in one of its spellings; another codec, and a name that no codec has, are a limit of the entry"""
    r = w.rng
    while True:
        n = r.choice(ALIASES)
        n = "".join((r.choice([c.upper(), c]) if c.isalpha() else r.choice("_- .:") if c in "_." and r.random() < .5 else c) for c in n) + r.choice(["", "", "", " ", "-", ".", "1"])
        try:
            if codecs.lookup(n).name in ("utf-8", "ascii", "iso8859-1"):
                return n
        except LookupError:
            pass


CODING = lambda w: w.rng.choice(["utf-8", "iso-8859-1", I.spelled(w), alias(w)]) if w.rng.random() < .85 else w.rng.choice([None, 5, b"utf-8", ["utf-8"], ("utf-8",), some(w)])
STATE = {"_write": function, "_flush": function, "_current_context": current, "_ns_contexts": contexts, "_undeclared_ns_maps": maps, "_encoding": CODING, "_short_empty_elements": X.truth, "_pending_start_element": X.truth}
G = U.XMLGenerator
FUNCTIONS = {"XMLGenerator." + n: (G, n) for n, f in vars(G).items() if inspect.isfunction(f)}
FUNCTIONS |= {n: (None, vars(U)[n]) for n in ("escape", "unescape", "quoteattr", "__dict_replace", "_gettextwriter", "prepare_input_source")}
FUNCTIONS["_wrapper.__getattr__"] = (None, U._gettextwriter)
MORE = {"quoteattr": 12, "escape": 5, "unescape": 5, "__dict_replace": 5, "_gettextwriter": 6, "prepare_input_source": 10, "XMLGenerator.startElementNS": 16, "XMLGenerator.startElement": 8, "XMLGenerator._qname": 8, "XMLGenerator.startPrefixMapping": 6, "XMLGenerator.__init__": 5,
        "XMLGenerator.characters": 6, "XMLGenerator.ignorableWhitespace": 4, "_wrapper.__getattr__": 1, "XMLGenerator.endDocument": 1}
CHOICES = [o for o in FUNCTIONS for _ in range(MORE.get(o, 3))]
GIVE = {"d": mapping, "entities": mapping, "s": data, "data": data, "out": lambda w: None if w.rng.random() < .15 else Obj(w) if w.rng.random() < .85 else I.known(w), "encoding": CODING, "short_empty_elements": X.truth, "name": data, "attrs": attributes,
        "prefix": lambda w: w.rng.choice(["p", "q", "", None, 0.0, 1.5]) if w.rng.random() < .9 else thing(w), "uri": uri, "content": lambda w: w.rng.choice([b"a<", bytearray(b"&"), b"\xc3\xa9", b"\xff", b""]) if w.rng.random() < .3 else data(w), "target": data, "qname": thing, "endElement": thing,
        "source": lambda w: Obj(w) if w.rng.random() < .6 else data(w), "base": data}


class World(M.World):
    o = None

    def call(self, *a, **k):
        if self.o is not None:
            scan(self.o)
        return super().call(*a, **k)

    def gives(self, o, n, a, k):
        return self.call("self." + n, a, k, data if n == "_qname" else thing)


def gen_case(rng):
    op = rng.choice(CHOICES)
    cls, f = FUNCTIONS[op]
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    del NANS[3:]
    w = X.NOW[0] = World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member, w.pairing = lambda w: b"a", thing, uri if op == "XMLGenerator._qname" else data, attribute if cls else pair
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.2, .3, .5])
    o, attrs = None, []
    function_ = getattr(cls, f) if cls else f
    if cls:
        base = M.subclass(w, cls)
        c = type(base.__name__, (base,), {n: I.called(n) for n in ("_finish_pending_start_element", "_qname") if n != f})
        o = w.o = c.__new__(c)
        object.__setattr__(o, "w", w)
        if f != "__init__" or rng.random() < .3:
            for n in STATE:
                if M.there(w, o, .96):
                    object.__setattr__(o, n, STATE[n](w))
        w.more = [x for x in w.more if not x[0].startswith("object ") and x[0] != "the next object"]
        scan(o)
        attrs = [["self.__class__.__name__", c.__name__], *(["self." + n, val(v)] for n, v in vars(o).items() if n != "w"), *(["object %d" % i, holds(x)] for i, x in enumerate(REFS)), ["the next object", {"i": len(REFS)}]]
        A.SELF[0] = o
    a, kw, left, given = [], {}, [], []
    place = rng.random() < .7
    for p in list(inspect.signature(function_).parameters.values())[1 if cls else 0:]:
        if p.default is not p.empty and rng.random() < .45:
            left.append(None)
            place = False
            continue
        v = nsname(w) if p.name == "name" and (f == "_qname" or "NS" in op) else GIVE[p.name](w)
        (left if p.default is not p.empty else given).append([v] if p.default is not p.empty else v)
        if place:
            a.append(v)
        else:
            kw[p.name] = v
    if op == "__dict_replace":
        while type(given[0]) in (bytes, bytearray) and not plain(given[1]):
            given[0] = data(w)
        if rng.random() < .3:
            given[:2] = beside_bytes(w)
        a, kw = list(given), {}
    if op == "_wrapper.__getattr__":
        a, kw, given = [Obj(w), None], {}, []
        is_raw = lambda x, c: c is io.RawIOBase
        with Patch((U, "isinstance", is_raw), (U, "io", types.SimpleNamespace(TextIOBase=io.TextIOBase, RawIOBase=io.RawIOBase, TextIOWrapper=lambda b, **k: b))):
            b = U._gettextwriter(*a)
        given = [a[0], rng.choice(["read", "close_", "name", ""])]
        function_, a = type(b).__getattr__, [b, given[1]]
    if o is not None and rng.random() < .35:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, STATE[n](w)))(rng.choice([*STATE, "_undeclared_ns_maps", "_undeclared_ns_maps"]))])]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in given], [x and [val(x[0])] for x in left]
    attrs, w.more = attrs + w.more, []
    w.bad, w.hashes, w.unm = bad, True, True
    paths = types.SimpleNamespace(**{n: w.fn("os.path." + n, data) for n in ("normpath", "dirname", "join")}, isfile=w.fn("os.path.isfile", X.truth))
    names = [(U, "isinstance", is_a), (U, "str", STR), (U, "open", w.fn("open", thing)), (U, "getattr", w.fn("getattr", thing)), (U, "os", types.SimpleNamespace(PathLike=os.PathLike, fspath=w.fn("os.fspath", data), path=paths)),
             (U, "hasattr", lambda x, n: w.call("hasattr", (x, n), {}, X.truth) if issubclass(type(x), P.Obj) else hasattr(x, n)), (U, "xmlreader", types.SimpleNamespace(InputSource=w.fn("xmlreader.InputSource", source))),
             (U, "urllib", types.SimpleNamespace(parse=types.SimpleNamespace(urljoin=w.fn("urllib.parse.urljoin", data)), request=types.SimpleNamespace(urlopen=w.fn("urllib.request.urlopen", thing)))),
             (U, "io", types.SimpleNamespace(TextIOBase=io.TextIOBase, RawIOBase=io.RawIOBase, BufferedIOBase=buffered(w), TextIOWrapper=w.fn("io.TextIOWrapper", source)))]
    out = type("module", (), {"stdout": property(lambda self: w.call("sys.stdout", (), {}, source))})()
    sys.set_int_max_str_digits(4300)
    try:
        with Patch(*names):
            sys.modules["sys"] = out
            try:
                x = function_(o, *a, **kw) if cls else function_(*a, **kw)
            finally:
                sys.modules["sys"] = sys
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        missing = e if isinstance(e, KeyError) and not hasattr(e, "known") else None
        r = ["exc", *val(e)] if missing else ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    else:
        missing = None
    finally:
        sys.set_int_max_str_digits(0)
    kept = ["_locator", *STATE] if cls else []
    if cls:
        scan(o)
    now = [[val(vars(o)[n])] if n in vars(o) else None for n in kept] + [[holds(x)] for x in REFS] + [[val(missing.args[0])] if missing else None]
    return {"mod": "textlibs", "fn": "sx.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in kept] + ["object %d" % i for i in range(len(REFS))] + ["the missing key"], "_py": [r, w.log, now]}


def source(w):
    return Obj(w) if w.rng.random() < .95 else I.known(w)


def buffered(w):
    def make():
        w.log.append(["io.BufferedIOBase", [], []])
        w.script.append(["ok", None, []])
        return io.BufferedIOBase()
    return make


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
