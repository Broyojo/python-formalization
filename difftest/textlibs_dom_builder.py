"""Differential test: xml.dom.xmlbuilder.

access: every getter and setter, on objects with random attributes, some of them missing. new: the constructors and
createDOMBuilder with modes that raise when compared. feature: sequences of setFeature, canSetFeature,
supportsFeature, getFeature and _name_xform on one builder; all options are compared after each. save: saveXML on
the random heaps of textlibs_dom. bytes, parse, uri, opener, create, guess, resolve: the bodies that call other
objects; those are fakes that write each call down, change the builder now and then, and give the next answer
of a random list, or raise it. urlparse and urlunparse are the real ones. Compared are the result or the exception
with its arguments, the calls in order with theirs, and the builder after them; for "fixed" the object after it.
The bodies are in lean/PyLean/TextLibs/Dom/Builder.lean and BuilderRun.lean.

Usage: python3 difftest/textlibs_dom_builder.py --cases 20000 --seed 1
"""

import urllib.parse
import urllib.request
import xml.dom.expatbuilder as X
import xml.dom.xmlbuilder as B

import common
import textlibs_dom as D

EXC = [AttributeError, KeyError, ValueError, OSError, TypeError, ZeroDivisionError]
OPTS = ["namespaces", "namespace_declarations", "validation", "external_parameter_entities", "external_general_entities", "external_dtd_subset", "validate_if_schema", "validate",
        "datatype_normalization", "create_entity_ref_nodes", "entities", "whitespace_in_element_content", "cdata_sections", "comments", "charset_overrides_xml_encoding", "infoset",
        "supported_mediatypes_only", "errorHandler", "filter"]
SLOTS = ["byteStream", "characterStream", "stringData", "encoding", "publicId", "systemId", "baseURI"]
BASE = sorted(dir(type("O", (), {})()))


class Truth:
    """An object whose truth value raises, or whose comparison does"""

    def __init__(self, e):
        self.e = e

    def __bool__(self):
        raise self.e

    def __eq__(self, other):
        raise self.e


class Cmp:
    """An object with a list of what its comparisons with 1, 2, 3, 4 give or raise"""

    def __init__(self, l):
        self.l = l

    def __eq__(self, k):
        r = self.l[k - 1]
        if isinstance(r, list):
            raise exc(r)
        return r

    __hash__ = None


class Tape:
    """The calls so far, and the answers to come"""

    def __init__(self, answers, hits=()):
        self.log, self.answers, self.n, self.hits, self.b = [], answers, 0, hits, None

    def __call__(self, *c):
        self.log.append(list(c))
        for i, n, v in self.hits:
            if i == self.n:
                setattr(self.b if n in ("filter", "errorHandler", "entityResolver") else self.b._options, n, value(v, self))
        v = self.answers[self.n] if self.n < len(self.answers) else None
        self.n += 1
        return value(v, self)


class Fake:
    def __init__(self, n, truth, tape):
        self.__dict__.update(n=n, truth=truth, tape=tape)

    def __bool__(self):
        return self.truth

    def __getattr__(self, name):
        if name in ("byteStream", "systemId"):
            return self.tape("attr", plain(self), name)
        raise AttributeError(name)

    def resolveEntity(self, p, s):
        return self.tape("resolve", plain(self), plain(p), plain(s))

    def parseFile(self, s):
        return self.tape("parseFile", plain(self), plain(s))

    def open(self, s):
        return self.tape("open", plain(self), plain(s))

    def info(self):
        return self.tape("info", plain(self))

    def get_param(self, n):
        return self.tape("getParam", plain(self), n)

    def lower(self):
        return self.tape("lower", plain(self))


def exc(j):
    return {c.__name__: c for c in EXC}[j[1]](j[2])


def value(j, tape=None):
    if j is None:
        return None
    if j[0] == "exc":
        raise exc(j)
    return Fake(j[1], j[2], tape) if j[0] == "obj" else j[1]


def plain(v):
    if v is None:
        return None
    if isinstance(v, Fake):
        return ["obj", v.n, v.truth]
    return [type(v).__name__, v]


def outcome(go, f=plain):
    try:
        return ["ok", f(go())]
    except Exception as e:
        return ["exc", type(e).__name__, [str(a) for a in e.args]]


def dump(o, names):
    return [[plain(getattr(o, n))] if hasattr(o, n) else [] for n in names]


def odd(v):
    return v if v is None or isinstance(v, (bool, int, str, Fake)) else Fake(0, True, None)


def dump_any(o, names):
    return [[plain(odd(getattr(o, n)))] if hasattr(o, n) else [] for n in names]


def rand_v(rng):
    return rng.choice([None, None, ["bool", True], ["bool", False], ["int", rng.choice([0, 1, 2, -1, 10 ** 30])], ["str", rng.choice(["", "a", "UTF-8", "\u0130x", "http://h/x"])],
                       ["obj", rng.randrange(1, 9), rng.random() < 0.8], ["obj", rng.randrange(1, 9), True]])


def obj(rng):
    return ["obj", rng.randrange(1, 99), rng.random() < 0.85]


def rand_exc(rng):
    return ["exc", rng.choice(EXC).__name__, rng.choice(["", "no", "x y"])]


NAMES = OPTS + ["infoset", "infoset", "entities", "entities", "namespaces", "validation", "x", "", "-", "_", "__class__", "__dict__", "_settings", "INFO-SET", "name-space-s", "infoset ", "it's", "\u0130", "\u212a", "\n", "\ud800", "comments\u0301"]


def name(rng):
    r = rng.random()
    if r < 0.06:
        return rng.choice([["other", "int", 5], ["other", "NoneType", None], ["other", "L" * 99 + "\u00e9\u00e9", None], ["other", "float", 1.5], ["other", "tuple", ("a",)]])
    n = rng.choice(NAMES)
    if r < 0.5:
        n = "".join(rng.choice([c, c.upper(), "-" if c == "_" else c]) for c in n)
    return ["text", [ord(c) for c in n]]


def the_name(j):
    return "".join(map(chr, j[1])) if j[0] == "text" else type(j[1], (), {})() if len(j[1]) > 20 else j[2]


def truth_of(rng):
    """A state and its truth value"""
    if rng.random() < 0.1:
        return rand_exc(rng)
    return rng.random() < 0.5


def state(j, rng_pick):
    if isinstance(j, list):
        return Truth(exc(j))
    return ([1, True, "x", [0], 2.5, -1] if j else [0, False, "", [], 0.0, None])[rng_pick]


PATHS = ["", "/", "x", "a/b", "/x", "/a/x.xml", "//x", "//a//b", "http://h/x.xml", "http://h/a/x.xml", "http://h", "http://h/a/", "http://h//x", "http://h///a//x", "http://h/a//x", "file:///x", "file:///a/b;p?q#f",
         "http://[", "mailto:a/b", "?q/x", "a/b;c/d", "x//", "///", "http://h/a/b?c/d#e/f"]


def compared(rng):
    """A value, and what its comparisons with 1, 2, 3, 4 give; as an object these come from Cmp"""
    r = rng.random()
    if r < 0.6:
        v = rng.choice([1, 1, 2, 2, 3, 4, 5, -1, 10 ** 20, True, False, 0, "1", "", None])
        return [None if v is None else [type(v).__name__, v], [v == k for k in (1, 2, 3, 4)]]
    if r < 0.75:
        v = rng.choice([1.0, 2.0, 4.0, 1.5, 0.0, 3 + 0j])
        return [["obj", 0, bool(v), v.real], [v == k for k in (1, 2, 3, 4)]]
    return [["obj", 0, True], [rand_exc(rng) if rng.random() < 0.2 else rng.random() < 0.25 for _ in range(4)]]


def the_compared(v, l):
    return value(v) if v is None or v[0] != "obj" else v[3] if len(v) > 3 else Cmp(l)


FULL = ["http", "https", "HTTP", "ftp", "file", "data", "urn", "x", "tel", "1a", "\u017fip"]


def uri(rng):
    """A text with random parts, most of them there"""
    def piece(chars, n=3):
        return "".join(rng.choice(chars) for _ in range(rng.randrange(n + 1)))
    path = piece(["/", "/", "a", "b.xml", ";p", ":", "@", "//", "\u00e9", "%2F", "\t", " "], 5)
    host = rng.choice(["h", "h", "h", "", "u:p@h:80", "[::1]", "[::1]:8", "[1.2.3.4]", "[zz]", "[v1.a]", "a[", "]b", "\u2100", "h\u00e9", "a\u2100b", "\uff0fx"])
    s = rng.choice(["", "", "", " ", "\x00", "\n"])
    if rng.random() < 0.85:
        s += rng.choice(FULL) + ":"
    if rng.random() < 0.8:
        s += "//" + host
        if rng.random() < 0.8:
            path = "/" + path
    s += path
    for c in ";?#":
        if rng.random() < 0.35:
            s += c + piece(["", "q=1", "/", "?", ";", "#", "&", "\r"], 2)
    return s


def nfkc_of(s):
    """What unicodedata gives for the netloc that urlsplit looks at"""
    import unicodedata
    s = s.lstrip("".join(map(chr, range(33))))
    for c in "\t\r\n":
        s = s.replace(c, "")
    if "//" not in s:
        return []
    n = s[s.index("//") + 2:]
    for c in "/?#":
        n = n.split(c)[0]
    for c in "@:#?":
        n = n.replace(c, "")
    return [[n, unicodedata.normalize("NFKC", n)]]


def gen(rng):
    k = rng.choice(["access"] * 3 + ["new"] * 2 + ["fixed"] + ["feature"] * 5 + ["save"] * 2 + ["bytes", "parse", "parse", "parse", "uri", "uri", "opener", "create", "guess", "guess", "resolve", "resolve", "resolve"])
    p = rng.randrange(6)
    if k == "access":
        c = rng.choice(["DOMBuilder", "DOMInputSource", "DOMBuilderFilter"])
        names = {"DOMBuilder": ["entityResolver", "errorHandler", "filter"], "DOMInputSource": SLOTS, "DOMBuilderFilter": ["whatToShow", "FILTER_ACCEPT", "FILTER_REJECT", "FILTER_SKIP", "FILTER_INTERRUPT"]}[c]
        n = rng.choice(["_get_" + x for x in names] + ["_set_" + x for x in names]) if c != "DOMBuilderFilter" else rng.choice(["_get_whatToShow", "acceptNode", "startContainer"])
        q = rng.choice([1, 0.7, 0.3])
        have = {x: rand_v(rng) for x in names if rng.random() < q}
        if c == "DOMBuilder":
            have = {x: have.get(x) for x in names}
        if c == "DOMBuilderFilter":
            have = {**dict(whatToShow=["int", 4294967295], FILTER_ACCEPT=["int", 1], FILTER_REJECT=["int", 2], FILTER_SKIP=["int", 3], FILTER_INTERRUPT=["int", 4]), **have}
        return dict(mod="textlibs", fn="domb.access", a=[c + "." + n, list(have.items()), rand_v(rng), names])
    if k == "new":
        w = rng.choice(["builder", "source", "createSource", "create", "create", "create"])
        a = [w, BASE, OPTS + ["__class__", "x"]]
        if w == "source":
            a.append([[x, rand_v(rng)] for x in SLOTS if rng.random() < 0.5])
        if w == "create":
            a += compared(rng) + [rng.choice([None, None, rand_v(rng)])]
        return dict(mod="textlibs", fn="domb.new", a=a)
    if k == "fixed":
        w = rng.choice(["getAsync", "setAsync", "abort", "load", "loadXML", "writer", "context"])
        if w == "context":
            return dict(mod="textlibs", fn="domb.fixed", a=[w, [], OPTS[:3]] + compared(rng))
        names = ["async_", "implementation", "x"]
        have = [[x, rand_v(rng)] for x in names if rng.random() < 0.6 or x == "async_"]
        return dict(mod="textlibs", fn="domb.fixed", a=[w, have, names, truth_of(rng), p])
    if k == "feature":
        gone = [x for x in OPTS if rng.random() < 0.2] if rng.random() < 0.3 else []
        if rng.random() < 0.25:
            gone.append("infoset")
        steps = []
        for _ in range(rng.randrange(1, 6)):
            op = rng.choice(["set", "set", "set", "can", "has", "get", "get", "xform", "put"])
            if op == "put":
                n = rng.choice([x for x in OPTS if x not in gone])
                steps.append([op, ["text", [ord(c) for c in n]], rand_v(rng)])
            else:
                steps.append([op, ["text", [ord(c) for c in "infoset"]] if op == "get" and "infoset" in gone and rng.random() < 0.7 else name(rng), truth_of(rng), rng.randrange(6)])
        return dict(mod="textlibs", fn="domb.feature", a=[BASE, gone, steps])
    if k == "save":
        w = D.build(rng)
        D.CUR = None
        docs = [n for n in w.nodes if n.nodeType == 9]
        d = rng.choice(docs)
        s = None if rng.random() < 0.3 else rng.choice(w.nodes)
        c = dict(mod="textlibs", fn="domb.save", a=[D.shows(w), w.of(d), w.of(s)])
        c["py"] = D.outcome(w, lambda: B.DocumentLS.saveXML(d, s))
        return c
    answers = [rand_exc(rng) if rng.random() < 0.08 else obj(rng) if rng.random() < 0.8 else rand_v(rng) for _ in range(9)]
    b = [rand_v(rng) for _ in range(3)]
    res = rng.choice([None, None, obj(rng)])
    arg = obj(rng) if k in ("parse", "guess") else rand_v(rng)
    nf = []
    if k == "resolve":
        res = rand_v(rng)
        t = rng.choice(PATHS) if rng.random() < 0.3 else uri(rng)
        arg = rng.choice([["str", t]] * 12 + [None])
        nf = nfkc_of(t)
        answers[0] = answers[0] if answers[0] and answers[0][0] in ("exc", "obj") else obj(rng)
    hits = [[rng.randrange(6), rng.choice(["filter", "errorHandler", "entityResolver", "comments", "filter", "entities"]), rand_v(rng)] for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    if k == "uri":
        i = 0 if res and res[2] else 1
        for i in range(i + 1):
            answers[i] = answers[i] if answers[i] and answers[i][0] in ("exc", "obj") else obj(rng)
    if k in ("bytes", "parse", "uri", "guess"):
        # a method is only looked for on objects that have it; what None or an int raises there is the answer of the call
        if k == "guess":
            for i in (0, 1):
                answers[i] = answers[i] if answers[i] and answers[i][0] in ("exc", "obj") else obj(rng)
            answers[2] = answers[2] if not answers[2] or answers[2][0] in ("exc", "obj", "str") else None
        elif k == "bytes":
            answers[0] = answers[0] if answers[0] and answers[0][0] in ("exc", "obj") else obj(rng)
        else:
            at = {"parse": 0, "uri": 1 if res and res[2] else 2}[k]
            fp = answers[at]
            if rng.random() < 0.6:
                fp = answers[at] = None
            sid = answers[at + 1]
            t = fp is None and (bool(sid) and (sid[0] == "obj" and sid[2] or sid[0] in ("int", "str", "bool") and bool(sid[1])))
            m = at + 1 if fp is not None else at + 4 if t else at + 2
            answers[m] = answers[m] if answers[m] and answers[m][0] in ("exc", "obj") else obj(rng)
    return dict(mod="textlibs", fn="domb." + k, a=[answers, *b, res, arg, hits, nf])


def with_patches(tape, go):
    old = urllib.request.urlopen, urllib.request.build_opener, X.makeBuilder, B.DOMEntityResolver
    urllib.request.urlopen = lambda u: tape("urlopen", plain(u))
    urllib.request.build_opener = lambda: tape("buildOpener")
    X.makeBuilder = lambda o: tape("maker", dump(o, OPTS))
    B.DOMEntityResolver = lambda: tape("newResolver")
    try:
        return go(old)
    finally:
        urllib.request.urlopen, urllib.request.build_opener, X.makeBuilder, B.DOMEntityResolver = old


def run_effects(k, a):
    tape = Tape(a[0], a[6])
    b = tape.b = B.DOMBuilder()
    b._options.comments, b.filter, b.errorHandler, b.entityResolver = (value(x, tape) for x in a[1:5])
    own = b._options
    arg = value(a[5], tape)

    def go(old):
        real = old[3]
        if k == "bytes":
            return outcome(lambda: b._parse_bytestream(arg, b._options))
        if k == "parse":
            return outcome(lambda: b.parse(arg))
        if k == "uri":
            return outcome(lambda: b.parseURI(arg))
        if k == "create":
            return outcome(lambda: real()._create_opener())
        if k == "guess":
            return outcome(lambda: real()._guess_media_encoding(arg))
        if k == "opener":
            class R(real):
                _opener = property(lambda s: tape("own", "_opener"), lambda s, v: tape("assign", "_opener", plain(v)) and None)

                def _create_opener(self):
                    return tape("createOpener")
            return outcome(lambda: R()._get_opener())

        class R(real):
            def _get_opener(self):
                return tape("getOpener")

            def _guess_media_encoding(self, source):
                return tape("guess", [plain(getattr(source, n)) for n in SLOTS])

        return outcome(lambda: R().resolveEntity(value(a[4], tape), arg), lambda s: [plain(getattr(s, n)) for n in SLOTS])
    r = with_patches(tape, go)
    if r[0] == "exc" and "does not appear to be an IPv4 or IPv6 address" in str(r[2]):
        r[2] = ["~does not appear to be an IPv4 or IPv6 address"]
    assert b._options is own and vars(b).keys() <= {"_options", "filter", "errorHandler", "entityResolver"}
    return {"ok": [r, [dump(own, OPTS), plain(b.filter), plain(b.errorHandler), plain(b.entityResolver)], tape.log]}


def run(c):
    k, a = c["fn"][5:], c["a"]
    if k == "save":
        return {"ok": c["py"]}
    if k in ("bytes", "parse", "uri", "opener", "create", "guess", "resolve"):
        return run_effects(k, a)
    if k == "access":
        cls, n = a[0].split(".")
        o = getattr(B, cls)()
        if cls == "DOMInputSource":
            for x in SLOTS:
                delattr(o, x)
        have = {x: value(v) for x, v in a[1]}
        for x, v in have.items():
            setattr(o, x, v)
        r = outcome(lambda: getattr(o, n)(*([] if n.startswith("_get") else [value(a[2])])))
        return {"ok": [r, dump(o, a[3])]}
    if k == "new":
        def show(b):
            assert vars(b).keys() == {"_options"} and not vars(b._options)
            return [dump_any(b._options, a[2]), [plain(b.filter), plain(b.errorHandler), plain(b.entityResolver)]]
        if a[0] == "builder":
            return {"ok": show(B.DOMBuilder())}
        if a[0] == "source":
            o = B.DOMInputSource()
            for x, v in a[3]:
                setattr(o, x, value(v))
            o.__init__()
            return {"ok": dump(o, SLOTS)}
        if a[0] == "createSource":
            return {"ok": dump(B.DOMImplementationLS().createDOMInputSource(), SLOTS)}
        return {"ok": outcome(lambda: B.DOMImplementationLS().createDOMBuilder(the_compared(a[3], a[4]), value(a[5])), show)}
    if k == "fixed":
        w = a[0]
        if w == "context":
            d = B.DOMBuilder()
            r = outcome(lambda: d.parseWithContext(None, 5, the_compared(a[3], a[4])))
            assert vars(d).keys() == {"_options"} and not vars(d._options)
            return {"ok": [r, [[]] * 3]}
        d = B.DOMImplementationLS() if w == "writer" else B.DocumentLS()
        for x, v in a[1]:
            setattr(d, x, value(v))
        before = list(vars(d))
        s = state(a[3], a[4])
        r = outcome(lambda: {"getAsync": lambda: d._get_async(), "setAsync": lambda: d._set_async(s), "abort": lambda: d.abort(), "load": lambda: d.load(s), "loadXML": lambda: d.loadXML(s), "writer": lambda: d.createDOMWriter()}[w]())
        assert list(vars(d)) == before
        return {"ok": [r, dump(d, a[2])]}
    b = B.DOMBuilder()
    if a[1]:
        o = type("Options", (), {x: v for x, v in vars(B.Options).items() if x in OPTS and x not in a[1]})()
        b._options = o
    out = []
    for op, n, *r in a[2]:
        nm = the_name(n)
        if op == "set":
            out.append([outcome(lambda: b.setFeature(nm, state(*r))), dump(b._options, OPTS)])
        elif op == "can":
            out.append(outcome(lambda: b.canSetFeature(nm, state(*r)), lambda x: x))
        elif op == "has":
            out.append(outcome(lambda: b.supportsFeature(nm), lambda x: x))
        elif op == "get":
            out.append(outcome(lambda: b.getFeature(nm), lambda x: plain(odd(x))))
        elif op == "xform":
            out.append(outcome(lambda: B._name_xform(nm), lambda x: [ord(c) for c in x]))
        else:
            setattr(b._options, nm, value(r[0]))
            out.append(None)
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen, run)
