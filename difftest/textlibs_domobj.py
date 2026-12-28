"""Differential test: the small bodies of xml.dom.minidom and xml.dom.minicompat.

Getters, setters, constructors, methods with a constant body, NodeList, hasFeature, _nssplit, the
comparisons of NamedNodeMap, ReadOnlySequentialNamedNodeMap, user data with handlers that may raise,
and the element infos, each on real objects, against lean/PyLean/TextLibs/Dom/Easy.lean. A method
is compared with its result and with the attributes of the object after it.

Usage: python3 difftest/textlibs_domobj.py --cases 20000 --seed 1
"""

import os
import xml.dom
import xml.dom.expatbuilder as expatbuilder
import xml.dom.domreg as domreg
import xml.dom.minicompat as C
import xml.dom.minidom as M
import xml.dom.pulldom as pulldom
from xml.dom.NodeFilter import NodeFilter

import common
import textlibs_dom as D


class Token:
    """An object that is only itself"""

    def __init__(self, n):
        self.n = n


# For each class, how to make an object without __init__, and the attributes to look at
SHAPES = {
    "Node": (M.Node, ["childNodes", "x"]), "Attr": (M.Attr, ["ownerElement", "ownerDocument", "_name", "_value", "namespaceURI", "_prefix", "childNodes", "_localName", "specified"]),
    "TypeInfo": (M.TypeInfo, ["namespace", "name"]), "Element": (M.Element, ["ownerDocument", "parentNode", "tagName", "nodeName", "prefix", "namespaceURI", "childNodes", "nextSibling", "previousSibling", "_attrs", "_attrsNS", "_localName"]),
    "ProcessingInstruction": (M.ProcessingInstruction, ["target", "data"]), "CharacterData": (M.Text, ["_data", "ownerDocument", "parentNode", "previousSibling", "nextSibling"]),
    "Comment": (M.Comment, ["_data", "ownerDocument", "parentNode", "previousSibling", "nextSibling"]), "Identified": (M.Notation, ["publicId", "systemId", "nodeName"]),
    "DocumentType": (M.DocumentType, ["internalSubset", "publicId"]), "Entity": (M.Entity, ["actualEncoding", "encoding", "version", "nodeName", "notationName", "publicId", "systemId", "childNodes"]),
    "Notation": (M.Notation, ["publicId", "systemId", "nodeName"]), "DocumentFragment": (M.DocumentFragment, ["childNodes", "x"]),
    "Document": (M.Document, ["actualEncoding", "doctype", "documentURI", "encoding", "errorHandler", "standalone", "strictErrorChecking", "version", "childNodes", "_elem_info", "_id_cache", "_id_search_stack"]),
    "ReadOnlySequentialNamedNodeMap": (M.ReadOnlySequentialNamedNodeMap, ["_seq"]), "ElementInfo": (M.ElementInfo, ["tagName"]), "NamedNodeMap": (M.NamedNodeMap, ["_attrs", "_attrsNS", "_ownerElement"]),
    "Childless": (M.Text, ["_data"]), "NodeList": (C.NodeList, []), "EmptyNodeList": (C.EmptyNodeList, []),
}
# How many arguments each method gets
METHODS = {
    **{m: 0 for m in "Node._get_childNodes Attr._get_specified Attr._get_name Attr._get_value Attr._get_prefix TypeInfo._get_name TypeInfo._get_namespace Element._get_tagName ProcessingInstruction._get_nodeValue "
       "ProcessingInstruction._get_nodeName CharacterData._get_data Identified._get_publicId Identified._get_systemId DocumentType._get_internalSubset Entity._get_actualEncoding Entity._get_encoding Entity._get_version "
       "Document._get_actualEncoding Document._get_doctype Document._get_documentURI Document._get_encoding Document._get_errorHandler Document._get_standalone Document._get_strictErrorChecking Document._get_version "
       "DocumentFragment.__init__ CharacterData.__init__ Document.__init__ NamedNodeMap.__getstate__ ReadOnlySequentialNamedNodeMap.__getstate__ ElementInfo.__getstate__ Node.__bool__ Node._get_localName "
       "Childless._get_firstChild Childless._get_lastChild Childless.hasChildNodes ElementInfo.isElementContent ElementInfo.isEmpty EmptyNodeList._get_length Node.__enter__".split()},
    **{m: 1 for m in "ProcessingInstruction._set_nodeValue ProcessingInstruction._set_nodeName CharacterData._set_data ReadOnlySequentialNamedNodeMap.__init__ ElementInfo.__init__ Comment.__init__ "
       "ReadOnlySequentialNamedNodeMap.__setstate__ ElementInfo.__setstate__ ElementInfo.getAttributeType ElementInfo.isId ReadOnlySequentialNamedNodeMap.removeNamedItem ReadOnlySequentialNamedNodeMap.setNamedItem "
       "ReadOnlySequentialNamedNodeMap.setNamedItemNS NodeList._set_length EmptyNodeList._set_length EmptyNodeList.item".split()},
    **{m: 2 for m in "TypeInfo.__init__ ProcessingInstruction.__init__ Identified._identified_mixin_init ElementInfo.getAttributeTypeNS ElementInfo.isIdNS ReadOnlySequentialNamedNodeMap.removeNamedItemNS".split()},
    **{m: 3 for m in "Notation.__init__ NamedNodeMap.__init__ NamedNodeMap.__setstate__ Element.__init__".split()},
    **{m: 4 for m in "Entity.__init__ Attr.__init__".split()},
}


def value(v, me):
    if v is None or v is True or v is False:
        return v
    if v is me:
        return ["obj", 7]
    if v is M._no_type:
        return ["obj", 0]
    if isinstance(v, Token):
        return ["obj", v.n]
    if type(v) is int:
        return ["int", v]
    if isinstance(v, str):
        return ["str", v]
    if isinstance(v, dict) and not v:
        return ["dict"]
    if isinstance(v, (list, tuple)):
        return ["list" if isinstance(v, list) else "tuple", *(value(x, me) for x in v)]
    return ["new", type(v).__name__]


def get(o, n):
    try:
        return getattr(o, n)
    except AttributeError:
        return None


def token(rng):
    return None if rng.random() < 0.25 else Token(rng.randrange(10, 99))


def method(rng):
    name = rng.choice(list(METHODS))
    cls, meth = name.split(".")
    klass, names = SHAPES[cls]
    o = klass.__new__(klass)
    vals = [token(rng) for _ in names]
    for n, v in zip(names, vals):
        # "nodeName" of these classes and "data" are properties over attributes that are in the list
        setattr(o, n, v)
    args = [token(rng) for _ in range(METHODS[name])]
    f = M.Childless.__dict__[meth] if cls == "Childless" else M.Node.__dict__[meth] if cls == "Node" else getattr(klass, meth)
    call = [tuple(args)] if name == "NamedNodeMap.__setstate__" else [[args[0]]] if name == "ReadOnlySequentialNamedNodeMap.__setstate__" else args

    def go():
        try:
            r = ["ok", value(f(o, *call), o)]
        except Exception as e:
            r = ["exc", type(e).__name__, list(e.args)]
        return [r, [value(get(o, n), o) for n in names]]
    j = lambda v: None if v is None else ["obj", v.n]
    return [name, names, [j(v) for v in vals], [j(v) for v in args]], go


def a_list(rng):
    l = [rng.randrange(5) for _ in range(rng.choice([0, 0, 1, 2, 3, 5]))]
    i, s = rng.randrange(-6, 7), rng.choice([None, [], [1], [3, 4]])

    def go():
        n, nl, z = M.DocumentFragment(), C.NodeList(l), C.NodeList(l)
        n.childNodes = nl
        z.__setstate__(s)
        e = C.EmptyNodeList()
        assert e + l == e.__radd__(l) == l and type(e + l) is type(l + e) is C.NodeList
        return [n.hasChildNodes(), n.firstChild, n.lastChild, nl.item(i), nl.length, list(z), list(e + l)]
    return [l, i, s], go


def outcome(f):
    try:
        return ["ok", f()]
    except Exception as e:
        return ["exc", type(e).__name__, list(e.args)]


def feature(rng):
    f = rng.choice(["core", "Core", "XML", "xml", "LS-Load", "ls-load", "ls", "", "html"])
    v, d = rng.choice([None, "", "1.0", "2.0", "3.0", "1"]), rng.random() < 0.8

    def go():
        doc = M.Document()
        n = doc.createElement("a")
        if not d:
            n.ownerDocument = None
        i = M.Document.implementation
        assert doc.isSupported(f, v) == i.hasFeature(f, v)
        return [i.hasFeature(f, v), 1 if i.getInterface(f) is i else i.getInterface(f), outcome(lambda: n.isSupported(f, v)), outcome(lambda: 2 if n.getInterface(f) is n else n.getInterface(f))]
    return [f, v, d], go


def split(rng):
    q = "".join(rng.choice("ab::") for _ in range(rng.randrange(6)))
    return [q], lambda: list(M._nssplit(q))


def compare(rng):
    es = [M.Element("a"), M.Element("b")]
    maps = [e.attributes for e in es for _ in range(2)]
    a, b = rng.choice(maps), rng.choice([*maps, *es, Token(3)])
    ids = sorted({id(x) for x in (a, b)})
    ds = [id(e._attrs) for e in es]
    x = getattr(b, "_attrs", None)
    return [ids.index(id(a)), ds.index(id(a._attrs)), ids.index(id(b)), None if x is None else ds.index(id(x))], lambda: [a == b, a < b, a > b, a <= b, a >= b]


def ro(rng):
    d = M.Document()
    s = []
    for _ in range(rng.randrange(5)):
        k = rng.random()
        s.append(d.createElementNS(rng.choice(D.URIS), rng.choice(D.NAMES)) if k < 0.6 else M.Notation(rng.choice(D.NAMES), None, None) if k < 0.8 else M.Entity(rng.choice(D.NAMES), None, None, None))
    n, u, l, i = rng.choice(D.NAMES), rng.choice(D.URIS), rng.choice(["a", "b", None]), rng.randrange(-3, 6)

    def go():
        m = M.ReadOnlySequentialNamedNodeMap(s)
        w = lambda x: None if x is None else [y is x for y in s].index(True)
        assert len(m) == m.length
        return [w(m.getNamedItem(n)), w(m.getNamedItemNS(u, l)), D_out(lambda: w(m[n])), D_out(lambda: w(m[u, l])), len(m), w(m.item(i))]
    return [[[x.nodeName, x.namespaceURI, x.localName] for x in s], n, u, l, i], go


def D_out(f):
    try:
        return ["ok", f()]
    except Exception as e:
        return ["exc", type(e).__name__, [list(a) if isinstance(a, tuple) else a for a in e.args]]


class Handler:
    def __init__(self, n):
        self.n = n

    def handle(self, operation, key, data, src, dst):
        assert (operation, src, dst) == (1, "src", "dst")
        CALLS.append([self.n, key, data])
        if self.n == BAD[0]:
            raise ZeroDivisionError(self.n)


CALLS, BAD = [], [None]


def user(rng):
    ops = []
    for _ in range(rng.randrange(1, 9)):
        k = rng.choice("abc")
        r = rng.random()
        ops.append(["set", k, rng.choice([None, 0, 5, 6]), rng.choice([None, 1, 2, 3])] if r < 0.6 else ["get", k] if r < 0.8 else ["call", k, rng.choice([None, 1, 2])])

    def go():
        n, out = M.Element("a"), []
        for o in ops:
            if o[0] == "set":
                out.append(n.setUserData(o[1], o[2], None if o[3] is None else Handler(o[3])))
            elif o[0] == "get":
                out.append(n.getUserData(o[1]))
            else:
                CALLS.clear()
                BAD[0] = o[2]
                try:
                    n._call_user_data_handler(1, "src", "dst")
                    r = None
                except ZeroDivisionError as e:
                    r = e.args[0]
                out.append([r, list(CALLS)])
            d = getattr(n, "_user_data", None)
            out.append(None if d is None else [[k, v[0], None if v[1] is None else v[1].n] for k, v in d.items()])
        return out
    return [ops], go


class Info:
    def __init__(self, n):
        self.n = n

    def isId(self, name):
        return (len(name) + self.n) % 2 == 0

    def isIdNS(self, uri, local):
        return (len(uri) + len(local or "") + self.n) % 3 == 0

    def getAttributeType(self, name):
        return 100 * self.n + len(name)

    def getAttributeTypeNS(self, uri, local):
        return 100 * self.n + 10 * len(uri) + len(local or "")

    def isElementContent(self):
        return self.n % 2 == 1


def info(rng):
    w = D.build(rng)
    D.CUR = None
    for n in w.nodes:
        if n.nodeType in (3, 4):
            n.data = rng.choice([" ", "\n\t", "", "x", " x", "\u00a0", "\x0b"])
            if rng.random() < 0.1:
                n.ownerDocument = None
    tab = {}
    for e in w.nodes:
        if e.nodeType == 1 and rng.random() < 0.7:
            tab[(e.namespaceURI, e.localName) if e.namespaceURI else e.tagName] = Info(rng.randrange(6))
    for d in w.nodes:
        if d.nodeType == 9:
            d._elem_info = tab
    before = D.shows(w)

    def go():
        out = []
        for n in w.nodes:
            if n.nodeType == 2:
                out.append([n.isId, None if n.schemaType is M._no_type else n.schemaType])
            elif n.nodeType == 1:
                i = next(d for d in w.nodes if d.nodeType == 9)._get_elem_info(n)
                out.append(None if i is None else i.getAttributeType(""))
            elif n.nodeType in (3, 4):
                out.append([white(n), w.of(M._get_containing_element(n)), w.of(M._get_containing_entref(n))])
            else:
                out.append(None)
        return out
    return [before, [[list(k) if isinstance(k, tuple) else k, v.n] for k, v in tab.items()]], go


def white(n):
    try:
        return n.isWhitespaceInElementContent
    except AttributeError as e:
        return ["exc", "AttributeError", list(e.args)]


def words(rng):
    ws = [rng.choice(["core", "XML", "xml", "Ls-Load", "1.0", "2.0", "3.0", "9", "x'", "x9"]) for _ in range(rng.randrange(6))]
    ps = [[rng.choice(["core", "XML", "xml", "ls-load", "x"][:3 + 2 * (rng.random() < 0.3)]), rng.choice([None, "", "1.0", "2.0", "9"][:4 + (rng.random() < 0.3)])] for _ in range(rng.randrange(5))]
    sep = rng.choice([" ", "\n ", "\t"])

    class Dom:
        def hasFeature(self, f, v):
            if v == "9":
                raise ZeroDivisionError
            return M.Document.implementation.hasFeature(f, v)

    def impl(x):
        r = M.getDOMImplementation(x)
        assert r is None or r is M.Document.implementation
        return r is not None

    def go():
        t = sep.join(ws)
        return [outcome(lambda: [list(p) for p in domreg._parse_feature_string(t)]), outcome(lambda: impl(t)), outcome(lambda: impl(rng.choice([list, tuple])(map(tuple, ps)))), outcome(lambda: impl(None)), outcome(lambda: domreg._good_enough(Dom(), ps))]
    return [ws, ps], go


def typeinfo(rng):
    a = [rng.choice([None, "", "u", "u'v"]), rng.choice(["", "CDATA", "a\nb", "é"])]
    return a, lambda: repr(M.TypeInfo(*a))


def pairs(rng):
    return [[rng.choice(["core", "XML", "xml", "ls-load", "x"]), rng.choice([None, "", "1.0", "2.0", "9"][:4 + (rng.random() < 0.2)])] for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))]


class Impl:
    def __init__(self, k):
        self.k = k

    def hasFeature(self, f, v):
        if v == "9":
            raise ZeroDivisionError
        return self.k == 1 or (self.k % 3 != 0 and M.Document.implementation.hasFeature(f, v))


def getdom(rng):
    """The registry: some registrations, then a lookup by name, by PYTHON_DOM or by features"""
    names = ["a", "b", "c", "minidom", "4DOM", ""]
    regs = [[rng.choice(names[:4 + 2 * (rng.random() < 0.3)]), rng.choice([1, 2, 3, 3, 6, 6, 4, 99])] for _ in range(rng.randrange(5))]
    env = rng.choice([None] * 8 + names)
    name = rng.choice([None] * 6 + names)
    f = ["text", [rng.choice(["core", "XML", "ls-load", "1.0", "3.0", "x"]) for _ in range(rng.randrange(4))]] if rng.random() < 0.3 else ["pairs", pairs(rng)]

    def factory(k):
        def g():
            if k == 99:
                raise ValueError("no")
            return Impl(k)
        return g

    def go():
        old, had = dict(domreg.registered), os.environ.pop("PYTHON_DOM", None)
        try:
            domreg.registered.clear()
            for n, k in regs:
                assert domreg.registerDOMImplementation(n, factory(k)) is None
            keys = list(domreg.registered)
            if env is not None:
                os.environ["PYTHON_DOM"] = env
            r = outcome(lambda: domreg.getDOMImplementation(name, " ".join(f[1]) if f[0] == "text" else [tuple(p) for p in f[1]]))
            if r[0] == "ok":
                r[1] = 0 if r[1] is M.Document.implementation else r[1].k
            return [keys, "no end" if r[:2] == ["exc", "RecursionError"] else r]
        finally:
            domreg.registered.clear()
            domreg.registered.update(old)
            os.environ.pop("PYTHON_DOM", None)
            if had is not None:
                os.environ["PYTHON_DOM"] = had
    return [regs, env, name, f], go


def defprop(rng):
    name = rng.choice(["a", "b", "a'"])
    mem = [n for n in ("_get_a", "_get_b", "_get_a'", "_set_a", "_set_b", "b", "z") if rng.random() < (0.3 if n[:4] == "_set" else 0.7)]
    bad = rng.random() < 0.2

    def go():
        class V:
            def __index__(self):
                return 5

        def fn(n):
            def g(self):
                if bad:
                    raise ZeroDivisionError
                return 5 + len(n)
            return g
        fs = {n: fn(n) for n in mem}
        K = type("K", (), dict(fs))
        r = outcome(lambda: C.defproperty(K, name, "text"))
        o = K()
        if not isinstance(K.__dict__.get(name), property):
            return [r, None, None, [K.__dict__[n] is fs[n] for n in mem if n != name]]
        assert K.__dict__[name].__doc__ == "text"
        return [r, outcome(lambda: getattr(o, name)), outcome(lambda: setattr(o, name, 6)), [K.__dict__[n] is fs[n] for n in mem if n != name]]
    return [mem, name, bad], go


def parse(rng):
    """parse and parseString with the functions of expatbuilder and pulldom replaced by ones that note the call"""
    bad = lambda: rng.random() < 0.12
    script = [["exc", "0"] if bad() else ["obj", rng.randrange(9)], ["exc", "1"] if bad() else ["none"] if bad() else ["pair", rng.randrange(9), rng.randrange(9)], ["exc", "2"] if bad() else ["none"], ["exc", "3"] if bad() else ["obj", 4]]
    x, p, b = rng.randrange(9), rng.choice([None, None, 3, 0]), rng.choice([None, None, 0, 1, 512])

    def go():
        log = []

        def step(*ev):
            log.append(list(ev))
            r = script[len(log) - 1]
            if r[0] == "exc":
                raise ZeroDivisionError(r[1])
            return None if r[0] == "none" else tuple(Token(i) for i in r[1:])

        class Stream:
            def __init__(self, n):
                self.n = n

            def getEvent(self):
                return step("getEvent", self.n)

            def expandNode(self, x):
                return step("expandNode", self.n, x.n)

            def clear(self):
                return step("clear", self.n)
        num = lambda v: v.n if isinstance(v, Token) else v
        pull = lambda f: lambda *a, **kw: Stream(step("pull." + f, *(t.n for t in a), [[k, num(v)] for k, v in kw.items()])[0].n)
        ex = lambda f: lambda *a: step("expat." + f, *(t.n for t in a))[0]
        saved = expatbuilder.parse, expatbuilder.parseString, pulldom.parse, pulldom.parseString
        out = []
        try:
            expatbuilder.parse, expatbuilder.parseString, pulldom.parse, pulldom.parseString = ex("parse"), ex("parseString"), pull("parse"), pull("parseString")
            q = None if p is None else Token(p)
            for f in (lambda: M.parse(Token(x), q, b), lambda: M.parseString(Token(x), q)):
                log.clear()
                r = outcome(f)
                out.append([["ok", r[1].n] if r[0] == "ok" else r, list(log)])
        finally:
            expatbuilder.parse, expatbuilder.parseString, pulldom.parse, pulldom.parseString = saved
        return out
    return [script, x, p, b], go


def make(rng):
    """The new Entity, Notation and DocumentType, and the codes of the exceptions"""
    v = [token(rng) for _ in range(4)]
    q = rng.choice([None, "", "a", "p:b", ":", "a:", "a:b:c", ":x"])
    cls = rng.choice([c for c in vars(xml.dom).values() if isinstance(c, type) and issubclass(c, xml.dom.DOMException) and c is not xml.dom.DOMException] + [type("Mine", (xml.dom.DOMException,), {})])
    own = rng.choice([None, None, 0, 5, 99])
    f = ["nodeName", "publicId", "systemId", "notationName", "ownerDocument", "childNodes", "nodeValue", "parentNode", "encoding", "version", "actualEncoding"]

    def go():
        d = M.Document()
        out = []
        for n, fields in ((d._create_entity(*v), f), (d._create_notation(*v[:3]), [x for x in f])):
            assert n.ownerDocument is d and len(n.childNodes) == 0
            out.append([["ok", None], [["obj", 7] if x == "ownerDocument" else None if x == "childNodes" and n.nodeType == 12 else value(get(n, x), None) for x in fields]])
        t = M.DocumentType(q)
        assert len(t.entities) == len(t.notations) == 0 and t.entities is not t.notations
        out.append([["ok", None], [value(get(t, x), None) if get(t, x) is not None else None for x in ("name", "nodeName", "entities", "notations", "publicId", "systemId", "parentNode", "ownerDocument")]])
        e = cls("x")
        if own is not None:
            e.code = own
        out.append(outcome(e._get_code))
        return out
    return [[None if x is None else ["obj", x.n] for x in v], q, cls.__name__, own], go


def raises(rng):
    """What raises for any argument, and the errors of the exceptions (compared with the constants of the model)"""
    a = [Token(rng.randrange(9)) for _ in range(rng.randrange(3))]

    def go():
        out = []
        for f in (lambda: xml.dom.DOMException(*a), lambda: xml.dom.NotFoundErr(*a).args == tuple(a), lambda: NodeFilter.acceptNode(NodeFilter(), Token(1))):
            out.append(outcome(f))
        return out
    return [[x.n for x in a]], go


def node(rng):
    w = D.build(rng)
    q, u, l = rng.choice(D.NAMES), rng.choice(D.URIS), rng.choice(["a", "b", "c", None])
    for n in w.nodes:
        if n.nodeType in (3, 4, 8) and rng.random() < 0.3:
            n.data = rng.choice(["0123456789", "0123456789a", "a'\"\n", "\u20ac" * 11])

    def go():
        out = []
        for n in w.nodes:
            assert n.isSameNode(n) is True and n.isSameNode(w.nodes[0]) is (n is w.nodes[0])
            if n.nodeType == 1:
                m, x = n.attributes, Token(77)
                assert m._attrs is n._attrs and m._attrsNS is n._attrsNS and m._ownerElement is n and type(m) is M.NamedNodeMap and m is not n.attributes
                g = m.get(q, x)
                assert m.get("nothing") is None
                out.append([m._ownerElement is n, [[k, w.of(v)] for k, v in m._attrs.items()], len(m._attrsNS), q in m, (u, l) in m, 77 if g is x else w.of(g), w.of(m.getNamedItem(q)), w.of(m.getNamedItemNS(u, l))])
            elif n.nodeType in (3, 4, 8):
                assert n.length == len(n)
                out.append([n.length, repr(n), n.isSameNode(n), n.isSameNode(w.nodes[0])])
            else:
                out.append(None)
        return out
    return [D.shows(w), q, u, l], go


KINDS = {"getdom": (getdom, 2), "defprop": (defprop, 1), "parse": (parse, 1), "make": (make, 1), "raises": (raises, 1), "words": (words, 2), "typeinfo": (typeinfo, 1), "node": (node, 2), "method": (method, 6), "list": (a_list, 1), "feature": (feature, 1), "split": (split, 1), "cmp": (compare, 1), "ro": (ro, 2), "user": (user, 3), "info": (info, 3)}


def gen_case(rng):
    k = rng.choices(list(KINDS), [v[1] for v in KINDS.values()])[0]
    a, go = KINDS[k][0](rng)
    return {"mod": "textlibs", "fn": "dom.obj", "op": k, "a": a, "_py": {"ok": go()}}


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
