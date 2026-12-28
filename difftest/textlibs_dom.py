"""Differential test: xml.dom.minidom, operations one after another on random trees.

A case is a heap of nodes that the functions of CPython have built, and a sequence of operations with
random arguments. After each operation the result, or the exception with its class and all its
arguments, and every attribute of every node that changed are compared with those of the mirrored
bodies of lean/PyLean/TextLibs/Dom/. An address in a repr is written @n for node n. A sequence ends
when a node has become its own ancestor, as the recursive methods do not come back from there.

Usage: python3 difftest/textlibs_dom.py --cases 20000 --seed 1 [--only appendChild,...]
"""

import re
import signal
import sys
import xml.dom.minidom as M

import common

NAMES = ["a", "b", "c", "p:a", "q:a", "p:b", "x:y:z", "xmlns", "xmlns:p", ":a", "a:"]
URIS = [None, None, "u", "v", "", "http://www.w3.org/2000/xmlns/"]
TEXTS = ["", "", "x", "y ", " \n", "<&>\"", "\t", "abcdefghijkl", "a'b", "\u00e9", "]]>", "--", "\r"]


class World:
    """The nodes in the order in which their constructors were called"""

    def __init__(self):
        self.nodes, self.num = [], {}

    def add(self, n):
        if id(n) not in self.num:
            self.num[id(n)] = len(self.nodes)
            self.nodes.append(n)

    def of(self, n):
        return None if n is None else self.num[id(n)]


CUR = None


def watched(cls):
    old = cls.__init__

    def init(self, *a, **k):
        if CUR is not None:
            CUR.add(self)
        old(self, *a, **k)
    cls.__init__ = init


for _c in (M.Element, M.Attr, M.CharacterData, M.Comment, M.ProcessingInstruction, M.Document, M.DocumentFragment, M.DocumentType, M.Entity, M.Notation):
    watched(_c)


def slot(n, name):
    try:
        return [getattr(n, name)]
    except AttributeError:
        return None


def show(w, n):
    t = n.nodeType
    if t == 1:
        assert n.nodeName == n.tagName
    data = n._data if isinstance(n, M.CharacterData) else n.data if t == 7 else getattr(n, "_value", "") if t == 2 else ""
    el, at, doc = t == 1, t == 2, t == 9
    return [t, "" if n.nodeName is None else n.nodeName, data, n.namespaceURI, n.prefix, slot(n, "_localName"), w.of(n.parentNode), w.of(n.previousSibling), w.of(n.nextSibling), w.of(n.ownerDocument),
            [w.of(k) for k in n.childNodes],
            None if not el or n._attrs is None else [[k, w.of(v)] for k, v in n._attrs.items()],
            None if not el or n._attrsNS is None else [[k[0], k[1], w.of(v)] for k, v in n._attrsNS.items()],
            n._magic_id_nodes if el else 0, w.of(n.ownerElement) if at else None, n._is_id if at else False, n.specified if at else False,
            [[k, w.of(v)] for k, v in n._id_cache.items()] if doc else [], None if not doc or n._id_search_stack is None else [w.of(x) for x in n._id_search_stack],
            n._magic_id_count if doc else 0, w.of(n.doctype) if doc else None,
            n.publicId if t == 10 else None, n.systemId if t == 10 else None, n.internalSubset if t == 10 else None,
            n.encoding if doc else None, n.version if doc else None, n.standalone if doc else None, t == 10 and n.name is None]


def shows(w):
    out, i = [], 0
    while i < len(w.nodes):
        out.append(show(w, w.nodes[i]))
        i += 1
    return out


def plain(w, v):
    if isinstance(v, M.Node):
        return w.of(v)
    if isinstance(v, (list, tuple)):
        return [plain(w, x) for x in v]
    return v


def addresses(w, t):
    return re.sub(r"0x[0-9a-f]+", lambda m: "@%s" % w.num.get(int(m[0], 16), "?"), t)


class Hang(BaseException):
    pass


def hang(*_):
    raise Hang


signal.signal(signal.SIGALRM, hang)


def outcome(w, go):
    try:
        signal.alarm(1)
        try:
            return ["ok", plain(w, go())]
        finally:
            signal.alarm(0)
    except Hang:  # an endless loop: the model has no steps left
        return ["exc", "outOfFuel", []]
    except Exception as e:
        return ["exc", type(e).__name__, [addresses(w, a) if isinstance(a, str) else "" if a is None else list(a) for a in e.args]]


def cyclic(w):
    for n in w.nodes:
        seen, stack = set(), [n]
        while stack:
            x = stack.pop()
            for k in x.childNodes:
                if k is n:
                    return True
                if id(k) not in seen:
                    seen.add(id(k))
                    stack.append(k)
    return False


def new_node(rng, d):
    k = rng.choice("eeeeeEEEttttttcrpfa")
    if k == "e":
        return d.createElement(rng.choice(NAMES[:4]))
    if k == "E":
        return d.createElementNS(rng.choice(URIS), rng.choice(NAMES))
    if k == "t":
        return d.createTextNode(rng.choice(TEXTS))
    if k == "c":
        return d.createCDATASection(rng.choice(TEXTS))
    if k == "r":
        return d.createComment(rng.choice(TEXTS))
    if k == "p":
        return d.createProcessingInstruction(rng.choice("st"), rng.choice(TEXTS))
    if k == "f":
        return d.createDocumentFragment()
    return d.createAttributeNS(rng.choice(URIS), rng.choice(NAMES)) if rng.random() < 0.6 else d.createAttribute(rng.choice(NAMES))


def build(rng):
    """Documents, nodes and trees, made with the methods of CPython; some documents have a doctype"""
    global CUR
    w = CUR = World()
    I = M.DOMImplementation()
    docs = []
    for _ in range(rng.choice([1, 1, 2])):
        d = M.Document()
        if rng.random() < 0.3:
            t = I.createDocumentType(rng.choice(["a", "p:b", "a", "p:b", "", None, "a:"]), rng.choice([None, "", "pub"]), rng.choice([None, "sys"]))
            t.internalSubset = rng.choice([None, "", "<!ELEMENT a ANY>"])
            if rng.random() < 0.7:
                d.appendChild(t)
                d.doctype = t
                t.ownerDocument = d
        d.encoding, d.version, d.standalone = rng.choice([(None, None, None), ("utf-8", "1.0", True)])
        docs.append(d)
    if rng.random() < 0.1:
        t = I.createDocumentType("b", None, "sys2")
        M.Node.appendChild(rng.choice(docs), t)
        t.ownerDocument = rng.choice([docs[0], docs[0], None])
    if rng.random() < 0.1:
        M.Notation("n", None, None) if rng.random() < 0.5 else M.Entity("e", None, None, None)
    for _ in range(rng.randrange(3, 13)):
        new_node(rng, rng.choice(docs))
    parents = [n for n in w.nodes if n.nodeType in (1, 1, 9, 11)]
    for n in list(w.nodes):
        if n.nodeType in (2, 9, 11) or n.parentNode is not None or rng.random() < 0.15:
            continue
        for _ in range(3):
            p = rng.choice(parents)
            a = p
            while a is not None and a is not n:
                a = a.parentNode
            if a is None and n.nodeType in p._child_node_types and not (p.nodeType == 9 and n.nodeType == 1 and p.documentElement):
                p.appendChild(n)
                break
    elems = [n for n in w.nodes if n.nodeType == 1]
    for n in list(w.nodes):
        if n.nodeType == 2 and elems and rng.random() < 0.7:
            rng.choice(elems).setAttributeNode(n)
            n.value = rng.choice(TEXTS)
    for e in elems:
        for _ in range(rng.choice([0, 0, 0, 1, 2])):
            e.setAttribute(rng.choice(NAMES), rng.choice(TEXTS))
        if e._attrs and e.ownerDocument and rng.random() < 0.3:
            e.setIdAttribute(rng.choice(list(e._attrs)))
    for d in docs:
        if rng.random() < 0.3 and d.documentElement:
            d.getElementById(rng.choice(TEXTS))
    return w


def some(w, rng, *types):
    l = [n for n in w.nodes if not types or n.nodeType in types]
    return rng.choice(l) if l else rng.choice(w.nodes)


def near(w, rng, p):
    """Often a child of p"""
    if p.childNodes and rng.random() < 0.75:
        return rng.choice(p.childNodes)
    return some(w, rng)


def parent(w, rng):
    return some(w, rng, 1, 1, 9, 11, 2) if rng.random() < 0.93 else some(w, rng)


def fresh(w, rng, p):
    """A node to put into p: often one that p takes, or a fragment"""
    r = rng.random()
    if r < 0.2 and p.childNodes:
        return rng.choice(p.childNodes)
    if r < 0.35:
        return some(w, rng, 11)
    if r < 0.9 and getattr(p, "_child_node_types", None):
        return some(w, rng, *p._child_node_types)
    return some(w, rng)


# An operation gives its arguments as they go to the model, and the call.
OPS = {}


def op(weight=1):
    def reg(f):
        OPS[f.__name__] = (f, weight)
        return f
    return reg


@op(3)
def removeChild(w, rng):
    p = parent(w, rng)
    c = near(w, rng, p)
    return [w.of(p), w.of(c)], lambda: p.removeChild(c)


@op(3)
def appendChild(w, rng):
    p = parent(w, rng)
    c = fresh(w, rng, p)
    return [w.of(p), w.of(c)], lambda: p.appendChild(c)


@op(4)
def insertBefore(w, rng):
    p = parent(w, rng)
    c = fresh(w, rng, p)
    r = None if rng.random() < 0.15 else near(w, rng, p)
    return [w.of(p), w.of(c), w.of(r)], lambda: p.insertBefore(c, r)


@op(4)
def replaceChild(w, rng):
    p = parent(w, rng)
    c, o = fresh(w, rng, p), near(w, rng, p)
    return [w.of(p), w.of(c), w.of(o)], lambda: p.replaceChild(c, o)


def element(w, rng):
    return some(w, rng, 1)


def name_of(w, rng, e):
    if e.nodeType == 1 and e._attrs and rng.random() < 0.6:
        return rng.choice([*e._attrs, *(a.name or "" for a in e._attrs.values())])
    return rng.choice(NAMES)


def key_of(w, rng, e):
    if e.nodeType == 1 and e._attrsNS and rng.random() < 0.7:
        return rng.choice(list(e._attrsNS))
    return rng.choice(URIS), rng.choice(["a", "b", "xmlns", None])


def attr_of(w, rng, e):
    if e.nodeType == 1 and e._attrs and rng.random() < 0.5:
        return rng.choice(list(e._attrs.values()))
    return some(w, rng, 2)


def need(*types):
    """The operation needs a node of these types."""
    def deco(f):
        def g(w, rng):
            return f(w, rng) if any(n.nodeType in types for n in w.nodes) else None
        g.__name__ = f.__name__
        return g
    return deco


def simple(name, types, args, call, weight=1):
    """An operation on a node of these types with arguments that go to both sides as they are"""
    def f(w, rng):
        n = some(w, rng, *types)
        a = args(w, rng, n)
        return [w.of(n), *(w.of(x) if isinstance(x, M.Node) else x for x in a)], lambda: call(n, *a)
    f.__name__ = name
    op(weight)(need(*types)(f))


TX = lambda w, rng, e: rng.choice(TEXTS)
simple("setAttribute", [1], lambda w, r, e: [name_of(w, r, e), r.choice(TEXTS)], lambda e, n, v: e.setAttribute(n, v), 2)
simple("setAttributeNS", [1], lambda w, r, e: [r.choice(URIS), r.choice(NAMES), r.choice(TEXTS)], lambda e, u, n, v: e.setAttributeNS(u, n, v), 3)
for _n in ("getAttribute", "getAttributeNode", "hasAttribute", "removeAttribute", "setIdAttribute"):
    simple(_n, [1], lambda w, r, e: [name_of(w, r, e)], lambda e, n, f=_n: getattr(e, f)(n))
    simple(_n + "NS", [1], lambda w, r, e: [*key_of(w, r, e)], lambda e, u, l, f=_n: getattr(e, f + "NS")(u, l))
simple("hasAttributes", [1], lambda w, r, e: [], lambda e: e.hasAttributes())
simple("localName", [1, 2, 3, 9], lambda w, r, e: [], lambda e: e.localName)
simple("repr", [1, 2, 3, 4, 7, 8, 9, 10, 11], lambda w, r, e: [], lambda e: addresses(CUR, repr(e)))


def attrs_op(name, call, none=0.0, weight=2):
    def f(w, rng):
        e = element(w, rng)
        a = None if rng.random() < none else attr_of(w, rng, e)
        return [w.of(e), w.of(a)], lambda: call(e, a)
    f.__name__ = name
    return op(weight)(need(1)(need(2)(f)))


attrs_op("setAttributeNode", lambda e, a: e.setAttributeNode(a), 0, 3)
attrs_op("removeAttributeNode", lambda e, a: e.removeAttributeNode(a), 0.05)
attrs_op("setIdAttributeNode", lambda e, a: e.setIdAttributeNode(a), 0.05)
attrs_op("setNamedItem", lambda e, a: e.attributes.setNamedItem(a), 0, 2)
attrs_op("mapSetNode", lambda e, a: e.attributes.__setitem__("ignored", a), 0, 1)
simple("attrValue", [2], lambda w, r, a: [r.choice(TEXTS)], lambda a, v: setattr(a, "value", v))
simple("attrName", [2], lambda w, r, a: [r.choice(NAMES)], lambda a, v: setattr(a, r"name", v))


@op(1)
@need(2)
def attrPrefix(w, rng):
    a, p = some(w, rng, 2), rng.choice([None, "p", "q", "xmlns", ""])
    if p is None and a.localName is None:  # the name would be None, which the model does not have
        p = "p"
    return [w.of(a), p], lambda: setattr(a, "prefix", p)


def all_of_map(e, i, k):
    m = e.attributes
    assert len(m) == m.length == m._get_length() and m.get(k) is m.getNamedItem(k) and m.get(k, 5) in (5, m.get(k))
    assert all((x in m) and m.getNamedItemNS(*x) is m._attrsNS[x] for x in m.keysNS())
    return [m.length, m.item(i), m.items(), m.itemsNS(), list(m.keys()), list(m.keysNS()), list(m.values()), k in m, m.get(k)]


simple("mapAll", [1], lambda w, r, e: [r.randrange(-4, 4), name_of(w, r, e)], all_of_map)
simple("mapGet", [1], lambda w, r, e: [name_of(w, r, e)], lambda e, n: e.attributes[n])
simple("mapGetNS", [1], lambda w, r, e: [*key_of(w, r, e)], lambda e, u, l: e.attributes[u, l])
simple("mapSetText", [1], lambda w, r, e: [name_of(w, r, e), r.choice(TEXTS)], lambda e, n, v: e.attributes.__setitem__(n, v))
simple("removeNamedItem", [1], lambda w, r, e: [name_of(w, r, e)], lambda e, n: e.attributes.removeNamedItem(n))
simple("removeNamedItemNS", [1], lambda w, r, e: [*key_of(w, r, e)], lambda e, u, l: e.attributes.removeNamedItemNS(u, l))
simple("mapDel", [1], lambda w, r, e: [name_of(w, r, e)], lambda e, n: e.attributes.__delitem__(n))
simple("mapDelNS", [1], lambda w, r, e: [*key_of(w, r, e)], lambda e, u, l: e.attributes.__delitem__((u, l)))

CD = [3, 4, 8]
off = lambda r, n: r.choice([-1, 0, 0, 1, 2, len(n.data) - 1, len(n.data), len(n.data) + 1])
cnt = lambda r: r.choice([-1, 0, 1, 2, 3, 100])
simple("substringData", CD, lambda w, r, n: [off(r, n), cnt(r)], lambda n, a, b: n.substringData(a, b))
simple("appendData", CD, lambda w, r, n: [r.choice(TEXTS)], lambda n, a: n.appendData(a))
simple("insertData", CD, lambda w, r, n: [off(r, n), r.choice(TEXTS)], lambda n, a, b: n.insertData(a, b))
simple("deleteData", CD, lambda w, r, n: [off(r, n), cnt(r)], lambda n, a, b: n.deleteData(a, b))
simple("replaceData", CD, lambda w, r, n: [off(r, n), cnt(r), r.choice(TEXTS)], lambda n, a, b, c: n.replaceData(a, b, c))
simple("splitText", [3, 4], lambda w, r, n: [off(r, n)], lambda n, a: n.splitText(a), 2)
simple("wholeText", [3, 4], lambda w, r, n: [], lambda n: n.wholeText)
simple("replaceWholeText", [3, 4], lambda w, r, n: [r.choice(TEXTS)], lambda n, c: n.replaceWholeText(c), 2)
simple("normalize", [1, 9, 11, 3, 2], lambda w, r, n: [], lambda n: n.normalize(), 3)
simple("exit", [1, 1, 9, 11, 3, 10], lambda w, r, n: [], lambda n: n.__exit__(KeyError, None, 3))
simple("unlink", [1, 1, 9, 11, 3, 2, 10], lambda w, r, n: [], lambda n: n.unlink())

CREATE = {"Element": (lambda r: [r.choice(NAMES)], lambda d, a: d.createElement(a)), "ElementNS": (lambda r: [r.choice(NAMES), r.choice(URIS)], lambda d, a, u: d.createElementNS(u, a)),
          "Text": (lambda r: [r.choice(TEXTS)], lambda d, a: d.createTextNode(a)), "CDATA": (lambda r: [r.choice(TEXTS)], lambda d, a: d.createCDATASection(a)),
          "Comment": (lambda r: [r.choice(TEXTS)], lambda d, a: d.createComment(a)), "PI": (lambda r: [r.choice("st"), r.choice(TEXTS)], lambda d, a, b: d.createProcessingInstruction(a, b)),
          "Fragment": (lambda r: [], lambda d: d.createDocumentFragment()), "Attr": (lambda r: [r.choice(NAMES)], lambda d, a: d.createAttribute(a)),
          "AttrNS": (lambda r: [r.choice(NAMES), r.choice(URIS)], lambda d, a, u: d.createAttributeNS(u, a))}


@op(2)
@need(9)
def create(w, rng):
    d, k = some(w, rng, 9), rng.choice(list(CREATE))
    a = CREATE[k][0](rng)
    return [w.of(d), k, *a], lambda: CREATE[k][1](d, *a)


@op(4)
def cloneNode(w, rng):
    n, deep = some(w, rng, 1, 1, 9, 9, 11) if rng.random() < 0.7 else some(w, rng), rng.random() < 0.8
    return [w.of(n), deep], lambda: n.cloneNode(deep)


@op(3)
@need(9)
def importNode(w, rng):
    d, n, deep = some(w, rng, 9), some(w, rng), rng.random() < 0.8
    return [w.of(d), w.of(n), deep], lambda: d.importNode(n, deep)


simple("byTag", [1, 9], lambda w, r, n: [r.choice([*NAMES[:4], "*"])], lambda n, a: n.getElementsByTagName(a))
simple("byNS", [1, 9], lambda w, r, n: [r.choice([*URIS, "*"]), r.choice(["a", "b", "*"])], lambda n, u, a: n.getElementsByTagNameNS(u, a))


@op(3)
@need(9)
def renameNode(w, rng):
    n = some(w, rng, 1, 2) if rng.random() < 0.95 else some(w, rng)
    d = n.ownerDocument if n.ownerDocument is not None and rng.random() < 0.9 else some(w, rng, 9)
    u, q = rng.choice(URIS), rng.choice(NAMES)
    return [w.of(d), w.of(n), u, q], lambda: d.renameNode(n, u, q)


simple("getElementById", [9], lambda w, r, d: [r.choice([a._value for a in w.nodes if a.nodeType == 2 and a._is_id] + TEXTS)], lambda d, i: d.getElementById(i), 4)


@op(1)
def createDocument(w, rng):
    u, q = rng.choice(["u", None, "", "http://www.w3.org/XML/1998/namespace"]), rng.choice(["a", "p:a", "xml:a", "", None])
    t = some(w, rng, 10) if rng.random() < 0.4 and any(n.nodeType == 10 for n in w.nodes) else None
    return [u, q, w.of(t)], lambda: M.DOMImplementation().createDocument(u, q, t)


@op(1)
def createDocumentType(w, rng):
    q, p, s = rng.choice(["a", "p:b"]), rng.choice([None, "x"]), rng.choice([None, "y"])
    return [q, p, s], lambda: M.DOMImplementation().createDocumentType(q, p, s)


WS = ["", "", " ", "\t", "\n", "&"]


@op(3)
def writexml(w, rng):
    n = some(w, rng, 1, 9, 10) if rng.random() < 0.7 else some(w, rng)
    a = [rng.choice(WS), rng.choice(WS), rng.choice(WS)]

    def go():
        f = M.io.StringIO(newline="")
        try:
            n.writexml(f, *a)
        except Exception as e:
            def again():
                raise e
            return [f.getvalue(), outcome(w, again)]
        return [f.getvalue(), None]
    return [w.of(n), *a], go


ENC = [None, None, "us-ascii", "nope"]


@op(2)
def toprettyxml(w, rng):
    n = some(w, rng, 1, 9) if rng.random() < 0.8 else some(w, rng)
    a = [rng.choice(WS), rng.choice(WS), rng.choice(ENC), rng.choice([None, None, True, False])]
    return [w.of(n), *a], lambda: text_of(n.toprettyxml(*a))


@op(2)
def toxml(w, rng):
    n = some(w, rng, 1, 9) if rng.random() < 0.8 else some(w, rng)
    a = [rng.choice(ENC), rng.choice([None, None, True, False])]
    return [w.of(n), *a], lambda: text_of(n.toxml(*a))


def text_of(t):
    return t if isinstance(t, str) else t.decode("ascii")


ONLY = None


DOCS = {}


def gen_case(rng):
    global CUR
    w = build(rng)
    before = shows(w)
    names = [n for n in OPS if ONLY is None or n in ONLY]
    c = {"mod": "textlibs", "fn": "dom.seq", "heap": before, "ops": []}
    py = []
    try:
        for i in range(rng.randrange(1, 9)):
            name = rng.choices(names, [OPS[n][1] for n in names])[0]
            made = OPS[name][0](w, rng)
            if made is None:
                continue
            args, go = made
            c["ops"].append([name, *args])
            r = outcome(w, go)
            if name == "cloneNode" and args[1] and w.nodes[args[0]].nodeType == 9:
                k = (r[0] if r[0] == "ok" else r[1], min(2, sum(x.nodeType == 10 for x in w.nodes[args[0]].childNodes)))
                DOCS[k] = DOCS.get(k, 0) + 1
            after = shows(w)
            py.append([r, [[i, x] for i, x in enumerate(after) if i >= len(before) or before[i] != x]])
            before = after
            if r[1] == "outOfFuel":
                if "-v" in FLAGS:
                    print("endless loop", c["ops"], [x[:13] for x in shows(w)], file=sys.stderr)
                break
            if cyclic(w):
                break
    finally:
        CUR = None
    COUNT.update((o[0], r[0][0] if r[0][0] == "ok" else r[0][1]) for o, r in zip(c["ops"], py))
    c["_py"] = {"ok": py}
    return c


import collections  # noqa: E402
COUNT = collections.Counter()


def report(c, py, lean):
    for i, (o, a, b) in enumerate(zip(c["ops"], py["ok"], lean.get("ok", []))):
        if a != b:
            d = [(x, y) for x, y in zip(a[1], b[1]) if x != y]
            return "step %d %s\n   py   %s\n   lean %s\n   nodes %s | only py %s | only lean %s" % (i, o, a[0], b[0], d[:3], [x for x in a[1] if x[0] not in [y[0] for y in b[1]]][:3], [x for x in b[1] if x[0] not in [y[0] for y in a[1]]][:3])
    return str(lean)[:300]


def agree(py, lean):
    if py == lean:
        return True
    if FAILS[0] < 6 and "-v" in FLAGS:
        FAILS[0] += 1
        c = next(c for c in CASES if c["_py"] is py)
        print(report(c, py, lean), file=sys.stderr)
    return False


FAILS, FLAGS, CASES = [0], [], []

if __name__ == "__main__":
    for f in ("-v", "--stats"):
        if f in sys.argv:
            sys.argv.remove(f)
            FLAGS.append(f)
    if "--only" in sys.argv:
        i = sys.argv.index("--only")
        ONLY = sys.argv[i + 1].split(",")
        del sys.argv[i:i + 2]
    common.agree = agree

    def gen(rng):
        CASES.append(gen_case(rng))
        return CASES[-1]
    if "--stats" in FLAGS:
        import atexit
        atexit.register(lambda: print(*sorted(COUNT.items()), DOCS, sep="\n"))
    common.main(gen, lambda c: c["_py"])
