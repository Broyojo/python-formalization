"""Differential test: xml.dom.minidom, operations one after another on random trees.

A case is a heap of nodes that the functions of CPython have built, and a sequence of operations with
random arguments. After each operation the result, or the exception with its class and all its
arguments, and every attribute of every node that changed are compared with those of the mirrored
bodies of lean/PyLean/TextLibs/Dom/. An address in a repr is written @n for node n. A sequence ends
when a node has become its own ancestor, as the recursive methods do not come back from there.

Usage: python3 difftest/textlibs_dom.py --cases 20000 --seed 1 [--only appendChild,...]
"""

import re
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
    return [t, n.nodeName, data, n.namespaceURI, n.prefix, slot(n, "_localName"), w.of(n.parentNode), w.of(n.previousSibling), w.of(n.nextSibling), w.of(n.ownerDocument),
            [w.of(k) for k in n.childNodes],
            None if not el or n._attrs is None else [[k, w.of(v)] for k, v in n._attrs.items()],
            None if not el or n._attrsNS is None else [[k[0], k[1], w.of(v)] for k, v in n._attrsNS.items()],
            n._magic_id_nodes if el else 0, w.of(n.ownerElement) if at else None, n._is_id if at else False, n.specified if at else False,
            [[k, w.of(v)] for k, v in n._id_cache.items()] if doc else [], None if not doc or n._id_search_stack is None else [w.of(x) for x in n._id_search_stack],
            n._magic_id_count if doc else 0, w.of(n.doctype) if doc else None]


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


def outcome(w, go):
    try:
        return ["ok", plain(w, go())]
    except Exception as e:
        return ["exc", type(e).__name__, [addresses(w, a) if isinstance(a, str) else list(a) for a in e.args]]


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
            t = I.createDocumentType(rng.choice(["a", "p:b"]), None, None)
            if rng.random() < 0.7:
                d.appendChild(t)
                d.doctype = t
                t.ownerDocument = d
        docs.append(d)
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


ONLY = None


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
            args, go = OPS[name][0](w, rng)
            c["ops"].append([name, *args])
            r = outcome(w, go)
            after = shows(w)
            py.append([r, [[i, x] for i, x in enumerate(after) if i >= len(before) or before[i] != x]])
            before = after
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
        atexit.register(lambda: print(*sorted(COUNT.items()), sep="\n"))
    common.main(gen, lambda c: c["_py"])
