"""Differential test: xml.dom.minidom, one call on a random heap with user data, entities, notations and the IDs of a DTD.

The heap is made by textlibs_dom.build; then DocumentTypes get entities and notations, nodes get user
data with handlers (some raise), and documents get infos as a DTD with ATTLIST declarations gives
them. Compared are the result or the exception with its arguments, every attribute of every node
that changed or was made, the calls of the handlers in order, and the entities and notations.
The bodies are in lean/PyLean/TextLibs/Dom/Mend*.lean, Attr.lean and Write.lean.

Usage: python3 difftest/textlibs_dom_mend.py --cases 20000 --seed 1
"""

import io
import xml.dom.expatbuilder as X
import xml.dom.minidom as M

import common
import textlibs_dom as D


class Handler:
    def __init__(self, n, w, log):
        self.n, self.w, self.log = n, w, log

    def handle(self, op, key, data, src, dst):
        self.log.append([self.n, op, key, data, self.w.of(src), self.w.of(dst)])
        if self.n >= 10 and (self.n + op + len(key) + data) % 4 == 0:
            raise ValueError("%d %d" % (self.n, op))


def show(w, n):
    r = D.show(w, n)
    if n.nodeType in (6, 12):
        r[21], r[22] = n.publicId, n.systemId
    if n.nodeType == 6:
        r[4], r[23], r[24], r[25] = n.notationName, n.actualEncoding, n.encoding, n.version
    return r


def shows(w):
    return [show(w, n) for n in w.nodes]


TX = [None, "", "x", "pub"]


def decorate(w, rng, log):
    docs = [n for n in w.nodes if n.nodeType == 9]
    if rng.random() < 0.5:
        t = M.DOMImplementation().createDocumentType(rng.choice([None, "", "a", "p:b", "x:y:z"]), rng.choice(TX), rng.choice(TX))
        t.ownerDocument = rng.choice([None, None, *docs])
    for t in [n for n in w.nodes if n.nodeType == 10]:
        if rng.random() < 0.2:
            continue
        t.entities._seq, t.notations._seq = [], []
        for _ in range(rng.choice([0, 1, 2])):
            e = M.Entity(rng.choice(["e", "f"]), *(rng.choice(TX) for _ in range(3)))
            e.actualEncoding, e.encoding, e.version = (rng.choice(TX) for _ in range(3))
            t.entities._seq.append(e)
        for _ in range(rng.choice([0, 1, 2])):
            t.notations._seq.append(M.Notation(rng.choice(["m", "n"]), rng.choice(TX), rng.choice(TX)))
    p, first = rng.choice([0, 0.3, 0.8]), rng.choice([1, 1, 9])
    for n in w.nodes:
        if rng.random() < p:
            n._user_data = {k: (rng.randrange(5), rng.choice([None, Handler(rng.randrange(first, 13), w, log)])) for k in rng.sample(["k", "", "ab"], rng.randrange(4))}
    for d in docs:
        if rng.random() < 0.6:
            for e in w.nodes:
                if e.nodeType == 1 and e.ownerDocument is d and rng.random() < 0.6:
                    info = X.ElementInfo(e.tagName)
                    for a in rng.sample([*(e._attrs or {}), "a", "b", "id"], rng.randrange(1, 4)):
                        info._attr_info.append([None, a, None, None, rng.choice(["ID", "ID", "CDATA"]), None])
                    d._elem_info[(e.namespaceURI, e.localName) if e.namespaceURI else e.tagName] = info


def pick(w, rng):
    """The name of an operation, its arguments, and the call"""
    has = {n.nodeType for n in w.nodes}
    name = rng.choice(["putAttr", "setNamedItemNS", "setAttributeNS", "setAttributeNS", "removeAttribute", "removeAttributeNS", "createTextNode", "createCDATASection",
                       "writexml", "writexml", "cloneType", "clone", "clone", "clone", "getElementById", "getElementById", "getElementById"])
    if name in ("putAttr", "setNamedItemNS", "setAttributeNS", "removeAttribute", "removeAttributeNS") and not {1, 2} <= has or name == "cloneType" and 10 not in has:
        return None
    d = D.some(w, rng, 9)
    if name == "putAttr":
        e = D.some(w, rng, 1)
        a = D.attr_of(w, rng, e)
        return name, [w.of(e), w.of(a)], lambda: M._set_attribute_node(e, a)
    if name == "setNamedItemNS":
        e = D.some(w, rng, 1)
        a = D.attr_of(w, rng, e) if rng.random() < 0.9 else D.some(w, rng)
        return name, [w.of(e), w.of(a)], lambda: e.attributes.setNamedItemNS(a)
    if name == "setAttributeNS":
        e = D.some(w, rng, 1)
        u, n, v = rng.choice(D.URIS), rng.choice(D.NAMES), rng.choice(D.TEXTS)
        if e._attrsNS and rng.random() < 0.85:
            u, l = rng.choice(list(e._attrsNS))
            n = rng.choice(["", "p:", "q:", "xmlns:"]) + (l or "")
        return name, [w.of(e), u, n, v], lambda: e.setAttributeNS(u, n, v)
    if name == "removeAttribute":
        e = D.some(w, rng, 1)
        n = D.name_of(w, rng, e)
        return name, [w.of(e), n], lambda: e.removeAttribute(n)
    if name == "removeAttributeNS":
        e = D.some(w, rng, 1)
        u, l = D.key_of(w, rng, e)
        return name, [w.of(e), u, l], lambda: e.removeAttributeNS(u, l)
    if name in ("createTextNode", "createCDATASection"):
        t = rng.choice([*D.TEXTS, None, b"x", 5, 0, [], ["a"], ("a",), 1.5])
        return name, [w.of(d), t if isinstance(t, str) else None], lambda: getattr(d, name)(t)
    if name == "writexml":
        a = [*(rng.choice(D.WS) for _ in range(3)), rng.choice([None, "", "utf-8", "a\"b", "nope"]), rng.choice([None, True, False])]

        def go():
            f = io.StringIO(newline="")
            try:
                d.writexml(f, *a)
            except Exception as e:
                def again():
                    raise e
                return [f.getvalue(), D.outcome(w, again)]
            return [f.getvalue(), None]
        return name, [w.of(d), *a], go
    if name == "cloneType":
        t, deep = D.some(w, rng, 10), rng.random() < 0.7
        return name, [w.of(t), deep], lambda: t.cloneNode(deep)
    if name == "clone":
        n = D.some(w, rng, *rng.choice([[1], [1], [2], [3, 4, 7, 8], [10], [11], [6, 12, 9]]))
        deep = rng.random() < 0.75
        return name, [w.of(n), deep, w.of(d)], lambda: M._clone_node(n, deep, d)
    if d.documentElement is None and rng.random() < 0.8:
        d = rng.choice([x for x in w.nodes if x.nodeType == 9 and x.documentElement] or [d])
    v = rng.choice([*D.TEXTS, *(a._value for a in w.nodes if a.nodeType == 2 and a.name)])
    return "getElementById", [w.of(d), v, bool(d._elem_info)], lambda: d.getElementById(v)


def step(rng):
    w = D.build(rng)
    log = []
    try:
        decorate(w, rng, log)
        got = pick(w, rng)
        if got is None:
            return None
        name, args, go = got
        before = shows(w)
        num = {id(n): i for i, n in enumerate(w.nodes)}
        types = [n for n in w.nodes if n.nodeType == 10]
        seqs = lambda f: [[num[id(t)], [w.of(x) for x in getattr(t, f)._seq]] for t in types]
        infos = [[i, [a[1] for a in f._attr_info if f.isId(a[1])]] for i, n in enumerate(w.nodes) if n.nodeType == 1 and n.ownerDocument for f in [n.ownerDocument._get_elem_info(n)] if f]
        if name == "setAttributeNS" and (a := w.nodes[args[0]].getAttributeNodeNS(args[1], M._nssplit(args[2])[1])):
            # the document of the attribute is asked, which can be another one
            f = a.ownerDocument and a.ownerDocument._get_elem_info(w.nodes[args[0]])
            infos = [[args[0], [x[1] for x in f._attr_info if f.isId(x[1])]]] if f else []
        ud = [[i, [[k, v[0], v[1] and v[1].n] for k, v in n._user_data.items()]] for i, n in enumerate(w.nodes) if hasattr(n, "_user_data")]
        c = {"mod": "textlibs", "fn": "dommend.step." + name, "heap": before, "ents": seqs("entities"), "nots": seqs("notations"), "ud": ud, "infos": infos, "op": [name, args]}
        if name == "getElementById":
            # elements of another document in this tree have the infos of the one that searches
            d = w.nodes[args[0]]
            c["infos"] = [[i, [a[1] for a in f._attr_info if f.isId(a[1])]] for i, n in enumerate(w.nodes) if n.nodeType == 1 for f in [d._get_elem_info(n)] if f]
        r = D.outcome(w, go)
        after = shows(w)
        c["_py"] = {"ok": [r, [[i, x] for i, x in enumerate(after) if i >= len(before) or before[i] != x], log,
                           [[i, [w.of(x) for x in n.entities._seq], [w.of(x) for x in n.notations._seq]] for i, n in enumerate(w.nodes) if n.nodeType == 10]]}
        return c
    finally:
        D.CUR = None


class Info(M.TypeInfo):
    pass


NAMES = [None, "", "a", "p:a", "x:y:z", ":a", "a:", "a'b", "\u00e9\n", "id"]


def exc(go):
    try:
        return go()
    except Exception as e:
        return ["exc", type(e).__name__, list(e.args)]


def easy(rng):
    op = rng.choice(["handler", "repr", "doctype", "supported"])
    c = {"mod": "textlibs", "fn": "dommend.easy." + op, "op": op}
    if op == "handler":
        n, log = M.Element("a"), []

        class H:
            def __init__(self, k):
                self.k = k

            def handle(self, code, key, data, src, dst):
                log.append([self.k, code, key, data, src, dst])
                if self.k % 4 == 1:
                    raise ValueError("%d %d" % (self.k, code))
                if self.k % 4 == 2:
                    if hasattr(n, "_user_data"):
                        del n._user_data
                if self.k % 4 == 3:
                    n.setUserData(key + "x", data + 1, None)
        ud = None if rng.random() < 0.1 else [[k, rng.randrange(5), rng.choice([None, 4, 4, rng.randrange(4, 12), rng.randrange(4, 12)])] for k in rng.sample(["", "k", "kx", "a", "ax", "axx"], rng.randrange(6))]
        if ud is not None:
            n._user_data = {k: (d, h and H(h)) for k, d, h in ud}
        c.update(ud=ud, code=rng.randrange(1, 5), src=rng.randrange(9), dst=rng.randrange(9))
        r = exc(lambda: n._call_user_data_handler(c["code"], c["src"], c["dst"]))
        c["_py"] = {"ok": [r, None if not hasattr(n, "_user_data") else [[k, d, h and h.k] for k, (d, h) in n._user_data.items()], log]}
    elif op == "repr":
        cls, ns, name = rng.choice([M.TypeInfo, Info]), rng.choice([*NAMES, "u"]), rng.choice(NAMES)
        c.update(cls=cls.__name__, ns=ns, name=name, quote=[[t, repr(t)] for t in (ns, name) if t is not None])
        c["_py"] = {"ok": repr(cls(ns, name))}
    elif op == "doctype":
        ids = [None, "", object(), "p", 0]
        q, p, s = rng.choice(NAMES), rng.randrange(5), rng.randrange(5)
        num = lambda v: None if v is None else next(i for i, x in enumerate(ids) if x is v)
        d = M.DOMImplementation().createDocumentType(q, ids[p], ids[s])
        c.update(name=q, pub=p or None, sys=s or None)
        c["_py"] = {"ok": [d.name, d.nodeName, num(d.publicId), num(d.systemId), d.internalSubset, list(d.entities._seq), list(d.notations._seq), d.ownerDocument, d.parentNode, d.previousSibling, d.nextSibling]}
    else:
        d = M.Document()
        f, v = rng.choice(["core", "Core", "XML", "xml", "ls-load", "LS-Load", "ls", "", "events"]), rng.choice([None, "", "1.0", "2.0", "3.0", "1", "x"])
        impl = rng.choice([None, None, None, True, False, "bad"])
        if impl is not None:
            class I:
                def hasFeature(self, feature, version):
                    assert (feature, version) == (f, v)
                    if isinstance(impl, str):
                        raise ValueError(impl)
                    return impl
            d.implementation = I()
        c.update(feature=f, version=v, impl=impl, lower=[[f, f.lower()]])
        c["_py"] = {"ok": exc(lambda: d.isSupported(f, v))}
    return c


if __name__ == "__main__":
    common.main(lambda rng: step(rng) if rng.random() < 0.85 else easy(rng), lambda c: c["_py"])
