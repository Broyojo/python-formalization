"""Differential test of Lib/xml/dom/expatbuilder.py: real documents, built by the real builder, against the model fed with the calls that expat makes.

    python3 difftest/textlibs_expatbuilder.py --cases 20000 --seed 1

The calls are recorded with a parser of its own that has all handlers set. The model gets them, the options and the table of the filter, and the internal subset as the extractor of the module gives it. Compared are the outcome with
the arguments of an exception, the whole tree with attributes, documents, parents and siblings, the doctype with its declarations, and the ElementInfos. One case in five asks an ElementInfo, _parse_ns_name or FragmentBuilder._getDeclarations directly."""

import collections

import common
from xml.dom import expatbuilder, minidom, xmlbuilder
from xml.parsers import expat

SEEN = collections.Counter()
NAMES = ["a", "b", "x", "y", "p:a", "q:x"]


class Filter(xmlbuilder.DOMBuilderFilter):
    def __init__(self, show, start, acc):
        self.whatToShow, self.s, self.a = show, dict(start), dict(acc)

    @staticmethod
    def act(table, node):
        v = table.get(node.nodeName, 1)
        if v == 9:
            raise KeyError("boom")
        return v

    def startContainer(self, node):
        return self.act(self.s, node)

    def acceptNode(self, node):
        return self.act(self.a, node)


def text(rng):
    return rng.choice([" ", "\n ", "t", "u v", "&lt;", "&#233;", "&e;", "\t", "]", "zz "])


def content(rng, depth, ents):
    out = []
    for _ in range(rng.choice([0, 1, 2, 3, 4, 5]) if depth else rng.choice([0, 0, 1, 2])):
        k = rng.random()
        if k < .35 and depth:
            out.append(element(rng, depth - 1, ents))
        elif k < .6:
            t = text(rng)
            out.append("w" if t == "&e;" and not ents else t)
        elif k < .75:
            out.append("<![CDATA[" + rng.choice(["", "c", " ", "<d>", "\n"]) + "]]>")
        elif k < .9:
            out.append("<!--" + rng.choice(["", "k", " l "]) + "-->")
        else:
            out.append("<?" + rng.choice(["t", "s d", "b  z "]) + "?>")
    return "".join(out)


def element(rng, depth, ents, root=False):
    n = rng.choice(NAMES)
    decl = {}
    if root:
        decl = {"xmlns:p": "u", "xmlns:q": rng.choice(["u", "v"])}
    if rng.random() < .15:
        decl[rng.choice(["xmlns", "xmlns:p", "xmlns:r"])] = rng.choice(["u", "w"])
    used, attrs = set(), []
    for _ in range(rng.choice([0, 0, 0, 1, 2, 3])):
        a = rng.choice(["i", "j", "p:i", "xml:lang", "q:k", "id"])
        if a not in used:  # p:i and i share a key of _attrsNS when namespaces are off
            used.add(a)
            attrs.append((a, rng.choice(["", "1", "a b", "&lt;", "\u00e9"])))
    attrs += decl.items()
    rng.shuffle(attrs)
    return "<%s%s>%s</%s>" % (n, "".join(' %s="%s"' % p for p in attrs), content(rng, depth, ents), n)


def misc(rng):
    return "".join(rng.choice(["\n", "<!--m-->", "<?t m?>", "<!---->"]) for _ in range(rng.choice([0, 0, 1, 2, 3])))


def document(rng):
    s = rng.choice(["", '<?xml version="1.0"?>', '<?xml version="1.0" encoding="utf-8" standalone="yes"?>', '<?xml version="1.0" standalone="no"?>', '<?xml version="1.1"?>'][:4]) + ("" if rng.random() < .5 else misc(rng))
    ents = False
    if rng.random() < .55:
        s += "<!DOCTYPE " + rng.choice(["a", "p:a", "r"]) + rng.choice(["", "", ' SYSTEM "s"', ' PUBLIC "pp" "s"'])
        if rng.random() < .8:
            s += " ["
            for _ in range(rng.randrange(5)):
                s += rng.choice(["<!ELEMENT %s ANY>", "<!ELEMENT %s (a|b)*>", "<!ELEMENT %s (x,y?)>", "<!ELEMENT %s EMPTY>", "<!ELEMENT %s (#PCDATA)>", "<!ELEMENT %s (#PCDATA|a)*>", '<!ATTLIST %s i CDATA "d" id ID #REQUIRED>', "<!ATTLIST %s j (o|n) #IMPLIED k NMTOKEN #FIXED 'z'>"]) % rng.choice(NAMES)
                if rng.random() < .5:
                    s += rng.choice(['<!NOTATION n SYSTEM "ns">', '<!NOTATION m PUBLIC "np">', '<!ENTITY f SYSTEM "fs">', '<!ENTITY g PUBLIC "gp" "gs" NDATA n>', '<!ENTITY %% h "hv">' % (), "<!--in-->", "<?t in?>", '<!ENTITY k "">'])
            if rng.random() < .5:
                s += '<!ENTITY e "v">'
                ents = True
            s += "]"
        s += ">" + misc(rng)
    return s + element(rng, rng.choice([1, 2, 3, 3]), ents, True) + misc(rng)


def record(src, ns):
    p = expat.ParserCreate(namespace_separator=" ") if ns else expat.ParserCreate()
    if ns:
        p.namespace_prefixes = True
    p.buffer_text = p.ordered_attributes = p.specified_attributes = True
    evs = []

    def on(handler, f):
        setattr(p, handler, lambda *a: evs.append(f(*a)))
    on("XmlDeclHandler", lambda v, e, s: ["xml", v, e, s])
    on("StartDoctypeDeclHandler", lambda n, y, q, i: ["dt", n, y, q, bool(i)])
    on("EndDoctypeDeclHandler", lambda: ["enddt"])
    on("EntityDeclHandler", lambda n, k, v, b, y, q, t: ["ent", n, bool(k), v, y, q, t])
    on("NotationDeclHandler", lambda n, b, y, q: ["nota", n, y, q])
    on("ElementDeclHandler", lambda n, m: ["el", n, m[0]])
    on("AttlistDeclHandler", lambda e, n, t, d, r: ["att", e, n, t, d, bool(r)])
    on("StartNamespaceDeclHandler", lambda q, u: ["ns", q, u])
    on("StartElementHandler", lambda n, a: ["start", n, [[a[i], a[i + 1]] for i in range(0, len(a), 2)]])
    on("EndElementHandler", lambda n: ["stop", n])
    on("CharacterDataHandler", lambda d: ["text", d])
    on("StartCdataSectionHandler", lambda: ["cdon"])
    on("EndCdataSectionHandler", lambda: ["cdoff"])
    on("CommentHandler", lambda d: ["com", d])
    on("ProcessingInstructionHandler", lambda t, d: ["pi", t, d])
    p.ExternalEntityRefHandler = lambda *a: 1
    p.Parse(src, True)
    return evs


def place(l, x):
    if x is None:
        return None
    return next((i for i, y in enumerate(l) if y is x), "elsewhere")


def dump(n, doc, sibs, up):
    ats, ns = [], []
    if n.nodeType == 1 and n._attrs:
        ats = [[k, a.name, a.value, a.namespaceURI, a.prefix, a.localName, a.ownerElement is n and a.ownerDocument is doc, [c.data for c in a.childNodes]] for k, a in n._attrs.items()]
        ns = [[k[0], k[1], a.name] for k, a in n._attrsNS.items()]
    dt = n.nodeType == 10
    data = n.data if n.nodeType in (3, 4, 7, 8) else ""
    return [n.nodeType, n.nodeName, data, n.namespaceURI if n.nodeType == 1 else None, n.prefix if n.nodeType == 1 else None, n.localName, n.publicId if dt else None, n.systemId if dt else None, n.internalSubset if dt else None,
            ats, ns, n.ownerDocument is doc or n is doc, n.parentNode is up, place(sibs, n.previousSibling), place(sibs, n.nextSibling), [dump(c, doc, n.childNodes, n) for c in n.childNodes]]


def run_python(case):
    return case["_py"]


def real(src, opts, flt):
    o = xmlbuilder.Options()
    o.namespaces, o.namespace_declarations, o.entities, o.whitespace_in_element_content, o.cdata_sections, o.comments = opts
    o.filter = Filter(*flt) if flt else None
    b = expatbuilder.makeBuilder(o)
    try:
        d, r, info = None, "ok", None
        keep = b.reset

        def reset():  # what the builder has when it lets go of the document
            nonlocal info
            info = b._elem_info
            keep()
        b.reset = reset
        d = b.parseString(src)
    except Exception as e:
        d, r, info = b.document, ["exc", type(e).__name__, [list(a) if type(a) is tuple else str(a) for a in e.args]], b._elem_info
    SEEN[r if r == "ok" else r[1]] += 1
    dt = d.doctype
    t = None
    if dt is not None:
        t = [any(c is dt for c in d.childNodes), [[e.nodeName, e.publicId, e.systemId, e.notationName, e.firstChild.data if e.childNodes else None] for e in dt.entities._seq],
             [[e.nodeName, e.publicId, e.systemId, None, None] for e in dt.notations._seq]]
    infos = [[k, i._model[0] if i._model else None, [[a[1], a[6], a[4], bool(a[7])] for a in i._attr_info]] for k, i in info.items()]
    return {"ok": [r, dump(d, d, [], None), t, infos, d.version, d.encoding, d.standalone]}


def outcome(f, *a):
    try:
        return f(*a)
    except Exception as e:
        SEEN["direct " + type(e).__name__] += 1
        return ["exc", type(e).__name__, [str(x) for x in e.args]]


def small(rng):
    """The ElementInfo as the parser fills it from a DTD; names of 1 to 5 parts; declarations in a real DocumentType"""
    k = rng.randrange(3)
    if k == 0:
        types = ["CDATA", "ENTITY", "ENTITIES", "ID", "IDREF", "IDREFS", "NMTOKEN", "NMTOKENS", "(a|b)", "(z)", "NOTATION (n)", "NOTATION (n|m)"]
        names = ["x", "y", "p:x", "id"]
        dtd = "".join("<!ATTLIST a %s %s %s>" % (rng.choice(names), rng.choice(types), rng.choice(["#IMPLIED", "#REQUIRED"])) for _ in range(rng.randrange(6)))
        model = rng.choice(["", "EMPTY", "ANY", "(#PCDATA)", "(#PCDATA|b)*", "(b)", "(b,c)", "(b|c)+"])
        if model:
            dtd = rng.choice([dtd + "<!ELEMENT a %s>" % model, "<!ELEMENT a %s>" % model + dtd])
        b = expatbuilder.ExpatBuilder()
        keep, got = b.reset, []
        b.reset = lambda: (got.append(b._elem_info), keep())
        try:
            b.parseString("<!DOCTYPE a [%s]><a/>" % dtd)
        except expat.ExpatError:
            return None
        i = got[-1].get("a") or expatbuilder.ElementInfo("a")
        attrs, model = [[a[1], a[6], a[4], bool(a[7])] for a in i._attr_info], i._model[0] if i._model else None
        j = expatbuilder.ElementInfo("other")
        j.__setstate__(i.__getstate__())
        n, u = rng.choice(names + ["none"]), rng.choice([None, "u"])
        t = lambda r: r if type(r) is list else r.name if r.namespace is None else "namespace"
        py = [j.tagName, j._model[0] if j._model else None, len(j._attr_info), t(outcome(j.getAttributeType, n)), j.getAttributeTypeNS(u, n).name, j.isElementContent(), j.isEmpty(), j.isId(n), j.isIdNS(u, n, u, n)]
        return {"mod": "textlibs", "fn": "xb.info", "tag": "a", "attrs": attrs, "model": model, "name": n, "uri": u, "_py": {"ok": py}}
    if k == 1:
        name = " ".join(rng.choice(["", "u", "http://x/", "n", "p", "\u00e9", "'", "a:b"]) for _ in range(rng.randrange(2, 6)))
        b = expatbuilder.ExpatBuilderNS()
        b.getParser()
        r = outcome(expatbuilder._parse_ns_name, b, name)
        return {"mod": "textlibs", "fn": "xb.nsname", "name": name, "_py": {"ok": list(r)}}
    c = rng.choice(["document", "none"] + ["dt"] * 6)
    doc = minidom.Document()
    e = doc.appendChild(doc.createElement("e"))
    ents, nots = [], []
    if c == "dt":
        dt = minidom.getDOMImplementation().createDocumentType("e", None, None)
        doc.insertBefore(dt, e)
        doc.doctype = dt
        dt.entities._seq, dt.notations._seq = [], []
        o = lambda *l: rng.choice([None, "", "s", "x y"] + list(l))
        for _ in range(rng.randrange(4)):
            d = [rng.choice(["a", "b"]) + str(len(ents)), o(), o(), o("n"), rng.choice(["v", "", "&", None])]
            ents.append(d)
            x = doc._create_entity(d[0], d[1], d[2], d[3])
            if d[4] is not None:
                x.childNodes.append(doc.createTextNode(d[4]))
            dt.entities._seq.append(x)
        for _ in range(rng.randrange(4)):
            d = ["n%d" % len(nots), o(), o(), None, None]
            nots.append(d)
            dt.notations._seq.append(doc._create_notation(*d[:3]))
    b = expatbuilder.FragmentBuilder(doc if c == "document" else e)
    return {"mod": "textlibs", "fn": "xb.decls", "ctx": c, "ents": ents, "nots": nots, "_py": {"ok": outcome(b._getDeclarations)}}


def gen_case(rng):
    if rng.random() < .2:
        return small(rng)
    src = document(rng).encode()
    opts = [rng.random() < .5, rng.random() < .8, rng.random() < .8, rng.random() < .5, rng.random() < .8, rng.random() < .8]
    flt = None
    if rng.random() < .6:
        table = lambda l: [[n, rng.choice([1, 2, 2, 3, 3, 3] * 4 + [4, 5, 9])] for n in dict.fromkeys(l) if rng.random() < .3]
        flt = [rng.choice([0xFFFFFFFF] * 5 + [1, 0x80, 0xFFFFFF7E]), table(NAMES), table(NAMES + ["#comment", "t", "s", "b", "e", "f", "g", "n", "m", "r"])]
    try:
        evs = record(src, opts[0])
    except expat.ExpatError as e:
        SEEN[str(e)[:20]] += 1
        return None
    x = expatbuilder.InternalSubsetExtractor()
    x.parseString(src)
    return {"mod": "textlibs", "fn": "xb.parse", "opts": opts + [flt], "evs": evs, "sub": x.getSubset(), "_py": real(src, opts, flt), "_src": src.decode()}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print("outcomes:", sorted(SEEN.items()))
