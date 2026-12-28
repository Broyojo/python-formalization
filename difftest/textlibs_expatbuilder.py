"""Differential test of Lib/xml/dom/expatbuilder.py: real documents, built by the real builder, against the model fed with the calls that expat makes.

    python3 difftest/textlibs_expatbuilder.py --cases 20000 --seed 1

One builder parses one to three documents, one after another, up to one that raises. The calls are recorded with parsers of their own: one that has all handlers set, and one with the handlers of InternalSubsetExtractor. The model gets them, the options and the
table of the filter. Compared are, after each parse, the outcome with the arguments of an exception, the whole tree with attributes, documents, parents and siblings, the doctype with its declarations, the ElementInfos, and the builder itself: its new or unfinished
document, whether it has a parser, the current node, the flags; and at the end all the documents again. Some documents are cut off (ExpatError), and some answers of a filter have more than 4300 digits. One case in five asks an ElementInfo, _parse_ns_name or FragmentBuilder._getDeclarations directly.

Other cases: xb.file (parseFile and parse, a text in parts, reads that raise), xb.make (constructors, makeBuilder, getParser), xb.intern, xb.frag (FragmentBuilder, parseFragment, parseFragmentString, with the text that expat is given), xb.extract (InternalSubsetExtractor.parseFile).
"""

import io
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
        SEEN["interrupt"] += v == 4
        return v

    def startContainer(self, node):
        return self.act(self.s, node)

    def acceptNode(self, node):
        return self.act(self.a, node)


HUGE = [10**4300, 10**4300 - 1, -(10**4300), 10**5000]


def num(n):
    """A long int as json and the model take it: json could not write it, for more than 4300 digits."""
    return n if abs(n) < 10**100 else ("-" if n < 0 else "+") + hex(abs(n))[2:]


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
        decl[rng.choice(["xmlns", "xmlns:p", "xmlns:r"])] = rng.choice(["u", "w", "", ""])
    if decl.get("xmlns:p") == "" or decl.get("xmlns:r") == "":  # not well-formed with namespaces
        decl = {"xmlns": ""}
    if rng.random() < .01:
        decl["xmlns"] = "u v"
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
                    s += rng.choice(['<!NOTATION n SYSTEM "ns">', '<!NOTATION m PUBLIC "np">', '<!ENTITY f SYSTEM "fs">', '<!ENTITY g PUBLIC "gp" "gs" NDATA n>', '<!ENTITY %% h "hv">' % (), "<!--in-->", "<?t in?>", "\r\n", "\r", "<!--a\r\r\nb-->", '<!ENTITY k "">'])
            if rng.random() < .5:
                s += '<!ENTITY e "v">'
                ents = True
            s += "]"
        s += ">" + misc(rng)
    return s + element(rng, rng.choice([1, 2, 3, 3]), ents, True) + misc(rng)


def record(src, opts):
    """The calls with all handlers set. pyexpat keeps text back (buffer_text) until the next call of a handler that is set, and drops it when the text is not well-formed.
    So a document that ends with an ExpatError is recorded again without the handlers that the options leave unset: `<b><![CDATA[d]]><` gives the builder no text without cdata_sections."""
    return record_file([(src, True)], opts)[0]


def record_file(parts, opts, source=None):
    """The calls for each part of a text that comes in parts, up to an ExpatError"""
    evs = record_with(parts, opts[0], True, True, True, source)
    bad = [e for l in evs for e in l if e[0] == "bad"]
    if bad:
        SEEN[bad[0][1][:20]] += 1
        evs = record_with(parts, opts[0], opts[1], opts[4], opts[5], source)
    return evs


def record_with(parts, ns, decls, cdata, comments, source=None):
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
    if decls:
        on("StartNamespaceDeclHandler", lambda q, u: ["ns", q, u])
    on("StartElementHandler", lambda n, a: ["start", n, [[a[i], a[i + 1]] for i in range(0, len(a), 2)]])
    on("EndElementHandler", lambda n: ["stop", n])
    on("CharacterDataHandler", lambda d: ["text", d])
    if cdata:
        on("StartCdataSectionHandler", lambda: ["cdon"])
        on("EndCdataSectionHandler", lambda: ["cdoff"])
    if comments:
        on("CommentHandler", lambda d: ["com", d])
    on("ProcessingInstructionHandler", lambda t, d: ["pi", t, d])

    def ref(context, base, system, public):
        if source is not None and system == "http://xml.python.org/entities/fragment-builder/internal":
            n = len(evs)
            try:
                p.ExternalEntityParserCreate(context).Parse(source, True)
            except expat.ExpatError as e:
                evs.append(["bad", str(e)])
                raise
            finally:
                evs[n:] = [["ref", context, base, system, public, evs[n:]]]
        return 1
    p.ExternalEntityRefHandler = ref
    out = [[] for _ in parts]
    for i, (src, last) in enumerate(parts):
        try:
            p.Parse(src, last)
        except expat.ExpatError as e:
            evs.append(["bad", str(e)])
        out[i] += evs
        if evs and evs[-1][0] == "bad":
            break
        evs.clear()
    return out


class Enough(Exception):
    pass


def record_dtd(src):
    return record_dtd_parts([(src, True)])[0]


def record_dtd_parts(parts):
    """The calls for a parser that asks for the DOCTYPE, the text in it, and the first element, for each part of a text"""
    p = expat.ParserCreate()
    evs = []

    def dt(n, y, q, i):
        evs.append(["dt", bool(i)])
        if i:
            p.DefaultHandler = lambda t: evs.append(["dflt", t])
            p.EndDoctypeDeclHandler = lambda: evs.append(["enddt"])

    def start(n, a):
        evs.append(["start"])
        raise Enough
    p.StartDoctypeDeclHandler, p.StartElementHandler = dt, start
    out = [[] for _ in parts]
    for i, (src, last) in enumerate(parts):
        n = len(evs)
        try:
            p.Parse(src, last)
        except Enough:
            break
        except expat.ExpatError as e:
            evs.append(["bad", str(e)])
            break
        finally:
            out[i] = evs[n:]
    return out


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


def document_of(d, info):
    dt = d.doctype
    t = None
    if dt is not None:
        t = [any(c is dt for c in d.childNodes), [[e.nodeName, e.publicId, e.systemId, e.notationName, e.firstChild.data if e.childNodes else None] for e in dt.entities._seq],
             [[e.nodeName, e.publicId, e.systemId, None, None] for e in dt.notations._seq]]
    infos = [[k, i._model[0] if i._model else None, [[a[1], a[6], a[4], bool(a[7])] for a in i._attr_info]] for k, i in info.items()]
    return [dump(d, d, [], None), t, infos, d.version, d.encoding, d.standalone]


def builder_of(b):
    return [b._parser is not None, document_of(b.document, b._elem_info), b.curNode is b.document, b._cdata, [list(x) for x in getattr(b, "_ns_ordered_prefixes", [])], b._finish_end_element is id]


def real(srcs, opts, flt, again):
    o = xmlbuilder.Options()
    o.namespaces, o.namespace_declarations, o.entities, o.whitespace_in_element_content, o.cdata_sections, o.comments = opts
    o.filter = Filter(*flt) if flt else None
    b = expatbuilder.makeBuilder(o)
    if again:
        b.reset()
    out, docs = [builder_of(b)], []
    for src in srcs:
        try:
            d = b.parseString(src)
        except Exception as e:
            SEEN["digits" if "4300" in str(e) else type(e).__name__] += 1
            out.append([["exc", type(e).__name__, [list(a) if type(a) is tuple else str(a) for a in e.args]], None, builder_of(b)])
            break
        SEEN["ok"] += 1
        docs.append(d)
        out.append(["ok", document_of(d, d._elem_info), builder_of(b)])
        SEEN["used"] += len(docs) > 1 and b._finish_end_element is id
    return {"ok": out + [[document_of(d, d._elem_info) for d in docs]]}


class File:
    """What parseFile reads: the parts, one for each call of read, or an exception; or the real BytesIO with all of them"""

    def __init__(self, parts, log):
        self.parts, self.log = list(parts), log

    def read(self, n):
        assert n == 16384
        if not self.parts:
            return b""
        x = self.parts.pop(0)
        if isinstance(x, OSError):
            raise x
        return x

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.log.append("close")


def by_file(rng):
    """parseFile of a builder, and parse of the module with a file or a name, for a text that comes in parts"""
    src = document(rng).encode()
    if rng.random() < .1:
        src = src.replace(b"-->", b"x" * 16384 + b"-->", 1)
    if rng.random() < .05:
        src = src[:rng.randrange(len(src))]
    opts = [rng.random() < .5, rng.random() < .8, rng.random() < .8, rng.random() < .5, rng.random() < .8, rng.random() < .8]
    how = rng.choice(["builder", "builder", "file", "path", "path", "no"])
    if how != "builder":
        opts = [opts[0]] + [True] * 5
    whole = rng.random() < .3
    if whole:
        parts = [src[i:i + 16384] for i in range(0, len(src), 16384)]
    else:
        cuts = sorted({rng.randrange(1, len(src)) for _ in range(rng.choice([0, 1, 1, 2, 3]))} if len(src) > 1 else [])
        parts = [src[i:j] for i, j in zip([0] + cuts, cuts + [len(src)]) if i < j]
    evs = record_file([(x, False) for x in parts] + [(b"", True)], opts)
    reads = [["buf", e] for e in evs[:-1]]
    if not whole and rng.random() < .1:
        k = rng.randrange(len(parts) + 1)
        parts.insert(k, OSError("boom"))
        reads.insert(k, ["exc", "boom"])
        SEEN["read raises"] += 1
    flt = [0xFFFFFFFF, [[rng.choice(NAMES), rng.choice([1, 2, 3, 4])]], [[rng.choice(NAMES + ["#comment", "t"]), rng.choice([1, 2, 3, 4])]]] if how == "builder" and rng.random() < .3 else None
    log = []
    path = rng.choice(["name.xml", "", "a b/\xe9.xml", "None"])
    given = rng.choice([None, True]) if opts[0] else False  # the argument namespaces; None: it is left out
    f = io.BytesIO(src) if whole else File(parts, log)
    b = None

    def fake(name, mode="r"):
        if how == "no":
            raise OSError("no")
        log.append([name, mode])
        g = File(parts, log)
        return g
    try:
        if how == "builder":
            o = xmlbuilder.Options()
            o.namespaces, o.namespace_declarations, o.entities, o.whitespace_in_element_content, o.cdata_sections, o.comments = opts
            o.filter = Filter(*flt) if flt else None
            b = expatbuilder.makeBuilder(o)
            d = b.parseFile(f)
        elif how == "file":
            d = expatbuilder.parse(f, *([] if given is None else [given]))
        else:
            expatbuilder.open = fake
            d = expatbuilder.parse(path, *([] if given is None else [given]))
        out = ["ok", document_of(d, d._elem_info)]
        dt = d.doctype
        SEEN["file: subset " + ("no doctype" if dt is None else "None" if dt.internalSubset is None else "there")] += 1
    except Exception as e:
        SEEN["file " + type(e).__name__] += 1
        out = [["exc", type(e).__name__, [list(a) if type(a) is tuple else str(a) for a in e.args]], None]
    finally:
        expatbuilder.__dict__.pop("open", None)
    out.append(builder_of(b) if b else log)
    return {"mod": "textlibs", "fn": "xb.file", "how": how, "ns": given, "name": path, "opts": opts + [flt], "reads": reads, "xs": record_dtd(src[:16384] if whole else parts[0]) if parts and not isinstance(parts[0], OSError) else [], "fin": evs[-1], "_py": {"ok": out},
            "_src": src.decode(errors="replace")[:300]}


class Spy:
    """expat for the builder: the real parsers, and the texts that they are given and what they say of them is kept"""

    def __init__(self):
        self.texts, self.says = [], []

    def __getattr__(self, n):
        return getattr(expat, n)

    def ParserCreate(self, *a, **k):
        spy, p = self, expat.ParserCreate(*a, **k)

        class Parser:
            def __getattr__(self, n):
                return getattr(p, n)

            def __setattr__(self, n, v):
                setattr(p, n, v)

            def Parse(self, t, last):
                spy.texts.append(t)
                try:
                    return p.Parse(t, last)
                except expat.ExpatError as e:
                    spy.says.append(str(e))
                    raise
        return Parser()


def fragment(rng):
    """FragmentBuilder, parseFragment, parseFragmentString: a context in a document that was parsed, with a text of its own; a builder can be used again"""
    ns = rng.random() < .5
    while True:
        try:
            d = expatbuilder.parseString(document(rng), ns)
            break
        except (AssertionError, ValueError, AttributeError, expat.ExpatError):  # an element declared twice and the like: xb.parse has them
            pass
    t = d.doctype
    if t is not None and rng.random() < .6:
        t.internalSubset = rng.choice([None, ""])
    if t is not None and rng.random() < .3:
        t.publicId, t.systemId = rng.choice([(None, None), ("", "s"), ("p", None), ("p", "s"), (None, "s"), (None, "")])
    k = rng.random()
    els = d.getElementsByTagName("*")
    owned = True
    if k < .12:
        c = d
    elif k < .8:
        c = rng.choice(els)
    elif k < .9:
        c = d.createElement("x")
    elif k < .95:
        c = d.createAttribute("x")
    else:
        c, owned = minidom.Element("x"), False
    chain, x = [], c
    while x is not None and x is not d:
        if rng.random() < .25:
            x._ns_prefix_uri = {rng.choice([None, "", "p", "q", "r"]): rng.choice(["u", "v", "w", None]) for _ in range(rng.choice([0, 1, 2, 3]))}
        chain.append([[q, u] for q, u in x._ns_prefix_uri.items()] if hasattr(x, "_ns_prefix_uri") else None)
        x = x.parentNode
    doctype = None
    if t is not None:
        doctype = [t.publicId, t.systemId, t.internalSubset, [[e.nodeName, e.publicId, e.systemId, e.notationName, e.firstChild.data if e.childNodes else None] for e in t.entities._seq],
                   [[e.nodeName, e.publicId, e.systemId, None, None] for e in t.notations._seq]]
    opts = [rng.random() < .5, rng.random() < .8, rng.random() < .8, rng.random() < .5, rng.random() < .8, rng.random() < .8]
    how = rng.choice(["builder"] * 5 + ["string", "file", "path", "no"])
    flt = None
    if how != "builder":
        opts = [opts[0]] + [True] * 5
    elif rng.random() < .4:
        table = lambda l: [[n, rng.choice([1, 2, 2, 3, 3, 4, 5, 9])] for n in dict.fromkeys(l) if rng.random() < .3]
        flt = [rng.choice([0xFFFFFFFF] * 5 + [1, 0x80]), table(NAMES), table(NAMES + ["#comment", "t", "s", "b"])]
    cls = opts[0] if how == "builder" else rng.choice([None, True]) if opts[0] else False  # the class, or the argument namespaces; None: it is left out
    optns = rng.random() < .5  # options.namespaces, which need not go with the class
    with_options = how == "builder" and rng.random() < .8
    if not with_options:
        opts, flt = [opts[0]] + [True] * 5, None
    path = rng.choice(["name.xml", "", "a b/\xe9.xml", "None"])
    spy, log, runs, out = Spy(), [], [], []
    decl = [d.version, d.encoding]
    before = d.toxml() if c is not d else None

    def frag(f):
        SEEN["fragment"] += 1
        return ["ok", f and [f.nodeType, f.ownerDocument is d, f.parentNode is None, [dump(x, d, f.childNodes, f) for x in f.childNodes]]]

    def failed(e):
        SEEN["fragment " + type(e).__name__] += 1
        return [["exc", type(e).__name__, [list(a) if type(a) is tuple else str(a) for a in e.args]], None]

    class Whole:
        def __init__(self, x):
            self.x = x

        def read(self, *a):
            assert a == ()
            if isinstance(self.x, OSError):
                raise self.x
            return self.x

        def __enter__(self):
            return self

        def __exit__(self, *a):
            log.append("close")

    def fake(name, mode="r"):
        if how == "no":
            raise OSError("no")
        log.append([name, mode])
        return Whole(x)
    b = None
    expatbuilder.expat = spy
    expatbuilder.open = fake
    try:
        if how == "builder":
            o = xmlbuilder.Options()
            o.namespaces, o.namespace_declarations, o.entities, o.whitespace_in_element_content, o.cdata_sections, o.comments = [optns] + opts[1:]
            o.filter = Filter(*flt) if flt else None
            l = [o] if with_options else rng.choice([[], [None]])
            b = (expatbuilder.FragmentBuilderNS if opts[0] else expatbuilder.FragmentBuilder)(c, *l)
            x = b._options
            assert not with_options or x is o
            assert b._filter is None or type(b._filter) is expatbuilder.FilterVisibilityController and b._filter.filter is o.filter
            place = lambda y: None if y is None else 0 if y is d else 2 if y is c else "elsewhere"
            out.append([type(b) is expatbuilder.FragmentBuilderNS, [x.namespaces, x.namespace_declarations, x.entities, x.whitespace_in_element_content, x.cdata_sections, x.comments, x.filter is not None], b._filter is not None, b._finish_start_element is id,
                        place(b.context), place(b.originalDocument), place(b.fragment)])
        for _ in range(rng.choice([1, 1, 2]) if b else 1):
            src = content(rng, 2, t is not None and "e" in [e.nodeName for e in t.entities._seq])
            if opts[0] and rng.random() < .7:  # else most have a prefix that is not declared
                src = src.replace("xmlns:p", "xmlns:P").replace("p:", "").replace("q:", "").replace("xmlns:P", "xmlns:p") if rng.random() < .5 else element(rng, 2, False, True) + src
            if rng.random() < .1:
                src = rng.choice(['<?xml version="1.0" encoding="utf-8"?>', '<?xml encoding="utf-8"?>', "</wrapper>", "<b", "&f;", "&fragment-builder-internal"]) + src
            x = OSError("boom") if rng.random() < .1 and how != "string" else src
            by = "file" if how != "builder" or isinstance(x, OSError) or rng.random() < .3 else ""
            n, m = len(spy.texts), len(spy.says)
            try:
                if b:
                    res = frag(b.parseFile(Whole(x)) if by else b.parseString(x))
                elif how == "string":
                    res = frag(expatbuilder.parseFragmentString(x, c, *([] if cls is None else [cls])))
                else:
                    res = frag(expatbuilder.parseFragment(path if how != "file" else Whole(x), c, *([] if cls is None else [cls])))
            except Exception as e:
                res = failed(e)
            text = spy.texts[n] if len(spy.texts) > n else ""
            calls = record_file([(text, True)], opts, src)[0] if text and not n else []
            runs.append({"text": text, "calls": calls, "done": spy.says[m] if n and len(spy.says) > m else by, "source": None if isinstance(x, OSError) else src})
            res += [b.fragment is None, getattr(b, "_source", None), [d.version, d.encoding], builder_of(b)] if b else [[d.version, d.encoding], log]
            out.append(res)
            assert before is None or n or d.toxml() == before
    finally:
        expatbuilder.expat = expat
        expatbuilder.__dict__.pop("open", None)
    return {"mod": "textlibs", "fn": "xb.frag", "how": how, "cls": cls, "name": path, "opts": [optns] + opts[1:] + [flt] if with_options else None, "doctype": doctype, "chain": chain, "doc": decl, "inDoc": in_doc(c, d), "owned": owned, "runs": runs, "_py": {"ok": out if b else out[0]}}


def in_doc(c, d):
    while c.parentNode is not None:
        c = c.parentNode
    return c is d


HANDLERS = [n for n in dir(expat.ParserCreate()) if n.endswith("Handler")]


def extract(rng):
    """InternalSubsetExtractor.parseFile for a text in parts; the extractor may have a subset from before"""
    src = document(rng).encode()
    if rng.random() < .3:
        src = src[:rng.randrange(len(src))]
    cuts = sorted({rng.randrange(1, len(src)) for _ in range(rng.choice([0, 1, 1, 2, 3]))} if len(src) > 1 else [])
    parts = [src[i:j] for i, j in zip([0] + cuts, cuts + [len(src)]) if i < j]
    evs = record_dtd_parts([(x, False) for x in parts] + [(b"", True)])
    reads = [["buf", e] for e in evs[:-1]]
    if rng.random() < .3:
        k = rng.randrange(len(parts) + 1)
        parts.insert(k, OSError("boom"))
        reads.insert(k, ["exc", "boom"])
    b = expatbuilder.InternalSubsetExtractor()
    before = rng.choice([None, None, "old"])
    if before:
        b.subset = before
    try:
        r = b.parseFile(File(parts, []))
        assert r is None
        out = "ok"
    except (OSError, expat.ExpatError) as e:
        out = ["exc", type(e).__name__, [str(a) for a in e.args]]
    SEEN["extract " + (out if out == "ok" else out[1])] += 1
    return {"mod": "textlibs", "fn": "xb.extract", "reads": reads, "fin": evs[-1], "before": before, "_py": {"ok": [out, b.getSubset()]}}


def make(rng):
    """A constructor or makeBuilder, with options or without, and getParser twice"""
    opts = [rng.random() < .5 for _ in range(6)]
    how = rng.choice(["make", "ns", "plain"])
    flt = [0xFFFFFFFF, [], []] if rng.random() < .4 else None
    o = xmlbuilder.Options()
    o.namespaces, o.namespace_declarations, o.entities, o.whitespace_in_element_content, o.cdata_sections, o.comments = opts
    o.filter = f = Filter(*flt) if flt else None
    given = how == "make" or rng.random() < .7
    l = [o] if given else rng.choice([[], [None]])
    b = {"make": expatbuilder.makeBuilder, "ns": expatbuilder.ExpatBuilderNS, "plain": expatbuilder.ExpatBuilder}[how](*l)
    x = b._options
    assert not given or x is o
    assert b._filter is None or type(b._filter) is expatbuilder.FilterVisibilityController and b._filter.filter is f
    out = [type(b) is expatbuilder.ExpatBuilderNS, [x.namespaces, x.namespace_declarations, x.entities, x.whitespace_in_element_content, x.cdata_sections, x.comments, x.filter is not None], b._filter is not None, b._finish_start_element is id, builder_of(b)]
    p = b.getParser()
    before = dict(b.__dict__)
    hs = [[h, getattr(p, h).__name__] for h in HANDLERS if getattr(p, h) is not None]
    out += [[bool(p.namespace_prefixes), bool(p.buffer_text), bool(p.ordered_attributes), bool(p.specified_attributes), hs], b.getParser() is p and b.__dict__ == before, b._intern_setdefault.__self__ is p.intern]
    return {"mod": "textlibs", "fn": "xb.make", "how": how, "opts": opts + [flt] if given else None, "_py": {"ok": out}}


def interned(rng):
    """_intern of texts that are equal but not the same object"""
    b = expatbuilder.ExpatBuilder()
    b.getParser()
    objs = ["".join(["ab", rng.choice("cde"), rng.choice(["", "\u20ac"])]) for _ in range(rng.randrange(8))]
    number = {id(o): i for i, o in enumerate(objs)}
    got = [number[id(expatbuilder._intern(b, o))] for o in objs]
    return {"mod": "textlibs", "fn": "xb.intern", "texts": [[o, i] for i, o in enumerate(objs)], "_py": {"ok": [got, [[k, number[id(v)]] for k, v in b._parser.intern.items()]]}}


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
    k = rng.random()
    if k < .2:
        return small(rng)
    if k < .45:
        return by_file(rng)
    if k < .5:
        return make(rng) if rng.random() < .7 else interned(rng)
    if k < .65:
        return fragment(rng)
    if k < .7:
        return extract(rng)
    srcs = [document(rng).encode() for _ in range(rng.choice([1, 1, 2, 3]))]
    if rng.random() < .05:
        srcs[-1] = srcs[-1][:rng.randrange(len(srcs[-1]))]
    opts = [rng.random() < .5, rng.random() < .8, rng.random() < .8, rng.random() < .5, rng.random() < .8, rng.random() < .8]
    flt = None
    if rng.random() < .5:
        table = lambda l: [[n, rng.choice([1, 2, 2, 3, 3, 3] * 4 + [4, 4, 5, 9, rng.choice(HUGE)])] for n in dict.fromkeys(l) if rng.random() < .3]
        flt = [rng.choice([0xFFFFFFFF] * 5 + [1, 0x80, 0xFFFFFF7E]), table(NAMES), table(NAMES + ["#comment", "t", "s", "b", "e", "f", "g", "n", "m", "r"])]
    again = rng.random() < .1
    docs = [[record(src, opts), record_dtd(src)] for src in srcs]
    code = flt and [flt[0]] + [[[n, num(v)] for n, v in t] for t in flt[1:]]
    return {"mod": "textlibs", "fn": "xb.parse", "opts": opts + [code], "docs": docs, "reset": again, "_py": real(srcs, opts, flt, again), "_src": [s.decode(errors="replace") for s in srcs]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print("outcomes:", sorted(SEEN.items()))
