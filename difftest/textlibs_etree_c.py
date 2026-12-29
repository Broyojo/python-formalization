"""Differential test of the C element: lean/PyLean/TextLibs/EtC (`etc.*`) vs. `_elementtree` of the running CPython.

A case is a small world and a script of calls. The world has objects (None, str, bytes, int, list, tuple, dict, frozendict, their subclasses, slices, and objects of the class X, whose `__eq__`, `__hash__`, `__repr__`, `__index__`, `__iter__`, `__bool__` and `__deepcopy__`
run a script that can raise and can change an element) and elements, also elements inside of themselves. After the script both sides write down each answer, and the whole world with the identity of each object: which list, dict or element is the same one, the places of the
array (`__sizeof__`), whether there is a dict of attributes, and texts that are still lists.
"""

import ctypes
import re
import sys
import warnings

import xml.etree.ElementPath as EP
import xml.etree.ElementTree as ET
from _elementtree import _set_factories
from common import main

assert ET.Element.__module__ == "xml.etree.ElementTree" and "setstate" in dir(ET.Element) or hasattr(ET.Element, "__setstate__")


class Boom(Exception):
    pass


class Sub(ET.Element):
    __module__ = "__main__"


class SubS(str):
    __module__ = "__main__"

    def __deepcopy__(self, memo):
        return self


class SubL(list):
    __module__ = "__main__"

    def __deepcopy__(self, memo):
        return self


class SubD(dict):
    __module__ = "__main__"

    def __deepcopy__(self, memo):
        return self


class SubF(frozendict):
    __module__ = "__main__"

    def __deepcopy__(self, memo):
        return self


class Case:
    """The objects of one case"""

    def __init__(self, case):
        self.calls = self.warned = 0
        self.strict = case["strict"]
        self.facs, self.events, self.names, self.kind = {}, [], None, None
        self.objs, self.els, self.results, self.stash = [], [], [], []
        for e in case["els"]:
            self.els.append((Sub if e.get("sub") else ET.Element)("x"))
        for d in case["objs"]:
            self.objs.append(self.make(d))
        for x, e in zip(self.els, case["els"]):
            text, tail = self.ref(e["text"]), self.ref(e["tail"])
            x.__setstate__({"tag": self.ref(e["tag"]), "text": text, "tail": tail})
            if not e.get("jt"):
                x.text = text
            if not e.get("jl"):
                x.tail = tail
            if e.get("attrib") is not None:
                x.attrib = self.ref(e["attrib"])
            elif e.get("extra"):
                x.append(x)
                del x[0]
        for x, e in zip(self.els, case["els"]):
            for c in e["kids"]:
                x.append(self.ref(c))

    def ref(self, r):
        if r is None:
            return ABSENT
        if isinstance(r, list):
            return self.results[r[1]]
        if isinstance(r, str):
            return self.factory(r)
        return self.objs[r] if r >= 0 else self.els[(-r - 1) % 1000]

    def factory(self, k):
        """A factory for the TreeBuilder: always the same one for one name"""
        if k not in self.facs:
            def mk(*a, type=ET.Element):
                if k == "endmk":
                    self.tb.end("q")
                if k == "datamk":
                    self.tb.data("z")
                return type(a[0], *[d for d in a[1:] if isinstance(d, dict)])

            def boom(*a):
                raise Boom(55)
            self.facs[k] = mk if k in ("mk", "endmk", "datamk") else (lambda *a: mk(*a, type=Sub)) if k == "sub" else boom if k == "raise" else (lambda *a: a) if k == "tup" else lambda *a: self.ref(int(k[4:]))
        return self.facs[k]

    def queue(self):
        case, kind = self, self.kind

        class Queue:
            def append(self, event):
                if kind == "raise":
                    raise Boom(56)
                if kind == "data":
                    case.tb.data("ev")
                case.events.append(event)
        return self.events if self.kind == "list" else Queue()

    def set_events(self, parser):
        parser._setevents(self.queue(), None if self.names == "-" else self.names.split(","))

    def build(self, op, raw):
        """One call on the TreeBuilder"""
        op, *more = op.split("|")
        if op in PARSER_OPS:
            return self.on_parser(op, *raw)
        if op == "events":
            self.kind, self.names = more
            return self.set_events(ET.XMLParser(target=self.tb))
        if op == "feed":
            return self.feed(raw[0])
        if op == "datab":
            return self.tb.data(bytes(raw))
        if op == "ns":
            p = ET.XMLParser(target=self.tb)
            if self.names:
                self.set_events(p)
            return p.feed(b'<p:a xmlns:p="u"/>')
        if op in ("tb", "init2"):
            f, c, p = map(self.ref, raw[:3])
            kw = dict(comment_factory=c, pi_factory=p, insert_comments=raw[3], insert_pis=raw[4])
            if op == "init2":
                return self.tb.__init__(f, **kw)
            self.tb = ET.TreeBuilder(f, **kw)
            return None
        a = [self.ref(r) for r in raw if r is not None]
        if op == "setfac":
            return _set_factories(*a)
        if op in ("btext", "btail", "bsettext"):
            if isinstance(a[0], ET.Element):
                return setattr(a[0], "text", a[1]) if op == "bsettext" else getattr(a[0], op[1:])
            return None
        return getattr(self.tb, op)(*a)

    def item(self, j):
        if isinstance(j, list):
            return "".join(map(chr, j[1])) if j[0] == "s" else bytes(j[1])
        return self.ref(j)

    def on_parser(self, op, *raw):
        """One call on the parser of the case"""
        d = raw[0] if raw else None
        if op == "pnew":
            class Method(ET.XMLParser):
                def doctype(self, *a):
                    raise Boom(71)

            class Raises(ET.XMLParser):
                @property
                def doctype(self):
                    raise Boom(70)
            c = [ET.XMLParser, Method, Raises][d]
            self.parser = c.__new__(c, 5, x=6)
            return None
        p = self.parser
        if op == "pinit":
            def method(i):
                def f(*a):
                    self.events.append((METHODS[i], *a))
                    if i in d["raise"]:
                        raise Boom(60 + i)
                    return "fin" if i == 8 else None
                return f

            class Target:
                def __getattr__(self, n):
                    if d["badget"] is not None and n == METHODS[d["badget"]]:
                        raise Boom(80 + d["badget"])
                    raise AttributeError(n)
            kw = {}
            if d["methods"] == "tb":
                kw["target"] = self.tb
            elif d["methods"] is not None:
                kw["target"] = Target()
                for i in d["methods"]:
                    setattr(kw["target"], METHODS[i], method(i))
            if d["encoding"]:
                kw["encoding"] = d["encoding"]
            p.__init__(**kw)
            p.entity.update({"".join(map(chr, k)): self.ref(v) for k, v in d["entity"]})
            return None
        with warnings.catch_warnings(record=True) as log:
            warnings.simplefilter("error" if self.strict else "always")
            try:
                if op == "pfeed":
                    return p.feed(self.item(d))
                if op == "pclose":
                    return p.close()
                if op == "pflush":
                    return p.flush()
                if op == "pversion":
                    return p.version
                if op == "pwhole":
                    left = None if d is None else [x if x == "raise" else (self.item(x),) for x in d]

                    class File:
                        def read(self, n):
                            assert type(n) is int and n == 65536
                            if not left:
                                return ""
                            x = left.pop(0)
                            if x == "raise":
                                raise Boom(57)
                            return x[0]
                    return p._parse_whole(None if d is None else File())
                if isinstance(d["queue"], str):
                    self.kind = d["queue"]
                q = self.queue() if isinstance(d["queue"], str) else self.ref(d["queue"])
                e = d["events"]
                return p._setevents(q) if e is None else p._setevents(q, [self.item(x) for x in e] if isinstance(e, list) else self.ref(e))
            finally:
                self.warned += sum(1 if w.filename == __file__ and w.category is RuntimeWarning else 1000 for w in log)

    def feed(self, d):
        """One document for a new parser; the target is the TreeBuilder, or an object that has some of the methods"""
        def method(i):
            def f(*a):
                self.events.append((METHODS[i], *a))
                if i in d["raise"]:
                    raise Boom(60 + i)
            return f

        class Target:
            pass

        class Method(ET.XMLParser):
            def doctype(self, *a):
                raise Boom(71)

        class Raises(ET.XMLParser):
            @property
            def doctype(self):
                raise Boom(70)
        target = self.tb if d["methods"] is None else Target()
        for i in d["methods"] or []:
            setattr(target, METHODS[i], method(i))
        p = [ET.XMLParser, Method, Raises][d["doctype"]](target=target)
        if d["methods"] is None and self.names:
            self.set_events(p)
        p.entity.update({"".join(map(chr, k)): self.ref(v) for k, v in d["entity"]})
        with warnings.catch_warnings(record=True) as log:
            warnings.simplefilter("error" if self.strict else "always")
            try:
                return p.feed(d["text"])
            finally:
                self.warned += sum(1 if w.filename == __file__ and w.category is RuntimeWarning else 1000 for w in log)

    def make(self, d):
        k = d[0]
        if k == "none":
            return None
        if k == "str":
            t = "".join(map(chr, d[1]))
            return SubS(t) if d[2] else t
        if k == "bytes":
            return bytes(d[1])
        if k == "int":
            return int(d[1])
        if k == "list":
            return (SubL if d[2] else list)(map(self.ref, d[1]))
        if k == "tuple":
            return tuple(map(self.ref, d[1]))
        if k == "dict":
            return {"dict": dict, "frozendict": frozendict, "SubD": SubD, "SubF": SubF}[d[1]]((self.ref(a), self.ref(b)) for a, b in d[2])
        if k == "slice":
            return slice(*map(self.ref, d[1:]))
        return make_x(self, d[1])

    def run(self, acts):
        # So that no search and no copy is endless: from the 101st call on, each scripted method raises.
        self.calls += 1
        if self.calls > 100:
            raise Boom(99)
        for a in acts:
            k = a[0]
            if k == "raise":
                raise Boom(a[1])
            e = self.ref(a[1]) if k not in ("ret", "retref", "retrefs") else None
            if e is not None:
                # what the element has now lives on until the call of the script is over; the C code may still work with it
                self.stash.append(e.__getstate__())
            if k == "clear":
                e.clear()
            elif k == "append":
                e.append(self.ref(a[2]))
            elif k == "append4":
                if len(e) != 4:
                    e.append(self.ref(a[2]))
            elif k == "pop":
                if len(e):
                    del e[-1]
            elif k == "text":
                e.text = self.ref(a[2])
            elif k == "attrib":
                e.attrib = self.ref(a[2])
            elif k == "ret":
                return a[1]
            elif k == "retref":
                return self.ref(a[1])
            elif k == "retrefs":
                return [self.ref(r) for r in a[1]]


ABSENT = object()
METHODS = ["start_ns", "end_ns", "start", "data", "end", "comment", "pi", "doctype", "close"]
PARSER_OPS = ["pnew", "pinit", "pfeed", "pclose", "pflush", "pversion", "pwhole", "psetev"]


def make_x(case, scripts):
    """An object of a class with the name X; it has the methods of its scripts, and no others"""
    ns = {"__module__": "__main__", "__qualname__": "X"}
    if "eq" in scripts:
        ns["__eq__"] = lambda self, o: case.run(scripts["eq"])
        ns["__hash__"] = object.__hash__
    if "hash" in scripts:
        def h(self):
            case.run(scripts["hash"])
            return object.__hash__(self)
        ns["__hash__"] = h
    ns["__repr__"] = (lambda self: case.run(scripts["repr"])) if "repr" in scripts else lambda self: "<X>"
    if "index" in scripts:
        ns["__index__"] = lambda self: case.run(scripts["index"])
    if "iter" in scripts:
        ns["__iter__"] = lambda self: iter(case.run(scripts["iter"]))
    if "bool" in scripts:
        ns["__bool__"] = lambda self: case.run(scripts["bool"])
    ns["__deepcopy__"] = (lambda self, memo: case.run(scripts["deepcopy"])) if "deepcopy" in scripts else lambda self, memo: self
    return type("X", (), ns)()


def recorder(name):
    def f(*args):
        if type(args[-1]) is int:
            raise Boom(77)
        return (name, *args)
    return f


def zeros(t):
    """An address, with a zero for each digit"""
    return re.sub("0x[0-9a-f]+", lambda m: "0x" + "0" * (len(m[0]) - 2), t)


def ser(x, seen, keep):
    t = type(x)
    if x is None:
        return None
    if t in (str, SubS):
        return ["s" if t is str else "S", list(map(ord, x))]
    if t is bytes:
        return ["b", list(x)]
    if t is int:
        return ["i", str(x)]
    if id(x) in seen:
        return ["#", seen[id(x)]]
    seen[id(x)] = len(seen)
    keep.append(x)
    if t in (ET.Element, Sub):
        a, b = x.__getstate__(), x.__getstate__()
        keep += [a, b]
        room = x.__sizeof__() - t.__basicsize__
        out = ["e" if t is ET.Element else "E", ser(a["tag"], seen, keep), ser(a["text"], seen, keep), ser(a["tail"], seen, keep)]
        out.append(0 if not room else ser(a["attrib"], seen, keep) if a["attrib"] is b["attrib"] else 1)
        out.append([ser(c, seen, keep) for c in a["_children"]])
        return out + [room]
    if t in (list, SubL, tuple):
        return [{list: "l", SubL: "L", tuple: "t"}[t]] + [ser(c, seen, keep) for c in x]
    if t in (dict, frozendict, SubD, SubF):
        return [t.__name__] + [ser(c, seen, keep) for p in x.items() for c in p]
    if t is slice:
        return ["sl"]
    return ["x"] if t.__name__ == "X" else ["?"]


def call(op, a):
    if op in ("Element", "Sub", "init", "SubElement"):
        kw = {} if a[1] is ABSENT else a[1]
        args = a[2:]
        if op == "init":
            return a[0].__init__(*args, **kw)
        return {"Element": ET.Element, "Sub": Sub, "SubElement": ET.SubElement}[op](*args, **kw)
    e, a = a[0], [x for x in a[1:]]
    if op in ("find", "findall", "iterfind"):
        return getattr(e, op)(a[0], **({} if a[1] is ABSENT else {"namespaces": a[1]}))
    if op == "findtext":
        return e.findtext(a[0], **({} if a[1] is ABSENT else {"default": a[1]}), **({} if a[2] is ABSENT else {"namespaces": a[2]}))
    if op in ("tag", "text", "tail", "attrib"):
        return getattr(e, op)
    if op in ("settag", "settext", "settail", "setattrib"):
        return delattr(e, op[3:]) if a[0] is ABSENT else setattr(e, op[3:], a[0])
    a = [x for x in a if x is not ABSENT]
    if op == "copy":
        return e.__copy__()
    if op == "deepcopy":
        memo = {}
        r = e.__deepcopy__(memo)
        return (r, len(memo))
    if op == "getstate":
        return e.__getstate__()
    if op == "setstate":
        return e.__setstate__(*a)
    if op in ("clear", "get", "keys", "items", "makeelement", "set"):
        return getattr(e, op)(*a)
    if op == "repr":
        return repr(e)
    if op == "getitem":
        return e[a[0]]
    if op == "setitem":
        e[a[0]] = a[1]
        return None
    if op == "delitem":
        del e[a[0]]
        return None
    it = getattr(e, op)(*a)
    out = []
    for _ in range(60):
        try:
            out.append(next(it))
        except StopIteration:
            break
    return out


def run_python(case):
    c = Case(case)
    del c.objs[len(case["objs"]):]
    c.calls = 0
    warned = 0
    res, state = [], []
    saved = {n: getattr(EP, n) for n in ("find", "findall", "findtext", "iterfind")}
    old = _set_factories(None, None)
    for n in saved:
        setattr(EP, n, recorder(n))
    try:
        for op, *args in case["ops"]:
            held = None
            try:
                a = [c.ref(r) for r in args] if case["fn"] not in ("etc.build", "etc.expat", "etc.parser") else None
                if op == "setitem":
                    # e[5:2] = [x] writes a child twice and counts it once (bug textlibs-etree-slice-backward-dup): some more references to each element keep the interpreter whole.
                    for x in c.els + c.results:
                        if isinstance(x, ET.Element):
                            for _ in range(20):
                                ctypes.pythonapi.Py_IncRef(ctypes.py_object(x))
                if op == "bool":
                    with warnings.catch_warnings(record=True) as log:
                        warnings.simplefilter("error" if case["strict"] else "always")
                        try:
                            r = bool(a[0])
                        finally:
                            warned += sum(1 if w.filename == __file__ and w.category is DeprecationWarning else 1000 for w in log)
                elif op == "len":
                    r = len(a[0])
                elif op == "sizeof":
                    r = a[0].__sizeof__() - type(a[0]).__basicsize__
                else:
                    r = held = call(op, a) if a is not None else c.build(op, args)
                    r = ("obj",)
                res.append(r)
            except Exception as e:
                # Where the stack ends depends on the machine, and the text says where.
                res.append(["exc", type(e).__name__, "" if type(e) is RecursionError else zeros(str(e))] + ([e.code, list(e.position)] if type(e) is ET.ParseError and hasattr(e, "code") else []))
            c.results.append(held)
            a = held = None
            c.stash.clear()
    finally:
        _set_factories(*old)
        for n, f in saved.items():
            setattr(EP, n, f)
    seen, keep = {}, []
    out = []
    for r, x in zip(res, c.results):
        if r == ("obj",):
            if type(x) is str:
                x = zeros(x)
            r = ser(x, seen, keep)
        out.append(r)
    for x in c.els + c.objs:
        state.append(ser(x, seen, keep))
    if case["fn"] in ("etc.build", "etc.expat", "etc.parser"):
        state.append(ser(c.events, seen, keep))
    return {"ok": [out, state, warned + c.warned]}


# ---- cases ----
TEXTS = ["", "a", "b", "tag", "*", "{}", "{}a", "{*}", "{*}b", "{u}a", "{u/v}a", "a/b", ".", "a.b", "{a", "a}", "}.", "{.}", "@x", "[1]", "x'y", 'q"', "\n", "é", "\U0001f600", "a\\", "attrib", "{}*", "x" * 60]
INTS = [0, 1, -1, 2, -2, 3, 4, 5, -5, 7, -8, 2**31, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, -2**64, 2**64 + 1]


def gen_document(rng, anything, plain=False):
    """A document on one line, and what expat calls for it. The names that expat gives are `uri}name`."""
    pick, chance = rng.choice, lambda p: rng.random() < p
    utf = lambda t: list(t.encode())
    names = ["a", "b", "é", "tag", "text", "x" * 70, "ж" * 60]
    uris = ["u", "u/v", "é", "{u"]  # expat itself refuses a URI with its separator, "}"
    texts = ["x", "abc", "é", "\U0001f600", "}", "{u}a", "b c", "]"]
    if plain:
        names, uris = ["a", "b", "tag", "text", "x" * 70], ["u", "u/v", "é"]
    doc, calls, parts = [], [], []
    outside = False

    def piece(t, *c):
        doc.append(t)
        calls.extend(c)
        parts.append([utf(t), list(c)])

    def misc():
        if chance(0.5):
            t = pick(["", "c", "é", " a } "])
            piece(f"<!--{t}-->", ["comment", utf(t)])
        else:
            n, t = pick(["t", "t" if plain else "é", "a}"[:1]]), pick(["", "d", "d é", "?"])
            piece(f"<?{n} {t}?>" if t else f"<?{n}?>", ["pi", utf(n), utf(t)])

    def element(depth, default):
        name, decl, atts, ns = pick(names), [], [], []
        px = None
        if chance(0.3):
            px = pick(uris)
            decl.append(f'xmlns:p="{px}"')
            ns.append(["p", px])
        if chance(0.25):
            default = pick(uris + [""])
            decl.append(f'xmlns="{default}"')
            ns.append([None, default or None])
        for n in rng.sample(names, pick([0, 0, 1, 2, 3])):
            v = pick(texts)
            if px and chance(0.4):
                decl.append(f'p:{n}="{v}"')
                atts.append([utf(px + "}" + n), utf(v)])
            else:
                decl.append(f'{n}="{v}"')
                atts.append([utf(n), utf(v)])
        own = px is not None and chance(0.5)
        uri = px if own else default
        full = utf((uri + "}" if uri else "") + name)
        tag = ("p:" if own else "") + name
        b = lambda t: None if t is None else utf(t)
        piece("<" + " ".join([tag] + decl) + ">", *[["start_ns", b(p), b(u)] for p, u in ns], ["start", full, atts])
        before = None
        for _ in range(pick([0, 1, 2, 3, 4]) if depth < 3 else 0):
            k = pick(["data", "data", "element", "element", "misc", "entity"])
            if k == "data" and before != "data":
                t = pick(texts)
                piece(t, ["data", utf(t)])
            elif k == "element":
                element(depth + 1, default)
            elif k == "misc":
                misc()
            elif k == "entity" and outside:
                n = pick(entities)
                col = len("".join(doc))
                piece(f"&{n};", ["default", utf(f"&{n};"), col])
            else:
                continue
            before = k
        piece(f"</{tag}>", ["end", full], *[["end_ns", b(p)] for p, u in reversed(ns)])
    entities = ["e", "é1", "y" * 120, "ж" * 60, "eж" + "ж" * 58] if not plain else ["e", "y" * 120]
    known = [[list(map(ord, n)), pick(anything)] for n in entities if chance(0.75)]
    if chance(0.6):
        n = pick(["r", "r" if plain else "é"])
        s, q = pick(["s", "a}b", "é", ""]), pick(["p", "a b"])
        k = pick(["", "SYSTEM", "SYSTEM", "PUBLIC"])
        outside = k != ""
        piece(f"<!DOCTYPE {n}" + {"": "", "SYSTEM": f' SYSTEM "{s}"', "PUBLIC": f' PUBLIC "{q}" "{s}"'}[k] + ">", ["doctype", utf(n), utf(s) if k else None, utf(q) if k == "PUBLIC" else None])
    if chance(0.2):
        misc()
    element(0, "")
    if chance(0.2):
        misc()
    return "".join(doc), calls, known, parts


def gen_parser(rng, ops, objs, pool, anything, new):
    """A parser, one document in pieces of whole tokens, and other calls between them"""
    pick, chance = rng.choice, lambda p: rng.random() < p
    some_of = lambda p: [i for i in range(9) if chance(p)]
    kind = lambda r: "el" if r < 0 else objs[r][0]
    no_text = [r for r in anything if kind(r) not in ("str", "bytes")]
    no_data = [r for r in anything if kind(r) != "bytes" and not (kind(r) == "str" and not objs[r][2])]

    def other():
        k = pick(["pflush", "pflush", "pversion", "psetev", "psetev", "bad"])
        if k == "bad":
            ops.append(["pfeed", pick([pick(no_text), pick(no_text), ["s", [0xD800]], ["s", []], ["b", []]])])
        elif k == "psetev":
            names = ["start", "end", "comment", "pi", "start-ns", "end-ns"]
            t = lambda n: [pick("sssb"), list(map(ord, n + ("\0x" if chance(0.05) else "")))]
            e = None if chance(0.2) else [t(n) for n in rng.sample(names, rng.randint(0, 6))]
            if e and chance(0.25):
                e[rng.randrange(len(e))] = pick([["s", []], ["s", [0xD800]], ["s", list(map(ord, "Start"))], ["s", [233]], ["b", [255]], pick(anything), 0])
            if chance(0.1):
                e = pick(anything)
            ops.append(["psetev", {"queue": pick(["list", "list", "list", "data", "raise"]) if chance(0.93) else 0, "events": e}])
        else:
            ops.append([k])

    ops.append(["pnew", pick([0, 0, 1, 2])])
    if chance(0.1):
        ops.append(pick([["pclose"], ["pflush"], ["pfeed", 0], ["pwhole", None], ["psetev", {"queue": 0, "events": 0}], ["pversion"]]))
    for _ in range(pick([1, 1, 1, 2])):
        latin = chance(0.25)
        _, _, known, parts = gen_document(rng, anything, latin)
        cut = rng.randint(1, len(parts)) if chance(0.15) else len(parts)
        init = {"methods": pick([None, None, "tb", "tb", some_of(0.8), some_of(0.8)]), "raise": some_of(0.06), "badget": rng.randrange(9) if chance(0.1) else None, "encoding": "iso-8859-1" if latin else pick([None, "utf-8"]), "doc": parts, "entity": known}
        init["doctype"] = ops[-1][1] if ops[-1][0] == "pnew" else next(o[1] for o in reversed(ops) if o[0] == "pnew")
        ops.append(["pinit", init])
        parts = parts[:cut]
        while parts and parts[-1][0][-1] == 93:
            parts.pop()
        chunks, now = [], []
        for i, (b, _) in enumerate(parts):
            now += b
            # expat keeps a last `]` until it sees what follows, so no piece ends with one.
            if i == len(parts) - 1 or b[-1] != 93 and chance(0.3):
                chunks.append(now)
                now = []
        # Bytes of latin-1 stay bytes; the text of a str is told to be UTF-8.
        as_item = lambda b: ["s", list(map(ord, bytes(b).decode()))] if chance(0.5) else ["b", b]
        while chance(0.4):
            other()
        if chance(0.35):
            items = [as_item(b) for b in chunks]
            if chance(0.15):
                items.insert(rng.randint(0, len(items)), pick(["raise", pick(no_data), pick(no_data), ["s", []], ["b", []], ["s", [0xD800] if not latin else []]]))
            ops.append(["pwhole", items])
        else:
            for b in chunks:
                ops.append(["pfeed", as_item(b)])
                if chance(0.2):
                    other()
            if chance(0.8):
                ops.append(["pclose"])
        while chance(0.2):
            ops.append(pick([["pclose"], ["pflush"]]))
        # What expat says to a single letter is written down in the model for one letter at the end of a script only (after an error the column moves).
        if chance(0.2):
            ops.append(pick([["pfeed", ["s", [97]]], ["pwhole", [["s", [97]]]]]))


def gen_case(rng):
    pick, chance = rng.choice, lambda p: rng.random() < p
    n_el = rng.randint(1, 5)
    group = pick(["make", "methods", "deep", "search", "subs", "mixed", "build", "expat", "parser"])
    # A search does not end on an element inside of itself, and a deep copy ends with a RecursionError: at the beginning an element has only later ones, and an object only the last one, which has no parts.
    tree = group in ("deep", "search")
    objs = [["none"]]
    # The element i is -1-i, or -1001-i if it is of the subclass.
    subs = [chance(0.2) for _ in range(n_el)]
    nth = lambda i: -1 - i - 1000 * subs[i]

    def new(d):
        objs.append(d)
        return len(objs) - 1

    def el():
        return nth(rng.randrange(n_el))

    def inner():
        return nth(n_el - 1) if tree else el()

    def text():
        return new(["str", list(map(ord, pick(TEXTS))), chance(0.12)])

    def integer():
        return new(["int", str(pick(INTS) if chance(0.6) else rng.randint(-6, 6))])

    def acts(last):
        out = []
        for _ in range(pick([0, 0, 1, 1, 2])):
            k = pick(["clear", "append", "append", "pop", "text", "attrib"])
            e = nth(rng.randrange(n_el - 1)) if tree and n_el > 1 else el()
            if tree and n_el == 1:
                break
            # A deep copy whose array has to grow out of its block (from 4 children to 5) reads memory that was never written if an earlier child is copied already: that step is not taken here.
            if k == "append" and group == "deep":
                k = "append4"
            out.append([k, e] + ([inner()] if k[:6] == "append" else [pick(pool)] if k == "text" else [pick(dicts)] if k == "attrib" else []))
        return out + ([["raise", rng.randint(1, 9)]] if chance(0.25) else [last])

    pool = [0] + [text() for _ in range(rng.randint(2, 5))]
    strs = pool[1:]
    exact = [i for i in strs if not objs[i][2]] or [new(["str", [97], False])]
    ints = [integer() for _ in range(rng.randint(1, 3))]
    pool += ints
    if chance(0.4):
        pool.append(new(["bytes", list(pick([b"", b"a", b"*", b"a/b", b"{u}a", b"{}a", b"{*}a", b"\xff", b"tag"]))]))
    for _ in range(pick([0, 1, 1, 2])):
        pool.append(new(["list", [pick(strs) for _ in range(rng.randint(0, 3))] if chance(0.7) else [pick(pool) for _ in range(rng.randint(0, 3))], chance(0.15)]))
    if chance(0.3):
        pool.append(new(["tuple", [pick(pool) for _ in range(rng.randint(0, 3))]]))
    dicts = []
    for _ in range(rng.randint(1, 3)):
        keys, vals = (exact, exact) if chance(0.5) else (strs + ints + [0], pool + [inner()])
        pairs, had = [], set()
        for _ in range(pick([0, 0, 1, 2, 3])):
            pairs.append([pick(keys), pick(vals)])
        dicts.append(new(["dict", pick(["dict"] * 5 + ["frozendict", "SubD", "SubF"]), pairs]))
    pool.append(pick(dicts))
    xs = []
    for _ in range(pick([0, 1, 1, 2])):
        d = {}
        if chance(0.7):
            d["eq"] = acts(["ret", chance(0.4)])
        if chance(0.15):
            d["hash"] = acts(["ret", 0])
        if chance(0.5):
            d["repr"] = acts(["ret", pick(["r", "é", "z" * 230])])
        if chance(0.5):
            d["index"] = acts(["ret", pick(["no", rng.randint(-5, 5), rng.randint(-5, 5), rng.randint(-5, 5)])])
        if chance(0.4):
            d["iter"] = acts(["retrefs", [inner() if chance(0.9) else pick(pool) for _ in range(rng.randint(0, 4))]])
        if chance(0.3):
            d["bool"] = acts(["ret", chance(0.5)])
        if chance(0.3):
            d["deepcopy"] = acts(["retref", pick(pool + [el()])])
        xs.append(new(["x", d]))
    pool += xs * 2
    values = [new(["list", [inner() if chance(0.93) else pick(pool) for _ in range(rng.randint(0, 4))], chance(0.1)]) for _ in range(2)]
    parts = ints + [0, 0] + xs + ([pick(strs)] if chance(0.05) else [])
    slices = [new(["slice"] + [integer() if chance(0.6) else pick(parts) for _ in range(3)]) if chance(0.5) else new(["slice", integer(), integer(), 0]) for _ in range(2)]
    kws = []
    for _ in range(2):
        ks = [t for t in rng.sample(["a", "b", "tag", "attrib", "text"], rng.randint(0, 3))]
        kws.append(new(["dict", "dict", [[new(["str", list(map(ord, k)), False]), pick(dicts) if k == "attrib" and chance(0.8) else pick(pool)] for k in ks if k != "tag" or chance(0.5)]]))
    anything = pool + dicts + slices + values

    def some():
        return inner() if chance(0.1) else pick(pool if chance(0.85) else anything)

    els = []
    for _ in range(n_el):
        e = {"sub": subs[len(els)], "tag": pick(strs) if chance(0.7) else some(), "text": some(), "tail": some(), "jt": chance(0.6), "jl": chance(0.6), "attrib": pick(dicts) if chance(0.5) else None, "extra": chance(0.3),
             "kids": [el() for _ in range(pick([0, 0, 1, 2, 3, 4, 5, 9]))]}
        if tree:
            e["kids"] = [k for k in e["kids"] if (-k - 1) % 1000 > len(els)]
            if len(els) == n_el - 1:
                e.update(tag=pick(exact), text=pick(exact), tail=0, attrib=None)
        els.append(e)
    ops = []
    makes = []
    if group in ("build", "expat", "parser"):
        def factory():
            return pick(["mk", "mk", "mk", "sub", "sub", "raise", "tup", "endmk", "datamk", "ret:%d" % pick(pool), "ret:%d" % el()])
        some_fac = lambda p: factory() if chance(p) else 0
        fresh = lambda: [some_fac(0.4), some_fac(0.6), some_fac(0.6), chance(0.6), chance(0.6)]
        done = lambda: ["r", rng.randrange(len(ops))]
        value = lambda: pick(exact) if chance(0.7) else some()
        if chance(0.4):
            ops.append(["setfac", some_fac(0.7), some_fac(0.7)])
        ops.append(["tb"] + fresh())
        kinds = ["start", "end", "comment", "pi", "start-ns", "end-ns"]
        events = lambda: ["events|" + pick(["list", "list", "list", "data", "raise"]) + "|" + ("-" if chance(0.2) else ",".join(rng.sample(kinds, rng.randint(1, 6))))]
        if chance(0.6):
            ops.append(events())
        for _ in range(rng.randint(1, 3) if group == "expat" else 0):
            text_, calls, known, _ = gen_document(rng, pool + [el()])
            some_of = lambda p: [i for i in range(8) if chance(p)]
            ops.append(["feed", {"text": text_, "calls": calls, "entity": known, "methods": None if chance(0.5) else some_of(0.8), "raise": some_of(0.1), "doctype": pick([0, 0, 1, 2])}])
        for _ in range(rng.randint(1, 2) if group == "parser" else 0):
            gen_parser(rng, ops, objs, pool, anything + [el()], new)
        for _ in range(rng.randint(2, 12) if group == "build" else 0):
            op = pick(["start"] * 5 + ["data"] * 6 + ["end"] * 4 + ["comment", "comment", "pi", "pi", "close", "ns", "datab", "datab", "btext", "btail", "bsettext", "bsettext", "init2", "setfac", "events"])
            plain = [i for i in dicts if objs[i][1] in ("dict", "SubD")] or kws
            ops.append({"start": lambda: ["start", value(), pick(plain)], "data": lambda: ["data", value()], "end": lambda: ["end", some()], "comment": lambda: ["comment", value()],
                        "pi": lambda: ["pi", value(), None if chance(0.3) else value()], "close": lambda: ["close"], "ns": lambda: ["ns"],
                        "datab": lambda: ["datab"] + [rng.randint(97, 122) for _ in range(pick([0, 1, 1, 1, 2, 3]))], "btext": lambda: ["btext", done()], "btail": lambda: ["btail", done()],
                        "bsettext": lambda: ["bsettext", done(), value()], "init2": lambda: ["init2"] + fresh(), "setfac": lambda: ["setfac"] + [some_fac(0.6) if chance(0.8) else some() for _ in range(2)], "events": events}[op]())
        return {"mod": "textlibs", "fn": "etc." + group, "objs": objs, "els": els, "ops": ops, "strict": group in ("expat", "parser") and chance(0.3)}
    for n in range(rng.randint(1, 5)):
        names = {"make": ["tag", "text", "tail", "attrib", "settag", "settext", "settail", "setattrib", "Element", "Sub", "init", "SubElement", "Element", "init", "SubElement"],
                 "methods": ["clear", "copy", "iterall", "sizeof", "getstate", "setstate", "get", "bool", "len", "keys", "items", "makeelement", "repr", "set", "set", "attrib"],
                 "deep": ["deepcopy", "deepcopy", "deepcopy", "copy", "settext", "attrib", "set"],
                 "search": ["find", "findtext", "findall", "iterfind", "iter", "itertext"], "subs": ["getitem", "setitem", "setitem", "delitem", "len"]}
        op = pick(names[group] if group != "mixed" else names["make"] + names["methods"] + names["subs"])
        e = el()
        new_el = lambda: ["r", pick(makes)] if makes and chance(0.3) else el()
        ref = lambda: new_el() if chance(0.1) else some()
        opt = lambda f: None if chance(0.4) else f()
        ns = lambda: None if chance(0.6) else pick(dicts + [0, 0] + ints)
        if op in ("Element", "Sub"):
            a = [None, opt(lambda: pick(kws))] + [ref() if i != 1 else pick(dicts + [some()] if chance(0.5) else dicts) for i in range(pick([0, 1, 1, 1, 2, 2, 2, 3, 4]))]
        elif op == "init":
            a = [e, opt(lambda: pick(kws))] + [ref() if i != 1 else pick(dicts + [some()] if chance(0.5) else dicts) for i in range(pick([0, 1, 1, 1, 2, 2, 2, 3, 4]))]
        elif op == "SubElement":
            a = [None, opt(lambda: pick(kws))] + [(new_el() if chance(0.9) else some()) if i == 0 else ref() if i != 2 else pick(dicts + [some()] if chance(0.5) else dicts) for i in range(pick([0, 1, 2, 2, 2, 3, 3, 3, 4]))]
        elif op in ("settag", "settext", "settail"):
            a = [e, None if chance(0.1) else ref()]
        elif op == "setattrib":
            a = [e, None if chance(0.1) else pick(dicts) if chance(0.8) else some()]
        elif op == "setstate":
            a = [e, pick([i for i in anything if objs[i][:2] != ["dict", "dict"]])]
        elif op in ("find", "findall", "iterfind"):
            a = [e, ref() if chance(0.5) else pick(strs), ns()]
        elif op == "findtext":
            a = [e, ref() if chance(0.5) else pick(strs), opt(ref), ns()]
        elif op == "get":
            a = [e, ref(), opt(ref)]
        elif op == "iter":
            a = [e, opt(ref)]
        elif op == "makeelement":
            a = [e, ref(), pick([d for d in dicts if objs[d][1] in ("dict", "SubD")] or kws)]
        elif op == "set":
            a = [e, ref(), ref()]
        elif op in ("getitem", "setitem", "delitem"):
            key = pick(slices) if chance(0.5) else pick(ints + xs) if chance(0.85) else some()
            a = [e, key] + ([(pick(values) if chance(0.6) else new_el() if chance(0.6) else some()) if objs[key][0] == "slice" or chance(0.1) else new_el() if chance(0.9) else some()] if op == "setitem" else []) if key >= 0 else [e, key] + ([new_el()] if op == "setitem" else [])
        else:
            a = [e]
        if op in ("Element", "Sub", "SubElement", "copy", "makeelement"):
            makes.append(n)
        if op == "iterall":
            op, a = "iter", [e, None]
        ops.append([op] + a)
    return {"mod": "textlibs", "fn": "etc." + group, "objs": objs, "els": els, "ops": ops, "strict": chance(0.3)}


# Deeper than the 1000 levels of the model, so that all scripted calls are used up before the stack ends
sys.setrecursionlimit(20000)

if __name__ == "__main__":
    main(gen_case, run_python)
