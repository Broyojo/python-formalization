"""Differential test: xml.dom.pulldom.

pull: sequences of handler calls on one PullDOM or SAX2DOM. Its documents and nodes are fakes that write each call down
and give the next answer of a random list, or raise it; other answers than fakes have no such methods. After each call
the result or the exception with its arguments, and every attribute of the handler are compared (the event list with the
place of lastEvent in it, the stack, the namespace contexts, the pending events), and at the end the calls.
stream: sequences of getEvent, _emit, clear, reset and the constructor on one DOMEventStream, with a fake parser that puts
events in the queue. next, expand, parse, parseString, warning, error: single calls with fakes.
The bodies are in lean/PyLean/TextLibs/Dom/Pull*.lean.

When a call raises while buildDocument makes the pending events, the sequence ends there, and pending_events is not
compared: CPython has changed some of these events in place, and the model has not.

Usage: python3 difftest/textlibs_dom_pull.py --cases 20000 --seed 1
"""

import io
import xml.dom.minidom as M
import xml.dom.pulldom as P
import xml.sax
import xml.sax.xmlreader

import common

EXC = {c.__name__: c for c in (AttributeError, KeyError, ValueError, OSError, TypeError, IndexError)}
XML, XMLNS = "http://www.w3.org/XML/1998/namespace", "http://www.w3.org/2000/xmlns/"
KEYS = [XML, XMLNS, "u", "v", "", None]
METHODS = {"createDocument", "createElement", "createElementNS", "createAttribute", "createAttributeNS", "createComment", "createProcessingInstruction", "createTextNode", "setAttributeNode",
           "setAttributeNodeNS", "appendChild", "read", "close", "parse", "setFeature", "setContentHandler", "getEvent"}


OWN = (P.PullDOM, P.DOMEventStream)


class Tape:
    def __init__(self, answers, effects=()):
        self.log, self.answers, self.effects, self.n, self.stream = [], answers, effects, 0, None
        self.on = False

    def __call__(self, *c):
        self.log.append([x if isinstance(x, str) else [plain(y) for y in x] if isinstance(x, (list, tuple)) else plain(x) for x in c])
        if c[0] == "put":
            self.log[-1][3] = plain(c[3])
        i = self.n
        self.n += 1
        if self.on and i < len(self.effects) and hasattr(self.stream, "pulldom"):
            h = self.stream.pulldom
            for t, v in self.effects[i]:
                h.lastEvent[1] = [(t, *(value(x, self) for x in v)), None]
                h.lastEvent = h.lastEvent[1]
        return value(self.answers[i] if i < len(self.answers) else None, self)


class Fake:
    def __init__(self, n, truth, tape):
        self.__dict__.update(n=n, truth=truth, tape=tape)

    def __bool__(self):
        return self.truth

    def __eq__(self, other):
        raise AssertionError("not compared")

    __hash__ = None

    def __getattr__(self, name):
        tape = self.tape
        if name == "feed":  # looked for by hasattr, or called
            if tape.stream is None or not getattr(tape.stream, "made", False):
                if tape("fn", "hasattr", [self, "feed"]):
                    return None
                raise AttributeError(name)
            return lambda *a: tape("meth", self, name, a)
        if name in METHODS:
            return lambda *a: tape("meth", self, name, a)
        if name == "firstChild":
            return tape("get", self, name)
        raise AttributeError(name)

    def __setattr__(self, name, v):
        self.tape("put", self, name, v)


class Event(tuple):
    pass


def value(j, tape):
    if j is None:
        return None
    if j[0] == "exc":
        raise EXC[j[1]](j[2])
    if j[0] == "obj" and j[1] >= 100:
        t, (v,) = tape.pairs[j[1] - 100]
        e = Event((t, tape.node if v == ["obj", 77, True] else value(v, tape)))
        e.j = j
        return e
    return Fake(j[1], j[2], tape) if j[0] == "obj" else j[1]


def plain(v):
    if v is None:
        return None
    if isinstance(v, Fake):
        return ["obj", v.n, v.truth]
    if isinstance(v, Event):
        return v.j
    if isinstance(v, OWN):
        return ["obj", 0, True]
    return [type(v).__name__, v]


def outcome(go, f=plain):
    try:
        return ["ok", f(go())]
    except Exception as e:
        return ["exc", type(e).__name__, [str(a) for a in e.args]]


def ev(e):
    return None if e is None else [e[0], [plain(x) for x in e[1:]]]


def ctx(d):
    return [[d[k]] if k in d else [] for k in KEYS]


def show(h, given, pend=True):
    q, last, c, i = [], 0 if h.lastEvent is h.firstEvent else None, h.firstEvent[1], 1
    while c is not None:
        q.append(ev(c[0]))
        if c is h.lastEvent:
            last = i
        c, i = c[1], i + 1
    x = getattr(h, "_xmlns_attrs", None)
    r = [plain(h.documentFactory), plain(h.document), plain(h._locator), q, last, ev(h.lastEvent[0]), [plain(v) for v in h.elementStack], [ctx(d) for d in reversed(h._ns_contexts)], ctx(h._current_context),
         bool(h._ns_contexts) and h._current_context is h._ns_contexts[0], None if x is None else [[a, plain(b)] for a, b in x], [[k[0], k[1], plain(v)] for k, v in given.items()]]
    return r + [None if h.pending_events is None else [ev(e[0]) for e in h.pending_events]] if pend else r


def obj(rng):
    return ["obj", rng.randrange(1, 60), rng.random() < 0.93]


def rand_v(rng):
    return rng.choice([None, ["bool", True], ["int", rng.choice([0, 1, 7])], ["str", rng.choice(["", "a", "x y"])], obj(rng), obj(rng)])


def rand_exc(rng):
    return ["exc", rng.choice(list(EXC)), rng.choice(["", "no"])]


def answers(rng, n):
    bad, odd = rng.choice([(0, 0), (0, 0), (0.03, 0.03), (0.15, 0.1)])
    return [rand_exc(rng) if rng.random() < bad else rand_v(rng) if rng.random() < odd else obj(rng) for _ in range(n)]


NAMES, PRES = ["a", "b", "xmlns", ""], [None, "", "p", "q", "xmlns"]
URIS = [None, "", "u", "v", XML, XMLNS]


def text(rng):
    return ["str", rng.choice(["", "x", "--"])] if rng.random() < 0.95 else rand_v(rng)


def handler_call(rng):
    k = rng.choice(["start", "startNS", "startNS", "startNS", "end", "end", "comment", "pi", "chars", "white", "map", "map", "unmap", "startDoc", "endDoc", "clear", "pop", "locator"]
                   if rng.random() < 0.8 else ["comment", "pi", "startNS"])
    if k == "start":
        return [k, rng.choice(NAMES), [[n, text(rng)] for n in rng.sample(NAMES, rng.choice([0, 1, 2]))]]
    if k == "startNS":
        ks = {(rng.choice(URIS), rng.choice(NAMES)) for _ in range(rng.choice([0, 0, 1, 2, 3]))}
        return [k, rng.choice(URIS), rng.choice(NAMES), rng.choice([None, None, None, "p:a", ""]), [[u, n, text(rng)] for u, n in sorted(ks, key=str)]]
    if k in ("comment", "chars", "white"):
        return [k, text(rng)]
    if k == "pi":
        return [k, text(rng), text(rng)]
    if k == "map":
        return [k, rng.choice(PRES), rng.choice(URIS)]
    if k == "locator":
        return [k, rand_v(rng)]
    if k == "end":
        return [k, rng.random() < 0.5]
    return [k]


def run_pull(c):
    a = c["a"]
    tape = Tape(a[0])
    h = (P.SAX2DOM if a[1] else P.PullDOM)(value(a[3], tape))
    out, given, cut = [], {}, None
    M.Document.implementation, old = None, M.Document.implementation
    try:
        for i, (k, *x) in enumerate(a[4]):
            v = [value(t, tape) for t in x] if k in ("comment", "pi", "chars", "white", "locator") else x
            had = h.pending_events
            if k == "start":
                go = lambda: h.startElement(x[0], {n: value(t, tape) for n, t in x[1]})
            elif k == "startNS":
                at = xml.sax.xmlreader.AttributesNSImpl({(u, n): value(t, tape) for u, n, t in x[3]}, {})
                given = at._attrs
                go = lambda: h.startElementNS((x[0], x[1]), x[2], at)
            elif k == "startDoc":
                class Doc:
                    implementation = property(lambda s: tape("fn", "implementation", []))
                M.Document, real = Doc(), M.Document
                go = h.startDocument
            else:
                go = {"end": lambda: h.endElementNS((None, "a"), "a") if x[0] else h.endElement("a"), "comment": lambda: h.comment(*v), "pi": lambda: h.processingInstruction(*v), "chars": lambda: h.characters(*v),
                      "white": lambda: h.ignorableWhitespace(*v), "endDoc": h.endDocument, "clear": h.clear, "pop": lambda: P.PullDOM.pop(h), "locator": lambda: h.setDocumentLocator(*v),
                      "map": lambda: h.startPrefixMapping(*x), "unmap": lambda: h.endPrefixMapping("p")}[k]
            r = outcome(go)
            if k == "startDoc":
                M.Document = real
            if r[0] == "exc" and had and k[:5] == "start" and h.document is not None and h.pending_events is not None:
                cut = i
            out.append([r, show(h, given, cut is None)])
            if cut is not None:
                break
    finally:
        M.Document.implementation = old
    return [out, tape.log], cut


def rand_events(rng):
    return [[rng.choice(["A", "B"]), [obj(rng)]] for _ in range(rng.choice([0, 0, 1, 2, 3]))]


def gen(rng):
    k = rng.choice(["pull"] * 9 + ["stream"] * 5 + ["next", "expand", "expand", "expand", "parse", "parseString", "warning", "error"])
    if k == "pull":
        steps = [["startDoc"]] if rng.random() < 0.3 else []
        steps += [handler_call(rng) for _ in range(rng.randrange(1, 9))]
        c = dict(mod="textlibs", fn="domp.pull", a=[answers(rng, 60), rng.random() < 0.4, True, rng.choice([None, obj(rng), obj(rng), obj(rng)]), steps])
        got, cut = run_pull(c)
        if cut is not None:
            c["a"][4], c["a"][2] = steps[:cut + 1], False
        c["py"] = got
        return c
    if k == "stream":
        an = answers(rng, 40)
        an = [x if not x or x[:2] != ["exc", "AttributeError"] else ["exc", "KeyError", "a"] for x in an]
        for i in range(len(an)):
            if rng.random() < 0.15:
                an[i] = rng.choice([None, ["str", ""], ["str", "a"]])
        steps = [["init", obj(rng), obj(rng), rand_v(rng)]] + [rng.choice([["get"]] * 8 + [["emit"], ["clear"], ["reset"], ["init", obj(rng), obj(rng), rand_v(rng)]]) for _ in range(rng.randrange(8))]
        c = dict(mod="textlibs", fn="domp.stream", a=[an, [rand_events(rng) for _ in range(40)], steps])
        c["py"] = run_stream(c)
        return c
    if k == "next":
        return dict(mod="textlibs", fn="domp.next", a=[[rng.choice([None, rand_v(rng), obj(rng), rand_exc(rng)])]])
    if k == "expand":
        pairs, an, depth = [], [], 0
        for _ in range(rng.randrange(12)):
            t = rng.choice(["START_ELEMENT", "START_ELEMENT", "END_ELEMENT", "CHARACTERS", "COMMENT"])
            if t == "END_ELEMENT" and depth == 0 and rng.random() < 0.9:
                t = "CHARACTERS"
            depth += {"START_ELEMENT": 1, "END_ELEMENT": -1}.get(t, 0)
            pairs.append([t, [["obj", 77, True] if rng.random() < 0.03 else obj(rng) if rng.random() < 0.97 else None]])
            an.append(["obj", 99 + len(pairs), True])
            if t != "END_ELEMENT":
                an.append(rand_exc(rng) if rng.random() < 0.02 else None)
        an.append(rng.choice([None, None, ["obj", 100 + len(pairs), True], rand_exc(rng)]))
        pairs.append(["END_ELEMENT", [["obj", 77, True]]])
        return dict(mod="textlibs", fn="domp.expand", a=[an, pairs, ["obj", 77, True]])
    if k == "parse":
        return dict(mod="textlibs", fn="domp.parse", a=[answers(rng, 4), rand_v(rng), rand_v(rng), rng.choice([None, rand_v(rng)])])
    if k == "parseString":
        return dict(mod="textlibs", fn="domp.parseString", a=[answers(rng, 4), rng.choice([["str", "<a/>"], ["str", ""], ["str", "\u00e9\U0001f600"], None, ["int", 5]]), rand_v(rng)])
    if k == "warning":
        return dict(mod="textlibs", fn="domp.warning", a=[[rng.choice([None, rand_exc(rng)])], rand_v(rng)])
    return dict(mod="textlibs", fn="domp.error", a=[[], rng.choice([None, rand_exc(rng), rand_exc(rng)]), rng.choice(["error", "fatalError"])])


def run_stream(c):
    a = c["a"]
    tape = Tape(a[0], a[1])
    s = P.DOMEventStream.__new__(P.DOMEventStream)
    s.stream = s.parser = s.bufsize = None
    tape.stream, out, dropped = s, [], None
    for op, *x in a[2]:
        s.made, tape.on = False, op == "get"
        if op == "init":
            v = [value(t, tape) for t in x]
            r = outcome(lambda: s.__init__(*v))
        else:
            s.made = True
            if op == "clear" and hasattr(s, "pulldom"):
                dropped = s.pulldom
            r = outcome(getattr(s, {"get": "getEvent", "emit": "_emit"}.get(op, op)), ev if op in ("get", "emit") else plain)
        m = getattr(s.__dict__.get("getEvent"), "__name__", None)
        out.append([r, [plain(s.stream), plain(s.parser), plain(s.bufsize), show(s.pulldom, {}) if hasattr(s, "pulldom") else None, None if dropped is None else show(dropped, {}), {None: 0, "_slurp": 1, "_emit": 2}[m]]])
    return [out, tape.log]


def run(c):
    k, a = c["fn"][5:], c["a"]
    if k in ("pull", "stream"):
        return {"ok": c["py"]}
    tape = Tape(a[0])
    if k == "error":
        e = 5 if a[1] is None else EXC[a[1][1]](a[1][2])
        return {"ok": outcome(lambda: getattr(P.ErrorHandler(), a[2])(e))}
    if k in ("next", "expand"):
        s = P.DOMEventStream.__new__(P.DOMEventStream)
        s.getEvent = lambda: tape("meth", s, "getEvent", [])
        if k == "next":
            assert iter(s) is s
            return {"ok": [outcome(lambda: s.__next__()), tape.log]}
        tape.pairs = a[1]
        tape.node = value(a[2], tape)
        return {"ok": [outcome(lambda: s.expandNode(tape.node)), tape.log]}
    fns = {"print": lambda *x: tape("fn", "print", x), "open": lambda *x: tape("fn", "open", x), "DOMEventStream": lambda *x: tape("fn", "DOMEventStream", x)}
    old, sio, mk = P.DOMEventStream, io.StringIO, xml.sax.make_parser
    v = [value(x, tape) for x in a[1:]]
    try:
        vars(P).update(fns)
        io.StringIO, xml.sax.make_parser = lambda x: tape("fn", "StringIO", [x]), lambda: tape("fn", "make_parser", [])
        r = outcome(lambda: {"parse": P.parse, "parseString": P.parseString, "warning": P.ErrorHandler().warning}[k](*v))
    finally:
        P.DOMEventStream, io.StringIO, xml.sax.make_parser = old, sio, mk
        del P.print, P.open
    return {"ok": [r, tape.log]}


if __name__ == "__main__":
    common.main(gen, run)
