"""Differential test of Lib/xmlrpc/server.py.

    python3 difftest/textlibs_xmlrpcserver.py --cases 20000 --seed 1

As in textlibs_xmlrpc.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of the module. No server is started.
"""

import ast
import builtins
import collections
import functools
import importlib.util
import sys
import struct
import types
import xmlrpc.server
from xmlrpc.client import Fault

import common
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_xmlrpc as M
from textlibs_pdbout import Patch

SPEC = importlib.util.spec_from_file_location("server_again", xmlrpc.server.__file__)
V = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(V)
SEEN = collections.Counter()
NOW = [None]
WORDS = ["", "a", "é b", "'", "%s", "<class 'x'>"]
xr_val = M.val


def val(x):
    t = type(x)
    if t is float and NOW[0].op != "accept":  # the 1.0 of accept_encodings is a name in the law
        return {"d": [{"m": "float"}, {"i": int.from_bytes(struct.pack(">d", x))}]}
    if issubclass(t, (V.SimpleXMLRPCDispatcher, V.SimpleXMLRPCRequestHandler, V.XMLRPCDocGenerator)):
        return {"m": "self"}
    if t is types.MethodType and issubclass(type(x.__self__), V.SimpleXMLRPCDispatcher):
        return {"m": "self." + x.__name__}
    if t is M.Function:
        return {"m": x.name}
    if t is functools.partial:
        assert x.args == ()
        return [{"m": "partial"}, val(x.func), val(x.keywords)]
    if issubclass(t, Fault) and not hasattr(x, "known"):
        return [{"m": "Fault"}, val(x.faultCode), val(x.faultString)]
    if t is KeyError and not hasattr(x, "known") and NOW[0].op == "pathsMarshaled":
        return [[k.__name__ for k in t.__mro__], ""]  # its text, the repr of the path, is made when it is asked for
    if t is Ordered:
        return [{"m": "set"}, *(val(v) for v in x.order)]
    return xr_val(x)


P.val = Q0.val = M.val = val


def in_module():
    """Is the text asked for by the module itself?"""
    return sys._getframe(2).f_code.co_filename == V.__file__


Own = type("own __str__", (), {"__str__": lambda self: NOW[0].call("str", (self,), {}, lambda w: w.rng.choice(WORDS)) if in_module() else ""})


class AFault(Fault):
    """A Fault whose attributes are asked"""
    faultCode = property(lambda self: NOW[0].call(".faultCode", (self,), {}, thing))
    faultString = property(lambda self: NOW[0].call(".faultString", (self,), {}, thing))
    __str__ = lambda self: ""


AFault.__name__ = "Fault"
P.EXC.extend([AFault, AFault, AFault, AttributeError, AttributeError, KeyError, type("Loud", (Own, ValueError), {}), type("Louder", (Own, BaseException), {}), type("Unlike", (Own, AttributeError), {})])


class Ordered(set):
    """A set that knows the order in which its members came"""

    def __init__(self, it=()):
        super().__init__()
        self.order = []
        for x in it:
            n = len(self)
            self.add(x)
            if len(self) > n:
                self.order.append(x)

    def __ior__(self, other):
        old = list(self)
        super().__ior__(other)
        self.order += [x for x in other.order if any(x is y for y in self) and not any(x is y for y in old)]
        return self


def method(name, give=None):
    return lambda self, *a, **k: self.w.call(name, (self, *a), k, give or thing)


class Asked:
    """What is asked of an object here"""
    _dispatch, _listMethods, _methodHelp, _get_method_argstring = method("_dispatch"), method("_listMethods", lambda w: names(w)), method("_methodHelp"), method("_get_method_argstring")
    startswith, split = method("startswith", lambda w: truth(w)), method("split", lambda w: names(w))
    __call__, encode = method("call"), method("encode")
    __iter__ = method("iter", lambda w: Steps(w))
    __add__ = method("+", lambda w: page_part(w))
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, page_part)
    __getitem__ = method("[]")
    __name__ = property(lambda self: self.w.call(".__name__", (self,), {}, name))


class It(Asked, M.Thing):
    pass


class Word(Asked, M.Text):
    """An instance of a subclass of str"""
    __str__ = method("str", lambda w: w.rng.choice(WORDS))


class Group(Asked, M.Members):
    """An instance of a subclass of tuple"""


class Steps(It):
    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, w.ends
        try:
            return w.call("next", (self,), {}, w.member, [StopIteration])
        finally:
            w.bad = bad


class Page(str):
    """A text whose encode is a call"""

    def __new__(cls, w, t):
        self = str.__new__(cls, t)
        self.w = w
        return self

    encode = method("encode")


KNOWN = [None, True, False, 0, 5, -1, 10 ** 4300, "", "a", [], ["a"], (), ("a",), ("a", "b"), {}, {"a": 1}, b"", b"a", bytearray(b""), bytearray(b"a")]


def thing(w):
    return It(w) if w.rng.random() < .5 else w.rng.choice(KNOWN)


def truth(w):
    return w.rng.random() < .3 if w.rng.random() < .8 else thing(w)


TEXTS = ["a", "b", "add", "a.b", "a.b.c", "_a", "a._b", "a..b", "", ".", "_", "é.a", "system.listMethods", "system.methodHelp", "system.multicall", "__class__"]


def name(w):
    r = w.rng
    k = r.random()
    if k < .75:
        return r.choice(TEXTS)
    if k < .9:
        return Word(w, r.choice(TEXTS)) if r.random() < .5 else It(w) if r.random() < .5 else Group(w, *r.choice([(), ("a",), ("a", "b"), (It(w),)]))
    return r.choice([None, 1, True, 0, 10 ** 4300, (), ("a",), ("a", None), (None,), [], {}, ["a"], bytearray(b"a")])


def names(w):
    r = w.rng
    return [name(w) for _ in range(r.randrange(4))] if r.random() < .5 else r.sample(TEXTS, 3) if r.random() < .6 else thing(w)


def part(w):
    """One call of a multicall"""
    r = w.rng
    if r.random() < .15:
        return thing(w)
    old, w.hashes = w.hashes, False
    d = {(Word(w, k) if r.random() < .1 else k): (name if k == "methodName" else thing)(w) for k in ("methodName", "params") if r.random() < .93}
    d |= {"x": 1} if r.random() < .2 else {}
    w.hashes = old
    return d


def patched(w):
    r = w.rng

    def of_type(x):
        bad, w.bad = w.bad, 0  # type() does not raise
        try:
            return w.call("type", (x,), {}, It)
        finally:
            w.bad = bad
    return Patch((V, "hasattr", w.fn("hasattr", lambda w: r.random() < .4)), (V, "getattr", w.fn("getattr", thing)), (V, "dir", w.fn("dir", lambda w: [name(w) for _ in range(r.randrange(5))])),
                 (V, "callable", lambda x: w.call("callable", (x,), {}, lambda w: r.random() < .7) if issubclass(type(x), P.Obj) else callable(x)), (V, "type", of_type), (V, "set", Ordered),
                 (V, "sorted", lambda x: sorted(x) if all(type(v) is str for v in x) else w.call("sorted", (x,), {}, lambda w: list(x.order), [TypeError])),
                 (V, "loads", w.fn("loads", lambda w: (thing(w), name(w)) if r.random() < .8 else thing(w))), (V, "dumps", w.fn("dumps", lambda w: Page(w, r.choice(WORDS)) if r.random() < .8 else (lambda x: Page(w, x) if type(x) is str else x)(thing(w)))),
                 (V, "pydoc", types.SimpleNamespace(getdoc=w.fn("getdoc", thing))))


def second(w, o, **gives):
    """Now and then __init__ is called a second time, so that o has dicts from before"""
    w.before = {n: g(w) for n, g in gives.items() if w.rng.random() < .5}
    vars(o).update(w.before)


def renewed(w, o):
    """Which dicts of o are not those from before"""
    return [(n, vars(o)[n] is not w.before.get(n)) for n in ("funcs", "dispatchers") if n in vars(o)]


class D(V.SimpleXMLRPCDispatcher):
    """At a call funcs is changed in place, or another dict takes its place; this is always so where the names are listed, as a loop over a dict that changes is an error"""
    listed = False

    def __setattr__(self, n, v):
        if sys._getframe(1).f_code.co_filename == V.__file__:
            super().__setattr__(n, v)
        elif n == "funcs" and "funcs" in vars(self) and not D.listed and NOW[0].rng.random() < .4:
            self.funcs.clear()
            self.funcs.update(v)
        else:
            if n == "funcs" and "funcs" in vars(self):
                NOW[0].swap("self.funcs", self.funcs, v)
            super().__setattr__(n, v)

    _dispatch = lambda self, *a: NOW[0].call("self._dispatch", a, {}, thing)


D.__name__ = "SimpleXMLRPCDispatcher"
FIELDS = ["funcs", "instance", "allow_none", "encoding", "use_builtin_types", "allow_dotted_names"]


def function(w):
    return It(w) if w.rng.random() < .8 else thing(w)


def funcs(w):
    r = w.rng
    key = lambda: k if type(k := name(w)) not in (list, dict, bytearray) else "a"
    return {key(): function(w) for _ in range(r.randrange(5))}


NEW = {"funcs": lambda w: {k: function(w) for k in w.rng.sample(TEXTS, 2)}, "instance": lambda w: None if w.rng.random() < .3 else function(w), "allow_none": thing, "encoding": lambda w: w.rng.choice(["utf-8", "x", ""]) if w.rng.random() < .7 else thing(w), "use_builtin_types": thing,
       "allow_dotted_names": truth}


def dispatcher(f, args, defaults=(), empty=False, member=thing):
    """A method f of a dispatcher; defaults has the names of the parameters with a default and what makes a value"""
    def op(w):
        r = w.rng
        cl = M.subclass(w, D)
        o = cl.__new__(cl)
        if empty:
            second(w, o, funcs=funcs)
        else:
            for n in FIELDS:
                if M.there(w, o, .97):
                    setattr(o, n, (funcs if n == "funcs" else NEW[n])(w))
        attrs = [["self.__class__.__name__", cl.__name__], *(["self." + n, val(v)] for n, v in vars(o).items())]
        a = args(w)
        left = [None if r.random() < .4 else [None if r.random() < .2 else g(w)] for _, g in defaults]
        kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
        if not empty and r.random() < .2:
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, NEW[n](w)))(r.choice(FIELDS))])]
        w.member = member
        D.listed = f == "system_listMethods"
        real = getattr(V.SimpleXMLRPCDispatcher, f)

        def run():
            with patched(w):
                x = real(o, *a, **kw)
            if empty:
                assert o.funcs is not V.SimpleXMLRPCDispatcher().funcs  # each has its own dict
            return x
        return a, run, attrs, left, (o, FIELDS)
    return op


def plain(f, args, defaults=(), member=thing):
    def op(w):
        a = args(w)
        left = [None if w.rng.random() < .4 else [g(w)] for _, g in defaults]
        kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
        w.member = member

        def run():
            with patched(w):
                return getattr(V, f)(*a, **kw)
        return a, run, [], left
    return op


def attribute(w):
    return name(w) if w.rng.random() < .8 else thing(w)


OPS = {"resolve": plain("resolve_dotted_attribute", lambda w: [thing(w), attribute(w)], [("allow_dotted_names", truth)], name), "listPublic": plain("list_public_methods", lambda w: [thing(w)]),
       "dispInit": dispatcher("__init__", lambda w: [], [("allow_none", thing), ("encoding", NEW["encoding"]), ("use_builtin_types", thing)], True), "registerInstance": dispatcher("register_instance", lambda w: [thing(w)], [("allow_dotted_names", thing)]),
       "registerFunction": dispatcher("register_function", lambda w: [], [("function", function), ("name", name)]), "registerIntrospection": dispatcher("register_introspection_functions", lambda w: []), "registerMulticall": dispatcher("register_multicall_functions", lambda w: []),
       "marshaled": dispatcher("_marshaled_dispatch", lambda w: [thing(w)], [("dispatch_method", function), ("path", thing)]), "listMethods": dispatcher("system_listMethods", lambda w: [], member=name), "methodSignature": dispatcher("system_methodSignature", lambda w: [thing(w)]),
       "methodHelp": dispatcher("system_methodHelp", lambda w: [name(w)], member=name), "multicall": dispatcher("system_multicall", lambda w: [[part(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .8 else thing(w)], member=part),
       "dispatch": dispatcher("_dispatch", lambda w: [name(w), thing(w)], member=name)}

class Tool(It):
    """A server, a stream, the headers, a file, a dispatcher"""
    right = None
    get, lower, endswith, read, write, flush = method("get", lambda w: w.header(w)), method("lower", lambda w: lowered(w)), method("endswith", truth), method("read", lambda w: w.piece(w)), method("write"), method("flush")
    logRequests, buffer = property(method(".logRequests", truth)), property(method(".buffer", lambda w: tool(w)))
    _send_traceback_header = property(method("._send_traceback_header", truth))
    _marshaled_dispatch, generate_html_documentation = method("_marshaled_dispatch", lambda w: sent(w)), method("generate_html_documentation", lambda w: Doc(w, w.rng.choice(WORDS)) if w.rng.random() < .8 else tool(w))
    __contains__, __enter__, __exit__ = lambda self, x: self.w.call("in", (x, self), {}, truth), method("__enter__", lambda w: tool(w)), lambda self, t, e, tb: self.w.call("__exit__", (self, e), {}, truth)
    __len__ = method("len", lambda w: w.rng.randrange(9))
    __getitem__, encode = method("[]"), method("encode", lambda w: sent(w))
    split = method("split", lambda w: [coding(w.rng) for _ in range(w.rng.randrange(4))])

    def compare(self, sign, o):
        """The left side comes first in the log; it is the other one when this one is known to stand on the right."""
        a, b, sign = (o, self, M.MIRROR[sign]) if self is self.w.right else (self, o, sign)
        return self.w.call(sign, (a, b), {}, truth)

    __hash__ = It.__hash__


class Doc(Page):
    encode = method("encode", lambda w: sent(w))


def tool(w):
    return Tool(w) if w.rng.random() < .93 else w.rng.choice([None, 5, True, ()])


def sent(w):
    r = w.rng
    return bytes(r.choices(b"ab\xe9", k=r.randrange(6))) if r.random() < .8 else Tool(w) if r.random() < .5 else r.choice(KNOWN)


SPACE = ["", "", "", " ", "\t ", "\x1f", "\u2003", "\n"]


def coding(r):
    """One part of the header Accept-Encoding, mostly well formed"""
    sp = lambda: r.choice(SPACE)
    s = sp() + r.choice(["gzip", "gzip", "a", "*", "q=1", "é", "", "x=y", "gzip gzip"]) + sp()
    if r.random() < .6:
        s += r.choice([";", ";", ";", ";;", ""]) + sp() + r.choice(["q", "q", "Q", "x", "qq", ""]) + sp() + r.choice(["=", "=", "=", "", "=="]) + sp() + r.choice(["0", "0.0", "0.5", "1", "1.", ".", "1.2.3", "", "-1", "1e5", "000", "0,5", "\u0660", "1x"]) + r.choice(["", " ", ";q=0", "x"])
    return s


def header(w):
    r = w.rng
    if r.random() < .12:
        return Tool(w) if r.random() < .5 else r.choice([None, 5, True, [], ["a"], (), ("a",)] + [b"", b"gzip", bytearray(b"a")] * (w.op == "accept"))
    if w.op == "accept":
        return ",".join(coding(r) for _ in range(r.randrange(4)))
    return Low(w, r.choice(["gzip", "gzip", "gzip", "GZIP", "identity", "Identity", "", "br", "x'y", "É", "gzıp", "%s"]))


def lowered(w):
    return Low(w, w.rng.choice(["gzip", "identity", "br", "'"])) if w.rng.random() < .8 else Tool(w) if w.rng.random() < .5 else w.rng.choice([None, 5])


class Low(Page):
    """A text whose lower is a call when it is not of ascii characters"""

    def lower(self):
        return str(self).lower() if self.isascii() else self.w.call("lower", (self,), {}, lowered)


def piece(w):
    """What read gives; an object would have to be joined to bytes"""
    r = w.rng
    return r.choice([b"", b"", None, "", "ab", 5, [], bytearray(b""), ("a",)]) if r.random() < .3 else (bytearray if r.random() < .2 else bytes)(r.choices(b"ab\xe9", k=r.choice([1, 2, 5, 9])))


def to_float(w, v):
    try:
        return float(v)
    except ValueError:
        return .25


def ae(w):
    r = w.rng
    return {k: r.choice([0.0, 0.5, 1.0, 1.0]) for k in r.sample(["gzip", "gzip", "a", "*"], r.randrange(4))} if r.random() < .85 else Tool(w) if r.random() < .7 else r.choice([None, 5, "a"])


def outer(w):
    """The outside of the handlers and the servers"""
    r = w.rng
    fn = w.fn
    module = types.ModuleType("sys")
    module.stdin, module.stdout = w.stdin, w.stdout
    text = lambda w: (r.choice([*WORDS, "\xe9\u20ac\U0001f600\n", "\ud800"]))
    path = types.SimpleNamespace(realpath=lambda p: w.call("os.path.realpath", (M.Function("__file__") if p is V.__file__ else p,), {}, thing), dirname=fn("os.path.dirname", thing), join=fn("os.path.join", thing))
    environ = types.SimpleNamespace(get=fn("os.environ.get", lambda w: r.choice(["GET", "GET", "POST", "get", None, None, "5", "-1", "x"]) if r.random() < .85 else Tool(w)))
    base = lambda self, *a: w.call("BaseHTTPRequestHandler.log_request", (self, *a), {}, thing)
    return Patch((V, "sys", module), (V, "os", types.SimpleNamespace(path=path, environ=environ)), (V, "open", fn("open", Tool)), (V, "print", fn("print")), (V, "hasattr", fn("hasattr", lambda w: r.random() < .6)),
                 (V, "float", lambda v: w.call("float", (v,), {}, lambda w: to_float(w, v), [ValueError])), (V, "int", fn("int", lambda w: r.choice([0, 1, 5, 9, 9, 20, -1, 10485760, 10485761, 2 ** 40]), [ValueError, TypeError])),
                 (V, "gzip_decode", fn("gzip_decode", lambda w: r.choice([b"", b"a"]) if r.random() < .7 else thing(w), [NotImplementedError, ValueError, ValueError])), (V, "gzip_encode", fn("gzip_encode", sent, [NotImplementedError])),
                 (V, "traceback", types.SimpleNamespace(format_exc=lambda: w.call("traceback.format_exc", (), {"sys.exception()": sys.exception()}, text))), (V, "BaseHTTPRequestHandler", types.SimpleNamespace(log_request=base, responses=V.BaseHTTPRequestHandler.responses)),
                 (V, "socketserver", types.SimpleNamespace(TCPServer=types.SimpleNamespace(__init__=lambda self, *a: w.call("socketserver.TCPServer.__init__", (self, *a), {}, thing)))), *DUMPS(w))


def of_type(w):
    def f(x):
        bad, w.bad = w.bad, 0
        try:
            return w.call("type", (x,), {}, It)
        finally:
            w.bad = bad
    return f


def DUMPS(w):
    return (V, "dumps", w.fn("dumps", lambda w: Page(w, w.rng.choice(WORDS)))), (V, "type", of_type(w))


NAN = float("nan")


def rpc_path(w):
    r = w.rng
    return r.choice(["/", "/RPC2", "/x", "", "/a.css", ".css", "a.css/", "/RPC"]) if r.random() < .85 and not w.both else w.right if w.both or r.random() < .5 and not isinstance(getattr(w.holder, "rpc_paths", None), str) else r.choice([None, 5, True, b"/", b"a.css", ("/",), 10 ** 4300, 1.0, 1, 5.0, 2.5, NAN])


def rpc_paths(w):
    """The object on the right is only among them when it is the path, else the log could not tell the sides"""
    r = w.rng
    if w.holder and vars(w.holder).get("path") is w.right and r.random() < .5:
        w.both = True
    k = r.random()
    if k < .7:
        return r.choice([list, tuple, tuple])(w.right if w.both and r.random() < .3 else Tool(w) if r.random() < .25 else r.choice(["/", "/RPC2", "/x", "", "/a.css", None, 5, 1, True, 1.0, 5.0, NAN]) for _ in range(r.randrange(4)))
    return Tool(w) if k < .8 else r.choice([None, *(["", "/RPC2/a.css"] if w.holder is None or vars(w.holder).get("path") is not w.right else []), 5, 0, True, False])


def threshold(w):
    return w.rng.choice([None, None, 0, 1, 2, 3, 3, -1, True, "a", [], 1400.0, 2.0, 2.5, 0.0, float("inf"), NAN]) if w.rng.random() < .85 else w.right


def the_dispatchers(w):
    w.keys = w.rng.sample(TEXTS + [None, 1, ("a",)], w.rng.randrange(6))
    return {k: tool(w) for k in w.keys}


def way(w):
    """A path for a server with many: a plain value, whose repr is known, or an object"""
    r = w.rng
    return r.choice(TEXTS) if r.random() < .7 else r.choice([None, 1, True, ("a",) if ("a",) in w.keys else 2, [], {}, 5]) if r.random() < .6 else It(w)


HAS = {"headers": tool, "path": rpc_path, "rpc_paths": rpc_paths, "encode_threshold": threshold, "server": tool, "rfile": tool, "wfile": tool, "_dispatch": thing}
CALLED = {n: (lambda n: lambda self, *a: NOW[0].call("self." + n, a, {}, GIVES.get(n, thing)))(n) for n in ("send_response", "send_header", "end_headers", "accept_encodings", "is_rpc_path_valid", "report_404", "decode_request_content", "_get_css", "_marshaled_dispatch", "handle_xmlrpc", "handle_get", "generate_html_documentation")}
GIVES = {"accept_encodings": ae, "is_rpc_path_valid": lambda w: w.rng.random() < .85 if w.rng.random() < .9 else thing(w), "decode_request_content": lambda w: None if w.rng.random() < .15 else thing(w), "_get_css": sent, "_marshaled_dispatch": sent, "generate_html_documentation": lambda w: Doc(w, w.rng.choice(WORDS)) if w.rng.random() < .8 else tool(w)}


def handler(cls, f, args=lambda w: [], defaults=(), has=HAS, names=(), needs=(), empty=False, sets=True):
    """A method f of cls, whose other methods are calls; has makes the attributes"""
    def other(w, n):
        v = has[n](w)
        if n == "dispatchers" and n in vars(w.holder):
            w.swap("self.dispatchers", w.holder.dispatchers, v)
        return v

    def op(w):
        r = w.rng
        w.header, w.piece, w.right, w.both, w.holder, w.keys = header, piece, None, False, None, []
        w.right = Tool(w)
        w.stdin, w.stdout = tool(w), tool(w)
        base = getattr(V, cls)
        cl = type(r.choice([cls, "Sub", "é", r.choice(M.LONG), r.choice(M.LONG)]), (base,), {n: g for n, g in CALLED.items() if n != f and hasattr(base, n)})
        o = w.holder = cl.__new__(cl)
        if empty:
            second(w, o, **{n: g for n, g in (("funcs", funcs), ("dispatchers", the_dispatchers)) if n in (names or has)})
        else:
            for n, g in has.items():
                if n in ("rpc_paths", "encode_threshold") or n != "_dispatch" and M.there(w, o, .98) or r.random() < .3:
                    setattr(o, n, g(w))
        attrs = [["self.__class__.__name__", cl.__name__], ["sys.stdin", val(w.stdin)], ["sys.stdout", val(w.stdout)], *(["self." + n, val(v)] for n, v in vars(o).items())]
        a = args(w)
        left = [None if r.random() < .4 else [None if r.random() < .2 else g(w)] for _, g in defaults]
        kw = {n: x[0] for (n, _), x in zip(defaults, left) if x}
        if sets and has and not empty and r.random() < .2:
            w.sets = [(o, "self.", [lambda w: (lambda n: (n, other(w, n)))(r.choice(list(has)))])]
        w.member = thing

        def run():
            with outer(w):
                x = getattr(base, f)(o, *a, **kw)
            if f == "__init__" and "dispatchers" in vars(o):
                assert o.dispatchers is not getattr(V, "MultiPathXMLRPCServer").__dict__.get("dispatchers")
            return x
        return a, run, attrs, left, (o, names or list(has))
    return op


SERVE = [("requestHandler", thing), ("logRequests", thing), ("allow_none", thing), ("encoding", NEW["encoding"]), ("bind_and_activate", thing), ("use_builtin_types", thing)]
BASIC = ["logRequests", "funcs", "instance", "allow_none", "encoding", "use_builtin_types", "allow_dotted_names", "dispatchers", "server_name", "server_documentation", "server_title"]
PATHS = {"dispatchers": the_dispatchers, "allow_none": thing, "encoding": NEW["encoding"]}
one = lambda w: [thing(w)]


def page(w):
    t = lambda: w.rng.choice([*WORDS, "&<>"]) if w.rng.random() < .7 else It(w) if w.rng.random() < .5 else w.rng.choice([None, True, 5, 10 ** 4300])
    a = [t(), t()]
    return a, lambda: V.ServerHTMLDoc.page(V.ServerHTMLDoc.__new__(V.ServerHTMLDoc), *a), [], []


def example(name):
    """A function of ExampleService, which the module only has when it is run as a program: the class is taken out of its text"""
    def op(w):
        body = next(x for x in ast.parse(open(V.__file__).read()).body if isinstance(x, ast.If)).body
        space = {"datetime": types.SimpleNamespace(datetime=types.SimpleNamespace(now=w.fn("datetime.datetime.now", thing)))}
        exec(compile(ast.Module([x for x in body if isinstance(x, ast.ClassDef)], []), V.__file__, "exec"), space)
        c = space["ExampleService"]
        return [], c().getData if name == "getData" else c.currentTime.getCurrentTime, [], []
    return op


H = "SimpleXMLRPCRequestHandler"
OPS |= {"accept": handler(H, "accept_encodings"), "pathValid": handler(H, "is_rpc_path_valid"), "report404": handler(H, "report_404"), "logRequest": handler(H, "log_request", defaults=[("code", thing), ("size", thing)]), "decodeContent": handler(H, "decode_request_content", one), "doPost": handler(H, "do_POST"),
        "serverInit": handler("SimpleXMLRPCServer", "__init__", one, SERVE, {}, BASIC, empty=True), "pathsInit": handler("MultiPathXMLRPCServer", "__init__", one, SERVE, {}, BASIC, empty=True), "docServerInit": handler("DocXMLRPCServer", "__init__", one, SERVE, {}, BASIC, empty=True),
        "addDispatcher": handler("MultiPathXMLRPCServer", "add_dispatcher", lambda w: [way(w), tool(w)], has=PATHS), "getDispatcher": handler("MultiPathXMLRPCServer", "get_dispatcher", lambda w: [way(w)], has=PATHS),
        "pathsMarshaled": handler("MultiPathXMLRPCServer", "_marshaled_dispatch", one, [("dispatch_method", thing), ("path", way)], PATHS), "cgiInit": handler("CGIXMLRPCRequestHandler", "__init__", defaults=[SERVE[2], SERVE[3], SERVE[5]], has={}, names=BASIC, empty=True),
        "handleXmlrpc": handler("CGIXMLRPCRequestHandler", "handle_xmlrpc", one, has={}, names=BASIC), "handleGet": handler("CGIXMLRPCRequestHandler", "handle_get", has={}, names=BASIC), "handleRequest": handler("CGIXMLRPCRequestHandler", "handle_request", defaults=[("request_text", thing)], has={}, names=BASIC),
        "generatorInit": handler("XMLRPCDocGenerator", "__init__", has={}, names=BASIC, empty=True), "docCgiInit": handler("DocCGIXMLRPCRequestHandler", "__init__", has={}, names=BASIC, empty=True), "docCgiGet": handler("DocCGIXMLRPCRequestHandler", "handle_get", has={}, names=BASIC),
        "getCss": handler("DocXMLRPCRequestHandler", "_get_css", one, has={}, names=BASIC), "doGet": handler("DocXMLRPCRequestHandler", "do_GET"), "htmlPage": page, "getData": example("getData"), "currentTime": example("currentTime"),
        "setTitle": handler("XMLRPCDocGenerator", "set_server_title", one, has={}, names=BASIC), "setName": handler("XMLRPCDocGenerator", "set_server_name", one, has={}, names=BASIC), "setDocs": handler("XMLRPCDocGenerator", "set_server_documentation", one, has={}, names=BASIC)}

MARKS = ["http://", "https://", "ftp://", "http://a.b/c", "https://x.y", "https://é/_", "http://a/", "http:/", "://", "RFC", "RFC ", "RFC-", "RFC 12", "RFC0012", "RFC 12a", "RFC-0", "PEP 8", "PEP-0008", "PEP", "PEP 12345", "PEP \u0661\u0662", "self.", "self.x", "self.f(", "self.a.b(", "self", "f(", "f (", "a.b(", "a.b", "..", "a.", ".a", "(", ")", ".", ".", ",", " ", " ", " ", "\n", "x", "ab", "é", "²", "/", "_", "1", "12", "-", "\u3000", "\xa0", '"', "&", "<", "'"]
SHOWN = ["", "", "<b>", "é&amp;", "T\n", 'a"b"']


class Doer(It):
    """A function that is given for escape: its answer is a text"""
    __call__ = method("call", lambda w: w.rng.choice(SHOWN))


def page_part(w):
    """What a method that writes HTML gives: a text, or now and then an object, None or a number; str() of a container would be a call of the model"""
    r = w.rng
    return r.choice(SHOWN) if r.random() < .8 else It(w) if r.random() < .6 else r.choice([None, True, 5, 10 ** 4300])


def for_percent(*tuples):
    """... or a tuple, which % takes for its arguments"""
    return lambda w: w.rng.choice([*tuples, ("a",), ("a", "b"), (None,), Group(w, "a"), Group(w)]) if w.rng.random() < .08 else page_part(w)


def html_doc(w, **gives):
    """A ServerHTMLDoc whose methods are calls, but not the one that runs, which is taken from the class"""
    h = V.ServerHTMLDoc.__new__(type("Html", (V.ServerHTMLDoc,), {n: (lambda n: lambda self, *a, **k: w.call("self." + n, a, k, gives.get(n, page_part)))(n) for n in ("escape", "namelink", "heading", "markup", "docroutine", "bigsection")}))
    h.preformat = M.Function("self.preformat")
    return h


def is_tuple(w):
    return lambda x, c: w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .5) if issubclass(type(x), P.Obj) else isinstance(x, c)


def keyword(w, defaults):
    """Each parameter with a default is left out now and then"""
    left = [None if w.rng.random() < .4 else [g(w)] for _, g in defaults]
    return left, {n: x[0] for (n, _), x in zip(defaults, left) if x}


def context(w):
    return w.rng.choice([{}, {"a": "#-a"}, {"f": "#-f", "x": 1}, None, It(w)])


class Held(It):
    """An object that a pattern of texts is given; the state has the name of its type"""

    def __init__(self, w):
        super().__init__(w)
        w.more.append(["type of %d" % self.n, type(self).__name__])

    __buffer__ = lambda self, flags: memoryview(self.w.call("__buffer__", (self,), {}, lambda w: b"PEP 8"))


def op_markup(w):
    r = w.rng
    t = "".join(r.choice(MARKS) for _ in range(r.randrange(9)))
    if r.random() < .01:
        t += r.choice([" RFC ", " PEP-"]) + r.choice("019") * r.choice([4299, 4300, 4301, 5000])
    if r.random() < .04:
        t = r.choice([None, True, 5, [], ["a"], (), ("a",), {}, b"a", bytearray(b"a")]) if r.random() < .5 else Held(w) if r.random() < .3 else type(r.choice(["a" * 199, "a" * 201, "\xe9" * 101, "a" * 198 + "\u4e2d", "It"]), (Held,), {})(w)
    left, kw = keyword(w, [("escape", lambda w: Doer(w) if r.random() < .6 else r.choice([None, 0, "", False])), *((n, context) for n in ("funcs", "classes", "methods"))])
    show = lambda w: r.choice(SHOWN)
    h = html_doc(w, escape=show, namelink=show)
    return [t], lambda: V.ServerHTMLDoc.markup(h, t, **kw), [], left


def described(w):
    """A method as docserver has it: a function, or the pair of what the instance tells"""
    r = w.rng
    t = lambda: r.choice([None, None, "", "(a, b)", "Doc & text", "é"])
    return function(w) if r.random() < .5 else (t(), t()) if r.random() < .8 else r.choice([(), ("a",), ("a", "b", "c"), Group(w, "a", "b"), "a", [], None])


def op_docRoutine(w):
    r = w.rng
    part = lambda w: r.choice(TEXTS) if r.random() < .8 else It(w) if r.random() < .6 else r.choice(KNOWN)
    o, n = described(w) if r.random() < .8 else (It(w), thing(w)) if r.random() < .5 else thing(w), part(w)
    left, kw = keyword(w, [("mod", thing), ("funcs", context), ("classes", context), ("methods", context), ("cl", lambda w: Named(w) if r.random() < .6 else thing(w))])
    h = html_doc(w, markup=for_percent())

    def run():
        with patched(w), Patch((V, "isinstance", is_tuple(w)), (V, "signature", w.fn("signature", page_part))):
            return V.ServerHTMLDoc.docroutine(h, o, n, **kw)
    return [o, n], run, [], left


class Named(It):
    __name__ = property(lambda self: self.w.call(".__name__", (self,), {}, page_part))


def in_order(w):
    def f(x):
        x = list(x)
        return sorted(x, key=lambda p: p[0]) if all(type(k) is str for k, _ in x) else w.call("sorted", (x,), {}, lambda w: w.rng.sample(x, len(x)), [TypeError])
    return f


def op_docServer(w):
    r = w.rng
    key = lambda: k if type(k := name(w)) not in (list, dict, bytearray) else "a"
    m = {(r.choice(TEXTS) if r.random() < .8 else key()): described(w) for _ in range(r.randrange(5))} if r.random() < .95 else r.choice([None, 5, [], "a", ()])
    a = [r.choice(WORDS) if r.random() < .7 else thing(w), r.choice(WORDS) if r.random() < .7 else thing(w), m]
    h = html_doc(w, markup=for_percent(), escape=for_percent(()))

    def run():
        with patched(w), Patch((V, "sorted", in_order(w))):
            try:
                return V.ServerHTMLDoc.docserver(h, *a)
            except TypeError as e:
                if str(e).startswith("sequence item") and str(e).endswith("It found"):  # join, which has no hook, is told as a call that raised
                    w.log.append(["join", ["", val(e.__traceback__.tb_next.tb_frame.f_locals["contents"])], []])
                    w.script.append(["exc", [["TypeError", "Exception", "BaseException", "object"], str(e)], []])
                raise
    return a, run, [], []


class G(D):
    system_listMethods = lambda self: NOW[0].call("self.system_listMethods", (), {}, names)


G.__name__ = "XMLRPCDocGenerator"


def op_generate(w):
    r = w.rng
    fields = ["funcs", "instance", "server_name", "server_documentation", "server_title"]
    cl = M.subclass(w, G)
    o = cl.__new__(cl)
    for n in fields:
        if M.there(w, o, .97):
            setattr(o, n, (NEW["instance"] if n == "instance" and r.random() < .7 else function if n == "instance" else funcs if n == "funcs" else thing)(w))
    attrs = [["self.__class__.__name__", cl.__name__], *(["self." + n, val(v)] for n, v in vars(o).items())]
    if r.random() < .2:
        w.sets = [(o, "self.", [lambda w: (lambda n: (n, NEW.get(n, thing)(w)))(r.choice(fields))])]
    w.member, D.listed = name, False
    doc = lambda n: lambda self, *a: w.call("ServerHTMLDoc()." + n, a, {}, page_part)

    def run():
        with patched(w), Patch((V, "html", types.SimpleNamespace(escape=w.fn("html.escape", page_part))), (V, "ServerHTMLDoc", type("ServerHTMLDoc", (), {"docserver": doc("docserver"), "page": doc("page")}))):
            return V.XMLRPCDocGenerator.generate_html_documentation(o)
    return [], run, attrs, [], (o, fields)


OPS |= {"docMarkup": op_markup, "docRoutine": op_docRoutine, "docServer": op_docServer, "generate": op_generate}
WEIGHTS = {"docMarkup": 6, "docRoutine": 5, "docServer": 5, "generate": 6, "dispatch": 5, "methodHelp": 3, "listMethods": 4, "marshaled": 4, "multicall": 4, "resolve": 4, "listPublic": 2, "registerFunction": 2, "accept": 4, "pathValid": 4, "decodeContent": 3, "doPost": 9, "pathsMarshaled": 3, "handleRequest": 3, "doGet": 4, "getCss": 2, "htmlPage": 2, "getDispatcher": 2}


def gen_case(rng):
    op = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = NOW[0] = M.World(rng)
    w.op, w.before = op, None
    M.start(w)
    M.MADE[0] = False
    bad, w.bad, w.ends = w.bad, 0, rng.choice([.3, .5])
    args, run, attrs, left, *holder = OPS[op](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left]
    attrs, w.more = attrs + [x for e in w.script for x in e[2]] + w.more, []  # what the state has of the objects that were made
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = bad, True, True
    sys.set_int_max_str_digits(4300)  # its usual value; without a limit elsewhere, for the JSON of the cases
    try:
        r = ["ok", val(run())]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0  # the text of a KeyError is the repr of the key, which is only asked for here
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    names, now = w.ends_of()
    for o, fields in holder:
        if w.before is not None:
            names += ["the dict self.funcs", "the dict self.dispatchers"]
            now += [[{"m": "a new dict"}] if dict(renewed(w, o)).get(n) else None for n in ("funcs", "dispatchers")]
        names += ["self." + n for n in fields]
        now += [[val(getattr(o, n))] if n in vars(o) else None for n in fields]
    return {"mod": "textlibs", "fn": "xs.run", "op": op, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [r, w.log, now]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
