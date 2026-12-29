"""Differential test of the second half of Lib/http/server.py: the colours of the log, SimpleHTTPRequestHandler, HTTPServer, HTTPSServer and the functions of the module.

    python3 difftest/textlibs_http_files.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_http_server.py. os, posixpath, urllib, html, shutil, mimetypes, email, datetime, io, socketserver, socket, ssl, pwd, argparse and open are calls of the outside, which give
what the test makes: no file is read, no socket is opened and no server is started.
"""

import argparse
import builtins
import http.server as H
import struct
import sys
import types
import warnings

import common
import textlibs_http_server as B
import textlibs_smtplib as L
import textlibs_unittest as U
from textlibs_http_server import ARG, Handler, World
from textlibs_pdbout import Left, Patch, given
from textlibs_smtplib import Ctx, Each, Token, X, meth, texts
from textlibs_unittest import boolish

BASE, SIMPLE, K, NS = H.BaseHTTPRequestHandler, H.SimpleHTTPRequestHandler, L.K, types.SimpleNamespace
TABLE = BASE._control_char_table
OPS, WEIGHTS = {}, {}
UTC = Token("datetime.timezone.utc")
before = U.val


class Named(X):
    """An object that stands for something of a module, known by its name"""

    def __init__(self, w, name, gives={}, ret=None):
        super().__init__(w, gives, ret)
        self.__dict__["called"] = name


def val(x):
    if isinstance(x, Named):
        return {"m": object.__getattribute__(x, "__dict__")["called"]}
    if type(x) in (float, Flt):
        return {"d": [{"m": "float"}, {"i": struct.unpack("<Q", struct.pack("<d", x))[0]}]}
    if x is TABLE:
        return {"m": "BaseHTTPRequestHandler._control_char_table"}
    if type(x) is slice:
        return {"m": repr(x)}
    return before(x)


U.val = U.P.val = B.val = val
X.__le__ = L.binary("<=")
TEXT = ["a", "é", "", "\ud800", "\udce9x", "x\udcff\ud800\udc80\udc7f", "a.b", "€", "\U0001f600", "A", "b"]


def text(w):
    return w.rng.choice(TEXT)


class Flt(float):
    """A float; its text is asked of the outside, as that of an object is."""
    __str__ = lambda self: self.w.call("str", (self,), {}, text)
    __repr__ = lambda self: self.w.call("repr", (self,), {}, text)
    __format__ = lambda self, spec: self.w.call("format", (self,), {}, text)


Flt.__name__ = Flt.__qualname__ = "float"
Flt.__module__ = "builtins"


def a_float(w):
    return U.with_w(Flt(w.rng.choice([0.0, -0.0, 1.0, 5.0, 2.5, -2.5, -0.5, 404.0, 499.9, 500.5, 1e22, -1e300, float("nan"), float("inf"), -float("inf")])), w)


def loose(w):
    """Mostly a text"""
    return w.rng.choice([text(w)] * 9 + [X(w), 5, None])


class Said(L.K.Texts):
    """An instance of a subclass of str whose str() and repr() are asked"""
    __str__ = lambda self: self.w.call("str", (self,), {}, text)
    __repr__ = lambda self: self.w.call("repr", (self,), {}, text)
    __format__ = lambda self, spec: self.w.call("format", (self,), {}, text)


Said.__name__ = "Texts"


def op(name, f, *fixed, left=(), weight=1, gives={}, outside=lambda w: Patch(), some={}, self_=None, bad=(0, 0, .02, .02, .1)):
    """fixed are functions that make the arguments; self_ makes the object that the method gets, None is for a function without one."""
    def run_op(w):
        w.bad = w.rng.choice(bad)
        o = [] if self_ is None else [self_(w, {**B.ATTRS, **gives})]
        a = [g(w) for g in fixed]
        l, call = given(w, *left, some=lambda w, n: some[n](w))

        def run():
            with outside(w):
                return w.born(call(f(w) if getattr(f, "of_world", False) else f, *o, *a))
        return Left([*o, *a], *l), None, [], run, []
    OPS[name], WEIGHTS[name] = run_op, weight


def of_world(f):
    f.of_world = True
    return f


# ---- the log
def theme(w):
    return X(w, {n: lambda w: w.rng.choice(["<%s>" % w.rng.randrange(9), "", loose(w)]) for n in ("path", "reset", "size", "error", "timestamp", "status_ok", "status_redirect", "status_client_error", "status_server_error", "status_informational")})


def request_line(w):
    r = w.rng
    ws = [r.choice(["GET", "a\\b", "\x01", "\x7f\x80\x9f", "é", "/x", "\xad", "HTTP/1.1"]) for _ in range(r.choice([3, 3, 3, 3, 0, 1, 2, 4]))]
    blank = lambda: r.choice([" ", " ", " ", "  ", "\t", "\n", "\xa0", "\u3000 ", "\x85", "\x1f"])
    return r.choice(["", " ", "\u2003"]) + "".join(x + blank() for x in ws[:-1]) + "".join(ws[-1:]) + r.choice(["", "", " ", "\xa0"])


def translated(w):
    """What a line that is no text gives: mostly an object with a split() of its own"""
    r = w.rng
    part = lambda: r.choice([loose(w), text(w), X(w), a_float(w)])
    return r.choice([None, 5, X(w), *[X(w, {"split": meth(lambda w: r.choice([seq3(w, *(part() for _ in range(r.choice([3, 3, 3, 3, 2, 4])))), "abc", "ab", None, 5, X(w)]))})] * 6])


def seq3(w, *l):
    return w.rng.choice([tuple(l), U.lis(w, *l)])


def line(w):
    return w.rng.choice([request_line(w)] * 9 + [None, 5, X(w, {"translate": meth(lambda w: request_line(w))}), X(w, {"translate": meth(translated)})])


TABLES = {"_control_char_table": lambda w: TABLE, "requestline": line}


def codes(w):
    r = w.rng
    return r.choice([200, 299, 300, 301, 399, 400, 404, 499, 500, 503, 199, 100, 0, -1, 10 ** 4300, True, None, "200", " 404 ", "5_00", "x", "", "-", "٣٠٠", "9" * 4301, "-1", X(w), X(w), a_float(w), a_float(w), a_float(w), *[r.choice(list(H.HTTPStatus))] * 3])


def an_int(w):
    def f(v):
        if v is None or type(v) in (int, bool, str, Flt, H.HTTPStatus):
            return int(v)
        return w.call("int", (v,), {}, lambda w: w.rng.choice([200, 300, 404, 500, 100]), [TypeError, ValueError])
    return f


op("colorize", BASE._colorize_request, codes, lambda w: w.rng.choice([5, "-", None, X(w), 10 ** 4300]), theme, self_=Handler, gives=TABLES, outside=lambda w: Patch((H, "int", an_int(w))), weight=5)


def fmt(w):
    r = w.rng
    return r.choice(["".join(r.choice(["%s", "%s", "%r", "%d", "%%", "a", "\n", "\\", "\x9b", "\xa0", "é", " "]) for _ in range(r.randrange(5)))] * 9 + ['"%s" %s %s', "code %d, message %s", None, 5, X(w), X(w)])


def values(w):
    r = w.rng
    return tuple(r.choice([w.some(), "x", 5, a_float(w), "\x1b[0m", L.K.kinded(X, w), Said(w, "a"), *[r.choice(list(H.HTTPStatus))] * (r.random() < .2)]) for _ in range(r.choice([0, 1, 1, 2, 2, 3])))


def log_info(w):
    r = w.rng
    return r.choice([None] * 6 + [("200", "-"), ("200", "-"), (404, 5), (), U.lis(w, 5, None), "ab", "", 5, True, Each(w)])


X.__mod__ = L.binary("%")
op("logMessage", lambda o, f, a: BASE.log_message(o, f, *a), fmt, values, self_=Handler, weight=6, gives={**TABLES, "_log_request_info": log_info, "_log_is_error": boolish, "_colorize_request": meth(loose), "address_string": meth(loose), "log_date_time_string": meth(loose)},
   outside=lambda w: Patch((H, "sys", Named(w, "sys", {"stderr": lambda w: X(w, {"write": meth()})})), (H, "_colorize", NS(get_theme=w.fn("_colorize.get_theme", lambda w: X(w, {"http_server": theme}))))))


# ---- SimpleHTTPRequestHandler
class Simple(Handler, SIMPLE):
    pass


Simple.__name__ = "AnObject"


def files(w):
    return X(w, {n: meth() for n in ("close", "write", "seek", "read")} | {"fileno": meth(lambda w: 7)})


maybe_file = meth(lambda w: w.rng.choice([None, files(w), files(w), files(w), files(w), False, 0, "", "x", 5]))


def simple_init(w):
    w.bad = w.rng.choice((0, .02, .1))
    o, a, k = Simple(w, B.ATTRS), tuple(w.some() for _ in range(w.rng.randrange(4))), {k: w.some() for k in ("a", "server") if w.rng.random() < .2}
    d, e = w.rng.choice([L.LEFT, L.LEFT, None, "/d", "", X(w), 5]), w.rng.choice([L.LEFT, None, U.lis(w), X(w)])

    def run():
        with Patch((H, "os", NS(getcwd=w.fn("os.getcwd", text, [FileNotFoundError]), fspath=w.fn("os.fspath", text, [TypeError]))), (BASE, "__init__", lambda *a, **k: w.call("super().__init__", a, k))):
            return SIMPLE.__init__(o, *a, **{n: v for n, v in (("directory", d), ("extra_response_headers", e)) if v is not L.LEFT}, **k)
    return Left([o, a, k], d, e), None, [], run, []


OPS["simpleInit"], WEIGHTS["simpleInit"] = simple_init, 1
op("doGet", SIMPLE.do_GET, self_=Handler, gives={"send_head": maybe_file, "copyfile": meth(), "wfile": files})
op("doHead", SIMPLE.do_HEAD, self_=Handler, gives={"send_head": maybe_file}, weight=.6)
op("copyfile", SIMPLE.copyfile, lambda w: w.some(), lambda w: w.some(), self_=Handler, outside=lambda w: Patch((H, "shutil", NS(copyfileobj=w.fn("shutil.copyfileobj")))), weight=.4)


def header_name(w):
    r = w.rng
    low = X(w, {"lower": meth(lambda w: w.rng.choice(["server", "x", 5, None, U.lis(w), {}, bytearray(b"a"), (1, U.lis(w)), K.Texts(w, "x"), K.bad_hash(X, w), K.bad_hash(X, w), X(w), ("x",), True, 1, 1.0, 0, -0.0, 2.5, (1,), (True,), (1.0, "x"), (1, "x"), ((1,), 0), ((True,), False), b"x", K.kinded(X, w)]))})
    return r.choice([r.choice(["Server", "server", "Date", "X", "x", "\u0130", ""])] * 10 + [low] * 8 + [None, 5])


def pair(w):
    r = w.rng
    a, b = header_name(w), loose(w)
    return r.choice([(a, b)] * 12 + [U.lis(w, a, b)] * 6 + ["ab", "Xy", "a", "abc", (a,), (a, b, b), U.lis(w, a), 5, None, Each(w)])


def pairs(w):
    r = w.rng
    l = [pair(w) for _ in range(r.randrange(4))]
    return r.choice([tuple(l), U.lis(w, *l), U.lis(w, *l), U.lis(w, *l), None if r.random() < .3 else tuple(l), 5 if r.random() < .2 else tuple(l)])


op("sendExtra", SIMPLE._send_extra_response_headers, self_=Handler, gives={"extra_response_headers": pairs, "_default_response_headers": pairs}, weight=6)


def path(w):
    return w.rng.choice(["/", "/a", "/a/b.x", "a?b#c", "#", "?", "/a#b?c", "//", "", "/é%20", "a/", "/a/?x/", loose(w)])


def splitting(w):
    """An object with the methods that a path is asked for"""
    return X(w, {"split": meth(lambda w: w.rng.choice([("a", "b"), (X(w),), (), "xy", None, X(w, items=text)])), "endswith": meth(boolish), "startswith": meth(boolish)})


def any_path(w):
    return w.rng.choice([path(w)] * 12 + [splitting(w), None, 5])


UNQUOTE = lambda w: w.fn("urllib.parse.unquote", lambda w: w.rng.choice([path(w)] * 9 + [splitting(w), 5]), [UnicodeDecodeError, UnicodeDecodeError, ValueError, TypeError])


def words(w):
    r = w.rng
    return "/".join(r.choice(["a", "b", "", ".", "..", "...", "é", "C:x"]) for _ in range(r.randrange(6)))


op("translatePath", SIMPLE.translate_path, any_path, self_=Handler, gives={"directory": lambda w: w.rng.choice(["/d", "", X(w), None])}, weight=4,
   outside=lambda w: Patch((H, "urllib", NS(parse=NS(unquote=UNQUOTE(w)))), (H, "posixpath", NS(normpath=w.fn("posixpath.normpath", words))),
                           (H, "os", NS(curdir=".", pardir="..", path=NS(dirname=w.fn("os.path.dirname", lambda w: w.rng.choice(["", "", "", "", "C:", None, X(w)])), join=w.fn("os.path.join", lambda w: w.rng.choice(["/d/a", "/d", X(w), 5, None])))))))


def odd_pair(*gives):
    def give(w):
        a = [g(w) for g in gives]
        return w.rng.choice([tuple(a)] * 20 + ["ab", "a", (), tuple(a) + (1,), None, 5, U.lis(w, *a), Each(w)])
    return give


op("guessType", SIMPLE.guess_type, any_path, self_=Handler, gives={"extensions_map": lambda w: w.rng.choice([X(w, items=loose)] * 12 + [None, 5]), "default_content_type": loose}, weight=3,
   outside=lambda w: Patch((H, "posixpath", NS(splitext=w.fn("posixpath.splitext", odd_pair(text, lambda w: w.rng.choice([".gz", ".Z", ".TXT", "", loose(w)]))))), (H, "mimetypes", NS(guess_file_type=w.fn("mimetypes.guess_file_type", odd_pair(lambda w: w.rng.choice([None, "text/html", "", X(w)]), text))))))

NAMES = ["a", "B", "b", "A", "é", "É", "_", "Ab", "aB", "AB", "", "\u0130", "\udce9", "\ud800", "<&>", "z"]
OSX = [OSError, FileNotFoundError, PermissionError, ValueError]
op("listDirectory", SIMPLE.list_directory, lambda w: w.rng.choice(["/d/", "", X(w), None]), self_=Handler, gives={"path": any_path, "_send_extra_response_headers": meth(), "send_response": meth()}, weight=5,
   outside=lambda w: Patch((H, "os", NS(listdir=w.fn("os.listdir", lambda w: [w.rng.choice(NAMES) for _ in range(w.rng.randrange(6))], OSX), path=NS(isdir=w.fn("os.path.isdir", boolish), islink=w.fn("os.path.islink", boolish), join=w.fn("os.path.join", text)))),
                           (H, "urllib", NS(parse=NS(unquote=UNQUOTE(w), quote=w.fn("urllib.parse.quote", loose)))), (H, "html", NS(escape=w.fn("html.escape", loose))), (H, "io", NS(BytesIO=w.fn("io.BytesIO", files))), (H, "sys", NS(getfilesystemencoding=w.fn("sys.getfilesystemencoding", lambda w: "utf-8")))),
   bad=(0, 0, 0, .01, .05))


def zone(w):
    return w.rng.choice([None, UTC, UTC, UTC, X(w)])


def date(w):
    return X(w, {"tzinfo": zone, "replace": lambda w: X(w, {}, date)})


def split_url(w):
    return X(w, {"path": lambda w: w.rng.choice(["/a", "/a/", "/a%2f", "/a%2F", "/%2", "", "/", splitting(w), None])}, items=lambda w: w.rng.choice(["http", "", "/a", loose(w)]))


op("sendHead", SIMPLE.send_head, self_=Handler, weight=14, bad=(0, 0, 0, .01, .05),
   gives={"path": any_path, "translate_path": meth(lambda w: w.rng.choice(["/d/a", "/d/a", "/d/a/", "", splitting(w), None if w.rng.random() < .2 else "/d/b"])), "index_pages": lambda w: w.rng.choice([("index.html", "index.htm")] * 6 + [(), None, 5, "ab", (X(w), 5), U.lis(w, "x"), Each(w)]),
          "list_directory": maybe_file, "guess_type": meth(loose), "send_response": meth(), "_send_extra_response_headers": meth(), "headers": lambda w: w.rng.choice([X(w, items=loose)] * 15 + [None, "If-Modified-Since", 5])},
   outside=lambda w: Patch((H, "os", NS(fstat=w.fn("os.fstat", lambda w: w.rng.choice(["abcdefgh", "ab", "", None, 5]) if w.rng.random() < .1 else X(w, {"st_mtime": lambda w: w.rng.choice([5, 0, X(w)])}, items=lambda w: w.rng.choice([0, 12, 10 ** 4300, X(w)])), OSX), path=NS(isdir=w.fn("os.path.isdir", boolish), isfile=w.fn("os.path.isfile", boolish), join=w.fn("os.path.join", lambda w: w.rng.choice(["/d/a/index.html", "/d/x/", X(w, {"endswith": meth(boolish)})]))))),
                           (H, "urllib", NS(parse=NS(urlsplit=w.fn("urllib.parse.urlsplit", split_url, [ValueError]), urlunsplit=w.fn("urllib.parse.urlunsplit", loose)))), (H, "open", w.fn("open", files, OSX)),
                           (H, "email", NS(utils=NS(parsedate_to_datetime=w.fn("email.utils.parsedate_to_datetime", lambda w: w.rng.choice([date(w)] * 20 + [None]), [ValueError, TypeError, IndexError, OverflowError, KeyError])))),
                           (H, "datetime", NS(timezone=NS(utc=UTC), datetime=NS(fromtimestamp=w.fn("datetime.datetime.fromtimestamp", date, [OverflowError, OSError, ValueError]))))))


# ---- the servers
class Tls(Handler, H.HTTPSServer):
    pass


Tls.__name__ = "AnObject"


def importing(w, name, give):
    """Patch for `import name` in a function"""
    real = builtins.__import__
    return builtins, "__import__", lambda n, *a, **k: w.call("import", (n,), {}, give, [ImportError, ModuleNotFoundError]) if n == name else real(n, *a, **k)


op("serverBind", H.HTTPServer.server_bind, self_=Handler, gives={"server_address": lambda w: w.rng.choice([("h", 80), ("::", 80, 0, 0), ("a",), (), "ab", "abc", "a", None, 5, U.lis(w, "h", 1), U.lis(w, "h", 1), X(w, items=odd_pair(text, lambda w: 80)), X(w, items=odd_pair(text, lambda w: 80))])}, weight=2,
   outside=lambda w: Patch((H, "socketserver", NS(TCPServer=NS(server_bind=w.fn("socketserver.TCPServer.server_bind", None, [OSError])))), (H, "socket", NS(getfqdn=w.fn("socket.getfqdn", text)))))


def https_init(w):
    w.bad = w.rng.choice((0, 0, .02, .1))
    o, a = Tls(w, {}), [w.some() for _ in range(3)]
    l = [w.some() if w.rng.random() < .5 else L.LEFT for _ in range(4)]

    def run():
        k = {n: v for n, v in zip(("bind_and_activate", "keyfile", "password", "alpn_protocols"), l) if v is not L.LEFT}
        first = [k.pop("bind_and_activate")] if "bind_and_activate" in k and w.rng.random() < .5 else []
        with Patch(importing(w, "ssl", X), (H.HTTPServer, "__init__", lambda *a, **k: w.call("super().__init__", a, k))):
            return H.HTTPSServer.__init__(o, a[0], a[1], *first, certfile=a[2], **k)
    return Left([o, *a], *l), None, [], run, []


OPS["httpsInit"], WEIGHTS["httpsInit"] = https_init, 2
op("serverActivate", H.HTTPSServer.server_activate, self_=Tls, gives={"_create_context": meth(lambda w: X(w, {"wrap_socket": meth()}))}, outside=lambda w: Patch((H.HTTPServer, "server_activate", lambda *a, **k: w.call("super().server_activate", a, k))))
op("createContext", H.HTTPSServer._create_context, self_=Handler, gives={"ssl": lambda w: X(w, {"create_default_context": meth(lambda w: X(w, {"load_cert_chain": meth(), "set_alpn_protocols": meth()})), "Purpose": X})})


# ---- the functions
def nobody_uid(w):
    r = w.rng
    w.bad = r.choice((0, 0, .02, .1))
    v = r.choice([None, None, None, None, 0, 65534, X(w), "", "x"])
    third = lambda w: r.choice([1, 65534, -2, 0, 7])
    entry = lambda w: r.choice([X(w, items=third)] * 20 + [None, 5, "ab", ""])
    old = H.nobody

    def start():
        H.nobody = v
        with Patch(importing(w, "pwd", lambda w: X(w, {"getpwnam": meth(lambda w: w.rng.choice(["ab", "abc", ""]) if r.random() < .15 else X(w, items=lambda w: w.rng.choice([5, 0, X(w)]))) if r.random() < .4 else lambda w: Fails(w), "getpwall": meth(lambda w: r.choice([tuple(entry(w) for _ in range(r.randrange(4))), U.lis(w, entry(w), entry(w)), None, 5]))}))):
            return H.nobody_uid()
    w.after = [lambda: setattr(H, "nobody", old)]
    return Left([]), None, [], start, [["server.nobody", val(v)]], [("server.", H, "nobody")]


class Fails(X):
    """A function that mostly raises KeyError"""

    def __call__(self, /, *a, **k):
        old, self.w.bad = self.w.bad, .8
        try:
            return self.w.call("()", (self, *a), k, X, [KeyError, KeyError, KeyError])
        finally:
            self.w.bad = old


Fails.__name__ = "AnObject"
OPS["nobodyUid"], WEIGHTS["nobodyUid"] = nobody_uid, 2
op("executable", H.executable, lambda w: w.some(), outside=lambda w: Patch((H, "os", NS(X_OK=Token("os.X_OK"), access=w.fn("os.access", boolish, [TypeError])))), weight=.3)


def info(w):
    r = w.rng
    a = [w.some(), 1, 6, "", w.some()]
    return r.choice([tuple(a)] * 9 + [tuple(a[:4]), tuple(a) + (1,), "abcde", "ab", "abcdef", (), None, 5, U.lis(w, *a), U.lis(w, *a), U.lis(w, *a[:3]), Each(w)])


op("bestFamily", lambda a: H._get_best_family(*a), lambda w: tuple(w.some() for _ in range(w.rng.choice([2, 2, 1, 0, 3]))), weight=1.5,
   outside=lambda w: Patch((H, "socket", NS(SOCK_STREAM=Token("socket.SOCK_STREAM"), AI_PASSIVE=Token("socket.AI_PASSIVE"), getaddrinfo=w.fn("socket.getaddrinfo", lambda w: w.rng.choice([U.lis(w, info(w), info(w)), U.lis(w, info(w)), U.lis(w, info(w)), (info(w),), U.lis(w), (), "a", None, 5]), [OSError])))))


@of_world
def make_server(w):
    return with_names(w, H._make_server)


def with_names(w, f):
    """The function with objects in the place of the classes that are its defaults"""
    d = tuple(Named(w, v.__name__) if isinstance(v, type) else v for v in f.__defaults__)
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, d, f.__closure__)


SOME = {**dict.fromkeys(("HandlerClass", "ServerClass"), lambda w: w.rng.choice([X(w)] * 9 + [None])), "protocol": loose, "port": lambda w: w.rng.choice([0, 80, None, X(w)]), "bind": loose, "content_type": loose, "default_content_type": loose, "tls_cert": boolish, "tls_key": loose, "tls_password": loose}
op("makeServer", make_server, left=("HandlerClass", "ServerClass", "protocol", "port", "bind", "tls_cert", "tls_key", "tls_password", "default_content_type"), some=SOME, weight=2,
   outside=lambda w: Patch((H, "_get_best_family", w.fn("_get_best_family", odd_pair(lambda w: 2, lambda w: w.some())))))


@of_world
def test_server(w):
    return with_names(w, H.test)


class Serves(X):
    """Its calls are often ended by Ctrl-C"""

    def __call__(self, /, *a, **k):
        old, self.w.bad = self.w.bad, .7
        try:
            return self.w.call("()", (self, *a), k, None, [KeyboardInterrupt])
        finally:
            self.w.bad = old


Serves.__name__ = "AnObject"


class Server(Ctx):
    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([None, 5, *[X(w, {"serve_forever": lambda w: Serves(w), "socket": lambda w: X(w, {"getsockname": meth(lambda w: w.rng.choice([("h", 80), ("h", 80), ("::", 80, 0, 0), ("::1", X(w)), (X(w), 1), (5, 1), (None, 1), "ab", (), None, U.lis(w, "h:", 1)]))})})] * 20]))


Server.__name__ = "AnObject"
op("testServer", test_server, left=("HandlerClass", "ServerClass", "protocol", "port", "bind", "content_type", "tls_cert", "tls_key", "tls_password"), some=SOME, weight=4,
   outside=lambda w: Patch((H, "_make_server", w.fn("_make_server", lambda w: Server(w))), (H, "_colorize", NS(get_theme=w.fn("_colorize.get_theme", lambda w: X(w, {"http_server": lambda w: X(w, {n: loose for n in ("serving", "url", "reset")})})))), (H, "print", w.fn("print")), (H, "sys", NS(exit=w.fn("sys.exit", None, [SystemExit])))))


class File(Ctx):
    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([None, *[X(w, {"read": meth(lambda w: w.rng.choice([" p\n", "", "\u3000a b\x85", "x", X(w, {"strip": meth()}), None]))})] * 20]))


File.__name__ = "AnObject"


def arguments(w):
    return X(w, {n: loose for n in ("port", "bind", "protocol", "content_type", "directory", "header")} | {"tls_cert": boolish, "tls_key": boolish, "tls_password_file": lambda w: w.rng.choice(["/p", boolish(w)])})


op("httpMain", H._main, left=("args",), some={"args": lambda w: w.rng.choice([None, U.lis(w, "80"), X(w)])}, weight=5, bad=(0, 0, 0, .01, .04, .1),
   outside=lambda w: Patch((argparse, "ArgumentParser", w.fn("argparse.ArgumentParser", lambda w: X(w, {"add_argument": meth(), "error": meth(), "parse_args": meth(arguments)}))), (H, "os", NS(getcwd=w.fn("os.getcwd", text, [OSError]))), (H, "open", w.fn("open", File, OSX)), (H, "test", w.fn("test"))))


class Later:
    """The arguments of _main, whose attributes are those of an object of the case"""
    target = NS(port=1, bind=None, protocol="", content_type="", tls_cert=None, tls_key=None, tls_password_file=None)

    def __getattr__(self, n):
        return getattr(Later.target, n)


def local_class(tls):
    """The class that _main makes for the server"""
    got = {}
    old, Later.target = Later.target, NS(**{**vars(Later.target), "tls_cert": tls})
    with Patch((argparse, "ArgumentParser", lambda: NS(add_argument=lambda *a, **k: None, parse_args=lambda a: Later())), (H, "test", lambda **k: got.update(k))):
        H._main([])
    Later.target = old
    c = got["ServerClass"]
    assert [k.__name__ for k in c.__mro__[:3]] == ["HTTPSDualStackServer" if tls else "HTTPDualStackServer", "DualStackServerMixin", "ThreadingHTTPSServer" if tls else "ThreadingHTTPServer"]
    return type("AnObject", (Handler, c), {})


LOCAL = [local_class(None), local_class("c")]
local = lambda w, gives: w.rng.choice(LOCAL)(w, gives)
mixin = lambda o: next(k for k in type(o).__mro__ if k.__name__ == "DualStackServerMixin")
op("mixinBind", lambda o: mixin(o).server_bind(o), self_=local, gives={"socket": lambda w: X(w, {"setsockopt": meth()})}, bad=(0, .1, .3),
   outside=lambda w: Patch((H, "socket", NS(IPPROTO_IPV6=Token("socket.IPPROTO_IPV6"), IPV6_V6ONLY=Token("socket.IPV6_V6ONLY"))), (H.HTTPServer, "server_bind", lambda *a, **k: w.call("super().server_bind", a, k))))


def finish_request(w):
    w.bad = w.rng.choice((0, .05, .1))
    args, o, a = arguments(w), local(w, {"RequestHandlerClass": meth()}), [w.some(), w.some()]
    f = mixin(o).finish_request

    def run():
        Later.target = args
        return f(o, *a)
    return Left([args, o, *a]), None, [], run, []


OPS["finishRequest"], WEIGHTS["finishRequest"] = finish_request, .6
op("moduleAttr", H.__getattr__, lambda w: w.rng.choice(["__version__", "__version__", "version", "é'", "", X(w), X(w), None, 5]), outside=lambda w: Patch((warnings, "_deprecated", w.fn("warnings._deprecated", None, [DeprecationWarning]))), weight=.7)

U.OPS.clear()
U.OPS.update(OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(WEIGHTS)
U.P.EXC += [KeyboardInterrupt] * 2 + [OSError] * 3


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "httpd.run"
    return c


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
