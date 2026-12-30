"""Differential test of Lib/wsgiref/handlers.py.

    python3 difftest/textlibs_wsgiref.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_tracemalloc.py: each function runs as it is with objects of the test, whose attributes, methods and operators the outside gives. No server is started.
"""

import sys
import types
from wsgiref import handlers as H

import common
import textlibs_http_files as F
import textlibs_smtplib as L
import textlibs_socket as S
import textlibs_tracemalloc as M
import textlibs_unittest as U
from textlibs_fileinput import Deaf
from textlibs_pdbout import LEFT, Patch
from textlibs_smtplib import meth
from textlibs_tracemalloc import X
from textlibs_unittest import boolish

NS = types.SimpleNamespace
F.OPS.clear()
F.WEIGHTS.clear()
P, K, B, C, G = U.P, F.L.K, H.BaseHandler, H.SimpleHandler, H.CGIHandler
some = lambda w: w.some()
flt = lambda w, x: U.with_w(F.Flt(x), w)
before = U.val


def val(x):
    if type(x) is U.Lis and id(x) in U.NEW:
        return {"d": [{"i": U.NEW[id(x)][0]}, {"i": U.NEW[id(x)][1]}, [val(v) for v in x]]}
    return before(x)


U.val = U.P.val = F.B.val = M.val = val


class World(U.World):
    def named(self, x):
        """A list that the body made, by the number of the calls before it"""
        if isinstance(x, list) and id(x) not in U.NEW and id(x) not in self.mine:
            U.NEW[id(x)] = len(self.log), 0, x
        return x

    def born(self, x):
        return self.named(x) if type(x) is list else x

    def call(self, name, args=(), kw={}, give=None, exc=None):
        if self.op == "errorOut" and name == "sys.exc_info":
            self.before = len(self.log)
        if self.op == "errorOut" and name == "()":
            for x in args:
                if isinstance(x, list) and id(x) not in U.NEW and id(x) not in self.mine:       # the copy is made before sys.exc_info() is called
                    U.NEW[id(x)] = self.before, 0, x
        return super().call(name, args, kw, give, exc)


U.World = World
GONE = [ConnectionAbortedError, BrokenPipeError, ConnectionResetError, OSError, ValueError, KeyboardInterrupt]
P.EXC.extend([ConnectionResetError, NotImplementedError])
U.ERR.extend([AssertionError, NotImplementedError, *GONE])
# mostly an object, now and then a value that has no such method or item
thing = lambda **gives: lambda w: X(w, gives) if w.rng.random() < .93 else w.rng.choice([None, 5, True, "x"])
protocol = lambda w: w.rng.choice(["HTTP/1.0", "HTTP/0.9", "http/0.9", "Http/0.9", "", "\ufb01", "ß", None, 5, X(w, {"upper": meth(some)}), X(w, {"upper": meth(lambda w: "HTTP/0.9")}), b"HTTP/0.9"[:0].decode()])


class Env(X):
    """A dict of the outside"""

    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, protocol, [KeyError])


Env.__name__ = "AnObject"
env = lambda w: Env(w, {"copy": meth(env), "update": meth(), "setdefault": meth()}) if w.rng.random() < .95 else w.rng.choice([None, 5, "x"])
size = lambda w: w.rng.choice([0, 0, 5, 7, True, 10 ** 4300, -1, None, "x", flt(w, 2.5), flt(w, 1e300), X(w), X(w)])
results = lambda w: w.rng.choice([U.lis(w, b"a"), U.lis(w), U.lis(w, b"a", b"b"), (b"a",), (), "a", "ab", None, 5, True, *[X(w, {"close": meth()})] * 6])
heads = lambda w: w.rng.choice([U.lis(w, ("Content-Type", "text/plain")), U.lis(w), U.lis(w, 1, 2), (("a", "b"),), (), "ab", "", b"ab", None, 5, X(w), X(w), {}, {"a": "b"}, bytearray(b"ab"), bytearray(), F.Flt(1.5), True])


def headers(w):
    x = heads(w)
    w.mine[id(x)] = x       # so a list that is handed on as it is does not count as a new one
    return x


wrapper = lambda w: w.rng.choice([None, X(w), X(w), X(w), 5])
stream = thing(flush=meth(), write=meth())
ATTRS = {"environ": env, "os_environ": env, "base_env": some, "stdin": some, "stderr": some, "stdout": stream, "result": results, "headers": lambda w: w.rng.choice(["Content-Length", "x Content-Length", "x", *[thing(setdefault=meth())(w)] * 9]), "bytes_sent": size,
         "wsgi_file_wrapper": wrapper, "server_software": lambda w: w.rng.choice([None, "", "S/1", boolish(w)]), "error_headers": headers, "error_status": some, "error_body": some,
         **{n: boolish for n in ("headers_sent", "origin_server", "status")}, **{n: some for n in ("wsgi_version", "wsgi_run_once", "wsgi_multithread", "wsgi_multiprocess", "traceback_limit")},
         **{n: meth() for n in ("add_cgi_vars", "get_stdin", "get_scheme", "set_content_length", "cleanup_headers", "send_headers", "send_preamble", "_write", "_flush", "start_response", "log_exception", "error_output", "close")},
         "get_stderr": meth(stream), "client_is_modern": meth(boolish), "setup_environ": meth(None, GONE), "finish_response": meth(None, GONE), "handle_error": meth(None, GONE)}
BAD = (0, 0, .02, .05, .15, .3)


class Told(X):
    """A function or method that is called while an exception is being handled: what sys.exception() is then is written down with the call."""

    def __call__(self, /, *a, **k):
        return self.w.call("()", (self, *a), {**k, "sys.exception()": sys.exception()}, self.ret)


Told.__name__ = "AnObject"
ATTRS["handle_error"] = lambda w: w.rng.choice([None, 5, "x"]) if w.rng.random() < .03 else Told(w)


def me(w, gives={}):
    return X(w, {**ATTRS, **gives})


def outside(w):
    w.read = Deaf()
    trace = M.Class(w, "traceback")
    trace.print_exception = w.fn("print_exception")
    return Patch((H, "guess_scheme", w.fn("guess_scheme")), (H, "isinstance", w.fn("isinstance", boolish, [TypeError])), (H, "bytes", w.fn("bytes")) if w.op == "sendHeaders" else (H, "K_", 0), (H, "read_environ", w.fn("read_environ", (lambda w: X(w, {"get": meth(paths)})) if w.op == "iisInit" else None)),
                 (H, "sys", Sys(w)), (H, "BaseCGIHandler", NS(**{"__init__": w.fn("BaseCGIHandler.__init__")})), F.importing(w, "traceback", lambda w: trace),
                 (H, "is_hop_by_hop", w.fn("is_hop_by_hop", lambda w: w.rng.random() < .15)), (H, "time", NS(time=w.fn("time.time"))), (H, "format_date_time", w.fn("format_date_time", lambda w: w.rng.choice(["Mon", "é", "\u0100"]))),
                 *([Warn(w)] if w.op == "simpleWrite" else []))


def Warn(w):
    """`from warnings import warn`"""
    module = M.Class(w, "warnings")
    module.warn = w.fn("warn", None, [DeprecationWarning, ValueError])
    return F.importing(w, "warnings", lambda w: module)


class Sys:
    """The module sys: exc_info() is a function of the outside, and the streams are read."""

    def __init__(self, w):
        self.__dict__.update(w=w, exc_info=w.fn("sys.exc_info"))

    def __getattr__(self, n):
        return self.w.call("getattr", (M.Class(self.w, "sys"), n), {}, thing(buffer=some))


def op(name, f, *fixed, **k):
    def out(w):
        w.op = name
        return outside(w)
    F.op(name, f, *fixed, **{"outside": out, "bad": BAD, "self_": me, **k})


for f in (B._write, C._write)[:1]:
    op("absent", f, some, weight=.3)
for f in (B._flush, B.get_stdin, B.get_stderr, B.add_cgi_vars):
    op("absent" + f.__name__, f, weight=.2)
op("noSending", B.sendfile, weight=.2)
op("simpleInit", C.__init__, some, some, some, some, left=("multithread", "multiprocess"), some={n: some for n in ("multithread", "multiprocess")})
op("getStdin", C.get_stdin, weight=.3)
op("getStderr", C.get_stderr, weight=.3)
op("cgiVars", C.add_cgi_vars)
op("flushM", C._flush)
op("cgiInit", G.__init__, weight=2)
op("schemeM", B.get_scheme, weight=.5)
op("lengthM", B.set_content_length, weight=4)
op("cleanM", B.cleanup_headers, weight=2)
op("finishContent", B.finish_content, weight=2)
op("isFileM", B.result_is_file)
op("modernM", B.client_is_modern, weight=3)
op("sendHeaders", B.send_headers, weight=3)
op("runM", B.run, lambda w: X(w, {}, results) if w.rng.random() < .95 else None, weight=5)
op("setupM", B.setup_environ, weight=5, bad=(0, 0, 0, .02, .05))
op("writeM", B.write, lambda w: w.rng.choice([b"", b"a", b"abc", b"\xff" * 300, bytearray(b"a"), "a", None, 5, X(w), *[b"xy"] * 8]), weight=5, gives={"bytes_sent": lambda w: size(w) if w.rng.random() < .7 else S.odd(w)})
op("closeM", B.close, weight=4)
op("logM", B.log_exception, lambda w: w.rng.choice([(ValueError, 1, None)[1:] + (2,), (w.some(), w.some(), w.some()), (1, 2), (), None, 5, "abc", "ab", X(w), X(w)]), weight=4)
op("handleM", B.handle_error, weight=3)
op("errorOut", B.error_output, some, lambda w: X(w) if w.rng.random() < .95 else None, weight=4)


# The texts and the loops
def stop(x):
    x.w.bad = 1
    return x.w.call("next", (x,), {}, None, [StopIteration])


class Walk(X):
    """An iterator"""

    def __next__(self):
        w, old = self.w, self.w.bad
        w.bad = .03
        try:
            return w.call("next", (self,), {}, lambda w: w.rng.choice([b"a", b"", b"bc", None, X(w)]), [StopIteration] * 5 + [ValueError]) if w.rng.random() < .7 else stop(self)
        finally:
            w.bad = old


class Many(X):
    """A result with an __iter__ of its own"""

    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: Walk(w))


Walk.__name__ = Many.__name__ = "AnObject"
many = lambda w: Many(w, {"close": meth()})


def bodies(w):
    x = results(w) if w.rng.random() < .5 else many(w)
    return many(w) if type(x) is X else x


seldom = lambda ret=None: lambda w: X(w, {}, ret)
word = lambda w: w.rng.choice(["a", "X-Y", "", "é", "Connection", "x\ny"])
pairs = lambda w: w.rng.choice([(word(w), word(w))] * 9 + [U.lis(w, word(w), 5), (word(w),), (1, 2, 3), "ab", "abc", None, X(w)])
tables = lambda w: w.rng.choice([U.lis(w, *(pairs(w) for _ in range(w.rng.randrange(4))))] * 9 + [None, (), "ab", X(w), (("a", "b"),)])
same = lambda w: w.rng.choice(["a", "é", "5", None, X(w)])
statuses = lambda w: w.rng.choice(["200 OK", "200 OK", "200 OK", "404", "20", "", "200OK", "2x0 OK", "200\tOK", "\u0662\u0660\u0660 x", "\xb2\xb3\xb9 x", "\xbd00 x", "\u2160\u2161\u2162 x", "200\xa0OK", "200 \x7f", "200 \x80", "20\x00", "\x1f", "200 ", "\U0001f100\u2460\u0be7 z"])
shown = lambda w: w.rng.choice(["1.0", "200 OK", "é", "\u0100", "x\u0100\u0101", None, 5, 10 ** 4300, True, b"x", bytearray(b"\xe9"), flt(w, 1.0), X(w), F.Said(w, "x")])
one = lambda w: w.rng.choice([shown(w)] * 9 + [S.tup(w), S.tup(w, "a"), S.tup(w, "a", 1)])

plain = lambda x, w: X(w) if type(x) is F.Said else x       # the truth of a text of a subclass is not asked: a limit of the entry


def start(self, status, headers, active, exc=LEFT):
    a = () if exc is LEFT else (exc,)
    if active is None:
        return B.start_response(self, status, headers, *a)
    try:
        raise active
    except type(active):
        return B.start_response(self, status, headers, *a)


op("convertM", B._convert_string_type, lambda w: w.rng.choice(["x", "", None, 5, 10 ** 4300, True, b"a", bytearray(b"a"), flt(w, 1.0), X(w), K.Texts(w, "a"), U.lis(w, "a")]), lambda w: w.rng.choice(["Status", "Header name", "é"]), weight=2)
op("validM", B._validate_status, statuses, weight=3)
op("startM", start, some, tables, lambda w: w.rng.choice([None, P.make(ValueError, "é"), P.make(KeyError, "")]), left=("exc",), some={"exc": lambda w: w.rng.choice([None, (1, 2, 3), (), X(w), False])}, weight=6,
   gives={"headers": lambda w: w.rng.choice([None, None, None, X(w), ()]), "_convert_string_type": seldom(same), "_validate_status": meth(), "write": some}, bad=(0, 0, .02, .05))
op("preambleM", B.send_preamble, weight=8, gives={"http_version": shown, "status": one, "server_software": lambda w: w.rng.choice([plain(one(w), w), None, ""])}, bad=(0, 0, .02, .05))
op("needsM", H._needs_transcode, lambda w: "".join(w.rng.choice(["REDIRECT_", "REDIRECT_", "HTTP_", "SSL_", "HTTPS", "REMOTE_USER", "PATH_INFO", "x", "REDIRECT", ""]) for _ in range(w.rng.randrange(5))), self_=None, weight=3)
paths = lambda w: w.rng.choice(["", "/a", "/a/b", "/ab", "/a/", "a", "/é", "/"] + ["/a", "/a/b"] * 4)
ISS = H.IISCGIHandler
op("iisInit", ISS.__init__, weight=4, bad=(0, 0, .02, .05))
op("finishResponse", B.finish_response, weight=8, gives={"result": bodies, "result_is_file": seldom(lambda w: w.rng.random() < .3), "sendfile": meth(boolish), "write": seldom(), "finish_content": meth()}, bad=(0, 0, .02, .05))
op("simpleWrite", C._write, lambda w: w.rng.choice([b"", b"a", b"abc", b"abcdef", b"\0" * 9]), weight=8, gives={"stdout": lambda w: X(w, {"write": seldom(lambda w: w.rng.choice([None, 1, 1, 2, 3, 6, 0, -1, -2, True, 9] + ([flt(w, 1.0), flt(w, 3.0), "x", X(w), b"a"] if w.rng.random() < .2 else [])))})}, bad=(0, 0, .02, .05))

U.OPS.clear()
U.OPS.update(F.OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "wsgiref.run"
    if c["op"].startswith("absent"):
        c["op"] = "absent"
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
