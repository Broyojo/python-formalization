"""Differential test of the methods of BaseHTTPRequestHandler, Lib/http/server.py.

    python3 difftest/textlibs_http_server.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_smtplib.py: each method runs as it is with an object of the test for self, whose attributes and methods the outside gives; time and email are calls of the outside. No server is started.
"""

import http.client as C
import http.server as H
import sys
import types
from http import HTTPStatus

import common
import textlibs_smtplib as L
import textlibs_unittest as U
from textlibs_pdbout import Left, Patch, given
from textlibs_smtplib import X, meth, texts, word
from textlibs_unittest import boolish

before = U.val
BASE = H.BaseHTTPRequestHandler
OPS, WEIGHTS = {}, {}


def val(x):
    return {"m": "HTTPStatus." + x.name} if type(x) is HTTPStatus else before(x)


U.val = U.P.val = val


class World(L.World):
    def born(self, x):
        """Each list that a method makes is stored at once."""
        if type(x) is list and id(x) not in U.NEW and id(x) not in self.mine:
            U.NEW[id(x)] = len(self.log), 0, x
        return x


U.World = World


class Handler(X):
    """self: the attributes that a method asks with hasattr() are often missing."""

    def __getattribute__(self, n):
        w = object.__getattribute__(self, "w")
        if n in ("_headers_buffer", "_default_response_headers") or n.startswith("do_"):
            old, w.__dict__["bad"] = w.bad, .3
            try:
                return super().__getattribute__(n)
            finally:
                w.bad = old
        return super().__getattribute__(n)


Handler.__name__ = "AnObject"


def code(w):
    r = w.rng
    return r.choice([200, 404, 100, 999, -1, 0, True, *[r.choice(list(HTTPStatus))] * 8, None, "200", 10 ** 4300, X(w), L.K.kinded(X, w), L.K.kinded(X, w), (1,), b"2"])


def member(w):
    return w.rng.choice([("OK", "all"), ("OK", "all"), ("", ""), ("é", "x"), ("\u20ac", "x"), (5, 6), (), "ab", "", None, X(w), b"ab", b"", bytearray(b"\xff"), bytearray(), U.lis(w), U.lis(w, "é", 1)])


def head(w):
    return w.rng.choice(["Connection", "connection", "CONNECTION", "Server", "Date", texts(w), texts(w), 5])


def value(w):
    return w.rng.choice(["close", "Close", "keep-alive", "Keep-Alive", "x", "", "\u20ac", texts(w), texts(w), 5])


def first_line(w):
    return w.rng.choice([b"", b"GET / HTTP/1.1\r\n", b"\n", b"a" * 65536, b"a" * 65537, bytearray(b""), bytearray(b"x"), w.some(), "", "ab", L.K.Raws(w, b"x")] + [b"GET /\r\n"] * 6)


def parts(w):
    r = w.rng
    l = [r.choice([b"a\r\n", b"", b"\xff", bytearray(b"q"), L.K.buffer(w, b"m"), w.some() if r.random() < .2 else b"x"]) for _ in range(r.randrange(4))]
    if r.random() < .5:
        w.put_there(l)
        return l
    return r.choice([tuple(l), tuple(l), tuple(l), X(w), None, "a", b"ab", 5])


ATTRS = {
    "request_version": lambda w: w.rng.choice(["HTTP/0.9", "HTTP/1.0", "HTTP/1.1", "HTTP/1.1", "", None, X(w)]), "protocol_version": lambda w: w.rng.choice(["HTTP/1.0", "HTTP/1.1", texts(w)]),
    "responses": lambda w: w.rng.choice([None, *[X(w, items=member)] * 12]), "_headers_buffer": lambda w: X(w, {"append": meth()}), "_default_response_headers": lambda w: X(w, {"append": meth()}),
    "wfile": lambda w: X(w, {"write": meth(), "flush": meth()}), "rfile": lambda w: X(w, {"readline": meth(first_line)}), "raw_requestline": first_line, "requestline": texts,
    "server_version": texts, "sys_version": lambda w: w.rng.choice([word(w), "Python/3.15"]), "client_address": lambda w: w.rng.choice([("1.2.3.4", 5), ("::1", 5, 0, 0), (X(w), 1), "", "/run/x", (), None, 5, X(w), b"\0a", b"", bytearray(b"a"), U.lis(w, "h"), U.lis(w)]),
    "monthname": lambda w: months(w), "close_connection": lambda w: w.rng.choice([True, True, False, 1, 0, None, X(w)]), "command": lambda w: w.rng.choice(["GET", "GET", "POST", "it's", "é\n", "\ud800", "a\"'", "\u200b", "", None]),
    "parse_request": meth(lambda w: w.rng.choice([True, True, True, False, None, X(w)])), "log_request": meth(), "log_message": meth(), "log_error": meth(), "send_response_only": meth(), "send_header": meth(), "send_error": meth(), "end_headers": meth(),
    "flush_headers": meth(), "version_string": meth(texts), "date_time_string": meth(texts), "handle_one_request": meth(),
}


def months(w):
    l = w.rng.choice([list(BASE.monthname)] * 6 + [[None, "x", "é\u20ac12", 5, True]])
    w.put_there(l)
    return w.rng.choice([l, l, l, l, X(w, items=lambda w: w.rng.choice(["Jan", 7, X(w)])), None])


def moment(w):
    r = w.rng
    return tuple([r.choice([2026, 1, 12345, 999, 0, -5]), r.choice([1, 2, 3, 6, 9, 12, 12, 0, 13, -1, -14]), *[r.choice([0, 1, 9, 10, 31, 59, 100, -1]) for _ in range(4)], 1, 2, 0])


ARG = lambda w, n: {"message": texts, "explain": texts, "_is_extra": boolish, "code": code, "size": lambda w: w.rng.choice([5, None, "-", X(w)]), "status": lambda w: w.rng.choice([200, 404, "200", None, True, 10 ** 4300, X(w), *[w.rng.choice(list(HTTPStatus))] * 5]), "timestamp": lambda w: w.rng.choice([None, 0, 5, X(w)])}[n](w)


def outside(w):
    NS = types.SimpleNamespace
    http = NS(client=NS(LineTooLong=C.LineTooLong, HTTPException=C.HTTPException, parse_headers=w.fn("http.client.parse_headers", lambda w: X(w, {"get": meth(said)}), [C.LineTooLong, C.HTTPException, C.BadStatusLine, ValueError])))
    return Patch((H, "http", http), (H, "html", NS(escape=w.fn("html.escape", texts))), (H, "time", NS(time=w.fn("time.time", lambda w: w.rng.choice([5, X(w)])), localtime=w.fn("time.localtime", moment, [OverflowError]))),
                 (H, "email", NS(utils=NS(formatdate=w.fn("email.utils.formatdate", texts)))))


def simple(name, f, *fixed, left=(), weight=1, gives={}, by_name=False, star=None):
    """fixed are functions that make the arguments; star is how many more a function with *args gets."""
    def run_op(w):
        w.bad = w.rng.choice((0, 0, .02, .02, .1))
        o, a = Handler(w, {**ATTRS, **gives}), [g(w) for g in fixed]
        l, call = given(w, *left, some=ARG)
        n = 1 + len(a)
        g = (lambda *b, **k: f(*b[:n], **dict(zip(left, b[n:])), **k)) if by_name else f

        def run():
            with outside(w):
                return w.born(call(g, o, *a))
        return Left([o, *a] if star is None else [o, a], *l), None, [], run, []
    OPS[name], WEIGHTS[name] = run_op, weight


simple("respondOnly", BASE.send_response_only, code, left=("message",), weight=5)
simple("sendHeader", BASE.send_header, head, value, left=("_is_extra",), by_name=True, weight=6)
simple("endHeaders", BASE.end_headers)
simple("flushHeaders", BASE.flush_headers, weight=3, gives={"_headers_buffer": parts})
simple("respond", BASE.send_response, code, left=("message",))
simple("expect100", BASE.handle_expect_100, weight=.4)
simple("versionString", BASE.version_string, weight=.7)
simple("dateString", BASE.date_time_string, left=("timestamp",), weight=.7)
simple("logError", BASE.log_error, texts, *[lambda w: w.some()] * 2, star=2, weight=.5)
simple("logRequest", lambda o, *a, **k: BASE.log_request(o, *a, **{"code" if n == "status" else n: v for n, v in k.items()}), left=("status", "size"), weight=2)
simple("logDate", BASE.log_date_time_string, weight=3)
simple("address", BASE.address_string, weight=.7)
simple("oneRequest", BASE.handle_one_request, weight=7)
simple("handle", BASE.handle, weight=1.5)


def pair(w):
    return w.rng.choice([("OK", "all"), ("a<b", "c&d"), ("", ""), (None, 5), (X(w), "x")])


def page(w):
    r = w.rng
    return r.choice([H.DEFAULT_ERROR_MESSAGE, "".join(r.choice(["a", "<", "%%", "%(code)d", "%(code)s", "%(message)s", "%(explain)s", "\u20ac", "\ud800", "\U0001f600"]) for _ in range(r.randrange(6)))])


def number(w):
    r = w.rng
    return r.choice([200, 199, 204, 205, 304, 404, 999, -1, True, None, "200", 10 ** 4300, *[r.choice(list(HTTPStatus))] * 8])


def request(w):
    r = w.rng
    ws = [r.choice(["GET", "GET", "GET", "POST", "get", "it's", "\xe9"]), r.choice(["/", "/a", "//a", "///", "//", "a//b", "HTTP/1.1"]),
          r.choice(["HTTP/1.1"] * 6 + ["HTTP/1.0", "HTTP/0.9", "HTTP/2.0", "HTTP/1.10", "HTTP/01.01", "HTTP/1", "HTTP/1.1.1", "HTTP/1.x", "http/1.1", "HTTP/1.\xb2", "HTTP/12345678901.1", "HTTP/1.12345678901", "HTTP/1234567890.1", "HTTP/.1", "HTTP/1.", "HTTP//1.1", "HTTP/1.1/", "HTTP/", "HTTP", "x", "HTTP/1.-1", "HTTP/1.1_0"])]
    n = r.choice([3] * 9 + [2, 2, 2, 1, 0, 4, 5])
    ws = ws[:n] if n < 4 else ws[:2] + ["x"] * (n - 3) + ws[2:]
    t = r.choice(["", "", "", " ", "\n"]) + r.choice([" ", " ", " ", "  ", "\t", "\xa0", "\x85", "\x1c", "\n"]).join(ws) + r.choice(["\r\n", "\r\n", "\n", "", "\r\r\n\n", " \r\n", "\n "])
    b = t.encode("latin-1")
    return r.choice([b] * 12 + [bytearray(b), t, None, 5, X(w), L.K.buffer(w, b), L.K.buffer(w, b), L.K.Texts(w, t)])


def said(w):
    return w.rng.choice(["close", "Close", "keep-alive", "KEEP-ALIVE", "100-continue", "100-Continue", "", "x", None, X(w)])


X.__ge__ = L.binary(">=")
simple("sendError", BASE.send_error, number, left=("message", "explain"), weight=5, gives={"error_message_format": page, "error_content_type": texts, "send_response": meth(), "responses": lambda w: X(w, items=pair), "command": lambda w: w.rng.choice(["GET", "HEAD", "HEAD", "head", None, X(w)])})
simple("parseRequest", BASE.parse_request, weight=12, gives={"raw_requestline": request, "default_request_version": lambda w: w.rng.choice(["HTTP/0.9", texts(w)]), "MessageClass": texts, "handle_expect_100": meth(lambda w: w.rng.choice([True, True, False, None, X(w)])),
       "protocol_version": lambda w: w.rng.choice(["HTTP/1.0", "HTTP/1.1", "HTTP/1.1", "HTTP/1.10", "HTTP/2", "HTTP/1.", "", "\xe9", None, 5, X(w)]), "path": lambda w: w.rng.choice(["//a", "/", "///b", "", X(w, {"startswith": meth(boolish), "lstrip": meth(texts)})])})
U.OPS.clear()
U.OPS.update(OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(WEIGHTS)
U.P.EXC += [TimeoutError] * 6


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
