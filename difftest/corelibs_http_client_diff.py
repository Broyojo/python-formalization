"""Difftest of Lib/http/client.py against lean/PyLean/CoreLibs/HttpMod.

resp: an HTTPResponse over a file in memory, which may give less or one byte more than asked for, end early, or raise at any call, and a sequence of any
of its methods. conn: an HTTPConnection or HTTPSConnection over sockets in memory: any sequence of its methods, right or wrong, with bodies of every kind.
Compared are the outcome of each call, every call to the outside with its arguments, and the state at the end. small: the functions on texts, and the
constructors of the exceptions. Nothing here uses the network.
"""

import array
import builtins
import errno
import http.client as H
import io
import sys
import types
from urllib.parse import urlsplit

import common

REAL = {n: getattr(H, n) for n in ("sys", "socket", "ssl", "email", "_MAXLINE", "_MAXHEADERS", "_MAXINTERIMRESPONSES", "_MIN_READ_BUF_SIZE")}


def cps(s):
    return list(map(ord, s)) if isinstance(s, str) else list(s)


class Own(H.IncompleteRead):
    pass


class World:
    def __init__(self, c):
        self.log, self.count, self.fails, self.caps = [], 0, dict(map(tuple, c["fails"])), list(c["caps"])
        self.inputs = [bytes(x) for x in c["inputs"]]
        self.files = self.socks = self.heads = 0
        self.resps, self.real = [], c["real"]

    def op(self, name):
        self.log.append(name)
        self.count += 1
        f = self.fails.get(self.count)
        if f is None:
            return
        if f == "IncompleteRead":
            raise H.IncompleteRead(b"z", 3)
        if f == "BadStatusLine":
            raise H.BadStatusLine("boom")
        if f == "Own":
            raise Own(b"own")
        if f == "NoProto":
            raise OSError(errno.ENOPROTOOPT, "no")
        raise getattr(builtins, f)("boom")


W = None


class File:
    kind = "f"

    def __init__(self, d):
        self.d, self.i = d, W.files
        W.files += 1

    def take(self, n, extra, keep=False):
        if W.caps:
            c = W.caps.pop(0)
            n = (n + 1 if extra else n) if c == -1 else n if c < -1 else min(n, c)
        r = self.d[:n]
        if not keep:
            self.d = self.d[n:]
        return r

    def asked(self, n, m):
        return m if n < 0 else min(n, m)

    def readline(self, n=-1):
        W.op(f"readline {self.i} {n}")
        return self.take(self.asked(n, self.d.find(b"\n") + 1 or len(self.d)), False)

    def read(self, n=None):
        W.op(f"read {self.i} {n}")
        return self.take(self.asked(-1 if n is None else n, len(self.d)), True)

    def read1(self, n=-1):
        W.op(f"read1 {self.i} {n}")
        return self.take(self.asked(n, len(self.d)), True)

    def peek(self, n):
        W.op(f"peek {self.i} {n}")
        return self.take(len(self.d), False, True)

    def readinto(self, b):
        W.op(f"readinto {self.i} {len(b)}")
        r = self.take(self.asked(len(b), len(self.d)), True)
        b[:min(len(r), len(b))] = r[:len(b)]
        return len(r)

    def flush(self):
        W.op(f"flush {self.i}")

    def close(self):
        W.op(f"close f{self.i}")

    def fileno(self):
        W.op(f"fileno {self.i}")
        return self.i + 3


class Sock:
    kind = "sock"

    def __init__(self, i):
        self.i = i

    def makefile(self, mode):
        assert mode == "rb"
        W.op(f"makefile {self.kind}{self.i}")
        return File(W.inputs.pop(0) if W.inputs else b"")

    def sendall(self, d):
        W.op(f"sendall {self.kind}{self.i} {show(d)}")
        try:
            memoryview(d)
        except TypeError:
            raise TypeError("a bytes-like object is required") from None

    def setsockopt(self, *a):
        assert a == (REAL["socket"].IPPROTO_TCP, REAL["socket"].TCP_NODELAY, 1)
        W.op(f"nodelay {self.i}")

    def close(self):
        W.op(f"close {self.kind}{self.i}")


class Tls(Sock):
    kind = "tls"


class Context:
    kind = "ctx"

    def __init__(self, i):
        self.i, self._pha = i, False if i % 2 == 0 else None

    def set_alpn_protocols(self, p):
        assert p == ["http/1.1"]
        W.op(f"alpn {self.i}")

    @property
    def post_handshake_auth(self):
        return self._pha

    @post_handshake_auth.setter
    def post_handshake_auth(self, v):
        assert v is True
        W.op(f"pha {self.i}")

    def wrap_socket(self, s, server_hostname):
        W.op(f"wrap {self.i} {s.kind}{s.i} {cps(server_hostname)}")
        return Tls(s.i)


def fake_parse(text):
    r = []
    for x in text.split("\n"):
        x = x.removesuffix("\r")
        if ":" in x:
            k, _, v = x.partition(":")
            r.append((k, v.lstrip(" \t")))
    return r


class Head:
    kind = "h"

    def __init__(self, text):
        self.i = W.heads
        W.heads += 1
        self.l = fake_parse(text)
        self.m = REAL["email"].parser.Parser(_class=H.HTTPMessage).parsestr(text) if W.real else None

    def get(self, k):
        W.op(f"get {self.i} {cps(k)}")
        return self.m.get(k) if self.m is not None else next((v for n, v in self.l if n.lower() == k.lower()), None)

    def get_all(self, k):
        W.op(f"get_all {self.i} {cps(k)}")
        return self.m.get_all(k) if self.m is not None else [v for n, v in self.l if n.lower() == k.lower()] or None

    def items(self):
        W.op(f"items {self.i}")
        return self.m.items() if self.m is not None else list(self.l)


class Parser:
    def __init__(self, _class):
        assert _class is H.HTTPMessage

    def parsestr(self, text):
        W.op(f"parse {cps(text)}")
        return Head(text)


class Reg(H.HTTPResponse):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        W.resps.append(self)


Reg.__name__ = "HTTPResponse"


# ---- bodies

class Body:
    def __init__(self, i, items=(), truth=True):
        self.i, self.items, self.truth, self.left = i, list(items), truth, list(items)

    def __repr__(self):
        return f"<{self.kind}{self.i}>"

    def __bool__(self):
        return self.truth


class Plain(Body):
    kind = "obj"


class Reads(Body):
    kind = "file"

    def read(self, n):
        W.op(f"block {self.i} {show(n)}")
        return self.left.pop(0) if self.left else b""


class Texts(io.TextIOBase):
    kind = "text"

    def __init__(self, i, items):
        self.i, self.items, self.left, self.truth = i, items, list(items), True

    def __repr__(self):
        return f"<text{self.i}>"

    def read(self, n):
        W.op(f"block {self.i} {show(n)}")
        return self.left.pop(0) if self.left else ""


class Iter(Body):
    kind = "iter"

    def __iter__(self):
        W.op(f"iter {self.i}")
        return It(self.items)


class It:
    def __init__(self, l):
        self.l = list(l)

    def __iter__(self):
        return self

    def __next__(self):
        W.op("next")
        if not self.l:
            raise StopIteration
        return self.l.pop(0)


class Enc(Body):
    kind = "enc"

    def encode(self, codec):
        W.op(f"encode {self.i} {codec}")
        return self.items[0]


OBJS = []


def kind(v):
    return "tuple" if isinstance(v, tuple) else "buf" if isinstance(v, (array.array, bytearray, memoryview)) else v.kind


def js(v):
    if v is None:
        return None
    if isinstance(v, bytes):
        return {"b": list(v)}
    if isinstance(v, str):
        return {"s": cps(v)}
    if isinstance(v, int):
        return {"n": v}
    if isinstance(v, Context):
        return {"o": "ctx", "i": v.i}
    return {"o": kind(v), "i": next(i for i, o in enumerate(OBJS) if o is v)}


def show(v):
    if v is None:
        return "None"
    if isinstance(v, bytes):
        return "b" + str(list(v))
    if isinstance(v, str):
        return "s" + str(cps(v))
    if isinstance(v, int):
        return str(v)
    j = js(v)
    return f"{j['o']}{j['i']}"


def obj_js(o):
    k = kind(o)
    items = list(o) if k in ("tuple", "buf") else o.items
    return {"kind": k, "items": [js(x) for x in items], "raw": list(memoryview(o).tobytes()) if k == "buf" else list(items[0]) if k == "enc" else [], "repr": cps(repr(o)), "type": cps(repr(type(o))), "truth": bool(o) if k != "text" else True}


# ---- generators

def some_bytes(rng, n):
    return bytes(rng.choice(b"abc\r\n\n;0 \xe9") for _ in range(n))


def chunks(rng):
    b = b""
    for _ in range(rng.randrange(4)):
        d = some_bytes(rng, rng.choice([1, 2, 3, 5, 11, 17]))
        n = rng.choice(["%x", "%X", "0%x", "0x%x", " %x ", "+%x"] if rng.random() < 0.3 else ["%x"]) % len(d)
        b += n.encode() + rng.choice([b"", b"", b";x=1", b" ; y"]) + rng.choice([b"\r\n"] * 5 + [b"\n"]) + d + b"\r\n"
        if rng.random() < 0.04:
            b += rng.choice([b"zz\r\n", b"-3\r\n", b"\r\n", b"1_0\r\n", b"_1\r\n", b"0x\r\n", b"'\xff\r\n", b"-0\r\n"])
    return b + rng.choice([b"0", b"0", b"00", b"0;a"]) + b"\r\n" + rng.choice([b""] * 4 + [b"T: 1\r\n", b"T: 1\r\nU: 2\r\nV: 3\r\n"]) + rng.choice([b"\r\n"] * 6 + [b"", b"\n"])


def status(rng):
    r = rng.random()
    if r < 0.72:
        return b"HTTP/1.1 %d %s\r\n" % (rng.choice([200, 200, 200, 200, 204, 304, 404, 101, 199]), rng.choice([b"OK", b"", b"Not  Found ", b"\xe9"]))
    if r < 0.86:
        return rng.choice([b"HTTP/1.0 200 OK\r\n", b"HTTP/0.9 200\r\n", b"HTTP/1.2 200 a\r\n"])
    return rng.choice([b"", b"\r\n", b"HTTP/1.1\r\n", b"HTTP/1.1 200\r\n", b"HTTP/1.1 99 x\r\n", b"HTTP/1.1 1000\r\n", b"HTTP/1.1 abc def\r\n", b"HTTP/2 200 OK\r\n", b"FTP 200 OK\r\n", b"HTTP/1.1 +200 OK\r\n",
                       b"HTTP/1.1 2_00 OK\r\n", b"  HTTP/1.1\t200\x0bOK \r\n", b"HTTP/1.1\xa0200\xa0OK\x85\r\n", b"HTTP/1.1\x1c200\x1dOK", b"HTTP/1.1 '\" \x00\r\n", b"HTTP/ 200 OK\n", b"http/1.1 200 OK\r\n"])


def message(rng, tunnel=False):
    b = b""
    if not tunnel:
        for _ in range(rng.choice([0] * 8 + [1, 1, 2, 3])):
            b += b"HTTP/1.1 100 Continue\r\n" + rng.choice([b"", b"X: 1\r\n", b"X: '\r\nY: \"\r\n"]) + b"\r\n"
        b += status(rng)
    else:
        b += rng.choice([b"HTTP/1.1 200 OK\r\n"] * 6 + [b"HTTP/1.0 200 \r\n", b"HTTP/1.1 407 No \xe9 \r\n", b"X\r\n", b""])
    h, body = [], b""
    r = rng.random()
    if r < 0.45:
        h.append(b"Transfer-Encoding: " + rng.choice([b"chunked"] * 6 + [b"Chunked", b"gzip", b"chunked "]))
        body = chunks(rng)
    if 0.4 < r < 0.85:
        d = some_bytes(rng, rng.choice([0, 1, 3, 9, 10, 25]))
        h.append(b"content-length: " + rng.choice([b"%d" % len(d)] * 8 + [b"%d" % (len(d) + 2), b"-1", b"x", b"+%d" % len(d), b"1_0", b"9" * 4301, b""]))
        body = body or d + rng.choice([b"", b"", b"HTTP/1.1 200 OK\r\n"])
    if r > 0.85:
        body = some_bytes(rng, rng.randrange(20))
    for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
        h.append(rng.choice([b"Connection: close", b"connection: Keep-Alive", b"Connection: x, CLOSE", b"Keep-Alive: 5", b"Keep-Alive:", b"Proxy-Connection: keep-alive", b"X-A: 1", b"X-A: 2", b"x-a: \xe9", b"Set: a:b"]))
    rng.shuffle(h)
    for x in h:
        b += x + b"\r\n"
    b += rng.choice([b"\r\n"] * 9 + [b"\n"]) + (b"" if tunnel else body)
    if rng.random() < 0.12:
        b = b[:rng.randrange(len(b) + 1)]
    return b


FAILS = ["OSError", "ValueError", "TypeError", "ConnectionResetError", "BrokenPipeError", "TimeoutError", "RuntimeError", "IncompleteRead", "Own", "BadStatusLine", "NoProto"]


def outside(rng, span):
    bent = rng.random() < 0.25
    return {"consts": [rng.choice([65536, 65536, 24, 40]), rng.choice([100, 100, 2, 0]), rng.choice([100, 2, 1]), rng.choice([1 << 20, 4, 1])] if rng.random() < 0.3 else [65536, 100, 100, 1 << 20],
            "fails": sorted({rng.randrange(1, span): rng.choice(FAILS) for _ in range(rng.choice([1, 1, 2, 3]))}.items()) if rng.random() < 0.3 else [],
            "caps": [rng.choice([-2, -2, -1, 0, 1, 2, 5, 30]) for _ in range(rng.randrange(1, 20))] if bent else [], "real": not bent and rng.random() < 0.5, "objs": [], "idna": [], "urls": []}


def resp_op(rng):
    r = rng.random()
    if r < 0.2:
        return {"op": "read", "n": rng.choice([None, None, -1, 0, 1, 2, 5, 100])}
    if r < 0.35:
        return {"op": "read1", "n": rng.choice([-1, 0, 1, 2, 5, 100])}
    if r < 0.5:
        return {"op": "readinto", "n": rng.choice([0, 1, 2, 5, 30])}
    if r < 0.63:
        return {"op": "readline", "n": rng.choice([-1, -1, 0, 1, 3, 7, 100])}
    if r < 0.7:
        return {"op": "peek", "n": rng.choice([-1, 0, 3])}
    if r < 0.78:
        return {"op": "header", "name": cps(rng.choice(["x-a", "X-A", "Connection", "nope"])), "default": rng.choice([None, {"s": cps("d")}, {"o": 1}, [cps("a"), cps("b")], []])}
    if r < 0.81:
        return {"op": "safe", "n": rng.choice([0, 1, 3, 9, 20])}
    if r < 0.83:
        return {"op": "seturl", "url": cps("u")}
    if r < 0.84:
        return {"op": "begin", "n": None}
    return {"op": rng.choice(["close", "flush", "fileno", "headers", "isclosed", "isclosed", "info", "getcode", "geturl", "readable", "closeconn", "status"]), "n": None}


def gen_resp(rng):
    c = {"mod": "corelibs", "fn": "httpclient.resp", **outside(rng, 25), "inputs": [list(message(rng))], "debug": rng.choice([0] * 8 + [1]), "method": rng.choice([None, cps("GET"), cps("GET"), cps("GET"), cps("HEAD")])}
    ops = [resp_op(rng) for _ in range(rng.choice([1, 2, 3, 5, 9, 14]))]
    begin = {"op": "begin", "n": rng.choice([None, None, None, 0, 1, 3, -1])}
    c["ops"] = [begin] + ops if rng.random() < 0.96 else ops
    return c


HOSTS = ["h", "h", "h", "ex.org:81", "[::1]", "[::1]:82", "::1", "fe80::1%eth0", "[fe80::1%eth0]:80", "h:", "h:x", "h: 5 ", "h:\u0664", "h:-1", "", "a b", "a\x7f", "b\xfccher.de", "h%1", "x" * 64 + "\xe9", "[", "]", "[]", "h:8\xa0"]
URLS = ["/", "", "/a?b", "/a b", "/\x00", "/\xe9", "/\u20ac\u20ac", "*", "http://ex.org/", "http://ex.org:8/x", "http://[fe80::1%eth0]:8/", "http://u%40:p@h/", "http://b\xfccher.de/", "http:/x", "https://q", "httpx", "http://["]
METHODS = ["GET", "GET", "HEAD", "POST", "PUT", "patch", "po\u017ft", "G T", "G\nT", "\xe9", "DELETE", ""]


def idna(h):
    try:
        return list(h.encode("idna"))
    except UnicodeError as e:
        return type(e).__name__


def netloc(u):
    try:
        return cps(urlsplit(u)[1])
    except ValueError:
        return None


FORMS = set()
for h in HOSTS + ["t"] + [n for n in ("".join(map(chr, netloc(u) or [])) for u in URLS)]:
    for x in (h, h.rpartition(":")[0]):
        FORMS |= {x, x[1:-1]}
IDNA, NETLOCS = [[cps(h), idna(h)] for h in sorted(FORMS)], [[cps(u), netloc(u)] for u in URLS]


def value(rng, depth=0):
    r = rng.random()
    if r < 0.45:
        return rng.choice([b"", b"a", b"abc", b"0123456789" * 3, b"\r\n"])
    if r < 0.6:
        return rng.choice(["", "a", "h\xe9", "\u20acx", "abc"])
    if r < 0.66:
        return rng.choice([None, 0, 7])
    return body(rng, depth + 1)


def body(rng, depth=0):
    i = len(OBJS)
    r = rng.random()
    OBJS.append(None)
    items = [value(rng, depth) if rng.random() < 0.25 and depth < 2 else rng.choice([b"a", b"xyz", b"", b"0123456789abcdefg"]) for _ in range(rng.choice([0, 1, 2, 3]))]
    if r < 0.2:
        o = Reads(i, items)
    elif r < 0.35:
        o = Texts(i, [x if rng.random() < 0.05 else rng.choice(["a", "h\xe9", "xyz", "\u20ac"] if rng.random() < 0.3 else ["a", "xyz"]) for x in items])
    elif r < 0.55:
        o = Iter(i, items)
    elif r < 0.75:
        o = tuple(items)
        if not o:
            o = tuple([b"q", b"r"])
    elif r < 0.92:
        o = rng.choice([array.array("H", [1, 2, 3]), array.array("H", [2570]), array.array("B", [97]), bytearray(b"xy"), bytearray(b""), array.array("H")])
    else:
        o = Plain(i, [], rng.random() < 0.8)
    OBJS[i] = o
    return o


def header(rng):
    n = rng.choice(["X-A", "X-A", "Host", "host", "Accept-Encoding", "Content-Length", "Transfer-Encoding", "Content-Length", "TRANSFER-ENCODING", "a:b", "", "X\n", " X", "X ", "\xe9", "\u20ac", "a\x0b"] if rng.random() < 0.6 else ["X-B", "X-C"])
    r = rng.random()
    if r < 0.6:
        v = rng.choice(["v", "3", "chunked", "h", "", "\xe9"])
    elif r < 0.8:
        v = rng.choice([b"v", 5, -1, "a\r\n b", "a\r\n\tb", "a\nb", "a\rb", "a\n", "a\r", "\u20ac", None, "a\r\r\n b", "a\n\n "])
    elif r < 0.9:
        OBJS.append(None)
        v = OBJS[-1] = Enc(len(OBJS) - 1, [rng.choice([b"e", b"a\nb"])])
    else:
        v = body(rng, 2)
    return n, v


def gen_conn(rng):
    OBJS.clear()
    c = {"mod": "corelibs", "fn": "httpclient.conn", **outside(rng, 40)}
    ctx = rng.choice([None, None, Context(1), Context(2)])
    ops = [{"op": "new", "https": rng.random() < 0.25, "host": rng.choice(HOSTS) if rng.random() < 0.5 else "h", "port": rng.choice([None, None, None, 80, 443, 8080]), "timeout": rng.choice([None, 5]), "source": rng.choice([None, "s"]),
            "blocksize": rng.choice([8192, 8192, 3]), "max": rng.choice([None, None, None, 0, 1, 3]), "context": ctx}]
    ops[0]["context"] = ctx if ops[0]["https"] else None
    inputs = []
    if rng.random() < 0.25:
        ops.append({"op": "tunnel", "host": rng.choice(HOSTS), "port": rng.choice([None, 443]), "headers": list(dict([header(rng) for _ in range(rng.choice([0, 0, 1, 2]))]).items())})
        inputs.append(list(message(rng, True)))
    if rng.random() < 0.12:
        ops.append({"op": "debug", "n": rng.choice([0, 1])})
    if rng.random() < 0.07:
        ops.append({"op": "auto", "v": False})
    if rng.random() < 0.08:
        ops.append({"op": "http10"})
    if rng.random() < 0.15:
        ops.append({"op": "connect"})

    def m():
        return rng.choice(METHODS) if rng.random() < 0.3 else rng.choice(["GET", "POST", "HEAD"])

    def u():
        return rng.choice(URLS) if rng.random() < 0.4 else "/"

    def b():
        r = rng.random()
        return None if r < 0.3 else body(rng) if r < 0.75 else value(rng)

    def ask():
        inputs.append(list(message(rng)))
        if rng.random() < 0.6:
            return [{"op": "request", "method": m(), "url": u(), "body": b(), "headers": list(dict([header(rng) for _ in range(rng.choice([0, 0, 0, 1, 2, 3]))]).items()), "chunked": rng.random() < 0.3}]
        l = [{"op": "putrequest", "method": m(), "url": u(), "skiphost": rng.random() < 0.15, "skipenc": rng.random() < 0.15}]
        l += [put() for _ in range(rng.choice([0, 1, 2]))]
        l.append({"op": "endheaders", "body": b(), "chunked": rng.random() < 0.4})
        return l

    def put():
        n = header(rng)[0]
        return {"op": "putheader", "name": n.encode("latin-1") if rng.random() < 0.15 and n != "\u20ac" else n, "values": [header(rng)[1] for _ in range(rng.choice([1, 1, 1, 0, 2]))]}

    seen = 0
    for _ in range(rng.choice([1, 1, 2, 3])):
        ops += ask()
        ops.append({"op": "getresponse"})
        ops += [{"op": "resp", "i": rng.choice([seen, seen, seen, 0, seen + 1]), "do": rng.choice([{"op": "read", "n": None}, {"op": "read", "n": None}, resp_op(rng)])} for _ in range(rng.choice([1, 1, 2, 0]))]
        seen += 1
    for _ in range(rng.choice([0, 0, 1, 2])):
        ops.insert(rng.randrange(1, len(ops) + 1), rng.choice([{"op": "close"}, {"op": "getresponse"}, put(), ask()[0], {"op": "send", "v": value(rng)}, {"op": "proxy"}, {"op": "endheaders", "body": None, "chunked": False}, {"op": "tunnel", "host": "t", "port": None, "headers": []}, {"op": "connect"}]))
    if rng.random() < 0.5:
        ops.append({"op": "proxy"})
    if rng.random() < 0.3:
        del ops[rng.randrange(1, len(ops))]
    k = len(CASES)
    CASES[k] = (ops, list(OBJS))
    c.update(n=k, inputs=inputs, objs=[obj_js(o) for o in OBJS], idna=IDNA, urls=NETLOCS, ops=[op_js(o) for o in ops])
    return c


CASES = {}


def op_js(o):
    o = dict(o)
    for k in ("host", "method", "url"):
        if k in o:
            o[k] = cps(o[k])
    for k in ("timeout", "source", "blocksize", "body", "name", "context"):
        if k in o:
            o[k] = js(o[k])
    if o["op"] == "send":
        o["v"] = js(o["v"])
    if "headers" in o:
        o["headers"] = [[cps(k), js(v)] for k, v in o["headers"]]
    if "values" in o:
        o["values"] = [js(v) for v in o["values"]]
    return o


def junk(rng, alphabet, k=8):
    return "".join(rng.choice(alphabet) for _ in range(rng.randrange(k)))


def gen_small(rng):
    c = {"mod": "corelibs", "fn": "httpclient.small"}

    def arg():
        return rng.choice([None, {"s": cps(rng.choice(["", "x", "line"]))}, {"b": cps(rng.choice(["", "y"]))}, {"n": rng.choice([0, 3])}])
    w = rng.choice(["encode", "strip6", "wrap6", "hostport", "method", "url", "name", "value", "matching", "int16", "int10", "words", "ascii", "unknown", "incomplete", "increpr", "badstatus", "toolong", "remote"])
    c["what"] = w
    if w == "encode":
        return c | {"a": cps(junk(rng, "ab\xe9\u20ac\U0001f600\x80'", 30)), "b": cps(rng.choice(["data", "body", "body", "a b", "x1y"]))}
    if w in ("strip6", "wrap6"):
        return c | {"a": cps(junk(rng, "[]:%ae"))}
    if w == "hostport":
        return c | {"a": cps(rng.choice([junk(rng, "[]:h1 "), "h:" + junk(rng, "0123456789_+- x\u0664\x1c\xa0", 5)])), "port": rng.choice([None, None, None, 5])}
    if w in ("method", "url"):
        return c | {"a": cps(junk(rng, "abcG/\xe9\u20ac" * 3 + "\x00\x1f \x7f\x80'"))}
    if w == "name":
        return c | {"a": cps(junk(rng, "aB-:\r\n\t \x0b\xe9", 5))}
    if w == "value":
        return c | {"a": cps(junk(rng, "a\r\n\t \x0b", 7))}
    if w == "matching":
        return c | {"a": cps(rng.choice(["a", "A", "", "\xc9"])), "keys": [cps(rng.choice(["a", "a:", "A: 1", " b", "b", "\xe9:", "", ":", "\tc"])) for _ in range(rng.randrange(6))]}
    if w in ("int16", "int10"):
        a = junk(rng, "0123456789", 4) if rng.random() < 0.4 else junk(rng, "00xX__19afAFgG+- \t\x0b\x1c\x00", 7)
        return c | {"a": cps(a + (rng.choice(["", "\u0664", "\xa0", "\xb2"]) if w == "int10" else "")) if w == "int16" or rng.random() < 0.98 else cps(rng.choice(["1", "1_"]) * rng.choice([2150, 4300, 4301]) + "1")}
    if w == "words":
        return c | {"a": cps(junk(rng, "ab \t\x1c\x85\xa0\r", 12)), "k": rng.randrange(4)}
    if w == "ascii":
        return c | {"a": cps(junk(rng, "ab\xe9\u20ac\U0001f600", 9))}
    if w == "increpr":
        return c | {"a": cps(rng.choice(["IncompleteRead", "Own"])), "b": list(some_bytes(rng, rng.randrange(5))), "y": rng.choice([None, 0, 5, -2])}
    if w == "toolong":
        return c | {"a": cps(junk(rng, "ab %"))}
    if w == "remote":
        return c | {"xs": [arg() for _ in range(rng.randrange(8))]}
    return c | {"x": arg(), "y": arg()}


# ---- the real thing

def exc(e):
    if type(e) is Own:
        return ["Own", 0]
    if isinstance(e, H.IncompleteRead):
        return ["IncompleteRead", list(e.partial), e.expected]
    if type(e) is H.BadStatusLine:
        return ["BadStatusLine", cps(e.line)]
    if isinstance(e, OSError) and e.errno == errno.ENOPROTOOPT:
        return ["OSError", cps("noproto")]
    return [type(e).__name__, cps(str(e))]


def u(x):
    return None if x is None else f"{x.kind}{x.i}"


def resp_state(r):
    known = r.chunked != "UNKNOWN"

    def n(x):
        return None if x == "UNKNOWN" else x
    return [u(r.fp), u(r.headers), n(r.version), n(r.status), getattr(r, "code", None), None if r.reason == "UNKNOWN" else cps(r.reason), r.chunked, n(r.chunk_left) if known else None, n(r.length) if known else None, r.will_close, r._max_headers, r.closed]


def do_resp(r, o):
    k, n = o["op"], o.get("n")
    if r.will_close == "UNKNOWN" and (k in ("read1", "peek", "readline") or k in ("read", "readinto") and r.chunked is False):
        return None  # these look at chunk_left and length, which begin() has not set
    if k == "begin":
        return r.begin() if n is None else r.begin(_max_headers=n)
    if k == "status":
        v, s, x = r._read_status()
        return [cps(v), s, cps(x)]
    if k == "read":
        return list(r.read() if n is None else r.read(n))
    if k in ("read1", "peek", "readline"):
        return list(getattr(r, k)(n))
    if k == "readinto":
        b = bytearray(b"#" * n)
        try:
            x = {"ok": r.readinto(b)}
        except Exception as e:
            x = {"exc": exc(e)}
        return [x, list(b)]
    if k == "safe":
        return list(r._safe_read(n))
    if k == "header":
        d = o["default"]
        dflt = None if d is None else ["".join(map(chr, x)) for x in d] if isinstance(d, list) else 5 if "o" in d else "".join(map(chr, d["s"]))
        x = r.getheader("".join(map(chr, o["name"])), dflt)
        return None if x is None else {"s": cps(x)} if isinstance(x, str) else {"o": 1}
    if k == "headers":
        return [[cps(a), cps(b)] for a, b in r.getheaders()]
    if k == "seturl":
        r.url = "u"
        return None
    if k == "info":
        return u(r.info())
    if k == "getcode":
        return None if r.getcode() == "UNKNOWN" else r.getcode()
    if k == "geturl":
        return cps(r.geturl())
    assert iter(r) is r
    return {"closeconn": r._close_conn}.get(k, getattr(r, k, None))()


def attempt(out, f):
    try:
        out.append({"ok": f()})
        return True
    except Exception as e:
        out.append({"exc": exc(e)})
        return False


def run_resp(c):
    out, r = [], None

    def new():
        nonlocal r
        r = Reg(Sock(0), c["debug"], method=None if c["method"] is None else "".join(map(chr, c["method"])))
    if not attempt(out, new):
        return {"out": out, "r": None, "log": W.log}
    for o in c["ops"]:
        attempt(out, lambda: do_resp(r, o))
    log = list(W.log)
    return {"out": out, "r": resp_state(r), "log": log}


def do_conn(c, o):
    k = o["op"]
    if k == "tunnel":
        return c.set_tunnel(o["host"], o["port"], dict(o["headers"]) or None)
    if k == "debug":
        return c.set_debuglevel(o["n"])
    if k == "auto":
        c.auto_open = 0
        return None
    if k == "http10":
        c._http_vsn, c._http_vsn_str = 10, "HTTP/1.0"
        return None
    if k == "send":
        return c.send(o["v"])
    if k == "putrequest":
        return c.putrequest(o["method"], o["url"], o["skiphost"], o["skipenc"])
    if k == "putheader":
        return c.putheader(o["name"], *o["values"])
    if k == "endheaders":
        return c.endheaders(o["body"], encode_chunked=o["chunked"])
    if k == "request":
        return c.request(o["method"], o["url"], o["body"], dict(o["headers"]), encode_chunked=o["chunked"])
    if k == "getresponse":
        return next(i for i, r in enumerate(W.resps) if r is x) if (x := c.getresponse()) else None
    if k == "proxy":
        return u(c.get_proxy_response_headers())
    if k == "resp":
        return do_resp(W.resps[o["i"]], o["do"]) if o["i"] < len(W.resps) else None
    return getattr(c, k)()


def run_conn(case):
    global OBJS
    ops, objs = CASES.pop(case["n"])
    OBJS = objs
    out, c = [], None

    def create(a, timeout, source):
        W.op(f"create {cps(a[0])} {a[1]} {show(timeout)} {show(source)}")
        W.socks += 1
        return Sock(W.socks - 1)

    def context():
        W.op("context")
        return Context(0)
    s = REAL["socket"]
    H.socket = types.SimpleNamespace(create_connection=create, IPPROTO_TCP=s.IPPROTO_TCP, TCP_NODELAY=s.TCP_NODELAY)
    H.ssl = types.SimpleNamespace(_create_default_https_context=context)

    def new():
        nonlocal c
        o = ops[0]
        kw = {"timeout": o["timeout"], "source_address": o["source"], "blocksize": o["blocksize"], "max_response_headers": o["max"]}
        c = H.HTTPSConnection(o["host"], o["port"], context=o["context"], **kw) if o["https"] else H.HTTPConnection(o["host"], o["port"], **kw)
        c.response_class = Reg
    if attempt(out, new):
        for o in ops[1:]:
            attempt(out, lambda: do_conn(c, o))
        r = c._HTTPConnection__response
        state = [u(getattr(c, "_context", None)), cps(c.host), c.port, u(c.sock), [list(x) for x in c._buffer], None if r is None else next(i for i, x in enumerate(W.resps) if x is r), cps(c._HTTPConnection__state),
                 None if c._method is None else cps(c._method), None if c._tunnel_host is None else cps(c._tunnel_host), c._tunnel_port, [[cps(k), show(v)] for k, v in c._tunnel_headers.items()],
                 None if c._raw_proxy_headers is None else [list(x) for x in c._raw_proxy_headers], c.debuglevel, c.max_response_headers]
    else:
        state = [None, [], 80, None, [], None, cps("Idle"), None, None, None, [], None, 0, None]
    return {"out": out, "c": state, "rs": [resp_state(r) for r in W.resps], "log": list(W.log)}


def py_arg(j):
    return None if j is None else bytes(j["b"]) if "b" in j else "".join(map(chr, j["s"])) if "s" in j else j["n"]


def run_small(c):
    w = c["what"]
    text = "".join(map(chr, c.get("a", [])))

    def x(f):
        try:
            return {"ok": f()}
        except Exception as e:
            return {"exc": exc(e)}

    def attrs(e, *names):
        def a(v):
            return None if v is None else {"b": list(v)} if isinstance(v, bytes) else {"s": cps(v)} if isinstance(v, str) else {"n": v}
        return [[a(v) for v in e.args], [[n, a(getattr(e, n))] for n in names]]

    def num(s, b):
        try:
            return int(s, b)
        except ValueError:
            return None
    conn = H.HTTPConnection("h")
    if w == "encode":
        return x(lambda: list(H._encode(text, "".join(map(chr, c["b"])))))
    if w == "strip6":
        return x(lambda: list(H._strip_ipv6_iface(bytes(c["a"]))))
    if w == "wrap6":
        return list(conn._wrap_ipv6(bytes(c["a"])))
    if w == "hostport":
        return x(lambda: (lambda q: [cps(q[0]), q[1]])(conn._get_hostport(text, c["port"])))
    if w == "method":
        return x(lambda: conn._validate_method(text))
    if w == "url":
        def both():
            try:
                conn._validate_path(text)
            except H.InvalidURL as e:
                try:
                    conn._validate_host(text)
                except H.InvalidURL as f:
                    assert str(e) == str(f)
                raise
            conn._validate_host(text)
        return x(both)
    if w == "name":
        return H._is_legal_header_name(bytes(c["a"])) is not None
    if w == "value":
        return H._is_illegal_header_value(bytes(c["a"])) is not None
    if w == "matching":
        class M(H.HTTPMessage):
            def keys(self):
                return ["".join(map(chr, k)) for k in c["keys"]]
        return [cps(l) for l in M().getallmatchingheaders(text)]
    if w == "int16":
        return num(bytes(c["a"]), 16)
    if w == "int10":
        return num(text, 10)
    if w == "words":
        return [cps(l) for l in text.split(None, c["k"])]
    if w == "ascii":
        return x(lambda: list(conn._encode_request(text)))
    if w == "unknown":
        return attrs(H.UnknownProtocol(py_arg(c["x"])), "version")
    if w == "incomplete":
        return attrs(H.IncompleteRead(py_arg(c["x"]), py_arg(c["y"])), "partial", "expected")
    if w == "increpr":
        e = (Own if text == "Own" else H.IncompleteRead)(bytes(c["b"]), c["y"])
        assert repr(e) == str(e)
        return cps(repr(e))
    if w == "badstatus":
        return attrs(H.BadStatusLine(py_arg(c["x"])), "line")
    if w == "toolong":
        return attrs(H.LineTooLong(text))
    return attrs(H.RemoteDisconnected(*map(py_arg, c["xs"])), "line")


def run(c):
    global W
    f = c["fn"].split(".")[1]
    if f == "small":
        return {"ok": run_small(c)}
    W = World(c)

    def audit(event, self, *a):
        W.op(f"audit connect {cps(a[0])} {a[1]}" if event == "http.client.connect" else f"audit send {show(a[0])}")
    H.sys = types.SimpleNamespace(audit=audit)
    H.print = lambda *a: W.op(f"print {cps(' '.join(map(str, a)))}")
    H.email = types.SimpleNamespace(parser=types.SimpleNamespace(Parser=Parser))
    H._MAXLINE, H._MAXHEADERS, H._MAXINTERIMRESPONSES, H._MIN_READ_BUF_SIZE = c["consts"]
    try:
        return {"ok": (run_resp if f == "resp" else run_conn)(c)}
    finally:
        for r in W.resps:
            r.fp = None
        for n, v in REAL.items():
            setattr(H, n, v)
        del H.print


def same(a, b):
    """Equal, where a text that starts with `~` in the model is not looked at."""
    if b == "~":
        return isinstance(a, list)
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(map(same, a, b))
    return a == b and isinstance(a, bool) == isinstance(b, bool)


common.agree = same
sys.unraisablehook = lambda e: None  # a response whose file could not be made is closed again when it goes


def gen(rng):
    r = rng.random()
    return gen_resp(rng) if r < 0.45 else gen_conn(rng) if r < 0.85 else gen_small(rng)


if __name__ == "__main__":
    common.main(gen, run)
