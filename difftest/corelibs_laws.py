"""Direct tests of the laws that CoreLibs/HttpMod proves about Lib/http/client.py: random inputs of the class of each Lean statement, on the real module, without the model.

Usage: python3 difftest/corelibs_laws.py --cases 20000 --seed 1 [--law NAME]
"""

import io
import re
from http import client

import lawtest


class Raw(io.RawIOBase):
    """A stream that gives its bytes in the pieces of a random socket; `left` is what has not left it."""

    def __init__(self, rng, data):
        self.rng, self.data = rng, data

    def readable(self):
        return True

    def readinto(self, b):
        n = min(len(b), self.rng.choice([1, 2, 7, 100, 10**6]), len(self.data))
        b[:n], self.data = self.data[:n], self.data[n:]
        return n


class Sock:
    def __init__(self, rng, data=b""):
        self.raw, self.out, self.rng = Raw(rng, data), [], rng

    def makefile(self, mode):
        assert mode == "rb"
        self.file = io.BufferedReader(self.raw, self.rng.choice([1, 16, 8192]))
        self.file.close = lambda: None
        return self.file

    def sendall(self, b):
        self.out.append(bytes(b))

    def close(self):
        pass

    def setsockopt(self, *a):
        pass


def rest(sock):
    """What no one has taken from the file"""
    return sock.file.read()


def response(rng, head, body):
    s = Sock(rng, b"HTTP/1.1 200 OK\r\n" + head + b"\r\n" + body)
    r = client.HTTPResponse(s, method="GET")
    r.begin()
    return s, r


def call(rng, r, body):
    """A random call of a method that reads: what it gives, and whether it asks for no byte"""
    k = rng.randrange(6)
    n = rng.choice([0, 1, 2, 3, 5, 17, 100, 10**5])
    if k == 0:
        return r.read(n), n == 0
    if k == 1:
        n = rng.choice([n, -1])
        return r.read1(n), n == 0
    if k == 2:
        b = bytearray(n)
        return bytes(b[:r.readinto(b)]), n == 0
    if k == 3:
        n = rng.choice([n, -1])
        return r.readline(n), n == 0
    if k == 4 and body:
        return (r.read(None) if rng.random() < .3 else b""), True
    if body:
        r.peek(rng.choice([n, -1]))
    return b"", True


def item(rng):
    return rng.choice([b"\n", b"\r\n", b"ab\nc", b"x", b"0\r\n\r\n", b""]) + rng.randbytes(rng.choice([0, 1, 2, 30, 300]))


SPACES = ["", "", " ", "\t"]


def law_chunked(rng):
    """ChunkedLaw: sizes with zeros, capitals, spaces, extensions; any two bytes after a chunk; a trailer"""
    d, w = b"", b""
    ext = lambda: rng.choice(["", "", ";a=b", "; x", ";\r"]) + rng.choice(["\r\n", "\n"])
    for _ in range(rng.randrange(5)):
        c = item(rng)
        if not c:
            continue
        n = rng.choice(["%x", "%X", "00%x", "0x%x", " %x ", "+%x"]) % len(c)
        w += (n + ext()).encode() + c + rng.choice([b"\r\n", b"\r\n", b"xy", b"\n\n"])
        d += c
    w += (rng.choice(["0", "000", "0x0"]) + ext()).encode() + b"".join(rng.choice([b"A: b\r\n", b"x\n", b" y: z\r\n"]) for _ in range(rng.choice([0, 0, 1, 3]))) + b"\r\n"
    after = item(rng)
    s, r = response(rng, b"Transfer-Encoding: Chunked\r\n", w + after)
    got = b""
    for _ in range(rng.randrange(8)):
        p, none = call(rng, r, True)
        assert p or none or got == d, (w, got, d)
        got += p
        assert d.startswith(got), (w, got, d)
    got += r.read()
    assert got == d and r.isclosed() and rest(s) == after, (w, got, d)


def law_length(rng):
    """LengthLaw"""
    stream = item(rng) + item(rng)
    l = max(0, rng.choice([len(stream), 0, 1, len(stream) - 3, len(stream) + 1, len(stream) + 50, rng.randrange(len(stream) + 2)]))
    s, r = response(rng, b"Content-Length: %d\r\n" % l, stream)
    if l == 0:
        assert r.length == 0
    got = b""
    for _ in range(rng.randrange(6)):
        got += call(rng, r, False)[0]
    assert stream.startswith(got) and len(got) <= l
    if r.isclosed():
        assert got == stream[:l] and rest(s) == stream[len(got):]
        return
    try:
        got2 = r.read()
        assert l <= len(stream) and got2 == stream[len(got):l]
    except client.IncompleteRead as e:
        assert l > len(stream) and e.partial == stream[len(got):] and e.expected == l - len(stream)
    assert r.isclosed() and rest(s) == stream[l:]


def connection(rng):
    c = client.HTTPConnection("host.example")
    c.sock = Sock(rng)
    return c


def law_writes(rng):
    """WritesLaw, read by a parser of the grammar and by HTTPResponse"""
    c = connection(rng)
    lines = [rng.choice([b"GET / HTTP/1.1", b"a: b", b"", b"x"]) for _ in range(rng.randrange(4))]
    items = [item(rng) if rng.random() < .8 else b"" for _ in range(rng.randrange(6))]
    c._buffer = list(lines)
    body = rng.choice([list, tuple, iter])(items)
    c._send_output(body, encode_chunked=True)
    out, head = b"".join(c.sock.out), b"".join(x + b"\r\n" for x in lines) + b"\r\n"
    assert out.startswith(head) and c._buffer == []
    w, got = out[len(head):], []
    while True:
        m = re.match(rb"([0-9A-Fa-f]+)\r\n", w)
        n, w = int(m[1], 16), w[m.end():]
        assert w[n:n + 2] == b"\r\n"
        x, w = w[:n], w[n + 2:]
        if not n:
            break
        got.append(x)
    assert w == b"" and got == [x for x in items if x]
    _, r = response(rng, b"Transfer-Encoding: chunked\r\n", out[len(head):])
    assert r.read() == b"".join(items)


def law_head(rng):
    """HeadLaw, and UniqueLaw: the lines of the head are found again"""
    c = connection(rng)
    word = lambda pool: "".join(rng.choice(pool) for _ in range(rng.randrange(1, 6)))
    try:
        m, u = word("GETa! \r\n\t"[: rng.choice([5, 9])]), word("/ab?=%\r\n \x7f"[: rng.choice([6, 10])])
        c.putrequest(m, u, skip_host=rng.random() < .5, skip_accept_encoding=rng.random() < .5)
        for _ in range(rng.randrange(4)):
            n = word("Xa-: \r\n\t"[: rng.choice([3, 8])])
            vs = [word("ab \t\r\n:;"[: rng.choice([4, 8])]) for _ in range(rng.randrange(1, 3))]
            c.putheader(rng.choice([n, n.encode()]), *(rng.choice([v, v.encode(), 5]) for v in vs))
    except (ValueError, client.InvalidURL):
        return
    first, *ls = c._buffer
    assert first == f"{m} {u} HTTP/1.1".encode() and b"\n" not in first
    for l in ls:
        assert l and l[0] not in b" \t\r\n" and not re.search(rb"\n(?![ \t])", l), l
    c.endheaders()
    head, sep, body = b"".join(c.sock.out).partition(b"\r\n\r\n")
    # a line ends where the next byte is no white space
    assert sep and body == b"" and re.split(rb"\r\n(?![ \t])", head) == [first, *ls]


NEXT = {("putrequest", "Idle"): "Request-started", ("putheader", "Request-started"): "Request-started", ("endheaders", "Request-started"): "Request-sent", ("getresponse", "Request-sent"): "Idle"}


def law_order(rng):
    """OrderLaw: a success only where the documented order allows it; else the exception with the state, nothing sent, nothing changed. The connection knows its last response only if that does not close it."""
    c = connection(rng)
    c.auto_open = 1
    c._create_connection = lambda *a: Sock(rng, reply())
    reply = lambda: rng.choice([b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc", b"HTTP/1.0 200 OK\r\n\r\nab", b"bad\r\n", b""])
    c.sock = None
    state, live = "Idle", None
    for _ in range(rng.randrange(1, 14)):
        op = rng.choice(["putrequest", "putheader", "endheaders", "getresponse", "close", "read"] + [k for (k, x) in NEXT if x == state] * 3)
        if op == "read":
            if live:
                live.read()
            continue
        before = c._HTTPConnection__state, list(c._buffer), c.sock and list(c.sock.out), c.sock
        assert before[0] == state
        busy = live is not None and not live.isclosed()
        run = {"putrequest": lambda: c.putrequest("GET", "/"), "putheader": lambda: c.putheader("a", rng.choice(["b", "c\n"])), "endheaders": c.endheaders, "getresponse": c.getresponse, "close": c.close}[op]
        want = "Idle" if op == "close" else NEXT.get((op, state))
        try:
            r = run()
        except Exception as e:
            after = c._HTTPConnection__state, list(c._buffer), c.sock and list(c.sock.out), c.sock
            if want is None or op == "getresponse" and busy:
                name = {"putrequest": "CannotSendRequest", "getresponse": "ResponseNotReady"}.get(op, "CannotSendHeader")
                assert type(e).__name__ == name and str(e) == ("" if name == "CannotSendHeader" else state) and before == after, (op, state, e)
            state = after[0]
        else:
            assert want is not None and not (op == "getresponse" and busy), (op, state)
            state = want
            assert c._HTTPConnection__state == state
            if op == "getresponse":
                # a response that takes the socket with it is not the connection's
                live = None if r.will_close else r
            if op == "close":
                live = None
        if c.sock is not None and not c.sock.raw.data and op == "endheaders":
            c.sock.raw.data = reply()


LAWS = {"http-chunked-law": (law_chunked, 1), "http-length-law": (law_length, 1), "http-writes-law": (law_writes, 1), "http-head-law": (law_head, 1), "http-order-law": (law_order, 1)}

if __name__ == "__main__":
    lawtest.main(LAWS)
