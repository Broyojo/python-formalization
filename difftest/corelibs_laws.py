"""Direct tests of the laws that CoreLibs proves in Lean about Lib/http/client.py, Lib/dis.py, Lib/inspect.py, Lib/typing.py, Lib/annotationlib.py (corelibs_annotationlib_laws.py), Lib/email (corelibs_email_laws.py), Lib/subprocess.py (corelibs_subprocess_laws.py), Lib/threading.py (corelibs_threading_laws.py), Lib/concurrent/futures (corelibs_futures_laws.py), Lib/selectors.py (corelibs_selectors_laws.py) and Lib/socketserver.py (corelibs_socketserver_laws.py): random inputs of the class of each Lean statement, on the real module, without the model.

The tests named `...-unproved` are of statements that are wider than what is proved: typing-subst-unproved (types.GenericAlias, Union and Annotated in the tree), typing-parts-unproved (these aliases, and the hash and the text of an alias that __reduce__ makes again), typing-strip-unproved (_strip_annotations) and annotlib-text-unproved (the text of an annotation for STRING parses to the tree of the source; proved is that its tree is that of the source), and six of Lib/email, which say in their own texts what they test: email-lossless-unproved, email-roundtrip-unproved, email-params-unproved, email-words-unproved, email-header-back-unproved and email-address-back-unproved. Two tests of laws are wider than the Lean statement too: typing-parts-law has __reduce__ of a generic class, and annotlib-forward-law has get_annotations.

Usage: python3 difftest/corelibs_laws.py --cases 20000 --seed 1 [--law NAME]
"""

import calendar
import collections.abc
import colorsys
import dis
import functools
import inspect
import io
import operator
import re
import shlex
import statistics
import types
import typing
from http import client

import corelibs_annotationlib_laws as annotlib
import corelibs_email_laws
import corelibs_futures_laws
import corelibs_net_laws
import corelibs_selectors_laws
import corelibs_socketserver_laws
import corelibs_subprocess_laws
import corelibs_threading_laws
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


# Lib/dis.py

def codes(co):
    yield co
    for c in co.co_consts:
        if isinstance(c, types.CodeType):
            yield from codes(c)


POOL = [c for m in (calendar, colorsys, shlex, statistics) for c in codes(compile(open(m.__file__).read(), m.__file__, "exec"))]
REAL = [n for n in dis.opmap.values() if n < 256 and n != dis.EXTENDED_ARG and n != 0]


def write_instr(op, arg):
    """write_instr of Python/assemble.c"""
    size = 4 if arg >= 1 << 24 else 3 if arg >= 1 << 16 else 2 if arg >= 1 << 8 else 1
    out = []
    for k in range(size - 1, 0, -1):
        out += [dis.EXTENDED_ARG, arg >> 8 * k & 0xFF]
    return bytes(out + [op, arg & 0xFF] + [0, 0] * dis._inline_cache_entries.get(dis.opname[op], 0))


def program(rng):
    return [(rng.choice(REAL), rng.choice([0, 1, 255, 256, 65535, 65536, 2**24 - 1, 2**24, 2**31 - 1, 2**31, 2**32 - 1, rng.randrange(2**rng.randrange(1, 33))])) for _ in range(rng.randrange(12))]


def cint(n):
    return n if n < 2**31 else n - 2**32


def law_dis_oparg(rng):
    prog, code, want = program(rng), b"", []
    for op, arg in prog:
        start, b = len(code), write_instr(op, arg)
        n = (arg >= 256) + (arg >= 1 << 16) + (arg >= 1 << 24)
        want.append((start + 2 * n, start, op, cint(arg) if op in dis.hasarg else None))
        code += b
    assert [t for t in dis._unpack_opargs(code) if t[2] != dis.EXTENDED_ARG] == want
    # And what the compiler writes: the names and constants come in their order, also behind the 256th.
    if rng.random() < 0.02:
        n = rng.choice([3, 255, 256, 257, 700])
        got = [i.argval for i in dis.get_instructions("[" + ", ".join(f"n{k}" for k in range(n)) + "]") if i.opname == "LOAD_NAME"]
        assert got == [f"n{k}" for k in range(n)]


def exc_item(v, msb):
    """assemble_emit_exception_table_item of Python/assemble.c"""
    out = []
    for k in (24, 18, 12, 6):
        if v >= 1 << k:
            out.append(v >> k & 0x3F | 64 | msb)
            msb = 0
    return bytes(out + [v & 0x3F | msb])


def law_dis_table(rng):
    num = lambda top: rng.choice([0, 1, 63, 64, 4095, 4096, 2**18 - 1, 2**18, 2**24, top - 1, rng.randrange(top)])
    es = [(num(2**30), num(2**30), num(2**30), num(2**29), rng.random() < 0.5) for _ in range(rng.randrange(6))]
    enc = lambda es: b"".join(exc_item(s, 128) + exc_item(n, 0) + exc_item(t, 0) + exc_item(d * 2 + l, 0) for s, n, t, d, l in es)
    parse = lambda b: [tuple(e) for e in dis._parse_exception_table(types.SimpleNamespace(co_exceptiontable=b))]
    assert parse(enc(es)) == [(2 * s, 2 * (s + n), 2 * t, d, l) for s, n, t, d, l in es]
    # The bytes of the assembler itself are those of the encoding.
    b = rng.choice(POOL).co_exceptiontable
    assert enc([(s // 2, (e - s) // 2, t // 2, d, l) for s, e, t, d, l in parse(b)]) == b


def law_dis_gaps(rng):
    co = rng.choice(POOL).co_code if rng.random() < 0.3 else b"".join(write_instr(*x) for x in program(rng))
    at, targets = 0, []
    for off, start, op, arg in dis._unpack_opargs(co):
        assert off == at
        caches = dis._inline_cache_entries.get(dis.opname[op], 0)
        at = off + 2 + 2 * caches
        if op in dis.hasjump:
            back = dis.opname[op] in ("JUMP_BACKWARD", "JUMP_BACKWARD_NO_INTERRUPT", "END_ASYNC_FOR")
            t = at - 2 * arg if back else at + 2 * arg
            if t not in targets:
                targets.append(t)
    assert at == len(co)
    assert dis.findlabels(co) == targets


def law_dis_agree(rng):
    co = rng.choice([c for c in POOL if not c.co_exceptiontable])
    first, adaptive = rng.choice([None, 1, 7, 10**6]), rng.random() < 0.5
    bc = dis.Bytecode(co, first_line=first, adaptive=adaptive)
    assert list(bc) == list(dis.get_instructions(co, first_line=first, adaptive=adaptive))
    lasti, flags = rng.choice([-1, 0, 2, 40]), {k: rng.random() < 0.5 for k in ("show_caches", "show_offsets", "show_positions")}
    f, out = io.StringIO(), io.StringIO()
    dis.disassemble(co, lasti, file=f, adaptive=adaptive, **flags)
    fmt = dis.Formatter(file=out, lineno_width=dis._get_positions_width(co) if flags["show_positions"] else dis._get_lineno_width(dict(dis.findlinestarts(co))), offset_width=len(str(max(len(co.co_code) - 2, 9999))) if flags["show_offsets"] else 0,
                        label_width=4 + len(str(len(dis.findlabels(co.co_code)))), show_caches=flags["show_caches"], show_positions=flags["show_positions"])
    dis.print_instructions(dis.get_instructions(co, adaptive=adaptive), (), fmt, lasti=lasti)
    assert f.getvalue() == out.getvalue()
    assert repr(dis.UNKNOWN) == "<unknown>"


# Lib/inspect.py

EMPTY = inspect.Parameter.empty


def rand_sig(rng, names="abcde"):
    names = rng.sample(names, len(names))
    kinds = sorted(rng.choice([0, 0, 1, 1, 1, 2, 3, 3, 4]) for _ in range(rng.randrange(6)))
    kinds = [k for i, k in enumerate(kinds) if k not in (2, 4) or k not in kinds[:i]]
    ps, had = [], False
    for k, n in zip(kinds, names):
        had = had or k < 2 and rng.random() < 0.4
        d = 0 if had and k < 2 or k == 3 and rng.random() < 0.5 else EMPTY
        ps.append(inspect.Parameter(n, inspect._ParameterKind(k), default=d))
    return inspect.Signature(ps)


def function(s):
    """def f<s>, which gives its local variables."""
    ns = {}
    exec(f"def f{s}: return locals()", ns)
    return ns["f"]


def good(f, *a, **k):
    try:
        return f(*a, **k)
    except TypeError:
        return None


def pos_ok(part, kw, ps, n):
    """PosOk of BindLaws.lean"""
    ps = ps[n:]
    for i, p in enumerate(ps):
        if p.kind != 0:
            return True
        if p.name not in kw:
            return not any(q.kind == 0 and q.name in kw for q in ps[i + 1:])
        if part and p.default is EMPTY:
            return False
    return True


def rand_call(rng, s):
    names = [*s.parameters, "z"]
    return [rng.randrange(1, 9) for _ in range(rng.randrange(4))], {rng.choice(names): rng.randrange(1, 9) for _ in range(rng.choice([0, 1, 1, 2, 3]))}


def law_bind_exact(rng):
    s = rand_sig(rng)
    a, k = rand_call(rng, s)
    real, b = good(function(s), *a, **k), good(s.bind, *a, **k)
    if b is not None:
        b.apply_defaults()
        b = dict(b.arguments)
    # With the defaults put in: another value than 0 comes from the call.
    assert (b == real) == (b is None or pos_ok(False, k, list(s.parameters.values()), len(a)))


def law_partial(rng):
    s = rand_sig(rng)
    f = function(s)
    a, k = rand_call(rng, s)
    p, ps = functools.partial(f, *a, **k), list(s.parameters.values())
    if not pos_ok(True, k, ps, len(a)):
        return
    try:
        g = inspect.signature(p)
    except ValueError:
        return
    g = g.replace(parameters=[q.replace(default=EMPTY if q.default is EMPTY else 0) for q in g.parameters.values()])
    taken = [q.name for q in ps[:len(a)] if q.kind == 1]
    for _ in range(3):
        b, m = rand_call(rng, s)
        assert (good(p, *b, **m) is not None) == (good(function(g), *b, **m) is not None and not any(n in m for n in taken))


class Meta:
    """An object whose repr is an expression that gives an equal one."""
    def __init__(self, n):
        self.n = n

    def __repr__(self):
        return f"Meta({self.n!r})"

    def __eq__(self, other):
        return type(other) is Meta and other.n == self.n

    __hash__ = None


def rand_value(rng, depth=2):
    c = rng.randrange(9 if depth else 6)
    if c < 6:
        return [rng.randrange(-9, 9), rng.choice(["", "a, b", "/", "*", "->", "'\"", "=x", "\n)", "é"]), None, rng.choice([True, ...]), rng.choice([-0.5, 2j, 1e300]), Meta(rng.randrange(3))][c]
    l = [rand_value(rng, depth - 1) for _ in range(rng.randrange(3))]
    return [l, tuple(l), dict(enumerate(l))][c - 6]


def law_sig_text(rng):
    """The text of a signature after `def f` is a function with an equal signature."""
    def ann():
        return rng.choice([EMPTY, EMPTY, int, str, list[int], int | None, dict[str, int], "a, b", "T", 3, None, Meta(1)])
    s = rand_sig(rng, ["a", "é", "match", "_", "x1"])
    s = inspect.Signature([p.replace(annotation=ann(), default=EMPTY if p.default is EMPTY else rand_value(rng)) for p in s.parameters.values()], return_annotation=ann())
    ns = {"Meta": Meta, "__name__": __name__}
    exec(f"def f{s}: pass", ns)
    assert inspect.signature(ns["f"]) == s
    ns.pop("f")
    exec(f"def f{s.format(max_width=rng.randrange(40))}: pass", ns)
    assert inspect.signature(ns["f"]) == s


# Lib/typing.py. A type is a tree of its own here, `(maker, children)`, a class, a type parameter or, for `*Ts` and the list of a Callable, a leaf that a list takes the place of;
# what is substituted, counted or stripped is computed on the tree and never by typing.
TV = [typing.TypeVar("T"), typing.TypeVar("S"), typing.TypeVar("U", bound=int)]
TPS, TTS = typing.ParamSpec("TPS"), typing.TypeVarTuple("TTS")


class G1(typing.Generic[TV[0]]):
    pass


class G2(typing.Generic[TV[0], TV[1]]):
    pass


class GT(typing.Generic[TV[0], typing.Unpack[TTS]]):
    pass


class GP(typing.Generic[TPS, TV[0]]):
    pass


MAKERS = {"List": lambda a: typing.List[a[0]], "list": lambda a: list[a[0]], "Dict": lambda a: typing.Dict[a[0], a[1]], "G1": lambda a: G1[a[0]], "G2": lambda a: G2[a[0], a[1]], "Type": lambda a: typing.Type[a[0]],
          "tuple": lambda a: tuple[tuple(a)], "Tuple": lambda a: typing.Tuple[tuple(a)], "GT": lambda a: GT[tuple(a)], "Union": lambda a: typing.Union[tuple(a)],
          "Callable": lambda a: typing.Callable[a[:-1], a[-1]], "abc": lambda a: collections.abc.Callable[a[:-1], a[-1]], "GP": lambda a: GP[a[:-1], a[-1]], "Annotated": lambda a: typing.Annotated[a[0], "m", 1]}
ONE, TWO, MANY = ["List", "list", "G1", "Type", "Annotated"], ["Dict", "G2"], ["tuple", "Tuple", "GT", "Union", "Callable", "abc", "GP"]
SPLICE = {"tuple", "Tuple", "GT", "Callable", "abc", "GP"}


def ttree(rng, d, leaves, splice=False, makers=ONE + TWO + MANY):
    """`splice` allows `*Ts` once in a list that can take it."""
    if d == 0 or rng.random() < 0.2:
        return rng.choice(leaves)
    m = rng.choice(makers)
    n = 1 if m in ONE else 2 if m in TWO else rng.randrange(1, 4)
    a = [ttree(rng, d - 1, leaves, splice, makers) for _ in range(n)]
    if splice and m in SPLICE and rng.random() < 0.5:
        a.insert(rng.randrange(1 if m == "GT" else 0, n if m in ("Callable", "abc", "GP") else n + 1), TTS)
    return (m, a)


def tmake(t):
    return MAKERS[t[0]]([typing.Unpack[TTS] if x is TTS else tmake(x) for x in t[1]]) if type(t) is tuple else t


def tvars(t):
    """The type parameters from left to right, each once."""
    return list(dict.fromkeys(v for x in t[1] for v in tvars(x))) if type(t) is tuple else [t] if t in TV or t is TTS else []


def tsubst(t, env):
    if type(t) is tuple:
        return (t[0], [y for x in t[1] for y in (env.get(x, [x]) if x is TTS else [tsubst(x, env)])])
    return env.get(t, t) if t in TV else t


# The trees of the Lean statement: a class, a TypeVar, `*Ts`, a ParamSpec, a list of types for a ParamSpec, and aliases of typing.
TD = typing.TypeVarTuple("TD", default=typing.Unpack[tuple[int, str]])
TQ = typing.ParamSpec("TQ")


class GD(typing.Generic[typing.Unpack[TD]]):
    pass


STARS, SPECS = (TTS, TD), (TPS, TQ)
LMAKERS = {"List": lambda a: typing.List[a[0]], "Dict": lambda a: typing.Dict[a[0], a[1]], "Type": lambda a: typing.Type[a[0]], "G1": lambda a: G1[a[0]], "G2": lambda a: G2[a[0], a[1]],
           "Tuple": lambda a: typing.Tuple[tuple(a)], "GT": lambda a: GT[tuple(a)], "GD": lambda a: GD[tuple(a)], "Callable": lambda a: typing.Callable[a[:-1], a[-1]], "GP": lambda a: GP[a[0], a[1]]}


def ltree(rng, d, star):
    """A type; `star` is the one TypeVarTuple that may be in it, or None."""
    if d == 0 or rng.random() < 0.25:
        return rng.choice([int, str, type(None), typing.Any, *TV, *TV])
    m = rng.choice(list(LMAKERS))
    many = lambda lo, hi: [ltree(rng, d - 1, star) for _ in range(rng.randint(lo, hi))]
    if m in ("Dict", "G2"):
        return (m, many(2, 2))
    if m in ("Tuple", "GT", "GD", "Callable", "GP"):
        a = many(1, 3)
        if star and rng.random() < 0.6:
            a.insert(rng.randint(1 if m == "GT" else 0, len(a) - (m in ("Callable", "GP"))), star)
        if m == "Callable" and rng.random() < 0.4:
            a.insert(rng.randrange(len(a)), rng.choice(SPECS))
        if m == "GP":
            a = [rng.choice(SPECS) if rng.random() < 0.4 else ("[]", a[:-1]), a[-1]]
        return (m, a)
    return (m, many(1, 1))


def lmake(t):
    if type(t) is tuple:
        a = [lmake(x) for x in t[1]]
        return a if t[0] == "[]" else LMAKERS[t[0]](a)
    return typing.Unpack[t] if t in STARS else t


def lvars(t):
    return list(dict.fromkeys(v for x in t[1] for v in lvars(x))) if type(t) is tuple else [t] if type(t) in (typing.TypeVar, typing.ParamSpec, typing.TypeVarTuple) else []


def lsubst(t, env, call=False):
    """The items that take the place of `t`; `call` is that `t` is an argument of a Callable."""
    if type(t) is tuple:
        return [(t[0], [y for x in t[1] for y in lsubst(x, env, t[0] == "Callable")])]
    v = env.get(t, t)
    if t in STARS:
        return v if t in env else [t]
    return v[1] if call and t in SPECS and type(v) is tuple else [v]


def law_typing_subst(rng):
    """X[A] is X with all type parameters replaced at the same time, `*Ts` by any number of types and a ParamSpec by a list of types, whose place in a Callable the types take; `__parameters__` are those of the arguments, each once, in the order of the first appearance; and X[A][B] is X[A[B]]. A TypeVarTuple with a default gets some type."""
    for clear in typing._cleanups:
        clear()
    t = ltree(rng, 3, rng.choice([None, *STARS]))
    vs, x = lvars(t), lmake(t)
    if type(t) is not tuple:
        return
    assert list(x.__parameters__) == vs, (x, vs)
    if not vs:
        return

    def values(vs):
        star, env = rng.choice([None, *STARS]), {}
        for v in vs:
            l = [star if star and rng.random() < .3 else ltree(rng, 1, star) for _ in range(rng.randint(v is TD, 2))]
            l = [y for i, y in enumerate(l) if y is not star or y not in l[:i]]
            env[v] = l if v in STARS else ltree(rng, 1, star) if v in TV else rng.choice([("[]", l), *SPECS])
        args = [y for v in vs for y in (map(lmake, env[v]) if v in STARS else [lmake(env[v])])]
        args = [tuple(y) if type(y) is list and rng.random() < .5 else y for y in args]
        return env, args[0] if len(args) == 1 and type(args[0]) is not tuple and rng.random() < .5 else tuple(args)

    def same(y, t):
        z = lmake(t)
        assert y == z and type(y) is type(z) and y.__args__ == z.__args__ and repr(y) == repr(z) and list(y.__parameters__) == list(z.__parameters__) == lvars(t), (x, y, z)
    env, args = values(vs)
    want, = lsubst(t, env)
    y = x[args]
    same(y, want)
    ws = lvars(want)
    if ws and len([w for w in ws if w in STARS]) < 2:
        env2, args2 = values(ws)
        both = {v: [z for e in env[v] for z in lsubst(e, env2)] if v in STARS else lsubst(env[v], env2)[0] for v in vs}
        if TD not in both or both[TD]:
            z = y[args2]
            same(z, lsubst(t, both)[0])
            same(z, lsubst(want, env2)[0])
            assert z == x[tuple(y for v in vs for y in (map(lmake, both[v]) if v in STARS else [lmake(both[v])]))]


def law_typing_subst_wide(rng):
    """Not proved, for trees with aliases of C, Union and Annotated: with an empty cache (see bugs/corelibs-typing-cache-union-parameter-order.yaml) X[args] replaces all type parameters at the same time, in the order of the first appearance; and X[A][B] is X[A[B]]."""
    leaves = [int, str, type(None), *TV, *TV]
    for clear in typing._cleanups:
        clear()
    t = ttree(rng, 3, leaves, splice=rng.random() < 0.6)
    vs = tvars(t)
    x = tmake(t)
    if type(t) is not tuple or isinstance(x, (type, *map(type, (TV[0], TTS)))) and not isinstance(x, types.GenericAlias):
        return  # Union[T] is T
    assert list(x.__parameters__) == vs, (x, vs)
    if not vs:
        return

    def values(vs):
        env = {v: [ttree(rng, 1, leaves) for _ in range(rng.randrange(3))] if v is TTS else ttree(rng, 1, leaves) for v in vs}
        return env, tuple(y for v in vs for y in (map(tmake, env[v]) if v is TTS else [tmake(env[v])]))
    env, args = values(vs)
    want = tsubst(t, env)
    y = x[args]
    assert y == tmake(want), (x, args, y, tmake(want))
    ws = tvars(want)
    if ws and getattr(y, "__parameters__", ()):
        env2, args2 = values(ws)
        assert list(y.__parameters__) == ws
        both = {v: [tsubst(e, env2) for e in env[v]] if v is TTS else tsubst(env[v], env2) for v in vs}
        assert y[args2] == tmake(tsubst(t, both)) == tmake(tsubst(want, env2)), (x, args, args2, y[args2], tmake(tsubst(want, env2)))


SPECIAL = [(typing.List, 1), (typing.Set, 1), (typing.Dict, 2), (typing.DefaultDict, 2), (typing.Iterator, 1), (typing.Generator, 3), (typing.Generator, 2), (typing.Generator, 1), (typing.AsyncGenerator, 1), (typing.Type, 1), (typing.Awaitable, 1), (typing.Coroutine, 3)]


def law_typing_parts(rng):
    """get_origin and get_args take a subscripted alias apart: a special alias such as List, also with defaults, Tuple, Callable, or a generic class with values for its type parameters. The subscript with these arguments makes an equal alias, and so does what __reduce__ gives."""
    star = rng.choice([None, *STARS])
    arg = lambda: rng.choice([None, "int", "T", ...]) if rng.random() < .1 else lmake(ltree(rng, 2, star))
    k = rng.randrange(4)
    if k == 0:
        o, n = rng.choice(SPECIAL)
        x, origin = o[tuple(arg() for _ in range(n))], o.__origin__
    elif k == 1:
        a = [arg() for _ in range(rng.randrange(4))]
        o, origin = typing.Tuple, tuple
        x = o[tuple(a) + ((...,) if a and rng.random() < .3 else ())]
    elif k == 2:
        o, origin = typing.Callable, collections.abc.Callable
        x = o[rng.choice([..., TPS, typing.Concatenate[int, TPS], [arg() for _ in range(rng.randrange(4))], [TPS], [TV[0], TPS]]), arg()]
        assert len(typing.get_args(x)) == 2
    else:
        m = rng.choice(["G1", "G2", "GT", "GD", "GP"])
        a = [ltree(rng, 1, None) for _ in range({"G1": 1, "G2": 2, "GP": 2}.get(m) or rng.randint(1, 3))]
        if m == "GP":
            a[0] = rng.choice([TPS, ("[]", a[:rng.randrange(2)])])
        o = origin = {"G1": G1, "G2": G2, "GT": GT, "GD": GD, "GP": GP}[m]
        a = [lmake(y) for y in a]
        x = o[tuple(a)]
        assert typing.get_args(x) == tuple(tuple(y) if type(y) is list else y for y in a)
    for clear in typing._cleanups:
        clear()
    a = typing.get_args(x)
    assert typing.get_origin(x) is origin
    f, r = x.__reduce__()
    assert f is operator.getitem and r[0] is o
    for y in (o[a], f(*r)):
        assert y == x and type(y) is type(x) and y.__args__ == x.__args__ and y._name == x._name and y._inst == x._inst and y.__parameters__ == x.__parameters__, (x, y)


def law_typing_parts_wide(rng):
    """Not proved: also for aliases of C, Union and Annotated; and that an alias made again has the same hash and text."""
    t = ttree(rng, 2, [int, str, type(None), *TV], splice=rng.random() < 0.3)
    if type(t) is not tuple:
        return
    x = tmake(t)
    o, a = typing.get_origin(x), typing.get_args(x)
    if o is typing.Annotated:
        assert (a[0], a[1:]) == (tmake(t[1][0]), ("m", 1)) or typing.get_origin(tmake(t[1][0])) is typing.Annotated
    if t[0] == "GP":
        assert o is GP and o[a[0], a[1]] == x
    elif o is collections.abc.Callable:
        assert (typing.Callable if isinstance(x, typing._GenericAlias) else o)[a[0], a[1]] == x and (a[0] is ... or type(a[0]) is list or a[0] is TPS), (x, a)
    elif o is not None:
        assert o[a] == x or isinstance(x, typing._GenericAlias) and x._name in ("List", "Dict", "Type", "Tuple") and (o[a].__origin__, o[a].__args__) == (x.__origin__, x.__args__), (x, o[a])
    if isinstance(x, typing._GenericAlias):
        f, r = x.__reduce__()
        y = f(*r)
        assert f is operator.getitem and y == x and hash(y) == hash(x) and repr(y) == repr(x) and y.__parameters__ == x.__parameters__ and type(y) is type(x), (x, y)


def law_typing_sets(rng):
    """Two unions are equal exactly if they have the same members, and two Literals exactly if they have the same values with their types; equal ones have one hash. Optional[X] is Union[X, None]."""
    pool = [tmake(ttree(rng, 1, [int, str, type(None), *TV])) for _ in range(4)] + [int, None]
    l, m = ([rng.choice(pool) for _ in range(rng.randrange(1, 5))] for _ in "ab")
    flat = lambda l: [type(None) if y is None else y for x in l for y in (x.__args__ if isinstance(x, typing.Union) else (x,))]
    has = lambda l, x: any(x == y for y in l)
    a, b = typing.Union[tuple(l)], typing.Union[tuple(m)]
    same = all(has(flat(m), x) for x in flat(l)) and all(has(flat(l), x) for x in flat(m))
    assert (a == b) == same and (not same or hash(a) == hash(b))
    k = l + [rng.choice(l)]
    rng.shuffle(k)
    c = typing.Union[tuple(k)]
    assert c == a and hash(c) == hash(a)
    x = l[0]
    assert typing.Optional[x] == typing.Union[x, None] == typing.Union[None, x]
    vals = [0, 1, 2, True, False, "a", "1", b"a", None, 1.0]
    p, q = ([rng.choice(vals) for _ in range(rng.randrange(1, 5))] for _ in "ab")
    key = lambda l: {(type(v), v) for v in l}
    a, b = typing.Literal[tuple(p)], typing.Literal[tuple(q)]
    assert (a == b) == (key(p) == key(q)) and (a != b or hash(a) == hash(b)) and key(a.__args__) == key(p) and len(a.__args__) == len(key(p))
    assert typing.Literal[a, tuple(q)[0]] == typing.Literal[(*p, q[0])]


def law_typing_annotated(rng):
    """Annotated in Annotated is one with the metadata in order."""
    t = ttree(rng, 1, [int, str, type(None), *TV])
    x, y, z = (tuple(rng.choice([1, "x", int, [1], None]) for _ in range(rng.randrange(1, 4))) for _ in "xyz")
    b = tmake(t)
    assert typing.Annotated[(typing.Annotated[(b, *x)], *y)] == typing.Annotated[(b, *x, *y)] and typing.Annotated[(typing.Annotated[(typing.Annotated[(b, *x)], *y)], *z)].__metadata__[-len(z):] == z


def law_typing_strip(rng):
    """Not proved: _strip_annotations gives the type of the tree without its Annotated."""
    t = ttree(rng, 3, [int, str, type(None), *TV], makers=ONE * 2 + TWO + [m for m in MANY if m != "GP"])
    clean = lambda t: t if type(t) is not tuple else clean(t[1][0]) if t[0] == "Annotated" else (t[0], [clean(x) for x in t[1]])
    want = tmake(clean(t))
    assert typing._strip_annotations(tmake(t)) == want, (tmake(t), want)


def law_typing_prepare(rng):
    """The number of the prepared arguments is that of the parameters exactly if there is no unpacked tuple of any length among them, or no parameter or no argument is before it, or as many arguments come after it as there are parameters after the TypeVarTuple."""
    p, q = [typing.TypeVar("Y") for _ in range(rng.randrange(4))], [typing.TypeVar("X") for _ in range(rng.randrange(4))]
    left, right = [rng.choice([int, tuple[int, str], typing.Unpack[tuple[int, str]], TV[0]]) for _ in range(rng.randrange(4))], [str] * rng.randrange(4)
    star = rng.random() < 0.7
    args = [*left, *([rng.choice([*tuple[bytes, ...], typing.Unpack[tuple[bytes, ...]]])] if star else []), *right]
    v = rng.choice(STARS)
    alias = types.SimpleNamespace(__parameters__=(*p, v, *q))
    try:
        r = typing._typevartuple_prepare_subst(v, alias, rng.choice([tuple, list])(args))
    except TypeError:
        assert not star and len(args) < len(p) + len(q)
        return
    assert (len(r) == len(p) + 1 + len(q)) == (not star or not p or not left or len(q) <= len(right)), (p, q, args, r)


def law_typing_hints(rng):
    """get_type_hints of a class: the names in the order of their first appearance from the last class of the MRO to the first; the value of a name is that of the first class of the MRO that has it, with None as NoneType; and stripped unless include_extras. (Of a function: each annotation under its name; this is in the entry typing-get-type-hints.)"""
    cs = []
    val = lambda: rng.choice([None, "int", "None", lambda: 0]) if rng.random() < .3 else tmake(ttree(rng, 2, [int, str, type(None), *TV]))
    for i in range(rng.randrange(1, 5)):
        bases = sorted(rng.sample(cs, min(len(cs), rng.randrange(3))), key=lambda c: -len(c.__mro__))
        try:
            c = type(f"C{i}", tuple(bases) or (object,), {})
        except TypeError:
            continue
        c.__annotations__ = {k: v for k in rng.sample("abcde", rng.randrange(5)) if not isinstance(v := val(), types.FunctionType)}
        cs.append(c)
    def f():
        pass
    f.__annotations__ = dict(cs[-1].__annotations__)
    value = {"int": int, "None": type(None), None: type(None)}
    one = lambda v: value[v] if v is None or type(v) is str else v
    for o, mro in ((cs[-1], cs[-1].__mro__[-2::-1]), (f, [f])):
        want = {}
        for c in mro:
            for k, v in c.__annotations__.items():
                want[k] = one(v)
        got = typing.get_type_hints(o, include_extras=True)
        mro = mro[::-1]
        assert list(got) == list(dict.fromkeys(k for c in mro[::-1] for k in c.__annotations__)) and all(v == one(next(c.__annotations__[k] for c in mro if k in c.__annotations__)) for k, v in got.items())
        assert list(got.items()) == list(want.items()), (got, want)
        got = typing.get_type_hints(o)
        assert list(got.items()) == [(k, typing._strip_annotations(v)) for k, v in want.items()], (got, want)
        o.__no_type_check__ = True
        assert typing.get_type_hints(o) == {}


def law_typing_overload(rng):
    """After clear_overloads, get_overloads gives the decorated functions with this module and qualified name in their order, if no two begin at one line; and after clear_overloads none. A function without __module__, __qualname__ or __code__ is not among them."""
    typing.clear_overloads()
    names = [rng.choice(["f", "g", "C.f"]) for _ in range(rng.randrange(6))]
    ns, src = {"overload": typing.overload, "keep": []}, []
    for i, n in enumerate(names):
        body = [f"@overload", f"def {n[-1]}(x{i}): ...", f"keep.append({n[-1]})"]
        src += ["class C:", *("  " + b for b in body)] if n[0] == "C" else body
    src += ["def f(): ...", "def g(): ...", "class C:", "  def f(): ..."]
    exec("\n".join(src), ns)
    for _ in range(rng.randrange(3)):  # other modules and objects that are no functions
        f = types.FunctionType((lambda other: 0).__code__, {"__name__": "other"})
        f.__qualname__ = rng.choice(["f", "g", "C.f"])
        typing.overload(rng.choice([f, types.SimpleNamespace(__module__=__name__, __qualname__="f"), types.SimpleNamespace(__qualname__="f")]))
    got = {n: [f.__code__.co_varnames[0] for f in typing.get_overloads(o)] for n, o in (("f", ns["f"]), ("g", ns["g"]), ("C.f", ns["C"].f))}
    assert got == {n: [f"x{i}" for i, m in enumerate(names) if m == n] for n in got}
    typing.clear_overloads()
    assert typing.get_overloads(ns["f"]) == []


LAWS = {"http-chunked-law": (law_chunked, 1), "http-length-law": (law_length, 1), "http-writes-law": (law_writes, 1), "http-head-law": (law_head, 1), "http-order-law": (law_order, 1),
        "dis-oparg-law": (law_dis_oparg, 1), "dis-table-law": (law_dis_table, 1), "dis-gaps-law": (law_dis_gaps, 1), "dis-agree-law": (law_dis_agree, 1),
        "inspect-bind-exact-law": (law_bind_exact, 9), "inspect-partial-calls-law": (law_partial, 9),
        "inspect-signature-text-law": (law_sig_text, 9),
        "typing-subst-law": (law_typing_subst, 1), "typing-parts-law": (law_typing_parts, 1), "typing-subst-unproved": (law_typing_subst_wide, 1), "typing-parts-unproved": (law_typing_parts_wide, 1), "typing-strip-unproved": (law_typing_strip, 1), "typing-sets-law": (law_typing_sets, 1), "typing-annotated-law": (law_typing_annotated, 1),
        "typing-prepare-law": (law_typing_prepare, 1), "typing-hints-law": (law_typing_hints, 1), "typing-overload-law": (law_typing_overload, 1),
        "annotlib-string-law": (annotlib.law_string, 1), "annotlib-forward-law": (annotlib.law_forward, 1), "annotlib-evaluate-law": (annotlib.law_evaluate, 1), "annotlib-text-unproved": (annotlib.law_string_text, 1), **corelibs_email_laws.LAWS, **corelibs_subprocess_laws.LAWS, **corelibs_selectors_laws.LAWS, **corelibs_socketserver_laws.LAWS, **corelibs_threading_laws.LAWS, **corelibs_futures_laws.LAWS, **corelibs_net_laws.LAWS}

if __name__ == "__main__":
    lawtest.main(LAWS)
