"""Differential test of Lib/asyncio/base_events.py: names and addresses, transports, pipes, sub-processes, sendfile() and start_tls() of BaseEventLoop.

    python3 difftest/textlibs_aioconn.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiobase.py and textlibs_aioserve.py. self, the sockets, the files, the transports and the waiters write down what is asked of them. No socket is opened, no name is looked up, no process is started and nothing is waited for.
"""

import asyncio.exceptions
import asyncio.streams
import enum
import socket
import sys

import common
import textlibs_aioserve as V
from textlibs_aioserve import A, Aw, B, BAD, C, CANCEL, EXIT, F, Kls, M, Named, NS, Patch, T, U, Word, X, boolish, finished, flt, future, given_flag, known, meth, no, nothing, opt, r_, some, truly, yes, number

Text = B.Text
for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
L = M.BaseEventLoop
NOSEND = asyncio.exceptions.SendfileNotAvailableError
MODE = M.constants._SendfileMode
T.VALUES[type(MODE.FALLBACK)] = lambda x: {"m": "constants._SendfileMode." + x.name}
T.VALUES[socket.SocketKind] = lambda x: U.val(int(x))


class Member(enum.IntEnum):
    """A real member of an IntEnum, whose truth and repr() are written down"""
    __bool__ = lambda self: C.LAST[0].call("bool", (self,), {}, lambda w: int.__bool__(self))
    __repr__ = lambda self: C.LAST[0].call("repr", (self,), {}, lambda w: enum.IntEnum.__repr__(self))


ENUMS = [Member(c.__name__, {m.name: m.value for m in c}) for c in (socket.AddressFamily, socket.SocketKind, socket.AddressInfo)]
for k, c in enumerate(ENUMS):
    T.VALUES[c] = lambda x, k=k: {"o": 10 ** 6 * (k + 1) + x.value}
AF, SK, AI = ENUMS
assert int.__repr__(SK.SOCK_STREAM) == "1" and enum.IntEnum.__repr__(AF.AF_INET) == repr(socket.AF_INET) and enum.IntEnum.__repr__(AI.AI_PASSIVE) == repr(socket.AI_PASSIVE)
member = lambda c, *names: lambda w: getattr(c, w.rng.choice(names)) if w.rng.random() < .75 else small(w)


class Fun(Named):
    """A function of another module: it can be called, and stands by its name when it is passed on"""

    def __call__(self, *a, **k):
        return self.w.call(self.__dict__["called"], a, k, self.__dict__["give"], self.__dict__["exc"])


class Ans(Aw):
    """What is awaited, with an answer of a given kind"""

    def __await__(self):
        yield from ()
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        try:
            return self.w.call("await", (self,), {}, self.__dict__["give"], self.__dict__["exc"])
        finally:
            U.P.EXC[:] = old


shorter = lambda w: w.rng.choice([Span(w), Span(w), Span(w), 0, 2, True, flt(w, 0.25), None, "a", (1,), known([1]), b"a", 10 ** 400, known({})])


class Span(C.Num):
    """A time that is multiplied, and shown with three digits"""
    __sub__ = lambda self, o: self.w.call("-", (self, o), {}, shorter, [TypeError])
    __rsub__ = lambda self, o: self.w.call("-", (o, self), {}, shorter, [TypeError])
    __mul__ = lambda self, o: self.w.call("*", (self, o), {}, r_(Span, Span, 5, True, 0.0625, None, "a", (1,), 10 ** 400), [TypeError])
    __format__ = lambda self, spec: self.w.call("format", (self, *([spec] if spec else [])), {}, lambda w: w.rng.choice(["1.500", "é", ""]), [ValueError])


class Slices(A.Rows):
    """An address that is asked for its parts"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, Named(self.w, repr(k))), {}, (pair if k.start is None else tail), [TypeError, KeyError])


for c in (Fun, Ans, Span, Slices):
    c.__name__ = c.__qualname__ = "AnObject"


def ans(give, *exc):
    def f(w):
        if w.rng.random() > .985:
            return w.rng.choice([5, "a", None])
        r = Ans(w)
        r.__dict__.update(give=give, exc=list(exc) or EXIT)
        return r
    return f


def fun_of(w, n, give, exc):
    f = Fun(w, n)
    f.__dict__.update(called=n, give=give, exc=list(exc))
    return f


pair = lambda w: w.rng.choice([("h", 80), ("::1", 443), known(["h", 80]), "ab", bytes(b"ab")]) if w.rng.random() < .85 else w.rng.choice([(), (1,), "abc", None, 5, A.Rows(w, some), known(["h"]), (1, 2, 3)])
tail = lambda w: w.rng.choice([(), (), (0, 3), (1,), known([1]), "", A.Rows(w, some), None, 5])
wire = lambda w: X(w, {"is_closing": meth(no, EXIT), "close": meth(None, [RuntimeError]), "pause_reading": meth(None, [RuntimeError]), "resume_reading": X, "set_protocol": meth(None, [RuntimeError]), "get_extra_info": meth(some, [RuntimeError]),
                       **({"_sendfile_compatible": r_(MODE.TRY_NATIVE, MODE.TRY_NATIVE, MODE.TRY_NATIVE, MODE.FALLBACK, MODE.FALLBACK, MODE.UNSUPPORTED, None, "TRY_NATIVE", X)} if w.rng.random() < .97 else {}),
                       "_start_tls_compatible": r_(*[True] * 14, False, given_flag)}) if w.rng.random() < .98 else w.rng.choice([None, 5])
two = lambda w: (wire(w), X(w)) if w.rng.random() < .93 else w.rng.choice([(), (1,), None, 5, "ab", known([X(w), X(w)]), A.Rows(w, wire), (1, 2, 3)])
sock = lambda w: X(w, {"gettimeout": meth(r_(0, 0, 0, 0, lambda w: flt(w, 0.0), lambda w: flt(w, 0.5), None, 5, X), [OSError]), "type": number(*[1] * 15, 2), "setblocking": meth(None, [OSError]), "close": meth(None, [OSError])}) if w.rng.random() < .98 else w.rng.choice([None, 5])
file = lambda w: X(w, {"mode": r_(*["rb"] * 20, "r+b", "r", "", None, 5, ("b",), b"rb", Text("rb"), known_, X)} if w.rng.random() < .7 else {"fileno": meth(5, [OSError])}) if w.rng.random() < .97 else w.rng.choice([None, "a"])
known_ = lambda w: known(["b"])
clock = lambda w: flt(w, w.rng.choice([1.0, 1.5, 1.0625, 3.25, 1000.0, 1.0000005, 1.0005, 2.0015, 0.1, 0.3, 1.00049999, 1e6, 1e300, 1.7e308, -1.7e308, float("inf"), float("nan")])) if w.rng.random() < .93 else w.rng.choice([5, 0, True, Span(w), Span(w), None, "a", 10 ** 400])
infos = lambda w: known([(w.rng.choice([AF.AF_INET, AF.AF_INET6]), SK.SOCK_STREAM, 6, "", ("127.0.0.1", 80))] * w.rng.choice([1, 1, 2])) if w.op == "acnDebug" and w.rng.random() < .7 else known([(2, 1, 6, "", ("1.2.3.4", 80))][:w.rng.choice([0, 1, 1, 1])]) if w.rng.random() < .85 else w.rng.choice([None, (), (1,), X(w), 0])
slow = lambda w: flt(w, w.rng.choice([0.1, 0.1, 0.0, 1e9])) if w.rng.random() < .95 else w.rng.choice([0, None, "a", X(w)])
ME = {"_getaddrinfo_debug": X, "slow_callback_duration": slow, "time": meth(clock, [RuntimeError]), "run_in_executor": meth(ans(some, OSError, RuntimeError, CANCEL), [RuntimeError]), "_ensure_resolved": meth(ans(infos, OSError, OSError, CANCEL), [RuntimeError]),
      "_check_sendfile_params": meth(None, [ValueError, TypeError]), "_sock_sendfile_native": meth(ans(r_(0, 5, X), *[NOSEND] * 60, OSError), [NOSEND, RuntimeError]), "_sendfile_native": meth(ans(r_(0, 5, X), *[NOSEND] * 60, OSError), [NOSEND, RuntimeError]),
      "_sock_sendfile_fallback": meth(ans(r_(0, 5, X), OSError, CANCEL), [RuntimeError]), "_sendfile_fallback": meth(ans(r_(0, 5, X), OSError, CANCEL), [RuntimeError]), "create_future": meth(ans(some, OSError, CANCEL, KeyboardInterrupt), [RuntimeError]),
      "_make_ssl_transport": meth(wire, [ValueError, RuntimeError]), "_make_socket_transport": meth(wire, [ValueError, RuntimeError]), "_make_read_pipe_transport": meth(wire, [ValueError]), "_make_write_pipe_transport": meth(wire, [ValueError]),
      "_make_subprocess_transport": meth(ans(wire, OSError, CANCEL), [OSError, TypeError]), "_log_subprocess": meth(None, [RuntimeError]), "_create_connection_transport": meth(ans(two, OSError, CANCEL), [RuntimeError]),
      "call_soon": lambda w: X(w, ret=lambda w: X(w, {"cancel": meth(None, [RuntimeError])}))}
HARD = {"acnSockSend": {}, "acnSend": {}}
me = lambda w, gives={}: B.SelfL(w, {**B.ME, **ME})


def out(w):
    p = V.out(w)
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    one = lambda n, give=some, exc=(OSError,): fun_of(w, n, give, exc)
    new = [("socket", NS(SOCK_STREAM=1, SOCK_DGRAM=2, getaddrinfo=one("socket.getaddrinfo", infos), getnameinfo=one("socket.getnameinfo"))), ("ssl", NS(SSLContext=Kls(w, "ssl.SSLContext"))), ("sslproto", NS(SSLProtocol=fn("sslproto.SSLProtocol", tls, [ValueError]))),
           ("_ipaddr_info", fn("_ipaddr_info", r_(None, None, (2, 1, 6, "", ("1.2.3.4", 80)), X), [TypeError])), ("_check_ssl_socket", fn("_check_ssl_socket", None, [TypeError])), ("_format_pipe", fn("_format_pipe", r_("<pipe>", "<stdout>", "5", "é", X), [RuntimeError]))]
    return V.Both(p, Patch(*[(M, n, f) for n, f in new], (asyncio.streams, "StreamReaderProtocol", Kls(w, "StreamReaderProtocol"))))


buffer = lambda w: X(w, {"clear": meth(None, [BufferError])})
reader = lambda w: None if w.rng.random() < .2 else X(w, {"_buffer": lambda w: buffer(w) if w.rng.random() < .9 else w.rng.choice([None, 0, 5])}) if w.rng.random() < .97 else 5
tls = lambda w: X(w, {"_incoming": lambda w: X(w, {"write": meth(some, [RuntimeError])}), "connection_made": X, "_app_transport": some})


def add(name, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = name, Kls(w, "concurrent.futures.ThreadPoolExecutor")
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": outside, "bad": (0, 0, 0, .03, .1), "weight": 1, **k})


def co(f, n=None, **names):
    """The coroutine function f, whose coroutine is awaited when b holds. The test gives some of the arguments behind the first n by place: these are keyword-only in f."""
    names = list(names["some"]) if names else []

    def g(o, b, *a, **k):
        n_ = len(a) if n is None else n
        return finished(f(o, *a[:n_], **dict(zip(names, a[n_:])), **k), b)
    return g


host = r_("h", "é", "127.0.0.1", None, b"h", X, 5)
port = r_(80, 0, None, "http", X)
small = r_(0, 0, 0, 1, 2, 10, X, None, "a")
add("acnDebug", L._getaddrinfo_debug, host, port, member(AF, "AF_INET", "AF_INET6", "AF_UNSPEC"), member(SK, "SOCK_STREAM", "SOCK_DGRAM"), small, member(AI, "AI_PASSIVE", "AI_CANONNAME"), weight=8)
hints = opt(family=small, type=small, proto=small, flags=small)
add("acnInfo", co(L.getaddrinfo, 2, **hints), truly, host, port, weight=2, **hints)
add("acnName", co(L.getnameinfo), truly, some, **opt(flags=small))
address = lambda w: w.rng.choice([("h", 80), ("::1", 80, 0, 3), known(["h", 80]), ("h", None)]) if w.rng.random() < .8 else w.rng.choice([(), ("h",), None, 5, "ab", "abc", b"ab", bytearray(b"ab"), known({}), known({"a": 1}), known([1, 2, 3]), *[Slices(w, some) for _ in range(4)], flt(w, 1.5)])
finder = lambda w: X(w, {"getaddrinfo": meth(ans(infos, OSError, CANCEL), [RuntimeError])})
add("acnResolve", co(lambda o, a, l, **k: L._ensure_resolved(o, a, loop=l, **k), 2, **hints), truly, address, finder, weight=4, **hints)
add("acnServeInfo", co(L._create_server_getaddrinfo), truly, host, port, small, small, weight=2)
offset = r_(*[0, 5, 0, 100] * 7, 10 ** 5000, -10 ** 5000, -1, True, None, "a", lambda w: flt(w, 1.5), C.Num)
count = r_(*[None, 1, 100, None] * 7, 10 ** 5000, -10 ** 5000, 0, -1, True, False, "a", lambda w: flt(w, 1.5), C.Num, (1,))
switch = r_(True, True, True, False, given_flag)
sends_file = lambda f: lambda o, s, x, *a, **k: f(o, s, x, *a[:2], **dict(zip(["fallback"], a[2:])), **k)
sends = opt(offset=offset, count=count, fallback=switch)
add("acnSockSend", co(sends_file(L.sock_sendfile)), truly, sock, file, weight=5, **sends)
add("acnSockNative", co(L._sock_sendfile_native), truly, some, some, some, some)
add("acnCheck", L._check_sendfile_params, sock, file, offset, count, weight=5)
add("acnSend", co(sends_file(L.sendfile)), truly, wire, file, weight=5, **sends)
add("acnNative", co(L._sendfile_native), truly, some, some, some, some, weight=.3)
maker = lambda w: X(w, ret=X) if w.rng.random() < .97 else w.rng.choice([None, 5])
sec = r_(None, None, False, True, True, X, X, X, 0)
time_ = r_(None, None, None, 5, X, lambda w: flt(w, 1.5))
add("acnWire", co(L._create_connection_transport), truly, sock, maker, sec, host, weight=6, **opt(server_side=boolish, ssl_handshake_timeout=time_, ssl_shutdown_timeout=time_, context=r_(None, X)))


async def start_tls(o, t, p, c, m, **k):
    if not m:
        M.ssl = None
    return await L.start_tls(o, t, p, c, **k)


start_tls.__qualname__ = L.start_tls.__qualname__
speaker = lambda w: X(w, {"_stream_reader": reader} if w.rng.random() < .9 else {})
tls_ = opt(server_side=switch, server_hostname=host, ssl_handshake_timeout=time_, ssl_shutdown_timeout=time_)
add("acnTls", co(start_tls, 4, **tls_), truly, wire, speaker, X, r_(*[True] * 40, False), weight=8, **tls_)
accept = opt(ssl=sec, ssl_handshake_timeout=time_, ssl_shutdown_timeout=time_)
add("acnAccept", co(L.connect_accepted_socket, 2, **accept), truly, maker, sock, weight=5, **accept)
pipe = lambda w: X(w, {"fileno": meth(r_(5, 5, X), [ValueError])})
add("acnRead", co(L.connect_read_pipe), truly, maker, pipe, weight=2)
add("acnWrite", co(L.connect_write_pipe), truly, maker, pipe, weight=2)
stream = r_(None, -1, -1, -2, -2, 5, X, lambda w: flt(w, -2.0), "a")
add("acnLog", L._log_subprocess, r_("run", "run", "run", "é", "run", None, 5, X), stream, stream, stream, weight=3)
std = r_(-1, None, -2, 5, X)
off = r_(*[False] * 12, None, 0, True, given_flag)
nil = r_(*[None] * 12, "utf-8", "", X)
zero = r_(*[0] * 12, False, 1, -1, None, "a", X, lambda w: flt(w, 0.0))
KW = ["cwd", "env", "start_new_session", "é"]
kws = lambda w: known({n: some(w) for n in w.rng.sample(KW, w.rng.choice([0, 0, 1, 2]))})
spawn = lambda shell: opt(stdin=std, stdout=std, stderr=std, universal_newlines=off, shell=shell, bufsize=zero, encoding=nil, errors=nil, text=off)
command = lambda w: w.rng.choice(["ls -l", "é'", b"ls", "ls"]) if w.rng.random() < .9 else w.rng.choice([None, 5, known(["ls"]), ("ls",), bytearray(b"ls"), X(w), Text("ls")])
shell = spawn(r_(*[True] * 12, 1, False, None, given_flag))
add("acnShell", co(lambda o, f, c, kw, **k: L.subprocess_shell(o, f, c, **k, **kw), 3, **shell), truly, maker, command, kws, weight=6, **shell)
words = lambda w: tuple(some(w) for _ in range(w.rng.choice([0, 1, 1, 2])))
program = spawn(off)
add("acnExec", co(lambda o, f, c, a, kw, **k: L.subprocess_exec(o, f, c, *a, **k, **kw), 4, **program), truly, maker, command, words, kws, weight=6, **program)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
