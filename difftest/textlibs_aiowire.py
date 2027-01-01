"""Differential test of Lib/asyncio/selector_events.py: the connections that the event loop accepts, and the transports of sockets and datagrams.

    python3 difftest/textlibs_aiowire.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioselect.py. self, the loop, the sockets, the protocols, the buffers and the waiters are stand-ins that write down what is asked of them. No socket is opened and nothing is sent.
"""

import asyncio.base_events as BE
import asyncio.selector_events as M
import sys

import common
import textlibs_aioselect as W
from textlibs_aiosubproc import flt
from textlibs_aioselect import A, B, C, CANCEL, EXIT, F, L, N, NS, Patch, Q, T, U, V, X, Extra, Mask, View, addr, an_error, ans, boolish, buf, conn, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, wargs, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
NOW, CLASSES, ERRNO = [None], {}, [r_(24, 24, 23, 105, 12, 13, 9, None)]


def E(c):
    """An OSError whose errno is asked for: a class of its own with the same name"""
    if not (isinstance(c, type) and issubclass(c, OSError)) or c in CLASSES.values():
        return c
    if c not in CLASSES:
        CLASSES[c] = type(c.__name__, (c,), {"errno": property(lambda self: NOW[0].call("errno", (self,), {}, ERRNO[0], []))})
    return CLASSES[c]


for l in (U.P.EXC, U.ERR):
    l[:] = [E(e) for e in l]


class World(U.World):
    def call(self, name, args=(), kw={}, give=None, exc=None):
        NOW[0] = self
        return super().call(name, args, kw, give, [E(c) for c in exc] if exc else exc)


U.World = World
C.World.dress = staticmethod(E)


class Count(X):
    """A number that is no int"""
    __add__ = lambda self, o: self.w.call("+=" if sys._getframe(1).f_code.co_name != "_accept_connection" else "+", (self, o), {}, r_(1, 2, Index), [TypeError])
    __iadd__ = lambda self, o: self.w.call("+=", (self, o), {}, r_(1, 2, X), [TypeError])
    __isub__ = lambda self, o: self.w.call("-=", (self, o), {}, r_(0, 1, X), [TypeError])
    __ge__ = lambda self, o: self.w.call(">=", (self, o), {}, r_(False, True, X), [TypeError])


class Index(X):
    """A number that is no int, for range()"""
    __index__ = lambda self: self.w.call("__index__", (self,), {}, r_(0, 1, 2, 3, True), [TypeError])


class Part(View):
    """A part of the buffer, whose length is that of a few bytes"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 2, 3), [ValueError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, Part, [ValueError])


for c in (Count, Index, Part):
    c.__name__ = c.__qualname__ = "AnObject"
BLOCK = [BlockingIOError] * 3 + [InterruptedError]
SENT = [*BLOCK, OSError, ConnectionResetError, BrokenPipeError, TypeError, *EXIT]
TOLD = [RuntimeError, OSError, ValueError, *EXIT]
piece = r_(Part, Part, Part, b"ab", b"abcd", b"", bytearray(b"abc"))
waiter = lambda w: X(w, {"set_result": nothing(RuntimeError), "set_exception": nothing(RuntimeError, TypeError)})


def buffered(make):
    """The deque _buffer: now and then it is not empty for ever"""
    def it(w):
        return X(w, {"append": nothing(MemoryError), "appendleft": nothing(MemoryError), "clear": nothing(RuntimeError), "popleft": meth(make, [IndexError, *BLOCK[-1:]])})
    return it


def sock(w):
    if w.rng.random() > .98:
        return None
    return X(w, {"fileno": meth(r_(5, 5, 7, -1), [OSError]), "close": nothing(OSError), "getsockname": meth(addr, [OSError, ValueError]), "getpeername": meth(addr, [OSError, OSError, ValueError]), "shutdown": nothing(OSError),
                 "recv": meth(r_(b"ab", b"ab", b"x", b"", X), SENT), "recv_into": meth(r_(2, 5, 0, X), SENT), "recvfrom": meth(lambda w: (w.rng.choice([b"ab", b""]), addr(w)) if w.rng.random() < .96 else w.rng.choice([(1,), None, (1, 2, 3)]), SENT),
                 "send": meth(r_(2, 2, 2, 1, 0, 3), SENT), "sendto": meth(r_(2, 0, X), SENT), "sendmsg": meth(r_(2, 5, 0), SENT)})


protocol = lambda w: X(w, {"connection_made": X, "connection_lost": nothing(*TOLD), "get_buffer": meth(r_(View, View, bytearray(b"abc"), bytearray(), b"", None), TOLD), "buffer_updated": nothing(*TOLD), "data_received": nothing(*TOLD), "eof_received": meth(r_(None, False, True, X), TOLD), "error_received": nothing(*TOLD), "datagram_received": nothing(*TOLD)}) if w.rng.random() < .98 else None
loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "_remove_reader": meth(no, [RuntimeError]), "_remove_writer": meth(no, [RuntimeError]), "create_future": meth(waiter, [RuntimeError]), "_transports": lambda w: Q.Pipes(w)}) if w.rng.random() < .98 else None
lost = r_(0, 0, 0, 0, 0, 1, 4, 5, 6, Count)
STATE = {**W.WIRE, "_sock": sock, "_loop": loop, "_protocol": protocol, "_buffer": buffered(piece), "_buffer_size": r_(0, 5, 70000, Count), "_conn_lost": lost, "_closing": r_(False, False, False, True, boolish), "_eof": r_(False, False, False, False, False, True, boolish), "_empty_waiter": maybe(waiter, .75), "_write_ready": meth(None, TOLD), "_read_ready_cb": meth(X, TOLD), "max_size": r_(262144, X),
         **{n: X for n in ("_read_ready__get_buffer", "_read_ready__data_received", "_write_sendmsg", "_write_send", "_sendto_ready", "_add_reader", "_read_ready")}, **{n: nothing(RuntimeError) for n in ("_read_ready__on_eof", "_fatal_error", "_maybe_pause_protocol", "_maybe_resume_protocol", "_call_connection_lost", "_add_writer", "_call_soon", "close")},
         "_get_sendmsg_buffer": meth(X, [RuntimeError]), "_adjust_leftover_buffer": nothing(TypeError, *BLOCK), "_header_size": 8, "_address": r_(None, None, ("h", 80), ("h", 80), "/tmp/é", b"\0a", ()), "_extra": lambda w: Extra(w, {}, r_(None, None, ("h", 80), X))}


def transport_of(cls):
    class Wire(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
            return super().__getattribute__(n)
    Wire.__name__ = Wire.__qualname__ = "AnObject"
    return Wire


SW, SG = M._SelectorSocketTransport, M._SelectorDatagramTransport
OF_SW, OF_SG = transport_of(SW), transport_of(SG)
gram_piece = lambda w: (w.rng.choice([b"ab", b"", b"abc", b"abc"]), addr(w)) if w.rng.random() < .97 else w.rng.choice([(1,), None, (1, 2, 3)])
wire = {"self_": lambda w, gives={}: OF_SW(w, {**STATE, **({"_conn_lost": r_(0, 0, 0, 0, 0, 0, 0, 1, Count)} if w.op in ("akwSendMsg", "akwSend", "akwInto", "akwRead") else {"_server": maybe(W.server, .1)} if w.op == "akwInit" else {})})}
gram = {"self_": lambda w, gives={}: OF_SG(w, {**STATE, "_buffer": buffered(gram_piece), **({"_server": maybe(W.server, .9)} if w.op == "akgInit" else {})})}
secure = lambda w: X(w, {"_app_transport": X})
made = lambda w: X(w, {"close": nothing(RuntimeError, OSError)})
copied = lambda w: X(w, {"copy": meth(X, [RuntimeError])})

def sure(*a):
    """A method as meth() makes it, which is for the most part one that can be called: the loop of accept asks for so many"""
    make = meth(*a)

    def give(w):
        v = make(w)
        while not isinstance(v, X) and w.rng.random() < .9:
            v = make(w)
        return v
    return give


LOOP = {**W.ME, "call_exception_handler": nothing(RuntimeError), "call_later": meth(X, [RuntimeError]), "create_task": sure(X, [RuntimeError]), "_start_serving": X, "_accept_connection": X, "_accept_connection2": sure(X, [RuntimeError]), "_make_ssl_transport": meth(made, TOLD), "_make_socket_transport": meth(made, TOLD), "_add_reader": meth(X, [RuntimeError, OSError])}
me = {"self_": lambda w, gives={}: W.Me(w, LOOP)}


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    buffer_class = N.Named(w, "protocols.BufferedProtocol")

    def isinstance_(v, c):
        real = (bytes, bytearray, memoryview) if isinstance(c, tuple) else ()
        return w.call("isinstance", (v, real or c), {}, lambda w: w.rng.choice([True, True, True, True, False, X(w)] if real else [True, False, X(w)]) if isinstance(v, U.P.Obj) else isinstance(v, real), [])

    def bytes_(v):
        return w.call("bytes", (v,), {}, lambda w: w.rng.choice([b"ab", b""]), [TypeError, MemoryError]) if isinstance(v, U.P.Obj) else bytes(v)
    return V.Both(W.out(w), Patch((M, "isinstance", isinstance_), (M, "bytes", bytes_), (M, "memoryview", fn("memoryview", Part, [TypeError])), (M, "itertools", NS(islice=fn("itertools.islice", X, []))),
                                  (M, "protocols", NS(BufferedProtocol=buffer_class)), (M, "futures", NS(_set_result_unless_cancelled=N.Named(w, "futures._set_result_unless_cancelled"))), (M, "sslproto", NS(SSLProtocol=fn("sslproto.SSLProtocol", secure, [ValueError]))),
                                  (M, "_SelectorSocketTransport", fn("_SelectorSocketTransport", X)), (M, "_SelectorDatagramTransport", fn("_SelectorDatagramTransport", X)), (BE, "_set_nodelay", fn("base_events._set_nodelay", None, [OSError]))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


limit = r_(None, lambda w: flt(w, 60.0), lambda w: flt(w, 2.5), 5, 0, X)
context = maybe(copied, .3)
factory = meth(r_(X, X, X, X, None), TOLD)
extra = maybe(lambda w: Extra(w) if w.rng.random() < .9 else known({"peername": 1}))
SOCK = dict(extra=extra, server=maybe(X), context=context)
add("akvSock", lambda o, s, p, *a, **k: L._make_socket_transport(o, s, p, *a[:1], **dict(zip(SOCK, a[1:])), **k), sock, X, **me, **opt(waiter=maybe(X), **SOCK))
TLS = dict(server_side=r_(True, False), server_hostname=r_("h", None), extra=extra, server=maybe(X), ssl_handshake_timeout=limit, ssl_shutdown_timeout=limit, context=context)
add("akvTls", lambda o, s, p, c, *a, **k: L._make_ssl_transport(o, s, p, c, *a[:1], **dict(zip(TLS, a[1:])), **k), sock, X, X, **me, **opt(waiter=maybe(X), **TLS), weight=1.5)
add("akvGram", L._make_datagram_transport, sock, X, **me, **opt(address=addr, waiter=maybe(X), extra=extra))
number = r_(*[0, 0, 0, 1, 1, 2, 3] * 4, 100, -1, -5, True, None, "a", lambda w: flt(w, 1.0), Count)
SERVE = dict(sslcontext=maybe(X), server=maybe(X), backlog=number, ssl_handshake_timeout=limit, ssl_shutdown_timeout=limit, context=context)
add("akvStart", L._start_serving, X, sock, **me, **opt(**SERVE), weight=1.5)
add("akvAccept", L._accept_connection, X, lambda w: X(w, {"fileno": meth(r_(5, 7), [OSError]), "accept": sure(W.accepted, [*BLOCK, *[ConnectionAbortedError] * 2, *[OSError] * 4, TypeError, *EXIT])}), **me, **opt(**SERVE), weight=12, bad=(0, 0, 0, .04))
SERVE2 = dict(sslcontext=r_(None, None, X, 0), server=maybe(X), ssl_handshake_timeout=limit, ssl_shutdown_timeout=limit, context=context)
add("akvTwo", lambda o, b, *a, **k: Q.N.finished(L._accept_connection2(o, *a, **k), b), W.is_awaited, lambda w: factory(w), conn, lambda w: Extra(w), **me, **opt(**SERVE2), weight=7)

# ---- _SelectorSocketTransport
add("akwInit", SW.__init__, loop, sock, protocol, **wire, **opt(waiter=maybe(X), extra=extra, server=maybe(W.server), context=maybe(X)), weight=6)
add("akwSetProto", SW.set_protocol, protocol, **wire)
for n in ("_read_ready", "_get_sendmsg_buffer", "can_write_eof", "_reset_empty_waiter"):
    add("akwOne_" + n, getattr(SW, n), **wire, weight=.5)
add("akwInto", SW._read_ready__get_buffer, **wire, weight=5)
add("akwRead", SW._read_ready__data_received, **wire, weight=4)
add("akwEof", SW._read_ready__on_eof, **wire, weight=3)
data = lambda w: w.rng.choice([b"ab", b"ab", b"abc", b"", bytearray(b"ab"), bytearray(), View(w), View(w), View(w), *([None, "text", 5, (1, 2), known([1]), known({})] if w.rng.random() < .15 else [b"x"])])
add("akwWrite", SW.write, data, **wire, weight=8)
add("akwSendMsg", SW._write_sendmsg, **wire, weight=8)
add("akwTrim", SW._adjust_leftover_buffer, r_(0, 1, 2, 3, 4, 5, 6, True, -1), **wire, weight=4)
add("akwSend", SW._write_send, **wire, weight=10)
add("akwWriteEof", SW.write_eof, **wire, weight=2)
add("akwLines", SW.writelines, lambda w: w.rng.choice([rows(data, 0, 1, 2, 3)(w)] * 9 + [(b"a", b"b"), None, ()]), **wire, weight=7)
add("akwGone", SW._call_connection_lost, maybe(an_error), **wire, weight=4)
add("akwMake", SW._make_empty_waiter, **wire, weight=2)
add("akwClose", SW.close, **wire, weight=3)

# ---- _SelectorDatagramTransport
add("akgInit", SG.__init__, loop, sock, protocol, **gram, **opt(address=addr, waiter=maybe(X), extra=extra), weight=5)
add("akgSize", SG.get_write_buffer_size, **gram, weight=.5)
add("akgRead", SG._read_ready, **gram, weight=4)
add("akgSend", SG.sendto, data, **gram, **opt(addr=r_(None, None, ("h", 80), ("h", 80), ("h", 81), "/tmp/é", b"\0a", X)), weight=10)
add("akgNext", SG._sendto_ready, **gram, weight=8)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), f(w))[1])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
