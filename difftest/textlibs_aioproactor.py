"""Differential test of Lib/asyncio/proactor_events.py.

    python3 difftest/textlibs_aioproactor.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiowire.py. self, the loop, the proactor, its futures, the sockets, the protocols, the buffers and the waiters are stand-ins that write down what is asked of them. The proactor of Windows is not used: no socket is opened, no signal handler is set and no file is read, and socket, signal, threading, os, warnings and the logger are stand-ins in the module.
"""

import asyncio.proactor_events as M
import io
import sys
import types

import common
import textlibs_aiowire as Y
from textlibs_aiowire import A, B, C, CANCEL, E, EXIT, F, N, NS, Patch, Q, T, U, V, W, X, Extra, addr, an_error, ans, boolish, buf, conn, flt, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
Y.ERRNO[0] = r_(5, 22, None)
C.World.aims = {"getsockname": .2, "getpeername": .2, "eof_received": .5, "data_received": .5, "protocols._feed_data_to_buffered_proto": .6, "result": .35, "recv_into": .4, "recvfrom": .3, "recv": .25, "send": .4, "sendto": .4, "accept": .4, "fileno": .05, "seek": .1}
L = M.BaseProactorEventLoop
BT, RT, WT, PT, GT, DT, TT = M._ProactorBasePipeTransport, M._ProactorReadPipeTransport, M._ProactorBaseWritePipeTransport, M._ProactorWritePipeTransport, M._ProactorDatagramTransport, M._ProactorDuplexPipeTransport, M._ProactorSocketTransport
SERVE = next(c for c in L._start_serving.__code__.co_consts if isinstance(c, types.CodeType))
NEXT = next(c for c in GT._loop_writing.__code__.co_consts if isinstance(c, types.CodeType))
HELD = ("self", "protocol_factory", "sock", "sslcontext", "server", "ssl_handshake_timeout", "ssl_shutdown_timeout")
assert set(SERVE.co_freevars) == {*HELD, "loop"} and NEXT.co_freevars == ("self",)


def function(f):
    """The functions that _start_serving() and _loop_writing() make: they are known by what they hold on to."""
    v = dict(zip(f.__code__.co_freevars, [c.cell_contents for c in f.__closure__]))
    if f.__code__ is NEXT:
        return [{"m": "write_next"}, U.val(v["self"])]
    assert f.__code__ is SERVE and v["loop"] is f and f.__defaults__ == (None,)
    return [{"m": "loop"}, *(U.val(v[n]) for n in HELD)]


T.VALUES[types.FunctionType] = function


class Number(Y.Count):
    """A number that is no int"""
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, r_(1, 2, X), [TypeError])
    __eq__, __ne__ = [(lambda n: lambda self, o: self.w.call(n, (self, o), {}, r_(True, False, False, X), [TypeError]) if type(o) is int else self is o if n == "==" else self is not o)(n) for n in ("==", "!=")]
    __gt__ = lambda self, o: self.w.call(">", (self, o), {}, r_(False, True, True, X), [TypeError])
    __hash__ = object.__hash__


class Data(Y.View):
    """A memoryview, or an object that is no buffer"""
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(True, True, False, X), [TypeError]) if type(o) is bytes else self is o
    __hash__ = object.__hash__


class Buf(X):
    """The bytearrays _data and _buffer, and the deque _buffer"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 2, 2, 100), [ValueError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, Data, [ValueError, TypeError])


class Futures(C.Dict):
    """The dict _accept_futures"""


for c in (Number, Data, Buf, Futures):
    c.__name__ = c.__qualname__ = "AnObject"
    c.__module__ = "builtins"
TOLD = [RuntimeError, OSError, ValueError, *EXIT]
READS = [ConnectionAbortedError, ConnectionAbortedError, ConnectionResetError, ConnectionResetError, OSError, CANCEL, CANCEL, ValueError, *EXIT]
SENDS = [ConnectionResetError, ConnectionResetError, OSError, CANCEL, ValueError, *EXIT]
length = r_(0, 1, 2, 2, 5, 100, 65536, True, Number)
flag = r_(False, False, False, True, boolish)
hooks = {"add_done_callback": nothing(RuntimeError), "cancel": meth(yes, [RuntimeError])}
two = lambda w: (w.rng.choice([b"ab", b"ab", b""]), addr(w)) if w.rng.random() < .95 else w.rng.choice([(1,), None, (1, 2, 3), 5])


def result(w):
    """What a future of the transport gives"""
    if w.op == "aprLoop":
        return meth(length, READS)(w)
    if w.op == "apgLoop":
        return meth(lambda w: two(w) if getattr(w, "far", True) else w.rng.choice([b"ab", b"ab", b"", Data(w)]), READS)(w)
    if w.op == "apwClosed":
        return meth(r_(*[b""] * 6, b"a", bytearray(), None, "", 0, Data), [CANCEL, OSError])(w)
    if w.op == "apvLoop":
        return meth(W.accepted, [OSError, OSError, CANCEL, CANCEL, RuntimeError, *EXIT])(w)
    return meth(r_(2, 0, None), SENDS)(w)


fut = lambda w: X(w, {**hooks, "done": meth(r_(True, True, True, True, False, X) if w.op == "aprLoop" else r_(False, False, True, X), [RuntimeError]), "result": result, "cancelled": meth(r_(False, False, False, False, True, X), [RuntimeError])})


def the(w):
    """The one future that is at work: self has it, and the callback is called with it."""
    if "the" not in w.__dict__:
        w.the = fut(w)
    return w.the


mine = lambda p, q=.5: lambda w: the(w) if w.rng.random() < p else None if w.rng.random() < q else fut(w)
waiter = lambda w: X(w, {"done": meth(r_(False, False, True, X), [RuntimeError]), "set_result": nothing(RuntimeError), "set_exception": nothing(RuntimeError, TypeError)})


def sock(w):
    if w.rng.random() > .98:
        return None
    return X(w, {"fileno": meth(r_(5, 5, 7, -1, True, Number), [OSError]), "close": nothing(OSError), "getsockname": meth(addr, [OSError, OSError, ValueError]), "getpeername": meth(addr, [OSError, OSError, ValueError]), "shutdown": nothing(OSError), "setblocking": nothing(OSError), "gettimeout": meth(r_(0, 0, 0, 0.0, None, 5, Number), [OSError])})


proactor = lambda w: X(w, {**{n: meth(fut, READS if "recv" in n else SENDS) for n in ("recv", "recv_into", "recvfrom", "send", "sendto")}}) if w.rng.random() < .98 else None
loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "call_soon": meth(X, [RuntimeError]), "call_exception_handler": nothing(RuntimeError), "create_future": meth(waiter, [RuntimeError]), "_proactor": proactor}) if w.rng.random() < .985 else None
protocol = lambda w: X(w, {"connection_made": X, "connection_lost": nothing(*TOLD), "data_received": nothing(*TOLD), "eof_received": meth(r_(None, False, True, X), TOLD), "error_received": nothing(*TOLD), "datagram_received": nothing(*TOLD)}) if w.rng.random() < .98 else None
piece = lambda w: (w.rng.choice([b"ab", b"", b"abc", b"abc"]), addr(w)) if w.rng.random() < .97 else w.rng.choice([(1,), None, (1, 2, 3)])


def buffer(w):
    gram = w.op.startswith("apg")
    if w.rng.random() < (.02 if gram else .5):
        return None
    return Buf(w, {"extend": nothing(MemoryError, BufferError), "append": nothing(MemoryError), "popleft": meth(piece, [IndexError])})


READER = ("aprLoop", "apgLoop", "apwClosed")
is_closing = lambda w: w.rng.choice([False] * 7 + [True]) if w.op in ("aprLoop", "apgLoop", "apwClosed", "aprPause", "aprResume", "apbClose", "apsEof") and w.rng.random() < .9 else flag(w)


def far(w):
    """_address of a datagram transport; what the future of a read gives goes with it for the most part."""
    a = w.rng.choice([None, None, ("h", 80), ("h", 80), "/tmp/é", b"\0a", ()])
    w.far = (a is None) != (w.rng.random() < .05)
    return a


state = {**{n: v for n, v in Y.STATE.items() if n in ("_extra", "_server", "_set_write_buffer_limits", "set_protocol", "__class__")}, "_sock": maybe(sock, .06), "_loop": loop, "_protocol": protocol, "_buffer": buffer, "_closing": is_closing, "_called_connection_lost": flag, "_eof_written": flag, "_paused": flag, "_empty_waiter": maybe(waiter, .7), "_conn_lost": r_(0, 0, 0, 0, 0, 0, 1, 4, 5, 6, Number),
         "_read_fut": lambda w: mine(.93)(w) if w.op in READER else maybe(fut, .5)(w), "_write_fut": lambda w: mine(.85, .8)(w) if w.op in ("apwLoop", "apgWrite") else maybe(fut, .6)(w), "_pending_write": r_(0, 0, 0, 5, Number), "_pending_data_length": r_(-1, -1, -1, 0, 5, 65536, Number), "_data": Buf, "_buffer_size": r_(0, 5, 70000, Number), "_address": far, "max_size": r_(262144, X), "_header_size": 8,
         **{n: X for n in ("_loop_reading", "_loop_writing", "_call_connection_lost", "_data_received", "_pipe_closed")}, **{n: nothing(RuntimeError, *EXIT) for n in ("_set_extra", "_force_close", "_fatal_error", "_eof_received", "close", "_maybe_pause_protocol", "_maybe_resume_protocol")}}
state["_data_received"] = lambda w: meth(None, TOLD)(w) if w.op == "aprLoop" else X(w)
state["_loop_writing"] = lambda w: meth(None, [RuntimeError])(w) if w.op in ("apwWrite", "apgSend", "apgNext") else X(w)


def transport_of(cls):
    class Wire(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
            return super().__getattribute__(n)
    Wire.__name__ = Wire.__qualname__ = "AnObject"
    return {"self_": lambda w, gives={}: Wire(w, {**state, **({"_server": maybe(W.server, .1)} if "Init" in w.op else {}), **({"_closing": r_(True, True, True, False, boolish)} if w.op == "apbForce" else {}), **({"_pending_data_length": r_(-1, -1, -1, -1, 5, Number), "_paused": r_(False, False, False, False, True, boolish)} if w.op == "aprData" else {})})}


base, read, write, pipe, gram, duplex, wire = map(transport_of, (BT, RT, WT, PT, GT, DT, TT))


class World(U.World):
    def call(self, name, args=(), kw={}, give=None, exc=None):
        """The dict of a keyword argument that is made for this call has a name of its own."""
        x = kw.get("extra")
        if self.__dict__.get("op") == "apvLoop" and type(x) is dict and id(x) not in U.NEW:
            U.NEW[id(x)] = len(self.log), 0, x
        return super().call(name, args, kw, give, exc)


U.World = World


class Picker(X):
    """The proactor that __init__() gets, whose class is asked for by the module"""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
        return super().__getattribute__(n)


Picker.__name__ = Picker.__qualname__ = "AnObject"


class Me(A.Me, L):
    __del__ = lambda self: None


Me.__name__ = Me.__qualname__ = "AnObject"
answers = {n: meth(ans(r_(0, 5, b"ab", None, X), OSError, CANCEL, KeyboardInterrupt), [OSError, TypeError]) for n in ("recv", "recv_into", "recvfrom", "recvfrom_into", "send", "sendto", "connect", "accept")}


def proactor_of(w):
    if w.op in ("aplSelf", "apvLoop"):
        return X(w, {"recv": meth(fut, [OSError, *READS]), "accept": meth(fut, [OSError, OSError, CANCEL, RuntimeError, *EXIT])}) if w.rng.random() < .98 else None
    return X(w, {**answers, "set_loop": nothing(RuntimeError), "close": nothing(OSError), "_stop_serving": nothing(OSError), "sendfile": sure(ans(None, *[OSError] * 2, CANCEL), OSError)}) if w.rng.random() < .985 else None


def sure(give, *exc):
    """A method that can be called most of the time, and that does not fail often: a loop asks for it again and again."""
    def it(w):
        v = meth(give, list(exc))(w)
        while not isinstance(v, X) and w.rng.random() < .9:
            v = meth(give, list(exc))(w)
        return v
    return it


futures = lambda w: Futures(w, {"values": meth(rows(fut, 0, 1, 2, 3), [RuntimeError]), "clear": nothing(RuntimeError), "pop": meth(maybe(fut, .3), [TypeError, KeyError])}, fut) if w.rng.random() < .98 else None
ME = {**W.ME, "_proactor": proactor_of, "_self_reading_future": lambda w: mine(.9)(w) if w.op == "aplSelf" else maybe(fut)(w), "_accept_futures": futures, "_ssock": sock, "_csock": W.sock, "_loop_self_reading": X, "call_exception_handler": nothing(RuntimeError), "call_soon": meth(X, [RuntimeError]), "_stop_accept_futures": nothing(RuntimeError),
      "_make_socket_transport": meth(X, TOLD), "_make_ssl_transport": meth(X, TOLD), "sock_sendfile": meth(ans(r_(0, 5, X), OSError, CANCEL), [RuntimeError])}
me = {"self_": lambda w, gives={}: Me(w, ME)}


def threads(w):
    def main(w):
        if "main" not in w.__dict__:
            w.main = X(w)
        return w.main
    return NS(current_thread=w.fn("threading.current_thread", lambda w: main(w) if w.rng.random() < .75 else X(w), []), main_thread=w.fn("threading.main_thread", main, []))


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    log = lambda n: fn("logger." + n, None, [OSError])
    named = lambda n: N.Named(w, n)
    buffered = named("protocols.BufferedProtocol")

    def isinstance_(v, c):
        if isinstance(v, BaseException):        # its class is known
            return isinstance(v, c)
        real = (bytes, bytearray, memoryview) if isinstance(c, tuple) else ()
        return w.call("isinstance", (v, real or c), {}, lambda w: w.rng.choice([True, True, True, True, False, X(w)] if real else [True, False, False, X(w)]) if isinstance(v, U.P.Obj) else isinstance(v, real), [])

    def bytes_(v):
        return w.call("bytes", (v,), {}, lambda w: w.rng.choice([b"ab", b""]), [TypeError, MemoryError]) if isinstance(v, U.P.Obj) else bytes(v)
    stat = lambda w: X(w, {"st_size": r_(0, 1000, 1000, 2 ** 33, 2 ** 62 + 5)})
    secure = lambda w: X(w, {"_app_transport": X})
    return V.Both(Y.out(w), Patch((M, "isinstance", isinstance_), (M, "bytes", bytes_), (M, "hasattr", lambda o, n: w.call("hasattr", (o, n), {}, r_(True, True, True, False), [])), (M, "bytearray", fn("bytearray", Buf, [MemoryError])), (M, "memoryview", fn("memoryview", Data, [TypeError])), (M, "collections", NS(deque=fn("collections.deque", Buf, []))),
                                  (M, "logger", NS(debug=log("debug"), warning=log("warning"))), (M, "trsock", NS(TransportSocket=fn("trsock.TransportSocket", X, []))), (M, "protocols", NS(BufferedProtocol=buffered, _feed_data_to_buffered_proto=fn("protocols._feed_data_to_buffered_proto", None, TOLD))), (M, "futures", NS(_set_result_unless_cancelled=named("futures._set_result_unless_cancelled"))),
                                  (M, "sslproto", NS(SSLProtocol=fn("sslproto.SSLProtocol", secure, [ValueError]))), (M, "socket", NS(error=OSError, SHUT_RDWR=2, SHUT_WR=1, socketpair=fn("socket.socketpair", lambda w: (sock(w), sock(w)) if w.rng.random() < .97 else w.rng.choice([(1,), (1, 2, 3)]), [OSError]))), (M, "signal", NS(set_wakeup_fd=fn("signal.set_wakeup_fd", -1, [ValueError, OSError]))), (M, "threading", threads(w)),
                                  (M, "os", NS(fstat=fn("os.fstat", stat, [OSError, OSError, ValueError]))), *((M, n, fn(n, X, [RuntimeError])) for n in ("_ProactorSocketTransport", "_ProactorDatagramTransport", "_ProactorDuplexPipeTransport", "_ProactorReadPipeTransport", "_ProactorWritePipeTransport") if w.op.startswith("apl"))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool, Y.NOW[0] = n, None, w
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


free = {"self_": None}
an_error = lambda w: U.P.make(E(w.rng.choice([OSError, OSError, ConnectionResetError, RuntimeError, ValueError, CANCEL])), w.rng.choice(["", "m", "é"]))
START = dict(waiter=maybe(X), extra=Y.extra, server=maybe(W.server))

# ---- the base
add("apbExtra", M._set_socket_extra, lambda w: X(w, {"_extra": Extra, "_loop": loop}), sock, **free, weight=5)
add("apbInit", BT.__init__, loop, sock, protocol, **base, **opt(**START), weight=6)
add("apbRepr", BT.__repr__, **base, weight=5)
add("apbPipe", BT._set_extra, sock, **base, weight=.5)
add("apbSetProto", BT.set_protocol, protocol, **base, weight=.5)
add("apbGetProto", BT.get_protocol, **base, weight=.5)
add("apbClosing", BT.is_closing, **base, weight=.5)
add("apbClose", BT.close, **base, weight=3)


def deleted(o, *a, **k):
    """The default of _warn was bound when the module was read; here the stand-in is in its place."""
    real = BT.__del__.__defaults__
    BT.__del__.__defaults__ = (o.w.fn("warnings.warn", None, [ResourceWarning]),)
    try:
        return BT.__del__(o, *a, **k)
    finally:
        BT.__del__.__defaults__ = real


add("apbDel", deleted, **base, **opt(_warn=X), weight=2)
add("apbFatal", BT._fatal_error, an_error, **base, **opt(message=r_("Fatal error on pipe transport", "", None, X)), weight=4)
add("apbForce", BT._force_close, maybe(an_error), **base, weight=6)
add("apbLost", BT._call_connection_lost, maybe(an_error), **base, weight=6)
add("apbSize", BT.get_write_buffer_size, **base)

# ---- reading
add("aprInit", RT.__init__, loop, sock, protocol, **read, **opt(**START, buffer_size=r_(65536, 0, 1, X)), weight=7)
add("aprReading", RT.is_reading, **read)
add("aprPause", RT.pause_reading, **read, weight=2)
add("aprResume", RT.resume_reading, **read, weight=5)
add("aprEof", RT._eof_received, **read, weight=3)
add("aprData", RT._data_received, r_(b"ab", b"ab", Data, b""), length, **read, weight=5)
add("aprLoop", RT._loop_reading, **read, **opt(fut=mine(.97, .9)), weight=18, bad=(0, 0, 0, .02))

# ---- writing
data = lambda w: w.rng.choice([b"ab", b"ab", b"abc", b"", bytearray(b"ab"), bytearray(), Data(w), Data(w), Data(w), *([None, "text", 5, (1, 2), known([1]), known({})] if w.rng.random() < .15 else [b"x"])])
add("apwWrite", WT.write, data, **write, weight=8)
add("apwLoop", WT._loop_writing, **write, **opt(f=mine(.85, .9), data=r_(None, None, b"ab", b"")), weight=14)
for n, f in ("Can", WT.can_write_eof), ("Eof", WT.write_eof), ("Abort", WT.abort), ("Reset", WT._reset_empty_waiter):
    add("apw" + n, f, **write, weight=.5)
add("apwMake", WT._make_empty_waiter, **write, weight=2)
add("apwInit", PT.__init__, loop, sock, protocol, **pipe, **opt(**START), weight=5)


def worded(f):
    """f, whose AssertionError with objects has the text that str() gives when it is raised; a __repr__() that raises then comes out"""
    def g(*a):
        x = None
        try:
            return f(*a)
        except AssertionError as e:
            x = e
        raise AssertionError(str(x)) if type(x) is AssertionError else x
    return g


add("apwClosed", worded(PT._pipe_closed), mine(.95, .1), **pipe, weight=6)
add("apsFalse", DT.can_write_eof, **duplex, weight=.3)
add("apsNever", DT.write_eof, **duplex, weight=.3)
add("apsInit", TT.__init__, loop, sock, protocol, **wire, **opt(**START), weight=6)
add("apsExtra", TT._set_extra, sock, **wire, weight=2)
add("apsEof", TT.write_eof, **wire, weight=2)

# ---- datagrams
add("apgInit", GT.__init__, loop, sock, protocol, **gram, **opt(address=addr, waiter=maybe(X), extra=Y.extra), weight=5)
add("apgSize", GT.get_write_buffer_size, **gram, weight=.5)
add("apgForce", GT._force_close, maybe(an_error), **gram, weight=3)
add("apgSend", GT.sendto, data, **gram, **opt(addr=r_(None, None, ("h", 80), ("h", 80), ("h", 81), "/tmp/é", b"\0a", X)), weight=10)
add("apgWrite", GT._loop_writing, **gram, **opt(fut=mine(.85, .9)), weight=12)
add("apgNext", lambda o: types.FunctionType(NEXT, M.__dict__, "write_next", (), (types.CellType(o),))(), **gram)
add("apgLoop", GT._loop_reading, **gram, **opt(fut=mine(.9, .9)), weight=14)

# ---- the loop
add("aplInit", L.__init__, lambda w: Picker(w, {"set_loop": nothing(RuntimeError)}), **me, weight=3)
add("aplClose", L.close, **me, weight=5)
add("aplPipeEnd", L._close_self_pipe, **me, weight=2)
add("aplPipe", L._make_self_pipe, **me, weight=2)
add("aplSelf", L._loop_self_reading, **me, **opt(f=mine(.9, .9)), weight=6)
add("aplWake", L._write_to_self, **me, weight=3)
add("aplEvents", L._process_events, some, **me, weight=.3)
limit = Y.limit
MORE = dict(extra=Y.extra, server=maybe(X), context=Y.context)
add("aplSock", L._make_socket_transport, sock, X, **me, **opt(waiter=maybe(X), **MORE))
TLS = dict(server_side=r_(True, False), server_hostname=r_("h", None), extra=Y.extra, server=maybe(X), ssl_handshake_timeout=limit, ssl_shutdown_timeout=limit, context=Y.context)
add("aplTls", lambda o, s, p, c, *a, **k: L._make_ssl_transport(o, s, p, c, *a[:1], **dict(zip(TLS, a[1:])), **k), sock, X, X, **me, **opt(waiter=maybe(X), **TLS), weight=1.5)
add("aplGram", L._make_datagram_transport, sock, X, **me, **opt(address=addr, waiter=maybe(X), extra=Y.extra))
for n, f in ("Duplex", L._make_duplex_pipe_transport), ("Read", L._make_read_pipe_transport), ("Write", L._make_write_pipe_transport):
    add("apl" + n, f, sock, X, **me, **opt(waiter=maybe(X), extra=Y.extra), weight=.7)
size = r_(0, 5, 65536, -1, None, X)
for n, a in ("sock_recv", [size]), ("sock_recv_into", [buf]), ("sock_recvfrom", [size]), ("sock_sendall", [buf]), ("sock_sendto", [buf, addr]), ("sock_connect", [addr]), ("sock_accept", []):
    add("apk_" + n, Q.co(getattr(L, n)), W.is_awaited, sock, *a, **me, weight=2)
add("apkFrom", Q.co(L.sock_recvfrom_into), W.is_awaited, sock, buf, **me, **opt(nbytes=r_(0, 5, None, False, X)), weight=3)
file = lambda w: X(w, {"fileno": meth(r_(9, 9, 9, X), [AttributeError, io.UnsupportedOperation, OSError, ValueError]), "seek": meth(0, [OSError])}) if w.rng.random() < .95 else w.rng.choice([None, 5])
place, count = r_(0, 0, 0, 5, 100, 1000, 2000, 2 ** 33, -5), r_(None, None, 0, 100, 100, 1000, 2 ** 32 - 1, 2 ** 32, 2 ** 63, -3)
add("apkFile", Q.co(L._sock_sendfile_native), W.is_awaited, sock, file, place, count, **me, weight=8, bad=(0, 0, 0, .04))
transport = lambda w: X(w, {"is_reading": meth(yes, [RuntimeError]), "pause_reading": nothing(RuntimeError), "_make_empty_waiter": meth(ans(None, CANCEL, OSError), [RuntimeError]), "_reset_empty_waiter": nothing(RuntimeError), "resume_reading": nothing(RuntimeError), "_sock": sock})
add("apkNative", Q.co(L._sendfile_native), W.is_awaited, transport, some, r_(0, 5), r_(None, 5), **me, weight=4)
add("apvServe", L._start_serving, X, sock, **me, **opt(sslcontext=maybe(X), server=maybe(X), backlog=r_(100, 0, None, X), ssl_handshake_timeout=limit, ssl_shutdown_timeout=limit, context=Y.context), weight=2)


def accepts(o, *a, **k):
    """A call of the function loop() that _start_serving() makes"""
    v = dict(zip(HELD, (o, *a[:6])))
    cells = {n: types.CellType(v.get(n)) for n in SERVE.co_freevars}
    f = types.FunctionType(SERVE, M.__dict__, "loop", (None,), tuple(cells[n] for n in SERVE.co_freevars))
    cells["loop"].cell_contents = f
    return f(*a[6:], **k)


add("apvLoop", accepts, lambda w: Y.factory(w), sock, r_(None, None, X, 0), maybe(X), limit, limit, **me, **opt(f=lambda w: fut(w) if w.rng.random() < .9 else None), weight=14)
add("apvStopAll", L._stop_accept_futures, **me, weight=2)
add("apvStop", L._stop_serving, sock, **me, weight=3)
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
