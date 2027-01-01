"""Differential test of Lib/asyncio/selector_events.py: the event loop.

    python3 difftest/textlibs_aioselect.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiosubproc.py. self, the selector, its keys and handles, the sockets, the futures and the transports are stand-ins that write down what is asked of them. No socket is opened and no selector is made.
"""

import asyncio.base_events as BE
import asyncio.selector_events as M
import socket
import sys

import common
import textlibs_aiosubproc as Q
from textlibs_aiosubproc import A, B, C, CANCEL, EXIT, F, Kls, N, NS, Patch, T, U, V, X, an_exc, ans, boolish, co, fut, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"recv": .5, "recv_into": .5, "recvfrom": .5, "recvfrom_into": .5, "send": .4, "sendto": .5, "connect": .4, "accept": .5, "getpeername": .2, "getsockname": .2, "getsockopt": .2}
L = M.BaseSelectorEventLoop
T.VALUES.setdefault(slice, lambda x: [{"m": "slice"}, U.val(x.start), U.val(x.stop), U.val(x.step)])
for c in (socket.AddressFamily, socket.SocketKind):
    T.VALUES[c] = lambda x: U.val(int(x))
BLOCK = [BlockingIOError] * 4 + [InterruptedError] * 2


class Me(A.Me, L):
    __del__ = lambda self: None


Me.__name__ = Me.__qualname__ = "AnObject"


class Mask(X):
    """The events of a key, when they are no int"""
    __and__ = lambda self, o: self.w.call("&", (self, o), {}, r_(0, 1, 2, X), [TypeError])
    __iand__ = lambda self, o: self.w.call("&=", (self, o), {}, r_(0, 1, 2, X), [TypeError])
    __rand__ = lambda self, o: self.w.call("&", (o, self), {}, r_(0, 1, 2, X), [TypeError])
    __or__ = lambda self, o: self.w.call("|", (self, o), {}, r_(3, X), [TypeError])


class Count(X):
    """A number that is no int"""
    __add__ = lambda self, o: self.w.call("+=", (self, o), {}, r_(1, 2, X), [TypeError])
    __bool__ = lambda self: self.w.call("bool", (self,), {}, r_(False, False, True), [TypeError])
    __isub__ = lambda self, o: self.w.call("-=", (self, o), {}, r_(0, 1, X), [TypeError])


class Number(X):
    """What fileno() gives, when it is no int"""
    __int__ = lambda self: self.w.call("int", (self,), {}, r_(5, 7, 0), [TypeError, ValueError, OSError])


class View(X):
    """A memoryview: asked for its length and for a part"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(5, 5, 9), [ValueError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, X, [ValueError])


for c in (Mask, Count, Number, View):
    c.__name__ = c.__qualname__ = "AnObject"
mask = r_(1, 2, 3, 3, 1, 2, 0, True, Mask)
handle = lambda w: X(w, {"cancel": nothing(RuntimeError), "_cancelled": no, "cancelled": meth(no, EXIT)})
two = lambda w: (maybe(handle, .3)(w), maybe(handle, .3)(w)) if w.rng.random() < .97 else w.rng.choice([(), (1,), None, (1, 2, 3)])
key = lambda w: X(w, {"events": maybe(mask, .03), "data": two, "fileobj": r_(5, X)})
mapping = lambda w: X(w, {"get": meth(maybe(key, .3), [TypeError, RuntimeError])})
selector = lambda w: X(w, {"get_map": meth(mapping, [RuntimeError]), "get_key": meth(key, [KeyError, KeyError, KeyError, ValueError, RuntimeError]), "register": nothing(ValueError, OSError), "modify": nothing(ValueError, OSError), "unregister": nothing(KeyError, OSError), "close": nothing(OSError)}) if w.rng.random() < .98 else None
transport = lambda w: X(w, {"is_closing": meth(yes, [RuntimeError]), "_sock_fd": r_(5, X), "is_reading": meth(no, [RuntimeError]), "pause_reading": nothing(RuntimeError), "_make_empty_waiter": meth(ans(None, CANCEL, OSError), [RuntimeError]), "_reset_empty_waiter": nothing(RuntimeError), "resume_reading": nothing(RuntimeError), "_sock": sock})
number = r_(5, 5, 5, 0, -1, True, Number)
addr = lambda w: w.rng.choice([("h", 80), ("::1", 443, 0, 0), known(["h", 80]), "/tmp/é", b"\0a", None])
conn = lambda w: X(w, {"setblocking": nothing(OSError)})
accepted = lambda w: (conn(w), addr(w)) if w.rng.random() < .95 else w.rng.choice([(), (1,), None, (1, 2, 3)])
SOCK = [*BLOCK, OSError, ConnectionResetError, TypeError, *EXIT]


def sock(w):
    if w.rng.random() > .98:
        return None
    return X(w, {"fileno": meth(number, [OSError, ValueError]), "gettimeout": meth(r_(0, 0, 0, 0, 0.0, None, 5, X), [OSError]), "setblocking": nothing(OSError), "close": nothing(OSError), "family": r_(2, 2, 10, 10, 1, socket.AF_INET, socket.AF_INET6, socket.AF_UNIX, X), "type": r_(1, socket.SOCK_STREAM, X), "proto": r_(0, 6), "recv": meth(r_(b"ab", b"ab", b"", X), SOCK),
                 "recv_into": meth(r_(0, 5, X), SOCK), "recvfrom": meth(lambda w: (b"ab", addr(w)), SOCK), "recvfrom_into": meth(lambda w: (5, addr(w)), SOCK), "send": meth(r_(2, 2, 2, 5, 0, 1, X), SOCK), "sendto": meth(r_(0, 5, X), SOCK), "connect": meth(None, SOCK), "accept": meth(accepted, SOCK),
                 "getsockopt": meth(r_(0, 0, 0, 0, 111, 111, 11, 4, 115, 110, 104, 113, 13, 2, 1, 3, 10, 17, 20, 21, 32, 103, 108, 114, -1), SOCK)})


infos = lambda w: known([(2, 1, 6, "", ("1.2.3.4", 80))]) if w.rng.random() < .9 else w.rng.choice([None, (), (1,), known([(1, 2)])])
ME = {"set_debug": nothing(RuntimeError), "_debug": r_(False, False, True, given_flag), "_selector": selector, "_transports": lambda w: Q.Pipes(w, {"get": meth(maybe(transport, .6), [TypeError])}), "_ssock": sock, "_csock": maybe(sock, .1), "_internal_fds": r_(0, 1, 2, Count), "is_running": meth(no, [RuntimeError]), "is_closed": meth(no, [RuntimeError]), "_closed": no,
      "_check_closed": nothing(RuntimeError), "create_future": meth(future, [RuntimeError]), "_ensure_resolved": meth(ans(infos, OSError, CANCEL), [OSError]), "sock_sendfile": meth(ans(r_(0, 5, X), OSError, CANCEL), [RuntimeError]), "_process_self_data": nothing(RuntimeError, BlockingIOError, InterruptedError), "_add_callback": nothing(RuntimeError),
      "_ensure_fd_no_transport": nothing(RuntimeError, ValueError), "_make_self_pipe": nothing(OSError), "_close_self_pipe": nothing(OSError), "_ready": lambda w: X(w, {"clear": nothing(RuntimeError)}), "_scheduled": lambda w: X(w, {"clear": nothing(RuntimeError)}), "_default_executor": maybe(lambda w: X(w, {"shutdown": nothing(RuntimeError)})),
      **{n: meth(handle, [RuntimeError, OSError]) for n in ("_add_reader", "_add_writer")}, **{n: meth(no, [OSError, RuntimeError]) for n in ("_remove_reader", "_remove_writer", "remove_reader", "remove_writer")}, "_sock_connect": nothing(OSError), "_sock_accept": nothing(OSError)}
me = lambda w, gives={}: Me(w, ME)
REAL_INT = int


class Picker(X):
    """A selector, whose class is asked for by the module"""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
        return super().__getattribute__(n)


Picker.__name__ = Picker.__qualname__ = "AnObject"


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))

    def isinstance_(v, c):
        v_ = isinstance(v, REAL_INT if c is int_ else c)
        return w.call("isinstance", (v, N.Named(w, "int")), {}, lambda w: w.rng.choice([False, False, False, True, X(w)]), []) if isinstance(v, U.P.Obj) else v_

    def int_(v):
        if isinstance(v, REAL_INT):
            return REAL_INT(v)
        return w.call("int", (v,), {}, r_(5, 7), [TypeError, ValueError, OSError])
    log = lambda n: fn("logger." + n, None, [OSError])
    return V.Both(B.out(w), Patch((M, "logger", NS(debug=log("debug"), info=log("info"), warning=log("warning"))), (M, "isinstance", isinstance_), (M, "int", int_), (M, "memoryview", fn("memoryview", View, [TypeError])),
                                  (M, "events", NS(Handle=fn("events.Handle", handle, [TypeError]))), (M, "weakref", NS(WeakValueDictionary=fn("weakref.WeakValueDictionary", X, []))), (M, "trsock", NS(TransportSocket=fn("trsock.TransportSocket", X, []))), (M, "collections", NS(deque=fn("collections.deque", X, []))), (M, "functools", NS(partial=fn("functools.partial", X, []))),
                                  (M, "selectors", NS(EVENT_READ=1, EVENT_WRITE=2, DefaultSelector=fn("selectors.DefaultSelector", Picker, [OSError]))),
                                  (M, "socket", NS(error=OSError, AF_INET=2, AF_INET6=10, SOL_SOCKET=1, SO_ERROR=4, SHUT_WR=1, socketpair=fn("socket.socketpair", lambda w: (sock(w), sock(w)) if w.rng.random() < .97 else (1,), [OSError]))),
                                  (BE, "_check_ssl_socket", fn("base_events._check_ssl_socket", None, [TypeError])), (BE, "logger", NS(debug=log("debug")))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "self_": me, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


is_awaited = r_(*[True] * 30, False)
free = {"self_": None}
fd = r_(5, 5, 5, 0, -1, True, X, sock, sock, None, "a")
wargs = lambda w: tuple(some(w) for _ in range(w.rng.randrange(3)))
ctx = opt(context=maybe(X))
add("aslTest", M._test_selector_event, selector, fd, r_(1, 2, 3, 0, Mask), **free, weight=2)
add("aslEnsure", L._ensure_fd_no_transport, fd, weight=4)
for s, r in ("R", "_add_reader"), ("W", "_add_writer"):
    add("aslAdd" + s, (lambda r: lambda o, f, c, a, *x, **k: getattr(L, r)(o, f, c, *a, **({"context": x[0]} if x else k)))(r), fd, X, wargs, weight=5, **ctx)
for s, r in ("R", "_remove_reader"), ("W", "_remove_writer"):
    add("aslRemove" + s, getattr(L, r), fd, weight=5)
for s, r in ("R", "add_reader"), ("W", "add_writer"):
    add("aslAddPub" + s, (lambda r: lambda o, f, c, a: getattr(L, r)(o, f, c, *a))(r), fd, X, wargs)
for s, r in ("R", "remove_reader"), ("W", "remove_writer"):
    add("aslRemovePub" + s, getattr(L, r), fd)
add("aslEvents", L._process_events, rows(lambda w: (key(w), mask(w)) if w.rng.random() < .98 else (1,), 0, 1, 2), weight=5)
add("aslStop", L._stop_serving, sock)
add("aslInit", L.__init__, **opt(selector=maybe(Picker)), weight=2)
add("aslClose", L.close, weight=3)
add("aslPipeEnd", L._close_self_pipe, weight=2)
add("aslPipe", L._make_self_pipe, weight=2)
add("aslData", L._process_self_data, some, weight=.3)
add("aslRead", L._read_from_self, weight=3)
add("aslWrite", L._write_to_self, weight=3)
size = r_(0, 5, 65536, -1, None, X)
buf = r_(b"", b"ab", b"ab", b"ab", bytearray(b"ab"), bytearray(b"ab"), View, View, View, View, View, None, 5)
for n, a in ("sock_recv", [size]), ("sock_recv_into", [buf]), ("sock_recvfrom", [size]), ("sock_sendto", [buf, addr]):
    add("ass_" + n, co(getattr(L, n)), is_awaited, sock, *a, weight=3)
add("assFrom", co(L.sock_recvfrom_into), is_awaited, sock, buf, **opt(nbytes=r_(0, 5, None, X)), weight=4)
for n, a in ("_sock_recv", [size]), ("_sock_recv_into", [buf]), ("_sock_recvfrom", [size]), ("_sock_recvfrom_into", [buf, size]), ("_sock_sendto", [buf, addr]):
    add("ass_" + n, getattr(L, n), fut, sock, *a, weight=2)
for s, r in ("R", "_sock_read_done"), ("W", "_sock_write_done"):
    add("assDone" + s, getattr(L, r), fd, fut, **opt(handle=maybe(handle)))
add("assSendAll", co(L.sock_sendall), is_awaited, sock, buf, weight=5)
add("assSendMore", L._sock_sendall, fut, sock, r_(View, View, View, None), lambda w: Q.C.Dict(w, {}, r_(0, 0, 2, 3, Count)), weight=5)
add("assConnect", co(L.sock_connect), is_awaited, sock, addr, weight=4)
add("assConnectNow", L._sock_connect, fut, sock, addr, weight=3)
add("assConnected", L._sock_connect_cb, fut, sock, addr, weight=4)
add("assAccept", co(L.sock_accept), is_awaited, sock, weight=2)
add("assAcceptNow", L._sock_accept, fut, sock, weight=4)
add("assNative", co(L._sendfile_native), is_awaited, transport, some, r_(0, 5), r_(None, 5), weight=5)

# ---- _SelectorTransport
ST = M._SelectorTransport


class Wire(A.Me, ST):
    __del__ = lambda self: None

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
        return super().__getattribute__(n)


class Extra(Q.Pipes):
    """The dict _extra"""


Wire.__name__ = Wire.__qualname__ = Extra.__name__ = Extra.__qualname__ = "AnObject"
server = lambda w: X(w, {"_attach": nothing(AssertionError), "_detach": nothing(RuntimeError)})
buffered = lambda w: X(w, {"clear": nothing(RuntimeError)})
wire_sock = lambda w: X(w, {"getsockname": meth(addr, [OSError, OSError, ValueError]), "getpeername": meth(addr, [OSError, OSError, ValueError]), "fileno": meth(number, [OSError]), "close": nothing(OSError)}) if w.rng.random() < .97 else None
wire_loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "is_closed": meth(no, [RuntimeError]), "_selector": selector, "_transports": lambda w: Q.Pipes(w), "_add_reader": meth(handle, [RuntimeError]), "_add_writer": meth(handle, [RuntimeError]), "_remove_reader": meth(no, [RuntimeError]), "_remove_writer": meth(no, [RuntimeError]),
                            "call_soon": meth(X, [RuntimeError]), "call_exception_handler": nothing(RuntimeError)}) if w.rng.random() < .97 else None
proto = lambda w: X(w, {"connection_lost": nothing(OSError, RuntimeError, KeyboardInterrupt)}) if w.rng.random() < .97 else None
WIRE = {"_sock": maybe(wire_sock, .15), "_sock_fd": r_(5, 5, -1, X), "_loop": wire_loop, "_server": maybe(server, .5), "_protocol": proto, "_protocol_connected": yes, "_extra": Extra, "_buffer": buffered, "_buffer_size": r_(0, 5, X), "_conn_lost": r_(0, 0, 0, 0, 1, Count), "_closing": r_(False, False, False, True, boolish), "_paused": no, "_context": maybe(X),
        "_add_reader": nothing(RuntimeError), "_read_ready": X, "_call_soon": nothing(RuntimeError), "_call_connection_lost": X, "_force_close": nothing(RuntimeError), "is_closing": meth(no, [RuntimeError]), "is_reading": meth(yes, [RuntimeError]), "get_write_buffer_size": meth(r_(0, 5, X), [RuntimeError]), "set_protocol": nothing(RuntimeError), "_set_write_buffer_limits": nothing(RuntimeError, ValueError)}
wire = {"self_": lambda w, gives={}: Wire(w, {**WIRE, **({"_paused": yes, "_closing": r_(False, False, False, False, True)} if w.op == "astResume" else {}), **({"_loop": lambda w: None if w.rng.random() < .2 else wire_loop(w)} if w.op == "astRepr" else {"_server": maybe(server, .1)} if w.op == "astInit" else {})})}
add("astInit", ST.__init__, wire_loop, wire_sock, proto, **wire, **opt(extra=maybe(lambda w: Extra(w) if w.rng.random() < .9 else known({"peername": 1})), server=maybe(server), context=maybe(X)), weight=6)
add("astRepr", ST.__repr__, **wire, weight=5)
add("astAbort", ST.abort, **wire, weight=.5)
add("astSetProto", ST.set_protocol, proto, **wire, weight=.5)
for n, f in ("_protocol", ST.get_protocol), ("_closing", ST.is_closing), ("_buffer_size", ST.get_write_buffer_size):
    add("astField" + n, f, **wire, weight=.5)
add("astReading", ST.is_reading, **wire)
add("astPause", ST.pause_reading, **wire, weight=2)
add("astResume", ST.resume_reading, **wire, weight=3)
add("astClose", ST.close, **wire, weight=4)
REAL_WARN = M.warnings.warn


def deleted(o, *a, **k):
    """The default of _warn was bound when the module was read; here the stand-in is in its place."""
    assert ST.__del__.__defaults__ == (REAL_WARN,)
    ST.__del__.__defaults__ = (o.w.fn("warnings.warn", None, [ResourceWarning]),)
    try:
        return ST.__del__(o, *a, **k)
    finally:
        ST.__del__.__defaults__ = (REAL_WARN,)


add("astDel", deleted, **wire, weight=3, **opt(_warn=X))
an_error = lambda w: U.P.make(w.rng.choice([OSError, ConnectionResetError, RuntimeError, ValueError, CANCEL]), w.rng.choice(["", "m", "é"]))
add("astFatal", ST._fatal_error, an_error, **wire, weight=3, **opt(message=r_("Fatal read error on socket transport", "", None, X)))
add("astForce", ST._force_close, maybe(an_error), **wire, weight=5)
add("astGone", ST._call_connection_lost, maybe(an_error), **wire, weight=4)
add("astAddR", lambda o, f, c, a: ST._add_reader(o, f, c, *a), number, X, wargs, **wire)
add("astAddW", lambda o, f, c, a: ST._add_writer(o, f, c, *a), number, X, wargs, **wire)
add("astSoon", lambda o, c, a: ST._call_soon(o, c, *a), X, wargs, **wire)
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
