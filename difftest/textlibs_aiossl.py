"""Differential test of Lib/asyncio/sslproto.py.

    python3 difftest/textlibs_aiossl.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiowire.py. self, the loop, the transports, the protocols, the SSLContext, the SSLObject and the two MemoryBIOs are stand-ins that write down what is asked of them. No socket is opened, no certificate is read and nothing is enciphered: the functions of the module ssl are stand-ins too, its exceptions are the real ones.
"""

import asyncio.sslproto as M
import ssl
import sys
import types

import common
import textlibs_aiotransports as Z
import textlibs_aiowire as Y
from textlibs_aiowire import A, B, C, CANCEL, E, EXIT, F, N, NS, Patch, Q, T, U, V, W, X, Extra, Part, View, an_error, boolish, flt, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"do_handshake": .5, "unwrap": .5, "write": .4, "read": .4, "eof_received": .4, "pause_writing": .5, "resume_writing": .5}
S, P = M.SSLProtocolState, M.AppProtocolState
ST, L = M._SSLProtocolTransport, M.SSLProtocol
for c in (S, P):
    T.VALUES[c] = lambda x: {"m": f"{type(x).__name__}.{x.name}"}


def function(f):
    """The function resume of _resume_reading(): it is known by what it holds on to."""
    assert f.__name__ == "resume" and f.__code__.co_freevars == ("self",)
    return [{"m": "resume"}, U.val(f.__closure__[0].cell_contents)]


T.VALUES[types.FunctionType] = function
before = U.val


def val(x):
    """The text of an exception is written down as any other text, a lone surrogate by its number."""
    v = before(x)
    return [v[0], before(v[1])] if isinstance(x, BaseException) and type(v) is list and type(v[1]) is str else v


for m in [m for n, m in sys.modules.items() if n.startswith("textlibs_") or n == "__main__"]:
    if getattr(m, "val", None) is before:
        m.val = val


class State(X):
    """A state that is no member of the Enum"""
    __eq__, __ne__ = [(lambda n: lambda self, o: self.w.call(n, (self, o), {}, r_(True, False, False, X), [TypeError]))(n) for n in ("==", "!=")]
    __hash__ = object.__hash__


class Number(Y.Count):
    """A number that is no int: + is told from += here."""
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, r_(1, 2, X), [TypeError])


class Backlog(X):
    """The deque _write_backlog"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, piece, [IndexError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [IndexError])
    __delitem__ = lambda self, k: self.w.call("del []", (self, k), {}, None, [IndexError])


class Buf(X):
    """The bytearray _ssl_buffer"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(262144, 262144, 10, 0), [ValueError])


for c in (State, Number, Backlog, Buf):
    c.__name__ = c.__qualname__ = "AnObject"
AGAIN = [ssl.SSLWantReadError, ssl.SSLWantReadError, ssl.SSLSyscallError]
HURT = [ssl.SSLError, ssl.SSLCertVerificationError, ssl.SSLWantWriteError, ssl.SSLZeroReturnError, ssl.SSLEOFError, ConnectionResetError, ValueError, *EXIT]
FAILS = [*AGAIN, *HURT]
TOLD = [RuntimeError, OSError, CANCEL, *EXIT]
piece = r_(View, View, b"ab", b"ab", b"abcdef", bytearray(b"abc"), b"")
at = lambda *l: lambda w: w.rng.choice(l)(w) if w.rng.random() < .03 else None
any_state = [S.UNWRAPPED, S.DO_HANDSHAKE, S.WRAPPED, S.FLUSHING, S.SHUTDOWN]
LIKELY = {"aslpLost": [S.DO_HANDSHAKE], "aslpLateHand": [S.DO_HANDSHAKE] * 8, "aslpStart": [], "aslpStop": [S.WRAPPED] * 8 + [S.DO_HANDSHAKE] * 2, "aslpLateStop": [S.FLUSHING] * 4, "aslpRead": [S.WRAPPED] * 8, "aslpApp": [S.WRAPPED] * 14}
state = lambda w: w.rng.choice(any_state + LIKELY.get(w.op, [])) if w.rng.random() < .96 else w.rng.choice([State(w), State(w), None, "WRAPPED", P.STATE_INIT, 5])
app_state = lambda w: w.rng.choice([P.STATE_INIT, P.STATE_CON_MADE, P.STATE_CON_MADE, P.STATE_CON_MADE, P.STATE_EOF, P.STATE_CON_LOST]) if w.rng.random() < .97 else w.rng.choice([State(w), None, "STATE_INIT", S.WRAPPED])
number = r_(0, 0, 1, 2, 5, 10, 100, 65536, 262144, 524288, True, Number)
mark = r_(0, 0, 65536, 131072, 262144, 524288, 5, None, lambda w: flt(w, 10.0), Z.Size)
timer = maybe(lambda w: X(w, {"cancel": nothing(RuntimeError)}), .4)
clock = lambda w: flt(w, w.rng.choice([5.0, 5.25, 6.5, 1e9, 0.1]))
loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "time": meth(clock, [RuntimeError]), "call_later": meth(X, [RuntimeError]), "call_soon": meth(X, [RuntimeError] if w.op != "aslpBuffered" else [RuntimeError, *AGAIN]), "call_exception_handler": nothing(RuntimeError)}) if w.rng.random() < .985 else None
buffer = r_(View, View, bytearray(b"abcdef"), bytearray(b"abcdef"), bytearray(), None)
protocol = lambda w: X(w, {"connection_made": nothing(*TOLD), "connection_lost": nothing(*TOLD), "data_received": nothing(*TOLD), "eof_received": meth(r_(None, None, False, True, X), TOLD), "pause_writing": nothing(*TOLD), "resume_writing": nothing(*TOLD), "get_buffer": X, "buffer_updated": X}) if w.rng.random() < .97 else None
wire = lambda w: X(w, {"write": nothing(RuntimeError, OSError), "close": nothing(RuntimeError, OSError), "_force_close": nothing(RuntimeError), "is_closing": meth(r_(True, False, False, X), [RuntimeError]), "get_extra_info": meth(some, [RuntimeError]), "pause_reading": nothing(RuntimeError), "resume_reading": nothing(RuntimeError)})
bio = lambda w: X(w, {"read": meth(r_(b"abc", b"abc", b"", View), [RuntimeError]), "write": meth(3, [ssl.SSLError, TypeError]), "pending": number})
taken = r_(1, 2, 3, 3, 6, 6, 9, 0, 0, -1)
got = lambda w: r_(1, 2, 3, 3, 6, 2, 0, -1)(w) if w.op == "aslpBuffered" else w.rng.choice([b"ab", b"ab", b"x", b"abc", b""])


def more(make, p):
    """What make gives, a method that can be called most of the time"""
    def give(w):
        v = make(w)
        while not isinstance(v, X) and w.rng.random() < p:
            v = make(w)
        return v
    return give


def sslobj(w):
    return X(w, {"do_handshake": nothing(*FAILS), "unwrap": nothing(*FAILS), "getpeercert": meth(r_(None, known({"subject": "x"}), X), [ssl.SSLError, ValueError]), "cipher": meth(r_(None, ("AES", "TLSv1.3", 256), X), [RuntimeError]), "compression": meth(None, [RuntimeError]), "read": more(meth(got, [*AGAIN, *AGAIN, *HURT]), .9), "write": more(meth(taken, FAILS), .9)}) if w.rng.random() < .99 else None


flag = r_(False, False, True, boolish)
METHODS = ("_start_handshake", "_do_handshake", "_do_read", "_do_flush", "_do_shutdown", "_do_write", "_process_outgoing", "_control_app_writing", "_control_ssl_reading", "_fatal_error", "_wakeup_waiter", "_set_state", "_abort", "_start_shutdown", "_call_eof_received", "_on_handshake_complete", "_on_shutdown_complete", "_do_read__buffered", "_do_read__copied", "_app_protocol_buffer_updated", "_set_app_protocol", "_set_read_buffer_limits", "_set_write_buffer_limits")
STATE = {**{n: nothing(RuntimeError, ValueError, OSError, *EXIT) for n in METHODS}, "_state": state, "_app_state": app_state, "_app_reading_paused": flag, "_ssl_reading_paused": flag, "_app_writing_paused": flag, "_ssl_writing_paused": flag, "_eof_received": flag, "_app_protocol_is_buffer": flag, "max_size": r_(262144, 262144, 262144, 10, X),
         "_ssl_buffer": lambda w: Buf(w) if w.rng.random() < .97 else None, "_ssl_buffer_view": lambda w: Part(w) if w.rng.random() < .97 else None, "_loop": loop, "_transport": maybe(wire, .12), "_app_transport": maybe(X, .2), "_app_transport_created": r_(False, False, False, True, boolish), "_app_protocol": protocol, "_incoming": bio, "_outgoing": bio, "_sslobj": sslobj,
         "_sslcontext": lambda w: X(w, {"wrap_bio": meth(X, [ssl.SSLError, ValueError, TypeError])}), "_server_side": r_(False, True), "_server_hostname": r_(None, "h"), "_waiter": maybe(future, .2), "_extra": lambda w: Extra(w, {"update": nothing(RuntimeError)}, some) if w.rng.random() < .97 else None, "_conn_lost": r_(0, 0, 1, 4, 5, 6, Number),
         "_write_backlog": lambda w: Backlog(w, {"append": nothing(MemoryError), "clear": nothing(RuntimeError)}), "_write_buffer_size": number, "_get_write_buffer_size": meth(number, [RuntimeError]), "_get_read_buffer_size": meth(number, [RuntimeError]), "_get_app_transport": meth(X, [RuntimeError]), "_app_protocol_get_buffer": meth(buffer, TOLD),
         "_outgoing_high_water": mark, "_outgoing_low_water": mark, "_incoming_high_water": mark, "_incoming_low_water": mark, "_handshake_start_time": lambda w: clock(w) if w.rng.random() < .9 else None, "_handshake_timeout_handle": timer, "_shutdown_timeout_handle": timer, "_ssl_handshake_timeout": r_(lambda w: flt(w, 60.0), 5, X), "_ssl_shutdown_timeout": r_(lambda w: flt(w, 30.0), 5, X), "_check_handshake_timeout": X, "_check_shutdown_timeout": X}
ANSWER = r_(*[None] * 3, X)
INNER = {**STATE, **{n: nothing(RuntimeError, ValueError) for n in ("_start_shutdown", "_pause_reading", "_resume_reading", "_write_appdata", "_abort", "_set_app_protocol", "_set_write_buffer_limits", "_set_read_buffer_limits", "_control_app_writing", "_control_ssl_reading")}, "_get_extra_info": meth(some, [RuntimeError]), "_is_transport_closing": meth(r_(True, False, False, X), [RuntimeError])}
inner = lambda w: X(w, INNER)


def self_of(cls, state):
    class Me(A.Me, cls):
        __del__ = lambda self: None
    Me.__name__ = Me.__qualname__ = "AnObject"
    return {"self_": lambda w, gives={}: Me(w, state)}


me = self_of(L, STATE)
front = self_of(ST, {"_closed": flag, "_loop": X, "_ssl_protocol": lambda w: inner(w) if w.rng.random() < (.85 if w.op == "asltForce" else .97) else None, "_force_close": nothing(RuntimeError)})


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))

    def isinstance_(v, c):
        real = (bytes, bytearray, memoryview) if isinstance(c, tuple) else ()
        if c is ssl.CertificateError or not real and c is not buffered:
            return isinstance(v, c)
        return w.call("isinstance", (v, real or c), {}, lambda w: w.rng.choice([True, True, True, True, False, X(w)] if real else [True, False, X(w)]) if isinstance(v, U.P.Obj) else isinstance(v, real), [])
    buffered = N.Named(w, "protocols.BufferedProtocol")
    tls = NS(SSLError=ssl.SSLError, CertificateError=ssl.CertificateError, MemoryBIO=fn("ssl.MemoryBIO", X), create_default_context=fn("ssl.create_default_context", X, [ssl.SSLError, FileNotFoundError]))
    return V.Both(Y.out(w), Patch((M, "ssl", None if w.op == "aslpInitNo" else tls), (M, "isinstance", isinstance_), (M, "hasattr", lambda o, n: w.call("hasattr", (o, n), {}, r_(True, True, False), [])), (M, "bytearray", fn("bytearray", Buf, [MemoryError])), (M, "memoryview", fn("memoryview", Part, [TypeError])), (M, "collections", NS(deque=fn("collections.deque", X, []))),
                                  (M, "protocols", NS(BufferedProtocol=buffered)), (M, "logger", NS(debug=fn("logger.debug", None, [OSError]), warning=fn("logger.warning", None, [OSError]))), (M, "_SSLProtocolTransport", fn("_SSLProtocolTransport", X)), (M, "warnings", NS(warn=fn("warnings.warn", None, [ResourceWarning])))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool, Y.NOW[0] = n, None, w
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


free = {"self_": None}
name = r_("h", "h", "", None, X)
add("aslmContext", M._create_transport_context, r_(False, False, False, True, 0, 1, X), name, **free)
size = lambda w: Z.size(w) if w.rng.random() < .9 else Z.odd_size(w)


def of_limits(n):
    """A case whose limits are two containers of one kind is made once more."""
    made = F.OPS[n]

    def op(w):
        while True:
            r = made(w)
            if not Z.outside_law(*[None if x is None else x[0] for x in r[0].left]):
                return r
    F.OPS[n] = op


add("aslmFlow", lambda kb, high=None, low=None: M.add_flowcontrol_defaults(high, low, kb), r_(256, 512, 512, 1, 0), **free, **opt(high=size, low=size), weight=8)
of_limits("aslmFlow")

# ---- _SSLProtocolTransport
add("asltInit", ST.__init__, loop, inner, **front, weight=.5)
word = r_("sslcontext", "ssl_object", "peername", "é", None, X)
add("asltExtra", ST.get_extra_info, word, **front, **opt(default=some))
add("asltSetProto", ST.set_protocol, protocol, **front, weight=.5)
ONE = {"GetProto": "get_protocol", "Closing": "is_closing", "Close": "close", "Reading": "is_reading", "Pause": "pause_reading", "Resume": "resume_reading", "LimitsW": "get_write_buffer_limits", "LimitsR": "get_read_buffer_limits", "SizeW": "get_write_buffer_size", "SizeR": "get_read_buffer_size", "WriteEof": "write_eof", "CanEof": "can_write_eof", "Abort": "abort"}
for k, n in ONE.items():
    add("aslt" + k, getattr(ST, n), **front, weight=.6)
add("asltPaused", ST._protocol_paused.fget, **front, weight=.5)


def deleted(o, *a, **k):
    """The default of _warnings was bound when the module was read; here the stand-in is in its place."""
    real = ST.__del__.__defaults__
    ST.__del__.__defaults__ = (NS(warn=o.w.fn("warnings.warn", None, [ResourceWarning])),)
    try:
        return ST.__del__(o, *a, **k)
    finally:
        ST.__del__.__defaults__ = real


add("asltDel", deleted, **front, **opt(_warnings=lambda w: X(w, {"warn": nothing(ResourceWarning)})))
add("asltSetW", ST.set_write_buffer_limits, **front, **opt(high=size, low=size))
add("asltSetR", ST.set_read_buffer_limits, **front, **opt(high=size, low=size))
data = lambda w: w.rng.choice([b"ab", b"ab", b"abc", b"", bytearray(b"ab"), bytearray(), View(w), View(w), View(w), *([None, "text", 5, (1, 2), known([1]), known({})] if w.rng.random() < .15 else [b"x"])])
add("asltWrite", ST.write, data, **front, weight=2)
pieces = lambda w: w.rng.choice([rows(data, 0, 1, 2, 3)(w)] * 9 + [(b"a", b"b"), None, ()])
add("asltLines", ST.writelines, pieces, **front, weight=.5)
add("asltForce", ST._force_close, maybe(an_error), **front)
add("asltBacklog", ST._test__append_write_backlog, data, **front)

# ---- SSLProtocol: the state
seconds = lambda *l: lambda w: w.rng.choice([None, 5, 0, -1, 2 ** 70, True, False, flt(w, 2.5), flt(w, 0.0), flt(w, float("nan")), Number(w), "5"]) if w.rng.random() < .6 else w.rng.choice([5, None])
INIT = dict(server_side=r_(False, False, True, X), server_hostname=name, call_connection_made=r_(True, False, None, X), ssl_handshake_timeout=seconds(), ssl_shutdown_timeout=seconds())
context = r_(None, None, *[lambda w: X(w, {"wrap_bio": meth(X, [ssl.SSLError])})] * 4)
add("aslpInit", L.__init__, loop, protocol, context, maybe(future), **me, **opt(**INIT), weight=14, bad=(0, 0, 0, .02))
add("aslpInitNo", L.__init__, loop, protocol, context, maybe(future), **me, **opt(**INIT), weight=.3)
add("aslpSetApp", L._set_app_protocol, protocol, **me)
add("aslpWake", L._wakeup_waiter, **me, **opt(exc=maybe(an_error)), weight=2)
add("aslpGetApp", L._get_app_transport, **me, weight=2)
add("aslpClosing", L._is_transport_closing, **me)
add("aslpGetBuffer", L.get_buffer, r_(-1, 0, 1, 5, 11, 262143, 262144, 262145, 2 ** 70, True, None, "a", Number, lambda w: flt(w, 2.5)), **me, weight=4)
add("aslpExtra", L._get_extra_info, word, **me, **opt(default=some), weight=2)
add("aslpSet", L._set_state, state, **me, weight=5)
add("aslpSizeW", L._get_write_buffer_size, **me)
add("aslpSizeR", L._get_read_buffer_size, **me, weight=.5)
for k, f in ("W", L._set_write_buffer_limits), ("R", L._set_read_buffer_limits):
    add("aslpLimits" + k, f, **me, **opt(high=size, low=size), weight=3)
    of_limits("aslpLimits" + k)
add("aslpPauseApp", L._pause_reading, **me, weight=.3)
add("aslpResumeApp", L._resume_reading, **me)
RESUME = next(c for c in L._resume_reading.__code__.co_consts if isinstance(c, types.CodeType))
add("aslpResumed", lambda o: types.FunctionType(RESUME, M.__dict__, "resume", (), (types.CellType(o),))(), **me, weight=2)
add("aslpAppFlow", L._control_app_writing, **me, weight=8)
add("aslpWireFlow", L._control_ssl_reading, **me, weight=5)
add("aslpPauseWire", L.pause_writing, **me)
add("aslpResumeWire", L.resume_writing, **me)

# ---- the connection, the handshake, the shutdown
add("aslpMade", L.connection_made, wire, **me)
add("aslpLost", L.connection_lost, maybe(an_error), **me, weight=12)
add("aslpUpdated", L.buffer_updated, r_(3, 0, 262144), **me, weight=4)
add("aslpEof", L.eof_received, **me, weight=6)
add("aslpStart", L._start_handshake, **me, weight=4)
add("aslpLateHand", L._check_handshake_timeout, **me)
add("aslpHand", L._do_handshake, **me, weight=4)
secured = lambda w: U.P.make(E(w.rng.choice(FAILS + [CANCEL])), w.rng.choice(["", "m", "é"]))
add("aslpComplete", L._on_handshake_complete, lambda w: None if w.rng.random() < .75 else ConnectionResetError if w.rng.random() < .3 else secured(w), **me, weight=14)
add("aslpStop", L._start_shutdown, **me, weight=5)
add("aslpLateStop", L._check_shutdown_timeout, **me)
add("aslpFlush", L._do_flush, **me)
add("aslpShut", L._do_shutdown, **me, weight=4)
add("aslpShutDone", L._on_shutdown_complete, lambda w: None if w.rng.random() < .5 else secured(w), **me, weight=3)
add("aslpAbort", L._abort, maybe(an_error), **me)

# ---- the two flows
add("aslpApp", L._write_appdata, pieces, **me, weight=10)
add("aslpWrite", L._do_write, **me, weight=10)
add("aslpOut", L._process_outgoing, **me, weight=3)
add("aslpRead", L._do_read, **me, weight=5)
add("aslpBuffered", L._do_read__buffered, **me, weight=14)
add("aslpCopied", L._do_read__copied, **me, weight=12)
add("aslpCallEof", L._call_eof_received, **me, weight=3)
add("aslpFatal", L._fatal_error, lambda w: secured(w) if w.rng.random() < .5 else an_error(w), **me, **opt(message=r_("SSL handshake failed", "", None, X)), weight=4)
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
