"""Differential test of Lib/asyncio/base_events.py: the functions of the module, _SendfileFallbackProtocol and Server.

    python3 difftest/textlibs_aioserve.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiobase.py. self, the loop, the sockets, the transports, the futures and the waiters write down what is asked of them. No socket is opened and nothing is served or waited for.
"""

import ast
import collections
import socket
import sys

import common
import textlibs_aiobase as B
from textlibs_aiobase import A, Aw, BAD, C, CANCEL, EXIT, F, Kls, M, Named, NS, Patch, T, U, Word, X, boolish, finished, flt, fun, given_flag, future, klass, known, meth, no, nothing, opt, queue, r_, some, truly, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"await": .3, "setsockopt": .3}
P, S = M._SendfileFallbackProtocol, M.Server


def self_of(cls, state):
    class Me(A.Me, cls):
        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, klass, [AttributeError])
            return super().__getattribute__(n)
    return lambda w, gives={}: Me(w, {**state, **STATE.get(w.op, {})})


class Fut(Aw):
    """A future that is cancelled often"""

    def __await__(self):
        yield from ()
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        try:
            return self.w.call("await", (self,), {}, some, [CANCEL] * 6 + [OSError, KeyboardInterrupt])
        finally:
            U.P.EXC[:] = old


Fut.__name__ = Fut.__qualname__ = "AnObject"
WAITS = {"done": meth(no, EXIT), "cancel": meth(some, EXIT), "set_result": meth(None, [RuntimeError]), "set_exception": meth(None, [RuntimeError, TypeError])}
fut = lambda w: Fut(w, WAITS) if w.rng.random() < .97 else w.rng.choice([5, "a"])
maybe_fut = lambda w: None if w.rng.random() < .4 else fut(w)
a_loop = lambda w: X(w, {"create_future": meth(fut, [RuntimeError]), "_start_serving": meth(None, [OSError]), "_stop_serving": meth(None, [OSError, ValueError])})
sock = lambda w: X(w, {"listen": meth(None, [OSError]), "setsockopt": meth(None, [OSError, OSError, ValueError]), "family": number(2, 2, 10, 1, 0), "type": number(1, 1, 1, 2, 5), "proto": number(6, 6, 6, 0, 17)}) if w.rng.random() < .97 else w.rng.choice([None, 5])
clear = r_(True, True, True, False, given_flag)
wire = lambda w: X(w, {"get_protocol": meth(X, [RuntimeError]), "is_reading": meth(clear, [RuntimeError]), "_protocol_paused": given_flag, "pause_reading": meth(None, [RuntimeError]), "resume_reading": meth(None, [RuntimeError]), "set_protocol": meth(None, [RuntimeError]), "_loop": a_loop,
                       "is_closing": meth(no, EXIT), "close": meth(None, [RuntimeError]), "abort": meth(None, [RuntimeError])})


def number(*l):
    """One of these numbers, or once in a while something that is none of them or equal to one"""
    odd = r_(None, "2", True, X, lambda w: flt(w, 2.0), lambda w: flt(w, 6.0), lambda w: known([1]), (1,), C.Num, 10 ** 30, lambda w: flt(w, float("nan")))
    return lambda w: w.rng.choice(l) if w.rng.random() < .96 else odd(w)


rows = lambda f: lambda w: known([f(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .5 else A.Rows(w, f) if w.rng.random() < .97 else None


def clients(w):
    h = queue(0, 0, 0, 1, 2)(w)
    if h is not None:
        h.__dict__["gives"] = {n: meth(None, [TypeError]) for n in ("add", "discard")} | {"copy": meth(rows(wire), [RuntimeError])}
    return h


SENDS = {"_transport": wire, "_proto": lambda w: X(w, {"connection_lost": meth(some, [RuntimeError]), "resume_writing": meth(some, [RuntimeError])}), "_should_resume_reading": boolish, "_should_resume_writing": boolish, "_write_ready_fut": maybe_fut}
SERVES = {"_loop": a_loop, "_sockets": lambda w: None if w.rng.random() < .25 else rows(sock)(w), "sockets": lambda w: some(w) if w.rng.random() < .5 else (X(w),), "_clients": clients, "_waiters": lambda w: None if w.rng.random() < .3 else rows(fut)(w) if w.op == "asvWake" else X(w, {"append": meth(None, [RuntimeError])}), "_protocol_factory": some, "_backlog": some, "_ssl_context": some,
          "_ssl_handshake_timeout": some, "_ssl_shutdown_timeout": some, "_context": some, "_serving": no, "_serving_forever_fut": maybe_fut, "_wakeup": nothing(RuntimeError), "_start_serving": nothing(OSError), "close": nothing(RuntimeError, OSError), "close_clients": nothing(RuntimeError), "wait_closed": meth(future, [RuntimeError])}
STATE = {"asvForever": {"_serving_forever_fut": lambda w: None if len(w.log) < 2 and w.rng.random() < .85 else fut(w), "_sockets": lambda w: None if w.rng.random() < .1 else some(w)}}


def out(w):
    p = B.out(w)
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    name = Named(w, "socket")
    has = lambda o, n: w.call("hasattr", (name, n), {}, yes, []) if o is module else hasattr(o, n)
    names = {n: int(getattr(socket, n)) for n in ("AF_INET", "AF_INET6", "AF_UNSPEC", "SOCK_STREAM", "SOCK_DGRAM", "IPPROTO_TCP", "IPPROTO_UDP", "SOL_SOCKET", "SO_REUSEPORT", "TCP_NODELAY")}
    module = NS(**names, inet_pton=fn("socket.inet_pton", some, [OSError, OSError, TypeError, ValueError]))
    new = [("hasattr", has), ("socket", module), ("tasks", NS(Task=Kls(w, "tasks.Task"), sleep=fn("tasks.sleep", future, [RuntimeError]))), ("transports", NS(_FlowControlMixin=Kls(w, "transports._FlowControlMixin"))),
           ("ssl", NS(SSLSocket=Kls(w, "ssl.SSLSocket"))), ("futures", NS(_get_loop=fn("futures._get_loop", lambda w: X(w, {"stop": meth(some, [RuntimeError])}), [RuntimeError]))), ("weakref", NS(WeakSet=fn("weakref.WeakSet", X, []))),
           ("collections", collections), ("contextvars", NS(copy_context=fn("contextvars.copy_context", X, []))), ("trsock", NS(TransportSocket=fn("trsock.TransportSocket", X, [StopIteration, TypeError])))]
    if w.op == "abvAddr":
        new += [("isinstance", isinstance), ("int", lambda v: w.call("int", (v,), {}, r_(80, 0, -1), [TypeError, ValueError, OverflowError]) if isinstance(v, U.P.Obj) else int(v))]
    return Both(p, Patch(*[(M, n, f) for n, f in new]))


class Both:
    def __init__(self, *l):
        self.l = l

    def __enter__(self):
        for p in self.l:
            p.__enter__()

    def __exit__(self, *e):
        for p in reversed(self.l):
            p.__exit__(*e)


def add(name, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = name, Kls(w, "concurrent.futures.ThreadPoolExecutor")
        return out(w)
    F.op(name, f, *fixed, **{"self_": None, "outside": outside, "bad": (0, 0, 0, .03, .1), "weight": 1, **k})


handled = lambda w: X(w, {"_callback": lambda w: X(w, {"__self__": X} if w.rng.random() < .7 else {}) if w.rng.random() < .9 else some(w)})
add("abvHandle", M._format_handle, handled, weight=2)
add("abvPipe", M._format_pipe, lambda w: w.rng.choice([-1, -2, -3, 0, 5]) if w.rng.random() < .7 else some(w), weight=2)
add("abvPort", M._set_reuseport, sock, weight=2)
add("abvDone", M._run_until_complete_cb, future, weight=2)
NODES = [n for n in ast.walk(ast.parse(open(M.__file__).read())) if isinstance(n, ast.FunctionDef) and n.name == "_set_nodelay"]


def source(n):
    space = {}
    exec(compile(ast.Module([n], []), M.__file__, "exec"), space)
    return space["_set_nodelay"]


assert len(NODES) == 2 and source(NODES[0]).__code__.co_code == M._set_nodelay.__code__.co_code
add("abvDelay", M._set_nodelay, sock, weight=2)
add("abvNoDelay", source(NODES[1]), some, weight=.2)


def with_ssl(s, b):
    with Patch((M, "ssl", M.ssl if b else None)):
        return M._check_ssl_socket(s)


add("abvSsl", with_ssl, some, r_(True, True, False))


class Raw(bytes):
    """bytes whose decode() is written down; the test gives what the codec gives."""

    def decode(self, *a):
        if sys._getframe(1).f_code.co_filename != M.__file__:
            return bytes(self).decode(*a)
        plain = known(bytes(self))
        try:
            v = bytes(self).decode(*a)
        except UnicodeError:
            v = None
        if v is None:
            return self.w.call("bytes.decode", (plain, *a), {}, some, [ValueError] * 50)
        return self.w.call("bytes.decode", (plain, *a), {}, lambda w: v, [])


before = U.val


def val(x):
    return before(bytes(x)) if type(x) is Raw else before(x)


U.val = U.P.val = F.B.val = C.Q.M.val = T.val = C.val = val


def raw(b):
    def f(w):
        r = Raw(b)
        r.w = w
        return r
    return f


host = lambda w: w.rng.choice(["127.0.0.1", "::1", "example.com", "fe80::1%lo", "", "%"]) if w.rng.random() < .75 else w.rng.choice([None, raw(b"127.0.0.1"), raw(b"ex%1"), raw(b"\xff"), bytearray(b"::1"), 5, ("a", "%"), ("a",), lambda w: known(["a"]), X])
hosts = lambda w: h(w) if callable(h := host(w)) else h
port = lambda w: w.rng.choice([80, 443, 0, None, "", b"", "80", b"443"]) if w.rng.random() < .7 else r_("http", " 8_0 ", "\u0663", "9" * 4300, "9" * 4301, "-1", "+5", b"x", b"8_1", bytearray(b"80"), bytearray(b""), True, lambda w: flt(w, 80.9), lambda w: flt(w, float("inf")), lambda w: flt(w, float("nan")), lambda w: flt(w, -3.5), (), (1,), X, 10 ** 30, -5)(w)


def info(h, p, f, t, q, b, *a, **k):
    with Patch((M, "_HAS_IPv6", b)):
        return M._ipaddr_info(h, p, f, t, q, *a, **k)


add("abvAddr", info, hosts, port, number(0, 0, 2, 10), number(1, 1, 1, 2, 3), number(0, 0, 6, 17, 1), r_(True, True, True, False), weight=14, bad=(0, 0, .1, .4), **opt(flowinfo=r_(0, 1, None, X), scopeid=r_(0, 2, X)))
family = lambda w: w.rng.choice([2, 10, 2, 10, 1]) if w.rng.random() < .96 else r_(None, "a", True, lambda w: flt(w, 2.0), (1,), lambda w: known([1]), X)(w)
address = lambda w: (family(w), w.rng.randrange(9)) if w.rng.random() < .97 else r_((), None, 5, "ab", lambda w: known([2, 1]), X)(w)
addresses = lambda w: known([address(w) for _ in range(w.rng.randrange(8))]) if w.rng.random() < .85 else A.Rows(w, address)
add("abvMix", M._interleave_addrinfos, addresses, weight=8, **opt(first_address_family_count=lambda w: w.rng.choice([1, 2, 3, 4, 0, -1]) if w.rng.random() < .93 else r_(None, True, "a", lambda w: flt(w, 1.5), lambda w: flt(w, 0.5), 10 ** 30, (1,))(w)))

p_, s_ = {"self_": self_of(P, SENDS)}, {"self_": self_of(S, SERVES)}
add("asnMake", P.__init__, wire, weight=3, **p_)
add("asnDrain", lambda o, b: finished(P.drain(o), b), truly, weight=2, **p_)
add("asnMade", P.connection_made, some, weight=.2, **p_)
add("asnLost", P.connection_lost, lambda w: None if w.rng.random() < .4 else w.rng.choice([OSError("m"), RuntimeError("é")]), weight=2, **p_)
add("asnPause", P.pause_writing, **p_)
add("asnResume", P.resume_writing, **p_)
add("asnData", P.data_received, some, weight=.2, **p_)
add("asnEof", P.eof_received, weight=.2, **p_)
add("asnRestore", lambda o, b: finished(P.restore(o), b), truly, weight=3, **p_)
add("asvMake", S.__init__, *[some] * 6, weight=2, **s_, **opt(ssl_shutdown_timeout=r_(None, 5, X)))
add("asvShow", S.__repr__, **s_)
add("asvAttach", S._attach, X, **s_)
add("asvDetach", S._detach, X, weight=2, **s_)
add("asvWake", S._wakeup, weight=3, **s_)
add("asvStart", S._start_serving, weight=5, **s_)
add("asvLoop", S.get_loop, weight=.3, **s_)
add("asvServing", S.is_serving, weight=.3, **s_)
add("asvSocks", S.sockets.fget, weight=2, **s_)
add("asvClose", S.close, weight=6, **s_)
add("asvCloseAll", S.close_clients, weight=2, **s_)
add("asvAbortAll", S.abort_clients, weight=2, **s_)
add("asvBegin", lambda o, b: finished(S.start_serving(o), b), truly, weight=1, **s_)
add("asvForever", lambda o, b: finished(S.serve_forever(o), b), truly, weight=8, **s_)
add("asvWait", lambda o, b: finished(S.wait_closed(o), b), truly, weight=2, **s_)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
