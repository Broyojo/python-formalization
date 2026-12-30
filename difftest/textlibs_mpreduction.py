"""Differential test of Lib/multiprocessing/resource_sharer.py and reduction.py.

    python3 difftest/textlibs_mpreduction.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. os, socket, signal, threading, the connections, the pickler and self are objects that write down what is asked of them: no socket, no thread and no descriptor is made. The array that
recvfds() reads is one of the real module.
"""

import array
import functools
import multiprocessing.connection as K
import multiprocessing.reduction as M
import multiprocessing.resource_sharer as H
import socket
import struct
import sys
import types

import common
import textlibs_mpserver as S
import textlibs_mpsharedctypes as D
import textlibs_mptracker as R
import textlibs_wsgimod as WM
from textlibs_mpserver import C, F, NS, Named, Patch, T, Text, U, X, flt, known, meth, r_, real, some
from textlibs_mptracker import Lock

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
assert socket.SOL_SOCKET == socket.SCM_RIGHTS == 1
SHARER, DUP, PICKLER, dup_fd = H._ResourceSharer, H.DupFd, M.ForkingPickler, M.DupFd
NAMES = {f: {"m": f.__name__} for f in (getattr, M._rebuild_partial, M._rebuild_socket, M._reduce_method, M._reduce_method_descriptor, M._reduce_partial, M._reduce_socket)}
NAMES.update({SHARER._afterfork: {"m": "_ResourceSharer._afterfork"}, functools.partial: {"m": "functools.partial"}, type(M._C().f): {"m": "method"}, type(list.append): {"m": "method_descriptor"}, type(int.__add__): {"m": "wrapper_descriptor"}})
before = U.val
U.ERR = (*U.ERR, EOFError)


def val(x):
    if isinstance(x, (types.FunctionType, types.BuiltinFunctionType, type)):
        if x in NAMES:
            return NAMES[x]
        if x.__qualname__ in ("DupFd.__init__.<locals>.send", "DupFd.__init__.<locals>.close"):
            c = x.__closure__
            return [{"m": "DupFd." + x.__name__}, val(c[0].cell_contents)] if len(c) == 1 and x.__code__.co_freevars == ("new_fd",) else {"m": "another closure"}
    if isinstance(x, array.array):
        return {"m": "an array"}
    return before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = S.val = D.val = R.val = val
bad = [OSError, ValueError, KeyboardInterrupt]


class Odd(X):
    """An object with a comparison, a product and a length of its own"""
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, r_(True, False, X, 0), [TypeError])
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(True, False, X, 1), [TypeError])
    __rmul__ = lambda self, n: self.w.call("*", (n, self), {}, r_(4, X), [TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 1, 1, 2, 256, 300), [TypeError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, item, [IndexError, TypeError])
    __hash__ = object.__hash__


class Bound(X):
    """A bound method; its __class__ is asked for in the body only."""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return self.w.call("getattr", (self, n), {}, self.gives[n], [AttributeError])
        return super().__getattribute__(n)


Bound.__name__ = Bound.__qualname__ = "AnObject"
Store = type("AnObject", (X,), {"__setitem__": lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError, MemoryError])})
Odd.__name__ = Odd.__qualname__ = "AnObject"


def out(w, have=True, mask=None):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))
    current = lambda w: X(w, {"authkey": r_(b"key", some)})
    client = lambda w: X(w, {"send": meth(some, bad), "close": meth(some, bad)})
    hook = fn("sys.excepthook", None, [KeyboardInterrupt, ValueError])
    sys_ = NS(exc_info=sys.exc_info, excepthook=lambda t, v, tb: hook(v) if t is type(v) and tb is v.__traceback__ else hook("another exception"), platform="linux")
    signals = {n: fn("signal." + n) for n in (["pthread_sigmask", "valid_signals"] if mask else ["valid_signals"])}
    signals["SIG_BLOCK"] = H.signal.SIG_BLOCK
    partial = Named(w, "functools.partial")
    pickler = lambda w: X(w, {"dump": meth(some, [TypeError, OSError])})
    space = lambda n: w.call("socket.CMSG_SPACE", (n,), {}, r_(24, 32, X), [OverflowError]) if isinstance(n, (int, X)) else S.fails(w, "socket.CMSG_SPACE", (n,), TypeError("an integer is required"))
    return Patch((H, "os", NS(dup=fn("os.dup", r_(5, 9, X)), close=fn("os.close", None), getpid=fn("os.getpid", 77))), (H, "_resource_sharer", Named(w, "_resource_sharer", {"register": meth(some, bad), "get_connection": meth(lambda w: Lock(w), bad)})),
                 (H, "reduction", NS(send_handle=fn("reduction.send_handle", some, bad), recv_handle=fn("reduction.recv_handle", some, bad))), (H, "threading", NS(Lock=fn("threading.Lock", some, [RuntimeError]), Thread=fn("threading.Thread", lambda w: X(w, {"start": meth(None, [RuntimeError])}), [RuntimeError]))),
                 (H, "util", NS(register_after_fork=fn("util.register_after_fork", None, [TypeError]), sub_warning=fn("util.sub_warning", None, bad), debug=fn("util.debug", None, bad), is_exiting=fn("util.is_exiting", r_(False, False, False, True, None, X), [RuntimeError]))), (H, "process", NS(current_process=fn("process.current_process", current, [RuntimeError]))),
                 (H, "signal", NS(**signals)), (H, "sys", sys_), (K, "Client", fn("Client", client, bad)), (K, "Listener", fn("Listener", lambda w: X(w, {"address": r_("/tmp/listener", some)}), bad)),
                 (M, "HAVE_SEND_HANDLE", have), (M, "io", NS(BytesIO=fn("io.BytesIO", lambda w: X(w, {"getbuffer": meth(some, [BufferError])}), [MemoryError]))), (M, "ForkingPickler", fn("ForkingPickler", pickler, [TypeError])), (M, "register", fn("register", some, [TypeError])),
                 (M, "functools", NS(partial=partial)) if w.partial else (M, "functools", functools), (M, "context", NS(get_spawning_popen=fn("context.get_spawning_popen", r_(None, None, lambda w: X(w, {"DupFd": some, "duplicate_for_child": meth(some, bad)}))))), (sys.modules["multiprocessing"], "resource_sharer", NS(DupFd=fn("resource_sharer.DupFd", some, bad))),
                 (M, "sendfds", fn("sendfds", some, bad)), (M, "recvfds", fn("recvfds", r_(*[lambda w: known([w.rng.randrange(20)])] * 6, (), None, 5, Odd, lambda w: known([]), "ab", lambda w: (X(w), 1)), [RuntimeError, EOFError])), (M, "DupFd", fn("DupFd", some, bad)),
                 (M, "socket", NS(fromfd=fn("socket.fromfd", lambda w: w.rng.choice([Lock(w)] * 15 + [None])), CMSG_SPACE=space, socket=fn("socket.socket", some) if not w.names else Named(w, "socket.socket"), SOL_SOCKET=1, SCM_RIGHTS=1, AF_UNIX=Named(w, "socket.AF_UNIX"), SOCK_STREAM=Named(w, "socket.SOCK_STREAM"))),
                 *([(M, "array", NS(array=fn("array.array", r_(*[lambda w: Sized(w)] * 9, None), [TypeError, OverflowError])))] if w.array else []))


Sized = type("AnObject", (X,), {"__len__": lambda self: self.w.call("len", (self,), {}, r_(1, 1, 2, 0, 255, 256, 257, 700))})
D_BAD = (0, 0, 0, 0, .01, .03, .1)


def fun(name, f, *fixed, partial=False, names=False, arrays=False, **k):
    def go(*a, **kw):
        return f(*a, **kw)

    def outside(w):
        w.partial, w.names, w.array = partial, names, arrays
        return out(w)
    F.op(name, go, *fixed, **{"self_": lambda w, gives={}: some(w), "outside": outside, "bad": D_BAD, "weight": 2, **k})


def with_(f, *a, **k):
    with out(C.LAST[0], **k):
        return f(*a)


is_ = lambda make: {"self_": lambda w, gives={}: make(w)}
fd = r_(3, 5, 0, None, X, "a")
dup = lambda w: X(w, {"_id": some})
fun("shDupInit", DUP.__init__, fd, **is_(dup))


def closure(k):
    """The function of the name k that DupFd() makes for a descriptor"""
    def f(n, *a):
        w, got = C.LAST[0], []
        with Patch((H, "os", NS(dup=lambda fd: n)), (H, "_resource_sharer", NS(register=lambda *l: got.extend(l)))):
            DUP(3)
        return {f.__name__: f for f in got}[k](*a)
    return f


fun("shDupSend", closure("send"), some, r_(77, None, X), **is_(fd))
fun("shDupClose", closure("close"), **is_(fd), weight=1)
fun("shDupDetach", DUP.detach, **is_(dup))
address = r_("/tmp/listener", "/tmp/listener", some, None)
pair = lambda w: (w.rng.randrange(1, 9), r_(*[lambda w: (X(w), X(w))] * 25, None, (1, 2), lambda w: (X(w),))(w))
pairs = r_(*[lambda w: known([pair(w) for _ in range(w.rng.choice([0, 1, 1, 2, 3]))])] * 12, *[lambda w: C.Each(w, pair)] * 2, None, lambda w: known([None]), lambda w: known([(1, 2, 3)]))
conn = lambda w: Lock(w, {"recv": meth(r_(None, None, *[lambda w: (w.rng.randrange(1, 9), 77)] * 5, 5, (1,), X), [EOFError, OSError])})


class Conn(Lock):
    """A connection, whose __enter__() gives itself in most cases"""

    def __enter__(self):
        return self.w.call("with", (self,), {}, r_(*[lambda w: self] * 9, conn), [OSError])


Conn.__name__ = Conn.__qualname__ = "AnObject"
conn2 = lambda w: Conn(w, conn(w).__dict__["gives"])
listener = lambda w: X(w, {"accept": meth(r_(*[conn2] * 20, None), [OSError]), "close": meth(None, bad), "address": address})
cache = lambda w: Store(w, {"items": meth(pairs, [RuntimeError]), "clear": meth(None, [RuntimeError]), "pop": meth(r_(*[lambda w: (X(w), X(w))] * 9, None, (1, 2)), [KeyError])})
thread = lambda w: X(w, {"join": meth(None, [RuntimeError]), "is_alive": meth(r_(False, False, True, X), [RuntimeError])})
lock = lambda w: w.rng.choice([Lock(w, {"_at_fork_reinit": meth(None, [RuntimeError])})] * 25 + [None])
key = r_(*[0, 1, 7] * 5, None, "a", True, lambda w: flt(w, 1.5))
sharer = lambda w, gives={}: X(w, {"_lock": lock, "_address": address, "_key": key, "_cache": cache, "_listener": listener if gives is not None and w.rng.random() < .75 else None, "_thread": thread, "_start": meth(None, [AssertionError, OSError]), "_serve": some})
fun("shInit", SHARER.__init__, **is_(lambda w: X(w)))
fun("shRegister", SHARER.register, some, some, self_=sharer, weight=4)
fun("shGet", SHARER.get_connection, **is_(r_(*[lambda w: (address(w), 5)] * 9, None, (1,), "ab", X)), weight=3)
fun("shStop", SHARER.stop, self_=lambda w, gives={}: busy(w), left=("timeout",), some={"timeout": r_(None, 1, lambda w: flt(w, .5), X)}, weight=6)
busy = lambda w: X(w, {**sharer(w).__dict__["gives"], "_listener": listener})
fun("shAfterfork", SHARER._afterfork, self_=sharer, weight=4)
fun("shStart", SHARER._start, self_=lambda w, gives={}: X(w, {**sharer(w).__dict__["gives"], "_listener": seen(w)}), weight=3)


def seen(w):
    """The listener: None at first"""
    l = [listener, None] if w.rng.random() < .9 else [listener, listener]
    return lambda w: l.pop()(w) if l and l[-1] else l.pop() if l else listener(w)


fun("shServe", lambda o, m: with_(SHARER._serve, o, mask=m), r_(True, True, False), self_=lambda w, gives={}: busy(w), weight=8, bad=(0, 0, 0, .01, .03, .1))


class Super:
    def __init__(self, *a):
        C.LAST[0].call("super().__init__", a, {}, None, [TypeError])


class Pick(Super, X):
    """self of ForkingPickler: super() finds the __init__() of Super behind the class Pick."""


def picks(w, gives={}):
    o = Pick.__new__(Pick)
    X.__init__(o, w, {"_copyreg_dispatch_table": table, "dispatch_table": table, "_extra_reducers": some})
    return o


Pick.__name__ = Pick.__qualname__ = "AnObject"


def pick_init(o, *a):
    """The body with the class Pick in the cell __class__"""
    f = PICKLER.__init__
    assert f.__code__.co_freevars == ("__class__",)
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, None, (types.CellType(Pick),))(o, *a)


table = lambda w: X(w, {"copy": meth(table, [MemoryError]), "update": meth(None, [TypeError])})
for n in (0, 1, 2, 3):
    fun("rdPickInit" + " " * n, pick_init, *[some] * n, self_=picks, weight=.7)
fun("rdPickRegister", PICKLER.register.__func__, some, some, **is_(lambda w: X(w, {"_extra_reducers": lambda w: Store(w)})))
protocol = r_(None, 0, 2, 5, -1, X)
fun("rdPickDumps", PICKLER.dumps.__func__, some, **is_(lambda w: X(w, {}, lambda w: X(w, {"dump": meth(some, [TypeError])}))), left=("protocol",), some={"protocol": protocol})
fun("rdDump", M.dump, some, left=("protocol",), some={"protocol": protocol})
sock = lambda w: X(w, {"sendmsg": meth(some, [OSError]), "recv": meth(r_(*[b"A"] * 9, b"", b"B", None, Odd, "A"), [OSError]), "send": meth(some, [OSError, ValueError]), "recvmsg": meth(received, [OSError])})
fds = r_(*[lambda w: known([w.rng.randrange(9) for _ in range(w.rng.randrange(4))])] * 5, (), (1, 2), None, X)
fun("rdSendfds", M.sendfds, fds, **is_(sock), arrays=True, weight=3)
ints = lambda w: struct.pack("i" * (n := w.rng.choice([0, 1, 1, 1, 2, 3])), *[w.rng.choice([3, 5, 9, 0, -1, 256, 2 ** 31 - 1, -2 ** 31, 70000]) for _ in range(n)])
data = r_(*[ints] * 12, b"abc", b"\x01\x00\x00\x00\x02", lambda w: ints(w) * 256, lambda w: struct.pack("i", 7) * w.rng.choice([255, 256, 257]))
item = lambda w: w.rng.choice([lambda: (1, 1, data(w))] * 25 + [lambda: (1, 2, data(w)), lambda: (0, 1, data(w)), lambda: (1, 1), lambda: None, lambda: (Odd(w), 1, data(w)), lambda: (1, Odd(w), data(w)), lambda: (True, 1, data(w)), lambda: ("a", None, b"")])()


def received(w):
    r = w.rng
    i = item(w)
    n = len(i[2]) // 4 % 256 if type(i) is tuple and len(i) == 3 else 1
    m = r.choice([bytes([n])] * 12 + [b"", bytes([(n + 1) % 256]), b"A"])
    l = r.choice([known([i])] * 25 + [known([]), known([]), known([i, i]), (i,), (), None, 5, Odd(w)])
    return r.choice([(m, l, 0, None)] * 50 + [(b"", known([]), 0, None)] * 2 + [None, (m, l)])


size = r_(*[1, 1, 2, 3, 0] * 25, -1, 256, True, None, "a", b"a", (1,), Odd, lambda w: flt(w, 1.5), lambda w: known({}), 2 ** 62)
fun("rdRecvfds", M.recvfds, size, **is_(sock), weight=12)
fun("rdSendHandle", M.send_handle, some, some, **is_(lambda w: X(w, {"fileno": meth(r_(5, 7, None), bad)})))
fun("rdRecvHandle", M.recv_handle, **is_(lambda w: X(w, {"fileno": meth(r_(5, 7, None), bad)})), weight=3)
fun("rdDupFd", lambda f, h: with_(dup_fd, f, have=h), r_(True, True, False), **is_(fd), weight=3)
word = r_("f", "f", "g", "é", some)
fun("rdMethod", M._reduce_method, **is_(r_(*[lambda w: Bound(w, {"__self__": r_(None, some, some), "__class__": some, "__func__": lambda w: X(w, {"__name__": word})})] * 9, None, 5)))
fun("rdCf", M._C.f, weight=.3)
fun("rdDescriptor", M._reduce_method_descriptor, **is_(r_(*[lambda w: X(w, {"__objclass__": some, "__name__": word})] * 9, None)), weight=1)


def partial_(p):
    """_reduce_partial(); a dict in the answer that nobody gave is a new one of this call, and one of an earlier call is not."""
    v, w = M._reduce_partial(p), C.LAST[0]
    d = v[1][2]
    if type(d) is dict and id(d) not in WM.GIVEN and id(d) not in U.OLD:
        assert id(d) not in U.NEW and M._reduce_partial(types.SimpleNamespace(func=0, args=(), keywords={}))[1][2] is not d
        U.NEW[id(d)] = len(w.log), 0, d
    return v


fun("rdPartial", partial_, **is_(r_(*[lambda w: X(w, {"func": some, "args": r_((), (1, 2), some), "keywords": r_(lambda w: known({}), lambda w: known({"a": 1}), None, some)})] * 9, None)), weight=2)
fun("rdRebuildPartial", M._rebuild_partial, r_(*[(), (1, 2), (None,)] * 4, lambda w: known([3]), lambda w: C.Each(w, some), None, 5, "ab", b"a"), r_(*[lambda w: known({}), lambda w: known({"a": 1}), lambda w: known({"a": some(w), "é": None})] * 4, None, 5, (), lambda w: known({1: 2})), partial=True, weight=3)
fun("rdSocket", M._reduce_socket, **is_(r_(*[lambda w: X(w, {"fileno": meth(r_(5, -1), bad), "family": some, "type": some, "proto": some})] * 9, None)))
fun("rdRebuildSocket", M._rebuild_socket, some, some, r_(0, some), **is_(lambda w: X(w, {"detach": meth(fd, bad)})))
for n in (0, 1, 2):
    fun("rdAbstract" + " " * n, M.AbstractReducer.__init__, *[some] * n, names=True, weight=.7)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    c = T.gen_case(r)
    c["op"] = c["op"].strip() if "op" in c else None
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
