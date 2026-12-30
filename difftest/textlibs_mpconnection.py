"""Differential test of Lib/multiprocessing/connection.py: the time limit, the families of addresses, _ConnectionBase and Connection.

    python3 difftest/textlibs_mpconnection.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_cpprocess.py. memoryview, time, os, util, sys, socket, _ForkingPickler and the pipe or socket below are objects that write down what is asked of them: nothing is opened and nothing is sent.
"""

import ast
import multiprocessing.connection as M

import common
import textlibs_cpprocess as C
from textlibs_cpprocess import F, Lock, Mod, NS, Named, Num, Patch, T, Text, U, Word, X, boolish, flt, known, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
before = U.val


def val(x):
    return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)] if type(x) is slice else before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = val
BASE = M._ConnectionBase
time_ = lambda w: flt(w, w.rng.choice([0.0, 20.0, 100.25, 1e9, 2.0 ** 60, 5.5]))
number = r_(0, 1, 2, 20, 100, True, -1, 10 ** 400, 2 ** 60 + 1, time_, time_, lambda w: flt(w, float("nan")), lambda w: flt(w, float("inf")), lambda w: flt(w, -0.5), None, "a", Num)
position = r_(0, 0, 0, 1, 2, 3, 4, 5, 8, 16, 17, True, False, -1, 10 ** 30, T.Level.HIGH)
odd = r_(None, "a", (1,), Num, lambda w: flt(w, 1.0), lambda w: flt(w, 0.0), lambda w: flt(w, float("nan")))
offset = lambda w: position(w) if w.rng.random() < .85 else odd(w)
whole = lambda w: position(w) if w.rng.random() < .85 else r_(None, "a", (1,), b"a", Num, Num, *[lambda w: flt(w, w.rng.choice([0.0, -0.0, 1.0, 2.0, 2.5, 7.9, 0.1, float("nan"), float("inf"), -1.5, 1e-310]))] * 4)(w)


class View(Lock):
    """A memoryview"""
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(9), [TypeError])

    def __enter__(self):
        super().__enter__()
        return self

    def __getitem__(self, s):
        return self.w.call("[]", (self, s), {}, X, [TypeError, ValueError])


View.__name__ = View.__qualname__ = "AnObject"
view = lambda w: View(w, {"itemsize": r_(1, 1, 1, 1, 2, 4, 8, 0), "nbytes": r_(0, 1, 2, 4, 5, 8, 8, 16, 16, 100), "cast": meth(view, [TypeError])})
data = r_(b"", b"abc", b"\x00\xff'\"\\", b"\n" * 5, lambda w: bytes(w.rng.randrange(256) for _ in range(w.rng.randrange(6))))
got = lambda w: X(w, {"tell": meth(r_(0, 1, 2, 3, 4, 8, 9, 16)), "getvalue": meth(data), "getbuffer": meth(some), "seek": meth(0), "readinto": meth(r_(0, 4), [TypeError])})
ME = {"_handle": r_(None, 0, 3, 7, 7, 7, X), "_readable": r_(True, True, False, boolish), "_writable": r_(True, True, False, boolish), "_poll": meth(boolish, [OSError]), "_send_bytes": meth(None, [OSError, BrokenPipeError]),
      "_recv_bytes": meth(r_(None, *[got] * 6), [EOFError, OSError]), "_bad_message_length": meth(None, [OSError]), **{n: meth(None, [OSError]) for n in ("_close", "close", "_check_closed", "_check_readable", "_check_writable")}}
me = lambda w, gives={}: X(w, ME)
hexed = lambda n: lambda w: X(w, {"hex": meth(r_("ab" * n, "0123456789ab", Text("cd"), X))})


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))
    return Patch((M, "time", NS(monotonic=fn("time.monotonic", r_(time_, time_, time_, number)))), (M, "memoryview", fn("memoryview", view, [TypeError])), (M, "hasattr", fn("hasattr", r_(True, False, X))), (M, "next", fn("next", r_(0, 1, 2, 77, 10 ** 30))),
                 (M, "socket", Named(w, "socket")), (M, "_mmap_counter", Named(w, "_mmap_counter")), (M, "sys", Mod(w, "sys", {"platform": r_("linux", "linux", "darwin", "win32", "win32", "win32", Text("win32"), Word)})),
                 (M, "os", NS(urandom=fn("os.urandom", hexed(6)), getpid=fn("os.getpid", r_(5, 6, 77)), path=NS(join=fn("os.path.join")))), (M, "_ForkingPickler", NS(dumps=fn("_ForkingPickler.dumps", some, [TypeError]), loads=fn("_ForkingPickler.loads", some, [EOFError]))),
                 (M, "util", NS(get_temp_dir=fn("util.get_temp_dir"), is_abstract_socket_namespace=fn("util.is_abstract_socket_namespace", r_(True, False, X), [TypeError]), _TMPSOCK_SUFFIXLEN=M.util._TMPSOCK_SUFFIXLEN, _TMPSOCK_PREFIX=M.util._TMPSOCK_PREFIX)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    F.op(name, f, *fixed, **{"self_": me, "outside": out, "bad": bad, "weight": weight, **k})


family = r_("AF_INET", "AF_UNIX", "AF_PIPE", "AF_INET", "AF_UNIX", "AF_PIPE", Text("AF_PIPE"), Text("AF_UNIX"), "AF_INET6", "", "af_unix", None, 5, b"AF_UNIX", (1, 2), Word)
fun("initTimeout", M._init_timeout, self_=None, left=("timeout",), some={"timeout": number}, weight=2)
fun("checkTimeout", M._check_timeout, number, self_=None, weight=2)
fun("anyAddress", M.arbitrary_address, family, self_=None, weight=4)
fun("checkFamily", M._validate_family, family, self_=None, weight=5)
fun("addressType", lambda a, exact: M.address_type(a), r_(("h", 1), (), ("", 0, 0, 0), "/tmp/s", "", "\\\\.\\pipe\\x", "\\\\", "\\x", "\0ab", "é", b"\0ab", b"/x", b"", None, 5, True, X, lambda w: known(["h", 1]), lambda w: known({"a": 1}), lambda w: known({}), real), r_(True), self_=None, weight=4)


class Pair(tuple):
    """A subclass of tuple, as a namedtuple is"""


T.VALUES[Pair] = lambda x: U.val(tuple(x))


fun("addressTypeSub", lambda a, exact: M.address_type((Text if isinstance(a, str) else Pair)(a)), r_("/tmp/s", "", "\\\\.\\pipe\\x", "\0ab", (), ("h", 1), ("h",), (5,), (None,), (("a", 1),), (b"a",), lambda w: (X(w),), lambda w: (X(w), 1), lambda w: (real(w),), (1, 2, 3)), r_(False), self_=None, weight=2)
fun("connInit", BASE.__init__, r_(0, 1, 7, 7, 7, -1, True, None, "a", (1,), real, *[lambda w: X(w, {"__index__": meth(r_(3, 0, -1, Num, None, 5))})] * 3), left=("readable", "writable"), some={n: r_(True, False, None, 0, 1, "", "a", X) for n in ("readable", "writable")}, weight=5)
for n, f in dict(connDel=BASE.__del__, checkClosed=BASE._check_closed, checkReadable=BASE._check_readable, checkWritable=BASE._check_writable, badLength=BASE._bad_message_length, closedP=BASE.closed.fget, readableP=BASE.readable.fget, writableP=BASE.writable.fget,
                 filenoM=BASE.fileno, closeC=BASE.close, detachC=BASE._detach, recvC=BASE.recv, enterC=BASE.__enter__).items():
    fun(n, f, weight={"closeC": 2, "badLength": 2, "recvC": 2}.get(n, 1))
fun("sendBytes", BASE.send_bytes, some, left=("offset", "size"), some={"offset": offset, "size": lambda w: None if w.rng.random() < .2 else offset(w)}, weight=16)
fun("sendC", BASE.send, some, weight=2)
fun("recvBytes", BASE.recv_bytes, left=("maxlength",), some={"maxlength": r_(None, 0, 5, 100, True, -1, odd)}, weight=5)
fun("recvInto", BASE.recv_bytes_into, some, left=("offset",), some={"offset": whole}, weight=16)
fun("pollC", BASE.poll, left=("timeout",), some={"timeout": number}, weight=2)
fun("exitC", BASE.__exit__, some, some, some)


class Buf(Lock):
    """Something with a length that is cut and joined; w.rest is what is left of it."""
    __len__ = lambda self: self.w.call("len", (self,), {}, self.n)
    __getitem__ = lambda self, s: self.w.call("[]", (self, s), {}, lambda w: Buf.of(w, 0), [TypeError])
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, some, [TypeError])

    @classmethod
    def of(cls, w, n):
        b = cls(w)
        b.__dict__["n"] = n
        return b


Buf.__name__ = Buf.__qualname__ = "AnObject"


def filled(w, n):
    return bytes(w.rng.randrange(256) for _ in range(n)) if n < 12 and w.rng.random() < .8 else Buf.of(w, n)


def whole_buf(w):
    if w.rng.random() < .04:
        return w.rng.choice([None, 5, True])
    w.rest = w.rng.choice([0, 1, 2, 3, 4, 5, 8, 11, 16384, 100000])
    return filled(w, w.rest)


def wrote(w):
    n = w.rng.choice([w.rest, w.rng.randrange(w.rest + 1), min(w.rest, 1), min(w.rest, 65536)])
    w.rest -= n
    return n


def size(w):
    w.rest = w.rng.choice([0, 1, 2, 3, 4, 5, 8, 11, 65535, 65536, 65537, 131072, 200000, -1])
    return w.rest


def chunk(w):
    top = min(w.rest, 1 << 16)
    n = w.rng.choice([top, top, top, w.rng.randrange(top + 1), 1, 0])
    w.rest -= n
    return filled(w, n)


CONN = M.Connection
nodes = [n for n in ast.walk(ast.parse(open(M.__file__).read())) if isinstance(n, ast.FunctionDef) and n.name == "_close"]
WINDOWS = [n for n in nodes if "closesocket" in ast.dump(n)]
assert len(WINDOWS) == 1


def lower(w, name=None):
    """The outside; the defaults of _close, _write and _read were taken when the class was made, so they are put into the functions."""
    p = out(w)
    ws = [w.fn("os." + n, g, [OSError, InterruptedError]) for n, g in (("close", None), ("write", wrote), ("read", chunk))]
    return Patch(*p.what, (M, "wait", w.fn("wait", r_([], X, boolish, lambda w: known([1])), [OSError])), (M, "io", NS(BytesIO=w.fn("io.BytesIO", lambda w: X(w, {"write": meth(r_(3, None), [MemoryError])})))), *((f, "__defaults__", (d,)) for f, d in zip((CONN._close, CONN._send, CONN._recv), ws)))


def shut_windows(w):
    """The other _close, compiled from the source for a _multiprocessing of the test"""
    env = {"_multiprocessing": NS(closesocket=w.fn("_multiprocessing.closesocket", None, [OSError]))}
    exec(compile(ast.Module([WINDOWS[0]], []), "connection", "exec"), env)
    return env["_close"]


shut_windows.of_world = True
heads = [b"\0\0\0\0", b"\0\0\0\5", b"\0\0@\0", b"\0\0\1\0", b"\x7f\xff\xff\xff", b"\x80\0\0\0", b"\xff\xff\xff\xfe"]


def head(w):
    w.step = getattr(w, "step", 0) + 1
    r = w.rng.random()
    if r < .04:
        return w.rng.choice([b"", b"abc", b"abcdefg", b"123456789"])
    if w.step == 1:
        return b"\xff" * 4 if r < .45 else w.rng.choice(heads) if r < .9 else bytes(w.rng.randrange(256) for _ in range(4))
    return w.rng.choice([b"\0\0\0\0\x80\0\0\0", b"\0" * 7 + b"\5", b"\xff" * 8, bytes(w.rng.randrange(256) for _ in range(8))])


frame = lambda w: X(w, {"getvalue": meth(head)})
long_ = lambda w: Buf.of(w, w.rng.choice([0, 1, 16383, 16384, 16385, 16385, 100000, 0x7ffffffe, 0x7fffffff, 0x7fffffff, 0x80000000, 0x80000000, 2 ** 40, 2 ** 63 - 1]))
CME = {"_handle": r_(3, 7, 0, X, None), "_send": meth(None, [OSError, BrokenPipeError]), "_recv": meth(frame, [EOFError, OSError])}
cme = lambda w, gives={}: X(w, CME)
low = lambda name, f, *fixed, **k: fun(name, f, *fixed, **{"self_": cme, "outside": lower, **k})
low("shutC", CONN._close, left=("_close",), some={"_close": meth(None, [OSError])}, weight=2)
low("shutW", shut_windows, left=("_close",), some={"_close": meth(None, [OSError])}, weight=2)
low("sendAll", CONN._send, whole_buf, left=("write",), some={"write": meth(wrote, [OSError])}, weight=8)
low("recvAll", CONN._recv, size, left=("read",), some={"read": meth(chunk, [OSError])}, weight=8)
low("frameOut", CONN._send_bytes, r_(*[long_] * 6, b"", b"abc", b"\xff" * 11, "abc", None, (1,), 5), weight=8)
low("frameIn", CONN._recv_bytes, left=("maxsize",), some={"maxsize": r_(None, None, 0, 5, 4, 256, 2 ** 31, 2 ** 31 - 1, 10 ** 30, -5, True, "a", Num, lambda w: flt(w, 5.0), lambda w: flt(w, float("nan")), lambda w: flt(w, 4.5))}, weight=10)
low("pollW", CONN._poll, number, weight=2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ("addressType",)

if __name__ == "__main__":
    common.main(T.gen_case, U.run_python)
