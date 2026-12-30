"""Differential test of Lib/socket.py.

    python3 difftest/textlibs_socket.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_tracemalloc.py: each function runs as it is with objects of the test, whose attributes, methods and operators the outside gives. _socket, os, io, selectors and the functions and
classes of the module that a body calls are calls of the outside there. No socket is made and no connection opened.
"""

import ast
import errno
import inspect
import io
import socket as I
import sys
import types

import common
import textlibs_http_files as F
import textlibs_smtplib as L
import textlibs_tracemalloc as M
import textlibs_unittest as U
from textlibs_fileinput import Deaf
from textlibs_pdbout import LEFT, Left, Patch
from textlibs_smtplib import Token, meth
from textlibs_tracemalloc import X
from textlibs_unittest import boolish

NS = types.SimpleNamespace
F.OPS.clear()
F.WEIGHTS.clear()
P, K, S, IO = U.P, F.L.K, I.socket, I.SocketIO
some = lambda w: w.some()
CONST = {id(getattr(I, n)): n for n in ("AF_INET", "AF_INET6", "AF_UNIX", "SOCK_STREAM", "SOCK_DGRAM")}
CLASSES = {id(getattr(I, n)): n for n in ("AddressFamily", "SocketKind", "_GiveupOnSendfile")}
before = U.val
now = []


class Const(int):
    """A number of the module _socket, by its name"""

    def __new__(cls, name, n):
        x = int.__new__(cls, n)
        x.name = name
        return x


X.__and__, X.__rand__ = L.binary("&"), L.binary("&", True)
X.__isub__ = L.binary("-=")
INTS = lambda w: w.rng.choice([0, 1, 5, -1, 10 ** 4300, 10 ** 4299, -10 ** 4300, 7, 8] * 2 + [True, "5", None, b"5", 1.5, (1,), Own(w, 9)])
X.__int__ = lambda self: self.w.call("int", (self,), {}, INTS, [TypeError])


class Own(int):
    """An instance of a subclass of int with an __int__ of its own, which `%i` does not call"""

    def __new__(cls, w, i):
        w.n += 1
        x = int.__new__(cls, i)
        x.n, x.w = w.n, w
        w.kinds[x.n] = x, i
        return x

    __int__ = __index__ = lambda self: self.w.call("int", (self,), {}, INTS)
    __str__ = __repr__ = lambda self: "NOT ASKED"


class Indexed(P.Obj):
    """An object with an __index__ and no __int__"""

    def __init__(self, w):
        w.n += 1
        self.n, self.w = w.n, w
        w.kinds[self.n] = self, None

    def __index__(self):
        return self.w.call("int", (self,), {}, INTS, [TypeError])


class Super:
    """What super() gives"""
    for n in ("detach", "seekable"):
        exec(f"def {n}(self): return now[-1].call('super().{n}', (), {{}}, None, [OSError])")
    family = property(lambda self: now[-1].call("super().family", (), {}, numbers))
    type = property(lambda self: now[-1].call("super().type", (), {}, numbers))


class Sock(X, Super):
    """self; `self.__class__` in a body of socket.py is a call too."""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == I.__file__:
            return self.w.call("getattr", (self, n), {}, lambda w: X(w, {"__name__": lambda w: w.rng.choice(["C", "é", w.some()]), "__module__": word, "__qualname__": word}), [AttributeError])
        if n == "__class__":
            return Sock
        return super().__getattribute__(n)


Sock.__name__ = "AnObject"
flt = lambda w, x: U.with_w(F.Flt(x), w)


class Shown:
    """The repr and the text of a container are asked."""
    __repr__ = lambda self: self.w.call("repr", (self,), {}, F.text)
    __str__ = lambda self: self.w.call("str", (self,), {}, F.text)


L.X.__mul__ = L.binary("*")
NAMED = {c: type(c.__name__, (Shown, c), {"__module__": "builtins"}) for c in (tuple, list, dict)}
NAMED[tuple].__ne__ = lambda self, other: self.w.call("!=", (self, other)) if isinstance(other, L.X) else tuple.__ne__(self, other)
shown = lambda w, x: U.with_w(NAMED[type(x)](x), w)
tup = lambda w, *l: shown(w, l)
word = lambda w: w.rng.choice(["m", "é", "", "a.b", None, 5, X(w)])
numbers = lambda w: w.rng.choice([I.AF_INET, I.AF_INET6, I.SOCK_STREAM, 2, 1, 10, -1, 0, 3, True, flt(w, 2.0), flt(w, 1.0), flt(w, -1.0), flt(w, 2.5), flt(w, float("inf")), flt(w, float("nan")), None, "x", b"x", tup(w), X(w), X(w)])


def val(x):
    if id(x) in CONST:
        return {"m": CONST[id(x)]}
    if id(x) in CLASSES:
        return {"m": CLASSES[id(x)]}
    if type(x) is slice:
        return {"m": repr(x)}
    if type(x) is memoryview:
        return {"d": [{"m": "memoryview"}, before(bytes(x).decode("latin-1"))]}
    if type(x) is NAMED[tuple]:
        return [val(v) for v in x]
    if type(x) in (Own, Num):
        return {"o": x.n}
    if type(x) is Const:
        return {"m": x.name}
    if type(x) in ERRORS.values():
        return [[k.__name__ for k in type(x).__mro__], str(x)]
    return before(x)


ERRORS = {}


class Made(type):
    """The class of the OSErrors of the test; when create_server() makes one, this is a call of the outside."""

    def __call__(cls, *a):
        if sys._getframe(1).f_code.co_name == "create_server":
            return now[-1].call("OSError", a, {}, lambda w: P.make(w.rng.choice([OSE, OSE, TE]), w.rng.choice(["m", "", "é"])))
        return super().__call__(*a)


Err = Made("OSError", (OSError,), {"errno": property(lambda self: now[-1].call("errno", (self,), {}, lambda w: w.rng.choice([11, 11, 11.0, 35, None, 0, True, "x"]))),
                                   "strerror": property(lambda self: now[-1].call("strerror", (self,), {}, lambda w: w.rng.choice(["no", "é", None, 5, b"x", w.some()])))})
ERRORS[OSError] = Err


def error(c):
    """c with an errno and a strerror that are asked"""
    if c not in ERRORS and issubclass(c, OSError):
        ERRORS[c] = Made(c.__name__, (c, Err), {})
    return ERRORS.get(c, c)


OSE, TE, BE = error(OSError), error(TimeoutError), error(BlockingIOError)
P.EXC[:] = [error(c) for c in P.EXC]
U.val = U.P.val = F.B.val = M.val = val


class World(U.World):
    def born(self, x):
        """A list that the body made, by the number of the calls before it"""
        if type(x) is list and id(x) not in U.NEW and id(x) not in self.mine:
            U.NEW[id(x)] = 0 if self.log and self.log[0][0] == "_socket.getaddrinfo" else len(self.log), 0, x
        elif type(x) is tuple:
            for y in x:
                self.born(y)
        return x


    def call(self, *a, **k):
        self.last = super().call(*a, **k)
        return self.last


U.World = World
unequal = X.__ne__


def sides(self, other):
    """In _fallback_socketpair the answer of the last call is the right side of !=, also when Python asks it because the left one has no answer."""
    if sys._getframe(1).f_code.co_name == "_fallback_socketpair" and getattr(self.w, "last", None) is self and other is not self:
        return self.w.call("!=", (other, self), {}, M.truths, [TypeError])
    return unequal(self, other)


X.__ne__ = sides


def real(f):
    """f, with super() for the objects of the test"""
    if "__class__" not in f.__code__.co_freevars:
        return f
    cells = tuple(types.CellType(Sock) if n == "__class__" else c for n, c in zip(f.__code__.co_freevars, f.__closure__))
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, f.__defaults__, cells)


odd = lambda w: w.rng.choice([tup(w), tup(w, 1), U.lis(w), U.lis(w, 1), b"", b"a", bytearray(b"a"), {}, "", 10 ** 400])
count = lambda w: odd(w) if w.rng.random() < .15 else w.rng.choice([0, 0, 1, 2, -1, True, flt(w, 1.0), flt(w, 0.0), flt(w, float("inf")), flt(w, float("-inf")), flt(w, float("nan")), None, "x", X(w)])
ATTRS = {"family": numbers, "type": numbers, "proto": numbers, "_closed": boolish, "closed": boolish, "_io_refs": count, "_timeout_occurred": lambda w: w.rng.choice([False, False, False, boolish(w)]), "_reading": boolish, "_writing": boolish, "_mode": some,
         "_accept": meth(lambda w: w.rng.choice([(3, ("h", 1))] * 9 + [(1,), (1, 2, 3), None, "ab", X(w)])), "gettimeout": meth(lambda w: w.rng.choice([None, 0, flt(w, 0.0), 1.5, 3, X(w)])),
         "_sendfile_zerocopy": meth(), "_sendfile_use_send": meth(), "_sendfile_use_sendfile": meth(None, [I._GiveupOnSendfile]),
         "_sock": lambda w: w.rng.choice([X(w, {"recv_into": meth(None, [OSE, OSE, TE, TE, BE]), "send": meth(None, [OSE, OSE, TE, BE]), "fileno": meth(count), "_decref_socketios": meth()})] * 9 + [None]),
         **{n: meth() for n in ("fileno", "close", "_real_close", "_checkClosed", "_checkReadable", "_checkWritable")}}
BAD = (0, 0, .02, .05, .15, .3)


def me(w, gives={}):
    return Sock(w, {**ATTRS, **gives})


ADDRESS = [lambda w: w.rng.choice([tup(w, "h", 1), w.some(), tup(w), None, w.some()]), [OSE, AttributeError, ERRORS.get(OSError, OSError), TE]]
ATTRS.update({"getsockname": meth(*ADDRESS), "getpeername": meth(*ADDRESS), "_check_sendfile_params": meth()})


def is_int(w):
    return lambda x, c: w.call("isinstance", (x, c), {}, boolish) if not isinstance(x, (int, float, str, bytes, bytearray, tuple, list, dict, type(None))) else isinstance(x, c)


class Io(NS):
    """The module io; its DEFAULT_BUFFER_SIZE is a read that the outside answers."""

    def __init__(self, w, **k):
        super().__init__(w=w, **k)

    def __getattribute__(self, n):
        w = super().__getattribute__("w")
        return w.call("getattr", (M.Class(w, "io"), n), {}, numbers) if n == "DEFAULT_BUFFER_SIZE" else super().__getattribute__(n)


def outside(w):
    now[:] = [w]
    w.read = Deaf()
    made = lambda w: X(w, {"settimeout": meth(), "setblocking": meth()})
    raw = w.fn
    info = lambda w: w.rng.choice([(2, 1, 6, "", ("h", 1)), (2, 1, 6, "", w.some()), U.lis(w, 1, 2, 3, 4, 5)] * 5 + [(1, 2, 3, 4), (1,) * 6, "abcde", "abc", None, X(w)])
    low = NS(socket=NS(**{"__init__": w.fn("_socket.socket.__init__", None, [OSE, ValueError])}), SOL_SOCKET=Const("SOL_SOCKET", 1), SCM_RIGHTS=Const("SCM_RIGHTS", 1),
             getaddrinfo=w.fn("_socket.getaddrinfo", lambda w: w.rng.choice([U.lis(w, *(info(w) for _ in range(w.rng.randrange(4))))] * 9 + [None, (), X(w)]), [OSE]))
    return Patch((I, "_socket", low), (I, "dup", w.fn("dup", None, [OSE])), (I, "socket", w.fn("socket", made, [OSE])), (I, "getdefaulttimeout", w.fn("getdefaulttimeout", lambda w: w.rng.choice([None, None, None, 0, 1.5, X(w)]))),
                 (I, "_intenum_converter", w.fn("_intenum_converter")), (I, "partial", w.fn("partial")), (I, "os", NS(sendfile=Token("os.sendfile"), **{n: w.fn("os." + n, None, [OSE]) for n in ("get_inheritable", "set_inheritable")})),
                 (I, "SocketIO", w.fn("SocketIO")), (I, "isinstance", is_int(w)), (I, "io", Io(w, **{n: w.fn("io." + n, None, [ValueError]) for n in ("text_encoding", "TextIOWrapper", "BufferedRWPair", "BufferedReader", "BufferedWriter")}, RawIOBase=NS(**{"__init__": w.fn("io.RawIOBase.__init__"), "close": w.fn("io.RawIOBase.close")}))), F.importing(w, "array", lambda w: X(w, {"array": meth()})))


def op(name, f, *fixed, **k):
    F.op(name, real(f), *fixed, **{"outside": outside, "bad": BAD, **k})


numb = lambda w: w.rng.choice([-1, -1, -1, None, numbers(w)])
op("converterM", I._intenum_converter, some, lambda w: w.rng.choice([X(w, {}, None)] * 9 + [None, 5]))
op("initM", S.__init__, left=("family", "type", "proto", "fileno"), some={"family": numb, "type": numb, "proto": numb, "fileno": lambda w: w.rng.choice([None, None, 0, 5, w.some()])}, self_=me, weight=3)
op("enterM", S.__enter__, self_=me, weight=.2)
op("exitM", S.__exit__, some, some, some, self_=me)
plain_or = lambda w, gives={}: me(w, gives) if w.rng.random() < .9 else w.rng.choice([None, 5, True, "x"])
op("pickleM", S.__getstate__, self_=plain_or)
op("dupM", S.dup, self_=me, weight=2)
op("acceptM", S.accept, self_=me, weight=3)
op("useSendfile", S._sendfile_use_sendfile, some, left=("offset", "count"), some={"offset": some, "count": some}, self_=me)
op("sendfileM", S.sendfile, some, left=("offset", "count"), some={"offset": some, "count": some}, self_=me)
op("decref", S._decref_socketios, self_=me, weight=2)
real_close = F.of_world(lambda w: types.FunctionType(S._real_close.__code__, S._real_close.__globals__, "_real_close", (F.Named(w, "_socket.socket", {"close": meth()}),)))
F.op("realClose", real_close, left=("_ss",), some={"_ss": lambda w: X(w, {"close": meth()})}, self_=me, bad=BAD, outside=lambda w: now.__setitem__(slice(None), [w]) or Patch())
op("closeM", S.close, self_=me, weight=2)
op("detachM", S.detach, self_=me)
op("familyM", S.family.fget, self_=me)
op("typeM", S.type.fget, self_=me)
op("getInh", S.get_inheritable, self_=me)
op("setInh", S.set_inheritable, some, self_=me)
op("fromfdM", I.fromfd, some, some, some, left=("proto",), some={"proto": some})
op("sendFds", I.send_fds, lambda w: X(w, {"sendmsg": meth()}), some, some, left=("flags", "address"), some={"flags": some, "address": some})
op("infoM", I.getaddrinfo, some, some, left=("family", "type", "proto", "flags"), some={n: some for n in ("family", "type", "proto", "flags")}, weight=3)
io_mode = lambda w: w.rng.choice(["r", "w", "rw", "rb", "wb", "rwb", "wr", "", "b", None, 5, b"r", (), ("r",), ("r", "w"), K.Texts(w, "r"), X(w), X(w), U.lis(w, "r"), U.with_w(M.Flt(0.0), w)])
op("ioInit", IO.__init__, some, io_mode, self_=me, weight=3)
op("readintoM", IO.readinto, some, self_=me, weight=5)
op("writeM", IO.write, some, self_=me, weight=4)
op("readable", IO.readable, self_=me)
op("writable", IO.writable, self_=me)
op("seekable", IO.seekable, self_=me)
op("filenoM", IO.fileno, self_=me)
op("nameM", IO.name.fget, self_=me)
op("modeM", IO.mode.fget, self_=me, weight=.5)
op("ioClose", IO.close, self_=me)
modes = lambda w: w.rng.choice(["r", "w", "rw", "rb", "wb", "rwb", "wr", "", "b", "brw", "rr", "x", "r+", None, 5, flt(w, 1.5), b"r", b"", bytearray(b"b"), X(w), X(w), K.Texts(w, "rb"), K.Texts(w, "x"), *(shown(w, x) for x in [(), ("r",), ("r", "w"), ("rb",), ("r", None), (U.lis(w, "r"), "x"), ("r", {}), {"b": 1}, {"r": 1, "z": 2}, (K.Texts(w, "b"),)])])
deep = lambda w: w.rng.choice([(("r", U.lis(w)),), ("r", ((), {})), (("r", ("w",)),), (((bytearray(b"r"),),), "r"), ("r", K.bad_hash(X, w)), (("r", K.bad_hash(X, w)),), U.lis(w, K.bad_hash(X, w), U.lis(w)), (X(w), U.lis(w)), (("r", X(w)), ()), (K.bad_hash(K.Texts, w, "r"),)])
whole = lambda w, x: shown(w, x) if type(x) is tuple else x        # the repr of a container is asked as one
MAKE = {"mode": lambda w: whole(w, deep(w)) if w.rng.random() < .2 else modes(w), "buffering": lambda w: w.rng.choice([None, 0, 1, -1, False, 4096, numbers(w)]), "encoding": some, "errors": some, "newline": some}
number = lambda w: w.rng.choice([3, 0, 4, 5, Own(w, 3), Own(w, 10 ** 4300), Indexed(w), Indexed(w), K.Texts(w, "5"), K.Raws(w, b"5"), K.Tuples(w, (1,)), bytearray(b"5"), X(w), X(w), K.kinded(X, w), flt(w, 2.5), flt(w, float("inf")), flt(w, float("nan")), True, None, "5", b"5", tup(w), 10 ** 4300])
op("sockRepr", S.__repr__, gives={"fileno": meth(number), "proto": number}, self_=plain_or, weight=8)
op("makefileM", lambda self, mode="r", buffering=None, encoding=LEFT, errors=LEFT, newline=LEFT: S.makefile(self, mode, buffering, **{n: v for n, v in (("encoding", encoding), ("errors", errors), ("newline", newline)) if v is not LEFT}), left=tuple(MAKE), some=MAKE, self_=me, weight=8)
a_file = lambda w: X(w, {"mode": lambda w: w.rng.choice(["rb", "rb", "b", "r", modes(w)])}) if w.rng.random() < .9 else w.some()
op("checkM", S._check_sendfile_params, a_file, some, lambda w: w.rng.choice([None, 1, 5, 0, -1, True, False, numbers(w), w.some()]), self_=me, weight=4)
tree = ast.parse(inspect.getsource(I))
other = next(b for n in ast.walk(tree) if isinstance(n, ast.If) for b in n.orelse if isinstance(b, ast.FunctionDef) and b.name == "_sendfile_use_sendfile")
share = next(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == "fromshare")
exec(compile(ast.Module([other, share], []), I.__file__, "exec"), I.__dict__, box := {})
op("fromshareM", box["fromshare"], some, weight=.5)
op("noSendfile", box["_sendfile_use_sendfile"], some, left=("offset", "count"), some={"offset": some, "count": some}, self_=me, weight=.5)



# The functions of the module that make sockets
class Net(L.Ctx):
    """A new socket, which can stand in a with statement"""

    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([self, self, self, net(w), None]))


class Fds(X):
    """An array; list() asks it for its length only as a hint, which is not in the model."""
    __len__ = None


Net.__name__ = Fds.__name__ = "AnObject"
flats = lambda w: w.rng.choice([tup(w, "h", 1), tup(w, "h", 1), tup(w, "h", 1), tup(w, "h", True), tup(w, "h", 2), tup(w, "h", 1, 0, 0), X(w)])
net = lambda w: Net(w, {**{n: meth() for n in ("bind", "listen", "setblocking", "accept", "close", "setsockopt", "settimeout")}, "detach": meth(count), "connect": meth(None, [OSE, OSE, TE, BE, error(InterruptedError)]), "bind": meth(None, [OSE, OSE, TE]),
                       "accept": meth(lambda w: w.rng.choice([(net(w), 5)] * 15 + [None, (1,), X(w)])), "getsockname": meth(flats), "getpeername": meth(flats), "getsockopt": meth(numbers)})
nets = lambda w: w.rng.choice([net(w)] * 20 + [None])


def world_of_nets(w):
    now[:] = [w]
    w.read = Deaf()
    entry = lambda w: w.rng.choice([(2, 1, 6, "", tup(w, "h", 1)), (2, 1, 6, "", w.some()), U.lis(w, 1, 2, 3, 4, 5)] * 5 + [(1, 2, 3, 4), "abcde", None, X(w)])
    low = NS(SOL_SOCKET=Const("SOL_SOCKET", 1), SCM_RIGHTS=Const("SCM_RIGHTS", 1), CMSG_LEN=w.fn("_socket.CMSG_LEN"), socketpair=w.fn("_socket.socketpair", lambda w: w.rng.choice([(net(w), net(w))] * 12 + [None, (1,), X(w)]), [OSE]))
    fds = lambda w: Fds(w, {"itemsize": lambda w: w.rng.choice([4, 4, 1, 2, 8]), "frombytes": meth()})
    group = w.fn("ExceptionGroup", lambda w: w.rng.choice([ExceptionGroup("m", [ValueError()]), ExceptionGroup("é", [OSError(), TypeError()])]))
    return Patch((I, "_socket", low), (I, "error", Err), (I, "socket", w.fn("socket", net if w.rng.random() < .8 else nets, [OSE])), (I, "sys", NS(platform="linux")), (I, "os", NS(name="posix")), (I, "has_ipv6", True), (I, "gethostname", w.fn("gethostname", F.text, [OSE])),
                 (I, "gethostbyaddr", w.fn("gethostbyaddr", lambda w: w.rng.choice([(name(w), U.lis(w, *(name(w) for _ in range(w.rng.randrange(4)))), ())] * 12 + [(name(w), None, 1), (name(w), X(w, {"insert": meth()}), 1), None, (1, 2), X(w)]), [OSE, OSE, TE])),
                 (I, "getaddrinfo", w.fn("getaddrinfo", lambda w: w.rng.choice([U.lis(w, *(entry(w) for _ in range(w.rng.randrange(4))))] * 9 + [None, (), X(w)]), [OSE])), (I, "ExceptionGroup", lambda m, l: group(m, U.lis(w, *l))),
                 (I, "has_dualstack_ipv6", w.fn("has_dualstack_ipv6", lambda w: w.rng.choice([True, True, False, X(w)]))), F.importing(w, "array", lambda w: X(w, {"array": meth(fds)})),
                 *((I, n, Const(n, k)) for n, k in (("IPPROTO_IPV6", 41), ("IPV6_V6ONLY", 26), ("SOL_SOCKET", 1), ("SO_REUSEADDR", 2), ("SO_REUSEPORT", 15))))


name = lambda w: w.rng.choice(["a", "a.b", "", "h.", "b", "x.y.z", b"a", K.Texts(w, "a"), K.Texts(w, "a.b"), X(w), None])
OFTEN = (0, 0, .05, .1, .2, .3)


def of_nets(name, f, *fixed, **k):
    F.op(name, f, *fixed, **{"outside": world_of_nets, "bad": OFTEN, **k})


item = lambda w: w.rng.choice([(1, 1, w.rng.choice([b"", b"abcd", b"abcdefg", bytearray(b"abcde"), b"\0" * 16]))] * 9 + [(1, 2, b"abcd"), (0, 1, b"abcd"), (X(w), X(w), b"abcd"), (1.0, True, b"abcdef"), (1, 2), (1, 2, 3, 4), None])
of_nets("recvFds", I.recv_fds, lambda w: X(w, {"recvmsg": meth(lambda w: w.rng.choice([(w.some(), U.lis(w, *(item(w) for _ in range(w.rng.randrange(4)))), w.some(), w.some())] * 9 + [(1, None, 2, 3), (1, 2, 3), None, X(w)]))}), some,
        lambda w: w.rng.choice([0, 1, 5, True, -1, None, X(w), 10 ** 400, flt(w, 1.5), flt(w, 1e308), flt(w, float("inf")), flt(w, float("nan")), "ab", "", b"ab", b"", bytearray(b"xy"), tup(w, 1, "a"), tup(w), U.lis(w, 1, None), U.lis(w), {}]), left=("flags",), some={"flags": some}, weight=4)
kind = lambda w: w.rng.choice([I.SOCK_STREAM, 1, 1.0, True, I.SOCK_DGRAM, 2, None, X(w)])
fam = lambda w: w.rng.choice([I.AF_INET, I.AF_INET6, I.AF_INET, I.AF_INET6, 2, 10, 10.0, I.AF_UNIX, None, "x", X(w)])
zero = lambda w: w.rng.choice([0, 0, 0, 0, False, 0.0, 6, None, X(w)])
PAIR = {"family": fam, "type": lambda w: w.rng.choice([I.SOCK_STREAM, 1, kind(w)]), "proto": zero}


def on(**k):
    """The attributes k of the modules that socket.py sees"""
    for n, v in k.items():
        o = I.sys if n == "platform" else I.os if n == "name" else I
        setattr(o, n, v)


def fallback(wasi, *a, **k):
    on(platform="wasi" if wasi else "linux")
    return I._fallback_socketpair(*a, **k)


yn = lambda w: w.rng.random() < .8
of_nets("fallback", fallback, lambda w: w.rng.random() < .1, left=tuple(PAIR), some=PAIR, weight=8, bad=(0, 0, .02, .05, .1, .1))


def pair(unix, *a, **k):
    if unix:
        return I.socketpair(*a, **k)
    f = types.FunctionType(I.socketpair.__code__, {n: v for n, v in vars(I).items() if n != "AF_UNIX"}, "socketpair", I.socketpair.__defaults__)
    return f(*a, **k)


of_nets("socketpairM", pair, yn, left=tuple(PAIR), some=PAIR, weight=3)
of_nets("fqdnM", I.getfqdn, left=("name",), some={"name": lambda w: w.rng.choice([" a ", "", "0.0.0.0", " :: ", "\u3000x\x1f", b" a\x0b", b"0.0.0.0", bytearray(b" "), b"", X(w, {"strip": meth()}), X(w, {"strip": meth()}), K.Texts(w, "a"), None, 5])}, weight=6)
of_nets("connectM", lambda address, timeout=I._GLOBAL_DEFAULT_TIMEOUT, source_address=None, all_errors=LEFT: I.create_connection(address, timeout, source_address, **({} if all_errors is LEFT else {"all_errors": all_errors})), lambda w: w.rng.choice([("h", 1)] * 9 + [None, "ab", (1, 2, 3), X(w)]),
        left=("timeout", "source_address", "all_errors"), some={"timeout": lambda w: w.rng.choice([I._GLOBAL_DEFAULT_TIMEOUT, None, 0, w.some(), w.some()]), "source_address": lambda w: w.rng.choice([None, tup(w), tup(w, "h", 0), X(w), ""]), "all_errors": lambda w: w.rng.choice([True, True, False, X(w)])}, weight=10, bad=(0, .05, .1, .2, .4, .6))


def has(ipv6, proto, only, port, addr, windows):
    on(has_ipv6=ipv6, name="cygwin" if windows else "posix")
    for n, x in (("IPPROTO_IPV6", proto), ("IPV6_V6ONLY", only), ("SO_REUSEPORT", port), ("SO_REUSEADDR", addr)):
        if x:
            setattr(I._socket, n, 1)




def dual_stack(*h, real=I.has_dualstack_ipv6):
    """The class socket gives an object, whose with statement is asked; None there is another error."""
    has(*h)
    I.socket = now[-1].fn("socket", net, [OSE])
    return real()


of_nets("dualM", dual_stack, *[lambda w: w.rng.random() < .93] * 3, yn, yn, yn, weight=5)
SERVER = {"family": fam, "backlog": lambda w: w.rng.choice([None, 0, 5, X(w)]), "reuse_port": lambda w: w.rng.choice([True, False, X(w), 1, None]), "dualstack_ipv6": lambda w: w.rng.choice([True, False, X(w)])}
of_nets("serverM", lambda h, address, family=LEFT, backlog=LEFT, reuse_port=LEFT, dualstack_ipv6=LEFT: has(*h) or I.create_server(address, **{n: v for n, v in zip(SERVER, (family, backlog, reuse_port, dualstack_ipv6)) if v is not LEFT}),
        lambda w: [yn(w), yn(w), yn(w), yn(w), yn(w), not yn(w)], lambda w: w.rng.choice([tup(w, "h", 1), tup(w, "", 0), X(w), "x", b"x"]), left=tuple(SERVER), some=SERVER, weight=12)


# The two loops that send a file
UNSUPPORTED = type("UnsupportedOperation", (io.UnsupportedOperation,), {})
U.ERR.extend([OSError, ConnectionError, TimeoutError, ExceptionGroup, I._GiveupOnSendfile, OSE, TE])       # raised by a body or handed to it, so no surprise that has to be printed
MAKES = lambda w: w.rng.choice([P.make(I._GiveupOnSendfile, "m"), P.make(OSE, "x"), P.make(TypeError, "é")] * 4 + [None, 5, "x", X(w)])


class Calls(X):
    """A method with a chance of its own to raise"""

    def __init__(self, w, ret, exc, bad):
        super().__init__(w, {}, ret)
        self.__dict__.update(exc=exc, bad=bad)

    def __call__(self, /, *a, **k):
        d = object.__getattribute__(self, "__dict__")
        w, old = d["w"], d["w"].bad
        w.bad = d["bad"]
        try:
            return w.call("()", (self, *a), k, self.ret, d["exc"])
        finally:
            w.bad = old


Calls.__name__ = "AnObject"
calls = lambda ret, exc=None, bad=.03: lambda w: Calls(w, ret, exc, bad)
often = lambda ret, exc: lambda w: Calls(w, ret, exc, w.rng.choice([0, .1, .3, .5]))
BLOCKING = [BE] * 6 + [OSE, TE]
CHUNK = lambda w: w.rng.choice([b"", b"a", b"abc", b"abc", b"abcdefgh", bytearray(b"abcd"), b"\0" * 20] + ([None, "x", X(w), K.kinded(X, w), K.kinded(X, w)] if w.rng.random() < .15 else []))
SENT = lambda w: 10 ** 400 if w.rng.random() < .03 else w.rng.choice([1, 2, 3, 3, 4, 8, 20, True, 0, -1])
files = lambda w: X(w, {"read": calls(CHUNK), "seek": calls(None), "fileno": calls(lambda w: 7, [OSE, AttributeError, UNSUPPORTED], .1)})


class Num(int):
    """An instance of a plain subclass of int, as a member of an IntEnum is: it is known by identity, and counts as its number."""

    def __new__(cls, w, i):
        w.n += 1
        x = int.__new__(cls, i)
        x.n, x.w = w.n, w
        w.kinds[x.n] = x, i
        return x


COUNTS = {"offset": lambda w: w.rng.choice([0, 0, 5, 5, True, None, X(w), flt(w, 1.0), flt(w, 2.5), "x", "x" if w.rng.random() < .5 else odd(w)]), "count": lambda w: w.rng.choice([None, None, 0, 1, 2, 5, 9, 9000, 2 ** 31, True, -3, *[Num(w, w.rng.choice([0, 1, 2, 5, 9, 9000, 2 ** 31, -3]))] * 3])}
waits = calls(lambda w: w.rng.choice([None, None, None, 0, 0.0, 1.5, 5, X(w)]))
sender = lambda w, gives={}: me(w, {"_check_sendfile_params": calls(None), "fileno": calls(lambda w: 9), "gettimeout": waits, "send": often(SENT, BLOCKING)})
of_nets("useSend", S._sendfile_use_send, files, left=("offset", "count"), some=COUNTS, self_=sender, weight=8, bad=(0, 0, .02))


def copying(w):
    selector = lambda w: X(w, {"register": calls(None), "select": calls(lambda w: w.rng.choice([[], (1,), (1,), (1,), (1,), X(w)]))})
    module = X(w, {"EVENT_WRITE": lambda w: 2, "PollSelector": calls(selector), "SelectSelector": calls(selector)})
    stat = lambda w: X(w, {"st_size": lambda w: w.rng.choice([0, 1, 5, 100, 100, 100, 2 ** 31, 2 ** 40])})
    old = world_of_nets(w)
    return Patch(*old.what, (I, "os", NS(fstat=w.fn("os.fstat", stat, [OSE]))), F.importing(w, "selectors", lambda w: module))


zero_copy = lambda self, f, g, file, offset=0, count=None: S._sendfile_zerocopy(self, f, g, file, offset, count)
of_nets("zeroCopy", zero_copy, lambda w: Calls(w, lambda w: w.rng.choice([1, 2, 5, 0, True, 2 ** 30, 2 ** 30, 10 ** 400]), BLOCKING, w.rng.choice([0, .1, .3, .5])), lambda w: X(w, {}, MAKES), files, left=("offset", "count"), some=COUNTS, self_=sender, weight=8, bad=(0, 0, .02), outside=copying)

U.OPS.clear()
U.OPS.update(F.OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "socket.run"
    return c


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
