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


NAMED = {c: type(c.__name__, (Shown, c), {"__module__": "builtins"}) for c in (tuple, list, dict)}
shown = lambda w, x: U.with_w(NAMED[type(x)](x), w)
tup = lambda w, *l: shown(w, l)
word = lambda w: w.rng.choice(["m", "é", "", "a.b", None, 5, X(w)])
numbers = lambda w: w.rng.choice([I.AF_INET, I.AF_INET6, I.SOCK_STREAM, 2, 1, 10, -1, 0, 3, True, flt(w, 2.0), flt(w, 1.0), flt(w, -1.0), flt(w, 2.5), flt(w, float("inf")), flt(w, float("nan")), None, "x", b"x", tup(w), X(w), X(w)])


def val(x):
    if id(x) in CONST:
        return {"m": CONST[id(x)]}
    if id(x) in CLASSES:
        return {"m": CLASSES[id(x)]}
    if type(x) is NAMED[tuple]:
        return [val(v) for v in x]
    if type(x) is Const:
        return {"m": x.name}
    if type(x) in ERRORS.values():
        return [[k.__name__ for k in type(x).__mro__], str(x)]
    return before(x)


ERRORS = {}


def error(c):
    """c with an errno that is asked"""
    if c not in ERRORS and issubclass(c, OSError):
        ERRORS[c] = type(c.__name__, (c,), {"errno": property(lambda self: now[-1].call("errno", (self,), {}, lambda w: w.rng.choice([11, 11, 11.0, 35, None, 0, True, "x"])))})
    return ERRORS.get(c, c)


OSE, TE, BE = error(OSError), error(TimeoutError), error(BlockingIOError)
P.EXC[:] = [error(c) for c in P.EXC]
U.val = U.P.val = F.B.val = M.val = val


class World(U.World):
    def born(self, x):
        """A list that the body made, by the number of the calls before it"""
        if type(x) is list and id(x) not in U.NEW and id(x) not in self.mine:
            U.NEW[id(x)] = 0 if self.log and self.log[0][0] == "_socket.getaddrinfo" else len(self.log), 0, x
        return x


U.World = World


def real(f):
    """f, with super() for the objects of the test"""
    if "__class__" not in f.__code__.co_freevars:
        return f
    cells = tuple(types.CellType(Sock) if n == "__class__" else c for n, c in zip(f.__code__.co_freevars, f.__closure__))
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, f.__defaults__, cells)


count = lambda w: w.rng.choice([0, 0, 1, 2, -1, True, flt(w, 1.0), flt(w, 0.0), flt(w, float("inf")), flt(w, float("-inf")), flt(w, float("nan")), None, "x", X(w)])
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
op("pickleM", S.__getstate__, self_=me)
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
MAKE = {"mode": modes, "buffering": lambda w: w.rng.choice([None, 0, 1, -1, False, 4096, numbers(w)]), "encoding": some, "errors": some, "newline": some}
op("sockRepr", S.__repr__, self_=me, weight=5)
op("makefileM", lambda self, mode="r", buffering=None, encoding=LEFT, errors=LEFT, newline=LEFT: S.makefile(self, mode, buffering, **{n: v for n, v in (("encoding", encoding), ("errors", errors), ("newline", newline)) if v is not LEFT}), left=tuple(MAKE), some=MAKE, self_=me, weight=8)
a_file = lambda w: X(w, {"mode": lambda w: w.rng.choice(["rb", "rb", "b", "r", modes(w)])}) if w.rng.random() < .9 else w.some()
op("checkM", S._check_sendfile_params, a_file, some, lambda w: w.rng.choice([None, 1, 5, 0, -1, True, False, numbers(w), w.some()]), self_=me, weight=4)
tree = ast.parse(inspect.getsource(I))
other = next(b for n in ast.walk(tree) if isinstance(n, ast.If) for b in n.orelse if isinstance(b, ast.FunctionDef) and b.name == "_sendfile_use_sendfile")
share = next(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == "fromshare")
exec(compile(ast.Module([other, share], []), I.__file__, "exec"), I.__dict__, box := {})
op("fromshareM", box["fromshare"], some, weight=.5)
op("noSendfile", box["_sendfile_use_sendfile"], some, left=("offset", "count"), some={"offset": some, "count": some}, self_=me, weight=.5)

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
