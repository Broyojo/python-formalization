"""Differential test of Lib/ctypes/__init__.py.

    python3 difftest/textlibs_ctypesinit.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the types of ctypes, _ctypes, the tables of the module, type(), super(), open(), _os and _sys are stand-ins that write down what is asked of them and give or raise something made at random. No library is loaded, and no memory is read or written.
"""

import ctypes as M
import struct
import sys
import warnings

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_copyregmod import Table
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"[]": .5, "super().__repr__": .5, "_dlltype": .2, "._dlltype": .2}
BAD = [TypeError, ValueError, KeyboardInterrupt]
FILE = [OSError, FileNotFoundError, ValueError, KeyboardInterrupt]
U.ERR += [SystemError, IndexError]


class Type(Mod):
    """A type of ctypes, which makes array types"""
    __mul__ = lambda self, n: self.w.call("*", (self, n), {}, self.w.__dict__["array"], [ValueError, TypeError, OverflowError])


class Kind(X):
    """A type that is no name of the module"""
    __mul__ = Type.__mul__


class Opened(X):
    """A file in a with statement, whose end may swallow an exception"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, lambda w: self, [ValueError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, boolish, [OSError])


class Entries(type):
    """The metaclass of what _CFuncPtr stands for: a class statement is a call."""

    def __new__(m, name, bases, body, real=False):
        if real:
            return super().__new__(m, name, bases, body)
        w = Y.NOW[0]
        return w.call("class", (name, w.__dict__["base"], known({k: v for k, v in body.items() if k[:2] != "__"})), {}, X, [TypeError, ValueError, AttributeError])


class Real(metaclass=Entries, real=True):
    pass


class Base:
    """_CFuncPtr"""
    __mro_entries__ = lambda self, bases: (Real,)


class Bits(X):
    """Flags, or a handle, of a kind with its own operators"""
    __ior__ = lambda self, o: self.w.call("|=", (self, o), {}, r_(9, Bits), [TypeError])
    __and__ = lambda self, o: self.w.call("&", (self, o), {}, r_(5, 0, 2 ** 64 - 1), [TypeError])


class Self(X):
    """self, whose class is asked too"""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "__dict__")["gives"].get(n, X), [AttributeError])
        return super().__getattribute__(n)


T.VALUES[Base] = lambda x: {"m": "_CFuncPtr"}
for c in (Type, Kind, Opened, Bits, Self):
    c.__name__ = c.__qualname__ = "AnObject"
small = r_(0, 1, 5, 8, 2 ** 31)


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    w.__dict__["array"] = lambda w: X(w, ret=X)
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    base = w.__dict__["base"] = Base()
    os_ = Mod(w, "_os", {"name": most(r_("posix"), r_("nt", "java")), "RTLD_MEMBER": r_(262144), "RTLD_NOW": r_(2)})
    path = Mod(w, "_os.path", {"join": meth(r_("/a/b", "x"), [TypeError])})
    path.__dict__["held"] = {"dirname": fn("_os.path.dirname", r_("/usr/bin", "", X), [TypeError])}
    os_.__dict__["held"] = {"path": path, "fspath": fn("_os.fspath", r_("libc.so.6", "x.fwork", b"libc.so", "a.a(b.so)"), [TypeError])}
    sys_ = Mod(w, "_sys", {"platform": r_("linux", "linux", "darwin", "aix", "aix", "aix7", "ai", ""), "executable": r_("/usr/bin/python3", None, "")})
    sys_.__dict__["held"] = {"audit": fn("_sys.audit", None, [RuntimeError]), "maxsize": 2 ** 63 - 1}
    types = {n: Type(w, n, {"from_param": X}) for n in ("c_char", "c_wchar", "c_char_p", "c_wchar_p")}
    types["c_void_p"] = Type(w, "c_void_p", {"from_buffer": meth(lambda w: X(w, {"value": r_(None, 5, 2 ** 40, X)}), BAD)})
    R = lambda n: Table(w, n, {"get": meth(X, [TypeError]), "clear": meth(None, BAD)})
    tables = {n: R(n) for n in ("_pointer_type_cache_fallback", "_c_functype_cache", "_win_functype_cache")}
    for t in tables.values():
        t.__dict__.update(item=X, has=(False,))
    size = fn("sizeof", r_(4, 4, 2, 8) if w.op == "CT.text" else lambda w: w.__dict__.setdefault("size", small(w)), [TypeError])
    new = {"type": fn("type", lambda w: X(w, {"__name__": r_("py_object", "C", "é")}), [TypeError]), "sizeof": size, "super": lambda: NS(__repr__=fn("super().__repr__", r_("py_object(5)", X), [ValueError, ValueError, TypeError])),
           "open": fn("open", lambda w: Opened(w, {"read": meth(r_("x/y\n", "", " a ", b"b ", X), FILE)}), FILE), "id": fn("id", r_(5, 2 ** 47, 2 ** 64 + 1), []), "_dlopen": fn("_dlopen", r_(2 ** 40, 0, X), [OSError, TypeError]),
           **{n: fn(n) for n in ("_cast", "_string_at", "_memoryview_at", "_wstring_at")}, "_os": os_, "_sys": sys_, "_CFuncPtr": base, "_Pointer": Mod(w, "_Pointer"), **types, **tables}
    made = new["type"]

    def type_(*a):
        if len(a) == 3:       # the dict of the new class is made for this call
            U.NEW[id(a[2])] = len(w.log), 0, a[2]
        return made(*a)
    new["type"] = type_
    if w.op in ("CT.pointer", "CT.reset"):
        new["POINTER"] = fn("POINTER", lambda w: X(w, ret=X))
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()], (struct, "calcsize", fn("calcsize", lambda w: w.__dict__["size"] if w.rng.random() < .6 else small(w), [struct.error])), (warnings, "_deprecated", fn("warnings._deprecated", None, [DeprecationWarning, RuntimeError]))))


if not hasattr(M, "_win_functype_cache"):
    M._win_functype_cache = {}


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


size = most(r_(None, 5, 0, 1), r_(-1, True, X, "a", lambda w: flt(w, 2.5), 10 ** 30))
odd = r_(None, "a", b"a", (1,), lambda w: flt(w, 2.5), X, lambda w: known([1]), bytearray(b"a"))
add("CT.bytes", M.create_string_buffer, most(r_(b"", b"ab", b"a\0b", 5, 0), r_(True, -1, 10 ** 30, odd)), **opt(size=size), weight=2)
add("CT.text", M.create_unicode_buffer, most(r_("", "ab", "a\U0001f600", "\uffff\U00010000\ud800", 5, 0), r_(True, -1, odd)), **opt(size=size), weight=3)
add("CT.array", M.ARRAY, Kind, most(small, some))
types = lambda w: tuple(some(w) for _ in range(w.rng.randrange(4)))
flags = lambda w: tuple((n, w.rng.choice([True, True, False, None, 1, X(w)])) for n in w.rng.sample(["use_errno", "use_last_error"] + ["x'y", "é", "winmode"] * (w.rng.random() < .2), w.rng.randrange(3)))
add("CT.func", lambda r, a, k: M.CFUNCTYPE(r, *a, **dict(k)), some, types, flags, weight=4)
add("CT.py", lambda r, a: M.PYFUNCTYPE(r, *a), some, types)
kind = lambda w: X(w, {"_type_": r_("P", "l", "O", X)})
add("CT.size", M._check_size, most(kind, r_(None, 5)), **opt(typecode=r_("P", "i", None, X)), weight=2)
add("CT.object", M.py_object.__repr__, X)
named = lambda w: Self(w, {"__class__": lambda w: X(w, {"__name__": r_("c_char_p", "é", X)}), "value": some})
add("CT.addr", M.c_char_p.__repr__, named)
add("CT.waddr", M.c_wchar_p.__repr__, named)
cls = most(lambda w: X(w, {"__pointer_type__": X, "__name__": r_("c_int", "C", "é", X)}), r_(None, None, "abc", "é", "", 5, True))
add("CT.POINTER", M.POINTER, cls, weight=4)
add("CT.pointer", M.pointer, some)
old = X
add("CT.put", M._PointerTypeCache.__setitem__, old, cls, most(X, some))
add("CT.take", M._PointerTypeCache.__getitem__, old, cls)
add("CT.get", M._PointerTypeCache.get, old, cls, **opt(default=some))
add("CT.has", M._PointerTypeCache.__contains__, old, cls)
add("CT.reset", M._reset_cache)
name = most(r_("libc.so.6", "x.fwork", "a.a(b.so)", None, ""), r_(b"libc.so", 5, lambda w: X(w, {"endswith": meth(boolish, BAD)}), (), ".a(", ")", "x.a"))
mode = most(r_(0, 256, 2), r_(None, "a", True, Bits))
lib = lambda w: Self(w, {"_func_flags_": most(r_(1, 5), r_(None, True, Bits, "a")), "_func_restype_": X, "_load_library": meth(r_(2 ** 40, 0, None, X), [OSError, TypeError]), "_handle": most(r_(2 ** 40, 0, -1, 2 ** 64 + 5, True), r_(None, "a", Bits)), "_name": r_("libc.so.6", None, "é", b"a", X),
                       "__class__": lambda w: X(w, {"__name__": r_("CDLL", "é", X)}), "__getitem__": meth(X, [AttributeError]), "_FuncPtr": meth(X, [AttributeError, ValueError]), "_dlltype": meth(X, [OSError, FileNotFoundError, ValueError]), "libc": X, "a b": X})
# the keywords that are left out keep their defaults
add("CT.lib", M.CDLL.__init__, lib, name, **opt(mode=mode, handle=r_(None, 5, 0, X), use_errno=boolish, use_last_error=boolish, winmode=r_(None, 5)), weight=3)
add("CT.load", M.CDLL._load_library, lib, name, mode, r_(None, None, 5, 0, X), r_(None, 5), weight=5)
add("CT.repr", M.CDLL.__repr__, lib, weight=2)
title = r_("libc", "qsort", "é", "a b", "_x", "__x", "__x__", "__", "___", "x__", "")
add("CT.look", M.CDLL.__getattr__, lib, title)
add("CT.item", M.CDLL.__getitem__, lib, most(r_("qsort", 5, 0), r_(True, None, b"a", X, lambda w: flt(w, 1.0))))
add("CT.loader", M.LibraryLoader.__init__, lib, some)
add("CT.find", M.LibraryLoader.__getattr__, lib, title, weight=2)
add("CT.entry", M.LibraryLoader.__getitem__, lib, most(r_("libc", "a b"), r_(None, 5, True, b"libc", "", ("a",), (), bytearray(b"a"), lambda w: flt(w, 1.5), lambda w: known(["a"]), lambda w: known({}), X)), weight=2)
add("CT.open", M.LibraryLoader.LoadLibrary, lib, name)
add("CT.cast", M.cast, some, some)
add("CT.string", M.string_at, some, **opt(size=size))
add("CT.view", M.memoryview_at, some, size, **opt(readonly=some))
add("CT.wstring", M.wstring_at, some, **opt(size=size))
add("CT.module", M.__getattr__, most(r_("__version__", "__version__", "x", "é'", "_win"), some))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()


def gen_case(rng):
    """create_unicode_buffer() and create_string_buffer() raise TypeError(init), and the text of it is str(init). This test asks for the text, not the source; when the str() of the stand-in raises, there is no text to compare, and another case is made."""
    while True:
        try:
            return T.gen_case(rng)
        except UnicodeDecodeError:
            pass


if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
