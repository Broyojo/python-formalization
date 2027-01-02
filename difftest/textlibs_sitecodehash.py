"""Differential test of Lib/_sitebuiltins.py, Lib/codeop.py, Lib/http/__init__.py and Lib/hashlib.py.

    python3 difftest/textlibs_sitecodehash.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, files, open(), os.path.join(), sys, import statements, compile(), warnings, the modules with hash functions and the functions of these files that others call are stand-ins that write down what is asked of them and give or raise something made at random. No code is compiled, and no file is opened.

hashlib.py deletes some of its functions at its end. The text of the file up to the line before the constructors are made is run once more, as a module of its own, and those functions are taken from there.
"""

import _sitebuiltins as B
import builtins
import codeop as K
import hashlib
import http as H
import sys
import types

import common
import textlibs_lzbfiles as L
from textlibs_copyregmod import Table
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
D = types.ModuleType("hashlib_again")
with open(hashlib.__file__, encoding="utf-8") as f:
    exec(compile(f.read().split("\nfor __func_name in")[0], hashlib.__file__, "exec"), D.__dict__)
FILES = {m.__file__ for m in (B, K, H, D) if hasattr(m, "__file__")} | {hashlib.__file__}
C.World.aims = {"open": .5, "import": .25, "with end": .05, "compiler": .5, ".getbuffer": .7, ".readinto": .15, ".readable": .1, "_hashlib.new": .5, "usedforsecurity": .4}
BAD = [TypeError, ValueError, KeyboardInterrupt]
OSE = [OSError, FileNotFoundError, ValueError, KeyboardInterrupt]
SYN = [SyntaxError, SyntaxError, builtins._IncompleteInputError, builtins._IncompleteInputError, ValueError, OverflowError, KeyboardInterrupt]
U.ERR += [SyntaxError, OverflowError]


class Opened(X):
    """A with statement, whose end may swallow an exception"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, self.__dict__["inner"], [ValueError, OSError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, r_(None, None, False, True, X), [OSError, ValueError])


class Bits(X):
    """Flags of a kind with its own operators"""
    __ior__ = lambda self, o: self.w.call("|=", (self, o), {}, r_(9, Bits, 1024), [TypeError])
    __ror__ = lambda self, o: self.w.call("|=", (o, self), {}, r_(9, Bits, 1024), [TypeError])
    __iand__ = lambda self, o: self.w.call("&=", (self, o), {}, r_(9, Bits, 1024), [TypeError])
    __and__ = lambda self, o: self.w.call("&", (self, o), {}, r_(5, 0, 1024), [TypeError])


class Self(X):
    """self, whose class is asked too"""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename in FILES:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "__dict__")["gives"].get(n, X), [AttributeError])
        return super().__getattribute__(n)


class View(X):
    """A memoryview"""
    def __getitem__(self, i):
        assert type(i) is slice and i.start is None and i.step is None
        return self.w.call("view[:size]", (self, i.stop), {}, X, [TypeError])


for c in (Opened, Bits, Self, View):
    c.__name__ = c.__qualname__ = "AnObject"


def importing(w, held, real=builtins.__import__):
    """An import statement of these files is a call; from a import b asks for b at once."""
    def get(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") not in (B.__name__, D.__name__):
            return real(n, g, l, names, level)
        gone = [ModuleNotFoundError, ModuleNotFoundError, ImportError]
        if names:
            return NS(**{k: w.call("import", (n, k), {}, lambda w: X(w, ret=lambda w: X(w, ret=None)), gone) for k in names})
        m = w.call("import", (n,), {}, None if n in held else X, [ImportError, ImportError, ModuleNotFoundError, ValueError])
        return held.get(n, m)
    return get


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    w.aims = {**C.World.aims, "": .55} if w.op == "CO.maybe" else C.World.aims
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    held = {"os": NS(path=NS(join=fn("os.path.join", r_("/a/b", "x")))), "pydoc": NS(help=fn("pydoc.help"))}
    def opened(w):
        o = Opened(w)
        o.__dict__["inner"] = lambda w: X(w, {"read": meth(r_("x\ny\n", "a", "", "\n\n", None, b"ab"), OSE)})
        return o
    def silent(w):
        o = Opened(w)
        o.__dict__["inner"] = None
        return o
    new = [(B, "open", fn("open", opened, OSE)), (B, "sys", Mod(w, "sys", {"stdin": lambda w: None if w.rng.random() < .1 else X(w, {"close": meth(None, [OSError, ValueError, KeyboardInterrupt])})})), (B, "print", fn("print", None, [OSError])),
           (B, "SystemExit", fn("SystemExit", lambda w: SystemExit(w.rng.choice(["", "x", "é"])), [MemoryError])),
           (K, "compile", fn("compile", lambda w: X(w, {"co_flags": r_(0, 67, 16777216, 1048576 + 64, 131072 + 16, Bits)}), SYN)), (K, "warnings", NS(catch_warnings=fn("warnings.catch_warnings", silent), simplefilter=fn("warnings.simplefilter", None))),
           (H, "int", NS(__new__=fn("int.__new__", X))), (H, "str", NS(__new__=fn("str.__new__", X)))]
    if w.op in ("CO.command", "CO.ask"):
        L.N_NAMES[id(K._compile)] = "_compile", K._compile
        new += [(K, "_maybe_compile", fn("_maybe_compile", r_(None, X), SYN))]
    if w.op == "CO.make":
        new += [(K, "Compile", fn("Compile", X))]
    lib = Mod(w, "_hashlib", {"openssl_" + n: meth(X, [ValueError, ValueError, TypeError]) for n in NAMES})
    lib.__dict__["held"] = {"new": fn("_hashlib.new", X, [ValueError, ValueError, TypeError])}
    cache = Table(w, "__builtin_constructor_cache", {"get": meth(r_(None, X), [])})
    new += [(D, "__builtin_constructor_cache", cache), (D, "_hashlib", lib), (D, "type", lambda v: w.call("type", (v,), {}, lambda w: X(w, {"__name__": r_("C", "é")}), []) if isinstance(v, X) else type(v)), (D, "new", fn("new", hasher, [ValueError, TypeError])), (D, "bytearray", fn("bytearray", X, [TypeError, MemoryError])), (D, "memoryview", fn("memoryview", View, [TypeError]))]
    if w.op != "HL.builtin":
        new += [(D, "__get_builtin_constructor", fn("__get_builtin_constructor", lambda w: X(w, ret=X), [ValueError, TypeError]))]
    return V.Both(P.out(w), Patch(*new, (builtins, "__import__", importing(w, held))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def words(*names):
    return lambda w: tuple((n, some(w)) for n in w.rng.sample(names, w.rng.randrange(len(names) + 1)))


thing = lambda w: X(w)
# ---- _sitebuiltins
text = most(r_("quit", "exit", "Ctrl-D (i.e. EOF)", "é", ""), some)
several = lambda w: w.rng.choice([(), ("a",), ("a", "b"), ("LICENSE.txt", "LICENSE"), known(["/x", "/y"]), known([]), "ab", "", (5, None)] * 3 + [None, 5])
lines = lambda w: known([w.rng.choice(["a", "", "é", "x y"]) for _ in range(w.rng.choice([1, 2, 3, 5]))]) if w.rng.random() < .93 else w.rng.choice([("a", "b"), "ab", known(["a", None])])
SELF = {"name": text, "eof": text, "_Printer__lines": r_(lines), "_Printer__filenames": lambda w: known([w.rng.choice(["/a", "/b", "é"]) for _ in range(w.rng.randrange(4))]), "_Printer__data": most(r_("one\ntwo", "x", "", "\n"), r_(None, 5, b"a", X)), "_Printer__name": text, "MAXLINES": r_(23, 2, 1, 0), "_Printer__setup": meth(None, OSE)}
printer = lambda w: X(w, SELF)
empty = lambda w: X(w, {**SELF, "_Printer__lines": r_(lambda w: known([]), lambda w: known([]), lambda w: known([]), None, lines)})
add("SB.make", B.Quitter.__init__, thing, text, text)
add("SB.repr", B.Quitter.__repr__, printer)
add("SB.exit", B.Quitter.__call__, thing, **opt(code=r_(None, 0, 1, "x", X)))
add("SB.printer", B._Printer.__init__, thing, text, text, **opt(files=several, dirs=several), weight=2)
add("SB.setup", B._Printer._Printer__setup, empty, weight=4)
add("SB.show", B._Printer.__repr__, printer, weight=2)
add("SB.call", B._Printer.__call__, printer, weight=3)
add("SB.helper", B._Helper.__repr__, thing, weight=.2)
add("SB.help", lambda a, k: B._Helper.__call__(None, *a, **dict(k)), lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), words("request", "x"))
# ---- codeop
source = most(r_("x = 1", "if 1:", "if 1:\n  x\n", "", "\n", "# a", "  # a\n\t\n#b", "\x0c", "a\n#b", "\u3000#", "é", "x\r#"), r_(None, 5, b"x", bytearray(b"#"), "   "))
name = r_("<input>", "f.py", X)
symbol = r_("single", "single", "exec", "eval", None)
number = r_(0, 0, 16384, 1024, 16896, 131072, 2 ** 31, Bits, True)
compiler = meth(X, SYN)
add("CO.maybe", K._maybe_compile, lambda w: w.__dict__.setdefault("comp", compiler(w)), source, name, symbol, number, weight=5, bad=(0, .3, .6, .9))
add("CO.plain", lambda s, f, m, incomplete_input=C, flags=C: K._compile(s, f, m, **{n: v for n, v in (("incomplete_input", incomplete_input), ("flags", flags)) if v is not C}), source, name, symbol, **opt(incomplete_input=boolish, flags=number))
add("CO.command", K.compile_command, source, **opt(filename=name, symbol=symbol, flags=number))
add("CO.init", K.Compile.__init__, thing, weight=.2)
keys = lambda w: w.rng.choice([(), (), (("incomplete_input", False),), (("incomplete_input", False),), (("incomplete_input", w.rng.choice([True, None, 0])),), (("x", False),), (("x", 1), ("incomplete_input", False))])
me = lambda w: X(w, {"flags": r_(16896, 16896, 16896 + 16777216, 1024, 0, Bits), "compiler": lambda w: X(w, {"flags": number})})
add("CO.call", lambda o, s, f, m, k, *a, **g: K.Compile.__call__(o, s, f, m, *a, **g, **dict(k)), me, source, name, symbol, keys, **opt(flags=number), weight=3)
add("CO.make", K.CommandCompiler.__init__, thing, weight=.3)
add("CO.ask", K.CommandCompiler.__call__, me, source, **opt(filename=name, symbol=symbol))
# ---- http
add("HS.status", H.HTTPStatus._new_member_, thing, some, some, **opt(description=some))
code = r_(0, 99, 100, 101, 199, 200, 204, 299, 300, 308, 399, 400, 404, 499, 500, 511, 599, 600, -100, 2 ** 64)
for i, n in enumerate(("is_informational", "is_success", "is_redirection", "is_client_error", "is_server_error")):
    add("HS.%d" % (i + 1), H.HTTPStatus.__dict__[n].fget, code, weight=.4)
add("HS.method", H.HTTPMethod._new_member_, thing, some, some, weight=.5)
add("HS.repr", H.HTTPMethod.__repr__, lambda w: Self(w, {"__class__": lambda w: X(w, {"__name__": r_("HTTPMethod", "é", X)}), "_name_": r_("GET", X, None)}))
# ---- hashlib
NAMES = ("md5", "sha1", "sha224", "sha256", "sha384", "sha512", "blake2b", "blake2s", "sha3_224", "sha3_256", "sha3_384", "sha3_512", "shake_128", "shake_256", "MD5", "SHA1", "SHA224", "SHA256", "SHA384", "SHA512", "ripemd160", "", "é", "BLAKE2b")
title = most(r_(*NAMES), r_(None, 5, b"md5", lambda w: known(["md5"]), lambda w: known({}), ("md5",), bytearray(b"md5"), X, True))
hasher = lambda w: X(w, {"update": meth(None, [TypeError, ValueError])})
several = lambda w: tuple(some(w) for _ in range(w.rng.randrange(3)))
add("HL.builtin", D.__dict__["__get_builtin_constructor"], title, weight=4)
add("HL.open", D.__dict__["__get_openssl_constructor"], r_(*NAMES), weight=2)
add("HL.py", lambda n, a, k: D.__dict__["__py_new"](n, *a, **dict(k)), title, several, words("usedforsecurity", "digest_size"))
add("HL.new", lambda n, a, k: D.__dict__["__hash_new"](n, *a, **dict(k)), title, several, words("usedforsecurity", "digest_size"), weight=3)
reading = lambda w: X(w, {"getbuffer": meth(X, [ValueError]), "readinto": meth(r_(5, 5, 3, 0, 0, None if w.rng.random() < .2 else 1, True, lambda w: flt(w, 0.0)), [OSError, ValueError]), "readable": meth(r_(True, True, True, False, X), [ValueError])})
add("HL.file", lambda f, d, _bufsize=C: D.file_digest(f, d, **({} if _bufsize is C else {"_bufsize": _bufsize})), reading, lambda w: w.rng.choice(["md5", "sha256", "x"]) if w.rng.random() < .5 else X(w, ret=hasher), **opt(_bufsize=r_(1, 16, 0, X)), weight=6)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
