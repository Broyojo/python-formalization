"""Differential test of Lib/compileall.py.

    python3 difftest/textlibs_compileall.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_dbm.py. Directories, files, paths, print(), py_compile, the pool of processes, argparse and its answer are stand-ins that write down what is asked of them. Nothing is compiled, no file is read or made and no process is started.
"""

import builtins
import compileall as M
import py_compile
import sys
import types

import common
import textlibs_dbm as Z
from textlibs_dbm import C, F, File, N, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, maybe, meth, no, nothing, opt, r_, some, yes
from textlibs_mpprocess import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"os.listdir": .25, "_check_system_limits": .3, "py_compile.compile": .25, "io.open": .2, "os.stat": .15, "compile_path": .1, "compile_file": .05, "compile_dir": .05, "next": .05, "yield": .05}
FILE = [OSError, FileNotFoundError, PermissionError, ValueError, KeyboardInterrupt]


class Call(N.Named):
    """A function that is an argument too"""

    def __init__(self, w, n, f):
        super().__init__(w, n)
        self.__dict__["f"] = f
    __call__ = lambda self, *a, **k: object.__getattribute__(self, "__dict__")["f"](*a, **k)


class Inner(X):
    """The generator of a directory below; whoever runs the outer one gets all of it"""

    def __iter__(self):
        self.w.call("yield from", (self,), {}, None, [OSError, KeyboardInterrupt, StopIteration])
        return iter(())


class Modes:
    """py_compile.PycInvalidationMode"""
    __iter__ = lambda self: iter(py_compile.PycInvalidationMode)
    __getitem__ = lambda self, k: C.LAST[0].call("[]", (self, k), {}, X, [KeyError])


T.VALUES[Modes] = lambda x: {"m": "py_compile.PycInvalidationMode"}
T.VALUES.setdefault(type, lambda x: {"m": x.__name__})


class Bad(py_compile.PyCompileError):
    """A PyCompileError whose msg is asked for"""
    __init__ = Exception.__init__
    __str__ = Exception.__str__
    msg = property(lambda self: C.LAST[0].call("getattr", (self, "msg"), {}, lambda w: X(w, {"encode": meth(lambda w: X(w, {"decode": meth(r_("m", X), [LookupError])}), [LookupError])}), [AttributeError]))


class Want(C.Num):
    """A number of workers that is no int"""
    __ne__ = C.Word.__ne__
    __eq__ = C.Word.__eq__
    __hash__ = object.__hash__


class Dests(C.Each):
    """args.compile_dest"""


for c in (Inner, Want, Dests):
    c.__name__ = c.__qualname__ = "AnObject"
Bad.__name__ = Bad.__qualname__ = "PyCompileError"
Want.__module__ = "builtins"
place = lambda w: X(w, {"resolve": meth(lambda w: X(w, {"parents": lambda w: C.Dict(w)}), [OSError, RuntimeError])})
name = r_("a.py", "a.py", "b.py", "sub", "__pycache__", ".", "..", "é.py", "", "a.pyc", b"a.py")
full = r_("/d/a.py", "/d/a.py", "/d/a.py", "/d/e/b.py", "a.py", "/d/a.txt", "/d/", "", "/a.py", "//d//a.py", "/é.py", b"/d/a.py")
base = r_("a.py", "a.py", "a.py", "a.py", "a.py", "b.txt", "py", ".py", "", "é.py", "a.PY", "a.pyc", b"a.py")
quiet = r_(0, 0, 0, 1, 1, 2, 2, 3, False, True, None, C.Num, lambda w: flt(w, 1.5), "a")
WORKERS = r_(1, 1, 1, 0, 2, 4, 4, -1, True, None, Want, "a", lambda w: flt(w, 1.0), lambda w: flt(w, 2.5))


def levels(w):
    """What sorted(set(...)) gives: a list of members that are different"""
    l = w.rng.choice([[-1], [-1], [0, 1, 2], [0, 1, 2], [-1, 2], [0, 2], [1, 2], [], [False, True], [-1, flt(w, 1.5)], [C.Num(w), 1], [None], ["a"], [0, None], [flt(w, 0.5), 2]])
    return known(l)


def importing(w, real=builtins.__import__):
    """An import statement in compileall.py is a call; from a import b asks for b at once."""
    def get(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        if names:
            return types.SimpleNamespace(**{k: w.call("import", (n, k), {}, known_by(k), [ImportError]) for k in names})
        return w.call("import", (n,), {}, MODULES[n], [ImportError])
    return get


limits = meth(None, [NotImplementedError, NotImplementedError, OSError])
pool = meth(lambda w: P.within(w, lambda w: X(w, {"map": meth(X, [OSError, RuntimeError])}) if w.rng.random() < .97 else None) if w.rng.random() < .97 else None, [OSError, ValueError])
known_by = lambda k: pool if k == "ProcessPoolExecutor" else limits
parser = lambda w: X(w, {"add_argument": meth(X, []), "parse_args": meth(lambda w: X(w, ARGS), [KeyboardInterrupt, OSError]), "error": meth(None, [ValueError, ValueError, KeyboardInterrupt])})
MODULES = {"multiprocessing": lambda w: X(w, {"get_start_method": meth(r_("fork", "forkserver", "spawn", None, C.Word), [ValueError]), "get_context": meth(X, [ValueError])}), "re": lambda w: X(w, {"compile": meth(X, [ValueError, TypeError])}), "argparse": lambda w: X(w, {"ArgumentParser": meth(parser, [])})}


def dests(w):
    d = Dests(w, lambda w: w.rng.choice(["a.py", "d", X(w), "é"]))
    d.__dict__["gives"] = {"append": meth(None, [RuntimeError])}
    return d


line = r_("a.py\n", " é \n", "\x1c\n", "", "\n", "d e\r\n", lambda w: X(w, {"strip": meth(r_("a", X), [RuntimeError])}))


def listed(w):
    """The file with the names"""
    f = Listed(w)
    return f if w.rng.random() < .97 else None


class Listed(File):
    def __iter__(self):
        def it(w):
            i = C.It(w)
            i.__dict__["members"] = [line] * w.rng.randrange(4)
            return i
        return self.w.call("iter", (self,), {}, it, [OSError, ValueError])


Listed.__name__ = Listed.__qualname__ = "AnObject"
none = lambda *l: r_(None, None, None, *l)
ARGS = {"compile_dest": dests, "rx": none("a", "", X), "limit_sl_dest": none("", "/d", C.Word), "recursion": none(0, 5), "maxlevels": r_(None, 0), "opt_levels": none(lambda w: known([0]), lambda w: known([1]), lambda w: known([0, 1]), lambda w: known([])), "hardlink_dupes": r_(False, False, True, X),
        "ddir": none("/x", ""), "stripdir": r_(*[None] * 5, "/s", ""), "prependdir": r_(*[None] * 5, "/p"), "flist": none("-", "/l", "", C.Word), "quiet": quiet, "invalidation_mode": none("", "timestamp", "checked-hash", "unchecked-hash", "-é-x_-ß", lambda w: X(w, {"replace": meth(lambda w: X(w, {"upper": meth(r_("TIMESTAMP", "CHECKED_HASH"), [])}), [])})),
        "force": boolish, "legacy": boolish, "workers": r_(1, 2, None)}

levels_before = ARGS["opt_levels"]
ARGS["opt_levels"] = lambda w: known([-1]) if any(n == "setattr" and a[1] == "opt_levels" for n, a, _ in w.log) and w.rng.random() < .95 else levels_before(w)
ARGS = {n: f if n == "compile_dest" else Z.steady(n, f) for n, f in ARGS.items()}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=FILE: w.fn(n, give, list(exc))
    call = lambda n, give=some, exc=FILE: Call(w, n, fn(n, give, exc))
    fspath = N.Named(w, "os.PathLike")
    sys_ = Mod(w, "sys", {"path": lambda w: known([w.rng.choice(["", ".", "/a", "/b", "/é", None, X(w), C.Word(w)]) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .8 else C.Each(w, r_("", "/a", ".")), "stdout": lambda w: X(w, {"encoding": r_("utf-8", None, "", X)}), "stdin": listed})
    tag = Mod(w, "sys.implementation", {"cache_tag": r_(*["cpython-315"] * 9, None, "", X)})
    tag.__dict__["held"] = {}
    sys_.__dict__["held"] = dict(implementation=tag, getrecursionlimit=fn("sys.getrecursionlimit", r_(1000), [MemoryError]), getdefaultencoding=fn("sys.getdefaultencoding", r_("utf-8"), [MemoryError]))
    util = Mod(w, "importlib.util", {"MAGIC_NUMBER": r_(b"\xd0\x0e\r\n")})
    util.__dict__["held"] = dict(cache_from_source=fn("importlib.util.cache_from_source", r_("/d/__pycache__/a.pyc", "/é.pyc", X), [NotImplementedError, TypeError, ValueError]))
    INT = fn("int", r_(0, 1, 1700000000, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 5, -1, -2 ** 40), [ValueError, OverflowError, TypeError])
    path = NS(join=fn("os.path.join", full, [TypeError]), isdir=fn("os.path.isdir", r_(True, False, False, X), [ValueError]), islink=fn("os.path.islink", r_(True, True, False, X), [ValueError]), isfile=fn("os.path.isfile", r_(True, True, True, True, True, False, X) if w.op == "cmaFile" else r_(True, False, X), [ValueError]), basename=fn("os.path.basename", base, [TypeError]), sep="/")

    def listing(w):
        d = C.Each(w, name)
        d.__dict__["gives"] = {"sort": meth(None, [TypeError])}
        return d

    def isa(o, c):
        if c is fspath or c is INT:
            return w.call("isinstance", (o, fspath if c is fspath else N.Named(w, "int")), {}, r_(True, True, False, X), [TypeError]) if isinstance(o, X) else c is INT and isinstance(o, int)
        return isinstance(o, c)
    os_ = NS(PathLike=fspath, curdir=".", pardir="..", path=path, fspath=fn("os.fspath", full, [TypeError]), listdir=fn("os.listdir", listing), stat=fn("os.stat", lambda w: X(w, {"st_mtime": r_(lambda w: flt(w, 1.5), 5, X)})), unlink=fn("os.unlink", None), link=fn("os.link", None))
    new = dict(os=os_, sys=sys_, importlib=NS(util=util), isinstance=isa, print=fn("print", None, [OSError, ValueError, KeyboardInterrupt]), struct=NS(pack=fn("struct.pack", r_(b"ab", b"ab", b"ab", b"cd", C.Word), [OverflowError])), filecmp=NS(cmp=fn("filecmp.cmp", r_(True, True, False, X))),
               py_compile=NS(compile=fn("py_compile.compile", r_("/a.pyc", "/a.pyc", None, 0, False, C.Word), [Bad, Bad, SyntaxError, UnicodeDecodeError, OSError, FileExistsError, ValueError, KeyboardInterrupt]), PyCompileError=py_compile.PyCompileError, PycInvalidationMode=Modes()),
               Path=fn("Path", place, [TypeError]), partial=fn("partial", X, []), min=fn("min", r_(True, True, False, X), [TypeError, OSError, KeyboardInterrupt]), set=fn("set", X, [TypeError]), sorted=sorted if w.op == "cmaMain" else fn("sorted", levels, [TypeError]))
    if w.op != "cmaMain":
        new["int"] = INT
    new["open"] = fn("io.open", (lambda w: listed(w)) if w.op == "cmaMain" else lambda w: File(w, {"read": meth(r_(b"ab", b"ab", b"ab", b"cd", b"", C.Word), FILE)}) if w.rng.random() < .98 else None)
    answer = r_(True, True, True, False, None, X)
    new["_walk_dir"] = call("_walk_dir", Inner if w.op == "cmaWalk" else lambda w: C.Each(w, full), [RuntimeError])
    for n in ("compile_file", "compile_dir", "compile_path"):
        new[n] = call(n, answer, [KeyboardInterrupt, OSError, ValueError])
    return V.Both(P.out(w), Patch(*[(M, n, f) for n, f in new.items()], (builtins, "__import__", importing(w))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **P.free, **k})


def through(d, m, *a, walk=M._walk_dir, **k):
    """All of the generator; what a yield raises is thrown into it, and nothing happens before the first member is asked for"""
    w, g = C.LAST[0], walk(d, m, *a, **k)
    assert isinstance(g, types.GeneratorType) and not w.log
    step = lambda: next(g)
    while True:
        try:
            v = step()
        except StopIteration:
            return None
        try:
            w.call("yield", (v,), {}, None, [OSError, KeyboardInterrupt, StopIteration, GeneratorExit])
            step = lambda: next(g)
        except BaseException as e:
            step = lambda e=e: g.throw(e)


flags = dict(force=r_(False, False, True, None, X), rx=r_(None, None, None, lambda w: X(w, {"search": meth(r_(None, None, X), [TypeError])})), quiet=quiet, legacy=r_(False, False, True, None, X))
strip = r_(*[None] * 4, "/d", "/d", "", "/", "/x", "/d/e", X)
rest = dict(stripdir=strip, prependdir=r_(None, None, None, "/p", X), limit_sl_dest=r_(None, None, "/d", X), hardlink_dupes=r_(False, False, True, True, X))
optimize = r_(-1, -1, 0, 2, True, X, lambda w: known([0, 1]), None, (0, 1, 2))
ddir = r_(*[None] * 7, "/z", "")
add("cmaWalk", through, r_("/d", "/é", b"/d", X, X), r_(0, 1, 2, 10, 10, -1, True, None, C.Num), **opt(quiet=quiet), weight=4)
add("cmaDirs", Z.placed(M.compile_dir), r_("/d", X), **opt(maxlevels=r_(None, None, 0, 5, X), ddir=ddir, **flags, optimize=optimize, workers=WORKERS, invalidation_mode=r_(None, X), **rest), weight=5)
add("cmaFile", Z.placed(M.compile_file), r_("/d/a.py", X), **opt(ddir=ddir, **flags, optimize=optimize, invalidation_mode=r_(None, X), **rest), weight=14)
add("cmaPaths", M.compile_path, **opt(skip_curdir=r_(1, 1, 0, X), maxlevels=r_(0, 5, None), force=boolish, quiet=quiet, legacy=boolish, optimize=optimize, invalidation_mode=r_(None, X)), weight=3)
add("cmaMain", M.main, weight=5)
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
