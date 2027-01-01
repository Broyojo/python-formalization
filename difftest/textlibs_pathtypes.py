"""Differential test of Lib/pathlib/types.py.

    python3 difftest/textlibs_pathtypes.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_dbm.py. The paths, their parsers, the files, the infos and the functions of pathlib._os are stand-ins that write down what is asked of them. A parser splits a text at its last slash, as posixpath does, or gives something else now and then. No file is opened.
"""

import pathlib.types as M
import posixpath
import sys
import types

import common
import textlibs_dbm as Z
from textlibs_dbm import C, F, File, N, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, maybe, meth, no, nothing, opt, r_, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"vfsopen": .2, "with_segments": .3, "iterdir": .2, "next": .06, "yield": .1, "read": .2, "write": .2, "is_dir": .1, "copyfileobj": .2, "ensure_distinct_paths": .2, "ensure_different_files": .1, "mkdir": .1, "symlink_to": .1, "on_error": .2}
FILE = [OSError, FileNotFoundError, PermissionError, ValueError, KeyboardInterrupt]
J, R, H = M._JoinablePath, M._ReadablePath, M._WritablePath


def explode(path, split):
    """The list of the answer is new, and nobody was given it before."""
    r = M._explode_path(path, split)
    w = C.LAST[0]
    U.NEW[id(r[1])] = len(w.log), 0, r[1]
    return r


def cutter(f):
    """A function of a parser, which gives what f says for a text"""
    return lambda w: Told(w, f)


class Told(X):
    def __init__(self, w, f):
        super().__init__(w)
        self.__dict__["f"] = f

    def __call__(self, *a, **k):
        odd = lambda w: w.rng.choice([("", "a"), ("a",), None, 5, ("a", "b", "c")])     # what no parser gives
        return self.w.call("()", (self, *a), k, lambda w: self.__dict__["f"](a[0]) if len(a) == 1 and isinstance(a[0], str) and w.rng.random() < .99 else odd(w), [TypeError, ValueError])


Told.__name__ = Told.__qualname__ = "AnObject"
PARSER = {"split": cutter(posixpath.split), "splitext": cutter(posixpath.splitext), "normcase": meth(r_("Aa", "aa", C.Word), [TypeError]), "sep": r_("/"), "altsep": r_(None, "\\")}
parser = lambda w: X(w, PARSER)
text = r_("/a/b.tar.gz", "a/b.txt", "a", "", "/", "/a", "//x/y", "a/b/c", "..", "a/../b", ".x", "/a/é.", "a/", "x.y.z.w", "/.a.b/c.d")


class Part(X):
    """A name that is no text"""
    __rtruediv__ = lambda self, o: self.w.call("/", (o, self), {}, X, [TypeError])


Part.__name__ = Part.__qualname__ = "AnObject"
name = r_("b.txt", "b.tar.gz", "a", "", "..", ".x", "é", ".", Part)
given = r_("a", "b.txt", "", "é", "a/b", "/", ".", None, 5, b"a", X)
info = lambda w: X(w, {"exists": meth(boolish, [OSError]), "is_dir": meth(r_(True, False, False, X), [OSError]), "is_symlink": meth(r_(True, False, X), [OSError]), "is_file": meth(boolish, [OSError])})


class Parents:
    """A sequence of parents that is no tuple, as PurePath has it; a tuple cannot be put in front of it"""


Parents.__name__ = Parents.__qualname__ = "AnObject"
T.VALUES[Parents] = lambda x: {"o": 5 * 10 ** 6}


def child(w):
    """A path in a directory; the deeper ones have few children."""
    return Path(w, {"info": info, "name": name, "iterdir": meth(children, FILE), "joinpath": meth(child, [OSError, TypeError])})


class Path(X):
    """Another path"""
    __truediv__ = lambda self, o: self.w.call("/", (self, o), {}, X, [TypeError])
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(False, False, True, None, X), [TypeError])
    __hash__ = object.__hash__


Path.__name__ = Path.__qualname__ = "AnObject"


def children(w):
    w.__dict__["depth"] = w.__dict__.get("depth", 0) + 1
    return Few(w, child) if w.depth < 5 else known([])


class Few(C.Each):
    def __iter__(self):
        def it(w):
            i = C.It(w)
            i.__dict__["members"] = [self.__dict__["make"]] * w.rng.randrange(3)
            return i
        return self.w.call("iter", (self,), {}, it, [TypeError, OSError, StopIteration])


Few.__name__ = Few.__qualname__ = "AnObject"
upper = lambda w: Path(w, {"name": r_("a", "a", "a", "..", C.Word), "parts": lambda w: w.rng.choice([(), ("a",), ("/", "a"), ("/",), ("/", "a", "b")])})
other = lambda w: Path(w, {"name": r_("a", "a", "..", C.Word), "parts": lambda w: w.rng.choice([(), ("a",), ("/", "a")]), "parents": lambda w: tuple(upper(w) for _ in range(w.rng.randrange(4))) if w.rng.random() < .93 else w.rng.choice([Parents(), Parents(), Parents(), known([upper(w)]), None, 5, "ab", b"a", known({})])})
target = lambda w: Path(w, {"_copy_from": nothing(OSError, TypeError), "joinpath": meth(X, [TypeError])})
SELF = {"parser": parser, "with_segments": meth(X, [TypeError, TypeError, ValueError]), "name": name, "suffix": r_(".txt", ".txt", "", X), "stem": r_("a", "a", "", X), "with_name": meth(X, [ValueError]), "parts": lambda w: w.rng.choice([(), ("a",), ("/", "a", "b"), ("/", "a", "b", "c")]),
        "parents": lambda w: C.Dict(w) if w.rng.random() < .7 else (), "is_relative_to": meth(r_(False, False, True, X), [TypeError]), "copy": meth(X, FILE), "iterdir": meth(children, FILE), "info": info,
        "readlink": meth(X, FILE), "mkdir": nothing(*FILE), "symlink_to": nothing(*FILE)}
source = lambda w: X(w, {"info": info, "iterdir": meth(sources, FILE), "readlink": meth(X, FILE), "name": name})


def sources(w):
    w.__dict__["depth"] = w.__dict__.get("depth", 0) + 1
    return Few(w, source) if w.depth < 5 else known([])


def deeper(w):
    return X(w, {"mkdir": nothing(*FILE), "symlink_to": nothing(*FILE), "joinpath": meth(deeper, [TypeError])})


SELF["joinpath"] = meth(deeper, [TypeError])


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=FILE: w.fn(n, give, list(exc))
    globber = lambda w: X(w, {"compile": meth(lambda w: meth(r_(None, X), [TypeError])(w), [ValueError]), "selector": meth(lambda w: meth(X, [OSError])(w), [ValueError])})
    return V.Both(P.out(w), Patch((M, "vfspath", fn("vfspath", text, [TypeError])), (M, "vfsopen", fn("vfsopen", lambda w: File(w, {"read": meth(r_(b"ab", "ab"), FILE), "write": meth(r_(1, 2), FILE)}) if w.rng.random() < .98 else None)),
                                  (M, "text_encoding", fn("text_encoding", r_("locale", "utf-8", X), [TypeError])), (M, "ensure_distinct_paths", fn("ensure_distinct_paths", None)), (M, "ensure_different_files", fn("ensure_different_files", None)),
                                  (M, "copyfileobj", fn("copyfileobj", None)), (M, "_PathGlobber", fn("_PathGlobber", globber, [TypeError])), (M, "memoryview", fn("memoryview", X, [TypeError]))))


def add(n, f, *fixed, me=True, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **(P.self_of(object, SELF) if me else P.free), **k})


def running(make):
    """All of a generator. What a yield raises is thrown into it. The answer of a yield is what whoever runs it leaves in the list of the directories."""
    def f(*a, **k):
        g = make(*a, **k)
        w = C.LAST[0]
        assert isinstance(g, types.GeneratorType)
        step = lambda: next(g)
        while True:
            try:
                v = step()
            except StopIteration:
                return None
            try:
                walk = type(v[1]) is list
                r = w.call("yield", tuple(tuple(x) if type(x) is list else x for x in v), {}, (lambda w: tuple(d for d in v[1] if w.rng.random() < .8)) if walk else None, [OSError, KeyboardInterrupt, StopIteration, GeneratorExit])
                if walk:
                    v[1][:] = r
                step = lambda: next(g)
            except BaseException as e:
                step = lambda e=e: g.throw(e)
    return f


def lazily(o, *a, **k):
    """walk() itself asks for nothing."""
    n = len(C.LAST[0].log)
    g = R.walk(o, *a, **k)
    assert len(C.LAST[0].log) == n
    return g


G = M._PathGlobber
way = lambda w: Path(w, {"info": info, "iterdir": meth(children, FILE), "with_segments": meth(X, [TypeError])})
add("ptyExplode", explode, text, cutter(posixpath.split), me=False, weight=2)
add("ptyThere", G.lexists, way, me=False, weight=.5)
add("ptyScan", running(G.scandir), way, me=False, weight=2)
add("ptyConcat", G.concat_path, way, given, me=False)
for n in ("anchor", "name", "suffix", "suffixes", "stem", "parts", "parent", "parents"):
    add({"parts": "ptyPartsOf"}.get(n, "pty" + n[0].upper() + n[1:]), getattr(J, n).fget, weight=2)
suffix = r_(".txt", ".é", ".a", "", ".txt", ".", "", "txt", "é", None, 5, b".x", b"", (".x",), X, lambda w: X(w, {"startswith": meth(r_(True, False, X), [TypeError])}))
add("ptyWithName", J.with_name, given, weight=2)
add("ptyWithStem", J.with_stem, given, weight=2)
add("ptyWithSuffix", J.with_suffix, suffix, weight=2)
add("ptyJoin", J.joinpath, given, given)
add("ptyDiv", J.__truediv__, given)
add("ptyRDiv", J.__rtruediv__, given)
add("ptyRel", Z.placed(J.relative_to), other, **opt(walk_up=r_(False, True, True, X)), weight=5)
add("ptyWithin", J.is_relative_to, other, weight=2)
add("ptyMatch", J.full_match, r_("*.py", X), weight=2)
add("ptyReadB", R.read_bytes)
texts = dict(encoding=r_(None, "utf-8"), errors=r_(None, "strict"), newline=r_(None, "", "\n"))
add("ptyReadT", R.read_text, **opt(**texts))
add("ptyGlob", Z.placed(R.glob), r_("*.py", "a/*.py", "**/x", "", "/a", "/", "a/"), **opt(recurse_symlinks=r_(True, True, False, X)), weight=3)
add("ptyWalk", running(lazily), **opt(top_down=r_(True, True, False, False, None, 1, "", "a"), on_error=r_(None, lambda w: meth(None, [OSError])(w)), follow_symlinks=r_(False, True, X)), weight=10)
add("ptyCopy", Z.placed(R.copy, "a"), target, **opt(a=X))
add("ptyCopyInto", Z.placed(R.copy_into, "a"), r_(target, target, target, "a", None, 5), **opt(a=X))
add("ptyWriteB", H.write_bytes, r_(b"ab", X))
add("ptyWriteT", H.write_text, r_("ab", "ab", "é\n", "", "ab", b"ab", None, 5, X), **opt(**texts), weight=2)
add("ptyCopyFrom", H._copy_from, source, **opt(follow_symlinks=r_(True, False, False, X)), weight=8)
for c, names, count in ((M._PathParser, "split splitext normcase", 1), (M.PathInfo, "exists is_dir is_file is_symlink", 0), (J, "parser with_segments __vfspath__", 0), (R, "info __open_reader__ iterdir readlink", 0), (H, "symlink_to mkdir __open_writer__", 0)):
    for n in names.split():
        f = c.__dict__[n]
        k = {"with_segments": 2, "symlink_to": 1, "__open_writer__": 1}.get(n, count)
        add(f"ptyConst {c.__name__}.{n}", getattr(f, "fget", f), *[given] * k, weight=.15)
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
