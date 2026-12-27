"""Differential test: Lib/tempfile.py against lean/PyLean/TextLibs/Tf. See steplib.py for how the functions run: the unmodified code, with everything outside of it replaced by steps, so that no file is made.

Usage: python3 difftest/textlibs_tempfile.py --cases 20000 --seed 1
"""

import tempfile
import types

import common
import steplib as L
from steplib import Cfg, S, X, Mod, Kw, Lst, ob, obj, objs, LEFT, ANY

OUT = {"_os", "_sys", "_io", "_stat", "_shutil", "_errno", "_warnings", "_weakref", "_functools", "_once_lock", "_Random", "_RandomNameSequence", "_TemporaryFileCloser", "_TemporaryFileWrapper", "TemporaryFile", "next", "iter", "map", "type", "setattr"}
GLOBS = {"tempdir", "template", "_name_sequence", "_O_TMPFILE_WORKS", "_bin_openflags", "_text_openflags", "_nofollow_mode", "_os.curdir", "_os.chflags", "_os.O_TEMPORARY", "_os.O_TMPFILE", "_os.O_CREAT", "_os.O_EXCL", "_rmtree_use_dir_fd"}
STR, BYTES = ob(6), ob(7)
MAIN = {}
pick = lambda *v: lambda: S.rng.choice(v)
rnd = lambda *a: S.rng.choice(a)
none = lambda: rnd(None, obj())
METHODS = {"choices", "acquire", "release", "close", "cleanup", "tell", "detach", "getvalue", "write", "rollover", "_check", "fileno", "flush", "isatty", "readable", "readinto", "readinto1", "seekable", "writable", "truncate", "writelines",
           "_rmtree", "seek"}
KINDS = {"tempdir": none, "_name_sequence": none, "_nofollow_mode": none, "_rmtree_use_dir_fd": "b", "_infer_return_type(_, _, _)": lambda: rnd(STR, BYTES), "_os.path.isdir(_)": pick(True, False), "_exists(_)": pick(True, True, False),
         "_sanitize_params(_, _, _)": lambda: (obj(), obj(), obj(), rnd(STR, BYTES)), "_mkstemp_inner(_, _, _, _, _)": lambda: (obj(), obj()), "_os.path.islink(_)": pick(True, False), "_stat.S_ISLNK(_)": pick(True, False),
         "_candidate_tempdir_list()": lambda: Lst(objs()), "_O_TMPFILE_WORKS": pick(True, True, False), "._TemporaryFileArgs": lambda: Kw(S.rng.randrange(6))}


def case(name, args, fn=None, weight=1, **kw):
    """`args` gives the arguments; `kwonly` the number of those by keyword, which are the last"""
    f = fn or getattr(tempfile, name)
    for k, v in dict(globs=GLOBS, methods=METHODS, given={"str": STR, "bytes": BYTES, "TMP_MAX": 3}, types={6: "str", 7: "bytes"}).items():
        kw.setdefault(k, v)
    kw["kinds"] = {**KINDS, **kw.get("kinds", {})}
    kw["raises"] = kw.get("raises", ["OSError"]) + ["OSError", "ValueError", "KeyboardInterrupt"]
    kwonly = kw.pop("kwonly", 0)
    MAIN[name] = (f, args, kwonly, Cfg(tempfile, OUT, **kw), weight)


def closure(f, name, /, **cells):
    """A function inside of `f`, with these values for its free variables"""
    code = next(c for c in f.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == name)
    return types.FunctionType(code, {}, name, None, tuple(types.CellType(cells[v]) for v in code.co_freevars))


some = lambda n: lambda: [obj() for _ in range(n)]
RETRY = ["FileExistsError", "FileExistsError", "PermissionError", "PermissionError", "OSError"]
case("_exists", some(1))
case("_infer_return_type", lambda: [none() for _ in range(rnd(0, 1, 2, 3))], weight=2)
case("_sanitize_params", lambda: [none(), none(), none()], weight=2)
R, C, W, P, D = tempfile._RandomNameSequence, tempfile._TemporaryFileCloser, tempfile._TemporaryFileWrapper, tempfile.SpooledTemporaryFile, tempfile.TemporaryDirectory
case("rng", some(1), fn=R.rng.fget)
case("seq.__iter__", some(1), fn=R.__iter__)
case("seq.__next__", some(1), fn=R.__next__, kinds={"_.choices(_, k=_)": lambda: [rnd("", "a", "xy") for _ in range(S.rng.randrange(4))]})
case("_candidate_tempdir_list", list, raises=["AttributeError"])
case("_get_default_tempdir", lambda: [rnd(None, Lst(objs()))], weight=4, raises=RETRY)
for n, g in ("_get_candidate_names", "_name_sequence"), ("_gettempdir", "tempdir"):
    case(n, list, stores={g: ANY})
case("_mkstemp_inner", lambda: [obj(), obj(), obj(), obj(), rnd(STR, BYTES)], weight=3, raises=RETRY)
case("_dont_follow_symlinks", lambda: [obj(), obj(), *objs()])
case("_resetflags", some(1), raises=["AttributeError"])
case("_resetperms", some(1))
case("_resetperms_fd", lambda: [none(), obj()])
case("_resetperms_at", lambda: [obj(), rnd(None, obj(), obj(), obj()), obj()], weight=2)
for n in ("gettempprefix", "gettempprefixb", "gettempdir", "gettempdirb"):
    case(n, list)
case("mkstemp", some(4))
case("mkdtemp", some(3), weight=3, raises=RETRY)
case("mktemp", lambda: [obj(), obj(), none()], weight=2)
case("closer.__init__", some(6), fn=C.__init__)
case("closer.cleanup", some(3), fn=C.cleanup, weight=2, raises=["FileNotFoundError"])
case("closer.close", some(1), fn=C.close)
case("closer.__del__", some(1), fn=C.__del__)
case("wrapper.__init__", some(5), fn=W.__init__)
DUNDER = {"__dict__", "__name__"}
case("wrapper.__repr__", some(1), fn=W.__repr__, dunder=DUNDER)
case("wrapper.__getattr__", some(2), fn=W.__getattr__, dunder=DUNDER, weight=2)
case("func_wrapper", lambda: [obj(), *objs()], fn=lambda a: closure(W.__getattr__, "func_wrapper", func=a))
case("wrapper.__enter__", some(1), fn=W.__enter__)
case("wrapper.__exit__", some(4), fn=W.__exit__, exits=True)
case("wrapper.close", some(1), fn=W.close)


case("wrapper.__iter__", some(1), fn=W.__iter__, iters=True)


def io_open(dir, mode, **kw):
    """`io.open` calls the opener, or raises before that; then it gives a file or raises."""
    opener = kw.pop("opener")
    if L.step("_io.open(_, _, buffering=_, newline=_, encoding=_, errors=_, opener=_)", [dir, mode, *kw.values()], "b"):
        return L.step("_io.open goes on", [opener(dir, 0)])
    return L.step("_io.open goes on", [None])


ODDS = {"_io.open(_, _, buffering=_, newline=_, encoding=_, errors=_, opener=_)": .85}
case("NamedTemporaryFile", some(10), fn=tempfile.NamedTemporaryFile, kwonly=2, weight=5, fakes={"_io.open": io_open}, odds=ODDS)
case("TemporaryFile", some(8), fn=tempfile.TemporaryFile, kwonly=1, weight=6, fakes={"_io.open": io_open}, odds=ODDS, stores={"_O_TMPFILE_WORKS": False}, raises=["IsADirectoryError", "OSError"])
case("spool.__init__", some(10), fn=P.__init__, kwonly=1, dicts=True)
case("spool._check", some(2), fn=P._check)
case("spool.rollover", some(1), fn=P.rollover, weight=2)
case("spool.__enter__", some(1), fn=P.__enter__)
case("spool.__exit__", some(4), fn=P.__exit__)
case("spool.__del__", some(1), fn=P.__del__)
case("spool.__iter__", some(1), fn=P.__iter__, iters=True)
for n in "close flush isatty readable seekable tell writable detach fileno".split():
    case("spool." + n, some(1), fn=getattr(P, n))
for n in "read read1 readline readlines seek".split():
    case("spool." + n, lambda: [obj(), *objs()], fn=getattr(P, n), star={n})
for n in "readinto readinto1 write".split():
    case("spool." + n, some(2), fn=getattr(P, n))
for n in "closed encoding errors newlines mode name".split():
    case("spool." + n, some(1), fn=getattr(P, n).fget, raises=["AttributeError"])
case("spool.truncate", lambda: [obj(), none()], fn=P.truncate)
case("spool.writelines", some(2), fn=P.writelines, iters=True, weight=2)
case("dir.__init__", some(6), fn=D.__init__, kwonly=1)
case("dir._rmtree", lambda: [obj(), obj(), obj(), obj(), none(), none()], fn=D._rmtree.__func__)


def onexc(cls, name, ignore, repeated, full):
    return closure(D._rmtree.__func__, "onexc", cls=cls, name=name, ignore_errors=ignore, repeated=repeated, fullname=full)


case("dir.onexc", lambda: [*some(8)(), none(), none()], fn=onexc, weight=8, active=True, raises=["FileNotFoundError", "IsADirectoryError", "PermissionError", "PermissionError"], kinds={"_os.path.isjunction(_)": pick(True, False)},
     odds={"isinstance(_, (PermissionError, IsADirectoryError))": .85})
case("dir._cleanup", some(5), fn=D._cleanup.__func__)
case("dir.__repr__", some(1), fn=D.__repr__, dunder={"__name__", "__class__"})
case("dir.__enter__", some(1), fn=D.__enter__)
case("dir.__exit__", some(4), fn=D.__exit__)
case("dir.cleanup", some(1), fn=D.cleanup, kinds={"_.detach()": none})

NAMES = [n for n, v in MAIN.items() for _ in range(v[4])]


def gen_case(rng):
    S.rng = rng
    name = rng.choice(NAMES)
    f, args, kwonly, cfg, _ = MAIN[name]
    a = args()
    S.p = rng.choice([0, 0, .05, .15, .3])
    S.cfg = cfg
    c = dict(mod="textlibs", fn="tf." + name, args=[L.enc(x) for x in a])
    if name == "func_wrapper":
        f, a = f(a[0]), a[1:]
    if name == "dir.onexc":
        f, a = f(*a[:5]), a[5:]
    if name == "wrapper.__iter__":
        c["py"] = drive(cfg, f, a)
    else:
        k = len(a) - kwonly
        names = f.__code__.co_varnames[k:len(a)]
        c["py"] = L.run(cfg, f, a[:k], dict(zip(names, a[k:])))
    c["tape"] = S.tape
    return c


def drive(cfg, g, a):
    """All lines that the generator gives"""
    b = L.bind
    try:
        def bound(f, cfg):
            h, G = b(f, cfg)
            return (lambda *x: [*h(*x)]), G
        L.bind = bound
        return L.run(cfg, g, a)
    finally:
        L.bind = b


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
