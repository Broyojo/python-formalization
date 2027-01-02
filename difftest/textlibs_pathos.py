"""Differential test of Lib/pathlib/_os.py.

    python3 difftest/textlibs_pathos.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. Files, paths, os, fcntl, open(), TextIOWrapper(), text_encoding() and type() are stand-ins that write down what is asked of them and give or raise something made at random. No file is opened or copied.
"""

import fcntl
import pathlib._os as M
import sys

import common
import textlibs_aiowire as AW
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"fileno": .1, "_ficlone": .8, "_fcopyfile": .8, "_copy_file_range": .8, "_sendfile": .6, "read": .05, "write": .05, "open": .5, "os.fstat": .2, "os.copy_file_range": .1, "os.sendfile": .1, ".__open_reader__": .3, ".__open_writer__": .3, ".__open_updater__": .3, ".__vfspath__": .15, ".info": .15, "._file_id": .1}
FILE = [OSError, OSError, PermissionError, ValueError, KeyboardInterrupt]
OSE = [OSError, OSError, OSError, OSError, BlockingIOError, ValueError]
ERRNO = r_(9, 95, 26, 18, 22, 88, 95, 26, 18, 22, 88, 5, 13, None)
SILENT = ("filename", "filename2")


def dressed(c, asked=AW.E):
    """An OSError that writes down which file names it gets"""
    d = asked(c)
    if isinstance(d, type) and issubclass(d, OSError) and "filename" not in vars(d):
        for n in SILENT:
            setattr(d, n, property(lambda e: None, (lambda n: lambda e, v: Y.NOW[0].call("setattr", (e, n, v), {}, None, []))(n)))
    return d


AW.E = dressed
C.World.dress = staticmethod(dressed)
for l in (U.P.EXC, U.ERR):
    l[:] = [dressed(e) for e in l]
U.ERR.append(OSError)      # ensure_distinct_paths() and ensure_different_files() raise it by themselves


class Parents(X):
    """path.parents"""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(False, False, True), [TypeError])


class Path(X):
    """A path: == is asked, and its class has the special methods."""
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(False, False, False, True, X), [TypeError])
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, r_(False, True, X), [TypeError])
    __hash__ = object.__hash__


for c in (Parents, Path):
    c.__name__ = c.__qualname__ = "AnObject"
shown = r_("/a", "/b'", "é", "", None, X)
SPECIAL = {"__open_reader__": X, "__open_writer__": X, "__open_updater__": X, "__vfspath__": lambda w: X(w, ret=shown), "__name__": r_("C", "é", X)}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    AW.ERRNO[0] = ERRNO
    fn = lambda n, give=X, exc=FILE: w.fn(n, give, [dressed(e) for e in exc])
    sent = r_(0, 1, 5, 2 ** 30, 2 ** 30, True)
    kind = lambda w: X(w, {n: (meth(X, FILE) if n[:6] == "__open" else g) for n, g in SPECIAL.items()} if w.rng.random() < .8 else {"__name__": SPECIAL["__name__"]})
    new = {"os": NS(fstat=fn("os.fstat", lambda w: X(w, {"st_size": r_(0, 5, 2 ** 23, 2 ** 23 + 1, 2 ** 30, 2 ** 30 + 1, 2 ** 40)})), copy_file_range=fn("os.copy_file_range", sent), sendfile=fn("os.sendfile", sent)),
           "sys": Mod(w, "sys", {"maxsize": r_(2 ** 63 - 1, 2 ** 63 - 1, 2 ** 31 - 1, 2 ** 32, 2 ** 32 - 1)}), "type": fn("type", kind, []), "open": fn("open", X, [TypeError, TypeError, TypeError, OSError, ValueError]),
           "TextIOWrapper": fn("TextIOWrapper", X, [ValueError, LookupError]), "text_encoding": fn("text_encoding", r_("locale", "utf-8", X), [RuntimeError])}
    ioctl = Mod(w, "fcntl", {"FICLONE": r_(getattr(fcntl, "FICLONE", 1074041865))})
    ioctl.__dict__["held"] = {"ioctl": fn("fcntl.ioctl", r_(0, X))}
    new["fcntl"] = ioctl
    if w.op == "PO.copy":
        for n in ("_ficlone", "_fcopyfile", "_copy_file_range", "_sendfile"):
            new[n] = fn(n, None, OSE)
        w.__dict__["has"] = new
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def copy(f, t, *has):
    """copyfileobj() in a module that has some of the four functions"""
    names = ("_ficlone", "_fcopyfile", "_copy_file_range", "_sendfile")
    with Patch(*[(M, n, None) for n, h in zip(names, has) if not h]):
        return M.copyfileobj(f, t)


def told(f):
    """The text of the OSError is asked at once: an exception of a repr() in it comes out in its place."""
    def g(a, b):
        try:
            return f(a, b)
        except OSError as e:
            try:
                t = str(e)
            except BaseException as x:
                raise x from None
            raise OSError(t) if type(e) is OSError else e
    return g


fd = most(r_(3, 4), some)
add("PO.block", M._get_copy_blocksize, fd)
add("PO.clone", M._ficlone, fd, fd) if M._ficlone else None
add("PO.range", M._copy_file_range, fd, fd, weight=2)
add("PO.send", M._sendfile, fd, fd, weight=2)
number = lambda w: meth(r_(3, 4), FILE if w.rng.random() < .5 else [ValueError, OSError])(w)
reading = lambda w: meth(r_(b"ab", b"a", "x", b"", b"", "", None, X), FILE)(w)
file = lambda w: X(w, {"fileno": number, "name": r_("/a", 5, X), "read": reading, "write": meth(r_(1, None), FILE)})
bit = r_(True, True, False)
add("PO.copy", copy, file, file, bit, r_(True, False, False, False), bit, bit, weight=8)
thing = lambda w: X(w)
mode = most(r_("r", "w", "a", "x", "r+", "w+", "+r", "rb", "rb", "wb", "wb", "rt", "+wb", "bxt"), r_("", "rw", "a+", "bb", "rr", "é", "+", "r+b+", None, 5, b"r", True))
add("PO.reader", M._open_reader, thing)
add("PO.writer", M._open_writer, thing, mode)
add("PO.updater", M._open_updater, thing, mode)
add("PO.path", M.vfspath, thing)
add("PO.open", M.vfsopen, most(thing, some), **opt(mode=mode, buffering=r_(-1, -1, -1, 0, True, None, lambda w: flt(w, -1.0)), encoding=r_(None, "utf-8", ""), errors=r_(None, "strict"), newline=r_(None, "")), weight=8)
info = lambda w: X(w, {"_file_id": lambda w: meth(r_((1, 2), (1, 2), (1, 3), None, X), [OSError, ValueError, FileNotFoundError, TypeError])(w)})
path = lambda w: Path(w, {"parents": lambda w: Parents(w), "info": info})
add("PO.distinct", told(M.ensure_distinct_paths), path, path, weight=2)
add("PO.different", told(M.ensure_different_files), path, path, weight=3)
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
