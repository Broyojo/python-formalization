"""Differential test of Lib/ctypes/util.py, for Linux.

    python3 difftest/textlibs_ctypesutil.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_dbm.py. The programs that the functions start, their output, the files, and the functions of re, os, shutil and tempfile are stand-ins that write down what is asked of them. No program is started, no library is loaded and no file is opened.
"""

import builtins
import ctypes.util as M
import os
import sys
import types

import common
import textlibs_dbm as Z
from textlibs_dbm import C, F, File, N, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, maybe, meth, no, nothing, opt, r_, some, yes
from textlibs_mpprocess import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"io.open": .15, "subprocess.Popen": .2, "close": .3, "read": .1, "communicate": .1, "next": .05}
FILE = [OSError, FileNotFoundError, PermissionError, ValueError, KeyboardInterrupt]


class Hits(C.Each):
    """What findall() gives"""


Hits.__name__ = Hits.__qualname__ = "AnObject"
out_ = lambda w: X(w, {"read": meth(r_(b"ab", b"", X), FILE)})
process = lambda w: P.within(w, lambda w: X(w, {"stdout": out_}) if w.rng.random() < .97 else None)


def started(w):
    p = process(w)
    p.__dict__["gives"] = {**p.__dict__["gives"], "stdout": out_, "communicate": meth(lambda w: (b"ab", b"") if w.rng.random() < .93 else w.rng.choice([(1,), None, (1, 2, 3)]), FILE)}
    return p


library = r_(b"libm.so.6", b"libm.so.6", b"libm.so", "libm.so.6", X)
found = lambda w: w.rng.choice([known([]), Hits(w, library), Hits(w, library), Hits(w, library), known([b"libm.so"])])
match = lambda w: None if w.rng.random() < .3 else X(w, {"group": meth(r_(b"libm.so.6", None), [IndexError])})
temp = lambda w: X(w, {"name": r_("/t/x", "/é"), "close": nothing(FileNotFoundError, FileNotFoundError, OSError, KeyboardInterrupt)})


def importing(w, real=builtins.__import__):
    """An import statement of a part of ctypes is a call."""
    def get(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__ or n != "ctypes":
            return STRUCT if g and g.get("__name__") == M.__name__ and n == "struct" else real(n, g, l, names, level)
        return types.SimpleNamespace(**{k: w.call("import", (n, k), {}, GIVES[k], [ImportError]) for k in names})
    STRUCT = NS(calcsize=w.fn("struct.calcsize", r_(8, 8, 8, 4), [MemoryError]))
    return get


GIVES = {"cdll": lambda w: X(w, {"msvcrt": X, "load": meth(X, FILE), "LoadLibrary": meth(X, FILE)}), "CDLL": meth(r_(X, "lib"), FILE)}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=FILE: w.fn(n, give, list(exc))
    program = lambda w: None if w.rng.random() < .25 else w.rng.choice(["/usr/bin/x", X(w)])
    test = w.op == "ctuTest"
    sys_ = Mod(w, "sys", {"platform": r_("linux", "linux", "linux", "darwin", "aix", "aix7", "ai", ""), "maxsize": r_(2 ** 63 - 1, 2 ** 31 - 1, 2 ** 32)})
    os_ = Mod(w, "os", {"name": r_("posix", "posix", "posix", "posix", "nt", "java", ""), "RTLD_MEMBER": r_(262144)}) if test else NS(
        fsencode=fn("os.fsencode", X, [UnicodeEncodeError]), fsdecode=fn("os.fsdecode", r_("libm.so.6", X), [TypeError]), environ=Env(w), uname=fn("os.uname", lambda w: X(w, {"machine": r_("x86_64", "x86_64", "ppc64", "sparc64", "s390x", "ia64", "aarch64", "i686", "")}), [OSError]), devnull=os.devnull)
    new = dict(os=os_, sys=sys_, shutil=NS(which=fn("shutil.which", program, [OSError])), subprocess=SUB(fn("subprocess.Popen", lambda w: started(w) if w.rng.random() < .98 else None)), tempfile=NS(NamedTemporaryFile=fn("tempfile.NamedTemporaryFile", temp)),
               re=NS(escape=fn("re.escape", lambda w: w.rng.choice(["m", "é", "", r"a\.b", "a%sb", b"m"]), [TypeError]), findall=fn("re.findall", found, [TypeError]), search=fn("re.search", match, [TypeError])),
               open=fn("io.open", lambda w: File(w, {"read": meth(r_(b"\x7fELF", b"\x7fELF", b"\x7fEL", b"", b"/* G", X), FILE)}) if w.rng.random() < .98 else None, [FileNotFoundError, *FILE]), print=fn("print", None, [OSError, ValueError]), dict=fn("dict", lambda w: C.Dict(w), [MemoryError]))
    hit = r_("libm.so.6", None, None, "", X)
    if w.op != "ctuElf":
        new["_is_elf"] = fn("_is_elf", r_(True, False, False, X))
    if w.op in ("ctuFind", "ctuTest"):
        for n in ("_findSoname_ldconfig", "_findLib_gcc", "_findLib_ld", "_get_soname"):
            new[n] = fn(n, hit)
    if test:
        new.update(find_library=fn("find_library", r_("libm.so.6", None, X)), dllist=fn("dllist", X))
    return V.Both(P.out(w), Patch(*[(M, n, f) for n, f in new.items()], (builtins, "__import__", importing(w))))


class Env:
    """os.environ"""

    def __init__(self, w):
        self.get = w.fn("os.environ.get", r_(None, None, "", "/a", "/a:/é", ":", "/a::/b:"), [OSError])


class Const:
    """A constant of subprocess"""


T.VALUES[Env] = lambda x: {"m": "os.environ"}
T.VALUES[Const] = lambda x: {"m": x.name}


def const(n):
    c = Const()
    c.name = "subprocess." + n
    return c


SUB = lambda popen: NS(Popen=popen, **{n: const(n) for n in ("PIPE", "STDOUT", "DEVNULL")})


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **P.free, **k})


def testing(has):
    """test() in a module with or without a function dllist()"""
    if not has:
        del M.dllist
    try:
        return M.test()
    finally:
        M.dllist = None


name = r_("m", "c", "é", "", "a.b", "-x", "a%sb", b"m")
add("ctuElf", M._is_elf, r_("/x", b"/x", X))
add("ctuGcc", M._findLib_gcc, name, weight=6)
add("ctuSoname", M._get_soname, r_("libm.so.6", "libm.so.6", "libm.so.6", None, "", b"x", X), weight=3)
add("ctuConf", M._findSoname_ldconfig, name, weight=4)
add("ctuLd", M._findLib_ld, name, weight=5)
add("ctuFind", M.find_library, r_("m", None, X), weight=2)
add("ctuTest", testing, r_(True, True, False), weight=3)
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
