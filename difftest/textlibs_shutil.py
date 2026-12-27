"""Differential test: Lib/shutil.py against lean/PyLean/TextLibs/Sh. See steplib.py for how the functions run.

Usage: python3 difftest/textlibs_shutil.py --cases 20000 --seed 1
"""

import shutil
import types

import common
import steplib as L
from steplib import Cfg, S, X, Mod, obj, objs, LEFT

for n, b in [("Error", "OSError"), ("SameFileError", "Error"), ("SpecialFileError", "OSError"), ("ReadError", "OSError"), ("RegistryError", "Exception"), ("_GiveupOnFastCopy", "Exception"), ("tarfile.TarError", "Exception")]:
    L.xclass(n, b)

OUT = {"os", "sys", "stat", "posix", "fnmatch", "nt", "_winapi", "open", "bytearray", "memoryview", "set", "tarfile", "zipfile", "print"}
FLAGS = {"_USE_CP_SENDFILE", "_USE_CP_COPY_FILE_RANGE", "_HAS_FCOPYFILE", "_WINDOWS"}
MAIN = {}
pick = lambda *a: lambda: S.rng.choice(a)
rnd = lambda *a: S.rng.choice(a)
o_ = lambda: S.rng.choice([LEFT, True, False, obj()])


def case(name, args, fn=None, weight=1, extra=lambda c: None, **kw):
    """`args` gives the arguments, LEFT for one that is left out; `kwonly` the names of those by keyword, which are the last"""
    kwonly = kw.pop("kwonly", ())
    kw["globs"] = kw.get("globs", set())
    kw["kinds"] = {**{g: "b" for g in FLAGS}, **kw.get("kinds", {})}
    kw["raises"] = kw.get("raises", ["OSError"]) + ["OSError", "ValueError", "KeyboardInterrupt"]
    MAIN[name] = (fn or getattr(shutil, name), args, kwonly, Cfg(shutil, kw.pop("outside", OUT), **kw), weight, extra)




def second(name):
    """The later one of two functions of the same name, which this platform does not have"""
    code = compile(open(shutil.__file__).read(), shutil.__file__, "exec")
    found = []

    def walk(c):
        for x in c.co_consts:
            if isinstance(x, types.CodeType):
                found.append(x) if x.co_name == name else walk(x)
    walk(code)
    return types.FunctionType(found[-1], {}, name)


ERR = lambda *a: {".errno": pick(*a)}
FD = {"fileno"}
case("_fastcopy_fcopyfile", lambda: [obj(), obj(), obj()], methods=FD, kinds=ERR(22, 95, 5))
case("_determine_linux_fastcopy_blocksize", lambda: [obj()], attrs={"st_size": "_.st_size"}, globs={"sys.maxsize"}, kinds={"_.st_size": "n", "sys.maxsize": "n"},
     ints={"_.st_size": [0, 1, 2**23 - 1, 2**23, 2**23 + 1, 2**27, 2**30 - 1, 2**30, 2**30 + 1, 2**40, -1], "sys.maxsize": [2**31 - 1, 2**32 - 1, 2**32, 2**63 - 1]})
LINUX = dict(methods=FD, consts={"os.SEEK_CUR": 1}, stores={"_USE_CP_SENDFILE": 0}, ints={"os.lseek(_, _, _)": [0, 0, 3]})
SIZE = {"_determine_linux_fastcopy_blocksize(_)": "n", "os.copy_file_range(_, _, _, offset_dst=_)": "n", "os.sendfile(_, _, _, _)": "n", "os.lseek(_, _, _)": "n"}
case("_fastcopy_copy_file_range", lambda: [obj(), obj()], kinds={**SIZE, **ERR(28, 22, 5)}, **LINUX)
case("_fastcopy_sendfile", lambda: [obj(), obj()], kinds={**SIZE, **ERR(28, 88, 88, 5)}, **LINUX)
case("_copyfileobj_readinto", lambda: [obj(), obj(), rnd(LEFT, obj())], kinds={"_(_)": lambda: rnd(0, obj(), obj()), "_ < _": "b"}, odds={"_ < _": .3})
case("copyfileobj", lambda: [obj(), obj(), rnd(LEFT, 0, None, 7, obj())])
case("_samefile", lambda: [obj(), obj()])
case("_stat", lambda: [obj()], methods={"stat"})
case("_islink", lambda: [obj()], methods={"is_symlink"})
MAIN["_samefile"][3].methods.add("stat")
B = {"stat.S_ISFIFO(_)": "b", "_samefile(_, _)": pick(True, False, False, False), "_islink(_)": pick(True, False), "os.path.islink(_)": pick(True, False), "os.path.isdir(_)": pick(True, False), "os.path.exists(_)": pick(True, False)}
case("copyfile", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], weight=4, kinds=B, odds={"stat.S_ISFIFO(_)": .05}, globs=FLAGS | {"posix._COPYFILE_DATA"}, outside=OUT | {"min"},
     raises=["_GiveupOnFastCopy", "IsADirectoryError", "IsADirectoryError"])
case("copymode", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], kinds=B)
case("_copyxattr", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], kinds={"os.listxattr(_, follow_symlinks=_)": objs, **ERR(1, 95, 61, 22, 13, 5)})
case("_copyxattr0", lambda: objs(), fn=second("_copyxattr"))
case("copystat", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], weight=3, methods={"stat"}, kinds={**B, "_ in os.supports_follow_symlinks": "b", **ERR(95, 5)}, raises=["NotImplementedError"])
case("copy", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], kinds=B)
case("copy2", lambda: [obj(), obj(), o_()], kwonly=["follow_symlinks"], weight=2, kinds=B, globs={"_winapi." + n for n in ("COPY_FILE_ALLOW_DECRYPTED_DESTINATION", "COPY_FILE_COPY_SYMLINK", "ERROR_PRIVILEGE_NOT_HELD", "ERROR_ACCESS_DENIED")})
case("ignore_patterns", objs)


def inner(name, outer, n, **kw):
    """The function that `outer(*args)` makes, called with the first `n` arguments of the case; the rest goes to `outer`"""
    args = kw.pop("args")
    case(name, args, fn=lambda a: (outer(*a[n:]), a[:n]), **kw)
    MAIN[name][3].maker = True


inner("_ignore_patterns", shutil.ignore_patterns, 2, args=lambda: [obj(), obj(), *objs()], kinds={"fnmatch.filter(_, _)": objs})
NAMES = [n for n, v in MAIN.items() for _ in range(v[4])]


def gen_case(rng):
    S.rng = rng
    name = rng.choice(NAMES)
    f, args, kwonly, cfg, _, extra = MAIN[name]
    a = args()
    S.p = rng.choice([0, 0, .05, .15, .3])
    c = dict(mod="textlibs", fn="sh." + name, args=[x if x is LEFT else L.enc(x) for x in a])
    if hasattr(cfg, "maker"):
        f, a = f(a)
    k = len(a) - len(kwonly)
    pos = a[:k]
    while pos and pos[-1] is LEFT:
        pos.pop()
    c["py"] = L.run(cfg, f, pos, {n: x for n, x in zip(kwonly, a[k:]) if x is not LEFT})
    c["tape"] = S.tape
    return c


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
