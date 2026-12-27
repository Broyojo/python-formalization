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

OUT = {"os", "sys", "stat", "posix", "fnmatch", "nt", "_winapi", "open", "bytearray", "memoryview", "set", "tarfile", "zipfile", "list", "type", "sorted", "callable", "int", "warnings", "collections"}
FLAGS = {"_USE_CP_SENDFILE", "_USE_CP_COPY_FILE_RANGE", "_HAS_FCOPYFILE", "_WINDOWS"}
MAIN = {}
pick = lambda *v: lambda: S.rng.choice(v)
rnd = lambda *a: S.rng.choice(a)
o_ = lambda: S.rng.choice([LEFT, True, False, obj()])


def case(name, args, fn=None, weight=1, extra=lambda c: None, **kw):
    """`args` gives the arguments, LEFT for one that is left out; `kwonly` the names of those by keyword, which are the last"""
    kwonly = kw.pop("kwonly", ())
    kw["globs"] = kw.get("globs", set())
    kw["kinds"] = {**{g: "b" for g in FLAGS}, **kw.get("kinds", {})}
    kw["raises"] = kw.get("raises", ["OSError"]) + ["OSError", "ValueError", "KeyboardInterrupt"]
    MAIN[name] = (fn or getattr(shutil, name), args, kwonly, Cfg(shutil, set(kw.pop("outside", OUT)), **kw), weight, extra)




def second(name, which=-1):
    """One of two functions of the same name, that which this platform does not have"""
    code = compile(open(shutil.__file__).read(), shutil.__file__, "exec")
    found = []

    def walk(c):
        for x in c.co_consts:
            if isinstance(x, types.CodeType):
                found.append(x) if x.co_name == name else walk(x)
    walk(code)
    return types.FunctionType(found[which], {}, name)


ERR = lambda *a: {".errno": pick(*a)}
FD = {"fileno"}
case("_fastcopy_fcopyfile", lambda: [obj(), obj(), obj()], methods=FD, kinds=ERR(22, 95, 5))
case("_determine_linux_fastcopy_blocksize", lambda: [obj()], attrs={"st_size": "_.st_size"}, globs={"sys.maxsize"}, kinds={"_.st_size": "n", "sys.maxsize": "n"},
     ints={"_.st_size": [0, 1, 2**23 - 1, 2**23, 2**23 + 1, 2**27, 2**30 - 1, 2**30, 2**30 + 1, 2**40, -1], "sys.maxsize": [2**31 - 1, 2**32 - 1, 2**32, 2**63 - 1]})
LINUX = dict(methods=FD, consts={"os.SEEK_CUR": 1}, stores={"_USE_CP_SENDFILE": False}, ints={"os.lseek(_, _, _)": [0, 0, 3]})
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


def closure(f, name, which=0, **cells):
    """A function inside of `f`, with these values for its free variables"""
    code = [c for c in f.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == name][which]
    return types.FunctionType(code, {}, name, None, tuple(types.CellType(cells[v]) for v in code.co_freevars))


def inner(name, outer, n, **kw):
    """The function that `outer(*args)` makes, called with the first `n` arguments of the case, and the rest for `outer`; or the first for `outer` and the others for the function"""
    args = kw.pop("args")
    case(name, args, fn=(lambda a: (outer(*a[:1]), a[1:])) if isinstance(n, slice) else lambda a: (outer(*a[n:]), a[:n]), **kw)
    MAIN[name][3].maker = True


inner("_ignore_patterns", shutil.ignore_patterns, 2, args=lambda: [obj(), obj(), *objs()], kinds={"fnmatch.filter(_, _)": objs})
LINKS = {"_.is_symlink()": pick(True, True, False), "_.is_dir()": pick(True, False), "_.is_dir(follow_symlinks=_)": pick(True, False), "os.path.samestat(_, _)": pick(True, True, True, False)}
maybe = lambda *a: rnd(LEFT, None, obj(), *a)
copier = lambda: rnd(Mod("copy2"), Mod("copy"), obj())
errs = lambda: tuple([[obj() for _ in range(rnd(0, 1, 2))]])
case("_copytree", lambda: [objs(), obj(), obj(), rnd(True, False, obj()), rnd(None, obj()), copier(), rnd(True, False, obj()), rnd(True, False)], weight=6, methods={"is_symlink", "stat", "is_dir"},
     kinds={**B, **LINKS, ".args": errs, "getattr(_, 'winerror', None)": pick(None, 5)}, odds={"_ in _": .2}, globs={"stat.IO_REPARSE_TAG_MOUNT_POINT"}, raises=["Error", "Error"])
case("copytree", lambda: [obj(), obj(), rnd(LEFT, True), LEFT, LEFT, LEFT, LEFT])
REPARSE = {"stat.FILE_ATTRIBUTE_REPARSE_POINT", "stat.IO_REPARSE_TAG_MOUNT_POINT"}
case("_rmtree_islink", lambda: [obj()])
case("_rmtree_islink0", lambda: [obj()], fn=second("_rmtree_islink", 0), globs=REPARSE)
inner("onerror", lambda x: closure(shutil._rmtree_unsafe, "onerror", 0, onexc=x), 1, args=lambda: [obj(), obj()])
case("_rmtree_unsafe", lambda: [obj(), rnd(None, None, None, obj()), obj()], weight=4, kinds={**B, "_rmtree_islink(_)": pick(False, False, False, True)}, globs={"os._walk_symlinks_as_files"}, raises=["FileNotFoundError"],
     items={"next": lambda: (obj(), objs(3), objs(3))}, names={685: "onerror"})
case("_rmtree_safe_fd", lambda: [obj(), rnd(None, obj()), obj()], weight=8, methods={"stat", "is_dir"}, kinds={**B, **LINKS, "list(_)": lambda: objs(3)}, raises=["FileNotFoundError"], real={"_rmtree_safe_fd_step"})
EXC = {835: "onexc: pass", 838: "onexc: raise", 842: "onexc: raise", 846: "onexc: onerror", 856: "onexc: onexc"}
flag = lambda: rnd(LEFT, True, False, obj())
case("rmtree", lambda: [obj(), flag(), maybe(), maybe(), maybe(), flag()], kwonly=["onexc", "dir_fd", "_onexc_kwargs"], names=EXC)
case("onexc: pass", objs, fn=closure(shutil.rmtree, "onexc", 0))
case("onexc: raise", objs, fn=closure(shutil.rmtree, "onexc", 1), active=True)
case("onexc: raise 2", objs, fn=closure(shutil.rmtree, "onexc", 2), active=True)
inner("onexc: onerror", lambda x: closure(shutil.rmtree, "onexc", 3, onerror=x), slice(1, None), args=lambda: [obj(), *[rnd(None, obj()) for _ in range(rnd(3, 3, 3, 0, 1, 2, 4))]])
MAIN["onexc: onerror"][3].outside |= {"type"}
inner("onexc: onexc", lambda x: closure(shutil.rmtree, "onexc", 4, _onexc=x), slice(1, None), args=lambda: [obj(), obj(), obj(), obj()])
case("_basename", lambda: [obj()], methods={"rstrip"}, globs={"os.path.sep", "os.path.altsep"}, kinds={"os.path.altsep": pick(None, "/", "")})
case("move", lambda: [obj(), obj(), rnd(LEFT, obj())], weight=5, kinds={**B, "_destinsrc(_, _)": pick(True, False, False), "_is_immutable(_)": pick(True, False, False), "os.access(_, _)": pick(True, False), "os.listdir(_)": objs})
case("_destinsrc", lambda: [obj(), obj()], methods={"endswith", "startswith"}, globs={"os.path.sep"})
case("_is_immutable", lambda: [obj()], globs={"stat.UF_IMMUTABLE", "stat.SF_IMMUTABLE"})
for n in "ug":
    case(f"_get_{n}id", lambda: [rnd(None, obj(), obj())], kinds={f"get{'gr' if n == 'g' else 'pw'}nam(_)": lambda: rnd(None, obj(), obj())}, raises=["ImportError", "KeyError", "ModuleNotFoundError"])
LOG = {"info", "debug", "write", "add", "close", "extractall", "endswith", "split", "upper", "rstrip", "fileno"}
SUP = {f"_{x}_SUPPORTED" for x in ("ZLIB", "BZ2", "LZMA", "ZSTD")}
none = lambda: rnd(None, obj())
case("_make_tarball", lambda: [obj(), obj(), rnd(None, "", obj(), "gzip", "bzip2", "xz", "zst"), 0, rnd(0, 0, 1, obj()), none(), none(), none(), none()], weight=3, methods=LOG, globs=SUP, kinds={**{x: "b" for x in SUP}, **B}, odds={x: .8 for x in SUP})
inner("_set_uid_gid", lambda a, b, c, d: closure(shutil._make_tarball, "_set_uid_gid", gid=a, group=b, owner=c, uid=d), 1, args=lambda: [obj(), none(), obj(), obj(), none()])
case("_make_zipfile", lambda: [obj(), obj(), 0, rnd(0, 0, 0, 1, obj()), none(), None, None, none()], weight=3, methods=LOG, globs={"os.curdir"}, kinds={**B, "sorted(_)": objs, "os.path.isfile(_)": pick(True, False)}, items={"next": lambda: (obj(), obj(), objs(3))})
TABLES = {t: Mod(t) for t in ("_ARCHIVE_FORMATS", "_UNPACK_FORMATS")}
names = lambda: S.rng.sample(["", "a", "ab", "b", "zip", "tar", "\u00e9"], S.rng.randrange(6))
ITEMS = {t + ".items()": lambda: [(n, obj()) for n in names()] for t in TABLES}
for f in ("get_archive_formats", "get_unpack_formats"):
    case(f, list, given=TABLES, kinds=ITEMS)
pairs = lambda: [(rnd("a", "b", "dry_run", "compress"), obj()) for _ in range(rnd(0, 1, 2, 3))]
case("register_archive_format", lambda: [obj(), obj(), rnd(LEFT, None, [], pairs(), [(1, 2, 3)], (obj(), (1, 2))), rnd(LEFT, obj())], given=TABLES, odds={"isinstance(_, (tuple, list))": .85}, weight=2)
for f in ("unregister_archive_format", "unregister_unpack_format"):
    case(f, lambda: [obj()], given=TABLES)
FIELD = lambda: S.rng.choice([obj, pairs])()
case("make_archive", lambda: [obj(), obj(), maybe(), maybe(), LEFT, rnd(LEFT, 1, obj()), maybe(), maybe(), maybe()], weight=6, given=TABLES, methods=LOG, globs={"os.curdir"}, kinds={**B, "stat.S_ISDIR(_)": pick(True, True, True, False), "_[_]": lambda a: pairs() if a[1] else obj()}, raises=["KeyError"])
EXT = {**ITEMS, "_[_]": lambda: S.rng.sample([".a", ".b", ".c", ".d"], S.rng.randrange(3))}
case("_check_unpack_options", lambda: [S.rng.sample([".a", ".b", ".e", ".f", ".g"], S.rng.randrange(4)), obj(), obj()], given=TABLES, kinds=EXT)
case("register_unpack_format", lambda: [obj(), obj(), obj(), rnd(LEFT, None, obj()), rnd(LEFT, obj())], given=TABLES)
case("_ensure_directory", lambda: [obj()])
case("_unpack_zipfile", lambda: [obj(), obj()], methods=LOG)
case("_unpack_tarfile", lambda: [obj(), obj(), maybe()], kwonly=["filter"], methods=LOG, raises=["tarfile.TarError"])
case("_find_unpack_format", lambda: [obj()], given=TABLES, kinds={**EXT, "_.endswith(_)": pick(True, False, False)}, methods=LOG)
case("unpack_archive", lambda: [obj(), maybe(), maybe(), maybe()], kwonly=["filter"], weight=3, given=TABLES, raises=["KeyError"], kinds={"_[_]": lambda a: pairs() if a[1] == 2 else obj(), "_find_unpack_format(_)": lambda: rnd(None, obj(), obj())})
STATVFS = {f: "_." + f for f in ("f_bavail", "f_frsize", "f_blocks", "f_bfree")}
case("disk_usage", lambda: [obj()], attrs=STATVFS, kinds={v: "n" for v in STATVFS.values()}, ints={v: [0, 1, 4096, 10**6, 2**63, 2**64 - 1] for v in STATVFS.values()}, outside=OUT | {"_ntuple_diskusage"})
case("chown", lambda: [obj(), maybe(), maybe(), maybe(), o_()], kwonly=["dir_fd", "follow_symlinks"], weight=2, kinds={"_get_uid(_)": none, "_get_gid(_)": none})
case("get_terminal_size", lambda: [rnd(LEFT, obj())], weight=3, methods=LOG, globs={"sys.__stdout__"}, kinds={"int(_)": "n", ".columns": lambda: rnd(0, 7, obj()), ".lines": lambda: rnd(0, 7, obj())}, ints={"int(_)": [0, -1, 1, 80]}, raises=["KeyError", "AttributeError"])
case("_access_check", lambda: [obj(), obj()])
case("_win_path_needs_curdir", lambda: [obj(), obj()])
SEEN = lambda: rnd(obj(), "x", "y")
case("which", lambda: [obj(), rnd(LEFT, obj()), maybe()], weight=8, methods=LOG, globs={"os.defpath", "os.pathsep", "os.curdir", "_WIN_DEFAULT_PATHEXT"}, odds={"truth": .5}, raises=["AttributeError"],
     kinds={"os.path.split(_)": lambda: (rnd("", "", "", obj()), obj()), "_.split(_)": objs, "_access_check(_, _)": pick(False, False, False, True), "os.environ.get(_, _)": none, "os.path.normcase(_)": SEEN})
MAIN["which"][3].outside.discard("set")
case("__getattr__", lambda: [rnd("ExecError", "ExecError", obj())], globs={"warnings._DEPRECATED_MSG"})


NAMES = [n for n, v in MAIN.items() for _ in range(v[4])]


def gen_case(rng):
    S.rng = rng
    name = rng.choice(NAMES)
    f, args, kwonly, cfg, _, extra = MAIN[name]
    a = args()
    S.p = rng.choice([0, 0, .05, .15, .3])
    c = dict(mod="textlibs", fn="sh." + name.removesuffix(" 2"), args=[x if x is LEFT else L.enc(x) for x in a])
    if hasattr(cfg, "maker"):
        f, a = f(a)
    k = len(a) - len(kwonly)
    pos = a[:k]
    while pos and pos[-1] is LEFT:
        pos.pop()
    kw = {n: x for n, x in zip(kwonly, a[k:]) if x is not LEFT}
    i = next((i for i, x in enumerate(pos) if x is LEFT), None)
    if i is not None:
        kw = {n: x for n, x in zip([*f.__code__.co_varnames[i:k], *kwonly], a[i:]) if x is not LEFT}
        pos = pos[:i]
    c["py"] = L.run(cfg, f, pos, kw)
    c["tape"] = S.tape
    return c


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
