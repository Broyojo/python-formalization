"""Differential test: Lib/pathlib/__init__.py against lean/PyLean/TextLibs/Pl. See steplib.py for how the functions run.

One case in four compares Pl/Text.lean with PurePosixPath and PureWindowsPath themselves.

Usage: python3 difftest/textlibs_pathlib.py --cases 20000 --seed 1
"""

import pathlib
import types

import common
import steplib as L
from steplib import Cfg, S, X, Mod, T, ob, obj, objs, LEFT

for n, b in [("UnsupportedOperation", "NotImplementedError"), ("URLError", "OSError"), ("IndexError", "LookupError")]:
    L.xclass(n, b)


class Failed:
    """_STAT_RESULT_ERROR: false, and only its identity is used"""
    __bool__ = lambda s: False


FAILED = Failed()
NEW = types.SimpleNamespace(__new__=lambda c: L.step("object.__new__(_)", [c]))
REST = 9
enc0 = L.enc


def enc(x):
    if type(x) is Failed:
        return {"a": [4, T("_STAT_RESULT_ERROR")]}
    if x is NotImplemented:
        return {"a": [4, T("NotImplemented")]}
    if type(x) is types.GeneratorType:
        v = x.gi_frame.f_locals
        it = v[".0"]
        return {"l": [8, T("entries by name" if "name" in x.gi_code.co_names else "entries by path"), [enc0(v["self"]), enc0(it if type(it) is list else it.__reduce__()[1][0])]]}
    return enc0(x)


L.enc = enc
OUT = {"os", "sys", "io", "pwd", "grp", "shutil", "ntpath", "str", "type", "hash", "range", "map", "memoryview", "list", "open", "chain", "_PathParents", "_Info", "_StringGlobber", "_no_recurse_symlinks", "vfsopen", "vfspath",
       "ensure_different_files", "ensure_distinct_paths", "copyfile2", "copyfileobj", "S_ISDIR", "S_ISREG", "S_ISLNK", "S_IMODE", "S_ISBLK", "S_ISCHR", "S_ISFIFO", "S_ISSOCK"}
METHODS = set("""_from_parsed_parts _from_parsed_string _format_parsed_parts _parse_path _parse_pattern _filter_trailing_slash _from_dir_entry _stat _access_time_ns _mod_time_ns _xattrs _posix_permissions _bsd_flags _copy_from
    _copy_from_file _copy_from_file_fallback _copy_from_symlink _delete as_posix with_segments with_name is_absolute indices split join splitdrive splitroot startswith endswith replace lower lstrip rfind copy isabs compile selector stat open read
    write mkdir is_dir is_file is_symlink is_junction unlink joinpath iterdir readlink glob move chmod""".split())
MAIN = {}
rnd = lambda *a: S.rng.choice(a)
pick = lambda *v: lambda: S.rng.choice(v)
maybe = lambda *a: rnd(LEFT, None, obj(), *a)
flag = lambda: rnd(LEFT, True, False, obj())
triple = lambda: (obj(), obj(), obj())
SAME = 7
MODULE = {}


def walk(c):
    for x in c.co_consts:
        if isinstance(x, types.CodeType):
            MODULE.setdefault(x.co_qualname, []).append(x)
            walk(x)


walk(compile(open(pathlib.__file__).read(), pathlib.__file__, "exec"))


def find(name):
    o = getattr(getattr(pathlib, name.split(".")[0]), name.split(".")[1]) if "." in name else getattr(pathlib, name)
    if "." in name:
        o = vars(getattr(pathlib, name.split(".")[0]))[name.split(".")[1]]
    return o.fget if isinstance(o, property) else o.__func__ if isinstance(o, (classmethod, staticmethod)) else o


def case(name, args, fn=None, weight=1, **kw):
    """`args` gives the arguments, LEFT for one that is left out; `kwonly` the names of those by keyword, which are the last"""
    kwonly = kw.pop("kwonly", ())
    kw["globs"] = kw.get("globs", set())
    kw["kinds"] = {".parser": lambda: rnd(ob(SAME), obj()), **kw.get("kinds", {})}
    kw["raises"] = kw.get("raises", ["OSError"]) + ["OSError", "ValueError", "KeyboardInterrupt"]
    kw["methods"] = METHODS - kw.pop("no", set())
    kw["dunder"] = {"__name__", *kw.pop("dunder", ())}
    kw["given"] = {"posixpath": ob(SAME), "_STAT_RESULT_ERROR": FAILED, "object": NEW}
    kw["types"] = {SAME: "posixpath"}
    MAIN[name] = (fn or find(name), args, kwonly, Cfg(pathlib, OUT | kw.pop("outside", set()), **kw), weight)


def twin(name, which, args, **kw):
    """One of two functions of the same name"""
    case(name + (" 2" if which != "only" else ""), args, fn=types.FunctionType(MODULE[name][0 if which == "only" else which], {}, name), **kw)


def drive(g, *args):
    """The consumer of a generator is outside: it takes each value and can throw."""
    def f(*a, **kw):
        it = g(*a, **kw)
        try:
            v = next(it)
            while True:
                try:
                    L.step("yield", [v])
                except L.XBase as e:
                    v = it.throw(e)
                else:
                    v = next(it)
        except StopIteration:
            return None
    f.inner = g
    return f


KEEP = dict(raises=["AttributeError"] * 4)
one = lambda: [obj()]
two = lambda: [obj(), obj()]
follow = dict(kwonly=["follow_symlinks"])
fol = lambda: [obj(), flag()]
P = "PurePath."
case("_PathParents.__init__", two)
case("_PathParents.__len__", one)
case("_PathParents.__getitem__", two, weight=2, kinds={"_.indices(_)": lambda: (0, 5, 1), "range(_, _, _)": objs})
case("_PathParents.__repr__", one)
case(P + "__new__", lambda: [rnd(pathlib.PurePath, pathlib.PurePath, obj()), *objs(2)])
case(P + "__init__", lambda: [obj(), *objs()], weight=3, odds={"isinstance(_, str)": .8}, raises=["TypeError"], kinds={"._raw_paths": objs})
case(P + "with_segments", lambda: [obj(), *objs()])
case(P + "joinpath", lambda: [obj(), *objs()], star={"with_segments"})
case(P + "__truediv__", two, raises=["TypeError"] * 2)
case(P + "__rtruediv__", two, raises=["TypeError"] * 2)
CLASS = {"__class__"}
case(P + "__reduce__", one, dunder=CLASS, kinds={"._raw_paths": objs})
case(P + "__repr__", one, dunder=CLASS)
case(P + "__bytes__", one)
case(P + "_str_normcase", one, weight=2, **KEEP)
case(P + "__hash__", one, **KEEP)
case(P + "__eq__", two, cmp=None, odds={"isinstance(_, PurePath)": .8, "truth": .7})
case(P + "_parts_normcase", one, **KEEP)
for n in "lt le gt ge".split():
    case(P + f"__{n}__", two, cmp=None, odds={"isinstance(_, PurePath)": .85})
case(P + "__str__", one, weight=2, **KEEP)
case(P + "_format_parsed_parts", lambda: [obj(), obj(), obj(), obj()], weight=2, odds={"truth": .4})
case(P + "_from_parsed_parts", lambda: [obj(), obj(), obj(), obj()])
case(P + "_from_parsed_string", two)
PARSE = {"_.splitroot(_)": triple}
case(P + "_parse_path", two, weight=4, kinds={"_.splitroot(_)": lambda: (obj(), obj(), ob(REST)), "_.split(_)": lambda a: objs() if a[0].n == REST else obj(), "_[_]": pick("?", ".", "?.", "", "srv")}, odds={"truth": .55})
case(P + "_parse_pattern", two, weight=2, kinds={**PARSE, "_.split(_)": objs}, odds={"truth": .3})
case(P + "as_posix", one)
case(P + "_raw_path", one, star={"join"}, kinds={"._raw_paths": objs})
for n in ("drive", "root", "_tail"):
    case(P + n, one, kinds={"_._parse_path(_)": triple}, **KEEP)
case(P + "anchor", one)
case(P + "parts", one, kinds={"._tail": objs})
case(P + "parent", one)
case(P + "parents", one)
case(P + "name", one)
case(P + "with_name", two, weight=3, odds={"truth": .8, "_ in _": .15, "_ == _": .15})
case(P + "with_stem", two)
case(P + "with_suffix", two, weight=2)
NUM = {"_.rfind(_)": "n"}
INT = {"_.rfind(_)": [-1, -1, 0, 1, 2]}
case(P + "stem", one, kinds=NUM, ints=INT)
case(P + "suffix", one, kinds=NUM, ints=INT)
case(P + "suffixes", one, kinds={"_[_:]": objs})
case(P + "relative_to", lambda: [obj(), obj(), rnd(LEFT, True, True, False, obj())], kwonly=["walk_up"], weight=4, odds={"_ == _": .15, "_ in _": .15}, kinds={"_[_:]": objs})
case(P + "is_relative_to", two, cmp=None)
case(P + "is_absolute", one, kinds={"._raw_paths": objs})
case(P + "as_uri", one, weight=2, odds={"truth": .7, "_ == _": .7}, ints={"len(_)": [0, 1, 2, 2, 2, 3]})
case(P + "full_match", lambda: [obj(), obj(), maybe(True, False)], kwonly=["case_sensitive"], weight=2, kinds={"_(_)": pick(None, ob(1))})
case(P + "match", lambda: [obj(), obj(), maybe(True, False)], kwonly=["case_sensitive"], weight=3, kinds={"_(_)": lambda: rnd(None, obj(), obj(), obj()), "_[::-1]": objs})
STATS = {"._stat_result": lambda: rnd(None, FAILED, obj()), "._lstat_result": lambda: rnd(None, FAILED, obj()), "._entry": lambda: S.entry}
I = "_Info."
case(I + "__init__", lambda: [obj(), obj(), rnd(LEFT, obj())])
case(I + "__repr__", one)
case(I + "_stat", fol, weight=3, kinds=STATS, **follow)
case(I + "exists", fol, weight=3, kinds=STATS, **follow)
case(I + "is_dir", fol, weight=3, kinds=STATS, **follow)
case(I + "is_file", fol, weight=3, kinds=STATS, **follow)
case(I + "is_symlink", one, weight=2, kinds=STATS)
for n in "_posix_permissions _file_id _access_time_ns _mod_time_ns".split():
    case(I + n, fol, **follow)
twin(I + "_bsd_flags", "only", lambda: [obj(), rnd(True, False, obj())], **follow)
ERRNO = {".errno": pick(1, 95, 61, 22, 13, 5, 18, 2, 18)}
case(I + "_xattrs", fol, weight=2, kinds={"os.listxattr(_, follow_symlinks=_)": objs, **ERRNO}, **follow)
case("_copy_info", fol and (lambda: [obj(), obj(), flag()]), weight=8, kinds=ERRNO, raises=["NotImplementedError", "NotImplementedError", "OSError", "UnsupportedOperation"], items={"next": lambda: (obj(), obj())},
     odds={n: .8 for n in ["_ in os.supports_follow_symlinks", "hasattr(os, 'setxattr')", "hasattr(os, 'chflags')", *(f"hasattr(_, '{x}')" for x in "_access_time_ns _mod_time_ns _xattrs _posix_permissions _bsd_flags".split())]})
Q = "Path."
case(Q + "__new__", lambda: [rnd(pathlib.Path, pathlib.Path, obj()), *objs(2)])
case(Q + "info", one, **KEEP)
for n in "stat exists is_dir is_file".split():
    case(Q + n, fol, weight=1 + n.startswith("is"), **follow)
for n in "lstat is_mount is_symlink is_junction is_block_device is_char_device is_fifo is_socket".split():
    case(Q + n, one)
case(Q + "samefile", two, weight=2, cmp=None, raises=["AttributeError"] * 3)
case(Q + "open", lambda: [obj(), *[rnd(LEFT, obj()) for _ in range(5)]])
case(Q + "read_bytes", one)
case(Q + "read_text", lambda: [obj(), *[rnd(LEFT, obj()) for _ in range(3)]])
case(Q + "write_bytes", two)
case(Q + "write_text", lambda: [obj(), obj(), *[rnd(LEFT, obj()) for _ in range(3)]], odds={"isinstance(_, str)": .8}, dunder=CLASS)
case(Q + "_filter_trailing_slash", two, fn=drive(find(Q + "_filter_trailing_slash")), weight=2, ints={"len(_)": [0, 1, 1, 2, 3]})
case(Q + "_from_dir_entry", lambda: [obj(), obj(), obj()])
case(Q + "iterdir", one, kinds={"list(_)": objs})
for i, n in enumerate(("name", "path")):
    code = MODULE[Q + "iterdir.<locals>.<genexpr>"][i]
    assert n in code.co_names
    case(f"entries by {n}", two, fn=(code, "genexpr"))
case(Q + "glob", lambda: [obj(), obj(), maybe(True, False), flag()], kwonly=["case_sensitive", "recurse_symlinks"], weight=4)
case(Q + "rglob", lambda: [obj(), obj(), maybe(True, False), flag()], kwonly=["case_sensitive", "recurse_symlinks"])
case(Q + "walk", lambda: [obj(), flag(), maybe(), flag()], fn=drive(find(Q + "walk")), weight=2, items={"next": triple})
case(Q + "absolute", one, weight=4, kinds={"os.path.splitroot(_)": triple, "_.split(_)": objs, "._tail": objs}, odds={"truth": .4})
case(Q + "cwd", one)
case(Q + "resolve", lambda: [obj(), flag()])
for n in ("owner", "group"):
    case(Q + n, fol, **follow)
for n in ("owner", "group", "readlink", "symlink_to", "hardlink_to"):
    twin(Q + n, 1, lambda n=n: {"owner": [obj(), obj()], "group": [obj(), obj()], "readlink": [obj()], "symlink_to": [obj(), obj(), obj()], "hardlink_to": [obj(), obj()]}[n], kwonly=["follow_symlinks"] if n in ("owner", "group") else [])
case(Q + "readlink", one)
case(Q + "touch", lambda: [obj(), rnd(LEFT, obj()), flag()], weight=2)
case(Q + "mkdir", lambda: [obj(), rnd(LEFT, obj()), rnd(True, True, flag()), flag(), maybe()], kwonly=["parent_mode"], weight=5, raises=["FileNotFoundError"] * 3 + ["FileExistsError"] * 3, odds={"_ == _": .2})
case(Q + "chmod", lambda: [obj(), obj(), flag()], **follow)
case(Q + "lchmod", two)
case(Q + "unlink", fol, raises=["FileNotFoundError"] * 3)
case(Q + "rmdir", one)
case(Q + "_delete", one)
case(Q + "rename", two)
case(Q + "replace", two)
KW = lambda: [(n, obj()) for n in S.rng.sample(["follow_symlinks", "preserve_metadata", "other"], S.rng.randrange(4))]
kwfn = lambda f: (f, "kwargs")
case(Q + "copy", lambda: [obj(), obj(), KW()], fn=kwfn(find(Q + "copy")), weight=2)
case(Q + "copy_into", lambda: [obj(), obj(), KW()], fn=kwfn(find(Q + "copy_into")), weight=2)
case(Q + "_copy_from", lambda: [obj(), obj(), flag(), flag()], weight=4)
case(Q + "_copy_from_file", lambda: [obj(), obj(), flag()], weight=2)
twin(Q + "_copy_from_file", 1, lambda: [obj(), obj(), rnd(True, False, obj())], raises=["TypeError"] * 3)
case(Q + "_copy_from_symlink", lambda: [obj(), obj(), flag()])
twin(Q + "_copy_from_symlink", 0, lambda: [obj(), obj(), rnd(True, False, obj())])
case(Q + "move", two, weight=4, kinds={".errno": pick(18, 18, 5, 2)}, raises=["TypeError", "OSError", "OSError", "PermissionError"])
case(Q + "move_into", two)
case(Q + "symlink_to", lambda: [obj(), obj(), flag()])
case(Q + "hardlink_to", two)
case(Q + "expanduser", one, weight=3, odds={"truth": .5, "_ == _": .6}, kinds={"_._parse_path(_)": triple})
case(Q + "home", one)
case(Q + "as_uri", one)
case(Q + "from_uri", two, weight=2, raises=["URLError"] * 3)
twin("PosixPath.__new__", "only", lambda: [obj(), *objs(2)])
twin("WindowsPath.__new__", "only", lambda: [obj(), *objs(2)])
# a method of the path that is passed on, not called
MAIN[Q + "glob"][3].methods -= {"_from_parsed_string"}

NAMES = [n for n, v in MAIN.items() for _ in range(v[4])]


def bound(f, a, kwonly):
    """The arguments by position and by keyword, without those that are left out"""
    k = len(a) - len(kwonly)
    pos = a[:k]
    while pos and pos[-1] is LEFT:
        pos.pop()
    kw = {n: x for n, x in zip(kwonly, a[k:]) if x is not LEFT}
    i = next((i for i, x in enumerate(pos) if x is LEFT), None)
    if i is not None:
        kw = {n: x for n, x in zip([*f.__code__.co_varnames[i:k], *kwonly], a[i:]) if x is not LEFT}
        pos = pos[:i]
    return pos, kw


def gen_case(rng, name=None, p=None):
    S.rng = rng
    S.entry = rnd(None, None, obj())
    name = name or rng.choice(NAMES)
    f, args, kwonly, cfg, _ = MAIN[name]
    S.cfg = cfg
    a = args()
    S.p = rng.choice([0, 0, .05, .15, .3]) if p is None else p
    c = dict(mod="textlibs", fn="pl." + name, args=[x if x is LEFT else enc(x) for x in a])
    bind0 = L.bind
    if hasattr(f, "inner"):
        pos, kw = bound(f.inner, a, kwonly)
        L.bind = lambda g, cfg: (lambda r: (drive(r[0]), r[1]))(bind0(f.inner, cfg))
    elif isinstance(f, tuple) and f[1] == "genexpr":
        pos, kw = [a[1]], {}
        g = types.FunctionType(f[0], {}, "genexpr", None, (types.CellType(a[0]),))
        L.bind = lambda _, cfg: (lambda r: (drive(r[0]), r[1]))(bind0(g, cfg))
    elif isinstance(f, tuple):
        f, pos, kw = f[0], a[:2], dict(a[2])
    else:
        pos, kw = bound(f, a, kwonly)
    try:
        c["py"] = L.run(cfg, f, pos, kw)
    finally:
        L.bind = bind0
    c["tape"] = S.tape
    return c


PIECES = ["", ".", "..", "...", "a", "b", "A", "a.b", ".a", "a.", "..a.b", "c:", "C:", "é", " ", "?", "UNC", "unc", "x.tar.gz", "server", "a:b", ":", "1:"]


def text(rng, w):
    s = "".join(rng.choice(["", "", "/", "/", "//", "///", *(["\\", "\\", "\\\\", "//?/", "\\\\?\\UNC\\", "//./", "c:", "D:/"] if w else ["\\"])]) + rng.choice(PIECES) for _ in range(rng.randrange(6)))
    return s + rng.choice(["", "", "", "/", "/."])


def attempt(f):
    try:
        return f()
    except ValueError:
        return None


def text_case(rng):
    w = rng.random() < .5
    C = pathlib.PureWindowsPath if w else pathlib.PurePosixPath
    a = text(rng, w)
    b = rng.choice([text(rng, w), rng.choice(PIECES), "." + rng.choice(PIECES), a + "/" + text(rng, w), a.rsplit("/", 1)[0]])
    if rng.random() < .3:
        a, b = b, a
    p, q = C(a), C(b)
    J = lambda p: [T(p.drive), T(p.root), [T(x) for x in p._tail]]
    O = lambda p: None if p is None else [J(p), T(str(p))]
    r = [J(p), T(str(p)), [T(x) for x in p.parts], O(p.parent), T(p.name), T(p.stem), T(p.suffix), [T(str(x)) for x in p.parents], O(attempt(lambda: p.with_name(b))), O(attempt(lambda: p.with_suffix(b))), J(p / b),
         None if w else O(attempt(lambda: p.relative_to(q))), None if w else [T(x) for x in p._parts_normcase], None if w else p < q, None if w else p == q]
    return dict(mod="textlibs", fn="pl.text", w=w, a=T(a), b=T(b), py={"ok": r})


if __name__ == "__main__":
    common.main(lambda rng: text_case(rng) if rng.random() < .25 else gen_case(rng), lambda c: c["py"])
