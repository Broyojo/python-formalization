"""Differential test of the other functions of Lib/site.py: the paths, the .pth and .start files, readline, _venv, main and _script.

    python3 difftest/textlibs_sitestart.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_site.py. sys, os, io, locale, pkgutil, atexit, the imports, exec, print and the other functions of the module are calls of the outside while a function runs: no file is read, nothing is imported
or executed, and nothing of the interpreter is changed.
"""

import builtins
import io
import site as S
import sys
import types

import common
import textlibs_site as S1
from textlibs_site import F, K, NS, Q, U, V, Deaf, Loose, Mod, Patch, X, boolish, deep, flt, known, meth, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
ST = S.StartupState
before = U.val
CODE = next(c for c in S.register_readline.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == "write_history")


class Raw(bytes):
    """Bytes whose decode() is written down, with its own answer"""

    def decode(self, enc):
        return self.w.real("bytes.decode", lambda b, e: bytes(b).decode(e), self, enc)


class Known(set):
    """The set of the body, with its members as they came"""

    def __init__(self, *a):
        super().__init__(*a)
        self.order = []

    def add(self, v):
        n = len(self)
        super().add(v)
        if len(self) > n:
            self.order.append(v)


class Cont(X):
    """An object whose `in`, [], []= and & are asked"""
    __contains__ = lambda self, x: self.w.call("in", (x, self), {}, boolish)
    __getitem__ = lambda self, k: self.w.call("[]", (self, k))
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v))
    __and__ = lambda self, v: self.w.call("&", (self, v), {}, boolish)
    __ne__, __hash__ = Q.sided("!="), object.__hash__
    __iadd__ = lambda self, v: self.w.call("+=", (self, v))


class Path(Q.Held):
    """sys.path as a real list, whose changes and `in` are asked"""
    __contains__ = Cont.__contains__

    def __getitem__(self, k):
        l = super().__getitem__(k)
        U.NEW[id(l)] = len(self.w.log), 0, l       # the copy, by the moment when it is made
        return l


class Texts(V.Texts):
    """A text of a subclass whose truth is asked"""
    __bool__ = X.__bool__


class File(X):
    def __enter__(self):
        return self.w.call("with", (self,), {}, self.w.inside)

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None, False]))


Cont.__name__ = File.__name__ = "AnObject"
Path.__name__ = "list"


def val(x):
    if type(x) is types.FunctionType and x.__code__ is CODE:
        held = dict(zip(CODE.co_freevars, x.__closure__))
        return [{"m": x.__qualname__}, *(val(held[n].cell_contents) for n in ("readline_module", "history"))]
    if type(x) is Known:
        return {"d": [{"i": U.NEW[id(x)][0]}, {"i": U.NEW[id(x)][1]}, [{"m": "set"}, *map(val, x.order)]]}
    if type(x) is Path:
        return {"d": {"d": [val(v) for v in x]}}
    if type(x) is Raw:
        return before(bytes(x))
    return before(x)


U.val = U.P.val = F.B.val = Q.M.val = val


class World(S1.World):
    inside = some

    def call(self, name, args=(), kw={}, give=None, exc=None):
        for x in args:
            if type(x) is Known:
                U.NEW.setdefault(id(x), (len(self.log), 0, x))
        return super().call(name, args, kw, give, exc)

    def real(self, name, f, *args):
        """The call of a builtin, with its own answer"""
        try:
            v = f(*args)
        except (ValueError, TypeError) as e:
            self.log.append([name, [val(a) for a in args], []])
            self.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], []])
            e.known = True
            raise
        return self.call(name, args, {}, lambda w: v)

    def born(self, x):
        if type(x) is Known:
            U.NEW[id(x)] = len(self.log), 0, x
        if type(x) is tuple and x and type(x[0]) is list:
            self.named(x[0])
        return super().born(x)


U.World = World
r_ = lambda *l: lambda w: (lambda v: v(w) if type(v) is types.FunctionType or isinstance(v, type) and issubclass(v, X) else v)(w.rng.choice(l))
obj = lambda w: Loose(w)


def a_set(w):
    x = Q.a_set(w)
    return Q.GIVEN.setdefault(id(x), x)


name = r_("/a", "/a/b", "é", "", "x", obj, obj, None, lambda w: Texts(w, "te"), 5)
key = r_("/a", "/a", "/b", "/c", "", None, 1, True, 1.0, (1,), X, lambda w: known([]), lambda w: known({}), lambda w: Texts(w, "/a"), a_set)
pair = lambda w: (name(w), key(w))
dirs = r_(*[pair] * 24, lambda w: ("a",), lambda w: (1, 2, 3), None, "ab", X)
listed = lambda one, *more: lambda w: r_(*[lambda w: known([one(w) for _ in range(w.rng.randrange(5))])] * 16, lambda w: tuple(one(w) for _ in range(2)), None, X, *more)(w)
path = lambda w: r_(*[lambda w: U.with_w(Path([w.some() for _ in range(w.rng.randrange(4))]), w)] * 6, *[lambda w: Cont(w, {"append": meth()})] * 3, None if w.rng.random() < .2 else Cont)(w)
cont = lambda *names: lambda w: Cont(w, {n: meth(MADE.get(n, some)) for n in names}) if w.rng.random() < .96 else None
MADE = {"setdefault": lambda w: X(w, {"append": meth()})}
file = r_("/a/x.pth", "/a/x.pth", "x.pth", "/b/é.pth", ".pth", "a.pth.pth", "/a.b/y.pth")
word = r_("import os", "import\tos", "importos", "#c", "", " ", " /x ", "\u3000/é\x1f", "a", " # d", "import", " import x", "from a import b", "a:b", "x" * 30)
line = r_(*[word] * 12, lambda w: Loose(w, {"strip": meth(r_(word, None, lambda w: Loose(w, {"startswith": meth(boolish)}), 5))}), None, b" a ", b"", 5)
lines = listed(line)
entry = r_(*["a.b:c", "é:x", "a b"] * 4, obj, None, 5, lambda w: deep(w))
both = lambda a, b: r_(*[lambda w: (a(w), b(w))] * 20, None, lambda w: (a(w),), "ab")
filed = lambda w: r_(None, *[file] * 5, obj)(w)
CLASS = r_(OSError, ValueError, KeyError, TypeError, RuntimeError)
CONSOLE = lambda w: X(w, {"_error": (lambda w: CLASS(w)) if w.win else r_(*[lambda w: tuple(CLASS(w) for _ in range(w.rng.randrange(3)))] * 8, lambda w: known([ValueError]), None)})
RL = lambda w: X(w, {"backend": r_("editline", "readline", None, X), "parse_and_bind": meth(), "read_init_file": meth(), "get_current_history_length": meth(r_(0, 0, 0, 0, 3, None, X, False)), "read_history_file": meth(), "write_history_file": meth()})
PKG = lambda w: X(w, {"windows_console": CONSOLE, "unix_console": CONSOLE, "readline": RL})
IMPORTS = {"atexit": lambda w: X(w, {"register": meth()}), "readline": r_(*[RL] * 9, None), "rlcompleter": some, "_pyrepl.readline": PKG, "_pyrepl.windows_console": PKG, "_pyrepl.unix_console": PKG}
opt = r_("--user-base", "--user-site", "x", "", X, None, 5)
argv = r_(*[lambda w: known(["/p.py", *(opt(w) for _ in range(w.rng.choice([0, 0, 1, 1, 2, 3])))])] * 12, lambda w: known([w.rng.choice([None, b"a", (1, "a"), 5, "", X(w)])]), lambda w: known([]), ("p", "--user-site"), (), None, "p--user-base", "a", b"ab", b"a", Cont)
SYS = {**S1.SYS, "path": path, "modules": lambda w: X(w, {"values": meth()}), "argv": argv, "executable": some, "prefix": r_("/p", "/p", "/q", None, obj), "exec_prefix": r_("/p", "/q", obj), "base_prefix": some, "base_exec_prefix": some, "version_info": S1.version}
env = r_(*[Cont] * 9, None, "abc", "x__PYVENV_LAUNCHER__", 5)
OS = {**S1.OS, "environ": env, "pathsep": r_(":", ":", ";", "", "é")}
RAWS = [b"", b"a\nb", b"\xef\xbb\xbfimport x\n\n", b"\xff\n", "é\r\n\u2028x".encode(), b"\xef\xbb\xbf", b"a\xc3", b"/x\x0by\x1c\n"]
raw = r_(*[lambda w: U.with_w(Raw(w.rng.choice(RAWS)), w)] * 9, lambda w: X(w, {"decode": meth(r_("a\nb", X, None))}), "a", None)
bit = r_(0, 0, 0, 2, 32768, 32770, 5, -1, -32769, -3, True, None, "x", Cont, lambda w: flt(w, 2.0), 10 ** 4300)
STAT = lambda w: X(w, {n: bit for n in ("st_flags", "st_file_attributes") if w.rng.random() < .3})
cfg = r_("home = /h \n", "HOME=\n", "home=/a=b\n", "Include-System-Site-Packages = TRUE\n", "include-system-site-packages=false\n", "include-system-site-packages = true", "x=1\n", "=\n", "abc\n", "\n", " home\t=\u3000é\n", "\u0130=a")
listing = listed(r_(*["a.pth", "b.pth", ".c.pth", "d.start", ".e.start", "x", ".pth", ".start", "é.pth", "z.start", "a.pthx"] * 2, lambda w: Loose(w, {"endswith": meth(boolish), "startswith": meth(boolish)}), None, b"a.pth"))


def sort(w, it):
    l = tuple(it)
    return w.call("sorted", (l,), {}, r_(*[lambda w: known(sorted(l, key=lambda v: v if type(v) is str else ""))] * 9, lambda w: known([w.some()]), None))


def leave(w, n):
    old, w.bad = w.bad, max(w.bad, w.rng.choice([1, 1, 1, 0]))
    try:
        return w.call("sys.exit", (n,), {}, None, [SystemExit])
    finally:
        w.bad = old


def imported(w):
    def f(n, g=None, l=None, fromlist=(), level=0):
        if n == "_pyrepl.main":
            return NS(CAN_USE_PYREPL=w.call("import", (n, "CAN_USE_PYREPL"), {}, r_(True, True, False, X), MISSING))
        if n == "textwrap":
            w.call("import", (n,))
            return NS(dedent=w.fn("textwrap.dedent"))
        return w.call("import", (n,), {}, IMPORTS[n], MISSING) if n in IMPORTS else S1.IMPORT(n, g, l, fromlist, level)
    return f


MISSING = [ImportError, ModuleNotFoundError, ModuleNotFoundError, OSError]


def execute(w):
    def f(line):
        held = sys._getframe(1).f_locals
        return w.call("exec", (line,), {n: held[n] for n in ("sitedir", "fullname")})
    return f


def limit():
    raise U.P.Shape("a file name that is an object is a limit of the entry: another case is drawn")


def out(w):
    w.read, S1.NOW[0], w.win = Deaf(), w, w.rng.random() < .3
    fn = lambda give=some, exc=None: lambda n: w.fn(n, give, exc)
    lib = NS(**{n: w.fn("os.path." + n, some, [OSError, TypeError, ValueError]) for n in ("abspath", "normcase", "expanduser", "dirname")}, isfile=w.fn("os.path.isfile", boolish, [OSError, StopIteration]), isdir=w.fn("os.path.isdir", boolish),
             exists=w.fn("os.path.exists", boolish, [TypeError, TypeError, OSError]), join=w.fn("os.path.join", r_("/a/x.pth", "é", None, obj, X) if w.op == "venvState" else r_("/a/x.pth", "é", None, lambda w: deep(w))))
    sys_, os_ = Mod(w, "sys", {**SYS, **({"path": lambda w: w.keep(path(w))} if w.op == "mainM" else {})}), Mod(w, "os", {**OS, "name": lambda w: "nt" if w.win else "posix"})
    if w.op == "venvState":
        lib.dirname = w.fn("os.path.dirname", lambda w: w.keep(r_("/p", "/p", "/q", None, obj)(w)), [TypeError])
    if w.op == "execImports":
        ask = lib.dirname
        lib.dirname = lambda f: ask(f) if f is None or isinstance(f, (str, int)) else limit()
    w.keep = lambda v: (setattr(w, "right", v), v)[1]
    os_.__dict__["held"] = dict(path=lib, listdir=w.fn("os.listdir", listing, [OSError]), lstat=w.fn("os.lstat", STAT, [OSError]), getenv=w.fn("os.getenv", r_(None, None, "", "1")))
    sys_.__dict__["held"] = dict(exit=lambda n: leave(w, n))
    w.inside = (lambda w: X(w, {"read": meth(raw)})) if w.op == "readStart" else r_(*[lambda w: known([cfg(w) for _ in range(w.rng.randrange(6))])] * 9, lambda w: (cfg(w), cfg(w)), None)
    names = [(S, "print", w.fn("print")), (S, "sys", sys_), (S, "os", os_), (S, "io", NS(open_code=w.fn("io.open_code", File, [OSError]))), (S, "open", w.fn("open", File, [OSError])), (S, "locale", NS(getencoding=w.fn("locale.getencoding", r_("utf-8", "latin-1", "latin-1", "ascii", None, X)))),
             (S, "exec", execute(w)), (S, "sorted", lambda it: sort(w, it)), (S, "set", w.fn("set", listed(module)) if w.op == "absPaths" else Known), (S, "pkgutil", NS(resolve_name=w.fn("pkgutil.resolve_name", r_(*[lambda w: X(w, {}, some)] * 9, None), [ValueError, ValueError, UnicodeError, KeyError]))),
             (builtins, "__import__", imported(w))]
    for n, give in dict(_trace=None, _print_error=None, _warn=None, _warn_future_us=None, makepath=dirs, _read_pthstart_file=both(r_(None, *[lines] * 5), file), gethistoryfile=name, getuserbase=name, getusersitepackages=name, StartupState=S1.stt, _venv=None, removeduppaths=None, abs_paths=None,
                        check_enableusersite=r_(True, False, None), setquit=None, setcopyright=None, sethelper=None, enablerlcompleter=None, execsitecustomize=None, execusercustomize=None).items():
        if n != w.own:
            names.append((S, n, w.fn(n, give)))
    return Patch(*names)


NAMES = r_("_frozen_importlib", "_frozen_importlib_external", "_frozen_importlib", "zipimport", "", None, X, 5, (1,), lambda w: known([]), lambda w: Texts(w, "_frozen_importlib"), a_set)
LOADER = r_(*[lambda w: X(w, {"__module__": NAMES} if w.rng.random() < .9 else {})] * 8, None)
module = r_(*[lambda w: X(w, {"__loader__": LOADER, "__spec__": lambda w: X(w, {"loader": LOADER}), "__file__": some})] * 9, None, 5)
S1.out = out
fun = S1.fun
entries_ = lambda one: lambda w: r_(*[lambda w: known([one(w) for _ in range(w.rng.randrange(5))])] * 16, lambda w: (one(w), one(w)), None)(w)       # no object whose members are objects: a file name that is an object is a limit of the entry
state = lambda w, gives={}: Cont(w, {"_record_sitedir": meth(r_("/s", "/s", None, X)), "_read_pth_file": meth(), "_read_start_file": meth(), "_processed_sitedirs": cont("add"), "_known_paths": cont("add"), "_path_entries": listed(both(filed, name)) if w.op == "extendPath" else cont("append"),
                                "_importexecs": (lambda w: X(w, {"items": meth(entries_(both(r_(*[file] * 9, "a.start", "pth", ""), listed(entry))))})) if w.op == "execImports" else cont("setdefault"), "_entrypoints": (lambda w: X(w, {"items": meth(listed(both(filed, listed(entry))))})) if w.op == "startPoints" else cont("setdefault"),
                                "addusersitepackages": meth(), "addsitepackages": meth(), "process": meth()})


def record(o, d, process_known_sitedirs=sys):
    return ST._record_sitedir(o, d) if process_known_sitedirs is sys else ST._record_sitedir(o, d, process_known_sitedirs=process_known_sitedirs)


few = (0, 0, 0, .02, .05)
fun("absPaths", lambda: S.abs_paths(), own="abs_paths", weight=3, bad=few)
fun("removeDups", lambda: S.removeduppaths(), own="removeduppaths", weight=3, bad=few)
fun("initInfo", lambda: S._init_pathinfo(), own="_init_pathinfo", weight=3, bad=(0, .05, .15))
fun("readStart", S._read_pthstart_file, name, name, r_(".pth", ".pth", ".start", X, obj, None), weight=6, bad=few)
fun("addDir", lambda o, d, p: ST._addsitedir(o, d, process_known_sitedirs=p), some, boolish, self_=state, weight=3, bad=few)
fun("recordDir", record, some, self_=state, left=("process_known_sitedirs",), some={"process_known_sitedirs": boolish}, weight=4, bad=few)
fun("readPth", ST._read_pth_file, some, some, self_=state, weight=5, bad=few)
fun("readStartFile", ST._read_start_file, some, some, self_=state, weight=2, bad=few)
fun("extendPath", ST._extend_syspath, self_=state, weight=3, bad=few)
fun("execImports", ST._exec_imports, self_=state, weight=4, bad=few)
fun("startPoints", ST._execute_start_entrypoints, self_=state, weight=4, bad=(0, .05, .15))
fun("registerReadline", lambda: S.register_readline(), own="register_readline", weight=8, bad=(0, .03, .1))
fun("writeHistory", lambda m, h: types.FunctionType(CODE, S.__dict__, None, None, tuple(types.CellType({"readline_module": m, "history": h}[n]) for n in CODE.co_freevars))(), RL, some, weight=1, bad=(0, .5))
fun("venvState", S._venv, state, weight=6, bad=few)
fun("mainM", lambda: S.main(), own="main", weight=3, bad=few)
fun("scriptMain", lambda: S._script(), own="_script", weight=6, bad=few)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    while True:
        try:
            return Q.gen_case(r)
        except U.P.Shape:
            pass

if __name__ == "__main__":
    common.main(gen_case, U.run_python)
