"""Differential test of functions of Lib/site.py.

    python3 difftest/textlibs_site.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_wsgivalid.py. os, sys, builtins, warnings, traceback, _sitebuiltins and the other functions of the module are calls of the outside while a function runs, so no directory is read, no
module is imported and nothing of the interpreter is changed. What a function sets of the globals of the module is read behind it and put back.
"""

import builtins
import site as S
import sys
import types

import common
import textlibs_wsgivalid as V
from textlibs_wsgivalid import F, K, NS, Q, U, Deaf, Loose, Patch, X, boolish, deep, flt, known, meth, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
P, Named = U.P, F.Named
for l in (P.EXC, U.ERR):      # an ImportError here is one whose name is asked
    l[:] = [e for e in l if not issubclass(e, ImportError)]
before = U.val
GLOBALS = ("USER_BASE", "USER_SITE", "ENABLE_USER_SITE", "PREFIXES")
NOW = [None]


def val(x):
    if type(x) is set and id(x) in U.NEW:
        return {"d": [{"i": U.NEW[id(x)][0]}, {"i": U.NEW[id(x)][1]}, [{"m": "set"}]]}
    if type(x) is dict and id(x) in U.NEW:
        return {"d": [{"i": U.NEW[id(x)][0]}, {"i": U.NEW[id(x)][1]}, before(dict(x))]}
    if type(x) is types.FunctionType and x.__module__ == "site":
        return {"m": x.__name__}
    return before(x)


U.val = U.P.val = F.B.val = Q.M.val = val


class World(V.World):
    def call(self, name, args=(), kw={}, give=None, exc=None):
        for x in args:
            if type(x) in (set, dict) and id(x) not in Q.GIVEN:
                U.NEW.setdefault(id(x), (len(self.log), 0, x))
        made = [x for x in args if type(x) is list and id(x) not in Q.GIVEN and id(x) not in U.NEW and id(x) not in self.mine]
        U.NEW.update((id(x), (len(self.log), k, x)) for k, x in enumerate(made))        # the lists that the body made for this call, by their places
        return super().call(name, args, kw, give, exc)


U.World = World


class Mod(Named):
    """A module of which some names are functions of the outside; each other attribute is asked."""

    def __getattribute__(self, n):
        held = object.__getattribute__(self, "__dict__").get("held", {})
        return held[n] if n in held else super().__getattribute__(n)


class Texts(K.Texts):
    """A text of a subclass whose truth is asked"""
    __bool__ = X.__bool__


Mod.__name__ = "AnObject"
Missing = type("ImportError", (ImportError,), {"__module__": "builtins", "name": property(lambda e: NOW[0].call("exc.name", (e,), {}, lambda w: w.rng.choice(["sitecustomize", "usercustomize", None, "x", w.some()])))})
low = lambda w: w.rng.choice([*["Python"] * 5, "\u0130x", "", None, 5, Loose(w, {"lower": meth(lambda w: w.rng.choice(["p", None, Loose(w), b"p", (1,)]))})])
version = lambda w: w.rng.choice([(3, 15, 2, "final", 0), (3, 15, 0, "alpha", 1), (3, 20, 0, "alpha", 1), (3, 20, 0, "beta", 1), (3, 21, 0, "alpha", 0), (4, 0, 0, "alpha", 0), (2, 99, 0, "final", 0), (3, 18, 0, "candidate", 1), (3, 20, 0, None, 1)])
short = lambda w: w.rng.choice([(), (3,), (4,), (2,), (3, 15), (3, 20), (3, 20), (3, 21), (3, 20, 0), (3, 20, 0), (3, 18, 1), (3, 20, 0, X(w)), (3, 20, 0, X(w), 5), (3, 20, 0, b"alpha")])       # a version of fewer members, or with another one in the place of the release level
flags = lambda w: Named(w, "flags", {n: boolish for n in ("verbose", "no_user_site", "ignore_environment", "isolated")})
SYS = {"flags": flags, "version_info": lambda w: short(w) if w.op == "warnFuture" and w.rng.random() < .5 else version(w), "platform": lambda w: w.rng.choice(["linux", "win32", "darwin", "darwin", "darwin", "ios", "emscripten", "wasi", "tvos", "vxworks", "watchos", ""]), "_framework": lambda w: w.rng.choice(["", "Python", None, X(w)]), "winver": lambda w: w.rng.choice(["3.15", "3.15-32", "..", ""]),
       "abiflags": lambda w: w.rng.choice(["", "t", "td", "d", "T", None, X(w), 5]), "platlibdir": lambda w: w.rng.choice(["lib", "lib64", "", X(w), None]), "copyright": some, "_stdlib_dir": lambda w: w.rng.choice([None, "", "/a", X(w)]), "stderr": lambda w: w.rng.choice([X(w, {"write": meth()})] * 9 + [None]), "excepthook": lambda w: w.rng.choice([Q.W.Told(w)] * 9 + [None])}
ID = meth(lambda w: w.rng.choice([0, 0, 501, None]))
EID = meth(lambda w: w.rng.choice([0, 0, 501, X(w), None]))     # the left side of !=
OS = {"name": lambda w: w.rng.choice(["posix", "posix", "nt", "nt", "java"]), "sep": lambda w: w.rng.choice(["/", "/", "/", "\\", ":"]), "getuid": ID, "geteuid": EID, "getgid": ID, "getegid": EID, "__file__": some, "pardir": lambda w: w.rng.choice(["..", X(w)]), "curdir": lambda w: w.rng.choice([".", X(w)])}


def out(w):
    w.read, NOW[0] = Deaf(), w
    path = NS(**{n: w.fn("os.path." + n, some, [OSError, TypeError, ValueError]) for n in ("join", "abspath", "normcase", "isdir", "expanduser", "dirname")})
    sys_, os_ = Mod(w, "sys", SYS), Mod(w, "os", OS)
    os_.__dict__["held"] = dict(path=path, environ=NS(get=w.fn("os.environ.get", lambda w: w.rng.choice([None, "", "/b", X(w)]))))
    sys_.__dict__["held"] = dict(exc_info=lambda: w.call("sys.exc_info", (), {"sys.exception()": sys.exception()}, lambda w: w.rng.choice([*[sys.exc_info()] * 6, (1, 2, 3), known([1]), None])))
    text = lambda w: "".join(w.rng.choice(["a", " ", "\n", "\r", "\r\n", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029", "\t", "é", "\x1f"]) for _ in range(w.rng.randrange(6)))
    names = [(S, "print", w.fn("print")), (S, "sys", sys_), (S, "os", os_), (S, "builtins", Named(w, "builtins")), (S, "warnings", NS(warn=w.fn("warnings.warn", some, [RuntimeWarning]), _deprecated=w.fn("warnings._deprecated", some, [DeprecationWarning, RuntimeError]))),
             (S, "traceback", NS(format_exception=w.fn("traceback.format_exception", lambda w: w.rng.choice([known([text(w) for _ in range(w.rng.randrange(4))])] * 9 + [None])))), (S, "_sitebuiltins", NS(Quitter=w.fn("_sitebuiltins.Quitter"), _Printer=w.fn("_sitebuiltins._Printer"), _Helper=w.fn("_sitebuiltins._Helper")))]
    for n, give in (("_trace", None), ("_print_error", None), ("_init_pathinfo", some), ("getusersitepackages", some), ("getsitepackages", lambda w: w.rng.choice([known([w.some() for _ in range(w.rng.randrange(4))])] * 9 + [None])), ("StartupState", lambda w: w.rng.choice([X(w)] * 19 + [None])), ("_venv", None),
                    ("_get_implementation", low), ("_getuserbase", lambda w: w.rng.choice([None, "/b", X(w)])), ("getuserbase", lambda w: w.rng.choice([None, "/b", "", X(w)])), ("_get_path", some)):
        if n != w.own:
            names.append((S, n, w.fn(n, give)))
    names.append((builtins, "__import__", lambda n, *a, **k: w.call("import", (n,), {}, None, [Missing, Missing, Missing, SyntaxError, SystemExit]) if n in ("sitecustomize", "usercustomize") else IMPORT(n, *a, **k)))
    return Patch(*names)


IMPORT = builtins.__import__
ST = S.StartupState


def fun(name, f, *fixed, own=None, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op whose globals are set before and read behind"""
    def out_(w):
        w.op, w.own = name, own or getattr(f, "__name__", "")
        return out(w)
    F.op(name, f, *fixed, **{"self_": None, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        old = {n: getattr(S, n) for n in GLOBALS}
        r = w.rng
        new = {"USER_BASE": r.choice([None, None, "/b", X(w)]), "USER_SITE": r.choice([None, None, "/s", X(w)]), "ENABLE_USER_SITE": r.choice([None, True, True, False]), "PREFIXES": prefixes(w)}
        args, holder, names, run, *_ = made(w)

        def start():
            for n in GLOBALS:
                setattr(S, n, new[n])
            return run()
        w.after = [*w.after, lambda: [setattr(S, n, old[n]) for n in GLOBALS]]
        return args, holder, names, start, [["site." + n, val(new[n])] for n in GLOBALS], [("site.", S, n) for n in GLOBALS]
    F.OPS[name] = run_op


def prefixes(w):
    one = lambda: w.rng.choice(["/a", "/a", "/b", "", None, 1, True, (1,), X(w), known([]), known(["a"]), Texts(w, "/a")])
    l = [one() for _ in range(w.rng.randrange(4))]
    return w.rng.choice([known(l), known(l), tuple(l), tuple(l), "ab", None, 5])


stt = lambda w, gives={}: X(w, {"_addsitedir": meth(), "addsitedir": meth(), "_extend_syspath": meth(), "_exec_imports": meth(), "_execute_start_entrypoints": meth()})
fun("traceM", S._trace, some, left=("exc",), some={"exc": some})
fun("printError", S._print_error, some, left=("exc",), some={"exc": lambda w: w.rng.choice([None, X(w), X(w), X(w), 5])}, weight=4)
fun("warnM", lambda a, k: S._warn(*a, **({"stacklevel": 2} if k else {})), lambda w: tuple(w.some() for _ in range(w.rng.randrange(4))), lambda w: w.rng.random() < .3)
fun("warnFuture", S._warn_future_us, some, lambda w: w.rng.choice([(3, 18), (3, 20), (3, 15), (4, 0), (3, 21)]), weight=2)
fun("makepath", lambda a: S.makepath(*a), lambda w: tuple(w.some() for _ in range(w.rng.choice([1, 2, 2, 3, 0]))), weight=2)
fun("stateInit", ST.__init__, self_=stt, left=("known_paths",), some={"known_paths": some})
fun("stateAdd", ST.addsitedir, some, self_=stt)
fun("stateUser", ST.addusersitepackages, self_=stt)
fun("stateSites", ST.addsitepackages, self_=stt, left=("prefixes",), some={"prefixes": some}, weight=2)
fun("processM", ST.process, self_=stt)
fun("addpackage", S.addpackage, some, some, lambda w: w.rng.choice([None, w.some()]))
fun("addsitedir", S.addsitedir, deep, left=("known_paths",), some={"known_paths": some}, weight=2)
fun("addUser", S.addusersitepackages, some)
fun("addSites", S.addsitepackages, some, left=("prefixes",), some={"prefixes": some})
fun("venvM", S.venv, some)
fun("enableUser", lambda: S.check_enableusersite(), weight=3)
fun("implM", lambda: S._get_implementation(), own="_get_implementation", weight=.2)
fun("findBase", lambda: S._getuserbase(), own="_getuserbase", weight=4)
fun("getPath", S._get_path, lambda w: w.rng.choice(["/b", "", X(w), None, 5, deep(w)]), weight=4)
fun("userBase", lambda: S.getuserbase(), own="getuserbase")
fun("userSite", lambda: S.getusersitepackages(), own="getusersitepackages", weight=2)
fun("getSites", lambda *a, **k: S.getsitepackages(*a, **k), left=("prefixes",), some={"prefixes": prefixes}, own="getsitepackages", weight=6)
fun("setQuit", lambda: S.setquit())
fun("setCopyright", lambda: S.setcopyright(), weight=2)
fun("setHelper", lambda: S.sethelper(), weight=.5)
fun("historyFile", lambda: S.gethistoryfile(), weight=2)
fun("enableRl", lambda: S.enablerlcompleter(), weight=.3)
fun("customM", lambda u: (S.execusercustomize if u else S.execsitecustomize)(), lambda w: w.rng.random() < .5, weight=4, bad=(0, .2, .5))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
gen_case = Q.gen_case

if __name__ == "__main__":
    common.main(gen_case, U.run_python)
