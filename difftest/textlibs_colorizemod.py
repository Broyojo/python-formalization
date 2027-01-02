"""Differential test of Lib/_colorize.py.

    python3 difftest/textlibs_colorizemod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, its class, the classes of the sections, sys, os, nt, a file, ANSIColors(), super(), type(), iter() and can_colorize() where another function calls it are stand-ins that write down what is asked of them and give or raise something made at random. The set ColorCodes keeps the order in which ANSIColors names the codes.
"""

import sys

import _colorize as M

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"os.environ.get": .15, "os.isatty": .3, "fileno": .3, "import": .3, "._supports_virtual_terminal": .2}
BAD = [TypeError, ValueError, KeyboardInterrupt, StopIteration]
NAMES = ("__class__", "__dict__", "__dataclass_fields__")
CODES = list(dict.fromkeys(c for n, c in vars(M.ANSIColors).items() if n[:2] != "__"))
assert set(CODES) == M.ColorCodes and len(CODES) == 42
FIELDS = list(M.Theme.__dataclass_fields__)
SECTIONS = [f.default_factory.__name__ for f in M.Theme.__dataclass_fields__.values()]
T.VALUES[type] = lambda x: {"m": x.__name__}
T.VALUES[M.ANSIColors] = lambda x: {"m": "NoColors"} if x is M.NoColors else 1 / 0


class Self(X):
    """A class, or an instance: what every object has is asked too when the module reads it"""

    def __getattribute__(self, n):
        if n in NAMES and sys._getframe(1).f_code.co_filename == M.__file__:
            give = object.__getattribute__(self, "__dict__")["gives"].get(n)
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give or X, [AttributeError] if give else None)
        return super().__getattribute__(n)


for c in (Self,):
    c.__name__ = c.__qualname__ = "AnObject"


def importing(w):
    """What `import nt` finds"""
    class Finder:
        def __enter__(self):
            self.was = M.__builtins__
            real = self.was["__import__"] if isinstance(self.was, dict) else self.was.__import__

            def f(n, g=None, l=None, names=(), level=0):
                if n == "nt" and g is M.__dict__:
                    return w.call("import", (n,), {}, lambda w: X(w, {"_supports_virtual_terminal": meth(r_(True, True, False, X), [OSError])} if w.rng.random() < .9 else {}), [ImportError, ModuleNotFoundError])
                return real(n, g, l, names, level)
            self.f, self.real = f, real
            import builtins
            builtins.__import__ = f

        def __exit__(self, *a):
            import builtins
            builtins.__import__ = self.real
    return Finder()


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))

    def noted(n, f):
        """super().__setattr__() of a theme section, which gets a method of a dict that the function has made"""
        assert f.__name__ == "__getitem__" and type(f.__self__) is dict
        return w.call("super().__setattr__", (n, (type("__getitem__", (), {}), known(f.__self__))), {}, None, BAD)
    theme = type("Theme", (), {})

    def isinstance_(v, c):
        return w.call("isinstance", (v, c), {}, r_(True, True, False), BAD) if isinstance(v, X) else isinstance(v, c)
    sys_ = Mod(w, "sys", {"stdout": stream, "flags": lambda w: X(w, {"ignore_environment": r_(False, False, 0, True, X)}), "platform": r_("linux", "win32", "win32", "darwin")})
    env = lambda *a: w.call("os.environ.get", a, {}, r_(*[None] * 5, "0", "1", "", "dumb", "xterm", X) if a[0] != "TERM" else r_("dumb", "xterm", "xterm", None), [KeyError, ValueError, KeyboardInterrupt])
    new = {"sys": sys_, "os": NS(environ=NS(get=env), isatty=fn("os.isatty", r_(True, False, True), [OSError, OSError, ValueError])), "super": lambda: NS(__setattr__=noted), "type": fn("type", lambda w: X(w, ret=X), []), "iter": fn("iter"), "ANSIColors": fn("ANSIColors"), "ColorCodes": CODES}
    if w.op in ("CZ.colors", "CZ.pick"):
        new["can_colorize"] = fn("can_colorize", r_(True, False, X))
    if w.op == "CZ.take":
        new.update(Theme=theme, isinstance=isinstance_)
    if w.op == "CZ.pick":
        new["theme_no_color"] = type("theme_no_color", (), {})
    if w.op == "CZ.bare":
        new.update({n: Mod(w, n, {"no_colors": meth(X, BAD)}) for n in SECTIONS})
    return V.Both(V.Both(P.out(w), importing(w)), Patch(*[(M, n, v) for n, v in new.items()]))


GONE = object()


def given(names, l):
    """The arguments that are given only with their names"""
    return {n: v for n, v in zip(names, l) if v is not GONE}


def pick(theme, tty_file=GONE, force_color=GONE, force_no_color=GONE):
    M._theme = theme
    return M.get_theme(**given(["tty_file", "force_color", "force_no_color"], [tty_file, force_color, force_no_color]))


def take(t):
    """set_theme(), whose last step is written down when it was done"""
    M._theme = None
    r = M.set_theme(t)
    assert M._theme is t
    setattr(Mod(C.LAST[0], "_colorize"), "_theme", t)
    return r


def can(on, file=GONE):
    M.COLORIZE = on
    return M.can_colorize(**given(["file"], [file]))


def theme_with(o, *l, **k):
    return M.Theme.copy_with(o, **given(FIELDS, l), **k)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


stream = r_(None, 5, "a", *[lambda w: X(w, {k: v for k, v in {"fileno": meth(r_(1, 2, X), [OSError, OSError, ValueError, AttributeError]), "isatty": meth(r_(True, False, X), [ValueError])}.items() if w.rng.random() < .9})] * 7)
fields = r_(lambda w: known({n: 1 for n in w.rng.sample(["a", "reset", "é", "b"], w.rng.randrange(5))}), lambda w: known({n: 1 for n in w.rng.sample(["a", "reset", "é", "b"], w.rng.randrange(5))}), lambda w: C.Each(w, r_("a", "b", "reset")), lambda w: C.Each(w, r_("a", "b", "reset")), lambda w: () if w.rng.random() < .5 else None)
section = lambda w: Self(w, {"__dataclass_fields__": fields, "a": some, "b": some, "é": some, "reset": some, "_name_to_value": lambda w: X(w, ret=X)})
words = lambda w: tuple((n, some(w)) for n in w.rng.sample(["a", "b", "x", "reset"], w.rng.randrange(4)))
TS = M.ThemeSection
add("CZ.init", TS.__post_init__, section)
add("CZ.copy", lambda o, k: TS.copy_with(o, **dict(k)), section, words, weight=2)
add("CZ.plain", TS.no_colors.__func__, lambda w: X(w, {"__dataclass_fields__": fields}, ret=X))
add("CZ.get", TS.__getitem__, section, r_("a", "x", None, 5, X), weight=.5)
add("CZ.len", TS.__len__, lambda w: Self(w, {"__dataclass_fields__": lambda w: known({n: 1 for n in w.rng.sample(["a", "reset", "é", "b"], w.rng.randrange(5))}) if w.rng.random() < .8 else w.rng.choice([(), None, 5, L.Holder(w, {})])}), weight=.5)
add("CZ.iter", TS.__iter__, section, weight=.5)
part = r_(None, X, X, 0, "")
add("CZ.theme", theme_with, lambda w: X(w, {n: X for n in M.Theme.__dataclass_fields__}), **opt(**{n: part for n in M.Theme.__dataclass_fields__}), weight=2)
add("CZ.bare", M.Theme.no_colors.__func__, lambda w: X(w, ret=X))
flag = r_(False, True, X, 0, None, 1)
add("CZ.colors", lambda colorize=GONE, file=GONE: M.get_colors(*[] if colorize is GONE else [colorize], **given(["file"], [file])), **opt(colorize=flag, file=r_(None, X)))
pieces = lambda w: "".join(w.rng.choice([*CODES, "\x1b[", "\x1b", "[", "0", "3", "1", "m", ";", "1m", "a", "é\n", "text", "\x1b[2m", "\x1b[38;5;1m"]) for _ in range(w.rng.randrange(8)))
add("CZ.decolor", M.decolor, most(pieces, r_(None, 5, b"a", bytearray(b""), (), lambda w: known([]), lambda w: X(w, {"replace": meth(r_("a\x1b[0m", "b"), BAD)}))), weight=3)
add("CZ.can", can, r_(True, True, True, False, 1, 0, X), **opt(file=stream), weight=8)
add("CZ.pick", pick, X, **opt(tty_file=r_(None, X), force_color=flag, force_no_color=flag))
add("CZ.take", take, r_(X, X, X, X, X, X, X, X, X, X, X, X, X, X, None, 5, "a", b"a", lambda w: known({}), lambda w: flt(w, 1.5), (1,)))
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
