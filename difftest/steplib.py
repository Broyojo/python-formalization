"""Runs a function of a module of the standard library, unchanged, with everything outside of it replaced by steps.

The code object is that of the real module. Its globals are replaced: other functions of the module, modules and builtins with an effect are proxies, exceptions are classes with the names and bases of the real
ones. A call of a proxy, and an attribute, an operator, the truth or the text of an opaque object, is a step: it is written to a log, with the text of the call and its arguments, and gives something chosen when the
case is made. The model gets these outcomes as a tape and must give the same outcome and the same log.
"""

import builtins
import types


class S:
    rng = None
    log = []
    tape = []
    p = 0
    cfg = None


T = lambda s: [ord(c) for c in s]
NONE = {"a": [0, []]}
LEFT = {"a": [12, []]}
ANY = object()


def nm(x):
    if x is None or isinstance(x, (str, bool, int)):
        return repr(x)
    if isinstance(x, tuple):
        return "(" + ", ".join(map(nm, x)) + ")"
    if isinstance(x, Ob) and S.cfg and x.n in S.cfg.types:
        return S.cfg.types[x.n]
    if isinstance(x, Ob):
        return "_"
    return x._p if isinstance(x, Mod) else x.__name__ if hasattr(x, "__name__") and not isinstance(x, (Ob, XBase)) else "_"


def enc(x):
    if x is None:
        return NONE
    if x is True or x is False:
        return {"a": [1, [int(x)]]}
    if type(x) is int:
        return {"i": x}
    if type(x) is str:
        return {"a": [2, T(x)]}
    if type(x) is bytes:
        return {"a": [4, T(repr(x))]}
    if isinstance(x, Ob) and S.cfg and x.n in S.cfg.types:
        return {"a": [4, T(S.cfg.types[x.n])]}
    if isinstance(x, (Ob, Kw)):
        return {"a": [3, [x.n]]}
    if isinstance(x, Mod):
        return {"a": [4, T(x._p)]}
    if isinstance(x, XBase):
        return {"l": [10, T(type(x).__name__), [{"a": [3, [x.n]]}]]} if x.n is not None else {"l": [9, T(type(x).__name__), [enc(a) for a in BaseException.args.__get__(x)]]}
    if isinstance(x, (tuple, list)):
        return {"l": [6 if isinstance(x, tuple) else 7, [], [enc(a) for a in x]]}
    if type(x) is dict and S.cfg.dicts:
        return {"l": [8, T("{" + ", ".join(f"{k!r}: _" for k in x) + "}"), [enc(v) for v in x.values()]]}
    if type(x) is dict:
        return {"l": [13, [], [enc(a) for a in x.items()]]}
    if isinstance(x, types.FunctionType):
        return {"l": [8, T(S.cfg.names.get(x.__code__.co_firstlineno, x.__name__)), [enc(c.cell_contents) for c in x.__closure__]]} if x.__closure__ else {"a": [4, T(S.cfg.names.get(x.__code__.co_firstlineno, x.__name__))]}
    if isinstance(x, type):
        return {"a": [4, T(x.__name__)]}
    raise TypeError(f"enc {type(x)}")


def flush():
    """`global X; X = v` is not seen when it happens, but before the next step."""
    for k, v in list(S.cfg.stores.items()):
        if dict.__contains__(S.G, k):
            w = dict.pop(S.G, k)
            S.log.append([f"{k} = _", [enc(w)]] if v is ANY else [f"{k} = {w!r}", []])
            S.tape.append({})


def step(name, args=(), kind=None):
    flush()
    S.log.append([name, [enc(a) for a in args]])
    c = S.cfg
    kind = kind or c.kinds.get(name)
    if kind is None and name.startswith("hasattr("):
        kind = "b"
    if S.rng.random() < S.p and name not in c.never:
        e = X[S.rng.choice(c.raises)]()
        e.n = S.rng.randrange(3)
        S.tape.append({"r": enc(e)})
        raise e
    if kind == "b":
        v = S.rng.random() < c.odds.get(name, .5)
        S.tape.append({"b": v})
    elif kind == "t":
        v = S.rng.choice(c.texts)
        S.tape.append({"t": T(v)})
    elif kind == "next":
        v = None if S.rng.random() < .35 else c.items.get(name, obj)()
        S.tape.append({"s": True} if v is None else {"s": False, "o": enc(v)})
        if v is None:
            raise StopIteration
    elif kind == "n":
        v = S.rng.choice(c.ints.get(name, [0, 0, 1, 2, 5]))
        S.tape.append({"n": v})
    else:
        v = obj() if not kind else kind(args) if kind.__code__.co_varnames[:1] == ("a",) else kind()
        S.tape.append({"o": enc(v)})
    return v


def quiet(name, args):
    """A step whose value nobody sees"""
    step(name, args)


class Ob:
    """An object that nothing is known of"""
    __slots__ = ("n",)

    def __getattribute__(self, k):
        return step(".__class__", [self]) if k == "__class__" and "__class__" in S.cfg.dunder else object.__getattribute__(self, k)

    def __getattr__(self, k):
        c = S.cfg
        if k.startswith("__") and k != "__traceback__" and k not in c.dunder:
            raise AttributeError(k)
        if k in c.star:
            return lambda *a: step(f"_.{k}(*_)", [self, *a])
        if k in c.methods:
            return lambda *a, **kw: step(f"_.{k}({sig(a, kw)})", [self, *a, *kw.values()])
        return step(c.attrs.get(k, "." + k), [self])

    def __setattr__(self, k, v):
        step(f".{k}=", [self, v])

    def __delattr__(self, k):
        quiet(f"del _.{k}", [self])

    __call__ = lambda s, *a, **kw: step(f"_({sig(a, kw)})", [s, *a, *kw.values()])
    __enter__ = lambda s: step("_.__enter__()", [s])
    __exit__ = lambda s, *a: step("_.__exit__(_, _, _)", [s, *a]) if S.cfg.exits else quiet("_.__exit__()", [s])
    __eq__ = lambda s, o: step("_ == _", [s, o], S.cfg.cmp)
    __ne__ = lambda s, o: step("_ != _", [s, o], "b")
    __lt__ = lambda s, o: step("_ < _", [s, o], S.cfg.cmp)
    __gt__ = lambda s, o: step("_ > _", [s, o], S.cfg.cmp)
    __le__ = lambda s, o: step("_ <= _", [s, o], S.cfg.cmp)
    __ge__ = lambda s, o: step("_ >= _", [s, o], S.cfg.cmp)
    __hash__ = lambda s: s.n
    __len__ = lambda s: step("len(_)", [s], "n")
    __bool__ = lambda s: step("truth", [s], "b")
    __str__ = lambda s: step("text", [s], "t")
    __format__ = lambda s, f: str(s)
    __repr__ = lambda s: step("repr", [s], "t")
    __iter__ = lambda s: step("iter(_)", [s]) if S.cfg.iters else s
    __next__ = lambda s: step("next", [s], "next")
    __contains__ = lambda s, x: step("_ in _", [x, s], "b")
    __add__ = lambda s, o: step("_ + _", [s, o])
    __radd__ = lambda s, o: step("_ + _", [o, s])
    __sub__ = lambda s, o: step("_ - _", [s, o])
    __mul__ = lambda s, o: step("_ * _", [s, o])
    __truediv__ = lambda s, o: step("_ / _", [s, o])
    __neg__ = lambda s: step("-_", [s])
    __and__ = lambda s, o: step("_ & _", [s, o])
    __or__ = lambda s, o: step("_ | _", [s, o])
    __invert__ = lambda s: step("~_", [s])
    __ior__ = lambda s, o: step("_ |= _", [s, o])
    __iadd__ = lambda s, o: step("_ += _", [s, o])

    def __getitem__(self, i):
        if isinstance(i, slice):
            if i.step is not None:
                assert i == slice(None, None, -1)
                return step("_[::-1]", [self])
            if i.stop is None:
                return step("_[_:]", [self, i.start])
            assert i.start is None
            return step("_[:_]", [self, i.stop])
        return step("_[_]", [self, i])

    __setitem__ = lambda s, i, v: quiet("_[_] = _", [s, i, v])
    __delitem__ = lambda s, i: quiet("del _[_]", [s, i])


OBS = {}


def ob(n):
    if n not in OBS:
        OBS[n] = Ob()
        object.__setattr__(OBS[n], "n", n)
    return OBS[n]


obj = lambda: ob(S.rng.randrange(6))
objs = lambda k=4: [obj() for _ in range(S.rng.randrange(k))]
sig = lambda a, kw: ", ".join(["_"] * len(a) + [f"{k}=_" for k in kw])


class Kw(dict):
    """A dict that is only passed on as `**d` or asked for a key"""

    def __init__(self, n):
        dict.__init__(self, _kw=self)
        self.n = n

    __getitem__ = lambda s, k: dict.__getitem__(s, k) if k == "_kw" else step("_[_]", [s, k])


class Lst(list):
    """A list whose text is a step"""
    __str__ = lambda s: step("text", [s], "t")


class Mod:
    """A module, function or constant of the outside, known by its name"""
    __slots__ = ("_p",)

    known = {}

    def __new__(cls, path):
        if path not in cls.known:
            cls.known[path] = object.__new__(cls)
            cls.known[path]._p = path
        return cls.known[path]

    def __getattr__(self, k):
        p = f"{self._p}.{k}"
        c = S.cfg
        if k.startswith("__") and p not in c.globs:
            raise AttributeError(k)
        return X[p] if p in X else c.consts[p] if p in c.consts else step(p) if p in c.globs else Mod(p)

    def __call__(self, *a, **kw):
        if self._p in S.cfg.fakes:
            return S.cfg.fakes[self._p](*a, **kw)
        if "_kw" in kw:
            return step(f"{self._p}(**_)", [kw["_kw"]])
        return step(f"{self._p}({sig(a, kw)})", [*a, *kw.values()])

    __eq__ = lambda s, o: s._p == o._p if isinstance(o, Mod) else step(f"{s._p} == {o!r}", [], "b") if isinstance(o, str) else NotImplemented
    __hash__ = lambda s: hash(s._p)
    __rand__ = lambda s, o: step("_ & _", [o, s])
    __getitem__ = lambda s, i: step(f"{s._p}[_]", [i])
    __setitem__ = lambda s, i, v: quiet(f"{s._p}[_] = _", [i, v])
    __delitem__ = lambda s, i: quiet(f"del {s._p}[_]", [i])
    __contains__ = lambda s, x: step(f"_ in {s._p}", [x], "b")
    __or__ = lambda s, o: Mod(f"{s._p} | {o._p}")


class XBase(BaseException):
    """An exception: its attributes are steps"""
    n = None

    def __setattr__(self, k, v):
        if k == "n" or k.startswith("__"):
            BaseException.__setattr__(self, k, v)
        else:
            step(f".{k}=", [self, v])

    def __getattr__(self, k):
        if k.startswith("__"):
            raise AttributeError(k)
        return step("." + k, [self])

    args = property(lambda s: step(".args", [s]))
    __str__ = lambda s: step("text", [s], "t")
    __repr__ = lambda s: step("repr", [s], "t")


X = {"BaseException": XBase}


def xclass(name, base):
    X[name] = type(name, (X[base],), {})


for _n, _b in [("Exception", "BaseException"), ("KeyboardInterrupt", "BaseException"), ("OSError", "Exception"), ("RuntimeError", "Exception"), ("NotImplementedError", "RuntimeError"), ("LookupError", "Exception"),
               ("KeyError", "LookupError"), ("ImportError", "Exception"), ("ModuleNotFoundError", "ImportError"), ("ValueError", "Exception"), ("TypeError", "Exception"), ("AttributeError", "Exception"),
               ("ResourceWarning", "Exception"), ("AssertionError", "Exception")]:
    xclass(_n, _b)
for _n in ("FileNotFoundError", "IsADirectoryError", "NotADirectoryError", "PermissionError", "FileExistsError"):
    xclass(_n, "OSError")


class Globals(dict):
    """The globals of the function: LOAD_GLOBAL asks a subclass of dict by __getitem__."""

    def __getitem__(self, k):
        c = S.cfg
        if k in X:
            return X[k]
        if k in c.globs:
            return step(k)
        if k in c.given:
            return c.given[k]
        if k in c.real:
            return types.FunctionType(c.module.__dict__[k].__code__, S.G)
        if k in c.outside:
            return Mod(k)
        if k == "isinstance":
            return lambda o, t: step(f"isinstance(_, {nm(t)})", [o], "b")
        if k == "hasattr":
            return lambda o, n: hasattr(o, n) if isinstance(o, types.ModuleType) else step(f"hasattr({nm(o)}, {n!r})", [o] if nm(o) == "_" else [], "b")
        if k == "getattr":
            return lambda o, n, *d: getattr(o, n, *d) if isinstance(o, types.ModuleType) else step("getattr(_, _)", [o, n]) if isinstance(n, Ob) else step(f"getattr(_, {n!r}, _)", [o, *d]) if d and isinstance(d[0], Ob) else step(f"getattr({nm(o)}, {', '.join([repr(n), *map(nm, d)])})", [o] if nm(o) == "_" else [])
        if k in c.native:
            return getattr(builtins, k)
        v = c.module.__dict__[k] if k in c.module.__dict__ else getattr(builtins, k)
        if isinstance(v, types.FunctionType) and v.__module__ == c.module.__name__:
            return Mod(k)
        return v


class Cfg:
    """What is known of the steps: `kinds` b, n, t or a function that makes the value; `globs` the globals and constants that are steps; `cmp` the kind of a comparison, None if it gives any object"""

    def __init__(self, module, outside, **kw):
        self.module, self.outside = module, outside
        self.kinds, self.odds, self.ints, self.items, self.attrs, self.consts, self.given, self.stores, self.names, self.real = {}, {}, {}, {}, {}, {}, {}, {}, {}, set()
        self.methods, self.globs, self.never, self.native = set(), set(), {"_.__exit__()"}, set()
        self.types, self.dunder, self.star, self.fakes = {}, set(), set(), {}
        self.texts = ["", "a", "b/c"]
        self.dicts = self.exits = self.iters = False
        self.cmp = "b"
        self.raises = ["OSError"]
        self.__dict__.update(kw)


def imp(name, g=None, l=None, fromlist=(), level=0):
    if fromlist:
        step(f"from {name} import {', '.join(fromlist)}")
        return types.SimpleNamespace(**{n: X[n] if n in X else Mod(n) for n in fromlist})
    step(f"import {name}")
    return Mod(name)


def bind(f, cfg):
    """The function with the replaced globals"""
    G = Globals()
    dict.__setitem__(G, "__builtins__", {**vars(builtins), "__import__": imp})
    dict.__setitem__(G, "__name__", cfg.module.__name__)
    fix = lambda v: Mod(v.__name__) if isinstance(v, types.FunctionType) else v
    r = types.FunctionType(f.__code__, G, f.__name__, tuple(map(fix, f.__defaults__ or ())), f.__closure__)
    r.__kwdefaults__ = {k: fix(v) for k, v in (f.__kwdefaults__ or {}).items()}
    return r, G


def handling(g):
    """`g` called while an exception is handled, or none; the model asks for it by a step"""
    e = X["OSError"]() if S.rng.random() < .8 else None
    S.log.append(["sys.exception()", []])
    if e is None:
        S.tape.append({"o": NONE})
        return g
    e.n = 1
    S.tape.append({"o": enc(e)})

    def f(*args):
        try:
            raise e
        except XBase:
            return g(*args)
    return f


def run(cfg, f, args, kw=None):
    """The outcome and the log, and the tape as a side effect"""
    S.log, S.tape, S.cfg = [], [], cfg
    g, S.G = bind(f, cfg)
    if getattr(cfg, "active", False):
        g = handling(g)
    try:
        r = {"v": enc(g(*args, **(kw or {})))}
    except XBase as e:
        r = {"r": enc(e)}
    except (RuntimeError, ValueError) as e:
        assert "to unpack" in str(e) or "No active" in str(e)
        r = {"r": enc(X[type(e).__name__](str(e)))}
    except AttributeError as e:
        assert str(e).startswith("'NoneType' object"), e
        r = {"r": enc(X["AttributeError"](str(e)))}
    flush()
    return {"ok": [r, S.log]}
