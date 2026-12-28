"""Cases of inspect (_findclass, findsource, formatannotation, _signature_from_builtin) for corelibs_values.py: real classes, functions, frames and annotations; what the functions ask of linecache and of the other functions of inspect is answered by the case."""

import annotationlib
import inspect
import linecache
import sys
import types
import typing

ERR = lambda k: ("e", k)


def answer(v):
    if isinstance(v, tuple) and v[:1] == ("e",):
        raise LookupError(v[1])
    return v


class patched:
    def __init__(self, mod, **new):
        self.mod, self.new = mod, new

    def __enter__(self):
        self.old = {k: getattr(self.mod, k) for k in self.new}
        for k, v in self.new.items():
            setattr(self.mod, k, v)

    def __exit__(self, *a):
        for k, v in self.old.items():
            setattr(self.mod, k, v)


# _findclass

NAMES = ["A", "B", "", "<locals>", "f", "é"]


def tree(rng, n, depth=0):
    n[0] += 1
    i = n[0]
    kids = []
    if depth < 4:
        for name in rng.sample(NAMES, rng.choice([0, 1, 2, 3])):
            kids.append((name, tree(rng, n, depth + 1)))
    return (i, rng.random() < .7, kids)


def walk(rng, t):
    parts = []
    while t[2] and rng.random() < .85:
        name, t = rng.choice(t[2])
        parts.append(name)
    return parts


def findclass_gen(rng):
    n = [0]
    m, other = tree(rng, n), tree(rng, n)
    parts = walk(rng, m)
    if rng.random() < .7:
        parts.append(rng.choice(NAMES))
    if rng.random() < .15:
        parts.insert(rng.randrange(len(parts) + 1), rng.choice(NAMES))
    q = ".".join(parts)
    r = rng.random()
    mod = "m" if r < .85 else rng.choice([None, "o", "zz", "", ERR(3)])
    return [mod, q if rng.random() < .97 else ERR(4), m, [("o", other)]]


class Meta(type):
    def __getattr__(cls, name):
        raise LookupError(0)


class Thing:
    def __getattr__(self, name):
        raise LookupError(0)


def build(t):
    o = Meta("X", (), {}) if t[1] else Thing()
    for name, k in t[2]:
        setattr(o, name, build(k))
    o.number = t[0]
    return o


class Func:
    def __init__(self, m, q):
        self.m, self.q = m, q

    __module__ = property(lambda s: answer(s.m))

    def __getattr__(self, name):
        assert name == "__qualname__"
        return answer(self.q)


def findclass_call(mod, q, m, reg):
    new = {"m": build(m), **{n: build(t) for n, t in reg}}
    try:
        sys.modules.update(new)
        r = inspect._findclass(Func(mod, q))
        return None if r is None else r.number
    finally:
        for n in new:
            del sys.modules[n]


# findsource

def cd(rng):
    return (rng.randrange(5), rng.choice([0, 1, 1, 2, 3, 3, 4, 7]))


def ob(rng, inner=False):
    k = rng.choice(["module", "class", "class", "method", "function", "traceback", "frame", "code", "other"])
    d = rng.choice([None, None, cd(rng)])
    if k == "class":
        return (k, rng.choice([None, "x", 0, 1, 2, 3, 4, -3, 2**70, rng.randrange(6)]), d)
    if k == "method":
        return (k, ob(rng, True), None)
    if k in ("function", "traceback", "frame", "code"):
        return (k, cd(rng), None)
    return (k, None, d)


FILES = ["a.py", "<x>", "<string>", "<", "<>", ">", "<a.fwork", "x.fwork", "", "<x>y", "<é>"]


def findsource_gen(rng):
    e = lambda v, k: ERR(k) if rng.random() < .04 else v
    lines = lambda p: [] if rng.random() < p else [rng.choice(["a\n", "\n", "é", ""]) for _ in range(rng.randrange(1, 5))]
    return [ob(rng), e(rng.choice([None, "", *FILES]), 1), e(rng.choice(FILES), 2), e(None, 3), e(rng.random() < .6, 4),
            e(lines(.3), 5), e(lines(.3), 6)]


def base(sys=sys):
    return sys._getframe()


def code(c):
    return base.__code__.replace(co_name=f"n{c[0]}", co_firstlineno=c[1])


def real(o):
    k, x, d = o
    if k == "class":
        r = type("K", (), {})
        if x is not None:
            r.__firstlineno__ = x
    elif k == "method":
        r = types.MethodType(real_func(x), 1)
    elif k == "module":
        r = types.ModuleType("m")
    elif k == "other":
        r = Other()
    else:
        c = code(x)
        f = types.FunctionType(c, globals(), "f", (sys,))
        r = c if k == "code" else f if k == "function" else f() if k == "frame" else types.TracebackType(None, f(), 0, 1)
    if d is not None:
        r.__code__ = code(d)
    return r


class Other:
    """Any other object; it can be called, so that a method can have it as its function"""

    def __call__(self):
        pass


def real_func(o):
    r = real(o)
    assert callable(r)
    return r


def findsource_ok(o):
    """types.MethodType takes only what can be called: a class, a function, a method, an Other"""
    return o[0] != "method" or (o[1][0] in ("class", "function", "method", "other") and findsource_ok(o[1]))


def findsource_gen_ok(rng):
    while True:
        a = findsource_gen(rng)
        if findsource_ok(a[0]):
            return a


def findsource_call(o, src, file, cache, mod, lines, fromcode):
    log, x, m = [], real(o), types.ModuleType("mm")

    def rec(name, v, *a):
        log.append((name, *a))
        return answer(v)

    def same(y):
        assert y is x

    def getlines(f, g=None):
        assert g is None or g is m.__dict__
        return rec("getlines", lines, f, g is not None)

    with patched(inspect, getsourcefile=lambda y: (same(y), rec("getsourcefile", src))[1], getfile=lambda y: (same(y), rec("getfile", file))[1],
                 getmodule=lambda y, f: (same(y), m if rec("getmodule", mod, f) else None)[1]), \
         patched(linecache, checkcache=lambda f: rec("checkcache", cache, f), getlines=getlines,
                 _getlines_from_code=lambda c: rec("code", fromcode, int(c.co_name[1:]), c.co_firstlineno)):
        try:
            r = inspect.findsource(x)
        except (OSError, LookupError) as e:
            r = (type(e).__name__, e.args)
    return (log, r)


# formatannotation

class Odd:
    """An object with any `__module__` and any repr"""

    def __init__(self, m, r):
        if m is not False:
            self.m = m
        self.r = r

    @property
    def __module__(self):
        try:
            return self.m
        except AttributeError:
            raise AttributeError("__module__") from None

    def __repr__(self):
        return answer(self.r)


REAL = [int, str, typing.List[int], typing.Optional[typing.Any], typing.Any, typing.Union[int, None], int | str, None, 5, typing.Callable[[int], "typing.X"],
        typing.TypeVar("T"), typing.Literal["typing.x", "a.typing.b"], typing.Annotated[int, "typing. y"], list[int], dict[str, typing.List[int]],
        list["typing.A"], annotationlib.ForwardRef("typing.B"), annotationlib.ForwardRef("a.b"), "typing.C", "", ..., len, typing, Other]
BITS = ["typing.", "typing", ".", "a", "[", "]", ", ", "é", "typing.typing.", "x.typing.y", " ", "_", "'", "٣", "~T", "-", "\n"]
MODS = ["builtins", "m", "a.b", "typing", "", None, 5, "é"]


def ann_gen(rng):
    r = rng.random()
    text = "".join(rng.choice(BITS) for _ in range(rng.randrange(8)))
    if r < .3:
        x = rng.choice(REAL)
    elif r < .65:
        x = type("K", (), {})
        x.__qualname__ = text
        x.__module__ = rng.choice(MODS)
    elif r < .7:
        x = text
    else:
        x = Odd(rng.choice(["typing", "typing", "typing", False, None, "m", 5]), text if rng.random() < .95 else ERR(1))
    return [Ann(x), rng.choice([None, None, *MODS]), rng.random() < .6]


class Ann(tuple):
    """What the model knows of the annotation `real`"""

    def __new__(cls, x):
        def ask(f):
            try:
                return f(x)
            except LookupError as e:
                return ERR(e.args[0])
        if isinstance(x, str):
            k = ("str", x)
        elif isinstance(x, types.GenericAlias):
            k = ("alias", str(x))
        elif isinstance(x, type):
            k = ("type", x.__qualname__)
        elif isinstance(x, annotationlib.ForwardRef):
            k = ("fref", x.__forward_arg__)
        else:
            k = ("other", None)
        missing = object()
        m = getattr(x, "__module__", missing)
        self = super().__new__(cls, (*k, False if m is missing else m, ask(repr)))
        self.real = x
        return self


def ann_call(a, b, q):
    return inspect.formatannotation(a.real, b, quote_annotation_strings=q)


# _signature_from_builtin

class Built:
    def __init__(self, sig, r):
        self.sig, self.r = sig, r

    @property
    def __text_signature__(self):
        return answer(self.sig)

    def __repr__(self):
        return answer(self.r)


def builtin_gen(rng):
    return [rng.randrange(4), rng.randrange(4, 8), ERR(1) if rng.random() < .05 else rng.random() < .8, ERR(2) if rng.random() < .05 else rng.choice([None, "", "($self, x)", "()", "é"]),
            ERR(3) if rng.random() < .05 else rng.choice(["<f>", "", "é"]), rng.random() < .6]


def builtin_call(c, f, b, s, r, skip):
    x = Built(s, r)
    with patched(inspect, _signature_is_builtin=lambda y: answer(b), _signature_fromstr=lambda *a: (a[0], f if a[1] is x else None, *a[2:])):
        return inspect._signature_from_builtin(c, x) if skip and len(str(s)) % 2 else inspect._signature_from_builtin(c, x, skip)


FNS = {
    "_findclass": (findclass_gen, findclass_call),
    "findsource": (findsource_gen_ok, findsource_call),
    "formatannotation": (ann_gen, ann_call),
    "_signature_from_builtin": (builtin_gen, builtin_call),
}
