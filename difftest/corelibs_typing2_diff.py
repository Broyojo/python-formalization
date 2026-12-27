"""Differential test of the short methods and functions of Lib/typing.py against lean/PyLean/CoreLibs/TypingMod/Simple.lean.

Usage: python3 difftest/corelibs_typing2_diff.py [--cases N] [--seed S]

The objects are the real ones of corelibs_typing_diff.py; each method is called on a real alias, special form, class or function.
"""

import annotationlib
import contextlib
import copyreg
import io
import json
import sys
import types
import typing
import warnings
from typing import Annotated, Any, Generic, List, Literal, ParamSpec, Protocol, TypedDict, Union

import common
import corelibs_typing_diff as base
import corelibs_typing_lazy as lazy
import corelibs_typing_attrs as attrs
import corelibs_typing_ntuple as ntuple
import corelibs_typing_proto as proto
import corelibs_typing_tdict as tdict
from corelibs_typing_diff import A1, CLS, ENV, FORMS, KIND, PARS, SGAS, VALS, P, Plain, Q, Skip, S, T, again, arg, enc, err, obj, out, tree, unh

NAMES = ["__name__", "__qualname__", "__x__", "x", "_name", "_inst", "_nparams", "_defaults", "__", "___", "__x", "x__", "é", "append", "__module__", "_y", "__orig__", "real", ""]
STRS = ["a", "a.b", "a.b.c", ".", "", "é.ü", "a.", "'", "typing", "__main__", "x y"]


class Fails:
    pass


def make(msg, cls=ValueError):
    """A class whose instances refuse each new attribute with this exception."""
    def refuse(self, name, value):
        raise cls(msg)
    return type("R", (), {"__setattr__": refuse})


SETS = [None, (True, ValueError, "v"), (True, TypeError, "t"), (True, AttributeError, "a"), (False, KeyboardInterrupt, "k"), (False, SystemExit, "s")]
MARKS = [None, (True, TypeError, "t"), (True, AttributeError, "a"), (False, ValueError, "v"), (False, IndexError, "k"), (False, KeyboardInterrupt, "k")]
FNS = ["finalinit", "sfinit", "sfattr", "sfconst", "sfconst", "typeform", "sfitem", "sfitem", "anyinst", "anyrepr", "anynew", "basecall", "basecall", "baseattr", "baseattr", "baseset", "basedir", "baseinst", "sa", "sasub", "sasub", "cast", "asserttype", "reveal", "never", "odummy",
       "mark", "mark", "isproto", "members", "transform", "istd", "pickle", "warn", "overload", "overload", "newtype", "stub", "stub", "stubs", "scope", "scope", "uga", "uga", "iter", "lithash", "geneq", "geneq", "anneq", "anneq", *["chints"] * 5, *["fhints"] * 5, "ntc", "ntc", "ntc", *proto.FNS, *tdict.FNS, *ntuple.FNS, *lazy.FNS, *attrs.FNS]
STUBS = ["SupportsInt.__int__", "SupportsFloat.__float__", "SupportsComplex.__complex__", "SupportsBytes.__bytes__", "SupportsIndex.__index__", "SupportsAbs.__abs__", "SupportsRound.__round__",
         *("IO." + n for n in "mode name close closed fileno flush isatty read readable readline readlines seek seekable tell truncate writable write writelines __enter__ __exit__".split()),
         "BinaryIO.write", "BinaryIO.__enter__", *("TextIO." + n for n in "buffer encoding errors line_buffering newlines __enter__".split()), "_IdentityCallable.__call__"]
ARGC = {"SupportsRound.__round__": (0, 1), "IO.read": (0, 1), "IO.readline": (0, 1), "IO.readlines": (0, 1), "IO.seek": (1, 2), "IO.truncate": (0, 1), "IO.write": (1, 1), "IO.writelines": (1, 1), "IO.__exit__": (3, 3), "BinaryIO.write": (1, 1), "_IdentityCallable.__call__": (1, 1)}


class Proto(Protocol):
    a: int

    def b(self):
        ...


class Proto2(Proto, Protocol[T]):
    c: str


class Impl(Proto):
    pass


class TD(TypedDict):
    a: int


class Sub(Any):
    pass


class Sub2(Any):
    def __new__(cls, *args, **kw):
        return super().__new__(cls, *args, **kw)


PROTOS = [Proto, Proto2, Impl, Protocol, Generic, int, TD, Plain, 1, "x", None, List[int], Proto2[int], typing.SupportsInt, collections_iter := typing.Iterable, typing.Hashable]
HID = {}
F = types.SimpleNamespace


def kwe(d):
    return [[k, enc(v)] for k, v in d.items()]


def allout(f):
    """Like common.py_result, but also for exceptions that are no Exception."""
    try:
        return {"ok": f()}
    except BaseException as e:
        return {"exc": type(e).__name__, "msg": str(e)}


HNAMES = ("N1", "N2", "N3", "T", "S", "int", "qq")
ns = lambda d: [[k, enc(d[k])] for k in HNAMES if k in d]


@contextlib.contextmanager
def owned(o):
    base.OWNERS.append(o)
    try:
        yield
    finally:
        base.OWNERS.pop()


def anns(rng):
    """Annotations with forward references, texts and None."""
    st = lambda: rng.choice([None, *base.TEXTS, *base.NAMES, *base.NAMES])

    def tree_():
        while True:
            try:
                return base.etree(rng, 2)
            except TypeError:
                pass
    return {k: st() if rng.random() < .5 else tree_() for k in rng.sample("abcd", rng.randrange(4))}


def annout(o, fmt):
    f = (lambda v: ["s", v] if type(v) is str else enc(v)) if fmt == 4 else enc
    return out(lambda: [[k, f(v)] for k, v in annotationlib.get_annotations(o, format=fmt).items()])


def annotated(rng, o, name):
    """Sets the annotations, or a function for them that may raise."""
    d = anns(rng)
    if rng.random() < .8:
        o.__annotations__ = d
    elif rng.random() < .7:
        o.__annotate__ = lambda f: d
    else:
        def bad(f):
            raise NameError("bad")
        o.__annotate__ = bad


def hclass(rng):
    cs_ = []
    for i in range(rng.randrange(1, 5)):
        d = {"__module__": rng.choice(["m", "__main__", "nope", base.__name__])} | {n: rng.choice([int, str, "N1", "N3", List[int], None, "list['N1']"]) for n in rng.sample([n for n in HNAMES if n != "int"], rng.randrange(3))}
        c = type(f"H{i}", tuple(sorted(rng.sample(cs_, min(len(cs_), rng.randrange(3))), key=lambda c: -len(c.__mro__))) or (object,), d) if i < 3 else type("H", (cs_[-1],), d)
        annotated(rng, c, i)
        if rng.random() < .3:
            c.__type_params__ = rng.choice([(T,), (S, T), (S,)])
        cs_.append(c)
    return cs_[-1]


def hobj(rng):
    k = rng.random()
    if k < .15:
        m = types.ModuleType("hm")
        vars(m).update(base.rns(rng) or {})
        annotated(rng, m, 0)
        return m
    if k < .3:
        o = types.SimpleNamespace()
        if rng.random() < .7:
            annotated(rng, o, 0)
        if rng.random() < .3:
            o.__type_params__ = (T,)
        if rng.random() < .3:
            o.__wrapped__ = rng.choice([o, func2, Plain()])
        return o
    fs = [types.FunctionType((lambda: 0).__code__, rng.choice([{"T": T, "S": S}, {"T": T, "S": S, "N1": str, "N2": "list['N1']"}, {"T": T, "S": S, "N1": int, "N3": List[int]}]), f"f{i}") for i in range(rng.randrange(1, 5))]
    for x, y in zip(fs, fs[1:]):
        x.__wrapped__ = y
    if rng.random() < .15:
        fs[-1].__wrapped__ = rng.choice([*fs, Plain()])
    annotated(rng, fs[0], 0)
    if rng.random() < .3:
        fs[0].__type_params__ = rng.choice([(T,), (S, T), (S,)])
    return fs[0]


def func2():
    pass


def genhints(rng, fn, h, a):
    o = h["x"] = hclass(rng) if fn == "chints" else hobj(rng)
    if rng.random() < .1:
        o.__no_type_check__ = h["nc"] = rng.choice([True, 1, 0, None, "x"])
    fmt = rng.choice([None, None, 1, 1, 3, 3, 4])
    h.update(g=rng.choice([None, None, base.rns(rng)]), l=rng.choice([None, None, base.rns(rng)]), extras=rng.random() < .4, fmt=fmt)
    fmt = fmt or 1
    tps = [[p.__name__, enc(p)] for p in getattr(o, "__type_params__", ())]
    with owned(o):
        a.update(g=h["g"] if h["g"] is None else ns(h["g"]), l=h["l"] if h["l"] is None else ns(h["l"]), extras=h["extras"], fmt=h["fmt"], nc=bool(h.get("nc")))
        if fn == "chints":
            mod = lambda c: vars(sys.modules[c.__module__]) if c.__module__ in sys.modules else {}
            main = mod(o)
            a["mro"] = [{"ann": annout(c, fmt), "glob": ns(mod(c)), "vars": ns(vars(c)), "tps": [[p.__name__, enc(p)] for p in c.__type_params__]} for c in o.__mro__]
        else:
            main = vars(o) if isinstance(o, types.ModuleType) else getattr(o, "__globals__", {}) if callable(o) else {}
            chain, seen, y = [[id(o), ns(getattr(o, "__globals__", {}))]], {id(o)}, o
            while hasattr(y, "__wrapped__"):
                y = y.__wrapped__
                chain.append([id(y), ns(getattr(y, "__globals__", {}))])
                if id(y) in seen:
                    break
                seen.add(id(y))
            a.update(ann=annout(o, fmt), mod=isinstance(o, types.ModuleType), known=callable(o) or isinstance(o, types.ModuleType) or hasattr(o, "__annotations__") or hasattr(o, "__annotate__"), rep=out(lambda: repr(o)), glob=ns(vars(o)) if isinstance(o, types.ModuleType) else [], chain=chain, tps=tps)
        a["outer"] = {**base.OUTER, "main": ns(main), "own": [*base.OUTER["own"], tps]}


def hints(h):
    o = h["x"]
    kw = {} if h["fmt"] is None else {"format": h["fmt"]}
    with owned(o):
        r = typing.get_type_hints(o, h["g"], h["l"], h["extras"], **kw)
        return [[k, ["s", v] if type(v) is str else enc(v)] for k, v in r.items()]


class Marks(type):
    """Records each new attribute, and refuses it with `exc`."""
    def __setattr__(cls, n, v):
        exc = type.__getattribute__(cls, "exc")
        if n.startswith("__no_"):
            if exc:
                raise exc[1](exc[2])
            LOG.append([id(cls), n, enc(v)])
        else:
            type.__setattr__(cls, n, v)

    def __dir__(cls):
        return type.__getattribute__(cls, "names")


LOG = []


class Func:
    """A callable, as the function of a bound method, that records the assignment or refuses it."""
    def __init__(self, exc):
        self.__dict__["exc"] = exc

    def __call__(self):
        pass

    def __setattr__(self, n, v):
        if self.exc:
            raise self.exc
        LOG.append([id(self), n, enc(v)])


class Unread:
    """An object one of whose names cannot be read."""
    def __init__(self, n, e):
        self.n, self.e = n, e

    def __getattribute__(self, n):
        if n == object.__getattribute__(self, "n"):
            raise object.__getattribute__(self, "e")
        return {"__qualname__": "C.f", "__name__": "f", "__module__": "m"}.get(n) or object.__getattribute__(self, n)


class Desc:
    def __init__(self, e):
        self.e = e

    def __get__(self, o, c):
        raise self.e


def attempt(x, qual, mod):
    """What ends the reading of the attribute, by the expressions of the body."""
    try:
        hasattr(x, "__qualname__") and x.__qualname__ != f"{qual}.{x.__name__}" or getattr(x, "__module__", None) != mod
    except Exception as e:
        return {"err": [type(e).__name__, str(e)]}


def ntree(rng, d, h):
    """A class with functions, methods, classes and other objects, some defined elsewhere, and its description."""
    q = rng.choice(["C", "A.C", ""])
    return nclass(rng, d, h, q, "C", "m")


def nclass(rng, d, h, qual, name, mod):
    exc = rng.choice([None] * 6 + [(True, TypeError, "t"), (False, ValueError, "v"), (False, AttributeError, "a")])
    c = Marks(name, (), {"exc": exc, "names": [], "__qualname__": qual, "__module__": mod})
    l = []
    for i in range(rng.randrange(5) if d else 0):
        n = rng.choice(["f", "g", "K"])
        q = rng.choice([f"{qual}.{n}"] * 4 + [n, f"B.{n}", f"{qual}.x"])
        m = rng.choice([mod] * 5 + ["k", None])
        k = rng.choice(["fn", "static", "meth", "cls", "other", "noq", "bad", "func"])
        key = f"k{i}"
        if k == "cls":
            x, j = nclass(rng, d - 1, h, q, n, m or "k")
            type.__setattr__(c, key, x)
        elif k == "bad":
            e = rng.choice([ValueError("r"), AttributeError("r"), TypeError("r")])
            x = rng.choice([Unread(rng.choice(["__qualname__", "__name__", "__module__"]), e), Desc(e), types.SimpleNamespace(__qualname__=q)])
            type.__setattr__(c, key, x)
            if type(x) is Desc:
                r = {"err": [type(e).__name__, str(e)]}
            else:
                r = attempt(x, qual, mod)
            j = {"k": "other", "i": 0, "n": n, "q": None, "m": m, "set": None, "l": [], "read": r}
        elif k == "func":
            e = rng.choice([None, None, TypeError("s"), ValueError("s")])
            f = Func(e)
            f.__dict__.update(__name__=n, __qualname__=q, __module__=m)
            h["fs"].append(f)
            type.__setattr__(c, key, types.MethodType(f, 1))
            j = {"k": "meth", "i": id(f), "f": id(f), "n": n, "q": q, "m": m, "set": e and [True, type(e).__name__, str(e)], "l": [], "read": None}
        elif k in ("other", "noq"):
            x = types.SimpleNamespace(__name__=n, __module__=m) if k == "noq" else types.SimpleNamespace(__name__=n, __qualname__=q, __module__=m)
            type.__setattr__(c, key, x)
            j = {"k": "other", "i": id(x), "n": n, "q": None if k == "noq" else q, "m": m, "set": None, "l": [], "read": None}
        else:
            def f(*a):
                pass
            f.__name__, f.__qualname__, f.__module__ = n, q, m
            h["fs"].append(f)
            type.__setattr__(c, key, f if k == "fn" else (staticmethod if k == "static" else classmethod)(f))
            j = {"k": "meth" if k == "meth" else "fn", "i": id(f), "f": id(f), "n": n, "q": q, "m": m, "set": None, "l": [], "read": None}
        c.names.append(key)
        l.append(j)
    h["cs"].append(c)
    return c, {"k": "cls", "i": id(c), "n": name, "q": qual, "m": mod, "set": exc and [exc[0], exc[1].__name__, exc[2]], "l": l, "read": None}


def ntc(h):
    LOG.clear()
    r = tdict.res(lambda: id(typing.no_type_check(h["x"])))
    fs = sorted((f for f in h["fs"] if type(f) is not Func), key=id)
    return [list(LOG), [[id(f), k, enc(v)] for f in fs for k, v in vars(f).items()], r]


def gen(rng):
    fn = rng.choice(FNS)
    if fn == "stubs" and rng.random() < .9:
        fn = "stub"
    h, a = {}, {}
    some = lambda n=3: [obj(rng) for _ in range(rng.randrange(n))]
    if fn in ("chints", "fhints"):
        genhints(rng, fn, h, a)
    if fn in proto.FNS:
        proto.gen(rng, fn, h, a)
    if fn in tdict.FNS:
        tdict.gen(rng, fn, h, a)
    if fn in ntuple.FNS:
        ntuple.gen(rng, fn, h, a)
    if fn in lazy.FNS:
        lazy.gen(rng, fn, h, a)
    if fn in attrs.FNS:
        attrs.gen(rng, fn, h, a, obj)
    if fn == "ntc":
        h.update(fs=[], cs=[])
        h["x"], a["t"] = ntree(rng, rng.randrange(4), h)
        a["plain"] = [id(f) for f in h["fs"] if type(f) is not Func]
    kwargs = lambda *more: {k: obj(rng) for k in rng.sample(["a", "b", "_roo", "k", *more], rng.randrange(4))}
    try:
        if fn in ("finalinit", "odummy", "anynew"):
            h.update(l=some(), kw=kwargs("_root"))
            a.update(l=list(map(enc, h["l"])), kw=kwe(h["kw"]))
            if fn == "anynew":
                h["c"] = rng.choice([Any, Any, Sub])
                a["any"] = h["c"] is Any
        elif fn == "sfinit":
            a.update(gn=rng.choice(STRS), gd=rng.choice([None, *STRS]))
        elif fn in ("sfattr", "sfconst", "typeform", "sfitem"):
            f = getattr(typing, rng.choice(FORMS))
            a.update(f=f._name, gn=f._name, gd=f.__doc__)
            h["f"] = f
            if fn == "sfattr":
                a["a"] = rng.choice(NAMES)
            elif fn == "sfconst":
                h.update(l=some(), kw=kwargs())
                if f is typing.TypeForm:
                    a["w"] = rng.choice(["mro", "repr", "reduce", "inst", "sub"])
                else:
                    a["w"] = rng.choice(["mro", "repr", "reduce", "call", "inst", "sub"])
                a.update(l=list(map(enc, h["l"])), kw=kwe(h["kw"]))
            else:
                h["x"] = obj(rng) if rng.random() < .5 else tuple(some(4))
                a.update(x=enc(h["x"]), typed=rng.random() < .5, f=rng.choice(STRS), gn=rng.choice(STRS), gd=None)
        elif fn == "anyinst":
            h.update(c=rng.choice([Any, Sub]), x=rng.choice([Sub(), 1, obj(rng)]))
            a.update(any=h["c"] is Any, sup=out(lambda: type.__instancecheck__(h["c"], h["x"])))
        elif fn == "anyrepr":
            h["c"] = rng.choice([Any, Sub, Sub2])
            a.update(any=h["c"] is Any, sup=type.__repr__(h["c"]))
        elif fn == "basecall":
            st = rng.choice(SETS)
            fails = rng.random() < .2
            R = make(st[2], st[1]) if st else Fails

            def new(cls, *args, **kw):
                if fails:
                    raise ValueError("call")
                r = object.__new__(R)
                r.__dict__["args"] = (*map(enc, args), *(x for k, v in kw.items() for x in (["s", k], enc(v))))
                return r
            O = type("Org", (), {"__new__": new})
            h.update(l=some(), kw=kwargs(), O=O, name=rng.choice([None, "", "List"]), inst=rng.random() < .7)
            a.update(o=["N"], name=h["name"], inst=h["inst"], call={"err": ["ValueError", "call"]} if fails else None, set=st and [st[0], st[1].__name__, st[2]], oname="Org", l=list(map(enc, h["l"])), kw=kwe(h["kw"]))
        elif fn == "baseattr":
            ann = rng.random() < .3
            o = rng.choice([list, dict, A1, Plain, typing.Literal])
            has = rng.random() < .8
            h.update(al=typing._AnnotatedAlias(o, (1,)) if ann else typing._GenericAlias(o, (int,), name=rng.choice([None, "", "List"])), ann=ann)
            if not has:
                del h["al"].__dict__["__origin__"]
            n = rng.choice(NAMES)
            a.update(o=["N"], name=h["al"]._name, inst=True, ann=ann, has=has, a=n, oname=out(lambda: o.__name__) if has else {"err": ["AttributeError", "__origin__"]})
            h["get"] = getattr(o, n, None)
            r = out(lambda: getattr(o, n) and None)
            a["get"] = r if type(r) is dict and "err" in r else ["N"]
        elif fn == "baseset":
            a["a"] = rng.choice(NAMES)
        elif fn == "basedir":
            h["al"] = rng.choice([List[int], A1[int], typing.Dict, Annotated[Plain, 1], typing.Callable[[int], str]])
            a.update(s=list(object.__dir__(h["al"])), d=dir(h["al"].__origin__))
        elif fn == "baseinst":
            h.update(al=rng.choice([List[int], A1[int], Annotated[int, 1], typing.Callable[[int], str]]), x=obj(rng), sub=rng.random() < .5)
            a.update(o=["N"], name=None, inst=True)
        elif fn == "sa":
            h.update(o=rng.choice(CLS[5:]), n=rng.choice([-1, 0, 1, 2]), inst=rng.random() < .5, name=rng.choice([None, "", *STRS]), d=some())
            a.update(o=enc(h["o"]), cn=h["o"].__name__, cm=h["o"].__module__, cq=h["o"].__qualname__, n=h["n"], inst=h["inst"], name=h["name"], d=list(map(enc, h["d"])))
        elif fn == "sasub":
            s = rng.choice(SGAS + [typing.Iterable, typing.Sequence, typing.Mapping])
            k = rng.choice(["special", "alias", "other", "other"])
            c = rng.choice(SGAS + [typing.Iterable, typing.Collection]) if k == "special" else rng.choice([List[int], A1[int], Annotated[int, 1]]) if k == "alias" else rng.choice([*CLS, 1, None, "x", Union[int, str], list[int]])
            co = c.__origin__ if k == "special" else c
            num = {}
            h.update(s=s, c=c, inst=k == "other" and isinstance(c, type) and rng.random() < .3)
            r = out(lambda: issubclass(co, s.__origin__))
            a.update(k=k, o=["c", 1000], c=["c", 2000], r=r)
        elif fn in ("cast", "asserttype"):
            h.update(t=obj(rng), x=obj(rng))
            a.update(t=enc(h["t"]), x=enc(h["x"]))
        elif fn == "reveal":
            h["x"] = obj(rng)
            a.update(x=enc(h["x"]), q=repr(type(h["x"]).__name__))
        elif fn == "never":
            h["x"] = rng.choice([obj(rng), "x" * rng.choice([97, 98, 99, 100, 200]), VALS[7][2]])
            a["r"] = out(lambda: repr(h["x"]))
        elif fn == "mark":
            st = rng.choice(MARKS)
            a.update(w=rng.choice(["final", "override", "disjoint_base"]), set=st and [st[0], st[1].__name__, st[2]], x=["N"])
            if st and a["w"] == "disjoint_base":
                a["set"][0] = rng.random() < .5
            h["st"] = st
        elif fn == "isproto":
            x = h["x"] = rng.choice(PROTOS) if rng.random() < .7 else type("K", (), {"_is_protocol": rng.choice([0, None, 1, "X", True, False, "", 1.0])})
            fl = getattr(x, "_is_protocol", False)
            a.update(t=isinstance(x, type), flag=enc(fl), truth=bool(fl), p=x is Protocol)
        elif fn == "members":
            x = h["x"] = rng.choice(PROTOS)
            a.update(p=bool(typing.is_protocol(x)), rep=out(lambda: repr(x)), attrs=out(lambda: list(x.__protocol_attrs__)))
        elif fn == "transform":
            h.update(l=[obj(rng) for _ in range(5)], kw=kwargs(), bad=rng.random() < .3)
            a.update(l=list(map(enc, h["l"])), kw=kwe(h["kw"]), set={"err": ["ValueError", "v"]} if h["bad"] else None)
        elif fn == "istd":
            h["x"] = rng.choice([TD, dict, TypedDict, 1, obj(rng), *PROTOS])
            a["r"] = type(h["x"]) is typing._TypedDictMeta
        elif fn == "pickle":
            h.update(p=rng.choice([P, Q]), kwargs=rng.random() < .5)
            a.update(x=enc(h["p"]), kwargs=h["kwargs"])
        elif fn == "warn":
            a["n"] = rng.choice(STRS)
            a["q"] = repr(a["n"])
        elif fn == "overload":
            row = lambda i: [i, *(rng.choice([None, *v]) if rng.random() < .15 else rng.choice(v) for v in (["m", "n"], ["f", "C.f"], [1, 2, 3, 7]))]
            a.update(fs=[row(i) for i in range(rng.randrange(9))], qs=[row(100 + i) for i in range(4)], clear=rng.random() < .1)
            h["wrap"] = rng.random() < .3
        elif fn == "newtype":
            h["x"] = obj(rng)
            a.update(caller=rng.choice(["m", "typing", "a.b", "__main__"]), n=rng.choice(STRS), x=enc(h["x"]), sub=rng.choice(["K", "é", "a'b"]))
            a["q"] = repr(a["sub"])
        elif fn == "stub":
            n = a["n"] = rng.choice(STUBS)
            h.update(self=kwargs(), l=[obj(rng) for _ in range(rng.randint(*ARGC.get(n, (0, 0))))])
            a.update(self=kwe(h["self"]), l=list(map(enc, h["l"])))
        elif fn == "scope":
            ps = [rng.choice([T, S, PARS[2], P, typing.TypeVar("T")]) for _ in range(rng.randrange(5))]
            ns = lambda: {k: rng.choice([int, 1, None]) for k in rng.sample(["T", "S", "P", "x", "D"], rng.randrange(5))}
            h.update(ps=ps, g=ns(), d=ns(), cls=rng.random() < .5)
            a.update(ps=[[p.__name__, ["c", 500 + next(i for i, q in enumerate(ps) if q is p)]] for p in ps], g=kwe(h["g"]), d=kwe(h["d"]), cls=h["cls"])
        elif fn == "uga":
            U = typing._UnionGenericAlias
            w = a["w"] = rng.choice(["inst", "sub", "eq", "new"])
            h["bad"] = rng.random() < .3
            a["warn"] = {"err": ["DeprecationWarning", None]} if h["bad"] else None
            x = h["x"] = rng.choice([U, Union, int, Union[int, str], 1, tree(rng, 1), None])
            if w == "inst":
                a["r"] = out(lambda: isinstance(x, Union))
            elif w == "sub":
                a["r"] = out(lambda: issubclass(x, Union))
            elif w == "eq":
                a.update(s=x is U, u=x is Union)
            else:
                h["x"] = tuple(some(4)) if rng.random() < .8 else obj(rng)
                a["x"] = enc(h["x"])
        elif fn == "iter":
            x = h["x"] = rng.choice([tree(rng, 1), Generic[T], Protocol[T], typing.ClassVar[int]])
            if not isinstance(x, typing._GenericAlias):
                return None
            a["x"] = enc(x)
        elif fn in ("geneq", "anneq"):
            x = rng.choice([tree(rng, 1), tree(rng, 2), List[list], Annotated[list, 1]]) if fn == "geneq" else Annotated[obj(rng), rng.choice([1, "x", int]), *some(2)]
            if not isinstance(x, typing._GenericAlias):
                return None
            y = again(rng, x) if rng.random() < .6 else rng.choice([obj(rng), Annotated[list, 1], List[list], List[int]])
            if rng.random() < .2 and type(x) is typing._AnnotatedAlias:
                y = rng.choice([typing._AnnotatedAlias(x.__origin__, (2,)), typing._AnnotatedAlias(list, x.__metadata__)])
            h.update(x=x, y=y)
            a.update(x=enc(x), y=enc(y))
        elif fn == "lithash":
            h["l"] = [rng.choice([*(v for _, _, v in VALS), [1], "X", None, (1, [2])]) for _ in range(rng.randrange(5))]
            a["l"] = list(map(enc, h["l"]))
    except (Skip, TypeError, AttributeError, SyntaxError, ValueError):
        return None
    if fn in ("uga", "geneq", "anneq") and any(unh(x) for x in h.values()):
        return None
    if a.get("warn"):
        a["warn"]["err"][1] = WARNED
    c = {"mod": "corelibs", "fn": "typingb." + fn, "a": a, "k": len(HID)}
    if fn in ("uga", "iter", "lithash", "chints", "fhints", "tdnew", "tdquals", *ntuple.FNS, *attrs.FNS):
        c["env"] = ENV
    if fn in ("psub", "prc", "tdnew"):
        c["env"] = proto.ENV
    HID[c["k"]] = h
    return c


with warnings.catch_warnings(record=True) as _w:
    warnings.simplefilter("always")
    isinstance(1, typing._UnionGenericAlias)
    WARNED = str(_w[0].message)


def uga(h, a):
    U, x = typing._UnionGenericAlias, h["x"]
    M = type(U)
    assert hash(U) == hash(Union)
    with warnings.catch_warnings():
        warnings.simplefilter("error" if h["bad"] else "ignore")
        if a["w"] == "eq":
            r = M.__eq__(U, x)
            return None if r is NotImplemented else r
        return enc(U(None, x)) if a["w"] == "new" else isinstance(x, U) if a["w"] == "inst" else issubclass(x, U)


def basecall(h, a):
    al = typing._GenericAlias(h["O"], (int,), inst=h["inst"], name=h["name"])
    r = al(*h["l"], **h["kw"])
    assert a["set"] is not None or r.__orig_class__ is al
    return ["t", list(r.__dict__["args"])]


def baseattr(h, a):
    r = (typing._AnnotatedAlias if h["ann"] else typing._BaseGenericAlias).__getattr__(h["al"], a["a"])
    if a["a"] in ("__name__", "__qualname__"):
        return ["s", r]
    assert r is h["get"] or r == h["get"]
    return ["N"]


def baseset(h, a):
    O = type("Org", (), {})
    al = typing._GenericAlias(O, (int,))
    before = dict(vars(O))
    v = object()
    typing._BaseGenericAlias.__setattr__(al, a["a"], v)
    if al.__dict__.get(a["a"]) is v:
        assert dict(vars(O)) == before
        raise SELF(a["a"])
    assert vars(O)[a["a"]] is v
    raise ORIGIN(a["a"])


SELF, ORIGIN = type("self", (Exception,), {}), type("origin", (Exception,), {})


def mark(h, a):
    n = f"__{a['w']}__"
    st, seen = h["st"], []

    class K:
        def __setattr__(self, name, value):
            seen.append((name, value))
            if st:
                raise st[1](st[2])
    k = K()
    try:
        assert getattr(typing, a["w"])(k) is k
    finally:
        assert seen == [(n, True)] and seen[0][1] is True
    return ["N"]


def transform(h, a):
    keys = ["eq_default", "order_default", "kw_only_default", "frozen_default", "field_specifiers"]
    dec = typing.dataclass_transform(**dict(zip(keys, h["l"])), **h["kw"])
    if h["bad"]:
        return dec(make("v")())
    f = Fails()
    assert dec(f) is f
    (n, d), = vars(f).items()
    return n + json.dumps([[k, kwe(v) if k == "kwargs" else enc(v)] for k, v in d.items()], separators=(",", ":"), ensure_ascii=False)


def overload(h, a):
    ids = {}

    def fn(row):
        i, m, q, l = row
        if None not in row:
            g = (lambda: 0)
            g = types.FunctionType(g.__code__.replace(co_firstlineno=l), {})
            g.__module__, g.__qualname__ = m, q
        else:
            g = F(**{k: v for k, v in (("__module__", m), ("__qualname__", q), ("__code__", l and F(co_firstlineno=l))) if v is not None})
            if m is None:
                g = NoMod(g.__dict__)
        if h["wrap"]:
            g = F(__func__=g)
        ids[id(g)] = i
        keep.append(g)
        return g
    keep, backs = [], []
    typing.clear_overloads()
    for r in a["fs"]:
        backs.append("dummy" if typing.overload(fn(r)) is typing._overload_dummy else None)
    if a["clear"]:
        typing.clear_overloads()
    qs = [fn(r) for r in a["qs"]]
    g = [[m, [[q, [[n, ids[id(f)]] for n, f in l.items()]] for q, l in d.items()]] for m, d in typing._overload_registry.items()]
    rs = [common.py_result(lambda: [ids[id(f)] for f in typing.get_overloads(q)]) for q in qs]
    typing.clear_overloads()
    for r in rs:
        if "exc" in r:
            r["msg"] = "~"
    return [g, rs, backs]


class NoMod:
    """An object without `__module__`."""
    def __init__(self, d):
        self.__dict__.update(d)

    def __getattribute__(self, n):
        if n == "__module__":
            raise AttributeError(n)
        return object.__getattribute__(self, n)


def newtype(h, a):
    g = {"__name__": a["caller"], "NewType": typing.NewType, "x": h["x"]}
    exec(f"r = NewType({a['n']!r}, x)", g)
    r = g["r"]
    return [r.__qualname__, r.__name__, enc(r.__supertype__), r.__module__, repr(r), r.__reduce__(), common.py_result(lambda: types.new_class(a["sub"], (r,)))]


def stub(h, a):
    c, n = a["n"].split(".")
    f = vars(getattr(typing, c))[n]
    self = Fails()
    vars(self).update(h["self"])
    r = common.py_result(lambda: enc((f.fget if isinstance(f, property) else f)(self, *h["l"])))
    return [kwe(vars(self)), r]


def eqm(cls, x, y):
    r = cls.__eq__(x, y)
    assert out(lambda: typing._GenericAlias.__hash__(x)) == out(lambda: hash((x.__origin__, x.__args__))) and (cls is typing._GenericAlias or out(lambda: hash(x)) == out(lambda: hash((x.__origin__, x.__metadata__))))
    return None if r is NotImplemented else r


def scope(h, a):
    g, d, ps = h["g"], h["d"], h["ps"]
    g0, d0 = dict(g), dict(d)
    r = typing._add_type_params_to_scope(ps, g, d, h["cls"])
    assert g == g0 and d == d0 and (not ps) == (r[0] is g and r[1] is d)
    e = lambda x: next((["c", i + 500] for i, p in enumerate(ps) if p is x), None) or enc(x)
    return [[[k, e(v)] for k, v in x.items()] for x in r]


def warned(f):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        old, seen = warnings.warn, []
        warnings.warn = lambda m, category=None, stacklevel=1: seen.append([m, category.__name__, stacklevel])
        try:
            f()
        finally:
            warnings.warn = old
    return seen[0]


def reveal(x):
    with contextlib.redirect_stderr(io.StringIO()) as f:
        r = typing.reveal_type(x)
    assert r is x
    return [f.getvalue(), enc(r)]


def sfitem(h, a):
    def f(self, *p):
        return (["s", a["gn"]], ["s", self._name], *map(enc, p))
    s = (typing._TypedCacheSpecialForm if a["typed"] else typing._SpecialForm)(f)
    s._name = a["f"]
    return ["t", list(s[h["x"]])]


def sfinit(a):
    f = F(__name__=a["gn"], __doc__=a["gd"])
    s = typing._SpecialForm(f)
    assert s._getitem is f
    return [s._name, s.__doc__]


def same(x, y):
    assert x is y
    return enc(x)


def sa(h, a):
    s = typing._SpecialGenericAlias(h["o"], h["n"], inst=h["inst"], name=h["name"], defaults=tuple(h["d"]))
    return [enc(s.__origin__), s._name, s._inst, s._nparams, [enc(x) for x in s._defaults], s.__doc__, repr(s), s.__reduce__()]


def run(c):
    h, a, fn = HID[c["k"]], c["a"], c["fn"][8:]
    for clear in typing._cleanups:  # see bugs/corelibs-typing-cache-union-parameter-order.yaml
        clear()
    if fn in proto.FNS:
        return allout(lambda: proto.run(fn, h, a))
    if fn in tdict.FNS:
        return allout(lambda: tdict.run(fn, h, a))
    if fn in attrs.FNS:
        return allout(lambda: attrs.run(fn, h, a))
    if fn in ntuple.FNS:
        return allout(lambda: ntuple.run(fn, h, a))
    if fn in lazy.FNS:
        return allout(lambda: lazy.run(fn, h, a))
    x = h.get("x")
    f = h.get("f")
    con = {"mro": lambda: f.__mro_entries__(tuple(h["l"])), "repr": lambda: repr(f), "reduce": lambda: f.__reduce__(), "call": lambda: f(*h["l"], **h["kw"]), "inst": lambda: isinstance(1, f), "sub": lambda: issubclass(int, f)}
    fs = {"finalinit": lambda: typing._Final.__init_subclass__(*h["l"], **h["kw"]), "sfinit": lambda: sfinit(a), "sfattr": lambda: typing._SpecialForm.__getattr__(f, a["a"]), "sfconst": lambda: con[a["w"]](), "typeform": lambda: same(typing.TypeForm(x), x), "sfitem": lambda: sfitem(h, a),
          "anyinst": lambda: isinstance(x, h["c"]), "anyrepr": lambda: repr(h["c"]), "anynew": lambda: type(h["c"].__new__(h["c"], *h["l"], **h["kw"])) is h["c"] and "new", "basecall": lambda: basecall(h, a), "baseattr": lambda: baseattr(h, a), "baseset": lambda: baseset(h, a),
          "basedir": lambda: dir(h["al"]), "baseinst": lambda: issubclass(int, h["al"]) if h["sub"] else isinstance(x, h["al"]), "sa": lambda: sa(h, a), "sasub": lambda: typing._SpecialGenericAlias.__subclasscheck__(h["s"], h["c"]),
          "cast": lambda: same(typing.cast(h["t"], x), x), "asserttype": lambda: same(typing.assert_type(x, h["t"]), x), "reveal": lambda: reveal(x), "never": lambda: typing.assert_never(x), "odummy": lambda: typing._overload_dummy(*h["l"], **h["kw"]), "mark": lambda: mark(h, a),
          "isproto": lambda: enc(typing.is_protocol(x)), "members": lambda: sorted(typing.get_protocol_members(x)), "transform": lambda: transform(h, a), "istd": lambda: typing.is_typeddict(x),
          "pickle": lambda: (lambda r: [r[0].__name__, [enc(y) for y in r[1]]])(copyreg.dispatch_table[typing.ParamSpecKwargs if h["kwargs"] else typing.ParamSpecArgs](h["p"].kwargs if h["kwargs"] else h["p"].args)),
          "warn": lambda: warned(lambda: typing._deprecation_warning_for_no_type_params_passed(a["n"])), "overload": lambda: overload(h, a), "newtype": lambda: newtype(h, a), "stub": lambda: stub(h, a), "stubs": lambda: STUBS, "scope": lambda: scope(h, a), "uga": lambda: uga(h, a),
          "geneq": lambda: eqm(typing._GenericAlias, x, h["y"]), "chints": lambda: hints(h), "fhints": lambda: hints(h), "ntc": lambda: ntc(h), "anneq": lambda: eqm(typing._AnnotatedAlias, x, h["y"]),
          "iter": lambda: [enc(y) for y in typing._GenericAlias.__iter__(x)], "lithash": lambda: hash(typing._LiteralGenericAlias(Literal, tuple(h["l"]))) and None}
    r = allout(fs[fn])
    if fn in ("basedir", "members") and "ok" in r:
        r["ok"] = sorted(r["ok"])
    return r


if __name__ == "__main__":
    common.main(gen, run)
