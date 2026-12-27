"""Differential test of Lib/typing.py against lean/PyLean/CoreLibs/TypingMod.

Usage: python3 difftest/corelibs_typing_diff.py [--cases N] [--seed S]

The objects are real ones: aliases that typing, types.GenericAlias and Union have made from classes, special forms, type parameters, forward references and other values.
"""

import collections.abc
import contextlib
import sys
import types
import typing
import warnings
from annotationlib import ForwardRef, type_repr
from typing import Annotated, Any, Callable, ClassVar, Concatenate, Dict, Final, Generic, List, Literal, Optional, ParamSpec, Protocol, Tuple, TypeVar, TypeVarTuple, Union, Unpack

import common

warnings.simplefilter("ignore")
T, S = TypeVar("T"), TypeVar("S", covariant=True)
D, D2 = TypeVar("D", default=int), TypeVar("D2", default=List[T])
P, Q = ParamSpec("P"), ParamSpec("Q", default=[int, str])
Ts, Us = TypeVarTuple("Ts"), TypeVarTuple("Us", default=Unpack[Tuple[str, int]])
Vs = TypeVarTuple("Vs")
PARS = [T, S, D, D2, P, Q, Ts, Us, Vs]


class BadMeta(type):
    def __repr__(cls):
        raise ValueError("bad class repr")


class Bad(metaclass=BadMeta):
    pass


class Plain:
    pass


class A1(Generic[T]):
    pass


class A2(Generic[T, S]):
    pass


class AD(Generic[T, D]):
    pass


class AP(Generic[P]):
    pass


class ATP(Generic[T, P]):
    pass


class AV(Generic[*Ts]):
    pass


class AVS(Generic[T, *Ts, S]):
    pass


class AVD(Generic[T, *Us]):
    pass


class AQ(Generic[T, Q]):
    pass


class APV(Generic[P, *Ts]):
    pass


class A0(A1[int]):
    pass


class NoSuper:
    def __init_subclass__(cls):
        pass


class NS(NoSuper, Generic[T]):
    pass


CLS = [type(None), Generic, Protocol, Any, collections.abc.Callable, tuple, typing._TypingEllipsis, list, int, str, dict, Union, Bad, Plain, A1, A2, AD, AP, ATP, AV, AVS, AVD, AQ, APV, A0, NS, collections.abc.Generator, collections.abc.AsyncGenerator, contextlib.AbstractContextManager, collections.abc.Hashable]


class Unh:
    __hash__ = None

    def __repr__(self):
        return "unh"


class BadRep:
    def __repr__(self):
        raise ValueError("bad repr")

    def __str__(self):
        return "S"


def func():
    pass


NEW1, NEW2 = typing.NewType("NEW1", int), typing.NewType("NEW2", str)
VALS = [(1, 0, 1), (1, 1, True), (1, 2, 1.0), (0, 0, 0), (0, 1, False), (2, 3, b"ab"), (3, 4, Unh()), (4, 5, BadRep()), (5, 6, func), (6, 7, len), (7, 8, "x".join), (8, 9, NEW1), (9, 9, NEW2)]
STRS = ["int", "X", "x y", "list[int]", "", "*Ts", "(", "'a'", "é", "x\0", "a.b", "  Y"]
class Owner:
    pass


Owner.__type_params__ = (T, S)
OWNERS = [Plain, func, A1, Owner]
TEXTS = ["list['N1']", "list[list['N1']]", "dict[str, 'N2']", "tuple['N3', ...]", "'N3'", "int | list['N2']", "'list[1'", "tuple[*tuple['N1', ...]]", "[1, None]"]
NAMES = ["N1", "N2", "N3", "T", "S", "int", "qq"]
MOD = types.ModuleType("m")
sys.modules["m"] = MOD
MOD.N1 = str
MOD.N2 = "list['N1']"
MOD.T = int
FORMS = ["ClassVar", "Final", "Optional", "Literal", "LiteralString", "NoReturn", "Never", "Self", "TypeAlias", "Concatenate", "TypeGuard", "TypeIs", "Unpack", "Required", "NotRequired", "ReadOnly", "Annotated", "TypeForm"]
KIND = {typing._GenericAlias: "plain", typing._CallableGenericAlias: "callable", typing._LiteralGenericAlias: "literal", typing._ConcatenateGenericAlias: "concat", typing._UnpackGenericAlias: "unpack"}


def err(e):
    return {"err": [type(e).__name__, str(e)]}


def out(f):
    try:
        return f()
    except Exception as e:
        return err(e)


class Skip(Exception):
    pass


def enc(o):
    if o is None:
        return ["N"]
    if o is ...:
        return ["E"]
    for i, p in enumerate(PARS):
        if o is p:
            return [{TypeVar: "tv", ParamSpec: "ps", TypeVarTuple: "tvt"}[type(p)], i]
    for v, t, x in VALS:
        if o is x or type(o) is type(x) and type(o) in (int, bool, float, bytes) and o == x:
            return ["v", v, t]
    t = type(o)
    if isinstance(o, type):
        return ["c", CLS.index(o)] if o in CLS else skip(o)
    if t is str:
        return ["s", o] if o in STRS or o in TEXTS or o in NAMES or o == "list[1" else skip(o)
    if t in (tuple, list):
        return ["t" if t is tuple else "l", [enc(x) for x in o]]
    if t is typing._AnnotatedAlias:
        return ["a", enc(o.__origin__), [enc(x) for x in o.__metadata__]]
    if t in KIND:
        return ["g", KIND[t], enc(o.__origin__), [enc(x) for x in o.__args__], o._name, o._inst]
    if isinstance(o, types.GenericAlias):
        return ["G", enc(o.__origin__), [enc(x) for x in o.__args__], o.__unpacked__]
    if t is Union:
        return ["u", [enc(x) for x in o.__args__]]
    if t is ForwardRef:
        return ["f", o.__forward_arg__, o.__forward_module__, None if o.__owner__ is None else OWNERS.index(o.__owner__), o.__forward_is_argument__, o.__forward_is_class__]
    if isinstance(o, typing._SpecialForm):
        return ["F", o._name]
    if isinstance(o, typing._SpecialGenericAlias):
        return ["S", o._name]
    return skip(o)


def skip(o):
    raise Skip(repr(o)[:200])


def crep(p):
    """`_Py_typing_type_repr`, by the repr of a types.GenericAlias."""
    return out(lambda: repr(types.GenericAlias(int, (p,)))[4:-1])


def comp(s):
    try:
        ForwardRef(s).__forward_code__
    except SyntaxError as e:
        return {"err": ["SyntaxError", "c"]}
    except Exception as e:
        return err(e)


CPAR = [None if c in (NS, Generic, Protocol) or not issubclass(c, Generic) else c.__parameters__ for c in CLS]
ENV = {"cls": [[out(lambda: repr(c)), type_repr(c), None if p is None else [enc(x) for x in p]] for c, p in zip(CLS, CPAR)],
       "vals": [[v, t, out(lambda: repr(x)), out(lambda: str(x)), out(lambda: type_repr(x)), crep(x), out(lambda: (hash(x), None)[1])] for v, t, x in VALS],
       "pars": [[repr(p), enc(p.__default__) if p.has_default() else None] for p in PARS],
       "strs": [[s, repr(s), comp(s)] for s in [*dict.fromkeys(STRS + ["m", "pm", "list[1"] + TEXTS + NAMES)]], "owners": [repr(o) for o in OWNERS],
       "sgas": [[s._name, enc(s.__origin__)] for s in (List, Dict, Tuple, Callable)]}


nsj = lambda d: None if d is None else [[k, enc(v)] for k, v in d.items() if not k.startswith("__")]
OUTER = {"texts": [[s, enc(eval(s))] for s in TEXTS], "builtins": [["int", enc(int)]], "main": [["T", enc(T)], ["S", enc(S)]], "m": nsj(vars(MOD)), "own": [[], [], [], [["T", enc(T)], ["S", enc(S)]]]}


def fref(rng):
    return ForwardRef(rng.choice(TEXTS + NAMES * 2), module=rng.choice([None, None, "m", "pm"]), owner=rng.choice([None, *OWNERS]), is_class=rng.random() < .5, is_argument=rng.random() < .8)


def etree(rng, d):
    """A type with forward references."""
    k = rng.random()
    if d <= 0 or k < .3:
        return rng.choice([fref(rng), fref(rng), fref(rng), int, T, None, List[T], "N1"])
    a, b = etree(rng, d - 1), etree(rng, d - 1)
    st = lambda x: rng.choice(TEXTS[:-1] + NAMES) if rng.random() < .4 else x
    return rng.choice([lambda: list[st(a)], lambda: dict[st(a), st(b)], lambda: List[a], lambda: Dict[a, b], lambda: Union[a, b], lambda: Annotated[a, 1], lambda: collections.abc.Callable[[st(a)], st(b)], lambda: Callable[[a], b], lambda: tuple[st(a), ...],
                       lambda: next(iter(tuple[st(a), ...])), lambda: Unpack[Tuple[a, b]], lambda: AP[[st(a)]], lambda: Optional[a], lambda: ClassVar[a]])()


def rns(rng):
    return None if rng.random() < .3 else {n: rng.choice([int, str, "N1", "N2", "N3", "list['N1']", etree(rng, 1), None, List[int]]) for n in rng.sample(NAMES[:5], rng.randrange(4))}


class BH:
    def __hash__(self):
        raise ValueError("bh")


XS = [(1, 0, 1), (1, 1, True), (1, 2, 1.0), (0, 0, 0), (2, 3, b"ab"), (3, 4, Unh()), (4, 5, BH())]


class Base:
    fail = None
    seen = None

    def __init_subclass__(cls, *args, **kw):
        Base.seen = args, kw
        if Base.fail:
            raise Base.fail


def leaf(rng):
    k = rng.random()
    if k < .35:
        return rng.choice([int, str, list, Plain, dict, int, str])
    if k < .72:
        return rng.choice(PARS[:6] + [T, S, T, S, P])
    if k < .76:
        return rng.choice([Any, Generic, Protocol, Bad, type(None), tuple, A1, A2])
    if k < .80:
        return rng.choice(VALS)[2]
    if k < .84:
        return rng.choice(["int", "X", "list[int]", "'a'", "x y"])
    if k < .88:
        return getattr(typing, rng.choice(FORMS))
    if k < .9:
        return rng.choice([List, Dict, Tuple, Callable])
    if k < .93:
        return None
    if k < .95:
        return ...
    if k < .97:
        return ForwardRef(rng.choice(["int", "X"]), module=rng.choice([None, "m"]), owner=rng.choice([None, *OWNERS]), is_class=rng.random() < .5, is_argument=rng.random() < .8)
    return rng.choice([Unpack[Ts], Unpack[Us], *Vs])


def arg(rng, d):
    """Something that can be an argument of an alias."""
    k = rng.random()
    if d <= 0 or k < .4:
        return leaf(rng)
    if k < .5:
        return rng.choice([Unpack[Ts], Unpack[Ts], Unpack[Us], *Ts, *tuple[int, str], *tuple[int, ...], Unpack[Tuple[str, ...]], Unpack[Tuple[()]], *tuple[T, S]])
    if k < .55:
        return [arg(rng, d - 1) for _ in range(rng.randrange(3))]
    if k < .57:
        return tuple(arg(rng, d - 1) for _ in range(rng.randrange(3)))
    return tree(rng, d)


def tree(rng, d):
    """An alias or a union; one that is refused is tried again."""
    for _ in range(20):
        k = rng.randrange(16)
        a = [arg(rng, d - 1) for _ in range(rng.choice([1, 1, 2, 2, 2, 3]))]
        ta = tuple(a) if len(a) > 1 else a[0]
        try:
            r = [lambda: List[a[0]], lambda: Dict[ta], lambda: list[ta], lambda: dict[ta], lambda: tuple[tuple(a)], lambda: Tuple[tuple(a)], lambda: Union[tuple(a)], lambda: Callable[a[:-1], a[-1]], lambda: collections.abc.Callable[a[:-1], a[-1]], lambda: Annotated[a[0], 1, *a[1:]],
                 lambda: Callable[rng.choice([P, Concatenate[int, P], Concatenate[T, Q], ...]), a[0]], lambda: rng.choice(CLS[13:24])[ta], lambda: Literal[ta], lambda: rng.choice([ClassVar, Final, typing.TypeGuard, typing.Required, Unpack, Optional])[a[0]],
                 lambda: Concatenate[(*a, P)], lambda: collections.abc.Callable[rng.choice([P, Concatenate[int, P], ...]), a[0]]][k]()
            enc(r)
            return r
        except (TypeError, SyntaxError, AttributeError, ValueError, Skip):
            pass
    return List[T]


def obj(rng):
    return tree(rng, rng.choice([1, 1, 2, 3])) if rng.random() < .6 else arg(rng, 1)


def objs(rng, n=4):
    return [obj(rng) for _ in range(rng.randrange(n))]


def subs(rng, ps):
    """Arguments for these parameters, most often of the right kind and number."""
    r = []
    for p in ps:
        k = rng.random()
        if k < .06:
            continue
        if isinstance(p, ParamSpec):
            r.append(rng.choice([[arg(rng, 1) for _ in range(rng.randrange(3))], [int, T], ..., P, Q, Concatenate[int, P], (int, str), arg(rng, 1)]))
        elif isinstance(p, TypeVarTuple):
            r += [rng.choice([arg(rng, 1), int, T]) for _ in range(rng.choice([0, 1, 2]))]
            if k > .8:
                r.append(rng.choice([*tuple[int, ...], *Ts, *tuple[int, str]]))
        else:
            r.append(arg(rng, 1) if k < .6 else rng.choice([int, T, S, str, List[T]]))
    if rng.random() < .05:
        r.append(arg(rng, 1))
    if rng.random() < .1:
        r.insert(rng.randrange(len(r) + 1), rng.choice([*tuple[str, ...], *tuple[int, str], Unpack[Tuple[int, ...]]]))
    return r[0] if len(r) == 1 and rng.random() < .8 and not isinstance(r[0], tuple) else tuple(r)


WHAT = ["makefwd", "convert", "check", "check", "check", "paramexpr", "unflatten", "typerepr", "typerepr", "repr", "repr", "collect", "collect", "collect", "params", "checkspec", "unpackargs", "unpackedargs", "flatten", "dedup", "unpackedtvt", "typevarlike", "tvsubst", "pssubst", "psprep", "tvtprep", "tvtprep",
        "classgetitem", "classgetitem", "getitem", "getitem", "getitem", "getitem", "getitem", "union", "union", "copywith", "eq", "liteq", "hashable", "form", "form", "form", "form", "sga", "sga", "sga", "reduce", "origin", "args", "strip", "strip", "mro", "mro", "evaltype", "evaltype", "evaltype", "evalfwd", "evalfwd", "initsub", "initsub", "tpcache"]
SGAS = [List, Dict, Tuple, Callable, typing.Generator, typing.AsyncGenerator, typing.ContextManager, typing.Hashable]
HID = {}


def generic(rng):
    return rng.choice([Generic[T], Generic[T, S], Protocol[S, T], Generic[P], Generic[T, *Ts], Generic[D], Protocol[T, D]])


def gen(rng):
    fn = rng.choice(WHAT)
    h = {}
    a = {}

    def put(k, o):
        h[k] = o
        a[k] = [enc(x) for x in o] if k in ("l", "ps", "m", "d") else enc(o)
    try:
        if fn in ("makefwd", "convert", "check"):
            put("x", rng.choice(STRS) if fn == "makefwd" and rng.random() < .9 or rng.random() < .15 else rng.choice([getattr(typing, rng.choice(FORMS)), Generic, Protocol, generic(rng), ClassVar[int], Final[int], None, (1, int), tuple("é" for _ in range(40))]) if rng.random() < .4 else obj(rng))
            a.update(module=rng.choice([None, None, "m"]), owner=rng.choice([None, None, 0, 1]), isarg=rng.random() < .6, allow=rng.random() < .4, msg=rng.choice(["M.", "é {x}", ""]), parent=rng.choice([None, {"m": rng.choice([None, "pm"]), "o": rng.choice([None, 1, 2])}]))
        elif fn in ("paramexpr", "typerepr", "repr", "params", "unpackedargs", "unpackedtvt", "typevarlike", "tvsubst", "pssubst", "hashable"):
            put("x", rng.choice([[int], (T, str), [T, "X"], [None, (1,)], P, ..., Concatenate[int, P], List[int], "X", 1]) if fn == "pssubst" and rng.random() < .5 else obj(rng))
            if fn == "params" and isinstance(h["x"], type):
                return None
        elif fn == "eq":
            x = obj(rng)
            put("x", x)
            put("y", obj(rng) if rng.random() < .3 else again(rng, x))
            if rng.random() < .15:
                p = [List[list], Annotated[list, 1], Annotated[list, True], Annotated[list, 1, 2], Annotated[dict, 1], Tuple[tuple], Annotated[tuple, 1], A1[A1], Annotated[A1, 1]]
                f = rng.choice([lambda x: x, lambda x: Dict[str, x], lambda x: Union[x, int], lambda x: [x, int]])
                put("x", f(rng.choice(p)))
                put("y", f(rng.choice(p)))
        elif fn == "form":
            a["f"] = rng.choice(FORMS + ["Literal", "Concatenate", "Annotated", "Optional"])
            x = [obj(rng) for _ in range(rng.choice([0, 1, 2, 2, 3]))]
            if a["f"] == "Literal":
                x = [rng.choice([v for _, _, v in VALS] + ["X", None, Literal[1, 2], Literal["X", True], int]) if rng.random() < .8 else y for y in x + x]
            if a["f"] == "Concatenate" and rng.random() < .8:
                x.append(rng.choice([P, ..., Q]))
            put("x", rng.choice([getattr(typing, rng.choice(FORMS)), *map(obj, [rng])]) if rng.random() < .3 else x[0] if len(x) == 1 and rng.random() < .9 else tuple(x))
        elif fn == "sga":
            s = rng.choice(SGAS)
            a.update(n=getattr(s, "_nparams"), name=s._name, inst=s._inst)
            put("o", s.__origin__)
            put("d", list(s._defaults))
            h["s"] = s
            x = [obj(rng) for _ in range(rng.choice([0, 1, 1, 2, 2, 2, 3, 4]))]
            if s is Callable and rng.random() < .8:
                x = [rng.choice([[obj(rng) for _ in range(rng.randrange(3))], ..., P, Concatenate[int, P], (int, "X"), obj(rng)]), rng.choice([obj(rng), int])]
            if s is Tuple and rng.random() < .3:
                x.append(...)
            put("x", x[0] if len(x) == 1 and rng.random() < .9 else tuple(x))
        elif fn == "reduce":
            x = tree(rng, 2)
            if not isinstance(x, typing._GenericAlias):
                return None
            put("x", x)
        elif fn in ("origin", "args", "strip"):
            put("x", rng.choice([Generic, obj(rng), typing.Required[Annotated[int, 1]], List[typing.ReadOnly[obj(rng)]]]) if rng.random() < .3 else tree(rng, 3))
        elif fn == "mro":
            x = rng.choice([tree(rng, 1), generic(rng), generic(rng), A1[int], List[int], Callable[[int], str]])
            if not isinstance(x, typing._GenericAlias):
                return None
            l = [rng.choice([int, A1, Generic, Protocol, list, Plain, generic(rng), List[int], A1[T], List, list[int], A1[int], Ts, Any, 1, x.__origin__]) for _ in range(rng.randrange(4))]
            if rng.random() < .95:
                l.insert(rng.randrange(len(l) + 1), x)
            put("x", x)
            put("l", l)
            a["gsub"] = [enc(c) for c in CLS if issubclass(c, Generic)]
            es = [b for b in l if not isinstance(b, (type, typing._BaseGenericAlias))]
            f = lambda b: (lambda m: None if m is None else (lambda r: [enc(c) for c in r] if isinstance(r, tuple) else None)(m(tuple(l))))(getattr(b, "__mro_entries__", None))
            a["entries"] = [[enc(b), out(lambda: f(b))] for b in es]
        elif fn in ("evaltype", "evalfwd"):
            put("x", etree(rng, rng.choice([1, 2, 3])) if fn == "evaltype" else fref(rng))
            h.update(g=rns(rng), loc=rns(rng), tps=rng.choice([None, (), (), (T,), (T, S)]))
            a.update(g=nsj(h["g"]), loc=nsj(h["loc"]), tps=None if h["tps"] is None else [enc(x) for x in h["tps"]], guard=rng.sample(NAMES + TEXTS, rng.choice([0, 0, 0, 1, 3])), fmt=rng.choice([None, 1, 1, 3, 3, 4]), owner=rng.choice([None, 0, 1, 2, 3, 3]), prefer=fn == "evaltype" and rng.random() < .5, parent=rng.choice([None, {"m": rng.choice([None, "m"]), "o": rng.choice([None, 1, 3])}]))
        elif fn == "initsub":
            l = None if rng.random() < .15 else [rng.choice([generic(rng), generic(rng), A1[T], List[S], Dict[S, T], int, tree(rng, 1), A1[int], Generic if rng.random() < .3 else A2[T, D]]) for _ in range(rng.randrange(4))]
            h["orig"] = l
            a.update(orig=None if l is None else [enc(x) for x in l], inb=rng.random() < .6, named=rng.random() < .3, typed=rng.random() < .3, sup=rng.choice([None, None, None, None, {"err": ["ValueError", "sup"]}]))
            if a["typed"]:
                a.update(inb=True, sup=None)
        elif fn == "tpcache":
            xs = [rng.choice(XS) for _ in range(rng.randrange(1, 12))] if rng.random() < .8 else [(10 + i, 0, 10 + i) for i in rng.choices(range(rng.choice([3, 128, 131])), k=20)] + [(10 + i, 0, 10 + i) for i in range(rng.choice([127, 128, 129, 131]))] + [(10 + i, 0, 10 + i) for i in rng.choices(range(6), k=6)]
            h["xs"] = [x for _, _, x in xs]
            a.update(xs=[[v, t, {3: {"err": ["TypeError", "unhashable type: 'Unh'"]}, 4: {"err": ["ValueError", "bh"]}}.get(v)] for v, t, _ in xs], ys=[rng.choice([0, 5, 1000, {"err": ["TypeError", "te"]}, {"err": ["ValueError", "ve"]}]) for _ in range(rng.randrange(1, 6))] if len(xs) < 13 else [7], typed=rng.random() < .5)
        elif fn == "liteq":
            x = [rng.choice([*(v for _, _, v in VALS), None, "X", "int", int, (1, True), [1]][:rng.choice([5, 5, 17, 18])]) for _ in range(rng.randrange(1, 5))]
            put("l", x)
            put("m", list(again(rng, Literal[tuple(x)]).__args__) if rng.random() < .7 else x[::-1][:rng.randrange(1, 4)])
        elif fn == "unflatten":
            put("o", rng.choice([collections.abc.Callable, collections.abc.Callable, list, tuple]))
            put("l", [rng.choice([P, ..., int, [int], (int,), Concatenate[int, P], T]) for _ in range(rng.choice([1, 2, 2, 3]))])
        elif fn == "collect":
            l = [generic(rng) if rng.random() < .12 else rng.choice(PARS[:6] + [T, S, *Ts, *Us, Unpack[Vs]]) if rng.random() < .4 else obj(rng) for _ in range(rng.randrange(5))]
            put("l", l)
            a.update(enforce=rng.random() < .7, all=rng.random() < .3)
        elif fn == "checkspec":
            put("ps", rng.choice([(), (T,), (T, S), (T, D), (T, D, D2), (T, S, D), (Ts, D)]))
            c = rng.choice([Plain, Bad, List[T]])
            h["c"] = c
            a.update(name=out(lambda: str(c)), n=rng.randrange(6))
        elif fn in ("unpackargs", "flatten", "dedup"):
            put("l", [rng.choice([*tuple[int, str], *tuple[int, ...], Unpack[Tuple[str, T]], Unpack[Tuple[()]], Unpack[List[int]], Unpack[int], Literal[1, 2], Literal[True], rng.choice(VALS)[2], T, int]) if rng.random() < .7 else obj(rng) for _ in range(rng.randrange(6))])
            a["fb"] = rng.random() < .5
        elif fn in ("psprep", "tvtprep"):
            ps = rng.choice([[P], [Q], [T, P], [T, Q], [P, T], [S, Q, T]] if fn == "psprep" else [[Ts], [Us], [T, Ts], [Ts, T], [T, Ts, S], [T, S, Us], [Us, T], [T, Ts, Vs], [T, S, Ts, D]])
            s = next(p for p in ps if isinstance(p, ParamSpec if fn == "psprep" else TypeVarTuple))
            if rng.random() < .03:
                s = P if fn == "psprep" else Vs
            put("ps", ps)
            put("self", s)
            x = subs(rng, ps)
            put("l", list(x) if isinstance(x, tuple) else [x])
            a.update(islist=rng.random() < .5, name="AL")
        elif fn == "classgetitem":
            c = rng.choice([1, 1, 2, *range(14, 26)])
            a["c"] = c
            put("x", subs(rng, CLS[c].__parameters__) if c > 2 and hasattr(CLS[c], "__parameters__") and rng.random() < .8 else tuple(rng.choice([T, S, P, *Ts, T, D, *Vs, Unpack[Ts], obj(rng)]) for _ in range(rng.randrange(4))) if rng.random() < .7 else obj(rng))
        elif fn == "getitem":
            x = rng.choice([tree(rng, rng.choice([1, 2, 2, 3])), CLS[rng.randrange(14, 24)][tuple(rng.sample([T, S, int], 2)) if rng.random() < .5 else (T, *Ts, S)] if rng.random() < .5 else List[T]]) if rng.random() < .5 else tree(rng, 2)
            if not x.__parameters__ and rng.random() < .8:
                return None
            put("x", x)
            put("i", subs(rng, x.__parameters__))
        elif fn == "union":
            put("x", tuple(objs(rng, 5)) if rng.random() < .9 else obj(rng))
        elif fn == "copywith":
            x = tree(rng, 1)
            if not isinstance(x, typing._GenericAlias):
                return None
            put("x", x)
            put("l", tuple([arg(rng, 1) for _ in range(1 if type(x) is typing._AnnotatedAlias else rng.choice([1, 2, 3]))]))
    except (Skip, TypeError, AttributeError, SyntaxError, ValueError):
        return None
    if fn in ("eq", "union", "dedup", "getitem", "classgetitem", "form", "strip", "mro", "sga", "evaltype", "evalfwd", "initsub") and any(unh(x) for x in h.values()):
        return None
    c = {"mod": "corelibs", "fn": "typing." + fn, "a": a, "env": ENV, "k": len(HID)}
    if fn in ("evaltype", "evalfwd"):
        c["outer"] = OUTER
    HID[c["k"]] = h
    return c


def unh(x):
    """A Literal with an argument without hash is in it: `==` can raise, which the model of `==` in a structure does not say; `liteq` compares two such aliases."""
    if type(x) is typing._LiteralGenericAlias:
        try:
            hash(x)
        except TypeError:
            return True
    return any(map(unh, x)) if isinstance(x, (list, tuple)) else any(map(unh, x.__args__)) if type(x) in KIND or isinstance(x, (types.GenericAlias, Union)) else type(x) is typing._AnnotatedAlias and any(map(unh, (x.__origin__, *x.__metadata__)))


def again(rng, x):
    """An object that is most often equal to x, made another way."""
    f = lambda o: again(rng, o)
    if isinstance(x, (list, tuple)):
        return type(x)(map(f, x))
    if type(x) in (int, bool, float):
        return rng.choice([v for _, _, v in VALS if v == x and type(v) in (int, bool, float)])
    if type(x) is typing._LiteralGenericAlias:
        l = [f(a) if rng.random() < .3 else a for a in x.__args__]
        rng.shuffle(l)
        return typing._LiteralGenericAlias(x.__origin__, tuple(l))
    if type(x) is typing._AnnotatedAlias:
        return typing._AnnotatedAlias(f(x.__origin__), f(x.__metadata__))
    if type(x) in KIND:
        return type(x)(x.__origin__, f(x.__args__), name=x._name, inst=x._inst)
    if type(x) is types.GenericAlias and not x.__unpacked__:
        return types.GenericAlias(x.__origin__, f(x.__args__))
    if type(x) is Union:
        l = list(map(f, x.__args__))
        rng.shuffle(l)
        return Union[tuple(l)]
    return x


def dictlist(r):
    return ["dict" if type(r) is dict else "list", [enc(x) for x in r]]


EXC = {"TypeError": TypeError, "ValueError": ValueError}


def initsub(h, a):
    Base.fail = None
    if a["typed"]:
        K = types.new_class("K", (typing.TypedDict, Generic[T]))
    else:
        K = types.new_class("K", (Generic[T], Base) if a["inb"] else (A1, Base))
    if "__orig_bases__" in vars(K):
        del K.__orig_bases__
    if h["orig"] is not None:
        K.__orig_bases__ = tuple(h["orig"])
    if a["named"]:
        K.__name__ = "Protocol"
    if a["sup"]:
        Base.fail = ValueError("sup")
    K.__parameters__ = None
    try:
        typing._generic_init_subclass(K, **({} if a["typed"] else {"a": 1, "b": K}))
    finally:
        Base.fail = None
        assert a["typed"] or Base.seen == ((), {"a": 1, "b": K})
    return [enc(x) for x in K.__parameters__]


def tpcache(h, a):
    k = 0

    def func(x):
        nonlocal k
        y = a["ys"][k % len(a["ys"])]
        k += 1
        if isinstance(y, dict):
            raise EXC[y["err"][0]](y["err"][1])
        return y + k - 1
    f = typing._tp_cache(typed=a["typed"])(func) if len(a["xs"]) % 2 else typing._tp_cache(func, typed=True) if a["typed"] else typing._tp_cache(func)
    try:
        return [[common.py_result(lambda: f(x)) for x in h["xs"]], k]
    finally:
        typing._caches.pop(func)
        typing._cleanups.pop()


def run(c):
    h, a, fn = HID[c["k"]], c["a"], c["fn"][7:]
    X = h.get("x")
    F = types.SimpleNamespace
    ow = lambda: None if a["owner"] is None else OWNERS[a["owner"]]
    lst = lambda l: [enc(x) for x in l]
    alias = F(__parameters__=tuple(h.get("ps", ())))

    class Al:
        __parameters__ = tuple(h.get("ps", ()))

        def __str__(self):
            return "AL"
    seq = lambda: list(h["l"]) if a["islist"] else tuple(h["l"])
    for f in typing._cleanups:
        f()
    fs = {"makefwd": lambda: enc(typing._make_forward_ref(X, parent_fwdref=a["parent"] and F(__forward_module__=a["parent"]["m"], __owner__=None if a["parent"]["o"] is None else OWNERS[a["parent"]["o"]]), module=a["module"], owner=ow(), is_argument=a["isarg"], is_class=a["allow"])),
          "convert": lambda: enc(typing._type_convert(X, a["module"], allow_special_forms=a["allow"], owner=ow())),
          "check": lambda: enc(typing._type_check(X, a["msg"], a["isarg"], a["module"], allow_special_forms=a["allow"], owner=ow())),
          "paramexpr": lambda: typing._is_param_expr(X), "unflatten": lambda: typing._should_unflatten_callable_args(F(__origin__=h["o"]), h["l"]),
          "typerepr": lambda: typing._type_repr(X), "repr": lambda: repr(X),
          "collect": lambda: lst(typing._collect_type_parameters(h["l"], enforce_default_ordering=a["enforce"], validate_all=a["all"])),
          "params": lambda: lst(getattr(X, "__parameters__", ())),
          "checkspec": lambda: typing._check_generic_specialization(type("M", (), {"__parameters__": h["ps"], "__str__": lambda s: str(h["c"])})(), range(a["n"])),
          "unpackargs": lambda: lst(typing._unpack_args(*h["l"])), "unpackedargs": lambda: (lambda r: r if r is None else lst(r))(None if isinstance(X, type) else getattr(X, "__typing_unpacked_tuple_args__", None)),
          "flatten": lambda: lst(typing._flatten_literal_params(h["l"])), "dedup": lambda: dictlist(typing._deduplicate(h["l"], unhashable_fallback=a["fb"])),
          "unpackedtvt": lambda: typing._is_unpacked_typevartuple(X), "typevarlike": lambda: typing._is_typevar_like(X),
          "tvsubst": lambda: enc(typing._typevar_subst(T, X)), "pssubst": lambda: enc(typing._paramspec_subst(P, X)),
          "psprep": lambda: enc(typing._paramspec_prepare_subst(h["self"], Al(), seq())), "tvtprep": lambda: enc(typing._typevartuple_prepare_subst(h["self"], Al(), seq())),
          "classgetitem": lambda: enc(typing._generic_class_getitem(CLS[a["c"]], X)), "getitem": lambda: enc(X[h["i"]]), "union": lambda: enc(Union[X]), "copywith": lambda: enc(X.copy_with(h["l"])),
          "form": lambda: enc(getattr(typing, a["f"])[X]), "sga": lambda: enc(h["s"][X]), "reduce": lambda: (lambda r: [enc(r[1][0]), enc(r[1][1])])(X.__reduce__()),
          "origin": lambda: enc(typing.get_origin(X)), "args": lambda: lst(typing.get_args(X)), "strip": lambda: enc(typing._strip_annotations(X)), "mro": lambda: lst(X.__mro_entries__(tuple(h["l"]))),
          "evaltype": lambda: enc(typing._eval_type(X, h["g"], h["loc"], h["tps"], recursive_guard=frozenset(a["guard"]), format=a["fmt"], owner=ow(), prefer_fwd_module=a["prefer"], parent_fwdref=a["parent"] and F(__forward_module__=a["parent"]["m"], __owner__=None if a["parent"]["o"] is None else OWNERS[a["parent"]["o"]]))),
          "evalfwd": lambda: enc(typing.evaluate_forward_ref(X, owner=ow(), globals=h["g"], locals=h["loc"], type_params=h["tps"], format=a["fmt"], _recursive_guard=frozenset(a["guard"]))),
          "initsub": lambda: initsub(h, a), "tpcache": lambda: tpcache(h, a),
          "eq": lambda: X == h["y"], "liteq": lambda: typing._LiteralGenericAlias(Literal, tuple(h["l"])) == typing._LiteralGenericAlias(Literal, tuple(h["m"])), "hashable": lambda: "err" not in (out(lambda: hash(X) and None) or ())}
    try:
        return common.py_result(fs[fn])
    except Skip as e:
        return {"exc": "Skip", "msg": str(e)}


if __name__ == "__main__":
    common.main(gen, run)
