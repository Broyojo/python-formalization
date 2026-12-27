"""The attributes of new aliases, `_tp_cache` as a decorator, the pairs of Literal, and NewType with `|`: part of corelibs_typing2_diff.py."""

import typing
from typing import Generic, List, Protocol

import corelibs_typing_diff as base
from corelibs_typing_diff import CLS, KIND, VALS, enc, out
from corelibs_typing_proto import patched
from corelibs_typing_tdict import encs

FNS = ["attrbase", "attrgen", "attrgen", "attrgen", "attrann", "attrann", "pairs", "newor", "newor", "tpdeco"]
NEWS = [x for _, _, x in VALS if type(x) is typing.NewType]
TYPES = {type: "mcls", type(None): "none", type(...): "ell", str: "str", tuple: "tup", list: "lst", typing._AnnotatedAlias: "ann", typing.Union: "union", typing.ForwardRef: "fwd", typing.TypeVar: "tv", typing.ParamSpec: "ps", typing.TypeVarTuple: "tvt"}


def ty(o):
    for i, t, x in VALS:
        if o is x or type(o) is type(x) and o == x:
            return ["val", t]
    t = type(o)
    if isinstance(o, type):
        return ["mcls"]
    if t in KIND:
        return ["gen", KIND[t]]
    if isinstance(o, base.types.GenericAlias):
        return ["ga"]
    if isinstance(o, typing._SpecialForm):
        return ["form"]
    if isinstance(o, typing._SpecialGenericAlias):
        return ["sga"]
    return [TYPES[t]]


def attrs(o):
    return [[k, encs(v)] for k, v in vars(o).items()]


def gen(rng, fn, h, a, obj):
    one = lambda: typing._TypingEllipsis if rng.random() < .1 else obj(rng)
    if fn == "tpdeco":
        a["ops"] = [[rng.choice(["f", "d", "a"]), rng.randrange(3), rng.random() < .5] for _ in range(rng.randrange(6))]
        return
    if fn == "pairs":
        h["l"] = [one() for _ in range(rng.randrange(5))]
        a["l"] = [enc(x) for x in h["l"]]
        return
    x = h["x"] = rng.choice(NEWS) if fn == "newor" else rng.choice([Generic, Protocol, *CLS]) if rng.random() < .5 else one()
    a.update(x=enc(x))
    if fn == "newor":
        h["y"] = one()
        a.update(y=enc(h["y"]), right=rng.random() < .5)
        return
    a.update(inst=rng.random() < .5, name=rng.choice([None, None, "", "List", "x"]), mod=out(lambda: encs(x.__module__)))
    if fn == "attrgen":
        y = h["y"] = one() if rng.random() < .3 else tuple(one() for _ in range(rng.randrange(4)))
        a["y"] = enc(y)
    elif fn == "attrann":
        h["l"] = tuple(one() for _ in range(rng.randrange(3)))
        a["l"] = [enc(v) for v in h["l"]]
        while rng.random() < .4:
            try:
                x = h["x"] = typing.Annotated[x, one()]
                a.update(x=enc(x), mod=out(lambda: encs(x.__origin__.__module__)))
            except TypeError:
                break


def run(fn, h, a):
    if fn == "pairs":
        return [[enc(p), ty(p) if t is type(p) else None] for p, t in typing._value_and_type_iter(h["l"])]
    if fn == "newor":
        return enc(h["x"].__ror__(h["y"]) if a["right"] else h["x"].__or__(h["y"]))
    if fn == "attrbase":
        return attrs(typing._BaseGenericAlias(h["x"], inst=a["inst"], name=a["name"]))
    if fn == "attrgen":
        return attrs(typing._GenericAlias(h["x"], h["y"], inst=a["inst"], name=a["name"]))
    if fn == "attrann":
        return attrs(typing._AnnotatedAlias(h["x"], h["l"]))
    fs = [lambda: 0, lambda: 1, lambda: 2]
    for i, f in enumerate(fs):
        f.__name__ = f"f{i}"
    caches, cleanups, l = {}, [], []
    with patched((typing, "_caches", caches), (typing, "_cleanups", cleanups)):
        for w, i, t in a["ops"]:
            if w == "f":
                r = typing._tp_cache(fs[i], typed=t) if t else typing._tp_cache(fs[i])
            else:
                r = typing._tp_cache(typed=t)
                r = r(fs[i]) if w == "a" else r
            cell = {n: c.cell_contents for n, c in zip(r.__code__.co_freevars, r.__closure__)}
            l.append(["dec", cell["typed"]] if r.__name__ == "decorator" else ["inner", fs.index(cell["func"]), fs.index(r.__wrapped__)])
            assert r.__name__ in ("decorator", getattr(r, "__wrapped__", r).__name__)
    lru = lambda c: [fs.index(c.__wrapped__), c.cache_parameters()["typed"]]
    assert all(c.__name__ == "cache_clear" and c.__self__.cache_parameters()["maxsize"] == 128 for c in cleanups)
    return [l, [[fs.index(f), *lru(c)] for f, c in caches.items()], [lru(c.__self__) for c in cleanups]]
