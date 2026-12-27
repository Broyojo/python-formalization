"""The TypedDict part of corelibs_typing2_diff.py: typing.py:3154-3407, on real TypedDict classes."""

import annotationlib
import types
import typing
from typing import Annotated, Generic, List, NotRequired, ReadOnly, Required, TypeVar

import corelibs_typing_diff as base
from corelibs_typing_diff import enc, out
from corelibs_typing_proto import patched, rout

T = base.T
FNS = ["tdnew"] * 6 + ["tdquals", "tdquals", "tdsub", "tdcall"]
Meta = typing._TypedDictMeta
NoExtra = typing.NoExtraItems
KEYS = ["a", "b", "c", "d"]
SETS = [("req", "__required_keys__"), ("opt", "__optional_keys__"), ("ro", "__readonly_keys__"), ("mu", "__mutable_keys__")]


Ts = typing.TypeVarTuple("Ts")


class BadBool:
    def __bool__(self):
        raise ValueError("bool")


class BadRepr:
    def __repr__(self):
        raise KeyError("repr")


BADB, BADR = BadBool(), BadRepr()
encx = lambda v: ["s", "bad bool"] if v is BADB else ["s", "bad repr"] if v is BADR else ["s", v] if type(v) is str else enc(v)


def qtree(rng, d=3):
    """An annotation with qualifiers, also in places where they do not count."""
    k = rng.random()
    if d == 0 or k < .25:
        return rng.choice([int, str, None, T, List[int], "N1", "qq", list[int], (1, 0) if rng.random() < .1 else int])
    x = qtree(rng, d - 1)
    if type(x) is tuple:
        return x
    try:
        return rng.choice([lambda: Required[x], lambda: NotRequired[x], lambda: ReadOnly[x], lambda: ReadOnly[x], lambda: Annotated[x, 1], lambda: Annotated[x, 1, 0], lambda: list[x], lambda: List[x], lambda: rng.choice([Required, NotRequired, ReadOnly])[typing.Unpack[Ts]][rng.choice([(), (x,), (x, int), (x, int, str)])]])()
    except TypeError:
        return x


def anns(rng):
    return {k: qtree(rng) for k in rng.sample(KEYS, rng.randrange(4))}


def ns_(rng, l):
    d = {"__module__": rng.choice(["m", "__main__"])}
    k = rng.random()
    if k < .6:
        d["__annotations__"] = l
    elif k < .9:
        d["__annotate_func__"] = lambda f: l
    elif k < .95:
        def bad(f):
            raise ValueError("bad")
        d["__annotate_func__"] = bad
    return d


def classes(rng):
    l = []
    for i in range(rng.randrange(5)):
        for _ in range(9):
            bs = tuple(rng.sample(l, min(len(l), rng.randrange(3)))) + ((Generic,) if rng.random() < .1 else ())
            try:
                l.append(Meta(f"B{i}", bs, ns_(rng, anns(rng)), total=rng.random() < .6))
                break
            except Exception:
                pass
    return l


encs = lambda v: ["s", v] if type(v) is str else enc(v)
row = lambda d, f=enc: [[k, f(v)] for k, v in d.items()]


class owned:
    """The new class is the owner 4, and the classes before it are the next ones."""
    def __init__(self, x, bs):
        self.l = [x, *bs]

    def __enter__(self):
        self.n = len(base.OWNERS)
        base.OWNERS.extend(self.l)

    def __exit__(self, *a):
        del base.OWNERS[self.n:]


def gen(rng, fn, h, a):
    if fn == "tdquals":
        h["x"] = x = qtree(rng, 5)
        a["x"] = enc(x)
    elif fn == "tdcall":
        f = h["f"] = rng.choice([{}, {"a": int}, [("a", int), ("b", str), ("a", str)], None, [1], anns(rng)])
        c, n = h["c"], h["new"] = rout(rng, None, "m", "", "__main__"), rout(rng, None)
        a.update(fields=out(lambda: row(dict(f))), caller=c.out(), new=n.out())
    elif fn == "tdnew":
        l = classes(rng)
        bs = tuple(rng.sample(l, min(len(l), rng.randrange(4)))) + ((Generic,) if rng.random() < .15 else ()) + ((rng.choice([int, dict, typing.SupportsInt]),) if rng.random() < .05 else ())
        own = anns(rng)
        ns = ns_(rng, own)
        if rng.random() < .05:
            ns["__slots__"] = 5
        if rng.random() < .3:
            ns["__orig_bases__"] = rng.choice([(1,), None, (int, str)])
        kw = {}
        if rng.random() < .7:
            kw["total"] = rng.choice([True, False, 1, 0, None, "x", BADB])
        if rng.random() < .25:
            kw["closed"] = rng.choice([True, False, None, "c", BADR])
        if rng.random() < .25:
            kw["extra_items"] = rng.choice([int, None, List[int], NoExtra, NoExtra])
        h.update(l=l, bs=bs, ns=ns, kw=kw, fmts=[1, 3, 4] + ([2] if not any(b is not Generic for b in bs) and "__annotate_func__" not in ns else []))
        fn_ = ns.get("__annotate_func__")
        call = lambda f, fmt, o=None: annotationlib.call_annotate_function(f, fmt, owner=o)
        # the outcome for each format that is used; the others are not asked for
        outs = lambda f, o: [out(lambda: row(call(f, k, o), enc if k == 3 and o is None else encs)) if k in h["fmts"] else {"err": ["absent", ""]} for k in range(5)]
        with owned(object(), l):
            a.update(bases=[{"isTD": type(b) is Meta, "isG": b is Generic, "gen": issubclass(b, Generic), "id": ["s", b.__name__], **{k: sorted(b.__dict__.get(n, ())) for k, n in SETS}, "ann": None if type(b) is not Meta or b.__annotate__ is None else outs(b.__annotate__, b)} for b in bs],
                     closed=encx(kw.get("closed")), crep=out(lambda: repr(kw.get("closed"))), extra=None if kw.get("extra_items", NoExtra) is NoExtra else enc(kw["extra_items"]), total=encx(kw.get("total", True)), totalb=out(lambda: bool(kw.get("total", True))), orig=enc(ns["__orig_bases__"]) if "__orig_bases__" in ns else None, made=out(lambda: type.__new__(Meta, "X", (Generic, dict) if any(issubclass(b, Generic) for b in bs) else (dict,), {k: v for k, v in ns.items() if k in ("__slots__", "__orig_bases__")}) and None),
                     own=0 if "__annotations__" in ns else 1 if fn_ else 2, types=row(ns.get("__annotations__", {})), outs=outs(fn_, None) if fn_ else [], module=ns["__module__"], names=KEYS,
                     texts=out(lambda: row(annotationlib.annotations_to_string(ns.get("__annotations__", {})), encs)), fs=h["fmts"])


def res(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def run(fn, h, a):
    if fn == "tdquals":
        l = []
        try:
            for q in typing._get_typeddict_qualifiers(h["x"]):
                l.append(q._name)
        except ValueError as e:
            return [l, ["ValueError", str(e)]]
        return [l, None]
    if fn == "tdsub":
        return issubclass(int, Meta("X", (), {}))
    if fn == "tdcall":
        seen, opts = [], {"total": object(), "closed": object(), "extra_items": object()}

        def new(name, bases, ns, **kw):
            h["new"]()
            assert name == "Nm" and kw == opts and set(ns) <= {"__annotations__", "__module__"}
            seen.append([len(bases), row(ns["__annotations__"]), ns.get("__module__")])
            return types.SimpleNamespace()
        with patched((typing, "_caller", h["c"]), (typing, "_TypedDictMeta", new)):
            r = typing.TypedDict("Nm", h["f"], **opts)
        assert r.__orig_bases__ == (typing.TypedDict,)
        return seen[0]
    bs, ns, kw = h["bs"], h["ns"], h["kw"]
    td = Meta("X", bs, dict(ns), **kw)
    assert all(type(getattr(td, n)) is frozenset for _, n in SETS)
    with owned(td, h["l"]):
        o = td.__orig_bases__
        return [[enc(b) for b in td.__bases__], enc(o) if "__orig_bases__" in ns else ["t", [["s", b.__name__] for b in o]], encx(td.__total__), encx(td.__closed__), None if td.__extra_items__ is NoExtra else enc(td.__extra_items__), *(sorted(getattr(td, n)) for _, n in SETS), [res(lambda: row(td.__annotate__(f), encs)) for f in h["fmts"]]]
