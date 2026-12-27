"""The NamedTuple part of corelibs_typing2_diff.py: typing.py:3009-3146, on real classes and class bodies."""

import annotationlib
import collections
import types
import typing
from typing import Generic, NamedTuple, TypeVar

import corelibs_typing_diff as base
from corelibs_typing_diff import enc, out
from corelibs_typing_proto import ERRS, patched, rout
from corelibs_typing_tdict import encs, res, row

T = base.T
FNS = ["ntnew"] * 6 + ["ntcall", "ntcall", "ntmro", "ntmake", "nteager"]
Meta = typing.NamedTupleMeta
base.ENV["strs"] += [[s, repr(s), base.comp(s)] for s in ["Val", "Nl'", "x", "y", "z", "a", "b", "c", "d"] if s not in [l[0] for l in base.ENV["strs"]]]
KEYS = ["a", "b", "c", "d"]
BAD = ["_make", "_source", "__new__", "_fields"]
SPECIAL = ["__name__", "__annotations_cache__"]


def tree(rng):
    while True:
        try:
            return rng.choice([int, str, None, T, (1, 0), typing.ClassVar, Generic, "N1", "qq"]) if rng.random() < .5 else base.etree(rng, 1)
        except TypeError:
            pass


def types_(rng):
    return {k: tree(rng) if rng.random() < .4 else int for k in rng.sample(KEYS, rng.randrange(5))}


class Val:
    """A value with `__set_name__`."""
    log = []

    def __init__(self, e=None):
        self.e = e

    def __set_name__(self, o, n):
        self.log.append((self, o, n))
        if self.e:
            raise self.e


class NoLook(type):
    """The look-up of `__set_name__` in a class of this class raises `e`."""
    def __getattribute__(cls, n):
        if n == "__set_name__":
            raise type.__getattribute__(cls, "e")
        return type.__getattribute__(cls, n)


class Attr(AttributeError):
    pass


def value(rng):
    k = rng.random()
    if k < .6:
        return rng.choice([1, int, None, 0, "s"])
    if k < .9:
        return Val(rng.choice([None, None, None, *ERRS]))
    return NoLook("Nl'", (), {"e": rng.choice([AttributeError("x"), Attr("y"), ERRS[0], ERRS[2], ERRS[3]])})()


def own(v):
    return type(v) is Val or type(type(v)) is NoLook


def encv(k, v):
    """The own values stand for themselves by the name under which they are."""
    return ["s", "value " + k] if own(v) else encs(v)


def look(v):
    if type(v) is Val:
        return {"k": 2, "r": {"err": [type(v.e).__name__, str(v.e)]} if v.e else []}
    if own(v):
        e = type.__getattribute__(type(v), "e")
        return {"k": 0 if isinstance(e, AttributeError) else 1, "r": {"err": [type(e).__name__, str(e)]}}
    return {"k": 0, "r": []}


def pairs(f):
    """The pairs up to the end or the first exception."""
    l = []
    try:
        for n, t in f():
            l.append([n, encs(t)])
    except BaseException as e:
        return l, {"err": [type(e).__name__, str(e)]}
    return l, None


def texts(d):
    return out(lambda: row(annotationlib.annotations_to_string(d), encs))


def gen(rng, fn, h, a):
    mk = h["mk"] = rout(rng, None, p=.05)
    a["mk"] = mk.out()
    if fn == "ntmro":
        l = h["b"] = rng.sample([NamedTuple, int, Generic], rng.randrange(4))
        a["bases"] = [[NamedTuple, None, int, Generic].index(x) for x in l]
    elif fn == "ntmake":
        h.update(n="X", f=rng.sample(KEYS, rng.randrange(4)), m=rng.choice([None, "m"]), d=[])
        h["d"] = [int, None, str][:rng.randrange(len(h["f"]) + 1)]
        a.update(n="X", fields=h["f"], module=h["m"], defaults=[enc(x) for x in h["d"]])
    elif fn == "nteager":
        d = h["t"] = types_(rng)
        a.update(types=row(d), texts=texts(d))
    elif fn == "ntcall":
        l = [(rng.choice(KEYS), tree(rng) if rng.random() < .3 else rng.choice([int, str, None])) for _ in range(rng.randrange(5))]
        k = rng.random()
        if k < .3:
            l.insert(rng.randrange(len(l) + 1), rng.choice([1, None, (), ("a",), ("a", int, 1), "ab", "abc", ["c", int]]))
        e = rng.choice(ERRS)

        def raising():
            yield from l
            raise e
        f = h["f"] = (lambda: l) if k < .5 else (lambda: tuple(l)) if k < .6 else raising if k < .8 else (lambda: iter(l)) if k < .95 else lambda: None
        c = h["c"] = rout(rng, None, "m")

        def checked():
            return {n: typing._type_check(t, "") for n, t in f()}
        try:
            t = texts(checked())
        except BaseException:
            t = []
        ps, stop = pairs(f)
        a.update(n="X", pairs=ps, stop=stop, caller=c.out(), texts=t)
    else:
        bs = h["b"] = tuple(rng.sample([typing._NamedTuple] * 1 + [Generic] + ([int] if rng.random() < .15 else []), rng.randrange(1, 3))) if rng.random() < .3 else (typing._NamedTuple,)
        t = types_(rng) if rng.random() < .8 else {}
        fields = list(t)
        ns = {}
        n = rng.choice([len(fields)] * 3 + [rng.randrange(5)])
        for k in [f for i, f in enumerate(fields) if i >= n or rng.random() < .1] + rng.sample(["x", "y", "z", *SPECIAL], rng.randrange(4)) + ([rng.choice(BAD)] if rng.random() < .1 else []):
            ns[k] = value(rng)
        k = rng.random()
        fn_ = None
        if k < .45:
            ns["__annotations__"] = t
        elif k < .9:
            e = rng.choice(ERRS[:3]) if rng.random() < .15 else None
            t2 = types_(rng) if rng.random() < .2 else t

            def fn_(f):
                if e and (f == 1 or e is ERRS[0]):
                    raise e
                if f == 2 and e:
                    raise NotImplementedError
                return t if f == 3 else t2
            ns["__annotate_func__"] = fn_
        if rng.random() < .97:
            ns["__module__"] = rng.choice(["m", None])
        if rng.random() < .05:
            ns["__classcell__"] = 0
        ks = list(ns)
        rng.shuffle(ks)
        ns = h["ns"] = {k: ns[k] for k in ks}
        init = h["init"] = rout(rng, None)
        call = lambda f: out(lambda: row(annotationlib.call_annotate_function(fn_, f), encs if f == 4 else enc))
        a.update(n="X", bases=[[typing._NamedTuple, Generic, int].index(b) for b in bs], cell="__classcell__" in ns, module=ns["__module__"] if "__module__" in ns else {"err": ["KeyError", "'__module__'"]}, own=0 if "__annotations__" in ns else 1 if fn_ else 2, init=init.out(),
                 types=row(t), texts=texts(t), outs=[[], *(call(f) for f in (1, 2, 3, 4))] if fn_ else [],
                 ns=[[k, enc(None) if k.startswith("__a") else encv(k, v), {"t": type(v).__name__, **look(v)}] for k, v in ns.items()])


def ann(f):
    return [res(lambda: row(f(k), encs)) for k in (1, 3, 4, 2)]


def run(fn, h, a):
    if fn == "ntmro":
        r = typing._namedtuple_mro_entries(tuple(h["b"]))
        assert r == (typing._NamedTuple,)
        return len(r)
    if fn == "nteager":
        return ann(typing._make_eager_annotate(h["t"]))
    real, seen = collections.namedtuple, []

    def namedtuple(name, fields, *, defaults, module):
        h["mk"]()
        seen.append([name, list(fields), [encv(next(k for k in fields if h["ns"].get(k, h) is x), x) if own(x) else encs(x) for x in defaults], module])
        return real(name, fields, defaults=defaults, module=module)
    with patched((collections, "namedtuple", namedtuple)):
        if fn == "ntmake":
            f = lambda k: {}
            c = typing._make_nmtuple(h["n"], h["f"], f, h["m"], h["d"])
            assert c.__annotate__ is f and c.__new__.__annotate__ is f
            return seen[0]
        if fn == "ntcall":
            with patched((typing, "_caller", h["c"])):
                c = NamedTuple("X", h["f"]())
            assert c.__orig_bases__ == (NamedTuple,)
            return [seen[0], ann(c.__annotate__), ann(c.__new__.__annotate__), [["F", "NamedTuple"] if x is NamedTuple else enc(x) for x in c.__orig_bases__]]
        Val.log.clear()
        ns = h["ns"]
        with patched((typing, "_generic_init_subclass", h["init"])):
            try:
                c = Meta("X", h["b"], ns)
            except BaseException as e:
                if getattr(e, "__notes__", None):
                    n = e.__notes__.pop()
                    assert not e.__notes__
                    return ["noted", type(e).__name__, str(e), n]
                raise
        g = c.__dict__.get("__class_getitem__")
        assert g is None or type(g) is classmethod
        fresh = vars(real("X", c._fields))
        new = [k for k in ns if k in c.__dict__ and k != "__annotate_func__" and (k in "xyz" or c.__dict__[k] is ns[k] and k not in fresh)]
        return [seen[0], ann(c.__annotate__), ann(c.__new__.__annotate__), [[None, Generic, int, tuple].index(b) for b in c.__bases__], g and g.__func__.__name__, [[k, encv(k, c.__dict__[k])] for k in new], [[encv(n, v), o is c, n] for v, o, n in Val.log], len(h["init"].calls) == 1]
