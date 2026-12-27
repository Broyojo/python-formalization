"""The protocol part of corelibs_typing2_diff.py: typing.py:1879-2207 and 2324-2366, on real protocols."""

import abc
import annotationlib
import collections.abc
import contextlib
import inspect
import io
import os
import types
import typing
import warnings
from typing import Generic, Protocol, TypeVar

import corelibs_typing_diff as base
from corelibs_typing_diff import comp, enc, out

T = TypeVar("T")
FNS = ["pattrs", "pattrs", "pnoinit", "pcaller", "preck", "plazy", "parg1", "pnew", "pnew", "pinit", "psub", "psub", "pinst", "pinst", "phook", "phook", "pinitsub", "prc", "prc"]
NAMES = ["a", "b", "c", "_abc_x", "_abc", "__init__", "__call__", "__doc__", "__hash__", "_is_protocol", "__annotate__", "_MutableMapping__marker", "__match_args__", "d'"]
Meta = typing._ProtocolMeta


class KI(BaseException):
    pass


ERRS = [ValueError("v"), AttributeError("a"), NameError("n"), KI("k"), TypeError("t")]


def exc(f):
    try:
        return {"ok": f()}
    except Exception as e:
        return {"exc": [True, type(e).__name__, str(e)]}
    except BaseException as e:
        return {"exc": [False, type(e).__name__, str(e)]}


def out2(f):
    """`out`, also for exceptions that are no Exception."""
    try:
        return f()
    except BaseException as e:
        return {"err": [type(e).__name__, str(e)]}


@contextlib.contextmanager
def patched(*l):
    old = [(o, n, getattr(o, n)) for o, n, _ in l]
    for o, n, v in l:
        setattr(o, n, v)
    try:
        yield
    finally:
        for o, n, v in old:
            setattr(o, n, v)


class Out:
    """A function with a given outcome, which records its calls."""
    def __init__(self, v=None, e=None):
        self.v, self.e, self.calls = v, e, []

    def __call__(self, *args, **kw):
        self.calls.append((args, kw))
        if self.e:
            raise self.e
        return self.v

    def out(self, f=lambda v: v):
        return {"err": [type(self.e).__name__, str(self.e)]} if self.e else f(self.v)


def rout(rng, *vs, p=.15):
    return Out(e=rng.choice(ERRS)) if rng.random() < p else Out(rng.choice(vs))


def pb(c):
    return {"n": c.__name__, "d": [[k, v is None] for k, v in c.__dict__.items()], "a": exc(lambda: list(c.__annotations__)), "f": out2(lambda: list(annotationlib.get_annotations(c, format=annotationlib.Format.FORWARDREF)))}


def annotate(rng, d):
    """Annotations that are there, that need forward references, or that fail."""
    l = rng.sample(NAMES, rng.randrange(3))
    k = rng.random()
    if k < .6:
        d["__annotations__"] = dict.fromkeys(l, int)
    elif k < .95:
        e = rng.choice([*ERRS, NameError("x"), NameError("x")])

        def f(format):
            if format == 1 or type(e) is ValueError:
                raise e
            return dict.fromkeys(l, int)
        d["__annotate__"] = f


def body(rng, ns=NAMES):
    d = {n: rng.choice([None, 1, len, len]) for n in rng.sample(ns, rng.randrange(4)) if n not in ("__init__", "_is_protocol", "__annotate__", "__match_args__") or rng.random() < .3 and n != "_is_protocol"}
    return d


def classes(rng, n=4):
    """Real classes, protocols and others, in one hierarchy."""
    l = []
    for i in range(rng.randrange(1, n + 1)):
        for _ in range(9):
            d = body(rng)
            annotate(rng, d)
            bs = sorted(rng.sample(l, min(len(l), rng.randrange(3))), key=lambda c: -len(c.__mro__))
            k = rng.random()
            bs += [Protocol] if k < .5 else [Protocol[T]] if k < .6 else [Generic[T]] if k < .7 else []
            try:
                l.append(types.new_class(rng.choice([f"C{i}"] * 6 + ["Protocol", "Generic"]), tuple(bs), {}, lambda x: x.update(d)))
                break
            except (Exception, KI):
                pass
    return l or [typing.SupportsInt]


class Base0:
    __init__ = typing._no_init_or_replace_init


def noinit(rng, h, a):
    log = h["log"] = []
    e = rng.choice([None, None, ValueError("i"), KI("k")])

    def mk(i):
        def __init__(self, *args, **kw):
            log.append((i, args, kw))
            if i == 3 and e:
                raise e
        return __init__
    fs = [typing._no_init_or_replace_init, object.__init__, mk(2), mk(3)]
    l = []
    for i in range(rng.randrange(1, 5)):
        d = {"_is_protocol": rng.random() < .2}
        if rng.random() < .7:
            d["__init__"] = fs[rng.choice([0, 0, 0, 1, 2, 3])]
        l.append(type(f"N{i}", tuple(l[-1:]), d))
    c = h["c"] = l[-1]
    inits = [fs.index(b.__dict__["__init__"]) if "__init__" in b.__dict__ else None for b in c.__mro__]
    h["args"], h["kw"] = ((), {}) if 1 in inits[:-1] or not any(i in (2, 3) for i in inits) else (tuple(rng.sample([1, 2, 3], rng.randrange(3))), {"k": 1} if rng.random() < .5 else {})
    h["fs"] = fs
    a.update(prot=c._is_protocol, init=fs.index(c.__init__), inits=inits, call=[{"err": ["never", ""]}, None, None, {"err": [type(e).__name__, str(e)]} if e else None])


def runnoinit(h, a):
    c, before = h["c"], dict(h["c"].__dict__)
    r = {"ok": None}
    try:
        assert typing._no_init_or_replace_init(object.__new__(c), *h["args"], **h["kw"]) is None
    except BaseException as e:
        r = {"exc": type(e).__name__, "msg": str(e)}
    assert all(x[1:] == (h["args"], h["kw"]) for x in h["log"])
    after = dict(c.__dict__)
    ran = a["init"] == 0 and not a["prot"]
    new = h["fs"].index(after["__init__"]) if ran else None
    if not ran:
        assert after == before
    assert [x[0] for x in h["log"]] == ([new] if ran and new > 1 else [])
    return [new, r]


class Rep(Meta):
    def __repr__(cls):
        r = type.__getattribute__(cls, "_rep")
        return r()


def pclass(rng, h, a):
    """A protocol with chosen flags; `text` is that of the warning."""
    if rng.random() < .07:
        c = h["c"] = Protocol
        a.update(isP=True, prot=True, runtime=False, inherited=False, non=[], hook=False, rep="", text="")
        return c
    c = h["c"] = types.new_class("R", (Protocol,), {"metaclass": Rep})
    rep = c._rep = rout(rng, "<R>", "r", p=.08)
    fl = {k: rng.random() < p for k, p in (("_is_protocol", .85), ("_is_runtime_protocol", .7), ("__typing_is_deprecated_inherited_runtime_protocol__", .3))}
    for k, v in fl.items():
        if v or rng.random() < .5 or k == "_is_protocol":
            setattr(c, k, v)
    non = c.__non_callable_proto_members__ = set(rng.sample(NAMES, rng.choice([0, 0, 0, 1, 2, 3])))
    hook = rng.random() < .8
    if not hook:
        c.__subclasshook__ = classmethod(lambda cls, o: NotImplemented)
    a.update(isP=False, prot=fl["_is_protocol"], runtime=fl["_is_runtime_protocol"], inherited=fl["__typing_is_deprecated_inherited_runtime_protocol__"], non=sorted(non, key=lambda _: rng.random()), hook=c.__dict__.get("__subclasshook__") is typing._proto_hook, rep=rep.out(), text=(rep.v or "") + " isn't explicitly decorated with @runtime_checkable but it is used in issubclass() or isinstance(). Instance and class checks can only be used with @runtime_checkable protocols. This will raise a TypeError in Python 3.20.")
    return c


BASES = [object, Generic, Protocol, typing.SupportsInt, typing.SupportsAbs, collections.abc.Iterable, collections.abc.Mapping, collections.abc.Buffer, contextlib.AbstractContextManager, io.Reader, io.IOBase, os.PathLike, int, type("Iterable", (), {"__module__": "x"}), type("PathLike", (), {"__module__": "os"}), type("Impl", (typing.SupportsInt,), {}), types.new_class("G", (Generic[T],))]


def static(tab):
    def getattr_static(o, n):
        v = tab[n]
        if isinstance(v, BaseException):
            raise v
        return v
    return getattr_static


def gen(rng, fn, h, a):
    if fn == "pattrs":
        c = h["c"] = rng.choice(classes(rng)) if rng.random() < .9 else rng.choice(BASES)
        a["mro"] = [pb(b) for b in c.__mro__]
    elif fn == "pnoinit":
        noinit(rng, h, a)
    elif fn == "pcaller":
        vals = [None, "", "abc", "m", "__main__"]
        f = lambda: [rout(rng, *vals, p=.6) for _ in range(5)]
        h["mod"], h["frame"] = f(), f()
        a.update(mod=[x.out() for x in h["mod"]], frame=[x.out() for x in h["frame"]], depth=rng.randrange(4), dflt=rng.choice(["__main__", "", "d"]))
    elif fn == "preck":
        r = h["r"] = rout(rng, None, "abc", "_py_abc", "functools", "typing", "", "ABC")
        a.update(depth=rng.randrange(5), r=r.out())
    elif fn == "plazy":
        h["l"] = [rout(rng, 0, 1, 2, p=.4) for _ in range(2)]
        for x in h["l"]:
            if type(x.e) is AttributeError:  # the import makes an ImportError of it
                x.e = ImportError("i")
        a.update(r1=h["l"][0].out(lambda i: enc([int, str, None][i])), r2=h["l"][1].out(lambda i: enc([int, str, None][i])))
    elif fn == "parg1":
        x = h["x"] = rng.choice([int, 1, None, typing.List[int], list[int], Protocol, abc.ABCMeta, "int", T, typing.Any])
        a["t"] = isinstance(x, type)
    elif fn == "pnew":
        bs = h["b"] = (Generic,) if rng.random() < .1 else tuple(rng.sample(BASES, rng.randrange(4))) + ((Protocol,) if rng.random() < .6 else ())
        if rng.random() < .5:
            bs = h["b"] = tuple(rng.sample(bs, len(bs)))
        s = h["sup"] = rout(rng, int, str)
        n = h["n"] = rng.choice(["Protocol", "Protocol", "X", ""])
        kw = h["kw"] = rng.choice([{}, {"k": 1}, {"total": True, "k": None}])
        a.update(n=n, sup=s.out(enc), kw=[[k, enc(v)] for k, v in kw.items()], bases=[{"n": b.__name__, "m": b.__module__, "plain": b in (object, Generic), "isP": b is Protocol, "isG": b is Generic, "prot": issubclass(b, Generic) and bool(getattr(b, "_is_protocol", False)), "rep": repr(b)} for b in bs])
    elif fn == "pinit":
        c = h["c"] = types.new_class("I", (Protocol,) if rng.random() < .6 else (typing.SupportsInt,))
        l = h["at"] = rout(rng, ["a", "b"], [], ["c"])
        h["args"] = rng.choice([("I", (), {}), ("I", (), {}), ()])
        a.update(sup=out(lambda: type.__init__(c, *h["args"])), prot=c._is_protocol, attrs=l.out())
    elif fn in ("psub", "pinst"):
        c = pclass(rng, h, a)
        r, w, ab = h["reck"], h["warn"], h["abc"] = rout(rng, True, False, False, False, p=.05), rout(rng, None), rout(rng, True, False, False)
        a.update(reck=r.out(), wrn=w.out(), abc=ab.out())
        if fn == "psub":
            o = h["o"] = rng.choice([int, 1, None, typing.SupportsInt, list[int], Protocol, "x"])
            a.update(t=isinstance(o, type), ty=out(lambda: type.__subclasscheck__(Protocol, o)))
        else:
            o = h["o"] = rng.choice([1, None, object.__new__(type("Z", (typing.SupportsInt,), {"__int__": len})), object.__new__(type("PI", (Protocol,), {"_is_protocol": False}))])
            a["ty"] = type.__instancecheck__(Protocol, o)
            t = h["tab"] = {n: rng.choice([None, 1, 1, 1, len, *ERRS[:2], AttributeError("z")]) if rng.random() < .7 else 1 for n in rng.sample(NAMES, rng.randrange(5))}
            a["members"] = []
            if c is not Protocol:
                s = c.__protocol_attrs__ = set(t)
                a["members"] = [[n, {"err": [type(t[n]).__name__, str(t[n])]} if isinstance(t[n], BaseException) else t[n] is None] for n in s]
    elif fn == "phook":
        l = classes(rng, 5)
        o = h["o"] = rng.choice(l)
        c = h["c"] = types.new_class("H", (Protocol,)) if rng.random() < .85 else type("H", (typing.SupportsInt,), {})
        own = rng.choice([True, True, True, 1, False, None])
        if own is None:
            del c._is_protocol
        else:
            c._is_protocol = own
        have = [n for b in o.__mro__[:-1] for n in [*b.__dict__, *(exc(lambda: list(b.__annotations__)).get("ok") or ())] if n in NAMES] or NAMES
        c.__protocol_attrs__ = [rng.choice(have) if rng.random() < .85 else rng.choice(NAMES) for _ in range(rng.randrange(4))]
        a.update(own=bool(own), attrs=c.__protocol_attrs__, sub=issubclass(o, Generic) and bool(getattr(o, "_is_protocol", False)), mro=[pb(b) for b in o.__mro__])
    elif fn == "pinitsub":
        up = types.new_class("U", (Protocol,)) if rng.random() < .5 else None
        if up and rng.random() < .5:
            up._is_runtime_protocol = rng.choice([True, False, 1])
        c = types.new_class("S", tuple(x for x in (up, Protocol if rng.random() < .6 or not up else None) if x))
        for n in ("_is_protocol", "__subclasshook__", "__init__", "__typing_is_deprecated_inherited_runtime_protocol__"):
            if n in c.__dict__:
                delattr(c, n)
        if rng.random() < .4:
            c._is_protocol = rng.choice([True, False, 1, 0, None])
        if rng.random() < .3:
            c.__subclasshook__ = None
        if rng.random() < .3:
            c.__init__ = rng.choice([len, Protocol.__init__])
        if rng.random() < .4:
            c._is_runtime_protocol = rng.choice([True, False])
        h["c"], s = c, h.setdefault("sup", rout(rng, None))
        a.update(sup=s.out(), own=bool(c.__dict__.get("_is_protocol", False)), base=Protocol in c.__bases__, runtime=bool(getattr(c, "_is_runtime_protocol", False)), hasHook="__subclasshook__" in c.__dict__, init=c.__init__ is Protocol.__init__)
    elif fn == "prc":
        class D:
            def __init__(self, e):
                self.e = e

            def __get__(self, o, t=None):
                raise self.e
        c = h["c"] = types.new_class("K", rng.choice([(Protocol,)] * 6 + [(Protocol[T],), (typing.SupportsInt,), (Generic[T],), ()]), {"metaclass": Rep} if rng.random() < .5 else {})
        rep = rout(rng, "<K>")
        if type(c) is Rep:
            c._rep = rep
        ns = rng.sample(NAMES[:5] + ["e", "f", "d'"], rng.randrange(5))
        for n in ns:
            if rng.random() < .85:
                setattr(c, n, D(rng.choice([*ERRS, AttributeError("z"), AttributeError("z")])) if rng.random() < .25 else rng.choice([None, 1, len, int]))
        c.__protocol_attrs__ = ns
        if rng.random() < .4:
            c.__typing_is_deprecated_inherited_runtime_protocol__ = rng.choice([True, False])
        a.update(generic=issubclass(c, Generic), prot=bool(getattr(c, "_is_protocol", False)), rep=out2(lambda: repr(c)), marked=hasattr(c, "__typing_is_deprecated_inherited_runtime_protocol__"), members=[[n, exc(lambda: callable(getattr(c, n, None)))] for n in ns])


ENV = {**base.ENV, "strs": base.ENV["strs"] + [[n, repr(n), comp(n)] for n in dict.fromkeys(NAMES + ["d", "e", "f"])]}


def run(fn, h, a):
    c = h.get("c")
    if fn == "pattrs":
        r = typing._get_protocol_attrs(c)
        assert type(r) is set
        return sorted(r)
    if fn == "pnoinit":
        return runnoinit(h, a)
    if fn == "pcaller":
        def frame(n):
            v = h["frame"][n]()
            return types.SimpleNamespace(f_globals={} if v is None else {"__name__": v})
        with patched((typing, "sys", types.SimpleNamespace(_getframemodulename=lambda n: h["mod"][n](), _getframe=frame))):
            return typing._caller(a["depth"], a["dflt"])
    if fn == "preck":
        with patched((typing, "_caller", h["r"])):
            r = typing._allow_reckless_class_checks(a["depth"])
        assert h["r"].calls == [((a["depth"],), {})]
        return r
    if fn == "plazy":
        rs, o = [], inspect.getattr_static
        typing._lazy_load_getattr_static.cache_clear()
        try:
            for x in h["l"]:
                class M(types.ModuleType):
                    @property
                    def getattr_static(self):
                        i = x()
                        return [int, str, None][i]
                old = base.sys.modules["inspect"]
                base.sys.modules["inspect"] = M("inspect")
                try:
                    rs.append({"ok": enc(typing._lazy_load_getattr_static())})
                except BaseException as e:
                    rs.append({"exc": type(e).__name__, "msg": str(e)})
                finally:
                    base.sys.modules["inspect"] = old
        finally:
            typing._lazy_load_getattr_static.cache_clear()
        assert typing._lazy_load_getattr_static() is o
        return rs
    if fn == "parg1":
        return typing._type_check_issubclass_arg_1(h["x"])
    if fn == "pnew":
        d = {"q": 1}

        def new(mcls, name, bases, ns, /, **kw):
            assert mcls is Rep and bases is h["b"] and ns is d
            return ["t", [["s", name], ["t", [enc(v) for v in kw.values()]], enc(h["sup"]())]]
        with patched((abc.ABCMeta, "__new__", new)):
            return Meta.__new__(Rep, h["n"], h["b"], d, **h["kw"])
    if fn == "pinit":
        if "__protocol_attrs__" in c.__dict__:
            del c.__protocol_attrs__
        with patched((typing, "_get_protocol_attrs", h["at"])):
            assert Meta.__init__(c, *h["args"]) is None
        assert [x for x, _ in h["at"].calls] == ([(c,)] if a["prot"] else [])
        return sorted(c.__dict__["__protocol_attrs__"]) if "__protocol_attrs__" in c.__dict__ else None
    if fn in ("psub", "pinst"):
        kind = "subclass" if fn == "psub" else "instance"
        with patched((typing, "_allow_reckless_class_checks", h["reck"]), (typing, f"_abc_{kind}check", h["abc"]), (warnings, "warn", h["warn"]), (typing, "_lazy_load_getattr_static", lambda: static(h.get("tab")))):
            r = getattr(Meta, f"__{kind}check__")(c, h["o"])
        assert all(x == (c, h["o"]) for x, _ in h["abc"].calls) and all(x == ((), {}) for x in h["reck"].calls)
        assert all(x == ((a["text"],), {"category": DeprecationWarning, "stacklevel": 2}) for x in h["warn"].calls)
        return r
    if fn == "phook":
        r = typing._proto_hook.__func__(c, h["o"])
        return None if r is NotImplemented else r
    if fn == "pinitsub":
        before = dict(c.__dict__)
        with patched((typing, "_generic_init_subclass", h["sup"])):
            Protocol.__init_subclass__.__func__(c)
        after = dict(c.__dict__)
        new = {k: v for k, v in after.items() if k not in before or before[k] is not v}
        assert new.get("__subclasshook__") in (None, typing._proto_hook) and new.get("__init__") in (None, typing._no_init_or_replace_init)
        own = a["own"]
        assert not own or "_is_protocol" not in new
        assert set(new) <= {"_is_protocol", "__subclasshook__", "__init__", "__typing_is_deprecated_inherited_runtime_protocol__"}
        assert new.get("__typing_is_deprecated_inherited_runtime_protocol__", True) is True
        return [None if own else after["_is_protocol"], "__typing_is_deprecated_inherited_runtime_protocol__" in new, "__subclasshook__" in new, "__init__" in new]
    if fn == "prc":
        ks = ("_is_runtime_protocol", "__typing_is_deprecated_inherited_runtime_protocol__", "__non_callable_proto_members__")
        for k in (ks[0], ks[2]):
            if k in c.__dict__:
                delattr(c, k)
        old, e = c.__dict__.get(ks[1]), None
        try:
            e = {"ok": 7 if typing.runtime_checkable(c) is c else None}
        except BaseException as x:
            e = {"exc": type(x).__name__, "msg": str(x)}
        d = c.__dict__
        ran = ks[0] in d
        assert d.get(ks[0], True) is True and (ran or d.get(ks[1]) is old)
        return [ran, d.get(ks[1]) if ran else None, sorted(d[ks[2]]) if ks[2] in d else None, e]
