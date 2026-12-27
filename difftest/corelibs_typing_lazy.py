"""`__getattr__` of the module, typing.py:3880-3949: part of corelibs_typing2_diff.py."""

import annotationlib
import collections.abc
import contextlib
import re
import typing
import warnings

from corelibs_typing_diff import out
from corelibs_typing_proto import patched, rout

FNS = ["lazy", "lazy", "byte"]
NAMES = ["ForwardRef", "Pattern", "Match", "ContextManager", "AsyncContextManager", "_collect_parameters", "ByteString", "", "pattern", "AbstractContextManager", "x'", "Text", "re"]
TEXTS = {"_collect_parameters": ["The private _collect_parameters function is deprecated and will be removed in a future version of Python. Any use of private functions is discouraged and may break in the future."],
         "ByteString": ["typing.ByteString", "{name!r} and 'collections.abc.ByteString' are deprecated and slated for removal in Python {remove}", 3, 17]}


def byte():
    with warnings.catch_warnings(action="ignore"):
        a = typing.__getattr__("ByteString")
        typing.__dict__.pop("ByteString")
        return a, typing._SpecialGenericAlias(collections.abc.ByteString, 0)


def gen(rng, fn, h, a):
    w = h["w"] = rout(rng, None, p=.3)
    a["wrn"] = w.out()
    if fn == "lazy":
        n = h["n"] = rng.choice(NAMES)
        a.update(n=n, rep=repr(n), want=TEXTS.get(n, []))
    else:
        h["x"], y = byte()
        o = h["o"] = rng.choice([1, b"", bytearray(), "x", int, bytes, bytearray, None, typing.List[int], typing.List])
        h["f"] = f = rng.choice(["__instancecheck__", "__subclasscheck__"])
        with warnings.catch_warnings(action="ignore"):
            sup = out(lambda: getattr(y, f)(o))
        a.update(m=h["x"].__module__, n=h["x"]._name, sup=sup, want=[f"{y.__module__}.{y._name}", None, 3, 17])


def run(fn, h, a):
    w, seen = h["w"], []

    def warn(text, **kw):
        assert kw == {"category": DeprecationWarning, "stacklevel": 2}
        seen.append([text])
        w()

    def deprecated(name, message=None, *, remove):
        seen.append([name, message, *remove])
        w()
    if fn == "byte":
        with warnings.catch_warnings(action="ignore"), patched((warnings, "_deprecated", deprecated)):
            try:
                return getattr(h["x"], h["f"])(h["o"])
            finally:
                assert seen[0] == a["want"]
    n, g = h["n"], typing.__dict__
    old = {k: g[k] for k in [n] if k in g}
    g.pop(n, None)
    before = dict(g)
    try:
        with patched((warnings, "warn", warn), (warnings, "_deprecated", deprecated)):
            try:
                x = typing.__getattr__(n)
            except BaseException:
                assert n not in g
                raise
            now = [k for k in g if k not in before], [v for k, v in g.items() if k not in before] == [x]
            assert getattr(typing, n) is x
        assert seen == [a["want"]] * (n in TEXTS)
    finally:
        g.pop(n, None)
        g.update(old)
    return [*now, describe(x)]


def describe(x):
    if x is annotationlib.ForwardRef:
        return ["ForwardRef"]
    if x is typing._collect_type_parameters:
        return ["collect"]
    if type(x) is not typing._SpecialGenericAlias:
        assert x.__origin__ is collections.abc.ByteString and x._nparams == 0 and x._removal_version == (3, 17)
        return ["ByteString"]
    m = {"re": re, "contextlib": contextlib}
    k = next(k for k in m if any(v is x.__origin__ for v in vars(m[k]).values()))
    assert x._defaults in ((), (bool | None,))
    return [k, x.__origin__.__name__, x._nparams, None if k == "re" else x._name, x._defaults != ()]
