"""Differential test of Lib/copyreg.py.

    python3 difftest/textlibs_copyregmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. Classes, the tables of the module, object, type(), isinstance() and callable() are stand-ins that write down what is asked of them and give or raise something made at random; no class is registered or changed.
"""

import copyreg as G
import operator
import sys
import typing

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"isinstance": .6}
BAD = [TypeError, ValueError, KeyboardInterrupt]


class Table(Mod):
    """A dict of the module"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, self.__dict__["item"], [KeyError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError, MemoryError])
    __delitem__ = lambda self, k: self.w.call("del []", (self, k), {}, None, [KeyError])
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(*self.__dict__["has"]), [TypeError])


class Space(C.Dict):
    """The __dict__ of a class"""


class Class(C.X):
    """A class: what is read of it, and called, is asked."""
    def __getattribute__(self, n):
        if n in ("__dict__", "__new__", "__init__", "__class__") and sys._getframe(1).f_code.co_filename == G.__file__:
            give, exc = object.__getattribute__(self, "__dict__")["gives"].get(n, X), [AttributeError]
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give, exc)
        return super().__getattribute__(n)


class Slots(C.Each):
    """__slots__ that are no list"""


class Args(C.Each):
    """args that are no tuple: list() asks for their length"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 5), [TypeError, TypeError, ValueError, OverflowError])


for c in (Table, Space, Class, Slots, Args):
    c.__name__ = c.__qualname__ = "AnObject"
U.ERR += [AssertionError, MemoryError]
NAMED = {id(operator.getitem): "operator.getitem", id(G._reconstructor): "_reconstructor"}
for k in {type(operator.getitem), type(G._reconstructor)}:
    T.VALUES[k] = (lambda old: lambda f: {"m": NAMED[id(f)]} if id(f) in NAMED else old(f))(T.VALUES.get(k))
U.T = T
slot = r_("a", "b", "__x", "__x", "_y", "__z__", "__dict__", "__weakref__", "__", "___", "é", "", "__é")
slots = most(lambda w: known([slot(w) for _ in range(w.rng.randrange(4))]), r_("__a", "b", "__dict__", "", ("__p", "q"), (), lambda w: Slots(w, slot), lambda w: known({"a": 1, "__b": 2}), None, 5))
title = most(r_("C", "_C", "__", "_", "", "É", "__Ab__"), r_("x'y"))
space = lambda w: Space(w, {"get": meth(r_(None, None, None, None, X, lambda w: known(["a"])), [TypeError])}, slots)
part = lambda w: Class(w, {"__dict__": space, "__name__": title})
made = meth(X, BAD)


def new(w):
    """base.__new__, whose __self__ may be this base"""
    return X(w, {"__self__": lambda w: w.__dict__["turn"] if w.rng.random() < .6 else X(w)}, ret=X)


def base(w):
    def first(w):
        w.__dict__["turn"] = b
        return new(w)
    b = Class(w, {"__flags__": r_(512, 512 + 1024, 0, 256, 1535, 1023, 2 ** 40, -1, True), "__new__": first, "__name__": title}, ret=X)
    return b


def mro(w):
    """The classes of self, with the class that was given as its class among them"""
    l = [w.__dict__["cls"]] if w.rng.random() < .6 else [base(w)]
    l += [base(w) for _ in range(w.rng.randrange(3))]
    return tuple(l + [w.__dict__["object"]] * (w.rng.random() < .6)) if w.rng.random() < .9 else w.rng.choice([None, 5, (), lambda w: C.Each(w, base)])


def cls(w):
    c = w.__dict__["cls"] = base(w)
    c.__dict__["gives"]["__mro__"] = lambda w: (lambda v: v(w) if callable(v) and not isinstance(v, X) else v)(mro(w))
    return c


def getstate(w):
    return w.__dict__["getstate"] if w.rng.random() < .5 else meth(r_(None, None, X, lambda w: known({"a": 1}), lambda w: known({})), BAD)(w)


def the_object(w):
    """The class object, of which there is one in a world"""
    return w.__dict__.setdefault("object", Mod(w, "object", {"__flags__": r_(0, 256, 512), "__new__": made, "__init__": meth(None, BAD), "__getstate__": getstate}))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    real = isinstance
    obj = the_object(w)
    w.__dict__["getstate"] = X(w, ret=r_(None, X, lambda w: known({"a": 1})))
    kind = Mod(w, "_new_type")
    again = w.op in ("G.add", "G.remove")
    key, code = (w.__dict__.get("key"), w.__dict__.get("code")) if again else (None, None)
    hit = w.rng.random() < .5
    R = lambda n, v: Table(w, n, {"get": meth(lambda w: v if hit and w.rng.random() < .9 else w.rng.choice([None, 5, ("m", "n"), X(w)]), [TypeError]), "clear": meth(None, BAD)})
    tables = {"_extension_registry": R("_extension_registry", code), "_inverted_registry": R("_inverted_registry", key), "_extension_cache": R("_extension_cache", None), "dispatch_table": R("dispatch_table", None)}
    for n, t in tables.items():
        t.__dict__.update(item=r_(5, 7, ("m", "n"), ("é", "x'y"), "a", None), has=(False, False, False, True) if n != "_extension_cache" else (True, False))
    isinstance_ = lambda o, c: w.call("isinstance", (o, c), {}, boolish, [TypeError]) if c is kind else real(o, c)
    callable_ = lambda o: w.call("callable", (o,), {}, r_(True, True, True, False), []) if real(o, X) else callable(o)
    type_ = lambda o: w.call("type", (o,), {}, lambda w: X(w, {"__getstate__": getstate}), [])
    int_ = lambda o: int(o) if type(o) in (int, bool) else w.call("int", (o,), {}, r_(5, 1, 0, -3, 2 ** 31), [TypeError, ValueError])
    return V.Both(P.out(w), Patch((G, "object", obj), (G, "_new_type", kind), (G, "isinstance", isinstance_), (G, "callable", callable_), (G, "type", type_), (G, "int", int_), *[(G, n, t) for n, t in tables.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def keep(n, f):
    """The argument is kept in the world, so that the tables can hold it."""
    def g(w):
        w.__dict__[n] = v = f(w)
        return v
    return g


def extend(f):
    """The tables give back the key and the code that were given."""
    def g(m, n, c):
        w = Y.NOW[0]
        w.__dict__["key"], w.__dict__["code"] = (m, n), c
        with out(w):
            return f(m, n, c)
    return g


me = lambda w: Class(w, {"__class__": cls, "__getstate__": getstate, "__slots__": r_(None, (), (), "a", X), "__dict__": r_(None, X, lambda w: known({"a": 1}), lambda w: known({}))})
code = most(r_(1, 5, 5, 127, 2 ** 31 - 1), r_(0, -1, 2 ** 31, 2 ** 31 - 2, 10 ** 30, True, False, lambda w: flt(w, 5.0), lambda w: flt(w, 2.5), "5", "a", None, X))
word = most(r_("m", "n", "é", ""), r_("x'y", "a\nb", None, 5, "%s"))
add("G.pickle", G.pickle, X, most(X, some), weight=2, **opt(constructor_ob=r_(None, X, X, 5, 0)))
add("G.cons", G.constructor, most(X, some))
add("G.complex", G.pickle_complex, lambda w: X(w, {"real": some, "imag": some}))
add("G.union", G.pickle_union, lambda w: X(w, {"__args__": some}))
add("G.super", G.pickle_super, lambda w: X(w, {"__thisclass__": some, "__self__": some}))
kind = lambda w: Class(w, {"__new__": made, "__init__": lambda w: meth(None, BAD)(w)})
add("G.rebuild", G._reconstructor, X, r_(kind, kind, the_object), some, weight=3)
add("G.reduce", G._reduce_ex, me, most(r_(0, 1), r_(2, 3, -1, True, X, "a", None, lambda w: flt(w, 1.5))), weight=12)
add("G.newobj", G.__newobj__, kind)
add("G.newobjEx", G.__newobj_ex__, kind, most(r_((), (1,), ("a", None)), r_(None, 5, "ab", lambda w: known([1, 2]), lambda w: Args(w, some))), most(r_(lambda w: known({}), lambda w: known({"a": 1}), lambda w: known({"a": 1, "é": None})), r_(None, 5, lambda w: known({5: 1}))), weight=2)
klass = lambda w: Class(w, {"__dict__": space, "__slots__": r_((), "a", None), "__mro__": most(lambda w: tuple(part(w) for _ in range(w.rng.randrange(4))), r_(None, 5, lambda w: C.Each(w, part)))})
add("G.slots", G._slotnames, klass, weight=8)
add("G.add", extend(G.add_extension), word, word, code, weight=4)
add("G.remove", extend(G.remove_extension), word, word, code, weight=4)
add("G.clear", G.clear_extension_cache, weight=.3)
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
