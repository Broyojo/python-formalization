"""Differential test of Lib/_py_abc.py.

    python3 difftest/textlibs_pyabc.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The classes, their caches and registries, WeakSet(), super(), type(), isinstance(), issubclass(), print() and the class ABCMeta with its counter are stand-ins that write down what is asked of them and give or raise something made at random. No class is made.
"""

import sys

import _py_abc as M

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"isinstance": .03, "__subclasscheck__": .1, ".__class__": .2, "issubclass": .03}
BAD = [TypeError, ValueError, KeyboardInterrupt, StopIteration]
A = M.ABCMeta
NAMES = ("__class__", "__dict__", "__module__", "__qualname__", "__mro__", "__name__")
T.VALUES[frozenset] = lambda f: U.val((type("frozenset", (), {}), *sorted(f)))
T.VALUES[type(NotImplemented)] = lambda x: {"m": "NotImplemented"}
T.VALUES[type] = lambda x: {"m": x.__name__}


class Self(X):
    """A class, or an instance: what every object has is asked too when the module reads it"""

    def __getattribute__(self, n):
        if n in NAMES and sys._getframe(1).f_code.co_filename == M.__file__:
            give = object.__getattribute__(self, "__dict__")["gives"].get(n)
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give or X, [AttributeError] if give else None)
        return super().__getattribute__(n)


class Bag(L.Holder):
    """A cache or registry, or a list that is asked: it says what is in it, and it can be iterated over"""
    __iter__ = C.Each.__iter__


for c in (Self, Bag):
    c.__name__ = c.__qualname__ = "AnObject"


def bag(w, member=X):
    b = Bag(w, {"add": meth(None, [TypeError]), "clear": meth(None, [RuntimeError])})
    b.__dict__["make"] = member
    return b


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    weak = fn("WeakSet", bag, [MemoryError])
    L.N_NAMES[id(weak)] = "WeakSet", weak

    def type_(v):
        return w.call("type", (v,), {}, lambda w: w.__dict__.get("its") if w.rng.random() < .7 and w.__dict__.get("its") is not None else X(w), []) if isinstance(v, X) else type(v)

    def isinstance_(v, c):
        if c is bool or not isinstance(v, X):
            return isinstance(v, type if c is type_ else c if isinstance(c, type) else ())
        return w.call("isinstance", (v, type if c is type_ else c), {}, r_(True, True, True, False), BAD)

    def getattr_(o, n, *d):
        return w.call("getattr", (o, n, None), {}, value, BAD) if d == (None,) else getattr(o, n, *d)
    new = {"ABCMeta": Mod(w, "ABCMeta", {"_abc_invalidation_counter": r_(0, 3, 3, 5, X)}), "WeakSet": weak, "type": type_, "isinstance": isinstance_, "issubclass": fn("issubclass", r_(True, False, False)), "getattr": getattr_, "print": fn("print", None, [OSError, ValueError]),
           "super": lambda: NS(__new__=fn("super().__new__", lambda w: Self(w, {})))}
    if w.op == "PA.dump":
        new.update(get_cache_token=fn("get_cache_token", r_(0, 7, X), []), set=fn("set", r_(lambda w: known([X(w)]), X)))
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0,), **k})


value = lambda w: w.rng.choice([X(w, {"__isabstractmethod__": r_(True, True, False, X)}), X(w, {"__isabstractmethod__": r_(True, X)}), X(w), None, 5, "a"])
name = r_("a", "b", "é", "_abc_impl", "area", "__len__")
held = r_(lambda w: known({name(w): value(w) for _ in range(w.rng.randrange(4))}), lambda w: known({name(w): value(w) for _ in range(w.rng.randrange(4))}), lambda w: known({}), lambda w: X(w, {"items": meth(lambda w: C.Each(w, lambda w: (name(w), value(w))), BAD)}))
names = r_(lambda w: tuple(name(w) for _ in range(w.rng.randrange(3))), lambda w: C.Each(w, name), lambda w: w.rng.choice([(), None, 5, C.Each(w, name)]))
base = r_(lambda w: X(w, {"__abstractmethods__": names}), lambda w: X(w, {"__abstractmethods__": names}), 5)
bases = lambda w: tuple(base(w) for _ in range(w.rng.randrange(3)))
words = lambda w: tuple((n, some(w)) for n in w.rng.sample(["a", "metaclass_arg"], w.rng.randrange(3)))
count = r_(0, 3, 3, 3, 5, X)


def klass(w):
    """An ABC"""
    return Self(w, {"_abc_registry": bag, "_abc_cache": bag, "_abc_negative_cache": bag, "_abc_negative_cache_version": count, "__subclasscheck__": meth(r_(True, False, False, X, 0), BAD), "__subclasshook__": meth(r_(*[NotImplemented] * 7, True, False, X, None, 1), BAD),
                    "__subclasses__": meth(r_(lambda w: known([X(w) for _ in range(w.rng.randrange(3))]), bag), BAD), "__module__": r_("m", "é", X), "__qualname__": r_("A.B", "", X), "__dict__": lambda w: known({n: 1 for n in w.rng.sample(["_abc_registry", "_abc_cache", "_abc_", "a", "_ab", "__doc__"], w.rng.randrange(5))}),
                    "_abc_": value, "a": value})


def child(w):
    """A class that may be below an ABC"""
    k = Self(w, {"__mro__": lambda w: w.rng.choice([(k, Self(w)), (k, w.me), (w.me, k), (Self(w), w.me), (), bag(w)])})
    return k


def instance(w):
    def its(w):
        w.__dict__["its"] = x = X(w)
        return x
    return Self(w, {"__class__": its})


def mine(w):
    w.me = klass(w)
    return w.me


odd = r_(None, 5, "a", b"a", (), lambda w: known([1]), lambda w: known({}), lambda w: flt(w, 1.5), True)
add("PA.token", M.get_cache_token, weight=.3)
add("PA.new", lambda m, n, b, d, k: A.__new__(m, n, b, d, **dict(k)), X, name, bases, held, words, weight=3)
add("PA.register", A.register, mine, most(child, odd), weight=2)
add("PA.dump", A._dump_registry, mine, **opt(file=r_(None, X)), weight=2)
add("PA.forget", A._abc_registry_clear, mine, weight=.4)
add("PA.clear", A._abc_caches_clear, mine, weight=.4)
add("PA.instance", A.__instancecheck__, mine, most(instance, odd), weight=3)
add("PA.sub", A.__subclasscheck__, mine, r_(*[child] * 9, odd), weight=6)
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
