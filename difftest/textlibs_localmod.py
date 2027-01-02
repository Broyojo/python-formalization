"""Differential test of Lib/_threading_local.py.

    python3 difftest/textlibs_localmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the impl object, threads, ref(), id(), current_thread(), RLock(), _localimpl() where local makes one, and the functions of object are stand-ins that write down what is asked of them and give or raise something made at random. The two functions that create_dict() makes for ref() are run by themselves, with what they hold as arguments, and as they are, behind create_dict().
"""

import _threading_local as M
import sys
import types

import common
import textlibs_lzbfiles as L
from textlibs_copyregmod import Table
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"get_dict": .5, "body": .2, "with end": .03, "object.__getattribute__": .1}
BAD = [TypeError, AttributeError, ValueError, KeyboardInterrupt]
GONE = {c.co_name: c for c in M._localimpl.create_dict.__code__.co_consts if isinstance(c, types.CodeType)}
START = object.__init__
CREATE = M._localimpl.create_dict


class Self(X):
    """An object whose __dict__, __class__ and __init__ are asked too"""

    def __getattribute__(self, n):
        if n in ("__class__", "__dict__", "__init__") and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "__dict__")["gives"].get(n, X), [AttributeError])
        return super().__getattribute__(n)

    def __setattr__(self, n, v):
        if type(v) is dict and n == "dicts":         # the new dict is made after the key was set
            U.NEW[id(v)] = 2, 0, v
        super().__setattr__(n, v)


class Lock(X):
    """A lock in a with statement; its end may swallow an exception"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, True, [RuntimeError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, r_(None, None, None, False, X), [RuntimeError])


for c in (Self, Lock):
    c.__name__ = c.__qualname__ = "AnObject"
T.VALUES[type(START)] = lambda f, before=T.VALUES.get(type(START)): {"m": "object.__init__"} if f is START else before(f)
table = lambda w: dressed(w, "a dict")


def dressed(w, n):
    t = Entries(w)
    t.__dict__["item"] = lambda w: (X(w), X(w)) if w.rng.random() < .9 else X(w, ret=X)
    return t


class Entries(X):
    """A dict that is asked"""
    __getitem__ = Table.__getitem__

    def __setitem__(self, k, v):
        if type(v) is tuple and type(v[1]) is dict:  # the new dict that create_dict() makes first
            U.NEW[id(v[1])] = 0, 0, v[1]
        Table.__setitem__(self, k, v)
    __delitem__ = Table.__delitem__


Entries.__name__ = Entries.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))

    def ref(o, f):
        L.N_NAMES[id(f)] = f.__name__, f
        w.__dict__.setdefault("made", []).append(f)
        return w.call("ref", (o, (f, *f.__defaults__)), {}, lambda w: X(w, ret=lambda w: None if w.rng.random() < .3 else Self(w, {"__dict__": table, "dicts": lambda w: X(w, {"pop": meth(X, [KeyError])})})), [TypeError])
    thread = lambda w: Self(w, {"__dict__": table})
    new = {"id": fn("id", r_(5, 2 ** 47), []), "ref": ref, "current_thread": fn("current_thread", thread, [RuntimeError]), "RLock": fn("RLock", X, [MemoryError]), "_localimpl": fn("_localimpl", lambda w: X(w, {"create_dict": meth(X, BAD)}))} if w.op != "LO.patch" else {}
    impl = lambda w: X(w, {"get_dict": meth(X, [KeyError, KeyError, KeyError, RuntimeError, StopIteration]), "create_dict": meth(X, BAD), "localargs": lambda w: (tuple(some(w) for _ in range(w.rng.randrange(3))), known({k: some(w) for k in w.rng.sample(["a", "é"], w.rng.randrange(3))})), "locallock": Lock})
    new["object"] = NS(__getattribute__=lambda o, n: w.call("object.__getattribute__", (o, n), {}, impl if type(n) is str and n == "_local__impl" else X, [AttributeError, AttributeError, TypeError]), __setattr__=fn("object.__setattr__", None), __delattr__=fn("object.__delattr__", None),
                       __new__=fn("object.__new__", Self, [TypeError]), __init__=START)
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def gone(n, free):
    """One of the two functions inside create_dict()"""
    def f(r, k):
        return types.FunctionType(GONE[n], M.__dict__, n, (k,), (types.CellType(r),))(None)
    assert GONE[n].co_freevars == (free,)
    return f


def later(o, first):
    """create_dict(), and then one of the two functions that it gave to ref()"""
    CREATE(o)
    return C.LAST[0].__dict__["made"][0 if first else 1](None)


def patch(o, a):
    with M._patch(o):
        return C.LAST[0].call("body", a, {}, X, [ValueError, AttributeError, StopIteration, KeyboardInterrupt])


me = lambda w: Self(w, {"key": r_("k", "_x.5"), "dicts": table, "__init__": meth(None, BAD), "__class__": lambda w: X(w, {"__name__": r_("local", "é'", "C", X)})})
name = most(r_("x", "__dict__", "__class__", "", "é"), r_(None, 5, X))
add("LO.init", M._localimpl.__init__, me)
add("LO.get", M._localimpl.get_dict, me)
add("LO.gone", gone("local_deleted", "wrthread"), lambda w: X(w, ret=lambda w: None if w.rng.random() < .3 else Self(w, {"__dict__": table})), r_("k", "é"))
add("LO.ended", gone("thread_deleted", "wrlocal"), lambda w: X(w, ret=lambda w: None if w.rng.random() < .3 else X(w, {"dicts": lambda w: X(w, {"pop": meth(X, [KeyError])})})), r_(5, 2 ** 47))
add("LO.create", M._localimpl.create_dict, me, weight=2)
add("LO.later", later, me, lambda w: w.rng.random() < .5, weight=2)
add("LO.patch", patch, me, lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), weight=3)
add("LO.new", lambda c, a, k: M.local.__new__(c, *a, **dict(k)), lambda w: Self(w, {"__init__": r_(lambda w: START, X)}), lambda w: tuple(some(w) for _ in range(w.rng.choice([0, 0, 1, 2]))), lambda w: tuple((k, some(w)) for k in w.rng.sample(["a", "é"], w.rng.choice([0, 0, 1]))), weight=2)
add("LO.read", M.local.__getattribute__, me, name, weight=3)
add("LO.write", M.local.__setattr__, me, name, some, weight=3)
add("LO.delete", M.local.__delattr__, me, name, weight=3)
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
