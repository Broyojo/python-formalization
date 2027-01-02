"""Differential test of Lib/concurrent/interpreters/__init__.py.

    python3 difftest/textlibs_interps.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the class, `_interpreters`, the table of the known interpreters, the information about an exception, threading.Thread(), type() and super() are stand-ins that write down what is asked of them and give or raise something made at random; so are isinstance(), int(), hash() and dict() for an object, and Interpreter() and ExecutionFailed() where another function calls them. No interpreter is made and no thread is started.
"""

import sys
import types

import _interpreters
import concurrent.interpreters as M

import common
import textlibs_aioproactor as Q
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"Interpreter": .2, "_known.__getitem__": .5, "_interpreters.decref": .3, "._ownsref": .03, ".excinfo": .15, ".errdisplay": .15, "_interpreters.incref": .2}
GONE = M.InterpreterNotFoundError
BAD = [M.InterpreterError, GONE, ValueError, KeyboardInterrupt]
I, E = M.Interpreter, M.ExecutionFailed
DEFAULTS = I._decref.__kwdefaults__
assert DEFAULTS == {"InterpreterNotFoundError": GONE, "_interp_decref": _interpreters.decref}
U.ERR.extend([M.InterpreterError, GONE, E])
NAMES = ("__name__",)


class Self(X):
    """A class: its __name__ is asked too when the module reads it"""

    def __getattribute__(self, n):
        if n in NAMES and sys._getframe(1).f_code.co_filename == M.__file__:
            give = object.__getattribute__(self, "__dict__")["gives"].get(n)
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give, [AttributeError])
        return super().__getattribute__(n)


class Words(X):
    """An interpreter or its class: the table of the words is that of Interpreter."""

    def __getattribute__(self, n):
        return I._WHENCE_TO_STR if n == "_WHENCE_TO_STR" else super().__getattribute__(n)


for c in (Self, Words):
    c.__name__ = c.__qualname__ = "AnObject"


class Table:
    """The table of the known interpreters or queues"""

    def __init__(self, w, name, give, fn):
        self.get, self.put, self.drop = fn(name + ".__getitem__", give, [KeyError] * 4 + [TypeError]), fn(name + ".__setitem__", None, [TypeError]), fn(name + ".__delitem__", None, [KeyError] * 4 + [TypeError])

    __getitem__ = lambda self, k: self.get(k)
    __setitem__ = lambda self, k, v: self.put(k, v)
    __delitem__ = lambda self, k: self.drop(k)


def shared(w, fn, own=Self):
    """What both modules ask of the builtins"""
    def isinstance_(o, c):
        c = int if c is int_ else c
        return w.call("isinstance", (o, c), {}, boolish, [TypeError]) if isinstance(o, X) else isinstance(o, c)
    int_ = lambda v: w.call("int", (v,), {}, r_(0, 1, 7, -2, X), [ValueError, TypeError]) if isinstance(v, X) else int(float(v) if isinstance(v, float) else v)
    hash_ = lambda v: hash(v) if type(v) in (int, bool) else w.call("hash", (v,), {}, r_(0, 12, -5), [TypeError])
    return {"isinstance": isinstance_, "int": int_, "hash": hash_, "type": fn("type", lambda w: Self(w, {"__name__": r_("Interpreter", "Queue", "Sub", "é", X)}), []),
            "super": lambda: NS(__new__=fn("super().__new__", X, [TypeError]), __init__=fn("super().__init__", None, [TypeError]), __str__=fn("super().__str__", r_("text", "", "é\n", X), [ValueError]))}


def keyed(f, plain, *names):
    """f, which takes what comes after the first few arguments by name only"""
    return lambda *a, **k: f(*a[:plain], **dict(zip(names, a[plain:])), **k)


pair = most(r_(*[lambda w: (w.rng.randrange(4), w.rng.choice([1, 1, 1, 1, 5, 0, X(w)]))] * 6), r_(None, (), (1,), (1, 2, 3), 5, "ab", "a", X))
result = most(r_(lambda w: (w.some(), None), lambda w: (None, X(w))), r_(None, (1,), (1, 2, 3), lambda w: (X(w), 0)))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    low = lambda **k: NS(**{n: fn("_interpreters." + n, g) for n, g in k.items()}, **{n: getattr(_interpreters, n) for n in dir(_interpreters) if n.startswith("WHENCE")})
    new = {**shared(w, fn), "_known": Table(w, "_known", X, fn), "threading": NS(Thread=fn("threading.Thread", lambda w: X(w, {"start": meth(None, [RuntimeError])}), [TypeError])), "dict": fn("dict", X, [TypeError, ValueError]),
           "_interpreters": low(create=r_(0, 3, X), list_all=most(lambda w: known([pair(w) if w.rng.random() < .1 else (w.rng.randrange(4), w.rng.randrange(6)) for _ in range(w.rng.randrange(4))]), r_(None, (), ((1, 5),), 5, X)), get_current=pair, get_main=pair, whence=most(r_(0, 1, 2, 3, 4, 5), r_(6, X, None)),
                                incref=None, decref=None, is_running=boolish, destroy=None, set___main___attrs=None, exec=r_(None, X), call=result)}
    if w.op not in ("CN.fail", "CN.str"):
        new["ExecutionFailed"] = fn("ExecutionFailed", r_(*[Q.an_error] * 6, X), [TypeError, AttributeError])
    if w.op in ("CN.create", "CN.list", "CN.now", "CN.main"):
        new["Interpreter"] = fn("Interpreter", X, [GONE] * 4 + [ValueError])
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


def decref(o, **k):
    """_decref() whose default for _interp_decref is the stand-in"""
    f = types.FunctionType(I._decref.__code__, M.__dict__, "_decref")
    f.__kwdefaults__ = {**DEFAULTS, "_interp_decref": M._interpreters.decref}
    return f(o, **k)


name = lambda w: Self(w, {"__name__": r_("ValueError", "ValueError", "", "é", None, X)})
info = lambda w: X(w, {"formatted": r_("ValueError: no", "", None, X), "type": r_(name, name, name, None), "msg": r_("no", "no", "", None, X), "errdisplay": r_("Traceback\n  x", "", None, X, 5)})
add("CN.fail", E.__init__, X, info, weight=3)
add("CN.str", E.__str__, lambda w: X(w, {"excinfo": r_(info, info, info, info, None)}), weight=2)
for n, f in dict(create=M.create, now=M.get_current, main=M.get_main).items():
    add("CN." + n, f)
add("CN.list", M.list_all, weight=3)
number = most(r_(0, 1, 2, 7), r_(True, False, -1, 2 ** 70, None, "a", "é'", b"a", (), (1,), (1, "b"), X, X, X, lambda w: known([]), lambda w: known([1]), lambda w: known({}), lambda w: flt(w, 1.0)))
where = most(r_(None, 0, 1, 2, 3, 4, 5, 5), r_(6, -1, True, False, "a", b"a", (), (5,), X, lambda w: known([]), lambda w: known({}), lambda w: (known([1]), 2), bytearray(b"a"), lambda w: flt(w, 5.0), lambda w: flt(w, 2.5)))
add("CN.new", I.__new__, Words, number, **opt(_whence=where, _ownsref=r_(None, True, False, X, 0)), weight=6)
number = most(number, r_(-1, 2 ** 61 - 1, 2 ** 61, -2 ** 61, -2 ** 61 + 1, 2 ** 61 - 2, 2 ** 200))
me = lambda w: Words(w, {"id": number, "_id": number, "_ownsref": boolish, "_whence": where, "_decref": meth(None, BAD), "_call": meth(some, BAD)})
for n, f in dict(repr=I.__repr__, hash=I.__hash__, reduce=I.__reduce__, id=I.id.fget, word=I.whence.fget, runs=I.is_running, close=I.close).items():
    add("CN." + n, f, me)
add("CN.del", I.__del__, me)
add("CN.decref", keyed(decref, 1, "InterpreterNotFoundError", "_interp_decref"), me, **opt(InterpreterNotFoundError=lambda w: w.rng.choice([GONE, ValueError]), _interp_decref=lambda w: X(w, {}, None)), weight=2)
words = r_({}, {"k": 1}, {"a": None, "b": "x"}, {"self": 1, "ns": 2, "callable": 3})
add("CN.prepare", lambda o, k, *a, **n: I.prepare_main(o, *a, *n.values(), **k), me, words, **opt(ns=r_(None, X, {"x": 1}, {}, 5, ())), weight=2)
add("CN.exec", I.exec, me, r_("x = 1", X, None))
args = r_((), (1,), ("a", None), (X,), (1, 2, 3))
add("CN.callee", I._call, me, X, args, words)
add("CN.call", lambda o, f, a, k: I.call(o, f, *a, **k), me, some, args, words)
add("CN.thread", lambda o, f, a, k: I.call_in_thread(o, f, *a, **k), me, some, args, words)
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
