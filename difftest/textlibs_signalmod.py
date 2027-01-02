"""Differential test of Lib/signal.py.

    python3 difftest/textlibs_signalmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The module _signal, the classes Signals and Handlers, int() and isinstance() are stand-ins that write down what is asked of them and give or raise something made at random: no handler is set, and no signal is waited for.
"""

import ast
import signal as SI
import sys

import common
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, most, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"int": .5}
BAD = [OSError, ValueError, TypeError, RuntimeError]
tree = ast.parse(open(SI.__file__).read())       # the module deletes _wraps() at its end
held = {}
exec(compile(ast.Module([n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "_wraps"], []), SI.__file__, "exec"), held)


class Kind(Mod):
    """Signals or Handlers, which are called with a number"""
    def __call__(self, v):
        w = self.w
        try:
            e = w.call("()", (self, v), {}, X, [ValueError] * 5 + [TypeError, KeyError, StopIteration, KeyboardInterrupt])
        except ValueError:
            w.__dict__.setdefault("out", []).append(v)
            raise
        w.__dict__.setdefault("out", []).append(e)
        return e


class Given(C.Each):
    """What _signal gives for a set: each member is asked for."""


for c in (Kind, Given):
    c.__name__ = c.__qualname__ = "AnObject"


def order(s):
    """The members of a set in the order in which they were put into it"""
    w = Y.NOW[0]
    l = [*w.__dict__.get("out", []), *w.__dict__.get("seen", [])]
    at = lambda x: next(i for i, y in enumerate(l) if y is x or type(y) is type(x) and not isinstance(x, X) and y == x)
    return sorted(s, key=at)


number = r_(1, 2, 2, 9, 15, 15, 64, 0, -1, 65, True, 10 ** 30)
handler = most(r_(0, 1, 0, 1, X, X, None), r_(5, "a", True, lambda w: flt(w, 1.0)))
signum = most(r_(2, 15, 9, X), r_(0, -1, None, "15", b"5", True, 10 ** 30, lambda w: flt(w, 2.5), (1,), lambda w: known([1]), lambda w: known({})))
group = most(lambda w: tuple(number(w) if callable(number) else number for _ in range(w.rng.randrange(6))), r_(lambda w: Given(w, number), lambda w: Given(w, number), None, 5))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give, exc=BAD: w.fn(n, give, list(exc))
    real = isinstance

    def isinstance_(o, c):
        if c is int_:
            return w.call("isinstance", (o, c), {}, boolish, []) if real(o, X) else real(o, int)
        return real(o, c)
    int_ = Kind(w, "int")
    made = lambda o: int(o) if type(o) in (int, bool) else w.call("int", (o,), {}, r_(5, 0, 1, 15), [TypeError, TypeError, ValueError, ValueError, OverflowError, KeyboardInterrupt])
    int_.__dict__["made"] = made
    fake = NS(signal=fn("_signal.signal", handler), getsignal=fn("_signal.getsignal", handler), sigwait=fn("_signal.sigwait", most(number, r_(None, X))), pthread_sigmask=fn("_signal.pthread_sigmask", group), sigpending=fn("_signal.sigpending", group), valid_signals=fn("_signal.valid_signals", group))
    return V.Both(P.out(w), Patch((SI, "_signal", fake), (SI, "Handlers", Kind(w, "Handlers")), (SI, "Signals", Kind(w, "Signals")), (SI, "int", int_), (SI, "isinstance", isinstance_)))


call = Kind.__call__
Kind.__call__ = lambda self, v: self.__dict__["made"](v) if "made" in self.__dict__ else call(self, v)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def members(f):
    """A set, as the list of its members in order"""
    def g(*a):
        s = f(*a)
        assert type(s) is set
        m = Members(order(s))
        m.made = len(Y.NOW[0].log)       # no stand-in gives a set, so that the function has made it
        return m
    return g


class Members(list):
    """A set, whose members are in the order in which they came"""


T.VALUES[Members] = lambda x: {"d": [{"i": x.made}, {"i": 0}, [{"m": "set"}, *map(U.val, x)]]}
add("SG.enum", SI._int_to_enum, most(number, some), lambda w: Kind(w, "Signals"), weight=2)
add("SG.int", SI._enum_to_int, signum, weight=2)
add("SG.wraps", lambda f, g: held["_wraps"](f)(g), lambda w: X(w, {"__doc__": some}), X, weight=.5)
add("SG.signal", SI.signal, signum, most(handler, signum), weight=5)
add("SG.get", SI.getsignal, signum, weight=2)
add("SG.wait", SI.sigwait, r_(X, (1, 2), None), weight=2)
add("SG.mask", members(SI.pthread_sigmask), r_(0, 1, 2, X), r_(X, (1, 2), ()), weight=5)
add("SG.pending", members(SI.sigpending), weight=4)
add("SG.valid", members(SI.valid_signals), weight=3)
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
