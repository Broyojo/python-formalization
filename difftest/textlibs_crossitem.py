"""Differential test of Lib/concurrent/interpreters/_crossinterp.py.

    python3 difftest/textlibs_crossitem.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the classes, classmethod(), type(), object.__new__() and the class of the exception are stand-ins that write down what is asked of them and give or raise something made at random. UNBOUND, UNBOUND_ERROR and UNBOUND_REMOVE are those of the module.
"""

import sys

import concurrent.interpreters._crossinterp as M

import common
import textlibs_aioproactor as Q
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"classmethod": .1, "type": .1, "()": .1}
BAD = [TypeError, ValueError, KeyboardInterrupt]
K, I = M.classonly, M.UnboundItem
SINGLE = I.__dict__["singleton"].value
CONSTANTS = {n: getattr(M, n) for n in ("UNBOUND", "UNBOUND_ERROR", "UNBOUND_REMOVE")}
for c in {type(v) for v in CONSTANTS.values()}:
    T.VALUES[c] = lambda x: {"m": L.N_NAMES[id(x)][0]}
NAMES = ("__doc__",)


class Self(X):
    """A class: its __doc__ is asked too when the module reads it"""

    def __getattribute__(self, n):
        if n in NAMES and sys._getframe(1).f_code.co_filename == M.__file__:
            give = object.__getattribute__(self, "__dict__")["gives"].get(n)
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give, [AttributeError])
        return super().__getattribute__(n)


Self.__name__ = Self.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    for n, v in CONSTANTS.items():
        L.N_NAMES[id(v)] = n, v
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    new = [(M, "classmethod", fn("classmethod"))]
    if w.op in ("CI.make", "CI.long", "CI.wide"):
        new += [(M, "type", fn("type")), (M, "object", NS(__new__=fn("object.__new__")))]
    return V.Both(P.out(w), Patch(*new))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


constant = r_(*[lambda w, n=n, v=v: (L.N_NAMES.__setitem__(id(v), (n, v)), v)[1] for n, v in CONSTANTS.items()])
odd = r_(None, True, False, 0, 4, -1, "UNBOUND", "é'", b"a", (), (1,), X, lambda w: known([]), lambda w: known([1]), lambda w: known({}), bytearray(b"a"), lambda w: flt(w, 1.0), lambda w: flt(w, 2.5), lambda w: (known([1]), 2), 10 ** 30)
doc = r_(None, "", M.UnboundItem.__doc__, "a cross-interpreter container, a cross-interpreter one", "cross-interpretercross-interpreter container", "nothing", X, 5, b"a")
kind = most(r_("queue", "channel", "", "QUEUE", "\u01c6 x", "\u00dfa", "cross-interpreter"), r_(X, None, 5, b"a"))
add("CI.init", K.__init__, X, some)
add("CI.name", K.__set_name__, lambda w: X(w, {"name": r_(None, None, "a", 0, X)}), some, r_("singleton", X, None))
add("CI.get", K.__get__, lambda w: X(w, {"getter": meth(X, BAD), "name": r_("singleton", "é", "", None)}), r_(None, None, X, 0, ""), X)
add("CI.make", SINGLE, lambda w: Self(w, {"__doc__": doc}), kind, r_("m", X, None), **opt(name=r_("UNBOUND", "N", X, None)), weight=4)
for n, c in (("CI.long", type("AnObject" + "x" * 60, (X,), {})), ("CI.wide", type("AnObjectx" + "\u00e9" * 30, (X,), {}))):
    add(n, SINGLE, lambda w: Self(w, {"__doc__": doc}), (lambda c: most(c, r_("queue", None, 5)))(c), r_("m"))
path = lambda w: X(w, {"_MODULE": r_("m.n", X, None, 5), "_NAME": r_("UNBOUND", X, "é")})
add("CI.new", I.__new__, path)
add("CI.show", I.__repr__, path)
add("CI.flag", M.serialize_unbound, r_(constant, constant, constant, odd), weight=2)
add("CI.back", M.resolve_unbound, r_(1, 2, 2, 3, 3, 3, odd, odd, lambda w: (L.N_NAMES.__setitem__(id(M.UNBOUND), ("UNBOUND", M.UNBOUND)), M.UNBOUND)[1]), lambda w: X(w, ret=Q.an_error), weight=3)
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
