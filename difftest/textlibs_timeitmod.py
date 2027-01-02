"""Differential test of Lib/timeit.py.

    python3 difftest/textlibs_timeitmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, compile(), exec(), globals(), Timer, gc, itertools.repeat(), traceback.print_exc() and linecache.cache are stand-ins that write down what is asked of them and give or raise something made at random. No statement is run, and the garbage collector is left alone.
"""

import linecache
import sys
import timeit as M
import traceback

import common
import textlibs_lzbfiles as L
from textlibs_copyregmod import Table
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"compile": .1, "exec": .1, "gc.enable": .2, "timeit": .1}
RUN = [ValueError, ZeroDivisionError, KeyboardInterrupt, OSError]
TIMER = M.default_timer
TIMED = M.Timer
T.VALUES[type(TIMER)] = lambda f, before=T.VALUES.get(type(TIMER)): {"m": "default_timer"} if f is TIMER else before(f)


class Lines(Table):
    """linecache.cache"""
    __setitem__ = lambda self, k, v: super(Lines, self).__setitem__(k, tuple(known(x) if type(x) is list else x for x in v))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=RUN: w.fn(n, give, list(exc))
    run = fn("exec", X, [NameError, KeyError, KeyboardInterrupt])

    def exec_(code, g, names):
        U.NEW[id(names)] = 1, 0, names       # the dict that was made after self.timer was set
        names["inner"] = run(code, g, names)
    cache = Lines(w, "linecache.cache", {})
    new = {"compile": fn("compile", X, [SyntaxError, ValueError]), "exec": exec_, "callable": lambda o: w.call("callable", (o,), {}, r_(True, True, True, False), []) if isinstance(o, X) else callable(o), "_globals": fn("_globals", X, []), "Timer": fn("Timer", lambda w: X(w, {"timeit": meth(X, RUN), "repeat": meth(X, RUN)})),
           "gc": NS(isenabled=fn("gc.isenabled", boolish, []), disable=fn("gc.disable", None, [RuntimeError]), enable=fn("gc.enable", None, [RuntimeError])), "itertools": NS(repeat=fn("itertools.repeat", X, [TypeError, OverflowError]))}
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()], (linecache, "cache", cache), (traceback, "print_exc", fn("traceback.print_exc", None, [TypeError, ValueError]))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **P.free, **k})


def repeat(o, *a, **k):
    """Timer.repeat(), whose list is made before anything is asked"""
    r = TIMED.repeat(o, *a, **k)
    U.NEW[id(r)] = 0, 0, r
    return r


def reindent(t, n):
    """A count that is too great has one text in a fresh function and another one after some calls: the first one is given."""
    try:
        return M.reindent(t, float(n) if isinstance(n, float) else n)      # a stand-in of a float has a * of its own
    except OverflowError as e:
        if str(e) != "Python int too large to convert to C ssize_t":
            raise
        raise OverflowError("cannot fit 'int' into an index-sized integer") from None


text = most(r_("pass", "x = 1", "a\nb", "if x:\n    y\n", "", "\n", "'{'", "{stmt}", "é\r\n"), r_(5, None, b"pass", bytearray(b"x\n"), X))
code = most(text, X)
number = most(r_(1, 5, 0), r_(None, -1, True, 10 ** 30, X, "a"))
add("TM.reindent", reindent, text, most(r_(4, 8, 0, 1), r_(-1, True, None, 2 ** 63, -2 ** 63 - 1, "a", lambda w: flt(w, 2.0))))
add("TM.init", M.Timer.__init__, X, **opt(stmt=code, setup=code, timer=some, globals=r_(None, X, lambda w: known({}))), weight=4)
words = lambda w: tuple((n, w.rng.choice([True, False, None, 1, X(w)])) for n in w.rng.sample(["colorize", "limit", "chain"], w.rng.randrange(3)))
add("TM.exc", lambda o, k, *a, **f: TIMED.print_exc(o, *a, **f, **dict(k)), lambda w: X(w, {"src": most(r_("def inner():\n    pass\n", "x", "", None), r_(5, b"x\n", X))}), words, **opt(file=r_(None, X)), weight=2)
add("TM.timeit", M.Timer.timeit, lambda w: X(w, {"inner": meth(X, RUN), "timer": some}), **opt(number=number), weight=2)
taken = lambda w: w.rng.choice([flt(w, .1), flt(w, .1), flt(w, .3), flt(w, .2), 0, 1, None if w.rng.random() < .1 else 5, X(w)])
timed = lambda w: X(w, {"timeit": meth(taken, RUN)})
add("TM.repeat", repeat, timed, **opt(repeat=most(r_(0, 1, 2, 5), r_(-1, True, None, "a", lambda w: flt(w, 2.0))), number=number), weight=2)
add("TM.auto", M.Timer.autorange, timed, **opt(callback=r_(None, 0, lambda w: X(w, ret=X)), target_time=r_(lambda w: flt(w, .2), lambda w: flt(w, .1), 1, 0, 5)), weight=3)
timer = r_(None, X)
add("TM.call", M.timeit, **opt(stmt=code, setup=code, timer=timer, number=number, globals=some))
add("TM.calls", M.repeat, **opt(stmt=code, setup=code, timer=timer, repeat=number, number=number, globals=some))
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
