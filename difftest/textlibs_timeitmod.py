"""Differential test of Lib/timeit.py.

    python3 difftest/textlibs_timeitmod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, compile(), exec(), globals(), Timer, gc, itertools.repeat(), traceback.print_exc() and linecache.cache are stand-ins that write down what is asked of them and give or raise something made at random. No statement is run, and the garbage collector is left alone.
"""

import _colorize
import argparse
import linecache
import sys
import timeit as M
import time
import traceback
import types
import warnings

import common
import textlibs_lzbfiles as L
from textlibs_copyregmod import Table
from textlibs_site import Mod
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"compile": .1, "exec": .1, "gc.enable": .2, "timeit": .1, "parse_args": .1, ".parse_args": .1, ".add_argument": .003, ".autorange": .1, ".repeat": .1}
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


class Exit(SystemExit):
    """A SystemExit whose code is asked"""
    code = property(lambda self: C.LAST[0].call("getattr", (self, "code"), {}, r_(0, 2, 2, None, "é", X), [AttributeError]))


Exit.__name__ = Exit.__qualname__ = "SystemExit"
T.VALUES[types.BuiltinFunctionType] = lambda f, before=T.VALUES[type(TIMER)]: {"m": "time.process_time"} if f is time.process_time else before(f)


def callback(f, before=T.VALUES[types.FunctionType]):
    """The callback of main() with what it holds"""
    if f.__qualname__ != "main.<locals>.callback":
        return before(f)
    held = dict(zip(f.__code__.co_freevars, [c.cell_contents for c in f.__closure__]))
    assert set(held) == {"precision", "reset", "theme"}
    return [{"m": "callback"}, U.val(held["theme"]), U.val(held["reset"]), U.val(held["precision"])]


T.VALUES[types.FunctionType] = callback
paint = most(r_("", "", "\x1b[1m"), r_(X, None, 5))
theme = lambda w: X(w, {n: paint for n in ("reset", "punctuation", "timing", "best", "per_loop", "warning", "warning_worst", "warning_best")})
span = lambda w: flt(w, w.rng.choice([1e-9, 2.5e-8, 1e-6, .99e-6, 1e-3, 3.3e-3, .1, .2, .25, 1.0, 123.456, 1e6, 0.0, -1e-7, 5e-10, 9.996e-7, float("inf"), float("nan"), 1e300]) if w.rng.random() < .5 else w.rng.random() * 10 ** w.rng.randrange(-11, 3))
spans = lambda w: known([span(w) for _ in range(w.rng.randrange(1, 6))] if w.rng.random() < .6 else [flt(w, .01 * (1 + w.rng.random())) for _ in range(w.rng.randrange(1, 6))] if w.rng.random() < .95 else [])
counts = r_(0, 0, 0, 1, 1, 2, 5, 100, 1000000, -3, 10 ** 30, 10 ** 400)
lines = r_(*[lambda w: known([w.rng.choice(["pass", "x = 1", "", "  y", "é\nz"]) for _ in range(w.rng.randrange(4))])] * 3)
given = {"process": r_(False, False, True), "statement": lines, "number": counts, "target_time": lambda w: flt(w, .2), "setup": lines, "repeat": r_(5, 5, 1, 0, -2, 3), "verbose": r_(0, 0, 1, 1, 2, 3, 20), "unit": r_(None, None, None, "nsec", "usec", "msec", "sec")}
timed2 = lambda w: X(w, {"autorange": meth(most(lambda w: (w.rng.choice([1, 2, 5, 1000, 0]), span(w)), r_(None, (1,), (1, 2, 3))), RUN), "repeat": meth(spans, RUN), "print_exc": meth(None, [ValueError])})


def a_list(l):
    """A list that the module makes and hands on is a list and no tuple"""
    return T.before(l) if (id(l) in U.NEW or id(l) in U.OLD) and (l is CUT[0] or not getattr(C.LAST[0], "plain", False)) else {"d": {"d": [U.val(v) for v in l]}}


CUT = [None]


class Argv(list):
    """The list sys.argv, whose part is a new list"""
    def __getitem__(self, i):
        CUT[0] = l = list(self)[i]
        U.NEW[id(l)] = len(C.LAST[0].log), 0, l
        return l


T.VALUES[list] = T.VALUES[Argv] = a_list


def main_outside(w):
    w.plain = True              # main() hands its lists to the parser, which are told by what is in them
    fn = lambda n, give=X, exc=RUN: w.fn(n, give, list(exc))
    parser = lambda w: X(w, {"add_argument": meth(None, [ValueError]), "parse_args": meth(lambda w: X(w, given), [Exit, Exit, Exit, TypeError])})
    return V.Both(out(w), Patch((M, "sys", Mod(w, "sys", {"argv": r_(X, lambda w: Argv(["timeit.py", "x"]), lambda w: Argv(["timeit.py", "-h", "é"]), lambda w: Argv()), "path": lambda w: X(w, {"insert": meth(None, [ValueError])}), "stderr": X})), (M, "Timer", fn("Timer", timed2, [SyntaxError, ValueError])), (M, "print", fn("print", None, [OSError])),
        (_colorize, "can_colorize", fn("_colorize.can_colorize", boolish, [])), (_colorize, "get_theme", fn("_colorize.get_theme", lambda w: X(w, {"timeit": theme}), [ValueError])), (argparse, "ArgumentParser", fn("argparse.ArgumentParser", parser, [TypeError])), (warnings, "warn_explicit", fn("warnings.warn_explicit", None, [Warning]))))


def add_main(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return main_outside(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, 0, .004), **P.free, **k})


def say(h, r, v, n, x):
    """The callback, which the Timer of a run of main() gets, with another theme"""
    got = []
    quiet = dict(process=False, statement=["pass"], number=0, target_time=.2, setup=[], repeat=1, verbose=v, unit=None)
    grab = types.SimpleNamespace(autorange=lambda f, t: got.append(f) or (1, 1.0), repeat=lambda *a: [1.0])
    print_ = M.print
    with Patch((M, "Timer", lambda *a: grab), (M, "print", lambda *a, **k: None), (M, "sys", types.SimpleNamespace(path=[], argv=[])), (_colorize, "can_colorize", lambda: False), (_colorize, "get_theme", lambda **k: types.SimpleNamespace(timeit=types.SimpleNamespace(reset="", punctuation="", timing="", best="", per_loop="", warning="", warning_best="", warning_worst=""))),
               (argparse, "ArgumentParser", lambda **k: types.SimpleNamespace(add_argument=lambda *a, **k: None, parse_args=lambda a: types.SimpleNamespace(**quiet)))):
        M.main([])
    f = got[0]
    held = dict(zip(f.__code__.co_freevars, f.__closure__))
    held["theme"].cell_contents, held["reset"].cell_contents = h, r
    M.print = print_
    return f(n, float(x))


def main(*a, **k):
    """main() with _wrap_timer by name"""
    return M.main(*a[:1], **dict(zip(["_wrap_timer"], a[1:])), **k)


add_main("TM.main", main, **opt(args=r_(None, lambda w: known(["-n", "1"]), X), _wrap_timer=r_(None, None, None, X)), weight=12)
add_main("TM.say", say, theme, paint, r_(1, 1, 2, 3, 20), r_(1, 2, 5, 1000, -1), span, weight=2)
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
