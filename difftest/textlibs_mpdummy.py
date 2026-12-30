"""Differential test of Lib/multiprocessing/dummy/__init__.py and Lib/multiprocessing/dummy/connection.py.

    python3 difftest/textlibs_mpdummy.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpsync.py. threading.Thread, Queue, Connection, weakref, array, sys, type() and ThreadPool are objects that write down what is asked of them, so no thread is started and nothing waits.
"""

import builtins
import multiprocessing.dummy as M
import multiprocessing.dummy.connection as Q
import sys

import common
import textlibs_mpsync as S
from textlibs_mpsync import BAD, C, F, Mod, NS, Num, Patch, T, Text, U, X, boolish, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
DUMMY, SPACE, VALUE, LISTENER, CONN = M.DummyProcess, M.Namespace, M.Value, Q.Listener, Q.Connection


class Me(X):
    """self; `self.__class__` and `self.__dict__` in a body are calls too."""

    def __getattribute__(self, n):
        if n in ("__class__", "__dict__") and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


Me.__name__ = Me.__qualname__ = "AnObject"
child = lambda w: X(w, {"is_alive": meth(boolish, BAD)}) if w.rng.random() < .97 else w.rng.choice([None, 5])


def kids(w):
    """A dict of children"""
    g = C.Each(w, child)
    g.__dict__["gives"] = {**g.__dict__.get("gives", {}), "pop": meth(some, BAD)}
    return g


def parent(w):
    """The one thread of the case that is the parent and, most often, the current one"""
    make = lambda: X(w, {"_children": lambda w: C.Dict(w, {}, some) if w.op != "duKids" else kids(w) if w.rng.random() < .97 else w.rng.choice([None, 5])})
    if getattr(w, "par", None) is None:
        w.par = make()
    return w.par if w.rng.random() < .9 else make() if w.rng.random() < .8 else None


word = r_("a", "b", "x", "_b", "_", "é", "", "a", "ab", "B", "zz", Text("P"), Text("_q"))
key = lambda w: word(w) if w.rng.random() < .96 else w.rng.choice([X(w), None, 5, (1, 2), b"a"])
pair = lambda w: (key(w), some(w)) if w.rng.random() < .97 else w.rng.choice([None, 5, (1,), (1, 2, 3), "ab", C.Each(w, some), known([1, 2])])
items = lambda w: [lambda: C.Each(w, pair), lambda: known([pair(w) for _ in range(w.rng.randrange(5))]), lambda: None][w.rng.choice([0, 0, 1, 1, 1, 1, 1, 1, 1] + [2] * (w.rng.random() < .1))]()
space = lambda w: X(w, {"update": meth(None, BAD), "items": meth(items, BAD)}) if w.rng.random() < .98 else None
title = lambda w: X(w, {"__name__": r_("Value", "Namespace", "é", Text("N"), some)})
size = r_(0, 0, 0, 0, 1, 2, 5, True, X, Num, None, "a", lambda w: S.flt(w, 0.0))
waits = lambda w: S.Cond(w, {"wait": meth(boolish, BAD)}) if w.rng.random() < .97 else w.rng.choice([None, 5])
two = lambda w: (X(w), X(w)) if w.rng.random() < .8 else w.rng.choice([None, 5, (), "ab", (1, 2, 3), C.Each(w, some), known([1, 2])])
queue = lambda w: X(w, {"get": meth(two, BAD) if w.op == "duAccept" else X, "put": X, "qsize": meth(size, BAD), "not_empty": waits}) if w.rng.random() < .97 else w.rng.choice([None, 5])
ME = {"_parent": parent, "_start_called": boolish, "is_alive": meth(boolish, BAD), "__dict__": space, "__class__": title, "_typecode": r_("i", "d", "i", some), "_value": some, "_backlog_queue": queue, "_in": queue, "_out": queue, "close": meth(some, BAD)}
me = lambda w, gives={}: Me(w, ME)


def importing(w):
    real = builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        return NS(**{names[0]: w.call("import", ("." * level + n, tuple(names)), {}, meth(X, BAD), [ImportError])})
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    return Patch(*[(M, n, v) for n, v in {
        "threading": NS(Thread=NS(__init__=fn("threading.Thread.__init__", some, [AssertionError, TypeError]), start=fn("threading.Thread.start", some, [RuntimeError]))), "weakref": NS(WeakKeyDictionary=fn("weakref.WeakKeyDictionary", X)), "current_process": fn("current_process", parent),
        "array": NS(array=fn("array.array", X, [TypeError, ValueError])), "sys": Mod(w, "sys", {"modules": lambda w: C.Dict(w, {}, X)}), "type": fn("type", title)}.items()],
        *[(Q, n, fn(n, X, [TypeError])) for n in ("Queue", "Connection")], (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS[name]

    def named(w):
        w.op = name
        return made(w)
    F.OPS[name] = named


opt = lambda **k: {"left": tuple(k), "some": k}
mean = dict(bad=(0, 0, 0, .01, .03))
fun("duInit", DUMMY.__init__, weight=4, **opt(group=r_(None, None, X), target=r_(None, X), name=r_(None, "T", some), args=r_((), (1,), (1, 2), some), kwargs=r_(None, lambda w: known({"a": 1}), some)))
fun("duStart", DUMMY.start, weight=8, **mean)
fun("duExit", DUMMY.exitcode.fget, weight=2)
fun("duKids", M.active_children, self_=None, weight=5, **mean)
fun("duFreeze", M.freeze_support, self_=None)
fun("duShutdown", M.shutdown, self_=None)
fun("duSpace", lambda o, k: SPACE.__init__(o, **k), C.kw, weight=2)
fun("duSpaceRepr", SPACE.__repr__, weight=12, **mean)
fun("duArray", M.Array, r_("i", "d", some), some, self_=None, **opt(lock=some))
fun("duValue", VALUE.__init__, r_("i", "d", some), some, **opt(lock=some))
fun("duValueGet", VALUE.value.fget)
fun("duValueSet", VALUE.value.fset, some)
fun("duValueRepr", VALUE.__repr__, weight=5, **mean)
fun("duManager", M.Manager, self_=None)
fun("duPool", M.Pool, self_=None, weight=2, **opt(processes=r_(None, 1, 4, some), initializer=r_(None, X), initargs=r_((), (1, 2), some)))
fun("duListener", LISTENER.__init__, weight=3, **opt(address=some, family=some, backlog=r_(1, 5, 0, some)))
fun("duAccept", LISTENER.accept, weight=3)
fun("duListClose", LISTENER.close)
fun("duAddress", LISTENER.address.fget)
fun("duListEnter", LISTENER.__enter__)
fun("duConnEnter", CONN.__enter__)
fun("duListLeave", LISTENER.__exit__, some, some, some)
fun("duConnLeave", CONN.__exit__, some, some, some)
fun("duClient", Q.Client, queue, self_=None, weight=2)
fun("duPipe", Q.Pipe, self_=None, **opt(duplex=some))
fun("duConn", CONN.__init__, queue, queue, weight=2)
fun("duPoll", CONN.poll, weight=12, bad=(0, 0, 0, .01, .03), **opt(timeout=lambda w: S.N.number(w) if w.rng.random() < .9 else w.rng.choice([None, "a", (), known([1])])))
fun("duConnClose", CONN.close)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
