"""Differential test of Lib/concurrent/interpreters/_queues.py.

    python3 difftest/textlibs_interqueues.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_interps.py. self, the class, `_interpqueues`, the table of the known queues, time, type() and super() are stand-ins that write down what is asked of them and give or raise something made at random; so are isinstance(), int() and hash() for an object, Queue() where another function calls it, and the class ItemInterpreterDestroyed. UNBOUND, UNBOUND_ERROR, UNBOUND_REMOVE and _crossinterp.py are the real ones. No queue is made and nothing waits.
"""

import sys

import concurrent.interpreters._queues as M

import common
import textlibs_interps as J
from textlibs_interps import C, F, L, NS, P, Patch, Q, T, U, V, X, Y, boolish, flt, keyed, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"_queues.put": .45, "_queues.get": .45, "_known_queues.__getitem__": .5, "._unbound": .45, "._maxsize": .5, "_queues.release": .3, "_known_queues.__delitem__": .3, "_queues.bind": .2}
J.M = M        # the file whose reading of __name__ is asked
BAD = [M.QueueNotFoundError, M.QueueError, ValueError, KeyboardInterrupt]
K = M.Queue
U.ERR.extend([M.QueueError, M.QueueNotFoundError, M.QueueFull, M.QueueEmpty])
CONSTANTS = {"_queues.UNBOUND": M.UNBOUND, "UNBOUND": M._crossinterp.UNBOUND, "UNBOUND_ERROR": M.UNBOUND_ERROR, "UNBOUND_REMOVE": M.UNBOUND_REMOVE}
assert M.UNBOUND_ERROR is M._crossinterp.UNBOUND_ERROR and M.UNBOUND_REMOVE is M._crossinterp.UNBOUND_REMOVE
for c in {type(v) for v in CONSTANTS.values()}:
    T.VALUES[c] = lambda x: {"m": L.N_NAMES[id(x)][0]}
flag = most(r_(1, 2, 3, 3, 3), r_(-1, 0, 4, None, True, "a", X, lambda w: known([]), lambda w: flt(w, 3.0)))


class Moment(X):
    """An object of the clock. What + gives has the class of the other objects: with one of a subclass on the right, >= would ask that one first"""
    def __add__(self, other):
        x = super().__add__(other)
        if isinstance(x, X):
            object.__setattr__(x, "__class__", X)
        return x


def timed(x):
    if isinstance(x, X):
        object.__setattr__(x, "__class__", Moment)
    return x


Moment.__name__ = Moment.__qualname__ = X.__name__
moment = most(r_(lambda w: flt(w, 1.0), lambda w: flt(w, 1.5), lambda w: flt(w, 9.0), lambda w: flt(w, 6.0), 2, 7), r_(X, lambda w: flt(w, float("nan"))))
taken = lambda who: most(r_(*[lambda w: (w.some(), None)] * 4, *[lambda w: (None, flag(w))] * 2), r_(None, (), (1,), (1, 2, 3), 5, "ab", lambda w: (X(w), 3), lambda w: (1, 2), lambda w: ("é'", 1)))


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    for n, v in CONSTANTS.items():
        L.N_NAMES[id(v)] = n, v
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    low = lambda exc, **k: {n: fn("_queues." + n, g, exc) for n, g in k.items()}
    three = lambda w: (w.rng.randrange(4), flag(w), -1)
    new = {**J.shared(w, fn), "_known_queues": J.Table(w, "_known_queues", X, fn), "time": NS(monotonic=fn("time.monotonic", lambda w: timed(moment(w)), []), sleep=fn("time.sleep", None, [KeyboardInterrupt, TypeError, ValueError])),
           "_queues": NS(**low(BAD, create=r_(0, 3, X), list_all=most(lambda w: known([three(w) if w.rng.random() < .97 else w.rng.choice([None, (1, 2), 5, X(w)]) for _ in range(w.rng.randrange(4))]), r_(None, (), ((1, 3, 0),), 5, X)), bind=None, release=None,
                               get_queue_defaults=most(lambda w: (flag(w), 0), r_(None, (1,), 5, "ab", (3, 2, 1))), get_maxsize=r_(0, 5, X), is_full=boolish, get_count=r_(0, 0, 1, 7, X)),
                         **low([M.QueueFull] * 12 + BAD, put=None), **low([M.QueueEmpty] * 12 + BAD, get=taken(w)))}
    gone = new["ItemInterpreterDestroyed"] = lambda *a: w.call("()", (gone, *a), {}, r_(*[Q.an_error] * 6, X), [TypeError])
    L.N_NAMES[id(gone)] = "ItemInterpreterDestroyed", gone
    if w.op in ("CQ.create", "CQ.list"):
        new["Queue"] = fn("Queue", queue, BAD)
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        C.World.aims["._unbound"] = {"CQ.set": .97, "CQ.list": .7}.get(n, .45)      # how often the attribute is missing
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


constant = r_(*[lambda w, n=n, v=v: (L.N_NAMES.__setitem__(id(v), (n, v)), v)[1] for n, v in CONSTANTS.items()])
odd = r_(None, True, 0, 3, "UNBOUND", "é'", b"a", (), (1,), X, lambda w: known([]), lambda w: known({}), lambda w: flt(w, 2.5))
items = most(constant, odd)
held = most(lambda w: (flag(w), items(w)), r_(None, (), (1,), (1, 2, 3), 5, "ab", "a", b"ab", lambda w: known([3, 4]), lambda w: known([])))
number = most(r_(0, 1, 2, 7), r_(True, False, -1, 2 ** 61, 2 ** 70, None, "a", "é'", b"a", (), (1, "b"), X, X, X, lambda w: known([]), lambda w: known({}), lambda w: flt(w, 1.0)))
queue = lambda w: X(w, {"_id": number, "id": number, "_unbound": held, "_maxsize": r_(0, 5, X), "_set_unbound": meth(held, [AssertionError, NotImplementedError]), "qsize": meth(r_(0, 0, 1, 7, X, None, lambda w: flt(w, 0.0)), BAD), "put_nowait": meth(r_(None, None, X), BAD), "get_nowait": meth(some, BAD)})
add("CQ.flag", M._serialize_unbound, items)
add("CQ.back", M._resolve_unbound, flag, weight=2)
add("CQ.create", keyed(M.create, 1, "unbounditems"), **opt(maxsize=r_(0, 5, -1, None, X), unbounditems=items), weight=2)
add("CQ.list", M.list_all, weight=3)
add("CQ.new", K.__new__, X, number, weight=2)
add("CQ.del", K.__del__, queue, weight=2)
for n, f in dict(repr=K.__repr__, hash=K.__hash__, reduce=K.__reduce__, id=K.id.fget, size=K.maxsize.fget, empty=K.empty, full=K.full, count=K.qsize).items():
    add("CQ." + n, f, queue)
add("CQ.set", K._set_unbound, queue, flag, **opt(items=items), weight=2)
add("CQ.unbound", K.unbounditems.fget, queue, weight=2)
block = most(r_(True), r_(False, None, 0, 1, X))
span = most(r_(None, None, 0, 1, 5, 7), r_(-1, True, False, "5", " 7 ", "x", "", b"3", b"x", bytearray(b"4"), lambda w: flt(w, .5), lambda w: flt(w, -.5), lambda w: flt(w, -1.5), lambda w: flt(w, float("nan")), lambda w: flt(w, float("inf")), lambda w: known([]), (), X, X, "9" * 5000, 10 ** 400))
pause = lambda w: w.rng.choice([0, 1, X(w)]) if w.rng.random() < .7 else flt(w, .5)
add("CQ.put", keyed(K.put, 4, "unbounditems", "_delay"), queue, some, **opt(block=block, timeout=span, unbounditems=r_(None, None, items), _delay=pause), weight=6)
add("CQ.now", keyed(K.put_nowait, 2, "unbounditems"), queue, some, **opt(unbounditems=r_(None, items, items)), weight=2)
add("CQ.get", keyed(K.get, 3, "_delay"), queue, **opt(block=block, timeout=span, _delay=pause), weight=6)
add("CQ.take", K.get_nowait, queue, weight=2)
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
