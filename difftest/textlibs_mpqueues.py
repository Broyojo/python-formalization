"""Differential test of Lib/multiprocessing/queues.py.

    python3 difftest/textlibs_mpqueues.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mputil.py. The pipe, the locks, the semaphores, the thread, the pickler, the clock and Finalize are objects that write down what is asked of them, so no process or thread is made and no pipe is opened.
"""

import builtins
import multiprocessing.queues as M
import sys
import types

import common
import textlibs_mputil as T
from textlibs_mputil import F, Lock, Mod, NS, Named, Patch, Q, Text, U, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
QUEUE, JOINABLE, SIMPLE = M.Queue, M.JoinableQueue, M.SimpleQueue


class Num(X):
    """An object that is reckoned with and compared"""
    __add__ = lambda self, o: self.w.call("+", (self, o))
    __radd__ = lambda self, o: self.w.call("+", (o, self))
    __sub__ = lambda self, o: self.w.call("-", (self, o))
    __rsub__ = lambda self, o: self.w.call("-", (o, self))
    __le__ = lambda self, o: self.w.call("<=", (self, o), {}, boolish, [TypeError])


class Shut(Num):
    """The same, with a truth that is asked and can change"""


class Told(X):
    """A function that is called while an exception may be handled: what sys.exception() is then is written down with the call."""

    def __init__(self, w, ret=None, exc=None):
        super().__init__(w, {}, ret)
        self.__dict__["exc"] = exc

    def __call__(self, /, *a, **k):
        return self.w.call("()", (self, *a), {**k, "sys.exception()": sys.exception()}, self.ret, self.__dict__["exc"])


def told(w, name, give=None, exc=None):
    """The same for a function that is known by its name"""
    return lambda *a: w.call(name, a, {"sys.exception()": sys.exception()}, give, exc)


Told.__name__ = Told.__qualname__ = "AnObject"
Num.__name__ = Num.__qualname__ = Shut.__name__ = Shut.__qualname__ = "AnObject"
real = lambda w, *l: flt(w, w.rng.choice(l or (0.0, 1.5, -0.5, 1e308, float("inf"), 5.0)))
size = r_(0, 0, 1, 5, 10, -1, True, False, T.Level.HIGH, 10 ** 30, real, "a", "", None, (1,), Num, lambda w: known([]), b"")
pipe = r_(*[lambda w: tuple(X(w) for _ in range(2))] * 12, None, (1,), (1, 2, 3), lambda w: known([X(w), X(w)]), "ab", 5, X)
lock = lambda w: Lock(w, {"acquire": meth(r_(*[True] * 6, False, some)), "release": meth(None, [ValueError, RuntimeError, OSError]), "notify": meth(None, [RuntimeError]), "notify_all": meth(None, [RuntimeError]), "wait": meth(boolish, [RuntimeError]), "_at_fork_reinit": meth(),
                          "get_value": meth(r_(0, 3, 5, True, None, Num), [NotImplementedError, OSError]), "_semlock": lambda w: X(w, {"_is_zero": meth(boolish)})})
end = lambda w: X(w, {"close": meth(None, [OSError]), "send_bytes": meth(None, [OSError, BrokenPipeError, ValueError]), "recv_bytes": meth(r_(b"ab", b"", some), [EOFError, OSError]), "poll": meth(boolish, [OSError])})
STATE = {"_closed": r_(*[False] * 9, True, None, 0, 1, X), "_thread": r_(None, None, *[lambda w: X(w, {"start": meth(None, [RuntimeError, MemoryError, KeyboardInterrupt])})] * 3), "_reader": end, "_writer": end, "_wlock": r_(lock, lock, lock, None),
         "_close": r_(None, *[lambda w: X(w, {}, None)] * 2, 0), "_jointhread": r_(None, *[lambda w: X(w, {"cancel": meth(None, [AttributeError, RuntimeError])}, None)] * 3, 0), "_joincancelled": r_(False, False, True, X), "_maxsize": r_(1, 5, 2 ** 31 - 1, True, real, None, Num, "a"),
         "_buffer": lambda w: X(w, {"append": meth(), "clear": meth()}), "_poll": meth(boolish, [OSError, EOFError]), "_recv_bytes": meth(r_(b"ab", some), [EOFError, OSError]), "_start_thread": meth(None, [RuntimeError]), "_reset": meth(), "get": meth(some, [M.Empty]), "put": meth(None, [M.Full, ValueError]),
         "close": meth(), "join_thread": meth(None, [AssertionError]), **{n: lock for n in ("_notempty", "_rlock", "_sem", "_cond", "_unfinished_tasks")}}
me = lambda w, gives={}: X(w, STATE)
ctx = r_(*[lambda w: X(w, {n: meth(some, [OSError, ValueError, ImportError]) for n in ("Lock", "BoundedSemaphore", "Semaphore", "Condition")})] * 14, None)


def importing(w):
    real_, found = builtins.__import__, {"synchronize": lambda: NS(SEM_VALUE_MAX=w.last), "traceback": lambda: NS(print_exc=told(w, "traceback.print_exc"))}

    def f(n, g=None, l=None, names=(), level=0):
        if n not in found or not g or g.get("__name__") != M.__name__:
            return real_(n, g, l, names, level)
        w.last = w.call("import", (n, tuple(names)) if names else (n,), {"sys.exception()": sys.exception()} if n == "traceback" else {}, r_(2 ** 31 - 1, 32767, 5) if names else None, [ImportError])
        return found[n]()
    return f


def out(w):
    T.NOW[0] = T.S1.NOW[0] = w
    fine = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))
    return Patch((M, "sys", Mod(w, "sys", {"platform": r_("linux", "linux", "darwin", "win32", "win32", Text("win32"), Text("linux"), None, X)})), (M, "os", NS(getpid=w.fn("os.getpid", r_(5, 6)))), (M, "connection", NS(Pipe=fine("connection.Pipe", pipe))),
                 (M, "context", NS(assert_spawning=fine("context.assert_spawning", None, [RuntimeError]))), (M, "_ForkingPickler", NS(loads=fine("_ForkingPickler.loads", some, [EOFError, ValueError]), dumps=fine("_ForkingPickler.dumps", r_(b"ab", some), [TypeError, AttributeError]))),
                 (M, "threading", NS(Lock=w.fn("threading.Lock"), Condition=w.fn("threading.Condition"), Thread=w.fn("threading.Thread"))), (M, "collections", NS(deque=w.fn("collections.deque"))), (M, "weakref", NS(ref=fine("weakref.ref", some, [TypeError]))),
                 (M, "time", NS(monotonic=w.fn("time.monotonic", r_(*[lambda w: real(w, 10.0, 10.25, 11.5, 12.0, 1e6)] * 9, 10, Num)))), (M, "debug", w.fn("debug")), (M, "register_after_fork", w.fn("register_after_fork")), (M, "Finalize", fine("Finalize", some, [TypeError])), (M, "_sentinel", Named(w, "_sentinel")),
                 (M, "getattr", lambda o, n, d: w.call("getattr", (o, n, d), {}, r_(32, 32, 0, None, 5, True, X))), (M, "errno", NS(EPIPE=32)), (M, "is_exiting", told(w, "is_exiting", r_(False, False, False, True, None, X))), (M, "info", told(w, "info")),
                 (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    F.op(name, f, *fixed, **{"self_": me, "outside": out, "bad": bad, "weight": weight, **k})


block = r_(True, True, True, False, False, None, 1, 0, X)
timeout = r_(None, None, 0, 1, 5, True, real, real, real, 10 ** 400, -1, Num, "a", (1,), b"a")
times = {"left": ("block", "timeout"), "some": {"block": block, "timeout": timeout}}


def state(n, m):
    """n values, or another number of them, or another kind"""
    return r_(*[lambda w: tuple(some(w) for _ in range(n))] * 9, lambda w: known([some(w) for _ in range(n)]), lambda w: tuple(some(w) for _ in range(w.rng.randrange(14))), lambda w: known([some(w) for _ in range(w.rng.randrange(14))]), None, 5, True, real, *m)


others = ("abcdefgh", "ab", "abcd", "", b"abcd", b"12345678", lambda w: T.View(w, lambda w: tuple(some(w) for _ in range(w.rng.choice([4, 8])))), lambda w: known({"a": 1}))
with_ctx = lambda c: lambda o, c_, *a, **k: c.__init__(o, *a, ctx=c_, **k)
fun("queueInit", with_ctx(QUEUE), ctx, left=("maxsize",), some={"maxsize": size}, weight=8)
fun("queueGetstate", QUEUE.__getstate__)
fun("queueSetstate", QUEUE.__setstate__, state(8, others), weight=3)
fun("queueAfterFork", QUEUE._after_fork, weight=.5)
fun("queueReset", QUEUE._reset, left=("after_fork",), some={"after_fork": r_(True, False, None, 1, X)}, weight=3)
fun("queuePut", QUEUE.put, some, weight=6, **times)
fun("queueGet", QUEUE.get, weight=14, **times)
fun("queueQsize", QUEUE.qsize, weight=3)
fun("queueEmpty", QUEUE.empty, weight=.5)
fun("queueFull", QUEUE.full, weight=.5)
fun("queueGetNowait", QUEUE.get_nowait, weight=.5)
fun("queuePutNowait", QUEUE.put_nowait, some, weight=.5)
fun("queueClose", QUEUE.close, weight=2)
fun("queueJoinThread", QUEUE.join_thread, weight=2)
fun("queueCancel", QUEUE.cancel_join_thread, weight=2)
fun("queueTerminate", QUEUE._terminate_broken, weight=2)
fun("queueStart", QUEUE._start_thread, weight=9)
fun("queueFinJoin", QUEUE._finalize_join, r_(*[lambda w: X(w, {}, r_(None, *[lambda w: X(w, {"join": meth(None, [RuntimeError])})] * 3))] * 9, None), self_=None, weight=2)
fun("queueFinClose", QUEUE._finalize_close, lambda w: X(w, {"append": meth()}), lock, self_=None)


def handling(h, e, obj):
    """The call is made while h is being handled, or while nothing is."""
    if h is None:
        return QUEUE._on_queue_feeder_error(e, obj)
    try:
        raise h
    except BaseException:
        return QUEUE._on_queue_feeder_error(e, obj)


fun("queueFeederError", handling, lambda w: U.P.make(w.rng.choice([ValueError, TypeError, OSError, KeyError, RuntimeError]), w.rng.choice(["", "x", "é"])) if w.rng.random() < .8 else None, some, some, self_=None, weight=.5)
bad_send = [IndexError, OSError, BrokenPipeError, ValueError, KeyboardInterrupt]
fun("queueFeed", QUEUE._feed, lambda w: X(w, {"popleft": lambda w: X(w, {}, lambda w: w.rng.choice([M._sentinel, M._sentinel, *[some(w) for _ in range(5)]]), [IndexError])}), lambda w: X(w, {n: lambda w: X(w, {}, None, [RuntimeError, IndexError]) for n in ("acquire", "release", "wait")}),
    lambda w: X(w, {}, None, bad_send), lambda w: None if w.rng.random() < .04 else X(w, {n: r_(*[lambda w: X(w, {}, None, [ValueError])] * 9, None) for n in ("acquire", "release")}), lambda w: X(w, {}, None, [OSError, IndexError]), lambda w: X(w, {}, None, [OSError]), r_(False, False, True, True, None, X),
    lambda w: Told(w), lambda w: X(w, {"release": lambda w: Told(w, None, [ValueError])}), self_=None, weight=16, bad=(0, .03, .1, .2))
fun("joinableInit", with_ctx(JOINABLE), ctx, left=("maxsize",), some={"maxsize": size}, weight=6)
fun("joinableGetstate", JOINABLE.__getstate__)
fun("joinableSetstate", JOINABLE.__setstate__, state(10, ()), weight=3)
fun("joinablePut", JOINABLE.put, some, weight=6, **times)
fun("joinableDone", JOINABLE.task_done, weight=3)
fun("joinableJoin", JOINABLE.join, weight=2)
fun("simpleInit", lambda o, c: SIMPLE.__init__(o, ctx=c), ctx, weight=4)
fun("simpleClose", SIMPLE.close, weight=.5)
fun("queueEmpty2", SIMPLE.empty, weight=.5)
fun("simpleGetstate", SIMPLE.__getstate__)
fun("simpleSetstate", SIMPLE.__setstate__, state(4, others), weight=2)
fun("simpleGet", SIMPLE.get, weight=2)
fun("simplePut", SIMPLE.put, some, weight=2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ("queueEmpty",)

if __name__ == "__main__":
    common.main(T.gen_case, U.run_python)
