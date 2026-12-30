"""Differential test of Lib/multiprocessing/synchronize.py.

    python3 difftest/textlibs_mpsync.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpconnection.py. _multiprocessing.SemLock, sem_unlink, context, process, threading, util, resource_tracker, struct, heap, time, sys, type and id are objects that write down what is asked of
them, so no semaphore is made, no process or thread is started and nothing waits.
"""

import builtins
import multiprocessing.synchronize as M
import sys
import types

import common
import textlibs_mpconnection as N
from textlibs_mpconnection import C, F, Lock, Mod, NS, Named, Num, Patch, T, Text, U, Word, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
U.ERR += [AssertionError, FileExistsError, UnboundLocalError]
before = U.val


def val(x):
    if type(x) is float and x != x:
        x = float("nan")        # which sign a nan of an operator has depends on the machine
    return {"m": "_after_fork"} if type(x) is types.FunctionType and x.__name__ == "_after_fork" else before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = N.val = val
SEM, COND, EVENT, BARRIER = M.SemLock, M.Condition, M.Event, M.Barrier
CODE = [c for c in SEM.__init__.__code__.co_consts if isinstance(c, types.CodeType)]
assert len(CODE) == 1


class Cond(Lock):
    """What `with` is asked of"""

    def __enter__(self):
        return self.w.call("with", (self,), {}, r_(True, True, None, X))

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, r_(None, None, None, False, boolish, True))


class Me(X):
    """self; `self.__class__` in a body is a call too."""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


Cond.__name__ = Cond.__qualname__ = Me.__name__ = Me.__qualname__ = "AnObject"
BAD = [OSError, ValueError, KeyboardInterrupt]
flag = r_(True, True, True, False, False, False, boolish)
up = r_(*[True] * 12, False, boolish)
off = r_(*[False] * 12, True, boolish)
count = r_(0, 1, 1, 1, 2, 3, True, 0, 1, 1, 2, Num, None, "a", lambda w: flt(w, 2.0))
name = r_("MainProcess", "Process-1", "é", "", Text("P"), Num, None, 5, (1, 2))
thread = r_("MainThread", "MainThread", "MainThread", "Thread-1", "Thread-1", "", "é", Text("MainThread"), Num, None, 5)
handle = r_(T.Pair(1, 2), 5, 140245, 5, 140245, 0, None, "a", (1,), (), (1, 2), ("%s", ), X, True, b"h", lambda w: flt(w, 1.5))
value = r_(0, 1, 2, 3, 1, 2, X, None, (1, 2), Num)
sem = lambda w: X(w, {"acquire": meth(flag, BAD), "release": meth(None, BAD), "_is_zero": meth(flag, BAD), "_is_mine": meth(flag, BAD), "_count": meth(count, BAD), "_get_value": meth(value, [NotImplementedError, OSError]), "_after_fork": meth(None, BAD),
                      "__enter__": meth(boolish, BAD), "__exit__": meth(boolish, BAD), "handle": handle, "kind": r_(0, 1), "maxvalue": r_(1, 5, 2147483647, some), "name": r_(None, None, "/mp-ab", "/mp-ab", "/mp-ab", Text("x"), "")}) if w.rng.random() < .98 else None
owned = lambda w: X(w, {"_is_mine": meth(up, BAD), "_count": meth(count, BAD)}) if w.rng.random() < .99 else None
lock = lambda w: X(w, {"acquire": meth(True, BAD), "release": meth(None, BAD), "__enter__": meth(boolish, BAD), "__exit__": meth(boolish, BAD), "_semlock": owned}) if w.rng.random() < .99 else None
counter = lambda grab: lambda w: X(w, {"acquire": meth(grab, BAD), "release": meth(None, BAD), "get_value": meth(r_(0, 1, 2, 5, 3, 0, Num, None, True), [NotImplementedError, OSError, KeyboardInterrupt])}) if w.rng.random() < .99 else None
clock_start = r_(0.0, 100.25, 5.5, 1e9)
EVENTS = {"_cond": lambda w: Cond(w, {"wait": meth(flag, BAD), "notify_all": meth(None, BAD)}) if w.rng.random() < .98 else w.rng.choice([None, 5]), "_flag": counter(flag)}
shown = lambda w: X(w, {"__name__": r_("Lock", "Semaphore", "é", "Cond", "Lock", Text("L"), some)})
cells = r_(*[lambda w: C.Dict(w, {}, r_(0, 1, 3, -1))] * 12, None, 5, (3, 4), "ab", (), b"\1\2")
ME = {"_semlock": sem, "_is_fork_ctx": r_(False, False, True, False, X, None), "_make_name": meth(r_("/mp-ab-1", "/mp-ab-2", X), [FileExistsError, KeyError]), "_make_methods": meth(None, BAD), "get_value": meth(value, [NotImplementedError, OSError, KeyboardInterrupt]), "__class__": shown,
      "_lock": lock, "_sleeping_count": counter(up), "_woken_count": counter(flag), "_wait_semaphore": counter(off), "notify": meth(some, BAD), "wait": meth(flag, BAD), "is_set": meth(flag, BAD), "__setstate__": meth(None, BAD), "_array": cells,
      "_wrapper": lambda w: X(w, {"create_memoryview": meth(lambda w: X(w, {"cast": meth(X, [TypeError])}), BAD)}), **EVENTS}
me = lambda w, gives={}: Me(w, ME)
ctx = lambda w: X(w, {"get_start_method": meth(r_("fork", "spawn", "forkserver", "spawn", "fork", None, Word, Text("fork")), [ValueError]), "Condition": meth(X, BAD), **{n: meth(X, BAD) for n in ("RLock", "Lock", "Semaphore")}}) if w.rng.random() < .98 else None


def clock(w):
    """The time goes on."""
    if w.rng.random() < .04:
        return N.number(w)
    w.time = getattr(w, "time", None) or clock_start(w)
    w.time += w.rng.choice([0.0, 0.25, 1.0, 3.0, 20.0, 1e-9])
    return flt(w, w.time)


def importing(w):
    real = builtins.__import__
    found = {"resource_tracker": lambda w: meth(None, BAD)(w), "heap": lambda w: meth(X, BAD)(w), "struct": lambda w: X(w, {"calcsize": meth(r_(4, 4, 4, 8, 2), [ValueError])})}

    def f(n, g=None, l=None, names=(), level=0):
        if n not in found or not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        if n == "struct":
            return w.call("import", (n,), {}, found[n], [ImportError])
        assert level == 1 and len(names) == 1
        return NS(**{names[0]: w.call("import", (n, tuple(names)), {}, found[n], [ImportError])})
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    taken = w.op == "semInit" and w.rng.random() < .3
    made = fn("_multiprocessing.SemLock", sem, [FileExistsError] * 6 + [OSError])
    if taken:       # names are taken, up to all of the 100
        free = w.rng.choice([1, 2, 5, 98, 99, 100, 101])

        def made(*a):
            nonlocal free
            free -= 1
            w.bad, old = 1 if free else 0, w.bad
            try:
                return w.call("_multiprocessing.SemLock", a, {}, sem, [FileExistsError])
            finally:
                w.bad = old
    made._rebuild = fn("_multiprocessing.SemLock._rebuild", sem)
    return Patch(*[(M, n, v) for n, v in {
        "_multiprocessing": NS(SemLock=made), "sem_unlink": fn("sem_unlink", None), "SemLock": NS(__init__=fn("SemLock.__init__", None), _cleanup=Named(w, "SemLock._cleanup"), _rand=Named(w, "SemLock._rand")),
        "context": NS(_default_context=NS(get_context=fn("context._default_context.get_context", ctx)), assert_spawning=fn("context.assert_spawning", None, [RuntimeError]), get_spawning_popen=fn("context.get_spawning_popen", r_(None, *[lambda w: X(w, {"duplicate_for_child": meth(handle, BAD)})] * 9))),
        "process": NS(current_process=fn("process.current_process", lambda w: X(w, {"name": name, "_config": lambda w: C.Dict(w, {}, r_("/mp", some)) if w.rng.random() < .95 else None}))), "threading": NS(current_thread=fn("threading.current_thread", lambda w: X(w, {"name": thread}))),
        "util": NS(debug=fn("util.debug", None), register_after_fork=fn("util.register_after_fork", None), Finalize=fn("util.Finalize", X)), "time": NS(monotonic=fn("time.monotonic", clock)), "next": fn("next", r_("abc_12", some)),
        "sys": Mod(w, "sys", {"platform": r_("linux", "linux", "linux", "darwin", "win32", "win32", Text("win32"), Word), "maxsize": r_(sys.maxsize)}), "type": fn("type", lambda w: X(w, {"__qualname__": r_("Event", "A.<locals>.E", "é", some)})), "id": fn("id", r_(0x7f00ab12cd, 255, 16, 0, 2 ** 64 - 1))}.items()], (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op with a value of the global SEM_VALUE_MAX"""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        top = w.rng.choice([2147483647, 2147483647, 32767, 5])
        args, holder, names, run, *_ = made(w)
        old = M.SEM_VALUE_MAX

        def start():
            M.SEM_VALUE_MAX = top
            return run()
        w.after = [*w.after, lambda: setattr(M, "SEM_VALUE_MAX", old)]
        return args, holder, names, start, [["synchronize.SEM_VALUE_MAX", U.val(top)]], [("synchronize.", M, "SEM_VALUE_MAX")]
    F.OPS[name] = run_op


maybe_ctx = r_(None, *[ctx] * 4)
number = r_(1, 1, 0, 5, True, None, X, -1)
fun("semInit", lambda o, k, v, m, c: SEM.__init__(o, k, v, m, ctx=c), r_(0, 1), number, number, maybe_ctx, weight=10, bad=(0, 0, 0, .02, .05))
fun("afterFork", types.FunctionType(CODE[0], M.__dict__))
fun("semClean", SEM._cleanup, r_("/mp-ab", some), self_=None)
fun("semMethods", SEM._make_methods)
fun("semLocked", SEM.locked)
fun("semEnter", SEM.__enter__)
fun("semExit", SEM.__exit__, some, some, some)
fun("getValue", M.Semaphore.get_value)
fun("semState", SEM.__getstate__, weight=5)
state = lambda w: (handle(w), 1, number(w), w.rng.choice([None, "/mp-ab"]))
fun("semBack", SEM.__setstate__, r_(*[state] * 9, lambda w: known([*state(w)]), (), (1,), None, 5, "ab", "", b"ab", lambda w: C.Each(w, some), lambda w: C.Each(w, some)), weight=5)
fun("makeName", SEM._make_name, self_=None, weight=2)
opt = {"left": ("value",), "some": {"value": number}}
fun("countInit", lambda o, c, *a, **k: M.Semaphore.__init__(o, *a, ctx=c, **k), maybe_ctx, weight=2, **opt)
fun("boundInit", lambda o, c, *a, **k: M.BoundedSemaphore.__init__(o, *a, ctx=c, **k), maybe_ctx, weight=2, **opt)
fun("lockInit", lambda o, c: M.Lock.__init__(o, ctx=c), maybe_ctx)
fun("rlockInit", lambda o, c: M.RLock.__init__(o, ctx=c), maybe_ctx)
fun("countRepr", M.Semaphore.__repr__, weight=3, bad=(0, 0, 0, .1, .3))
fun("boundRepr", M.BoundedSemaphore.__repr__, weight=3, bad=(0, 0, 0, .1, .3))
fun("lockRepr", M.Lock.__repr__, weight=8)
fun("rlockRepr", M.RLock.__repr__, weight=8)
fun("condInit", lambda o, c, *a, **k: COND.__init__(o, *a, ctx=c, **k), ctx, left=("lock",), some={"lock": r_(None, X, X, lambda w: known({}), lambda w: known({"a": 1}), lambda w: known([1]), 0, "a", False, True)}, weight=4)
fun("condState", COND.__getstate__)
four = r_(*[lambda w: tuple(some(w) for _ in range(4))] * 9, lambda w: known([X(w) for _ in range(4)]), (), (1, 2, 3), (1, 2, 3, 4, 5), None, 5, "abcd", "ab", b"abcd", lambda w: C.Each(w, some), lambda w: flt(w, 1.0))
fun("condBack", COND.__setstate__, four, weight=2)
fun("condEnter", COND.__enter__)
fun("condExit", COND.__exit__, some, some, some)
fun("condMethods", COND._make_methods)
fun("condRepr", COND.__repr__, weight=4)
limit = {"left": ("timeout",), "some": {"timeout": N.number}}
fun("condWait", COND.wait, weight=10, **limit)
fun("condNotify", COND.notify, left=("n",), some={"n": r_(1, 1, 2, 3, 5, sys.maxsize, 0, -1, True, None, "a", Num, lambda w: flt(w, 1.5), lambda w: flt(w, float("nan")), lambda w: flt(w, float("inf")))}, weight=14, bad=(0, 0, 0, .02, .05))
fun("notifyAll", COND.notify_all)
fun("waitFor", COND.wait_for, meth(r_(False, False, False, True, None, 0, "", X, boolish), [ValueError]), weight=14, bad=(0, 0, 0, .02, .05), **limit)
fun("eventInit", lambda o, c: EVENT.__init__(o, ctx=c), ctx, weight=2)
fun("isSet", EVENT.is_set, weight=2)
fun("eventSet", EVENT.set, weight=2)
fun("eventClear", EVENT.clear, weight=2)
fun("eventWait", EVENT.wait, weight=5, **limit)
fun("eventRepr", EVENT.__repr__, weight=2)
fun("barrierInit", lambda o, p, c, *a, **k: BARRIER.__init__(o, p, *a, ctx=c, **k), number, ctx, left=("action", "timeout"), some={"action": r_(None, X), "timeout": N.number}, weight=4)
five = r_(*[lambda w: tuple(some(w) for _ in range(5))] * 9, lambda w: known([X(w) for _ in range(5)]), (), (1, 2, 3, 4), (1, 2, 3, 4, 5, 6), None, 5, "abcde", "ab", b"abcde", lambda w: C.Each(w, some))
fun("barrierBack", BARRIER.__setstate__, five, weight=2)
fun("barrierState", BARRIER.__getstate__)
for n, p in (("state", BARRIER._state), ("count", BARRIER._count)):
    fun(n + "Get", p.fget)
    fun(n + "Set", p.fset, r_(0, 1, -1, some))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
