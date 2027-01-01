"""Differential test of Lib/concurrent/futures/process.py.

    python3 difftest/textlibs_cpprocess.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mputil.py. multiprocessing, threading, queue, weakref, os, sys, itertools, partial, zip, format_exception, the classes of the module and super() are objects that write down what is asked of
them, so no process or thread is made, no pipe is opened and nothing is sent. A call that is made while an exception is handled has this exception in the log.
"""

import builtins
import concurrent.futures.process as M
import multiprocessing
import queue
import sys
import types
from concurrent.futures import _base

import common
import textlibs_mputil as T
from textlibs_mputil import F, Lock, Mod, NS, Named, Patch, Q, Text, U, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
WAKE, REMOTE, WITHTB, MANAGER, POOL = M._ThreadWakeup, M._RemoteTraceback, M._ExceptionWithTraceback, M._ExecutorManagerThread, M.ProcessPoolExecutor
GLOBALS = ("_global_shutdown", "_system_limits_checked", "_system_limited")
FEW = "system provides too few semaphores (5 available, 256 necessary)"
STATES = {"_global_shutdown": r_(False, False, False, True), "_system_limits_checked": r_(False, True, True), "_system_limited": r_(None, None, FEW)}
LAST = [None]
before = U.val
SILENT = {"getattr", "setattr", "bool", "with", "with end", "iter", "next", "==", "!=", "<", ">", "<=", ">=", "+", "-", "repr", "str", "format", "len", "in", "[]", "[]=", "del []", "__index__"}


def val(x):
    if type(x) is types.TracebackType:
        e = sys.exception()
        return [{"m": "exc.__traceback__"}, val(e)] if e is not None and e.__traceback__ is x else {"m": "another traceback"}
    if type(x) is types.FunctionType and x.__name__ == "weakref_cb":
        return [{"m": x.__name__}, *map(val, x.__defaults__)]
    return before(float("nan") if type(x) is float and x != x else x)       # the sign of a NaN is left out


U.val = U.P.val = F.B.val = Q.M.val = T.val = val


class World(T.World):
    aimed = 0       # in this share of the cases one of the first calls raises what its stand-in names, so that the except clauses are reached; then another one behind it, in half of these
    aims = {}       # the share of the calls of a function or method with this name that raise what the stand-in names; ".NAME" is the reading of an attribute
    dress = staticmethod(lambda c: c)       # the class of the test for a class that a method names
    aim = None

    def call(self, name, args=(), kw={}, give=None, exc=None):
        e = sys.exception()
        kw = kw if e is None or name in SILENT else {**kw, "sys.exception()": e}
        if not self.aimed:
            return super().call(name, args, kw, give, exc)
        read, what = self.__dict__.setdefault("read_as", {}), name
        if name == "()":
            what = read.get(id(args[0]), ("",))[0]
            exc = exc or (isinstance(args[0], U.Ob) and [self.dress(c) for c in args[0].__dict__.get("named") or ()]) or None
        elif name == "getattr":
            what = "." + str(args[1])
        hit = exc and what in self.aims and self.rng.random() < self.aims[what]
        if exc and name not in SILENT:
            if self.aim is None:
                self.aim = self.rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 7, 9]) if self.rng.random() < self.aimed else -1
            if self.aim == 0:
                hit, self.aim = True, self.rng.choice([-1, 0, 1, 2])
            else:
                self.aim -= self.aim > 0
        was, self.bad = self.bad, 2 if hit else self.bad
        try:
            r = super().call(name, args, kw, give, exc)
        finally:
            self.bad = was
        if name == "getattr":
            read[id(r)] = str(args[1]), r
        return r

    def stop(self, name, args):
        """The call raises StopIteration."""
        self.log.append([name, [val(a) for a in args], []])
        e = StopIteration()
        e.known = True
        self.script.append(["exc", [[k.__name__ for k in type(e).__mro__], ""], []])
        raise e


U.World = World


class Num(X):
    """An object that is reckoned with, compared and taken for an int"""
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, added)
    __iadd__ = lambda self, o: self.w.call("+=", (self, o))
    __radd__ = lambda self, o: self.w.call("+", (o, self))
    __sub__ = lambda self, o: self.w.call("-", (self, o), {}, index)
    __rsub__ = lambda self, o: self.w.call("-", (o, self), {}, index)
    __floordiv__ = lambda self, o: self.w.call("//", (self, o), {}, index, [TypeError])
    __index__ = lambda self: self.w.call("__index__", (self,), {}, lambda w: w.rng.randrange(-2, 5) if w.rng.random() < .8 else w.rng.choice(["a", None, flt(w, 2.0), (), known([1]), Num(w)]), [TypeError])
    __lt__, __gt__, __le__, __ge__ = (lambda n: lambda self, o: self.w.call(n, (self, o), {}, boolish, [TypeError]) for n in ("<", ">", "<=", ">="))


for _n, _k in (("__lt__", "<"), ("__gt__", ">"), ("__le__", "<="), ("__ge__", ">=")):
    setattr(Num, _n, (lambda n: lambda self, o: self.w.call(n, (self, o), {}, boolish, [TypeError]))(_k))


class Dict(X):
    """A dict that is asked"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, self.__dict__["item"], [KeyError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError])
    __delitem__ = lambda self, k: self.w.call("del []", (self, k), {}, None, [KeyError])
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, boolish, [TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(5), [TypeError])

    def __init__(self, w, gives={}, item=some):
        super().__init__(w, gives)
        self.__dict__["item"] = item


class It(X):
    """An iterator: each member is asked for"""
    __iter__ = lambda self: self

    def __next__(self):
        l = self.__dict__["members"]
        if not l:
            self.w.stop("next", (self,))
        return self.w.call("next", (self,), {}, l.pop(0), [StopIteration, RuntimeError])


class Each(X):
    """An iterable whose members are fetched one after the other"""
    __len__ = None

    def __init__(self, w, make):
        super().__init__(w)
        self.__dict__["make"] = make

    def __iter__(self):
        def it(w):
            i = It(w)
            i.__dict__["members"] = [self.__dict__["make"]] * w.rng.randrange(5)
            return i
        return self.w.call("iter", (self,), {}, it, [TypeError])


class Reader(X):
    """The reading end of a pipe; a comparison has the member of the list on its left."""

    def __eq__(self, o):
        return self.w.call("==", (self, o) if isinstance(o, X) else (o, self), {}, r_(False, False, False, boolish), [TypeError])
    __hash__ = object.__hash__


class Word(X):
    """A start method that is no text"""
    __hash__ = object.__hash__
    __eq__, __ne__ = [(lambda n: lambda self, o: self.w.call(n, (self, o), {}, r_(True, False, None, 0, 1, "", X, lambda w: known({}), lambda w: known([X(w)])), [TypeError]))(n) for n in ("==", "!=")]


def added(w):
    """What `+` gives: anything, but an object is one that `//` and `<` can be asked of"""
    x = some(w)
    return Num(w) if isinstance(x, U.P.Obj) else x


for c in (Num, Dict, It, Each, Reader, Word):
    c.__name__ = c.__qualname__ = "AnObject"
Num.__module__ = "builtins"       # %T writes the module of another class
index = r_(0, 1, 2, 3, 4, True, -1, Num, "a", None, lambda w: flt(w, 2.0))
real = lambda w, *l: flt(w, w.rng.choice(l or (0.0, 1.5, -0.5, 61.5, float("inf"), 2.0)))


def many(make, *odd, n=5):
    """Mostly a list, a tuple or an iterable of what make gives"""
    l = lambda w: [make(w) for _ in range(w.rng.randrange(n))]
    return r_(*[lambda w: known(l(w))] * 5, lambda w: tuple(l(w)), *[lambda w: Each(w, make)] * 4, *(odd or (None, 5)))


texts = r_(*[lambda w: known([w.rng.choice(["a\n", "", "é", " x\n"]) for _ in range(w.rng.randrange(4))])] * 9, (), ("ab", "c"), "abc", "", None, 5, b"ab", ("a", None), ("a", 5, "b"), lambda w: known(['a', (1,)]), lambda w: known({"a": 1}), lambda w: T.View(w, r_(("a", "b"), ())))
code = r_(None, None, 0, 0, 1, -9, -11, 255, True, False, X, "a", real)
floats = lambda w: w.rng.choice([0.1, 0.2, 0.7, 1.0, 1e16, -1e16, 1e308, -0.0, 2.5, float("inf"), float("-inf"), float("nan"), 3.3, -1.0])       # floats themselves: sum() treats those of a subclass in another way
worker = lambda w: X(w, {"pid": r_(5, 6, 77, None, X, "p"), "exitcode": code, "sentinel": r_(7, 8, X), "is_alive": meth(r_(True, True, False, True, False, True, True, False, True, False, None, 2, 2 ** 63 - 1, -2 ** 63, 10 ** 400, "", Num, floats, *[floats] * w.rng.choice([0, 0, 9, 90])), [ValueError, AssertionError, StopIteration]), "start": meth(None, [OSError, RuntimeError]),
                         **{n: meth(None, [ProcessLookupError, PermissionError, ValueError, AttributeError]) for n in ("terminate", "kill", "join")}}) if w.rng.random() < .98 else w.rng.choice([None, 5])
future = lambda w: X(w, {"set_exception": meth(None, [_base.InvalidStateError, _base.InvalidStateError, RuntimeError]), "set_result": meth(None, [_base.InvalidStateError]), "cancel": meth(boolish), "set_running_or_notify_cancel": meth(boolish, [RuntimeError])})
item = r_(*[lambda w: X(w, {"future": future, "fn": some, "args": some, "kwargs": some})] * 30, None)
number = r_(0, 1, 2, 3, 1, 2, True, 10 ** 30, None, "k")
pair = r_(*[lambda w: (number(w), item(w))] * 30, (1,), (1, 2, 3), None, 5, "ab", lambda w: known([number(w), item(w)]))
pool = r_(*[lambda w: Dict(w, {"values": meth(many(worker)), "pop": meth(worker, [KeyError]), "copy": meth(lambda w: Dict(w, {"values": meth(many(worker))}))})] * 20, None)
pending = r_(*[lambda w: Dict(w, {"items": meth(many(pair)), "pop": meth(r_(None, item, item, item), [KeyError]), "clear": meth()}, item)] * 30, None)
calls = lambda w: X(w, {n: meth(boolish if n == "full" else None, [queue.Full, queue.Full, OSError, ValueError] if n == "put_nowait" else [ValueError, OSError]) for n in ("full", "put", "put_nowait", "close", "join_thread", "_terminate_broken")})
ids = lambda w: X(w, {n: meth(number, [queue.Empty, queue.Empty, queue.Empty, queue.Empty, RuntimeError]) for n in ("get", "get_nowait", "put")})
wake = lambda w: X(w, {"_closed": r_(*[False] * 9, True, X), "_reader": lambda w: seen(w, reader(w)), **{n: meth(None, [RuntimeError, OSError]) for n in ("wakeup", "clear", "close")}})
reader = lambda w: Reader(w, {"recv": meth(r_(5, None, result, result), [EOFError, OSError, ImportError]), "poll": meth(r_(True, True, False, X), [OSError]), "recv_bytes": meth(some, [OSError, EOFError]), "close": meth(None, [OSError])})
result = lambda w: X(w, {"exit_pid": r_(None, None, None, 5, 6), "work_id": number, "exception": r_(None, None, X, X), "result": some})
lock = r_(*[lambda w: Lock(w, {"locked": meth(r_(*[True] * 9, False, X))})] * 30, None, 5)
executor = r_(None, *[lambda w: X(w, {"_force_shutting_down": r_(*[False] * 6, True, X), "_shutdown_thread": boolish, "_cancel_pending_futures": boolish, "_idle_worker_semaphore": lambda w: X(w, {"release": meth()})})] * 4)
size = r_(1, 2, 3, 4, 5, 61, 62, 0, True, T.Level.HIGH, Num, real, None, "a", (1,))


def seen(w, x):
    w.__dict__.setdefault("readers", []).append(x)
    return x


def ready(w):
    """What wait() gives: mostly a list of some of the readers and sentinels"""
    r, l = w.rng, [*getattr(w, "readers", []), 7, 8]
    if r.random() < .05:
        return r.choice([None, 5, Dict(w)])
    return r.choice([known, known, tuple])(r.sample(l, r.randrange(len(l) + 1)) if r.random() < .5 else [r.choice(l)])


ME = {"_closed": r_(*[False] * 5, True, None, 0, X), "_lock": lock, "shutdown_lock": lock, "_shutdown_lock": lock, "_reader": lambda w: seen(w, reader(w)), "_writer": lambda w: X(w, {n: meth(None, [OSError, ValueError]) for n in ("close", "send_bytes")}),
      "thread_wakeup": wake, "_executor_manager_thread_wakeup": r_(None, *[wake] * 9), "pending_work_items": pending, "_pending_work_items": pending, "processes": pool, "_processes": r_(None, *[pool] * 9), "call_queue": calls, "_call_queue": calls,
      "result_queue": lambda w: X(w, {"_reader": lambda w: seen(w, reader(w))}), "_result_queue": r_(None, *[lambda w: X(w, {"close": meth(None, [OSError])})] * 4), "work_ids_queue": ids, "_work_ids": ids, "max_workers": size, "_max_workers": size,
      "executor_reference": meth(executor), "is_shutting_down": meth(boolish), "_broken": r_(*[False] * 9, None, "x broke", "é", Text("t")), "_shutdown_thread": r_(*[False] * 6, True, None, X), "_queue_count": r_(0, 1, 5, 10 ** 30, True, Num, real, None),
      "_replace_dead_worker": meth(r_(*[None] * 5, *[lambda w: (texts(w), "m")] * 3, lambda w: known([None, "m"]), 5, True)), "get_n_children_alive": meth(r_(0, 1, 2, 3, 3, 4, 4, True, False, Num, real, None)), "_force_shutting_down": r_(*[False] * 6, True, X),
      "wait_result_broken_or_wakeup": meth(r_(*[lambda w: (w.rng.choice([None, None, *[result(w)] * 4]), w.rng.choice([False] * 9 + [True, X(w)]), w.rng.choice([None, texts(w)]))] * 30, (1, 2), None, 5, (1, 2, 3, 4))), "_safe_to_dynamically_spawn_children": boolish,
      "_idle_worker_semaphore": lambda w: X(w, {"acquire": meth(r_(False, False, boolish))}), "_executor_manager_thread": r_(None, None, *[lambda w: X(w, {n: meth(None, [RuntimeError]) for n in ("start", "join")})] * 2),
      "_mp_context": r_(*[lambda w: context(w)] * 20, None), "tb": some, "exc": some, "_max_tasks_per_child": r_(None, 5), "_force_shutdown": meth(some, [RuntimeError]),
      **{n: meth(None, [RuntimeError, OSError, ValueError]) for n in ("add_call_item_to_queue", "terminate_broken", "_terminate_broken", "process_result_item", "flag_executor_shutting_down", "join_executor_internals", "_join_executor_internals", "shutdown_workers", "shutdown",
                                                                     "_launch_processes", "_spawn_process", "_adjust_process_count", "_start_executor_manager_thread")}}
me = lambda w, gives={}: X(w, ME)
context = lambda w: X(w, {"get_start_method": meth(r_("fork", "spawn", "forkserver", "spawn", None, Word, Text("fork")), [ValueError]), "SimpleQueue": meth(some, [OSError]), "Process": meth(worker, [OSError, ValueError])})
two = r_(*[lambda w: (X(w), X(w))] * 12, None, (1,), (1, 2, 3), lambda w: known([X(w), X(w)]), 5, X)


def importing(w):
    real_ = builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if n != "multiprocessing.synchronize" or not g or g.get("__name__") != M.__name__:
            return real_(n, g, l, names, level)
        w.call("import", (n,), {}, None, [ImportError, ModuleNotFoundError])
        return multiprocessing
    return f


def out(w, own=(), **more):
    w.read, T.NOW[0], T.S1.NOW[0], LAST[0] = T.Deaf(), w, w, w

    def fn(n, give=some, exc=(OSError,)):
        f = w.fn(n, give, list(exc))
        f.__name__ = n
        return f
    made = {n: fn(n) for n in ("_RemoteTraceback", "_ExceptionWithTraceback", "_ResultItem", "_CallItem", "_WorkItem", "_ThreadWakeup", "_SafeQueue", "_ExecutorManagerThread", "BrokenProcessPool", "_sendback_result", "_spawn_worker", "_check_system_limits",
                               "_chain_from_iterable_of_lists", "partial", "zip", "type")}
    for n in ("_RemoteTraceback", "_ExecutorManagerThread", "BrokenProcessPool", "_ExceptionWithTraceback", "_ResultItem", "_CallItem", "_WorkItem"):
        made[n] = fn(n, lambda w: X(w, {"start": meth(None, [RuntimeError])}))
    if "BrokenProcessPool" in own:
        del made["BrokenProcessPool"]
    made.update(isinstance=fn("isinstance", r_(True, True, True, False, X)), callable=fn("callable", r_(True, True, True, False, X)), format_exception=fn("format_exception", texts, [RuntimeError, AttributeError]))
    for n in own:
        made.pop(n, None)
    return Patch(*[(M, n, v) for n, v in made.items()], (M, "super", lambda *a: NS(**{n: fn("super()." + n) for n in ("__init__", "map", "_on_queue_feeder_error")})),
                 (M, "mp", NS(Pipe=fn("mp.Pipe", two), util=NS(debug=Named(w, "mp.util.debug")), connection=NS(wait=fn("mp.connection.wait", ready)), get_context=fn("mp.get_context", context, [ValueError]))),
                 (M, "threading", NS(Lock=fn("threading.Lock"), Semaphore=fn("threading.Semaphore"))), (M, "weakref", NS(ref=fn("weakref.ref", some, [TypeError]))), (M, "itertools", NS(batched=fn("itertools.batched", some, [ValueError, TypeError]))),
                 (M, "queue", NS(Queue=fn("queue.Queue"), Empty=queue.Empty, Full=queue.Full)), (M, "_base", NS(LOGGER=NS(critical=fn("_base.LOGGER.critical")), Future=fn("_base.Future", lambda w: X(w)), InvalidStateError=_base.InvalidStateError)),
                 (M, "os", NS(getpid=fn("os.getpid", r_(5, 6)), process_cpu_count=fn("os.process_cpu_count", r_(1, 4, 8, 61, 62, 96, None, None)), sysconf=fn("os.sysconf", r_(-1, 0, 5, 255, 256, 257, 32000, 2 ** 31, -2), [ValueError, AttributeError, OSError]))),
                 (M, "sys", Mod(w, "sys", {"platform": r_("linux", "linux", "darwin", "win32", "win32", "win32", Text("win32"), None, X)})),
                 (M, "_threads_wakeups", T.Reg(w, "_threads_wakeups", None, {"items": meth(r_(*[lambda w: known([thread(w) for _ in range(w.rng.randrange(5))])] * 9, lambda w: Each(w, thread), None))})), (builtins, "__import__", importing(w)))


thread = r_(*[lambda w: (X(w, {"join": meth(None, [RuntimeError])}), wake(w))] * 30, (1,), None, lambda w: known([X(w, {"join": meth()}), wake(w)]))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), own=(), **k):
    F.op(name, f, *fixed, **{"self_": me, "outside": lambda w: out(w, own), "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        old, new = {n: getattr(M, n) for n in GLOBALS}, {n: STATES[n](w) for n in GLOBALS}
        args, holder, names, run, *_ = made(w)
        if w.rng.random() < .3:
            w.sets = [(M, "process.", [lambda w, n=n: (n, STATES[n](w)) for n in GLOBALS])]

        def start():
            for n in GLOBALS:
                setattr(M, n, new[n])
            return run()
        w.after = [*w.after, lambda: [setattr(M, n, old[n]) for n in GLOBALS]]
        return args, holder, names, start, [["process." + n, val(new[n])] for n in GLOBALS], [("process.", M, n) for n in GLOBALS]
    F.OPS[name] = run_op


fun("wakeInit", WAKE.__init__, weight=2)
fun("wakeClose", WAKE.close, weight=2)
fun("wakeUp", WAKE.wakeup, weight=2)
fun("wakeClear", WAKE.clear, weight=2)
fun("pythonExit", M._python_exit, self_=None, weight=2)
fun("remoteInit", REMOTE.__init__, some)
fun("remoteStr", REMOTE.__str__)
fun("withTbInit", WITHTB.__init__, r_(*[X] * 9, some), some, weight=2)
fun("withTbReduce", WITHTB.__reduce__)
fun("rebuildExc", M._rebuild_exc, r_(*[X] * 9, some), some, self_=None)
fun("workInit", M._WorkItem.__init__, some, some, some, some)
some3 = lambda *l: {"left": l, "some": {n: some for n in l}}
fun("resultInit", M._ResultItem.__init__, some, **some3("exception", "result", "exit_pid"))
fun("callInit", M._CallItem.__init__, some, some, some, some)
SAFE = M._SafeQueue.__init__
fun("safeInit", lambda o, c, p, t, *a, **k: SAFE(o, *a, ctx=c, pending_work_items=p, thread_wakeup=t, **k), some, some, some, **some3("max_size"))
fun("safeError", M._SafeQueue._on_queue_feeder_error, lambda w: X(w), result, weight=4)


def chunk(f, c):
    r = CHUNK(f, c)
    U.NEW[id(r)] = len(LAST[0].log), 0, r
    return r


CHUNK = M._process_chunk
fun("processChunk", chunk, r_(*[X] * 12, None, 5), many(T.call_args, None, 5, "ab", b"ab", real), self_=None, weight=4)
channel = lambda w: X(w, {"put": meth(None, [ValueError, OSError, TypeError, KeyboardInterrupt])})
fun("sendBack", M._sendback_result, channel, some, self_=None, weight=3, bad=(0, .05, .2, .4), **some3("result", "exception", "exit_pid"))


call_item = lambda w: X(w, {"fn": r_(*[X] * 19, None), "args": r_(*[(), (1,), lambda w: ("a", X(w))] * 4, T.call_args), "kwargs": r_(*[lambda w: known({})] * 4, *[lambda w: known({"a": 1})] * 3, T.call_kw), "work_id": number})
tasks = lambda w: X(w, {"get": meth(r_(None, *[call_item] * 5), [EOFError, OSError])})
fun("processWorker", M._process_worker, tasks, channel, r_(None, None, None, X, X, 5), r_(*[(), (1, 2)] * 4, T.call_args), self_=None, weight=12, bad=(0, 0, .02, .05, .15), left=("max_tasks",), some={"max_tasks": r_(None, 1, 1, 2, 2, 3, 5, True, 10 ** 30, Num, real, "a", 0)})
fun("spawnWorker", M._spawn_worker, context, some, some, some, some, some, r_(*[lambda w: Dict(w)] * 9, None, 5), self_=None, weight=2)
fun("managerInit", MANAGER.__init__, lambda w: X(w, {n: some for n in ("_shutdown_lock",)}), weight=3)


def callback(t, d, ref, *a, **k):
    """The function that __init__ gives to weakref.ref()"""
    l, w = [], LAST[0]
    o = NS(**{n: None for n in ("_shutdown_lock", "_processes", "_call_queue", "_result_queue", "_work_ids", "_max_tasks_per_child", "_max_workers", "_pending_work_items")}, _executor_manager_thread_wakeup=t)
    with Patch((M, "super", lambda *a: NS(__init__=lambda: None)), (M, "weakref", NS(ref=lambda e, f: l.append(f))), (M, "mp", NS(util=NS(debug=d)))):
        MANAGER.__init__(NS(), o)
    return l[0](ref, *a, **k)


fun("weakrefCb", callback, wake, r_(*[X] * 9, None), some, self_=None, left=("thread_wakeup", "mp_util_debug"), some={"thread_wakeup": wake, "mp_util_debug": r_(*[X] * 9, 5)})
fun("managerRun", MANAGER.run, weight=14, bad=(0, 0, .01, .02, .1))
fun("replaceDead", MANAGER._replace_dead_worker, weight=9)
fun("addCallItem", MANAGER.add_call_item_to_queue, weight=6, bad=(.02, .05, .1))
fun("waitResult", MANAGER.wait_result_broken_or_wakeup, weight=8)
fun("processItem", MANAGER.process_result_item, result, weight=3)
fun("shuttingDown", MANAGER.is_shutting_down, weight=2)
cause = r_(None, None, None, texts, texts)
message = {"left": ("bpe_message",), "some": {"bpe_message": r_(None, "m", "é", some)}}
fun("breakPool", MANAGER._terminate_broken, cause, weight=12, bad=(0, 0, 0, .01, .05), **message)
fun("breakLocked", MANAGER.terminate_broken, cause, **message)
fun("flagDown", MANAGER.flag_executor_shutting_down, weight=8, bad=(.02, .03, .1))
fun("stopWorkers", MANAGER.shutdown_workers, weight=6, bad=(0, .03, .1, .2))
fun("joinLocked", MANAGER.join_executor_internals)
fun("joinInternals", MANAGER._join_executor_internals, weight=4, left=("broken",), some={"broken": boolish})
fun("childrenAlive", MANAGER.get_n_children_alive, weight=4)
fun("checkLimits", M._check_system_limits, self_=None, weight=3, bad=(0, .1, .3))


class Turned(list):
    """A list of the iterable that is told of when it is fetched"""

    def reverse(self):
        FETCHED.append(self)
        super().reverse()


def take(n, v):
    """What n calls of next() do, one after the other, also behind the end and behind an exception, and what is in the fetched lists then"""
    FETCHED.clear()
    g, l = CHAIN(v), []
    for _ in range(n):
        try:
            l.append(("gave", next(g)))
        except StopIteration:
            l.append("ended")
        except BaseException as e:
            l.append((type(e).__name__, str(e)))
    return tuple(l), tuple(map(tuple, FETCHED))


FETCHED = []
T.VALUES[Turned] = lambda x: {"d": {"d": [U.val(v) for v in x]}}
for m in list(sys.modules.values()):        # a list in a list is written down by a module below, whose val() does not know this class
    if m.__name__.startswith("textlibs_") and hasattr(m, "GIVEN") and hasattr(m, "val") and m.val is not val:
        m.val = (lambda f: lambda x: T.VALUES[Turned](x) if type(x) is Turned else f(x))(m.val)
CHAIN = M._chain_from_iterable_of_lists
element = r_(*[lambda w: known(Turned(some(w) for _ in range(w.rng.randrange(4))))] * 9, *[lambda w: X(w, {"reverse": meth(None, [StopIteration, RuntimeError]), "pop": meth(some, [StopIteration, IndexError])})] * 6, None, 5, (1, 2), "ab", b"ab", real, lambda w: known({}))
fun("chainTake", take, r_(0, 1, 2, 3, 5, 20), many(element, None, 5, real), self_=None, weight=6)


def by_name(f, *names, n=0):
    """f, whose arguments of these names go by name only; n others are before them."""
    return lambda o, *a, **k: f(o, *a[:n], **dict(zip(names, a[n:])), **k)


fun("poolInit", by_name(POOL.__init__, "max_tasks_per_child", n=4), weight=16, own=("isinstance",), bad=(0, 0, 0, .01, .05), left=("max_workers", "mp_context", "initializer", "initargs", "max_tasks_per_child"),
    some={"max_workers": size, "mp_context": r_(None, *[context] * 9), "initializer": r_(None, X, X, 5), "initargs": some, "max_tasks_per_child": r_(None, 1, 2, 100, 0, -1, True, False, T.Level.HIGH, real, "a", X)})
fun("startManager", POOL._start_executor_manager_thread, weight=3)
fun("adjustCount", POOL._adjust_process_count, weight=5)
fun("launchAll", POOL._launch_processes, weight=4)
fun("spawnProcess", POOL._spawn_process, weight=1)
kw = lambda w: {k: some(w) for k in w.rng.sample(["a", "self", "fn", "é"], w.rng.randrange(3))}
fun("submitM", lambda o, f, a, k: POOL.submit(o, f, *a, **k), some, lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), kw, weight=8, own=("BrokenProcessPool",))
for n in range(3):
    fun("mapM%d" % n, by_name(POOL.map, "timeout", "chunksize", "buffersize", n=n + 1), some, *[some] * n, weight=1.5, left=("timeout", "chunksize", "buffersize"), some={"timeout": some, "chunksize": r_(1, 2, 5, 0, -1, True, False, Num, real, None, "a"), "buffersize": some})
fun("shutDown", by_name(POOL.shutdown, "cancel_futures", n=1), weight=5, left=("wait", "cancel_futures"), some={"wait": r_(True, False, None, 0, 1, "", "a", X), "cancel_futures": r_(True, False, None, 0, 1, "", "a", X)})
fun("forceDown", POOL._force_shutdown, r_(*["terminate", "kill"] * 6, "", "term", "é'", None, 5, True, X, (), ("kill",), lambda w: known([]), lambda w: known({}), lambda w: (1, known([])), real, b"kill"), weight=9)
fun("forceTerminate", POOL.terminate_workers)
fun("forceKill", POOL.kill_workers)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ("mapM",)

if __name__ == "__main__":
    common.main(T.gen_case, U.run_python)
