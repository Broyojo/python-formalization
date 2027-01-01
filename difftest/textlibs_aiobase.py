"""Differential test of the class BaseEventLoop of Lib/asyncio/base_events.py, without its connections.

    python3 difftest/textlibs_aiobase.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioscopes.py. self, the handles, the heap of the timers, the futures, the executor and the contexts write down what is asked of them; the selector, the clock, the threads and the hooks of sys are
stand-ins, so there is no thread and no socket, and nothing is waited for. Only abeRounds runs a
real loop, from a copy of the module, with a selector and a clock of the test, for the model of whole rounds in Aio/BeRounds.lean.
"""

import asyncio.base_events as M
import importlib.util
import inspect
import sys

import common
import textlibs_aioscopes as S
from textlibs_aioevents import Aw, Coro, Stack, finished, args, trace
from textlibs_aioscopes import A, BAD, C, CANCEL, EXIT, F, NS, Named, Patch, T, Text, U, X, boolish, flt, known, meth, r_, some, an_exception
from textlibs_cpprocess import Word
from textlibs_mpprocess import Pid

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"default_exception_handler": .5, "run": .3, "await": .2}
L = M.BaseEventLoop


class SelfL(A.Me, L):
    """self; its __del__() is that of the test only when it is called."""
    __del__ = lambda self: None

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, klass, [AttributeError])
        return super().__getattribute__(n)


class Heap(A.Rows):
    """The heap of the timers, or the queue of the handles; it gets empty at last."""
    __bool__ = lambda self: self.w.call("bool", (self,), {}, lambda w: w.rng.random() < (.6 if len(w.log) < 60 else .1))
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, handle, [IndexError])

    def __len__(self):
        if self.__dict__.pop("hint", False):       # list() asks for a hint, which the entry leaves out
            return 0
        return self.w.call("len", (self,), {}, self.__dict__["sizes"], [TypeError])

    def __iter__(self):
        r = super().__iter__()
        self.__dict__["hint"] = self.__dict__.get("listed", False)
        return r


class Kls(Named):
    """A class of another module: it can be called, and stands in isinstance()"""

    def __call__(self, *a, **k):
        return self.w.call(self.__dict__["called"], a, k, X, [RuntimeError])


class Within(X):
    """What `async with` gets"""

    async def __aenter__(self):
        return self.w.call("async with", (self,), {}, some, [RuntimeError])

    async def __aexit__(self, t, v, tb):
        return self.w.call("async with end", (self, v), {}, r_(None, None, None, None, True, X), [TimeoutError, TimeoutError, RuntimeError])


class Exc(X, Exception):
    """An exception that is asked for its traceback"""


class Told(X):
    """A real exception in a context, or in the place of a function: it is asked for its repr(), and always true."""
    __bool__ = lambda self: True
    __repr__ = lambda self: self.w.call("repr", (self,), {}, lambda w: BaseException.__repr__(self), [RuntimeError])


TOLD = [type(c.__name__, (Told, c), {"base": c}) for c in (ValueError, KeyError, OSError, RuntimeError, CANCEL, type("E" * 90, (ValueError,), {}))]


def told_one(w):
    e = w.rng.choice(TOLD)(w, {"__traceback__": r_(None, X)})
    BaseException.__setattr__(e, "args", w.rng.choice([(), ("x",), ("é'",), ("a", 5)]))
    return e


class Ctx(dict):
    """A context by value; that a key is put into it is written down."""

    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v), {}, None, [])
        super().__setitem__(k, v)


for c in (SelfL, Heap, Kls, Within, Exc):
    c.__name__ = c.__qualname__ = "AnObject"
Ctx.__name__ = Ctx.__qualname__ = "dict"
Ctx.__module__ = "builtins"
plain_val = U.val


def val(x):
    if isinstance(x, Told):
        c = type(x).__dict__["base"]
        return {"d": [{"i": x.n}, [k.__name__ for k in c.__mro__], c.__str__(x)]}
    if type(x) is dict and list(x) == ["message", "exception", "context"] and not isinstance(x["exception"], X):        # made by the function: the exception that it has caught has the number 0
        r = plain_val(x)
        d = r["d"][2] if len(r["d"]) == 3 and "i" in r["d"][0] else r
        d["d"][1][1] = {"d": [{"i": 0}, *d["d"][1][1]]}
        return r
    return plain_val(known(dict(x))) if type(x) is Ctx else plain_val(x)


U.val = U.P.val = F.B.val = C.Q.M.val = T.val = C.val = val


def heap(*n):
    def f(w):
        h = Heap(w, handle)
        h.__dict__["sizes"] = r_(*n)
        return h
    return f


klass = lambda w: X(w, {"__name__": r_(*["Loop", "é"] * 3, Text("H"), None)})
clock = lambda w: flt(w, w.rng.choice([100.0, 100.0, 100.25, 1.5, 0.0, 1e6, 1e308])) if w.rng.random() < .9 else w.rng.choice([100, 0, A.Size(w), None, "b", flt(w, float("nan"))])
moment = lambda w: flt(w, w.rng.choice([100.0, 100.0, 100.125, 1.5, 0.0, -1.0, 1e5, 1e6, 86500.0, 86500.5, float("inf")])) if w.rng.random() < .9 else w.rng.choice([0, 100, True, 10 ** 400, 86501, A.Size(w), None, "a", flt(w, float("nan"))])
span = r_(*[lambda w: flt(w, w.rng.choice([1e-9, 0.015625, 0.25, 0.0, 1e-300]))] * 8, 0, 1, None, A.Size)
gone = r_(False, False, True, False, boolish)
handle = lambda w: X(w, {"_source_traceback": trace, "_cancelled": gone, "_scheduled": gone, "_when": moment, "_run": meth(some, EXIT)}) if w.rng.random() < .98 else w.rng.choice([None, 5])
coro = lambda w: X(w, {"aclose": meth(X, [RuntimeError])})
call = lambda w: X(w) if w.rng.random() < .87 else w.rng.choice([None, 5, "a", (), (1, 2), known([1]), told_one(w), told_one(w), (told_one(w),)])
more = lambda w: tuple(some(w) for _ in range(w.rng.choice([0, 0, 1, 2])))
given_flag = lambda w: known(b) if type(b := boolish(w)) in (list, dict) else b
debug = r_(False, True, True, given_flag)
yes = r_(True, True, True, False, boolish)
no = r_(False, False, False, True, boolish)
ident = r_(100, 100, 100, 100, 101, Word)
count = r_(0, 1, 2, 49, 50, 51, 52, 100, 101, 102, -1, True, 200, 10 ** 400)
future = lambda w: Aw(w, {"done": meth(yes, EXIT), "cancelled": meth(no, EXIT), "exception": meth(some, EXIT), "result": meth(some, EXIT), "add_done_callback": meth(None, [RuntimeError]), "remove_done_callback": meth(some, [RuntimeError]), "set_exception": X,
                          "_source_traceback": trace, "_log_destroy_pending": True}) if w.rng.random() < .98 else w.rng.choice([None, 5])
pool = lambda w: X(w, {"submit": meth(X, [RuntimeError]), "shutdown": meth(None, EXIT)})
maybe_pool = lambda w: None if w.rng.random() < .3 else pool(w)
hooks = lambda w: w.rng.choice([(None, None), (None, None), (X(w), X(w)), None, 5, A.Rows(w, some), known([None, X(w)])])


def gens(w):
    h = Heap(w, coro, )
    h.__dict__["sizes"], h.__dict__["listed"] = r_(1, 2, 3, 0), True
    h.__dict__["gives"] = {n: meth(None, [TypeError]) for n in ("clear", "add", "discard")}
    return h


def queue(*n):
    def f(w):
        h = heap(*n)(w)
        h.__dict__["gives"] = {"append": meth(None, [RuntimeError]), "popleft": meth(handle, [IndexError]), "clear": meth(None, [RuntimeError])}
        return h if w.rng.random() < .98 else None
    return f


shown = r_(True, False, None, 0, "", "é", X, X, lambda w: flt(w, 1.5))
told = lambda w: shown(w) if w.op == "abeShow" else no(w)           # what __repr__() shows is no container, a limit of the entry
nothing = lambda *e: meth(None, list(e))
ME = {"_closed": lambda w: False if w.op == "abeClose" and w.rng.random() < .8 else no(w), "_debug": debug, "_thread_id": lambda w: w.rng.choice([100, 100, 100, None, 101, Pid(w)]), "_ready": queue(0, 1, 2, 2, 3, 4), "_scheduled": queue(0, 1, 2, 99, 100, 101, 101, 102, 200, 200), "_timer_cancelled_count": count,
      "_stopping": no, "_selector": lambda w: X(w, {"select": meth(some, [OSError, KeyboardInterrupt])}), "_clock_resolution": span, "slow_callback_duration": lambda w: flt(w, w.rng.choice([0.1, 0.0, 1e9])) if w.rng.random() < .93 else w.rng.choice([None, 1, C.Num(w)]),
      "_current_handle": lambda w: None if w.rng.random() < .3 else handle(w), "_exception_handler": lambda w: None if w.rng.random() < .25 else X(w, ret=some), "_task_factory": lambda w: None if w.rng.random() < .6 else X(w, ret=future), "_default_executor": maybe_pool,
      "_executor_shutdown_called": no, "_asyncgens": gens, "_asyncgens_shutdown_called": r_(False, True, boolish), "_old_agen_hooks": hooks, "_coroutine_origin_tracking_enabled": r_(False, True, boolish), "_coroutine_origin_tracking_saved_depth": r_(0, 1, None, X),
      "_check_closed": nothing(RuntimeError), "_check_running": nothing(RuntimeError), "_check_thread": nothing(RuntimeError), "_check_callback": nothing(TypeError), "_check_default_executor": nothing(RuntimeError), "_call_soon": meth(handle, [RuntimeError]), "call_soon": meth(handle, [RuntimeError]),
      "call_soon_threadsafe": meth(handle, [RuntimeError]), "call_at": meth(handle, [RuntimeError, TypeError]), "_add_callback": nothing(RuntimeError), "_write_to_self": nothing(NotImplementedError, OSError), "time": meth(clock, [RuntimeError]), "_process_events": nothing(NotImplementedError, *EXIT),
      "is_running": meth(told, EXIT), "is_closed": meth(told, EXIT), "get_debug": meth(told, EXIT), "set_debug": nothing(RuntimeError), "close": nothing(RuntimeError), "_run_forever_setup": nothing(RuntimeError), "_run_forever_cleanup": nothing(RuntimeError),
      "_run_once": nothing(*EXIT), "run_forever": nothing(*EXIT), "_set_coroutine_origin_tracking": nothing(RuntimeError), "_asyncgen_firstiter_hook": X, "_asyncgen_finalizer_hook": X, "create_task": X, "create_future": meth(future, [RuntimeError]), "_do_shutdown": X,
      "default_exception_handler": meth(None, EXIT), "call_exception_handler": meth(None, EXIT)}
STOPS = {"abeForever": {"_stopping": lambda w: len(w.log) > 40 or w.rng.random() < .4}}
me = lambda w, gives={}: SelfL(w, {**ME, **STOPS.get(w.op, {})})


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))

    def ask(n, real):
        """The builtin itself mostly, for what it can tell; an object is asked at random"""
        def f(*a):
            def give(w):
                if isinstance(a[1], Kls) or isinstance(a[0], U.P.Obj) and not isinstance(a[0], BaseException):
                    return w.rng.choice([True, True, False, X(w)])
                try:
                    return real(*a)
                except TypeError:
                    return False
            return w.call(n, a, {}, give, [])
        return f
    log = lambda n: fn("logger." + n, None, [OSError, KeyboardInterrupt, SystemExit])
    task = fn("tasks.Task", future, [TypeError])
    task.__module__, task.__qualname__ = "_asyncio", "Task"
    new = [("events", NS(Handle=fn("events.Handle", handle, [RuntimeError]), TimerHandle=fn("events.TimerHandle", handle, [RuntimeError]), _ThreadSafeHandle=fn("events._ThreadSafeHandle", handle, [RuntimeError]), _get_running_loop=fn("events._get_running_loop", lambda w: None if w.rng.random() < .8 else X(w), []),
                         _set_running_loop=fn("events._set_running_loop", None, [RuntimeError]))),
           ("coroutines", NS(iscoroutine=fn("coroutines.iscoroutine", no, []), _iscoroutinefunction=fn("coroutines._iscoroutinefunction", no, []), _is_debug_mode=fn("coroutines._is_debug_mode", given_flag, []))), ("callable", fn("callable", yes, [])),
           ("threading", NS(get_ident=fn("threading.get_ident", ident, []), Thread=fn("threading.Thread", lambda w: X(w, {"start": meth(None, [RuntimeError]), "join": meth(None, [RuntimeError])}), [RuntimeError]))),
           ("heapq", NS(heappush=fn("heapq.heappush", None, [TypeError]), heappop=fn("heapq.heappop", handle, [IndexError, TypeError]), heapify=fn("heapq.heapify", None, [TypeError]))),
           ("time", NS(monotonic=fn("time.monotonic", clock, []), get_clock_info=fn("time.get_clock_info", lambda w: X(w, {"resolution": span}), [ValueError]))), ("math", NS(ulp=fn("math.ulp", span, [TypeError]))), ("_format_handle", fn("_format_handle", some, [RuntimeError])),
           ("logger", NS(warning=log("warning"), error=log("error"), debug=log("debug"), info=log("info"))), ("collections", NS(deque=fn("collections.deque", X, []))), ("weakref", NS(WeakSet=fn("weakref.WeakSet", X, []))),
           ("sys", NS(get_coroutine_origin_tracking_depth=fn("sys.get_coroutine_origin_tracking_depth", r_(0, 1, 7), []), set_coroutine_origin_tracking_depth=fn("sys.set_coroutine_origin_tracking_depth", None, [ValueError]), get_asyncgen_hooks=fn("sys.get_asyncgen_hooks", lambda w: (None, None), []), set_asyncgen_hooks=fn("sys.set_asyncgen_hooks", None, [TypeError]))),
           ("futures", NS(Future=fn("futures.Future", future, [RuntimeError]), isfuture=fn("futures.isfuture", boolish, []), wrap_future=fn("futures.wrap_future", future, [TypeError]), _set_result_unless_cancelled=Named(w, "_set_result_unless_cancelled"))),
           ("tasks", NS(Task=task, ensure_future=fn("tasks.ensure_future", future, [TypeError]), gather=fn("tasks.gather", gathered, [TypeError]))), ("warnings", NS(warn=fn("warnings.warn", None, [ResourceWarning, RuntimeWarning]))), ("timeouts", NS(timeout=fn("timeouts.timeout", Within, [RuntimeError]))),
           ("concurrent", NS(futures=NS(ThreadPoolExecutor=w.pool))), ("isinstance", ask("isinstance", isinstance)), ("type", lambda x: w.call("type", (x,), {}, lambda w: X(w), [])), ("traceback", NS(format_list=fn("traceback.format_list", lines, [TypeError]))),
           ("_run_until_complete_cb", Named(w, "_run_until_complete_cb"))]
    return Patch(*[(M, n, f) for n, f in new])


piece = r_("a\n", "é \n\t", "", " \u2003\n", "x")
# format_list() gives a list; an object in its place is a limit of the entry
lines = lambda w: known([piece(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .9 else w.rng.choice([None, (), ("a\n", 5), "ab"])
gathered = lambda w: Results(w)


class Results(Aw):
    """What gather() gives: its await gives the results."""

    def __await__(self):
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        try:
            return self.w.call("await", (self,), {}, results, [CANCEL, RuntimeError])
        finally:
            U.P.EXC[:] = old
        yield


Results.__name__ = Results.__qualname__ = "AnObject"
result = lambda w: w.rng.choice([None, None, ValueError("m"), OSError("é"), RuntimeError(""), CANCEL("c"), X(w)])
results = lambda w: known([result(w) for _ in range(w.rng.randrange(5))]) if w.rng.random() < .8 else w.rng.choice([A.Rows(w, result), None, 5, (None, ValueError("t"))])


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    def out_(w):
        w.op, w.pool = name, Kls(w, "concurrent.futures.ThreadPoolExecutor")
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})


opt = lambda **k: {"left": tuple(k), "some": k}
ctx = opt(context=r_(None, X))
star = lambda f, n: lambda o, *a, **k: f(o, *a[:n], *a[n], **dict(zip(["context"], a[n + 1:])), **k)      # the arguments behind the n first are a tuple, and context is given by name
fun("abeClosed", L._check_closed, weight=.4)
fun("abeCallback", L._check_callback, call, r_(*["call_soon", "call_at", "é"] * 3, Text("m"), None, 5), weight=3)
fun("abeThread", L._check_thread, weight=2)
fun("abePut", L._call_soon, call, more, r_(None, X), weight=2)
fun("abeSoon", star(L.call_soon, 1), call, more, weight=4, **ctx)
fun("abeSafe", star(L.call_soon_threadsafe, 1), call, more, weight=4, **ctx)
when = lambda w: None if w.rng.random() < .05 else moment(w)
fun("abeAt", star(L.call_at, 2), when, call, more, weight=4, **ctx)
fun("abeLater", star(L.call_later, 2), when, call, more, weight=4, **ctx)
fun("abeAdd", L._add_callback, handle)
fun("abeAddSig", L._add_callback_signalsafe, handle, weight=.5)
fun("abeTimerGone", L._timer_handle_cancelled, handle)
fun("abeTime", L.time, weight=.3)
fun("abeOnce", L._run_once, weight=40, bad=(0, 0, 0, 0, .02))
fun("abeMake", L.__init__, weight=2)
fun("abeShow", L.__repr__, weight=2)
fun("abeExecutor", L._check_default_executor, weight=.4)
fun("abeRunning", L._check_running)
for n, f in dict(abeStop=L.stop, abeIsRunning=L.is_running, abeIsClosed=L.is_closed, abeGetDebug=L.get_debug, abeGetFactory=L.get_task_factory, abeGetHandler=L.get_exception_handler).items():
    fun(n, f, weight=.4)
fun("abeSetDebug", L.set_debug, given_flag)
fun("abeOrigin", L._set_coroutine_origin_tracking, given_flag, weight=2)
fun("abeSetup", L._run_forever_setup, weight=3)
fun("abeCleanup", L._run_forever_cleanup, weight=3)
fun("abeForever", L.run_forever, weight=4)
fun("abeComplete", L.run_until_complete, future, weight=8, bad=(0, 0, .03, .1))
fun("abeClose", L.close, weight=4)
fun("abeDel", L.__del__, weight=3)
fun("abeDel", lambda o, *a, **k: L.__del__(o, *a, **k) if k or a else defaulted(o), weight=3, **opt(_warn=lambda w: X(w) if w.rng.random() < .95 else None))


def defaulted(o):
    """The default of _warn was bound when the module was read: warnings.warn stands there, and here the stand-in."""
    assert L.__del__.__defaults__ == (REAL_WARN,)
    L.__del__.__defaults__ = (M.warnings.warn,)
    try:
        return L.__del__(o)
    finally:
        L.__del__.__defaults__ = (REAL_WARN,)


REAL_WARN = M.warnings.warn
fun("abeFuture", L.create_future, weight=.3)
names = lambda w: known({n: some(w) for n in w.rng.sample(["name", "context", "eager_start", "é", "loop"] if w.rng.random() < .3 else ["name", "context", "eager_start"], w.rng.choice([0, 0, 1, 2]))})
fun("abeTask", lambda o, c, k: L.create_task(o, c, **k), X, names, weight=4)
handler = lambda w: None if w.rng.random() < .3 else call(w)
fun("abeSetFactory", L.set_task_factory, handler)
fun("abeSetHandler", L.set_exception_handler, handler)
fun("abeFinal", L._asyncgen_finalizer_hook, coro, weight=2)
fun("abeFirst", L._asyncgen_firstiter_hook, coro, weight=2)
truly = r_(*[True] * 12, False)
fun("abeGens", lambda o, b: finished(L.shutdown_asyncgens(o), b), truly, weight=8)
limit = r_(None, 5, 0, lambda w: flt(w, 1.5), "a", X)
fun("abeEndExec", lambda o, b, *a, **k: finished(L.shutdown_default_executor(o, *a, **k), b), truly, weight=6, bad=(0, 0, .05, .2), **opt(timeout=limit))
fun("abeDoShut", L._do_shutdown, future, weight=4, bad=(0, 0, .1, .3))
fun("abeRunIn", star(L.run_in_executor, 2), maybe_pool, call, more, weight=4)
fun("abeSetExec", L.set_default_executor, call, weight=1)
KEYS = ["context", "message", "exception", "source_traceback", "handle_traceback", "future", "task", "handle", "protocol", "transport", "socket", "asyncgen", "é", "Z", "", "messages", "a b"]
thing = lambda w: None if w.rng.random() < .2 else X(w, {"get_context": meth(lambda w: None if w.rng.random() < .3 else X(w, {"run": meth(some, EXIT)} if w.rng.random() < .8 else {}), EXIT)} if w.rng.random() < .8 else {})
SOME = {"message": r_("Task failed", "é", "", None, 0, 5, X, "a\nb", told_one), "exception": lambda w: told_one(w) if w.rng.random() < .6 else Exc(w, {"__traceback__": r_(None, X)}) if w.rng.random() < .8 else w.rng.choice([None, 5]), "future": thing, "task": thing, "handle": thing}


def context(w):
    d = Ctx({k: SOME.get(k, some)(w) for k in w.rng.sample(KEYS, w.rng.randrange(6))})
    if w.rng.random() < .7:
        d = Ctx({"message": w.rng.choice(["Exception in callback", "é"]), **{k: v for k, v in d.items() if k != "message"}})
    if "context" in d and w.rng.random() < .8:        # as call_exception_handler() nests them
        inner = {k: SOME[k](w) for k in w.rng.sample(["message", "exception", "future", "handle"], w.rng.randrange(1, 5))}
        dict.__setitem__(d, "context", known({"message": "n", "exception": told_one(w), "context": known(inner)} if w.rng.random() < .3 else inner))
    d.w = w
    return d if w.rng.random() < .97 else w.rng.choice([None, 5, "a", (), known([1])])


fun("abeDefault", L.default_exception_handler, context, weight=10, bad=(0, 0, 0, .03))
fun("abeTell", L.call_exception_handler, context, weight=8, bad=(0, 0, .1, .3))
STUBS = [n for n in ("_make_socket_transport", "_make_ssl_transport", "_make_datagram_transport", "_make_read_pipe_transport", "_make_write_pipe_transport", "_make_subprocess_transport", "_write_to_self", "_process_events")]


def stub_case(w):
    """A call that the function takes, with some of its arguments given by place, some by name and some left out"""
    r, n = w.rng, w.rng.choice(STUBS)
    f = getattr(L, n)
    a, k, by_place = [], {}, True
    for p in inspect.signature(f).parameters.values():
        if p.kind is p.POSITIONAL_OR_KEYWORD:
            if p.default is not p.empty and r.random() < .5:
                by_place = False
            elif by_place and (r.random() < .7 or p.name == "self"):
                a.append(some(w))
            else:
                by_place = False
                k[p.name] = some(w)
        elif p.kind is p.KEYWORD_ONLY and r.random() < .4 or p.kind is p.VAR_KEYWORD and r.random() < .4:
            k[p.name if p.kind is p.KEYWORD_ONLY else "zz"] = some(w)
    return "BaseEventLoop." + n, tuple(a), known(k), inspect.iscoroutinefunction(f) and r.random() < .6


def stub(n, a, k, b):
    f = getattr(L, n.split(".")[1])
    r = f(*a, **k)
    return finished(r, b) if inspect.iscoroutinefunction(f) else r


def nth(i):
    def f(w):
        if i == 0:
            w.stub = stub_case(w)
        return w.stub[i]
    return f


fun("abeStub", stub, nth(0), nth(1), nth(2), nth(3), weight=2, self_=None)
# Another copy of the module, whose names are not replaced: a real loop with a selector and a clock of the test
SPEC = importlib.util.spec_from_file_location("asyncio.base_events_whole", M.__file__)
WHOLE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(WHOLE)


class Rounds(WHOLE.BaseEventLoop):
    __del__ = lambda self: None
    now = 0
    _selector = type("Selector", (), {"select": lambda self, timeout: []})()
    time = lambda self: self.now
    _process_events = lambda self, events: None


def rounds(prog, first, clocks):
    """_run_once() of a real loop, once for each (time, resolution), and what stands in the loop after each"""
    loop, made, ran = Rounds(), [], []
    loop.set_exception_handler(lambda *a: None)
    number = lambda h: next(i for i, x in enumerate(made) if x is h)

    def acts(l):
        for a in l:
            match a:
                case 0, k: made.append(loop.call_soon(run, len(made), k))
                case 1, t, k: made.append(loop.call_at(t, run, len(made), k))
                case 2, h: made[h].cancel() if h < len(made) else None
                case 3,: loop.stop()
                case _: raise ValueError

    def run(h, k):
        ran.append(h)
        acts(prog[k])
    acts(first)
    out = []
    for loop.now, loop._clock_resolution in clocks:
        loop._run_once()
        out.append((tuple(ran), tuple(map(number, loop._ready)), tuple((h._when, number(h)) for h in loop._scheduled), loop._timer_cancelled_count, loop._stopping))
    return tuple(out)


def an_act(r, n, t):
    x = r.random()
    return (0, r.randrange(n)) if x < .3 else (1, r.choice([0, 1, 2, 3, 5, 8, r.randrange(-3, t)]), r.randrange(n)) if x < .7 else (2, r.randrange(12)) if x < .92 else (3,) if x < .96 else (4,)


def program(w):
    r, w.n = w.rng, w.rng.randrange(1, 5)
    return tuple(tuple(an_act(r, w.n, 20) for _ in range(r.randrange(4))) for _ in range(w.n))


def start(w):
    """Sometimes more than 100 timers, of which about a half are cancelled"""
    r = w.rng
    if r.random() < .05:
        k = r.randrange(98, 112)
        return tuple((1, r.randrange(12), r.randrange(w.n)) for _ in range(k)) + tuple((2, h) for h in r.sample(range(k), k // 2 + r.randrange(-1, 3)))
    return tuple(a for a in (an_act(r, w.n, 20) for _ in range(r.randrange(14))) if a != (4,))


def clocks(w):
    now = 0
    return tuple((now := now + w.rng.choice([0, 1, 1, 2, 4]), w.rng.choice([1, 1, 2])) for _ in range(w.rng.randrange(1, 5)))


fun("abeRounds", rounds, program, start, clocks, weight=20, self_=None)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
