"""Lib/multiprocessing/pool.py, all but the classes of the results (those are in textlibs_mppool.py).

The functions run unchanged, in a copy of the module, on an object without __init__. Queues, processes, threads, the context, util, time and os are answered at random: a name that is looked up is the call ".name", a method the call "name".
A call that is made while an exception is handled has this exception in the log, by sys.exception() itself. No process and no thread is started.
"""

import collections
import multiprocessing.pool as pool
import queue
import sys
import types
import warnings

import common
import textlibs_imaplib as I
import textlibs_platform as B
import textlibs_platform2 as C
import textlibs_shelve as S
import textlibs_sax as A
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
import textlibs_mppool as R

old_val, SEEN, REFS, FILE, P = R.val, collections.Counter(), C.REFS, pool.__file__, C.P


class Named:
    """Something that is known by a name; a call of it is a call of the outside"""

    def __init__(self, name):
        self.name = name

    def __call__(self, *a, **k):
        return X.NOW[0].call("call", (self, *a), k, thing)


m = types.ModuleType("multiprocessing.pool_again")
m.__file__, m.__package__ = FILE, "multiprocessing"
_warn, warnings.warn = warnings.warn, Named("warnings.warn")
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
warnings.warn = _warn
FIRST = dict(vars(m))
CLASSES = {n: FIRST[n] for n in ("RemoteTraceback", "ExceptionWithTraceback", "MaybeEncodingError", "_PoolCache", "Pool", "ThreadPool")}
FUNCS = [FIRST[n] for n in ("mapstar", "starmapstar", "rebuild_exc", "worker")]


def val(x):
    if type(x) is Named:
        return {"m": x.name}
    if any(x is y for y in REFS):
        return old_val(x)
    if hasattr(type(x), "own"):
        return {"m": "self"}
    if isinstance(x, tuple(CLASSES.values())):
        return [{"m": "RemoteTraceback"}, val(x.tb)] if type(x) is CLASSES["RemoteTraceback"] else {"m": "self"}
    if type(x) is types.TracebackType:
        return {"m": "traceback"}
    if type(x) is types.GeneratorType:
        src = x.gi_frame.f_locals[".0"]  # what was given; its iterator, which the generator has made already, is not to be seen in the frame
        return [{"m": "generator"}, val(src.taken if isinstance(src, It) else src)]
    if any(x is f for f in FUNCS):
        return {"m": x.__name__}
    if type(x) in (list, tuple):
        l = [val(v) for v in x]
        return l if type(x) is list else [{"m": "tuple"}, *l]
    if type(x) is dict:
        return {"d": [[val(k), val(v)] for k, v in x.items()]}
    return old_val(x)


for _q in (C.F, C.P, C.Q0, C.L, M, X, I, S, A, B, C, R):
    _q.val = val
LOOK = {"_writer", "_reader", "_state", "_job", "_set_length", "exitcode", "pid", "sentinel", "name", "_rlock", "send"}
MORE = {"worker": {"put", "get"}, "_handle_tasks": {"get"}, "ThreadPool._setup_queues": {"put", "get"}, "_setup_queues": {"recv"}}
SET = {"name", "daemon", "_state", "__cause__"}
METHODS = {"close", "put", "get", "acquire", "empty", "poll", "recv", "join", "terminate", "start", "is_alive", "_set", "Process", "SimpleQueue"}
ATTRS = LOOK | METHODS


class It(I.It):
    """An object here: a queue, a pipe, a process, a thread, a function, a result"""
    __len__ = None  # list(x) asks an object with a __len__ for its length first
    held = None

    def __getattribute__(self, n):
        if n not in ATTRS:
            return super().__getattribute__(n)
        w = self.w
        if n in LOOK or n in MORE.get(w.op, ()):
            return w.call("." + n, (self,), {}, GIVE.get(n, It))

        def ending(a, k):
            """A queue that is empty in the end"""
            bad, w.bad = w.bad, .4
            try:
                return w.call(n, (self, *a), k, thing, [queue.Empty] * 9 + [OSError])
            finally:
                w.bad = bad
        return lambda *a, **k: ending(a, k) if n == "get" and w.op == "ThreadPool._help_stuff_finish" else w.call(n, (self, *a), k, GIVE.get(n, askable), RAISE.get(n))

    def __setattr__(self, n, v):
        if n in SET:
            self.w.call("setattr", (self, n, v))
        else:
            super().__setattr__(n, v)

    def keys(self):
        self.held = self.w.call("**", (self,), {}, lambda w: w.rng.choice([{}, {"a": 1}, {"a": It(w), "b": None}]))
        return self.held.keys()

    def __iter__(self):
        self.taken = self.w.call("iter", (self,), {}, Steps)
        return self.taken

    def __next__(self):
        w = self.w
        bad, w.bad = w.bad, .3
        try:
            return w.call("next", (self,), {}, w.member, [StopIteration, StopIteration, StopIteration, ValueError, OSError])
        finally:
            w.bad = bad

    def __getitem__(self, i):
        if self.held is not None and type(i) is str:
            return self.held[i]
        if type(i) is slice:
            return self.w.call("[:2]", (self,), {}, lambda w: w.rng.choice([(1, 2), [3, 4], (5, 0), (1,), (1, 2, 3), 5, None]))
        return self.w.call("[]", (self, i), {}, It if self.w.op.startswith("_handle") and i != 1 else count, [KeyError, KeyError, OSError])

    def compare(self, sign, o):
        """The sides as they stand in the source: the sentinel of iter() and the members of (CLOSE, TERMINATE) stand on the left, and so does completed."""
        turned = o is None and self.w.op == "_handle_tasks" or self.w.op == "join" and o in ("CLOSE", "TERMINATE")
        return self.w.call("<" if sign == ">" else sign, (o, self) if turned or sign == ">" else (self, o), {}, truth)

    __format__ = lambda self, spec: self.w.call("format", (self, spec) if spec else (self,), {}, lambda w: w.rng.choice(["f", "", "\xe9%s"]))
    __index__ = S.method("index", lambda w: w.rng.choice(w.numbers))
    __sub__ = lambda self, o: self.w.call("-", (self, o), {}, count)
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, count)
    __call__ = lambda self, *a, **k: self.w.call("call", (self, *a), k, self.w.gives, self.w.throws)


Steps = It


class Sized(It):
    __len__ = S.method("len", lambda w: w.rng.randrange(6))


class Noted(ValueError):
    """An exception whose cause is set by a call"""
    known = True

    def __setattr__(self, n, v):
        X.NOW[0].call("setattr", (self, n, v))


def thing(w):
    return It(w) if w.rng.random() < .6 else known(w) if w.rng.random() < .93 else R.error(w)


def askable(w):
    """No exception: one that is asked for an iterator is a limit of the entries"""
    return It(w) if w.rng.random() < .6 else known(w)


def known(w):
    return w.rng.choice([None, True, False, 0, 5, -1, 10 ** 4300, 1.5, "", "a", "\xe9", [], ["a"], (), ("a",), ("a", "b"), {}, {"a": 1}, b"", b"a", bytearray(b""), bytearray(b"a")])


def truth(w):
    r = w.rng.random()
    return w.rng.random() < .5 if r < .85 else It(w) if r < .95 else w.rng.choice([(), (1,), "", 0, None, bytearray()])


def flag(w):
    return w.rng.random() < .6


def count(w):
    return w.rng.choice([0, 1, 2, 3, -1, True]) if w.rng.random() < .9 else It(w)


def state_of(w):
    r = w.rng
    return r.choice(["RUN", "RUN", "RUN", "CLOSE", "TERMINATE", "TERMINATE"]) if r.random() < .9 else r.choice(["INIT", None, It(w), 0])


GIVE = {"SimpleQueue": lambda w: It(w) if w.rng.random() < .95 else askable(w), "_state": state_of, "exitcode": lambda w: w.rng.choice([None, None, 0, 1, -9, It(w)]), "pid": lambda w: w.rng.choice([1, 77, 0, True, None, "a", 10 ** 4300, 5]), "name": lambda w: w.rng.choice(["Process-1", "ForkProcess-2:1", "a", "ProcessProcess", b"Process", None, It(w)]),
        "is_alive": truth, "poll": truth, "empty": truth, "_job": lambda w: w.rng.randrange(9), "_reader": It, "_writer": It}
RAISE = {"put": [OSError, ValueError, KeyError], "_set": [KeyError, KeyError, ValueError], "poll": [OSError, EOFError], "get": [OSError, EOFError]}


def raw_task(w):
    r = w.rng
    args = r.choice([(), (1,), (It(w), "a"), [2], It(w), (It(w),)]) if r.random() < .93 else known(w)
    kwds = r.choice([{}, {}, {"a": 1}, {"a": It(w), "b": 2}, It(w)]) if r.random() < .93 else r.choice([None, 5, {1: 2}, {"a": 1, 2: 3}, [("a", 1)], "ab"])
    f = It(w) if r.random() < .85 else m._helper_reraises_exception if r.random() < .8 else known(w)
    return (r.randrange(9), r.randrange(5), f, args, kwds)


def task(w):
    k = w.rng.random()
    return raw_task(w) if k < .8 else None if k < .93 else w.rng.choice([5, (), (1, 2), (1, 2, 3, 4, 5, 6), [1, 2, It(w), (), {}], "abcde", "ab"])


def result(w):
    k = w.rng.random()
    return (w.rng.randrange(9), w.rng.randrange(5), w.rng.choice([(True, 5), (False, R.error(w)), thing(w)])) if k < .75 else None if k < .93 else w.rng.choice([5, (), (1, 2), (1, 2, 3, 4), "abc", [1, 2, It(w)]])


def sequence(w):
    r = w.rng
    k = r.random()
    if k < .15:
        return None
    if k < .2:
        return r.choice([5, (), (It(w),), (It(w), None, 3), "ab"])
    s = [raw_task(w) for _ in range(r.randrange(4))] if r.random() < .9 else [r.choice([5, None, (1,), "ab", (), [3, 4, 5], 0, It(w), (1, It(w))]) for _ in range(r.randrange(3))]
    return (s if r.random() < .5 else tuple(s) if r.random() < .3 else It(w) if r.random() < .9 else known(w), r.choice([None, None, It(w), It(w), It(w)]) if r.random() < .95 else known(w))


def workers(w, odd=.06):
    """A list of processes; now and then something else is in it, but no text, which has a join of its own"""
    return [It(w) if w.rng.random() > odd else w.rng.choice([None, 5, True, [], (), {}, 1.5]) for _ in range(w.rng.randrange(4))]


def items(w):
    """What a user gives as an iterable"""
    r = w.rng
    k = r.random()
    return [r.choice([1, "a", None, It(w), (1, 2), R.error(w)]) for _ in range(r.randrange(7))] if k < .4 else It(w) if k < .7 else Sized(w) if k < .8 else r.choice([(1, 2, 3), "abc", b"ab", {"a": 1, "b": 2}, (), "", {}, range(3) and [0, 1, 2]]) if k < .93 else r.choice([None, 5, 1.5, True])


SELF = {"RemoteTraceback": ["tb"], "ExceptionWithTraceback": ["exc", "tb"], "MaybeEncodingError": ["exc", "value"], "_PoolCache": ["notifier"],
        "Pool": ["_pool", "_state", "_ctx", "Process", "_processes", "_inqueue", "_outqueue", "_initializer", "_initargs", "_maxtasksperchild", "_wrap_exception", "_taskqueue", "_change_notifier", "_cache", "_quick_put", "_quick_get", "_worker_handler", "_task_handler", "_result_handler", "_terminate"]}
SELF["ThreadPool"] = SELF["Pool"]
TEN = ["_ctx", "Process", "_processes", "_pool", "_inqueue", "_outqueue", "_initializer", "_initargs", "_maxtasksperchild", "_wrap_exception"]
OPS = {"mapstar": 5, "starmapstar": 4, "RemoteTraceback.__init__": 1, "RemoteTraceback.__str__": 1, "ExceptionWithTraceback.__init__": 3, "ExceptionWithTraceback.__reduce__": 1, "rebuild_exc": 2, "MaybeEncodingError.__init__": 2, "MaybeEncodingError.__str__": 2, "MaybeEncodingError.__repr__": 1,
       "worker": 16, "_helper_reraises_exception": 1, "_PoolCache.__init__": 2, "_PoolCache.__delitem__": 4, "Process": 1, "__init__": 16, "__del__": 3, "__repr__": 2, "_get_sentinels": 2, "_get_worker_sentinels": 2, "_join_exited_workers": 5, "_repopulate_pool": 1, "_repopulate_pool_static": 5, "_maintain_pool": 2,
       "_setup_queues": 2, "_check_running": 1, "apply": 1, "map": 1, "starmap": 1, "starmap_async": 1, "_guarded_task_generation": 5, "imap": 5, "imap_unordered": 5, "items": 5, "apply_async": 2, "map_async": 1, "_map_async": 7, "_wait_for_updates": 2, "_handle_workers": 6, "_handle_tasks": 14, "_handle_results": 14, "_get_tasks": 6,
       "__reduce__": 1, "close": 2, "terminate": 1, "join": 5, "_help_stuff_finish": 3, "_terminate_pool": 14, "__enter__": 1, "__exit__": 1,
       "ThreadPool.Process": 1, "ThreadPool.__init__": 1, "ThreadPool._setup_queues": 2, "ThreadPool._get_sentinels": 1, "ThreadPool._get_worker_sentinels": 1, "ThreadPool._help_stuff_finish": 3, "ThreadPool._wait_for_updates": 1}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
ONLY = [s[7:] for s in sys.argv if s.startswith("--only=")]
sys.argv = [s for s in sys.argv if not s.startswith("--only=")]
if ONLY:
    CHOICES = ONLY[0].split(",")


class World(M.World):
    """While an exception is handled each call has it in the log. muts has what may change at a call, each as a function that makes the change and tells of it."""
    muts, often, numbers = (), 0, (-1, 0, 1, 2, 3)

    def call(self, name, args=(), kw={}, give=None, exc=None):
        e = sys.exception()
        if self.muts and self.rng.random() < (self.often if name == "self._repopulate_pool" else .07):
            self.more.append(self.rng.choice(self.muts)())
        return super().call(name, args, kw if e is None else {**kw, "sys.exception()": e}, give, exc)


def new_self(w, cls):
    """An object without __init__, with most of its attributes"""
    r = w.rng
    c = CLASSES[cls]
    over = {"__module__": c.__module__}
    if cls in ("Pool", "ThreadPool"):
        over.update({"__repr__": lambda self: w.call("repr", (self,), {}, lambda w: r.choice(["<p>", "", "\xe9%s"])), "__del__": lambda self: None, "__module__": r.choice(["multiprocessing.pool", "__main__", "\xe9"]), "__qualname__": r.choice(["Pool", "A.Pool", "f.<locals>.Pool"])})
    if cls == "MaybeEncodingError":
        over["__str__"] = lambda self: w.call("str", (self,), {}, lambda w: r.choice(["m", "", "\xe9%s"]))
    e = c.__new__(type(cls, (c,), over))
    vals = {"_pool": lambda: pool_of(w), "_state": lambda: state_of(w), "_processes": lambda: r.choice([1, 2, 3, 0]), "_wrap_exception": lambda: cls == "Pool", "_maxtasksperchild": lambda: r.choice([None, 1, 5]), "_initargs": lambda: r.choice([(), (1,)]), "_initializer": lambda: r.choice([None, It(w)]), "_cache": lambda: Sized(w),
            "exc": lambda: "ValueError('m')" if cls == "MaybeEncodingError" and r.random() < .8 else askable(w) if cls == "MaybeEncodingError" else thing(w), "value": lambda: askable(w) if r.random() < .2 else r.choice(["5", "<a>", ""]), "tb": lambda: thing(w) if r.random() < .2 else r.choice(["t", ""])}
    for n in SELF[cls]:
        if r.random() < .985 or n in ("Process", "_wrap_exception"):
            v = vals.get(n, lambda: It(w) if r.random() < .985 else r.choice([None, 5, True, [], (), {}, 1.5]))()
            object.__setattr__(e, n, v)
    return e


def pool_of(w):
    l = workers(w)
    REFS.append(l)
    return l


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    cls, name = op.split(".") if "." in op else ("Pool" if hasattr(CLASSES["Pool"], op) and op not in FIRST or op == "items" else None, op)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member, w.gives, w.throws = lambda w: b"a", thing, askable, thing, None
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    vars(m).update(FIRST)
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    NS = types.SimpleNamespace
    m.threading = NS(Thread=call("threading.Thread", It), current_thread=call("threading.current_thread", It))
    m.queue = NS(SimpleQueue=call("queue.SimpleQueue", It), Empty=queue.Empty)
    m.util = NS(debug=call("util.debug"), Finalize=call("util.Finalize", It))
    m.time, m.os = NS(sleep=call("time.sleep")), NS(process_cpu_count=call("os.process_cpu_count", lambda w: r.choice([None, 0, 1, 4, 8, It(w)])))
    m.traceback = NS(format_exception=call("traceback.format_exception", lambda w: r.choice([["a\n", "b\n"], ["a"], [], ("x", "y"), ["\xe9%s"], "ab"]) if r.random() < .9 else r.choice([["a", 5], None, 5, [None], {"a": 1}])))
    m.get_context, m.wait = call("get_context", It), call("wait")
    m._helper_reraises_exception = Named("_helper_reraises_exception") if name != "_helper_reraises_exception" else FIRST[name]
    m.hasattr = lambda o, n: w.call("hasattr", (o, n), {}, lambda w: isinstance(o, Sized) if n == "__len__" else flag(w)) if isinstance(o, It) else hasattr(o, n)
    m.isinstance = lambda o, c: w.call("isinstance", (o, c), {}, flag) if isinstance(o, It) else isinstance(o, c)
    m.callable = lambda o: w.call("callable", (o,), {}, flag) if isinstance(o, It) else callable(o)
    m.type = lambda o: w.call("type", (o,)) if isinstance(o, It) else type(o)
    m.repr = lambda o: w.call("repr", (o,), {}, lambda w: r.choice(["r", "", "\xe9"])) if isinstance(o, BaseException) else repr(o)
    if op == "worker":
        m.ExceptionWithTraceback, m.MaybeEncodingError = call("ExceptionWithTraceback"), call("MaybeEncodingError", It)
    for n in ("ApplyResult", "MapResult", "IMapIterator", "IMapUnorderedIterator", "_PoolCache"):
        if op != "_PoolCache.__init__" and op != "_PoolCache.__delitem__":
            setattr(m, n, call(n, Sized if n == "_PoolCache" else It))
    m.Pool = NS(__init__=call("Pool.__init__"), _get_tasks=call("Pool._get_tasks"), _join_exited_workers=call("Pool._join_exited_workers", truth), _repopulate_pool_static=call("Pool._repopulate_pool_static"),
                **{n: Named("Pool." + n) for n in ("_handle_workers", "_handle_tasks", "_handle_results")})
    fake = NS(**{n: call("cls." + n, g) for n, g in {"_maintain_pool": thing, "_wait_for_updates": thing, "_help_stuff_finish": thing, "_get_worker_sentinels": lambda w: [It(w) for _ in range(r.randrange(3))] if r.random() < .9 else askable(w)}.items()})
    e = new_self(w, cls) if cls in SELF and op != "_PoolCache.__init__" else None
    d = vars(CLASSES[cls]).get(name) if cls else FIRST[name]
    plain = d.__func__ if isinstance(d, (staticmethod, classmethod)) else d
    f = plain.__get__(e) if e is not None and not isinstance(d, (staticmethod, classmethod)) and d is not None else plain
    if e is not None and cls in ("Pool", "ThreadPool"):
        for n in ("_repopulate_pool", "_setup_queues", "_check_running", "apply_async", "_map_async", "_guarded_task_generation", "_repopulate_pool_static", "_terminate_pool", "terminate", "_get_sentinels"):
            if n != name:
                vars(e)[n] = Named("self._terminate_pool") if n == "_terminate_pool" else call("self." + n, It if n in ("apply_async", "_map_async") else thing, [OSError, ValueError, KeyboardInterrupt] if n == "_repopulate_pool" else None)
    a, kw, short = [], {}, []

    def opt(**vs):
        """Arguments with a default, given by name or left out"""
        for n, v in vs.items():
            if r.random() < .6:
                kw[n] = v()
            short.append([kw[n]] if n in kw else None)
    any_, obj = lambda: thing(w), lambda: It(w)
    chunk = lambda: r.choice([None, 1, 2, 3, 0, -1, 1.5, 0.5, -0.0, 1.0, True, False, "a", -10 ** 4300, -10 ** 20, 1e-7, float("inf"), float("nan"), It(w), None, None])
    pl = lambda: pool_of(w)
    runs = None
    if name == "mapstar":
        n = r.randrange(1, 4)
        a = [r.choice([tuple, list])([It(w) if r.random() < .93 else known(w), *(items(w) for _ in range(n))])] if r.random() < .9 else [It(w) if r.random() < .5 else r.choice([(), (1,), 5, None, "ab"])]
        w.throws = [ValueError, StopIteration]
    elif name == "starmapstar":
        w.member = lambda w: r.choice([(1, 2), [It(w)], (), It(w), 5, "ab"])
        plainly = lambda x: [y for y in x if not isinstance(y, BaseException)] if type(x) is list else x  # an exception as a value is asked for its iterator, a limit of the entry
        a = [(It(w) if r.random() < .93 else known(w), [w.member(w) for _ in range(r.randrange(4))] if r.random() < .6 else plainly(items(w)))] if r.random() < .93 else [r.choice([(), (1,), None, 5, [It(w), [(1,)]], (It(w), [(1,), ()], 3)])]
        w.throws = [ValueError, StopIteration]
    elif op == "RemoteTraceback.__init__":
        a = [any_()]
    elif op == "ExceptionWithTraceback.__init__":
        a = [R.error(w) if r.random() < .7 else any_(), Named("traceback") if r.random() < .7 else any_()]
    elif op == "rebuild_exc":
        a = [It(w) if r.random() < .5 else Noted("m") if r.random() < .8 else r.choice([None, 5, "a", (), [], 1.5]), any_()]
    elif op == "MaybeEncodingError.__init__":
        a = [R.error(w) if r.random() < .7 else any_(), any_()]
    elif op == "_helper_reraises_exception":
        a = [R.error(w) if r.random() < .8 else r.choice([None, 5, "a", (), [["ValueError"], "m"]])]
    elif op == "worker":
        w.gives = lambda w: task(w) if w.script and w.log[-1][0] == "call" and len(w.log[-1][1]) == 1 else thing(w)
        w.throws = [EOFError, OSError, ValueError, ValueError, Exception, KeyboardInterrupt]
        a = [It(w), It(w)] if r.random() < .97 else [r.choice([None, 5, True, [], (), 1.5]), It(w)]
        opt(initializer=lambda: r.choice([None, It(w), It(w)]) if r.random() < .95 else known(w), initargs=lambda: r.choice([(), (1,), [2, It(w)], It(w)]) if r.random() < .95 else known(w), maxtasks=lambda: r.choice([None, 1, 2, 3, 1, 2]) if r.random() < .85 else r.choice([0, -1, True, False, 1.5, "a", It(w), 10 ** 4300]), wrap_exception=lambda: r.choice([True, True, False, None, 0, 1, "", "a", (), bytearray()]))  # no object, a limit of the entry
    elif op == "_PoolCache.__init__":
        runs = [It(w), {"a": 1}][:r.randrange(3)], {k: thing(w) for k in r.sample(["b", "self", "\xe9"], r.randrange(3))}
        opt(notifier=any_)
    elif op == "_PoolCache.__delitem__":
        for k in r.sample([0, 1, 2, "a", None, 5], r.choice([1, 1, 1, 2, 3, 0])):
            dict.__setitem__(e, k, 5)
        REFS.append(e)
        a = [r.choice([*dict(e)] * 5 + [0, 1, True, "a", 1.0, [], {}])]
    elif name == "Process":
        runs = [1, It(w), "a"][:r.randrange(4)], {k: thing(w) for k in r.sample(["target", "args", "ctx_", "group"], r.randrange(3))}
        a = [It(w) if r.random() < .9 or cls == "ThreadPool" else known(w)]
        f = plain
    elif op == "ThreadPool.__init__":
        opt(processes=any_, initializer=any_, initargs=any_)
    elif op == "__init__":
        opt(processes=lambda: r.choice([None, 1, 2, 4, 1, 0, -1, True, 1.5, 0.5, "a", It(w)]), initializer=lambda: r.choice([None, It(w), It(w), It(w)]) if r.random() < .93 else known(w), initargs=any_, maxtasksperchild=lambda: r.choice([None, 1, 5, 1, 5, 0, -1, True, False, 1.5, "a", It(w)]), context=lambda: r.choice([None, It(w), It(w), It(w), 0]))
        w.often = .6
    elif op == "__del__":
        opt(_warn=obj, RUN=lambda: r.choice(["RUN", "CLOSE", None, 5]))
    elif name in ("_get_worker_sentinels", "_join_exited_workers"):
        a = [pl()]
    elif name in ("_repopulate_pool_static", "_maintain_pool"):
        w.gives = askable
        a = [It(w), It(w), r.choice([0, 1, 2, 3, 4, 4, 3, True, -1]) if r.random() < .93 else r.choice([It(w), 1.5, None, "a"]), pl(), *(thing(w) for _ in range(6))]
    elif name == "apply":
        a = [any_()]
        opt(args=any_, kwds=any_)
    elif name in ("map", "starmap"):
        a = [any_(), any_()]
        opt(chunksize=any_)
    elif name in ("map_async", "starmap_async"):
        a = [any_(), any_()]
        opt(chunksize=any_, callback=any_, error_callback=any_)
    elif name in ("imap", "imap_unordered"):
        a = [any_(), any_()]
        opt(chunksize=lambda: chunk() or 2)
    elif name == "apply_async":
        a = [any_()]
        opt(args=any_, kwds=any_, callback=any_, error_callback=any_)
    elif name == "_map_async":
        a = [any_(), items(w), m.mapstar if r.random() < .5 else m.starmapstar]
        opt(chunksize=chunk, callback=any_, error_callback=any_)
    elif name == "_guarded_task_generation":
        a = [r.randrange(9), any_(), items(w)]
    elif name == "_get_tasks":
        w.numbers = -1, 0, 1, 2, 3, 1, 2, 3, -2, -7, -2 ** 63, -2 ** 63 - 1, 2 ** 63
        a = [any_(), items(w), r.choice([1, 2, 3, 1, 2, 3, 2, 0]) if r.random() < .85 else r.choice([None, True, -1, -2, -5, -2 ** 63, -2 ** 63 - 1, 2 ** 63, 2 ** 63 - 1, 1.5, "a", It(w), It(w), It(w), 10 ** 4300])]
    elif name == "items":
        w.member = lambda w: items(w)
    elif op == "_wait_for_updates":
        a = [any_(), It(w)]
        opt(timeout=any_)
    elif name == "_wait_for_updates":
        a, f = [any_(), any_(), any_()], plain.__get__(e)
    elif name == "_handle_workers":
        a = [Sized(w) if r.random() < .8 else r.choice([{}, {1: 2}]), It(w), *(thing(w) for _ in range(10)), [It(w), It(w)] if r.random() < .8 else askable(w), It(w)]
    elif name == "_handle_tasks":
        w.gives = lambda w: sequence(w) if len(w.log[-1][1]) == 1 else thing(w)
        w.throws = [OSError, ValueError, Exception, StopIteration, KeyboardInterrupt]
        w.member = lambda w: raw_task(w)
        a = [It(w), It(w), It(w), pl(), It(w)] if r.random() < .96 else [r.choice([None, 5, True, [], (), 1.5, It(w)]), known(w), It(w), pl(), It(w)]
    elif name == "_handle_results":
        w.gives, w.throws = result, [OSError, EOFError, ValueError]
        a = [It(w), It(w), Sized(w)]
    elif name == "_help_stuff_finish":
        a = [It(w), It(w), r.choice([0, 1, 2, 3, True, -1]) if r.random() < .9 else thing(w) if cls == "Pool" else r.choice([It(w), None, 1.5])]
        if cls == "ThreadPool":
            w.ends = .5
    elif name == "_terminate_pool":
        hs = [It(w), It(w), It(w)]
        m.threading.current_thread = call("threading.current_thread", lambda w: r.choice([It(w), It(w), It(w), *hs]))
        a = [It(w), It(w), It(w), pl(), It(w), *hs, Sized(w)]
    elif name == "__exit__":
        a = [None, None, None] if r.random() < .4 else [any_(), any_(), any_()]
    if isinstance(d, classmethod):
        f = lambda *x, **k: plain(fake, *x, **k)
    given, left = [val(x) for x in a], [None if x is None else [val(x[0])] for x in short]
    if runs is not None:
        given += [val(runs[0]), val(runs[1])]
    if op == "_PoolCache.__init__":
        base = type("dict", (), {"__init__": lambda self, /, *x, **k: w.call("dict.__init__", (self, *x), k)})
        fresh = type("_PoolCache", (base,), {})
        e = object.__new__(fresh)
        fresh.own = True
        g = types.FunctionType(plain.__code__, plain.__globals__, plain.__name__, plain.__defaults__, (types.CellType(fresh),))
        g.__kwdefaults__ = plain.__kwdefaults__
        f = lambda *x, **k: g(e, *x, **k)
    names = ["self." + n for n in SELF.get(cls, [])] + (["self.args"] if cls == "MaybeEncodingError" else [])
    holds = lambda x: R.holds(x) if isinstance(x, dict) else [val(v) for v in x]
    have = lambda n: (e.args,) if n == "args" else (vars(e)[n],) if e is not None and n in vars(e) else None
    if op == "__init__":
        for n in ("_pool", "_state"):
            vars(e).pop(n, None)
        REFS.clear()
    attrs = [["object %d" % i, holds(x)] for i, x in enumerate(REFS)] + [["the next object", {"i": len(REFS)}], ["self is", [{"m": "the object"}, {"i": 0}]]]
    attrs += [[n, val(have(n[5:])[0])] for n in names if have(n[5:])]
    if cls:
        c = type(e)
        attrs += [["self.__class__.__name__", c.__name__], ["self.__class__.__module__", val(c.__module__)], ["self.__class__.__qualname__", c.__qualname__]]

    def change_self():
        n = r.choice([n for n in SELF[cls] if n not in ("Process", "_wrap_exception", "_pool")] or ["tb"])
        v = {"_state": state_of, "_processes": count, "_cache": Sized}.get(n, It)(w)
        object.__setattr__(e, n, v)
        return ["self." + n, val(v)]

    def change_pool():
        l = next(x for x in REFS if type(x) is list)
        l[:] = workers(w, 0)
        return ["object %d" % next(i for i, x in enumerate(REFS) if x is l), holds(l)]
    if cls in ("Pool", "ThreadPool"):
        w.muts = [change_self] * 2 + ([change_pool] * (1 if op != "__init__" else 6) if any(type(x) is list for x in REFS) or op == "__init__" else [])
    elif cls in ("MaybeEncodingError", "ExceptionWithTraceback"):
        w.muts = [change_self]
    attrs += w.more
    w.more = []
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = bad, False, True
    asked = w.call

    def find():
        x = vars(e).get("_pool") if op == "__init__" else None
        if type(x) is list and not any(x is y for y in REFS):
            REFS.append(x)

    def calls(*z, **k):
        find()
        return asked(*z, **k)
    w.call = calls
    missing = None
    turns = r.randrange(1, 7)
    if op == "ThreadPool.Process":  # the import statement asks the __import__ of the builtins of the function
        def imports(n, g, l, names, level):
            return NS(**{x: w.call("import", (n, x), {}, It, [ImportError]) for x in names})
        f = types.FunctionType(plain.__code__, {"__builtins__": {"__import__": imports}, "__name__": m.__name__, "__package__": m.__package__})
    if name in ("_guarded_task_generation", "_get_tasks", "items"):
        given.append({"i": turns})
    sys.set_int_max_str_digits(4300)
    try:
        if name in ("_guarded_task_generation", "_get_tasks", "items"):
            if name == "items":
                src = It(w)
                w.more.clear()
                w.bad, was, muts, w.muts = 0, w.bad, w.muts, ()
                g = genexp(src)
                w.bad, w.muts = was, muts
                w.more.clear()
                given.insert(0, val(src.taken))
                del w.log[:], w.script[:]
            else:
                g = f(*a)
            x = []
            for _ in range(turns):
                try:
                    x.append((next(g),))
                except StopIteration:
                    x.append(None)
        else:
            x = f(*a, *(runs[0] if runs else ()), **kw, **(runs[1] if runs else {}))
        find()
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        sys.set_int_max_str_digits(0)
        if type(y) is KeyError and y.args and not hasattr(y, "known"):
            missing = [val(y.args[0])]
        res = ["exc", [k.__name__ for k in type(y).__mro__], "" if missing else val(str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    find()
    after = [[val(have(n[5:])[0])] if have(n[5:]) else None for n in names] + [[holds(x)] for x in REFS] + [missing]
    return {"mod": "textlibs", "fn": "mp.work", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": [*names, *("object %d" % i for i in range(len(REFS))), "the missing key"], "_py": [res, w.log, after]}


def genexp(src):
    """The generator that imap gives, over src: its own code, taken out of imap"""
    code = next(c for c in CLASSES["Pool"].imap.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == "<genexpr>")
    return types.FunctionType(code, vars(m))(src)


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
