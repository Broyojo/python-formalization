"""Differential test of Lib/asyncio/events.py, the Python versions of the functions that C has too.

    python3 difftest/textlibs_aioevents.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiotransports.py. self, the loop, the context, the policy and the objects among the arguments write down what is asked of them; there is no event loop, no lock and no thread, and nothing is waited for.
"""

import asyncio.events as M
import inspect
import sys

import common
import textlibs_aiotransports as A
from textlibs_aiotransports import BAD, C, F, T, U, X, boolish, flt, known, meth, r_, some
from textlibs_mpprocess import Mod, NS, Named, Patch, Text

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
EXIT = [*BAD, SystemExit, StopIteration, NotImplementedError, M.format_helpers.sys.modules["asyncio"].CancelledError]
T.VALUES[type(NotImplemented)] = lambda x: {"m": "NotImplemented"}
T.VALUES[type] = lambda x: {"m": x.__name__}
REAL_HASH = hash


class Coro:
    """A coroutine that a call gave and that nobody runs"""


T.VALUES[Coro] = lambda x: {"m": "coroutine " + x.name}


class Seen:
    """`self.__class__` in a body is a call too."""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


class SelfH(Seen, A.Me, M.Handle):
    pass


class SelfS(Seen, A.Me, M._ThreadSafeHandle):
    pass


class SelfT(Seen, A.Me, M.TimerHandle):
    pass


class Aw(X):
    """What is awaited: it ends at once, with a value or an exception. A coroutine cannot raise StopIteration."""

    def __await__(self):
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        try:
            return self.w.call("await", (self,), {}, some, [e for e in EXIT if e is not StopIteration])
        finally:
            U.P.EXC[:] = old
        yield


class OwnLock(Named):
    """The lock of the module, known by its name"""
    __enter__, __exit__ = T.Lock.__enter__, T.Lock.__exit__


class Stack(C.Dict):
    """A list of frames, or a frame"""


for c in (SelfH, SelfS, SelfT, Aw, Stack):
    c.__name__ = c.__qualname__ = "AnObject"


def one(w, n, make):
    """An object that a world has once"""
    if n not in w.__dict__:
        w.__dict__[n] = make(w)
    return w.__dict__[n]


awaitable = lambda w: Aw(w) if w.rng.random() < .95 else w.rng.choice([None, 5, "a", (), known([1]), known({}), flt(w, 1.0), b"a"])
nan = lambda w: one(w, "nan_", lambda w: flt(w, float("nan")))
when = r_(*[lambda w: flt(w, w.rng.choice([0.0, 1.5, 100.25, -0.0, 1e308, float("inf"), 2.0]))] * 8, 0, 1, 2, True, 10 ** 5000, 2 ** 53 + 1, nan, A.Size, "a", "b", None)
when1 = lambda w: when(w) if w.rng.random() < .96 else w.rng.choice([(1,), b"a", known({})])
when2 = lambda w: when(w) if w.rng.random() < .96 else w.rng.choice([known([1]), "b"])
shared = lambda w: one(w, "shared_", X)
callback = lambda w: shared(w) if w.rng.random() < .8 else w.rng.choice([None, X(w), 5])
part = r_(1, 2, True, "a", None, shared, X, (1, 2), (1, 3), (), ("a", (None,)), b"x", bytearray(b"x"), nan, lambda w: flt(w, 1.0), lambda w: (shared(w), 1), "")
args = lambda w: () if w.rng.random() < .3 else tuple(part(w) for _ in range(w.rng.choice([1, 1, 1, 2, 2, 3]))) if w.rng.random() < .9 else w.rng.choice([None, 5, "ab", known([1, 2]), A.Rows(w, some), flt(w, 1.0), b"ab"])
run_args = lambda w: args(w) if w.rng.random() < .95 else A.Rows(w, some)
place = lambda w: w.rng.choice([("f.py", 12), ("é", 0, "g"), Stack(w, {}, r_("f.py", 7, None, X)), (), ("a",), None, "ab", 5, (None, flt(w, 1.0)), known(["f", 3])]) if w.rng.random() < .3 else w.rng.choice([("f.py", 12), Stack(w, {}, r_("f.py", 7))])
trace = lambda w: None if w.rng.random() < .5 else Stack(w, {}, place) if w.rng.random() < .93 else w.rng.choice([0, "", (), known([]), 5, True, "ab", (("f.py", 1), ("g.py", 2))])
debug = r_(True, False, False, boolish)
loop = lambda w: X(w, {"get_debug": meth(debug, [NotImplementedError]), "call_exception_handler": meth(some, EXIT), "_timer_handle_cancelled": meth(some, [NotImplementedError])}) if w.rng.random() < .97 else None
context = lambda w: X(w, {"run": meth(some, EXIT)}) if w.rng.random() < .98 else None
info = lambda w: w.rng.choice([known([w.rng.choice(["Handle", "cancelled", "f()", "é"]) for _ in range(w.rng.randrange(4))]), A.Rows(w, lambda w: w.rng.choice(["Handle", "cancelled", "f()", None]))]) if w.rng.random() < .8 else w.rng.choice([None, "ab", (), ("a", 5), ("a", "b", None), 5, known(["a", X(w)][:1]), b"a"])
klass = lambda w: X(w, {"__name__": r_(*["Handle", "TimerHandle", "é"] * 3, Text("H"), None, X)})
ME = {"_context": context, "_loop": loop, "_callback": callback, "_args": run_args, "_cancelled": r_(False, False, False, True, True, boolish), "_repr": r_(None, None, "<Handle>", X, ""), "_source_traceback": trace, "__class__": klass, "_when": when1,
      "_scheduled": boolish, "_repr_info": meth(info, [ValueError]), "_lock": lambda w: T.Lock(w) if w.rng.random() < .97 else None, "__eq__": meth(r_(True, False, NotImplemented, X), [TypeError])}
one_side = lambda w: () if type(x := args(w)) not in (tuple, type(None), int, str, bytes, A.Rows) and not isinstance(x, float) else x      # two lists by value are outside of the entry
OTHER = {**ME, "_when": when2, "_args": one_side, "_callback": callback}
ALL = {"_event_loop_policy": lambda w: None if w.rng.random() < .4 else X(w)}


def importing(w):
    real = __import__

    def f(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        assert level == 1
        return NS(**{names[0]: w.call("import", (n, tuple(names)), {}, X, [ImportError])})
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    policy = lambda w: X(w, {n: meth(some, [NotImplementedError, RuntimeError]) for n in ("get_event_loop", "set_event_loop", "new_event_loop")})

    def hash_(v):
        try:
            REAL_HASH(v)
        except TypeError:
            raise TypeError(f"unhashable type: '{type(v).__name__}'") if type(v) is not tuple else sys.exception()
        return w.call("hash", (v,), {}, r_(5, -7, 0), [TypeError])
    return Patch(*[(M, n, v) for n, v in {
        "contextvars": NS(copy_context=fn("contextvars.copy_context", context)), "sys": sys_mod(w, fn), "os": NS(getpid=fn("os.getpid", pid)), "signal": NS(set_wakeup_fd=fn("signal.set_wakeup_fd", -1, [ValueError])),
        "threading": NS(RLock=fn("threading.RLock", lambda w: T.Lock(w)), current_thread=fn("threading.current_thread", lambda w: X(w, {"name": r_("MainThread", "Thread-1", "é'", Text("T"), None, (), (1,), (1, 2), X, 10 ** 5000)}))),
        "warnings": NS(_deprecated=fn("warnings._deprecated", None, [DeprecationWarning, RuntimeError])), "format_helpers": NS(extract_stack=fn("format_helpers.extract_stack", trace), _format_callback_source=fn("format_helpers._format_callback_source", r_(*["f()", "g('é') at f.py:3"] * 5, None, X, 5), EXIT)),
        "isinstance": fn("isinstance", r_(*[True] * 9, False, boolish)), "type": fn("type", klass), "hash": hash_, "_lock": OwnLock(w, "_lock"), "_running_loop": Named(w, "_running_loop", {"loop_pid": pair}),
        "_get_running_loop": fn("_get_running_loop", r_(None, None, X, X, 0)), "_set_running_loop": fn("_set_running_loop", None), "_init_event_loop_policy": fn("_init_event_loop_policy", None), "_get_event_loop_policy": fn("_get_event_loop_policy", policy),
        "_set_event_loop_policy": fn("_set_event_loop_policy", None, [TypeError]), "_BaseDefaultEventLoopPolicy": NS(_Local=fn("_BaseDefaultEventLoopPolicy._Local", X))}.items()], (__import__("builtins"), "__import__", importing(w)))


pid = r_(*[100] * 9, 101, None, X)
pair = lambda w: (w.rng.choice([X(w), X(w), X(w), None, 0]), w.rng.choice([100, 100, 100, 101, None, X(w), True, 100.0 and flt(w, 100.0)])) if w.rng.random() < .93 else w.rng.choice([(None, None), None, 5, (), (1,), (1, 2, 3), "ab", "abc", known([None, 5])])


def sys_mod(w, fn):
    m = Mod(w, "sys", {"platform": r_("linux", "darwin", "win32", "win32", Text("win32"), None, X)})
    m.__dict__["held"] = {"_getframe": fn("sys._getframe", X, [ValueError])}
    return m


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op whose global is set before and read behind"""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        w.op = name
        new = {n: g(w) for n, g in ALL.items()}
        fixed, holder, names, run, *_ = made(w)
        if w.rng.random() < .3:
            w.sets = [(M, "events.", [lambda w, n=n: (n, ALL[n](w)) for n in ALL])]
        old = {n: getattr(M, n) for n in ALL}

        def start():
            for n, v in new.items():
                setattr(M, n, v)
            return run()

        def back():
            for n, v in old.items():
                setattr(M, n, v)
        w.after = [*w.after, back]
        return fixed, holder, names, start, [["events." + n, U.val(v)] for n, v in new.items()], [("events.", M, n) for n in ALL]
    F.OPS[name] = run_op


opt = lambda **k: {"left": tuple(k), "some": k}
own = lambda cls: lambda w, gives={}: cls(w, ME)
H, S, TI = own(SelfH), own(SelfS), own(SelfT)
free = {"self_": None}


def finished(c, awaited):
    """A coroutine, given as it is or run to its end"""
    assert inspect.iscoroutine(c)
    if not awaited:
        c.close()
        x = Coro()
        x.name = c.__qualname__
        return x
    try:
        c.send(None)
    except StopIteration as e:
        return e.value
    finally:
        c.close()
    raise AssertionError("not at its end")


# ---- the bodies that only raise
STUBS = [(c, n) for c in (M.AbstractServer, M.AbstractEventLoop, M._AbstractEventLoopPolicy) for n, f in vars(c).items() if inspect.isfunction(f) and n not in ("__aenter__", "__aexit__", "call_soon")]


def stub_case(w):
    r = w.rng
    c, n = r.choice(STUBS)
    f = getattr(c, n)
    ps = list(inspect.signature(f).parameters.values())
    a, k, by_place = [], {}, True
    for p in ps:
        if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD):
            if p.default is not p.empty and r.random() < .5:
                by_place = False
            elif by_place and (r.random() < .7 or p.name == "self"):
                a.append(some(w))
            else:
                by_place = False
                k[p.name] = some(w)
        elif p.kind == p.VAR_POSITIONAL:
            if len(a) == sum(q.kind == q.POSITIONAL_OR_KEYWORD for q in ps):
                a += [some(w) for _ in range(r.randrange(3))]
        elif p.kind == p.KEYWORD_ONLY:
            if r.random() < .4:
                k[p.name] = some(w)
        elif r.random() < .4:
            k[r.choice(["zz", "é"])] = some(w)
    return f"{c.__name__}.{n}", inspect.iscoroutinefunction(f) and r.random() < .6, tuple(a), k


def stub(name, awaited, a, k):
    c, n = name.split(".")
    f = getattr(getattr(M, c), n)
    r = f(*a, **k)
    return finished(r, awaited)


fun("aevStub", stub, weight=12, **free)
made_stub = F.OPS["aevStub"]


def op_stub(w):
    name, awaited, a, k = stub_case(w)
    ORDER = iter([lambda w: name, lambda w: awaited, lambda w: a, lambda w: known(k)])
    F.op("aevStub", stub, *ORDER, self_=None, outside=out, weight=12)
    run = F.OPS["aevStub"]
    F.OPS["aevStub"] = U.OPS["aevStub"] = op_stub
    return run(w)


F.OPS["aevStub"] = op_stub
truly = r_(True, True, True, False)
server = lambda w, gives={}: X(w, {"close": meth(some, BAD), "wait_closed": meth(awaitable, BAD)})
fun("aevEnter", lambda o, b: finished(M.AbstractServer.__aenter__(o), b), truly, self_=server)
fun("aevExit", lambda o, b, l: finished(M.AbstractServer.__aexit__(o, *l), b), truly, r_((), (None, None, None), lambda w: (X(w), X(w), None)), self_=server, weight=3)
fun("aevCallSoon", lambda o, f, l, *c, **k: M.AbstractEventLoop.call_soon(o, f, *l, **{"context": x for x in c}, **k), some, lambda w: tuple(some(w) for _ in range(w.rng.randrange(4))), self_=lambda w, gives={}: X(w, {"call_later": meth(some, [NotImplementedError])}), weight=2, **opt(context=r_(None, X)))

# ---- the policy and the functions of the module
P = M._BaseDefaultEventLoopPolicy
local = lambda w: X(w, {"_loop": r_(None, X, X, 0)}) if w.rng.random() < .97 else None
pol = lambda w, gives={}: X(w, {"_Local": meth(X, [RuntimeError]), "_local": local, "_loop_factory": meth(some, [NotImplementedError]) if w.rng.random() < .8 else None})
fun("aevPolicyInit", P.__init__, self_=pol)
fun("aevPolicyGet", P.get_event_loop, self_=pol, weight=4)
fun("aevPolicySet", P.set_event_loop, r_(None, X, X, X, 5, "a", ()), self_=pol, weight=3)
fun("aevPolicyNew", P.new_event_loop, self_=pol)
fun("aevRunningLoop", M._py_get_running_loop, **free)
fun("aevGetRunning", M._py__get_running_loop, weight=4, **free)
fun("aevSetRunning", M._py__set_running_loop, some, **free)
fun("aevInitPolicy", M._init_event_loop_policy, weight=4, **free)
fun("aevGetPolicy", M._get_event_loop_policy, weight=2, **free)
fun("aevGetPolicyOld", M.get_event_loop_policy, **free)
fun("aevSetPolicy", M._set_event_loop_policy, r_(None, X, X, X, 5, "a", ()), weight=3, **free)
fun("aevSetPolicyOld", M.set_event_loop_policy, some, **free)
fun("aevGetLoop", M._py_get_event_loop, weight=2, **free)
fun("aevSetLoop", M.set_event_loop, some, **free)
fun("aevNewLoop", M.new_event_loop, **free)
fun("aevOnFork", M.on_fork, weight=2, **free)

# ---- Handle and its two subclasses
ctx = opt(context=r_(None, X, 0))
fun("aevHandleInit", M.Handle.__init__, some, args, loop, self_=H, weight=3, **ctx)
fun("aevHandleInfo", M.Handle._repr_info, self_=H, weight=9)
fun("aevHandleRepr", M.Handle.__repr__, self_=H, weight=5)
fun("aevHandleContext", M.Handle.get_context, self_=H, weight=.5)
fun("aevHandleCancel", M.Handle.cancel, self_=H, weight=3)
fun("aevHandleCancelled", M.Handle.cancelled, self_=H, weight=.5)
fun("aevHandleRun", M.Handle._run, self_=H, weight=12, bad=(0, 0, .1, .3, .3))
fun("aevSafeInit", M._ThreadSafeHandle.__init__, some, args, loop, self_=S, weight=2, **ctx)
fun("aevSafeCancel", M._ThreadSafeHandle.cancel, self_=S, weight=3)
fun("aevSafeCancelled", M._ThreadSafeHandle.cancelled, self_=S)
fun("aevSafeRun", M._ThreadSafeHandle._run, self_=S, weight=5, bad=(0, 0, .1, .3, .3))
fun("aevTimerInit", M.TimerHandle.__init__, when, some, args, loop, self_=TI, weight=4, **ctx)
fun("aevTimerInfo", M.TimerHandle._repr_info, self_=TI, weight=9)
fun("aevTimerHash", M.TimerHandle.__hash__, self_=TI, weight=2)
other = lambda w: SelfT(w, OTHER) if w.rng.random() < .97 else w.rng.choice([None, 5, "a"])
for n, f in dict(Lt=M.TimerHandle.__lt__, Le=M.TimerHandle.__le__, Gt=M.TimerHandle.__gt__, Ge=M.TimerHandle.__ge__).items():
    fun("aevTimer" + n, f, other, self_=TI, weight=3)
fun("aevTimerEq", M.TimerHandle.__eq__, other, self_=TI, weight=16, bad=(0, 0, 0, .03))
fun("aevTimerCancel", M.TimerHandle.cancel, self_=TI, weight=3)
fun("aevTimerWhen", M.TimerHandle.when, self_=TI, weight=.5)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
