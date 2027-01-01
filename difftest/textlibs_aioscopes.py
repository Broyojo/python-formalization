"""Differential test of Lib/asyncio/timeouts.py, taskgroups.py and runners.py.

    python3 difftest/textlibs_aioscopes.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioevents.py. self, the loop, the tasks, the futures, the sets of tasks and the lists of errors write down what is asked of them; there is no event loop, no task, no signal and no thread, and nothing is waited for.
"""

import asyncio
import asyncio.runners as RN
import asyncio.taskgroups as TG
import asyncio.timeouts as TM
import sys
import types

import common
import textlibs_aioevents as E
import textlibs_aiotransports as A
from textlibs_aioevents import Aw, finished
from textlibs_aiotransports import BAD, C, F, T, U, X, boolish, flt, known, meth, r_, some
from textlibs_mpprocess import NS, Named, Patch, Text

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"signal.signal": .4, "run_until_complete": .4}
CANCEL = asyncio.CancelledError
EXIT = [*BAD, SystemExit, StopIteration, NotImplementedError, CANCEL]
FILES = {m.__file__ for m in (RN, TG, TM)}
for k in (TM._State, RN._State):
    T.VALUES[k] = lambda x: {"m": "_State." + x.name}


def held(f):
    """A function that a body made, with what it holds on to"""
    assert f.__code__.co_filename in FILES
    return [{"m": f.__name__}, *[U.val(c.cell_contents) for c in f.__closure__ or ()]]


COROS = {}


def coroutine(c):
    """A coroutine that a body made and that nobody runs, with its argument"""
    if id(c) not in COROS:
        COROS[id(c)] = c, [{"m": "coroutine " + c.__name__}, U.val(c.cr_frame.f_locals["awaitable"])]
        c.close()
    return COROS[id(c)][1]


T.VALUES[types.FunctionType], T.VALUES[types.CoroutineType] = held, coroutine


def inner(f, name):
    """A function that the body of f makes and that holds on to nothing"""
    code = next(c for c in f.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == name)
    assert not code.co_freevars
    return types.FunctionType(code, f.__globals__)


class SelfT(A.Me, TM.Timeout):
    pass


class SelfG(A.Me, TG.TaskGroup):
    pass


class SelfR(A.Me, RN.Runner):
    pass


class Exc(X, Exception):
    """An exception that is asked for its __context__"""


class Bag(A.Rows):
    """The set of the tasks, or the list of the errors"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 1, 1, 2, 3), [TypeError])

    def __bool__(self):
        """A set that was empty is seldom full again."""
        w = self.w
        b = w.call("bool", (self,), {}, r_(False, False, False, False, True) if w.__dict__.get("empty") else r_(True, False))
        w.empty = not b
        return b


class Fut(Aw):
    """What is awaited and is often cancelled meanwhile"""

    def __await__(self):
        w, old = self.w, list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        bad, w.bad = w.bad, w.rng.choice([0, .4, .8])
        try:
            return w.call("await", (self,), {}, some, [CANCEL, CANCEL, CANCEL, CANCEL, OSError, KeyboardInterrupt])
        finally:
            U.P.EXC[:], w.bad = old, bad
        yield


class Run(T.Lock):
    """A runner in `with`"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, lambda w: X(w, {"run": meth(some, EXIT)}) if w.rng.random() < .97 else None)
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, r_(None, None, None, None, True, X), [RuntimeError])


for c in (SelfT, SelfG, SelfR, Exc, Bag, Fut, Run):
    c.__name__ = c.__qualname__ = "AnObject"
name_exc = r_("", "m", "é")
an_exception = lambda w: w.rng.choice([CANCEL, CANCEL, OSError, ValueError, RuntimeError, KeyboardInterrupt, TimeoutError, EOFError, GeneratorExit, SystemExit])(name_exc(w))
raised = lambda w: an_exception(w) if w.rng.random() < .97 else w.rng.choice([None, 5, X(w)])
nan = lambda w: flt(w, float("nan"))
when = r_(*[lambda w: flt(w, w.rng.choice([0.0, 1.5, 100.25, 100.0, 1e308, float("inf"), 2.0]))] * 9, 0, 1, 100, 101, True, 10 ** 5000, nan, A.Size, "a", None, None, None, None, (1,), lambda w: known([1]))
clock = lambda w: flt(w, w.rng.choice([100.0, 100.0, 1.5, 0.0])) if w.rng.random() < .9 else w.rng.choice([100, A.Size(w), None, "b", nan(w)])
count = r_(0, 0, 0, 0, 1, 1, 2, 3, A.Size, None, True, lambda w: flt(w, 0.0))
USUAL = {"atmMove": ["ENTERED"], "atmRepr": ["ENTERED"], "atmFire": ["ENTERED"], "atmEnter": ["CREATED"], "atmExit": ["ENTERED", "EXPIRING", "EXPIRING", "EXPIRING"], "arnClose": ["INITIALIZED"], "arnLazy": ["CREATED"]}


def state(S):
    """Mostly one in which the method goes on; a state may change between two looks at it."""
    def f(w):
        u = USUAL.get(w.op)
        if u and "state" not in w.__dict__:
            w.state = w.rng.choice(u)
        x = w.rng.random()
        return S[w.state] if u and x < .8 else w.rng.choice(list(S)) if x < .97 else w.rng.choice([X(w), None, "created"])
    return f


usual = lambda v, n, odd: lambda w: v if w.op == n and w.rng.random() < .85 else odd(w)
task = lambda w: X(w, {"cancelling": meth(count, [RuntimeError]), "uncancel": meth(count, [RuntimeError]) if w.rng.random() < .97 else (lambda w: None), "cancel": meth(boolish, EXIT), "done": meth(r_(True, False, False, boolish), [RuntimeError]), "cancelled": meth(r_(True, False, False, False, boolish), [RuntimeError]),
      "exception": meth(lambda w: None if w.rng.random() < .3 else raised(w), EXIT), "add_done_callback": meth(None, [RuntimeError]), "close": meth(None, [RuntimeError])})
maybe_task = lambda w: task(w) if w.rng.random() < .93 else None
timer = lambda w: X(w, {"cancel": meth(None, [RuntimeError])})
future = lambda w: Fut(w, {"done": meth(boolish, [ValueError]), "set_result": meth(some, EXIT)}) if w.rng.random() < .97 else w.rng.choice([None, 5, "a"])
awaited = lambda w: Fut(w) if w.rng.random() < .97 else w.rng.choice([None, 5, "a", ()])
loop = lambda w: X(w, {"time": meth(clock, [RuntimeError]), "call_soon": meth(timer, [RuntimeError]), "call_at": meth(timer, [TypeError]), "create_future": meth(future, [RuntimeError]), "create_task": meth(task, [TypeError, RuntimeError]), "call_exception_handler": meth(some, EXIT),
      "run_until_complete": meth(some, [CANCEL, CANCEL, CANCEL, *EXIT]), "shutdown_asyncgens": meth(some, EXIT), "shutdown_default_executor": meth(some, EXIT), "close": meth(some, [RuntimeError]), "set_debug": meth(some, EXIT), "call_soon_threadsafe": meth(some, [RuntimeError])})
maybe_loop = lambda w: loop(w) if w.rng.random() < .9 else None
flag = r_(True, False, False, boolish)
yes = r_(True, True, True, False, boolish)


def bag(gives):
    def make(w):
        if w.rng.random() < .03:
            return None
        b = Bag(w, task)
        b.__dict__["gives"] = {n: meth(None, [TypeError]) for n in gives}
        return b
    return make


tasks, errors = bag(["add", "discard"]), bag(["append"])
MT = {"_state": state(TM._State), "_when": when, "_timeout_handler": lambda w: None if w.rng.random() < .3 else timer(w), "_task": maybe_task, "_cancelling": count, "_on_timeout": X, "reschedule": meth(None, [RuntimeError, TypeError]), "_insert_timeout_error": meth(None, [RuntimeError])}
MG = {"_entered": usual(False, "atgEnter", usual(True, "atgCreate", yes)), "_exiting": usual(False, "atgCreate", flag), "_aborting": usual(False, "atgCreate", flag), "_loop": loop, "_parent_task": maybe_task, "_parent_cancel_requested": flag, "_tasks": tasks, "_errors": errors, "_base_error": lambda w: None if w.rng.random() < .85 else raised(w), "_on_completed_fut": lambda w: None if w.rng.random() < .3 else future(w),
      "_cancel_on_enter": flag, "_is_base_error": meth(r_(False, False, False, True, boolish), [AssertionError]), "_abort": meth(None, [RuntimeError]), "_aexit": meth(awaited, EXIT), "cancel": meth(some, EXIT), "_on_task_done": X}
MR = {"_state": state(RN._State), "_debug": r_(None, None, True, False, X), "_loop_factory": lambda w: None if w.rng.random() < .5 else X(w, ret=loop), "_loop": loop, "_context": r_(None, X), "_interrupt_count": lambda w: w.rng.choice([0, 0, 0, 1, 1, 2, 10 ** 30, A.Size(w), None, flt(w, 0.0), True]) if w.rng.random() < .1 or w.op != "arnSigint" else w.log.count(["setattr", [U.val(w.me), "_interrupt_count", {"i": 1}], []]), "_set_event_loop": flag, "close": meth(some, EXIT), "_lazy_init": meth(None, [RuntimeError, OSError]), "_on_sigint": X}


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    COROS.clear()
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))

    def ask(n, real):
        """The builtin itself mostly, for what it can tell; an object is asked at random"""
        def f(a, b):
            def give(w):
                if isinstance(a, U.P.Obj) or not (real is isinstance and isinstance(a, BaseException)) and w.rng.random() < .1:     # an exception is of the classes that it is of
                    return w.rng.choice([True, False, False, X(w)])
                try:
                    return real(a, b)
                except TypeError:
                    return False
            return w.call(n, (a, b), {}, give, [TypeError])
        return f
    events = NS(get_running_loop=fn("events.get_running_loop", loop, [RuntimeError]), _get_running_loop=fn("events._get_running_loop", lambda w: None if w.rng.random() < .95 else X(w), []), set_event_loop=fn("events.set_event_loop", None, [RuntimeError]), new_event_loop=fn("events.new_event_loop", loop, [OSError]))
    tk = NS(current_task=fn("tasks.current_task", maybe_task, [RuntimeError]), all_tasks=fn("tasks.all_tasks", all_tasks, [RuntimeError]), gather=fn("tasks.gather", X, [TypeError]))
    builtin = {"isinstance": ask("isinstance", isinstance), "issubclass": ask("issubclass", issubclass)}
    group = lambda w: w.rng.choice([lambda: ExceptionGroup("g", [ValueError("m")]), lambda: BaseExceptionGroup("g", [KeyboardInterrupt(), OSError()]), lambda: ExceptionGroup("é", [OSError()])])() if w.rng.random() < .97 else 5
    w.main, w.default, w.partial = X(w), Named(w, "default_int_handler"), X(w)
    signals = NS(SIGINT=Named(w, "SIGINT"), default_int_handler=w.default, getsignal=fn("signal.getsignal", lambda w: w.partial if len(w.log) > 1 and any(l[0] == "signal.signal" for l in w.log) and w.rng.random() < .8 else w.default if w.rng.random() < .85 else w.rng.choice([X(w), None]), []), signal=fn("signal.signal", some, [ValueError, ValueError, TypeError]))
    thread = lambda w: w.main if w.rng.random() < .93 else X(w)
    new = [(TM, "events", events), (TM, "tasks", tk), (TM, "round", fn("round", r_(1, 100, lambda w: flt(w, 1.5), lambda w: flt(w, 100.25), X, None), [TypeError])), (TM, "Timeout", fn("Timeout", X, [TypeError])),
           (TG, "events", events), (TG, "tasks", tk), (TG, "futures", NS(future_add_to_awaited_by=fn("futures.future_add_to_awaited_by", None, [RuntimeError]), future_discard_from_awaited_by=fn("futures.future_discard_from_awaited_by", None, [RuntimeError]))), (TG, "BaseExceptionGroup", fn("BaseExceptionGroup", group, [TypeError])), (TG, "set", fn("set", X, [MemoryError])),
           (RN, "events", events), (RN, "tasks", tk), (RN, "contextvars", NS(copy_context=fn("contextvars.copy_context", X, [RuntimeError]))), (RN, "functools", NS(partial=fn("functools.partial", lambda w: w.partial, [TypeError]))), (RN, "signal", signals), (RN, "Runner", fn("Runner", Run, [TypeError])),
           (RN, "threading", NS(current_thread=fn("threading.current_thread", thread, [RuntimeError]), main_thread=fn("threading.main_thread", thread, [RuntimeError]))), (RN, "inspect", NS(isawaitable=fn("inspect.isawaitable", yes, []))), (RN, "coroutines", NS(iscoroutine=fn("coroutines.iscoroutine", yes, []))), (RN, "_cancel_all_tasks", fn("_cancel_all_tasks", None, EXIT)),
           *[(m, n, f) for m in (TM, TG) for n, f in builtin.items()]]
    if w.op == "atmChain":
        new.append((TM, "TimeoutError", fn("TimeoutError", X, [])))
    return Patch(*new)


def all_tasks(w):
    return w.rng.choice([Bag(w, task), Bag(w, task), Bag(w, task), None, (), (task(w), task(w)), known([task(w)]), (task(w), 5)])


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"outside": out_, "bad": bad, "weight": weight, **k})


def caused(f):
    """`raise a from b` is written down, with both exceptions."""
    def g(*a):
        try:
            return f(*a)
        except TimeoutError as e:
            if e.__suppress_context__:
                C.LAST[0].log.append(["raise from", [U.val(e), U.val(e.__cause__)], []])
                C.LAST[0].script.append(["ok", None, []])
            raise
    return g


opt = lambda **k: {"left": tuple(k), "some": k}


def keep(w, o):
    w.me = o
    return o


own = lambda cls, me: {"self_": lambda w, gives={}: keep(w, cls(w, me))}
S, G, R = own(SelfT, MT), own(SelfG, MG), own(SelfR, MR)
truly = r_(*[True] * 12, False)
O = TM.Timeout
fun("atmInit", O.__init__, when, weight=.7, **S)
fun("atmWhen", O.when, weight=.4, **S)
fun("atmMove", O.reschedule, when, weight=10, **S)
fun("atmExpired", O.expired, weight=2, **S)
fun("atmRepr", O.__repr__, weight=4, **S)
fun("atmEnter", lambda o, b: finished(O.__aenter__(o), b), truly, weight=6, **S)


def exc_val(w):
    return Exc(w, {"exceptions": lambda w: A.Rows(w, some) if w.rng.random() < .8 else w.rng.choice([(1, None), known(["a"]), None])}) if w.rng.random() < .9 else w.rng.choice([None, 5, ValueError("m")])


kind = lambda w: None if w.rng.random() < .15 else w.rng.choice([CANCEL, CANCEL, CANCEL, OSError, ValueError, ExceptionGroup, KeyboardInterrupt])
fun("atmExit", lambda o, t, v, tb, b: caused(finished)(O.__aexit__(o, t, v, tb), b), kind, exc_val, some, truly, weight=14, **S)
fun("atmFire", O._on_timeout, weight=3, **S)


def chain(w):
    """An exception with a chain of contexts"""
    link = lambda d: lambda w: None if d > 5 or w.rng.random() < .15 else Exc(w, {"__context__": link(d + 1)}) if w.rng.random() < .97 else 5
    e = Exc(w)
    e.__dict__["gives"] = {"__context__": link(0)}
    return e


fun("atmChain", O._insert_timeout_error, chain, weight=6, self_=None)
fun("atmAfter", TM.timeout, when, weight=4, self_=None)
fun("atmAt", TM.timeout_at, when, weight=.5, self_=None)

O2 = TG.TaskGroup
fun("atgInit", O2.__init__, weight=.7, **G)
fun("atgRepr", O2.__repr__, weight=4, **G)
fun("atgEnter", lambda o, b: finished(O2.__aenter__(o), b), truly, weight=7, **G)
et_ev = lambda w: (None, None) if w.rng.random() < .4 else (lambda e: (type(e), e))(an_exception(w)) if w.rng.random() < .95 else (w.rng.choice([CANCEL, OSError, GeneratorExit]), None)


def first(w):
    w.pair = et_ev(w)
    return w.pair[0]


second = lambda w: w.pair[1]
fun("atgLeave", lambda o, t, v, tb, b: finished(O2.__aexit__(o, t, v, tb), b), first, second, some, truly, weight=3, **G)
fun("atgExit", lambda o, t, v, b: finished(O2._aexit(o, t, v), b), first, second, truly, weight=26, bad=(0, 0, 0, 0, .02), **G)
fun("atgCreate", lambda o, c, k: O2.create_task(o, c, **k), task, lambda w: known({n: some(w) for n in w.rng.sample(["name", "context", "eager_start", "é"], w.rng.choice([0, 0, 1, 2]))}), weight=10, **G)
fun("atgIsBase", O2._is_base_error, raised, weight=1, **G)
fun("atgStop", O2._abort, weight=4, **G)
fun("atgDone", O2._on_task_done, task, weight=16, **G)
fun("atgCancel", O2.cancel, weight=6, **G)

O3 = RN.Runner


def named(f, n, *names):
    """f, whose parameters behind the n first can be given by name only"""
    return lambda *a, **k: f(*a[:n], **dict(zip(names, a[n:])), **k)


fun("arnInit", named(O3.__init__, 1, "debug", "loop_factory"), weight=1, **R, **opt(debug=r_(None, True, False, X), loop_factory=r_(None, X)))
fun("arnEnter", O3.__enter__, weight=.5, **R)
fun("arnExit", O3.__exit__, some, some, some, weight=.5, **R)
fun("arnClose", O3.close, weight=9, bad=(0, 0, .03, .1), **R)
fun("arnLoop", O3.get_loop, weight=.5, **R)
fun("arnRun", named(O3.run, 2, "context"), X, weight=22, bad=(0, 0, .03, .1), **R, **opt(context=r_(None, X)))
fun("arnLazy", O3._lazy_init, weight=8, **R)
fun("arnSigint", O3._on_sigint, some, some, task, weight=5, **R)
fun("arnLambda", lambda: inner(O3._on_sigint, "<lambda>")(), weight=.2, self_=None)
fun("arnWrap", lambda a, b: finished(inner(O3.run, "_wrap_awaitable")(a), b), awaited, truly, weight=1, self_=None)
fun("arnMain", named(RN.run, 1, "debug", "loop_factory"), some, weight=4, self_=None, **opt(debug=r_(None, True, X), loop_factory=r_(None, X)))
fun("arnCancelAll", RN._cancel_all_tasks, loop, weight=8, self_=None)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
