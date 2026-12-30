"""Differential test of the small modules of Lib/asyncio: format_helpers, coroutines, base_futures, base_tasks, exceptions, mixins, threads, protocols and __init__.

    python3 difftest/textlibs_aiosmall.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioevents.py. The functions, coroutines, frames, futures and tasks are objects that write down what is asked of them; there is no event loop and no thread, and nothing is printed.
"""

import asyncio
import asyncio.base_futures as BF
import asyncio.base_tasks as BT
import asyncio.coroutines as CO
import asyncio.exceptions as EX
import asyncio.format_helpers as FH
import asyncio.mixins as MX
import asyncio.protocols as PR
import asyncio.threads as TH
import inspect
import sys
import threading
import warnings

import common
import textlibs_aioevents as E
import textlibs_aiostreams as ST
import textlibs_aiotransports as A
from textlibs_aioevents import Aw, finished
from textlibs_aiotransports import BAD, C, F, T, U, X, boolish, flt, known, meth, r_, some
from textlibs_mpprocess import NS, Named, Patch, Text

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
FILES = {m.__file__ for m in (BF, BT, CO, EX, FH, MX, PR, TH)}
STOP = [*BAD, StopIteration, RuntimeError]
T.VALUES.setdefault(slice, lambda x: [{"m": "slice"}, U.val(x.start), U.val(x.stop), U.val(x.step)])


class Seen:
    """`o.__class__` in a body is a call too."""

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename in FILES:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


class Ob(Seen, X):
    pass


class Seq(E.Stack):
    """What has a length and members"""


class Names(Named):
    """The set of the types that are known"""
    __contains__ = lambda self, x: self.w.call("in", (x, self), {}, r_(False, False, True, boolish), [TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 5, 98, 99, 100, 101), [TypeError])


class Self(A.Me):
    pass


for c in (Ob, Seq, Self):
    c.__name__ = c.__qualname__ = "AnObject"


def gone(w):
    """The attribute is not there."""
    e = AttributeError("gone")
    w.script.append(["exc", [[k.__name__ for k in type(e).__mro__], "gone"], []])
    e.known = True
    raise e


def may(give, p=.3):
    return lambda w: gone(w) if w.rng.random() < (p if w.often else p / 6) else give(w) if callable(give) else give


word = lambda w: w.rng.choice(["f", "C.m", "é", "", "x" * 120, "g"]) if w.rng.random() < .93 else w.rng.choice([None, 5, X(w)])
text = r_("a", "é", "b c", "", "'x'", "x")
yes = r_(True, False, False, boolish)
file, line = r_("f.py", "g.py", "é.py", "", None, X, 5, "f.py"), r_(1, 7, 10 ** 6, None, X)
klass = lambda w: X(w, {"__name__": r_("Future", "Task", "é", None, X), "_asyncio_future_blocking": may(some)})
code = lambda w: X(w, {"co_filename": file, "co_firstlineno": line, "co_name": word})


def frame(w, d=0):
    return None if d > 5 or w.rng.random() < .2 else X(w, {"f_back": lambda w: frame(w, d + 1), "f_lineno": line, "f_code": code, "f_globals": some})


def some_frame(w):
    f = frame(w)
    return X(w) if f is None else f


def tb(w, d=0):
    return None if d > 5 or w.rng.random() < .2 else X(w, {"tb_frame": some_frame, "tb_next": lambda w: tb(w, d + 1)})


func = lambda w: Ob(w, {"__code__": code, "func": func, "args": args, "keywords": kwargs, "__qualname__": may(word), "__name__": may(word), "_is_coroutine": may(lambda w: w.marker if w.rng.random() < .6 else some(w), .4)}) if w.rng.random() < .95 else w.rng.choice([None, 5, "a", True])       # what is asked of a float or a tuple is a call in the model
args = lambda w: w.rng.choice([(), (some(w),), (some(w), some(w)), (1, "a", None), known([some(w)]), A.Rows(w, some), "ab", None, 5])
pair = lambda w: (w.rng.choice(["k", "é", 5, None, X(w)]), some(w)) if w.rng.random() < .93 else w.rng.choice([(1,), "ab", 5, (1, 2, 3)])
kwargs = lambda w: w.rng.choice([None, None, known({}), known({"a": some(w)}), known({"a": some(w), "é": 1}), X(w, {"items": meth(lambda w: A.Rows(w, pair), [TypeError])}), 5])
coroutine = lambda w: Ob(w, {"__qualname__": may(word), "__name__": may(word), "cr_running": may(yes, .5), "gi_running": may(yes, .5), "cr_code": may(lambda w: code(w) if w.rng.random() < .8 else None), "gi_code": may(lambda w: code(w) if w.rng.random() < .8 else None), "cr_frame": may(frame, .4), "gi_frame": may(frame, .5), "ag_frame": may(frame, .5)})
failure = lambda w: None if w.rng.random() < .3 else ST.broken(w) if w.op == "abfInfo" and w.rng.random() < .5 else Ob(w, {"__traceback__": tb, "__class__": klass}) if w.rng.random() < .95 else None
parts = lambda w: known([w.rng.choice(["pending", "name='a'", "é", ""]) for _ in range(w.rng.randrange(1, 4))]) if w.rng.random() < .7 else w.rng.choice([A.Rows(w, lambda w: w.rng.choice(["finished", "a", "a", "a", None])), ("a", 5), "ab", None])
entry = lambda w: (X(w), X(w)) if w.rng.random() < .9 else w.rng.choice([(), known([1]), Seq(w, {}, X), None, "a"])
callbacks = lambda w: known([entry(w) for _ in range(w.rng.randrange(5))]) if w.rng.random() < .7 else w.rng.choice([Seq(w, {}, entry), Seq(w, {}, entry), None, (), (entry(w),), 5])
waiter = lambda w: None if w.rng.random() < .5 else some(w)
info = lambda w: X(w, {"insert": meth(None, [TypeError])})
future = lambda w: Ob(w, {"_asyncio_future_blocking": r_(True, False, None, X), "__class__": klass, "_state": lambda w: w.rng.choice(["PENDING", "CANCELLED", "FINISHED", "FINISHED", "FINISHED"]) if w.rng.random() < .95 else X(w, {"lower": meth(some, [TypeError])}), "_exception": failure, "_result": some, "_callbacks": callbacks, "_source_traceback": E.trace,
       "cancelling": meth(r_(0, 0, 1, 2, X), [RuntimeError]), "done": meth(yes, [RuntimeError]), "get_name": meth(lambda w: w.rng.choice(["Task-1", "é", "a'b", 5, None, (1,), (), (1, 2), X(w)]), [RuntimeError]), "_fut_waiter": waiter, "_coro": lambda w: coroutine(w) if w.rng.random() < .9 else None, "get_stack": meth(lambda w: known([some_frame(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .8 else A.Rows(w, some_frame), [TypeError])})


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    w.often = w.rng.random() < .3        # attributes are missing often
    w.marker = Named(w, "_is_coroutine")
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    isa = lambda p: NS(partial=Named(w, "functools.partial"), partialmethod=Named(w, "functools.partialmethod"))
    asked = lambda p=.35: fn("isinstance", lambda w: w.rng.random() < p if w.rng.random() < .9 else X(w), [TypeError])
    rep = NS(repr=fn("reprlib.repr", lambda w: text(w) if w.rng.random() < .95 else w.rng.choice([None, 5]) if w.op == "afhArgs" else some(w), STOP))      # an object that is joined is outside of the entry
    old = fn("warnings._deprecated", None, [DeprecationWarning, RuntimeError])
    sys_ = Named(w, "sys", {"flags": lambda w: X(w, {"dev_mode": yes, "ignore_environment": yes}), "platform": r_("linux", "win32", "win32", "darwin", X)})
    kind = fn("type", lambda w: X(w, {"__name__": word}), [])
    modules = {n: Named(w, n, {}) for n in ("events", "unix_events", "windows_events")}
    new = [(FH, "inspect", NS(unwrap=fn("inspect.unwrap", func, [ValueError]), isfunction=fn("inspect.isfunction", yes, []))), (FH, "functools", isa(0)), (FH, "isinstance", asked()), (FH, "reprlib", rep), (FH, "sys", NS(_getframe=fn("sys._getframe", some_frame, [ValueError]))),
           (FH, "traceback", NS(walk_stack=fn("traceback.walk_stack", X, [TypeError]), StackSummary=NS(extract=fn("traceback.StackSummary.extract", lambda w: X(w, {"reverse": meth(None, [TypeError])}), [TypeError])))),
           (MX, "events", NS(_get_running_loop=fn("events._get_running_loop", lambda w: w.loop_, []))), (MX, "_global_lock", E.OwnLock(w, "_global_lock")),
           (TH, "events", NS(get_running_loop=fn("events.get_running_loop", lambda w: X(w, {"run_in_executor": meth(lambda w: Aw(w) if w.rng.random() < .95 else None, [RuntimeError])}), [RuntimeError]))), (TH, "contextvars", NS(copy_context=fn("contextvars.copy_context", X, []))), (TH, "functools", NS(partial=fn("functools.partial", X, [TypeError]))),
           (CO, "sys", sys_), (CO, "os", Named(w, "os", {"environ": lambda w: X(w, {"get": meth(r_(None, "", "1", "0"), [TypeError])})})), (CO, "inspect", NS(iscoroutinefunction=fn("inspect.iscoroutinefunction", yes, []))), (CO, "isinstance", asked(.6)), (CO, "type", kind),
           (CO, "types", NS(CoroutineType=Named(w, "types.CoroutineType"))), (CO, "_COROUTINE_TYPES", (Named(w, "types.CoroutineType"), Named(w, "collections.abc.Coroutine"))), (CO, "_iscoroutine_typecache", Names(w, "_iscoroutine_typecache", {"add": meth(None, [TypeError])})), (CO, "_is_coroutine", w.marker), (warnings, "_deprecated", old),
           (EX, "type", kind), (BF, "reprlib", rep), (BF, "format_helpers", NS(_format_callback_source=fn("format_helpers._format_callback_source", lambda w: text(w) if w.rng.random() < .9 else some(w), STOP))),
           (BT, "base_futures", NS(_future_repr_info=fn("base_futures._future_repr_info", info, [RuntimeError]))), (BT, "coroutines", NS(_format_coroutine=fn("coroutines._format_coroutine", lambda w: text(w) if w.rng.random() < .9 else some(w), [AssertionError]))), (BT, "print", fn("print", None, [OSError])),
           (BT, "linecache", NS(checkcache=fn("linecache.checkcache", None, [OSError]), getline=fn("linecache.getline", text, [OSError]))),
           (BT, "traceback", NS(print_list=fn("traceback.print_list", None, [OSError]), format_exception_only=fn("traceback.format_exception_only", lambda w: w.rng.choice([known(["a\n"]), known(["a\n", "é\n"]), A.Rows(w, text), known([]), None]), [TypeError]))),
           (asyncio, "sys", sys_), *[(asyncio, n, m) for n, m in modules.items()]]
    if w.op in ("aexInc", "aexLim"):
        base = {"aexInc": "EOFError", "aexLim": "Exception"}[w.op]
        new.append((EX, "super", lambda: NS(__init__=lambda *a: w.call(base + ".__init__", (w.me, *a), {}, None, [TypeError]))))
    own = {"afhCb": [(FH, "_format_callback", lambda: text), (FH, "_get_function_source", lambda: lambda w: w.rng.choice([None, None, ("f.py", 3), ("f.py", 3), ("é", None), Seq(w, {}, file), (), 5, "a"]))], "afhShown": [(FH, "_format_args_and_kwargs", lambda: lambda w: w.rng.choice(["()", "('a')", "(k=1)", "()", X(w), None]))],
           "acoOld": [(CO, "_iscoroutinefunction", lambda: yes)], "acoShown": [(CO, "iscoroutine", lambda: r_(*[True] * 9, False))], "abfInfo": [(BF, "_format_callbacks", lambda: r_("cb=[]", "cb=[f()]", X))], "abfRepr": [(BF, "_future_repr_info", lambda: parts)], "abtRepr": [(BT, "_task_repr_info", lambda: parts)]}
    new += [(m, n, fn(n, give(), STOP)) for m, n, give in own.get(w.op, [])]
    w.loop_ = X(w) if w.rng.random() < .85 else None
    return Patch(*new)


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"outside": out_, "bad": bad, "weight": weight, "self_": None, **k})


def named(f, n, *names):
    """f, whose parameters behind the n first can be given by name only"""
    return lambda *a, **k: f(*a[:n], **dict(zip(names, a[n:])), **k)


def running(f, module, name):
    """f, whose repr() may be running for the same object in this thread"""
    def g(o, again):
        held = next(c.cell_contents for c in f.__closure__ if isinstance(c.cell_contents, set))
        key = id(o), threading.get_ident()
        if again:
            held.add(key)
        try:
            return f(o)
        finally:
            assert (key in held) == again
            held.discard(key)
    return g


def keep(w, o):
    w.me = o
    return o


opt = lambda **k: {"left": tuple(k), "some": k}
me = lambda gives: {"self_": lambda w, g={}: keep(w, Self(w, gives))}
truly, seldom = r_(*[True] * 9, False), r_(*[False] * 9, True)
on = lambda w: w.rng.choice([True, True, True, False, X(w), 0])
inner = lambda f, name: type(f)(next(c for c in f.__code__.co_consts if getattr(c, "co_name", "") == name), f.__globals__)
fun("afhSource", FH._get_function_source, func, weight=5)
fun("afhCb", named(FH._format_callback_source, 2, "debug"), func, args, weight=4, **opt(debug=on))
fun("afhArgs", named(FH._format_args_and_kwargs, 2, "debug"), args, kwargs, weight=9, **opt(debug=on))
fun("afhShown", named(FH._format_callback, 3, "debug", "suffix"), func, args, kwargs, weight=8, **opt(debug=on, suffix=r_("", "()", "(1)", "(1)", "(1)", None)), bad=(0, 0, 0, 0, .02, .08))
fun("afhStack", FH.extract_stack, weight=3, **opt(f=lambda w: frame(w), limit=r_(None, 0, 5, X)))
fun("amxLoop", MX._LoopBoundMixin._get_loop, weight=5, **me({"_loop": lambda w: w.rng.choice([None, w.loop_, w.loop_, w.loop_, X(w)])}))
fun("athTo", lambda f, a, k, b: finished(TH.to_thread(f, *a, **k), b), some, r_((), (1,), ("a", None)), lambda w: known({n: some(w) for n in w.rng.sample(["func", "name", "é"], w.rng.randrange(3))}), truly, weight=3)
fun("acoDebug", CO._is_debug_mode, weight=2)
fun("acoOld", CO.iscoroutinefunction, some, weight=1)
fun("acoFn", CO._iscoroutinefunction, func, weight=3)
fun("acoIs", CO.iscoroutine, some, weight=4)
fun("acoName", lambda c: inner(CO._format_coroutine, "get_name")(c), coroutine, weight=2)
fun("acoRuns", lambda c: inner(CO._format_coroutine, "is_running")(c), coroutine, weight=2)
fun("acoShown", CO._format_coroutine, coroutine, weight=14, bad=(0, 0, 0, 0, .02, .08))
sized = r_(b"", b"ab", bytearray(b"abc"), (1, 2), "é", None, 5, lambda w: Seq(w, {}, X))
fun("aexInc", EX.IncompleteReadError.__init__, sized, r_(None, None, 0, 5, 10 ** 5000, "a", X, (1,)), weight=4, **me({}))
fun("aexIncR", EX.IncompleteReadError.__reduce__, weight=1, **me({}))
fun("aexLim", EX.LimitOverrunError.__init__, some, some, weight=1, **me({}))
fun("aexLimR", EX.LimitOverrunError.__reduce__, weight=2, **me({"args": r_(("m",), ("m", 1), (), lambda w: Seq(w, {}, X), None)}))
fun("abfIs", BF.isfuture, lambda w: future(w) if w.rng.random() < .85 else w.rng.choice([None, 5, "a", (), b"x", known([1]), flt(w, 1.0)]), weight=4)
fun("abfCbs", BF._format_callbacks, callbacks, weight=7)
fun("abfInfo", BF._future_repr_info, future, weight=12)
fun("abfRepr", running(BF._future_repr, BF, "_future_repr_info"), future, seldom, weight=5)
fun("abtInfo", BT._task_repr_info, future, weight=9)
fun("abtRepr", running(BT._task_repr, BT, "_task_repr_info"), future, seldom, weight=4)
fun("abtStack", BT._task_get_stack, future, r_(None, None, 0, 1, 2, 3, -1, True, lambda w: flt(w, 1.5), "a", A.Size, 10 ** 5000), weight=12)
fun("abtPrint", BT._task_print_stack, future, r_(None, 2), r_(None, X), weight=12)
buffer = lambda w: Seq(w, {}, X) if w.rng.random() < .97 else w.rng.choice([None, 5, b"abcdef", b"ab", "abc", (1, 2, 3)])
proto = lambda w: X(w, {"get_buffer": meth(buffer, STOP), "buffer_updated": meth(some, STOP)})
data = lambda w: w.rng.choice([bytes(range(w.rng.randrange(9))), b"ab" * 4, bytearray(b"abcde"), bytearray(), Seq(w, {}, lambda w: Seq(w, {}, X)), Seq(w, {}, r_(b"abc", "ab")), "abcde", "é"]) if w.rng.random() < .97 else w.rng.choice([None, 5])
fun("aprFeed", PR._feed_data_to_buffered_proto, proto, data, weight=9)
MUTE = [(c, n) for c in (PR.BaseProtocol, PR.Protocol, PR.BufferedProtocol, PR.DatagramProtocol, PR.SubprocessProtocol) for n, f in vars(c).items() if inspect.isfunction(f)]
assert len(MUTE) == 14


def mute_case(w):
    c, n = w.rng.choice(MUTE)
    ps, a, k = list(inspect.signature(getattr(c, n)).parameters), [], {}
    cut = w.rng.randrange(1, len(ps) + 1)
    a = [some(w) for _ in ps[:cut]]
    k = {p: some(w) for p in ps[cut:]}
    return f"{c.__name__}.{n}", tuple(a), k


def mute(name, a, k):
    c, n = name.split(".")
    return getattr(getattr(PR, c), n)(*a, **k)


def op_mute(w):
    name, a, k = mute_case(w)
    order = iter([lambda w: name, lambda w: a, lambda w: known(k)])
    fun("aprMute", mute, *order, weight=3)
    run = F.OPS["aprMute"]
    F.OPS["aprMute"] = U.OPS["aprMute"] = op_mute
    return run(w)


F.OPS["aprMute"] = op_mute
F.WEIGHTS["aprMute"] = 3
fun("ainAttr", vars(asyncio)["__getattr__"], lambda w: w.rng.choice(["AbstractEventLoopPolicy", "DefaultEventLoopPolicy", "DefaultEventLoopPolicy", "WindowsSelectorEventLoopPolicy", "WindowsProactorEventLoopPolicy"]) if w.rng.random() < .75 else w.rng.choice(["x", "é'", "", Text("DefaultEventLoopPolicy"), "defaultEventLoopPolicy", X(w), None, 5]), weight=5)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
