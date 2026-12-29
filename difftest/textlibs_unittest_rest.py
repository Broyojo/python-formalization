"""Differential test of the smaller files of Lib/unittest: _log.py, result.py, signals.py, suite.py, loader.py, runner.py, main.py.

    python3 difftest/textlibs_unittest_rest.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_util.py. The real method runs on a bare object of its class, whose other methods, and the names of its module, are calls of the outside.
"""

import _colorize
import sys
import types
import unittest._log as L
import unittest.result as R
import unittest.signals as S
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_util as UU
from textlibs_pdbout import Left, Patch, given
from textlibs_unittest import NEW, Ob, boolish, flag, lis, some_exc

ME = {}                 # the objects that are `self` here
old_val = U.val


def val(x):
    if id(x) in ME:
        return {"m": ME[id(x)][0]}
    if type(x) is types.FunctionType and x.__name__ == "inner":
        return [{"m": x.__qualname__}, val(U.closure(x)["method"])]
    if type(x) is types.FunctionType and x.__name__ == "default_handler":
        return {"m": x.__qualname__}
    return old_val(x)


U.val = U.P.val = val


class World(U.World):
    def scan(self, more=()):
        super().scan(more)

    def call(self, name, args=(), kw={}, give=None, exc=None):
        if name == "setattr":
            self.scan(args[2:])
        return super().call(name, args, kw, give, exc)


U.World = World
fresh = UU.fresh


def self_(w, cls, attrs, name="self", missing=.02, sets=True, methods={}):
    """A bare object of the class; each attribute is made by a function, and may be missing or be changed by a call"""
    def made(f):
        def g(w):
            v = f(w)
            if type(v) in (list, dict):         # it is of the test, not made by the function
                w.put_there(v)
            return v
        return g
    if name == "self" and w.renamed is None and w.rng.random() < .15:       # a subclass whose name is cut in a message of the interpreter
        w.renamed = cls.__name__, w.rng.choice(U.NAMES[3:])
        cls = type(w.renamed[1], (cls,), {})
    x, attrs = cls.__new__(cls), {n: made(f) for n, f in attrs.items()}
    ME[id(x)] = name, x
    for n, f in attrs.items():
        if w.rng.random() >= missing:
            object.__setattr__(x, n, f(w))
    for n, f in methods.items():
        object.__setattr__(x, n, w.fn(name + "." + n, *(f if type(f) is tuple else (f,))))
    if sets and attrs:
        w.sets = [*w.sets, (x, name + ".", [lambda w, n=n, f=f: (n, f(w)) for n, f in attrs.items()])]
    return x


def rows(w):
    """A list, not a tuple"""
    return lis(w, *[w.some() for _ in range(w.rng.randrange(4))])


def ours(w):
    """A list with a name"""
    l = [w.some() for _ in range(w.rng.randrange(3))]
    NEW[id(l)] = -1, len(NEW), l
    w.put_there(l)
    return l


FEW = [None, True, 0, -7, "", "x"]


def bad(w, *l):
    w.bad = w.rng.choice(l or [0, .03, .15])


def method(w, ret=None, often=9):
    """A method, or now and then something else; one that has to give a text is no object without a rule for its answers"""
    return w.rng.choice([w.some() if ret is None else w.rng.choice(FEW), *[Ob(w, ret=ret)] * often])


# _log.py
def op_handlerInit(w):
    bad(w, 0, .3)
    x = self_(w, L._CapturingHandler, {})
    h = types.SimpleNamespace()

    def run():
        with Patch((L, "logging", types.SimpleNamespace(Handler=types.SimpleNamespace(__init__=w.fn("logging.Handler.__init__"))))):
            r = x.__init__()
        fresh(w, *x.watcher)
        assert type(x.watcher) is L._LoggingWatcher
        h.__dict__.update({"watcher.records": x.watcher.records, "watcher.output": x.watcher.output})
        return r
    return [], h, ["watcher.records", "watcher.output"], run


def op_flush(w):
    return [], None, [], self_(w, L._CapturingHandler, {}).flush


def op_emit(w):
    bad(w, 0, .4)
    x = self_(w, L._CapturingHandler, {}, methods={"format": None})
    h = types.SimpleNamespace()
    if w.rng.random() < .95:
        x.watcher = L._LoggingWatcher(w.rng.choice([ours, rows])(w), ours(w))
        h.__dict__.update({"watcher.records": x.watcher.records, "watcher.output": x.watcher.output})
    r = w.some()
    return ["_CapturingHandler", r], h, ["watcher.records", "watcher.output"], lambda: x.emit(r)


LOGS = {"test_case": lambda w: w.some(), "logger_name": lambda w: w.rng.choice(["", "a.b", None, Ob(w)]), "level": lambda w: w.rng.choice([20, 0, "X", Ob(w)]), "msg": lambda w: w.some(), "no_logs": lambda w: boolish(w), "formatter": lambda w: w.rng.choice([None, None, boolish(w), Ob(w)]),
        "LOGGING_FORMAT": lambda w: "%(message)s", "logger": lambda w: logger(w), "watcher": lambda w: watcher(w), "old_handlers": lambda w: w.rng.choice([rows(w), w.some()]), "old_level": lambda w: w.rng.choice([30, w.some()]), "old_propagate": boolish}


def logger(w):
    return w.rng.choice([w.some(), *[Ob(w, {"handlers": lambda w: w.rng.choice([rows(w), rows(w), rows(w), (), (1,), "ab", None, 5, Ob(w)]), "level": lambda w: w.some(), "propagate": boolish, "setLevel": method, "name": lambda w: w.some()})] * 9])


def watcher(w):
    many = lambda w: w.rng.choice([rows(w), rows(w), lis(w), lis(w), (), (Ob(w),), "ab", None, 5, UU.USized(w)])
    return w.rng.choice([None, 5, "x", *[Ob(w, {"records": many, "output": lambda w: w.rng.choice([rows(w), w.some()])})] * 9])


def op_logsInit(w):
    r = w.rng
    bad(w, .1)
    a = [w.some(), w.some(), r.choice([None, 0, 20, "INFO", "", "nope", 15, Ob(w), boolish(w)]), w.some()]
    left, f = given(w, "formatter")
    x = self_(w, L._AssertLogsContext, {k: LOGS[k] for k in ("test_case", "logger_name", "level", "z", "msg") if k in LOGS}, missing=1)
    table = types.SimpleNamespace(_nameToLevel=types.SimpleNamespace(get=w.fn("logging._nameToLevel.get", None, [TypeError])), INFO=20)

    def run():
        with Patch((L, "logging", table)):
            return f(x.__init__, *a)
    return Left(a, *left), x, list(LOGS), run


Logger = type("logging.Logger", (), {})


def op_logsEnter(w):
    bad(w, 0, 0, .02, .1)
    x = self_(w, L._AssertLogsContext, LOGS)
    if w.rng.random() < .8:
        x.__dict__.pop("LOGGING_FORMAT", 0)
    handler = lambda w: w.rng.choice([w.some(), *[Ob(w, {"setLevel": method, "setFormatter": method, "watcher": lambda w: w.some()})] * 12])
    names = types.SimpleNamespace(Logger=Logger, getLogger=w.fn("logging.getLogger", logger), Formatter=w.fn("logging.Formatter"))
    w.watch = [(x, "old_handlers")]
    w.put_there()

    def run():
        with Patch((L, "logging", names), (L, "isinstance", w.fn("isinstance", flag)), (L, "_CapturingHandler", w.fn("_CapturingHandler", handler))):
            return x.__enter__()
    return ["_AssertLogsContext"], x, list(LOGS), run


def op_logsExit(w):
    bad(w, 0, 0, .02, .1)
    x = self_(w, L._AssertLogsContext, LOGS, methods={"_raiseFailure": (None, [AssertionError])})
    x.logger = logger(w)
    a = [w.rng.choice([None, None, None, w.some()]), w.some(), w.some()]
    names = types.SimpleNamespace(getLevelName=w.fn("logging.getLevelName", lambda w: w.rng.choice(["INFO", "Level 5", 5, Ob(w)])))

    def run():
        with Patch((L, "logging", names)):
            return x.__exit__(*a)
    return ["_AssertLogsContext", *a], x, list(LOGS), run


# result.py
class ROb(Ob):
    """An object that can be added to"""

    def __add__(self, other):
        return self.w.call("+", (self, other), {}, None, [TypeError])


def text(w):
    return w.rng.choice(["", "", "a", "a\n", "\n", "é\n\n", "x\ny", "\r", "%s", "a\u2028"])


def stream(w):
    return w.rng.choice([w.rng.choice(FEW), *[Ob(w, {n: lambda w: method(w, text, 30) for n in ("getvalue", "write", "seek", "truncate")})] * 25])


def system(w):
    """The module sys, and what the frame needs to follow it"""
    s = types.ModuleType("sys")
    for n in [n for n in vars(s) if n != "__name__"]:
        delattr(s, n)
    for n in ("stdout", "stderr"):
        if w.rng.random() < .97:
            setattr(s, n, stream(w))
    w.sets = [*w.sets, (s, "sys.", [lambda w: ("stdout", stream(w)), lambda w: ("stderr", stream(w))])]
    return s, [["sys." + n, val(v)] for n, v in vars(s).items() if n != "__name__"], [("sys.", s, "stdout"), ("sys.", s, "stderr")]


LISTS = ["failures", "errors", "skipped", "expectedFailures", "unexpectedSuccesses", "collectedDurations"]
RES = {**{n: ours for n in LISTS}, "failfast": boolish, "testsRun": lambda w: w.rng.choice([0, 3, True, 10 ** 4300 - 1, None, "3", ROb(w)]), "shouldStop": flag, "buffer": lambda w: w.rng.choice([True, True, boolish(w)]), "tb_locals": boolish,
       "_stdout_buffer": lambda w: w.rng.choice([None, *[stream(w)] * 6]), "_stderr_buffer": lambda w: w.rng.choice([None, *[stream(w)] * 6]), "_original_stdout": stream, "_original_stderr": stream, "_mirrorOutput": lambda w: w.rng.choice([True, True, boolish(w)])}


def result(w, methods={}, **more):
    return self_(w, R.TestResult, {**RES, **more}, methods=methods)


def op_failfast(w):
    m = w.some()

    def run():
        with Patch((R, "wraps", w.fn("functools.wraps", Ob))):
            return R.failfast(m)
    return [m], None, [], run


def op_failfastInner(w):
    m, (a, k) = method(w), U.args_of(w)
    k.pop("self", 0)
    x = result(w, {"stop": None})
    with Patch((R, "wraps", lambda m: lambda f: f)):
        f = R.failfast(m)
    return [m, a, k], x, ["failfast"], lambda: f(x, *a, **k)


def op_resultInit(w):
    left, f = given(w, "stream", "descriptions", "verbosity")
    x = self_(w, R.TestResult, {n: RES[n] for n in ("failures", "testsRun", "_mirrorOutput")}, missing=.5, sets=False)
    s, *more = system(w)

    def run():
        old = [vars(x).get("failures")]
        try:
            with Patch((R, "sys", s)):
                return f(x.__init__)
        finally:
            assert x.failures is not old[0]
            fresh(w, *(getattr(x, n) for n in LISTS))
    return Left([], *left), x, list(RES), run, *more


def op_resultConst(w):
    x, a = result(w), w.some()
    f, a = w.rng.choice([(x.printErrors, []), (x.startTestRun, []), (x.stopTestRun, []), (x.addSuccess, [a])])
    return a, x, list(RES), lambda: f(*a)


def res(name, args, methods, patches=lambda w: (), weight=None, more={}):
    def op(w):
        bad(w, 0, .03, .15)
        a = args(w)
        x = result(w, methods, **more)
        s, *others = system(w)

        def run():
            with Patch((R, "sys", s), *patches(w)):
                return getattr(x, name)(*a)
        return ["TestResult", *a], x, list(RES), run, *others
    return op


def some(n):
    return lambda w: [w.some() for _ in range(n)]


class Key(Ob):
    """A key of a dict, or a member of a list: it has the hash of what is looked for, and is asked whether it is equal to it. The outside answers for the whole container: with what comes behind this object, when it is not equal."""

    def __init__(self, w, wanted, ask):
        super().__init__(w, {"wanted": wanted, "ask": ask, "ready": False})

    def __hash__(self):
        return hash(self.gives["wanted"])

    def __eq__(self, other):
        if other is self or not self.gives["ready"] or type(other) is not type(self.gives["wanted"]) or other != self.gives["wanted"]:
            return other is self
        if "said" not in self.gives:            # a dict may come to one place twice, and asks again then
            self.gives["said"] = self.gives["ask"](self)
        return self.gives["said"]


def behind(l, key, d=None):
    """The members that come after this one, with their values in the dict d"""
    l = l[next(i for i, x in enumerate(l) if x is key) + 1:]
    return l if d is None else [(k, v) for k, v in d.items() if any(k is x for x in l)]


def objects(w):
    """A dict with an object among its keys, with the hash of 0"""
    d, r = {}, w.rng

    def ask(key):
        own = next(v for k, v in d.items() if k is key)
        later = [v for k, v in behind(list(d), key, d) if type(k) in (int, bool) and not k]
        same = r.random() < .6
        if not same and not later:              # the dict says itself that there is no such key
            w.log.append(["[]", [val(d), val(0)], []])
            w.script.append(["exc", [[k.__name__ for k in KeyError.__mro__], "0"], []])
            return False
        w.call("[]", (d, 0), {}, lambda w: own if same else later[0], [ValueError])
        return same
    keys = [Key(w, 0, ask), r.choice([1, "", None]), r.choice([0, False, 5])]
    r.shuffle(keys)
    for k in keys[:r.choice([1, 2, 3, 3])]:
        d[k] = w.some()
    for k in keys:
        if type(k) is Key:
            k.gives["ready"] = True
    return d


def info(w):
    """What sys.exc_info() gives, and other things in its place"""
    l = [w.some() for _ in range(w.rng.choice([3, 3, 3, 3, 3, 0, 1, 2, 4, 5]))]
    named = list(l)
    NEW[id(named)] = -1, len(NEW), named
    w.put_there(named)
    return w.rng.choice([tuple(l), tuple(l), tuple(l), named, {i: 0 for i in range(len(l))}, "abc", "ab", "abcd", w.rng.choice(FEW), Members(w), Members(w)])


class Members(Ob):
    """It is asked for its members, all at once"""

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: [w.some() for _ in range(w.rng.choice([3, 3, 3, 2, 4, 0]))], [TypeError]))

    def __getitem__(self, i):
        return self.w.call("[]", (self, i))


TEXT = {"_exc_info_to_string": text}
op_startTest = res("startTest", some(1), {"_setupStdout": None})
op_setupStdout = res("_setupStdout", some(0), {}, lambda w: [(R, "io", types.SimpleNamespace(StringIO=w.fn("io.StringIO", stream)))])
op_stopTest = res("stopTest", some(1), {"_restoreStdout": None})
op_restoreStdout = res("_restoreStdout", some(0), {})
op_addError = res("addError", some(2), {"stop": None, **TEXT})
op_addFailure = res("addFailure", some(2), {"stop": None, **TEXT})
op_addSubTest = res("addSubTest", lambda w: [w.rng.choice([w.some(), *[Ob(w)] * 9]), w.some(), w.rng.choice([None, info(w), info(w), info(w), objects(w)])], {"stop": None, **TEXT}, lambda w: [(R, "issubclass", w.fn("issubclass", boolish, [TypeError]))])
ADDS = {n: lambda w: w.rng.choice([ours(w), ours(w), ours(w), (), (w.some(),), "ab", None, 5, {}, Ob(w, {"append": method}), Ob(w, {"append": method})]) for n in ("skipped", "unexpectedSuccesses")}
op_addSkip = res("addSkip", some(2), {}, more=ADDS)
op_addExpectedFailure = res("addExpectedFailure", some(2), TEXT)
op_addUnexpectedSuccess = res("addUnexpectedSuccess", some(1), {"stop": None}, more=ADDS)
op_addDuration = res("addDuration", some(2), {})
op_stop = res("stop", some(0), {})
MANY = {n: lambda w: w.rng.choice([ours(w), ours(w), [], [], (), (1,), "", "ab", None, 5, UU.USized(w)]) for n in ("failures", "errors", "unexpectedSuccesses")}
op_wasSuccessful = res("wasSuccessful", some(0), {}, more=MANY)
op_resultRepr = res("__repr__", some(0), {}, lambda w: [(R, "util", types.SimpleNamespace(strclass=w.fn("util.strclass", lambda w: w.rng.choice(["a.B", w.some()]))))], more={**MANY, "testsRun": lambda w: w.rng.choice([0, 7, -2, True, False, None, "3", 10 ** 4300, 10 ** 4300 - 1])})


def op_excInfo(w):
    lines = lambda w: w.rng.choice([[text(w) for _ in range(3)], tuple(text(w) for _ in range(2)), [], "ab", None, 5, lis(w, "a", "b"), Lines(w)])
    te = lambda w: w.rng.choice([None, 5, *[Ob(w, {"format": lambda w: method(w, lines)})] * 9])
    more = {"stream": lambda w: w.some()} if w.rng.random() < .7 else {}
    x = op = res("_exc_info_to_string", lambda w: [info(w), w.some()], {"_clean_tracebacks": None}, lambda w: [(R, "traceback", types.SimpleNamespace(TracebackException=w.fn("traceback.TracebackException", te))), (_colorize, "can_colorize", w.fn("can_colorize", boolish))], more=more)
    a, x, names, *rest = op(w)
    return a, x, [*names, "stream"], *rest


class Lines(Ob):
    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: [text(w) for _ in range(w.rng.randrange(4))], [TypeError]))


def op_cleanTracebacks(w):
    r = w.rng
    types_ = [Ob(w), Ob(w), 5]
    tb = lambda w: r.choice([None, 0, *[Ob(w, {"tb_next": tb})] * 4])
    behind = {"__cause__": lambda w: r.choice([None, None, *pool]), "__context__": lambda w: r.choice([None, *pool]), "__traceback__": tb}
    pool = [Ob(w, behind) for _ in range(4)] + [r.choice([5, "x"])]
    test = Ob(w, {"failureException": lambda w: r.choice(types_)})
    return res("_clean_tracebacks", lambda w: [r.choice(types_), r.choice([None, *pool]), tb(w), test], {"_is_relevant_tb_level": boolish, "_remove_unittest_tb_frames": None}, lambda w: [(R, "type", w.fn("type", lambda w: r.choice(types_)))])(w)


def marked(w):
    """A dict, a list or a tuple with an object in it that may say that it is equal to '__unittest'"""
    r, l = w.rng, []

    def ask(key):
        later = any(type(x) is str and x == "__unittest" for x in behind(l, key))
        same = r.random() < .5
        w.call("in", ("__unittest", got), {}, lambda w: same or later, [TypeError, ValueError])
        return same
    key = Key(w, "__unittest", ask)
    l += [key, *r.sample(["__unittest", "a", 5, None], r.randrange(4))]
    r.shuffle(l)
    got = r.choice([tuple, lambda l: lis(w, *l), lambda l: lis(w, *l), dict.fromkeys, dict.fromkeys])(l)
    key.gives["ready"] = True
    return got


def op_isRelevant(w):
    names = lambda w: w.rng.choice([marked(w), marked(w), marked(w), marked(w), lis(w, "__unittest"), lis(w, "a", 5), lis(w), {}, {"__unittest": False}, {"a": 1, "__unittest": 1}, {"__unittes": 1}, "a__unittest", "", None, 5, ("__unittest",), ("a", 5), Has(w), Has(w)])
    return res("_is_relevant_tb_level", lambda w: [w.rng.choice([w.some(), *[Ob(w, {"tb_frame": lambda w: w.rng.choice([w.some(), *[Ob(w, {"f_globals": names})] * 9])})] * 9])], {})(w)


class Has(Ob):
    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish, [TypeError])


def op_removeFrames(w):
    tb = lambda w: w.rng.choice([None, 0, "", 5, *[Ob(w, {"tb_next": tb})] * 9])
    return res("_remove_unittest_tb_frames", lambda w: [tb(w)], {"_is_relevant_tb_level": lambda w: w.rng.choice([False, False, boolish(w)])})(w)


# signals.py
def signals(w, **more):
    return S, "signal", types.SimpleNamespace(SIGINT=2, SIG_DFL=0, SIG_IGN=1, default_int_handler=type("signal.default_int_handler", (), {}), getsignal=w.fn("signal.getsignal", more.get("now")), signal=w.fn("signal.signal", None, [ValueError]))


def op_interruptInit(w):
    d = w.rng.choice([0, 1, 0, 1, 2, True, False, w.some(), w.some()])
    x = self_(w, S._InterruptHandler, {"called": boolish, "z": lambda w: 1}, missing=.5)

    def run():
        with Patch((S, "isinstance", w.fn("isinstance", lambda w: w.rng.choice([True, True, boolish(w)]))), signals(w)):
            return x.__init__(d)
    return [d], x, ["called", "original_handler", "default_handler", "z"], run


def op_ignoring(w):
    """The function that __init__ makes for SIG_IGN is called."""
    a = [w.some(), w.some()]
    x = S._InterruptHandler.__new__(S._InterruptHandler)
    with Patch(signals(w)):
        x.__init__(1)
    f = x.default_handler
    names = ["called", "original_handler"]

    def run():
        with Patch(signals(w), (S, "_results", Results(w))):
            return f(*a)
    return a, x, names, run


class Results:
    def __init__(self, w):
        self.w = w
        self.keys = w.fn("_results.keys", lambda w: w.rng.choice([None, 5, *[tuple(w.rng.choice([w.some(), *[Ob(w, {"stop": method})] * 9]) for _ in range(w.rng.randrange(4)))] * 9]))
        self.pop = w.fn("_results.pop", boolish, [TypeError])

    def __setitem__(self, k, v):
        self.w.call("_results.__setitem__", (k, v), {}, None, [TypeError])


def op_interruptCall(w):
    bad(w)
    x = self_(w, S._InterruptHandler, {"called": boolish, "original_handler": lambda w: w.some(), "default_handler": method})
    a = [w.some(), w.some()]

    def run():
        with Patch(signals(w, now=lambda w: w.rng.choice([x, x, w.some(), None])), (S, "_results", Results(w))):
            return x(*a)
    return ["_InterruptHandler", *a], x, ["called", "original_handler", "default_handler"], run


def op_registerResult(w):
    a = w.some()

    def run():
        with Patch((S, "_results", Results(w))):
            return S.registerResult(a)
    return [a], None, [], run


def op_removeResult(w):
    a = w.some()

    def run():
        with Patch((S, "_results", Results(w))):
            return S.removeResult(a)
    return [a], None, [], run


def handling(w, f, *more):
    """With the global _interrupt_handler, which now and then is not there"""
    give = lambda w: w.rng.choice([None, None, w.some(), Ob(w)])
    there, h = w.rng.random() < .93, give(w)
    w.after = [lambda: setattr(S, "_interrupt_handler", None)]
    w.sets = [(S, "signals.", [lambda w: ("_interrupt_handler", give(w))])]

    def run():
        if there:
            S._interrupt_handler = h
        else:
            del S._interrupt_handler
        with Patch(signals(w), (S, "_InterruptHandler", w.fn("_InterruptHandler")), (S, "wraps", w.fn("functools.wraps", Ob)), *more):
            return f()
    return run, [["signals._interrupt_handler", val(h)]] if there else [], [("signals.", S, "_interrupt_handler")]


def op_installHandler(w):
    return [], None, [], *handling(w, lambda: S.installHandler())


def op_removeHandler(w):
    left, f = given(w, "method", some=lambda w, n: w.rng.choice([None, w.some()]))
    return Left([], *left), None, [], *handling(w, lambda: f(S.removeHandler))


def op_withoutHandler(w):
    m, (a, k) = method(w), U.args_of(w)
    with Patch((S, "wraps", lambda m: lambda f: f)):
        f = S.removeHandler(m if m is not None else 5)
    m = U.closure(f)["method"]
    bad(w, .1, .3)

    def run():
        with Patch(signals(w), (S, "removeHandler", w.fn("removeHandler"))):
            return f(*a, **k)
    return [m, a, k], None, [], run


def setup():
    U.OPS.clear()
    U.OPS.update({"w." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")})
    U.ERR += [IndexError, KeyError]
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"w.excInfo": 6, "w.cleanTracebacks": 6, "w.restoreStdout": 5, "w.setupStdout": 3, "w.addSubTest": 4, "w.removeFrames": 2, "w.interruptCall": 4, "w.resultRepr": 3, "w.wasSuccessful": 2, "w.flush": .1, "w.logsEnter": 6, "w.logsExit": 6, "w.logsInit": 2})


setup()

if __name__ == "__main__":
    import atexit
    if "--only" in sys.argv:            # the operations that begin so
        i = sys.argv.index("--only")
        only = sys.argv[i + 1].split(",")
        del sys.argv[i:i + 2]
        for n in [n for n in U.OPS if not any(n[2:].startswith(o) for o in only)]:
            del U.OPS[n]
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    warnings.simplefilter("ignore")
    common.main(U.gen_case, U.run_python)
