"""Differential test of Lib/unittest/runner.py.

    python3 difftest/textlibs_unittest_runner.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real method runs on a bare object of its class whose other methods, and the names of its module, are calls of the outside. A float is an object: `'%.3f' % x` is a call of this name, whose answer is the text, and a comparison with 0.001 is a call too.
"""

import functools
import sys
import types
import unittest.result as R
import unittest.runner as N
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
import textlibs_unittest_suite as SU
import textlibs_unittest_util as UU
from textlibs_pdbout import LEFT, Left, Patch, given
from textlibs_unittest import Ob, boolish, lis
from textlibs_unittest_rest import bad, info, method, ours, self_, some, system, text

assert N.TextTestRunner.resultclass is N.TextTestResult
old_val = U.val


class Default(Ob):
    """The class TextTestResult, where the runner has no other"""


def val(x):
    if type(x) is Default:
        return {"m": "TextTestResult"}
    if type(x) is float and x == 0.001:
        return {"m": "0.001"}
    if type(x) is types.FunctionType and x.__name__ == "<lambda>" and x.__module__ == N.__name__:
        return {"m": x.__qualname__}
    return old_val(x)


U.val = U.P.val = val


def order(name):
    return lambda self, other: self.w.call(name, (self, other), {}, boolish, [TypeError])


class Num(Ob):
    """A number of a class of its own; a float is one"""

    __hash__ = object.__hash__
    __lt__, __gt__, __eq__ = order("<"), order(">"), order("==")

    def __sub__(self, other):
        return self.w.call("-", (self, other), {}, moment, [TypeError])

    def __rsub__(self, other):
        return self.w.call("-", (other, self), {}, moment, [TypeError])

    def __index__(self):
        return self.w.call("operator.index", (self,), {}, lambda w: w.rng.choice([0, 1, 2, 5, -1, -2, -9, 10 ** 30]), [TypeError])

    def __float__(self):
        f = self.w.rng.choice([0.0, 1e-4, .0005, .0015, 2.5, 12.3456, 1e6 / 7, 1e22, -1.25, float("inf"), float("nan")])
        old, U.P.EXC = U.P.EXC, [e for e in U.P.EXC if not issubclass(e, TypeError)]    # `%` puts a text of its own in the place of a TypeError
        try:
            self.w.call("%.3f", (self,), {}, lambda w: "%.3f" % f, [ValueError, OverflowError])
        finally:
            U.P.EXC = old
        return f


def moment(w):
    return w.rng.choice([Num(w), Num(w), Num(w), Num(w), Num(w), 0, 3, -2, True, 2 ** 53 + 1, 10 ** 22 + 1, 10 ** 400, None, "x"])


COLOURS = ["fail", "reset", "passed", "warn", "fail_info"]


def theme(w):
    tint = lambda w: w.rng.choice(["", "", "\x1b[31m", "{", None, 5, Ob(w)])
    return w.rng.choice([w.some(), *[Ob(w, {n: tint for n in COLOURS})] * 25])


def themes(w):
    return N, "get_theme", w.fn("get_theme", lambda w: w.rng.choice([w.some(), *[Ob(w, {"unittest": theme})] * 25]))


def stream(w):
    return w.rng.choice([w.some(), *[Ob(w, {n: lambda w: w.rng.choice([w.some(), *[Ob(w)] * 40]) for n in ("write", "writeln", "flush")})] * 40])


many = lambda w: w.rng.choice([ours(w), ours(w), (), (w.some(),), "", "ab", None, 5, {}, {"k": 1}, SU.Lazy(w), SU.Lazy(w)])
RES = {"stream": stream, "showAll": boolish, "dots": boolish, "descriptions": boolish, "_theme": theme, "_newline": boolish, "durations": lambda w: w.some(), "errors": lambda w: w.some(), "failures": lambda w: w.some(), "unexpectedSuccesses": many,
       "separator1": lambda w: w.rng.choice(["==", w.some()]), "separator2": lambda w: w.rng.choice(["--", w.some()])}


def result(name, args, methods={}, patches=lambda w: [], sup=None, lack=(), attrs={}):
    def op(w):
        bad(w, 0, .01, .05)
        a = args(w)
        x = self_(w, N.TextTestResult, {k: v for k, v in {**RES, **attrs}.items() if k not in lack}, methods=methods)
        for n in ("separator1", "separator2", "unexpectedSuccesses"):
            if w.rng.random() < .5:
                vars(x).pop(n, 0)
        for n, r in (("showAll", .5), ("dots", .7)):
            if n in vars(x) and w.rng.random() < .5:
                object.__setattr__(x, n, w.rng.random() < r)
        what = [*patches(w)]
        if sup:
            f = w.fn("super()." + sup)
            what.append((R.TestResult, sup, lambda self, *a, **k: f(*a, **k)))

        def run():
            with Patch(*what):
                return getattr(x, name)(*a)
        return ["TextTestResult", *a], x, list(RES), run
    return op


# _WritelnDecorator
def op_writelnInit(w):
    x, a = self_(w, N._WritelnDecorator, {"stream": lambda w: w.some()}, missing=.5), w.some()
    return [a], x, ["stream"], lambda: x.__init__(a)


def op_writelnAttr(w):
    bad(w, 0, .2)
    x, a = self_(w, N._WritelnDecorator, {"stream": lambda w: w.some()}, missing=.2), w.rng.choice(["stream", "__getstate__", "write", "", "stream ", "Stream", "__setstate__", None, 5, Ob(w), Ob(w)])
    w.pairs = lambda: [("stream", a), ("__getstate__", a)]
    made = w.fn("AttributeError", U.some_exc)       # the exception for an attr that is no text

    def run():
        with Patch((N, "getattr", w.fn("getattr", None, [AttributeError])), (N, "AttributeError", lambda a: AttributeError(a) if type(a) is str else made(a))):
            return x.__getattr__(a)
    return [a], x, ["stream"], run


def op_writeln(w):
    bad(w, 0, .2)
    x = self_(w, N._WritelnDecorator, {"stream": lambda w: w.some()}, methods={"write": None})
    left, f = given(w, "arg", some=lambda w, n: w.rng.choice([boolish(w), text(w)]))
    return Left([], *left), x, ["stream"], lambda: f(x.writeln)


# TextTestResult
def op_textInit(w):
    bad(w, 0, .05, .2)
    a = [w.some(), w.some(), w.rng.choice([0, 1, 2, 5, -1, True, False, None, "1", Num(w), Num(w)])]
    x = self_(w, N.TextTestResult, RES, missing=.6)
    d = w.rng.choice([LEFT, w.some()])
    f = w.fn("super().__init__")

    def run():
        with Patch(themes(w), (R.TestResult, "__init__", lambda self, *a, **k: f(*a, **k))):
            return x.__init__(*a, **({} if d is LEFT else {"durations": d}))
    return Left(a, d), x, list(RES), run


def described(w):
    doc = lambda w: w.rng.choice(["a", "b\nc", "é", "", None, None, 5, True, ("a",), lis(w, 1), {"k": 1}])
    return [w.rng.choice([w.rng.choice([None, 5, "x"]), *[Ob(w, {"shortDescription": lambda w: method(w, doc, 20)})] * 9])]


STATUS = {"_write_status": None}
raised = lambda w: [w.some(), w.some()]
SUB = lambda w: [(N, "isinstance", w.fn("isinstance", boolish))]
op_getDescription = result("getDescription", described)
op_startTestT = result("startTest", some(1), {"getDescription": None}, sup="startTest")
op_writeStatus = result("_write_status", some(2), {"getDescription": None}, SUB)
op_addSubTestT = result("addSubTest", lambda w: [w.some(), w.rng.choice([w.some(), *[Ob(w)] * 15]), w.rng.choice([None, info(w), info(w), (w.some(), 1, 2), (w.some(), 1, 2), (w.some(), 1, 2)])], STATUS, lambda w: [(N, "issubclass", w.fn("issubclass", boolish, [TypeError]))], sup="addSubTest")
op_addSuccessT = result("addSuccess", some(1), STATUS, sup="addSuccess")
op_addErrorT = result("addError", raised, STATUS, sup="addError")
op_addFailureT = result("addFailure", raised, STATUS, sup="addFailure")
op_addSkipT = result("addSkip", raised, STATUS, sup="addSkip")
op_addExpectedT = result("addExpectedFailure", raised, STATUS, sup="addExpectedFailure")
op_addUnexpectedT = result("addUnexpectedSuccess", some(1), STATUS, sup="addUnexpectedSuccess")
op_printErrorsT = result("printErrors", some(0), {"getDescription": None, "printErrorList": None})


class Row(W.Members):
    """An iterable of a class of its own whose second member is what `second` gives: the text of `%.3f` for another object names a type, which the model has not"""

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: [w.some(), *[self.gives["second"](w) for _ in range(w.rng.choice([1, 1, 1, 0, 2]))]], [TypeError]))


def pair(w, second):
    """Two things in a tuple, or now and then something else"""
    r = w.rng
    a, b = w.some(), second(w)
    return r.choice([*[(a, b)] * 25, (), (a,), (a, b, a), lis(w, a, b), lis(w, a), "ab", "abc", {"a": 1, "b": 2}, None, 5, Row(w, {"second": second})])


class Errors(SU.Lazy):
    """One error after the other"""

    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: ErrorTurns(w, self.gives), [TypeError])


class ErrorTurns(Ob):
    def __next__(self):
        old, self.w.bad = self.w.bad, self.w.rng.choice([.2, .4])
        try:
            return self.w.call("next", (self,), {}, lambda w: pair(w, self.gives["err"]), [StopIteration, StopIteration, U.Stop2, KeyError])
        finally:
            self.w.bad = old

    def __iter__(self):
        return self


def op_printErrorList(w):
    err = lambda w: w.rng.choice([text(w), "Traceback\n", "%s", w.some(), U.nt(w), U.nt(w), (), (w.some(),), (w.some(), 2), (w.some(), 2, 3)])
    l = [pair(w, err) for _ in range(w.rng.randrange(4))]
    return result("printErrorList", lambda w: [w.rng.choice(["ERROR", "", w.some()]), w.rng.choice([lis(w, *l), lis(w, *l), lis(w, *l), tuple(l), None, 5, "ab", Errors(w, {"err": err}), Errors(w, {"err": err}), Errors(w, {"err": err})])], {"getDescription": None})(w)


# TextTestRunner
number = lambda w: w.rng.choice([None, 0, 1, 2, 3, -1, True, "1", Num(w), Num(w)])
RUN = {"stream": stream, "descriptions": lambda w: w.some(), "verbosity": lambda w: w.rng.choice([0, 1, 1, 2, 2, 3, True, None, Num(w)]), "failfast": lambda w: w.some(), "buffer": lambda w: w.some(), "tb_locals": lambda w: w.some(), "durations": number,
       "warnings": lambda w: w.rng.choice([None, None, "default", boolish(w)]), "resultclass": lambda w: method(w)}


def runner(name, args, methods={}, patches=lambda w: [], bads=(0, .01, .05)):
    def op(w):
        bad(w, *bads)
        a = args(w)
        x = self_(w, N.TextTestRunner, RUN, methods=methods, missing=.01)
        if w.rng.random() < .3:
            vars(x).pop("resultclass", 0)
        what = [(N.TextTestRunner, "resultclass", Default(w)), *patches(w)]

        def run():
            with Patch(*what):
                return getattr(x, name)(*a)
        return ["TextTestRunner", *a], x, list(RUN), run
    return op


def op_runnerInit(w):
    bad(w, 0, .3)
    x = self_(w, N.TextTestRunner, RUN, missing=.6)
    names = ["stream", "descriptions", "verbosity", "failfast", "buffer", "resultclass", "warnings"]
    left, f = given(w, *names)
    more = {n: w.rng.choice([LEFT, w.some()]) for n in ("tb_locals", "durations")}
    s, *others = system(w)

    def run():
        with Patch((N, "sys", s), (N, "_WritelnDecorator", w.fn("_WritelnDecorator")), (N.TextTestRunner, "resultclass", Default(w))):
            return f(functools.partial(x.__init__, **{n: v for n, v in more.items() if v is not LEFT}))
    return Left([], *left, *more.values()), x, list(RUN), run, *others


op_makeResult = runner("_makeResult", some(0), bads=(0, .1, .5))


def collected(w):
    return w.rng.choice([ours(w), ours(w), (), None, w.some(), W.Members(w)])


def rows(w):
    return lis(w, *[pair(w, moment) for _ in range(w.rng.randrange(5))])


HAS = {"separator2": lambda w: w.rng.choice(["--", w.some()])}
op_printDurations = runner("_printDurations", lambda w: [w.rng.choice([w.some(), *[Ob(w, {"collectedDurations": collected, **HAS})] * 15])], patches=lambda w: [(N, "sorted", w.fn("sorted", rows, [TypeError]))], bads=(0, .02, .02, .08))


def op_durKey(w):
    """The function that sorted gets as its key"""
    got = []
    x = self_(w, N.TextTestRunner, {}, sets=False)
    x.durations, x.stream, x.verbosity = 0, types.SimpleNamespace(writeln=lambda t: 0), 1
    with Patch((N, "sorted", lambda l, *, key, reverse: got.append(key) or [])):
        x._printDurations(types.SimpleNamespace(collectedDurations=[1]))
    a = w.rng.choice([(1, w.some()), (w.some(), w.some(), 3), (w.some(),), (), lis(w, 1, w.some()), lis(w, 1), "ab", "a", "", None, 5, W.Members(w), W.Members(w)])
    return [a], None, [], lambda: got[0](a)


class Manager(Ob):
    """What warnings.catch_warnings() gives"""

    def __enter__(self):
        return self.w.call("with", (self,))

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None, None, None, False, boolish(w)]))


class Sized(Ob):
    """Its len may be the end of map() too"""

    def __len__(self):
        old, self.w.bad = self.w.bad, self.w.rng.choice([self.w.bad, .3])
        try:
            return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(3), [TypeError, AttributeError, StopIteration, StopIteration, U.Stop2])
        finally:
            self.w.bad = old


def count(w):
    return w.rng.choice([(), (), (1,), (1, 2), "", "abc", lis(w), lis(w, 1), {}, {"k": 1}, None, 5, Sized(w), Sized(w), Sized(w)])


def op_run(w):
    r = w.rng
    hook = lambda w: w.rng.choice([None, w.some(), *[Ob(w)] * 25])
    ok = r.choice([boolish, lambda w: True, lambda w: False])
    n = r.choice([0, 0, 1, 1, 2, 7, True, False, None, "x", 10 ** 4300])
    size = r.choice([count, lambda w: (), lambda w: (1,) * w.rng.randrange(13)])
    res = lambda w: w.rng.choice([r.choice([None, 5, "x"]), *[Ob(w, {"startTestRun": hook, "stopTestRun": hook, "printErrors": lambda w: w.rng.choice([w.some(), *[Ob(w)] * 25]), "testsRun": lambda w: n, "wasSuccessful": lambda w: w.rng.choice([w.some(), *[Ob(w, ret=ok)] * 25]),
                                                  **{k: size for k in ("expectedFailures", "unexpectedSuccesses", "skipped", "failures", "errors")}, **HAS})] * 40])
    clock = types.SimpleNamespace(perf_counter=w.fn("time.perf_counter", lambda w: moment(w) if w.rng.random() < .1 else Num(w)))
    names = types.SimpleNamespace(catch_warnings=w.fn("warnings.catch_warnings", Manager), simplefilter=w.fn("warnings.simplefilter", None, [ValueError]))
    return runner("run", lambda w: [w.rng.choice([w.some(), *[Ob(w)] * 25])], {"_makeResult": res, "_printDurations": None}, lambda w: [(N, "registerResult", w.fn("registerResult")), (N, "time", clock), (N, "warnings", names), themes(w)], bads=(0, 0, .005, .02, .05))(w)


def setup():
    U.OPS.clear()
    U.OPS.update({"n." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"n.run": 25, "n.printDurations": 8, "n.printErrorList": 5, "n.printErrorsT": 5, "n.writeStatus": 4, "n.addSubTestT": 4, "n.getDescription": 2, "n.textInit": 2, "n.runnerInit": 2, "n.writelnInit": .3})


setup()

if __name__ == "__main__":
    if "--only" in sys.argv:            # the operations that begin so
        i = sys.argv.index("--only")
        only = sys.argv[i + 1].split(",")
        del sys.argv[i:i + 2]
        for n in [n for n in U.OPS if not any(n[2:].startswith(o) for o in only)]:
            del U.OPS[n]
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    warnings.simplefilter("ignore")
    common.main(U.gen_case, U.run_python)
