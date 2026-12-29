"""Differential test of Lib/unittest/suite.py.

    python3 difftest/textlibs_unittest_suite.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real method runs on a bare object of its class whose other methods, and the names of its module, are calls of the outside.
"""

import sys
import types
import unittest.suite as S
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
import textlibs_unittest_util as UU
from textlibs_pdbout import Left, Patch, given, make
from textlibs_unittest import Ob, boolish, flag, lis
from textlibs_unittest_rest import bad, method, ours, self_, some

old_val = U.val
FEW = [None, True, 0, -7, "", "x"]


def val(x):
    if type(x) is Test:         # isinstance would ask for its class
        return {"o": x.n}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    return old_val(x)


U.val = U.P.val = val


class Number(W.ROb):
    """It can be added to, and what comes out too"""

    def __add__(self, other):
        return self.w.call("+", (self, other), {}, number, [TypeError])

    def __radd__(self, other):
        return self.w.call("+", (other, self), {}, number, [TypeError])


class Test(W.ROb):
    """A test: its class is asked too"""

    def __getattribute__(self, n):
        if n == "__class__":
            return self.w.call("getattr", (self, n), {}, self.gives.get(n), [AttributeError])
        return super().__getattribute__(n)


class Suite(S.BaseTestSuite):
    def __iter__(self):
        return iter(W.ME[id(self)][2].call("iter", (self,), {}, W.ME[id(self)][3], [TypeError]))


class Suite2(S.TestSuite):
    __iter__ = Suite.__iter__


Suite.__name__, Suite2.__name__ = "BaseTestSuite", "TestSuite"


class ExceptionGroup(Exception):
    """An ExceptionGroup whose exceptions are asked"""

    def __init__(self, *a):
        pass

    @property
    def exceptions(self):
        return NOW[0].call("getattr", (self, "exceptions"), {}, lambda w: w.rng.choice([None, 5, *[tuple(U.some_exc(w) for _ in range(w.rng.randrange(4)))] * 8]))


NOW = [None]
Members = W.Members


def number(w):
    return w.rng.choice([0, 1, 5, -2, True, None, "a", "", 10 ** 4300, Number(w), Number(w)])


def test(w, **more):
    """A test, a suite, or something else"""
    return w.rng.choice([w.rng.choice(FEW), *[Test(w, {"countTestCases": lambda w: method(w, number), "debug": method, **more})] * 12])


def tests(w):
    return tuple(test(w) for _ in range(w.rng.randrange(4)))


def many(w):
    """What an iteration over self gives: always members, for the answer of `iter` is that"""
    return tests(w)


SUITE = {"_tests": lambda w: w.rng.choice([ours(w), ours(w), ours(w), (test(w),), (), "ab", None, 5, Items(w), Items(w)]), "_removed_tests": number, "_cleanup": boolish}


class Items(Ob):
    """It is asked for its places"""

    def __getitem__(self, i):
        return self.w.call("[]", (self, i), {}, test, [TypeError, IndexError])

    def __setitem__(self, i, v):
        self.w.call("[]=", (self, i, v), {}, None, [TypeError])


def suite(w, cls=Suite, iter=many, methods={}, **more):
    x = self_(w, cls, {**SUITE, **more}, methods=methods)
    W.ME[id(x)] = "self", x, w, iter
    return x


NAMES = ["_tests", "_removed_tests", "_cleanup"]


def asks(w, **more):
    """The names of the module that are asked"""
    return [(S, "isinstance", w.fn("isinstance", more.get("kind", flag))), (S, "util", types.SimpleNamespace(strclass=w.fn("util.strclass", lambda w: w.rng.choice(["a.B", w.some()]))))]


def op_callIfExists(w):
    bad(w, .1, .3)
    a = [w.rng.choice([None, 5, *[Ob(w, {"f": method})] * 6]), "f"]
    return a, None, [], lambda: S._call_if_exists(*a)


def op_isNotSuite(w):
    bad(w, .1, .5)
    a = w.some()

    def run():
        with Patch((S, "iter", w.fn("iter", None, [TypeError]))):
            return S._isnotsuite(a)
    return [a], None, [], run


def op_baseInit(w):
    left, f = given(w, "tests")
    x = suite(w, methods={"addTests": None})
    w.watch = [(x, "_tests")]
    return Left([], *left), x, NAMES, lambda: f(x.__init__)


def base(name, args, patches=lambda w: [], cls=Suite, methods={}, **more):
    def op(w):
        bad(w, 0, .03, .15)
        a = args(w)
        x = suite(w, cls, methods=methods, **more)

        def run():
            with Patch(*patches(w)):
                return getattr(x, name)(*a)
        return [cls.__name__, *a], x, NAMES, run
    return op


words = lambda w: tuple(w.some() for _ in range(w.rng.randrange(4)))
op_baseRepr = base("__repr__", some(0), asks, iter=words)
op_countTests = base("countTestCases", some(0))


class Lazy(Ob):
    """It is asked for an iterator, and this for one test after the other"""

    def __iter__(self):
        return self.w.call("iter", (self,), {}, Turns, [TypeError])


class Turns(Ob):
    def __iter__(self):
        return self

    def __next__(self):
        old, self.w.bad = self.w.bad, self.w.rng.choice([.2, .4])
        try:
            return self.w.call("next", (self,), {}, lambda w: w.some(), [StopIteration, StopIteration, StopIteration, U.Stop2, ValueError])
        finally:
            self.w.bad = old


def adds(w):
    """A list, or something else in its place: only an object has an append then"""
    return w.rng.choice([ours(w), ours(w), ours(w), ours(w), (), (w.some(),), "ab", None, 5, {}, Ob(w, {"append": method}), Ob(w, {"append": method})])


def op_addTest(w):
    bad(w, 0, .05, .2)
    x = suite(w, _tests=adds)
    a = w.some()

    def run():
        with Patch((S, "isinstance", w.fn("isinstance", boolish)), (S, "callable", w.fn("callable", lambda w: w.rng.random() < .8)), (S, "issubclass", w.fn("issubclass", flag, [TypeError]))):
            return x.addTest(a)
    return ["BaseTestSuite", a], x, NAMES, run


def op_baseIter(w):
    x = suite(w)

    def run():
        with Patch((S, "iter", w.fn("iter", None, [TypeError]))):
            return S.BaseTestSuite.__iter__(x)
    return ["BaseTestSuite"], x, NAMES, run


op_addTests = base("addTests", lambda w: [w.rng.choice([words(w), words(w), None, 5, "ab", {}, {"a": 1, 5: 2}, lis(w, 1, None), *[Lazy(w)] * 5])], lambda w: [(S, "isinstance", w.fn("isinstance", lambda w: w.rng.random() < .1))], methods={"addTest": None})


def op_baseEq(w):
    pool = [None, 1, True, "a", Ob(w), Ob(w), Ob(w)]
    items = lambda w: tuple(w.rng.choice(pool) for _ in range(w.rng.choice([0, 1, 2, 2, 2, 3, 3])))
    x = suite(w, iter=items)
    o = w.rng.choice([5, items(w), items(w), Pool(w, items), Pool(w, items)])
    sides = []

    def swapped(a, b):
        """The first pair that is left with these two tells which side each stands on."""
        while sides:
            x, y = sides.pop(0)
            if (x is a and y is b) or (x is b and y is a):
                return x is not a
        raise U.P.Shape("no pair")
    w.swapped = swapped

    def run():
        got = []
        old = w.call

        def call(name, args=(), kw={}, give=None, exc=None):
            r = old(name, args, kw, give, exc)
            if name == "iter":
                got.append(r)
                if type(r) is tuple and len(got) == 2:
                    sides[:] = zip(*got)
            return r
        w.call = call
        if type(o) is tuple:
            got_o = o
            real = x

            def call2(name, args=(), kw={}, give=None, exc=None):
                r = old(name, args, kw, give, exc)
                if name == "iter" and args[0] is real and type(r) is tuple:
                    sides[:] = zip(r, got_o)
                return r
            w.call = call2
        with Patch(*asks(w, kind=lambda w: w.rng.random() < .9)):
            return x.__eq__(o)
    return ["BaseTestSuite", o], x, NAMES, run


class Pool(Ob):
    def __init__(self, w, items):
        super().__init__(w)
        object.__setattr__(self, "gives", {"items": items})

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, self.gives["items"], [TypeError]))


def result(w, **more):
    """A result; what is written into it is asked again"""
    return w.rng.choice([w.rng.choice(FEW), *[Ob(w, {"shouldStop": lambda w: w.rng.random() < .1, "_testRunEntered": lambda w: w.rng.choice([False, False, False, True, 0, None]), "_moduleSetUpFailed": lambda w: w.rng.random() < .15, "addSkip": lambda w: w.rng.choice([None, *[method(w)] * 4]), "addError": method, **more})] * 25])


op_baseRun = base("run", lambda w: [result(w)], methods={"_removeTestAtIndex": None})
op_baseDebug = base("debug", some(0))


def op_removeTest(w):
    bad(w, 0, .1, .3)
    x = suite(w)
    i = w.rng.choice([0, 0, 0, 1, 1, 2, 3, -1, -2, -3])
    if type(x.__dict__.get("_tests")) is list:
        l = x._tests
        l[:] = [test(w) for _ in range(w.rng.randrange(4))]
    return ["BaseTestSuite", i], x, NAMES, lambda: x._removeTestAtIndex(i)


def op_baseCall(w):
    a, k = U.args_of(w)
    k.pop("self", 0)
    x = suite(w, methods={"run": None})
    return ["BaseTestSuite", a, k], x, NAMES, lambda: x(*a, **k)


# TestSuite
def class_(w, r=None):
    """A class with its fixtures; under a test of the runner now and then it is a type"""
    exc = lambda w: (ValueError, U.some_exc(w), None)
    info = lambda w: w.rng.choice([None, 5, *[tuple(w.rng.choice([exc(w), exc(w), exc(w), exc(w), exc(w), (1,), (), None, Members(w)]) for _ in range(w.rng.randrange(3)))] * 6])
    has = lambda w: w.rng.choice([None, *[method(w)] * 5])
    return w.rng.choice([int, 5, *[Ob(w, {"_classSetupFailed": lambda w: w.rng.random() < .1, "__unittest_skip__": lambda w: w.rng.random() < .1, "setUpClass": has, "tearDownClass": has, "doClassCleanups": has, "tearDown_exceptions": info, "__module__": lambda w: w.rng.choice(["m", "n", Ob(w)])})] * 12])


def classes(w):
    return [class_(w) for _ in range(3)] + [None]


def running(w, name, n, methods={}, rest=lambda w: []):
    """A method of the suite that gets a test and the result"""
    pool = classes(w)
    now = []

    def cls(w):
        c = w.rng.choice(pool[:3])
        now.append(c)
        return c

    def prev(w):
        c = w.rng.choice(pool + pool[:3])
        now[:] = [c]
        return c
    w.pairs = lambda: PAIRS(now)
    NOW[0] = w
    t, r = test(w, __class__=cls), result(w, _previousTestClass=prev)
    x = suite(w, Suite2, methods=methods)

    def run():
        with Patch(*asks(w, kind=lambda w: w.rng.random() < .15), (S, "_call_if_exists", w.fn("_call_if_exists")), (S, "sys", types.SimpleNamespace(modules=Modules(w))), (S, "ExceptionGroup", ExceptionGroup),
                   (S, "case", types.SimpleNamespace(doModuleCleanups=w.fn("case.doModuleCleanups", None, [ExceptionGroup, ValueError]), SkipTest=S.case.SkipTest, TestCase=S.case.TestCase)), *rest(w)):
            return getattr(x, name)(*[t, r][-n:])
    return ["TestSuite", *[t, r][-n:]], x, NAMES, run


def PAIRS(now):
    """The class of the test is on the left, the one from before on the right."""
    return [(now[-1], now[0])] if len(now) > 1 else [(type(None), now[0]), (int, now[0]), (bool, now[0]), (str, now[0])] if now else []


class Modules:
    def __init__(self, w):
        self.w = w

    def __getitem__(self, m):
        has = lambda w: w.rng.choice([None, *[method(w)] * 5])
        return self.w.call("sys.modules.__getitem__", (m,), {}, lambda w: w.rng.choice([None, *[Ob(w, {"setUpModule": has, "tearDownModule": has})] * 9]), [KeyError])


def op_classSetUp(w):
    bad(w, 0, .1, .2)
    return running(w, "_handleClassSetUp", 2, {"_createClassOrModuleLevelException": None})


def op_tearDownPrevious(w):
    bad(w, 0, .1, .2)
    return running(w, "_tearDownPreviousClass", 2, {"_createClassOrModuleLevelException": None})


def op_previousModule(w):
    return running(w, "_get_previous_module", 1)


def op_moduleFixture(w):
    bad(w, 0, .1, .2, .3)
    a = running(w, "_handleModuleFixture", 2, {"_createClassOrModuleLevelException": None, "_get_previous_module": lambda w: w.rng.choice(["m", "k", None, Ob(w)]), "_handleModuleTearDown": None})
    seen = []
    old = w.call

    def call(name, args=(), kw={}, give=None, exc=None):
        r = old(name, args, kw, give, exc)
        if name == "self._get_previous_module":
            seen.append(r)
        if name == "getattr" and args[1] == "__module__":
            seen.append(r)
        return r
    w.call = call
    w.pairs = lambda: [(seen[1], seen[0])] if len(seen) > 1 else [("builtins", seen[0])] if seen else []
    return a


def op_moduleTearDown(w):
    bad(w, 0, .1, .2, .3)
    return running(w, "_handleModuleTearDown", 1, {"_createClassOrModuleLevelException": None, "_get_previous_module": lambda w: w.rng.choice(["m", "k", "m", "m", "m", None, Ob(w)])})


def op_suiteRun(w):
    bad(w, 0, 0, .02, .1)
    pool = classes(w)[:3]
    x = suite(w, Suite2, iter=lambda w: tuple(test(w, __class__=lambda w: w.rng.choice(pool)) for _ in range(w.rng.randrange(4))), methods={n: None for n in ("_removeTestAtIndex", "_tearDownPreviousClass", "_handleModuleFixture", "_handleClassSetUp", "_handleModuleTearDown")})
    left, f = given(w, "debug", some=lambda w, n: boolish(w))
    r = result(w)

    def run():
        with Patch((S, "_isnotsuite", w.fn("_isnotsuite", lambda w: w.rng.choice([True, True, boolish(w)])))):
            return f(x.run, r)
    return Left([r], *left), x, NAMES, run


def op_suiteDebug(w):
    x = suite(w, Suite2, methods={"run": None})

    def run():
        with Patch((S, "_DebugResult", w.fn("_DebugResult"))):
            return x.debug()
    return ["TestSuite"], x, NAMES, run


def op_createLevel(w):
    a = [w.some() for _ in range(4)]
    left, f = given(w, "info")
    x = suite(w, Suite2, methods={"_addClassOrModuleLevelException": None})
    return Left(a, *left), x, NAMES, lambda: f(x._createClassOrModuleLevelException, *a)


def op_addLevel(w):
    bad(w, 0, .1, .2)
    try:
        raise U.some_exc(w)
    except BaseException as e:
        exc = e
    a = [result(w), exc, w.some()]
    left, f = given(w, "info", some=lambda w, n: w.rng.choice([None, (), Ob(w), (ValueError, exc, None)]))
    x = suite(w, Suite2)

    def run():
        with Patch((S, "_ErrorHolder", w.fn("_ErrorHolder")), (S, "isinstance", w.fn("isinstance", boolish)), (S, "case", types.SimpleNamespace(SkipTest=S.case.SkipTest))):
            return f(x._addClassOrModuleLevelException, *a)
    return Left(a, *left), x, NAMES, run


# _ErrorHolder
def holder(name, n=0, methods={}):
    def op(w):
        x = self_(w, S._ErrorHolder, {"description": lambda w: w.some()}, methods=methods, missing=.1)
        a = [w.some() for _ in range(n)]
        return ["_ErrorHolder", *a], x, ["description"], lambda: getattr(x, name)(*a)
    return op


def op_holderInit(w):
    x, d = self_(w, S._ErrorHolder, {"description": lambda w: w.some()}, missing=.5), w.some()
    return [d], x, ["description"], lambda: x.__init__(d)


op_holderId, op_holderRepr = holder("id"), holder("__repr__")
op_holderStr, op_holderCall = holder("__str__", methods={"id": None}), holder("__call__", 1, {"run": None})
op_holderZero = holder("countTestCases")


def op_holderNone(w):
    return w.rng.choice([holder("shortDescription"), holder("run", 1)])(w)


def setup():
    U.OPS.clear()
    U.OPS.update({"s." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"s.classSetUp": 9, "s.tearDownPrevious": 12, "s.moduleFixture": 9, "s.moduleTearDown": 9, "s.suiteRun": 9, "s.baseRun": 4, "s.removeTest": 5, "s.countTests": 3, "s.baseEq": 5, "s.addLevel": 5, "s.addTest": 3, "s.addTests": 3, "s.baseRepr": 3, **{"s.holder" + n: .4 for n in ("Init", "Id", "Repr", "Str", "Call", "Zero", "None")}})


setup()

if __name__ == "__main__":
    if "--only" in sys.argv:            # the operations that begin so
        i = sys.argv.index("--only")
        only = sys.argv[i + 1].split(",")
        del sys.argv[i:i + 2]
        for n in [n for n in U.OPS if not any(n[2:].startswith(o) for o in only)]:
            del U.OPS[n]
    warnings.simplefilter("ignore")
    common.main(U.gen_case, U.run_python)
