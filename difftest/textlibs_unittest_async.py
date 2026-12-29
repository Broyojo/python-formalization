"""Differential test of Lib/unittest/async_case.py.

    python3 difftest/textlibs_unittest_async.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real method runs on a bare object of its class whose other methods, the runner, the context and the methods of TestCase are calls of the outside. A coroutine of the module is run to its end by send(None); an object that is awaited is a call.
"""

import sys
import types
import unittest.async_case as A
import unittest.case as C
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
from textlibs_pdbout import Left, Patch, given
from textlibs_unittest import Ob, args_of, boolish
from textlibs_unittest_rest import bad, method, self_, some

old_val = U.val


def val(x):
    if type(x) is types.MethodType and id(x.__self__) in W.ME:
        return {"m": W.ME[id(x.__self__)][0] + "." + x.__name__}
    return old_val(x)


U.val = U.P.val = W.val = val


class Case(A.IsolatedAsyncioTestCase):
    """Its objects are bare: the end of one is not a part of the test"""

    def __del__(self):
        pass


class Coming(Ob):
    """It can be awaited"""

    def __await__(self):
        old, U.P.EXC = U.P.EXC, [e for e in U.P.EXC if not issubclass(e, StopIteration)]      # a StopIteration would be the end of the wait, with its value
        try:
            return self.w.call("await", (self,))
        finally:
            U.P.EXC = old
        yield


def whole(co):
    try:
        co.send(None)
    except StopIteration as e:
        return e.value
    raise AssertionError("suspended")


some_runner = lambda w: w.rng.choice([w.some(), *[Ob(w, {n: method for n in ("get_loop", "run", "close")})] * 9])
RUNNER = {"_asyncioRunner": lambda w: w.rng.choice([None, some_runner(w), some_runner(w), some_runner(w), some_runner(w)]), "_asyncioTestContext": lambda w: w.rng.choice([w.some(), *[Ob(w, {"run": method})] * 20])}


def case(name, args=some(0), methods={}, patches=lambda w: [], sup=None, attrs=RUNNER, runs=lambda x: x, missing=.02, calls=False):
    """calls: function, *args, **kwargs"""
    def op(w):
        bad(w, 0, .04, .15)
        a = args(w)
        x = self_(w, Case, attrs, methods=methods, missing=missing)
        what = patches(w)
        if sup:
            f = w.fn("super()." + sup)
            what.append((C.TestCase, sup, lambda self, *a, **k: f(*a, **k)))
        k = {}
        shown = ["Case", *a]
        if calls:
            t, k = args_of(w)
            shown += [t, k]
            a = [*a, *t]
        left = []
        if name in ("__init__", "run"):
            left, f_ = given(w, "methodName" if name == "__init__" else "result")

        def run():
            with Patch(*what):
                m = getattr(x, name)
                return runs(f_(m) if left else m(*a, **k))
        return Left(shown, *left), x, list(attrs), run
    return op


def op_del(w):
    bad(w, 0, .15)
    x = self_(w, Case, RUNNER, methods={"_tearDownAsyncioRunner": None}, missing=.1)
    return ["Case"], x, list(RUNNER), lambda: A.IsolatedAsyncioTestCase.__del__(x)


def op_enterAsync(w):
    bad(w, .05, .1, .3)
    cm, r = w.some(), w.rng
    enter = lambda w: method(w, lambda w: r.choice([*[Coming(w)] * 9, None, 5, "x"]))
    c = Ob(w, {"__aenter__": enter})
    x = self_(w, Case, {}, methods={"addAsyncCleanup": None})

    def run():
        with Patch((A, "type", w.fn("type", lambda w: c))):
            return whole(x.enterAsyncContext(cm))
    return ["Case", cm], x, [], run


ask = lambda w: [(A, "inspect", types.SimpleNamespace(iscoroutinefunction=w.fn("inspect.iscoroutinefunction", boolish)))]
callee = lambda w: [method(w)]
op_asyncInit = case("__init__", sup="__init__", missing=.6, patches=lambda w: [(A, "contextvars", types.SimpleNamespace(copy_context=w.fn("contextvars.copy_context")))])
op_asyncSetUp = case("asyncSetUp", runs=whole)
op_asyncTearDown = case("asyncTearDown", runs=whole)
op_addAsyncCleanup = case("addAsyncCleanup", some(1), {"addCleanup": None}, calls=True)
op_callSetUp = case("_callSetUp", methods={"_callAsync": None})
op_callTearDown = case("_callTearDown", methods={"_callAsync": None})
op_callCleanup = case("_callCleanup", some(1), {"_callMaybeAsync": None}, calls=True)
op_callTest = case("_callTestMethod", some(1), {"_callMaybeAsync": None}, lambda w: [(A, "warnings", types.SimpleNamespace(warn=w.fn("warnings.warn"))), (A, "type", w.fn("type", lambda w: Ob(w, {"__name__": lambda w: w.rng.choice(["int", "é'", None, Ob(w)])})))])
op_callAsync = case("_callAsync", callee, {}, ask, calls=True)
op_callMaybe = case("_callMaybeAsync", callee, {}, ask, calls=True)
op_setupRunner = case("_setupAsyncioRunner", patches=lambda w: [(A, "asyncio", types.SimpleNamespace(Runner=w.fn("asyncio.Runner")))], attrs={"_asyncioRunner": lambda w: w.rng.choice([None, None, None, w.some()]), "loop_factory": lambda w: w.some()}, missing=.1)
op_tearRunner = case("_tearDownAsyncioRunner")
BOTH = {"_setupAsyncioRunner": None, "_tearDownAsyncioRunner": None}
op_asyncRun = case("run", methods=BOTH, sup="run")
op_asyncDebug = case("debug", methods=BOTH, sup="debug")


def setup():
    U.OPS.clear()
    U.OPS.update({"y." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"y.enterAsync": 4, "y.callAsync": 3, "y.callMaybe": 3, "y.callTest": 3, "y.asyncSetUp": .1, "y.asyncTearDown": .1})


setup()

if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    warnings.simplefilter("ignore")
    common.main(U.gen_case, U.run_python)
