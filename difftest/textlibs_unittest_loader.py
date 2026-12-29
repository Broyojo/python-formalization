"""Differential test of Lib/unittest/loader.py: the tests of a class, of a module and of names.

    python3 difftest/textlibs_unittest_loader.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real function runs with the names of its module as calls of the outside; the real method runs on a bare loader.
"""

import sys
import types
import unittest.loader as L
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
import textlibs_unittest_util as UU
from textlibs_pdbout import Left, Patch, given
from textlibs_unittest import NEW, Lis, Ob, boolish, flag, lis
from textlibs_unittest_rest import bad, method, ours, self_, some

old_val = U.val
FEW = [None, True, 0, -7, "", "x"]


class MapOf:
    """`map(f, v)`, which nobody has asked for a member yet"""

    def __init__(self, w, f, v):
        self.f, self.v = f, v
        if isinstance(v, Ob):
            self.v = w.call("iter", (v,), {}, lambda w: tuple(w.some() for _ in range(2)), [TypeError])
        else:
            iter(v)


class Lst(list):
    """What `list(...)` makes; its sort is asked"""


class Named(Ob):
    """A class of the interpreter or of unittest, by its name"""


def val(x):
    if type(x) is Named:
        return {"m": x.gives["name"]}
    if type(x) is MapOf:
        return [{"m": "map"}, val(x.f), val(x.v)]
    if type(x) is list and id(x) not in NEW and id(x) not in U.OLD or isinstance(x, Lst):
        return {"d": {"d": [val(v) for v in x]}}
    if type(x) is set and id(x) in NEW:
        return {"d": [{"i": NEW[id(x)][0]}, {"i": NEW[id(x)][1]}, [{"m": "set"}, *x]]}
    return old_val(x)


U.val = U.P.val = val


def ident(cls):
    """Classes are known by their identity."""
    cls.__eq__, cls.__hash__ = object.__eq__, object.__hash__
    return cls


ident(Named)


@ident
class Cls(Ob):
    pass


class NE(Ob):
    __ne__ = U.op2("!=")
    __hash__ = object.__hash__


def loader(w, methods={}, **more):
    pats = lambda w: w.rng.choice([None, None, None, lis(w, "a*", w.some()), lis(w, "*"), (), ("x",), "ab", 5, Ob(w)])
    attrs = {"errors": ours, "suiteClass": lambda w: w.rng.choice([suite_class(w), suite_class(w), suite_class(w), None, 5]), "testMethodPrefix": lambda w: w.rng.choice(["test", "test", "", "te", "x", ("a", "test"), (), ("x", 5), None, 5]), "testNamePatterns": pats,
             "sortTestMethodsUsing": lambda w: w.rng.choice([None, 0, Ob(w), Ob(w)]), **more}
    own = {n: f for n, f in attrs.items() if n in ("errors", *more) or w.rng.random() < .3}
    x = self_(w, L.TestLoader, own, methods=methods, sets=False)
    w.sets = [*w.sets, (x, "self.", [lambda w, n=n, f=f: (n, f(w)) for n, f in own.items()])]
    return x


def suite_class(w):
    return Ob(w, ret=lambda w: w.rng.choice([None, *[w.some()] * 9]))


NAMES = ["errors", "suiteClass", "testMethodPrefix", "testNamePatterns", "sortTestMethodsUsing"]
YES = lambda p: lambda w: boolish(w) if w.rng.random() < .1 else w.rng.random() < p


def asks(w, inst=.5, sub=.5, cal=.8, abstract=.12, imports=None, dirs=None):
    """The names of the module. isinstance is asked with the class; its answers may be any."""
    named = {n: Named(w, {"name": n}) for n in ("TestCase", "FunctionTestCase", "TestSuite")}
    named["TestSuite"].__dict__["ret"] = lambda w: w.some()
    fmt = lambda: w.call("traceback.format_exc", (sys.exception(),), {}, lambda w: w.rng.choice([*FEW, "Traceback\n", Ob(w)]))

    def sort(l, *, key):
        if key is REAL:
            list.sort(l, key=key)
        else:
            def give(w):
                r = list(l)
                w.rng.shuffle(r)
                return tuple(r)
            l[:] = w.call("list.sort", (Lis(l),), {"key": key}, give, [TypeError, ValueError])

    Lst.sort = sort
    make = w.fn("functools.cmp_to_key")
    REAL = L.functools.cmp_to_key(L.util.three_way_cmp)
    return named, [
        (L, "isinstance", w.fn("isinstance", YES(inst) if not callable(inst) else inst)), (L, "issubclass", w.fn("issubclass", YES(sub), [TypeError])), (L, "callable", w.fn("callable", YES(cal))),
        (L, "inspect", types.SimpleNamespace(isabstract=w.fn("inspect.isabstract", YES(abstract)))), (L, "map", lambda f, v: MapOf(w, f, v)),
        (L, "dir", w.fn("dir", dirs)), (L, "__import__", w.fn("__import__", imports, [ImportError, ImportError, ModuleNotFoundError, ValueError])),
        (L, "traceback", types.SimpleNamespace(format_exc=fmt)), (L, "list", lambda x: Lst(x)), (L, "fnmatchcase", w.fn("fnmatchcase", YES(.4))),
        (L, "functools", types.SimpleNamespace(cmp_to_key=lambda f: REAL if f is L.util.three_way_cmp else make(f))),
        (L, "case", types.SimpleNamespace(TestCase=named["TestCase"], FunctionTestCase=named["FunctionTestCase"], skip=w.fn("case.skip"), SkipTest=L.case.SkipTest)),
        (L, "suite", types.SimpleNamespace(TestSuite=named["TestSuite"])), (L.TestLoader, "suiteClass", named["TestSuite"]), (L, "_FailedTest", w.fn("_FailedTest"))]


def with_asks(w, f, **k):
    named, patches = asks(w, **k)

    def run():
        with Patch(*patches):
            return f(named)
    return run


# the tests that stand for what failed
def handling(w, f):
    """f runs while an exception is handled, or none."""
    if w.rng.random() < .2:
        return None, f
    e = U.some_exc(w)

    def g(*a):
        try:
            raise e
        except BaseException:
            return f(*a)
    return e, g


def op_mkImport(w):
    bad(w, 0, .15)
    a = [w.some(), w.rng.choice([5, *[suite_class(w)] * 6])]
    e, f = handling(w, lambda n: L._make_failed_import_test(*a))
    return [*a, e], None, [], with_asks(w, f)


def op_mkLoad(w):
    bad(w, 0, .15)
    a = [w.some(), w.some(), w.rng.choice([5, *[suite_class(w)] * 6])]
    e, f = handling(w, lambda n: L._make_failed_load_tests(*a))
    return [*a, e], None, [], with_asks(w, f)


def op_mkTest(w):
    bad(w, 0, .3)
    a = [w.some(), w.some(), w.rng.choice([5, *[suite_class(w)] * 6]), w.some()]
    return a, None, [], with_asks(w, lambda n: L._make_failed_test(*a))


def op_mkSkipped(w):
    bad(w, 0, .15)
    a = [w.some(), w.rng.choice([w.some(), U.some_exc(w)]), w.rng.choice([5, *[suite_class(w)] * 6])]
    if isinstance(a[1], BaseException):
        a[1] = str(a[1])
    named, patches = asks(w)

    def run():
        with Patch(*patches, (L, "type", w.fn("type"))):
            return L._make_skipped_test(*a)
    return a, None, [], run


def op_splitExt(w):
    a = w.some()
    parts = lambda w: w.rng.choice([("a", ".py"), ("é", ""), (), "ab", "", None, 5, Members(w), lis(w, w.some()), (w.some(), 1)])

    def run():
        with Patch((L, "os", types.SimpleNamespace(path=types.SimpleNamespace(splitext=w.fn("os.path.splitext", parts, [TypeError]))))):
            return L._splitext(a)
    return [a], None, [], run


Members = W.Members


def failed(w):
    return self_(w, L._FailedTest, {"_exception": lambda w: w.rng.choice([U.some_exc(w), U.some_exc(w), w.some()]), "_testMethodName": lambda w: w.rng.choice(["a", "a", "b", "_exception", None, 5, NE(w)])}, missing=.2)


FT = ["_exception", "_testMethodName"]


def op_failedInit(w):
    x, a = failed(w), [w.some(), w.some()]

    def run():
        with Patch((L, "super", lambda *a: types.SimpleNamespace(__init__=w.fn("super().__init__")))):
            return x.__init__(*a)
    return a, x, FT, run


def names_of(w, x, n):
    w.pairs = lambda: [(n, x.__dict__.get("_testMethodName"))]


def op_failedAttr(w):
    x, n = failed(w), w.rng.choice(["a", "b", "zz", "__path__"])
    names_of(w, x, n)
    return [n], x, FT, lambda: getattr(x, n)


def op_testFailure(w):
    x = failed(w)
    names_of(w, x, "_exception")
    name = x.__dict__.get("_testMethodName")
    x.__dict__["_testMethodName"] = "a"
    f = x.a
    if name is None:
        del x.__dict__["_testMethodName"]
    else:
        x.__dict__["_testMethodName"] = name
    return [], x, FT, f


# TestLoader
class Base:
    def __init__(self):
        W.ME[id(self)][2].call("super().__init__")


class Loader(L.TestLoader, Base):
    pass


def op_loaderInit(w):
    bad(w, 0, .2)
    x = self_(w, Loader, {"errors": ours}, missing=.5)
    W.ME[id(x)] = "self", x, w

    def run():
        r = x.__init__()
        assert type(x.errors) is list and type(x._loading_packages) is set
        UU.fresh(w, x.errors, x._loading_packages)
        return r
    return [], x, ["errors", "_loading_packages"], run


def tests_class(w, **more):
    return Cls(w, {"runTest": method, "__path__": lambda w: w.some(), "__name__": lambda w: w.rng.choice(["K", "K", (), ("K",), ("a", 1), w.some()]), "__module__": lambda w: w.rng.choice(["m", "m", w.some()]), "__qualname__": lambda w: w.rng.choice(["K", "K.L", w.some()]), **more},
               ret=lambda w: w.rng.choice([w.some(), *[Cls(w, {n: method for n in ("test", "a", "b", "")})] * 6]))


def op_fromTestCase(w):
    bad(w, 0, .05, .2)
    names = lambda w: w.rng.choice([(), lis(w), lis(w, "a", "b"), lis(w, "a", "b"), ("x",), None, 0, 5, "", "ab", {}, Ob(w), Ob(w)])
    x = loader(w, {"getTestCaseNames": names})
    c = [tests_class(w)] * 9 + [None, 5, "a"]
    named, patches = asks(w, sub=.1)
    c = w.rng.choice(c + [named["TestCase"], named["FunctionTestCase"]])

    def run():
        with Patch(*patches):
            return x.loadTestsFromTestCase(c)
    return [c], x, NAMES, run


WORDS = ["test", "testA", "test_b", "test_é", "tes", "x", "", "a", "Test"]
words = lambda w: lis(w, *[w.rng.choice(WORDS) for _ in range(w.rng.randrange(6))])


def op_testNames(w):
    bad(w, 0, 0, .03, .1)
    old = w.call

    def call(name, args=(), kw={}, give=None, exc=None):
        return old(name, args, kw, give, [StopIteration, U.Stop2, AttributeError, ValueError] if name in ("getattr", "fnmatchcase", "bool", "callable") else exc)
    w.call = call
    x = loader(w)
    c = w.rng.choice([tests_class(w)] * 12 + [None, 5])
    return [c], x, NAMES, with_asks(w, lambda n: x.getTestCaseNames(c), dirs=lambda w: w.rng.choice([words(w), words(w), words(w), words(w), (), None, ("test",)]))


def module(w):
    f = lambda w: w.rng.choice([None, 5, Ob(w), Ob(w), Ob(w)])
    return w.rng.choice([5, *[Cls(w, {"load_tests": f, "__name__": lambda w: w.some(), **{n: lambda w: w.rng.choice([w.rng.choice(FEW), *[tests_class(w)] * 4]) for n in WORDS}})] * 12])


def op_fromModule(w):
    bad(w, 0, .05, .15)
    x = loader(w, {"loadTestsFromTestCase": None})
    m = module(w)
    left, f = given(w, "pattern")
    kept = x.loadTestsFromModule

    def run(named):
        k = {} if left[0] is U.P.LEFT else {"pattern": left[0]}
        return kept(m, **k)
    named, patches = asks(w, inst=.8, sub=.8, dirs=words)
    for n in WORDS:
        if type(m) is Cls and w.rng.random() < .3:
            m.gives[n] = lambda w: named[w.rng.choice(["TestCase", "FunctionTestCase"])]

    def go():
        with Patch(*patches):
            return run(named)
    return Left([m], *left), x, NAMES, go


def op_fromName(w):
    bad(w, 0, .1, .25, .5)
    x = loader(w, {"loadTestsFromModule": None, "loadTestsFromTestCase": None})
    named, patches = asks(w, inst=w.rng.choice([.2, .4, .6]), sub=.7, imports=lambda w: thing(w, 0))

    def thing(w, d):
        return w.rng.choice([w.rng.choice(FEW), named["TestCase"], named["FunctionTestCase"], *[tests_class(w, **{n: lambda w: thing(w, d + 1) for n in ("a", "b", "", "é")})] * 12])
    for c in named.values():
        c.gives.update({n: lambda w: thing(w, 1) for n in ("a", "b", "", "é")})
    n = w.rng.choice([None, 5, *[".".join(w.rng.choice(["a", "b", "", "é"]) for _ in range(w.rng.choice([1, 1, 2, 2, 3, 4])))] * 12])
    left, f = given(w, "module", some=lambda w, n: w.rng.choice([None, thing(w, 0), thing(w, 0), thing(w, 0)]))

    def run():
        with Patch(*patches):
            return f(x.loadTestsFromName, n)
    return Left([n], *left), x, NAMES, run


def op_fromNames(w):
    bad(w, 0, .1)
    x = loader(w, {"loadTestsFromName": None})
    n = w.rng.choice([None, 5, "ab", (), lis(w, "a", "b.c", w.some()), lis(w, "a"), ("a", None), Members(w), {"a": 1}])
    left, f = given(w, "module")
    return Left([n], *left), x, NAMES, with_asks(w, lambda named: f(x.loadTestsFromNames, n))


def setup():
    U.OPS.clear()
    U.OPS.update({"l." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"l.fromName": 14, "l.fromModule": 7, "l.testNames": 7, "l.fromTestCase": 5, "l.mkSkipped": 2, "l.splitExt": 2, "l.mkImport": 2, "l.mkLoad": 2})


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
