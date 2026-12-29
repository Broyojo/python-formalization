"""Differential test of Lib/unittest/main.py, and of __dir__ and __getattr__ of Lib/unittest/__init__.py.

    python3 difftest/textlibs_unittest_main.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real method runs on a bare object of its class whose other methods, and the names of its module, are calls of the outside.
"""

import argparse
import builtins
import functools
import sys
import types
import unittest
import unittest.loader
import unittest.main as M
import warnings

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
import textlibs_unittest_suite as SU
from textlibs_pdbout import LEFT, Left, Patch
from textlibs_unittest import NEW, Ob, boolish, lis
from textlibs_unittest_rest import FEW, bad, method, ours, self_, some, text

M = sys.modules["unittest.main"]
old_val, IMPORT = U.val, builtins.__import__


class Default(Ob):
    """The class TextTestRunner"""


def val(x):
    if type(x) is Default:
        return {"m": "TextTestRunner"}
    if x is unittest.loader.defaultTestLoader:
        return {"m": "loader.defaultTestLoader"}
    if type(x) is slice:
        return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)]
    if type(x) is types.MethodType and id(x.__self__) in W.ME:
        return {"m": W.ME[id(x.__self__)][0] + "." + x.__name__}
    return old_val(x)


U.val = U.P.val = W.val = val


class World(U.World):
    """A new list that is an argument of a call gets its name there"""

    def call(self, name, args=(), kw={}, give=None, exc=None):
        self.scan([*args, *kw.values()])
        return super().call(name, args, kw, give, exc)


U.World = World


class Argv(Ob):
    """A sequence of a class of its own"""

    def __getitem__(self, i):
        return self.w.call("[]", (self, i), {}, word)

    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4), [TypeError])


class Holder(Ob):
    """It says itself what is in it"""

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish)


class Table(dict):
    """The text of a dict is a question, as that of a list"""

    def __str__(self):
        return self.w.call("str", (self,), {}, text)


class Keys(Table):
    """A dict with an object among its keys: whether a text is in it is one question"""
    __contains__ = Holder.__contains__


class Str(Ob):
    """A text of a class of its own"""

    def __init__(self, w):
        super().__init__(w, {"split": lambda w: Ob(w, ret=lambda w: lis(w, *[w.rng.choice(["a", "b", "", "c"]) for _ in range(w.rng.choice([1, 2, 2, 3, 0]))]))})


def is_str(w):
    """`isinstance(x, str)` is a question; it is true for an object of the class Str too, whose split gives a list of texts"""
    f = lambda x, t: w.call("isinstance", (x, t), {}, lambda w: isinstance(x, (str, Str)))
    return M, "isinstance", f


Lazy = SU.Lazy
word = lambda w: w.rng.choice(["discover", "Discover", "DISCOVER", "discover ", "d\u0130scover", "discove", "", "-v", "a.b", "x", None, 5, Ob(w, {"lower": lambda w: Ob(w, ret=lambda w: w.rng.choice(["discover", "x", Ob(w), 5]))})])


def argvs(w):
    l = [word(w) for _ in range(w.rng.randrange(5))]
    return w.rng.choice([lis(w, *l), lis(w, *l), lis(w, *l), tuple(l), tuple(l), Argv(w), Argv(w), "", "a", "abc", None, 5, {}, {"a": 1}])


def many(w, Lazy=Lazy):
    l = [w.some() for _ in range(w.rng.randrange(4))]
    return w.rng.choice([lis(w, *l), lis(w, *l), ours(w), tuple(l), "", "ab", None, 5, {}, {"k": 1}, Lazy(w), Lazy(w), Lazy(w)])


parser = lambda w: w.rng.choice([w.some(), *[Ob(w, {n: method for n in ("add_argument", "parse_args", "print_help", "format_help")})] * 30])
_plain = Ob.__getattribute__


def _sized(self, n):
    """`skipped` of an object without rules: len() is asked of it, so it must be a value or an object that notes this call"""
    if n == "skipped" and n not in self.gives:
        return self.w.call("getattr", (self, n), {}, lambda w: w.rng.choice([Argv(w), Argv(w), (), "ab", None, 5]), [AttributeError])
    return _plain(self, n)


Ob.__getattribute__ = _sized
result = lambda w: w.rng.choice([w.some(), *[Ob(w, {"wasSuccessful": lambda w: method(w, lambda w: w.rng.choice([True, True, boolish(w)]), 30), "testsRun": lambda w: w.rng.choice([0, 0, 0, False, 1, -1, None, Ob(w)]),
                                             "skipped": lambda w: w.rng.choice([(), (), lis(w), (1,), lis(w, 1), "", "ab", None, 5, {}, Argv(w)])})] * 30])
tests = lambda w: w.rng.choice([None, (), lis(w), lis(w, "a"), ("a", "b"), boolish(w)])
loads = ("discover", "loadTestsFromModule", "loadTestsFromNames")
A = {"module": lambda w: w.rng.choice([None, None, w.some()]), "verbosity": some(1), "failfast": lambda w: w.rng.choice([None, boolish(w)]), "catchbreak": lambda w: w.rng.choice([None, boolish(w)]), "buffer": lambda w: w.rng.choice([None, boolish(w)]),
     "progName": lambda w: w.rng.choice(["prog", "%s", w.some(), U.nt(w), U.nt(w), (), ("a",), ("a", 2)]), "warnings": lambda w: w.some(), "testNamePatterns": lambda w: w.rng.choice([None, boolish(w), lis(w, "*a*")]), "_discovery_parser": lambda w: w.rng.choice([None, parser(w), parser(w), parser(w)]), "_main_parser": parser,
     "exit": boolish, "tb_locals": lambda w: w.some(), "durations": lambda w: w.some(), "defaultTest": lambda w: w.rng.choice([None, "a.b", Str(w), many(w, W.Members), many(w, W.Members)]), "testRunner": lambda w: w.rng.choice([None, None, w.some(), *[Ob(w, {"run": lambda w: method(w, result, 30)}, ret=lambda w: w.rng.choice([w.some(), *[Ob(w, {"run": lambda w: method(w, result, 30)})] * 20]))] * 6]),
     "testLoader": lambda w: w.rng.choice([w.some(), *[Ob(w, {n: method for n in loads})] * 20]), "tests": tests, "testNames": lambda w: w.rng.choice([None, w.some()]), "start": lambda w: w.some(), "pattern": lambda w: w.some(), "top": lambda w: w.some(), "test": lambda w: w.some(), "result": result}
A["verbosity"] = lambda w: w.some()


def program(name, names, args=some(0), methods={}, patches=lambda w: [], bads=(0, .02, .08), also=()):
    """The attributes that the class has are missing in half of the cases"""
    def op(w):
        bad(w, *bads)
        a = args(w)
        x = self_(w, M.TestProgram, {n: A[n] for n in names}, methods=methods)
        for n in names:
            if n in vars(M.TestProgram) and w.rng.random() < .3:
                vars(x).pop(n, 0)
        every = [*names, *also]
        w.watch = [(x, n) for n in every]
        what = patches(w)

        def run():
            with Patch(*what):
                return a.f(getattr(x, name)) if type(a) is Given else getattr(x, name)(*a)
        return Left(["TestProgram", *a], *a.left) if type(a) is Given else ["TestProgram", *a], x, every, run
    return op


class Given(list):
    """Arguments of which the last ones have a default"""

    def __init__(self, w, first, *names):
        super().__init__(first)
        self.left, f = U.P.given(w, *names)
        self.f = lambda g: f(g, *first)


def op_convertName(w):
    bad(w, 0, .1)
    r = w.rng
    texts = ["a.py", "a/b.py", "a\\b.PY", "b.pY", ".py", "py", "x", "", "../x.py", "a.pyc", "/é/b.py", "K.py", "a/b", "a.p\u0130y"]
    name = r.choice([*texts, *texts, None, 5, *[Ob(w, {"lower": lambda w: method(w, lambda w: w.rng.choice([5, *[Ob(w, {"endswith": method})] * 9]))})] * 4])
    path = lambda w: w.rng.choice([*texts, "..", "..a", ".", "/", "\\\\a//b"])
    often = lambda w: True if w.rng.random() < .6 else boolish(w)
    p = types.SimpleNamespace(isfile=w.fn("os.path.isfile", often), isabs=w.fn("os.path.isabs", lambda w: w.rng.random() < .5 or boolish(w)), relpath=w.fn("os.path.relpath", path), normpath=w.fn("os.path.normpath", path))

    def run():
        with Patch((M, "os", types.SimpleNamespace(path=p, pardir="..", getcwd=w.fn("os.getcwd")))):
            return M._convert_name(name)
    return [name], None, [], run


def op_convertNames(w):
    bad(w, 0, .03, .15)
    a = many(w)

    def run():
        with Patch((M, "_convert_name", w.fn("_convert_name"))):
            l = M._convert_names(a)
        w.scan([l])
        return l
    return [a], None, [], run


def op_selectPattern(w):
    bad(w, 0, .15)
    l = [w.rng.choice(["*", "a", w.some(), w.some()]) for _ in range(w.rng.randrange(4))]
    keys = U.with_w(Keys(dict.fromkeys(w.rng.sample([Ob(w), Ob(w), ("a",), "a", "*"], 3), 1)), w)
    if all(type(k) is str for k in keys):
        keys = None
    a = w.rng.choice(["", "a", "*", "a*b", "%s", "é", None, True, 5, 10 ** 4300, tuple(l), tuple(l), lis(w, *l), Holder(w), Holder(w), Holder(w), U.nt(w), U.nt(w), U.with_w(Table(dict.fromkeys(["a", "*"][:w.rng.randrange(3)], 1)), w), keys, keys])

    def run():
        with Patch((U.Lis, "__str__", lambda self: self.w.call("str", (self,), {}, text))):     # the text of a list is a call too
            return M._convert_select_pattern(a)
    return [a], None, [], run


maker = lambda w: [(M, "argparse", types.SimpleNamespace(ArgumentParser=w.fn("argparse.ArgumentParser", parser), SUPPRESS=argparse.SUPPRESS))]
op_parentParser = program("_getParentArgParser", ["failfast", "catchbreak", "buffer", "testNamePatterns"], patches=maker, bads=(0, 0, .02, .05))
op_mainParser = program("_getMainArgParser", ["progName"], some(1), patches=maker)
op_discoveryParser = program("_getDiscoveryArgParser", ["progName"], some(1), patches=maker, bads=(0, .02))
op_initParsers = program("_initArgParsers", ["_main_parser", "_discovery_parser"], methods={"_getParentArgParser": None, "_getMainArgParser": None, "_getDiscoveryArgParser": None})
op_parseArgs = program("parseArgs", ["module", "_main_parser", "tests", "defaultTest", "testNames"], lambda w: [argvs(w)], {"_initArgParsers": None, "_do_discovery": None, "createTests": None}, lambda w: [(M, "_convert_names", w.fn("_convert_names")), is_str(w)], (0, .02, .05))
op_doDiscovery = program("_do_discovery", ["_discovery_parser"], lambda w: Given(w, [w.rng.choice([None, w.some(), lis(w, "a")])], "Loader"), {"_initArgParsers": None, "createTests": None}, also=["start", "pattern", "top"])
op_createTests = program("createTests", ["testNamePatterns", "testLoader", "testNames", "module", "start", "pattern", "top"], lambda w: Given(w, [], "from_discovery", "Loader"), also=["test"])
op_runTests = program("runTests", ["catchbreak", "testRunner", "verbosity", "failfast", "buffer", "warnings", "tb_locals", "durations", "exit", "test", "result"], patches=lambda w: [(M, "runner", types.SimpleNamespace(TextTestRunner=Default(w, {"run": lambda w: method(w, result, 30)}, A["testRunner"]))), (M, "installHandler", w.fn("installHandler")), (M, "isinstance", w.fn("isinstance", boolish))], bads=(0, .01, .05, .15))


def op_printHelp(w):
    bad(w, 0, .1)
    names = ["module", "progName", "_main_parser", "_discovery_parser"]
    x, (a, k) = self_(w, M.TestProgram, {**{n: A[n] for n in names}, "progName": lambda w: w.rng.choice(["prog", "%s", w.some(), w.some()])}), U.args_of(w)
    k = {n: v for n, v in k.items() if n != "self"}

    def run():
        with Patch((M, "print", w.fn("print"))):
            return x._print_help(*a, **k)
    return ["TestProgram", a, k], x, names, run


PROG = ["module", "defaultTest", "argv", "testRunner", "testLoader", "exit", "verbosity", "failfast", "catchbreak", "buffer", "warnings", "tb_locals", "durations"]


def op_prog(w):
    bad(w, 0, .02, .1)
    names = [n for n in PROG if n != "argv"] + ["progName"]
    x = self_(w, M.TestProgram, {n: A[n] for n in names}, missing=.6, methods={"parseArgs": None, "runTests": None})
    give = lambda w, n: argvs(w) if n == "argv" else w.rng.choice(["a", "a.b", "a..b", ".", "", "__main__", Str(w), Str(w), w.some()]) if n == "module" else w.rng.choice([None, w.some()]) if n == "warnings" else w.some()
    left, f = U.P.given(w, *PROG[:-2], some=give)
    more = {n: w.rng.choice([LEFT, w.some()]) for n in PROG[-2:]}
    s = types.ModuleType("sys")
    for n in [n for n in vars(s) if n != "__name__"]:
        delattr(s, n)
    for n, g in (("argv", argvs), ("warnoptions", boolish)):
        if w.rng.random() < .97:
            setattr(s, n, g(w))
    w.sets = [*w.sets, (s, "sys.", [lambda w: ("argv", argvs(w)), lambda w: ("warnoptions", boolish(w))])]
    path = types.SimpleNamespace(path=types.SimpleNamespace(basename=w.fn("os.path.basename")))

    def run():
        with Patch((M, "sys", s), (M, "os", path), (M, "__import__", w.fn("__import__")), is_str(w)):
            return f(functools.partial(x.__init__, **{n: v for n, v in more.items() if v is not LEFT}))
    return Left([], *left, *more.values()), x, names, run, [["sys." + n, val(v)] for n, v in vars(s).items() if n != "__name__"], [("sys.", s, "argv"), ("sys.", s, "warnoptions")]


# __init__.py
def op_packageDir(w):
    l = [n for n in ["a", "é", "IsolatedAsyncioTestCase", "__name__", "TestCase", "Z", ""] if w.rng.random() < .5]
    w.rng.shuffle(l)
    return [tuple(l)], None, [], lambda: types.FunctionType(unittest.__dir__.__code__, dict.fromkeys(l))()


LAZY = "IsolatedAsyncioTestCase"


def op_packageAttr(w):
    bad(w, 0, .2)
    a = w.rng.choice([LAZY, LAZY, LAZY, "isolatedAsyncioTestCase", "", "é'\n", None, 5, 10 ** 4300, Ob(w), Ob(w)])
    ask = w.fn("from .async_case import " + LAZY, None, [ImportError])
    had = vars(unittest).pop(LAZY, w)
    if w.rng.random() < .3:
        setattr(unittest, LAZY, w.some())

    def find(name, globals=None, locals=None, fromlist=(), level=0):
        if name == "async_case" and level == 1 and globals["__name__"] == "unittest":
            return types.SimpleNamespace(**{LAZY: ask()})
        return IMPORT(name, globals, locals, fromlist, level)

    def run():
        with Patch((builtins, "__import__", find)):
            return unittest.__getattr__(a)

    def back():
        vars(unittest).pop(LAZY, 0)
        if had is not w:
            setattr(unittest, LAZY, had)
    w.after = [back]
    return [a], None, [], run, [["unittest." + LAZY, val(getattr(unittest, LAZY))]] if LAZY in vars(unittest) else [], [("unittest.", unittest, LAZY)]


def setup():
    U.OPS.clear()
    U.OPS.update({"m." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"m.runTests": 6, "m.parseArgs": 6, "m.prog": 5, "m.createTests": 3, "m.convertName": 3, "m.convertNames": 2, "m.selectPattern": 2, "m.packageDir": .3, "m.initParsers": .5})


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
