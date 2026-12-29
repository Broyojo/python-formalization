"""Differential test of Lib/unittest/case.py.

    python3 difftest/textlibs_unittest.py --cases 20000 --seed 1

As in textlibs_doctest.py the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute.
The model gets the same answers in the same order; compared are the result or the exception, all calls, and the attributes afterwards. An object `Ob` asks the outside for each attribute, call, truth, text and operator.
"""

import collections
import traceback
import types
import unittest.case as C
import warnings

import common
import textlibs_doctest as DT
import textlibs_pdbout as P
from textlibs_pdbout import LEFT, Left, Patch, given

SEEN = collections.Counter()
OUTCOME = C._Outcome
SENTINEL = C._subtest_msg_sentinel
base_val = P.val
NEW, OLD = {}, {}       # the lists and dicts that the function made: in this case, and in the cases before (kept, so that no id comes back)
OWN = {"n", "w", "gives", "ret", "__class__", "__dict__"}


def closure(f):
    return dict(zip(f.__code__.co_freevars, [c.cell_contents for c in f.__closure__ or ()]))


class Lis(list):
    """A list that must not be taken for a tuple; its repr is asked"""

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))


class Name(str):
    """A name of a subclass of str: `!=` and str() are asked"""
    __hash__ = str.__hash__

    def __ne__(self, other):
        return self.w.call("!=", (self, other), {}, boolish, [TypeError])

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng), [UnicodeDecodeError])


Lis.__name__ = "list"


def inside(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]} if type(x) is dict else [val(v) for v in x]


def val(x):
    if type(x) in (bytes, bytearray):       # no tuple looks so
        return {"d": [{"m": type(x).__name__}, base_val(x.decode("latin-1"))]}
    if type(x) in (list, dict):
        if id(x) in NEW:
            return {"d": [{"i": NEW[id(x)][0]}, {"i": NEW[id(x)][1]}, inside(x)]}
        if id(x) in OLD:
            return {"m": "AN OBJECT OF AN EARLIER CALL"}
    if type(x) is Lis:
        return {"d": {"d": [val(v) for v in x]}}
    if type(x) is Name or isinstance(x, Nt):
        return {"o": x.n}
    if type(x) is types.TracebackType:
        return {"m": "traceback"}
    if x is types.ModuleType:
        return {"m": "ModuleType"}
    if x is SENTINEL:
        return {"m": "sentinel"}
    if isinstance(x, C.TestCase):
        return {"m": "other" if "is_other" in vars(x) else "self"}
    if isinstance(x, C._BaseTestCaseContext):
        return {"m": "self"}
    if isinstance(x, OUTCOME):
        return {"m": "outcome"}
    if type(x) is types.FunctionType and x.__name__ in ("decorator", "skip_wrapper"):
        return [{"m": x.__name__}, val(closure(x)["reason"])]
    if type(x) in (list, tuple, Tup, Lst):
        return [val(v) for v in x]
    if type(x) in (dict, C._OrderedChainMap):
        return {"d": [[val(k), val(v)] for k, v in x.items()]}
    return base_val(x)


P.val = val


def op2(name):
    def f(self, other):
        if self.w.swapped(self, other):     # Python asked the right side, for a left side without an answer
            return self.w.call(name, (other, self), {}, boolish, [TypeError])
        return self.w.call(name, (self, other), {}, boolish, [TypeError])
    return f


class Ob(P.Obj):
    def __init__(self, w, gives={}, ret=None):
        w.n += 1
        for k, v in (("n", w.n), ("w", w), ("gives", gives), ("ret", ret)):
            object.__setattr__(self, k, v)

    def __getattribute__(self, n):
        t = str.__str__(n)       # a name of a subclass of str may refuse hash()
        if t in OWN:
            return object.__getattribute__(self, n)
        return self.w.call("getattr", (self, n), {}, self.gives.get(t), [AttributeError])

    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v), {}, None, [AttributeError, TypeError])

    def __call__(self, /, *a, **k):
        return self.w.call("()", (self, *a), k, self.ret)

    def __bool__(self):
        return self.w.call("bool", (self,), {}, lambda w: w.rng.random() < .5)

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng), [UnicodeDecodeError])

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))

    def __format__(self, spec):
        return self.w.call("format", (self,), {}, lambda w: P.word(w.rng))

    __hash__ = object.__hash__
    __eq__ = op2("==")

    def __sub__(self, other):
        return self.w.call("-", (self, other))

    def __rsub__(self, other):
        return self.w.call("-", (other, self))


class Nt(Ob, tuple):
    """An object of a subclass of tuple: `%` takes it for its arguments, and the state says what is in it"""

    def __new__(cls, w, *l, **gives):
        return tuple.__new__(cls, l)

    def __init__(self, w, *l, **gives):
        super().__init__(w, gives)
        w.tuples.append((self, l))

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish)


def nt(w, cls=Nt, **gives):
    """Mostly with one member, which is a text or an object"""
    x = lambda: w.rng.choice(["q", "%s", w.some()])
    return cls(w, *w.rng.choice([(x(),), (x(),), (x(),), (), (x(), x()), (x(), x(), 3)]), **gives)


class World(P.World):
    pairs = staticmethod(lambda: [])
    watch = ()      # (holder, name): a list or dict found there that the test did not put there was made by the function
    after = ()
    more = staticmethod(dict)       # what the case says beside

    def found(self, more=()):
        return [x for x in [*(vars(o).get(n) for o, n in self.watch), *more] if type(x) in (list, dict) and id(x) not in NEW and id(x) not in OLD and id(x) not in self.mine]

    def put_there(self, *l):
        """These are of the test. Now and then one is an object with a name of its own, like those that the function makes."""
        for x in l or self.found():
            self.mine[id(x)] = x

    def scan(self, more=()):
        """The new objects get their names: how many calls there were before, and which of the new ones it is"""
        for k, x in enumerate(self.found(more)):
            NEW[id(x)] = len(self.log), k, x

    def call(self, name, args=(), kw={}, give=None, exc=None):
        self.scan(args[2:] if name == "setattr" and type(args[1]) is str and args[1] == "__warningregistry__" else ())
        try:
            return super().call(name, args, kw, give, exc)
        finally:
            self.put_there()

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.mine = {}
        self.tuples = []
        self.renamed = None

    def name(self, x):
        """x as an object that was made before, or as it is"""
        if self.rng.random() < .5:
            NEW[id(x)] = -1, len(NEW), x
        return x

    def swapped(self, a, b):
        """Is it b == a that is computed? pairs gives the sides that can be compared now."""
        l = self.pairs()
        return any(x is b and y is a for x, y in l) and not any(x is a and y is b for x, y in l)

    def obj(self):
        return Ob(self)

    def some(self):
        r = self.rng
        return r.choice([None, True, False, 0, 1, -7, 10 ** 4300, "", "x", "é\n", Ob(self), Ob(self), Ob(self), Ob(self)])


def lis(w, *l):
    return with_w(Lis(l), w)


def odd(w):
    """Tuples and lists for the truth: one with a class and an empty text in it is true"""
    return w.rng.choice([(bytes, ""), (bytes, ""), (), ("",), lis(w), lis(w, bytes, ""), lis(w, 0), {}, {"": 0}, b"", bytearray(), b"\0", bytearray(b"x")])


def boolish(w):
    return odd(w) if w.rng.random() < .06 else w.rng.choice([True, False, True, False, None, 0, 5, "", "x", b"", bytearray(), b"\0", (bytes, ""), Ob(w)])


def flag(w):
    return w.rng.random() < .5


class Skip2(C.SkipTest):
    pass


class Stop2(StopIteration):
    pass


class AE2(AttributeError):
    pass


P.EXC += [StopIteration, StopIteration, Stop2, AE2]
ERR = [KeyboardInterrupt, P.KI2, C.SkipTest, C.SkipTest, Skip2, C._ShouldStop, StopIteration, Stop2, AssertionError, ValueError, SystemExit, GeneratorExit, BaseException]


def some_exc(w):
    return P.make(w.rng.choice([*ERR, RuntimeError, TypeError]), w.rng.choice(["", "m", "é %s"]))


def args_of(w):
    return tuple(w.some() for _ in range(w.rng.choice([0, 0, 1, 2]))), {k: w.some() for k in ("a", "self", "function", "é") if w.rng.random() < .2}


def outcome(w):
    o = C._Outcome.__new__(C._Outcome)
    new = {"expecting_failure": boolish, "result": lambda w: w.rng.choice([None, 5, Ob(w), Ob(w), Ob(w), Ob(w), Ob(w)]), "result_supports_subtests": flag, "success": lambda w: w.rng.choice([True, True, False, Ob(w), 0, None]), "expectedFailure": lambda w: None}
    for n, f in new.items():
        if w.rng.random() < .98:
            setattr(o, n, f(w))
    w.sets = [(o, "self.", [lambda w, n=n, f=f: (n, f(w)) for n, f in new.items()])]
    return o, list(new)


# Each function gives (args, holder, names, run, attributes, others): holder has the attributes that the model gets as self.x, names are those that are compared.
def op_outcomeInit(w):
    o = C._Outcome.__new__(C._Outcome)
    left, f = given(w, "result")
    w.sets = [(o, "self.", [lambda w: ("z", w.some()), lambda w: ("result", w.some())])]
    return Left([], *left), o, ["expecting_failure", "result", "result_supports_subtests", "success", "expectedFailure", "z"], lambda: f(o.__init__)


def op_testPart(w):
    o, names = outcome(w)
    w.bad = w.rng.choice([.05, .3])
    tc = w.rng.choice([None, Ob(w), Ob(w), Ob(w)])
    left, f = given(w, "subTest", some=lambda w, n: w.rng.random() < .8)
    fails = w.rng.random() < .75

    def body():
        old, w.bad = w.bad, 1 if fails else 0
        try:
            w.call("body", (), {}, None, ERR)
        finally:
            w.bad = old

    def run():
        with Patch((C, "_addSkip", w.fn("_addSkip")), (C, "_addError", w.fn("_addError"))):
            with f(o.testPartExecutor, tc):
                body()
    return Left([tc], *left), o, names, run


def result_of(w):
    return w.rng.choice([None, 5, *[Ob(w)] * 6])


def op_addSkip(w):
    a = [result_of(w), w.some(), w.some()]
    w.bad = w.rng.choice([.12, .4])

    def run():
        with Patch((C, "warnings", types.SimpleNamespace(warn=w.fn("warnings.warn", None, [RuntimeWarning])))):
            return C._addSkip(*a)
    return a, None, [], run


def op_addError(w):
    try:
        raise some_exc(w)
    except BaseException as e:
        info = (type(e), e, e.__traceback__)
    a = [result_of(w), w.rng.choice([None, Ob(w), Ob(w), Ob(w)]), w.rng.choice([None, info, info, info, info])]

    def run():
        with Patch((C, "issubclass", w.fn("issubclass", flag, [TypeError]))):
            return C._addError(*a)
    return a, None, [], run


def op_id(w):
    a = w.some()
    return [a], None, [], lambda: C._id(a)


def op_enterContext(w):
    cm, add = w.some(), Ob(w)
    w.bad = w.rng.choice([.05, .3])
    c = Ob(w)

    def run():
        with Patch((C, "type", w.fn("type", lambda w: c))):
            return C._enter_context(cm, add)
    return [cm, add], None, [], run


def triples(w):
    return [(w.rng.choice([5, *[Ob(w)] * 5]), *args_of(w)) for _ in range(w.rng.choice([0, 1, 2, 3]))]


def module_cleanups(w):
    l = triples(w)
    w.sets = [(C, "case.", [lambda w: ("_module_cleanups", triples(w))])]
    return l


def module_list(w, l):
    """The global of the module, which now and then is not there"""
    there = w.rng.random() < .93
    w.after = [lambda: setattr(C, "_module_cleanups", [])]
    if there:
        w.name(l)
        w.put_there(l)
        w.watch = [(C, "_module_cleanups")]

    def start():
        if there:
            C._module_cleanups = l
        else:
            del C._module_cleanups
    return [["case._module_cleanups", val(l)]] if there else [], start


def op_addModuleCleanup(w):
    l, f, (a, k) = module_cleanups(w), w.some(), args_of(w)
    before, start = module_list(w, l)

    def run():
        start()
        return C.addModuleCleanup(f, *a, **k)
    return [f, a, k], None, [], run, before, [("case.", C, "_module_cleanups")]


def op_enterModuleContext(w):
    cm = w.some()
    name = lambda cm, f: w.call("_enter_context", (cm, f))

    def run():
        with Patch((C, "_enter_context", name)):
            return C.enterModuleContext(cm)
    return [cm], None, [], run


def op_doModuleCleanups(w):
    l = module_cleanups(w)
    w.bad = w.rng.choice([0, .1, .5])
    before, start = module_list(w, l)

    def run():
        start()
        with Patch((C, "ExceptionGroup", w.fn("ExceptionGroup", some_exc))):
            return C.doModuleCleanups()
    return [], None, [], run, before, [("case.", C, "_module_cleanups")]


def decorating(w, f):
    def run():
        with Patch((C, "isinstance", w.fn("isinstance", flag)), (C, "functools", types.SimpleNamespace(wraps=w.fn("functools.wraps", Ob)))):
            return f()
    return run


def op_skip(w):
    a = w.some()
    return [a], None, [], decorating(w, lambda: C.skip(a))


def op_decorate(w):
    reason, item = w.some(), w.some()
    if not isinstance(item, Ob):
        item = Ob(w)
    d = C.skip(reason)
    return [reason, item], None, [], decorating(w, lambda: d(item))


def op_skipWrapper(w):
    reason, (a, k) = w.some(), args_of(w)
    f = C.skip(reason)(lambda *a, **k: 1 / 0)

    def run():
        with Patch((C, "SkipTest", w.fn("SkipTest", some_exc))):
            return f(*a, **k)
    return [reason, a, k], None, [], run


def skipping(name):
    def op(w):
        a = [w.some(), w.some()]

        def run():
            with Patch((C, "skip", w.fn("skip"))):
                return getattr(C, name)(*a)
        return a, None, [], run
    return op


op_skipIf, op_skipUnless = skipping("skipIf"), skipping("skipUnless")


def op_expectedFailure(w):
    a = Ob(w)
    return [a], None, [], lambda: C.expectedFailure(a)


# --- TestCase
class Meta(type):
    """The class of a test: its text, and the marks for a skip, are asked"""

    def __getattr__(cls, n):
        if n.startswith("__unittest_"):
            return cls.w.call("getattr", (cls, n), {}, mark, [AttributeError])
        return type.__getattribute__(cls, n)        # raises the error of Python

    def __str__(cls):
        return cls.w.call("str", (cls,), {}, lambda w: P.word(w.rng))


def mark(w):
    return w.rng.choice([True, False, False, None, "", "why", Ob(w)])


def asked(self, n):
    if n in self.asks or n.startswith("__unittest_"):
        return self.w.call("getattr", (self, n), {}, self.asks.get(n, mark), [AttributeError])
    return object.__getattribute__(self, n)


NAMES = ["K", "K", "TestX", "é" * 60, "a" * 101, "x" * 98 + "éé"]


def case(w, attrs, methods=(), base=C.TestCase, asks={}, keep=False, sets=True):
    """An object of a new class with these attributes, each of which is missing now and then; methods are calls of the outside"""
    k = Meta(w.rng.choice(NAMES), (base,), {"w": w, "asks": asks, "__getattr__": asked, **{n: staticmethod(f) for n, f in dict(methods).items()}})
    o = k.__new__(k)
    for n, f in attrs.items():
        if keep or w.rng.random() < .97:
            o.__dict__[n] = f(w)
    if sets and attrs:
        w.sets = [*w.sets, (o, "self.", [lambda w, n=n, f=f: (n, f(w)) for n, f in attrs.items()])]
    return o, k


def watching(w, o, names):
    """A new list or dict in place of one of these would be seen."""
    w.watch = [(o, n) for n in names]
    w.put_there()


def simple(name, attrs, methods=(), base=C.TestCase, call=None, patches=lambda w: (), args=lambda w: [], keep=False, sets=True, watch=False):
    """An operation on self: the class, then the other arguments; all attributes are compared."""
    def op(w):
        o, k = case(w, attrs, [(n, w.fn("self." + n, g)) for n, g in dict(methods).items()], base, keep=keep, sets=sets)
        a = args(w)
        if watch:
            watching(w, o, attrs)

        def run():
            with Patch(*patches(w)):
                return (call or (lambda o, *a: getattr(base, name)(o, *a)))(o, *a)
        return [k, *a], o, list(attrs), run
    return op


def some(w):
    return w.some()


def word_or(w):
    return w.rng.choice([P.word(w.rng), P.word(w.rng), P.word(w.rng), Ob(w), None])


def strclass(w):
    return [(C, "strclass", w.fn("strclass", word_or))]


def hashes(w):
    return [(C, "hash", w.fn("hash", lambda w: w.rng.randrange(-9, 9), [TypeError]))]


def key(w):
    return w.rng.choice([None, True, 1, 0, False, "a", "b", "", "é", 2, 10 ** 30])


def op_c_chainIter(w):
    maps = [{key(w): 0 for _ in range(w.rng.randrange(4))} for _ in range(w.rng.randint(1, 4))]
    return [list(m) for m in maps], None, [], lambda: list(C._OrderedChainMap(*maps))


def fake_super(w, n):
    return [(C, "super", lambda *a: types.SimpleNamespace(**{n: w.fn("super().%s" % n)}))]


def op_c_initSubclass(w):
    _, k = case(w, {})
    a, kw = args_of(w)
    before = []
    if w.rng.random() < .5:
        k._class_cleanups = [(1, (), {})]
        before = [["cls._class_cleanups", val(k._class_cleanups)]]
    else:
        del k._class_cleanups
    del k._classSetupFailed
    w.sets = [(k, "cls.", [lambda w: ("_classSetupFailed", 5)])]
    w.put_there(*(vars(k)[n] for n in ["_class_cleanups"] if n in vars(k)))
    w.watch = [(k, "_class_cleanups")]

    def run():
        with Patch(*fake_super(w, "__init_subclass__")):
            return C.TestCase.__init_subclass__.__func__(k, *a, **kw)
    return [a, kw], None, [], run, before, [("cls.", k, "_classSetupFailed"), ("cls.", k, "_class_cleanups")]


METHOD = ["test_a", "runTest", "test_é", "x y", "", "%s"]


def named(w, t):
    """The name, or an object of a subclass of str with this text"""
    if w.rng.random() < .7:
        return t
    x = Name(t)
    w.n += 1
    x.n, x.w = w.n, w
    return x


def op_c_caseInit(w):
    names = ["_testMethodName", "_outcome", "_testMethodDoc", "_cleanups", "_subtest", "_type_equality_funcs"]
    left, f = given(w, "methodName", some=lambda w, n: named(w, w.rng.choice(METHOD)))
    w.bad = w.rng.choice([.05, .4])
    o, k = case(w, {}, [("addTypeEqualityFunc", w.fn("self.addTypeEqualityFunc"))], asks={n: Ob for n in METHOD})
    w.sets = [(o, "self.", [lambda w: ("_testMethodDoc", 5), lambda w: ("_subtest", 6), lambda w: ("_testMethodName", "z")])]
    w.watch = [(o, "_cleanups"), (o, "_type_equality_funcs")]
    return Left([k], *left), o, names, lambda: f(o.__init__)


TYPES = [dict, list, tuple, set, frozenset, str, int, Ob]


def table(w):
    return {t: w.rng.choice(["assertX", Ob(w), None]) for t in w.rng.sample(TYPES, w.rng.randrange(5))}


op_c_addTypeFunc = simple("addTypeEqualityFunc", {"_type_equality_funcs": lambda w: w.name(table(w))}, watch=True, args=lambda w: [w.rng.choice(TYPES), w.some()])


def op_c_addCleanup(w):
    o, k = case(w, {"_cleanups": lambda w: w.name(triples(w))})
    watching(w, o, ["_cleanups"])
    f, (a, kw) = w.some(), args_of(w)
    return [k, f, a, kw], o, ["_cleanups"], lambda: o.addCleanup(f, *a, **{n: v for n, v in kw.items()})


def class_attrs(w, k, new):
    before = []
    for n, f in new.items():
        if w.rng.random() < .97:
            setattr(k, n, w.name(f(w)))
            before.append(["cls." + n, val(vars(k)[n])])
        elif n in vars(k):
            delattr(k, n)       # the list that __init_subclass__ made: then neither the class nor TestCase has one
    w.sets = [(k, "cls.", [lambda w, n=n, f=f: (n, f(w)) for n, f in new.items()])]
    watching(w, k, new)
    return before, [("cls.", k, n) for n in new]


def some_class(w):
    """A new class, or TestCase itself, which has none of the lists"""
    if w.rng.random() < .9:
        return case(w, {})[1]
    w.after = [lambda: [delattr(C.TestCase, n) for n in ("_class_cleanups", "tearDown_exceptions") if n in vars(C.TestCase)]]
    return C.TestCase


def op_c_addClassCleanup(w):
    k = some_class(w)
    before, also = class_attrs(w, k, {"_class_cleanups": triples})
    f, (a, kw) = w.some(), args_of(w)
    return [k, f, a, kw], None, [], lambda: k.addClassCleanup(f, *a, **kw), before, also


def entering(name):
    def op(w):
        o, k = case(w, {})
        cm = w.some()

        def run():
            with Patch((C, "_enter_context", lambda cm, f: w.call("_enter_context", (cm, f)))):
                return getattr(o, name)(cm)
        return [cm], None, [], run
    return op


op_c_enterContextU, op_c_enterClassContext = entering("enterContext"), entering("enterClassContext")
op_c_nothing = lambda w: ([], None, [], getattr(case(w, {})[0], w.rng.choice(["setUp", "tearDown", "setUpClass", "tearDownClass"])))
op_c_count = lambda w: ([], None, [], case(w, {})[0].countTestCases)
op_c_defaultResult = simple("defaultTestResult", {}, patches=lambda w: [(C, "result", types.SimpleNamespace(TestResult=w.fn("result.TestResult")))])
WHITE = ["a", "b c", " ", " ", "\n", "\n", "\t", "\r", "\x0b", "\x1c", "\x85", "\xa0", "\u2028", "é", "\u200b", "\0"]


def doc(w):
    return w.rng.choice([None, 0, 5, True, "", *["".join(w.rng.choice(WHITE) for _ in range(w.rng.randrange(8))) for _ in range(8)]])


op_c_short = simple("shortDescription", {"_testMethodDoc": doc})
op_c_id = simple("id", {"_testMethodName": some}, patches=strclass)
op_c_str = simple("__str__", {"_testMethodName": some}, patches=strclass)
op_c_repr = simple("__repr__", {"_testMethodName": some}, patches=strclass)
op_c_hash = simple("__hash__", {"_testMethodName": some}, patches=hashes)


def comparing(attrs, base, same_class):
    def op(w):
        a, k = case(w, attrs, base=base, sets=False)
        k2, there = k, .97
        if not same_class and w.rng.random() < .4:
            k2, there = case(w, {}, base=base)[1], w.rng.choice([.97, .5, 0])
        b = k2.__new__(k2)
        for n in attrs:
            if w.rng.random() < there:
                b.__dict__[n] = a.__dict__.get(n) if w.rng.random() < .7 else attrs[n](w)
        before = [["self." + n, val(v)] for n, v in vars(a).items()] + [["other." + n, val(v)] for n, v in vars(b).items()]
        w.sets = [(a, "self.", [lambda w, n=n: (n, attrs[n](w)) for n in attrs])]
        b.__dict__["is_other"] = 1
        w.pairs = lambda: [(a.__dict__[n], b.__dict__[n]) for n in attrs if n in a.__dict__ and n in b.__dict__]
        if same_class:
            same = w.rng.random() < .8
            if not same:
                b = case(w, attrs, base=base)[0]
            return [k, same], None, [], lambda: base.__eq__(a, b), before

        def run():
            with Patch((C, "isinstance", w.fn("isinstance", lambda w: w.rng.random() < .8, [TypeError]))):
                return base.__eq__(a, b)
        return [k, k2, b], None, [], run, before
    return op


op_c_eq = comparing({"_testMethodName": some}, C.TestCase, True)


def info(w):
    try:
        raise some_exc(w)
    except BaseException as e:
        return type(e), e, e.__traceback__


def reporting(name, *more):
    def op(w):
        o, _ = case(w, {})
        a = [result_of(w), *(f(w) for f in more)]
        w.bad = w.rng.choice([.12, .4])

        def run():
            with Patch((C, "warnings", types.SimpleNamespace(warn=w.fn("warnings.warn", None, [RuntimeWarning])))):
                return getattr(o, name)(*a)
        return a, None, [], run
    return op


op_c_expectedFailureR, op_c_unexpectedSuccess, op_c_duration = reporting("_addExpectedFailure", info), reporting("_addUnexpectedSuccess"), reporting("_addDuration", some)


def calling(name, target):
    return lambda w: ([], None, [], getattr(case(w, {}, [(target, w.fn("self." + target))])[0], name))


op_c_callSetUp, op_c_callTearDown = calling("_callSetUp", "setUp"), calling("_callTearDown", "tearDown")


def op_c_callCleanup(w):
    f, (a, k) = w.rng.choice([5, None, Ob(w), Ob(w), Ob(w)]), args_of(w)
    k.pop("function", None)
    k.pop("self", None)
    return [f, a, k], None, [], lambda: case(w, {})[0]._callCleanup(f, *a, **k)


def op_c_callTestMethod(w):
    import inspect
    m = w.rng.choice([5, *[Ob(w)] * 9])
    o, _ = case(w, {})

    def run():
        with Patch((C, "type", w.fn("type", Ob)), (inspect, "iscoroutine", w.fn("inspect.iscoroutine", mark)), (C, "warnings", types.SimpleNamespace(warn=w.fn("warnings.warn", None, [DeprecationWarning])))):
            return o._callTestMethod(m)
    return [m], None, [], run


def op_c_call(w):
    a, k = args_of(w)
    k.pop("self", None)
    o, _ = case(w, {}, [("run", w.fn("self.run"))])
    return [a, k], None, [], lambda: o(*a, **k)


def op_c_skipTest(w):
    a = w.some()

    def run():
        with Patch((C, "SkipTest", w.fn("SkipTest", some_exc))):
            return case(w, {})[0].skipTest(a)
    return [a], None, [], run


def fails(w):
    return w.rng.choice([5, *[Ob(w, ret=some_exc)] * 9])


def op_c_fail(w):
    o, k = case(w, {"failureException": fails}, keep=True)
    left, f = given(w, "msg")
    return Left([k], *left), o, ["failureException"], lambda: f(o.fail)


# --- FunctionTestCase
FT = {"_setUpFunc": lambda w: w.rng.choice([None, 5, Ob(w), Ob(w), Ob(w)]), "_tearDownFunc": lambda w: w.rng.choice([None, 5, Ob(w), Ob(w), Ob(w)]), "_testFunc": lambda w: w.rng.choice([5, *[Ob(w, {"__name__": word_or, "__doc__": doc})] * 7]), "_description": lambda w: w.rng.choice([None, None, None, "", "d", Ob(w)])}


def op_c_ftInit(w):
    o, _ = case(w, {}, base=C.FunctionTestCase)
    left, f = given(w, "setUp", "tearDown", "description")
    t = w.some()
    w.sets = [(o, "self.", [lambda w: ("_testFunc", 5)])]

    def run():
        with Patch(*fake_super(w, "__init__")):
            return f(o.__init__, t)
    return Left([t], *left), o, list(FT), run


def ft(name, patches=lambda w: ()):
    return simple(name, FT, base=C.FunctionTestCase, patches=patches)


def ft_named(name, patches=lambda w: ()):
    """Here _testFunc is an object: an int has no __name__ either, but a __doc__."""
    return simple(name, {**FT, "_testFunc": lambda w: Ob(w, {"__name__": word_or, "__doc__": doc})}, base=C.FunctionTestCase, patches=patches)


op_c_ftSetUp, op_c_ftTearDown, op_c_ftRun, op_c_ftId, op_c_ftHash = ft("setUp"), ft("tearDown"), ft("runTest"), ft("id"), ft("__hash__", hashes)
op_c_ftStr, op_c_ftRepr, op_c_ftShort = ft("__str__", strclass), ft("__repr__", strclass), ft_named("shortDescription")
op_c_ftEq = comparing(FT, C.FunctionTestCase, False)


# --- _SubTest
def test_case(w):
    return w.rng.choice([None, *[Ob(w, {"id": lambda w: Ob(w, ret=word_or), "shortDescription": Ob}, )] * 9])


def params(w):
    return {k: w.some() for k in w.rng.sample(["a", "msg_", "é", "i", "j k"], w.rng.randrange(4))}


SUB = {"_message": lambda w: w.rng.choice([SENTINEL, SENTINEL, w.some()]), "params": lambda w: w.rng.choice([None, params(w), params(w), C._OrderedChainMap(params(w), params(w))]), "test_case": test_case}


def op_c_subInit(w):
    o, _ = case(w, {}, base=C._SubTest)
    a = [test_case(w), w.some(), params(w)]
    w.sets = [(o, "self.", [lambda w: ("params", 5), lambda w: ("failureException", 6)])]

    def run():
        with Patch(*fake_super(w, "__init__")):
            return o.__init__(*a)
    return a, o, ["_message", "test_case", "params", "failureException"], run


op_c_subRun = simple("runTest", SUB, base=C._SubTest)
op_c_subDescription = simple("_subDescription", SUB, base=C._SubTest)
op_c_subId, op_c_subStr = (simple(n, SUB, {"_subDescription": word_or}, base=C._SubTest) for n in ("id", "__str__"))
op_c_subShort = simple("shortDescription", SUB, base=C._SubTest)


# --- run
def reports(w):
    return [(C, "_addSkip", w.fn("_addSkip")), (C, "_addError", w.fn("_addError"))]


def old_outcome(w):
    """An outcome for self._outcome, with its attributes"""
    o, names = outcome(w)
    w.sets = [(o, "outcome.", w.sets[0][2])]
    return o, [["outcome." + n, val(v)] for n, v in vars(o).items()], [("outcome.", o, n) for n in names]


def op_c_subTest(w):
    out, before, also = old_outcome(w)
    o, k = case(w, {"_outcome": lambda w: w.rng.choice([None, *[out] * 12]), "_subtest": lambda w: w.rng.choice([None, 5, Ob(w), Ob(w, {"params": Ob})])}, keep=w.rng.random() < .9)
    if w.rng.random() < .5:
        w.sets = []
    left, f = given(w, "msg")
    par = params(w)
    w.bad = w.rng.choice([0, .05, .2])
    fails = w.rng.random() < .6

    def body():
        old, w.bad = w.bad, 1 if fails else 0
        try:
            w.call("body", (), {}, None, ERR)
        finally:
            w.bad = old

    def run():
        with Patch(*reports(w), (C, "_SubTest", w.fn("_SubTest")), (C, "_OrderedChainMap", w.fn("_OrderedChainMap"))):
            with f(lambda *a, **kw: o.subTest(*a, **kw, **par)):
                body()
    return Left([k, par], *left), o, ["_outcome", "_subtest"], run, [["self." + n, val(v)] for n, v in ()] + before, also


def op_c_run(w):
    also = []
    real = C._Outcome

    def make_outcome(result):
        o = real.__new__(real)
        also.extend(("outcome.", o, n) for n in ("expecting_failure", "result", "result_supports_subtests", "success", "expectedFailure"))
        if change:
            w.sets = [*w.sets, (o, "outcome.", [lambda w: ("success", w.rng.choice([True, False, Ob(w)])), lambda w: ("expectedFailure", w.rng.choice([None, 5, Ob(w)])), lambda w: ("expecting_failure", w.rng.random() < .5)])]
        o.__init__(result)
        return o
    change = w.rng.random() < .4
    ends = lambda w: w.rng.choice([None, 5, Ob(w), Ob(w)])
    result = lambda w: Ob(w, {"startTestRun": ends, "stopTestRun": ends})
    left, f = given(w, "result", some=lambda w, n: w.rng.choice([None, *[Ob(w)] * 8]))
    calls = {"defaultTestResult": result, "_callSetUp": None, "_callTestMethod": None, "_callTearDown": None, "doCleanups": None, "_addDuration": None, "_addExpectedFailure": None, "_addUnexpectedSuccess": None}
    kind = w.rng.random()

    def fn(n, g):
        def call(*a):
            old = w.bad
            if n in ("_callSetUp", "_callTestMethod", "_callTearDown"):
                w.bad = {"_callSetUp": .1, "_callTestMethod": .5, "_callTearDown": .2}[n] if kind < .8 else 0
            try:
                return w.call("self." + n, a, {}, g, ERR)
            finally:
                w.bad = old
        return call
    rare = w.rng.random() < .6
    seldom = lambda w: False if rare or w.rng.random() < .6 else mark(w)
    o, k = case(w, {"_testMethodName": lambda w: w.rng.choice(METHOD[2:] + ["test_a"]), "_outcome": lambda w: None}, [(n, fn(n, g)) for n, g in calls.items()], asks={**{n: lambda w: Ob(w, {"__unittest_skip__": seldom, "__unittest_skip_why__": mark, "__unittest_expecting_failure__": mark}) for n in METHOD}})
    k.asks["__unittest_expecting_failure__"] = mark
    if rare:
        k.__unittest_skip__ = None
        type.__delattr__(k, "__unittest_skip__")
    if not change:
        w.sets = []
    w.bad = w.rng.choice([0, .01, .05])

    def run():
        with Patch(*reports(w), (C, "_Outcome", make_outcome), (C, "time", types.SimpleNamespace(perf_counter=w.fn("time.perf_counter", Ob)))):
            return f(o.run)
    return Left([k], *left), o, ["_testMethodName", "_outcome"], run, [], also


def op_c_doCleanups(w):
    out, before, also = old_outcome(w)
    o, k = case(w, {"_cleanups": lambda w: w.name(triples(w)), "_outcome": lambda w: w.rng.choice([None, out, out])}, [("_callCleanup", w.fn("self._callCleanup", None, ERR))])
    watching(w, o, ["_cleanups"])
    if w.rng.random() < .5:
        w.sets = []
    w.bad = w.rng.choice([.05, .3])

    def run():
        with Patch(*reports(w)):
            return o.doCleanups()
    return [k], o, ["_cleanups", "_outcome"], run, before, also


def op_c_doClassCleanups(w):
    k = some_class(w)
    before, also = class_attrs(w, k, {"_class_cleanups": triples, "tearDown_exceptions": lambda w: []})
    w.bad = w.rng.choice([.05, .4])
    return [k], None, [], lambda: k.doClassCleanups(), before, also


def op_c_debug(w):
    seldom = lambda w: False if w.rng.random() < .8 else mark(w)
    o, k = case(w, {"_testMethodName": lambda w: w.rng.choice(METHOD[2:] + ["test_a"]), "_cleanups": lambda w: w.name(triples(w))}, [(n, w.fn("self." + n, None, ERR)) for n in ("_callSetUp", "_callTestMethod", "_callTearDown", "_callCleanup")],
                asks={n: lambda w: Ob(w, {"__unittest_skip__": seldom, "__unittest_skip_why__": mark}) for n in METHOD})
    w.bad = w.rng.choice([0, .02, .1])
    watching(w, o, ["_cleanups"])

    def run():
        with Patch((C, "SkipTest", w.fn("SkipTest", some_exc))):
            return o.debug()
    return [k], o, ["_testMethodName", "_cleanups"], run


# --- the contexts of assertRaises, assertWarns, _assertNotWarns
CONTEXTS = [C._AssertRaisesContext, C._AssertWarnsContext, C._AssertNotWarnsContext]


def asks_class(w, g=flag):
    """isinstance and issubclass; whether a value is a tuple is seen without a call"""
    f = w.fn("isinstance", g, [TypeError])
    return [(C, "isinstance", lambda x, t: isinstance(x, tuple) if t is tuple else f(x, t)), (C, "issubclass", w.fn("issubclass", g, [TypeError]))]


def expected(w, depth=0):
    r = w.rng.random()
    if r < .25 and depth < 3:
        l = [expected(w, depth + 1) for _ in range(w.rng.randrange(4))]
        return tuple(l) if w.rng.random() < .85 else lis(w, *l)
    return w.rng.choice([ValueError, KeyboardInterrupt, UserWarning, Ob(w), Ob(w), 5, None, "x"])


def mostly(w):
    return w.rng.random() < .9


def op_r_isSubtype(w):
    a = [w.rng.choice([BaseException, Warning, Ob(w)]), expected(w)]

    def run():
        with Patch(*asks_class(w, mostly)):
            return C._is_subtype(a[1], a[0])
    return a, None, [], run


def op_r_ctxInit(w):
    o, _ = case(w, {}, base=w.rng.choice(CONTEXTS))
    a = w.some()
    return [a], o, ["test_case", "expected", "msg"], lambda: C._BaseTestCaseContext.__init__(o, a)


def tester(w):
    return w.rng.choice([5, *[Ob(w, {"_formatMessage": Ob, "failureException": fails})] * 9])


op_r_raiseFailure = simple("_raiseFailure", {"test_case": tester, "msg": some}, base=C._BaseTestCaseContext, args=lambda w: [w.some()])


def op_r_raisesInit(w):
    o, _ = case(w, {}, base=w.rng.choice(CONTEXTS))
    left, f = given(w, "expected_regex")
    a = [w.some(), w.some()]
    w.sets = [(o, "self.", [lambda w: ("expected", 5), lambda w: ("msg", 6), lambda w: ("test_case", 7)])]

    def run():
        with Patch((C, "re", types.SimpleNamespace(compile=w.fn("re.compile", Ob, [TypeError, ValueError])))):
            return f(o.__init__, *a)
    return Left(a, *left), o, ["test_case", "expected", "expected_regex", "obj_name", "msg"], run


def op_r_handle(w):
    base = w.rng.choice(CONTEXTS)
    attrs = {"expected": expected, "obj_name": lambda w: None, "msg": lambda w: None}
    w.bad = w.rng.choice([.03, .2])
    o, k = case(w, attrs, [("__enter__", w.fn("self.__enter__", None, ERR)), ("__exit__", w.fn("self.__exit__", boolish, ERR))], base=base)
    name = w.rng.choice(["assertRaises", "assertWarnsRegex", "é"])
    f = w.rng.choice([5, None, "x", *[Ob(w, {"__name__": word_or})] * 9])
    a = () if w.rng.random() < .3 else (f, *args_of(w)[0])
    kw = {n: w.some() for n in w.rng.sample(["msg", "msg", "a", "it's", "é\n", "self"], w.rng.randrange(3))}
    before = [["self." + n, val(getattr(k, n))] for n in ("_base_type", "_base_type_str")]

    def run():
        with Patch(*asks_class(w, mostly)):
            return o.handle(name, a, dict(kw))
    return [k, name, a, kw], o, list(attrs), run, before


def op_r_enterSelf(w):
    o, _ = case(w, {}, base=C._AssertRaisesContext)
    return [], None, [], o.__enter__


def regex(w):
    return w.rng.choice([None, None, 5, *[Ob(w, {"search": lambda w: Ob(w, ret=boolish), "pattern": word_or})] * 5])


CTX = {"expected": lambda w: w.rng.choice([5, None, "x", *[Ob(w, {"__name__": word_or})] * 7]), "expected_regex": regex, "obj_name": lambda w: w.rng.choice([None, None, "", "f", 5, Ob(w)])}


def exc_args(w):
    return w.rng.choice([(None, None, None), (None, None, None), (Ob(w), Ob(w), Ob(w)), (ValueError, Ob(w), Ob(w)), (5, w.some(), w.some())])


def fail(w):
    old = w.fn("self._raiseFailure", None, [AssertionError])

    def f(m):
        bad, w.bad = w.bad, .7
        try:
            return old(m)
        finally:
            w.bad = bad
    return f


def op_r_raisesExit(w):
    attrs = {**CTX, "exception": lambda w: None}
    o, k = case(w, attrs, [("_raiseFailure", fail(w))], base=C._AssertRaisesContext)
    a = exc_args(w)
    w.bad = w.rng.choice([.02, .15])

    def run():
        with Patch(*asks_class(w, lambda w: w.rng.random() < .8), (C, "traceback", types.SimpleNamespace(clear_frames=w.fn("traceback.clear_frames")))):
            return o.__exit__(*a)
    return [k, *a], o, list(attrs), run


def manager(w):
    return w.rng.choice([5, *[Ob(w, {"__enter__": lambda w: Ob(w, ret=Ob), "__exit__": Ob})] * 12])


def op_r_warnsEnter(w):
    names = ["warnings_manager", "warnings"]
    o, k = case(w, {}, base=C._AssertWarnsContext)
    w.sets = [(o, "self.", [lambda w: ("warnings_manager", manager(w)), lambda w: ("warnings", 5)])]
    modules = lambda w: [w.rng.choice([None, 5, *[Ob(w, {"__warningregistry__": mark})] * 6]) for _ in range(w.rng.randrange(5))]
    w.bad = w.rng.choice([.02, .15])

    def run():
        with Patch((C, "sys", types.SimpleNamespace(modules=types.SimpleNamespace(values=w.fn("sys.modules.values", modules)))),
                   (C, "warnings", types.SimpleNamespace(catch_warnings=w.fn("warnings.catch_warnings", manager), simplefilter=w.fn("warnings.simplefilter")))):
            return o.__enter__()
    return [k], o, names, run


class Modules:
    def __init__(self, w):
        self.w = w

    def __getitem__(self, m):
        return self.w.call("sys.modules[]", (m,), {}, Ob, [KeyError, KeyError, TypeError])


def caught(w):
    message = lambda w: w.rng.choice([None, 5, "t", *[Ob(w)] * 6])
    module = lambda w: w.rng.choice([None, "m", "m", Ob(w)])
    return [w.rng.choice([5, *[Ob(w, {"message": message, "module": module})] * 15]) for _ in range(w.rng.choice([0, 1, 1, 2, 3, 4]))]


def warns_exit(base):
    def op(w):
        attrs = {**CTX, "warnings_manager": manager, "warnings": caught, "warning": lambda w: None, "filename": lambda w: None, "lineno": lambda w: None}
        o, k = case(w, attrs, [("_raiseFailure", fail(w))], base=base)
        a = exc_args(w) if w.rng.random() < .4 else (None, None, None)
        w.bad = w.rng.choice([0, .02, .1])
        if w.rng.random() < .5:
            w.sets = []

        def run():
            with Patch(*asks_class(w), (C, "sys", types.SimpleNamespace(modules=Modules(w))), (C, "vars", w.fn("vars", lambda w: Ob(w, {"setdefault": Ob}), [TypeError])),
                       (C, "warnings", types.SimpleNamespace(warn_explicit=w.fn("warnings.warn_explicit", None, [RuntimeWarning])))):
                return o.__exit__(*a)
        return [k, *a], o, list(attrs), run
    return op


op_r_warnsExit, op_r_notWarnsExit = warns_exit(C._AssertWarnsContext), warns_exit(C._AssertNotWarnsContext)


def making(name, cls, regex=False):
    def op(w):
        o, _ = case(w, {})
        a, kw = args_of(w)
        kw.pop("self", None)
        first = [w.some() for _ in range(1 + regex)]

        def run():
            with Patch((C, cls, w.fn(cls, lambda w: w.rng.choice([5, *[Ob(w, {"handle": Ob})] * 9]), [ValueError]))):
                return getattr(o, name)(*first, *a, **kw)
        return [*first, a, kw], None, [], run
    return op


op_r_assertRaises, op_r_assertWarns, op_r_assertNotWarns = making("assertRaises", "_AssertRaisesContext"), making("assertWarns", "_AssertWarnsContext"), making("_assertNotWarns", "_AssertNotWarnsContext")
op_r_assertRaisesRegex, op_r_assertWarnsRegex = making("assertRaisesRegex", "_AssertRaisesContext", True), making("assertWarnsRegex", "_AssertWarnsContext", True)


def logs(name, *params):
    def op(w):
        import unittest._log as L
        o, _ = case(w, {})
        left, f = given(w, *params)

        def run():
            with Patch((L, "_AssertLogsContext", w.fn("_AssertLogsContext"))):
                return f(getattr(o, name))
        return Left([], *left), None, [], run
    return op


op_r_assertLogs, op_r_assertNoLogs = logs("assertLogs", "logger", "level", "formatter"), logs("assertNoLogs", "logger", "level")


# --- the assert methods
class Tup(tuple):
    """A tuple whose repr is asked"""

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))


Tup.__name__ = "tuple"


def tup(w, f, n=4):
    if w.rng.random() < .2:
        return lis(w, *(f(w) for _ in range(w.rng.randrange(n))))
    t = Tup(f(w) for _ in range(w.rng.randrange(n)))
    t.w = w
    return t


def failing(w):
    """_formatMessage and fail of self; fail gives an answer now and then"""
    def fail(m):
        old, w.bad = w.bad, .8
        try:
            return w.call("self.fail", (m,), {}, None, [AssertionError])
        finally:
            w.bad = old
    return [("_formatMessage", w.fn("self._formatMessage")), ("fail", fail)]


def words(w):
    """What a helper for texts gives: a text, and now and then another object"""
    return w.rng.choice([P.word(w.rng), P.word(w.rng), P.word(w.rng), P.word(w.rng), Ob(w), None])


def asserting(name, args, attrs={}, patches=lambda w: (), pairs=False, own=False, given_msg=True):
    """own: the method raises self.failureException itself, and the class is an argument"""
    attrs = {"failureException": fails, **attrs} if own else attrs

    def op(w):
        o, k = case(w, attrs, failing(w), keep=True)     # failureException is there: the class has it
        a = args(w)
        if pairs:
            w.pairs = lambda: [(a[0], a[1])]
        left, f = given(w, "msg") if given_msg else ([], None)
        w.bad = w.rng.choice([.02, .15])

        def run():
            with Patch((C, "safe_repr", w.fn("safe_repr", words)), *patches(w)):
                return f(getattr(o, name), *a) if f else getattr(o, name)(*a)
        return Left([k, *a] if own else a, *left), o if own else None, list(attrs), run
    return op


def order(name):
    """`<` and its likes: when Python asks the right side, it is the same question. w.order is the operator in the source."""
    def f(self, other):
        return self.w.call(self.w.order, (self, other) if name == {"<": "__lt__", "<=": "__le__", ">": "__gt__", ">=": "__ge__"}[self.w.order] else (other, self), {}, boolish, [TypeError])
    return f


for n_ in ("__lt__", "__le__", "__gt__", "__ge__"):
    setattr(Ob, n_, order(n_))
Ob.__ne__ = op2("!=")
Ob.__contains__ = lambda self, x: self.w.call("in", (x, self), {}, boolish, [TypeError])
Ob.__iter__ = lambda self: iter(self.w.call("iter", (self,), {}, lambda w: [w.some() for _ in range(w.rng.randrange(4))], [TypeError]))
Ob.__getitem__ = lambda self, s: self.w.call("[:]", (self, s.start, s.stop), {}, None, [TypeError])
one, two_ = lambda w: [odd(w) if w.rng.random() < .25 else w.some()], lambda w: [w.some(), w.some()]
op_a_assertFalse, op_a_assertTrue = asserting("assertFalse", one, own=True), asserting("assertTrue", one, own=True)
op_a_assertIsNone, op_a_assertIsNotNone = asserting("assertIsNone", one), asserting("assertIsNotNone", one)


def op_a_formatMessage(w):
    o, k = case(w, {"longMessage": lambda w: w.rng.choice([True, True, True, False, None, 0, Ob(w)])}, keep=True)
    a = [w.some(), w.rng.choice([P.word(w.rng), "x is not y", Ob(w)])]
    w.bad = w.rng.choice([.02, .3])

    def run():
        with Patch((C, "safe_repr", w.fn("safe_repr", words))):
            return o._formatMessage(*a)
    return [k, *a], o, ["longMessage"], run


def member(w):
    if w.rng.random() < .3:
        return [w.rng.choice(["", "a", "ab", "b", "é", None, 5]), w.rng.choice(["", "ab", "aab", "xé", "ba"])]
    return [w.some(), w.rng.choice([5, None, True, Ob(w), Ob(w), Ob(w), Ob(w)])]


op_a_assertIn, op_a_assertNotIn = asserting("assertIn", member), asserting("assertNotIn", member)


def identical(name, both):
    base = asserting(name, lambda w: (lambda a: [a, a if w.rng.random() < .5 else w.some()])(w.some()))

    def op(w):
        a, *more = base(w)
        same = a[0] is a[1]
        new = Left([same, *a[:2 if both else 1]])
        new.left = a.left
        return new, *more
    return op


op_a_assertIs, op_a_assertIsNot = identical("assertIs", True), identical("assertIsNot", False)


def ordered(name, op_):
    values = lambda w: w.rng.choice([None, True, False, 0, 1, 2, -5, 10 ** 4300, "", "a", "ab", "b", "é", Ob(w), Ob(w), Ob(w), Ob(w)])
    base = asserting(name, lambda w: (lambda a: [a, a if w.rng.random() < .1 else values(w)])(values(w)), pairs=True)

    def op(w):
        w.order = op_
        return base(w)
    return op


op_a_assertLess, op_a_assertLessEqual, op_a_assertGreater, op_a_assertGreaterEqual = ordered("assertLess", "<"), ordered("assertLessEqual", "<="), ordered("assertGreater", ">"), ordered("assertGreaterEqual", ">=")
equals = lambda w: (lambda a: [a, a if w.rng.random() < .3 else w.some()])(w.some())
op_a_assertNotEqual = asserting("assertNotEqual", equals, own=True, pairs=True)
op_a_baseAssertEqual = asserting("_baseAssertEqual", equals, own=True, pairs=True, patches=lambda w: [(C, "_common_shorten_repr", w.fn("_common_shorten_repr", lambda w: (words(w), words(w))))])


def op_a_assertEqual(w):
    base = asserting("assertEqual", equals)
    a, holder, names, run = base(w)
    get = w.fn("self._getAssertEqualityFunc", lambda w: w.rng.choice([5, *[Ob(w)] * 9]))

    def go():
        with Patch((C.TestCase, "_getAssertEqualityFunc", staticmethod(get))):
            return run()
    return a, holder, names, go


def op_a_getEqualityFunc(w):
    o, k = case(w, {"_type_equality_funcs": table}, asks={n: Ob for n in ("assertX", "")})
    a = two_(w)
    kinds = w.rng.choice([[list], [list, str], TYPES])

    def run():
        with Patch((C, "type", w.fn("type", lambda w: w.rng.choice(kinds)))):
            return o._getAssertEqualityFunc(*a)
    return [k, *a], o, ["_type_equality_funcs"], run


def either(w):
    return w.some() if w.rng.random() < .5 else tup(w, World.some)


def classes(w):
    return [w.some(), either(w)]


kinds = lambda w: asks_class(w)
op_a_assertIsInstance, op_a_assertNotIsInstance = asserting("assertIsInstance", classes, patches=kinds), asserting("assertNotIsInstance", classes, patches=kinds)
op_a_assertIsSubclass, op_a_assertNotIsSubclass = asserting("assertIsSubclass", classes, patches=kinds), asserting("assertNotIsSubclass", classes, patches=kinds)


def kind_of(w):
    f = w.fn("type", lambda w: Ob(w, {"__name__": word_or}))
    f.__name__ = "type"
    return f


def having(name):
    base = lambda w: [w.rng.choice([w.some(), Ob(w, {"__name__": word_or}), Ob(w, {"__name__": word_or})]), w.rng.choice(["x", "é'", "", Ob(w), 5])]
    return asserting(name, base, patches=lambda w: [*asks_class(w), (C, "hasattr", w.fn("hasattr", flag, [TypeError])), (C, "type", kind_of(w))])


op_a_assertHasAttr, op_a_assertNotHasAttr = having("assertHasAttr"), having("assertNotHasAttr")


def matching(name):
    def args(w):
        t = w.rng.choice(["abc", "é\n", *[Ob(w)] * 4, None, 5])
        ends = sorted(w.rng.randint(0, len(t)) for _ in "ab") if type(t) is str else [w.some(), w.some()]
        match = lambda w: w.rng.choice([None, *[Ob(w, {"start": lambda w: Ob(w, ret=lambda w: ends[0]), "end": lambda w: Ob(w, ret=lambda w: ends[1])})] * 6])
        w.rx = lambda w: w.rng.choice([5, *[Ob(w, {"search": lambda w: Ob(w, ret=match), "pattern": word_or})] * 12])
        return [t, w.rng.choice([w.rx(w), w.rx(w), "", "a", None])]
    return asserting(name, args, own=True, patches=lambda w: [(C, "isinstance", w.fn("isinstance", flag)), (C, "re", types.SimpleNamespace(compile=w.fn("re.compile", w.rx, [ValueError, TypeError])))])


op_a_assertRegex, op_a_assertNotRegex = matching("assertRegex"), matching("assertNotRegex")


def op_a_tailTypeCheck(w):
    base = asserting("_tail_type_check", lambda w: [w.some(), either(w), w.some()], given_msg=False,
                     patches=lambda w: [*asks_class(w), (C, "type", kind_of(w))])
    return base(w)


# A text asked for a tuple with an object in it is a limit of the entry unittest-assert-text (it could be a subclass of str).
plain_member = lambda w: w.rng.choice([5, None, True, "a", "", (), {}, {"a": 1}])


def edges(name):
    def args(w):
        if w.rng.random() < .55:
            word = lambda w: w.rng.choice(["", "a", "ab", "b", "é", "abab", "a" * 90, *([5, None, tup(w, plain_member, 2), {}, {"a": 1}] if w.rng.random() < .1 else [])])
            return [word(w) if w.rng.random() < .95 else None, word(w) if w.rng.random() < .5 else tup(w, word)]
        return [Ob(w, {n: lambda w: Ob(w, ret=boolish) for n in ("startswith", "endswith")}), either(w)]

    def op(w):
        check = w.fn("self._tail_type_check", None, [AssertionError])
        a, holder, names, run = asserting(name, args)(w)

        def go():
            with Patch((C.TestCase, "_tail_type_check", staticmethod(check))):
                return run()
        return a, holder, names, go
    return op


op_a_assertStartsWith, op_a_assertNotStartsWith, op_a_assertEndsWith, op_a_assertNotEndsWith = edges("assertStartsWith"), edges("assertNotStartsWith"), edges("assertEndsWith"), edges("assertNotEndsWith")


# --- assertAlmostEqual and the assert methods with a diff
def asserting_with(name, args, names=("msg",), attrs={}, patches=lambda w: (), pairs=False, own=False, methods={}, some=None):
    """As asserting, for more arguments that may be left out; a.pairs may be changed by the test"""
    attrs = {"failureException": fails, **attrs} if own else attrs

    def op(w):
        o, k = case(w, attrs, [*failing(w), *((n, w.fn("self." + n, g)) for n, g in methods.items())], keep=True)
        a = args(w)
        w.compared = [(a[0], a[1])]
        w.items = []
        w.pairs = lambda: [*w.compared, tuple(w.items[-2:])] if len(w.items) > 1 else w.compared
        left, f = given(w, *names, some=some) if names else ([], None)
        w.bad = w.rng.choice([.01, .1])

        def run():
            with Patch((C, "safe_repr", w.fn("safe_repr", words)), (C, "_common_shorten_repr", w.fn("_common_shorten_repr", lambda w: (words(w), words(w)))), *patches(w)):
                return f(getattr(o, name), *a) if f else getattr(o, name)(*a)
        return Left([k, *a] if own else a, *left), o if own else None, list(attrs), run
    return op


number = lambda w: w.rng.choice([None, True, 0, 1, 2, -3, 10 ** 4300, "a", *[Ob(w)] * 6])


def near(name):
    """abs and round of numbers are those of Python; objects are asked."""
    def patches(w):
        ab, ro = w.fn("abs", number, [TypeError]), w.fn("round", number, [TypeError])
        return [(C, "abs", lambda x: ab(x) if isinstance(x, Ob) else abs(x)), (C, "round", lambda d, p: round(d, p) if isinstance(d, int) and isinstance(p, int) and p >= 0 else ro(d, p))]

    base = asserting_with(name, lambda w: (lambda a: [a, a if w.rng.random() < .2 else number(w)])(number(w)), ("places", "msg", "delta"), patches=patches, own=True)

    def op(w):
        w.order = "<=" if name == "assertAlmostEqual" else ">"
        a, *more = base(w)
        return a, *more
    return op


op_d_assertAlmostEqual, op_d_assertNotAlmostEqual = near("assertAlmostEqual"), near("assertNotAlmostEqual")
LINES = ["", "a", "a\n", "a\nb", "\n", "b\r\nc", "é\x0bx", "x\u2028", "a\n\nb\n"]


def diffing(w):
    """pformat gives a text, ndiff some lines"""
    line = lambda w: w.rng.choice(LINES)
    return [(C, "pprint", types.SimpleNamespace(pformat=w.fn("pprint.pformat", line))), (C, "difflib", types.SimpleNamespace(ndiff=w.fn("difflib.ndiff", lambda w: [line(w) for _ in range(w.rng.randrange(4))])))]


class Lst(list):
    """A list that writes down == and keeps the members it gives for w.pairs; its length is its own"""
    __hash__ = object.__hash__
    __eq__ = op2("==")

    def __getitem__(self, i):
        x = list.__getitem__(self, i)
        self.w.items.append(x)
        return x


class Word(str):
    def __getitem__(self, i):
        x = str.__getitem__(self, i)
        self.w.items.append(x)
        return x


def with_w(x, w):
    x.w = w
    return x


def sequence(w):
    k = w.rng.random()
    if k < .3:
        x = w.rng.choice(["", "ab", "abc", "ax", "é", None, 5, True])
        return with_w(Word(x), w) if type(x) is str else x
    if k < .7:
        return with_w(Lst(w.rng.choice([1, True, 2, "a", None, Ob(w)]) for _ in range(w.rng.randrange(4))), w)
    return Seq(w)


class Seq(Ob):
    """A sequence that is asked for its length and its members"""

    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4), [TypeError, NotImplementedError])

    def __getitem__(self, i):
        x = self.w.call("[]", (self, i), {}, lambda w: w.rng.choice([1, 1, 2, "a", Ob(w)]), [TypeError, IndexError, NotImplementedError])
        self.w.items.append(x)
        return x


def op_d_assertSequenceEqual(w):
    r = w.rng
    kinds = r.choice([[list], [list, str]])
    a = sequence(w)
    more = [with_w(Lst([*list.__iter__(a), 1]), w), with_w(Lst(list(list.__iter__(a))[:-1]), w), with_w(Lst(list.__iter__(a)), w)] if type(a) is Lst else [a]
    b = r.choice([a, *[sequence(w)] * 3, *more])
    kind = lambda w: Ob(w, {"__name__": lambda w: w.rng.choice(["list", "tuple", "", "éA", "ßx", "MyList", "ǆ"])})
    base = asserting_with("assertSequenceEqual", lambda w: [a, b], ("msg", "seq_type"), own=True, methods={"_truncateMessage": None},
                          patches=lambda w: [*diffing(w), (C, "isinstance", w.fn("isinstance", lambda w: r.random() < .85)), (C, "type", w.fn("type", lambda w: r.choice(kinds)))],
                          some=lambda w, n: w.some() if n == "msg" else r.choice([None, None, 5, "", *[kind(w)] * 8]))
    return base(w)


def op_d_truncateMessage(w):
    text = lambda w: w.rng.choice(["", "a", "é" * 5, "ab\n" * 9, "x" * 100, "x" * 120])
    limit = lambda w: w.rng.choice([None, 0, 1, 5, 27, 99, 100, 101, 640, -1, True, "a", *[Ob(w)] * 5])
    w.order = "<="
    return asserting_with("_truncateMessage", lambda w: [text(w), text(w)], (), {"maxDiff": limit}, own=True)(w)


op_d_assertListEqual, op_d_assertTupleEqual = (asserting_with(n, two_, methods={"assertSequenceEqual": None}) for n in ("assertListEqual", "assertTupleEqual"))


def op_d_assertSetEqual(w):
    items = lambda w: w.rng.choice([[], [], [w.some() for _ in range(3)], "ab", "", None, 5, {"k": 1, 2: 3}, {}, lis(w, 1, "a"), Seq(w), Seq(w)])
    side = lambda w: w.rng.choice([w.some(), *[Ob(w, {"difference": lambda w: Ob(w, ret=items)})] * 9])
    return asserting_with("assertSetEqual", lambda w: [side(w), side(w)])(w)


op_d_assertDictEqual = asserting_with("assertDictEqual", equals, methods={"_truncateMessage": None, "assertIsInstance": None}, patches=diffing)


def op_d_assertCountEqual(w):
    found = lambda w: w.rng.choice([[], None, *[[(w.rng.choice([0, 1, 12, 10 ** 4300 if w.rng.random() < .1 else 3]), w.rng.randrange(3), w.some()) for _ in range(w.rng.randrange(1, 4))]] * 5])

    def counter(w):
        x = w.rng.choice([Ob(w), Ob(w), Ob(w), 5])
        w.compared = [(w.compared[0][1], x)]
        return x
    return asserting_with("assertCountEqual", two_, methods={"_truncateMessage": None}, patches=lambda w: [
        (C, "list", w.fn("list", None, [TypeError])), (C, "collections", types.SimpleNamespace(Counter=w.fn("collections.Counter", counter, [TypeError]))),
        (C, "_count_diff_all_purpose", w.fn("_count_diff_all_purpose", found)), (C, "_count_diff_hashable", w.fn("_count_diff_hashable", found))])(w)


def op_d_assertMultiLineEqual(w):
    line = lambda w: "".join(w.rng.choice(LINES) for _ in range(w.rng.choice([0, 1, 1, 2, 3])))
    w.order = ">"
    limit = lambda w: w.rng.choice([65536, 65536, 0, 1, 2, 3, None, "a", Ob(w), Ob(w)])
    return asserting_with("assertMultiLineEqual", lambda w: [line(w), line(w)], attrs={"_diffThreshold": limit}, own=True, methods={"_truncateMessage": None, "assertIsInstance": None, "_baseAssertEqual": None}, patches=diffing)(w)


OPS = {n[3:].replace("_", ".", 1) if n.startswith(("op_c_", "op_r_", "op_a_", "op_d_")) else n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"testPart": 6, "doModuleCleanups": 3, "enterContext": 3, "addError": 2, "c.run": 14, "c.subTest": 8, "c.doCleanups": 4, "c.debug": 4, "c.doClassCleanups": 3, "c.short": 2, "c.ftShort": 2, "c.subDescription": 3, "c.chainIter": 2, "r.handle": 8, "r.raisesExit": 6, "r.warnsEnter": 3, "r.warnsExit": 10, "r.notWarnsExit": 4, "r.raiseFailure": 2, "a.assertNotRegex": 3, "d.assertSequenceEqual": 8, "d.assertAlmostEqual": 3, "d.assertNotAlmostEqual": 3, "d.assertSetEqual": 3, "d.assertCountEqual": 2, "d.assertMultiLineEqual": 3, "a.formatMessage": 2, "a.getEqualityFunc": 2, "a.assertNotIsSubclass": 2, "a.tailTypeCheck": 3, **{"a.assert%sWith" % n: 2 for n in ("Starts", "NotStarts", "Ends", "NotEnds")}}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = World(rng)
    args, holder, names, run, *more = OPS[name](w)
    if w.renamed and args and type(args[0]) is str and args[0] == w.renamed[0]:
        args[0] = w.renamed[1]
    attrs = [["self." + n, val(v)] for n, v in vars(holder).items() if n in names] if holder is not None else []
    attrs += more[0] if more else []
    args_ = [val(a) for a in args]
    left = [None if x is None else [val(x[0])] for x in getattr(args, "left", [])]
    try:
        r = run()
        w.scan()
        r = ["ok", val(r)]
        SEEN[name + " ok"] += 1
    except P.Shape:
        raise
    except BaseException as e:
        w.scan()
        if not (getattr(e, "known", False) or isinstance(e, (AttributeError, TypeError, ValueError, RuntimeError, NameError, C.SkipTest)) or type(e) in ERR):
            traceback.print_exc()
        r = ["exc", type(e).__name__, val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    attrs += [["%%%d" % x.n, val(l)] for x, l in w.tuples]
    also = more[1] if more[1:] else []
    now = [([val(vars(holder)[n])] if n in vars(holder) else None) for n in names] + [[val(vars(o)[n])] if n in vars(o) else None for _, o, n in also]
    for f in w.after:
        f()
    OLD.update((i, x[2]) for i, x in NEW.items())
    NEW.clear()
    return {"mod": "textlibs", "fn": "ut.run", **w.more(), "op": name, "args": args_, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in names] + [p + n for p, _, n in also], "_py": [r, w.log, now]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    import sys
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    warnings.simplefilter("ignore")
    common.main(gen_case, run_python)
