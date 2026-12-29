"""Differential test of the sentinels, of the helpers for kinds and signatures, of _setup_func, _setup_async_mock, _delegating_property and _format_call_signature, and of _Call, _CallList, _calls_repr and ANY of Lib/unittest/mock.py.

    python3 difftest/textlibs_unittest_mock.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real function runs with isinstance, issubclass, type, partial, exec, the functions of inspect and the other functions of the module as calls of the outside.
"""

import builtins
import re
import sys
import types
import unittest.mock as M

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
from textlibs_pdbout import Left, Patch, given
from textlibs_unittest import Ob, args_of, boolish, lis
from textlibs_unittest_rest import bad, method, self_, some

old_val = U.val
BORN = {}


class Kall(M._Call):
    pass


Kall.__name__ = "_Call"


class Sent(M._SentinelObject):
    """It is known by the moment at which it is made"""

    def __init__(self, name):
        BORN[id(self)] = len(self.w.log), self
        super().__init__(name)


def val(x):
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if type(x) is Kall and id(x) not in W.ME:
        return [{"m": "_Call"}, [val(v) for v in tuple.__iter__(x)]]
    if type(x) is Sent:
        return {"d": [{"i": BORN[id(x)][0]}, {"i": 0}, [{"m": "_SentinelObject"}, val(x.name)]]}
    if type(x) is types.FunctionType and x.__name__ == "checksig":
        return [{"m": x.__qualname__}, val(U.closure(x)["sig"])]
    if type(x) is types.FunctionType and x.__qualname__.startswith(("_setup_func.", "_setup_async_mock.")):
        c = U.closure(x)
        return [{"m": x.__qualname__}, *[val(c[n]) for n in ("funcopy", "mock") if n in c]]
    if type(x) is types.FunctionType and x.__qualname__.startswith("_delegating_property."):
        return [{"m": x.__qualname__}, *[val(v) for v in x.__defaults__]]
    if x is M.asyncio.coroutines._is_coroutine:
        return {"m": "asyncio.coroutines._is_coroutine"}
    return old_val(x)


U.val = U.P.val = W.val = val

U.Lis.__str__ = lambda self: self.w.call("str", (self,), {}, lambda w: U.P.word(w.rng))
U.Lis.__module__, U.Lis.__qualname__ = "builtins", "list"        # messages name the type

NAMES = ["a", "DEFAULT", "__bases__", "", "é", "name", "_sentinels"]


def names(w):
    return w.rng.choice([*NAMES, *NAMES, None, True, 1, 0, -7, Ob(w), Ob(w)])


def key(w):
    return w.rng.choice([names(w), names(w), names(w), names(w), lis(w, 1), {}, {"a": 1}])


def op_sentObjInit(w):
    n, x = w.rng.choice([w.some(), (), ("a",), lis(w)]), M._SentinelObject.__new__(M._SentinelObject)
    return [n], x, ["name"], lambda: x.__init__(n)


def sent_text(name):
    def op(w):
        bad(w)
        x = self_(w, M._SentinelObject, {"name": lambda w: w.rng.choice([w.some(), w.some(), w.some(), (), ("a",), (w.some(),), ("a", w.some()), (None, 1, Ob(w)), U.nt(w), U.nt(w), lis(w)])}, missing=.05)
        return ["_SentinelObject"], x, ["name"], getattr(x, name)
    return op


op_sentRepr = sent_text("__repr__")
op_sentReduce = sent_text("__reduce__")


def op_sentInit(w):
    x = self_(w, M._Sentinel, {"_sentinels": lambda w: w.some()}, missing=.5)
    w.watch = [(x, "_sentinels")]
    return [], x, ["_sentinels"], x.__init__


def op_sentGet(w):
    bad(w)
    table = lambda w: w.name({names(w): w.some() for _ in range(w.rng.randrange(6))})
    n = key(w)
    x = self_(w, M._Sentinel, {"_sentinels": table}, missing=.02)
    if "_sentinels" in vars(x) and w.rng.random() < .3 and not isinstance(n, (list, dict)):
        x._sentinels[n] = w.some()

    def run():
        with Patch((M, "_SentinelObject", Sent)):
            Sent.w = w
            return M._Sentinel.__getattr__(x, n)
    return [n], x, ["_sentinels"], run


def op_sentModule(w):
    x = self_(w, M._Sentinel, {})
    return [], None, [], x.__reduce__


KINDS = [list, tuple, dict, set, int, type, bytes]


def helper(name, args, *outside, gives={}, odds=(0, .05, .2)):
    """outside: names of the module that are calls"""
    f = getattr(M, name)

    def op(w):
        bad(w, *odds)
        a = args(w)
        what = []
        for n in outside:
            g = w.fn(n, gives.get(n))
            what.append((M, n, g) if "." not in n else (M, n.split(".")[0], types.SimpleNamespace(**{n.split(".")[1]: g})))

        def run():
            with Patch(*what):
                return f(*a)
        return list(a), None, [], run
    return op


for n in ("isinstance", "issubclass", "type", "property"):
    if not hasattr(M, n):
        setattr(M, n, getattr(builtins, n))         # Patch puts back what was there
M.exec = exec

one = lambda w: [w.rng.choice([w.some(), *[Ob(w)] * 9])]
sure = {n: boolish for n in ("isinstance", "issubclass", "iscoroutinefunction", "inspect.isawaitable", "_is_instance_mock")}
op_isAsyncObj = helper("_is_async_obj", one, "_is_instance_mock", "isinstance", "iscoroutinefunction", "inspect.isawaitable", gives=sure)
op_isAsyncFunc = helper("_is_async_func", lambda w: [w.rng.choice([w.some(), *[Ob(w, {"__code__": boolish})] * 9])], "iscoroutinefunction", gives=sure)
op_isInstMock = helper("_is_instance_mock", one, "type", "issubclass", gives=sure)
op_isExc = helper("_is_exception", one, "isinstance", "issubclass", gives=sure)
op_extractMock = helper("_extract_mock", one, "isinstance", gives=sure)
op_callable = helper("_callable", lambda w: [w.rng.choice([None, *[Ob(w, {"__call__": lambda w: w.rng.choice([None, 0, Ob(w)])})] * 9])], "isinstance", "_callable", gives=sure)
op_isList = helper("_is_list", one, "type", gives={"type": lambda w: w.rng.choice(KINDS)})


class Dicted(Ob):
    """Its __dict__ is asked too"""

    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, self.gives[n]) if n == "__dict__" else super().__getattribute__(n)


def base(w):
    return Dicted(w, {"__dict__": lambda w: w.rng.choice([w.some(), *[Ob(w, {"get": lambda w: method(w, lambda w: w.rng.choice([None, None, 0, Ob(w)]))})] * 9])})


def op_instCallable(w):
    o = Dicted(w, {"__mro__": lambda w: tuple(base(w) for _ in range(w.rng.randrange(4))), "__call__": lambda w: w.rng.choice([None, 0, Ob(w)]), "__dict__": lambda w: Ob(w, {"get": lambda w: method(w, lambda w: None)})})
    return helper("_instance_callable", lambda w: [o], "isinstance", gives=sure)(w)


def op_isMagic(w):
    n = "".join(w.rng.choice("__a é%s") for _ in range(w.rng.randrange(6)))
    return helper("_is_magic", lambda w: [w.rng.choice([n, "__" + n + "__", "__" + n, n + "__"])])(w)


op_getSig = helper("_get_signature_object", lambda w: [Ob(w), boolish(w), boolish(w)], "isinstance", "partial", "inspect.signature", gives=sure)
old_getSig = op_getSig


def op_getSig(w):
    """ValueError is what counts here"""
    old, U.P.EXC = U.P.EXC, [*U.P.EXC, *[ValueError] * 8]
    a, x, n, run = old_getSig(w)

    def go():
        try:
            return run()
        finally:
            U.P.EXC = old
    U.P.EXC = old

    def begin():
        U.P.EXC = [*old, *[ValueError] * 8]
        return go()
    return a, x, n, begin


op_copyDetails = helper("_copy_func_details", lambda w: [Ob(w), Ob(w)], odds=(0, .1, .4))
pair = lambda w: w.rng.choice([None, *[(w.some(), Ob(w))] * 5])


def defaulted(name, args, outside, patches=lambda w: [], params=("instance",)):
    def op(w):
        bad(w, 0, .05, .2)
        a = args(w)
        left, f = given(w, *params)

        def run():
            with Patch(*[(M, n, w.fn(n, g)) for n, g in outside.items()], *patches(w)):
                m = getattr(M, name)
                return f(lambda *b, **k: m(*a, *b, **k))
        return Left(a, *left), None, [], run
    return op


op_checkSig = defaulted("_check_signature", lambda w: [w.some(), w.some(), w.some()], {"_get_signature_object": pair, "_copy_func_details": None, "type": Ob})


class Word(str):
    """isidentifier() is a call"""

    def isidentifier(self):
        return self.w.call("isidentifier", (self,), {}, boolish)


def word(w):
    x = Word(w.rng.choice(["f", "<lambda>", "é", "", "mock", "class", "a b", "%s"]))
    x.w = w
    return x


def executing(w):
    def run(src, context):
        context[re.match(r"(?:async )?def (.*?)\(\*args", src)[1]] = w.call("exec", (src, dict(context)))
    return [(M, "exec", run)]


op_setSig = defaulted("_set_signature", lambda w: [w.some(), w.rng.choice([None, 5, *[Ob(w, {"__name__": word})] * 15])], {"isinstance": boolish, "_get_signature_object": pair, "_copy_func_details": None, "_setup_func": None}, executing)


op_setAsyncSig = defaulted("_set_async_signature", lambda w: [w.some(), w.rng.choice([None, 5, *[Ob(w, {"__name__": lambda w: w.rng.choice(["f", "<lambda>", "é", "", "a b", "%s", "g"])})] * 15])], {"isinstance": boolish, "_get_signature_object": pair, "_copy_func_details": None, "_setup_func": None, "_setup_async_mock": None}, executing, ("instance", "is_async_mock"))


# _setup_func, _setup_async_mock and _delegating_property, with the functions that they make
def mostly(w):
    return w.rng.choice([w.some(), *[Ob(w)] * 9])


def op_setupFunc(w):
    bad(w, 0, 0, .05)
    a = [mostly(w), mostly(w), w.some()]

    def run():
        with Patch((M, "_CallList", w.fn("_CallList"))):
            return M._setup_func(*a)
    return a, None, [], run


def op_setupAsync(w):
    bad(w, 0, 0, .05)
    a = [mostly(w)]

    def run():
        with Patch((M, "_CallList", w.fn("_CallList")), (M, "partial", w.fn("partial"))):
            return M._setup_async_mock(*a)
    return a, None, [], run


plain_mock = lambda: types.SimpleNamespace(return_value=1, side_effect=None, _mock_children={})


def rebound(f, **cells):
    """The function f of the module with other things in its cells"""
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, f.__defaults__, tuple(types.CellType(cells[n]) for n in f.__code__.co_freevars))


def op_passOn(w):
    bad(w)
    f = plain_mock()
    M._setup_func(f, plain_mock(), None)
    n, (a, k) = w.rng.choice(["assert_called_with", "assert_called", "assert_not_called", "assert_called_once", "assert_called_once_with", "assert_has_calls", "assert_any_call"]), args_of(w)
    m = w.rng.choice([w.some(), *[Ob(w, {n: method})] * 9])
    g = rebound(getattr(f, n), mock=m)
    return [n, m, a, k], None, [], lambda: g(*a, **k)


def op_resetFunc(w):
    bad(w, 0, 0, .05)
    f = plain_mock()
    M._setup_func(f, plain_mock(), None)
    ret = lambda w: w.rng.choice([m, m, w.some(), Ob(w, {"reset_mock": method}), Ob(w, {"reset_mock": method})])
    m = w.rng.choice([w.some(), *[Ob(w, {"reset_mock": method})] * 12])
    o = w.rng.choice([w.some(), *[Ob(w, {"return_value": ret})] * 12])
    g = rebound(f.reset_mock, funcopy=o, mock=m)

    def run():
        with Patch((M, "_CallList", w.fn("_CallList")), (M, "_is_instance_mock", w.fn("_is_instance_mock", boolish))):
            return g()
    return [o, m], None, [], run


def op_asyncWrapper(w):
    bad(w)
    f, n, (a, k) = types.SimpleNamespace(), w.rng.choice(["assert_awaited", "assert_not_awaited", "é", ""]), args_of(w)
    M._setup_async_mock(f)
    m = w.rng.choice([w.some(), *[Ob(w, {"mock": lambda w: w.rng.choice([w.some(), *[Ob(w, {n: method})] * 9])})] * 9])
    g = rebound(f.assert_awaited.func, mock=m)
    return [m, n, a, k], None, [], lambda: g(n, *a, **k)


def op_delegating(w):
    bad(w, 0, 0, .2)
    a = [w.rng.choice(["called", "x", "", "é", "_mock_", "a" * 300, None, 5, True, 10 ** 4300])]

    def run():
        with Patch((M, "_allowed_names", types.SimpleNamespace(add=w.fn("_allowed_names.add"))), (M, "property", w.fn("property"))):
            return M._delegating_property(*a)
    return a, None, [], run


def delegated(n):
    with Patch((M, "_allowed_names", set())):
        return M._delegating_property(n)


class Table(Ob):
    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v), {}, None, [TypeError])


def delegator(w, n):
    return w.rng.choice([w.rng.choice(W.FEW), *[Dicted(w, {"_mock_delegate": lambda w: w.rng.choice([None, None, None, 5, "", True, *[Ob(w)] * 4]), "__dict__": Table})] * 12])


a_param = lambda w, n: w.rng.choice(["x", "", "called", "_mock_y"])


def op_propGet(w):
    bad(w)
    n, x = w.rng.choice(["called", "é", "", "side_effect"]), delegator(w, 0)
    left, f = given(w, "name", "_the_name", some=a_param)
    get = delegated(n).fget
    return Left([n, "_mock_" + n, x], *left), None, [], lambda: f(get, x)


def op_propSet(w):
    bad(w)
    n, x, v = w.rng.choice(["called", "é", "", "side_effect"]), delegator(w, 0), w.some()
    left, f = given(w, "name", "_the_name", some=a_param)
    put = delegated(n).fset
    return Left([n, "_mock_" + n, x, v], *left), None, [], lambda: f(put, x, v)


# _format_call_signature
class Run(Ob):
    """It can be iterated"""

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: tuple(w.some() for _ in range(w.rng.choice([2, 2, 2, 0, 1, 3]))), [TypeError]))


def part(w):
    return "".join(w.rng.choice(["a", "f.g", "%%", "%%", "é", "%s", "%(", "%"][: 5 if w.rng.random() < .8 else 8]) for _ in range(w.rng.randrange(4)))


def op_formatSig(w):
    bad(w, 0, 0, .1)
    r = w.rng
    name = r.choice([part(w), part(w), part(w), part(w), None, 5, Ob(w), Ob(w), lis(w), (), ("a",), (w.some(),), ("a", 1), U.nt(w), U.nt(w)])
    word = lambda: r.choice(["k", "%s", "%", "é", "%%"])
    args = r.choice([*[tuple(w.some() for _ in range(r.choice([0, 0, 1, 2, 3])))] * 8, lis(w, 1, "a"), None, 5, "ab", "", {}, {"a": 1, 2: 3}, Run(w), Run(w)])
    kw = r.choice([*[{r.choice([word(), word(), word(), None, 5, Ob(w)]): w.some() for _ in range(r.choice([0, 0, 1, 2, 3]))}] * 9, None, (), 5, "x", lis(w),
                   Ob(w, {"items": lambda w: method(w, lambda w: r.choice([None, 5, Run(w), *[tuple(r.choice([*[(w.some(), w.some())] * 6, (), (1,), "ab", None, (1, 2, 3), Run(w)]) for _ in range(r.randrange(3)))] * 6]))})])
    return [name, args, kw], None, [], lambda: M._format_call_signature(name, args, kw)


def checking(name, args):
    def op(w):
        bad(w, 0, .1)
        got, sig, first = [], w.rng.choice([w.some(), *[Ob(w, {"bind": method})] * 9]), name == "_check_signature"
        t, k = args_of(w)
        f = types.SimpleNamespace(__name__="f")
        with Patch((M, "_get_signature_object", lambda *a: (f, sig)), (M, "_copy_func_details", lambda f, g: got.append(g)), (M, "_setup_func", lambda *a: None)):
            getattr(M, name)(*args(f))
        t = (w.some(), *t) if first and w.rng.random() < .9 else () if first else t        # the first argument is the mock
        return [sig, t, k], None, [], lambda: got[0](*t, **k)
    return op


op_checksigA = checking("_check_signature", lambda f: (f, type("K", (), {})(), False))
op_checksigB = checking("_set_signature", lambda f: (None, f))


# _Call
class Asked:
    """`!=` and `==` are calls, with the member of the other object at the left"""
    right = right_ne = False

    def sides(self, other, flag="right"):
        if type(other) is list:
            other = lis(self.w, *other)
        return (self, other) if isinstance(other, Asked) or not object.__getattribute__(self, flag) else (other, self)

    def __eq__(self, other):
        return self.w.call("==", Asked.sides(self, other), {}, boolish, [TypeError])

    def __ne__(self, other):
        return self.w.call("!=", Asked.sides(self, other, "right_ne"), {}, boolish, [TypeError])

    __hash__ = object.__hash__


class Nb(Asked, Ob):
    pass


class Sized(Nb):
    right = True

    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4), [TypeError])


class Tup(Asked, tuple):
    pass


class Dic(Asked, dict):
    pass


def asked(w, right, ne=False):
    """An object, a tuple or a dict; each has something in it that no other has"""
    x = w.rng.choice([Nb(w), Tup([Ob(w), 1]), Dic(a=Ob(w))])
    object.__setattr__(x, "w", w)
    object.__setattr__(x, "right", right)
    object.__setattr__(x, "right_ne", ne)          # a name or a parent at the right of !=, not one of args and kwargs
    return x


def kself(w, content, attrs, methods={}):
    x = tuple.__new__(Kall, content)
    W.ME[id(x)] = "self", x
    for n, f in attrs.items():
        object.__setattr__(x, n, f(w))
    for n, f in methods.items():
        object.__setattr__(x, n, w.fn("self." + n, f))
    if attrs:
        w.sets = [*w.sets, (x, "self.", [lambda w, n=n, f=f: (n, f(w)) for n, f in attrs.items()])]
    return x


def value(w):
    r = w.rng
    m = lambda: r.choice([w.some(), "n", "", (), (1, Ob(w)), {}, {"a": Ob(w)}, "mm"])
    return r.choice([*[tuple(m() for _ in range(r.choice([0, 1, 1, 2, 2, 2, 3, 3, 4])))] * 8, lis(w, m(), m()), "", "a", "ab", "abc", "abcd", {}, {"a": 1}, {"a": 1, 5: 2}, {"a": 1, "b": 2, "c": 3}, None, 5, True])


def op_kallNew(w):
    bad(w, 0, .1)
    left, f = given(w, "value", "name", "parent", "two", "from_kall", some=lambda w, n: value(w) if n == "value" else boolish(w) if n == "two" else w.some())

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish))):
            return f(M._Call.__new__, Kall)
    return Left([], *left), None, [], run


KALL = {"_mock_name": lambda w: None, "_mock_parent": lambda w: None, "_mock_from_kall": lambda w: None}


def op_kallInit(w):
    left, f = given(w, "value", "name", "parent", "two", "from_kall")
    x = tuple.__new__(Kall, ())
    return Left([], *left), x, list(KALL), lambda: f(x.__init__)


def op_kallEq(w):
    bad(w, 0, 0, .05, .15)
    r = w.rng
    word = lambda right: r.choice(["", "", "a", "a", "b", asked(w, right, right)])
    part = lambda right: r.choice([asked(w, right), asked(w, right), asked(w, right), (), {}, 5, None, "x"])
    shares = r.random() < .5            # an object of both sides: self has no () or 5 then, so that it is known at which side it was asked
    part = lambda right, part=part: asked(w, right) if shares and right else part(right)
    mine = [part(True) for _ in range(r.choice([2, 2, 2, 3, 3, 3, 3, 0, 1, 4]))]
    if len(mine) == 3:
        mine[0] = word(True)
    share = lambda v: r.choice([v, v, r.choice(mine)]) if mine and shares else v
    theirs = [share(part(False)) for _ in range(r.choice([0, 1, 1, 2, 2, 2, 3, 3, 3, 4]))]
    if len(theirs) > 1 and r.random() < .7:
        theirs[0] = word(False)
    parent = lambda w: r.choice([None, 0, "p", 1, asked(w, False), asked(w, False)])
    q = r.choice([None, "p", 1, asked(w, True, True), asked(w, True, True)])
    if r.random() < .8:
        other = tuple.__new__(Parented, theirs)
        other._mock_parent = q
    else:
        other, q = r.choice([tuple(theirs), lis(w, *theirs), "", "a", "ab", "abc", "abcd", {}, {"a": 1}, {"a": 1, "b": 2}, None, 5]), None
    x = kself(w, mine, {"_mock_parent": parent})

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish))):
            return M._Call.__eq__(x, other)
    return [mine, other, q], x, ["_mock_parent"], run


class Parented(tuple):
    pass


a_name = lambda w: w.rng.choice([None, None, "", "a", "a.b", "()", "().x", "a()"])


def kall_method(name, attrs, args=lambda w: [], outside={}, content=lambda w: (), methods={}, own=False, calls=False):
    def op(w):
        bad(w, 0, .05, .2)
        c = content(w)
        x, a, k = kself(w, c, attrs, methods), args(w), {}
        shown, f = [*[c] * own, *a], getattr(M._Call, name)
        if calls:
            a, k = args_of(w)
            shown = [a, k]

        def run():
            with Patch(*[(M, n, w.fn(n, g)) for n, g in outside.items()]):
                return f.fget(x) if type(f) is property else f(x, *a, **k)
        return shown, x, list(attrs), run
    return op


op_kallCall = kall_method("__call__", {"_mock_name": a_name}, outside={"_Call": None}, calls=True)
op_kallAttr = kall_method("__getattr__", {"_mock_name": a_name}, lambda w: [w.rng.choice([w.some(), "a", "b", "__x__", ""])], {"_Call": None})
contents = lambda w: tuple(w.some() for _ in range(w.rng.choice([2, 2, 2, 3, 3, 3, 0, 1, 4, 5])))
op_kallArgs = kall_method("_get_call_arguments", {}, content=contents, own=True)
a_pair = lambda w: w.rng.choice([*[(w.some(), w.some())] * 6, (), (w.some(),), None, 5, "ab", "a"])
op_argsOf = kall_method("args", {}, methods={"_get_call_arguments": a_pair})
op_kwargsOf = kall_method("kwargs", {}, methods={"_get_call_arguments": a_pair})


def named_contents(w):
    c, starts = contents(w), lambda w: method(w, boolish)
    return (w.rng.choice(["", "a", "()", "().a", "a()", None, 0, 1, U.nt(w, startswith=starts), Ob(w, {"startswith": starts})]), *c[1:]) if len(c) == 3 else c


op_kallText = kall_method("__repr__", {"_mock_from_kall": boolish, "_mock_name": a_name}, outside={"_format_call_signature": None}, content=named_contents, own=True)


def op_kallGet(w):
    bad(w)
    get = M._Call.__getattribute__
    x, a, f = kself(w, (), {}), w.rng.choice([*tuple.__dict__, "a", "__x__", "_mock_name", "", "__class__", "__init__", "Count", "__reduce__"]), w.fn("tuple.__getattribute__")

    class Fake:
        def __getattribute__(self, n):
            return {"__dict__": tuple.__dict__, "__getattribute__": f}[n]

    def run():
        with Patch((M, "tuple", Fake())):
            return get(x, a)
    return [a], None, [], run


def op_callList(w):
    bad(w, 0, 0, .1)
    thing = lambda w: Ob(w, {"_mock_from_kall": boolish, "_mock_parent": lambda w: w.rng.choice([None, thing(w), thing(w)])})
    x = w.rng.choice([thing(w), thing(w), thing(w), thing(w), None, 5])

    def run():
        f = w.fn("_CallList")
        with Patch((M, "_CallList", lambda l: f(lis(w, *l)))):
            return M._Call.call_list(x)
    return [x], None, [], run


# _CallList, _calls_repr, ANY
U.Lis.__eq__ = lambda self, other: self.w.call("==", (lis(self.w, *other), self), {}, boolish, [TypeError]) if type(other) is list else list.__eq__(self, other)


def ours(w):
    x = M._CallList([w.some() for _ in range(w.rng.randrange(6))])
    W.ME[id(x)] = "self", x
    return x


def op_listHas(w):
    bad(w, 0, 0, .05, .2)
    x, v = ours(w), w.rng.choice([*[lis(w, *[w.some() for _ in range(w.rng.randrange(5))])] * 6, Sized(w), 5, None, (1,)])
    fake = type("list", (), {"__contains__": staticmethod(w.fn("list.__contains__"))})

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", lambda w: w.rng.choice([True, True, True, boolish(w)]) if type(v) is not tuple else False)), (M, "list", fake)):
            return M._CallList.__contains__(x, v)
    return [list(x), v], None, [], run


def op_listText(w):
    bad(w)
    x, f = ours(w), w.fn("pprint.pformat")

    def pformat(l):
        assert type(l) is list
        return f(lis(w, *l))

    def run():
        with Patch((M, "pprint", types.SimpleNamespace(pformat=pformat))):
            return x.__repr__()
    return [list(x)], None, [], run


def op_callsRepr(w):
    bad(w, 0, .05, .2)
    x = Ob(w, {"mock_calls": boolish})

    def run():
        with Patch((M, "safe_repr", w.fn("safe_repr"))):
            return M.NonCallableMock._calls_repr(x)
    return [x], None, [], run


def op_any(w):
    a, n = w.some(), w.rng.choice(["__eq__", "__ne__", "__repr__"])
    return [n, a], None, [], lambda: getattr(M.ANY, n)(*[a] * (n != "__repr__"))


def setup():
    U.OPS.clear()
    U.OPS.update({"k." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"k.sentGet": 3, "k.getSig": 4, "k.setSig": 3, "k.isAsyncObj": 2, "k.copyDetails": 2, "k.kallEq": 6, "k.kallNew": 3, "k.kallText": 3, "k.listHas": 2, "k.any": .3, "k.sentModule": .1, "k.sentInit": .1, "k.formatSig": 5, "k.setupFunc": .5, "k.setupAsync": .5, "k.setAsyncSig": 3, "k.propSet": 2})


setup()

if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(U.gen_case, U.run_python)
