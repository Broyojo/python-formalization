"""Differential test of the sentinels, of the helpers for kinds and signatures, of _setup_func, _setup_async_mock, _delegating_property and _format_call_signature, and of _Call, _CallList, _calls_repr and ANY of Lib/unittest/mock.py.

    python3 difftest/textlibs_unittest_mock.py --cases 20000 --seed 1

The worlds, objects and names are those of textlibs_unittest.py and textlibs_unittest_rest.py: the real function runs with isinstance, issubclass, type, partial, exec, the functions of inspect and the other functions of the module as calls of the outside.
"""

import array
import builtins
import re
import struct
import sys
import types
import unittest.mock as M

import common
import textlibs_unittest as U
import textlibs_unittest_rest as W
from textlibs_pdbout import LEFT, Left, Patch, given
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


class ExcType(type):
    """The type of the classes of exceptions that are objects of the test: a call of such a class is a call of the outside"""

    def __call__(self, /, *a, **k):
        def give(w):
            w.n += 1
            e = self.__new__(self, "c%d" % w.n)
            e.w, e.n = w, w.n
            return e
        return self.w.call("()", (self, *a), k, give)


# Types with names of their own: none is a name that the model could give to every object
KIND_NAMES = ["C", "float", "a.B", "é" * 60, "x" * 79 + "é", "y" * 99 + "éz", "n" * 230, "ü" * 100 + "k", "z" * 199 + "é"]


class Texts(str):
    """An instance of a subclass of str, which the model knows by its number"""

    def __new__(cls, w, t):
        w.n += 1
        x = str.__new__(cls, t)
        x.n, x.w = w.n, w
        w.kinds[x.n] = x, t
        return x

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: U.P.word(w.rng))


class Tuples(tuple):
    """The same for tuple"""

    def __new__(cls, w, l):
        w.n += 1
        x = tuple.__new__(cls, l)
        x.n, x.w = w.n, w
        w.kinds[x.n] = x, l
        return x


def kinded(cls, w, *a, **k):
    """An object whose class has a name of its own"""
    x = type(w.rng.choice(KIND_NAMES), (cls,), {"__module__": w.rng.choice(["m.n", "é", "builtins", "__main__", None])})(w, *a, **k)
    if hasattr(w, "kinds"):
        w.kinds.setdefault(x.n, (x, None))
    return x


def with_kinds(w):
    w.kinds = getattr(w, "kinds", {})
    w.more = lambda: {"kinds": [[n, "array.array" if type(x) is array.array else type(x).__name__, None if base is None else [val_open(tuple(base) if isinstance(x, tuple) else base)], full_name(type(x)), buffer_of(x), hash_of(x)] for n, (x, base) in w.kinds.items()], "back": getattr(w, "back", [])}


class Raws(bytes):
    """An instance of a subclass of bytes"""

    def __new__(cls, w, t):
        w.n += 1
        x = bytes.__new__(cls, t)
        x.n, x.w = w.n, w
        w.kinds[x.n] = x, None
        return x

    __str__ = lambda self: self.w.call("str", (self,), {}, lambda w: U.P.word(w.rng))
    __repr__ = lambda self: self.w.call("repr", (self,), {}, lambda w: U.P.word(w.rng))
    __format__ = lambda self, spec: self.w.call("format", (self,), {}, lambda w: U.P.word(w.rng))
    __iter__ = lambda self: iter(self.w.call("iter", (self,), {}, lambda w: list(bytes(self))))
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4))
    __bool__ = lambda self: self.w.call("bool", (self,), {}, lambda w: w.rng.random() < .5)


BUFFERS = {}


def buffer(w, b):
    """An object with the bytes b in it that is no bytes and no bytearray"""
    x = w.rng.choice([lambda: Raws(w, b), lambda: memoryview(b), lambda: memoryview(bytearray(b)), lambda: array.array("B", b)])()
    if type(x) is not Raws:
        w.n += 1
        w.kinds[w.n] = x, None
        BUFFERS[id(x)] = w.n, x
    return x


def full_name(t):
    """What %T writes: the module stands before the name, unless it is builtins or __main__ or no text"""
    m = t.__dict__.get("__module__")
    return t.__qualname__ if type(m) is not str or m in ("builtins", "__main__") else m + "." + t.__qualname__


def buffer_of(x):
    try:
        return [bytes(memoryview(x)).decode("latin-1")]
    except TypeError:
        return None


def hash_of(x):
    """What hash() raises; it is no call of the outside"""
    try:
        hash(x)
    except Exception as e:
        return [[k.__name__ for k in type(e).__mro__], str(e)]
    return None


class OwnTypeError(TypeError):
    pass


def bad_hash(cls, w, *a):
    """An object that cannot be hashed: its class has no hash(), or one that raises"""
    e = w.rng.choice([None, None, None, TypeError("odd é"), OwnTypeError("own"), ValueError("v"), *([] if cls is Texts else [KeyError("k"), AttributeError("a")])])

    def fails(self):
        raise e
    c = type(w.rng.choice(KIND_NAMES + ["set"]), (cls,), {"__hash__": e and fails, "__module__": w.rng.choice(["m.n", "builtins", "__main__"])})
    x = c(w, *a)
    w.kinds.setdefault(x.n, (x, None))
    return x


def val(x):
    if issubclass(type(x), (Texts, Tuples, Raws)):
        return {"o": x.n}
    if type(x) in (memoryview, array.array):
        return {"o": BUFFERS[id(x)][0]}
    if issubclass(type(x), Failed):       # an exception that is an object of the test: with its number
        return {"d": [{"i": x.n}, [k.__name__ for k in type(x).__mro__], str(x)]}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if x is M._deleted:
        return {"m": "_deleted"}
    if x is M._missing:
        return {"m": "_missing"}
    if type(x) is types.FunctionType and x.__qualname__ == "NonCallableMock.__setattr__.<locals>.<lambda>":
        return [{"m": x.__qualname__}, val(U.closure(x)["original"]), val(U.closure(x)["self"])]
    if x is M.DEFAULT:
        return {"m": "DEFAULT"}
    if type(x) is ExcType:
        return {"o": x.n}
    if type(x) is Kall and id(x) not in W.ME:
        return [{"m": "_Call"}, [val(v) for v in tuple.__iter__(x)]]
    if type(x) is Sent:
        return {"d": [{"i": BORN[id(x)][0]}, {"i": 0}, [{"m": "_SentinelObject"}, val(x.name)]]}
    if type(x) is types.FunctionType and x.__name__ == "checksig":
        return [{"m": x.__qualname__}, val(U.closure(x)["sig"])]
    if type(x) is types.FunctionType and x.__qualname__.startswith(("_setup_func.", "_setup_async_mock.")):
        c = U.closure(x)
        return [{"m": x.__qualname__}, *[val(c[n]) for n in ("funcopy", "mock") if n in c]]
    if type(x) is types.FunctionType and x.__qualname__.startswith("_patch_dict.decorate_"):
        c = U.closure(x)
        return [{"m": x.__qualname__}, val(c["self"]), val(c["f"])]
    if type(x) is types.FunctionType and x.__qualname__.startswith("_patch.decorate_"):
        c = dict(zip(x.__code__.co_freevars, x.__closure__))        # `patched` has no value yet
        return [{"m": x.__qualname__}, val(c["self"].cell_contents), val(c["func"].cell_contents)]
    if type(x) is types.FunctionType and x.__qualname__ in ("_patch_object.<locals>.<lambda>", "_patch_multiple.<locals>.<lambda>"):
        return [{"m": x.__qualname__}, val(U.closure(x)["target"])]
    if type(x) is types.FunctionType and x.__qualname__.startswith("_get_"):
        return [{"m": x.__qualname__}, val(U.closure(x)["func" if x.__qualname__[:11] == "_get_method" else "self"]), *([x.__name__] if x.__qualname__[:11] == "_get_method" else [])]
    if type(x) is float and repr(x) == "1.0" or type(x) is complex and repr(x) == "1j":
        return {"m": repr(x)}
    if type(x) is float:        # 1.0 is a name of the module's own table
        return {"d": [{"m": "float"}, {"i": struct.unpack("<Q", struct.pack("<d", x))[0]}]}
    if type(x) is types.FunctionType and x.__qualname__.startswith("_delegating_property."):
        return [{"m": x.__qualname__}, *[val(v) for v in x.__defaults__]]
    if x is M.asyncio.coroutines._is_coroutine:
        return {"m": "asyncio.coroutines._is_coroutine"}
    return old_val(x)


GENS, STATES = {}, {}


def state_ref(s):
    """The list _state as an object: it is made behind the first call of mock_open, that of _to_stream; one that is met later is another list"""
    if type(s) is not list:
        return val_open(s)
    if not any(x is s for x in STATES.setdefault("now", [])):
        STATES["now"].append(s)
    return {"d": [{"i": 1}, {"i": next(k for k, x in enumerate(STATES["now"]) if x is s)}]}


io_open = open


def opened(x):
    """The functions and the generator of mock_open, with the handle, _state as it is now, and read_data"""
    name = {"m": x.__qualname__}
    if type(x) is types.GeneratorType:
        c = x.gi_frame.f_locals
        c = {"handle": U.closure(c["_iter_side_effect"])["handle"], "_state": c["_state"]}
        if id(x) not in GENS or GENS[id(x)][1] is not x:
            GENS[id(x)] = U.LOG_LENGTH(), x
        return {"d": [{"i": GENS[id(x)][0]}, {"i": 0}, [name, val_open(c["handle"]), state_ref(c["_state"])]]}
    c = U.closure(x)
    if "_state" not in c:
        state = []
    elif type(c["_state"]) is list:
        state = [{"d": [*state_ref(c["_state"])["d"], [val_open(v) for v in c["_state"]]]}]
    else:
        state = [val_open(c["_state"])]
    return [name, val_open(c["handle"]), *state, *([val_open(c["read_data"])] if "read_data" in c else [])]


def val_open(x):
    if x is io_open:
        return {"m": "open"}
    return opened(x) if type(x) in (types.FunctionType, types.GeneratorType) and x.__qualname__.startswith("mock_open.<locals>.") else val(x)


U.val = U.P.val = W.val = val_open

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


for n in ("isinstance", "issubclass", "type", "property", "iter", "next", "callable", "setattr", "dict", "dir", "reversed"):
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
    """The __dict__ of a mock: a list or dict that the function puts in was made before it asked for this __dict__"""

    def __setitem__(self, k, v):
        if type(v) in (list, dict) and id(v) not in U.NEW and id(v) not in U.OLD and id(v) not in self.w.mine:
            U.NEW[id(v)] = len(self.w.log) - 1, 0, v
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
    """A name; of the conversions of % there are %%, %s, %( and a % at the end, no %a or %d (a limit of the entry)"""
    return "".join(w.rng.choice(["a", "f.g", "%%", "%%", "é", "%s", "%("][: 5 if w.rng.random() < .8 else 7]) for _ in range(w.rng.randrange(4))) + "%" * (w.rng.random() < .06)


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
        f, copy = lambda: None, M._copy_func_details
        f.__name__, f.__defaults__ = "f", w.rng.choice([None, None, (), (w.some(),), (w.some(), w.some()), (None, 5, w.some())])
        with Patch((M, "_get_signature_object", lambda *a: (f, sig)), (M, "_copy_func_details", lambda f, g: got.append(g) or copy(f, g)), (M, "_setup_func", lambda *a: None)):
            getattr(M, name)(*args(f))
        t = (w.some(), *t) if first and w.rng.random() < .7 else () if first else t        # the first argument is the mock
        return [*([f.__defaults__] if first else []), sig, t, k], None, [], lambda: got[0](*t, **k)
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


# The asserts of NonCallableMock, and _AnyComparer
class Failed(Asked, TypeError):
    """An exception that is an answer; its repr is a call"""

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: U.P.word(w.rng))


class Failed2(Failed, ValueError):
    __repr__ = Failed.__repr__


def failed(w):
    w.n += 1
    e = Failed(w.rng.choice(["", "", "m", "é %s"]))        # two of them often have one class and one text: they are known by n
    e.w, e.n = w, w.n
    return e


def turned(x):
    """It is at the right side of == and !="""
    if isinstance(x, Asked):
        object.__setattr__(x, "right", True)
        object.__setattr__(x, "right_ne", True)
    return x


def as_exc(w):
    """isinstance with the right answer, but for a few"""
    f = lambda x, t: w.call("isinstance", (x, t), {}, lambda w: isinstance(x, t) if w.rng.random() < .95 else boolish(w))
    return M, "isinstance", f


class Box(Ob):
    """What _CallList and _AnyComparer give"""

    def __contains__(self, x):
        return self.w.call("in", (lis(self.w, *x) if type(x) is list else x, self), {}, boolish)

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, self.gives["iter"], [TypeError]))


def listing(w, name, items=lambda w: ()):
    """_CallList(...) and _AnyComparer(...): a generator or a list is read here, and any other argument is shown as it is"""
    f = w.fn(name, lambda w: Box(w, {"iter": items}))
    return M, name, lambda l: f(lis(w, *l) if type(l) in (list, types.GeneratorType) else l)


def causing(run):
    """error.__cause__ is what `raise ... from` has set"""
    h = types.SimpleNamespace()

    def go():
        try:
            return run()
        except AssertionError as e:
            if not getattr(e, "known", False) and e.__suppress_context__:
                setattr(h, "__cause__", e.__cause__)
            raise
    return go, [], [("error.", h, "__cause__")]


mock_name = lambda w: w.rng.choice([None, None, "", "a", "a.b", "%s", 5, Ob(w), U.nt(w)])
word_of = lambda w: method(w, lambda w: w.rng.choice([U.P.word(w.rng), "f(1)", "f(1)"]))
text_of = lambda w: method(w, lambda w: w.rng.choice([U.P.word(w.rng), "f(1)", Ob(w), U.nt(w), None, 5]))


def the_mock(w, **more):
    return Ob(w, {"_mock_name": mock_name, "_calls_repr": text_of, "_format_mock_call_signature": text_of, "_format_mock_failure_message": word_of, **more})


def names_and(w):
    return w.rng.choice([w.some(), ()]), w.rng.choice([w.some(), {}, {"a": 1}])


def op_mockSig(w):
    bad(w)
    o, (a, k) = the_mock(w), names_and(w)

    def run():
        with Patch((M, "_format_call_signature", w.fn("_format_call_signature"))):
            return M.NonCallableMock._format_mock_call_signature(o, a, k)
    return [o, a, k], None, [], run


def op_failText(w):
    bad(w)
    o, (a, k) = the_mock(w, call_args=lambda w: w.rng.choice([((), {}), (w.some(), {"a": 1}), (), (1,), lis(w, 1, 2), "ab", Run(w), {"a": 1}])), names_and(w)
    left, f = given(w, "action", some=lambda w, n: w.rng.choice(["await", "call", "%s", None, 5, Ob(w)]))
    return Left([o, a, k], *left), None, [], lambda: f(M.NonCallableMock._format_mock_failure_message, o, a, k)


def op_sigNamed(w):
    bad(w, 0, 0, .05)
    child = lambda w: w.rng.choice([None, *[Ob(w, {"_mock_children": children})] * 6])
    children = lambda w: w.rng.choice([w.rng.choice(W.FEW), *[Ob(w, {"get": lambda w: method(w, child, 30)})] * 20])
    o = Ob(w, {"_mock_children": children})
    n = w.rng.choice(["", None, 0, 5, True, *["".join(w.rng.choice(["a", "b", ".", ".", "()", "()", "(", ")"]) for _ in range(w.rng.randrange(7)))] * 9,
                      Ob(w, {"replace": lambda w: method(w, lambda w: w.rng.choice([5, *[Ob(w, {"split": lambda w: method(w, lambda w: w.rng.choice([("a",), ("a", "b"), (), None, Run(w)]))})] * 5]))})])

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", lambda w: w.rng.choice([False, False, False, False, boolish(w)]))), (M, "_extract_mock", w.fn("_extract_mock", child))):
            return M.NonCallableMock._get_call_signature_from_name(o, n)
    return [o, n], None, [], run


def op_matcher(w):
    r = w.rng
    bad(w, 0, 0, .1, .2)
    old = [*U.P.EXC, *[TypeError] * 8]
    sig = lambda w: r.choice([None, None, 5, *[Ob(w, {"bind": lambda w: method(w, lambda w: r.choice([5, *[Ob(w)] * 9]), 30)})] * 9])
    o = Ob(w, {"_spec_signature": sig, "_get_call_signature_from_name": lambda w: method(w, sig, 30)})
    args = lambda: r.choice([(), (1,), (w.some(), w.some()), lis(w, 1), "ab", Run(w)])
    names = lambda: r.choice([{}, {"a": w.some()}, {"é": 1, "self": 2}])
    k = r.choice([*[(args(), names())] * 5, *[(r.choice(["", "a", w.some()]), args(), names())] * 5, (), (1,), (1, 2, 3, {}), lis(w, args(), names()), None, 5, True])

    def run():
        saved, U.P.EXC[:] = U.P.EXC[:], old
        try:
            with Patch((M, "isinstance", w.fn("isinstance", lambda w: type(k) is tuple if r.random() < .9 else boolish(w))), (M, "call", w.fn("call"))):
                return M.NonCallableMock._call_matcher(o, k)
        finally:
            U.P.EXC[:] = saved
    return [o, k], None, [], run


counts = lambda w: w.rng.choice([0, 0, 1, 1, 2, -1, True, False, None, "", 10 ** 4300, Nb(w), Nb(w)])


def counted(name):
    def op(w):
        bad(w)
        o = the_mock(w, call_count=counts)
        return [o], None, [], lambda: getattr(M.NonCallableMock, name)(o)
    return op


op_notCalled, op_calledOne, op_calledOnce = counted("assert_not_called"), counted("assert_called"), counted("assert_called_once")


def op_onceWith(w):
    bad(w)
    o, (a, k) = the_mock(w, call_count=counts, assert_called_with=method), args_of(w)
    return [o, a, k], None, [], lambda: M.NonCallableMock.assert_called_once_with(o, *a, **k)


def compared(w, at_right):
    """What the matcher gives"""
    x = w.rng.choice([Nb(w), Nb(w), Nb(w), failed(w), None, 5, "x"])
    return turned(x) if at_right else x


def called_with(w, f, last):
    bad(w, 0, 0, .05)
    got = []

    def answer(w):
        got.append(got[0] if got and w.rng.random() < .2 else compared(w, not got))
        return got[-1]
    o, (a, k) = the_mock(w, **{last: lambda w: w.rng.choice([None, *[((), {}), Ob(w)] * 4])}, _call_matcher=lambda w: Ob(w, ret=answer)), args_of(w)

    def run():
        with Patch(as_exc(w), (M, "_Call", w.fn("_Call"))):
            return f(o, *a, **k)
    go, *also = causing(run)
    return [o, a, k], None, [], go, *also


def op_calledWith(w):
    return called_with(w, M.NonCallableMock.assert_called_with, "call_args")


def some_calls(w):
    return w.rng.choice([*[tuple(w.some() for _ in range(w.rng.randrange(4)))] * 8, lis(w, 1, 2), Run(w), Run(w), None, 5, "ab", {}])


def any_called(w, f, last):
    bad(w, 0, 0, .05)
    o, (a, k) = the_mock(w, **{last: some_calls}, _call_matcher=lambda w: Ob(w, ret=lambda w: compared(w, False))), args_of(w)

    def run():
        with Patch(as_exc(w), (M, "_Call", w.fn("_Call")), listing(w, "_AnyComparer")):
            return f(o, *a, **k)
    go, *also = causing(run)
    return [o, a, k], None, [], go, *also


def op_anyCalled(w):
    return any_called(w, M.NonCallableMock.assert_any_call, "call_args_list")


def has_calls(w, method, last, again=some_calls):
    """again: what a second read of the calls gives"""
    first = []

    def made(w):
        first.append(1)
        return some_calls(w) if len(first) == 1 else again(w)
    bad(w, 0, 0, .05)
    r, got = w.rng, []

    shares = r.random() < .6        # an object of both sides: only objects are expected then, so that it is known at which side it was asked

    def answer(w):
        got.append(turned(r.choice([Nb(w), Nb(w), Nb(w), failed(w)])) if shares else compared(w, True))
        return got[-1]

    def left(w):
        """The members of all_calls: things that were expected, and other ones"""
        return tuple(r.choice([*got * shares, compared(w, False)]) for _ in range(r.randrange(5)))
    o, calls = the_mock(w, **{last: made}, _call_matcher=lambda w: Ob(w, ret=answer)), some_calls(w)
    given_, f = given(w, "any_order", some=lambda w, n: r.choice([True, True, True, boolish(w)]))

    def run():
        with Patch(as_exc(w), listing(w, "_CallList", left), (M, "safe_repr", w.fn("safe_repr", lambda w: r.choice([U.P.word(r), w.some()])))):
            return f(method, o, calls)
    go, *also = causing(run)
    return Left([o, calls], *given_), None, [], go, *also


def op_hasCalls(w):
    return has_calls(w, M.NonCallableMock.assert_has_calls, "mock_calls")


class Row(Sized):
    """It has a length and can be iterated; the two need not agree"""


class RowRight(Row):
    """The same, for a member of self"""


def members_of(right):
    def f(self):
        x = lambda w: w.rng.choice([Nb(w), 1, "a", None])
        return iter(self.w.call("iter", (self,), {}, lambda w: tuple(turned(x(w)) if right else x(w) for _ in range(w.rng.choice([2, 2, 2, 0, 1, 3]))), [TypeError]))
    return f


Row.__iter__, RowRight.__iter__ = members_of(False), members_of(True)


def op_anyHas(w):
    bad(w, 0, 0, .05)
    r, n = w.rng, w.rng.randrange(4)
    side = lambda right: r.choice([*[(lambda x: turned(x) if right else x)(r.choice([Nb(w), 1, 1, "a", None, (), {}]))] * 9])
    row = lambda right: r.choice([failed(w), *[tuple(side(right) for _ in range(n if r.random() < .95 else r.randrange(4)))] * 20, lis(w, *[side(right) for _ in range(n)]), "ab"[:n], None, 5, (RowRight if right else Row)(w), (RowRight if right else Row)(w)])
    l, i = [row(True) for _ in range(r.randrange(5))], row(False)
    return [l, i], None, [], lambda: M._AnyComparer(l).__contains__(i)


# Calling a mock
def exc_class(w):
    w.n += 1
    return ExcType("Failed", (Failed,), {"n": w.n, "w": w})


def really(w, name, test):
    """The right answer; for an object without a rule it is one that is false, and for the other things now and then the other one"""
    odd = lambda x: w.rng.choice([False, None, 0, "", ()]) if isinstance(x, (Ob, M._SentinelObject)) else boolish(w)
    return M, name, lambda x: w.call(name, (x,), {}, lambda w: test(x) if isinstance(x, BaseException) or w.rng.random() < .9 else odd(x))


an_exc = lambda x: isinstance(x, BaseException) or type(x) is ExcType
callables = lambda w: (M, "_callable", w.fn("_callable", boolish))


class Adder(Nb):
    def __add__(self, other):
        return self.w.call("+", (self, other), {}, added, [TypeError])

    def __radd__(self, other):
        return self.w.call("+", (other, self), {}, added, [TypeError])


added = lambda w: w.rng.choice(["a.", "é", Adder(w), Adder(w)])


def op_passBody(w):
    o, (a, k) = w.some(), args_of(w)
    f = w.rng.choice([M.Base.__init__, M.CallableMixin._mock_check_sig])
    return [o, a, k], None, [], lambda: f(o, *a, **k)


def op_miInit(w):
    bad(w)
    x, a = self_(w, M._MockIter, {}), w.some()
    w.watch = [(x, "obj")]

    def run():
        with Patch((M, "iter", w.fn("iter"))):
            return x.__init__(a)
    return [a], x, ["obj"], run


def op_miNext(w):
    bad(w)
    x = self_(w, M._MockIter, {"obj": lambda w: w.some()}, missing=.1)

    def run():
        with Patch((M, "next", w.fn("next"))):
            return x.__next__()
    return ["_MockIter"], x, ["obj"], run


def calling(name, **gives):
    def op(w):
        bad(w)
        o, (a, k) = w.rng.choice([w.some(), *[Ob(w, gives)] * 9]), args_of(w)
        return [o, a, k], None, [], lambda: getattr(M.CallableMixin, name)(o, *a, **k)
    return op


op_callMock = calling("__call__", _mock_check_sig=method, _increment_mock_call=method, _mock_call=method)
op_mockCall = calling("_mock_call", _execute_mock_call=method)
or_default = lambda w: w.rng.choice([M.DEFAULT, M.DEFAULT, None, w.some()])


def op_execCall(w):
    bad(w, 0, 0, .05)
    r = w.rng
    result = lambda w: r.choice([M.DEFAULT, M.DEFAULT, failed(w), exc_class(w), w.some()])
    effect = lambda w: r.choice([None, None, None, failed(w), exc_class(w), w.some(), *[Ob(w, ret=result)] * 5])
    delegate = lambda w: r.choice([None, None, w.some(), *[Ob(w, {"return_value": or_default})] * 3])
    o, (a, k) = Ob(w, {"side_effect": effect, "_mock_return_value": or_default, "return_value": lambda w: w.some(), "_mock_delegate": delegate, "_mock_wraps": lambda w: r.choice([None, w.some(), Ob(w)])}), args_of(w)

    def run():
        with Patch(really(w, "_is_exception", an_exc), callables(w), (M, "next", w.fn("next", result, [StopIteration]))):
            return M.CallableMixin._execute_mock_call(o, *a, **k)
    return [o, a, k], None, [], run


class Lock:
    """`with` asks its class"""

    def __init__(self, w):
        self.w = w

    def __enter__(self):
        self.w.call("NonCallableMock._lock.__enter__")

    def __exit__(self, *a):
        self.w.call("NonCallableMock._lock.__exit__")


def op_incCall(w):
    bad(w, 0, 0, 0, .03)
    r = w.rng
    the_list = lambda w: r.choice([w.rng.choice(W.FEW), *[Sized(w, {"append": method})] * 30])
    new_name = lambda w: r.choice(["", "()", "()", "a", "b", "é", None, Adder(w)])
    parent = lambda p: lambda w: None if r.random() < p else r.choice([5, *[Ob(w, gives(p + .1))] * 25])
    gives = lambda p: {"call_args_list": the_list, "mock_calls": the_list, "method_calls": the_list, "_mock_name": lambda w: r.choice(["a", "b", "", "é", "a.b", "c", None, 5, Adder(w)]), "_mock_new_name": new_name,
                       "_mock_parent": lambda w: r.choice([None, 0, Ob(w), Ob(w)]), "_mock_new_parent": parent(p)}
    o, (a, k) = Ob(w, gives(.2)), args_of(w)

    def run():
        with Patch((M.NonCallableMock, "_lock", Lock(w)), (M, "_Call", w.fn("_Call"))):
            return M.CallableMixin._increment_mock_call(o, *a, **k)
    return [o, a, k], None, [], run


def op_mixInit(w):
    bad(w, 0, 0, .1)
    o = w.rng.choice([w.rng.choice(W.FEW), *[Dicted(w, {"__dict__": Table})] * 9])
    k = {n: w.some() for n in ("a", "é", "unsafe") if w.rng.random() < .2}
    left, f = given(w, "spec", "side_effect", "return_value", "wraps", "name", "spec_set", "parent", "_spec_state", "_new_name", "_new_parent")

    def run():
        with Patch((M, "_safe_super", w.fn("_safe_super", lambda w: Ob(w, {"__init__": method})))):
            return f(lambda *a, **l: M.CallableMixin.__init__(*a, **l, **k), o)
    return Left([o, k], *left), None, [], run


def op_tryIter(w):
    bad(w)
    a = w.rng.choice([None, w.some(), Ob(w), Ob(w), failed(w), exc_class(w)])

    def run():
        with Patch((M, "_is_exception", w.fn("_is_exception", boolish)), callables(w), (M, "iter", w.fn("iter", None, [TypeError]))):
            return M._try_iter(a)
    return [a], None, [], run


def op_setParent(w):
    bad(w, 0, 0, .05)
    r = w.rng
    falsy = lambda w: r.choice([None, None, None, None, "", "", 0, "a", Ob(w)])
    nobody = lambda w: r.choice([None, None, None, None, None, None, None, 0, Ob(w)])
    parent = lambda p: lambda w: None if r.random() < p else r.choice([m, 5, *[Ob(w, {"_mock_new_parent": parent(p + .1)})] * 5])
    m = Ob(w, {"_mock_name": falsy, "_mock_new_name": falsy, "_mock_parent": nobody, "_mock_new_parent": nobody})
    a = [parent(.1)(w), w.some(), r.choice(["a", "", None, w.some()]), r.choice(["()", "a", "", None, w.some()])]

    def run():
        with Patch((M, "_extract_mock", w.fn("_extract_mock", lambda w: r.choice([w.some(), *[m] * 9]))), (M, "_is_instance_mock", w.fn("_is_instance_mock", lambda w: r.random() < .9 or boolish(w)))):
            return M._check_and_set_parent(*a)
    return a, None, [], run


def private(name, *args, **gives):
    """A getter or setter of NonCallableMock"""
    f = getattr(M.NonCallableMock, "_NonCallableMock" + name, None) or vars(M.NonCallableMock)[name].fget

    def op(w):
        bad(w)
        a = [w.rng.choice([w.some(), *[Ob(w, gives)] * 12]), *[g(w) for g in args]]
        wrapped = w.fn("_MockIter")
        wrapped.__name__ = wrapped.__qualname__ = "_MockIter"

        def run():
            with Patch((M, "_check_and_set_parent", w.fn("_check_and_set_parent")), (M, "callable", w.fn("callable", boolish)), (M, "isinstance", w.fn("isinstance", boolish)), (M, "_is_exception", w.fn("_is_exception", boolish)),
                       (M, "_MockIter", wrapped), (M, "_try_iter", w.fn("_try_iter")), (M, "type", w.fn("type", lambda w: w.rng.choice(KINDS)))):
                return f(*a)
        return a, None, [], run
    return op


maybe = lambda **gives: lambda w: w.rng.choice([None, None, w.some(), *[Ob(w, gives)] * 3])
a_value = lambda w: w.some()
op_getReturn = private("__get_return_value", _mock_return_value=or_default, _mock_delegate=maybe(return_value=or_default), _mock_wraps=maybe(), _get_child_mock=method)
op_setReturn = private("__set_return_value", a_value, _mock_delegate=maybe())
op_getEffect = private("__get_side_effect", _mock_delegate=maybe(side_effect=a_value), _mock_side_effect=a_value)
op_setEffect = private("__set_side_effect", a_value, _mock_delegate=maybe())
op_mockClass = private("__class__", _spec_class=maybe())


def op_attachMock(w):
    bad(w)
    a = [w.some(), w.some(), w.rng.choice(["a", "", "é", w.some()])]

    def run():
        with Patch((M, "_extract_mock", w.fn("_extract_mock", mostly)), (M, "setattr", w.fn("setattr"))):
            return M.NonCallableMock.attach_mock(*a)
    return a, None, [], run


def op_addSpec(w):
    bad(w)
    a = [w.rng.choice([w.some(), *[Ob(w, {"_mock_add_spec": method})] * 9]), w.some()]
    left, f = given(w, "spec_set")
    return Left(a, *left), None, [], lambda: f(M.NonCallableMock.mock_add_spec, *a)


def op_typos(w):
    k = {n: w.some() for n in w.rng.sample(["autospect", "auto_spec", "set_spec", "autospec", "spec_set", "", "Autospect"], w.rng.randrange(6))}
    return [k], None, [], lambda: M._check_spec_arg_typos(k)


# AsyncMockMixin
class Coming(Ob):
    """It can be awaited"""

    def __await__(self):
        old, U.P.EXC = U.P.EXC, [e for e in U.P.EXC if not issubclass(e, StopIteration)]      # a StopIteration would be the end of the wait, with its value
        try:
            return self.w.call("await", (self,), {}, self.gives.get("await"))
        finally:
            U.P.EXC = old
        yield


def whole(co):
    try:
        co.send(None)
    except StopIteration as e:
        return e.value
    raise AssertionError("suspended")


class Under(M.Base):
    """The next class behind AsyncMockMixin"""

    def __init__(self, /, *a, **k):
        self.w.call("super().__init__", a, k)

    def reset_mock(self, /, *a, **k):
        return self.w.call("super().reset_mock", a, k)


class Held(M.AsyncMockMixin, Under, Dicted):
    pass


def held(w):
    x = object.__new__(Held)
    Ob.__init__(x, w, {"__dict__": Table, "reset_mock": method})
    return x


CodeAttrs, CodeType = type("_CODE_ATTRS", (), {}), type("CodeType", (), {})


def op_amInit(w):
    bad(w, 0, 0, 0, .03)
    o, (a, k), sig = held(w), args_of(w), w.rng.choice([None, w.some(), Ob(w), Ob(w)])
    code = lambda w: w.rng.choice([*W.FEW, *[Dicted(w, {"__dict__": Table})] * 40])

    def run():
        with Patch((M, "_CallList", w.fn("_CallList")), (M, "_CODE_SIG", sig), (M, "_CODE_ATTRS", CodeAttrs), (M, "CodeType", CodeType), (M, "NonCallableMock", w.fn("NonCallableMock", code))):
            return M.AsyncMockMixin.__init__(o, *a, **k)
    return [o, a, k, sig], None, [], run


def op_resetAwaits(w):
    bad(w)
    o, (a, k) = held(w), args_of(w)

    def run():
        with Patch((M, "_CallList", w.fn("_CallList"))):
            return M.AsyncMockMixin.reset_mock(o, *a, **k)
    return [o, a, k], None, [], run


def op_execCoro(w):
    bad(w, 0, 0, .05)
    r, waits = w.rng, []
    result = lambda w: r.choice([M.DEFAULT, M.DEFAULT, failed(w), exc_class(w), w.some()])
    come = lambda w: Coming(w, {"await": result})
    given_back = lambda w: r.choice([*W.FEW, *[come(w)] * 20]) if waits[-1] else result(w)

    def coroutine(f):
        def give(w):
            x = False if type(f) is ExcType else boolish(w)         # a class is no coroutine function
            waits.append(isinstance(x, Ob) or bool(x))
            return x
        return w.call("iscoroutinefunction", (f,), {}, give)
    effect = lambda w: r.choice([None, None, None, failed(w), exc_class(w), r.choice(W.FEW), *[Ob(w, ret=given_back)] * 5])
    o, (a, k) = Ob(w, {"side_effect": effect, "_mock_return_value": or_default, "return_value": lambda w: w.some(), "_mock_wraps": lambda w: r.choice([*W.FEW, *[None] * 3, *[Ob(w, ret=given_back)] * 9]),
                       "await_count": lambda w: r.choice([0, 1, True, 10 ** 4300, None, "", "x", *[Adder(w)] * 3, *[2] * 12]), "await_args_list": lambda w: r.choice([*W.FEW, *[Ob(w, {"append": method})] * 60])}), args_of(w)

    def run():
        with Patch(really(w, "_is_exception", an_exc), callables(w), (M, "next", w.fn("next", result, [StopIteration, U.Stop2])), (M, "_Call", w.fn("_Call")), (M, "iscoroutinefunction", coroutine)):
            return whole(M.AsyncMockMixin._execute_mock_call(o, *a, **k))
    return [o, a, k], None, [], run


def awaits(name, *args):
    def op(w):
        bad(w)
        o, (a, k) = the_mock(w, await_count=counts, assert_awaited_with=method), args_of(w) if args else ((), {})
        return [o, *[a, k][:len(args)]], None, [], lambda: getattr(M.AsyncMockMixin, name)(o, *a, **k)
    return op


op_awaitedOne, op_awaitedOnce, op_notAwaited, op_awaitedOnceWith = awaits("assert_awaited"), awaits("assert_awaited_once"), awaits("assert_not_awaited"), awaits("assert_awaited_once_with", "args", "kwargs")


def op_awaitedWith(w):
    return called_with(w, M.AsyncMockMixin.assert_awaited_with, "await_args")


def op_anyAwaited(w):
    return any_called(w, M.AsyncMockMixin.assert_any_await, "await_args_list")


def op_hasAwaits(w):
    return has_calls(w, M.AsyncMockMixin.assert_has_awaits, "await_args_list", lambda w: w.some())


# _patch_dict
class Mapping(Ob):
    """A dict that is an object"""

    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, lambda w: tuple(w.rng.choice([w.some(), "a", "b", 1, True]) for _ in range(w.rng.randrange(4))), [TypeError]))

    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, None, [KeyError])

    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v), {}, None, [TypeError])

    def __delitem__(self, k):
        self.w.call("del []", (self, k), {}, None, [KeyError])


def lacks(w):
    """An AttributeError comes often: then the keys are asked one after the other"""
    old = U.P.EXC[:]
    w.after = [*w.after, lambda: U.P.EXC.__setitem__(slice(None), old)]
    U.P.EXC[:] = [*old, *[AttributeError] * 25, U.AE2]


a_dict = lambda w: w.rng.choice([*W.FEW, *[Mapping(w, {n: method for n in ("copy", "clear", "update")})] * 40])
values = lambda w: w.rng.choice([a_dict(w), a_dict(w), {}, {"a": w.some(), "b": 1}])


def patcher(w, **more):
    return Ob(w, {"in_dict": a_dict, "values": values, "clear": boolish, "_original": lambda w: w.rng.choice([None, values(w), values(w)]), "_patch_dict": method, "_unpatch_dict": method, "__enter__": method, "__exit__": method, **more})


def patching(name, args=lambda w: [], *outside, gives={}, extra=lambda w: [], odds=(0, .05, .15)):
    """outside: names of the module that are calls"""
    f = getattr(M._patch_dict, name)

    def op(w):
        bad(w, *odds)
        o, a, e = patcher(w), args(w), extra(w)
        what = [(M, n, w.fn(n, gives.get(n))) for n in outside]

        def run():
            with Patch(*what, *([(M, "_patch", types.SimpleNamespace(_active_patches=e[0]))] if e else [])):
                return f(o, *a)
        return [o, *a, *e], None, [], run
    return op


def op_pdInit(w):
    bad(w)
    o, d = Ob(w, {"values": lambda w: w.rng.choice([*W.FEW, *[Ob(w, {"update": method})] * 20])}), w.some()
    k = {n: w.some() for n in ("a", "é", "self_") if w.rng.random() < .3}
    left, f = given(w, "values", "clear")

    def run():
        with Patch((M, "dict", w.fn("dict"))):
            return f(lambda *a, **l: M._patch_dict.__init__(*a, **l, **k), o, d)
    return Left([o, d, k], *left), None, [], run


def op_pdCall(w):
    bad(w)
    o, f = Ob(w, {n: method for n in ("decorate_class", "decorate_async_callable", "decorate_callable")}), w.some()

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish)), (M, "inspect", types.SimpleNamespace(iscoroutinefunction=w.fn("inspect.iscoroutinefunction", boolish)))):
            return M._patch_dict.__call__(o, f)
    return [o, f], None, [], run


a_function = lambda w: [w.some()]
op_pdDecorate, op_pdDecorateA = patching("decorate_callable", a_function, "wraps", gives={"wraps": method}), patching("decorate_async_callable", a_function, "wraps", gives={"wraps": method})


def inner(name, end=lambda x: x):
    def op(w):
        bad(w)
        o, (a, k) = patcher(w), args_of(w)
        f = w.rng.choice([*W.FEW, *[Ob(w, ret=lambda w: w.rng.choice([*W.FEW, *[Coming(w)] * 20]))] * 20])
        with Patch((M, "wraps", lambda f: lambda g: g)):
            g = getattr(M._patch_dict, name)(o, f)
        return [o, f, a, k], None, [], lambda: end(g(*a, **k))
    return op


op_pdInner, op_pdInnerA = inner("decorate_callable"), inner("decorate_async_callable", whole)


def odd_object(w):
    """No text: bytes, a new kind of object, a list, a class, DEFAULT"""
    r = w.rng
    return r.choice([None, 5, True, b"test", b"", bytearray(b"a"), kinded(Ob, w), kinded(Ob, w), kinded(Ob, w), (bytes, "te"), lis(w, "test"), {}, {"a": 1}, int, M.DEFAULT])


def a_prefix(w):
    r = w.rng
    text = lambda: r.choice(["test", "test", "a", "", "é", Texts(w, r.choice(["test", "a", "zz"]))])
    several = lambda: tuple(text() if r.random() < .75 else r.choice([odd_object(w), ("test",)]) for _ in range(r.randrange(4)))
    return r.choice([*["test"] * 12, "", "a", ("a", "test"), (), Texts(w, "test"), Texts(w, "a"), several(), several(), several(), Tuples(w, several()), odd_object(w), odd_object(w)])


def op_pdClass(w):
    with_kinds(w)
    bad(w, 0, 0, .03)
    r = w.rng
    names = lambda w: tuple(r.choice(["test", "test_a", "tes", "a", "", "Test", "é", "testé", "a_test"]) for _ in range(r.randrange(5)))
    o, p = patcher(w), Ob(w, {"TEST_PREFIX": a_prefix})
    klass = r.choice([5, *[Ob(w, {n: lambda w: w.some() for n in ("test", "test_a")})] * 20])

    def run():
        with Patch((M, "dir", w.fn("dir", names)), (M, "patch", p), (M, "_patch_dict", w.fn("_patch_dict", method)), (M, "setattr", w.fn("setattr"))):
            return decorate_class(o, klass)
    return [o, klass, p], None, [], run


decorate_class = M._patch_dict.decorate_class
op_pdEnter = patching("__enter__")
op_pdExit = patching("__exit__", lambda w: [w.some() for _ in range(w.rng.randrange(4))])
exit_args = op_pdExit


def op_pdExit(w):
    l, *more = exit_args(w)
    return [l[0], l[1:]], *more


the_active = lambda w: [w.rng.choice([5, *[Ob(w, {"append": method, "remove": method})] * 20])]
op_pdStart, op_pdStop = patching("start", extra=the_active), patching("stop", extra=the_active)


def op_pdPatch(w):
    lacks(w)
    bad(w, 0, 0, .05, .2)
    o = patcher(w)

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish)), (M, "pkgutil", types.SimpleNamespace(resolve_name=w.fn("pkgutil.resolve_name"))), (M, "_clear_dict", w.fn("_clear_dict"))):
            return M._patch_dict._patch_dict(o)
    return [o], None, [], run


def op_pdUnpatch(w):
    lacks(w)
    bad(w, 0, 0, .05, .2)
    o = patcher(w)

    def run():
        with Patch((M, "_clear_dict", w.fn("_clear_dict"))):
            return M._patch_dict._unpatch_dict(o)
    return [o], None, [], run


def op_clearDict(w):
    lacks(w)
    bad(w, 0, .1, .4)
    d = a_dict(w)
    return [d], None, [], lambda: M._clear_dict(d)


class Backwards(Ob):
    def __iter__(self):
        return self

    def __next__(self):
        return self.w.call("next", (self,), {}, lambda w: w.rng.choice([*W.FEW, *[Ob(w, {"stop": method})] * 30]), [StopIteration] * 9)


def op_stopAll(w):
    bad(w, .05, .2)
    a = w.some()

    def run():
        with Patch((M, "_patch", types.SimpleNamespace(_active_patches=a)), (M, "reversed", w.fn("reversed", Backwards))):
            return M._patch_stopall()
    return [a], None, [], run


# The magic methods
def op_getMethod(w):
    n = w.rng.choice(["a", "", "é", "__len__", *W.FEW, (1, "a"), [], {}, Ob(w)])
    f = w.some()
    return [n, f], None, [], lambda: M._get_method(n, f)


def op_theMethod(w):
    bad(w)
    f, o, (a, k) = Ob(w), w.some(), args_of(w)
    g = M._get_method("a", f)
    return [f, o, a, k], None, [], lambda: g(o, *a, **k)


SIDES = {"_get_eq": "__eq__", "_get_ne": "__ne__", "_get_iter": "__iter__", "_get_async_iter": "__aiter__"}


def op_getSide(w):
    n, o = w.rng.choice([*SIDES]), w.some()
    return [n, o], None, [], lambda: getattr(M, n)(o)


class Magical(Ob):
    """A mock whose own magic methods are asked as attributes"""

    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, self.gives[n]) if n in ("__eq__", "__ne__", "__iter__", "__aiter__", "__dict__") and n in object.__getattribute__(self, "gives") else super().__getattribute__(n)


def side(name, args=lambda w, o: []):
    def op(w):
        bad(w)
        o = Magical(w, {SIDES[name]: lambda w: Ob(w, {"_mock_return_value": lambda w: w.rng.choice([M.DEFAULT, M.DEFAULT, w.some(), None, (), lis(w, 1)])})})
        a = args(w, o)
        g = getattr(M, name)(o)

        def run():
            asked_iter = w.fn("iter")
            with Patch((M, "iter", lambda x: asked_iter(lis(w, *x) if type(x) is list else x)), (M, "_AsyncIterator", w.fn("_AsyncIterator"))):
                return g(*a)
        return [o, *a], None, [], run
    return op


an_other = lambda w, o: [w.rng.choice([o, w.some(), Ob(w)])]
op_eqInner, op_neInner, op_iterInner, op_aiterInner = side("_get_eq", an_other), side("_get_ne", an_other), side("_get_iter"), side("_get_async_iter")
MAGIC = [*M._return_values, *M._calculate_return_value, *M._side_effect_methods]


def op_setMagics(w):
    bad(w, 0, 0, .1)
    r = w.rng
    n = r.choice([*MAGIC, *MAGIC, "__add__", "__len", "len", "__str__ ", "", "é", *W.FEW, (1, "__len__"), lis(w, "__len__"), {}, {"__len__": 1}])
    m, f = Ob(w, {"_extract_mock_name": method}), Ob(w)
    asked_object = types.SimpleNamespace(**{k: w.fn("object." + k) for k in ("__hash__", "__str__", "__sizeof__")})

    def run():
        with Patch((M, "object", asked_object), (M, "type", w.fn("type", lambda w: Ob(w, {"__name__": lambda w: w.some()}))), (M, "id", w.fn("id", lambda w: r.choice([5, 10**20, w.some()])))):
            return M._set_return_value(m, f, n)
    return [m, f, n], None, [], run


def op_mxInit(w):
    bad(w)
    o, (a, k) = Ob(w, {"_mock_set_magics": method}), args_of(w)

    def run():
        with Patch((M, "_safe_super", w.fn("_safe_super", lambda w: Ob(w, {"__init__": method})))):
            return magic_init(o, *a, **k)
    return [o, a, k], None, [], run


magic_init, magic_reset = M.MagicMixin.__init__, M.MagicMock.reset_mock


def op_mxSpec(w):
    bad(w)
    f = w.rng.choice([M.NonCallableMagicMock, M.MagicMock]).mock_add_spec
    o, a = Ob(w, {"_mock_add_spec": method, "_mock_set_magics": method}), w.some()
    left, g = given(w, "spec_set")
    return Left([o, a], *left), None, [], lambda: g(f, o, a)


def op_mxReset(w):
    bad(w)
    o, (a, k) = Ob(w, {"_mock_name": lambda w: w.rng.choice(["__str__", "a", "", None, Ob(w), Ob(w)])}), args_of(w)
    named = {"return_value": w.rng.choice([True, True, True, False, w.some(), Ob(w)])} if w.rng.random() < .8 else {}
    reset = w.fn("super().reset_mock")

    def run():
        with Patch((M, "_is_magic", w.fn("_is_magic", boolish)), (M, "super", lambda *a: types.SimpleNamespace(reset_mock=reset))):
            return magic_reset(o, *a, **named, **k)
    return Left([o, a, k], *(named.values() or [LEFT])), None, [], run


def op_pxInit(w):
    bad(w)
    o, a, b = Ob(w), w.some(), w.some()
    return [o, a, b], None, [], lambda: M.MagicProxy.__init__(o, a, b)


def op_pxMake(w):
    bad(w)
    o = Ob(w, {"parent": lambda w: w.rng.choice([5, *[Ob(w, {"_get_child_mock": method})] * 20])})

    def run():
        with Patch((M, "setattr", w.fn("setattr")), (M, "_set_return_value", w.fn("_set_return_value"))):
            return M.MagicProxy.create_mock(o)
    return [o], None, [], run


def descriptor(f, default, attrs):
    def op(w):
        bad(w)
        o, a = w.rng.choice([5, *[Ob(w, attrs)] * 20]), w.some()
        left, g = given(w, default)
        return Left([o, a], *left), None, [], lambda: g(f, o, a)
    return op


op_pxGet, op_prGet = descriptor(M.MagicProxy.__get__, "_type", {"create_mock": method}), descriptor(M.PropertyMock.__get__, "obj_type", {})


def op_prChild(w):
    bad(w)
    o, (_, k) = w.some(), args_of(w)
    f = M.PropertyMock._get_child_mock

    def run():
        with Patch((M, "MagicMock", w.fn("MagicMock"))):
            return f(o, **k)
    return [o, k], None, [], run


def op_prSet(w):
    bad(w)
    o, a, b = w.rng.choice([5, *[Ob(w)] * 20]), w.some(), w.some()
    return [o, a, b], None, [], lambda: M.PropertyMock.__set__(o, a, b)


async_iterator = M._AsyncIterator


def op_aiInit(w):
    bad(w)
    o, i = Magical(w, {"__dict__": Mapping}), w.some()

    def run():
        with Patch((M, "NonCallableMock", w.fn("NonCallableMock", Ob)), (M, "CodeType", CodeType)):
            return async_iterator.__init__(o, i)
    return [o, i], None, [], run


def op_aiNext(w):
    bad(w)
    o = Ob(w)

    def run():
        with Patch((M, "next", w.fn("next", None, [StopIteration] * 9))):
            return whole(async_iterator.__anext__(o))
    return [o], None, [], run


# ThreadingMixin
class EventLock(Ob):
    def __enter__(self):
        self.w.call("__enter__", (self,))

    def __exit__(self, *a):
        self.w.call("__exit__", (self,))


class Recorded(Ob):
    """The arguments of an earlier call: what == gives is asked of them"""
    __hash__ = object.__hash__

    def __eq__(self, other):
        return self.w.call("==", (self, other), {}, boolish, [TypeError])


T = M.ThreadingMixin
THREAD = {n: getattr(T, n) for n in ("_get_child_mock", "__init__", "reset_mock", "_ThreadingMixin__get_event", "_mock_call", "_increment_mock_call", "wait_until_called", "wait_until_any_call_with")}


def threaded(name, attrs, args=args_of, up=None, default=None):
    """The method name of a mock with the attributes attrs; up: the method of super() that it calls"""
    def op(w):
        bad(w)
        o = Magical(w, attrs)
        a, k = args(w)
        extra = {default: w.some()} if default and w.rng.random() < .6 else {}
        what = [(M, "threading", types.SimpleNamespace(Event=w.fn("threading.Event", lambda w: Ob(w, {"set": method, "wait": method})), Lock=w.fn("threading.Lock"))), (M, "isinstance", w.fn("isinstance", boolish))]
        if up:
            what.append((M, "super", lambda *_: types.SimpleNamespace(**{up: w.fn("super()." + up)})))

        def run():
            with Patch(*what):
                return THREAD[name](o, *a, **extra, **k)
        shown = [o, *([] if name in ("_get_child_mock", "wait_until_called") else [a]), *([] if name == "wait_until_called" else [k])]
        return (Left(shown, *(extra.values() or [LEFT])) if default else shown), None, [], run
    return op


def of_child(w):
    r = w.rng
    names = [n for n in ("a", "parent", "timeout", "_new_parent", "é") if r.random() < .5]
    r.shuffle(names)
    return (), {n: Ob(w) if n[-6:] == "parent" and r.random() < .8 else w.some() for n in names}


an_event = lambda w: Ob(w, {"set": method, "wait": lambda w: Ob(w, ret=boolish)})
an_event_maker = lambda w: w.rng.choice([w.some(), *[Ob(w, ret=an_event)] * 20])
KEPT = {"__dict__": Table}
WAITS = {"_mock_event": an_event, "_mock_name": lambda w: w.rng.choice([None, "", "a", "é%s", w.some()]), "_mock_wait_timeout": lambda w: w.some(), "_ThreadingMixin__get_event": an_event_maker, "_format_mock_call_signature": lambda w: Ob(w, ret=lambda w: w.rng.choice([w.some(), "f(1)", "é"]))}
op_thChild = threaded("_get_child_mock", {}, of_child, "_get_child_mock")
op_thInit = threaded("__init__", KEPT, up="__init__", default="timeout")
op_thReset = threaded("reset_mock", KEPT, up="reset_mock")
op_thCall = threaded("_mock_call", WAITS, up="_mock_call")
op_thInc = threaded("_increment_mock_call", {"_mock_calls_events_lock": EventLock}, up="_increment_mock_call")
op_waitCalled = threaded("wait_until_called", WAITS, lambda w: ((), {}), default="timeout")
op_waitAny = threaded("wait_until_any_call_with", WAITS)


def some_events(w):
    r = w.rng
    one = lambda: (Recorded(w), Recorded(w), Ob(w))
    items = [r.choice([*[one()] * 12, one()[:2], (*one(), 1), None, 5, lis(w, *one()), "ab"][:12 if r.random() < .9 else None]) for _ in range(r.randrange(4))]
    return r.choice([5, None, *[Box(w, {"iter": lambda w: tuple(items), "append": method})] * 20])


def op_getEvent(w):
    bad(w, 0, 0, .05)
    o = Ob(w, {"_mock_calls_events_lock": EventLock, "_mock_calls_events": some_events})
    a, k = args_of(w)

    def run():
        with Patch((M, "threading", types.SimpleNamespace(Event=w.fn("threading.Event")))):
            return THREAD["_ThreadingMixin__get_event"](o, a, k)
    return [o, a, k], None, [], run


# NonCallableMock
NC = {n: getattr(M.NonCallableMock, n) for n in ("__new__", "__init__", "_mock_add_spec", "_mock_extend_spec_methods", "reset_mock", "configure_mock", "__getattr__", "_extract_mock_name", "__repr__", "__dir__", "__setattr__", "__delattr__", "_get_child_mock")}


def outside(w, name, give=None, exc=None):
    """A name of the module as a call that is known by this name when it is itself an argument"""
    f = w.fn(name, give, exc)
    f.__name__ = f.__qualname__ = name
    return M, name, f


def of_module(w, *names, **gives):
    return [outside(w, n) for n in names] + [outside(w, n, *(g if type(g) is tuple else (g,))) for n, g in gives.items()]


class Bag(Mapping):
    """A dict or a list that is an object. A list or dict that the function puts in was made before it asked for this one, or at another moment that is known."""
    since = 1

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, boolish, [TypeError])

    def __setitem__(self, k, v):
        if type(v) in (list, dict) and id(v) not in U.NEW and id(v) not in U.OLD and id(v) not in self.w.mine:
            born = getattr(self.w, "born", None)
            U.NEW[id(v)] = len(self.w.log) - type(self).since if born is None else born, 0, v
        self.w.call("[]=", (self, k, v), {}, None, [TypeError])


class Held1(Bag):
    since = 0


NC_ARGS = "spec", "wraps", "name", "spec_set", "parent", "_spec_state", "_new_name", "_new_parent", "_spec_as_instance", "_eat_self", "unsafe"
the_dict = lambda w: Bag(w, {"get": method})
a_class = lambda w: Magical(w, {"__name__": lambda w: w.rng.choice(["C", "é%s", w.some()]), "__dict__": Bag})
an_id = lambda w: w.rng.choice([5, 0, 10**20, 140234])
a_super = lambda w: Ob(w, {"__new__": method, "__init__": method, "__delattr__": method})


def kw_of(w, *names):
    return {n: w.some() for n in names if w.rng.random() < .15}


def op_ncNew(w):
    bad(w)
    c, k = Ob(w), kw_of(w, "a", "self", "cls", "é")
    left, f = given(w, *NC_ARGS)

    def run():
        with Patch(*of_module(w, issubclass=boolish, _is_async_obj=boolish, type=None, _safe_super=a_super)):
            return f(lambda *a, **l: NC["__new__"](*a, **l, **k), c)
    return Left([c, k], *left), None, [], run


def op_ncInit(w):
    bad(w, 0, 0, .03)
    o, k = Magical(w, {"__dict__": Held1, "_mock_add_spec": method, "configure_mock": method}), kw_of(w, "a", "self", "cls", "é", "a.b")
    left, f = given(w, *NC_ARGS)

    def run():
        with Patch(*of_module(w, "_CallList", _safe_super=a_super)):
            return f(lambda *a, **l: NC["__init__"](*a, **l, **k), o)
    return Left([o, k], *left), None, [], run


def op_specIn(w):
    bad(w, 0, 0, .03)
    r = w.rng
    o, a = Magical(w, {"__dict__": Held1}), [w.some(), w.some()]
    left, f = given(w, "_spec_as_instance", "_eat_self")

    def is_mock(w):
        w.born = len(w.log)
        return r.choice([False, False, False, None, 0, True])
    sig = lambda w: r.choice([None, None, (), (w.some(),), (w.some(), w.some()), (Ob(w), Ob(w)), (1, 2, 3), "", "x", "xy", 0, 5, True, Bag(w)])
    names = lambda w: r.choice([5, None, Run(w), *[tuple(r.choice(["a", "b", "é", "__len__", w.some()]) for _ in range(r.randrange(5))), lis(w, "a", "b")] * 6])

    def run():
        with Patch(*of_module(w, "type", _is_instance_mock=is_mock, _is_list=boolish, isinstance=boolish, _get_signature_object=sig, dir=names, iscoroutinefunction=boolish),
                   (M, "inspect", types.SimpleNamespace(getattr_static=w.fn("inspect.getattr_static"), unwrap=w.fn("inspect.unwrap", None, [ValueError] * 3)))):
            return f(NC["_mock_add_spec"], o, *a)
    return Left([o, *a], *left), None, [], run


class Source(Ob):
    """It is iterated by extend: the new list was made just before"""

    def __iter__(self):
        self.w.born = len(self.w.log)
        return iter(self.w.call("iter", (self,), {}, lambda w: tuple(w.some() for _ in range(w.rng.randrange(4))), [TypeError]))


def op_extendSpec(w):
    bad(w)
    r = w.rng
    old = lambda w: r.choice([None, (), "", 0, [], {}, "x", 5, True, *[Ob(w, {"extend": method})] * 5])
    o = Magical(w, {"__dict__": lambda w: Bag(w, {"get": lambda w: Ob(w, ret=old)})})
    a = r.choice([None, 5, "ab", ("a", w.some()), lis(w, "a", "b"), {"a": 1}, *[Source(w)] * 4])
    return [o, a], None, [], lambda: NC["_mock_extend_spec_methods"](o, a)


class Kid(Ob):
    """A child: a list among its arguments was made at the beginning"""

    def __call__(self, /, *a, **k):
        for x in a:
            if type(x) is list and id(x) not in U.NEW:
                U.NEW[id(x)] = 0, 0, x
        return super().__call__(*a, **k)


class ByOne(Ob):
    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: Following(w, self.gives), [TypeError])


class Following(Ob):
    def __next__(self):
        return self.w.call("next", (self,), {}, self.gives["one"], [StopIteration] * 6)

    def __iter__(self):
        return self


def op_resetMock(w):
    bad(w, 0, .03, .1)
    r = w.rng
    resets = lambda w: Kid(w) if r.random() < .95 else r.choice(W.FEW)
    kid = lambda w: r.choice([M._deleted, w.rng.choice(W.FEW), *[Ob(w, {"reset_mock": resets})] * 8])
    kids = lambda w: r.choice([None, 5, (), *[tuple(kid(w) for _ in range(r.randrange(4)))] * 6, *[ByOne(w, {"one": kid})] * 2])
    o = Ob(w, {"_mock_children": lambda w: Ob(w, {"values": lambda w: Ob(w, ret=kids)}), "_mock_return_value": lambda w: r.choice([None, 5, o, o, *[Ob(w, {"reset_mock": resets})] * 3])})
    left, f = given(w, "visited", some=lambda w, n: r.choice([None, 5, "x", "", *[Bag(w, {"append": method})] * 12]))
    named, g = given(w, "return_value", "side_effect")
    k = {n: x for n, x in zip(("return_value", "side_effect"), named) if x is not LEFT}

    def run():
        with Patch(*of_module(w, "_CallList", id=an_id, isinstance=lambda w: r.random() < .1 or boolish(w), _is_instance_mock=boolish)):
            return f(lambda *a, **l: NC["reset_mock"](*a, **l, **k), o)
    return Left([o], *left, *named), None, [], run


def op_configure(w):
    bad(w)
    o = Ob(w)
    names = ["a", "b", "a.b", "a.c", "b.a.c", "a.b.c.d", "", ".", "a.", ".a", "é.x", "x..y", "self", "self.z", "return_value", "m.return_value"]
    k = {n: w.some() for n in w.rng.sample(names, w.rng.randrange(7))}
    return [o, k], None, [], lambda: NC["configure_mock"](o, **k)


ODD_NAMES = ["_mock_methods", "_mock_unsafe", "assert_x", "assertion", "assret", "asert", "aseert_a", "assrt", "assert", "asser", "xassert", "Assert", "__class__", "____", "___", "__x__", "__x", "x__", "__assert__", "_spec_class", "", "a", "b", "é'", "a\n", "a" * 120, "'\"", "\ud800", "_x", "called_x", "_mock_x"]
ALL_NAMES = [M._allowed_names, M._unsupported_magics, M._ATTRIB_DENY_LIST, M._async_method_magics, M._all_sync_magics, M._all_sync_magics, M._all_sync_magics]
a_name = lambda w: w.rng.choice(ODD_NAMES) if w.rng.random() < .6 else w.rng.choice(sorted(w.rng.choice(ALL_NAMES)))
some_methods = lambda w: w.rng.choice([None, None, None, None, "abc", "", 5, *[Bag(w)] * 6])


def op_getAttr(w):
    bad(w, 0, 0, .04)
    r, n = w.rng, a_name(w)

    none_only = n in U.OWN or hasattr(None, n) and r.random() < .5

    def lacking(w):
        x = w.some()
        return x if isinstance(x, Ob) or not hasattr(x, n) else Ob(w)      # an attribute that None, a number or a text has is a limit of the entry; the test does not see the reading of __class__
    child = lambda w: r.choice([M._deleted, None, None, None, w.some(), *[Ob(w)] * 6])
    o = Magical(w, {"_mock_methods": some_methods, "_mock_unsafe": boolish, "_mock_wraps": lambda w: None if none_only else lacking(w) if hasattr(None, n) else r.choice([None, None, lacking(w)]), "_mock_children": lambda w: Bag(w, {"get": lambda w: Ob(w, ret=child)}), "_get_child_mock": method, "__dict__": Bag})

    def run():
        with Patch((M.NonCallableMock, "_lock", Lock(w)), *of_module(w, isinstance=boolish, create_autospec=(None, [M.InvalidSpecError, SpecError2]))):
            return NC["__getattr__"](o, n)
    return [o, n], None, [], run


class SpecError2(M.InvalidSpecError):
    pass


class Plussed(Adder):
    """An object with + as a name"""

    def __add__(self, other):
        return self.w.call("+", (self, other), {}, lambda w: w.rng.choice(["a.", "é", None, 5, kinded(Plussed, w)]), [TypeError])


def op_mockName(w):
    with_kinds(w)
    bad(w, 0, 0, .04)
    r = w.rng
    p = r.choice([.1, .3, .6])
    new_name = lambda w: r.choice(["()", "()", "()", "a", "b", "é", "", "().", *([None, 5, True, 0, kinded(Plussed, w)] if r.random() < .2 else [])])
    parent = lambda w: None if r.random() < p else r.choice([5, *[node(w)] * 40])
    node = lambda w: Ob(w, {"_mock_new_name": new_name, "_mock_new_parent": parent, "_mock_name": lambda w: r.choice([None, None, "", "m", "a.b", "é", "()", 0, 5, True, False, kinded(Plussed, w)])})
    o = node(w)
    return [o], None, [], lambda: NC["_extract_mock_name"](o)


def op_mockRepr(w):
    bad(w)
    r = w.rng
    a_text = lambda w: r.choice(["mock", "mock.", "mock.a", "", "é'", "a\n", "%s", "a" * 200, None, 5, Ob(w)])
    named = lambda w: r.choice([a_text(w), a_text(w), (), ("q",), ("a", 1), (Ob(w),), (1, 2, 3)])
    o = Ob(w, {"_extract_mock_name": lambda w: Ob(w, ret=a_text), "_spec_class": lambda w: r.choice([None, None, 5, *[Ob(w, {"__name__": named})] * 6])})

    def run():
        with Patch(*of_module(w, type=a_class, id=an_id)):
            return NC["__repr__"](o)
    return [o], None, [], run


def op_mockDir(w):
    bad(w, 0, 0, .04)
    r = w.rng
    pool = ["a", "b", "_a", "__len__", "__x__", "_", "__", "____", "", "é", "z", "assert_x", "_mock_x", "B"]
    some_names = lambda w: tuple(r.choice(pool) for _ in range(r.randrange(6)))
    listed = lambda w: r.choice([None, 5, some_names(w), some_names(w), lis(w, *some_names(w)), *[Run2(w, {"iter": some_names})] * 3])
    pairs = lambda w: tuple((n, r.choice([M._deleted, M._deleted, w.some(), Ob(w)])) for n in some_names(w))
    extras = lambda w: r.choice([None, None, (), [], "", 0, 5, True, "x", {}, some_names(w), *[lis(w, *some_names(w))] * 7, *[made(w, list(some_names(w)))] * 5, made(w, dict.fromkeys(some_names(w)))])

    def made(w, x):
        """A list or a dict that was made before, as the one that _mock_extend_spec_methods stores"""
        U.NEW[id(x)] = -1, len(U.NEW), x
        return x
    o = Magical(w, {"_mock_methods": extras, "__dict__": lambda w: Run2(w, {"iter": some_names}), "_mock_children": lambda w: Ob(w, {"items": lambda w: Ob(w, ret=lambda w: r.choice([None, pairs(w), pairs(w), Run2(w, {"iter": pairs})]))})})
    filtered = boolish(w) if r.random() < .4 else True

    def run():
        with Patch(*of_module(w, type=a_class, dir=listed), (M, "FILTER_DIR", filtered), (M, "object", types.SimpleNamespace(__dir__=w.fn("object.__dir__")))):
            x = NC["__dir__"](o)
            if type(x) is list and id(x) not in w.mine and id(x) not in U.NEW:
                U.NEW[id(x)] = len(w.log), 0, x
            return x
    return [o, filtered], None, [], run


class Run2(Ob):
    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, self.gives["iter"], [TypeError]))


def a_mock(w):
    return Magical(w, {"_mock_methods": some_methods, "_spec_set": boolish, "_mock_sealed": boolish, "__dict__": Bag, "_mock_children": lambda w: Bag(w, {"get": lambda w: Ob(w, ret=lambda w: w.rng.choice([M._deleted, M._missing, w.some()]))}), "_extract_mock_name": lambda w: Ob(w, ret=lambda w: w.rng.choice(["mock", "a.b", "é", w.some()]))})


def op_setAttr(w):
    bad(w, 0, 0, .03)
    o, n, v = a_mock(w), a_name(w), w.some()

    def run():
        with Patch(*of_module(w, "setattr", "_get_method", type=a_class, isinstance=boolish, _is_instance_mock=boolish, _check_and_set_parent=boolish), (M, "object", types.SimpleNamespace(__setattr__=w.fn("object.__setattr__")))):
            return NC["__setattr__"](o, n, v)
    return [o, n, v], None, [], run


def op_magicRun(w):
    bad(w)
    o, v, (a, k), kept = Ob(w), w.some(), args_of(w), []
    quiet = types.SimpleNamespace(_mock_methods=None, _spec_set=False, _mock_sealed=False)
    with Patch((M, "_is_instance_mock", lambda x: False), (M, "isinstance", lambda *a: False), (M, "setattr", lambda *a: None), (M, "type", lambda x: None), (M, "_get_method", lambda *a: None), (M, "object", types.SimpleNamespace(__setattr__=lambda *a: kept.append(a[2])))):
        NC["__setattr__"](quiet, "__len__", v)
    f = kept[0]
    f.__closure__[f.__code__.co_freevars.index("self")].cell_contents = o
    return [o, v, a, k], None, [], lambda: f(*a, **k)


def op_delAttr(w):
    bad(w, 0, 0, .04)
    o, n = a_mock(w), a_name(w)

    def run():
        with Patch(*of_module(w, "delattr", type=a_class, _safe_super=a_super)):
            return NC["__delattr__"](o, n)
    return [o, n], None, [], run


def op_childMock(w):
    bad(w, 0, 0, .04)
    r = w.rng
    names = [n for n in ("name", "parent", "_new_name", "self", "é") if r.random() < .5]
    r.shuffle(names)
    k = {n: a_name(w) if "name" in n and r.random() < .8 else w.some() for n in names}
    if isinstance(k.get("_new_name"), Ob):          # an object in a text is a limit of the entry
        names_in, texts = lambda w: r.choice([None, None, 5, *[Bag(w)] * 6]), [None]
    else:
        names_in, texts = some_methods, [None, "abc"]
    mro = lambda w: r.choice([None, 5, "x", "xy", (), (Ob(w),), *[(w.some(), Ob(w), 5)] * 6, (1, w.some()), Bag(w)])
    o = Magical(w, {"_mock_sealed": lambda w: r.random() < .15 or r.choice([0, None, Ob(w)]), "__dict__": lambda w: Dict3(w, {"it": lambda w: r.choice([*texts, *[Bag2(w)] * 9])}), "_mock_methods": names_in,
                    "_extract_mock_name": lambda w: Ob(w, ret=lambda w: r.choice(["mock", "a.b", "é", None, 5, True, "", Texted(w)]))})

    def run():
        with Patch(*of_module(w, "MagicMock", "AsyncMock", "Mock", type=lambda w: Ob(w, {"__mro__": mro}), issubclass=boolish)):
            return NC["_get_child_mock"](o, **k)
    return [o, k], None, [], run


class Texted(Nb):
    def __add__(self, other):
        return self.w.call("+", (self, other), {}, lambda w: w.rng.choice(["a.", "é"]), [TypeError])


class Bag2(Bag):
    """Mostly the name is not in it"""

    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, lambda w: w.rng.random() < .15 or w.rng.choice([False, None, boolish(w)]), [TypeError])


class Dict3(Bag):
    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, self.gives["it"], [KeyError])


# _patch and patch
PA = M._patch
LazyType = type("LazyImportType", (), {})


class Keeper(Magical):
    """A list or dict that is stored in it, and was not there before, gets its name"""

    def __setattr__(self, n, v):
        if type(v) in (list, dict) and id(v) not in U.NEW and id(v) not in U.OLD and id(v) not in self.w.mine:
            U.NEW[id(v)] = len(self.w.log), 0, v
        super().__setattr__(n, v)

    def __delattr__(self, n):
        self.w.call("delattr", (self, n), {}, None, [AttributeError])


class Stack(Ob):
    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([*W.FEW, *[Ob(w, {"enter_context": self.gives["enter_context"]})] * 40]))

    def __exit__(self, *a):
        """Now and then it raises the exception that it is told of once more, or a RuntimeError from it, or another one that looks the same"""
        w = self.w
        if a[1] is None or w.rng.random() < .6:
            return w.call("__exit__", (self, *a), {}, boolish)
        how, e, mro = w.rng.randrange(4), a[1], lambda c: [k.__name__ for k in c.__mro__]
        w.log.append(["__exit__", [val_open(x) for x in (self, *a)], []])
        if how == 3:
            x = U.P.make(type(e), str(e))
            x.known = True
            w.script.append(["exc", [mro(type(x)), str(x)], []])
            raise x
        if how == 2:
            x = RuntimeError("m")
            w.script.append(["exc", [mro(RuntimeError), "m"], []])
            cause = w.rng.choice([e, e, None])
            if cause is e:
                w.back.append(len(w.log))
            raise x from cause
        w.script.append(["exc", [mro(type(e)), str(e)], []])
        w.back.append(len(w.log))
        raise e


def a_kwargs(w, *names):
    d = {n: w.some() for n in w.rng.sample(names, len(names)) if w.rng.random() < .25}
    w.put_there(d)
    return d


def only_by_name(f, n):
    """unsafe, which would be the argument n, has to be given by its name"""
    return lambda *a, **k: f(*a[:n], **k, **{"unsafe": x for x in a[n:]})


def op_paInit(w):
    bad(w)
    r = w.rng
    o, some = Keeper(w), w.some
    a = [some(), some(), r.choice([M.DEFAULT, M.DEFAULT, some()]), some(), some(), some(), r.choice([None, None, some()]), r.choice([None, None, some()]), r.choice([some(), a_kwargs(w, "a", "autospect", "é")])]
    left, f = given(w, "unsafe")

    def run():
        with Patch(*of_module(w, "_check_spec_arg_typos", _is_instance_mock=lambda w: boolish(w) if r.random() < .4 else False)):
            return f(only_by_name(PA.__init__, 10), o, *a)
    return Left([o, *a], *left), None, [], run


def members_in(w, make, most=4):
    """A list, a tuple, an iterator that is asked, or what is none"""
    r = w.rng
    l = [make(w) for _ in range(r.randrange(most))]
    x = r.choice([None, 5, "", tuple(l), *[lis(w, *l)] * 9, Run2(w, {"iter": lambda w: tuple(l)})])
    return x


def op_paCopy(w):
    bad(w, 0, 0, .03)
    o = Keeper(w, {"additional_patchers": lambda w: members_in(w, lambda w: w.rng.choice([5, *[Ob(w, {"copy": method})] * 20]))})

    def run():
        with Patch(*of_module(w, _patch=lambda w: w.rng.choice([*W.FEW, *[Keeper(w)] * 30]))):
            return PA.copy(o)
    return [o], None, [], run


def op_paCall(w):
    bad(w)
    o, f = Ob(w, {n: method for n in ("decorate_class", "decorate_async_callable", "decorate_callable")}), w.some()

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish)), (M, "inspect", types.SimpleNamespace(iscoroutinefunction=w.fn("inspect.iscoroutinefunction", boolish)))):
            return PA.__call__(o, f)
    return [o, f], None, [], run


def op_paClass(w):
    with_kinds(w)
    bad(w, 0, 0, .03)
    r = w.rng
    names = lambda w: tuple(r.choice(["test", "test_a", "tes", "a", "", "Test", "é", "testé", "a_test"]) for _ in range(r.randrange(5)))
    o, p = Ob(w, {"copy": method}), Ob(w, {"TEST_PREFIX": a_prefix})
    o = Ob(w, {"copy": lambda w: method(w, method)})
    klass = r.choice([5, *[Ob(w, {n: lambda w: w.some() for n in ("test", "test_a")})] * 20])

    def run():
        with Patch((M, "dir", w.fn("dir", names)), (M, "patch", p), (M, "setattr", w.fn("setattr"))):
            return PA.decorate_class(o, klass)
    return [o, klass, p], None, [], run


def decorating(name):
    def op(w):
        bad(w)
        r = w.rng
        o, f = Ob(w), r.choice([w.some(), *[Ob(w, {"patchings": lambda w: r.choice([None, "x", *[Ob(w, {"append": method})] * 9])})] * 4])
        if r.random() < .6 and isinstance(f, Ob):
            f = Patchless(w)

        def run():
            with Patch((M, "wraps", w.fn("wraps", lambda w: method(w, lambda w: r.choice([*W.FEW, *[Keeper(w)] * 20]))))):
                return getattr(PA, name)(o, f)
        return [o, f], None, [], run
    return op


class Patchless(Ob):
    """hasattr(f, "patchings") is mostly false"""

    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, None, [AttributeError] * 60) if n == "patchings" else super().__getattribute__(n)


op_paDecorate, op_paDecorateA = decorating("decorate_callable"), decorating("decorate_async_callable")


def patchings(w, named):
    """With names the context gives a dict, as a _patch with an attribute_name does; else any object"""
    r = w.rng
    names = (lambda w: r.choice([None, "a", "é", "", 0])) if named else lambda w: None
    made = (lambda w: r.choice([None, 5, True, *[a_kwargs(w, "a", "b", "é")] * 12])) if named else lambda w: w.some()
    one = lambda w: r.choice([*[Ob(w, {"attribute_name": names, "new": lambda w: r.choice([M.DEFAULT, M.DEFAULT, w.some()])})] * 40, 5, None])
    return one, lambda w: r.choice([None, *[Ob(w, ret=made)] * 40])


class Helped(Ob):
    decoration_helper = PA.decoration_helper

    def __getattribute__(self, n):
        return object.__getattribute__(self, n) if n == "decoration_helper" else super().__getattribute__(n)


def lots_of_stops(w):
    old = U.P.EXC[:]
    w.after = [*w.after, lambda: U.P.EXC.__setitem__(slice(None), old)]
    U.P.EXC[:] = [*old, *[StopIteration] * 20]


def patched_run(name, end=lambda x: x):
    def op(w):
        with_kinds(w)
        w.back = []
        if w.rng.random() < .5:
            lots_of_stops(w)
        bad(w, 0, .03, .08)
        r = w.rng
        one, enter = patchings(w, r.random() < .5)
        o, (a, k) = Helped(w), args_of(w)
        f = r.choice([*W.FEW, *[Ob(w, ret=lambda w: r.choice([*W.FEW, *[Coming(w)] * 20]))] * 30])
        p = Ob(w, {"patchings": lambda w: members_in(w, one)})
        with Patch((M, "wraps", lambda f: lambda g: kept.append(g) or (lambda: None))):
            kept = []
            getattr(PA, name)(o, Free(f))
        g = kept[0]
        cells = dict(zip(g.__code__.co_freevars, g.__closure__))
        cells["patched"].cell_contents, cells["func"].cell_contents = p, f

        def run():
            with Patch((M, "contextlib", types.SimpleNamespace(ExitStack=w.fn("contextlib.ExitStack", lambda w: Stack(w, {"enter_context": enter}))))):
                return end(g(*a, **k))
        return [p, f, a, k], None, [], run
    return op


class Free:
    """A function that has no patchings"""

    def __init__(self, f):
        pass


op_paInner, op_paInnerA = patched_run("decorate_callable"), patched_run("decorate_async_callable", whole)


NAN = float("nan")
EQUALS = [5, 5.0, True, 1, 0, False, 0.0, -0.0, 2.5, NAN, (1,), (True,), (5,), (5.0,), (5, "x"), (5.0, "x"), ((1,), 0), ((True,), False), ((1, 0),), b"m", None, ()]       # keys of a dict that are equal and have other types


def an_attr(w):
    """A name that None, an int or a text has itself is a limit of the entry"""
    own = [] if getattr(w, "bare", False) else ["__doc__", "__annotations__", "__module__"]
    if w.rng.random() < .3:
        return w.rng.choice([*EQUALS, Tuples(w, (1,)), (Texts(w, "x"), 5), Tuples(w, (True,))])
    return w.rng.choice([*["a", "é", "open", *own] * 9, "", Texts(w, w.rng.choice(["a", "é"])), Texts(w, "zz"), (1,), (), ("a", {}), (lis(w), 1), (b"m", "a"), (bytearray(b"a"),), bytearray(b"a"), (bytes, "a"), bad_hash(Ob, w), bad_hash(Texts, w, "a"), ("a", bad_hash(Ob, w)), Tuples(w, (lis(w),)), odd_object(w), odd_object(w), odd_object(w), odd_object(w)])


def bare(w, x):
    w.bare = getattr(w, "bare", False) or not isinstance(x, Ob)
    return x




class Contained(Bag):
    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, None, [KeyError] * 20)


def a_target(w):
    return bare(w, w.rng.choice([None, 5, True, "x", *[Magical(w, {"__dict__": lambda w: w.rng.choice([None, 5, True, *[Contained(w)] * 12, *[own_dict(w) for _ in range(12)], "ab", "", "xyz\u00e9wvut"])})] * 25]))


def own_dict(w):
    """A dict itself, as vars(o) is: often without the name"""
    r = w.rng
    d = {k: r.choice([w.some(), Ob(w)]) for k in r.sample(["a", "é", "b", "open", "zz", None, 5, (1,), b"m", b"test"] + r.sample(EQUALS, 9), r.randrange(9))}
    w.put_there(d)
    return d


def op_getOriginal(w):
    with_kinds(w)
    lacks(w)
    bad(w, 0, .1, .2)
    o, b = Keeper(w, {"getter": lambda w: Ob(w, ret=a_target), "attribute": an_attr, "create": boolish}), Bag(w)

    def run():
        with Patch(*of_module(w, isinstance=boolish), (M, "_builtins", b)):
            return PA.get_original(o)
    return [o, b], None, [], run


def op_peExit(w):
    with_kinds(w)
    lacks(w)
    bad(w, 0, 0, .03, .1)
    r = w.rng
    here = lambda w: boolish(w) if r.random() < .5 else True
    o = Keeper(w, {"is_started": here, "is_local": boolish, "temp_original": or_default, "target": lambda w: bare(w, r.choice([5, *[Magical(w)] * 20])), "attribute": an_attr, "create": boolish,
                   "_exit_stack": lambda w: r.choice([None, *[Ob(w, {"__exit__": method})] * 20])})
    a = [w.some() for _ in range(r.randrange(4))]

    def run():
        with Patch(*of_module(w, "setattr", "delattr")):
            return PA.__exit__(o, *a)
    return [o, a], None, [], run


def op_peEnter(w):
    bad(w, 0, 0, 0, .02)
    r = w.rng
    plan = r.random()
    odd_one = lambda w: r.choice([None, None, False, True, True, w.some(), Ob(w), kinded(Ob, w)])
    spec, auto = (odd_one, lambda w: None) if plan < .5 else (lambda w: r.choice([None, False]), odd_one) if plan < .85 else (odd_one, odd_one)
    spec_set = lambda w: r.choice([None, None, False, True, True, 1, 0, Ob(w), "x"]) if plan < .85 else odd_one(w)
    new = lambda w: M.DEFAULT if r.random() < .85 else w.some()
    one, enter = patchings(w, True)
    calls = lambda w: r.choice([None, None, None, 5, *[Ob(w, ret=mocks)] * 2])
    mocks = lambda w: r.choice([*W.FEW, *[Keeper(w)] * 30])
    kwargs = a_kwargs(w, "a", "é", *(["name"] if r.random() < .5 else []), *(["spec_set", "_name"] if r.random() < .1 else [])) if r.random() < .7 else {}
    w.put_there(kwargs)
    old = r.choice([M.DEFAULT, *[Ob(w, {"resolve": method})] * 7, 5, True, None])
    pairs = lambda w: r.choice([*[(old, local)] * 30, (old,), None, (1, 2, 3), "ab", Run2(w, {"iter": lambda w: (old, 5)})])
    local = boolish(w)
    w.put_there(local)
    rarely = lambda w: r.random() < .12 and boolish(w)
    attribute_name = r.choice([None, "a", "a", "é"])         # it does not change between two readings
    names = lambda w: attribute_name
    o = Keeper(w, {"is_started": lambda w: r.choice([True, None, 0, *[False] * 20]), "new": new, "spec": spec, "spec_set": spec_set, "autospec": auto, "kwargs": lambda w: kwargs, "new_callable": calls,
                   "getter": lambda w: Ob(w, ret=lambda w: Ob(w)), "target": lambda w: r.choice([None, *[Magical(w)] * 20]), "attribute": lambda w: r.choice(["a", "é", "", "a'b", w.some()]), "get_original": lambda w: Ob(w, ret=pairs),
                   "attribute_name": names, "additional_patchers": lambda w: members_in(w, one), "_exit_stack": lambda w: Ob(w, {"enter_context": enter}), "__exit__": lambda w: Ob(w, ret=boolish)})

    def contains(w):
        return r.choice([(), ("__call__",), ("a", "__call__"), "x__call__", "x", lis(w, "a"), lis(w, "__call__")])

    def run():
        with Patch((M, "isinstance", lambda x, c: w.call("isinstance", (x, c), {}, lambda w: False if x is M.DEFAULT and c is LazyType else boolish(w))),
                   *of_module(w, issubclass=boolish, _is_async_obj=lambda w: r.random() < .3 and boolish(w), _is_list=rarely, callable=boolish, _is_instance_mock=lambda w: boolish(w) if plan < .5 else rarely(w),
                              _instance_callable=boolish, create_autospec=mocks, AsyncMock=mocks, MagicMock=mocks, NonCallableMagicMock=mocks),
                   (M, "setattr", w.fn("setattr")), (M, "LazyImportType", LazyType), (M, "contextlib", types.SimpleNamespace(ExitStack=w.fn("contextlib.ExitStack")))):
            M.create_autospec.__qualname__, M.create_autospec.__module__ = "create_autospec", "unittest.mock"
            x = PA.__enter__(o)
            if type(x) is dict and id(x) not in w.mine and id(x) not in U.NEW:
                U.NEW[id(x)] = len(w.log), 0, x
            return x
    return [o], None, [], run


def active(name):
    def op(w):
        bad(w, 0, .05, .15)
        o = Ob(w, {"__enter__": method, "__exit__": method, "_active_patches": lambda w: the_active(w)[0]})
        return [o], None, [], lambda: getattr(PA, name)(o)
    return op


op_paStart, op_paStop = active("start"), active("stop")
TARGETS = ["a.b", "a.b.c", ".", "a.", ".b", "", "a", "é.é\n", "..", "a..b"]


def op_getTarget(w):
    old = U.P.EXC[:]
    w.after = [*w.after, lambda: U.P.EXC.__setitem__(slice(None), old)]
    U.P.EXC[:] = [*old, TypeError, ValueError, AttributeError, U.AE2]
    bad(w, 0, .1, .3)
    r = w.rng
    cut = lambda w: r.choice([None, 5, "ab", "a", (), (w.some(),), (1, 2, 3), Run2(w, {"iter": lambda w: (w.some(), w.some())}), *[(w.some(), w.some())] * 6])
    t = r.choice([*TARGETS, w.some(), *[Ob(w, {"rsplit": lambda w: method(w, cut)})] * 6])

    def run():
        with Patch(*of_module(w, "partial"), (M, "pkgutil", types.SimpleNamespace(resolve_name=resolver))):
            return M._get_target(t)
    return [t], None, [], run


resolver = type("resolver", (), {})
resolver.__name__ = resolver.__qualname__ = "pkgutil.resolve_name"
PATCH_ARGS = "new", "spec", "create", "spec_set", "autospec", "new_callable", "unsafe"


def op_patchObject(w):
    bad(w, 0, .1)
    t, a, k = w.some(), w.some(), a_kwargs(w, "a", "self", "é", "autospect")
    left, f = given(w, *PATCH_ARGS)

    def run():
        with Patch(*of_module(w, "_patch")):
            return f(only_by_name(lambda *b, **l: M._patch_object(*b, **l, **k), 8), t, a)
    return Left([t, a, k], *left), None, [], run


def op_getterRun(w):
    """The lambda that patch.object or patch.multiple gives to _patch as the getter is called"""
    t, kept = Ob(w) if w.rng.random() < .5 else w.rng.choice([None, 5, True, (1,), int, b"x", {}]), []
    with Patch((M, "_patch", lambda g, *a, **k: kept.append(g) or types.SimpleNamespace())):
        M._patch_object(t, "a") if w.rng.random() < .5 else M._patch_multiple(t, a=1)
    return [kept[0]], None, [], lambda: kept[0]()


def op_patchU(w):
    bad(w, 0, .1)
    r = w.rng
    t, k = w.some(), a_kwargs(w, "a", "self", "é", "autospect")
    left, f = given(w, *PATCH_ARGS)
    two = lambda w: r.choice([None, 5, "ab", (), (w.some(),), (1, 2, 3), Run2(w, {"iter": lambda w: (w.some(), w.some())}), *[(w.some(), w.some())] * 9])

    def run():
        with Patch(*of_module(w, "_patch", _get_target=two)):
            return f(only_by_name(lambda *b, **l: M.patch(*b, **l, **k), 7), t)
    return Left([t, k], *left), None, [], run


def op_patchMultiple(w):
    bad(w, 0, 0, .05)
    r = w.rng
    t, k = w.some(), a_kwargs(w, "a", "self", "é", "unsafe", "new")
    left, f = given(w, *[n for n in PATCH_ARGS if n not in ("new", "unsafe")])

    def make(*a):
        U.NEW[id(a[8])] = len(w.log), 0, a[8]
        return w.call("_patch", a, {}, lambda w: r.choice([None, *[Ob(w, {"additional_patchers": lambda w: r.choice([5, *[Ob(w, {"append": method})] * 20])})] * 20]))

    def run():
        with Patch(*of_module(w, "partial"), (M, "pkgutil", types.SimpleNamespace(resolve_name=resolver)), (M, "_patch", make)):
            return f(lambda *b, **l: M._patch_multiple(*b, **l, **k), t)
    return Left([t, k], LEFT, *left, LEFT), None, [], run


# _mock_set_magics, create_autospec, _must_skip, _SpecState
CA, SKIP = M.create_autospec, M._must_skip


class InOrder:
    """A set whose members come in the order in which they were put in"""

    def __init__(self, l):
        self.l = l

    def __or__(self, other):
        return InOrder([*self.l, *[x for x in other.l if x not in self.l]])

    def __iter__(self):
        return iter(self.l)

    def intersection(self, other):
        both = set(self.l).intersection(other)
        return InOrder([x for x in self.l if x in both])

    def __sub__(self, other):
        there = set(other)
        return InOrder([x for x in self.l if x not in there])


class Shown(Bag):
    def __iter__(self):
        return iter(self.w.call("iter", (self,), {}, self.gives["iter"], [TypeError]))


def op_theMagics(w):
    lacks(w) if w.rng.random() < .15 else None
    bad(w, 0, 0, .02)
    r = w.rng
    names = ["__len__", "__str__", "__aenter__", "__int__", "__eq__"]
    some_of = lambda: r.sample(names, r.randrange(4))
    a, b = some_of(), some_of()
    odd = lambda w: r.choice([None, 5, w.some(), Ob(w), "a", {}, {"a": 1}, lis(w, 1)]) if r.random() < .06 else r.choice([*names, "a"])
    few = lambda w: tuple(odd(w) for _ in range(r.randrange(5)))
    methods = lambda w: r.choice([None, None, 5, "ab", "", few(w), few(w), few(w), Run2(w, {"iter": few}), *[lis(w, *few(w))] * 5])
    o = Keeper(w, {"_mock_methods": methods})
    kind = lambda w: r.choice([None, 5, *[Magical(w, {"__dict__": lambda w: r.choice([None, *[Shown(w, {"iter": few})] * 20])})] * 30])

    def run():
        with Patch(*of_module(w, "MagicProxy", "setattr", "delattr", type=kind), (M, "_magics", InOrder(a)), (M, "_async_method_magics", InOrder(b))):
            return M.MagicMixin._mock_set_magics(o)
    return [tuple(a), tuple(b), o], None, [], run


def op_stateInit(w):
    bad(w)
    o, sp = Keeper(w), w.some()
    left, f = given(w, "spec_set", "parent", "name", "ids", "instance")
    return Left([o, sp], *left), None, [], lambda: f(M._SpecState.__init__, o, sp)


class Classy(Ob):
    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, self.gives[n]) if n in ("__class__", "__mro__", "__dict__") and sys._getframe(1).f_code is SKIP.__code__ and n in object.__getattribute__(self, "gives") else super().__getattribute__(n)


def op_mustSkip(w):
    lacks(w)
    bad(w, 0, 0, .04)
    r = w.rng
    found = lambda w: r.choice([*[M.DEFAULT] * 5, *W.FEW, Ob(w)])
    klass = lambda w: r.choice([5, *[Classy(w, {"__dict__": lambda w: r.choice([None, *[Ob(w, {"get": lambda w: r.choice([5, *[Ob(w, ret=found)] * 25])})] * 25])})] * 25])
    mro = lambda w: members_in(w, klass)
    spec = Classy(w, {"__dict__": lambda w: r.choice([None, 5, "a", *[Bag(w)] * 15]), "__class__": lambda w: r.choice([None, *[Classy(w, {"__mro__": mro})] * 15]), "__mro__": mro})
    entry, is_type = r.choice(["a", "é", ""]), w.some()         # the entry says that it is a text

    def run():
        with Patch(*of_module(w, isinstance=boolish)):
            return SKIP(spec, entry, is_type)
    return [spec, entry, is_type], None, [], run


class TakesList(Ob):
    """It is given a list, which is written as one; anything else as it is"""

    def __call__(self, x):
        return super().__call__(lis(self.w, *x) if type(x) is list else x)


def op_createAuto(w):
    bad(w, 0, 0, 0, .01, .03)
    r = w.rng
    names = ["a", "b", "é", "__len__", "_x", ""]
    lacks(w) if r.random() < .3 else None
    odds = {n: r.choice([0, .3, .7, 1]) for n in ("type", "function", "async", "data", "magic", "callable", "instance", "co", "mock")}
    odds["list"], odds["is_mock"], odds["descriptor"] = r.choice([0, 0, 1]), r.choice([0, 0, 0, .1]), r.choice([0, 0, 0, 1])
    yes = lambda n: lambda w: r.random() < odds[n] if r.random() < .8 else boolish(w)
    children = lambda w: r.choice([None, 5, *[Held1(w)] * 40])
    mocks = lambda w: r.choice([*W.FEW, *[Keeper(w, {"_mock_children": children, "_mock_extend_spec_methods": lambda w: r.choice([5, *[TakesList(w)] * 20]), "configure_mock": method, "mock": mocks})] * 60])
    listed = lambda w: r.choice([None, *[Run2(w, {"iter": lambda w: tuple(r.choice(names) for _ in range(r.randrange(4)))})] * 9, *[tuple(r.choice(names) for _ in range(r.randrange(4)))] * 9])
    field = lambda w: r.choice([5, *[Ob(w, {"name": lambda w: r.choice(names), "type": lambda w: w.some()})] * 25])
    wrapped = r.choice([None, 0, *[Ob(w, {n: lambda w: w.some() for n in names})] * 3])
    k = {n: v for n, v in (("name", w.some()), ("wraps", wrapped), ("return_value", w.some()), ("a", w.some()), ("_spec_as_instance", w.some()), ("autospect", True)) if r.random() < .25}
    k = dict(r.sample(list(k.items()), len(k)))
    parent = lambda: r.choice([None, None, mocks(w)])
    left, f = given(w, "spec_set", "instance", "_parent", "_name", "unsafe",
                    some=lambda w, n: parent() if n == "_parent" else r.choice(["a", "()", None, w.some(), lis(w, 1)]) if n == "_name" else r.choice([True, False, 0, w.some(), Ob(w)]))
    spec = r.choice([None, 5, "x", *[Ob(w)] * 12])

    def is_a(x, c):
        def answer(w):
            return yes("type")(w) if c is M.type else yes("function")(w)
        return w.call("isinstance", (x, c), {}, answer)

    def run():
        with Patch(*of_module(w, "_check_spec_arg_typos", "_check_signature", "_must_skip", "setattr", "type", dir=listed, fields=lambda w: members_in(w, field), is_dataclass=yes("data"), _is_list=yes("list"), _is_instance_mock=yes("is_mock"),
                              _is_async_func=yes("async"), _callable=yes("callable"), _instance_callable=yes("instance"), _is_magic=yes("magic"), iscoroutinefunction=yes("co"), _SpecState=Ob, _set_signature=mocks, _set_async_signature=mocks,
                              create_autospec=mocks, MagicMock=mocks, AsyncMock=mocks, NonCallableMagicMock=mocks, getattr=lambda w: w.some()),
                   (M, "isinstance", is_a), (M, "inspect", types.SimpleNamespace(isdatadescriptor=w.fn("inspect.isdatadescriptor", yes("descriptor"))))):
            return f(only_by_name(lambda *b, **l: CA(*b, **l, **k), 5), spec)
    return Left([spec, k], *left), None, [], run


# _to_stream, mock_open, seal
OPEN, STREAM, SEAL = M.mock_open, M._to_stream, M.seal


class LastSet(InOrder):
    """A set in which a member stands where it was put in last"""

    def __init__(self, l=()):
        l = list(l)
        self.l = [x for k, x in enumerate(l) if x not in l[k + 1:]]

    def union(self, other):
        return LastSet([*self.l, *other.l])


def op_toStream(w):
    bad(w)
    d = w.rng.choice([w.some(), "ab", Ob(w)])

    def run():
        with Patch((M, "isinstance", w.fn("isinstance", boolish)), (M, "io", types.SimpleNamespace(BytesIO=w.fn("io.BytesIO"), StringIO=w.fn("io.StringIO")))):
            return STREAM(d)
    return [d], None, [], run


def op_mockOpen(w):
    bad(w, 0, 0, .01, .03)
    r = w.rng
    names = ["read", "write", "__iter__", "close", "é"]
    listed = lambda w: r.choice([*[tuple(r.choice(names) for _ in range(r.randrange(5)))] * 9, *[Run2(w, {"iter": lambda w: tuple(r.choice(names) for _ in range(r.randrange(5)))})] * 9, None, "ab"])
    mocks = lambda w: r.choice([None, 5, *[Ob(w, {n: lambda w: r.choice([None, *[Ob(w)] * 60]) for n in ("read", "write", "readline", "readlines", "__enter__", "__iter__", "__next__", "__exit__")})] * 40])
    left, f = given(w, "mock", "read_data", some=lambda w, n: r.choice([None, 0, "", *[Ob(w)] * 5]) if n == "mock" else w.some())
    f0, f1 = [r.choice([None, None, w.some(), Ob(w)]) for _ in range(2)]
    old = M.file_spec, M.open_spec
    STATES.clear()
    U.LOG_LENGTH = lambda: len(w.log) - 1            # the generator is made, then the attribute readline is asked

    def a_list(x):
        l = list(x)
        U.NEW[id(l)] = len(w.log), 0, l
        return l

    def again():
        M.file_spec, M.open_spec = old
    w.after = [*w.after, again]

    def run():
        M.file_spec, M.open_spec = f0, f1
        with Patch(*of_module(w, "_to_stream", dir=listed, MagicMock=mocks), (M, "set", LastSet), (M, "list", a_list)):
            return f(OPEN)
    return Left([], *left), None, [], run, [["mock.file_spec", val(f0)], ["mock.open_spec", val(f1)]], [("mock.", M, "file_spec"), ("mock.", M, "open_spec")]


class Indexed(Ob):
    def __getitem__(self, i):
        return self.w.call("[]", (self, i), {}, self.gives["it"], [IndexError])

    def __setitem__(self, i, v):
        self.w.call("[]=", (self, i, v), {}, None, [IndexError])


class Lines(Ob):
    """A stream: it is iterated, and next() is asked of it"""

    def __iter__(self):
        return self.w.call("iter", (self,), {}, lambda w: Lines(w), [TypeError])

    def __next__(self):
        if self.w.rng.random() < .25:
            return self.w.call("next", (self,), {}, None, [StopIteration] * 60) if self.w.rng.random() < .1 else ends(self)
        return self.w.call("next", (self,), {}, None, [ValueError])


def ends(x):
    old, x.w.bad = x.w.bad, 1
    try:
        return x.w.call("next", (x,), {}, None, [StopIteration] * 2000)
    finally:
        x.w.bad = old


def in_open(name, *cells):
    """A function of mock_open with an object for the handle and one for _state"""
    f = next(c for c in OPEN.__code__.co_consts if type(c) is types.CodeType and c.co_name == name)
    return lambda **k: types.FunctionType(f, M.__dict__, name, None, tuple(types.CellType(k[n]) for n in f.co_freevars))


def a_handle(w, fixed=.4):
    r = w.rng
    back = lambda w: w.some() if r.random() < fixed else None
    return Ob(w, {n: lambda w: r.choice([None, *[Ob(w, {"return_value": back, "side_effect": lambda w: r.choice([None, w.some(), Ob(w)])})] * 30]) for n in ("readline", "readlines", "read")} | {"close": method})


def a_state(w):
    return Indexed(w, {"it": lambda w: w.rng.choice([None, 5, *[Lines(w, {n: method for n in ("read", "readlines", "readline")})] * 30])})


def side_of(name):
    def op(w):
        bad(w)
        h, t, (a, k) = a_handle(w), a_state(w), args_of(w)
        f = in_open(name)(handle=h, _state=t)
        return [h, t, a, k], None, [], lambda: f(*a, **k)
    return op


op_readlinesSide, op_readSide = side_of("_readlines_side_effect"), side_of("_read_side_effect")


def op_nextSide(w):
    bad(w)
    h, t = a_handle(w), a_state(w)
    f = in_open("_next_side_effect")(handle=h, _state=t)

    def run():
        with Patch((M, "next", w.fn("next"))):
            return f()
    return [h, t], None, [], run


def op_exitSide(w):
    bad(w)
    h, a = a_handle(w), [w.some() for _ in range(3)]
    return [h, *a], None, [], lambda: in_open("_exit_side_effect")(handle=h)(*a)


def op_resetData(w):
    bad(w)
    h, t, d, (a, k) = a_handle(w), a_state(w), w.some(), args_of(w)
    seen = []

    def seeing(give):
        def g(w):
            seen.append(give(w))
            return seen[-1]
        return g
    effect = seeing(lambda w: w.rng.choice([None, w.some(), Ob(w)]))
    h.gives["readline"] = lambda w: w.rng.choice([None, *[Ob(w, {"side_effect": effect})] * 30])
    t.gives["it"] = seeing(t.gives["it"])
    w.pairs = lambda: [tuple(seen[:2])] if len(seen) > 1 else []
    it = in_open("_iter_side_effect")(handle=h, _state=t)
    lines = in_open("_readline_side_effect")(_iter_side_effect=it, _state=t)
    lines.__qualname__ = "mock_open.<locals>._readline_side_effect"
    U.LOG_LENGTH = lambda: len(w.log)

    def run():
        with Patch(*of_module(w, "_to_stream")):
            return in_open("reset_data")(handle=h, _state=t, read_data=d, _readline_side_effect=lines)(*a, **k)
    return [h, t, d, a, k], None, [], run


def steps(name):
    def op(w):
        bad(w, 0, .03, .1)
        n, h, t, (a, k) = w.rng.randrange(1, 7), a_handle(w, .1), a_state(w), args_of(w)
        it = in_open("_iter_side_effect")(handle=h, _state=t)
        g = it() if name == "iter" else in_open("_readline_side_effect")(_iter_side_effect=it, _state=t)(*a, **k)

        def run():
            l = []
            for _ in range(n):
                try:
                    l.append(next(g))
                except StopIteration:
                    l.append(resolver_end)
                    break
            return tuple(l)
        return [n, h, t, *([] if name == "iter" else [a, k])], None, [], run
    return op


resolver_end = type("end", (), {})
op_iterSteps, op_lineSteps = steps("iter"), steps("line")


def op_seal(w):
    bad(w, 0, 0, .04)
    r = w.rng
    lacks(w) if r.random() < .4 else None
    names = ["a", "b", "é", "_mock_x"]
    names_of = lambda w: r.choice([None, *[Run2(w, {"iter": lambda w: tuple(r.choice(names) for _ in range(r.randrange(5)))})] * 5, *[tuple(r.choice(names) for _ in range(r.randrange(5)))] * 9])
    child = lambda w: r.choice([None, 5, w.some(), *[Ob(w, {"_mock_children": lambda w: r.choice([None, *[Ob(w, {"get": method})] * 20]), "_mock_new_parent": lambda w: r.choice([o, o, None, Ob(w)])})] * 12])
    o = r.choice([None, 5, *[Ob(w, {n: child for n in names})] * 30])

    def run():
        with Patch(*of_module(w, "seal", dir=names_of, isinstance=boolish)):
            return SEAL(o)
    return [o], None, [], run


def setup():
    U.OPS.clear()
    U.OPS.update({"k." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"k.createAuto": 20, "k.mockOpen": 5, "k.toStream": .3, "k.resetData": 2, "k.iterSteps": 3, "k.lineSteps": 4, "k.seal": 4, "k.exitSide": .3, "k.mustSkip": 3, "k.theMagics": 4, "k.stateInit": .3, "k.peEnter": 12, "k.peExit": 4, "k.getOriginal": 14, "k.paInner": 4, "k.paInnerA": 3, "k.paInit": 3, "k.paClass": 2, "k.patchMultiple": 3, "k.getTarget": 2, "k.getterRun": .3, "k.sentGet": 3, "k.getSig": 4, "k.setSig": 3, "k.isAsyncObj": 2, "k.copyDetails": 2, "k.kallEq": 6, "k.kallNew": 3, "k.kallText": 3, "k.listHas": 2, "k.any": .3, "k.sentModule": .1, "k.sentInit": .1, "k.formatSig": 5, "k.sigNamed": 2, "k.matcher": 3, "k.calledWith": 3, "k.anyCalled": 3, "k.hasCalls": 6, "k.anyHas": 4, "k.setupFunc": .5, "k.setupAsync": .5, "k.setAsyncSig": 3, "k.propSet": 2, "k.execCall": 6, "k.incCall": 6, "k.setParent": 4, "k.mixInit": 3, "k.passBody": .2, "k.typos": .3, "k.miNext": .3, "k.miInit": .3, "k.mockCall": .3, "k.execCoro": 6, "k.awaitedWith": 2, "k.anyAwaited": 2, "k.hasAwaits": 5, "k.amInit": 2, "k.resetAwaits": .5, "k.pdPatch": 4, "k.pdUnpatch": 2, "k.pdClass": 3, "k.pdCall": .5, "k.pdDecorate": .3, "k.pdDecorateA": .3, "k.pdEnter": .3, "k.pdExit": .3, "k.pdStart": .5, "k.pdStop": .5, "k.getMethod": .2, "k.theMethod": .2, "k.getSide": .2, "k.setMagics": 2, "k.pxInit": .3, "k.prChild": .3, "k.prSet": .3, "k.prGet": .3, "k.pxGet": .3, "k.getEvent": 3, "k.ncInit": 3, "k.specIn": 6, "k.extendSpec": 2, "k.resetMock": 6, "k.configure": 2, "k.getAttr": 8, "k.mockName": 5, "k.mockRepr": 3, "k.mockDir": 5, "k.setAttr": 8, "k.magicRun": .3, "k.delAttr": 5, "k.childMock": 6, "k.ncNew": 2})


setup()

if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(U.gen_case, U.run_python)
