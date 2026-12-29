"""Differential test of the sentinels and of the helpers for kinds and signatures of Lib/unittest/mock.py.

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


class Sent(M._SentinelObject):
    """It is known by the moment at which it is made"""

    def __init__(self, name):
        BORN[id(self)] = len(self.w.log), self
        super().__init__(name)


def val(x):
    if type(x) is Sent:
        return {"d": [{"i": BORN[id(x)][0]}, {"i": 0}, [{"m": "_SentinelObject"}, val(x.name)]]}
    if type(x) is types.FunctionType and x.__name__ == "checksig":
        return [{"m": x.__qualname__}, val(U.closure(x)["sig"])]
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
        x = self_(w, M._SentinelObject, {"name": lambda w: w.rng.choice([w.some(), w.some(), w.some(), (), ("a",), (w.some(),), ("a", w.some()), (None, 1, Ob(w)), lis(w)])}, missing=.05)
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


for n in ("isinstance", "issubclass", "type"):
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


def defaulted(name, args, outside, patches=lambda w: []):
    def op(w):
        bad(w, 0, .05, .2)
        a = args(w)
        left, f = given(w, "instance")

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
        context[re.match(r"def (.*?)\(\*args", src)[1]] = w.call("exec", (src, dict(context)))
    return [(M, "exec", run)]


op_setSig = defaulted("_set_signature", lambda w: [w.some(), w.rng.choice([None, 5, *[Ob(w, {"__name__": word})] * 15])], {"isinstance": boolish, "_get_signature_object": pair, "_copy_func_details": None, "_setup_func": None}, executing)


def checking(name, args):
    def op(w):
        bad(w, 0, .1)
        got, sig, first = [], w.rng.choice([w.some(), *[Ob(w, {"bind": method})] * 9]), name == "_check_signature"
        t, k = args_of(w)
        f = types.SimpleNamespace(__name__="f")
        with Patch((M, "_get_signature_object", lambda *a: (f, sig)), (M, "_copy_func_details", lambda f, g: got.append(g)), (M, "_setup_func", lambda *a: None)):
            getattr(M, name)(*args(f))
        return [sig, t, k], None, [], lambda: got[0](*[object()] * first, *t, **k)
    return op


op_checksigA = checking("_check_signature", lambda f: (f, type("K", (), {})(), False))
op_checksigB = checking("_set_signature", lambda f: (None, f))


def setup():
    U.OPS.clear()
    U.OPS.update({"k." + n[3:]: f for n, f in list(globals().items()) if n.startswith("op_") and f})
    U.WEIGHTS.clear()
    U.WEIGHTS.update({"k.sentGet": 3, "k.getSig": 4, "k.setSig": 3, "k.isAsyncObj": 2, "k.copyDetails": 2, "k.sentModule": .1, "k.sentInit": .1})


setup()

if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(U.gen_case, U.run_python)
