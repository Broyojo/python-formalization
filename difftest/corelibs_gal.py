"""Objects/genericaliasobject.c: lean/PyLean/CoreLibs/Gal against types.GenericAlias.

A case has up to four objects of a class that logs each special method and each attribute that is asked for, with answers that the case gives or exceptions; shared lists and tuples; and a list of operations on
aliases: GenericAlias(...), Py_GenericAlias(), repr(), __parameters__, a[...], hash(), comparisons, calls, attributes, __mro_entries__(), isinstance(), issubclass(), __reduce__(), __dir__(), iter() and next().
The arguments are builtin classes, a class that has the names of a type variable, type variables of the three kinds, Unpack[Ts], None, `...`, int, str, lists and tuples and subclasses of these, functions and other aliases."""

import ctypes
import re
import types
import typing
from annotationlib import ForwardRef
from typing import ParamSpec, TypeVar, TypeVarTuple, Unpack

import common

GA = types.GenericAlias
capi = ctypes.pythonapi.Py_GenericAlias
capi.restype = ctypes.py_object
capi.argtypes = [ctypes.py_object, ctypes.py_object]


class Boom(Exception):
    pass


class MyAttr(AttributeError):
    pass


class S:
    pass


LOGGED = {"__origin__", "__args__", "__qualname__", "__module__", "__parameters__", "__typing_subst__", "__typing_prepare_subst__", "__typing_is_unpacked_typevartuple__", "__typing_unpacked_tuple_args__",
          "zz", "__bases__", "__copy__", "__deepcopy__"}


def act(a, args):
    if a[0] == "boom":
        raise Boom("call")
    return (args[0] if args else None) if a[0] == "echo" else a[1]


def called(name, n, args, kw):
    S.log.append("call %s%d (%s)" % (name, n, " ".join([enc(x, 5) for x in args] + ["%s=%s" % (k, enc(v, 5)) for k, v in kw.items()])))
    return act(S.objs[n].ret, list(args) + list(kw.values()))


class O:
    def __init__(self, n):
        self.n = n

    def __getattribute__(self, name):
        if name not in LOGGED:
            return object.__getattribute__(self, name)
        S.log.append("get o%d %s" % (self.n, name))
        a = self.attrs.get(name)
        if a is None:
            raise AttributeError(name)
        if a[0] == "boom":
            raise Boom("attr")
        return a[1]

    def __setattr__(self, name, v):
        if name != "__orig_class__":
            return object.__setattr__(self, name, v)
        S.log.append("set o%d %s %s" % (self.n, name, enc(v, 5)))
        if self.sets:
            raise {"AttributeError": AttributeError, "TypeError": TypeError, "MyAttr": MyAttr, "ValueError": ValueError}[self.sets]("set")

    def __hash__(self):
        S.log.append("hash o%d" % self.n)
        if self.h is None:
            raise Boom("hash")
        return self.h

    def __eq__(self, o):
        if not isinstance(o, O):
            return NotImplemented
        S.log.append("eq o%d o%d" % (self.n, o.n))
        if self.eq_bad:
            raise Boom("eq")
        return self.group == o.group

    def __repr__(self):
        S.log.append("repr o%d" % self.n)
        if self.clears and S.lists:
            S.lists[0].clear()
        if self.repr_bad:
            raise Boom("repr")
        return "<O%d>" % self.n

    def __call__(self, *args, **kw):
        return called("o", self.n, args, kw)

    def __getitem__(self, x):
        S.log.append("item o%d %s" % (self.n, enc(x, 5)))
        return act(self.ret, [x])

    def __dir__(self):
        S.log.append("dir o%d" % self.n)
        if self.names is None:
            raise Boom("dir")
        return self.names


class OI(O):
    def __iter__(self):
        raise AssertionError("not iterated")


class TS(tuple):
    def __iter__(self):
        S.log.append("iter")
        return iter(tuple(self[i] for i in range(len(self) - 1, -1, -1)))


class LS(list):
    def __iter__(self):
        S.log.append("iter")
        return iter([self[i] for i in range(len(self) - 1, -1, -1)])


class GS(GA):
    pass


class KP:
    """A class with the names of a type variable: it is a class all the same."""


for c in (O, OI, TS, LS, GS, KP):
    c.__module__ = "m"
O.__qualname__ = OI.__qualname__ = "O"
OI.__name__ = "O"


def F0(*args, **kw):
    return called("f", 0, args, kw)


def F1(*args, **kw):
    return called("f", 1, args, kw)


F0.__module__ = F1.__module__ = "m"
TV = [TypeVar("T0"), TypeVar("T1"), TypeVar("T2"), TypeVar("T3", default=int)]
TVT = [TypeVarTuple("Ts0"), TypeVarTuple("Ts1")]
PS = [ParamSpec("P0"), ParamSpec("P1")]
UNP = [Unpack[x] for x in TVT]
KP.__parameters__ = (TV[0],)
KP.__typing_subst__ = lambda x: 5
KP.__typing_is_unpacked_typevartuple__ = True
TYPES = {"int": int, "str": str, "NoneType": type(None), "list": list, "tuple": tuple, "dict": dict, "KP": KP, "GenericAlias": GA, "GS": GS}
FIXED = {id(v): k for k, v in TYPES.items()}
FIXED.update({id(x): p + str(i) for p, l in (("T", TV), ("Ts", TVT), ("P", PS), ("U", UNP), ("f", [F0, F1])) for i, x in enumerate(l)})
FIXED.update({id(None): "None", id(...): "...", id(NotImplemented): "NI", id(True): "True", id(False): "False", id(iter): "iter", id(next): "next"})
BARE = {"__builtins__": {}}
exec("def bare(f, x):\n    return f(x)\ndef red(x):\n    return x.__reduce__()", BARE)
COUNT = {}


def dec(x):
    t = x[0]
    if t in ("t", "l"):
        l = [dec(y) for y in x[1]]
        return (TS if x[2] else tuple)(l) if t == "t" else (LS if x[2] else list)(l)
    if t == "a":
        return S.pool[x[1] % len(S.pool)]
    if t == "last":
        return S.pool[-1]
    if t in ("i", "str"):
        return x[1]
    if t == "ty":
        return TYPES[x[1]]
    if t == "none":
        return None
    if t == "ell":
        return ...
    return {"o": S.objs, "fn": [F0, F1], "tv": TV, "tvt": TVT, "ps": PS, "unp": UNP, "L": S.lists, "P": S.tups}[t][x[1]]


def enc(x, d=6):
    if d == 0:
        return ".."
    if id(x) in FIXED:
        return FIXED[id(x)]
    t = type(x)
    if t in (GA, GS):
        return ("G" if t is GS else "A") + ("*" if x.__unpacked__ else "") + enc(x.__origin__, d - 1) + "[" + " ".join(enc(y, d - 1) for y in tuple.__iter__(x.__args__)) + "]"
    if t in (O, OI):
        return "o%d" % x.n
    if t is int:
        return "%d" % x
    if t is str:
        return "s" + x
    if t is ForwardRef:
        return "R" + x.__forward_arg__
    if t in (tuple, TS):
        return ("S" if t is TS else "") + "(" + " ".join(enc(y, d - 1) for y in tuple.__iter__(x)) + ")"
    if t in (list, LS):
        return ("S" if t is LS else "") + "[" + " ".join(enc(y, d - 1) for y in list.__iter__(x)) + "]"
    return {"generic_alias_iterator": "iterator", "builtin_function_or_method": "method", "method": "method"}[t.__name__]


def keep(x):
    if isinstance(x, GA):
        S.pool.append(x)
    elif type(x).__name__ == "generic_alias_iterator":
        S.it = x
    return enc(x)


def do(o):
    k = o[0]
    if k == "new":
        return keep(TYPES[o[1]](*[dec(x) for x in o[2]], **{n: dec(v) for n, v in o[3]}))
    if k == "next":
        return keep(next(S.it))
    if k == "ired":
        return keep(BARE["red"](S.it) if o[1] else S.it.__reduce__())
    a = dec(o[1])
    if k == "capi":
        return keep(capi(a, dec(o[2])))
    if k == "repr":
        return re.sub(r" at 0x[0-9a-f]+", "", repr(a))
    if k == "params":
        p = a.__parameters__
        assert a.__parameters__ is p
        return keep(p)
    if k == "item":
        return keep(a[dec(o[2])])
    if k == "hash":
        return str(hash(a))
    if k == "eq":
        return keep(getattr(GA, "__%s__" % o[3])(a, dec(o[2])))
    if k in ("call", "slot"):
        x = [dec(v) for v in o[2]]
        kw = {n: dec(v) for n, v in o[3]}
        return keep(a(*x, **kw) if k == "call" else GA.__call__(a, *x, **kw))
    if k == "attr":
        return keep(GA.__getattribute__(a, dec(o[2])))
    if k == "mro":
        return keep(a.__mro_entries__(()))
    if k == "inst":
        return keep(isinstance(1, a))
    if k == "sub":
        return keep(issubclass(int, a))
    if k == "red":
        return keep(BARE["red"](a) if o[2] else a.__reduce__())
    if k == "dir":
        return keep(GA.__dir__(a))
    if k == "star":
        x, = a
        return keep(x)
    if k == "iter":
        return keep(iter(a))
    raise AssertionError(k)


def gen_case(rng):
    logged = rng.random() < 0.5
    nobj = 4 if logged else 0
    nlists, ntups = 2, 2

    def leaf():
        r = rng.random()
        if logged and r < 0.4:
            return ["o", rng.randrange(nobj)]
        r = rng.random()
        if r < 0.35:
            return ["ty", rng.choice(["int", "str", "list", "NoneType", "KP", "tuple"])]
        if r < 0.7:
            return ["tv", rng.choice([0, 0, 1, 1, 2, 3])]
        return rng.choice([["none"], ["ell"], ["str", "z"], ["i", rng.choice([0, 1, -1, 5])], ["fn", rng.randrange(2)], ["tvt", rng.randrange(2)], ["ps", rng.randrange(2)], ["unp", rng.randrange(2)], ["unp", 0], ["ps", 0]])

    def val(d=2, pool=True):
        r = rng.random()
        if d and r < 0.12:
            return ["l", [val(d - 1, pool) for _ in range(rng.randrange(4))], rng.random() < 0.2]
        if d and r < 0.2:
            return ["t", [val(d - 1, pool) for _ in range(rng.randrange(4))], rng.random() < 0.2]
        if pool and r < 0.4:
            return ["a", rng.randrange(8)]
        if pool and r < 0.45:
            return [rng.choice("LP"), rng.randrange(2)]
        return leaf()

    def tup(n, f, sub=0.05):
        return ["t", [f() for _ in range(n)], rng.random() < sub]

    objs = []
    for i in range(nobj):
        at = []

        def ans(f):
            r = rng.random()
            return "boom" if r < 0.12 else f()

        def small():
            return rng.choice([["ty", "int"], ["ty", "str"], ["tv", rng.randrange(3)], ["o", rng.randrange(nobj)], ["none"], ["i", 5]])
        kind = rng.choice(["var", "var", "alias", "plain", "tuple", "named"])
        fun = ["fn", rng.randrange(2)] if rng.random() < 0.6 else ["o", rng.randrange(nobj)]
        if kind == "var":
            at.append(["__typing_subst__", ans(lambda: fun)])
            if rng.random() < 0.4:
                at.append(["__typing_prepare_subst__", ans(lambda: rng.choice([["none"], fun, fun]))])
            if rng.random() < 0.3:
                at.append(["__typing_is_unpacked_typevartuple__", ans(lambda: rng.choice([["i", 1], ["i", 1], ["i", 0], ["none"]]))])
        if kind == "alias" or rng.random() < 0.1:
            at.append(["__parameters__", ans(lambda: rng.choice([tup(rng.randrange(4), lambda: rng.choice([["tv", rng.randrange(3)], ["o", rng.randrange(nobj)], ["tvt", 0]])), tup(2, lambda: ["tv", rng.randrange(3)]), ["l", [["tv", 0]], False], ["none"]]))])
        if kind == "tuple" or rng.random() < 0.1:
            at.append(["__typing_unpacked_tuple_args__", ans(lambda: rng.choice([["none"], tup(rng.randrange(3), small, 0.3), tup(2, small, 0.3), ["t", [["ty", "int"], ["ell"]], False], ["l", [["ty", "int"]], False]]))])
        if kind == "named" or rng.random() < 0.3:
            at.append(["__qualname__", ans(lambda: rng.choice([["str", "Q%d" % i], ["str", "A.B"], ["o", rng.randrange(nobj)]]))])
            if rng.random() < 0.8:
                at.append(["__module__", ans(lambda: rng.choice([["str", "mod"], ["str", "builtins"], ["none"], ["i", 7]]))])
        if rng.random() < 0.15:
            at.append(["__origin__", ans(small)])
            if rng.random() < 0.6:
                at.append(["__args__", ans(small)])
        if rng.random() < 0.2:
            at.append(["zz", ans(small)])
        seen = {}
        for n, a in at:
            seen.setdefault(n, a)
        r = rng.random()
        ret = "boom" if r < 0.1 else "echo" if r < 0.45 else rng.choice([small, small, lambda: tup(rng.randrange(3), small, 0), lambda: ["o", rng.randrange(nobj)]])()
        names = None if rng.random() < 0.1 else sorted(rng.sample(["a", "zz", "__args__", "__class__", "__reduce__", "__doc__", "__origin__"], rng.randrange(5)))
        objs.append([[[n, a] for n, a in seen.items()], None if rng.random() < 0.1 else rng.choice([0, 1, 2, -2, 5, 2**61 - 2, ~hash((1,)), ~hash((5, 0))]), rng.randrange(2), rng.random() < 0.08, rng.random() < 0.08, rng.random() < 0.15, rng.random() < 0.25,
                     ret, rng.choice(["", "", "", "AttributeError", "TypeError", "MyAttr", "ValueError"]), names])
    lists = [[[val(1, False) for _ in range(rng.randrange(1, 4))], rng.random() < 0.15] for _ in range(nlists)]
    own = rng.random() < 0.04  # a list that has itself as an item
    if own:
        lists[1][0].append(["L", 1])
    tups = [[[val(1, False) for _ in range(rng.randrange(3))], rng.random() < 0.1] for _ in range(ntups)]

    def origin():
        r = rng.random()
        if logged and r < 0.4:
            return ["o", rng.randrange(nobj)]
        if logged and r < 0.55:
            return ["fn", rng.randrange(2)]
        if r > 0.93:
            return rng.choice([["a", rng.randrange(8)], ["tv", 0]])
        return ["ty", rng.choice(["list", "tuple", "tuple", "dict", "int", "str"])]

    def alias(pool=True):
        r = rng.random()
        if r < 0.25:
            n = rng.randrange(1, 4)
            l = [["tv", i] for i in range(n)]
            if rng.random() < 0.3:
                l.insert(rng.randrange(n + 1), rng.choice([["unp", 0], ["ps", 0]]))
            args = ["t", [["l", [x], False] if rng.random() < 0.15 else x for x in l], False]
        else:
            args = val(2, pool) if r < 0.4 else tup(rng.choice([0, 1, 1, 2, 2, 3]), lambda: val(2, pool))
        return ["new", "GS" if rng.random() < 0.12 else "GenericAlias", [origin() if pool else ["ty", rng.choice(["list", "tuple"])], args], []]
    ops = [alias(False)] + [alias() for _ in range(rng.randrange(1, 4))]

    def a():
        return ["a", rng.randrange(8)]

    def pargs():
        n = rng.choice([0, 0, 1, 2])
        return [val(1) for _ in range(n)], [[k, val(1)] for k in rng.sample(["x", "y"], rng.choice([0, 0, 1, 2]))]
    for _ in range(rng.randrange(4, 12)):
        o = rng.choice(["new", "new", "capi", "repr", "repr", "repr", "params", "params", "item", "item", "item", "item", "own", "own", "own", "hash", "eq", "eq", "call", "call", "slot", "attr", "attr", "mro", "inst", "sub", "red", "red", "dir", "star", "star", "iter"])
        if o == "new":
            if rng.random() < 0.25:
                ops.append([o, rng.choice(["GenericAlias", "GS"]), [val(1) for _ in range(rng.choice([0, 1, 2, 3]))], [["x", val(1)]] if rng.random() < 0.3 else []])
            else:
                ops.append(alias())
        elif o == "capi":
            ops.append([o, origin(), val()])
        elif o == "own":  # as many arguments as there are parameters, for an alias with parameters
            n = rng.randrange(1, 4)
            kinds = [["tv", i] for i in range(n)]
            wrap = rng.random()
            ops.append(["new", "GenericAlias", [["ty", "dict"], ["t", kinds + ([["ty", "int"]] if wrap < 0.5 else []) + ([["l", [["tv", 0]], False]] if wrap < 0.2 else []), False]], []])
            x = [rng.choice([["ty", "int"], ["ty", "str"], ["none"], ["str", "y"], ["tv", 1], ["l", [["ty", "int"]], False], a()]) for _ in range(n)]
            S_ = ["t", x, False] if n > 1 or rng.random() < 0.3 else x[0]
            ops.append(["item", ["last"], S_])
        elif o == "item":
            r = rng.random()
            ops.append([o, a(), val() if r < 0.5 else tup(rng.choice([0, 1, 1, 2, 2, 3]), val)])
        elif o == "hash":
            if logged:
                n = rng.randrange(3)
                l = [rng.choice([["i", 1], ["i", 5], ["i", 0], ["o", rng.randrange(nobj)]]) for _ in range(n)]
                ops.append(["new", "GenericAlias", [["o", rng.randrange(nobj)], ["t", l, False]], []])
            else:
                l = [rng.choice([["i", 1], ["i", 5], ["i", -1], ["l", [], False], ["t", [["i", 3]], False]]) for _ in range(rng.randrange(3))]
                ops.append(["new", "GenericAlias", [["i", rng.choice([0, 7, -1, ~hash((1,)), ~hash((5, 1))])], ["t", l, False]], []])
            ops += [[o, ["last"]]] * rng.choice([1, 1, 2])
        elif o == "eq":
            ops.append([o, a(), a() if rng.random() < 0.85 else val(1), rng.choice(["eq", "eq", "eq", "ne", "ne", "lt", "ge"])])
        elif o in ("call", "slot"):
            if logged:
                x, k = pargs()
                ops.append(["new", "GenericAlias", [["o", rng.randrange(nobj)] if rng.random() < 0.5 else ["fn", rng.randrange(2)], val(1)], []])
                ops.append([o, ["last"], x, k])
            else:
                ops.append(["new", "GenericAlias", [["ty", rng.choice(["list", "tuple", "int", "str"])], val(1)], []])
                ops.append([o, ["last"], [], []])
        elif o == "attr":
            ops.append([o, a(), rng.choice([["str", n] for n in ("__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__", "zz", "zz", "__qualname__", "__copy__", "__deepcopy__", "__bases__")] + [["i", 3]])])
        elif o == "red":
            ops.append([o, a(), rng.random() < 0.15])
        elif o == "dir":
            if logged:
                ops.append(["new", "GenericAlias", [["o", rng.randrange(nobj)], ["ty", "int"]], []])
                ops.append([o, ["last"]])
        elif o == "iter":
            ops.append([o, a()])
            for _ in range(rng.randrange(1, 4)):
                ops.append(rng.choice([["next"], ["next"], ["ired", rng.random() < 0.2]]))
        else:
            ops.append([o, a()])
    return {"mod": "corelibs", "fn": "gal.run", "objs": objs, "lists": lists, "tuples": tups, "ops": ops}


def run_python(c):
    S.log, S.pool, S.it = [], [], None
    S.objs = [(OI if o[6] else O)(i) for i, o in enumerate(c["objs"])]
    S.lists = [LS() if s else [] for _, s in c["lists"]]
    S.tups = []
    for l, s in c["tuples"]:
        S.tups.append((TS if s else tuple)([dec(x) for x in l]))
    for x, (l, s) in zip(S.lists, c["lists"]):
        x.extend([dec(y) for y in l])

    def acts(a):
        return (a, None) if isinstance(a, str) else ("val", dec(a))
    for x, o in zip(S.objs, c["objs"]):
        x.attrs = {n: acts(a) for n, a in o[0]}
        x.h, x.group, x.eq_bad, x.repr_bad, x.clears, _, x.ret, x.sets, x.names = o[1], o[2], o[3], o[4], o[5], o[6], acts(o[7]), o[8], o[9]
    if not S.objs:
        S.objs = []
    for o in c["ops"]:
        n = COUNT.setdefault(o[0], [0, 0])
        n[0] += 1
        start = len(S.log)
        try:
            t = "-> " + do(o)
            n[1] += 1
        except AssertionError:
            raise
        except RecursionError:
            t = "-> !RecursionError: deep"
            del S.log[start:]  # how often a list that has itself is looked through is a matter of the C stack
        except SystemError:
            t = "-> !SystemError: "
        except Exception as e:
            t = "-> !%s: %s" % (type(e).__name__, re.sub(r" at 0x[0-9a-f]+", "", re.sub(r"(Got .*?<function).*", r"\1", str(e))))  # typing cuts this text, which has an address, at 100 characters
        S.log.append(o[0] + " " + t)
    return {"ok": S.log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
