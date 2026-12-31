"""Objects/unionobject.c: lean/PyLean/CoreLibs/Uni against typing.Union.

A case has either up to four classes with a metaclass whose hash() and == log their call and can raise, or builtin classes, None, list[...], type variables, str, int, dict and tuples, and a list of
operations: | of classes, | of unions, | as a program writes it with a union on one side, the same members in two orders, Union[...], hash(), ==, repr(), the attributes, u[...] and __mro_entries__(). A union is told by the number of its making."""

import sys
import types
import typing
from typing import ForwardRef, TypeVar, Union

import common


class Boom(Exception):
    pass


class S:
    pass


class M(type):
    def __hash__(cls):
        c = S.cls[cls.i]
        n = S.hashes[cls.i]
        S.hashes[cls.i] += 1
        S.log.append("hash k%d" % cls.i)
        if c[1] or n in c[2]:
            raise Boom("hash")
        return c[0]

    def __eq__(cls, o):
        S.log.append("eq k%d k%d" % (cls.i, o.i))
        if S.cls[cls.i][4]:
            raise Boom("eq")
        return S.cls[cls.i][3] == S.cls[o.i][3]

    def __getattribute__(cls, name):
        if name != "__qualname__":
            return type.__getattribute__(cls, name)
        S.log.append("name k%d" % cls.i)
        if S.cls[cls.i][5]:
            raise Boom("name")
        return "K%d" % cls.i


KS = [M("K%d" % i, (), {"i": i, "__module__": "m"}) for i in range(4)]
TV = [TypeVar("T%d" % i) for i in range(3)]
SEN = sentinel("SEN")  # noqa: F821
NS = {"__name__": "m"}
exec("type TA = int", NS)
TA = NS["TA"]


class NT:
    def __repr__(self):
        return "NT(1)"


NT1 = NT()
TYPES = {"int": int, "str": str, "NoneType": type(None), "typing.Union": Union, "list": list, "bool": bool}
NAMES = {id(v): k for k, v in TYPES.items()}
COUNT = {}


class Skip(Exception):
    pass


def dec(x):
    t = x[0]
    if t == "u":
        if not S.us:
            raise Skip
        return S.us[x[1] % len(S.us)]
    if t == "ul":  # the last one that was made
        if not S.us:
            raise Skip
        return S.us[-1]
    if t == "up":  # the one before it
        if not S.us:
            raise Skip
        return S.us[max(len(S.us) - 2, 0)]
    if t == "none":
        return None
    if t == "ty":
        return TYPES[x[1]]
    if t == "k":
        return KS[x[1]]
    if t == "ga":
        return list[dec(x[1])]
    if t == "d":
        return {x[1]: 0}
    if t == "tv":
        return TV[x[1]]
    if t in ("str", "i"):
        return x[1]
    if t == "it":
        return tuple(x[1])
    return {"sen": SEN, "ta": TA, "nt": NT1}[t]


def enc(x):
    if x is None:
        return "None"
    if x is NotImplemented:
        return "NI"
    if id(x) in NAMES:
        return NAMES[id(x)]
    t = type(x)
    if t is M:
        return "k%d" % x.i
    if t is Union:
        n = next((i for i, u in enumerate(S.us) if u is x), None)
        if n is None:
            n = len(S.us)
            S.us.append(x)
        return "U%d" % n
    if t is types.GenericAlias:
        assert x.__origin__ is list
        return "list[%s]" % enc(x.__args__[0])
    if t is dict:
        return "d%d" % next(iter(x))
    if t is TypeVar:
        return x.__name__
    if t is ForwardRef:
        return "F" + x.__forward_arg__
    if t is str:
        return "s" + x
    if t is bool:
        return "true" if x else "false"
    if t is int:
        return "%d" % x
    if t is tuple:
        return "(" + " ".join(map(enc, x)) + ")"
    return "sen" if x is SEN else "ta" if x is TA else "nt" if x is NT1 else "?"


def do(o):
    k = o[0]
    if k in ("get", "item"):
        l = [dec(x) for x in o[-2]]
        x = tuple(l) if o[-1] else l[0]
        return enc(Union[x]) if k == "get" else enc(dec(o[1])[x])
    a = dec(o[1])
    if k == "or":
        b = dec(o[2])
        if isinstance(a, type):
            return enc(type.__or__(a, b))
        if type(a) in (types.GenericAlias, type(SEN), type(TA)):
            return enc(type(a).__or__(a, b))
        if isinstance(b, type):
            return enc(type.__ror__(b, a))
        if type(b) in (types.GenericAlias, type(SEN), type(TA)):
            return enc(type(b).__ror__(b, a))
        raise AssertionError(o)
    if k == "bar":
        return enc(a | dec(o[2]))
    if k == "uor":
        b = dec(o[2])
        return enc(Union.__or__(a, b) if type(a) is Union else Union.__ror__(b, a))
    if k == "hash":
        h = hash(a)
        n = len(S.log), list(S.hashes)
        try:
            fs = frozenset(a.__args__)
        except Boom:
            fs = None
        except AssertionError:
            raise
        del S.log[n[0]:]
        S.hashes[:] = n[1]
        assert fs is None or len(fs) != len(a.__args__) or h == hash(fs)
        return "ok"
    if k == "eq":
        return enc(getattr(Union, "__%s__" % o[3])(a, dec(o[2])))
    if k == "repr":
        return repr(a)
    if k == "params":
        assert a.__parameters__ is a.__parameters__
        return enc(a.__parameters__)
    if k == "args":
        assert a.__args__ is a.__args__
        return enc(a.__args__)
    if k == "name":
        assert a.__name__ == a.__qualname__
        return enc(a.__name__)
    if k == "origin":
        return enc(a.__origin__)
    if k == "attr":
        return enc(type(a).__getattribute__(a, dec(o[2])))
    if k == "mro":
        return enc(a.__mro_entries__(()))
    raise AssertionError(k)


def gen_case(rng):
    cls = []
    logged = rng.random() < 0.5
    how = rng.choice([1, 2]) if not logged and rng.random() < 0.1 else 0
    for i in range(4):
        cls.append([rng.choice([0, 1, 1, 6]), rng.random() < 0.3, rng.sample(range(8), 2) if rng.random() < 0.15 else [], rng.randrange(3) if rng.random() < 0.7 else i, rng.random() < 0.06, rng.random() < 0.06])

    def ok():
        """an argument that is a type"""
        if logged:
            return ["k", rng.randrange(4)]
        r = rng.random()
        if r < 0.45:
            return ["ty", rng.choice(["int", "str", "list", "bool", "NoneType"])]
        if r < 0.55:
            return ["none"]
        if r < 0.85:
            return ["ga", rng.choice([["ty", "int"], ["tv", rng.randrange(3)], ["d", rng.randrange(2)], ["ga", ["tv", rng.randrange(3)]]])]
        return [rng.choice(["sen", "ta"])]

    def any_():
        r = rng.random()
        if r < 0.65:
            return ok()
        if r < 0.75:
            return ["u", rng.randrange(8)]
        if logged:
            return ok()
        return rng.choice([["tv", rng.randrange(3)], ["tv", rng.randrange(3)], ["str", "x"], ["str", "y"], ["d", 1], ["d", 2], ["i", 5], ["it", rng.choice([[], [1], [1, 2]])], ["nt"], ["ty", "typing.Union"]])

    def u():
        return ["u", rng.randrange(8)]
    ops = [["or", ["ga", ["tv", 1]] if not logged and rng.random() < 0.3 else ["k", rng.randrange(4)] if logged else ["ty", "int"], ok()] if rng.random() < 0.4 else ["get", [any_() for _ in range(rng.randrange(1, 5))], True] for _ in range(rng.randrange(2, 5))]
    for _ in range(rng.randrange(3, 14)):
        o = rng.choice(["or", "or", "uor", "uor", "bar", "bar", "perm", "perm", "get", "get", "hash", "eq", "eq", "eq", "repr", "params", "item", "item", "args", "args", "name", "origin", "attr", "mro"])
        if o == "or":
            a, b = (ok() if rng.random() < 0.7 else any_()), any_()
            if a[0] not in ("ty", "k", "ga", "sen", "ta") and b[0] not in ("ty", "k", "ga", "sen", "ta"):
                continue
            ops.append([o, a, b])
        elif o == "uor":
            ops.append([o, u(), any_()] if rng.random() < 0.5 else [o, any_(), u()])
        elif o == "bar":
            b = any_()
            ops.append([o, u(), b] if rng.random() < 0.5 or b[0] == "tv" else [o, b, u()])
        elif o == "perm":  # the same members in another order, one of them twice
            l = [any_() for _ in range(rng.randrange(2, 5))]
            m = l + [rng.choice(l)]
            rng.shuffle(m)
            ops += [["get", l, True], ["get", m, True], ["eq", ["ul"], ["up"], rng.choice(["eq", "ne"])], ["hash", ["ul"]]]
        elif o == "get":
            t = rng.random() < 0.8
            ops.append([o, [any_() for _ in range(rng.choice([0, 1, 2, 2, 3, 4]) if t else 1)], t])
        elif o == "eq":
            ops.append([o, u(), u() if rng.random() < 0.85 else any_(), rng.choice(["eq", "eq", "eq", "ne", "ne", "lt", "ge"])])
        elif o == "item":
            if not logged and rng.random() < 0.6:  # a union with n parameters, and as many arguments
                n = rng.randrange(1, 4)
                ops.append(["get", [["ga", ["tv", i]] if rng.random() < 0.5 else ["tv", i] for i in range(n)] + [["ty", "int"]], True])
                ops.append([o, ["ul"], [rng.choice([["ty", "int"], ["ty", "str"], ["none"], ["str", "z"], ["tv", 0], ["ga", ["ty", "int"]], ["d", 1]]) for _ in range(n)], n > 1 or rng.random() < 0.3])
                continue
            n = rng.choice([1, 1, 1, 2, 2, 3])
            ops.append([o, u(), [rng.choice([["ty", "int"], ["ty", "str"], ["none"], ["str", "z"], ["tv", 0], ["it", [3]], ["d", 1]]) for _ in range(n)], n > 1 or rng.random() < 0.3])
        elif o == "attr":
            ops.append([o, u(), rng.choice([["str", "__module__"], ["str", "__module__"], ["str", "__args__"], ["str", "zz"], ["i", 3]])])
        else:
            ops.append([o, u()])
    if logged:
        ops = [o for o in ops if o[0] not in ("item",) or rng.random() < 0.3]
    if how:  # u[...] calls other functions of typing too, which are not those of this file
        ops = [o for o in ops if o[0] != "item"]
    return {"mod": "corelibs", "fn": "uni.run", "classes": cls, "how": how, "ops": ops}


CHECK = typing._type_check


def run_python(c):
    S.cls, S.log, S.us, S.hashes = c["classes"], [], [], [0] * 4
    if c["how"] == 1:
        sys.modules["typing"] = None
    elif c["how"] == 2:
        del typing._type_check
    try:
        for o in c["ops"]:
            n = COUNT.setdefault(o[0], [0, 0])
            n[0] += 1
            try:
                t = "-> " + do(o)
                n[1] += 1
            except Skip:
                t = "skip"
                n[0] -= 1
            except AssertionError:
                raise
            except Exception as e:
                t = "-> !%s: %s" % (type(e).__name__, e)
            S.log.append(o[0] + " " + t)
    finally:
        sys.modules["typing"] = typing
        typing._type_check = CHECK
    return {"ok": S.log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
