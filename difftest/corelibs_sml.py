"""Objects/cellobject.c, reversed of Objects/enumobject.c and Objects/namespaceobject.c: lean/PyLean/CoreLibs/Sml against types.CellType, reversed and types.SimpleNamespace.

A case has up to three objects that log their special methods, with answers or exceptions that the case gives, and operations. Cells, reversed objects and namespaces that an operation makes are inputs of later ones. PyCell_Get(), PyCell_Set(), _PyNamespace_New(),
reversed's vectorcall and calls with a dict of keywords are made through ctypes. An object can use the first reversed object up, or set its state, while that one asks it for an item; one can empty the first namespace while its repr() is made."""

import ctypes
import re
import types

import common

P = ctypes.pythonapi
O_, VP = ctypes.py_object, ctypes.c_void_p
SN = types.SimpleNamespace


def cfun(name, res, *args):
    return ctypes.PYFUNCTYPE(res, *args)((name, P))


cell_get = cfun("PyCell_Get", O_, O_)
cell_set = cfun("PyCell_Set", ctypes.c_int, O_, O_)
cell_set0 = cfun("PyCell_Set", ctypes.c_int, O_, VP)
ns_make = cfun("_PyNamespace_New", O_, O_)
ns_make0 = cfun("_PyNamespace_New", O_, VP)
call = cfun("PyObject_Call", O_, O_, O_, O_)
call0 = cfun("PyObject_Call", O_, O_, O_, VP)
vector = cfun("PyObject_Vectorcall", O_, O_, VP, ctypes.c_size_t, O_)
vector0 = cfun("PyObject_Vectorcall", O_, O_, VP, ctypes.c_size_t, VP)


class Boom(Exception):
    pass


class SubIndex(IndexError):
    pass


EXC = {"Boom": Boom, "IndexError": IndexError, "StopIteration": StopIteration, "SubIndex": SubIndex, "TypeError": TypeError}


class S:
    pass


class DS(dict):
    pass


class R(reversed):
    pass


class NX(SN):
    pass


class NZ(SN):
    def __new__(cls):
        return 3


class NB(SN):
    def __init__(self):
        raise Boom("init")


# A namespace of these two is made by a class of the same name without the method, so that only the call of the type that __replace__() makes goes to it.
TWIN = {n: type(n, (SN,), {}) for n in ("NZ", "NB")}


LONG = "N" * 210
BIG = "a" + "é" * 120
NL = type(LONG, (SN,), {})
Big = type(BIG, (), {"__repr__": lambda self: "<big>"})
for c in (DS, R, NX, NZ, NB, NL, Big):
    c.__module__ = "m"
big = Big()
NS = {"types.SimpleNamespace": SN, "NX": NX, LONG: NL, "NZ": NZ, "NB": NB}
RV = {"reversed": reversed, "R": R}


def act(a, w):
    if isinstance(a, str):
        raise EXC[a](w)
    return dec(a)


def dec(j):
    k = j[0]
    if k in ("cell", "rev", "ns"):
        l = getattr(S, k)
        return l[j[1] % len(l)] if l else None
    if k in ("i", "b", "str"):
        return j[1]
    if k == "o":
        return S.objs[j[1]]
    if k == "t":
        return tuple([dec(x) for x in j[1]])
    if k == "l":
        return [(dec(a), dec(b)) for a, b in j[1]]
    if k == "d":
        return (DS if j[2] else dict)([(dec(a), dec(b)) for a, b in j[1]])
    return {"none": None, "big": big}[k]


def obj(n, spec):
    items, back, re_, rep, clears, group, eq = spec

    def item(self, i):
        S.log.append("item o%d %d" % (n, i))
        if re_ and re_[0] == i and n not in S.fired and S.rev:
            S.fired.append(n)
            if re_[1]:
                for _ in S.rev[0]:
                    pass
            else:
                S.rev[0].__setstate__(1)
        if i < len(items):
            return act(items[i], "item")
        raise IndexError("item")

    def length(self):
        S.log.append("len o%d" % n)
        if S.lens[n] is None:
            raise Boom("len")
        return S.lens[n]

    def rev(self):
        S.log.append("reversed o%d" % n)
        return act(back, "reversed")

    def repr_(self):
        S.log.append("repr o%d" % n)
        if clears and S.ns:
            S.ns[0].__dict__.clear()
        act(rep, "repr")
        return "<O%d>" % n

    def cmp(sym):
        def f(self, other):
            if not hasattr(type(other), "number"):
                return NotImplemented
            S.log.append("cmp o%d %s o%d" % (n, sym, type(other).number))
            v = act(eq, "cmp")
            return group == type(other).group if sym == "==" else v
        return f
    d = {"__repr__": repr_, "number": n, "group": group, "__module__": "m", "__len__": length, "__hash__": None}
    d.update(zip(("__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__"), map(cmp, ("<", "<=", "==", "!=", ">", ">="))))
    if items is not None:
        d["__getitem__"] = item
    if back is not None:
        d["__reversed__"] = None if back == ["none"] else rev
    return type("O", (), d)()


def enc(x):
    for k in ("cell", "rev", "ns"):
        for i, y in enumerate(getattr(S, k)):
            if y is x:
                return "%s%d" % (k, i)
            if k == "ns" and y.__dict__ is x:
                return "dict of ns%d" % i
    for i, y in enumerate(S.objs):
        if y is x:
            return "o%d" % i
    for k, l in (("cell", (types.CellType,)), ("rev", (reversed,)), ("ns", (SN,))):
        if isinstance(x, l):  # a new object
            getattr(S, k).append(x)
            return "%s%d" % (k, len(getattr(S, k)) - 1)
    if x is big:
        return "big"
    if x is None or x is NotImplemented or type(x) in (bool, int):
        return repr(x)
    if type(x) is str:
        return "'%s'" % x
    if type(x) is tuple:
        return "(%s)" % ", ".join([enc(y) for y in x])
    if isinstance(x, type):
        return "type %s" % {v: k for k, v in (NS | RV).items()}[x]
    raise AssertionError(x)


def null(f, *a):
    try:
        return enc(f(*a))
    except ValueError as e:
        if str(e) != "PyObject is NULL":
            raise
        return "null"


def kcall(f, a, k):
    a = tuple([dec(x) for x in a])
    return call0(f, a, None) if k is None else call(f, a, dec(k))


def do(o):
    k, a = o[0], o[1:]
    if k == "cell":
        return enc(types.CellType(*([] if a[0] is None else [dec(a[0])])))
    if k == "cget":
        return null(cell_get, dec(a[0]))
    if k == "cset":
        c = dec(a[0])
        cell_set0(c, None) if a[1] is None else cell_set(c, dec(a[1]))
        return "done"
    if k == "crepr":
        return re.sub("0x[0-9a-f]+", "@", repr(dec(a[0])))
    if k == "ccmp":
        return enc(getattr(types.CellType, "__%s__" % a[2])(dec(a[0]), dec(a[1])))
    if k == "contents":
        return enc(dec(a[0]).cell_contents)
    if k == "put":
        c = dec(a[0])
        if a[1] is None:
            del c.cell_contents
        else:
            c.cell_contents = dec(a[1])
        return "done"
    if k == "reversed":
        return enc(RV[a[0]](dec(a[1])))
    if k == "vector":
        l = [dec(x) for x in a[0]]
        arr = (O_ * (len(l) + 1))(None, *l)
        p = ctypes.addressof(arr) + ctypes.sizeof(VP)
        n = a[1] | (1 << 63 if a[2] else 0)
        return enc(vector0(reversed, p, n, None) if a[3] is None else vector(reversed, p, n, tuple(a[3])))
    if k == "next":
        try:
            return enc(next(dec(a[0])))
        except StopIteration:
            return "null"
    if k == "hint":
        return enc(dec(a[0]).__length_hint__())
    if k == "rred":
        return enc(dec(a[0]).__reduce__())
    if k == "rset":
        return enc(dec(a[0]).__setstate__(dec(a[1])))
    if k == "len":
        S.lens[a[0]] = a[1]
        return "done"
    if k == "new":
        x = kcall(TWIN.get(a[0], NS[a[0]]), a[1], a[2])
        if a[0] in TWIN:
            x.__class__ = NS[a[0]]
        return enc(x)
    if k == "init":
        kcall(SN.__init__.__get__(dec(a[0])), a[1], a[2])
        return "done"
    if k == "nmake":
        return enc(ns_make0(None) if a[0] is None else ns_make(dec(a[0])))
    if k == "nrepr":
        return re.sub("0x[0-9a-f]+", "@", repr(dec(a[0])))
    if k == "ncmp":
        return enc(getattr(SN, "__%s__" % a[2])(dec(a[0]), dec(a[1])))
    if k == "nred":
        return enc(dec(a[0]).__reduce__())
    if k == "repl":
        return enc(kcall(dec(a[0]).__replace__, a[1], a[2]))
    if k == "nset":
        dec(a[0]).__dict__[dec(a[1])] = dec(a[2])
        return "done"
    if k == "show":
        return ", ".join(["%s: %s" % (enc(x), enc(y)) for x, y in dec(a[0]).__dict__.items()])
    raise AssertionError(k)


COUNT = {}
CMP = ["eq", "eq", "ne", "lt", "le", "gt", "ge"]
INTS = [0, 1, -1, 2, 3, 5, -2, -3, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**70, 10**30]


def gen_case(rng):
    n = rng.randrange(0, 4)
    count = {"cell": 0, "rev": 0, "ns": 0}

    def scalar():
        r = rng.random()
        if r < 0.45:
            return ["i", rng.choice([0, 1, 2, 3, -1, 7, 2**70])]
        if r < 0.6:
            return ["str", rng.choice(["", "a", "b", "xyz", "é"])]
        return ["none"] if r < 0.75 else ["b", rng.random() < 0.5] if r < 0.95 else ["big"]

    def value():
        r = rng.random()
        if n and r < 0.3:
            return ["o", rng.randrange(n)]
        for k in ("cell", "ns"):
            if count[k] and rng.random() < 0.12:
                return [k, rng.randrange(count[k])]
        return scalar()

    def act_(p):
        return rng.choice(["Boom", "IndexError", "StopIteration", "SubIndex", "TypeError"]) if rng.random() < p else scalar()
    objs = []
    for _ in range(n):
        items = None if rng.random() < 0.12 else [act_(0.1) for _ in range(rng.randrange(0, 5))]
        back = None if rng.random() < 0.75 else ["none"] if rng.random() < 0.3 else act_(0.3)
        re_ = [rng.randrange(0, 4), rng.random() < 0.6] if rng.random() < 0.3 else None
        objs.append([items, back, re_, "Boom" if rng.random() < 0.1 else ["i", 0], rng.random() < 0.1, rng.randrange(2), "Boom" if rng.random() < 0.1 else scalar()])
    lens = [None if rng.random() < 0.05 else rng.choice([0, 1, 2, 5]) if o[0] is None or rng.random() < 0.2 else len(o[0]) for o in objs]

    def key(p):
        return ["i", rng.randrange(3)] if rng.random() < p else ["str", rng.choice(["a", "b", "c", "a", "b", "", "self", "é"])]

    def pairs(p):
        return [[key(p), value()] for _ in range(rng.randrange(0, 4))]

    def kwds(p=0.03):
        return None if rng.random() < 0.3 else ["d", pairs(p), False]

    def args():
        r = rng.random()
        if r < 0.4:
            return []
        if r < 0.92:
            q = rng.random()
            p = 0.05
            return [["d", pairs(p), False] if q < 0.4 else ["d", pairs(p), True] if q < 0.6 else ["l", pairs(p)] if q < 0.85 else ["t", []] if q < 0.9 else rng.choice([["i", 3], ["none"], ["big"]])]
        return [scalar() for _ in range(rng.randrange(2, 4))]

    def target():
        r = rng.random()
        if n and r < 0.65:
            return ["o", rng.randrange(n)]
        if r < 0.85:
            return ["t", [scalar() for _ in range(rng.randrange(0, 4))]]
        return ["str", rng.choice(["", "abc", "é"])] if r < 0.93 else rng.choice([["i", 3], ["none"], ["big"]])
    ops = []
    focus = rng.choice(["cell", "rev", "ns"])
    for i in range(rng.randrange(4, 14)):
        k = focus if i == 0 or rng.random() < 0.75 else rng.choice(["cell", "rev", "ns"])
        r = rng.random()
        x = [k, rng.randrange(12)]
        if not count[k] or r < 0.2:
            if k == "cell":
                ops.append(["cell", None if rng.random() < 0.3 else value()])
            elif k == "rev":
                # reversed() of an object with a __reversed__ or with an error makes no reversed object
                if not count[k]:
                    ops.append(["reversed", "reversed", ["t", [scalar(), scalar()]]] if not n or rng.random() < 0.3 or objs[0][0] is None or objs[0][1] is not None or lens[0] is None else ["reversed", "reversed", ["o", 0]])
                elif rng.random() < 0.6:
                    ops.append(["reversed", rng.choice(["reversed", "reversed", "R"]), target()])
                else:
                    m = 1 if rng.random() < 0.8 else rng.choice([0, 2, 3])
                    kw = None if rng.random() < 0.6 else [] if rng.random() < 0.6 else ["x"]
                    ops.append(["vector", [target() for _ in range(m + len(kw or []))], m, rng.random() < 0.5, kw])
            else:
                t = rng.choice(["types.SimpleNamespace"] * 4 + ["NX", "NX", LONG, "NZ", "NB"])
                ops.append(["new", t, [], None] if not count[k] and rng.random() < 0.2 else ["nmake", kwds()] if not count[k] or rng.random() < 0.15 else ["new", t, args(), kwds()])
            count[k] += 1
        elif k == "cell":
            other = ["cell", rng.randrange(12)] if rng.random() < 0.9 else value()
            nocell = other if rng.random() < 0.15 else x
            v = None if rng.random() < 0.3 else value()
            ops.append(rng.choice([["cget", nocell], ["cset", nocell, v], ["crepr", x], ["ccmp", x, other, rng.choice(CMP)], ["ccmp", x, other, rng.choice(CMP)], ["contents", x], ["put", x, v]]))
        elif k == "rev":
            if rng.random() < 0.3:
                x = ["rev", 0]
            state = ["i", rng.choice(INTS)] if rng.random() < 0.85 else value()
            q = rng.random()
            if q < 0.12 and n:
                j = rng.randrange(n)
                ops.append(["len", j, rng.choice([None, 0, 1, 2, 3, 5])])
            else:
                ops.append(rng.choice([["next", x], ["next", x], ["next", x], ["hint", x], ["rred", x], ["rset", x, state]]))
        else:
            other = ["ns", rng.randrange(12)] if rng.random() < 0.9 else value()
            ops.append(rng.choice([["init", x, args(), kwds()], ["nrepr", x], ["nrepr", x], ["ncmp", x, other, rng.choice(CMP)], ["ncmp", x, other, rng.choice(["eq", "ne"])], ["nred", x], ["repl", x, [scalar()] if rng.random() < 0.1 else [], kwds(0.15)],
                                   ["repl", x, [], kwds(0.15)], ["nset", x, key(0.2), value()], ["show", x], ["show", x]]))
    return {"mod": "corelibs", "fn": "sml.run", "objs": objs, "lens": lens, "ops": ops}


def run_python(c):
    S.log, S.cell, S.rev, S.ns, S.fired, S.lens = [], [], [], [], [], list(c["lens"])
    S.objs = []
    S.objs = [obj(i, o) for i, o in enumerate(c["objs"])]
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
            t = "-> !RecursionError"
            del S.log[start:]
        except Exception as e:
            t = "-> !%s: %s" % (type(e).__name__, e)
        S.log.append(o[0] + " " + t)
    return {"ok": S.log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
