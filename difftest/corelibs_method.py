"""Objects/classobject.c: lean/PyLean/CoreLibs/Fnc/Meth.lean against the methods and instancemethods of the interpreter.

A case is one operation on a method or an instancemethod, whose function is a stand-in, which logs what it is asked and gives what the case says, or an object of
the interpreter. The object of a method is of a class of the case, a class, or an object of the interpreter."""

import builtins
import ctypes
import re
import types

import common

P = ctypes.pythonapi


class SubAttr(AttributeError):
    pass


class Boom(Exception):
    pass


class StrSub(str):
    pass


RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}
NAMES = ["__name__", "__qualname__", "__doc__", "foo", "__wrapped__", "f\u00e9", "__self__", "__slots__"]


def pick(*a):
    "gives nothing"


SSUB = StrSub("__sub")
REALS = {"pick": pick, "len": len, "int": int, "str.join": str.join, "ssub": SSUB, "builtins": builtins}
S = types.SimpleNamespace(log=[], tape=[], attrs={}, raised=[], xs={}, made={})


def raised(k, n):
    e = RAISES[k]("#%d" % n)
    S.raised.append(e)
    return e


def pop(f, args):
    S.log.append([f, args])
    t = S.tape.pop(0) if S.tape else ["n"]
    if t[0] == "raise":
        raise raised(t[1], t[2])
    return dec(t)


class Stand:
    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattribute__(self, name):
        n = object.__getattribute__(self, "n")
        if name not in NAMES:
            return object.__getattribute__(self, name)
        S.log.append(["get", [["x", n], name]])
        t = S.attrs.get((n, name))
        if t is None:
            raise AttributeError("?")
        if t[0] == "raise":
            raise raised(t[1], t[2])
        return dec(t)

    def __eq__(self, other):
        return pop("eq", [enc(self), enc(other)])

    __hash__ = None

    def __call__(self, /, *a, **k):
        return pop("call", [enc(self), [enc(x) for x in a], [[n, enc(v)] for n, v in k.items()]])


CLASSES = ["C", "_D", "__", "___E", "E.x", "\u00e9", "_", "F_", "L" * 300]


class Meta(type):
    def __repr__(cls):
        return "<class %d>" % KEEP[id(cls)][1]


KINDS = [Meta(n, (), {"__init__": lambda self, k: setattr(self, "k", k), "__repr__": lambda self: pop("repr", [self.k])}) for n in CLASSES]
KEEP = {id(c): ["c", i] for i, c in enumerate(KINDS)}
KEEP.update({id(v): ["r", k] for k, v in REALS.items()})
im_new = P.PyInstanceMethod_New
m_new = P.PyMethod_New
im_new.argtypes, im_new.restype = [ctypes.py_object], ctypes.py_object
m_new.argtypes, m_new.restype = [ctypes.py_object, ctypes.c_void_p], ctypes.py_object
for f in ("PyMethod_Function", "PyMethod_Self", "PyInstanceMethod_Function"):
    getattr(P, f).argtypes, getattr(P, f).restype = [ctypes.py_object], ctypes.c_void_p
InstanceMethod = type(im_new(pick))


def dec(j):
    t = j[0]
    if t == "n":
        return None
    if t in ("b", "s"):
        return j[1]
    if t == "i":
        return int(j[1])
    if t == "r":
        return REALS[j[1]]
    if t == "c":
        return KINDS[j[1]]
    if t in ("x", "y"):
        key = tuple(j)
        if key not in S.xs:
            S.xs[key] = Stand(j[1]) if t == "x" else KINDS[j[2]](j[1])
        return S.xs[key]
    key = repr(j)
    if key not in S.made:  # the same object for the same text
        me = dec(j[2]) if t == "m" else None  # held, because m_new gets its address only
        S.made[key] = m_new(dec(j[1]), id(me)) if t == "m" else im_new(dec(j[1]))
    return S.made[key]


def enc(v):
    if id(v) in KEEP:
        return KEEP[id(v)]
    t = type(v)
    if v is None or v is NotImplemented:
        return ["n"] if v is None else ["ni"]
    if v is getattr_:
        return ["got", "getattr"]
    if t in (bool, int, str):
        return {bool: ["b", v], int: ["i", str(v)], str: ["s", v]}[t]
    for k, x in S.xs.items():
        if x is v:
            return list(k)
    if t is types.MethodType:
        return ["m", enc(v.__func__), enc(v.__self__)]
    if t is InstanceMethod:
        return ["im", enc(v.__func__)]
    if t is tuple:
        return ["t", [enc(x) for x in v]]
    return ["?", t.__name__]


getattr_ = getattr


def table(T):
    """What a type has under a name: with `__get__` or without"""
    out = []
    for n in LOOK:
        d = next((c.__dict__[n] for c in T.__mro__ if n in c.__dict__), None)
        if d is not None:
            out.append([n, hasattr(type(d), "__get__")])
    return out


LOOK = ["__func__", "__self__", "__doc__", "__name__", "__qualname__", "foo", "__reduce__", "__eq__", "__new__", "__class__", "__get__", "__call__", "__wrapped__", "f\u00e9", "__slots__"]
TABLES = {T: table(T) for T in (types.MethodType, InstanceMethod)}


def real_attrs(ids):
    out = []
    for j in ids:
        for n in NAMES:
            try:
                v = getattr(dec(j), n)
                out.append([j, n, ["s", v] if type(v) is str else ["n"] if v is None else KEEP[id(v)]])
            except AttributeError as e:
                out.append([j, n, ["err", "AttributeError", str(e)]])
    return out


FUNCS = [["r", k] for k in REALS if k != "builtins"] + [["n"], ["i", "5"], ["c", 0], ["c", 3]]
REAL_ATTRS = real_attrs(FUNCS)


def ref(p):
    return ctypes.cast(p, ctypes.py_object).value


def operation(c, m, a, b, args, kw):
    o = c["op"]
    if o == "Function":
        return ref(P.PyMethod_Function(m))
    if o == "Self":
        return ref(P.PyMethod_Self(m))
    if o == "IFunction":
        return ref(P.PyInstanceMethod_Function(m))
    if o in ("call", "icall"):
        return m(*args, **kw)
    if o in ("New", "INew", "inew"):
        r = m_new(m, None if c["a"] == ["null"] else id(a)) if o == "New" else im_new(m) if o == "INew" else InstanceMethod(m)
        assert not any(r is x for x in S.made.values())
        return r
    if o == "reduce":
        if not c["nobuiltin"]:
            return m.__reduce__()
        f = m.__reduce__
        del builtins.getattr
        try:
            return f()
        finally:
            builtins.getattr = getattr_
    if o in ("doc", "idoc"):
        return type(m).__dict__["__doc__"].__get__(m, type(m))
    if o in ("attr", "iattr"):
        r = getattr(m, a)
        return r if enc(r)[0] != "?" and a not in ("__reduce__", "__eq__", "__class__", "__get__", "__call__", "__new__") else Got(a)
    if o == "repr":
        return repr(m)
    if o == "irepr":
        r = repr(m)
        assert r.endswith(" at %s>" % hex(id(m)))
        return re.sub("0x[0-9a-f]+>$", "@>", r)
    if o in ("get", "iget"):
        r = type(m).__get__(m, a, b) if c["b"] != ["null"] else type(m).__get__(m, a)
        assert o == "iget" or r is m
        return r
    return getattr(InstanceMethod, "__%s__" % c["cmp"])(m, a)


class Got:
    def __init__(self, n):
        self.n = n


def run_python(c):
    S.log, S.tape, S.raised, S.xs, S.made = [], list(c["tape"]), [], {}, {}
    S.attrs = {(j[1], n): a for j, n, a in c["attrs"] if j[0] == "x"}
    m, args, kw = dec(c["m"]), [dec(x) for x in c["args"]], {k: dec(v) for k, v in c["kw"]}
    a, b = (None if c[k] in (["null"], ["n"]) else dec(c[k]) for k in "ab")
    try:
        r = operation(c, m, a, b, args, kw)
        r = ["got", r.n] if type(r) is Got else enc(r)
    except Exception as e:
        if str(e).startswith("#") and not any(e is x for x in S.raised):
            return {"ok": ["another exception"]}
        r = ["raise", type(e).__name__, re.sub("^.*Objects/classobject.c:", "Objects/classobject.c:", str(e))]
    return {"ok": [r, S.log]}


def gen_case(rng):
    x = lambda: ["x", rng.randrange(1, 4)]
    odd = lambda: rng.choice([["n"], ["i", "5"], ["s", "a"], ["b", True], ["y", 7, 0]])
    func = lambda: x() if rng.random() < 0.75 else rng.choice(FUNCS)
    me = lambda: rng.choice([["y", rng.randrange(3), rng.randrange(len(CLASSES))]] * 5 + [["c", rng.randrange(len(CLASSES))]] * 2 + [["i", "12345"], ["n"], ["r", "int"]])
    meth = lambda: ["m", func(), me()]
    inst = lambda: ["im", func()]
    name = lambda: rng.choice(["__x", "__x", "__priv\u00e9", "__a.b", "__x_", "f", "f", "g h", "_x", "__x__", "__", "___", "____", "_____x", "", "\u00e9", "__" + "n" * 300])

    def attr():
        u = rng.random()
        if u < 0.12:
            return ["raise", rng.choice(["attr", "attr", "subattr", "boom", "boom"]), rng.randrange(9)]
        return ["s", name()] if u < 0.87 else rng.choice([["n"], ["i", "5"], ["r", "ssub"], ["r", "ssub"], ["b", False]])
    attrs = [[["x", n], k, attr()] for n in (1, 2, 3) for k in NAMES if rng.random() < 0.75]
    o = rng.choice(["Function", "Self", "call", "New", "reduce", "reduce", "reduce", "doc", "attr", "attr", "repr", "repr", "get", "INew", "IFunction", "idoc", "iattr", "iattr", "icall", "iget", "cmp", "cmp", "cmp", "irepr", "inew"])
    c = {"mod": "corelibs", "fn": "mth.op", "op": o, "attrs": attrs + [], "classes": CLASSES, "types": [["pick", "function"], ["len", "builtin_function_or_method"], ["int", "type"], ["str.join", "method_descriptor"], ["ssub", "StrSub"], ["builtins", "module"]],
         "nobuiltin": o == "reduce" and rng.random() < 0.1, "a": ["null"], "b": ["null"], "args": [], "kw": [], "cmp": "eq"}
    c["attrs"] += REAL_ATTRS
    isinst = o in ("IFunction", "idoc", "iattr", "icall", "iget", "irepr", "cmp")
    c["table"] = TABLES[InstanceMethod if isinst else types.MethodType]
    c["m"] = inst() if isinst else meth()
    if o in ("New", "INew", "inew"):
        c["m"] = func() if rng.random() < 0.85 else rng.choice([odd(), meth(), inst()])
        if o == "New" and rng.random() < 0.85:
            c["a"] = me()
    if o in ("Function", "Self", "IFunction") and rng.random() < 0.3:
        c["m"] = rng.choice([odd(), x(), meth(), inst()])
    if o in ("call", "icall"):
        c["m"][1] = x() if rng.random() < 0.97 else ["r", "pick"]
        c["args"] = [rng.choice([odd, x, me])() for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 8]))]
        c["kw"] = [[k, odd()] for k in rng.sample(["self", "k", "a b", "\u00e9"], rng.choice([0, 0, 1, 2]))]
        if c["m"][1][0] == "r":
            c["m"][1] = x()
    if o in ("attr", "iattr"):
        c["a"] = ["s", rng.choice(LOOK)]
    if o in ("get", "iget"):
        c["a"] = rng.choice([me, odd])() if rng.random() < 0.75 else ["n"]
        c["b"] = rng.choice([["null"], ["c", 1], ["r", "int"]])
        if c["a"] == ["n"]:
            c["a"], c["b"] = ["null"], ["c", 1]
    if o == "cmp":
        c["a"] = inst() if rng.random() < 0.85 else rng.choice([odd(), x(), meth()])
        if rng.random() < 0.2:
            c["a"] = c["m"]
        c["cmp"] = rng.choice(["eq", "ne", "eq", "ne", "eq", "ne", "lt", "le", "gt", "ge"])
    c["tape"] = [["raise", rng.choice(["attr", "boom"]), rng.randrange(9)] if rng.random() < 0.15 else ["b", rng.random() < 0.5] if o == "cmp" else ["s", "<me %d>" % rng.randrange(9)] if o == "repr" else odd() for _ in range(2)]
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
