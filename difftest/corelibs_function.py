"""Difftest of CoreLibs/Fnc: Objects/funcobject.c, that is classmethod, staticmethod and functions.

wr: a classmethod, a staticmethod, one of a subclass whose __setattr__ the case answers, or one of the classes StaticMethod and ClassMethod of Doc/howto/descriptor.rst,
around a stand-in or an object of the interpreter, and some operations on it. A stand-in writes each call to the log and gives or raises what is next on a tape.
"""

import ctypes
import functools
import types

import common

P = ctypes.pythonapi


class SubAttr(AttributeError):
    pass


class Boom(Exception):
    pass


C = types.SimpleNamespace()  # the case that runs; no class, which would bind a descriptor
NUL = type("NUL", (), {})()
RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}


def answer(t):
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    if t[0] == "do":
        v = dec(t[1])
        if C.c is not None and not C.inner:  # not within itself, which could go on for ever
            C.inner = True
            try:
                (classmethod if isinstance(C.c, classmethod) else staticmethod).__init__(C.c, v)
            finally:
                C.inner = False
        return v
    return dec(t)


def pop(name, args):
    C.log.append([name, args])
    return answer(C.tape.pop(0) if C.tape else ["n"])


NAMES = ("__module__", "__name__", "__qualname__", "__doc__", "__isabstractmethod__", "__annotations__", "__annotate__", "__type_params__")


class Stand:
    """A function or a value, whose methods the case answers"""
    def __init__(self, n):
        self.n = n

    def __bool__(self):
        r = pop("bool", [enc(self)])
        return type(r) is Stand or bool(r)

    def __repr__(self):
        r = pop("repr", [enc(self)])
        return r if type(r) is str else "?"

    def __call__(self, *a, **k):
        return pop("call", [enc(self), [enc(x) for x in a], enc(k)])

    def __getattribute__(self, name):
        if name in NAMES or name == "__dict__":
            C.log.append(["attr", [enc(self), name]])
            at = C.attrs.get(object.__getattribute__(self, "n"), {})
            if name not in at:
                raise AttributeError(name)
            return answer(at[name])
        return object.__getattribute__(self, name)


def setter(base):
    def f(self, name, v):
        pop("setattr", [name, enc(v)])
        base.__setattr__(self, name, v)
    return f


class CSub(classmethod):
    __setattr__ = setter(classmethod)


class SSub(staticmethod):
    __setattr__ = setter(staticmethod)


# Doc/howto/descriptor.rst
class StaticMethod:
    "Emulate PyStaticMethod_Type() in Objects/funcobject.c"

    def __init__(self, f):
        self.f = f
        functools.update_wrapper(self, f)

    def __get__(self, obj, objtype=None):
        return self.f

    def __call__(self, *args, **kwds):
        return self.f(*args, **kwds)

    @property
    def __annotations__(self):
        return self.f.__annotations__


class ClassMethod:
    "Emulate PyClassMethod_Type() in Objects/funcobject.c"

    def __init__(self, f):
        self.f = f
        functools.update_wrapper(self, f)

    def __get__(self, obj, cls=None):
        if cls is None:
            cls = type(obj)
        return types.MethodType(self.f, cls)


CLS = {c.__name__: c for c in (classmethod, staticmethod, CSub, SSub, StaticMethod, ClassMethod)}


def pick(*a: int, **k) -> int:
    "gives its first argument"
    return a[0] if a else None


def tmpl[T](x: T): pass


async def coro(): pass


class Holder:
    @property
    def ab(self): pass

    @functools.cached_property
    def cp(self): pass

    def meth(self, x: "str") -> None: "doc"


class Abs:
    __isabstractmethod__ = True
    __call__ = pick

    def __repr__(self):
        return "<abs>"


REAL = {"pick": pick, "tmpl": tmpl, "coro": coro, "len": len, "int": int, "Stand": Stand, "str": str, "bool": bool, "NoneType": type(None), "meth": Holder.meth, "bound": Holder().meth, "partial": functools.partial(pick, 1), "ab": Holder.__dict__["ab"],
        "lower": str.lower, "abs": Abs(), "five": 12345, "text": "a text", "cm": classmethod(pick), "sm": staticmethod(tmpl), "cs": classmethod(staticmethod(pick)), "nested": staticmethod(classmethod(len)), "lambda": lambda: 0, "Holder": Holder, "mod": types, "tuple": (1, 2),
        "function": types.FunctionType, "classmethod": classmethod, "staticmethod": staticmethod, "CSub": CSub, "SSub": SSub, "StaticMethod": StaticMethod, "ClassMethod": ClassMethod}
PLAIN = ["pick", "pick", "tmpl", "coro", "len", "lower", "five", "text", "lambda", "tuple"]  # with an empty __dict__ or none, for the two classes of the documentation
CALLED = {"tmpl", "coro", "len", "lower", "lambda", "int", "meth", "bound", "partial", "abs", "sm", "nested", "Holder"}  # what these do is not modelled
KEEP = {}  # id -> name; the attributes of the objects are kept alive here


def name_of(v, name):
    if type(v) in (bool, int, str) or v is None:
        return enc(v)
    if id(v) not in KEEP:
        KEEP[id(v)] = (name, v)
    return ["o", KEEP[id(v)][0]]


def describe(n):
    x, l = REAL[n], []
    for a in NAMES:
        try:
            v = getattr(x, a)
            if n == "ab" and a == "__annotations__" or getattr(x, a) is not v and type(v) not in (str, bool, int):
                continue  # a new object each time
            l.append([a, name_of(v, n + "." + a)])
        except AttributeError as e:
            l.append([a, ["err", "AttributeError", str(e)]])
    if n in PLAIN:
        l.append(["__dict__", ["kw", []] if hasattr(x, "__dict__") else ["err", "AttributeError", "no __dict__"]])
    return [n, repr(x), type(x).__name__, callable(x), l]


def dec(j):
    t = j[0]
    if t == "null":
        return NUL
    if t == "n":
        return None
    if t == "c":
        return C.c
    if t == "i":
        return int(j[1])
    if t in ("b", "s"):
        return j[1]
    if t == "x":
        return C.stands.setdefault(j[1], Stand(j[1]))
    if t == "kw":
        return {k: int(v) for k, v in j[1]}
    assert t == "o", j
    return REAL[j[1]]


def enc(v):
    if v is None:
        return ["n"]
    t = type(v)
    if t is bool or t is int:
        return (["o", "five"] if v == 12345 and t is int else ["b", v] if t is bool else ["i", str(v)])
    if v is REAL["text"]:
        return ["o", "text"]
    if t is str:
        return ["s", v]
    if t is Stand:
        return ["x", object.__getattribute__(v, "n")] if C.stands.get(object.__getattribute__(v, "n")) is v else ["another stand-in"]
    if id(v) in KEEP:
        return ["o", KEEP[id(v)][0]]
    if v is C.c or C.c is None and t in CLS.values():
        return ["c"]
    if t is types.MethodType:
        return ["bm", enc(v.__func__), enc(v.__self__)]
    if t is dict:
        return ["kw", [[k, str(x)] for k, x in v.items()]]
    return ["unknown", t.__name__]


for n_, x_ in REAL.items():
    if type(x_) not in (int, str):
        KEEP[id(x_)] = (n_, x_)
REALS = [describe(n) for n in REAL]


def result(f):
    try:
        return enc(f())
    except Exception as e:
        if (type(e) in (Boom, SubAttr) or str(e).startswith("#")) and not any(e is r for r in C.raised):
            return ["another exception", str(e)]
        return ["raise", type(e).__name__, str(e)]


P.PyObject_Call.restype, P.PyObject_Call.argtypes = ctypes.py_object, [ctypes.py_object, ctypes.py_object, ctypes.py_object]
for f_ in (P.PyClassMethod_New, P.PyStaticMethod_New):
    f_.restype, f_.argtypes = ctypes.py_object, [ctypes.py_object]


def kwargs(k):
    return {} if k is NUL else k


def op_wr(cls, o, a):
    base = classmethod if issubclass(cls, (classmethod, ClassMethod)) else staticmethod
    twin = cls in (StaticMethod, ClassMethod)
    if o == "new":
        C.c = None
        r = base.__new__(a[0], *a[1], **kwargs(a[2]))
        C.c = r
        return r
    if o == "capi":
        C.c = None
        C.c = (P.PyClassMethod_New if base is classmethod else P.PyStaticMethod_New)(a[0])
        return C.c
    if o == "init":
        return cls.__init__(C.c, *a[0]) if twin else (base.__init__(C.c, *a[0], **kwargs(a[1])))
    if o == "abstract":
        return C.c.__isabstractmethod__
    if o in ("ann", "annotate"):
        return C.c.__annotations__ if o == "ann" else C.c.__annotate__
    if o in ("setann", "setannotate"):
        n = "__annotations__" if o == "setann" else "__annotate__"
        return base.__dict__[n].__delete__(C.c) if a[0] is NUL else base.__dict__[n].__set__(C.c, a[0])
    if o == "repr":
        return repr(C.c)
    if o == "get":
        return (cls if twin else base).__get__(C.c, *[None if x is NUL else x for x in a])
    if o == "call":
        return C.c(*a[0], **kwargs(a[1]))
    assert o == "func"
    assert C.c.__func__ is C.c.__wrapped__  # the field that _PyClassMethod_GetFunc() reads, which is not exported
    return C.c.__func__


def run_wr(case):
    C.stands, C.log, C.raised, C.tape, C.c = {}, [], [], list(case["tape"]), None
    C.inner = False
    C.attrs = {n: dict(l) for n, l in case["attrs"]}
    cls, out = CLS[case["cls"]], []
    twin = cls in (StaticMethod, ClassMethod)
    if twin:
        C.c = object.__new__(cls)
    for o, *a in case["ops"]:
        a = [[dec(y) for y in x] if not x or type(x[0]) is list else dec(x) for x in a]
        out.append(result(lambda: op_wr(cls, o, a)))
        if C.c is None:
            break
    end = []
    if C.c is not None:
        d = dict(object.__getattribute__(C.c, "__dict__"))
        f = d.pop("f", NUL) if twin else C.c.__func__
        end = [["null"] if f is NUL else enc(f), [[k, enc(v)] for k, v in d.items()]]
    return {"ok": [out, C.log, end]}


def run_python(case):
    return {"fnc.wr": run_wr}[case["fn"]](case)


def gen_wr(rng):
    x = lambda: ["x", rng.choice([1, 1, 2, 3])]
    small = lambda: rng.choice([["n"], ["i", "0"], ["i", "7"], ["s", ""], ["s", "é"], ["b", True], ["b", False], x(), ["o", "int"]])
    bad = lambda: ["raise", rng.choice(["attr", "subattr", "boom", "boom"]), rng.randrange(9)]
    fn = lambda: x() if rng.random() < 0.55 else ["o", rng.choice(["pick", "pick", "tmpl", "coro", "len", "int", "meth", "bound", "partial", "ab", "lower", "abs", "five", "text", "cm", "sm", "cs", "nested", "lambda", "Holder", "mod", "tuple"])]
    cls = rng.choice(["classmethod", "staticmethod", "classmethod", "staticmethod", "CSub", "SSub", "StaticMethod", "ClassMethod"])
    twin = cls in ("StaticMethod", "ClassMethod")

    def attrs():
        p = rng.choice([0.3, 0.9, 0.9])
        q = rng.choice([0, 0, 0.15])
        l = []
        for a in NAMES:
            if rng.random() < p:
                l.append([a, bad() if rng.random() < q else ["do", ["x", rng.randrange(1, 4)]] if rng.random() < q / 3 and not twin else small()])
        if rng.random() < 0.6:
            l.append(["__dict__", bad() if rng.random() < q else ["kw", [[k, str(rng.randrange(9))] for k in rng.sample(["u", "__name__", "w", "é"], rng.randrange(3))]] if rng.random() < 0.95 else ["n"]])
        return l
    kw = lambda: rng.choice([["null"]] * 6 + [["kw", []], ["kw", [["function", "1"]]], ["kw", [["a", "1"], ["b", "2"]]]])
    args = lambda: [fn()] if rng.random() < 0.88 else [fn() for _ in range(rng.choice([0, 0, 2, 3]))]
    f0 = fn()
    if twin and f0[0] == "o":
        f0 = ["o", rng.choice(PLAIN)]
    if twin:
        ops = [["init", [f0]]]
    elif rng.random() < 0.25:
        cls = rng.choice(["classmethod", "staticmethod"])
        ops = [["capi", f0]]
    else:
        a = [f0] if rng.random() < 0.93 else args()
        f0 = (a or [f0])[0]
        ops = [["new", ["o", cls], a, kw() if rng.random() < 0.3 else ["null"]]]
        if rng.random() < 0.3:
            ops.append(["init", a, ["null"]])
    static = cls in ("staticmethod", "SSub", "StaticMethod")

    def op():
        o = rng.choice(["get", "get"] + ["call", "call"] * (static and f0[1] not in CALLED) + (["ann"] * (cls == "StaticMethod") if twin else ["abstract", "ann", "ann", "annotate", "annotate", "setann", "setannotate", "repr", "func", "init"]))
        if o == "get":
            obj = rng.choice([["n"], ["i", "7"], ["s", "a"], x()])
            typ = rng.choice([["n"], ["o", "int"], ["o", "Holder"], ["i", "3"]])
            return [o, obj, ["o", "int"] if obj == typ == ["n"] else typ] if twin else [o, ["null"] if obj == ["n"] else obj, ["o", "int"] if obj == typ == ["n"] else ["null"] if typ == ["n"] else typ]
        if o == "call":
            return [o, [small() for _ in range(rng.randrange(4))], rng.choice([["null"], ["null"], ["kw", [["k", "3"]]], ["kw", [["é", "3"], ["a", "0"]]]])]
        if o in ("setann", "setannotate"):
            return [o, ["null"] if rng.random() < 0.35 else small()]
        if o == "init" and static and any(x[0] == "call" for x in ops):
            return ["repr"]
        if o == "init":
            return [o, args(), kw()]
        return [o]
    for _ in range(rng.choice([1, 2, 3, 4])):
        ops.append(op())
        if ops[-1][0] == "init":
            f0 = ["o", "len"]  # no call behind it
    return {"mod": "corelibs", "fn": "fnc.wr", "cls": cls, "attrs": [[n, attrs()] for n in (1, 2, 3)], "reals": REALS, "ops": ops, "tape": [small() if rng.random() < 0.93 else bad() if rng.random() < 0.7 or twin else ["do", ["x", rng.randrange(1, 4)]] for _ in range(6)]}


def gen_case(rng):
    return gen_wr(rng)


if __name__ == "__main__":
    common.main(gen_case, run_python)
