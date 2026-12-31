"""Difftest of CoreLibs/Fnc: Objects/funcobject.c, that is classmethod, staticmethod and functions.

wr: a classmethod, a staticmethod, one of a subclass whose __setattr__ the case answers, or one of the classes StaticMethod and ClassMethod of Doc/howto/descriptor.rst,
around a stand-in or an object of the interpreter, and some operations on it. fn: functions whose fields the case gives, up to 8 watchers, and some operations: the
attributes, the C API, new functions (corelibs_function_shim.c is compiled for this). A stand-in writes each call to the log and gives or raises what is next on a tape.
"""

import collections
import ctypes
import functools
import importlib.util
import re
import subprocess
import sys
import sysconfig
import tempfile
import types
import warnings
from pathlib import Path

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


# --- functions
with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_function_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_function_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_function_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)


class StrSub(str):
    pass


class TupleSub(tuple):
    pass


class DictSub(dict):
    pass


Long = type("L" * 99 + "\u00e9", (), {"__repr__": lambda self: "<long>"})
LONG = Long()


def codes():
    a, b = 1, 2
    def c0(): pass
    def c1(): return a
    def c2(): return a, b
    def cg(): yield
    async def cc(): pass
    async def ca(): yield
    def cd(): "the doc"
    def cs(x): return x + 1
    def cr(): return missing
    def cp(x, y): pass
    def cgf(): yield a
    fs = [c0, c1, c2, cg, cc, ca, cd, cs, cr, cp, cgf]
    d = {f.__name__: f.__code__ for f in fs}
    d["cx"] = c0.__code__.replace(co_flags=c0.__code__.co_flags | 0x4000000, co_consts=(5,), co_name="n\u00e9", co_qualname="Q.n\u00e9")
    d["cl"] = (lambda: 0).__code__
    return d, c2.__closure__


import builtins

CODES, CELLS = codes()
B1 = {}
NAMED = {**CODES, "t0": (), "t1": tuple([1]), "t2": tuple([1, "a"]), "tsub": TupleSub([1]), "tsub0": TupleSub(), "k1": CELLS[:1], "k2": CELLS, "kb": (CELLS[0], 5), "kl": (LONG,), "anT": tuple(["a", 1, "b", 2]), "anD": tuple(["a", 1, "a", 2]), "anX": tuple(["a", 1, [], 1]),
         "d0": {}, "d1": {"k": 1}, "dsub": DictSub(k=1), "od": collections.OrderedDict(k=1), "fd": frozendict(k=1), "g1": {"__name__": "m1", "__builtins__": B1}, "g2": {}, "g3": {"__name__": 5, "__builtins__": builtins}, "g4": DictSub(__name__=None, __builtins__=7),
         "gf": frozendict(__name__="fz"), "b1": B1, "bi": builtins.__dict__, "ssub": StrSub("sub"), "long": LONG, "lst": [], "cell": CELLS[0], "cell2": CELLS[1], "cls": int, "pick": pick}
FKEEP = {id(v): k for k, v in NAMED.items()}
CODE_OF = {"module": {"g1": ["s", "m1"], "g3": ["i", "5"], "g4": ["n"], "gf": ["s", "fz"]}, "builtins": {"g1": ["o", "b1"], "g4": ["i", "7"]}}


def fact(k, v):
    def of(x):
        return ["o", FKEEP[id(x)]] if id(x) in FKEEP else ["n"] if x is None else ["i", str(x)] if type(x) is int else ["s", x] if type(x) is str else ["o", "lst"] if x == [] else ["n"]
    code = isinstance(v, types.CodeType)
    T = type(v)
    return {"id": k, "kinds": [n for n, c in (("str", str), ("tuple", tuple), ("dict", dict), ("code", types.CodeType), ("cell", types.CellType)) if isinstance(v, c)] + ["exact"] * (T is tuple) + ["callable"] * callable(v),
            "items": [of(x) for x in v] if isinstance(v, tuple) else [["n"]] * len(v) if isinstance(v, dict) else [], "text": str.__str__(v) if isinstance(v, str) else repr(v) if k in ("fd", "gf") else "",
            "type": T.__name__, "full": T.__name__ if T.__module__ in ("builtins", "__main__") else T.__module__ + "." + T.__qualname__, "nfree": len(v.co_freevars) if code else 0, "flags": v.co_flags if code else 0,
            "name": ["s", v.co_name] if code else ["n"], "qualname": ["s", v.co_qualname] if code else ["n"], "first": of(v.co_consts[0]) if code and v.co_consts else ["null"],
            "module": CODE_OF["module"].get(k, ["null"]), "builtins": CODE_OF["builtins"].get(k, ["o", "bi"])}


FACTS = [fact(k, v) for k, v in NAMED.items()]
F = types.SimpleNamespace(on=False, fns=[], dicts=[], stands={}, log=[], tape=[], raised=[])
EVENTS = ["create", "destroy", "code", "defaults", "kwdefaults", "qualname"]


def fdec(j):
    if j[0] == "o":
        return NAMED[j[1]]
    if j[0] == "fn":
        return F.fns[j[1] - 1]
    if j[0] == "x":
        return F.stands[j[1]]
    return dec(j)


def fenc(v):
    if v is NUL:
        return ["null"]
    if id(v) in FKEEP:
        return ["o", FKEEP[id(v)]]
    t = type(v)
    if v is None or t in (bool, int, str):
        return ["n"] if v is None else ["b", v] if t is bool else ["i", str(v)] if t is int else ["s", v]
    if t is FStand:
        return ["x", v.n]
    if t is types.FunctionType:
        for i, f in enumerate(F.fns):
            if f is v:
                return ["fn", i + 1]
        F.fns.append(v)
        return ["fn", len(F.fns)]
    if t is dict:
        for i, d in enumerate(F.dicts):
            if d is v:
                return ["nd", i + 1]
        F.dicts.append(v)
        return ["nd", len(F.dicts)]
    if t is tuple:
        for k in ("t1", "t2", "tsub"):
            if len(v) == len(NAMED[k]) and all(a is b for a, b in zip(v, NAMED[k])):
                return ["cp", k]
    return ["unknown", t.__name__]


def fpop(name, args):
    F.log.append([name, args])
    t = F.tape.pop(0) if F.tape else ["n"]
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        F.raised.append(e)
        raise e
    if t[0] == "do":
        f = F.fns[0]
        if t[1] == "ann":
            f.__annotations__ = fdec(t[2])
        elif t[1] == "name":
            f.__name__ = fdec(t[2])
        else:
            f.__doc__ = fdec(t[2])
        return None
    return fdec(t)


class FStand:
    """A function for __annotate__"""
    def __init__(self, n):
        self.n = n

    def __call__(self, *a):
        return fpop("call", [fenc(self), [fenc(x) for x in a]])


FStand.__name__ = FStand.__qualname__ = "Stand"
FStand.__module__ = "stands"


def watched(k, event, f, new):
    if not F.on or id(shim.fields(f)[0]) not in FKEEP:
        return  # a function of the test itself
    fpop("watch", [["i", str(k)], event, fenc(f), fenc(new)])


def faudit(event, args):
    if F.on and (event in ("object.__getattr__", "object.__setattr__", "object.__delattr__") and any(args[0] is f for f in F.fns) or event == "function.__new__"):
        fpop("audit", [event, [fenc(x) for x in args]])


def text_of(t):
    """Addresses are told by the number of the function."""
    return re.sub("0x[0-9a-f]+", lambda m: next(("@%d" % (i + 1) for i, f in enumerate(F.fns) if hex(id(f)) == m[0]), m[0]), t)


def unraisable(u):
    F.log.append(["unraisable", [text_of(u.err_msg), [type(u.exc_value).__name__, str(u.exc_value)]]])


shim.setup(watched, NUL, pick)
sys.addaudithook(faudit)
GETS = ["GetCode", "GetGlobals", "GetModule", "GetDefaults", "GetKwDefaults", "GetClosure", "GetAnnotations"]
SETS = ["SetDefaults", "SetKwDefaults", "SetClosure", "SetAnnotations"]
API = {n: getattr(P, "PyFunction_" + n) for n in GETS + SETS + ["New", "NewWithQualName"]}
for n_, f_ in API.items():
    f_.restype = ctypes.c_void_p if n_ in GETS else ctypes.c_int if n_ in SETS else ctypes.py_object
    f_.argtypes = [ctypes.py_object] * (1 if n_ in GETS else 2) if n_ in GETS + ["New"] else [ctypes.py_object, ctypes.c_void_p] if n_ in SETS else [ctypes.py_object, ctypes.py_object, ctypes.c_void_p]
P.PyThreadState_Get.restype = ctypes.c_void_p
P._PyFunction_VerifyStateless.argtypes = [ctypes.c_void_p, ctypes.py_object]
P._PyCode_VerifyStateless.argtypes = [ctypes.c_void_p, ctypes.py_object, ctypes.c_void_p, ctypes.py_object, ctypes.py_object]
ptr = lambda v: None if v is NUL else id(v)
ATTRS = ["__code__", "__name__", "__qualname__", "__doc__", "__module__", "__defaults__", "__kwdefaults__", "__annotate__", "__annotations__", "__type_params__"]


def stateless():
    out = []
    for c in CODES:
        for g in ("g1", "g2", "g3", "g4"):
            for b in ("b1", "bi"):
                try:
                    P._PyCode_VerifyStateless(P.PyThreadState_Get(), NAMED[c], None, NAMED[g], NAMED[b])
                    out.append([[c, g, b], None])
                except Exception as e:
                    out.append([[c, g, b], [type(e).__name__, str(e)]])
    return out


STATELESS = stateless()


def op_fn(o, a):
    if o in GETS:
        p = API[o](a[0])
        return NUL if p is None else ctypes.cast(p, ctypes.py_object).value
    if o in SETS:
        assert API[o](a[0], ptr(a[1])) == 0
        return None
    if o == "SetVectorcall":
        return shim.setvec(a[0], a[1] == "standard")
    if o == "get":
        return getattr(a[0], a[1])
    if o == "set":
        return delattr(a[0], a[1]) if a[2] is NUL else setattr(a[0], a[1], a[2])
    if o == "repr":
        return text_of(repr(a[0]))
    if o == "add":
        return shim.add(a[0])
    if o == "clear":
        return shim.clear(a[0])
    if o == "New":
        return API[o](*a)
    if o == "NewWithQualName":
        return API[o](a[0], a[1], ptr(a[2]))
    if o == "eval":
        n = len(F.fns)
        shim.eval(*a)
        return F.fns[n]
    if o == "new":
        kw = {k: v for k, v in zip(("name", "argdefs", "closure", "kwdefaults"), a[2:]) if v is not NUL}
        k = next((i for i, v in enumerate(a) if v is NUL), 6)
        return types.FunctionType(*a[:k], **{n: v for n, v in kw.items() if v is not NUL and ("code", "globals", "name", "argdefs", "closure", "kwdefaults").index(n) >= k})
    assert o == "stateless"
    P._PyFunction_VerifyStateless(P.PyThreadState_Get(), a[0])


def fresult(f):
    F.on = True
    try:
        r = f()
        F.on = False
        return fenc(r)
    except Exception as e:
        F.on = False
        if (type(e) in (Boom, SubAttr) or str(e).startswith("#")) and not any(e is r for r in F.raised):
            return ["another exception", str(e)]
        return ["raise", type(e).__name__, re.sub(r"^.*Objects/funcobject.c:", "Objects/funcobject.c:", str(e))]


def showwarning(message, category, *a, **k):
    F.log.append(["warn", [category.__name__, str(message)]])


def run_fn(case):
    F.fns, F.dicts, F.log, F.raised, F.tape, F.stands = [], [], [], [], list(case["tape"]), {n: FStand(n) for n in (1, 2)}
    for l in case["fns"]:
        f = types.FunctionType(NAMED["c0"], {})
        shim.store(f, tuple(fdec(x) for x in l))
        if l[5] == ["s", "other"]:
            shim.setvec(f, 0)
        F.fns.append(f)
    for w in case["watchers"]:
        shim.add(0 if w == ["null"] else int(w[1]))
    for i, w in enumerate(case["watchers"]):
        if w == ["null"]:
            shim.clear(i)
    slots, out = [w for w in case["watchers"]], []
    hook, sys.unraisablehook = sys.unraisablehook, unraisable
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("error" if case["error"] else "always")
            warnings.showwarning = showwarning
            for o, *a in case["ops"]:
                b = [fdec(x) for x in a]
                r = fresult(lambda: op_fn(o, b))
                out.append(r)
                if o == "add" and r[0] == "i":
                    slots[int(r[1])] = a[0]
                if o == "clear" and r == ["n"]:
                    slots[int(a[0][1])] = ["null"]
    finally:
        sys.unraisablehook = hook
        for i in range(8):
            try:
                shim.clear(i)
            except ValueError:
                assert slots[i] == ["null"]
            else:
                assert slots[i] != ["null"]
    end = [[fenc(x) for x in shim.fields(f)] for f in F.fns]
    return {"ok": [out, F.log, end, [[[fenc(k), fenc(v)] for k, v in d.items()] for d in F.dicts], slots]}


DEF = {"tp1": "def f[A](x: A): pass", "tp2": "def f[A, *B](x: A): pass", "tp3": "async def f[**B, A: int, C = str](x: A): yield"}


def run_def(case):
    """The statement `def f[A]()`, which hands the type parameters to the function that it made"""
    ns = {}
    exec(DEF[case["n"]], ns)
    f = ns["f"]
    return {"ok": [["fn", 1] if type(f) is types.FunctionType else ["?"], [x.__name__ for x in f.__type_params__]]}


def run_python(case):
    return {"fnc.wr": run_wr, "fnc.fn": run_fn, "fnc.def": run_def}[case["fn"]](case)


def gen_fn(rng):
    o = lambda *l: ["o", rng.choice(l)]
    nul = ["null"]
    s = lambda: rng.choice([["s", "f"], ["s", "C.f"], ["s", "\u00e9"], ["s", ""], ["o", "ssub"]])
    odd = lambda: rng.choice([["n"], ["i", "7"], ["s", "x"], o("lst", "long", "cls", "fd", "d1", "t1", "c0", "cell"), ["x", 1], ["b", False]])
    ncode = {"c1": 1, "c2": 2, "cgf": 1}

    def closure(c):
        n = ncode.get(c, 0)
        return ["o", "k%d" % n] if n else rng.choice([nul, nul, ["o", "t0"]])
    tuples = lambda: o("t0", "t1", "t2", "tsub", "tsub0")
    dicts = lambda: o("d0", "d1", "dsub", "od")

    def new():
        c = rng.choice(["c0", "c0", "c1", "c2", "cg", "cc", "ca", "cd", "cs", "cs", "cr"])
        g = rng.choice(["g1", "g2", "g3", "g4", "g2", "gf"])
        u = rng.random()
        return [["o", g], rng.choice([["o", "b1"], ["o", "bi"], ["o", "bi"]]) if g != "gf" or u < 0.8 else ["i", "7"], ["o", c], s(), s(), ["s", "standard" if rng.random() < 0.9 else "other"],
                nul if rng.random() < 0.6 else tuples(), nul if rng.random() < 0.6 else dicts(), closure(c), rng.choice([nul, ["n"], ["s", "doc"], ["i", "7"]]), rng.choice([nul, ["n"], ["s", "m"]]),
                rng.choice([nul, nul, nul, dicts(), o("anT", "anT", "anD", "t0", "anX")]), rng.choice([nul, ["n"], ["x", 1], ["x", 1], ["x", 2]]), rng.choice([nul, nul, tuples()])]

    def plain():
        """A function without state"""
        return [o("g1", "g2"), ["o", "bi"], o("c0", "cs", "cd", "cl"), s(), s(), ["s", "standard"], rng.choice([nul, nul, ["o", "t0"]]), rng.choice([nul, nul, ["o", "d0"]]), rng.choice([nul, ["o", "t0"]]), ["n"], ["s", "m"], nul, nul, nul]
    fns = [new() if rng.random() < 0.7 else plain() for _ in range(rng.choice([1, 1, 2]))]
    k = rng.choice([0, 0, 1, 1, 2, 3, 8])
    watchers = [nul] * 8
    for i in rng.sample(range(8), k):
        watchers[i] = ["i", str(rng.randrange(9))]
    f = lambda: ["fn", rng.randrange(1, len(fns) + 1)]
    ff = lambda: f() if rng.random() < 0.88 else odd()
    code = lambda: ["o", rng.choice(list(CODES))]

    def value(n):
        if rng.random() < 0.15:
            return odd()
        if rng.random() < 0.15:
            return nul
        if n == "__code__":
            return code()
        return {"__name__": s, "__qualname__": s, "__defaults__": lambda: tuples() if rng.random() < 0.8 else ["n"], "__kwdefaults__": lambda: dicts() if rng.random() < 0.8 else ["n"], "__annotate__": lambda: rng.choice([["x", 1], ["x", 2], ["n"], ["o", "pick"]]),
                "__annotations__": lambda: dicts() if rng.random() < 0.8 else ["n"], "__type_params__": tuples}.get(n, odd)()

    def op():
        r = rng.random()
        if r < 0.1:
            return [rng.choice(GETS), ff()]
        if r < 0.22:
            n = rng.choice(SETS)
            v = {"SetDefaults": tuples, "SetKwDefaults": dicts, "SetClosure": lambda: o("t0", "k1", "k2"), "SetAnnotations": dicts}[n]() if rng.random() < 0.7 else ["n"] if rng.random() < 0.4 else odd()
            return [n, ff(), nul if n != "SetClosure" and rng.random() < 0.08 else v]
        if r < 0.24:
            return ["SetVectorcall", f(), ["s", rng.choice(["standard", "other"])]]
        if r < 0.4:
            return ["get", f(), ["s", rng.choice(ATTRS + ["__annotations__"] * 3)]]
        if r < 0.65:
            n = rng.choice(ATTRS + ["__code__"] * 3)
            return ["set", f(), ["s", n], value(n)]
        if r < 0.68:
            return ["repr", f()]
        if r < 0.72:
            return ["add", ["i", str(rng.randrange(9))]]
        if r < 0.75:
            return ["clear", ["i", str(rng.choice([-1, -8, 8, 9, 2**31 - 1, -2**31]) if rng.random() < 0.2 else rng.choice([i for i in range(8) if watchers[i] != nul] or [3]) if rng.random() < 0.8 else rng.randrange(8))]]
        g = lambda: o("g1", "g2", "g3", "g4")
        if r < 0.78:
            return ["New", code(), o("g1", "g2", "g3", "g4", "gf")]
        if r < 0.81:
            return ["NewWithQualName", code(), o("g1", "g2", "g3", "g4", "gf"), rng.choice([nul, s()])]
        if r < 0.85:
            if all(w == nul for w in watchers) or any(x[0] == "clear" for x in ops):
                return ["repr", f()]
            c = rng.choice(["c0", "cp", "cp", "c1", "c2", "cd", "cg"])
            return ["eval", ["o", c], g(), rng.choice([nul, o("t0", "t1", "t2")]) if c == "cp" else nul, rng.choice([nul, dicts()]), closure(c) if c in ncode else nul]
        if r < 0.96:
            c = code()
            n = ncode.get(c[1], 0)
            good = rng.random() < 0.7
            cl = (["o", "k%d" % n] if n else rng.choice([nul, ["n"], ["o", "t0"]])) if good else rng.choice([nul, ["n"], o("k1", "k2", "kb", "kl", "t0", "t1", "t2", "tsub", "lst", "d1"), odd()])
            opt = lambda v: v() if rng.random() < 0.5 else nul if rng.random() < 0.7 else ["n"] if rng.random() < 0.6 else odd()
            return ["new", c, g(), opt(s), opt(tuples), cl, opt(dicts)]
        return ["stateless", f()]
    ops = []
    for _ in range(rng.choice([1, 2, 3, 4])):
        ops.append(op())
    p = rng.choice([0, 0.1, 0.3])

    def tape():
        if rng.random() < p:
            return ["raise", rng.choice(["attr", "subattr", "boom"]), rng.randrange(9)]
        if rng.random() < 0.1:
            return rng.choice([["do", "ann", dicts()], ["do", "name", s()], ["do", "doc", ["s", "changed"]]])
        return dicts() if rng.random() < 0.85 else odd()
    return {"mod": "corelibs", "fn": "fnc.fn", "facts": FACTS, "stateless": STATELESS, "error": rng.random() < 0.3, "fns": fns, "watchers": watchers, "ops": ops, "tape": [tape() for _ in range(8)]}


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
    r = rng.random()
    if r < 0.003:
        return {"mod": "corelibs", "fn": "fnc.def", "n": rng.choice(list(DEF))}
    return gen_wr(rng) if r < 0.35 else gen_fn(rng)


if __name__ == "__main__":
    common.main(gen_case, run_python)
