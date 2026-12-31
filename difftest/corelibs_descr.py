"""Difftest of CoreLibs/Dsc: Objects/descrobject.c, that is mappingproxy, property, the descriptors of C types and the method-wrappers.

px: a real mappingproxy around small maps, a str, another proxy or a stand-in; pr: real properties and properties of subclasses with stand-ins for their functions;
ds: descriptors that the C API makes from C structures of the case (corelibs_descr_shim.c is compiled for this), for classes of the case; real: descriptors of the
interpreter; isdata: PyDescr_IsData(). A stand-in writes each call to the log and gives or raises what is next on a tape.
"""

import collections
import ctypes
import gc
import importlib.machinery
import importlib.util
import itertools
import subprocess
import sys
import sysconfig
import tempfile
import threading
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_descr_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_descr_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_descr_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

MP = types.MappingProxyType


class SubAttr(AttributeError):
    pass


class Boom(Exception):
    pass


C = types.SimpleNamespace(on=False)  # the case that runs; no class, which would bind a descriptor


NUL = type("NUL", (), {})()
RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}


def answer(t):
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    if t[0] == "do":
        if t[1] == "qual":
            C.log.append(["again", [enc(C.d.__qualname__)]])
        elif t[1] == "init":
            property.__init__(C.props[0], dec(t[2]), doc="d")
        else:
            property.__set_name__(C.props[0], None, dec(t[2]))
        return dec(t[2])
    return dec(t)


def pop(name, args):
    C.log.append([name, args])
    return answer(C.tape.pop(0) if C.tape else ["n"])


def logged(name, conv=None, bad=None):
    def f(self, *a):
        r = pop(name, [enc(self), *map(enc, a)])
        return conv(r) if conv else r
    return f


def as_int(v):
    return v if type(v) is int else 7


def as_str(v):
    return v if type(v) is str else "?"


class Stand:
    """A mapping, a function and a value, whose methods the case answers"""
    def __init__(self, n):
        self.n = n

    __len__, __getitem__, __contains__, __iter__, __reversed__ = logged("len", as_int), logged("getitem"), logged("contains", bool), logged("iter"), logged("__reversed__")
    __or__, __ror__, __eq__, __ne__, __hash__ = logged("or"), logged("ror"), logged("eq"), logged("ne"), logged("hash", as_int)
    __str__, __repr__, get, keys, values, items, copy = logged("str"), logged("repr", as_str), logged("get"), logged("keys"), logged("values"), logged("items"), logged("copy")
    __bool__, __call__ = logged("bool", lambda v: type(v) is Stand or bool(v)), logged("call")

    def __next__(self):
        raise StopIteration

    def __getattribute__(self, name):
        if name in ("__name__", "__doc__", "__isabstractmethod__"):
            C.log.append(["attr", [enc(self), name]])
            at = C.attrs.get(self.n, {})
            if name not in at:
                raise AttributeError(name)
            return answer(at[name])
        return object.__getattribute__(self, name)


class D(dict):
    pass


class E(dict):
    __eq__, __ne__ = logged("eq"), logged("ne")


class Plain:
    pass


class ListSub(list):
    pass


class TupleSub(tuple):
    pass


Quote = type("it's", (), {})
Long = type("L" * 150 + "é", (), {})


class StrSub(str):
    def __str__(self):
        return as_str(pop("str", [enc(self)]))


class SetOnly:
    def __set__(self, *a): pass


class DelOnly:
    def __delete__(self, *a): pass


class Both:
    def __get__(self, *a): pass
    def __set__(self, *a): pass
    def __delete__(self, *a): pass


class GetOnly:
    def __get__(self, *a): pass


class Meta(type):
    def __getattribute__(cls, name):
        return pop("qualname", [enc(cls)]) if name == "__qualname__" else type.__getattribute__(cls, name)


class PSub(property):
    pass


class PSlots(property):
    __slots__ = ()


class PSet(property):
    def __setattr__(self, name, v):
        assert name == "__doc__"
        pop("setattr", [enc(self), enc(v)])


class PNew(property):
    def __new__(cls, *a):
        return pop("new", [enc(x) for x in a])


# Doc/howto/descriptor.rst
class Property:
    "Emulate PyProperty_Type() in Objects/descrobject.c"

    def __init__(self, fget=None, fset=None, fdel=None, doc=None):
        self.fget = fget
        self.fset = fset
        self.fdel = fdel
        if doc is None and fget is not None:
            doc = fget.__doc__
        self.__doc__ = doc

    def __set_name__(self, owner, name):
        self.__name__ = name

    def __get__(self, obj, objtype=None):
        if obj is None:
            return self
        if self.fget is None:
            raise AttributeError
        return self.fget(obj)

    def __set__(self, obj, value):
        if self.fset is None:
            raise AttributeError
        self.fset(obj, value)

    def __delete__(self, obj):
        if self.fdel is None:
            raise AttributeError
        self.fdel(obj)

    def getter(self, fget):
        return type(self)(fget, self.fset, self.fdel, self.__doc__)

    def setter(self, fset):
        return type(self)(self.fget, fset, self.fdel, self.__doc__)

    def deleter(self, fdel):
        return type(self)(self.fget, self.fset, fdel, self.__doc__)


PCLASS = {c.__name__: c for c in (property, PSub, PSlots, PSet, PNew)}
KINDS = {"dict": dict, "frozendict": frozendict, "OrderedDict": collections.OrderedDict, "D": D, "E": E}
ODD = {"list": [], "tuple": (), "set": set(), "Plain": Plain(), "type": complex, "ListSub": ListSub(), "TupleSub": TupleSub(), "Quote": Quote(), "bytes": b"ab", Long.__name__: Long(),
       "property": property(), "function": as_int, "int": 5, "SetOnly": SetOnly(), "DelOnly": DelOnly(), "Both": Both(), "GetOnly": GetOnly(),
       "method_descriptor": str.lower, "member_descriptor": types.FunctionType.__closure__, "getset_descriptor": type.__dict__["__doc__"], "wrapper_descriptor": int.__add__}
VIEWS = {"dict_keys", "dict_values", "dict_items", "odict_keys", "odict_values", "odict_items", "odict_iterator", "dict_keyiterator", "dict_reversekeyiterator", "str_ascii_iterator", "str_iterator"}


def dec(j):
    t = j[0]
    if t == "null":
        return NUL
    if t in ("n", "ni"):
        return None if t == "n" else NotImplemented
    if t == "i":
        return int(j[1])
    if t in ("b", "s"):
        return j[1]
    if t == "ssub":
        return StrSub(j[1])
    if t == "x":
        return C.stands.setdefault(j[1], Stand(j[1]))
    if t == "odd":
        return ODD[j[1]]
    if t == "m":
        return C.maps[j[1] - 1]
    if t == "px":
        return MP(dec(j[1]))
    if t == "p":
        return C.props[j[1] - 1]
    if t == "cls":
        return C.classes[j[1]]
    assert t == "obj", j
    return C.objs[j[1]]


def pairs(m):
    return [[k, str(v)] for k, v in m.items()]


def enc(v):
    if v is NUL:
        return ["null"]
    if v is None or v is NotImplemented:
        return ["n"] if v is None else ["ni"]
    for i, m in enumerate(C.maps):
        if m is v:
            return ["m", i + 1]
    t = type(v)
    if t is bool or t is int:
        return ["b", v] if t is bool else ["i", str(v)]
    if t is str or t is StrSub:
        return ["s", str.__str__(v)] if t is str else ["ssub", str.__str__(v)]
    if t is Stand:
        return ["x", v.n] if C.stands.get(v.n) is v else ["another stand-in"]
    if t is MP:
        return ["px", enc(gc.get_referents(v)[0])]
    if t.__name__ in VIEWS:
        return ["view", t.__name__, ["%s=%s" % x if type(x) is tuple else str(x) for x in v]]
    if t in KINDS.values():
        return ["new", t.__name__, pairs(v)]
    for k, l in (("p", C.props), ("cls", C.classes), ("obj", C.objs)):
        for i, x in enumerate(l):
            if x is v:
                return [k, i + (k == "p")]
    if isinstance(v, (property, Property)):
        C.props.append(v)
        return ["p", len(C.props)]
    if v is C.d:
        return ["d", 1]
    if t is type(int.__add__) or t.__name__ in ("method_descriptor", "classmethod_descriptor", "member_descriptor", "getset_descriptor") and C.d is None and v not in ODD.values():
        C.d = v
        return ["d", 1]
    if t is type((5).__add__):
        return ["w", 1, enc(v.__self__)]
    if t is types.BuiltinFunctionType or t.__name__ == "builtin_method":
        s, c = shim.cfunction(v)
        return ["cm", 1, enc(s), enc(c)]
    for k, x in ODD.items():
        if x is v:
            return ["odd", k]
    if isinstance(v, type):
        return ["odd", v.__name__]
    return ["copy", t.__name__]


def result(f, out=enc):
    try:
        return out(f())
    except Exception as e:
        if (type(e) in (Boom, SubAttr) or str(e).startswith("#")) and not any(e is r for r in C.raised):
            return ["another exception", str(e)]
        return ["raise", type(e).__name__, str(e)]


def start(case):
    C.stands, C.log, C.raised, C.tape, C.maps, C.props, C.classes, C.objs, C.d, C.attrs = {}, [], [], list(case.get("tape", [])), [], [], [], [], None, {}
    C.maps = [KINDS[k]({a: int(b) for a, b in l}) for k, l in case.get("maps", [])]


# --- mappingproxy
P = ctypes.pythonapi
P.PyDictProxy_New.restype, P.PyDictProxy_New.argtypes = ctypes.py_object, [ctypes.py_object]


def hashed(p):
    m = p
    while type(m) is MP:
        m = gc.get_referents(m)[0]
    h = hash(p)
    return -999 if type(m) in (str, frozendict) and h == hash(m) else h


PX = {"len": MP.__len__, "getitem": MP.__getitem__, "or": MP.__or__, "ror": MP.__ror__, "ior": MP.__ior__, "contains": MP.__contains__, "get": MP.get, "keys": MP.keys, "values": MP.values,
      "items": MP.items, "copy": MP.copy, "reversed": MP.__reversed__, "iter": MP.__iter__, "hash": hashed, "str": MP.__str__, "repr": MP.__repr__, "eq": MP.__eq__, "ne": MP.__ne__,
      "lt": MP.__lt__, "le": MP.__le__, "gt": MP.__gt__, "ge": MP.__ge__, "new": MP, "capi": P.PyDictProxy_New}


def run_px(case):
    start(case)
    a = [dec(x) for x in case["args"]]
    return {"ok": [result(lambda: PX[case["op"]](*a)), C.log]}


# --- property
def raw(p):
    """The C fields, which may be NULL: fget, fset, fdel, doc, name, getter_doc"""
    if type(p) is Property:
        d = p.__dict__
        return ["Property", *[["null"] if d.get(k) is None else enc(d[k]) for k in ("fget", "fset", "fdel", "__doc__", "__name__")], False, ["null"]]
    w = [ctypes.c_size_t.from_address(id(p) + 16 + 8 * i).value for i in range(5)]
    d = object.__getattribute__(p, "__dict__") if type(p) in (PSub, PSet, PNew) else {}
    return [type(p).__name__, *[enc(ctypes.cast(x, ctypes.py_object).value) if x else ["null"] for x in w], bool(ctypes.c_int.from_address(id(p) + 56).value), enc(d.get("__doc__", NUL))]


def make_p(j):
    if j[0] == "Property":
        p = object.__new__(Property)
        p.__dict__.update({k: None if x == ["null"] else dec(x) for k, x in zip(("fget", "fset", "fdel", "__doc__", "__name__"), j[1:6])})
        return p
    cls = PCLASS[j[0]]
    p = property.__new__(cls)
    for i in range(5):  # the fields are stored as they are
        v = dec(j[1 + i])
        if v is not NUL:
            P.Py_IncRef(ctypes.py_object(v))
            ctypes.c_size_t.from_address(id(p) + 16 + 8 * i).value = id(v)
    ctypes.c_int.from_address(id(p) + 56).value = j[6]
    if j[7] != ["null"]:
        p.__dict__["__doc__"] = dec(j[7])
    return p


pdict = vars(property)
PR = {"get": lambda p, o: shim.get(p, o, type(o)), "set": lambda p, o, v: shim.set(p, o, v), "getter": property.getter, "setter": property.setter, "deleter": property.deleter,
      "set_name": property.__set_name__, "get_name": lambda p: pdict["__name__"].__get__(p), "abstract": lambda p: pdict["__isabstractmethod__"].__get__(p),
      "put_name": lambda p, v: pdict["__name__"].__delete__(p) if v is NUL else pdict["__name__"].__set__(p, v),
      "init": lambda p, *a: property.__init__(p, *itertools.takewhile(lambda x: x is not NUL, a), **{k: x for k, x in list(zip(("fget", "fset", "fdel", "doc"), a))[len(list(itertools.takewhile(lambda x: x is not NUL, a))):] if x is not NUL})}


TW = {"get": Property.__get__, "set": lambda p, o, v: Property.__delete__(p, o) if v is NUL else Property.__set__(p, o, v), "getter": Property.getter, "setter": Property.setter, "deleter": Property.deleter,
      "init": lambda p, *a: Property.__init__(p, **{k: x for k, x in zip(("fget", "fset", "fdel", "doc"), a) if x is not NUL})}


def run_pr(case):
    start(case)
    C.attrs = {n: dict(l) for n, l in case["attrs"]}
    for j in case["props"]:
        C.props.append(make_p(j))
    a = [dec(x) for x in case["args"]]
    r = result(lambda: (TW if type(C.props[0]) is Property else PR)[case["op"]](C.props[0], *a))
    return {"ok": [r, C.log, [raw(p) for p in C.props]]}


# --- descriptors
def hook(name, args):
    if name == "varkw" and type(args[2]) is dict and all(args[2] is not m for m in C.maps):
        args = [enc(args[0]), [enc(x) for x in args[1]], ["fresh", [[enc(k), enc(v)] for k, v in args[2].items()]]]
    elif name in ("var", "varkw", "fast", "fastkw", "one"):
        args = [enc(args[0]), *[[enc(x) for x in a] if type(a) is tuple else [[enc(k), enc(v)] for k, v in a] if type(a) is list else enc(a) for a in args[1:]]]
    elif name == "method":
        args = [enc(args[0]), enc(args[1]), [enc(x) for x in args[2]], enc(args[3]) if args[3] is NUL else [[enc(k), enc(v)] for k, v in args[3]]]
    elif name in ("get", "set"):
        args = [*map(enc, args[:-1]), args[-1]]
    else:
        args = [enc(args[0]), [enc(x) for x in args[1]], args[2], *map(enc, args[3:])]
    return pop(name, args)


shim.setup(hook, NUL)


def audit(event, args):
    if event == "object.__getattr__" and C.on and any(args[0] is o for o in C.objs):
        pop("audit", [event, enc(args[0]), args[1]])


sys.addaudithook(audit)
CLASSES = {}


def classes(names):
    k = tuple(names)
    if k not in CLASSES:
        a = type(names[0], (), {"__slots__": ("v",)})
        CLASSES[k] = [a, type(names[1], (a,), {"__slots__": ()}), type(names[2], (), {"__slots__": ("v",)}), object, Meta(names[4], (), {"__slots__": ("v",)})]
    return CLASSES[k]


def ds_call(o):
    d = C.d
    op = o[0]
    a = lambda i: dec(o[i]) if i < len(o) else NUL
    wrap = lambda: shim.wrapper(d, a(1))
    if op == "repr":
        return result(lambda: type(d).__repr__(d))
    if op == "wrepr":
        w = wrap()
        n = C.objs.index(w.__self__)
        return result(lambda: type(w).__repr__(w).replace(hex(id(w.__self__)), hex(1000 + n)))
    if op == "rename":
        return result(lambda: shim.poke(d, a(1)))
    if op == "get":
        return result(lambda: shim.get(d, a(1), a(2)))
    if op == "set":
        return result(lambda: shim.set(d, a(1), a(2)))
    if op == "vcall":
        l, k = [dec(x) for x in o[1]], o[2]
        return result(lambda: shim.vcall(d, (*l, *[dec(v) for _, v in k or []]), len(l), NUL if k is None else tuple(dec(n) for n, _ in k)))
    if op == "tcall":
        return result(lambda: shim.tcall(d, tuple(dec(x) for x in o[1]), a(2)))
    if op == "wcall":
        return result(lambda: shim.tcall(wrap(), tuple(dec(x) for x in o[2]), a(3)))
    if op == "wrapper":
        return result(wrap)
    if op[0] == "w":
        return result(lambda: getattr(wrap(), {"wobjclass": "__objclass__", "wname": "__name__", "wdoc": "__doc__", "wsig": "__text_signature__", "wqualname": "__qualname__"}[op]))
    return result(lambda: getattr(d, {"doc": "__doc__", "sig": "__text_signature__", "qualname": "__qualname__"}[op]))


DEEP = {}


def deep(d, args):
    """The call begins where the stack ends: the first depth at which it is refused."""
    def run():
        for kb in range(64, 16000, 4):
            r = shim.deep(d, args, kb * 1024)
            if r != "called":
                DEEP["r"] = r
                return
        DEEP["r"] = "never"
    old = threading.stack_size(4 << 20)
    t = threading.Thread(target=run)
    t.start()
    t.join()
    threading.stack_size(old)
    return DEEP["r"]


def run_ds(case):
    start(case)
    C.classes = classes(case["names"])
    C.objs = [c() for c in C.classes]
    for n, v in case["slots"]:
        C.objs[n].v = dec(v)
    T = dec(case["type"])
    off = 0
    if case["kind"] == "member":
        off = ctypes.c_ssize_t.from_address(ctypes.c_size_t.from_address(id(T.v if "v" in vars(T) else T.__mro__[1].v) + 40).value + 16).value
    x, y = (case["x"], off) if case["kind"] == "member" else (case["x"], case["y"])
    C.on = True
    try:
        out = [result(lambda: shim.new(case["kind"], T, case["name"], case["flags"], case["doc"], x, y))]
        if C.d is not None and "deep" in case:
            C.tape = []
            r = deep(C.d, tuple(dec(v) for v in case["ops"][0][1]))
            out.append(["raise", r, "#0"])
            C.log = []
        elif C.d is not None:
            out += [ds_call(o) for o in case["ops"]]
    finally:
        C.on = False
    f = [[enc(v) for v in shim.fields(C.d)]] if C.d is not None else []
    slots = [enc(getattr(C.objs[n], "v", NUL)) for n in (0, 1, 2, 4)]
    r = {"ok": [out, C.log, f, slots]}
    C.d, C.objs = None, []
    return r


REAL = sorted({(t, k) for t in (str, bytes, int, float, list, dict, set, tuple, type, object, property, frozenset, types.FunctionType, types.CodeType, types.MethodType, BaseException, OSError, slice, range, collections.OrderedDict, collections.deque, complex, memoryview, classmethod)
               for k, v in vars(t).items() if type(v).__name__ in ("method_descriptor", "classmethod_descriptor", "member_descriptor", "getset_descriptor", "wrapper_descriptor")}, key=lambda p: (p[0].__name__, p[1]))
KIND = {"method_descriptor": "method", "classmethod_descriptor": "classmethod", "member_descriptor": "member", "getset_descriptor": "getset", "wrapper_descriptor": "wrapper"}


def real(d):
    C.maps = C.props = C.classes = C.objs = []
    C.d = None
    return {"ok": [result(lambda: repr(d)), result(lambda: d.__doc__), result(lambda: d.__text_signature__) if hasattr(d, "__text_signature__") else ["raise", "AttributeError", "__text_signature__"], result(lambda: d.__qualname__)]}


def run_python(case):
    fn = case["fn"][4:]
    if fn == "isdata":
        return {"ok": bool(shim.is_data(ODD[case["x"][1]]))}
    if fn == "real":
        return real(vars(REAL[case["n"]][0])[REAL[case["n"]][1]])
    return {"px": run_px, "pr": run_pr, "ds": run_ds}[fn](case)


# --- cases
def bad(rng):
    return ["raise", rng.choice(["attr", "subattr", "boom", "boom"]), rng.randint(1, 9)]


def gen_px(rng):
    op = rng.choice([*PX, "or", "or", "ror", "eq", "eq", "ne", "eq", "get", "contains"])
    items = lambda: [[k, str(rng.randint(-1, 2))] for k in rng.sample(["a", "b", "é", "it's"], rng.choice([0, 1, 1, 2, 2, 3]))]
    maps = [[rng.choice(["dict", "dict", "dict", "frozendict", "OrderedDict", "D", "E"]), items()]]
    maps.append([rng.choice(["dict", "dict", "frozendict", "frozendict", "OrderedDict", "OrderedDict", "D", "E"]), rng.sample(maps[0][1], len(maps[0][1])) if rng.random() < 0.6 else items()])

    def mapping(depth=0):
        r = rng.random()
        return ["m", 1] if r < 0.65 else ["x", 1] if r < 0.85 else ["s", rng.choice(["ab", "", "é", "it's"])] if r < 0.92 or depth > 1 else ["px", mapping(depth + 1)]
    key = lambda: ["s", rng.choice(["a", "b", "é", "it's", "zz", ""])] if rng.random() < 0.85 else rng.choice([["n"], ["i", "0"], ["i", "7"], ["i", "-1"], ["odd", "list"], ["x", 3]])
    p = ["px", mapping()]
    args = [p]
    if op in ("new", "capi"):
        args = [mapping() if rng.random() < 0.6 else rng.choice([["n"], ["i", "5"], *[["odd", k] for k in ("list", "tuple", "set", "Plain", "type", "ListSub", "TupleSub", "bytes", Long.__name__)]])]
    elif op in ("or", "ror", "ior", "eq", "ne", "lt", "le", "gt", "ge"):
        other = rng.random()
        args.append(["m", 2] if other < 0.5 else ["px", ["m", 2]] if other < 0.65 else rng.choice([["m", 1], ["x", 2], ["x", 2], ["x", 1], p, ["px", ["px", ["m", 2]]], ["n"], ["i", "5"], ["s", "ab"]]))
    elif op in ("getitem", "contains"):
        args.append(key())
    elif op == "get":
        args += [key() for _ in range(rng.choice([1, 1, 1, 2, 2, 2, 0, 3]))]
    if ["x", 3] in args and p != ["px", ["x", 1]]:
        args[args.index(["x", 3])] = ["n"]  # a stand-in is no key of a real map
    kind = {"len": lambda: ["i", str(rng.randint(0, 9))], "hash": lambda: ["i", str(rng.randint(0, 99))], "str": lambda: ["s", rng.choice(["t", "é", ""])], "repr": lambda: ["s", rng.choice(["t", "é"])], "iter": lambda: ["x", 4],
            "contains": lambda: rng.choice([["b", True], ["b", False], ["i", "0"], ["s", "x"], ["n"]])}.get(op, lambda: rng.choice([["i", "7"], ["n"], ["ni"], ["ni"], ["b", True], ["b", False], ["x", 4], ["s", "t"]]))
    return {"mod": "corelibs", "fn": "dsc.px", "op": op, "maps": maps, "args": args, "tape": [kind() if rng.random() < 0.85 else bad(rng) for _ in range(3)]}


def gen_pr(rng):
    op = rng.choice(["get", "get", "set", "set", "getter", "setter", "deleter", "set_name", "init", "init", "init", "get_name", "put_name", "abstract", "abstract"])
    fn = lambda p=0.75: ["x", rng.choice([1, 1, 2, 3])] if rng.random() < p else rng.choice([["null"], ["null"], ["null"], ["odd", "Plain"]])
    name = lambda: rng.choice([["s", "f"], ["s", "it's"], ["s", "é"], ["n"], ["i", "5"], ["x", 5]])
    doc = lambda: rng.choice([["s", "doc"], ["s", ""], ["n"], ["i", "5"], ["x", 6]])

    def prop(cls):
        r = [cls, fn(), fn(), fn(), rng.choice([["null"], doc()]), rng.choice([["null"], ["null"], name()]), rng.random() < 0.3, ["null"]]
        if cls == "PSub" and rng.random() < 0.5:
            r[7] = ["s", "own"]
        return r
    props = [prop(rng.choice(["property", "property", "property", "PSub", "PSub", "PSlots", "PSet", "PNew"])), prop("property")]
    val = lambda: rng.choice([["n"], ["i", "5"], ["x", 7], ["odd", "Plain"], ["odd", "Quote"], ["p", 2], ["s", "v"]])
    plain = lambda f: f() if rng.random() < 0.85 else bad(rng)
    act = lambda f: ["do", rng.choice(["init", "name"]), f()] if rng.random() < 0.08 else plain(f)
    attrs = []
    for n in (1, 2, 3):
        a = []
        if rng.random() < 0.7:
            a.append(["__name__", act(name)])
        if rng.random() < 0.7:
            a.append(["__doc__", act(doc)])
        if rng.random() < 0.7:
            a.append(["__isabstractmethod__", act(lambda: rng.choice([["b", False], ["b", False], ["b", True], ["i", "0"], ["n"], ["x", 8], ["s", "x"]]))])
        attrs.append([n, a])
    twin = op in TW and rng.random() < 0.25
    if twin:  # the Python class: it keeps None, and nothing calls property.__init__() again
        props[0][0], props[0][6], props[0][7] = "Property", False, ["null"]
        props[0][4], props[0][5] = [["null"] if x == ["n"] else x for x in props[0][4:6]]
        plain_ = lambda t: t[2] if t[0] == "do" else t
        attrs = [[n, [[k, plain_(t)] for k, t in a]] for n, a in attrs]
    if op == "get":
        args = [val() if rng.random() < 0.85 or twin else ["null"]]
    elif op == "set":
        args = [val(), val() if rng.random() < 0.5 else ["null"]]
    elif op in ("getter", "setter", "deleter"):
        args = [fn() if rng.random() < 0.85 else ["n"]]
        args = [["n"]] if args == [["null"]] else args
    elif op == "set_name":
        args = [val(), name()] if rng.random() < 0.8 else [val() for _ in range(rng.choice([0, 1, 3]))]
    elif op == "init":
        args = [rng.choice([["null"], ["n"], fn(1)]) if rng.random() < 0.4 else fn() for _ in range(3)] + [doc() if rng.random() < 0.5 else ["null"]]
    elif op == "put_name":
        args = [name() if rng.random() < 0.75 else ["null"]]
    else:
        args = []
    new = op in ("getter", "setter", "deleter") and props[0][0] == "PNew"
    answer = (lambda: rng.choice([["p", 2], ["p", 2], ["i", "5"], ["n"]])) if new else lambda: rng.choice([["i", "7"], ["n"], ["s", "r"], ["x", 9], ["b", True], ["b", False]])
    return {"mod": "corelibs", "fn": "dsc.pr", "op": op, "props": props, "attrs": attrs, "args": args, "tape": [plain(answer) if twin else act(answer) for _ in range(3)]}


CONV = [1, 3, 0x80, 0x82, 0x282, 4, 8]
LONG = "é" * 49 + "abcdef"


def gen_ds(rng):
    kind = rng.choice(["method", "method", "method", "classmethod", "member", "getset", "wrapper", "wrapper"])
    names = [rng.choice(["A", "A", "A", LONG, "x" * 99 + "é", "L" * 120]), rng.choice(["B", "B", LONG]), rng.choice(["X", "X", LONG]), "object", "M"]
    name = rng.choice(["f", "f", "f", "é", "g.f", "n" * 130, ""])
    T = rng.choice([0, 0, 0, 0, 1, 4, 4]) if kind == "member" else rng.choice([0, 0, 0, 0, 1, 3, 4, 4])
    sig = rng.choice(["", "()", "($self, /)", "(a, b)"])
    doc = rng.choice([None, "", "text", name + sig + "\n--\n\n", name + sig + "\n--\n\nThe text", "f(a)\n--\n\nT\n\nU", name + "(a\n\nb)\n--\n\nT", name + sig, name + "(a)\n--\n"])
    flags = x = y = 0
    if kind == "method":
        flags = rng.choice(CONV) | rng.choice([0, 0, 0, 0x40, 0x10, 0x20]) if rng.random() < 0.95 else rng.choice([0, 2, 5, 9, 0x84, 0x280, 0x202, 0x40])
    elif kind == "classmethod":
        flags = rng.choice([3, 0x82, 0x282]) | 0x10
    elif kind == "member":
        flags, x = rng.choice([0, 0, 0, 2, 2, 1, 3, 8]) if rng.random() < 0.95 else 10, rng.choice([16, 6])
    elif kind == "getset":
        flags, x = rng.choice([3, 3, 3, 1, 2, 0]), rng.randint(0, 9)
    else:
        flags, x = rng.choice([0, 1]), rng.randint(0, 9)
    fits = {0: [0, 1], 1: [1], 3: [0, 1, 2, 4], 4: [4]}[T]
    good = lambda: ["obj", rng.choice(fits)]
    obj = lambda: good() if rng.random() < 0.85 else rng.choice([["obj", 0], ["obj", 2], ["obj", 4], ["n"], ["i", "5"], ["cls", 0], ["cls", 4]])
    val = lambda: rng.choice([["n"], ["i", "5"], ["s", "v"], ["b", True], ["obj", 2], ["cls", 2]])
    vals = lambda: [val() for _ in range(rng.choice([0, 0, 1, 1, 1, 2, 3]))]
    kwds = lambda: ["null"] if rng.random() < 0.5 else rng.choice([["m", 1], ["m", 1], ["m", 2], ["m", 3], ["m", 4], ["n"], ["odd", "list"]])
    clss = lambda: rng.choice([["cls", c] for c in fits]) if rng.random() < 0.85 else rng.choice([["cls", 0], ["cls", 2], ["cls", 3], ["n"], ["i", "5"], ["obj", 0]])

    def op():
        r = rng.random()
        if r < 0.04:
            return ["rename", rng.choice([["null"], ["n"], ["i", "5"], ["s", "new"], ["ssub", "sub"], ["ssub", "sub"]])]
        if r < 0.25:
            return [rng.choice(["repr", "doc", "qualname", "qualname"] + ["sig"] * (kind in ("method", "classmethod", "wrapper")))]
        if kind == "method":
            conv = flags & 0x28F
            n = {4: [0, 0, 0, 1, 2], 8: [1, 1, 1, 0, 2]}.get(conv, [0, 1, 2, 3])
            a = [obj(), *[val() for _ in range(rng.choice(n))]] if rng.random() < 0.95 else []
            names_ = rng.sample(["k", "é", "l"], rng.choice([0, 1, 2]))
            return ["vcall", a, None if rng.random() < (0.5 if conv & 2 else 0.85) else [[["s", k], val()] for k in names_]]
        if kind == "classmethod":
            if rng.random() < 0.5:
                return ["get", rng.choice([["null"], obj()]), clss() if rng.random() < 0.8 else ["null"]]
            return ["tcall", [clss(), *vals()] if rng.random() < 0.95 else [], rng.choice([["null"], ["null"], ["m", 1], ["m", 2]])]
        if kind in ("member", "getset"):
            if rng.random() < 0.5:
                return ["get", obj() if rng.random() < 0.9 else ["null"], clss()]
            return ["set", obj(), val() if rng.random() < 0.75 else ["null"]]
        w = rng.choice(["tcall", "tcall", "wcall", "wcall", "wrapper", "wrepr", "wobjclass", "wname", "wdoc", "wsig", "wqualname"])
        if w == "tcall":
            return [w, [obj(), *vals()] if rng.random() < 0.95 else [], kwds()]
        return [w, good()] + ([vals(), kwds()] if w == "wcall" else [])
    maps = [["dict", []], ["dict", [["k", "1"], ["é", "2"]]], ["OrderedDict", []], ["frozendict", []]]
    if rng.random() < 0.8 and T == 4:
        first = lambda: rng.choice([["s", "Q"], ["s", "Q"], ["s", "Out.Q"], ["ssub", "Q"], ["i", "5"], ["n"], ["do", "qual", ["s", "R"]]]) if rng.random() < 0.9 else bad(rng)
    else:
        first = lambda: rng.choice([["i", "7"], ["n"], ["s", "r"], ["obj", 2]]) if rng.random() < 0.85 else bad(rng)
    return {"mod": "corelibs", "fn": "dsc.ds", "kind": kind, "names": names, "type": ["cls", T], "name": name, "flags": flags, "doc": doc, "x": x, "y": y, "maps": maps,
            "slots": [[n, val()] for n in (0, 1, 2, 4) if rng.random() < 0.6], "ops": [op() for _ in range(rng.choice([1, 1, 2, 3]))], "tape": [first() for _ in range(4)]}


def gen_deep(rng):
    c = CONV[rng.randrange(7)]
    return {"mod": "corelibs", "fn": "dsc.ds", "deep": True, "kind": "method", "names": ["A", "B", "X", "object", "M"], "type": ["cls", 0], "name": "f", "flags": c, "doc": None, "x": 0, "y": 0, "maps": [], "slots": [],
            "ops": [["vcall", [["obj", 0]] + ([["n"]] if c == 8 else []), None]], "tape": []}


def gen_case(rng):
    r = rng.random()
    if r < 0.3:
        return gen_px(rng)
    if r < 0.6:
        return gen_pr(rng)
    if r < 0.985:
        return gen_ds(rng)
    if r < 0.9852:
        return gen_deep(rng)
    if r < 0.987:
        return {"mod": "corelibs", "fn": "dsc.isdata", "x": ["odd", rng.choice(["property", "function", "int", "SetOnly", "DelOnly", "Both", "GetOnly", "method_descriptor", "member_descriptor", "getset_descriptor", "wrapper_descriptor", "Plain", "type"])]}
    n = rng.randrange(len(REAL))
    T, k = REAL[n]
    kind, tp, flags, name, doc = shim.info(vars(T)[k])
    return {"mod": "corelibs", "fn": "dsc.real", "n": n, "kind": KIND[kind], "type": tp, "qualname": T.__qualname__, "name": name, "flags": flags, "doc": doc}


if __name__ == "__main__":
    common.main(gen_case, run_python)
