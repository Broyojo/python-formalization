"""Differential test of nine functions of `Objects/descrobject.c`: descr_check, method_get,
wrapperdescr_get, descr_reduce, wrapper_richcompare, wrapper_hash, wrapper_reduce,
property_descr_get and property_copy (`TypeObj/DescrObjDiff.lean`).

The slots are called by address through ctypes, so `obj` and `type` can be NULL. Descriptors are
real ones, and ones made with PyDescr_NewMethod and PyDescr_NewWrapper for classes of the case,
with any name, any calling convention and a `d_name` that is not a str or is NULL. The `__repr__`
of a property name or qualified name, the getter, the class property_copy calls and the frame's
builtins are scripts: each logs its call, may rename or re-initialise the property or rename the
class of the object, and answers an object or raises. The fields of the new objects are read from
memory. wrapper_hash runs on a wrapper made in a buffer, with any two addresses.
"""

import array
import ctypes
import gc
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402

P = ctypes.pythonapi
VP, PO, INT = ctypes.c_void_p, ctypes.py_object, ctypes.c_int
PF = ctypes.PYFUNCTYPE


def word(a, off):
    return ctypes.c_size_t.from_address(a + off).value


def poke(a, off, v):
    ctypes.c_size_t.from_address(a + off).value = v


def slot(T, off, res, *args):
    return PF(res, *args)(word(id(T), off))


class MethodDef(ctypes.Structure):
    _fields_ = [("name", ctypes.c_char_p), ("meth", VP), ("flags", INT), ("doc", ctypes.c_char_p)]


class WrapperBase(ctypes.Structure):
    _fields_ = [("name", ctypes.c_char_p), ("offset", INT), ("function", VP), ("wrapper", VP),
                ("doc", ctypes.c_char_p), ("flags", INT), ("name_strobj", VP)]


MD, WD, MW = type(str.lower), type(int.__add__), type((1).__add__)
RICH, HASH, DGET = 200, 120, 272
GET = {T: slot(T, DGET, VP, VP, VP, VP) for T in (MD, WD, property)}
CMP = slot(MW, RICH, PO, VP, VP, INT)
HASHW = slot(MW, HASH, ctypes.c_ssize_t, VP)
P.PyDescr_NewMethod.restype = P.PyDescr_NewWrapper.restype = PO
P.PyDescr_NewMethod.argtypes = [PO, VP]
P.PyDescr_NewWrapper.argtypes = [PO, VP, VP]
NOP = ctypes.cast(P.Py_IncRef, VP).value  # never called

LOG = []


def obj_at(p):
    return ctypes.cast(p, PO).value


def result(thunk):
    try:
        return thunk()
    except BaseException as e:
        return {"cls": type(e).__name__, "msg": str(e)}


# ---------------------------------------------------------------- descr_check and the two gets

class Arr(array.array):
    pass


class Str(str):
    pass


REAL = {"str.lower": str.lower, "list.append": list.append, "dict.get": dict.get, "str.split": str.split,
        "array.extend": array.array.extend, "array.fromfile": array.array.fromfile, "int.__add__": int.__add__,
        "object.__repr__": object.__repr__, "str.__len__": str.__len__}
VALS = {"five": 5, "true": True, "abc": "abc", "sub": Str("x"), "list": [1], "dict": {}, "arr": array.array("i"),
        "Arr": Arr("i"), "None": None, "int": int, "type": type}


def tid(T):
    return T.__name__


def real_type(T):
    return {"id": tid(T), "name": ctypes.c_char_p.from_address(id(T) + 24).value.decode(), "mro": [tid(B) for B in T.__mro__]}


def gen_real(rng):
    k = rng.choice(list(REAL))
    d = REAL[k]
    T = d.__objclass__
    good = [n for n, v in VALS.items() if isinstance(v, T)]
    o = rng.choice(good) if rng.random() < 0.6 else rng.choice([None, *VALS])
    t = rng.choice([None, *VALS])
    types = {tid(X): real_type(X) for X in [T, *(type(v) for v in VALS.values())]}
    return {"mod": "typeobj", "fn": "dsc_get", "real": k, "kind": "method" if type(d) is MD else "wrapper",
            "dtype": tid(T), "dname": d.__name__, "ml": d.__name__,
            "flags": MethodDef.from_address(word(id(d), 40)).flags if type(d) is MD else 0,
            "obj": o, "type": t, "types": list(types.values()),
            "vals": {n: tid(type(v)) for n, v in VALS.items()}, "istype": ["int", "type"]}


NAMES = ["A", "Point", "x" * 100, "y" * 101, "é" * 60, "z" * 98 + "€€", "a" * 210]
FLAGS = [1, 3, 0x80, 0x82, 4, 8] * 3 + [0x282] * 14 + [0, 2, 5, 0x200, 0x201, 0x280, 0x83, 0x292, 0x24, 0xc]


def gen_made(rng):
    n = rng.randint(1, 4)
    types = []
    for i in range(n):
        b = rng.randrange(i) if i and rng.random() < 0.6 else None
        types.append({"id": f"T{i}", "name": rng.choice(NAMES), "base": b,
                      "mro": [f"T{i}"] + (types[b]["mro"] if b is not None else ["object"])})
    wrapper = rng.random() < 0.3
    objs = [f"o{i}" for i in range(n)]
    ml = rng.choice(["m", "name", "é", "%s", ""])
    dn = rng.choice(["real"] * 6 + ["null", "int"])
    pick = [None, *objs, *objs, "five"]
    return {"mod": "typeobj", "fn": "dsc_get", "real": None, "kind": "wrapper" if wrapper else "method",
            "dtype": f"T{rng.randrange(n)}", "dname": {"real": ml, "null": None, "int": 7}[dn], "ml": ml,
            "flags": 0 if wrapper else rng.choice(FLAGS), "obj": rng.choice(pick),
            "type": rng.choice(pick + [f"T{i}" for i in range(n)]), "types": types + [real_type(int)],
            "vals": {**{o: f"T{o[1:]}" for o in objs}, "five": "int"},
            "istype": [t["id"] for t in types], "liar": rng.random() < 0.3}


def run_get(c):
    keep = []
    if c["real"]:
        d, look = REAL[c["real"]], dict(VALS)
        ml = word(id(d), 40)
    else:
        look, TS = {"five": 5}, {}
        for t in c["types"][:-1]:
            ns = {}
            if c["liar"]:
                ns["__class__"] = property(lambda self: TS[c["dtype"]])
            T = TS[t["id"]] = type(t["name"], (TS[f"T{t['base']}"],) if t["base"] is not None else (), ns)
            look[t["id"]] = T
            look["o" + t["id"][1:]] = T.__new__(T)
        D = TS[c["dtype"]]
        if c["kind"] == "method":
            m = MethodDef(c["ml"].encode(), NOP, 4, None)
            d = P.PyDescr_NewMethod(D, ctypes.addressof(m))
            m.flags = c["flags"]
        else:
            m = WrapperBase(c["ml"].encode(), 0, None, NOP, None, 0, None)
            d = P.PyDescr_NewWrapper(D, ctypes.addressof(m), NOP)
        ml = ctypes.addressof(m)
        keep.append(m)
    real_name = word(id(d), 24)
    seven = 7
    try:
        if not c["real"] and c["dname"] is None:
            poke(id(d), 24, 0)
        elif c["dname"] == 7:
            poke(id(d), 24, id(seven))
        addr = lambda k: None if c[k] is None else id(look[c[k]])

        def call():
            p = GET[type(d)](id(d), addr("obj"), addr("type"))
            if p == id(d):
                return "self"
            r = obj_at(p)
            name = lambda a: None if a == 0 else next((k for k, v in look.items() if id(v) == a), "?")
            if type(r) is MW:
                return {"wrapper": word(p, 16) == id(d), "self": name(word(p, 24))}
            big = type(r).__name__ == "builtin_method"
            cls = word(p, 56) if big else 0
            dt = word(id(d), 16)
            return {"ml": word(p, 16) == ml, "self": name(word(p, 24)), "module": word(p, 32) == 0,
                    "cls": (cls == dt) if big else None}
        return result(call)
    finally:
        poke(id(d), 24, real_name)


# ---------------------------------------------------------------- the two __reduce__

class BD(dict):
    def __init__(self, mode):
        self.mode = mode

    def __getitem__(self, k):
        LOG.append(f"look:{k}")
        if self.mode == "raise":
            raise ValueError("bd")
        if self.mode == "key":
            raise KeyError(k)
        if self.mode == "attr":
            raise AttributeError("other")
        return 7


WSELF = {"five": 5, "abc": "abc", "list": [1]}
WRAPS = {"five.__add__": (5).__add__, "five.__repr__": object.__repr__.__get__(5), "abc.__len__": "abc".__len__,
         "list.__iter__": WSELF["list"].__iter__}


def gen_reduce(rng):
    c = {"mod": "typeobj", "fn": "dsc_reduce", "builtins": rng.choice(["normal", "dict", "empty", "raise", "key", "attr", "ret"])}
    if rng.random() < 0.5:
        k = rng.choice(list(WRAPS))
        return {**c, "w": k, "self": k.split(".")[0], "dtype": tid(WRAPS[k].__objclass__), "name": k.split(".")[1], "null": False}
    k = rng.choice(list(REAL))
    return {**c, "w": None, "real": k, "dtype": tid(REAL[k].__objclass__), "name": REAL[k].__name__, "null": rng.random() < 0.15}


def run_reduce(c):
    LOG.clear()
    x = WRAPS[c["w"]] if c["w"] else REAL[c["real"]]
    m = c["builtins"]
    b = {"normal": __builtins__ if isinstance(__builtins__, dict) else vars(__builtins__), "dict": {"getattr": 7}, "empty": {}}.get(m)
    g = {"__builtins__": BD(m) if b is None else b, "x": x}
    code = compile("r = x.__reduce__()", "x", "exec")

    def call():
        exec(code, g)
        f, (o, n) = r = g["r"]
        assert type(r) is tuple and type(r[1]) is tuple
        w = "self" if c["w"] and o is x.__self__ else o.__name__
        return [{getattr: "getattr", 7: "7"}[f], w, n]
    old = word(id(x), 24)
    try:
        if c["null"]:
            poke(id(x), 24, 0)
        r = result(call)
    finally:
        poke(id(x), 24, old)
    return {"r": r, "log": list(LOG)}


# ---------------------------------------------------------------- wrapper_richcompare, wrapper_hash

class Eq(int):
    """Its __eq__, __repr__ and __hash__ are never to run."""
    def __eq__(self, o):
        LOG.append("eq")
        return True

    def __hash__(self):
        LOG.append("hash")
        raise ValueError("hash")


E1, E2 = Eq(1), Eq(1)
DS = {"int.__add__": int.__add__, "int.__sub__": int.__sub__, "object.__repr__": object.__repr__}
SS = {"e1": E1, "e2": E2, "five": 5}
OTHERS = {"x5": 5, "xm": "abc".lower, "xd": int.__add__, "xn": None}


def gen_cmp(rng):
    a, b = [rng.choice(list(OTHERS)) if rng.random() < 0.12 else [rng.choice(list(DS)), rng.choice(list(SS))] for _ in range(2)]
    if rng.random() < 0.35:
        b = a
    return {"mod": "typeobj", "fn": "dsc_cmp", "a": a, "b": b, "op": rng.choice([0, 1, 2, 2, 2, 3, 3, 3, 4, 5]),
            "same": rng.random() < 0.3}


def run_cmp(c):
    LOG.clear()
    mk = lambda x: OTHERS[x] if isinstance(x, str) else DS[x[0]].__get__(SS[x[1]])
    a = mk(c["a"])
    b = a if c["same"] and c["a"] == c["b"] else mk(c["b"])
    r = CMP(id(a), id(b), c["op"])
    return {"r": "NotImplemented" if r is NotImplemented else r, "log": list(LOG)}


ADDR = [0, 1, 15, 16, 17, 2 ** 64 - 1, 2 ** 64 - 17, 2 ** 64 - 16, 2 ** 63, 2 ** 60, 2 ** 63 - 1]


def gen_hash(rng):
    a = rng.choice(ADDR) if rng.random() < 0.4 else rng.randrange(2 ** 64)
    r = rng.random()
    b = a if r < 0.1 else a ^ (2 ** 64 - 1) if r < 0.35 else rng.choice(ADDR) if r < 0.5 else id(rng.choice(list(DS.values())))
    return {"mod": "typeobj", "fn": "dsc_hash", "self": str(a), "descr": str(b)}


def run_hash(c):
    buf = (ctypes.c_size_t * 4)(1, id(MW), int(c["descr"]), int(c["self"]))
    r = HASHW(ctypes.addressof(buf))
    real = E1.__add__  # and the way through hash(), on a real wrapper
    LOG.clear()
    x = (ctypes.c_size_t * 4)(1, id(MW), word(id(real), 16), word(id(real), 24))
    assert hash(real) == HASHW(ctypes.addressof(x)) and not LOG
    return str(r)


# ---------------------------------------------------------------- property

class S(str):
    __module__ = "pf"
    __qualname__ = "S"


class PSub(property):
    pass


CUR = {}


def effect(sc):
    for e in sc.get("eff", []):
        if e[0] == "name":
            CUR["p"].__name__ = CONST[e[1]]
        elif e[0] == "delname":
            del CUR["p"].__name__
        elif e[0] == "init":
            property.__init__(CUR["p"], CUR[e[1]])
        elif e[0] == "qual" and CUR["heap"]:
            type(CUR["o"]).__qualname__ = "Z"


def run_script(k, ev):
    LOG.append(ev)
    sc = CUR["scripts"][k]
    effect(sc)
    if "x" in sc:
        raise {"ValueError": ValueError, "AttributeError": AttributeError, "LookupError": LookupError}[sc["x"]]("boom")
    return CUR[sc["r"]] if sc["r"] in CUR else CONST[sc["r"]]


class R:
    __module__ = "pf"
    __qualname__ = "R"

    def __repr__(self):
        return run_script("name", "repr:name")


class SQ(str):
    __module__ = "pf"
    __qualname__ = "SQ"

    def __repr__(self):
        return run_script("qual", "repr:qual")


class PNew(property):
    def __new__(cls, *a):
        LOG.append("new:" + ",".join(ident(x) for x in a))
        r = run_script("new", "run")
        return property.__new__(cls) if r == "abc" else r

    def __init__(self, *a):
        LOG.append("init:" + ",".join(ident(x) for x in a))
        run_script("init", "run")


class C:
    """A callable; `doc` says what its `__doc__` does."""
    def __init__(self, k, doc):
        self.k, self.d = k, doc

    def __call__(self, *a):
        return run_script("call", f"call:{self.k}:" + ",".join(ident(x) for x in a))

    def __getattribute__(self, n):
        if n == "__doc__":
            d = object.__getattribute__(self, "d")
            LOG.append("doc:" + object.__getattribute__(self, "k"))
            if d == "raise":
                raise ValueError("doc")
            if d == "missing":
                raise AttributeError("doc")
            return CONST[d]
        return object.__getattribute__(self, n)


CONST = {"None": None, "foo": "foo", "it's": "it's", "S:bar": S("bar"), "5": 5, "True": True, "abc": "abc", "d1": "doc one", "d2": "doc two"}
FUNCS = {"c0": C("c0", "None"), "c1": C("c1", "d1"), "c2": C("c2", "raise"), "c3": C("c3", "missing"), "c4": C("c4", "5")}
P2 = property()


def ident(x):
    for t in (CUR, CONST, FUNCS):
        for k, v in t.items():
            if v is x and k not in ("heap", "scripts"):
                return k
    return "?"


def gen_script(rng, refs):
    sc = {"x": rng.choice(["ValueError", "AttributeError", "LookupError"])} if rng.random() < 0.3 else {"r": rng.choice(refs)}
    if rng.random() < 0.3:
        sc["eff"] = [rng.choice([["name", "foo"], ["name", "5"], ["delname"], ["init", "c0"], ["init", "c1"], ["qual"]])
                     for _ in range(rng.randint(1, 2))]
    return sc


PNAMES = [None, None, "foo", "it's", "S:bar", "5", "None", "R", "R", "R"]
FN = ["None", "c0", "c1", "c2", "c3", "c4"]


def gen_prop(rng, fn):
    get_ = rng.choice(FN if fn == "dsc_pcopy" else ["None", "None", "c0", "c1"])
    return {"mod": "typeobj", "fn": fn, "cls": rng.choice(["property", "PSub", "PNew"]),
            "init": [get_ if get_ != "c2" else "c1", rng.choice(FN[:3]), rng.choice(FN[:3]), rng.choice(["None", "None", "d1", "d2"])],
            "name": rng.choice(PNAMES), "qual": rng.choice(["C.D", "it's", "S:bar", "SQ", "SQ", None]),
            "scripts": {"name": gen_script(rng, ["foo", "S:bar", "it's", "5", "None"]),
                        "qual": gen_script(rng, ["foo", "S:bar", "it's", "5", "None"]),
                        "call": gen_script(rng, ["foo", "5", "None", "p", "o"]),
                        "new": gen_script(rng, ["abc", "abc", "abc", "p", "p2", "5", "None"]),
                        "init": gen_script(rng, ["None"])}}


def gen_pget(rng):
    c = gen_prop(rng, "dsc_pget")
    return {**c, "obj": rng.choice([None, "None", "o", "o", "o", "o", "o", "o"]), "type": rng.choice([None, "5"])}


def gen_pcopy(rng):
    return {**gen_prop(rng, "dsc_pcopy"), "meth": rng.choice(["getter", "setter", "deleter"]), "arg": rng.choice(FN)}


def fields(p):
    a = id(p)
    f = lambda off: None if word(a, off) == 0 else ident(obj_at(word(a, off)))
    d = None if type(p) is property else ident(vars(p)["__doc__"]) if "__doc__" in vars(p) else "absent"
    return {"get": f(16), "set": f(24), "del": f(32), "doc": f(40), "name": f(48),
            "gd": INT.from_address(a + 56).value, "dict": d}


def run_prop(c):
    global P2
    CUR.clear()
    P2 = property()
    CUR.update(scripts=c["scripts"], heap=c["qual"] is not None, p2=P2, **FUNCS, R=R())
    look = lambda k: CUR[k] if k in CUR else CONST[k]
    K = {"property": property, "PSub": PSub, "PNew": PNew}[c["cls"]]
    CUR["p"] = p = property.__new__(K)
    property.__init__(p, *(look(k) for k in c["init"]))
    if c["name"] is not None:
        p.__name__ = look(c["name"])
    if c["qual"] is None:
        CUR["o"] = 5.5
    else:
        T = type("T", (), {})
        T.__qualname__ = SQ("sq") if c["qual"] == "SQ" else CONST.get(c["qual"], c["qual"])
        CUR["o"] = T()
    LOG.clear()
    new = None
    if c["fn"] == "dsc_pget":
        adr = lambda k: None if k is None else id(look(k))

        def call():
            return ident(obj_at(GET[property](id(p), adr(c["obj"]), adr(c["type"]))))
        r = result(call)
    else:
        def call():
            nonlocal new
            x = getattr(property, c["meth"])(p, look(c["arg"]))
            if isinstance(x, property) and x is not p and x is not P2:
                new = x
                return "new"
            return ident(x)
        r = result(call)
    out = {"r": r, "log": list(LOG), "p": fields(p), "p2": fields(P2)}
    out["new"] = None if new is None else {**fields(new), "cls": type(new).__name__}
    return out


GEN = [(0.12, gen_real), (0.4, gen_made), (0.48, gen_reduce), (0.58, gen_cmp), (0.64, gen_hash), (0.82, gen_pget), (1, gen_pcopy)]
RUN = {"dsc_get": run_get, "dsc_reduce": run_reduce, "dsc_cmp": run_cmp, "dsc_hash": run_hash, "dsc_pget": run_prop, "dsc_pcopy": run_prop}


def gen_case(rng):
    r = rng.random()
    return next(g for p, g in GEN if r < p)(rng)


if __name__ == "__main__":
    gc.disable()
    main(gen_case, lambda c: {"ok": RUN[c["fn"]](c)}, default_cases=20000)
