"""Differential test of the slot-level functions of `Objects/object.c`: PyObject_Repr,
PyObject_Str, PyObject_RichCompare, PyObject_RichCompareBool, PyObject_IsTrue, PyObject_GetAttr,
PyObject_GetOptionalAttr, _PyObject_GenericGetAttrWithDict, _PyObject_GetMethod,
_PyObject_GetMethodStackRef (through PyObject_VectorcallMethod), _PyObject_GetDictPtr,
PyUnstable_IsImmortal and PyRefTracer_SetTracer/GetTracer (`TypeObj/ObjProtoDiff.lean`).

The functions are called through `ctypes.pythonapi`, so an argument can be NULL. The classes of a
case hold scripts: every `__repr__`, `__eq__`, `__get__`, ... logs its call, may assign the
`__class__` of an instance, and returns an object of the pool or raises. A slot Python always
fills (`tp_repr`, `tp_richcompare`, `tp_getattro`, ...) is emptied by writing NULL into the type.
Compared: the result (the object itself, not its text), or the exception with its `name` and
`obj`, the log, and the classes of the instances afterwards.
"""

import ctypes
import gc
import os
import sys
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402

P = ctypes.pythonapi
# objects go in by address: converting an argument to `py_object` looks up its `__class__`
VP, PO = ctypes.c_void_p, ctypes.py_object


def cfn(name, res, *args):
    f = getattr(P, name)
    f.restype, f.argtypes = res, args
    return f


Repr = cfn("PyObject_Repr", VP, VP)
Str = cfn("PyObject_Str", VP, VP)
RC = cfn("PyObject_RichCompare", VP, VP, VP, ctypes.c_int)
RCB = cfn("PyObject_RichCompareBool", ctypes.c_int, VP, VP, ctypes.c_int)
IsTrue = cfn("PyObject_IsTrue", ctypes.c_int, VP)
GetAttr = cfn("PyObject_GetAttr", VP, VP, VP)
OptAttr = cfn("PyObject_GetOptionalAttr", ctypes.c_int, VP, VP, VP)
Generic = cfn("_PyObject_GenericGetAttrWithDict", VP, VP, VP, VP, ctypes.c_int)
GetMethod = cfn("_PyObject_GetMethod", ctypes.c_int, VP, VP, VP)
VCMethod = cfn("PyObject_VectorcallMethod", VP, VP, VP, ctypes.c_size_t, VP)
DictPtr = cfn("_PyObject_GetDictPtr", VP, VP)
Immortal = cfn("PyUnstable_IsImmortal", ctypes.c_int, VP)
IncRef = cfn("Py_IncRef", None, VP)
SetTracer = cfn("PyRefTracer_SetTracer", ctypes.c_int, VP, VP)
GetTracer = cfn("PyRefTracer_GetTracer", VP, VP)
libc = ctypes.CDLL(None)
# harmless as tracers: they do not look at the object
TRACERS = [0, ctypes.cast(libc.labs, VP).value, ctypes.cast(libc.toupper, VP).value]

# offsets in PyTypeObject, 64-bit
OFF = {"getattr": 64, "repr": 88, "as_sequence": 104, "as_mapping": 112, "str": 136, "getattro": 144,
       "flags": 168, "richcompare": 200, "dictoffset": 288}


def poke(T, slot, value=0):
    ctypes.c_ssize_t.from_address(id(T) + OFF[slot]).value = value


def peek(T, slot):
    return ctypes.c_ssize_t.from_address(id(T) + OFF[slot]).value


def poke_sub(T, struct, value=0):
    """mp_length and sq_length are the first fields of their structs."""
    ctypes.c_ssize_t.from_address(peek(T, struct)).value = value


GET_ITEM_STRING = ctypes.cast(P.PyMapping_GetItemString, VP).value

LOG, REC, IDS, INST, TYPES = [], [], {}, [], []


class S(str):
    __module__ = "pf"


class C:
    def __init__(self, n):
        self.n = n

    def __call__(self, *a):
        REC.append((self.n, a))


NL = type("é" * 150, (), {})


def fn(*a):
    REC.append(("fn", a))


class cmsub(classmethod):
    pass


class smsub(staticmethod):
    pass


class MyAE(AttributeError):
    pass


class HookAE(AttributeError):
    def __init__(self, mode):
        super().__init__("boom")
        self.__dict__["mode"] = mode

    def __setattr__(self, k, v):
        LOG.append("hk:" + k)
        m = self.__dict__["mode"]
        if (m, k) in ((5, "name"), (6, "obj")):
            raise ValueError("hook")
        if (m, k) == (9, "name"):
            raise AttributeError("hk")
        if m != 7:
            super().__setattr__(k, v)


POOL = {"v0": 5, "v1": 0, "v2": "abc", "v3": S("sub"), "v4": "", "v5": [1, 2, 3], "v6": object(),
        "c0": C("c0"), "c1": C("c1"), "n0": "attr", "n1": S("attr"), "n3": "\ud800", "n4": "éé€x",
        "n6": NL(), "q": "q", "fn": fn,
        "None": None, "True": True, "False": False, "NotImpl": NotImplemented}


def mk_exn(n):
    if n == 0:
        return ValueError("boom")
    if n == 1:
        return AttributeError("boom")
    if n == 2:
        return MyAE("boom")
    if n == 3:
        return AttributeError("boom", name="q", obj=POOL["v0"])
    if n == 4:
        return AttributeError("boom", obj=None)
    if n == 8:
        return KeyError("boom")
    return HookAE(n)


def ident(x):
    if type(x) is types.MethodType and x.__func__ is fn:
        return "b:" + ident(x.__self__)
    return IDS.get(id(x), "?")


def get(r):
    return POOL[r] if r in POOL else (INST[int(r[1:])] if r[0] == "o" else int(r))


def run(sc, ev):
    LOG.append(ev)
    if sc.get("c"):
        i, t = sc["c"]
        INST[i].__class__ = TYPES[t]
    if "x" in sc:
        raise mk_exn(sc["x"])
    return get(sc["r"])


OPS = ["<", "<=", "==", "!=", ">", ">="]
DUNDER = ["__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__"]
BASES = {"inline": object, "managed": tuple, "pos": Exception, "none": object, "negt": tuple, "negb": bytes}


def mk_type(t, c):
    ns = {"__module__": "pf"}
    T = f"T{t}"
    if c.get("repr"):
        ns["__repr__"] = lambda self: run(c["repr"], f"repr:{T}:{ident(self)}")
    if c.get("str"):
        ns["__str__"] = lambda self: run(c["str"], f"str:{T}:{ident(self)}")
    if c.get("cmp"):
        for d, o in zip(DUNDER, OPS):
            ns[d] = lambda self, u, o=o: run(c["cmp"], f"cmp:{T}:{ident(self)}:{ident(u)}:{o}")
        ns["__hash__"] = object.__hash__
    if c.get("nb"):
        ns["__bool__"] = lambda self: run(c["nb"], f"bool:{T}:{ident(self)}")
    if c.get("len"):
        ns["__len__"] = lambda self: run(c["len"], f"len:{T}:{ident(self)}")
    if c.get("ga"):
        ns["__getattribute__"] = lambda self, n: run(c["ga"], f"ga:{T}:{ident(self)}")
    if c.get("gi"):
        ns["__getitem__"] = lambda self, n: run(c["gi"], f"gi:{T}:{ident(self)}:{n}")
    if c.get("flavor", "inline") in ("none", "negt", "negb"):
        ns["__slots__"] = ()
    base = TYPES[c["base"]] if c.get("base") is not None else BASES[c.get("flavor", "inline")]
    return type(c["name"], (base,), ns)


def poke_type(T, c):
    if not c.get("repr"):
        poke(T, "repr")
    if not c.get("str"):
        poke(T, "str")
    if not c.get("cmp"):
        poke(T, "richcompare")
    if c.get("mpnull") or not c.get("len"):
        poke_sub(T, "as_mapping")
    if c.get("sqnull") or not c.get("len"):
        poke_sub(T, "as_sequence")
    if not c.get("nb"):
        ctypes.c_ssize_t.from_address(peek_number(T) + 9 * 8).value = 0
    if c.get("gak") == "null":
        poke(T, "getattro")
        if c.get("gi"):
            poke(T, "getattr", GET_ITEM_STRING)


def peek_number(T):
    return ctypes.c_ssize_t.from_address(id(T) + 96).value


def mk_attr(t, a):
    if a["k"] == "plain":
        return get(a["r"])
    if a["k"] != "desc":
        d = {"fn": lambda f: f, "cm": classmethod, "cmsub": cmsub, "sm": staticmethod, "smsub": smsub}[a["k"]](fn)
    else:
        ns = {"__call__": lambda self, *b: REC.append((f"d{t}", b))}
        if a.get("get"):
            ns["__get__"] = lambda self, o, ty: run(a["get"], f"get:{ident(o)}:{ident(ty)}")
        if a.get("set"):
            ns["__set__"] = lambda self, o, v: LOG.append("set")
        D = type("D", (), ns)
        if a.get("flag"):
            poke(D, "flags", peek(D, "flags") | 1 << 17)
        d = D()
    if a["k"] != "fn":
        IDS[id(d)] = f"d{t}"
        KEEP.append(d)
    return d


class Key:
    def __init__(self, sc):
        self.sc = sc

    def __hash__(self):
        return hash("attr")

    def __eq__(self, o):
        return run(self.sc, "eq")


def mk_dict(d):
    k = d.get("k", "absent")
    if k == "hit":
        return {"attr": get(d["r"])}
    if k == "eq":
        return {Key(d["sc"]): get(d["r"])}
    return {"other": 1}


KEEP = []


def setup(case):
    LOG.clear(), REC.clear(), IDS.clear(), INST.clear(), TYPES.clear(), KEEP.clear()
    for k, v in POOL.items():
        IDS[id(v)] = k
    for t, c in enumerate(case["types"]):
        T = mk_type(t, c)
        TYPES.append(T)
        IDS[id(T)] = f"T{t}"
    for i, o in enumerate(case["objs"]):
        T, c = TYPES[o["t"]], case["types"][o["t"]]
        fl = c.get("flavor", "inline")
        x = T.__new__(T, (0,) * o.get("size", 0)) if fl in ("managed", "negt") else (
            T.__new__(T, bytes(o.get("size", 0))) if fl == "negb" else T.__new__(T))
        INST.append(x)
        IDS[id(x)] = f"o{i}"
        d = o.get("dict", {})
        if o.get("inv") or (fl in ("managed", "pos") and o.get("has")):
            x.__dict__ = mk_dict(d)
        elif d.get("k") == "hit":
            object.__setattr__(x, "attr", get(d["r"]))
        if o.get("has") and fl == "inline":
            object.__getattribute__(x, "__dict__")
    for t, c in enumerate(case["types"]):
        if c.get("attr"):
            type.__setattr__(TYPES[t], "attr", mk_attr(t, c["attr"]))
    for t, c in enumerate(case["types"]):
        poke_type(TYPES[t], c)
    km = case.get("km")
    if "v" in case and case["v"] == "K":
        K = type("K", (), {"attr": type("G", (), {"__get__": lambda self, o, ty: run(km, "km")})()} if km else {})
        IDS[id(K)] = "K"
        return K
    if "v" in case and case["v"] == "M":
        M = types.ModuleType("M")
        if km:
            def ga(n):
                if n == "attr":
                    return run(km, "km")
                raise AttributeError(f"module 'M' has no attribute '{n}'")
            M.__getattr__ = ga
        IDS[id(M)] = "M"
        return M
    return None


def obj(r):
    return INST[int(r[1:])] if r[0] == "o" and r[1:].isdigit() else POOL[r]


def addr(r):
    return None if r is None else id(obj(r))


def out(p, v=None):
    """The object at the address `p`; a new str is its text."""
    if p is None:
        return None
    x = ctypes.cast(p, PO).value
    n = ident(x)
    if n == "?" and type(x) is str:
        return {"str": x if v is None else x.replace(hex(id(v)), "0xadd")}
    return n


def call(case, special):
    f = case["fn"]
    if f in ("obj_repr", "obj_str"):
        p = (Repr if f == "obj_repr" else Str)(addr(case["v"]))
        return out(p, obj(case["v"]) if case["v"] else None)
    if f == "obj_rc":
        return out(RC(addr(case["v"]), addr(case["u"]), case["op"]))
    if f == "obj_rcbool":
        return bool(RCB(addr(case["v"]), addr(case["u"]), case["op"]))
    v = special if special is not None else obj(case["v"])
    if f == "obj_true":
        return bool(IsTrue(id(v)))
    if f == "obj_dictptr":
        T, neg = type(v), case["types"][0].get("flavor", "").startswith("neg")
        if neg:
            poke(T, "dictoffset", case["types"][0]["dictoffset"])
        p = DictPtr(id(v))
        if neg:
            poke(T, "dictoffset", 0)
        if p is None:
            return None
        if p - id(v) == -24:
            return ["managed", VP.from_address(p).value is not None]
        return p - id(v)
    n = POOL[case["name"]]
    if f == "obj_getattr":
        return out(GetAttr(id(v), id(n)))
    if f == "obj_generic":
        g = mk_dict(case["given"]) if case["given"] else None
        return out(Generic(id(v), id(n), None if g is None else id(g), case["sup"]))
    r = VP()
    if f == "obj_optattr":
        rc = OptAttr(id(v), id(n), ctypes.addressof(r))
        assert rc == (r.value is not None)
        return out(r.value)
    if f == "obj_getmethod":
        exc, code = None, 0  # an exception replaces the return value, which is 0 then
        try:
            code = GetMethod(id(v), id(n), ctypes.addressof(r))
        except BaseException as e:
            exc = enc_exn(e)
        return {"code": code, "method": out(r.value), "exc": exc}
    if f == "obj_callmethod":
        args = (VP * 1)(id(v))
        VCMethod(id(n), ctypes.addressof(args), 1, None)
        (callee, args), = REC
        return {"callee": callee, "args": [ident(a) for a in args]}


def enc_exn(e):
    a = isinstance(e, AttributeError)
    fld = lambda k: (lambda x: None if x is None else ident(x))(AttributeError.__dict__[k].__get__(e)) if a else None
    return {"cls": type(e).__name__, "msg": str(e).replace("\ud800", "?S"), "name": fld("name"), "obj": fld("obj")}


def run_python(case):
    if case["fn"] == "obj_immortal":
        w = int(case["word"])
        buf = (ctypes.c_longlong * 2)(w, id(object))
        a = bool(Immortal(ctypes.addressof(buf)))
        for _ in range(case["inc"]):
            IncRef(ctypes.addressof(buf))
        return {"ok": [a, str(buf[0]), bool(Immortal(ctypes.addressof(buf)))]}
    if case["fn"] == "obj_tracer":
        res = []
        try:
            for o in case["ops"]:
                if o[0] == "set":
                    res.append(SetTracer(TRACERS[o[1]] or None, o[2]))
                else:
                    d = VP(77)
                    f = GetTracer(ctypes.addressof(d) if o[1] else None)
                    assert o[1] or d.value == 77
                    res.append([TRACERS.index(f or 0), (d.value or 0) if o[1] else None])
        finally:
            SetTracer(None, None)
        return {"ok": res}
    special = setup(case)
    try:
        r = call(case, special)
    except BaseException as e:
        r = enc_exn(e)
    return {"ok": {"r": r, "log": list(LOG), "types": [TYPES.index(type(o)) for o in INST]}}


# ---------------------------------------------------------------- cases

VALS = ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "None", "True", "False", "NotImpl"]
CALLABLES = ["c0", "c1"]
NAMES = ["A", "Point", "x" * 100, "y" * 101, "é" * 60, "z" * 98 + "€€", "a" * 210]


def gen_script(rng, refs, ncls, nobj, change=True, exns=(0, 1, 2, 3, 4, 5, 6, 7, 8, 9)):
    sc = {}
    if rng.random() < 0.3:
        sc["x"] = rng.choice(exns)
    else:
        sc["r"] = rng.choice(refs)
    if change and rng.random() < 0.2:
        sc["c"] = [rng.randrange(nobj), rng.randrange(ncls)]
    return sc


def maybe(rng, p, f):
    return f() if rng.random() < p else None


def gen_proto(rng, fn):
    nt, no = rng.randint(1, 3), rng.randint(1, 2)
    osc = ["o0", "o%d" % (no - 1)]
    typ = []
    for t in range(nt):
        sc = lambda refs, **k: gen_script(rng, refs, nt, no, **k)
        c = {"name": rng.choice(NAMES), "base": rng.randrange(t) if t and rng.random() < 0.7 else None}
        if fn in ("obj_repr", "obj_str"):
            refs = ["v2", "v3", "v4"] * 2 + VALS + osc
            c["repr"] = maybe(rng, 0.7, lambda: sc(refs))
            c["str"] = maybe(rng, 0.6, lambda: sc(refs))
        if fn in ("obj_rc", "obj_rcbool"):
            c["cmp"] = maybe(rng, 0.75, lambda: sc(["NotImpl"] * 12 + VALS + osc))
        if fn in ("obj_rcbool", "obj_true"):
            c["nb"] = maybe(rng, 0.4, lambda: sc(["True", "False"]))
            c["len"] = maybe(rng, 0.7, lambda: sc(["0", "1", "7", str(2 ** 63 - 1)]))
            c["mpnull"], c["sqnull"] = rng.random() < 0.4, rng.random() < 0.3
        typ.append(c)
    case = {"mod": "typeobj", "fn": fn, "types": typ, "objs": [{"t": rng.randrange(nt)} for _ in range(no)]}
    pick = lambda: rng.choice(osc)
    if fn in ("obj_repr", "obj_str"):
        case["v"] = rng.choice(osc * 8 + [None] + (["v2", "v4"] if fn == "obj_str" else []))
    elif fn == "obj_true":
        case["v"] = rng.choice(osc * 8 + VALS)
    else:
        case["v"], case["u"] = [None if rng.random() < 0.03 else pick() for _ in range(2)]
        case["op"] = rng.randrange(6)
    return case


SAMPLE = {}


def layout(fl):
    """dictoffset, basicsize and itemsize of a class of the flavor."""
    if fl not in SAMPLE:
        T = type("T", (BASES[fl],), {"__slots__": ()} if fl in ("none", "negt", "negb") else {})
        SAMPLE[fl] = T.__dictoffset__, T.__basicsize__, T.__itemsize__
    return SAMPLE[fl]


def gen_cont(rng, refs, nt, no, change, eq=True):
    k = rng.choice(["absent", "hit", "eq", "eq"] if eq else ["absent", "hit"])
    d = {"k": k}
    if k != "absent":
        d["r"] = rng.choice(refs)
    if k == "eq":
        d["sc"] = gen_script(rng, ["True", "False"], nt, no, change)
    return d


def gen_attr(rng, fn):
    method = fn in ("obj_callmethod",)
    refs = CALLABLES if method else VALS
    plain = rng.random() < 0.7
    nt, no = (rng.randint(1, 3), rng.randint(1, 2)) if plain else (1, 1)
    typ = []
    for t in range(nt):
        sc = lambda **k: gen_script(rng, refs, nt, no, plain, **k)
        fl = "inline" if plain else rng.choice(["managed", "pos", "none"])
        d, b, i = layout(fl)
        c = {"name": rng.choice(NAMES), "base": None, "flavor": fl, "dictoffset": d, "basicsize": b, "itemsize": i,
             "gak": "generic"}
        r = rng.random()
        if fn != "obj_generic" and r < 0.35:
            if r < 0.15:
                c["gak"], c["ga"] = "other", sc()
            else:
                c["gak"], c["gi"] = "null", maybe(rng, 0.6, sc)
        a = rng.random()
        if a < 0.1:
            c["attr"] = None
        elif a < 0.25:
            c["attr"] = {"k": "plain", "r": rng.choice(refs)}
        elif a < 0.5:
            c["attr"] = {"k": rng.choice(["fn", "cm", "cmsub", "sm", "smsub"])}
        else:
            c["attr"] = {"k": "desc", "get": maybe(rng, 0.8, sc), "set": rng.random() < 0.35, "flag": rng.random() < 0.2}
        typ.append(c)
    objs = []
    for _ in range(no):
        t = rng.randrange(nt)
        fl = typ[t]["flavor"]
        o = {"t": t, "size": rng.randrange(4) if fl == "managed" else 0}
        if fl == "inline":
            o["inv"] = rng.random() < 0.5
            o["has"] = o["inv"] or rng.random() < 0.4
            o["dict"] = gen_cont(rng, refs, nt, no, plain, o["inv"])
        elif fl != "none":
            o["has"] = rng.random() < 0.7
            o["dict"] = gen_cont(rng, refs, nt, no, plain) if o["has"] else {"k": "absent"}
        objs.append(o)
    case = {"mod": "typeobj", "fn": fn, "types": typ, "objs": objs, "v": "o0",
            "name": rng.choice(["n0"] * 12 + ["n1"] * 3 + ["n3", "n4", "v4", "v0", "n6", "None"])}
    if fn != "obj_generic" and rng.random() < 0.2:
        case["v"] = rng.choice(["K", "M"])
        case["km"] = maybe(rng, 0.7, lambda: gen_script(rng, refs, nt, no, False))
    if fn == "obj_generic":
        case["sup"] = rng.random() < 0.5
        case["given"] = maybe(rng, 0.25, lambda: gen_cont(rng, refs, nt, no, plain))
    return case


def gen_dictptr(rng):
    fl = rng.choice(["inline", "inline", "managed", "pos", "none", "negt", "negb"])
    d, b, i = layout(fl)
    n = rng.randrange(20) if fl in ("managed", "negt", "negb") else 0
    has = fl in ("inline", "managed", "pos") and rng.random() < 0.5
    return {"mod": "typeobj", "fn": "obj_dictptr", "v": "o0",
            "types": [{"name": "A", "base": None, "flavor": fl, "basicsize": b, "itemsize": i,
                       "dictoffset": -8 * rng.randint(1, 3) if fl.startswith("neg") else d}],
            "objs": [{"t": 0, "size": n, "has": has, "inv": fl == "inline" and has and rng.random() < 0.5,
                      "dict": {"k": "absent"}}]}


def gen_case(rng):
    r = rng.random()
    if r < 0.45:
        return gen_proto(rng, rng.choice(["obj_repr", "obj_str", "obj_rc", "obj_rc", "obj_rcbool", "obj_true"]))
    if r < 0.92:
        return gen_attr(rng, rng.choice(["obj_getattr", "obj_optattr", "obj_generic", "obj_getmethod", "obj_callmethod"]))
    if r < 0.96:
        return gen_dictptr(rng)
    if r < 0.98:
        lo = rng.choice([1, 2, 2 ** 31 - 2, 2 ** 31 - 1, 2 ** 31, 3 * 2 ** 30 - 1, 3 * 2 ** 30, 2 ** 32 - 1, rng.randrange(2 ** 32)])
        return {"mod": "typeobj", "fn": "obj_immortal", "word": str(rng.choice([0, 1, 5, -1, -2 ** 31, 2 ** 28]) * 2 ** 32 + lo),
                "inc": rng.randrange(4)}
    ops = [["set", rng.randrange(3), rng.randrange(10 ** 6)] if rng.random() < 0.5 else ["get", rng.random() < 0.7]
           for _ in range(rng.randint(1, 6))]
    return {"mod": "typeobj", "fn": "obj_tracer", "ops": ops}


def probes():
    """How often one lookup of "attr" compares with an unequal key of the same hash. The probe
    sequence of an 8-slot table can come back to the slot for some values of `hash("attr")`."""
    n = []

    class Never:
        def __hash__(self):
            return hash("attr")

        def __eq__(self, o):
            n.append(o)
            return False

    {Never(): 1}.get("attr")
    return len(n)


if __name__ == "__main__":
    # The model takes the dict lookup as one step, which logs one `eq`. Restart with another string
    # hash where a lookup compares twice, instead of hiding a repeated `eq`, which would also hide
    # a second lookup by the function under test.
    if probes() != 1:
        os.environ["PYTHONHASHSEED"] = str((int(os.environ.get("PYTHONHASHSEED", "0").replace("random", "0")) + 1) % 2 ** 32)
        os.execv(sys.executable, [sys.executable, *sys.argv])
    gc.disable()
    main(gen_case, run_python, default_cases=20000)
