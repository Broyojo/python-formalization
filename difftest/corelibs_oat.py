"""Objects/object.c, attributes: lean/PyLean/CoreLibs/Oat against the C functions, which ctypes calls.

A case is a list of operations on an int, on objects, and on their classes. The classes have values and descriptors under some names, a dict in the object, before it, at an offset or none, and special methods that log the call and give what the case says.
The slots of a class for C strings (tp_getattr, tp_setattr), which no class of Python has, are written into the class by ctypes: PyMapping_GetItemString() and PyMapping_SetItemString(), which call __getitem__ and __setitem__. The same way a class loses tp_getattro and tp_setattro, and a class of the layout tests gets another tp_dictoffset.
_PyObject_SetAttributeErrorContext() is seen in the exceptions of getattr() and of the others, _PyObject_ComputedDictPointer() by _PyObject_GetDictPtr() of a class without the flag for managed dicts."""

import _testcapi
import ctypes
import sys
import weakref

import common


class S:
    pass


class Boom(Exception):
    pass


class SS(str):
    pass


class KE2(KeyError):
    pass


class AE2(AttributeError):
    def __setattr__(self, name, value):
        S.log.append("AE2.__setattr__ %s %s" % (name, enc(value)))
        act(S.hook, "hook")


def make_exc(c, w):
    if c == "Named":
        return AttributeError(w, name="zz")
    if c == "Owned":
        return AttributeError(w, obj=1)
    return {"Boom": Boom, "AttributeError": AttributeError, "AE2": AE2, "KeyError": KeyError, "KE2": KE2, "TypeError": TypeError}[c](w)


api = ctypes.pythonapi
OBJ, PTR, INT, STR = ctypes.py_object, ctypes.c_void_p, ctypes.c_int, ctypes.c_char_p


def c(name, res, *args):
    f = getattr(api, name)
    f.restype, f.argtypes = res, list(args)
    return f


# The arguments are addresses: for a py_object ctypes asks an object for __class__.
getstr = c("PyObject_GetAttrString", OBJ, PTR, STR)
hasstre = c("PyObject_HasAttrStringWithError", INT, PTR, STR)
hasstr = c("PyObject_HasAttrString", INT, PTR, STR)
setstr = c("PyObject_SetAttrString", INT, PTR, STR, PTR)
delstr = c("PyObject_DelAttrString", INT, PTR, STR)
getid = c("_PyObject_GetAttrId", OBJ, PTR, PTR)
getref = c("_PyObject_GetAttrStackRef", ctypes.c_size_t, PTR, PTR)
optstr = c("PyObject_GetOptionalAttrString", INT, PTR, STR, PTR)
hase = c("PyObject_HasAttrWithError", INT, PTR, PTR)
has = c("PyObject_HasAttr", INT, PTR, PTR)
set_ = c("PyObject_SetAttr", INT, PTR, PTR, PTR)
del_ = c("PyObject_DelAttr", INT, PTR, PTR)
gget = c("PyObject_GenericGetAttr", OBJ, PTR, PTR)
gset = c("PyObject_GenericSetAttr", INT, PTR, PTR, PTR)
gsetdict = c("_PyObject_GenericSetAttrWithDict", INT, PTR, PTR, PTR, PTR)
setdict = c("PyObject_GenericSetDict", INT, PTR, PTR, PTR)
dictptr = c("_PyObject_GetDictPtr", PTR, PTR)
weakptr = c("PyObject_GET_WEAKREFS_LISTPTR", PTR, PTR)
GETITEM = ctypes.cast(api.PyMapping_GetItemString, PTR).value
SETITEM = ctypes.cast(api.PyMapping_SetItemString, PTR).value
SIZE, GETATTR, SETATTR, GETATTRO, SETATTRO, DICTOFFSET = 16, 64, 72, 144, 152, 288


def poke(x, offset, value):
    """Write 8 bytes of an object, and give what was there."""
    p = ctypes.c_ssize_t.from_address(id(x) + offset)
    old = p.value
    p.value = value
    return old


class Identifier(ctypes.Structure):
    _fields_ = [("string", STR), ("index", ctypes.c_ssize_t), ("mutex", ctypes.c_uint8)]


IDS = {}


def identifier(b):
    if b not in IDS:
        IDS[b] = Identifier(b, -1, 0)
    return ctypes.addressof(IDS[b])


def dec(j):
    k = j[0]
    if k == "none":
        return None
    if k == "i":
        return j[1]
    if k in ("s", "ss"):
        s = "".join(map(chr, j[1]))
        return s if k == "s" else SS(s)
    return {"o": S.objs, "k": S.classes, "d": S.dicts}[k][j[1]]


def enc(x):
    t = type(x)
    if x is None or t is int:
        return repr(x)
    if t is str or t is SS:
        return ("s" if t is str else "ss") + str([ord(c) for c in x])
    if t is dict:
        return "d%d" % [y is x for y in S.dicts].index(True)
    if t is type:
        return "k%d" % S.classes.index(x)
    if t is Descr:
        return "desc%d%s" % (x.n, x.name)
    return "o%d" % [y is x for y in S.objs].index(True)


def text(e):
    m = e.args[0] if type(e) is KeyError or type(e) is KE2 else str(e)
    t = "!%s: %s" % (type(e).__name__, [ord(c) for c in m])
    if isinstance(e, AttributeError):
        t += " name=%s obj=%s" % (enc(e.name), enc(e.obj))
    if isinstance(e, SystemError) and e.__context__ is not None:
        t += " from !%s: %s" % (type(e.__context__).__name__, [ord(c) for c in str(e.__context__.args[0])])
    return t


def act(a, w):
    if a[0] == "exc":
        raise make_exc(a[1], w)
    return dec(a[1])


class Descr:
    def __init__(self, n, name, a):
        self.n, self.name, self.a = n, name, a

    def __set__(self, x, value):
        S.log.append("__set__ %s %s %s" % (enc(self), enc(x), enc(value)))
        act(self.a, "descr")

    def __delete__(self, x):
        S.log.append("__delete__ %s %s NULL" % (enc(self), enc(x)))
        act(self.a, "descr")


def new_class(n, o):
    d = {}

    def getitem(self, k):
        S.log.append("__getitem__ %s %s" % (enc(self), enc(k)))
        return act(o["item"], "__getitem__")

    def setitem(self, k, v):
        S.log.append("__setitem__ %s %s %s" % (enc(self), enc(k), enc(v)))
        act(o["setitem"], "__setitem__")
    d["__getitem__"], d["__setitem__"] = getitem, setitem
    if o["get"] is not None:
        def get(self, name):
            S.log.append("__getattribute__ %s %s" % (enc(self), enc(name)))
            return act(o["get"], "__getattribute__")
        d["__getattribute__"] = get
    if o["set"] is not None:
        def set_attr(self, name, value):
            S.log.append("__setattr__ %s %s %s" % (enc(self), enc(name), enc(value)))
            act(o["set"], "__setattr__")

        def del_attr(self, name):
            S.log.append("__delattr__ %s %s NULL" % (enc(self), enc(name)))
            act(o["set"], "__setattr__")
        d["__setattr__"], d["__delattr__"] = set_attr, del_attr
    base = ()
    if o["place"] == "nowhere":
        d["__slots__"] = ()
    elif o["place"] == "managed":
        base = (tuple,)
    elif o["place"] == "computed":
        base = (Exception,)
    K = type(o["cls"], base, d)
    for name, kind, x in o["attrs"]:
        type.__setattr__(K, "".join(map(chr, name)), Descr(n, name, x) if kind == "data" else dec(x))
    return K


def raw_slots(K, raw):
    """The slots that the case asks for; gives how to get the old ones back."""
    new = {"usual": {}, "cstr": {GETATTR: GETITEM, SETATTR: SETITEM, GETATTRO: 0, SETATTRO: 0}, "cget": {GETATTR: GETITEM}, "nothing": {GETATTRO: 0, SETATTRO: 0}, "readonly": {SETATTRO: 0}}[raw]
    return [(K, f, poke(K, f, v)) for f, v in new.items()]


def pointer(j):
    if j is None:
        return None
    x = dec(j)
    S.keep.append(x)
    return id(x)


class Tup(tuple):
    __slots__ = ()


class Byt(bytes):
    __slots__ = ()


class Plain:
    __slots__ = ()


LAYOUT = {"Tup": Tup, "Byt": Byt, "Plain": Plain}


class Weak:
    __slots__ = ("__weakref__",)


class WeakList(list):
    pass


def f():
    pass


WEAK = {"Weak": Weak(), "WeakList": WeakList(), "function": f, "class": Weak, "int": int, "list": list, "type": type, "set": {1}}
KEEP = [weakref.ref(x) for x in WEAK.values()]


def operate(op, o):
    if op == "dictptr":
        K = LAYOUT[o[8]]
        x = K(b"a" * o[9]) if K is Byt else K(range(o[9])) if K is Tup else K()
        old = poke(K, DICTOFFSET, o[2])
        size = poke(x, SIZE, o[1]) if K is not Plain else 0
        try:
            p = dictptr(id(x))
        finally:
            poke(K, DICTOFFSET, old)
            if K is not Plain:
                poke(x, SIZE, size)
        return "None" if p is None else str(p - id(x))
    if op == "weak":
        x = WEAK[o[8]]
        p = weakptr(id(x))
        head = ctypes.c_void_p.from_address(p).value
        if head != id(weakref.getweakrefs(x)[0]):
            return "another list"
        return "static" if o[7] else str(p - id(x))
    x = pointer(o[1])
    if op == "getstr":
        return enc(getstr(x, bytes(o[2])))
    if op in ("hasstre", "hasstr", "delstr"):
        return str({"hasstre": hasstre, "hasstr": hasstr, "delstr": delstr}[op](x, bytes(o[2])))
    if op == "setstr":
        return str(setstr(x, bytes(o[2]), pointer(o[3])))
    if op == "setstrexc":
        return str(_testcapi.object_setattrstring_null_exc(dec(o[1]), bytes(o[2]), make_exc(o[3], "set")))
    if op == "setexc":
        return str(_testcapi.object_setattr_null_exc(dec(o[1]), dec(o[2]), make_exc(o[3], "set")))
    if op == "getid":
        return enc(getid(x, identifier(bytes(o[2]))))
    if op == "getref":
        bits = getref(x, pointer(o[2]))
        return enc(ctypes.cast(bits & ~3, OBJ).value)
    if op == "optstr":
        r = PTR(1)
        rc = optstr(x, bytes(o[2]), ctypes.byref(r))
        return "1 " + enc(ctypes.cast(r, OBJ).value) if rc == 1 else "%d%s" % (rc, "" if r.value is None else " not cleared")
    if op in ("hase", "has", "del"):
        return str({"hase": hase, "has": has, "del": del_}[op](x, pointer(o[2])))
    if op == "set":
        return str(set_(x, pointer(o[2]), pointer(o[3])))
    if op == "gget":
        return enc(gget(x, pointer(o[2])))
    if op == "gset":
        return str(gset(x, pointer(o[2]), pointer(o[3])))
    if op == "gsetdict":
        return str(gsetdict(x, pointer(o[2]), pointer(o[3]), pointer(o[4])))
    if op == "setdict":
        return str(setdict(x, pointer(o[2]), None))
    raise AssertionError(op)


COUNT = {}


def show(d):
    return "{%s}" % ", ".join("%s: %s" % (enc(k), enc(v)) for k, v in d.items())


def run_python(case):
    S.log, S.keep, S.hook = [], [], case["hook"]
    S.objs, S.classes = [], []
    S.dicts = [{} for _ in range(case["dicts"])]
    S.classes = [new_class(n, o) for n, o in enumerate(case["objs"])]
    S.objs = [k() for k in S.classes]
    slots = [s for k, o in zip(S.classes, case["objs"]) for s in raw_slots(k, o["raw"])]
    sys.unraisablehook = lambda u: S.log.append("unraisable %s | %s" % (text(u.exc_value), u.err_msg))
    try:
        for o in case["ops"]:
            n = COUNT.setdefault(o[0], [0, 0])
            n[0] += 1
            try:
                r = operate(o[0], o)
                n[1] += 1
            except AssertionError:
                raise
            except Exception as e:
                r = text(e)
            S.log.append("%s -> %s" % (o[0], r))
    finally:
        sys.unraisablehook = sys.__unraisablehook__
        for K, f, v in reversed(slots):
            poke(K, f, v)
    for n, (x, o) in enumerate(zip(S.objs, case["objs"])):
        if o["place"] != "nowhere":
            S.log.append("o%d %s" % (n, show(object.__getattribute__(x, "__dict__"))))
    for n, d in enumerate(S.dicts):
        S.log.append("d%d %s" % (n, show(d)))
    log = S.log
    S.log, S.keep, S.objs, S.classes, S.dicts = [], [], [], [], []
    return {"ok": log}


def gen_case(rng):
    pick = rng.choice
    names = [[120], [121], [114], [100], [233, 26085]]
    odd = [[120, 55296], [128512], [110] * 260, []]
    name = lambda: pick(names) if rng.random() < 0.9 else pick(odd)
    val = lambda: pick([["none"], ["i", rng.randrange(9)], ["i", -1], ["s", [97]], ["ss", [98]], ["o", rng.randrange(3)], ["d", rng.randrange(2)]])
    word = lambda: [pick(["s", "s", "s", "ss"]), name()] if rng.random() < 0.95 else pick([["i", 5], ["none"], ["d", 0], ["o", 1], ["k", 2]])
    cstr = lambda: list("".join(map(chr, pick([n for n in names + odd if 55296 not in n]))).encode()) if rng.random() < 0.95 else pick([[255], [120, 255]])
    exc = lambda: ["exc", pick(["Boom", "AttributeError", "AttributeError", "AE2", "Named", "Owned", "KeyError", "KE2", "TypeError"])]
    a = lambda: exc() if rng.random() < 0.2 else ["val", val()]
    opt = lambda p: a() if rng.random() < p else None
    case = {"mod": "corelibs", "fn": "oat.run", "objs": [], "ops": [], "dicts": 2, "hook": a()}
    for _ in range(3):
        attrs = []
        for n in rng.sample(names, rng.randrange(4)):
            attrs.append([n, "data", a()] if rng.random() < 0.5 else [n, "plain", pick([["i", 5], ["none"], ["s", [97]]])])
        case["objs"].append({"cls": pick(["C", "D", "L" * 250, "x" + "\u00e9" * 130, "M" * 101]), "attrs": attrs, "place": pick(["inline", "inline", "managed", "computed", "nowhere"]), "get": opt(0.3), "set": opt(0.25), "item": a(), "setitem": a(),
                             "raw": pick(["usual"] * 10 + ["cstr", "cstr", "cget", "nothing", "readonly"])})
    had = []
    known = lambda i: next(([x] + ([k] if i else [k[1]]) for x, k in [pick(had)] if k[0] == "s" and 55296 not in k[1]), None) if had and rng.random() < 0.75 else None
    recv = lambda: ["o", rng.randrange(3)] if rng.random() < 0.93 else ["i", 5]
    value = lambda p=0.7: val() if rng.random() < p else None
    for i in range(rng.randrange(3, 12)):
        op = pick(["set", "gset"] if i < 2 else ["getstr", "hasstre", "hasstr", "setstr", "setstr", "delstr", "getid", "getref", "getref", "optstr", "hase", "has", "set", "set", "set", "del", "gget", "gset", "gset", "gset", "gsetdict", "gsetdict", "setdict", "exc", "dictptr", "weak"])
        if op in ("getstr", "hasstre", "hasstr", "delstr", "getid", "optstr"):
            k = known(False)
            o = [op, k[0], list("".join(map(chr, k[1])).encode())] if k else [op, recv(), cstr()]
        elif op == "setstr":
            o = [op, recv(), cstr(), value(0.85)]
        elif op == "getref":
            o = [op, *(known(True) or [recv() if rng.random() < 0.7 else ["k", rng.randrange(3)], word()])]
        elif op in ("hase", "has", "del", "gget"):
            o = [op, *(known(True) or [recv(), word()])]
        elif op in ("set", "gset"):
            o = [op, recv(), word(), value(0.85)]
            had.append(o[1:3])
        elif op == "gsetdict":
            o = [op, recv(), word(), value(), pick([None, ["d", 0], ["d", 1], ["d", 1]])]
        elif op == "setdict":
            o = [op, recv(), pick([["d", 0], ["d", 1], ["d", 0], ["d", 1], None, ["i", 3], ["ss", [97]], ["o", 0]])]
        elif op == "exc":
            c = pick(["Boom", "KeyError", "TypeError"])
            o = ["setstrexc", recv(), cstr(), c] if rng.random() < 0.5 else ["setexc", recv(), word(), c]
        elif op == "dictptr":
            k = pick(["Tup", "Tup", "Byt", "Plain"])
            K, n = LAYOUT[k], rng.randrange(9) if k != "Plain" else 0
            size = pick([n, n, n, -n, 2**40]) if k != "Plain" else 0
            o = [op, size, pick([0, 8, 16, 24, 40, -8, -8, -8, -16, -24]) if k != "Plain" else pick([0, 16, 8]), K.__basicsize__, K.__itemsize__, 0, 0, 0, k, n]
        else:
            k = pick(sorted(WEAK))
            x = WEAK[k]
            o = [op, 0, 0, 0, 0, type(x).__weakrefoffset__, int(isinstance(x, type)), int(k in ("int", "list", "type")), k]
        case["ops"].append(o)
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
