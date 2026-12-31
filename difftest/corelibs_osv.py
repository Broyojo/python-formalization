"""Objects/object.c, the texts, the hash and the truth of an object, dir(), None, NotImplemented, Py_ReprEnter(), finalizers and constants: lean/PyLean/CoreLibs/Osv against the C functions, which ctypes calls.

A case is a list of operations on None, bools, ints, str, bytes, subclasses of these, lists, tuples, and objects whose special methods log the call and give what the case says, also a wrong type or an exception.
What ctypes does not find is reached by Python code: _PyObject_IsAbstract() by property(f).__isabstractmethod__, _PyObject_NextNotImplemented() by a loop whose class loses __next__, PyObject_CallFinalizerFromDealloc() by del."""

import ctypes
import gc
import os
import re
import sys
import tempfile

import common


class S:
    pass


class Boom(Exception):
    pass


class SS(str):
    pass


class BS(bytes):
    pass


EXC = {"Boom": Boom, "TypeError": TypeError, "AttributeError": AttributeError, "ValueError": ValueError}
api = ctypes.pythonapi
libc = ctypes.CDLL(None)
libc.fopen.restype = ctypes.c_void_p
PTR = ctypes.c_void_p


def c(name, res, *args):
    f = getattr(api, name)
    f.restype, f.argtypes = res, list(args)
    return f


OBJ = ctypes.py_object
P = {n: c("PyObject_" + n, r, *([PTR] * a)) for n, r, a in [("ASCII", OBJ, 1), ("Bytes", OBJ, 1), ("HashNotImplemented", ctypes.c_ssize_t, 1), ("Hash", ctypes.c_ssize_t, 1), ("Not", ctypes.c_int, 1), ("SelfIter", OBJ, 1), ("Dir", OBJ, 1), ("CallFinalizer", None, 1), ("Dump", None, 1)]}
P["Print"] = c("PyObject_Print", ctypes.c_int, PTR, PTR, ctypes.c_int)
P["FunctionStr"] = c("_PyObject_FunctionStr", OBJ, PTR)
P["Callable"] = c("PyCallable_Check", ctypes.c_int, PTR)
P["Enter"], P["Leave"] = c("Py_ReprEnter", ctypes.c_int, PTR), c("Py_ReprLeave", None, PTR)
P["SetImmortal"] = c("PyUnstable_SetImmortal", ctypes.c_int, PTR)
P["Is"] = c("Py_Is", ctypes.c_int, PTR, PTR)
for n in ("None", "True", "False"):
    P["Is" + n] = c("Py_Is" + n, ctypes.c_int, PTR)
P["Const"], P["ConstB"] = c("Py_GetConstant", OBJ, ctypes.c_uint), c("Py_GetConstantBorrowed", OBJ, ctypes.c_uint)
TMP = tempfile.mkdtemp()
OUT = os.path.join(TMP, "out")
open(OUT, "w").close()
READ = libc.fopen(OUT.encode(), b"r")
WRITE = libc.fopen(OUT.encode(), b"w")
ERR = os.open(os.path.join(TMP, "err"), os.O_RDWR | os.O_CREAT)


def chars(x):
    return "[%s]" % ", ".join(str(ord(a)) for a in str.__str__(x))


def dec(j):
    k = j[0]
    if k in ("none", "ell", "ni"):
        return {"none": None, "ell": ..., "ni": NotImplemented}[k]
    if k in ("b", "i"):
        return j[1]
    if k == "s":
        return "".join(map(chr, j[1]))
    if k == "ss":
        return SS("".join(map(chr, j[1])))
    if k == "by":
        return bytes(j[1])
    if k == "bs":
        return BS(j[1])
    if k == "o":
        return S.objs[j[1]]
    return {"l": list, "t": tuple}[k](map(dec, j[1]))


def enc(x):
    t = type(x)
    if x is None or x is ... or x is NotImplemented or t is bool:
        return repr(x)
    if t is int:
        return str(x)
    if t is str:
        return "s" + chars(x)
    if t is SS:
        return "ss" + chars(x)
    if t is bytes:
        return "b" + str(list(x))
    if t is BS:
        return "bs" + str(list(x))
    if t is list:
        return "[%s]" % ", ".join(map(enc, x))
    if t is tuple:
        return "(%s)" % ", ".join(map(enc, x))
    return "o%d" % t.n


def act(a, w):
    if a[0] == "exc":
        raise EXC[a[1]](w)
    return dec(a[1])


def new_class(n, o):
    """The class of object n; the values are built once, and `dir` gives the same one each time."""
    def method(name, a):
        def f(self, *args):
            S.log.append("%s o%d" % (name, n))
            return act(a, name)
        return f

    d = {"n": n, "__module__": o["mod"], "__repr__": method("__repr__", o["repr"]), "__str__": method("__str__", o["str"]), "__bool__": method("__bool__", o["bool"]), "__ne__": method("__ne__", o["ne"]),
         "__dir__": method("__dir__", o["dir"]), "keys": method("keys", o["dir"]), "__hash__": None if o["hash"] is None else method("__hash__", o["hash"])}
    if o["bytes"] is not None:
        d["__bytes__"] = method("__bytes__", o["bytes"])
    names = {"__qualname__": o["qual"], "__module__": o["modu"], "__isabstractmethod__": o["abs"]}

    def get(self, name):
        if name in names:
            S.log.append("%s o%d" % (name, n))
            return act(names[name], name)
        return object.__getattribute__(self, name)
    d["__getattribute__"] = get

    def item(self, k):
        raise KeyError(k)
    d["__getitem__"] = item
    d["__iter__"] = None
    d["__setitem__"] = lambda self, k, v: None
    if o["call"]:
        d["__call__"] = lambda self, *a: None
    if o["del"] is not None:
        def finalizer(self):
            if not S.live:
                return
            S.log.append("__del__ o%d" % n)
            if o["del"]:
                S.saved.append(self)
        d["__del__"] = finalizer
    return type(o["cls"], (), d)


def ptr(x):
    S.keep.append(x)
    return id(x)


def ptr_(j):
    return None if j is None else ptr(dec(j))


def next_removed(name):
    d = {"__iter__": lambda self: self, "__next__": lambda self: 1}
    C = type(name, (), d)
    for _ in C():
        del C.__next__


MADE = {"inst": Boom, "list": lambda: [1, 2], "dict": lambda: {S: 1}, "int": lambda: int("9" * 20), "str": lambda: "".join(["a", "bc"]), "ss": lambda: SS("abc"), "bytes": lambda: bytes([1, 2]), "object": object}


def immortal(kind, more):
    """A new object that has one reference and more; it stays for ever when the function makes it immortal."""
    box = [MADE[kind]()]
    more = [box[0] for _ in range(more)]
    a = P["SetImmortal"](id(box[0]))
    return "%d %d %d %d" % (a, sys._is_immortal(box[0]), gc.is_tracked(box[0]), P["SetImmortal"](id(box[0])))


def operate(op, o):
    if op in ("ascii", "bytes"):
        return enc(P[{"ascii": "ASCII", "bytes": "Bytes"}[op]](ptr_(o[1])))
    if op == "fstr":
        return enc(P["FunctionStr"](ptr_(o[1])))
    if op == "print":
        fp = {1: WRITE, 3: READ}[o[2]]
        libc.fflush(PTR(WRITE))
        libc.rewind(PTR(WRITE))
        os.truncate(OUT, 0)
        try:
            return str(P["Print"](ptr_(o[1]), fp, o[3]))
        finally:
            libc.fflush(PTR(WRITE))
            with open(OUT, "rb") as f:
                S.log.append("wrote %s" % list(f.read()))
    if op == "dump":
        x = ptr_(o[1])
        os.ftruncate(ERR, 0)
        os.lseek(ERR, 0, 0)
        old = os.dup(2)
        os.dup2(ERR, 2)
        try:
            P["Dump"](x)
        finally:
            os.dup2(old, 2)
            os.close(old)
        t = os.pread(ERR, 1 << 20, 0)
        t = re.sub(rb"^(object (address |type    ) : )0x[0-9a-f]+\n", lambda m: m[1] + (b"ADDR\n" if m[2][:1] == b"a" else b"TADDR\n"), t, flags=re.M)
        t = re.sub(rb"^(object refcount : )\d+\n", rb"\g<1>7\n", t, flags=re.M)
        S.log.append("wrote %s" % list(t))
        return "None"
    if op == "hashnot":
        return str(P["HashNotImplemented"](ptr_(o[1])))
    if op in ("hash", "not", "callable", "isnone", "istrue", "isfalse", "enter"):
        return str(P[{"hash": "Hash", "not": "Not", "callable": "Callable", "isnone": "IsNone", "istrue": "IsTrue", "isfalse": "IsFalse", "enter": "Enter"}[op]](ptr_(o[1])))
    if op in ("leave", "final"):
        return str(P[{"leave": "Leave", "final": "CallFinalizer"}[op]](ptr_(o[1])))
    if op == "abstract":
        return str(int(property(dec(o[1])).__isabstractmethod__))
    if op == "selfiter":
        return enc(P["SelfIter"](ptr_(o[1])))
    if op == "nextnot":
        return enc(next_removed(type(dec(o[1])).__name__))
    if op == "dir":
        return enc(P["Dir"](ptr_(o[1])))
    if op == "locals":
        out = []
        if o[1][0] == "o":
            exec("out.append(dir())", {"out": out}, dec(o[1]))
        else:
            names = [dec(x) for x in o[1][1]]
            exec("def f(%s):\n    return dir()\nout = f(%s)" % (", ".join(names), ", ".join(["0"] * len(names))), S.__dict__["ns"])
            out.append(S.ns["out"])
        return enc(out[0])
    if op in ("nonerepr", "nonebool", "nonehash"):
        return {"nonerepr": lambda: enc(repr(None)), "nonebool": lambda: str(int(bool(None))), "nonehash": lambda: str(hash(None))}[op]()
    if op in ("nirepr", "nireduce", "nibool"):
        return {"nirepr": lambda: enc(repr(NotImplemented)), "nireduce": lambda: enc(NotImplemented.__reduce__()), "nibool": lambda: str(int(bool(NotImplemented)))}[op]()
    if op in ("nonenew", "ninew"):
        return enc(type(None if op == "nonenew" else NotImplemented)(*map(dec, o[2:]), **({} if o[1] is None else {"k": dec(o[1])})))
    if op == "is":
        return str(P["Is"](ptr_(o[1]), ptr_(o[2])))
    if op in ("const", "constb"):
        return enc(P["Const" if op == "const" else "ConstB"](o[1]))
    if op == "immortal":
        return immortal(o[1], o[2])
    assert op == "dealloc"
    S.saved.clear()
    x = S.classes[o[1]]()
    del x
    r = str(int(bool(S.saved)))
    if r == "1" and o[2] == 2:
        S.saved.clear()
        r += " " + str(int(bool(S.saved)))
    return r


COUNT = {}


def run_python(case):
    S.live = True
    S.log, S.keep, S.saved, S.ns, S.objs = [], [], [], {}, []
    S.classes = [new_class(n, o) for n, o in enumerate(case["objs"])]
    S.objs = [k() for k in S.classes]
    for o in case["ops"]:
        n = COUNT.setdefault(o[0], [0, 0])
        n[0] += 1
        try:
            r = operate(o[0], o)
            n[1] += 1
        except AssertionError:
            raise
        except Exception as e:
            r = "!%s: %s" % (type(e).__name__, e)
        S.log.append("%s -> %s" % (o[0], r))
    log, S.log, S.live = S.log, [], False
    for o in case["ops"]:
        if o[0] == "enter":
            for _ in range(9):
                P["Leave"](ptr_(o[1]))
    S.keep, S.saved, S.ns, S.objs, S.classes = [], [], {}, [], []
    return {"ok": log}


def gen_case(rng):
    def some(p, x):
        return x() if rng.random() < p else None

    word = lambda: [rng.choice([65, 97, 98, 48, 95, 233, 128, 255, 256, 26085, 65535, 65536, 128512, 56448, 57343]) if rng.random() < 0.5 else rng.choice([97, 98, 99]) for _ in range(rng.choice([0, 1, 2, 3]))]
    text = lambda: rng.choice([["s", word()], ["s", word()], ["s", word()], ["ss", word()]])
    val = lambda: rng.choice([["none"], ["b", True], ["b", False], ["i", 0], ["i", 7], ["i", -1], ["ni"], ["ell"], text(), text(), ["by", [97, 98]], ["bs", [97]], ["o", rng.randrange(3)], ["o", rng.randrange(3)], ["o", rng.randrange(3)]])
    exc = lambda: ["exc", rng.choice(["Boom", "TypeError", "AttributeError", "ValueError"])]
    a = lambda good, wrong=lambda: rng.choice([["none"], ["i", 3], ["s", [97]], ["by", [97]]]): exc() if rng.random() < 0.1 else ["val", wrong() if rng.random() < 0.1 else good()]
    names = lambda: rng.choice([["l", [["s", word()] for _ in range(rng.randrange(4))]], ["t", [["ss" if rng.random() < 0.3 else "s", word()] for _ in range(rng.randrange(5))]], ["l", [["i", rng.randrange(-3, 9)] for _ in range(rng.randrange(6))]], ["s", [98, 97]], ["l", [["i", 1], ["s", [97]]]], ["l", [["none"], ["none"]]]])
    name = lambda x: ["s", [ord(c) for c in x]]
    case = {"mod": "corelibs", "fn": "osv.run", "objs": [], "ops": []}
    for _ in range(3):
        case["objs"].append({"cls": rng.choice(["C", "D", "L" * 250, "x" + "\u00e9" * 130, "M" * 101]), "mod": rng.choice(["m", "pkg.sub", "builtins", "__main__"]), "repr": a(text), "str": a(text), "bytes": some(0.6, lambda: a(lambda: rng.choice([["by", [97, 0, 255]], ["bs", [98]]]))),
                             "hash": some(0.7, lambda: a(lambda: rng.choice([["i", rng.choice([0, 5, -1, -2, 2**60])], ["b", True]]))), "bool": a(lambda: ["b", rng.random() < 0.5]), "ne": a(lambda: ["b", rng.random() < 0.6], val), "dir": a(names),
                             "qual": a(lambda: rng.choice([name("f"), name("K.f"), ["ss", [103]], ["o", 2], ["i", 4]])) if rng.random() < 0.8 else ["exc", "AttributeError"], "modu": a(lambda: rng.choice([name("builtins"), name("mod"), name("mod"), ["none"], ["o", rng.randrange(3)], ["ss", [109]]])) if rng.random() < 0.8 else ["exc", "AttributeError"],
                             "abs": a(lambda: rng.choice([["b", True], ["b", True], ["b", False], ["o", 1], ["i", 0]])), "call": rng.random() < 0.5, "del": some(0.8, lambda: rng.random() < 0.6)})
    simple = lambda: rng.choice([["none"], ["i", 5], ["o", rng.randrange(3)], ["o", rng.randrange(3)]])
    ob = lambda: ["o", rng.randrange(3)]
    ints = lambda: [rng.choice(["l", "t"]), [rng.choice([["i", rng.choice([0, 65, 255])], ["i", 97], ["b", True]]) if rng.random() < 0.95 else rng.choice([["i", 256], ["i", -1], ["s", [97]], ["none"]]) for _ in range(rng.randrange(4))]]
    for _ in range(rng.randrange(2, 9)):
        op = rng.choice(["ascii", "ascii", "bytes", "bytes", "fstr", "fstr", "print", "print", "dump", "hashnot", "hash", "not", "callable", "abstract", "selfiter", "nextnot", "dir", "dir", "locals", "none", "new", "guard", "guard", "guard", "guard", "is", "const", "final", "final", "dealloc", "immortal"])
        if op == "none":
            o = [rng.choice(["nonerepr", "nonebool", "nonehash", "nirepr", "nireduce", "nibool"])]
        elif op == "new":
            o = [rng.choice(["nonenew", "ninew"]), some(0.3, val), *[val() for _ in range(rng.choice([0, 0, 0, 1, 2]))]]
        elif op == "guard":
            o = [rng.choice(["enter", "enter", "leave"]), simple()]
        elif op == "is":
            x = simple()
            o = rng.choice([["is", x, rng.choice([x, simple()])], ["isnone", val()], ["istrue", rng.choice([["b", True], val()])], ["isfalse", rng.choice([["b", False], val()])], ["isnone", ["none"]]])
        elif op == "const":
            o = [rng.choice(["const", "constb"]), rng.choice([*range(10), *range(10), 10, 11, 2**31, 2**32 - 1])]
        elif op == "print":
            o = [op, some(0.95, val), rng.choice([1, 1, 1, 3]), rng.choice([0, 0, 1, 1, 2, 3, -1])]
        elif op in ("ascii", "dump", "callable"):
            o = [op, some(0.95, val)]
        elif op == "bytes":
            o = [op, rng.choice([some(0.9, val), ob(), ints(), ["by", [98]]])]
        elif op == "hash":
            o = [op, rng.choice([ob(), ob(), ["none"], ["i", rng.choice([-1, -2, 7])], ["b", True], ["l", []]])]
        elif op == "not":
            o = [op, rng.choice([val(), ints()])]
        elif op in ("dir", "final", "nextnot"):
            o = [op, ob()]
        elif op == "locals":
            o = [op, rng.choice([ob(), ["l", [["s", [ord(x)]] for x in rng.sample("abcxyz", rng.randrange(5))]]])]
        elif op == "abstract":
            o = [op, rng.choice([ob(), ob(), ["none"], ["i", 3]])]
        elif op == "immortal":
            k = rng.choice(["inst", "inst", "list", "dict", "int", "str", "ss", "bytes", "object"])
            o = [op, k, rng.choice([0, 0, 0, 1, 2]), int(k in ("inst", "list", "dict", "ss"))]
        elif op == "dealloc":
            o = [op, rng.randrange(3), rng.choice([1, 2])]
        else:
            o = [op, val()]
        case["ops"].append(o)
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
