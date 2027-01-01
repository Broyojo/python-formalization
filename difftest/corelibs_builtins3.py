"""Difftest of CoreLibs/Blt/Run: eval(), exec(), compile(), __build_class__(), __lazy_import__() and the names of the module builtins.

The real builtin gets objects that the case describes: small fixed sources as text, buffer, code object or syntax tree, dictionaries with and without
__builtins__, cells, tuples, classes, and stand-ins whose methods write a log and answer or raise what is next on a tape. Result, log and the
dictionaries afterwards are compared.
"""

import ast
import builtins
import ctypes
import subprocess
import sys
import types

import common


class StrSub(str):
    pass


class TupSub(tuple):
    pass


class Boom(Exception):
    pass


class SubAttr(AttributeError):
    pass


class C:
    """The case that runs"""
    hook = False


RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}


def pop(name, args, dflt, names=()):
    C.log.append([name, [enc(a) for a in args], list(names)])
    t = C.tape.pop(0) if C.tape else dflt
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    return dec(t)


class Stand:
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n

    def __repr__(self):
        v = pop("repr", [self], ["n"])
        return v if type(v) is str else "R"

    def __call__(self, *a, **k):
        return pop("call", [self, *a, *k.values()], ["n"], k)

    def __getattr__(self, name):
        return pop("getattr", [self, name], ["raise", "attr", 0])

    def __getitem__(self, k):
        raise KeyError(k)

    def __setitem__(self, k, v):
        return pop("setitem", [self, k, v], ["n"])


class Map:
    """A mapping that is no dict"""

    def __init__(self, d):
        self.d = d

    def __getitem__(self, k):
        return self.d[k]

    def __setitem__(self, k, v):
        self.d[k] = v


def audit(event, args):
    if C.hook and event == "exec" and any(args[0] is o for o in C.objs):
        pop("audit exec", args, ["n"])


sys.addaudithook(audit)


def free_code(n):
    names = ["a%d" % i for i in range(n)]
    ns = {}
    exec("def outer(%s):\n def inner(): return (%s,)\n return inner" % (", ".join(names), ", ".join(names)), ns)
    return ns["outer"](*names).__code__


FREE = {n: free_code(n) for n in (1, 2, 3)}


def make_dict(has, x):
    d = {}
    if has:
        d["__builtins__"] = builtins
    if x is not None:
        d["x"] = x
    return d


def make(j, k):
    t = j[0]
    if t == "dict":
        return make_dict(j[1], j[2])
    if t == "frozen":
        return frozendict(make_dict(j[1], j[2]))
    if t == "map":
        return Map(make_dict(False, j[1]))
    if t == "src":
        text = j[2]
        return text if j[1] == "str" else StrSub(text) if j[1] == "sub" else {"bytes": bytes, "bytearray": bytearray, "view": lambda b: memoryview(bytes(b))}[j[1]](text.encode())
    if t == "code":
        return compile(j[1], "<string>", j[2])
    if t == "free":
        return FREE[j[1]].replace()
    if t == "cell":
        return types.CellType(*[dec(j[1])] if j[1] else [])
    if t in ("tuple", "tupsub", "list"):
        return {"tuple": tuple, "tupsub": TupSub, "list": list}[t](dec(x) for x in j[1])
    if t == "ast":
        return ast.parse(j[1], mode=j[2])
    if t == "class":
        return type(j[1], (), {"__module__": "__main__"})
    if t == "func":
        if j[1] == "def":
            return lambda: pop("body", [], ["n"])
        return types.FunctionType(compile("v = hit_()", "<b>", "exec"), {"hit_": lambda: pop("hit", [], ["n"]), "__builtins__": {}})
    if t == "ldict":
        b = {"none": {}, "dict": {"__builtins__": {"__import__": Stand(100 + k)}}, "module": {"__builtins__": types.ModuleType("b")}}[j[1]]
        if j[1] == "module":
            b["__builtins__"].__import__ = Stand(100 + k)
        return {"__name__": "m%d" % k, **b}
    raise ValueError(t)


def dec(j):
    t = j[0]
    if t == "n":
        return None
    if t == "b" or t == "s":
        return j[1]
    if t == "i":
        return int(j[1])
    if t == "r":
        return C.objs[j[1]]
    if t == "type":
        return type
    if t == "x":
        if j[1] not in C.stands:
            C.stands[j[1]] = Stand(j[1])
        return C.stands[j[1]]
    if j[1] not in C.plain:
        C.plain[j[1]] = type(j[2], (), {"n": j[1], "__slots__": ()})()
    return C.plain[j[1]]


def enc(v):
    t = type(v)
    for k, o in enumerate(C.objs):
        if o is v:
            return ["r", k]
    if v is None:
        return ["n"]
    if v is type:
        return ["type"]
    if t is bool:
        return ["b", v]
    if t is int:
        return ["i", str(v)]
    if t is str:
        return ["s", v]
    if t is tuple or t is list:
        return ["t", [enc(x) for x in v]]
    if t is dict:
        return ["d", sorted(v)]
    if t is Stand:
        return ["x", v.n] if v.n >= 100 or C.stands.get(v.n) is v else ["copy"]
    if t is type:
        return ["made", v.__name__, [enc(b) for b in v.__bases__ if b is not object], enc(v.__dict__["__orig_bases__"]) if "__orig_bases__" in v.__dict__ else None]
    return ["p", v.n, t.__name__] if C.plain.get(getattr(v, "n", None)) is v else ["copy"]


def enc_exc(e):
    if type(e) in (Boom, SubAttr) or str(e).startswith("#"):
        if not any(e is r for r in C.raised):
            return ["another exception", str(e)]
    return ["raise", type(e).__name__, str(e)]


FUTURE = 0x1FE0000
RECORD = {}


def init(case):
    if case["level"] not in RECORD:
        RECORD[case["level"]] = subprocess.run([sys.executable, *["-O"] * case["level"], "-c", "print(__debug__)"], capture_output=True, text=True, check=True).stdout.strip() == "True"
    if case["name"] == "all":  # in the order of the dictionary, without what the interpreter adds later
        names = list(vars(builtins))
        return {"ok": names[names.index("None"):names.index("__debug__") + 1]}
    v = vars(builtins)[case["name"]]
    if isinstance(v, type):
        return {"ok": ["type", ctypes.addressof(ctypes.c_char.in_dll(ctypes.pythonapi, case["c"])) == id(v)]}
    return {"ok": ["debug", RECORD[case["level"]]] if case["name"] == "__debug__" else ["obj", repr(v)]}


def lazy(*a):
    pop("filter", a, ["n"])
    return True


def run_python(case):
    fn = case["fn"][5:]
    if fn == "init":
        return init(case)
    C.stands, C.plain, C.log, C.raised, C.objs = {}, {}, [], [], []
    C.tape = list(case["tape"])
    for k, j in enumerate(case["objs"]):
        C.objs.append(make(j, k))
    args = [dec(j) for j in case["args"]]
    kw = {k: dec(v) for k, v in case["kw"]}
    glob, loc = (dec(j) for j in case["scope"])
    glob.update(f_=getattr(builtins, fn), a_=args, k_=kw)
    code = compile("f_(*a_, **k_)", "<case>", "eval", flags=0x1000000 if case["future"] else 0, dont_inherit=True)
    if fn == "__lazy_import__":
        sys.set_lazy_imports_filter(lazy)
    C.hook = True
    try:
        r = eval(code, glob, loc)
        if fn == "__lazy_import__":
            r = eval("r_", {"r_": r, "__builtins__": {}})  # the load of a name imports
        C.hook = False
        if isinstance(r, types.CodeType):
            r = ["code", str(r.co_flags & FUTURE), r.co_filename, enc(eval(r, {"x": 1})) if case["kind"] == "eval" else None]
        elif isinstance(r, ast.AST):
            r = ["ast", ast.dump(r)]
        else:
            r = enc(r)
    except Exception as e:
        C.hook = False
        r = enc_exc(e)
    finally:
        C.hook = False
        if fn == "__lazy_import__":
            sys.set_lazy_imports_filter(None)
    after = []
    for j, o in zip(case["objs"], C.objs):
        if j[0] in ("dict", "frozen", "map"):
            d = o.d if j[0] == "map" else o
            after.append(["__builtins__" in d, d.get("x"), enc(d["v"]) if "v" in d else None, enc(d["__orig_bases__"]) if "__orig_bases__" in d else None])
    return {"ok": [r, C.log, after]}


# --- cases
ANN = "def f(a: 1+2): pass\nx = len(str(f.__annotations__['a']))"
TEXTS = ["1+2", "1+2", "x", "x", "x=5", "x=5", "  1+2", "\t x", "", "1\0", "(x:=1)", "__debug__", ANN, "# coding: latin-1\n'é'"]
NAMES = ["Plain", "A", "L" * 130, "é" * 120, "x" + "é" * 101, "N" * 250]


def wrong(rng):
    k = rng.randrange(len(NAMES))
    return rng.choice([["i", "5"], ["s", "a"], ["p", k, NAMES[k]], ["p", k, NAMES[k]]])


class Case:
    def __init__(self, rng, fn):
        self.rng = rng
        self.c = {"mod": "corelibs", "fn": "blt3." + fn, "objs": [], "args": [], "kw": [], "tape": [], "future": rng.random() < 0.3, "scope": [], "kind": ""}
        g = self.obj("dict", True, rng.choice([None, 7]))
        self.c["scope"] = [g, g if rng.random() < 0.5 else self.obj("dict", False, rng.choice([None, 8])) if rng.random() < 0.6 else self.obj("map", rng.choice([None, 8]))]

    def obj(self, *j):
        self.c["objs"].append(list(j))
        return ["r", len(self.c["objs"]) - 1]

    def mapping(self, top):
        rng, r = self.rng, self.rng.random()
        x = rng.choice([None, 3, 3])
        if r < 0.6:
            return self.obj("dict", rng.random() < 0.5, x)
        if r < 0.75:
            return self.obj("frozen", rng.random() < 0.6, x)
        if r < (0.8 if top else 0.93):
            return self.obj("map", x)
        return wrong(rng) if r < 0.95 else ["n"]

    def text(self, texts):
        rng = self.rng
        return self.obj("src", rng.choice(["str", "str", "str", "sub", "bytes", "bytearray", "view"]), rng.choice(texts))


def run_(rng, c, exec_):
    r = rng.random()
    free = 0
    if r < 0.5:
        s = c.text(TEXTS)
    elif r < 0.75:
        t = rng.choice([t for t in TEXTS if t[:1] not in (" ", "\t", "") and "\0" not in t and "coding" not in t])
        s = c.obj("code", t, "exec" if t in ("x=5", ANN) or rng.random() < 0.3 else "eval")
    elif r < 0.95:
        free = rng.choice([1, 2, 3])
        s = c.obj("free", free)
    else:
        s = wrong(rng)
        if s[0] == "s":
            s = ["n"]
    args = [s]
    if rng.random() < 0.7:
        args.append(c.mapping(True) if rng.random() < 0.85 else ["n"])
        if rng.random() < 0.6:
            args.append(c.mapping(False) if rng.random() < 0.85 else ["n"])
    c.c["args"] = args
    if len(args) < 3 and rng.random() < 0.15:
        c.c["kw"].append(["locals", c.mapping(False)])
    if exec_ and (free or rng.random() < 0.2) and rng.random() < 0.9:
        n = free if rng.random() < 0.8 else rng.choice([0, 1, 2])
        cells = [c.obj("cell", ["i", "1"]) if rng.random() < 0.95 else rng.choice([["i", "1"], ["n"]]) for _ in range(n)]
        r = rng.random()
        c.c["kw"].append(["closure", ["n"] if r < 0.1 else ["i", "3"] if r < 0.13 else c.obj("list" if r < 0.17 else "tupsub" if r < 0.21 else "tuple", cells)])
    if rng.random() < 0.1:
        c.c["tape"].append(["raise", "boom", rng.randint(1, 9)])


def comp(rng, c):
    texts = ["1+2", "1+2", "x", "__debug__", "__debug__", "(x:=1)", "# coding: latin-1\n'é'", "(int) -> str", "x=5", "  1+2", "", "1\0"]
    mode = rng.choice(["exec", "eval", "eval", "eval", "single", "func_type"]) if rng.random() < 0.95 else rng.choice(["", "Eval", "exec ", "é"])
    r = rng.random()
    if r < 0.7:
        s = c.text(texts)
    elif r < 0.95:
        s = c.obj("ast", rng.choice(["1+2", "x", "__debug__", "(x:=1)"]), mode if mode in ("exec", "eval", "single") and rng.random() < 0.9 else rng.choice(["exec", "eval"]))
    else:
        s = rng.choice([["i", "5"], ["n"]])
    c.c["kind"] = mode
    flags = 0
    if rng.random() < 0.5:
        flags |= rng.choice([0x400, 0x400, 0x8400, 0x8000])
    if rng.random() < 0.3:
        flags |= rng.choice([0x20000, 0x1000000, 0x40000 | 0x800000, 0x10])
    if rng.random() < 0.08:
        flags |= rng.choice([1, 2, 0x100, 0x800, 0x10000, 0x2000000, 0x20, 0x40000000])
    if rng.random() < 0.02:
        flags = -1 - flags
    kw = [["flags", ["i", str(flags)]]] if flags or rng.random() < 0.2 else []
    if rng.random() < 0.4:
        kw.append(["dont_inherit", ["b", rng.random() < 0.6]])
    if rng.random() < 0.5:
        kw.append(["optimize", ["i", str(rng.choice([-1, 0, 0, 1, 2, 2]) if rng.random() < 0.92 else rng.choice([-2, 3, 2**31 - 1, -2**31]))]])
    if rng.random() < 0.3:
        kw.append(["module", rng.choice([["n"], ["s", "m"], ["s", ""]]) if rng.random() < 0.8 else wrong(rng)])
    if rng.random() < 0.3:
        kw.append(["_feature_version", ["i", str(rng.choice([-1, 7, 7, 8, 15, 4]))]])
    c.c["args"], c.c["kw"] = [s, ["s", rng.choice(["f.py", "<é>"])], ["s", mode]], kw


def build(rng, c):
    real = rng.random() < 0.5
    cls = lambda: c.obj("class", rng.choice(["A", "B", "C", "N" * 250, "é" * 220]))
    items = lambda n: [cls() if real or rng.random() < 0.6 else rng.choice([["x", 3], ["p", 0, "Plain"]]) for _ in range(n)]
    bases = [cls() for _ in range(rng.choice([0, 0, 1, 1, 2]))]
    tape = c.c["tape"]
    func = c.obj("func", rng.choice(["def", "mod"]))
    if rng.random() < 0.5:
        for _ in range(1 if real else rng.choice([1, 1, 2])):
            bases.insert(rng.randint(0, len(bases)), ["x", rng.choice([1, 2])])
            if rng.random() < 0.9:
                tape.append(["x", 5])
                tape.append(c.obj(rng.choice(["tuple", "tuple", "tuple", "tupsub"]), items(rng.choice([0, 1, 1, 2]))) if real or rng.random() < 0.9 else rng.choice([["n"], ["i", "5"], c.obj("list", [])]))
            else:
                tape.append(["raise", rng.choice(["attr", "attr", "subattr", "boom"]), 3])
    if not real and rng.random() < 0.15:
        bases.insert(rng.randint(0, len(bases)), rng.choice([["p", 1, "A"], ["p", 5, NAMES[5]], ["p", 1, "A"], ["x", 3]]))
    kw = []
    if real:
        if rng.random() < 0.3:
            kw.append(["metaclass", ["type"]])
        tape.append(rng.choice([["n"], ["n"], c.obj("cell", None), ["i", "4"], ["raise", "boom", 4]]))
    else:
        if rng.random() < 0.9:
            kw.append(["metaclass", ["x", 4] if rng.random() < 0.95 else rng.choice([["n"], ["i", "5"]])])
        if rng.random() < 0.4:
            kw.insert(rng.randint(0, len(kw)), ["a", rng.choice([["i", "1"], ["x", 1]])])
        r = rng.random()
        if r < 0.5:
            tape.append(["raise", "attr", 1])
        elif r < 0.95:
            tape.append(["x", 6])
            tape.append(rng.choice([["x", 7], ["x", 7], c.obj("dict", False, None)]) if rng.random() < 0.9 else wrong(rng))
        made = cls()
        held = made if rng.random() < 0.4 else rng.choice([None, cls(), ["i", "3"], ["x", 2], ["s", "y" * 230]])
        tape.append(c.obj("cell", held) if rng.random() < 0.7 else ["n"])
        if rng.random() < 0.6:
            tape += [["n"]] * rng.choice([0, 1, 2])
        tape.append(made if rng.random() < 0.85 else ["i", "8"])
        if rng.random() < 0.3:
            tape.append(rng.choice([["s", "r" * 230], ["s", "short"], ["raise", "boom", 8]]))
    if tape and rng.random() < 0.1:
        tape[rng.randrange(len(tape))] = ["raise", rng.choice(["attr", "boom"]), 7]
    name = ["s", rng.choice(["K", "K", "Lé", "k" * 250, "it's"])] if rng.random() < 0.96 else rng.choice([["i", "5"], ["n"]])
    if rng.random() < 0.03:
        func = rng.choice([["n"], ["x", 1], ["type"]])
    c.c["args"] = [func, name, *bases]
    if rng.random() < 0.03:
        c.c["args"] = c.c["args"][:rng.choice([0, 1])]
    c.c["kw"] = kw


def lazy_(rng, c):
    c.c["future"] = False
    g = c.obj("ldict", rng.choice(["none", "dict", "dict", "module", "module"]))
    f = c.obj("ldict", rng.choice(["dict", "dict", "module"]))
    c.c["scope"] = [f, f]
    kw = []
    if rng.random() < 0.6:
        kw.append(["globals", g if rng.random() < 0.9 else rng.choice([["n"], wrong(rng), c.obj("frozen", True, None)])])
    if rng.random() < 0.3:
        kw.append(["locals", rng.choice([["n"], ["i", "5"], g])])
    if rng.random() < 0.5:
        kw.append(["fromlist", rng.choice([["n"], ["s", "a"], c.obj("tuple", [["s", "a"], ["s", "b"]]), c.obj("tuple", [])])])
    if rng.random() < 0.3:
        kw.append(["level", ["i", str(rng.choice([0, 0, 0, -1, 1]))]])
    c.c["args"], c.c["kw"] = [["s", rng.choice(["json", "a.b", "é"])] if rng.random() < 0.96 else ["i", "5"]], kw
    c.c["tape"] = [["n"], ["i", "9"]] if rng.random() < 0.85 else [["raise", "boom", 2]] if rng.random() < 0.5 else [["n"], ["raise", "boom", 3]]


TYPES = """bool PyBool_Type,memoryview PyMemoryView_Type,bytearray PyByteArray_Type,bytes PyBytes_Type,classmethod PyClassMethod_Type,complex PyComplex_Type,dict PyDict_Type,enumerate PyEnum_Type,
filter PyFilter_Type,float PyFloat_Type,frozendict PyFrozenDict_Type,frozenset PyFrozenSet_Type,property PyProperty_Type,int PyLong_Type,list PyList_Type,map PyMap_Type,object PyBaseObject_Type,range PyRange_Type,
reversed PyReversed_Type,sentinel PySentinel_Type,set PySet_Type,slice PySlice_Type,staticmethod PyStaticMethod_Type,str PyUnicode_Type,super PySuper_Type,tuple PyTuple_Type,type PyType_Type,zip PyZip_Type,
None _,Ellipsis _,NotImplemented _,False _,True _,__debug__ _""".replace("\n", "").split(",")
FN = {"eval": lambda r, c: run_(r, c, False), "exec": lambda r, c: run_(r, c, True), "compile": comp, "__build_class__": build, "__lazy_import__": lazy_}


def gen_case(rng):
    k = rng.choice(["eval", "exec", "compile", "__build_class__", "__build_class__", "__lazy_import__", "init"])
    if k == "init" or rng.random() < 0.005:
        if rng.random() < 0.9:
            return None
        n, t = rng.choice([*TYPES, "all _"]).split()
        return {"mod": "corelibs", "fn": "blt3.init", "name": n, "c": t, "level": rng.randint(0, 2)}
    c = Case(rng, k)
    FN[k](rng, c)
    return c.c


if __name__ == "__main__":
    common.main(gen_case, run_python)
