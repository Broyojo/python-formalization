"""Difftest of CoreLibs/Mobj: module objects of Objects/moduleobject.c.

A case describes a module: its class, its dictionary, its spec, and what the functions that it calls give (a tape). The real attribute access runs;
result, log and the dictionary afterwards are compared.
"""

import ctypes
import importlib._bootstrap
import subprocess
import sys
import types

import common


class SubAttr(AttributeError):
    pass


class Boom(Exception):
    pass


class C:
    """The case that runs"""


NULL = object()
RAISES = {"attr": AttributeError, "subattr": SubAttr, "boom": Boom}
P0 = sys.path[0]


def answer(t):
    if t[0] == "raise":
        e = RAISES[t[1]]("#%d" % t[2])
        C.raised.append(e)
        raise e
    return dec(t)


def pop(name, args, dflt=("n",)):
    C.log.append([name, [enc(a) for a in args]])
    t = C.tape.pop(0) if C.tape else dflt
    while t[0] == "again":  # what is being resolved is asked for once more
        C.log.append(["again", [enc(getattr(C.m, t[1], NULL))]])
        t = C.tape.pop(0) if C.tape else dflt
    return answer(t)


class Stand:
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n

    def __call__(self, *a):
        return pop("call", [self, *a])

    def __bool__(self):
        return pop("bool", [self], ["b", True]) is True

    def __contains__(self, x):
        return pop("contains", [self, x], ["b", True]) is True


class Spec:
    """Its attributes are those of the case."""
    __slots__ = ("d",)

    def __init__(self, d):
        self.d = d

    def __getattr__(self, name):
        C.log.append(["spec", [["s", name]]])
        if name not in self.d:
            raise AttributeError(name)
        return answer(self.d[name])


class Sub(types.ModuleType):
    pass


class Prop(types.ModuleType):
    @property
    def foo(self):
        return pop("prop", [])


class Attr(types.ModuleType):
    foo = 5


class Dict(types.ModuleType):
    @property
    def __dict__(self):
        return pop("dict", [], ["dict", "md"])


REAL = types.ModuleType.__dict__["__dict__"].__get__  # the dictionary of a module, whatever its class says
CLASSES = {"dict": Dict, "module": types.ModuleType, "sub": Sub, "prop": Prop, "attr": Attr}


def imp(name, *a):
    return pop("import", [name])


GLOB = {"__name__": "m", "__builtins__": {"__import__": imp}}
sys.set_lazy_imports_filter(None)
__lazy_import__("pkgm.child", {"__name__": "m", "__builtins__": {"__import__": imp}})


def dec(j):
    t = j[0]
    if t == "n":
        return None
    if t == "b" or t == "s":
        return j[1]
    if t == "i":
        return int(j[1])
    if t == "l":
        return list(j[1])
    if t == "spec":
        return C.spec
    if t == "dict":
        return C.d if j[1] == "md" else C.other
    if t == "x":
        return C.stands.setdefault(j[1], Stand(j[1]))
    if j[1] not in C.lazy:
        ns = {"l": __lazy_import__, "n": "lazy%d" % j[1], "g": GLOB}
        exec("v = l(n, g)", ns)  # only code at the level of a module may ask for one
        C.lazy[j[1]] = ns["v"]
    return C.lazy[j[1]]


def enc(v):
    if v is NULL:
        return ["null"]
    if v is None:
        return ["n"]
    if v is C.spec:
        return ["spec"]
    if v is C.m:
        return "m"
    if v is C.d or v is C.other:
        return "md" if v is C.d else "other"
    for k, o in C.lazy.items():
        if o is v:
            return ["lazy", k]
    t = type(v)
    if t is bool:
        return ["b", v]
    if t is int:
        return ["i", str(v)]
    if t is str:
        return ["s", v]
    if t is list:
        return ["l", v]
    if t is dict:
        return "new" if not v else ["copy", "dict"]
    if t is bytes:
        return ["y", list(v)]
    if t is types.ModuleType:
        return ["module", [[k, enc(x)] for k, x in vars(v).items()]]
    return ["x", v.n] if t is Stand and C.stands.get(v.n) is v else ["copy", t.__name__]


def result(f):
    try:
        return enc(f())
    except Exception as e:
        if (type(e) in (Boom, SubAttr) or str(e).startswith("#")) and not any(e is r for r in C.raised):
            return ["another exception", str(e)]
        return ["raise", type(e).__name__, str(e)]


WHERE = {}
CODE = """import sys, types
m = types.ModuleType("json")
m.__spec__ = types.SimpleNamespace(has_location=True, origin=sys.argv[1])
try:
    m.foo
except AttributeError as e:
    print(e)"""


def where(case):
    k = (case["safe"], case["cwd"], case["origin"])
    if k not in WHERE:
        WHERE[k] = subprocess.run([sys.executable, *["-P"] * case["safe"], "-c", CODE, case["origin"]], cwd=case["cwd"], capture_output=True, text=True).stdout.strip()
    return {"ok": WHERE[k]}


def start(case):
    C.stands, C.lazy, C.log, C.raised, C.tape = {}, {}, [], [], list(case["tape"])
    C.spec = Spec(dict(case["spec"]))
    C.m = m = CLASSES[case["class"]]("m")
    C.d = d = REAL(m)
    d.clear()
    C.other = {}
    for k, v in case["dict"]:
        d[k] = dec(v)
    for k, v in case.get("other", []):
        C.other[k] = dec(v)
    return m, d


def end(r, d):
    return {"ok": [r, C.log, [[k, enc(v)] for k, v in d.items()], [[k, enc(v)] for k, v in C.other.items()]]}


API = ctypes.pythonapi


def api(name, res, *a):
    f = getattr(API, name)
    f.restype, f.argtypes = res, [ctypes.c_char_p if type(x) is bytes else ctypes.py_object for x in a]
    return f(*a)


def slot(name):
    return types.ModuleType.__dict__[name]


OBJ, TEXT, INT = ctypes.py_object, ctypes.c_char_p, ctypes.c_int
importlib._bootstrap._module_repr = lambda m: pop("repr", [m])
OPS = {
    "init": lambda m, a: slot("__init__")(m, *a),
    "NewObject": lambda m, a: api("PyModule_NewObject", OBJ, *a),
    "New": lambda m, a: api("PyModule_New", OBJ, *a),
    "SetDocString": lambda m, a: None if api("PyModule_SetDocString", INT, m, *a) == 0 else "?",
    "GetDict": lambda m, a: ctypes.cast(api("PyModule_GetDict", ctypes.c_void_p, *(a or [m])), OBJ).value,  # a borrowed reference
    "GetNameObject": lambda m, a: api("PyModule_GetNameObject", OBJ, *(a or [m])),
    "GetName": lambda m, a: api("PyModule_GetName", TEXT, *(a or [m])),
    "GetFilenameObject": lambda m, a: api("PyModule_GetFilenameObject", OBJ, *(a or [m])),
    "GetFilename": lambda m, a: api("PyModule_GetFilename", TEXT, *(a or [m])),
    "repr": lambda m, a: slot("__repr__")(m),
    "dir": lambda m, a: slot("__dir__")(m),
    "get_annotate": lambda m, a: slot("__annotate__").__get__(m),
    "set_annotate": lambda m, a: slot("__annotate__").__set__(m, *a) if a else slot("__annotate__").__delete__(m),
    "get_annotations": lambda m, a: slot("__annotations__").__get__(m),
    "set_annotations": lambda m, a: slot("__annotations__").__set__(m, *a) if a else slot("__annotations__").__delete__(m),
}


def run_python(case):
    fn = case["fn"][5:]
    if fn == "where":
        return where(case)
    m, d = start(case)
    if fn in OPS:
        a = [bytes(x[1]) if x[0] == "y" else dec(x) for x in case["args"]]
        return end(result(lambda: OPS[fn](m, a)), d)
    old = sys.stdlib_module_names
    try:
        if case["std"] is None:
            del sys.stdlib_module_names
        else:
            sys.stdlib_module_names = {"set": set, "frozenset": frozenset, "list": list}[case["std"][0]](case["std"][1])
        r = result((lambda: getattr(m, case["name"], NULL)) if case["suppress"] else (lambda: getattr(m, case["name"])))
    finally:
        sys.stdlib_module_names = old
    return end(r, d)


# --- cases
def attribute(rng):
    name = rng.choice(["foo", "foo", "foo", "bar", "é"])
    c = {"mod": "corelibs", "fn": "mobj.attribute", "class": rng.choice(["module", "module", "sub", "prop", "attr"]), "name": name, "suppress": rng.random() < 0.35, "p0": P0, "dict": [], "spec": {}, "tape": []}
    lazy = lambda: rng.choice([["lazy", 1], ["lazy", 2]])
    if rng.random() < 0.95:
        c["dict"].append(["__name__", ["s", rng.choice(["json", "json", "mine", "pkgm", "é.b", ""])] if rng.random() < 0.95 else rng.choice([["n"], ["i", "5"], ["lazy", 1]])])
    if rng.random() < 0.8:
        c["dict"].append(["__spec__", ["spec"] if rng.random() < 0.93 else rng.choice([["n"], ["i", "5"]])])
    if rng.random() < 0.35:
        c["dict"].append(["__getattr__", rng.choice([["x", 3], ["x", 3], ["x", 3], lazy(), ["n"]])])
    if rng.random() < 0.3:
        c["dict"].append([name, rng.choice([["i", "7"], ["n"], lazy(), lazy()])])
    bad = lambda: ["raise", rng.choice(["attr", "attr", "boom"]), rng.randint(1, 9)]
    truth = lambda p: (["b", True] if rng.random() < p else rng.choice([["b", False], ["i", "0"], ["n"], ["s", "x"], ["x", 5]])) if rng.random() < 0.97 else bad()
    s = c["spec"]
    if rng.random() < 0.9:
        s["has_location"] = truth(0.9)
    if rng.random() < 0.95:
        o = rng.choice([P0 + "/json.py", P0 + "/json.py", P0 + "/json/__init__.py", P0 + "/json/__init__.py", P0 + "/__init__.py", P0 + "/a/json.py", "/x/json.py", "/x/json.py", "json.py", "__init__.py", "/__init__.py", "", P0, P0 + "/", P0 + "//json.py", "/x/é.py"])
        s["origin"] = ["s", o] if rng.random() < 0.95 else rng.choice([["n"], ["i", "5"], ["s", "a\0b"], ["s", P0 + "/a\0b"], bad()])
    if rng.random() < 0.7:
        s["_initializing"] = truth(0.6)
    if rng.random() < 0.7:
        s["_uninitialized_submodules"] = rng.choice([["l", ["foo", "é"]], ["l", ["foo"]], ["l", []], ["x", 6]]) if rng.random() < 0.95 else rng.choice([["i", "5"], bad()])
    c["std"] = [rng.choice(["set", "frozenset", "frozenset", "list"]), rng.choice([["json", "sys"], ["json"], []])] if rng.random() < 0.95 else None
    for _ in range(rng.choice([1, 2, 3])):
        if rng.random() < 0.15:
            c["tape"].append(["again", name])
        c["tape"].append(rng.choice([["i", "9"], ["i", "9"], ["n"], ["b", False], ["x", 4], ["lazy", 2]]) if rng.random() < 0.75 else rng.choice([["raise", "attr", 1], ["raise", "subattr", 2], ["raise", "boom", 3]]))
    c["spec"] = list(map(list, s.items()))
    return c


def object_(rng):
    fn = rng.choice([*OPS, "dir", "dir", "get_annotate", "set_annotate", "get_annotations", "get_annotations", "get_annotations", "set_annotations"])
    c = {"mod": "corelibs", "fn": "mobj." + fn, "class": rng.choice(["module", "module", "sub", "dict"]), "p0": P0, "std": None, "args": [], "tape": []}
    text = lambda: ["s", rng.choice(["json", "a.b", "é", "", "a\0b"])]
    any_ = lambda: rng.choice([text(), ["n"], ["i", "5"], ["x", 1], ["dict", "other"], ["lazy", 1]])
    bad = lambda: ["raise", rng.choice(["attr", "subattr", "boom"]), rng.randint(1, 9)]

    def entries():
        d = []
        for k, p, f in [("__name__", 0.9, lambda: text() if rng.random() < 0.9 else any_()), ("__file__", 0.7, lambda: text() if rng.random() < 0.8 else any_()), ("__spec__", 0.8, lambda: ["spec"] if rng.random() < 0.8 else rng.choice([["n"], ["i", "5"]])),
                        ("__annotate__", 0.6, lambda: rng.choice([["x", 2], ["x", 2], ["x", 2], ["n"], ["i", "5"], ["lazy", 1]])), ("__annotations__", 0.3, lambda: rng.choice([["dict", "other"], ["dict", "other"], any_()])),
                        ("__dir__", 0.4, lambda: rng.choice([["x", 3], ["x", 3], ["lazy", 1], ["n"]])), ("foo", 0.3, any_)]:
            if rng.random() < p:
                d.append([k, f()])
        rng.shuffle(d)
        return d

    c["dict"], c["other"] = entries(), entries()
    c["spec"] = [["_initializing", rng.choice([["b", True], ["b", False], ["b", False], ["i", "0"], ["n"], ["x", 5]]) if rng.random() < 0.9 else bad()]] if rng.random() < 0.8 else []
    data = lambda: ["y", list(rng.choice(["json", "a.b", "é", "", "a\0b"]).encode())] if rng.random() < 0.95 else ["y", [255]]
    if fn == "init":
        c["args"] = [text()] + ([any_()] if rng.random() < 0.6 else [])
    elif fn == "NewObject":
        c["args"] = [text() if rng.random() < 0.8 else any_()]
    elif fn in ("New", "SetDocString"):
        c["args"] = [data()]
    elif fn[:3] == "Get" and rng.random() < 0.1:
        c["args"] = [rng.choice([["n"], ["i", "5"], ["dict", "other"]])]
    elif fn == "set_annotate" and rng.random() < 0.9:
        c["args"] = [rng.choice([["x", 4], ["x", 4], ["n"], any_()])]
    elif fn == "set_annotations" and rng.random() < 0.6:
        c["args"] = [rng.choice([["dict", "other"], any_()])]
    t = c["tape"]
    if c["class"] == "dict":
        t.append(rng.choice([["dict", "md"], ["dict", "other"], ["dict", "other"]]) if rng.random() < 0.9 else rng.choice([["i", "5"], ["n"], bad()]))
    for _ in range(3):
        t.append(rng.choice([["dict", "other"], ["dict", "other"], ["dict", "md"], ["i", "5"], ["l", ["b", "a"]], text()]) if rng.random() < 0.85 else bad())
    return c


def gen_case(rng):
    if rng.random() < 0.5:
        return object_(rng)
    if rng.random() < 0.01:
        cwd = rng.choice(["/", "/usr", "/usr/lib"])
        return {"mod": "corelibs", "fn": "mobj.where", "safe": rng.random() < 0.3, "cwd": cwd, "origin": rng.choice(["/usr/json.py", "/usr/lib/json.py", "/usr/lib/json/__init__.py", "/json.py", "json.py"])}
    return attribute(rng)


if __name__ == "__main__":
    common.main(gen_case, run_python)
