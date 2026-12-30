"""Lib/pyclbr.py, in the way of textlibs_sysconfig.py.

The functions run unchanged, in a copy of the module; ast, sys, importlib, os, print, sorted and the other functions and classes of the module are calls that are answered at random.
A dict or list whose identity counts has a number, and the state what it holds. No file is read.
"""

import builtins
import collections
import pyclbr
import sys
import types

import common
import textlibs_imaplib as I
import textlibs_platform as B
import textlibs_platform2 as C
import textlibs_shelve as S
import textlibs_sax as A
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X

thing, method = I.thing, S.method
old_val = C.val
P = C.P
SEEN = collections.Counter()
REFS = C.REFS
FILE = pyclbr.__file__
m = types.ModuleType("pyclbr_again")
m.__file__ = FILE
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
FIRST = dict(vars(m))
Base, Function, Class, Browser = m._Object, m.Function, m.Class, m._ModuleBrowser
OWN_INIT, OWN_VISIT = Base.__init__, Browser.generic_visit
# " " * n for a large n has the second text once the instruction is specialized, see bugs/bytesobj-seq-repeat-specialized-overflow-message.yaml; the entries tell the first.
FAR, FAR_LATER = "cannot fit 'int' into an index-sized integer", "Python int too large to convert to C ssize_t"
FAULTS = [ImportError, ModuleNotFoundError, SyntaxError, AttributeError, ImportError, SyntaxError]


def val(x):
    if type(x) is types.FunctionType and x.__name__ == "<lambda>":
        return {"m": "lineno_key"}
    if isinstance(x, (Base, Browser)):
        return {"m": "self"}
    return old_val(x)


for _q in (C.F, C.P, C.Q0, C.L, M, X, I, S, A, B, C):
    _q.val = val


def holds(x):
    return [val(v) for v in x] if type(x) is list else {"d": [[val(k), val(v)] for k, v in x.items()]}


def attr(n, give):
    return property(method("." + n, give))


NAMES = ["a", "b", "C", "D", "f", "_x", "__path__", "", "\xe9", "a.b", "*"]
MODULES = ["m", "pkg", "os", "a", "b", "C", "pkg.m", "pkg.sub.m", "", ".", "..m", "sys", "it's", "\xe9.x", "m.", ".C"]


class It(I.It):
    """An object here: a node, a spec, a loader, a Class, a Function"""
    children, methods = attr("children", lambda w: inner(w)), attr("methods", lambda w: inner(w))
    module, file, lineno, end_lineno = attr("module", lambda w: w.rng.choice([None, "m", "", "sub.x"]) if w.op == "visit_ImportFrom" and w.rng.random() < .93 else thing(w)), attr("file", thing), attr("lineno", thing), attr("end_lineno", thing)
    name = attr("name", lambda w: w.rng.choice(MODULES if w.op == "visit_Import" else NAMES + ["*"] * 3 if w.op == "visit_ImportFrom" else NAMES) if w.rng.random() < .96 else unlike(w, It) if w.row and w.op == "visit_ImportFrom" else some(w))
    asname = attr("asname", lambda w: w.rng.choice([None, None, "z", "a", ""]) if w.rng.random() < .95 else some(w))
    super = attr("super", lambda w: w.rng.choice([[], ["a"], ["a", "it's"], [It(w)], [It(w), "b"]]) if w.rng.random() < .95 else some(w))
    indent = attr("indent", lambda w: w.rng.choice([0, 2, 4, -1, True]) if w.rng.random() < .97 else unlike(w, It, float))
    bases, names = attr("bases", lambda w: [It(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .85 else thing(w)), attr("names", lambda w: [It(w) for _ in range(w.rng.randrange(1, 4))] if w.rng.random() < .85 else thing(w))
    col_offset, level = attr("col_offset", lambda w: w.rng.choice([0] * 14 + [4, 8, None, 0.0, False]) if w.rng.random() < .97 else some(w)), attr("level", lambda w: w.rng.choice([0, 0, 0, 1, 2, -1, None, True]) if w.rng.random() < .97 else unlike(w, It, int))
    submodule_search_locations = attr("submodule_search_locations", lambda w: w.rng.choice([None, None, ["/p"], []]) if w.rng.random() < .9 else some(w))
    loader, tree = attr("loader", lambda w: It(w) if w.rng.random() < .85 else I.known(w)), attr("tree", thing)
    get_source, get_filename, visit = method("get_source", lambda w: w.rng.choice([None, "x = 1", "", "class C: pass"]) if w.rng.random() < .95 else some(w)), method("get_filename", thing), method("visit")
    items = method("items", lambda w: [pair(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .6 else thing(w))
    values = method("values", lambda w: [It(w) for _ in range(w.rng.randrange(3))] if w.rng.random() < .8 else thing(w))
    get = method("get", thing)
    startswith = method("startswith", X.truth)
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, X.truth)
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, X.truth)
    __getitem__ = method("[]", thing)
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v)) and None
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, lambda w: w.rng.randrange(5) if w.op == "_main" else thing(w))
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, thing)
    keys = None

    def __setattr__(self, n, v):
        if n == "indent":
            self.w.call("setattr", (self, n, v))
        else:
            object.__setattr__(self, n, v)


def unlike(w, *kinds):
    """A value that is of none of these kinds: a limit of the entry"""
    while isinstance(x := some(w), kinds):
        pass
    return x


def some(w):
    return It(w) if w.rng.random() < .5 else I.known(w)


def inner(w):
    """A dict of the state, or something else, but no bytes and no bytearray, and no list, tuple or text for a class or function whose name is no text or beside a name of an import that is an object, limits of the entries; a dict without a number is written by what it holds, so no change of it could be told"""
    if w.rng.random() < .8 or type(x := some(w)) in (dict, bytes, bytearray) or type(x) in (list, tuple, str) and not w.named:
        return w.rng.choice(w.held)
    w.row = type(x) in (list, tuple, str)
    return x


def member(w):
    r = w.rng
    return It(w) if r.random() < .8 else r.choice([["/p"], "x", None, 5])


def table(w, most=5):
    return {k: member(w) for k in w.rng.sample(NAMES + MODULES, w.rng.randrange(most + 1))}


def pair(w):
    r = w.rng
    return (r.choice(NAMES), member(w)) if r.random() < .93 else r.choice([(5, It(w)), ("a",), ("a", 1, 2), None, "ab", [["a"], 1], (None, It(w)), (b"a", It(w))])


OPS = {"obj.__init__": 6, "fun.__init__": 6, "cls.__init__": 6, "_nest_function": 3, "_nest_class": 3, "readmodule": 9, "readmodule_ex": 3, "_readmodule": 40, "br.__init__": 1, "visit_ClassDef": 24, "visit_FunctionDef": 9, "visit_AsyncFunctionDef": 2, "visit_Import": 14, "visit_ImportFrom": 24, "_create_tree": 4,
       "_main": 24, "lineno_key": 1}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]

def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.held = lambda w: b"a", lambda w: w.rng.choice([".py", "x"]), []
    w.member = lambda w: pair(w) if w.rng.random() < .5 or op == "readmodule" else It(w)
    w.named, w.row = True, False
    # Only name == "*" has the object at the left; a text in a list that is asked for its == with an object comes first.
    I.It.compare = lambda self, sign, o: self.w.call(sign, (self, o) if isinstance(o, P.Obj) or o == "*" else (o, self), {}, X.truth)
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    for n in ("print", "isinstance", "sorted", "hasattr", "getattr"):
        vars(m).pop(n, None)
    vars(m).update(FIRST)
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    cache, tree, stack = table(w), table(w), [It(w) for _ in range(r.randrange(3))]
    other = {k: {"__path__": ["/p"], **table(w)} if r.random() < .5 else table(w) for k in ("one", "two")}
    w.held = [tree, other["one"], other["two"]]
    for k in list(cache):
        cache[k] = r.choice(w.held) if r.random() < .93 else It(w)
    held = [cache, tree, stack, other["one"], other["two"]]
    m._modules = cache
    now = types.ModuleType("sys")
    now.builtin_module_names, now.path, now.argv = ("sys", "os", "") if r.random() < .5 else ("sys",), ["/lib", ""] if r.random() < .95 else r.choice([[], ("/x",)]), ["pyclbr", "m.py"][:r.choice([1, 2, 2, 2])]
    if r.random() < .03:
        delattr(now, r.choice(["builtin_module_names", "path", "argv"]))
    m.sys = now
    m.importlib = types.SimpleNamespace(util=types.SimpleNamespace(_find_spec_from_path=call("importlib.util._find_spec_from_path", lambda w: None if w.rng.random() < .15 else It(w) if w.rng.random() < .97 else I.known(w))))
    m.ast = types.SimpleNamespace(unparse=call("ast.unparse", lambda w: w.rng.choice(NAMES + MODULES + ["m.C", "m.C", "pkg.m.C", "a.b"])), parse=call("ast.parse", None, [SyntaxError]))
    ask = lambda v, c: w.call("isinstance", (v, c), {}, lambda w: w.rng.random() < .6) if isinstance(v, P.Obj) else builtins.isinstance(v, c)
    m.isinstance, m.print = ask, call("print")
    m.hasattr = lambda o, n: w.call("hasattr", (o, n), {}, lambda w: w.rng.random() < .5)
    m.getattr = call("getattr")
    m.sorted = lambda it, **k: w.call("sorted", (list(it) if type(it) is type({}.values()) else it,), k, lambda w: [It(w) if w.rng.random() < .85 else [["/p"], []][w.rng.random() < .5] for _ in range(w.rng.choice([0, 1, 1, 2, 3]) if len(w.log) < 60 else 0)])
    path = types.SimpleNamespace(exists=call("os.path.exists", X.truth), dirname=call("os.path.dirname", thing), basename=call("os.path.basename", lambda w: w.rng.choice(["m.py", "m.PY", "m", ".py", "py", "x.pyc", "\u03a3.Py", "\u0130.py"])))
    spec = lambda w: inner(w)
    for n, g, e in (("_readmodule", spec, FAULTS), ("readmodule_ex", spec, FAULTS), ("_create_tree", spec, FAULTS), ("Function", It, None), ("Class", It, None), ("_ModuleBrowser", lambda w: It(w) if w.rng.random() < .95 else I.known(w), None)):
        if op not in ("readmodule", "fun.__init__", "_main") or n not in ("Class", "Function"):
            setattr(m, n, call(n, g, e))
    f, a, kw, left, e, names = FIRST.get(op), [], {}, [], None, ["raised.name"]

    def maybe(**give):
        for n, g in give.items():
            if r.random() < .4:
                left.append(None)
            else:
                kw[n] = g(w)
                left.append([kw[n]])
    word = lambda w: w.rng.choice(MODULES) if w.rng.random() < .94 else unlike(w, It) if w.rng.random() < .7 else w.rng.choice([b"m", b"sys", b"a.b", b"", bytearray(b"m"), bytearray(b"a.b")])
    track = []
    if op.endswith(".__init__"):
        c = {"obj": Base, "fun": Function, "cls": Class, "br": Browser}[op[:3].rstrip(".")]
        e = object.__new__(c)
        f = vars(c)["__init__"].__get__(e)
        a = [thing(w), r.choice(NAMES) if r.random() < .93 else some(w)]
        w.named = type(a[1]) is str
        if op == "cls.__init__":
            a.append(r.choice([None, [], ["a"], (), [It(w)], some(w)]))
        a += [thing(w), thing(w)]
        parent = lambda w: None if w.rng.random() < .3 else It(w) if w.rng.random() < .95 else I.known(w)
        if op == "obj.__init__":
            a += [thing(w), parent(w)]
            names += ["self." + n for n in ("module", "name", "file", "lineno", "end_lineno", "parent", "children")]
        elif op == "br.__init__":
            a = [thing(w) for _ in range(5)]
            names += ["self." + n for n in ("module", "path", "file", "tree", "inpackage", "stack")]
        elif op == "fun.__init__":
            maybe(parent=parent, is_async=thing, end_lineno=thing)
            names += ["self.is_async"]
        else:
            maybe(parent=parent, end_lineno=thing)
            names += ["self.super", "self.methods"]
        track = [lambda g: vars(e).get("children"), lambda g: vars(e).get("super") if not left_is(vars(e).get("super"), a) else None, lambda g: vars(e).get("methods"), lambda g: vars(e).get("stack")]
    elif op.startswith("visit"):
        e = object.__new__(Browser)
        for n, v in (("module", "m"), ("path", ["/q"] if r.random() < .9 else some(w)), ("file", "f.py"), ("tree", tree), ("inpackage", r.choice([None, None, "pkg", some(w)])), ("stack", stack)):
            if r.random() < .995:
                vars(e)[n] = v
        f = getattr(e, op)
        a = [It(w) if r.random() < .98 else I.known(w)]
        if op == "visit_FunctionDef":
            maybe(is_async=lambda w: w.rng.choice([True, False, some(w)]))
        vars(e)["generic_visit"] = call("self.generic_visit")
        if op == "visit_AsyncFunctionDef":
            vars(e)["visit_FunctionDef"] = call("self.visit_FunctionDef")
    elif op in ("_nest_function", "_nest_class"):
        a = [It(w) if r.random() < .95 else I.known(w), thing(w), thing(w), thing(w)]
        maybe(**({"is_async": thing} if op == "_nest_function" else {"super": thing}))
    elif op in ("readmodule", "readmodule_ex"):
        a = [r.choice(MODULES) if r.random() < .9 else some(w)]
        maybe(path=lambda w: w.rng.choice([None, [], ["/p"], (), "", some(w)]))
        track = [lambda g: g.get("res")]
    elif op == "_readmodule":
        a = [word(w), r.choice([[], ["/p"], ["/p", "/r"]]) if r.random() < .93 else some(w)]
        maybe(inpackage=lambda w: w.rng.choice([None, "pkg", "pkg", "a.b", ""]) if w.rng.random() < .95 else some(w))
        track = [lambda g: g.get("tree")]
        if r.random() < .15:
            cache[a[0] if type(a[0]) is str and kw.get("inpackage") is None else "pkg.m"] = tree
    elif op == "_create_tree":
        a = [thing(w), thing(w), thing(w), thing(w), r.choice([tree, thing(w)]), thing(w)]
    elif op == "lineno_key":
        a = [thing(w)]
        f = types.FunctionType(next(c for c in FIRST["_main"].__code__.co_consts if type(c) is types.CodeType), vars(m))
    REFS.extend(held)
    given = [val(x) for x in a]
    k = iter(kw.values())
    left = [None if x is None else [val(next(k))] for x in left]
    attrs = [["object %d" % i, holds(x)] for i, x in enumerate(held)] + [["_modules", val(cache)], ["the next object", {"i": len(REFS)}], ["__file__", val(m.__file__)]]
    attrs += [["sys." + n, val(v)] for n, v in vars(now).items() if not n.startswith("__")]
    if e is not None:
        attrs += [["self." + n, val(v)] for n, v in vars(e).items() if n not in ("generic_visit", "visit_FunctionDef")]
        names += [n for n in ("self.tree", "self.stack") if n not in names and op.startswith("visit")]
    attrs += w.more
    w.more = []
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = .2
    asked = w.call

    def find(g):
        """A dict or list that the function has made gets its number"""
        while g and g.f_code is not getattr(f, "__func__", f).__code__:
            g = g.f_back
        for t in track:
            x = t(g.f_locals if g else {})
            if type(x) in (dict, list) and not any(x is y for y in REFS):
                REFS.append(x)

    def calls(*z, **k):
        find(sys._getframe(1))
        return asked(*z, **k)
    w.call = calls
    seen_frames = []

    def profile(frame, event, arg):
        if event == "return" and frame.f_code is getattr(f, "__func__", f).__code__:
            seen_frames.append(1)
            find(frame)
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(m) or n != "os":
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError])
        return types.SimpleNamespace(path=path)
    sys.set_int_max_str_digits(4300)
    missing = raised = None
    if op in ("fun.__init__", "cls.__init__"):
        Base.__init__ = lambda self, *z: w.call("super().__init__", z)
    try:
        builtins.__import__ = bring
        sys.setprofile(profile)
        try:
            x = f(*a, **kw)
        finally:
            sys.setprofile(None)
            builtins.__import__ = importer
            Base.__init__ = OWN_INIT
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        sys.set_int_max_str_digits(0)
        if type(y) is KeyError and y.args and not hasattr(y, "known"):
            missing = [val(y.args[0])]
        if type(y) is ModuleNotFoundError and not hasattr(y, "known"):
            raised = [val(y.name)]
        res = ["exc", [k.__name__ for k in type(y).__mro__], "" if missing else val(FAR if type(y) is OverflowError and str(y) == FAR_LATER else str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    after = [raised if n == "raised.name" else [val(vars(e)[n[5:]])] if n[5:] in vars(e) else None for n in names] + [[holds(x)] for x in REFS] + [missing]
    return {"mod": "textlibs", "fn": "bw.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": [*names, *("object %d" % i for i in range(len(REFS))), "the missing key"], "_py": [res, w.log, after]}


def left_is(x, a):
    return any(x is y for y in a)


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
