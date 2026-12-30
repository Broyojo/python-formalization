"""Differential test of functions of Lib/modulefinder.py: the maps, Module, the messages, import_hook and the search by name.

    python3 difftest/textlibs_modfinder.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_site.py. self, the modules and the dicts of self are objects that write down what is asked of them; sys, os.path, io, print, Module and _find_module are calls of the outside, so no file is
read and nothing is imported.
"""

import builtins
import collections
import enum
import getopt
import modulefinder as M

import common
import textlibs_site as S1
from textlibs_site import F, K, NS, Q, U, Deaf, Loose, Mod, Patch, X, boolish, known, meth, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
U.ERR.extend([ImportError, AssertionError, SyntaxError])
FI, MO = M.ModuleFinder, M.Module
r_ = lambda *l: lambda w: (lambda v: v(w) if callable(v) else v)(w.rng.choice(l))


class Cont(X):
    """An object whose `in`, [], []=, <= and - are asked"""
    __contains__ = lambda self, x: self.w.call("in", (x, self), {}, boolish)
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, lambda w: w.held if getattr(w, "held", None) is not None and w.rng.random() < .4 else known_module(w) if w.rng.random() < .3 else dict_(w), [KeyError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v))
    __le__ = lambda self, x: self.w.call("<=", (self, x), {}, boolish)
    __ge__ = lambda self, x: self.w.call("<=", (x, self), {}, boolish)
    __add__ = lambda self, x: self.w.call("+", (self, x))
    __radd__ = lambda self, x: self.w.call("+", (x, self))
    __sub__ = lambda self, x: self.w.call("-", (self, x))


def known_module(w):
    w.held = Cont(w, {"__name__": r_(*["a", "a.b", "a.b.c", "é.b"] * 4, "", ".", "a.", Text("a.b"), None, 5), "__path__": path})
    return w.held


class World(U.World):
    def call(self, name, args=(), kw={}, give=None, exc=None):
        """The new list of _safe_import_hook() in scan_code() is made before the method is read."""
        if getattr(self, "op", None) == "scanCode" and name == "()":
            for x in args:
                if type(x) is list and id(x) not in Q.GIVEN and id(x) not in U.NEW and id(x) not in self.mine:
                    U.NEW[id(x)] = len(self.log) - 1, 0, x
        if getattr(self, "op", None) == "testM":
            self.names(x for x in args if type(x) is list and id(x) not in Q.GIVEN and id(x) not in self.mine)
        return super().call(name, args, kw, give, exc)

    def names(self, l):
        """The lists that the body made: how many calls there were, and which of them it is"""
        for k, x in enumerate(l):
            if id(x) not in U.NEW:
                U.NEW[id(x)] = len(self.log), k, x

    def born(self, x):
        if getattr(self, "op", None) == "anyMaybe" and type(x) is tuple and [type(y) for y in x] == [list, list]:
            self.names(x)
        return super().born(x)


U.World = World


class Map(Mod):
    __setitem__ = Cont.__setitem__


Cont.__name__ = Map.__name__ = "AnObject"


class Lis(Q.Held):
    """A list that is asked for `in` only for an object"""
    __contains__ = lambda self, x: list.__contains__(self, x) if type(x) in (str, int, bool, type(None), Text, bytes, float) else self.w.call("in", (x, self), {}, boolish)


class Text(str):
    """A plain subclass, as the text that it holds"""


class Level(enum.IntEnum):
    ZERO, ONE, TWO = 0, 1, 2


class Pair(collections.namedtuple("Pair", "a b")):
    """A named tuple"""


Lis.__name__, Text.__name__, Pair.__name__, Level.__name__ = "list", "str", "tuple", "int"        # their names in a message are a limit of the frame
before = U.val
VALUES = {type({}.keys()): lambda x: [{"m": "dict_keys"}, {"d": {"d": [val(v) for v in x]}}], Lis: lambda x: {"d": {"d": [val(v) for v in x]}}, Text: lambda x: before(str.__str__(x)), Level: lambda x: before(int(x)), Pair: lambda x: val(tuple(x))}


def val(x):
    return VALUES.get(type(x), before)(x)


U.val = U.P.val = F.B.val = Q.M.val = val
cont = lambda w: Cont(w, {"__name__": name, "__path__": path})
dict_ = r_(*[cont] * 9, None, 5)
name = r_("a", "p", "é", "", "a.b", Text("a"), cont, None, 5, b"a", (1, "a"), lambda w: known(["a"]), lambda w: (Loose(w),))       # an instance of a subclass of str or tuple is a limit of the entry
path = r_(None, None, lambda w: known(["/a"]), "/p", "", cont, lambda w: known([]))
dotted = r_(*["a", "a.b", "a.b.c", "", ".", "a.", ".a", "a..b", "é.x", "abc.d."] * 3, Text("a.b"), Text("a"), None, 5, True, 2.5, b"a", b"")
level = r_(0, 1, 2, 3, 4, 4, -1, True, Level.TWO, 2.0, 2.5, -0.0, float("nan"), cont, None, "x", 10 ** 20)
debug = r_(0, 1, 2, 3, 4, 4, 5, True, Level.TWO, 2.0, 2.5, float("inf"), 1e20, cont, None)
module = r_(*[lambda w: known_module(w)] * 6, None)
two = lambda a, b: r_(*[lambda w: (a(w), b(w))] * 20, lambda w: Pair(a(w), b(w)), lambda w: Pair(a(w), b(w)), None, lambda w: (a(w),), "ab")
three = r_(*[lambda w: (w.rng.choice([None, X(w, {"close": meth()}), X(w, {"close": meth()})]), name(w), w.some())] * 24, None, lambda w: (None, "a"), "abc", "abcd")
strs = lambda w: known([w.rng.choice(["a", "b", "c.d"]) for _ in range(w.rng.randrange(3))])
subs = lambda w: known([w.rng.choice(["*", "*", "a", "b", "é", "te", "", "a.b", *(["__doc__", "__bool__", "real", "upper", "__add__", "__abs__", "__name__", "__dict__", "__class__"] if getattr(w, "typed", False) else []), Text("b"), Text("*"), None, 5, True, 2.5, b"b"]) for _ in range(w.rng.randrange(4))])
# a name of fromlist that is an object is a limit of the entry
hides = lambda w: U.with_w(Lis([w.rng.choice(["a", "a", "é", "p.a", "x.y", None, 5]) for _ in range(w.rng.randrange(4))]), w)
listy = r_(*[strs] * 9, lambda w: ("a",), None, "x", cont)
TOLD = {n: meth() for n in ("msg", "msgin", "msgout")}
finder = lambda w, gives={}: X(w, {**TOLD, "debug": debug, "indent": r_(0, 0, 1, 2, 3, -1, True, None, "x"), "load_module": meth(), "determine_parent": meth(r_(module, module, full)), "find_head_package": meth(two(module, dotted)), "load_tail": meth(module), "import_hook": meth(module, [ImportError, ImportError, SyntaxError]), "ensure_fromlist": meth(), "import_module": meth(module),
                                   "badmodules": dict_, "modules": r_(dict_, dict_, dict_, lambda w: Cont(w, {"get": meth(r_(full, full, None))})), "excludes": r_(cont, hides, hides, hides), "path": path, "any_missing_maybe": meth(two(listy, listy)),
                                   "find_module": meth(three, [ImportError]), "find_all_submodules": meth(listy), "add_module": meth(cont), "replace_paths": r_((), (), known([("a", "b")]), X), "replace_paths_in_code": meth(code), "scan_code": meth(), "scan_opcodes": meth(of(steps)), "_safe_import_hook": meth(), "load_package": meth(cont)})


def named(f):
    """hasattr() and setattr(): an object as the name is a limit of the entry, and another case is drawn"""
    def g(o, n, *v):
        if isinstance(n, X):
            raise U.P.Shape("a name that is an object")
        return f(o, n, *v)
    return g


class Mem(X):
    """A memoryview that is cut once"""
    def __getitem__(self, k):
        return self.w.call("[16:]" if k == slice(16, None) else "[another slice]", (self,))


Mem.__name__ = "AnObject"
FIND = M._find_module
code = r_(X, X, X, None)
LOADERS = ["BuiltinImporter", "FrozenImporter", "SourceFileLoader", "ExtensionFileLoader", "AppleFrameworkLoader", "SourcelessFileLoader", "NamespacePath"]


class Machinery(NS):
    """importlib.machinery: the three lists of suffixes are asked."""
    def __getattr__(self, n):
        if n not in ("EXTENSION_SUFFIXES", "SOURCE_SUFFIXES", "BYTECODE_SUFFIXES"):
            raise AttributeError(n)
        usual = {"E": [".cpython-315-x86_64-linux-gnu.so", ".abi3.so", ".so"], "S": [".py"], "B": [".pyc"]}[n[0]]
        return self.w.call("getattr", (Mod(self.w, "importlib.machinery"), n), {}, r_(*[lambda w: known(usual)] * 12, lambda w: known([]), lambda w: known(["", "o"]), (".py", ".pyw"), "py", None, 5, {}))


class Os(NS):
    @property
    def pathsep(self):
        return self.w.call("getattr", (Mod(self.w, "os"), "pathsep"), {}, r_(":", ";"))


def machinery(w):
    w.mach = {n: Mod(w, "importlib.machinery." + n) for n in LOADERS}
    finder = NS(invalidate_caches=w.fn("importlib.machinery.PathFinder.invalidate_caches"), find_spec=w.fn("importlib.machinery.PathFinder.find_spec", spec, [ImportError]))
    return Machinery(PathFinder=finder, w=w, **w.mach)


loader = lambda w: X(w, {"is_package": meth(r_(False, False, False, True, None, X))}) if w.rng.random() < .8 else w.rng.choice([w.mach["BuiltinImporter"], w.mach["FrozenImporter"], w.mach["NamespacePath"], None])
spec = lambda w: None if w.rng.random() < .1 else X(w, {"loader": loader, "origin": path, "submodule_search_locations": some})
info = r_(*[lambda w: (name(w), "rb", w.rng.choice([0, 1, 1, 1, 2, 2, 2, 3, 5, 5, 6, 7, True, 2.0, 5.5, None, "x", b"x", X(w)]))] * 24, None, lambda w: (None, "a"), "abc", "abcd")
opened = lambda w: X(w, {"read": meth(r_("x = 1", b"x = 1", b"", X, None), [OSError])}) if w.rng.random() < .85 else None


of = lambda one: r_(*[lambda w: known([one(w) for _ in range(w.rng.randrange(4))])] * 9, lambda w: (one(w),), None, X)
froms = lambda w: w.rng.choice([None, None, ("*",), ("*",), known(["*"]), ("a", "*", Text("*")), ("a", "b"), ("a",), (), "*", "ab", b"*", 5]) if w.rng.random() < .9 else known([w.rng.choice(["*", "a", None, 5, b"*", ("*",)]) for _ in range(3)])
modname = r_("a", "a", "é", "", "a.b", Text("a"), None, cont)
steps = r_(*[lambda w: ("store", (modname(w),))] * 6, *[lambda w: ("absolute_import", (froms(w), modname(w)))] * 9, *[lambda w: ("relative_import", (w.rng.choice([1, 2, True]), froms(w), modname(w)))] * 6, lambda w: (Text("store"), ("a",)), ("store", ()), ("store", ("a", "b")), ("other", ()), (b"store", ("a",)), (5, 1), None, "ab", ("absolute_import", "abc"))
table = lambda w: Cont(w, {"update": meth()})
full = lambda w: Cont(w, {"__name__": name, "__path__": path, "__code__": r_(None, X), "globalnames": table, "starimports": table})
whole = r_(*[full] * 12, None)


class View(X):
    """What keys() gives: an object that is read"""
    __iter__ = lambda self: iter(self.w.call("iter", (self,), {}, texts("b", "a", "c.py", "a", "d.so")))


View.__name__ = "AnObject"
texts = lambda *l: lambda w: known([w.rng.choice(l) for _ in range(w.rng.randrange(5))])
FILES = ["a.py", "a.pyc", "b.py", "c.so", "c.abi3.so", "d.cpython-315-x86_64-linux-gnu.so", "__init__.py", "__init__.pyc", "x", "x.txt", ".py", "a.b.py", "é.py", "py", "", "a.pyo", "e.py", Text("b.py"), Text("f.pyc"), b"a.py"]
listed = r_(*[texts(*FILES)] * 12, ("a.py", "b.py"), None, lambda w: View(w))
argv = texts("prog", "-d", "x.py")
syspath = r_(*[texts("", "/l", "/m")] * 20, lambda w: known(["", w.some()]), None, 5, {})
OPTS = [("-d", ""), ("-d", ""), ("-m", ""), ("-p", "/a:/b"), ("-p", "/c"), ("-p", ";:"), ("-p", ""), ("-q", ""), ("-x", "os"), ("-x", ""), ("-z", "1"), (Text("-d"), "")]
two_lists = r_(*[lambda w: (texts(*OPTS)(w), texts("a.py", "m", "-m", "p.*", ".*", "*", "p.q", Text("m.*"), "é")(w))] * 24, None, lambda w: (known([]),), lambda w: (known([None]), known([])), lambda w: (known(["ab", "-dx"]), known([])))
BAD = ["a", "a", "b", "p.a", "p.a", "p.b", "a.b.c", ".a", "a.", ".", "", "é.x", Text("p.c")]
badnames = r_(*[texts(*BAD)] * 16, texts(*BAD, None, 5, 2.5, b"p.a", ("a",), True), ("a", "p.b"), None)
keys = r_(*[texts(*BAD, "abcdefghijklmnopqrstuvwxy", "abcdefghijklmnopqrstuvwxyz")] * 16, texts("a", None, 5, 10 ** 4300), ("b", "a"), None, X, lambda w: known([b"a", b"b"]))
callers = r_(*[texts("a", "-", "p.q", "é", Text("b"))] * 16, texts("a", None, 5, 2.5, b"a"), None, *[lambda w: View(w)] * 4)       # a name that is an object is a limit of the entry


def in_order(w, v):
    """sorted(): texts are put in order, and for other members it is a call of the outside."""
    l = [x for x in v]
    return sorted(l) if all(isinstance(x, str) for x in l) else w.call("sorted", (tuple(l),), {}, lambda w: known(w.rng.sample(l, len(l))), [TypeError])


def importing(w):
    real = __import__

    def f(n, *a, **k):
        if n != "getopt" or w.op != "testM":
            return real(n, *a, **k)
        w.call("import", (n,), {}, None, [ImportError])
        return NS(getopt=w.fn("getopt.getopt", two_lists, [getopt.GetoptError, getopt.GetoptError, ValueError]), error=getopt.GetoptError)
    return f


class Table(Cont):
    """A dict of the finder: its keys are asked"""
    __iter__ = lambda self: iter(self.w.call("iter", (self,), {}, lambda w: badnames(w) or ()))
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, r_(*[lambda w: Table(w, {"keys": meth(callers), "__path__": path, "__file__": r_("/x.py", None, "", X, "/é")})] * 16, None, 5), [KeyError])


Table.__name__ = "AnObject"
tables = lambda w, gives={}: X(w, {**TOLD, "modules": r_(*[lambda w: Table(w, {"keys": meth(keys), "get": meth(r_(full, full, full, None))})] * 16, None, 5), "badmodules": r_(*[lambda w: Table(w, {"keys": meth(keys)})] * 16, None, 5), "excludes": r_(cont, hides, hides, hides),
                                   "any_missing_maybe": meth(two(r_(*[texts(*BAD)] * 9, None, ("a",), X, "ab", 5), r_(*[texts(*BAD)] * 9, None, X)))})
start = r_("/a", "/a/", "/old", "/x", "", Text("/a"), ("/x", "/a"), ("/a/b", "/a"), (), lambda w: K.Texts(w, "/a"))
to = r_("/n", "/n", "", "/a", "é", Text("/q"), lambda w: K.Texts(w, "/k"))
pairs = r_(*[lambda w: known([(start(w), to(w)) for _ in range(w.rng.randrange(4))])] * 12, lambda w: known([(w.rng.choice([5, None, 2.5, b"/a", ("/x", 5), ("/x", None), X(w), "/a", "/a"]), w.rng.choice([None, 5, 2.5, b"x", ("a",), known(["a"]), X(w), "/n"]))]), (), None, lambda w: known([None]), lambda w: known([("a",)]), lambda w: known(["ab", X(w)]), X)
paths_of = lambda w, gives={}: X(w, {**TOLD, "debug": r_(0, 1, 1, 2, boolish), "replace_paths": pairs, "processed_paths": lambda w: Cont(w, {"append": meth()}), "replace_paths_in_code": meth(code)})


def out(w):
    w.read, S1.NOW[0] = Deaf(), w
    sys_ = Mod(w, "sys", {"path": syspath if w.op == "testM" else path, "argv": r_(*[argv] * 12, ("p", "-d"), "abc", None, 5, X), "builtin_module_names": r_(cont, ("sys", "a"), ("sys", "a"))})
    osp = NS(split=w.fn("os.path.split", two(name, name)), splitext=w.fn("os.path.splitext", (lambda w: (name(w), name(w))) if w.op == "findModule_" else two(name, name)), dirname=w.fn("os.path.dirname", name), normpath=w.fn("os.path.normpath", r_(*["/a/b.py", "/a/b.py", "/a", "/old/x.py", "é.py", ""], Text("/a/c.py"))))
    return Patch((M, "print", w.fn("print")), (M, "sys", sys_), (M, "os", Os(w=w, path=osp, listdir=w.fn("os.listdir", listed, [FileNotFoundError, PermissionError, NotADirectoryError, OSError]))), (M, "sorted", lambda v: in_order(w, v)), (M, "ModuleFinder", w.fn("ModuleFinder", X)), (builtins, "__import__", importing(w)), (M, "io", NS(open_code=w.fn("io.open_code", File, [OSError]))), (M, "Module", w.fn("Module", module)), (M, "_find_module", w.fn("_find_module", some, [ImportError])),
                 (M, "packagePathMap", Map(w, "packagePathMap", {"setdefault": meth(lambda w: X(w, {"append": meth()})), "get": meth(listy)})), (M, "replacePackageMap", Map(w, "replacePackageMap", {"get": meth(r_(None, None, "q", "", cont, 5))})), (M, "hasattr", named(hasattr)), (M, "setattr", named(setattr)), (M, "isinstance", w.fn("isinstance", boolish)), (M, "importlib", NS(machinery=machinery(w), _bootstrap_external=NS(_classify_pyc=w.fn("importlib._bootstrap_external._classify_pyc", None, [ImportError])))),
                 (M, "dis", NS(_find_store_names=w.fn("dis._find_store_names", of(some), [StopIteration]), _find_imports=w.fn("dis._find_imports", of(r_(*[lambda w: (modname(w), w.rng.choice([0, 0, 1, 2, True, False, 0.0, None, X(w)]), froms(w))] * 12, None, ("a", 0), "abc")), [StopIteration]))),
                 (M, "type", lambda v: w.call("type", (v,))),
                 (M, "compile", w.fn("compile", code, [SyntaxError])), (M, "memoryview", w.fn("memoryview", Mem)), (M, "marshal", NS(loads=w.fn("marshal.loads", code, [ValueError]))))


class File(X):
    def __enter__(self):
        return self.w.call("with", (self,), {}, some)

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None, False]))


File.__name__ = "AnObject"
S1.out = out
safe = lambda o, n, c, f, level=S1: FI._safe_import_hook(o, n, c, f) if level is S1 else FI._safe_import_hook(o, n, c, f, level)
few = (0, 0, 0, .02, .05)
fun = lambda *a, **k: S1.fun(*a, **{"bad": few, **k})
fun("addPackagePath", M.AddPackagePath, some, some)
fun("replacePackage", M.ReplacePackage, some, some)
fun("moduleInit", MO.__init__, some, self_=finder, left=("file", "path"), some={"file": some, "path": some})
fun("moduleRepr", MO.__repr__, self_=lambda w, gives={}: X(w, {"__name__": name, "__file__": path, "__path__": path}), weight=3)
fun("finderInit", FI.__init__, self_=finder, left=("path", "debug", "excludes", "replace_paths"), some={"path": path, "debug": debug, "excludes": path, "replace_paths": path}, weight=2)
rest = lambda f: lambda o, *a: f(o, *a)
for n in range(3):
    fun("msg%d" % n, rest(FI.msg), level, some, *[name] * n, self_=finder, weight=2)
for f in (FI.msgin, FI.msgout):
    for n in range(3):
        fun(f.__name__ + str(n), rest(f), *[level, some, some][:n], self_=finder)
fun("runScript", FI.run_script, some, self_=finder)
fun("loadFile", FI.load_file, some, self_=finder, weight=2)
fun("importHook", FI.import_hook, dotted, self_=finder, left=("caller", "fromlist", "level"), some={"caller": module, "fromlist": listy, "level": level}, weight=4)
fun("findHead", FI.find_head_package, module, dotted, self_=finder, weight=5)
fun("loadTail", FI.load_tail, module, dotted, self_=finder, weight=5)
fun("addBad", FI._add_badmodule, name, module, self_=finder, weight=3)
fun("addModule", FI.add_module, name, self_=finder, weight=2)
fun("findModule", FI.find_module, r_("a", "a", "é", "x.y", Text("a"), None, 5, 2.5, b"a"), path, self_=finder, left=("parent",), some={"parent": module}, weight=4)
fun("anyMissing", FI.any_missing, self_=finder, weight=2)
fun("importModule", FI.import_module, name, name, module, self_=lambda w, gives={}: finder(w), weight=6)
fun("loadPackage", FI.load_package, name, some, self_=finder, weight=4)
fun("findModule_", lambda *a, **k: FIND(*a, **k), name, left=("path",), some={"path": path}, own="", weight=5)
fun("loadModule", FI.load_module, name, opened, name, info, self_=finder, weight=6)
fun("scanOpcodes", lambda o, c: tuple(FI.scan_opcodes(o, c)), some, self_=lambda w, gives={}: X(w), weight=4)
fun("scanCode", FI.scan_code, lambda w: X(w, {"co_consts": r_(*[lambda w: known([w.some() for _ in range(w.rng.randrange(4))])] * 9, (), (1, "a"), None)}), whole, self_=finder, weight=12)


def of_type(w):
    """m: an object, or a value whose attributes are those of its type; only for this are the names of these in the list, as an object of the test does not write down that it is asked for __dict__"""
    v = w.rng.choice([cont, cont, cont, None, 5, True, "x", ""])
    w.typed = v is not cont
    return cont(w) if v is cont else v


fun("ensureFromlist", FI.ensure_fromlist, of_type, r_(*[subs] * 9, None, 5, "ab", cont), self_=finder, left=("recursive",), some={"recursive": r_(0, 1, 1, None, some)}, weight=5)
fun("safeHook", safe, dotted, module, r_(*[subs] * 6, None, None, 5, "ab", cont), self_=finder, left=("level",), some={"level": level}, weight=6)
fun("determineParent", FI.determine_parent, module, self_=finder, left=("level",), some={"level": r_(0, 1, 1, 1, 2, 2, 3, -1, -1, -2, True, False, Level.ONE, Level.ZERO, 1.0, 2.0, 1.5, 0.0, -1.5, 5.0, float("nan"), None, "x", (1,), b"a")}, weight=7)
fun("findAll", FI.find_all_submodules, lambda w: Cont(w, {"__path__": r_(*[texts("/a", "/b", "é")] * 12, "/p", ("/a",), None, "", 5, cont, X)}), self_=finder, weight=9)
fun("report", FI.report, self_=tables, weight=9)
fun("anyMaybe", FI.any_missing_maybe, self_=tables, weight=9)
fun("replacePaths", FI.replace_paths_in_code, lambda w: X(w, {"co_filename": path, "co_consts": r_(*[lambda w: known([w.some() for _ in range(w.rng.randrange(4))])] * 9, (), (1, "a"), None), "replace": meth(code)}), self_=paths_of, weight=9)
fun("testM", lambda: M.test(), weight=9)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    while True:
        try:
            c = Q.gen_case(r)
            break
        except U.P.Shape:
            pass
    if c["op"].rstrip("012") in ("msg", "msgin", "msgout"):       # one name for each number of arguments
        c["op"] = c["op"].rstrip("012")
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
