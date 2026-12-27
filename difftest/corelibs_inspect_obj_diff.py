"""Differential test of the functions of Lib/inspect.py that ask an object, against lean/PyLean/CoreLibs/InspectMod/Obj.lean.

Usage: python3 difftest/corelibs_inspect_obj_diff.py [--cases N] [--seed S]

The objects write down each question. Their answers are odd, or are exceptions.
"""

import abc
import collections
import dis
import collections.abc
import functools
import inspect
import io
import os
import re
import sys
import tokenize
import types

import common

LOG, FAILS = [], set()
REPRS = ["typing.List[typing.x.typing.y]", "xtyping.a typing.typing.b,.typing.c", "é_typing.\xa0typing."]


class Own(Exception):
    pass


class Aw:
    def __await__(self):
        pass


CLS = {
    "module": types.ModuleType, "type": type, "method": types.MethodType, "function": types.FunctionType, "asyncGen": types.AsyncGeneratorType, "generator": types.GeneratorType,
    "coroutine": types.CoroutineType, "traceback": types.TracebackType, "frame": types.FrameType, "code": types.CodeType, "builtin": types.BuiltinFunctionType, "methodWrapper": types.MethodWrapperType,
    "member": types.MemberDescriptorType, "getset": types.GetSetDescriptorType, "awaitable": Aw, "singledispatchGet": functools._singledispatchmethod_get, "classmethodDescr": types.ClassMethodDescriptorType,
    "wrapperDescr": types.WrapperDescriptorType, "str": str, "tuple": tuple, "dict": dict, "partial": functools.partial, "partialmethod": functools.partialmethod, "plain": int, "genericAlias": types.GenericAlias, "forwardRef": inspect.ForwardRef,
    "property": property, "cached": functools.cached_property, "dyn": types.DynamicClassAttribute, "signature": inspect.Signature}
DOTTED = {3001: "s2001.s2000", 3002: "s2001.<locals>.s2000", 3003: "s2001.s2002.s2000", 3004: "x.s2000", 3005: "s2001.s2001", 3010: "a.pyc", 3011: "b.so", 3012: "<x>", 3013: "c.fwork", 3014: "", 3015: "d.py", 3016: "<y>.fwork", 3017: "<z", 3020: "__main__", 3021: "<module>", 2010: "typing", 2011: "builtins"}
FLAGS = {inspect.CO_GENERATOR: "generator", inspect.CO_COROUTINE: "coroutine", inspect.CO_ASYNC_GENERATOR: "asyncGenerator", inspect.CO_ITERABLE_COROUTINE: "iterableCoroutine", inspect.TPFLAGS_IS_ABSTRACT: "isAbstract"}
BASE = {0: None, 1: type, 2: object, 4: (), 5: inspect._is_coroutine_mark, 6: object.__init__, 7: object.__new__}
OBJS = {}
KEEP = []
NUM = {}


def ask(name, n, more=""):
    LOG.append(f"{name} {n}{more}")
    if (name, n) in FAILS:
        raise Own(n)


def value(d, n):
    if n not in d:
        raise AttributeError(n)
    if d[n] == 9000:
        raise Own(9000)
    if d[n] == 9001:
        raise ValueError("x")
    return obj(d[n])


def obj(n):
    return DOTTED.get(n, f"s{n}") if n >= 2000 else BASE[n] if n < 10 else OBJS[n]


def num(o):
    return next((n for n, s in DOTTED.items() if s == o), None) or int(o[1:]) if type(o) is str else NUM[id(o)]


def make(j):
    n, attrs, tattrs, get = j["id"], dict(j["attrs"]), dict(j["tattrs"]), object.__getattribute__
    base = abc.ABCMeta if j["abc"] else object
    watch = {"__get__", "__set__", "__delete__", "__doc__"}

    class Meta(type(base)):
        def __getattribute__(self, name):
            if name in watch and self is T:
                LOG.append(f"tget {n} {name}")
                return value(tattrs, name)
            return super().__getattribute__(name)

    def getattribute(self, name):
        LOG.append(f"get {n} {name}")
        if name == "__class__":
            if j["cls"] == "none":
                raise AttributeError(name)
            if j["cls"] == "own":
                raise Own(9000)
            return value(attrs, name) if j["cls"] == "attr" else CLS[j["cls"]]
        if name == "items":
            LOG.pop()
            return lambda: items("items", lambda x: (f"s{2000 + num(x) % 5}", x))
        if "bd" in attrs and name in ("parameters", "kind", "args", "replace"):
            LOG.pop()
            if name == "parameters":
                ask("params", n)
                return types.SimpleNamespace(values=lambda: iter([obj(x) for x in j["items"]]))
            if name == "kind":
                ask("kind", n)
                return inspect.Parameter.VAR_POSITIONAL if "asyncGenerator" in j["flags"] else inspect.Parameter.KEYWORD_ONLY
            if name == "args":
                ask("args", n)
                return types.SimpleNamespace(count=lambda x: 2 * ("generator" in j["flags"]))
            return replace
        return value(attrs, name)

    def replace(kind=None, parameters=None):
        if parameters is None:
            assert kind is inspect.Parameter.POSITIONAL_ONLY
            ask("posonly", n)
        else:
            ask("with", n, f" {[num(x) for x in parameters]}")
        return value(attrs, "po")

    def str_(self):
        ask("str", n)
        return f"[{n}]"

    def items(what, f):
        ask(what, n)
        return iter([f(obj(x)) for x in j["items"]])

    def call(self, *a):
        ask("call", n, " " + str([num(x) for x in a]))
        return value(attrs, "ret")

    def and_(self, f):
        ask("and", n, " " + FLAGS[f])
        return FLAGS[f] in j["flags"]

    def bool_(self):
        ask("bool", n)
        return j["truth"]

    def repr_(self):
        ask("repr", n)
        return REPRS[attrs["rep"] % 3] if "rep" in attrs else f"<{n}>"

    def contains(self, name):
        if name is type:
            ask("iter", n)
            return 1 in j["items"]
        ask("in", n, " " + name)
        return (1 if name == "__new__" else 2 if name == "__init__" else int(name[1:])) in j["keys"]

    def getitem(self, name):
        if type(name) is slice:
            assert name == slice(None, -1)
            ask("iter", n)
            return [obj(x) for x in j["items"]][:-1]
        ask("item", n, " " + name)
        return value(attrs, "item")

    def dir_(self):
        ask("dir", n)
        return [obj(x) for x in j["names"]]

    def sub(self, x):
        assert x == 1
        ask("sub", n)
        return n - 11

    def owndoc(self):
        ask("owndoc", n)
        return value(attrs, "own")
    ns = {"__str__": str_, "__sub__": sub, "__contains__": contains, "__getitem__": getitem, "__dir__": dir_, "__doc__": property(owndoc), "__getattribute__": getattribute, "__and__": and_, "__bool__": bool_, "__repr__": repr_, "__iter__": lambda self: items("iter", lambda x: x),
          "__setattr__": lambda self, name, v: ask("set", n, f" {name} {num(v)}")}
    if j["callable"]:
        ns["__call__"] = call
    T = None
    t = Meta("T", (base,), ns)
    o = type.__new__(t, "x", (), {}) if j["abc"] else t()
    T = t
    OBJS[n] = o
    NUM[id(o)] = n
    NUM[id(t)] = n + 500
    NUM[id(Meta)] = n + 1000
    KEEP.append(Meta)


def static(o, name, *default):
    ask("static", num(o), " " + name)
    try:
        return value(STATIC[num(o)], name)
    except AttributeError:
        if not default:
            raise
        return default[0]


STATIC = collections.defaultdict(dict)


class Mods:
    @staticmethod
    def get(m):
        LOG.append(f"modget {num(m)}")
        return obj(Mods.d.get(num(m), 0))


class Sys:
    exc = None
    modules = Mods

    @staticmethod
    def getrecursionlimit():
        return 7

    @staticmethod
    def _getframe(n):
        assert n == 1
        LOG.append("frame")
        return OBJS[10]

    @staticmethod
    def exception():
        LOG.append("exception")
        return Sys.exc


def info(o, context=1):
    assert context == 3
    n = num(o)
    ask("info", n)
    return inspect.Traceback("f", n, "g", None, None, positions=n)


b = lambda v: v if type(v) is bool else repr(v)
d = lambda v: "{}" if type(v) is dict and not v else num(v)


def recs(l):
    for x in l:
        assert type(x) is inspect.FrameInfo and x[1:] == ("f", x.positions, "g", None, None) == (x.filename, x.lineno, x.function, x.code_context, x.index)
    return [[num(x.frame), x.positions] for x in l]


ISA = {"module": "ismodule", "type": "isclass", "method": "ismethod", "member": "ismemberdescriptor", "getset": "isgetsetdescriptor", "function": "isfunction", "asyncGen": "isasyncgen", "generator": "isgenerator",
       "coroutine": "iscoroutine", "traceback": "istraceback", "frame": "isframe", "code": "iscode", "builtin": "isbuiltin", "methodWrapper": "ismethodwrapper"}
I = inspect
ATTR = {"__mro__": I.getmro, "f_lineno": I.getlineno, "gi_state": I.getgeneratorstate, "cr_state": I.getcoroutinestate, "ag_state": I.getasyncgenstate}
FL = {"generator": I.CO_GENERATOR, "coroutine": I.CO_COROUTINE, "iterableCoroutine": I.CO_ITERABLE_COROUTINE}
A = lambda: OBJS[10]
RUN = {f"isA:{c}": (lambda f=getattr(I, n): f(A()), b) for c, n in ISA.items()} | {f"attr:{n}": (lambda f=f: f(A()), num) for n, f in ATTR.items()} | {
    f"codeflag:{n}": (lambda f=f: I._has_code_flag(A(), f), b) for n, f in FL.items()} | {
    "package": (lambda: I.ispackage(A()), b), "methoddescr": (lambda: I.ismethoddescriptor(A()), b), "datadescr": (lambda: I.isdatadescriptor(A()), b), "routine": (lambda: I.isroutine(A()), b),
    "awaitable": (lambda: I.isawaitable(A()), b), "sigbuiltin": (lambda: I._signature_is_builtin(A()), b), "functionlike": (lambda: I._signature_is_functionlike(A()), b),
    "genfunction": (lambda: I.isgeneratorfunction(A()), b), "asyncgenfunction": (lambda: I.isasyncgenfunction(A()), b), "mark": (lambda: I._has_coroutine_mark(A()), b),
    "corofunction": (lambda: I.iscoroutinefunction(A()), b), "markcoro": (lambda: I.markcoroutinefunction(A()), num), "abstract": (lambda: I.isabstract(A()), b),
    "genlocals": (lambda: I.getgeneratorlocals(A()), d), "agenlocals": (lambda: I.getasyncgenlocals(A()), d), "corolocals": (lambda: I.getcoroutinelocals(A()), d),
    "descrget": (lambda: I._descriptor_get(A(), OBJS[11]), num), "unwrap": (lambda: I.unwrap(A()), num), "unwrapstop": (lambda: I.unwrap(A(), stop=OBJS[11]), num),
    "outer": (lambda: I.getouterframes(A(), 3), recs), "inner": (lambda: I.getinnerframes(A(), 3), recs), "stack": (lambda: I.stack(3), recs), "trace": (lambda: I.trace(3), recs)}
members = lambda l: [[n, num(v)] for n, v in l]
DOC = {"findclass": (lambda: I._findclass(A()), num), "finddoc:1": (lambda: I._finddoc(A()), num), "finddoc:0": (lambda: I._finddoc(A(), search_in_class=False), num), "owndoc": (lambda: I._getowndoc(A()), num)} | {
    f"getdoc:{a}{b_}": (lambda a=a, b_=b_: I.getdoc(A(), fallback_to_class_doc=bool(a), inherit_class_doc=bool(b_)), lambda v: v) for a in (0, 1) for b_ in (0, 1)} | {
    "members:0": (lambda: I.getmembers(A()), members), "members:p": (lambda: I.getmembers(A(), OBJS[11]), members), "membersstatic:0": (lambda: I.getmembers_static(A()), members),
    "membersstatic:p": (lambda: I.getmembers_static(A(), OBJS[11]), members)}
RUN |= DOC


class Fake:
    """Stands for the modules linecache, os and importlib in inspect, with what the case says."""
    path = machinery = property(lambda self: self)
    BYTECODE_SUFFIXES, SOURCE_SUFFIXES, EXTENSION_SUFFIXES = [".pyc"], [".py", ".pyw"], [".cpython.so", ".so"]
    splitext, normcase = staticmethod(os.path.splitext), staticmethod(lambda p: p)
    c = None

    @property
    def cache(self):
        return self

    def __contains__(self, p):
        ask("cache", 0, " " + p)
        return p in self.c["cache"]

    def exists(self, p):
        ask("exists", 0, " " + p)
        return p in self.c["exist"]

    def abspath(self, p):
        ask("abs", 0, " " + p)
        return "/" + p

    def checkcache(self, p):
        ask("check", 0, " " + p)

    def getlines(self, p, *d):
        ask("getlines", 0, " " + p + "".join(f" {num(x)}" for x in d))
        return list(self.c["lines"])

    def _getlines_from_code(self, code):
        ask("codelines", num(code))
        return list(self.c["lines2"])

    def getmodule(self, o, p):
        ask("module", num(o), " " + p)
        return obj(self.c["module"])

    def getblock(self, l):
        ask("block", 0, f" {len(l)}")
        return l[:2]


class Vars:
    def __init__(self, o):
        self.o = num(o)

    def __getitem__(self, name):
        assert name == "__firstlineno__"
        ask("first", self.o)
        d = STATIC[self.o]
        if d.get("first") == 9002:
            raise TypeError
        if "first" not in d:
            raise KeyError
        return value(d, "first") if d["first"] >= 9000 else d["first"] - 10


FAKE = Fake()


def answer(what, attr, own=False):
    def f(o, *more):
        n = num(o)
        ask(what, n, "".join(f" {num(x)}" for x in more))
        return o if own and attr not in STATIC[n] else value(STATIC[n], attr)
    return f


def unwrap(o, stop=None):
    """`unwrap`, which says how it was called."""
    if stop is None:
        return answer("unwrap0", "uw0", True)(o)
    names = stop.__code__.co_names
    assert ("_signature_is_builtin" in names) != ("MethodType" in names)
    return answer("unwrapB", "uwB", True)(o) if "_signature_is_builtin" in names else answer("unwrapM", "uwM", True)(o)


class SigCls:
    @staticmethod
    def from_callable(o):
        assert o is object
        ask("ofobject", 0)
        return OBJS[10]


OPT = {"globals": {1: 2}, "locals": {3: 4}, "eval_str": 5, "annotation_format": 6}


def partial_(w, p, extra=()):
    assert extra in ((), (None,))
    return answer("partialNone" if extra else "partial", "pt")(w, p)


def with_options(what, names):
    def f(cls, o, *text, **kw):
        assert cls is SigCls and kw == {n: v for n, v in (OPT | {"skip_bound_arg": SKIP[0]}).items() if n in names}
        return answer(what, "ff")(o, *text)
    return f


def fromstr(cls, o, text, *skip):
    # Only `_signature_from_builtin` passes `skip_bound_arg` on.
    assert cls is SigCls and list(skip) == ([SKIP[0]] if C[0]["fn"].endswith("builtin") else [])
    return answer("fromstr", "ff")(o, text)


SKIP = [True]
BUILTIN = inspect._signature_from_builtin
HELPERS = {"unwrap": unwrap, "_signature_bound_method": answer("bound", "bd"), "_signature_get_partial": partial_, "_signature_from_function": with_options("fromfunction", ["skip_bound_arg", *OPT]),
           "_signature_from_builtin": with_options("frombuiltin", ["skip_bound_arg"]), "_signature_fromstr": fromstr}
SIG = {"sig:of": (lambda: I._signature_from_callable(A(), follow_wrapper_chains=C[0]["follow"], skip_bound_arg=C[0]["skip"], sigcls=SigCls, **OPT), num)} | {
    "sig:builtin": (lambda: BUILTIN(SigCls, A(), skip_bound_arg=C[0]["skip"]), num)} | {
    f"sig:user:{n}": (lambda n=n: I._signature_get_user_defined_method(A(), n, follow_wrapper_chains=C[0]["follow"]), num) for n in ("__new__", "__init__", "__call__")}
C = [None]
annotation = lambda r: ["s", r] if type(r) is str and r not in DOTTED.values() and not re.fullmatch(r"s\d+", r) else ["o", num(r)]
FMT = {"fmt:annot": (lambda: I.formatannotation(A(), obj(2012), quote_annotation_strings=C[0]["quote"]), annotation), "fmt:rel": (lambda: I.formatannotationrelativeto(OBJS[11])(A()), annotation)}
same = lambda v: v
listed = lambda r: [list(r[0]), r[1]]
SRC = {"src:file": (lambda: I.getfile(A()), num), "src:sourcefile": (lambda: I.getsourcefile(A()), same), "src:absfile": (lambda: I.getabsfile(A()), same), "src:absfile1": (lambda: I.getabsfile(A(), "q"), same),
       "src:find": (lambda: I.findsource(A()), listed), "src:lines": (lambda: I.getsourcelines(A()), listed), "src:source": (lambda: I.getsource(A()), same), "src:comments": (lambda: I.getcomments(A()), same)}
RUN |= SRC | SIG | FMT
assert I._getowndoc(type) == type.__doc__


class X:
    """An object with these attributes, that writes down each read."""

    def __init__(self, n, cls, **kw):
        object.__setattr__(self, "d", kw | {"__class__": cls})
        object.__setattr__(self, "n", n)

    def __getattribute__(self, name):
        d, n = object.__getattribute__(self, "d"), object.__getattribute__(self, "n")
        if name != "__class__":
            ask(name, n)
        return d[name]

    def __repr__(self):
        n = object.__getattribute__(self, "n")
        ask("repr", n)
        return f"<{n}>"


def num1(o):
    return object.__getattribute__(o, "n")


def t_frameinfo(c):
    def positions():
        ask("co_positions", 3)
        return iter([tuple(p) for p in c["ps"]])

    class C(X):
        def __getattribute__(self, name):
            return positions if name == "co_positions" else super().__getattribute__(name)
    code = C(3, types.CodeType, co_name="g")
    frame = X(2, types.FrameType if c["frame"] else int, f_code=code, f_lasti=c["lasti"], f_lineno=c["fline"])
    o = X(1, types.TracebackType, tb_frame=frame, tb_lasti=c["lasti"], tb_lineno=c["tbline"]) if c["tb"] else frame

    def getsourcefile(f):
        ask("file", num1(f))
        return "F" if len(c["src"]) % 2 else None

    def findsource(f):
        ask("source", num1(f))
        if c["bad"]:
            raise OSError if c["bad"] == "os" else Own(5)
        return list(c["src"]), 7
    old = inspect.getsourcefile, inspect.getfile, inspect.findsource
    inspect.getsourcefile, inspect.getfile, inspect.findsource = getsourcefile, lambda f: "F", findsource
    LOG.clear()
    try:
        r = inspect.getframeinfo(o, c["ctx"])
    except Own as e:
        r = {"user": e.args[0]}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": str(e)}
    else:
        n, l = r.lineno, c["src"]
        assert type(r) is inspect.Traceback and len(r) == 5
        assert repr(r) == f"Traceback(filename={r[0]!r}, lineno={r[1]!r}, function={r[2]!r}, code_context={r[3]!r}, index={r[4]!r}, positions={r.positions!r})"
        q = inspect.FrameInfo("x", *r, positions=r.positions)
        assert repr(q) == f"FrameInfo(frame='x', filename={r[0]!r}, lineno={r[1]!r}, function={r[2]!r}, code_context={r[3]!r}, index={r[4]!r}, positions={r.positions!r})"
        assert inspect.Traceback(*r).positions is None and inspect.FrameInfo("x", *r).positions is None
        # The law of the lines.
        if r.code_context is not None and 1 <= n <= len(l):
            assert len(r.code_context) == min(c["ctx"], len(l)) and r.code_context[r.index] == l[n - 1]
            assert r.index == c["ctx"] // 2 or r.index < c["ctx"] // 2 and n - 1 == r.index or r.index > c["ctx"] // 2 and len(l) - n == len(r.code_context) - 1 - r.index
        r = list(r) + [list(r.positions)]
    finally:
        inspect.getsourcefile, inspect.getfile, inspect.findsource = old
    return {"r": r, "log": list(LOG)}


def plain(f):
    try:
        return f()
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def t_getargs(c):
    flags = c["va"] * inspect.CO_VARARGS | c["vk"] * inspect.CO_VARKEYWORDS
    code = Fake(co_argcount=c["n"], co_kwonlyargcount=c["m"], co_varnames=tuple(c["names"]), co_flags=flags)
    frame = types.SimpleNamespace(f_code=code, f_locals=LOG)
    r = plain(lambda: inspect.getargs(code))
    v = plain(lambda: inspect.getargvalues(frame))
    if type(r) is dict:
        assert v == r
        return r
    assert type(r) is inspect.Arguments and type(v) is inspect.ArgInfo and v[:3] == tuple(r) and v.locals is LOG
    try:
        inspect.getargs(5)
        assert False
    except TypeError as e:
        assert str(e) == "5 is not a code object"
    return list(r)


class Fake(types.SimpleNamespace):
    @property
    def __class__(self):
        return types.CodeType


def t_missing(c):
    return plain(lambda: inspect._missing_arguments("f", c["names"], c["pos"], dict.fromkeys(c["have"])))


def t_toomany(c):
    return plain(lambda: inspect._too_many("f", ["x"] * c["n"], c["kwo"], "v" if c["va"] else None, c["d"], c["given"], dict.fromkeys(c["have"])))


def t_callargs(c):
    ps, i = [], len(c["a"]) - len(c["d"])
    po = c["posonly"]
    for k, n in enumerate(c["a"]):
        ps.append(n + (f"={c['d'][k - i]}" if k >= i else ""))
        if k + 1 == po:
            ps.append("/")
    ps += ["*" + c["va"]] if c["va"] else ["*"] if c["kwo"] else []
    kwd = dict(c["kwd"])
    ps += [n + (f"={kwd[n]}" if n in kwd else "") for n in c["kwo"]] + (["**" + c["vk"]] if c["vk"] else [])
    env = {}
    exec(f"def f({', '.join(ps)}): return locals()", env)
    f, a, kw = env["f"], list(c["args"]), dict(c["kw"])
    if c["method"] and a:
        r = plain(lambda: inspect.getcallargs(types.MethodType(f, a[0]), *a[1:], **kw))
    else:
        r = plain(lambda: inspect.getcallargs(f, *a, **kw))
    real = plain(lambda: f(*a, **kw))
    # The law: the call works exactly if getcallargs does, with the same values, unless a keyword names a positional-only parameter.
    if not set(kw) & set(c["a"][:po]):
        assert ("exc" in r and type(r["exc"]) is str) == ("exc" in real and type(real["exc"]) is str), (ps, a, kw, r, real)
        if type(r.get("exc")) is not str:
            assert r == real
    if type(r.get("exc")) is str:
        return r
    return [[n, {"t": list(v)} if type(v) is tuple else {"d": list(map(list, v.items()))} if type(v) is dict else v] for n, v in r.items()]


def tokens(lines):
    """The tokens that `getblock` gets, and how they end."""
    toks = []
    try:
        for t in tokenize.generate_tokens(iter(lines).__next__):
            toks.append([tokenize.tok_name[t.type], t.string, *t.start, t.end[1]])
    except IndentationError:
        return toks, "indentation"
    except SyntaxError as e:
        return toks, "unmatched" if "unmatched" in e.msg else f"SyntaxError: {e.args[0]}"
    except tokenize.TokenError as e:
        return toks, f"TokenError: {e.args[0]}"
    return toks, "done"


def t_getblock(c):
    try:
        r = inspect.getblock(list(c["s"]))
    except (SyntaxError, tokenize.TokenError) as e:
        return {"exc": "passes", "msg": f"{type(e).__name__}: {e.args[0]}"}
    # The law: for a definition that the generator made, its own lines.
    if c["law"] is not None:
        assert r == c["s"][:c["law"]], (c["s"], r)
    return r


def source(rng):
    """A definition as text, with what follows it, and the number of its lines."""
    def body(ind, depth):
        out = []
        for i in range(rng.randint(1, 3)):
            x = rng.random()
            if x < .25 and depth:
                out.append(" " * ind + rng.choice(["if x:", "def g(a,", "class D:  # d", "while (y or"]))
                if out[-1].endswith(","):
                    out.append("  b):")
                elif out[-1].endswith("or"):
                    out.append("z):")
                if rng.random() < .3:
                    out.append(rng.choice(["", "# low", " " * (ind + 9) + "# high"]))
                out += body(ind + rng.choice([1, 2, 4]), depth - 1)
            else:
                out += rng.choice([["y = 1"], ["return (1,", "2)"], ["pass  # c"], ["s = \"\"\"a", "b\"\"\""], ["f(lambda: 0)"], ["# note", "z = 2"], ["", "z = 3"], ["@d", "def h(): pass"]])
                k = len(out)
                j = next(i for i in range(k - 1, -1, -1) if out[i] in ("y = 1", "return (1,", "pass  # c", "s = \"\"\"a", "f(lambda: 0)", "# note", "", "@d"))
                for q in range(j, k):
                    if out[q] and out[q] not in ("2)", "b\"\"\""):
                        out[q] = " " * ind + out[q]
        return out
    out = []
    for _ in range(rng.randint(0, 2)):
        out += rng.choice([["@dec"], ["@dec(1,", "  2)"], ["@a.b", "# c"], ["@dec", ""]])
    ind = rng.choice([1, 2, 4])
    if rng.random() < .2:
        out += [rng.choice(["def f(): pass", "class C: x = 1", "async def f(): return 1", "x = lambda: 0", "f(lambda a: a)"])]
        n = len(out)
    else:
        out += rng.choice([["def f():"], ["class C(A,", " B):"], ["async def f(a, b=(1)): # c"], ["def f():", "", "# low"]]) + body(ind, 2)
        n = len(out)
        for _ in range(rng.randint(0, 2)):
            if rng.random() < .5:
                out.append("")
            else:
                out.append(" " * ind + "# more")
                n = len(out)
    rest = rng.choice([[], ["x = 1"], ["", "# after", "x = 2"], ["def k():", "  pass"], ["# after"], ["", "@d", "class K: pass"]])
    return [l + "\n" for l in out + rest], n


def t_tree(c):
    made = []
    for i, (b, k) in enumerate(zip(c["bases"], c["keys"])):
        if i < 2:
            made.append([object, type][i])
        else:
            made.append(type(k[1], tuple(made[x] for x in b), {"__module__": k[0]}))
    enc = lambda l: [{"l": enc(x)} if type(x) is list else [made.index(x[0]), [made.index(b) for b in x[1]]] for x in l]
    return enc(inspect.getclasstree([made[i] for i in c["classes"]], c["unique"]))


def gentree(rng, c):
    n = rng.randint(2, 9)
    bases, keys, made = [[], [0]], [["builtins", "object"], ["builtins", "type"]], [object, type]
    while len(bases) < n:
        b = rng.sample(range(2, len(bases)), min(len(bases) - 2, rng.randint(1, 3))) or [rng.choice([0, 0, 0, 1])]
        k = [rng.choice(["m", "m", "n", "builtins"]), rng.choice(["a", "b", "ab", "B", "object"])]
        try:
            made.append(type(k[1], tuple(made[i] for i in b), {"__module__": k[0]}))
        except TypeError:
            continue
        bases.append(b)
        keys.append(k)
    c |= {"bases": bases, "keys": keys, "classes": [rng.randrange(n) for _ in range(rng.randint(0, n + 1))], "unique": rng.random() < .6}


def t_closure(c):
    ns = dict(map(tuple, c["globals"]))
    f = eval(compile(c["src"], "<c>", "eval"), {})(*[None] * len(c["free"]))
    assert list(f.__code__.co_freevars) == c["free"]
    g = types.FunctionType(f.__code__, {}, closure=tuple(types.CellType(*([] if v is None else [v])) for v in c["cells"]) if c["free"] else None)
    d = g.__globals__
    d.clear()
    d |= ns
    if "__builtins__" in d:
        d["__builtins__"] = dict(map(tuple, c["ns"]))
        if c["module"]:
            m = types.ModuleType("m")
            m.__dict__.clear()
            m.__dict__.update(d["__builtins__"])
            d["__builtins__"] = m
    old = inspect.builtins
    inspect.builtins = types.SimpleNamespace(**dict(map(tuple, c["std"])))
    try:
        r = inspect.getclosurevars(types.MethodType(g, 1) if c["method"] else g)
        n = lambda x: [[k, 77 if k == "__builtins__" else v] for k, v in sorted(x.items())]
        return [n(r.nonlocals), n(r.globals), n(r.builtins), sorted(r.unbound)]
    except ValueError as e:
        return ["ValueError", str(e)]
    finally:
        inspect.builtins = old


def genclosure(rng, c):
    names = ["a", "b", "c", "d", "e"]
    free = sorted(rng.sample(names, rng.choice([0, 0, 1, 2])))
    word = lambda: rng.choice(names + ["__builtins__"] * (rng.random() < .2)) + (("." + rng.choice(names)) * (rng.random() < .4)) + ("()" * (rng.random() < .2))
    used = [word() for _ in range(rng.randint(0, 6))] + free
    src = f"lambda {', '.join(free)}: lambda: [{', '.join(used)}]"
    f = eval(compile(src, "<c>", "eval"), {})(*[None] * len(free))
    d = lambda p: [[n, rng.randint(1, 60)] for n in names if rng.random() < p]
    c |= {"src": src, "free": free, "cells": [None if rng.random() < .1 else rng.randint(1, 60) for _ in free], "code": [[{"LOAD_ATTR": 0, "LOAD_GLOBAL": 1}.get(i.opname, 2), i.argval if type(i.argval) is str else ""] for i in dis.get_instructions(f)],
          "globals": d(.4) + [["__builtins__", 77]] * (rng.random() < .5), "ns": d(.4), "std": d(.4), "module": rng.random() < .5, "method": rng.random() < .3}


def t_argvalues(c):
    say = lambda n, p: lambda o: (ask(n, o), f"{p}{o}")[1]

    class Locals:
        def __getitem__(self, n):
            ask("item", n)
            if n not in c["locals"]:
                raise KeyError
            return n + 50
    LOG.clear()
    try:
        r = inspect.formatargvalues(c["names"], c["va"], c["vk"], Locals(), say("arg", "a"), say("varargs", "*"), say("varkw", "**"), say("value", "="))
    except Own as e:
        r = {"user": e.args[0]}
    except KeyError:
        r = {"exc": "KeyError", "msg": ""}
    # The defaults.
    assert inspect.formatargvalues(["a", "b"], "c", "d", {"a": 1, "b": "x", "c": (), "d": {}}) == "(a=1, b='x', *c=(), **d={})"
    return {"r": r, "log": list(LOG)}


def t_cleandoc(c):
    r = inspect.cleandoc(c["s"])
    first = c["s"].expandtabs().split("\n")[0]
    if first.strip(" "):
        assert inspect.cleandoc(r) == r
    return r


def t_indentsize(c):
    return inspect.indentsize(c["s"])


def t_modname(c):
    m = inspect.importlib.machinery
    old, m.all_suffixes = m.all_suffixes, lambda: list(c["sufs"])
    try:
        return inspect.getmodulename(c["s"])
    finally:
        m.all_suffixes = old


isT = lambda o: issubclass(type(o), type)


def graph(d):
    """The classes and objects of a description: (all objects by number, the object that is asked, the class that is asked). A question that runs code is an error."""
    def ran(*a):
        raise AssertionError("code ran")
    kinds = [type(f"K{i}", (), {n: ran for n in l}) for i, l in enumerate([[], ["__get__"], ["__get__", "__set__"], ["__get__", "__delete__"], ["__set__"]])]

    class Slot:
        __slots__ = ("m",)

    class Other:
        pass
    objs = [type, object, *kinds, *(k() for k in kinds), Slot.__dict__["m"], Other.__dict__["__dict__"], property(ran), object(), Slot]
    vals = objs[7:12] + [objs[15]]
    dicts = objs[12:15] + [objs[15]]
    made = []
    for i, m in enumerate(d["classes"]):
        ns = {n: vals[v] for n, v in m["attrs"]}
        if m["dict"] is not None:
            ns["__dict__"] = dicts[m["dict"]]
        bases = tuple(made[b] for b in m["bases"]) or ((type,) if m["ismeta"] else (Slot,))
        if m["ga"] and not m["ismeta"]:
            ns["__getattribute__"] = ns["__getattr__"] = ran
        try:
            made.append((made[m["meta"]] if m["meta"] is not None else type(bases[0]) if not m["ismeta"] else type)(f"C{i}", bases, ns))
        except TypeError:
            made.append(kinds[0])
    cls = made[d["cls"]]
    if issubclass(cls, type):
        o = cls("T", (), {})
    else:
        o = object.__new__(cls)
        if d["m"] and issubclass(cls, Slot):
            Slot.__dict__["m"].__set__(o, {} if d["m"] == 1 else 5)
    try:
        dd = object.__getattribute__(o, "__dict__") if not isT(o) else {}
        if type(dd) is dict:
            dd.update({n: vals[v] for n, v in d["inst"]})
    except (AttributeError, AssertionError, TypeError):
        pass
    return objs + made + [o], made


def t_static(c):
    objs, made = graph(c["g"])
    obj = lambda n: objs[n]
    num = {}
    for i, o in enumerate(objs):
        num.setdefault(id(o), i)
    miss = inspect._sentinel
    e = lambda v: None if v is miss else num.get(id(v), 9999)
    o, k = objs[c["o"]], objs[c["c"]]
    a = c["a"]
    r = []
    for f in (lambda: e(inspect.getattr_static(o, a, *([] if c["d"] is None else [objs[c["d"]]]))), lambda: e(inspect._check_class(k, a)), lambda: e(inspect._shadowed_dict(k)), lambda: e(inspect._check_instance(o, a))):
        r.append(plain(f))
    if not c["chk"]:
        r[3] = None
    return r


def genstatic(rng, c):
    names = ["x", "y", "__get__", "__set__"]
    n = rng.randint(1, 5)
    classes = []
    for i in range(n):
        ismeta = rng.random() < .3
        same = [j for j in range(i) if classes[j]["ismeta"] == ismeta]
        metas = [j for j in range(i) if classes[j]["ismeta"]]
        classes.append({"ismeta": ismeta, "bases": rng.sample(same, rng.randint(0, min(2, len(same)))), "meta": rng.choice(metas) if metas and not ismeta and rng.random() < .6 else None, "ga": rng.random() < .5,
                        "attrs": [[a, rng.randrange(6)] for a in names if rng.random() < .35], "dict": rng.randrange(4) if rng.random() < .2 else None})
    g = {"classes": classes, "m": rng.randrange(3), "cls": n - 1, "inst": [[a, rng.randrange(6)] for a in names if rng.random() < .5]}
    objs, made = graph(g)
    num = {}
    for i, o in enumerate(objs):
        num.setdefault(id(o), i)
    mro, slot = type.__dict__["__mro__"].__get__, type.__dict__["__dict__"].__get__
    extra = []

    def ref(v):
        if id(v) not in num:
            num[id(v)] = 9999
        return num[id(v)]
    nodes, own, mem, hot = [], [], [], []
    for i, o in enumerate(objs):
        if num[id(o)] != i:
            continue
        t = type(o)
        nd = {"id": i, "ty": num.get(id(t), 9998), "mro": [], "dict": [], "inst": None}
        if isT(o):
            nd["mro"] = [num.get(id(k), 9997) for k in mro(o)]
            s = slot(o)
            for a in names + ["__delete__", "__dict__"]:
                if a in s:
                    v = s[a]
                    if a == "__dict__" and type(v) is types.GetSetDescriptorType and v.__name__ == "__dict__" and (v.__objclass__ is o or v.__objclass__ is object):
                        nd["dict"].append([a, 5000 + i])
                        own.append([i, 5000 + i])
                    else:
                        nd["dict"].append([a, ref(v)])
        try:
            dd = object.__getattribute__(o, "__dict__")
            nd["inst"] = [[a, ref(dd[a])] for a in names if a in dd] if type(dd) is dict else type(dd).__name__
        except AttributeError:
            pass
        except TypeError as e:
            nd["inst"] = {"fail": str(e)}
        except AssertionError:
            hot.append(i)
        nodes.append(nd)
        if type(o) is types.MemberDescriptorType:
            mem.append([i])
    # The types of functions and descriptors, which have none of the names asked for but __get__ and __set__, are not in the graph: no such value is asked further.
    cl = [i for i in range(len(objs)) if isT(objs[i]) and num[id(objs[i])] == i]
    last = num[id(objs[-1])]
    c |= {"g": g, "nodes": nodes, "own": own, "mem": mem, "o": (o := rng.choice([last, last, last, rng.choice(cl)])), "chk": not isT(objs[o]) and o not in hot, "c": rng.choice(cl), "a": rng.choice(["x", "x", "y", "y", "__get__"]), "d": rng.choice([None, 1])}


TYPED = {k[2:]: v for k, v in list(globals().items()) if k.startswith("t_")}


def gentyped(rng, fn):
    c = {"mod": "corelibs", "fn": "inspect." + fn, "fails": []}
    names = lambda l, k: rng.sample(l, rng.randint(0, k))
    text = lambda: "".join(rng.choice("  \t\n\n a b\r\x0b\xa0") for _ in range(rng.randint(0, 24)))
    if fn in ("cleandoc", "indentsize"):
        c["s"] = text()
    elif fn == "tree":
        gentree(rng, c)
    elif fn == "closure":
        genclosure(rng, c)
    elif fn == "argvalues":
        c |= {"names": [rng.randint(1, 5) for _ in range(rng.randint(0, 4))], "va": rng.choice([0, 6]), "vk": rng.choice([0, 7]), "locals": [n for n in range(1, 8) if rng.random() < .97]}
        if rng.random() < .3:
            c["fails"] = [[rng.choice(["arg", "item", "value", "varargs", "varkw"]), rng.choice([1, 2, 3, 6, 7, 51, 56])]]
    elif fn == "getblock":
        c["s"], c["law"] = source(rng)
        if rng.random() < .5:
            l = c["s"] = c["s"][rng.randint(0, len(c["s"]) // 2):]
            c["law"] = None
            for _ in range(rng.randint(0, 2)):
                l.insert(rng.randint(0, len(l)), rng.choice(["  # x\n", ")\n", "    y\n", "(\n", "'" * 3 + "\n", "else:\n", "\n", "f'{'\n", " z = 3\n", "$ ?\n"]))
        c["toks"], c["end"] = tokens(c["s"])
    elif fn == "modname":
        sufs = rng.sample([".py", ".pyc", ".so", ".abi3.so", ".cpython-315-x86_64-linux-gnu.so", ".pyw", "y", "x.py"], rng.randint(0, 6))
        c |= {"sufs": sufs, "s": rng.choice(["", "/", "/a/b/", "d.py/", "../"]) + rng.choice(["", "a", "m.x", "."]) + rng.choice(sufs + ["", ".txt", ".py"])}
    elif fn == "static":
        genstatic(rng, c)
    elif fn == "frameinfo":
        o = lambda n: None if rng.random() < .15 else rng.randint(*n)
        src = [f"l{i}" for i in range(rng.choice([0, 1, 2, 3, 5, 9]))]
        c |= {"tb": rng.random() < .5, "frame": rng.random() < .9, "lasti": rng.randint(-2, 7), "tbline": o((0, 11)), "fline": o((0, 11)), "ps": [[o((-1, 11)) for _ in range(4)] for _ in range(rng.randint(1, 4))], "src": src,
              "ctx": rng.choice([-1, 0, 1, 1, 2, 3, 4, 5, 8, 20]), "bad": rng.choice(["", "", "", "", "os", "own"])}
        if rng.random() < .2:
            c["fails"] = [[n, i] for n, i in [("tb_frame", 1), ("tb_lasti", 1), ("tb_lineno", 1), ("f_lineno", 2), ("f_lasti", 2), ("f_code", 2), ("co_name", 3), ("co_positions", 3), ("repr", 2), ("file", 2)] if rng.random() < .15]
    elif fn == "getargs":
        n = rng.randint(0, 7)
        c |= {"names": [f"n{i}" for i in range(n)], "n": rng.randint(0, 3), "m": rng.randint(0, 2), "va": rng.random() < .5, "vk": rng.random() < .5}
    elif fn == "missing":
        l = rng.sample(["a", "b", "c", "d'", "é"], rng.randint(0, 5))
        c |= {"names": l, "pos": rng.random() < .5, "have": [n for n in l if rng.random() < .3] + ["z"]}
    elif fn == "toomany":
        n = rng.randint(0, 3)
        c |= {"n": n, "kwo": names(["a", "b", "c"], 3), "va": rng.random() < .2, "d": rng.randint(0, n), "given": rng.randint(0, 4), "have": names(["a", "b", "c", "d"], 4)}
    else:
        l = rng.sample(["a", "b", "c", "d", "e", "g"], 6)
        a = [l.pop() for _ in range(rng.randint(0, 3))]
        va, vk = [l.pop() if rng.random() < .3 else None for _ in range(2)]
        kwo = [l.pop() for _ in range(min(len(l), rng.randint(0, 2)))]
        pool = a[1:] * 2 + kwo * 4 + ["x"]
        if rng.random() < .3:
            pool += a[:1] + ["y"] + [n for n in (va, vk) if n]
        kw = list(dict.fromkeys(rng.choice(pool) for _ in range(rng.randint(0, 4))))
        c |= {"a": a, "posonly": rng.randint(0, len(a)) if rng.random() < .4 else 0, "va": va, "vk": vk, "d": [rng.randint(1, 9) for _ in range(rng.randint(0, len(a)))], "kwo": kwo, "kwd": [[n, rng.randint(1, 9)] for n in kwo if rng.random() < .5],
              "args": [rng.randint(1, 9) for _ in range(rng.randint(0, len(a) + rng.randint(0, 1)))], "kw": [[n, rng.randint(1, 9)] for n in kw], "method": rng.random() < .2}
    return c


def run(c):
    if (fn := c["fn"].split(".", 1)[1]) in TYPED:
        FAILS.clear()
        FAILS.update(tuple(x) for x in c["fails"])
        return {"ok": TYPED[fn](c)}
    OBJS.clear()
    NUM.clear()
    KEEP.clear()
    FAILS.clear()
    for n, o in BASE.items():
        NUM[id(o)] = n
        NUM[id(type(o))] = n + 500
    NUM[id(type)], NUM[id(object)] = 1, 2
    FAILS.update(tuple(x) for x in c["fails"])
    STATIC.clear()
    for j in c["objs"]:
        STATIC[j["id"]] = dict(j["attrs"])
        STATIC[j["id"] + 500] = dict(j["tattrs"])
        make(j)
    Mods.d = dict(c.get("mods", []))
    Sys.exc = OBJS[10] if len(c["objs"]) > 1 else None
    f, enc = RUN[c["fn"].split(".", 1)[1]]
    if "src:" in c["fn"]:
        FAKE.c = c
        saved = {n: getattr(inspect, n) for n in ("linecache", "os", "importlib", "getmodule", "getblock")}
        vars(inspect).update({"linecache": FAKE, "os": FAKE, "importlib": FAKE, "getmodule": FAKE.getmodule, "getblock": FAKE.getblock, "vars": Vars})
        try:
            return run1(f, enc)
        finally:
            del inspect.vars
            vars(inspect).update(saved)
    if "sig:" in c["fn"]:
        C[0], SKIP[0] = c, c["skip"]
        saved = {n: getattr(inspect, n) for n in HELPERS}
        vars(inspect).update(HELPERS)
        try:
            return run1(f, enc)
        finally:
            vars(inspect).update(saved)
    C[0] = c
    return run1(f, enc)


def run1(f, enc):
    LOG.clear()
    old = inspect.sys, inspect.getframeinfo, inspect.cleandoc, inspect.getattr_static
    inspect.sys, inspect.getframeinfo, inspect.cleandoc, inspect.getattr_static = Sys, info, lambda t: str(num(t)), static
    try:
        v = f()
    except Own as e:
        r = {"user": e.args[0]}
    except RecursionError:
        return {"ok": {"r": "loop", "log": []}}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": "" if type(e) in (AttributeError, KeyError) or not e.args else e.args[0]}
    else:
        r = enc(v)
    finally:
        inspect.sys, inspect.getframeinfo, inspect.cleandoc, inspect.getattr_static = old
    return {"ok": {"r": r, "log": list(LOG)}}


W = ["__func__", "func", "__partialmethod__", "__wrapped__"]
USE = {"package": ["__path__"], "awaitable": ["gi_code", "co_flags"], "functionlike": ["__name__", "__code__", "__defaults__", "__kwdefaults__"], "markcoro": ["__func__"], "genlocals": ["gi_frame", "f_locals"],
       "agenlocals": ["ag_frame", "f_locals"], "corolocals": ["cr_frame", "f_locals"], "unwrap": ["__wrapped__"], "unwrapstop": ["__wrapped__", "ret"], "descrget": ["ret"], "outer": ["f_back"], "stack": ["f_back"],
       "inner": ["tb_next", "tb_frame"], "trace": ["tb_next", "tb_frame", "__traceback__"], "abstract": ["__flags__", "__dict__", "__bases__", "__abstractmethods__", "__isabstractmethod__", "s2000", "s2001"],
       "mark": ["__func__", "func", "_is_coroutine_marker"]}
CODE = ["__func__", "func", "__partialmethod__", "__code__", "co_flags", "__name__", "__defaults__", "__kwdefaults__"]
LIKE = {"awaitable": ["generator", "generator", "coroutine", "awaitable"], "genlocals": ["generator"], "agenlocals": ["asyncGen"], "package": ["module"], "routine": ["builtin", "function", "method", "methodWrapper", "singledispatchGet", "plain"],
        "sigbuiltin": ["builtin", "wrapperDescr", "methodWrapper", "classmethodDescr", "plain"], "mark": ["method", "partial", "plain", "function"], "abstract": ["type", "type", "plain"],
        "functionlike": ["plain", "code", "str", "tuple", "dict"]}


def gensrc(rng, fn):
    what = fn[4:]
    n = rng.randint(3, 8)
    ids = [10 + i for i in range(n)]
    first = rng.choice(["module", "type", "type", "method", "function", "traceback", "frame", "code", "plain"])
    use = {"method": "__func__", "function": "__code__", "traceback": "tb_frame", "frame": "f_code"}
    follow = {"method": ["function", "function", "plain"], "function": ["code", "code", "code", "plain"], "traceback": ["frame", "frame", "plain"], "frame": ["code"]}
    objs, cls = [], first
    text = [rng.choice(["#", "# a", " # b", "  # b", "\t# c", "x", " y", "", "  ", "#!z", "  #", " \t#\xa0", "#\t#d", "        # e"]) + "\n" for _ in range(rng.randint(0, 7))]

    def val(a, me):
        x = rng.random()
        if x < .01:
            return rng.choice([9000, 9001])
        if a in ("__file__", "co_filename"):
            return rng.choice([3010, 3011, 3012, 3012, 3013, 3014, 3015, 3015, 3015, 3016, 3017])
        if a == "__module__":
            return rng.choice([2005, 2005, 2005, 3020])
        if a == "co_name":
            return rng.choice([2000, 3021])
        if a == "co_firstlineno":
            return rng.choice(ids)
        if a == "first":
            return rng.choice(ids + ids + ids + [9000, 9001, 9002])
        if a in use.values():
            return me + 1 if me + 1 in ids else rng.choice(ids)
        return rng.choice(ids) if x < .6 else 0
    for i in ids:
        l = ["__file__", "co_filename", "__module__", "co_name", "co_firstlineno", "first", *use.values(), "__dict__", "__loader__", "__spec__", "loader"] + ["__wrapped__"] * (rng.random() < .1) + ["__code__"] * (rng.random() < .3)
        objs.append({"id": i, "cls": cls, "attrs": [[a, val(a, i)] for a in dict.fromkeys(l) if rng.random() < (.5 if a in ("__loader__", "__spec__") else .93)], "tattrs": [], "items": [], "keys": [], "names": [], "flags": [],
                     "truth": rng.random() < .8, "callable": False, "abc": False})
        cls = rng.choice(follow.get(cls, ["plain", "plain", "module", "type", "none", "own", "code"]))
    names = ["a.py", "b.so", "<x>", "c.fwork", "", "d.py", "<y>.fwork", "<z"]
    asks = [[a, 0] for a in ("cache", "exists", "abs", "check", "getlines", "block")] + [[a, i] for i in ids for a in ("repr", "bool", "sub", "first", "codelines", "module")]
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": rng.sample(asks, 3) if rng.random() < .2 else [], "mods": [[2005, rng.choice(ids)], [3020, rng.choice(ids)]] if rng.random() < .9 else [],
            "cache": [x for x in names if rng.random() < .3], "exist": [x for x in names if rng.random() < .4], "module": rng.choice(ids + [0]), "lines": text if rng.random() < .85 else [], "lines2": text[:3]}


def gensig(rng, fn):
    n = rng.randint(4, 14)
    ids = [10 + i for i in range(n)]
    good = rng.random() < .8

    def val(a, me):
        x = rng.random()
        if x < .005:
            return rng.choice([9000, 9001])
        later = [i for i in ids if i > me] or [0]
        if a in ("__signature__", "__partialmethod__", "__new__", "__init__", "__call__", "__text_signature__") and x < .3:
            return 0
        if a == "__init__" and x < .6:
            return 6
        if a == "__new__" and x < .6:
            return 7
        return rng.choice(later) if x < .98 else rng.choice(ids)
    use = ["__func__", "func", "__signature__", "__partialmethod__", "__mro__", "__dict__", "__text_signature__", "__init__", "__new__", "ret"]
    objs = []
    for i in ids:
        cls = rng.choice(["method", "type", "type", "type", "partial", "partialmethod", "function", "builtin", "wrapperDescr", "plain", "plain", "signature", "signature"])
        attrs = [[a, val(a, i)] for a in use if rng.random() < (.3 if a in ("__signature__", "__partialmethod__") else .4 if a == "__text_signature__" else .93)]
        attrs += [[a, rng.choice(ids)] for a in ("bd", "pt", "ff", "po")] + [[a, val(a, i)] for a in ("uwB", "uwM", "uw0") if rng.random() < .25]
        t = [[a, val(a, i)] for a in ("__call__",) if rng.random() < .7] + [["__get__", rng.choice(ids)]] * (rng.random() < .4) + [["__set__", 10]] * (rng.random() < .1)
        objs.append({"id": i, "cls": cls, "attrs": attrs, "tattrs": t, "items": [rng.choice(ids + [1] * (rng.random() < .15)) for _ in range(rng.randint(0, 4))], "keys": [k for k in (1, 2) if rng.random() < .4], "names": [],
                     "flags": [f for f in ("asyncGenerator", "generator") if rng.random() < .4], "truth": rng.random() < .7, "callable": not good or rng.random() < .97, "abc": False})
    asks = [[a, i] for i in ids for a in ("bound", "params", "kind", "args", "posonly", "with", "unwrapM", "unwrapB", "iter", "in", "static", "bool", "call", "repr")]
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": rng.sample(asks, 5) if rng.random() < .15 else [], "keys": [[o["id"], o["keys"]] for o in objs], "follow": rng.random() < .7, "skip": rng.random() < .7}


def genfmt(rng, fn):
    objs = []
    for i in (10, 11):
        attrs = [[a, v] for a, v in (("__module__", rng.choice([2010, 2011, 2012, 2013])), ("__qualname__", rng.choice([2014, 3001])), ("__forward_arg__", 2015), ("rep", rng.randrange(3))) if rng.random() < .9]
        objs.append({"id": i, "cls": rng.choice(["str", "genericAlias", "type", "type", "forwardRef", "plain", "none", "own"]), "attrs": attrs, "tattrs": [], "items": [], "keys": [], "names": [], "flags": [], "truth": True, "callable": True, "abc": False})
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": [[rng.choice(["repr", "str"]), 10]] if rng.random() < .2 else [], "quote": rng.random() < .5}


def gendoc(rng, fn):
    base = fn.split(":")[0]
    n = rng.randint(3, 9)
    ids = [10 + i for i in range(n)]
    good = rng.random() < .7

    def val(a, me):
        x = rng.random()
        if x < .02:
            return 9000
        if x < .03:
            return 9001
        if a in ("__name__", "attrname"):
            return rng.choice([2000, 2000, 2000, 2001])
        if a == "__module__":
            return rng.choice([2005, 2005, 2005, 2006])
        if a == "__qualname__":
            return rng.choice([3001, 3001, 3002, 3003, 3004, 3005, 2001, 2001, 2000])
        if a in ("__doc__", "own"):
            return rng.choice([0, 0, 0, 2003, 2004, 3001, rng.choice(ids)])
        if a == "item":
            return rng.choice([0, 2003, rng.choice(ids)])
        if a.startswith("s") and base not in ("members", "membersstatic") and x < .6:
            return 10 if me != 10 or x < .5 else rng.choice(ids)
        return rng.choice(ids) if x < .93 or a.startswith("s") and base not in ("members", "membersstatic") else 0
    use = ["__func__", "__self__", "fget", "func", "__objclass__", "__slots__", "__mro__", "__name__", "attrname", "__module__", "__qualname__", "__doc__", "own", "item", "__class__", "s2000", "s2001", "s2002", "__bases__", "__dict__", "ret"]
    first = {"findclass": ["function"], "finddoc": ["type", "method", "function", "builtin", "property", "cached", "member", "getset", "plain", "plain"], "members": ["type", "type", "type", "plain"]}
    first["getdoc"], first["membersstatic"], first["owndoc"] = first["finddoc"], first["members"], ["plain"]
    kinds = ["type"] * 5 + ["attr"] * 3 + ["dict"] * 2 + ["str", "none", "own", "function", "method"] + ["dyn"] * (5 if first[base][0] == "type" and len(first[base]) == 4 else 0)
    objs = []
    for i in ids:
        cls = rng.choice(first[base]) if i == 10 else rng.choice(kinds)
        t = [["__get__", rng.choice(ids)]] * (cls == "plain" and rng.random() < .8) + [["__set__", rng.choice(ids)]] * (cls in ("member", "getset", "plain") and rng.random() < .4) + [["__doc__", rng.choice([0, 2003, 2004, rng.choice(ids)])]] * (rng.random() < .8)
        objs.append({"id": i, "cls": cls, "attrs": [[a, val(a, i)] for a in use if rng.random() < (.93 if good else .75)], "tattrs": t,
                     "items": [rng.choice(ids + [2] + ids + [2]) if i % 2 and not base.startswith("members") else rng.choice(ids) for _ in range(rng.randint(0, 4))], "keys": [k for k in range(2000, 2005) if rng.random() < .5],
                     "names": sorted(rng.choice([2000, 2001, 2002, 2003, 2004]) for _ in range(rng.randint(0, 5))), "flags": [], "truth": rng.random() < .7, "callable": True, "abc": False})
    asks = [["in", i] for i in ids] + [["item", i] for i in ids] + [["owndoc", 10], ["dir", 10], ["items", 11], ["iter", 11], ["bool", 11], ["call", 11], ["static", 10]]
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": rng.sample(asks, 2) if rng.random() < .2 else [], "mods": [[2005, rng.choice(ids)]] if rng.random() < .9 else [],
            "keys": [[o["id"], o["keys"]] for o in objs], "names": [[o["id"], o["names"]] for o in objs]}


def gen(rng):
    if rng.random() < .15:
        return gensig(rng, rng.choice(list(SIG) + ["sig:of"] * 5))
    if rng.random() < .05:
        return genfmt(rng, rng.choice(list(FMT)))
    if rng.random() < .15:
        return gensrc(rng, rng.choice(list(SRC) + ["src:comments"] * 4))
    if rng.random() < .3:
        return gendoc(rng, rng.choice(list(DOC)))
    if rng.random() < .4:
        return gentyped(rng, rng.choice(list(TYPED) + ["callargs", "callargs", "frameinfo", "static", "static", "getblock", "getblock", "tree", "tree", "closure", "closure"]))
    fn = rng.choice([f for f in RUN if f not in DOC | SRC | SIG | FMT] + ["abstract", "functionlike", "awaitable", "codeflag:generator", "corofunction", "mark", "routine"] * 2)
    base = fn.split(":")[0]
    code = base in ("codeflag", "genfunction", "asyncgenfunction", "corofunction")
    use = CODE + ["_is_coroutine_marker"] * (base == "corofunction") if code else USE.get(base, [fn.split(":")[1]] if base == "attr" else [])
    like = ["method", "partial", "partialmethod", "function", "function", "code", "plain", "plain", "str", "tuple", "dict"] if code else [fn.split(":")[1]] if base == "isA" else LIKE.get(base, ["plain"])
    n = 1 if base == "trace" and rng.random() < .1 else rng.randint(2, 7)
    ids = [10 + i for i in range(n)]

    def val(name, me):
        x = rng.random()
        if x < .03:
            return 9000
        if x < .05:
            return 9001
        later = [i for i in ids if i > me]
        if name in ("co_flags", "__flags__", "__dict__", "__bases__") or name == "__abstractmethods__" and x < .8:
            return rng.choice(ids)
        if name == "__abstractmethods__":
            return 4
        if base == "markcoro":
            return rng.choice(ids)
        if name in W and name != "__wrapped__" or name in ("f_back", "tb_next"):
            return rng.choice(later + [0, 1]) if later and x < .97 else 0
        if name == "_is_coroutine_marker":
            return rng.choice([5, 5, 5, 0, rng.choice(ids)])
        return rng.choice(ids + later * 3) if x < .85 else rng.choice([0, 0, 1, 2, 4, 5])
    objs = []
    for i in ids:
        ab = base == "abstract" and rng.random() < .75
        objs.append({"id": i, "cls": rng.choice(like * 5 + ["none", "own"] + rng.sample(list(CLS), 5)), "attrs": [[a, val(a, i)] for a in use if rng.random() < (.4 if a in ("__abstractmethods__", "f_back") else .8)],
                     "tattrs": [[a, rng.choice(ids + [9000] * (rng.random() < .1))] for a in ("__get__", "__set__", "__delete__") if rng.random() < .4],
                     "items": [rng.choice([2000, 2001, 2000, 2001] * (base == "abstract") + ids) for _ in range(rng.randint(0, 3))],
                     "keys": [], "names": [], "flags": [f for f in FLAGS.values() if rng.random() < (.2 if f == "isAbstract" else .5)], "truth": rng.random() < .7, "callable": rng.random() < .7, "abc": ab})
    if base == "abstract":
        # What a real base has: the names of its abstract methods.
        for o in objs:
            if rng.random() < .8:
                o["attrs"] = [[a, rng.choice([i for i in ids if i != o["id"]] or [4]) if a == "__abstractmethods__" else v] for a, v in o["attrs"]]
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": [[rng.choice(["and", "bool", "repr", "set", "items", "iter", "call", "info"]), rng.choice(ids)] for _ in range(3)] if rng.random() < .3 else []}


if __name__ == "__main__":
    common.main(gen, run)
