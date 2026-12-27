"""Differential test of the functions of Lib/inspect.py that ask an object, against lean/PyLean/CoreLibs/InspectMod/Obj.lean.

Usage: python3 difftest/corelibs_inspect_obj_diff.py [--cases N] [--seed S]

The objects write down each question. Their answers are odd, or are exceptions.
"""

import abc
import collections.abc
import functools
import inspect
import sys
import types

import common

LOG, FAILS = [], set()


class Own(Exception):
    pass


class Aw:
    def __await__(self):
        pass


CLS = {
    "module": types.ModuleType, "type": type, "method": types.MethodType, "function": types.FunctionType, "asyncGen": types.AsyncGeneratorType, "generator": types.GeneratorType,
    "coroutine": types.CoroutineType, "traceback": types.TracebackType, "frame": types.FrameType, "code": types.CodeType, "builtin": types.BuiltinFunctionType, "methodWrapper": types.MethodWrapperType,
    "member": types.MemberDescriptorType, "getset": types.GetSetDescriptorType, "awaitable": Aw, "singledispatchGet": functools._singledispatchmethod_get, "classmethodDescr": types.ClassMethodDescriptorType,
    "wrapperDescr": types.WrapperDescriptorType, "str": str, "tuple": tuple, "dict": dict, "partial": functools.partial, "partialmethod": functools.partialmethod, "plain": int}
FLAGS = {inspect.CO_GENERATOR: "generator", inspect.CO_COROUTINE: "coroutine", inspect.CO_ASYNC_GENERATOR: "asyncGenerator", inspect.CO_ITERABLE_COROUTINE: "iterableCoroutine", inspect.TPFLAGS_IS_ABSTRACT: "isAbstract"}
BASE = {0: None, 1: type, 2: object, 4: (), 5: inspect._is_coroutine_mark}
OBJS = {}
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
    return f"s{n}" if n >= 2000 else BASE[n] if n < 10 else OBJS[n]


def num(o):
    return int(o[1:]) if type(o) is str else NUM[id(o)]


def make(j):
    n, attrs, tattrs, get = j["id"], dict(j["attrs"]), dict(j["tattrs"]), object.__getattribute__
    base = abc.ABCMeta if j["abc"] else object
    watch = {"__get__", "__set__", "__delete__"}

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
            return CLS[j["cls"]]
        if name == "items":
            LOG.pop()
            return lambda: items("items", lambda x: (None, x))
        return value(attrs, name)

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
        return f"<{n}>"
    ns = {"__getattribute__": getattribute, "__and__": and_, "__bool__": bool_, "__repr__": repr_, "__iter__": lambda self: items("iter", lambda x: x),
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


class Sys:
    exc = None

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


TYPED = {k[2:]: v for k, v in list(globals().items()) if k.startswith("t_")}


def gentyped(rng, fn):
    c = {"mod": "corelibs", "fn": "inspect." + fn, "fails": []}
    names = lambda l, k: rng.sample(l, rng.randint(0, k))
    if fn == "frameinfo":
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
    FAILS.clear()
    for n, o in BASE.items():
        NUM[id(o)] = n
        NUM[id(type(o))] = n + 500
    NUM[id(type)], NUM[id(object)] = 1, 2
    FAILS.update(tuple(x) for x in c["fails"])
    for j in c["objs"]:
        make(j)
    Sys.exc = OBJS[10] if len(c["objs"]) > 1 else None
    f, enc = RUN[c["fn"].split(".", 1)[1]]
    LOG.clear()
    old, inspect.sys, inspect.getframeinfo = (inspect.sys, inspect.getframeinfo), Sys, info
    try:
        v = f()
    except Own as e:
        r = {"user": e.args[0]}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": "" if type(e) is AttributeError else e.args[0]}
    else:
        r = enc(v)
    finally:
        inspect.sys, inspect.getframeinfo = old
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


def gen(rng):
    if rng.random() < .3:
        return gentyped(rng, rng.choice(list(TYPED) + ["callargs", "callargs", "frameinfo"]))
    fn = rng.choice(list(RUN) + ["abstract", "functionlike", "awaitable", "codeflag:generator", "corofunction", "mark", "routine"] * 2)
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
                     "flags": [f for f in FLAGS.values() if rng.random() < (.2 if f == "isAbstract" else .5)], "truth": rng.random() < .7, "callable": rng.random() < .7, "abc": ab})
    if base == "abstract":
        # What a real base has: the names of its abstract methods.
        for o in objs:
            if rng.random() < .8:
                o["attrs"] = [[a, rng.choice([i for i in ids if i != o["id"]] or [4]) if a == "__abstractmethods__" else v] for a, v in o["attrs"]]
    return {"mod": "corelibs", "fn": "inspect." + fn, "objs": objs, "fails": [[rng.choice(["and", "bool", "repr", "set", "items", "iter", "call", "info"]), rng.choice(ids)] for _ in range(3)] if rng.random() < .3 else []}


if __name__ == "__main__":
    common.main(gen, run)
