"""The functions of Lib/annotationlib.py: part of corelibs_annotationlib_diff.py.

The real function runs once when the case is made. Each call of an annotate function, of eval, of ForwardRef.evaluate and of types.FunctionType is written down with its arguments and its outcome, which is random; this is the script that the model has to follow step by step.
"""

import annotationlib as al
import ast
import builtins
import functools
import json
import string.templatelib as tl
import sys
import types

import corelibs_annotationlib_diff as base
from corelibs_annotationlib_diff import SD, F, S, World

REAL_FT = types.FunctionType
REAL_BASE = al._BASE_GET_ANNOTATIONS


class Refuse(NotImplementedError):
    pass


class NoAttr(AttributeError):
    pass


class NoKey(KeyError):
    pass


ERRS = [NotImplementedError, Refuse, ValueError, NameError, KeyboardInterrupt, AttributeError, NoAttr, KeyError, NoKey, SystemExit]
BASES = [[c.__name__, [b.__name__ for b in c.__mro__]] for c in [*ERRS, RuntimeError, TypeError, SyntaxError, IndentationError, TypeError, AssertionError, IndexError, RecursionError]]
# __dict__ first: to read __annotate__ of a module changes its __dict__
ATTRS = ["__dict__", "__annotations__", "__annotate__", "__module__", "__globals__", "__wrapped__", "func", "__type_params__"]


class Str(str):
    pass


class Obj:
    """An object with attributes that are values or exceptions."""

    def __init__(self, attrs, true=True, text="obj"):
        object.__getattribute__(self, "__dict__").update(attrs=attrs, true=true, text=text)

    def __getattribute__(self, n):
        if n == "__class__":
            return object.__getattribute__(self, n)
        if n in ("__dict__", "__module__") or n not in ("attrs", "true", "text"):
            attrs = object.__getattribute__(self, "__dict__")["attrs"]
            if n not in attrs:
                raise AttributeError(f"'{type(self).__name__}' object has no attribute '{n}'")
            if isinstance(attrs[n], BaseException):
                raise attrs[n]
            return attrs[n]
        return object.__getattribute__(self, "__dict__")[n]

    def __bool__(self):
        return self.true

    def __repr__(self):
        if isinstance(self.text, BaseException):
            raise self.text
        return self.text

    def __format__(self, spec):
        return repr(self)


class CallObj(Obj):
    def __call__(self, format):
        return self.attrs["hook"](format)


class Meta(type):
    def __getattr__(cls, n):
        v = type.__getattribute__(cls, "ATTRS").get(n)
        if v is None:
            raise AttributeError(f"type object '{cls.__name__}' has no attribute '{n}'")
        if isinstance(v, BaseException):
            raise v
        return v


def sources(n):
    ns = {}
    exec("def outer():\n  x = y = 0\n  def annotate(format, _h=None):\n    return _h(format)\n    " + ["0", "x", "x, y"][n] + "\n  return annotate", ns)
    return ns["outer"]().__code__


CODES = [sources(n) for n in range(3)]
G = [{"__builtins__": {"b1": 1, "a": 2}, "a": 3, "g": None}, {"__builtins__": {}, "x": 5}]


LEAVES = [None, 1, "s", "*Ts", " *a", "int", ..., 1.5, b"x", "", "a*", True]


def err(rng):
    e = rng.choice(ERRS)
    return e(rng.choice(["", "m"]))


class Case:
    def __init__(self, rng):
        self.rng, self.script, self.given = rng, [], []
        self.objs = [object(), int, len, Str("s*"), Str("*y"), [].append, tl, CODES[0], CODES[1], CODES[2], self.hook, Str("")]
        self.cells = [types.CellType(), types.CellType(1), types.CellType(base.OBJS[0]), types.CellType()]
        self.cells[2].cell_contents = self.objs[0]
        self.attrs = {}
        self.globs, self.nglobs = list(G), len(G)
        self.w = World(self.objs, self.objs, self.globs, self.cells)

    def add(self, x):
        self.objs.append(x)
        return x

    def out(self, f):
        try:
            return self.enc(f())
        except BaseException as e:
            return {"err": [type(e).__name__, str(e)]}

    def enc(self, v):
        self.w.state()
        return self.w.val(v)

    def step(self, kind, args, ret, looks=()):
        self.script.append({"k": kind, "a": args, "l": list(looks), "r": ret})

    # what the calls do

    def leaf(self, made):
        rng = self.rng
        k = rng.randrange(10)
        if k < 4 and made:
            return rng.choice(made)
        if k == 4:
            return tl.Template("t", tl.Interpolation(1, rng.choice(["x", " ", "("]), None, ""))
        if k == 5:
            return rng.choice(self.objs[:7])
        return rng.choice(LEAVES)

    def result(self, made):
        rng = self.rng
        k = rng.random()
        if k < .3:
            return err(rng)
        if k < .4:
            return self.leaf(made)
        return {n: self.leaf(made) for n in rng.sample(["p", "q", "r", "return"], rng.randrange(4))}

    def give(self, r):
        if isinstance(r, BaseException):
            raise r
        return r

    def ret(self, r):
        self.given.append(r) if not isinstance(r, BaseException) else None
        return {"err": [type(r).__name__, str(r)]} if isinstance(r, BaseException) else self.enc(r)

    def hook(self, format):
        f = sys._getframe(1)
        while f.f_code.co_name == "__call__":
            f = f.f_back
        d = f.f_globals
        made, looks, target = [], [], None
        if type(d) is SD:
            if not any(d is x for x in self.w.sds):
                self.w.sds.append(d)
            looks = [self.rng.choice(["x", "a", "b1", "zz", "g"]) for _ in range(self.rng.randrange(4))]
            made = [v for v in [d[n] for n in looks] if type(v) is S] + [c.cell_contents for c in self.closure or () if self.w.index(self.cells, c) is None]
            target = ["o", 1000 + next(i for i, x in enumerate(self.w.sds) if x is d)]
        r = self.result(made)
        if self.rng.random() < self.refusing and format not in (1,):
            r = self.rng.choice([NotImplementedError, Refuse])("no")
        self.step("call", [target or self.enc(self.annotate), self.enc(ival(format))], self.ret(r), looks)
        return self.give(r)

    def function_type(self, code, globals, name=None, argdefs=None, closure=None, kwdefaults=None):
        if not any(globals is x for x in self.w.sds):
            self.w.sds.append(globals)
        self.closure = closure
        self.w.state()
        cl = ["n"] if closure is None else ["t", [["i", str(i)] if (i := self.w.index(self.cells, c)) is not None else self.enc(c.cell_contents) for c in closure]]
        self.step("mk", [self.enc(code), ["i", str(next(i for i, x in enumerate(self.w.sds) if x is globals))], cl, self.enc(argdefs), self.enc(kwdefaults)], ["n"])
        return REAL_FT(code, globals, name, argdefs, closure, kwdefaults=kwdefaults)

    def evaluate(self, ref, **kw):
        assert list(kw) == ["format"]
        r = self.leaf([]) if self.rng.random() < .8 else err(self.rng)
        self.step("evaluate", [self.enc(ref), ["i", str(int(kw["format"]))]], self.ret(r))
        return self.give(r)

    def eval(self, text, g, lo):
        r = self.leaf([]) if self.rng.random() < .9 else err(self.rng)
        self.step("eval", [["s", str(text)], self.enc(g), self.enc(lo)], self.ret(r))
        return self.give(r)

    def base_ann(self, x):
        """type.__dict__["__annotations__"].__get__ is C code: one step, also when it calls __annotate__."""
        n, r = len(self.script), None
        try:
            r = REAL_BASE(x)
        except BaseException as e:
            r = e
        del self.script[n:]
        self.step("base", [self.enc(x)], self.ret(r))
        return self.give(r)

    def running(self, f):
        """Run f() with the calls to outside written down."""
        case = self

        class M(type):
            def __instancecheck__(cls, x):
                return isinstance(x, REAL_FT)

            def __call__(cls, *a, **k):
                return case.function_type(*a, **k)
        proxy = types.SimpleNamespace(**{n: getattr(types, n) for n in ("CellType", "BuiltinFunctionType", "ModuleType", "UnionType", "LazyImportType")}, FunctionType=M("FunctionType", (), {}))
        old = F.evaluate
        al.types, al.eval, al.vars, al._BASE_GET_ANNOTATIONS, F.evaluate = proxy, self.eval, self.vars, self.base_ann, lambda ref, **kw: self.evaluate(ref, **kw)
        for k, v in self.mods.items():
            sys.modules[k] = v
        try:
            return {"ok": f()}
        except BaseException as e:
            return {"exc": type(e).__name__, "msg": str(e)}
        finally:
            al.types, al._BASE_GET_ANNOTATIONS, F.evaluate = types, REAL_BASE, old
            del al.eval, al.vars
            for k in self.mods:
                del sys.modules[k]

    mods = {}
    closure = None
    annotate = None
    refusing = 0

    def vars(self, x):
        return {"v1": 1, "T": 2, "zz": x}

    def annotate_fn(self):
        """An annotate function: a real one with cells, or an object that can be called."""
        rng = self.rng
        self.refusing = rng.choice([0, .3, .8, 1])
        k = rng.random()
        if k < .1:
            self.annotate = self.add(CallObj({"hook": self.hook}))
        else:
            n = rng.randrange(3)
            cl = tuple(rng.sample(self.cells, n))
            kw = rng.random() < .3
            code = CODES[n]
            if kw:
                code = next(c for c in self.objs if type(c) is types.CodeType and c.co_freevars == code.co_freevars)
            self.annotate = self.add(REAL_FT(code, rng.choice(G), "annotate", (self.hook,), cl if n else None, kwdefaults=rng.choice([None, {"k": 1}])))
        return self.annotate


World.index = lambda self, l, x: next((i for i, y in enumerate(l) if y is x or (type(x) is types.MethodType and type(y) is types.MethodType and x == y)), None)


def fmt(rng, case):
    return rng.choice([1, 2, 3, 4, *[al.Format.FORWARDREF, al.Format.STRING] * 4, al.Format.VALUE, 0, 5, -1, True, False, None, "3", "STRING", case.objs[0]])


def ival(v):
    return int(v) if isinstance(v, al.Format) else v


def a_type(rng, case):
    ns = {"ATTRS": {n: rng.choice([v, v, err(rng)]) for n, v in (("__wrapped__", case.objs[0]), ("__globals__", G[0])) if rng.random() < .2}, "__module__": rng.choice(["annmod1", "annmod2", "annmod3", "annmod4", "nomod", "", None])}
    b = Meta("B", (), {"ATTRS": {}, "__annotations__": {"inherited": 1}})
    k = rng.randrange(6)
    if k == 0:
        ns["__annotations__"] = rng.choice([{}, {"a": "int", "b": 1}, {"c": "*Ts"}, 5])
    elif k == 1:
        ns["__annotate__"] = case.annotate_fn()
    t = Meta(rng.choice("CD"), rng.choice([(), (b,)]), ns)
    if rng.random() < .3:
        t.__type_params__ = tuple(case.params())
    return t


def params(case):
    return [case.add(types.SimpleNamespace(__name__=n)) for n in case.rng.sample(["T", "U", "v1"], case.rng.randrange(3))]


Case.params = params


def an_obj(rng, case):
    """An object for get_annotations."""
    k = rng.randrange(8)
    case.mods = {"annmod1": types.ModuleType("annmod1"), "annmod2": Obj({"__dict__": {"m": 2}}), "annmod3": Obj({}, False), "annmod4": Obj({})}
    case.mods["annmod1"].__dict__.clear()
    case.mods["annmod1"].__dict__["m"] = 1
    for m in case.mods.values():
        case.add(m)
    if k == 0:
        return case.add(rng.choice([int, a_type(rng, case)]))
    if k <= 2:
        return case.add(a_type(rng, case))
    if k == 3:
        m = types.ModuleType("mm")
        m.__dict__.clear()
        if rng.random() < .8:
            m.__annotations__ = rng.choice([{}, {"a": "int"}, {"b": 2, "c": "x"}, 7])
        return case.add(m)
    attrs = {}
    pool = {"__annotations__": lambda: rng.choice([None, {}, {"a": "int", "b": 1}, {"c": case.objs[3], "d": case.objs[4], "e": " *Ts"}, {"c": ""}, 5, "x", err(rng)]), "__annotate__": lambda: rng.choice([lambda: None, case.annotate_fn, case.annotate_fn, lambda: err(rng)])(),
            "__globals__": lambda: rng.choice([None, {"g0": 1}, err(rng)]), "__type_params__": lambda: rng.choice([(), tuple(case.params()), tuple(case.params()), None])}
    for n, f in pool.items():
        if rng.random() < .6:
            attrs[n] = f()
    chain = [case.add((CallObj if rng.random() < .8 else Obj)(attrs, text=rng.choice(["obj", "O", ValueError("r")])))]
    for _ in range(rng.randrange(4)):
        p = rng.random()
        nxt = Obj({"__globals__": {"g1": 2}} if rng.random() < .6 else {}) if p < .7 else rng.choice(chain)
        last = chain[-1]
        if type(last) is functools.partial:
            break
        if p < .15:
            nxt = functools.partial(CallObj({"__globals__": {"g2": 3}}))
            case.add(nxt.func)
        if not any(nxt is x for x in case.objs):
            case.add(nxt)
        last.attrs["__wrapped__"] = nxt if rng.random() < .9 else err(rng)
        chain.append(nxt)
    return chain[0]


def named_of(case, x):
    def self_():
        s = getattr(x, "__self__", None)
        if s is None:
            return None
        return [isinstance(s, type), case.out(lambda: s.__module__), case.out(lambda: type(s).__module__)]
    return [case.out(lambda: x.__module__), self_(), x.__qualname__]


class Odd:
    """A class whose __module__ is no str."""

    def meth(self):
        pass


Odd.__module__ = 3


class NoMod:
    pass


NoMod.__module__ = None


def missing(x):
    """What the message of an AttributeError calls x."""
    try:
        x.qqq
    except AttributeError as e:
        return str(e).removesuffix(" has no attribute 'qqq'")


def tables(case, extra=()):
    objs, w = case.objs, case.w
    globs = [w.names(g) for g in case.globs[: case.nglobs]]  # first: to read __annotations__ of a module changes its __dict__

    def base_text(f):
        try:
            return f()
        except BaseException as e:
            return {"err": [type(e).__name__, str(e)]}
    values = [None, 1, 5, 7, 0, -1, True, False, "3", "STRING", 1.5, b"x", "x", "s", 2, 3, *LEAVES, *case.given, *extra, *objs]
    seen, reprs, texts, names = [], [], [], []
    for x in [*values, *w.frs]:
        if type(x) is S:
            continue
        v = w.val(x)
        if v in seen:
            continue
        seen.append(v)
        reprs.append([v, base_text(lambda: repr(x))])
        names.append([v, missing(x)])
        if type(x) is not types.CodeType and not (type(x) is str and x == ""):
            texts.append([v, base_text(lambda: format(x, ""))])
    trees, unparse = [], []
    for t in case.trees:
        e = w.tree(t)
        if e not in trees:
            trees.append(e)
            unparse.append([e, base_text(lambda: ast.unparse(t))])
    ids = lambda p: [i for i, x in enumerate(objs) if p(x)]
    has = lambda x: type(x) in (Obj, CallObj, Meta, functools.partial, types.ModuleType, object) or x is int
    attrs = []
    for i, x in enumerate(objs):
        if has(x):
            for n in ATTRS:
                if isinstance(x, type) and n in ("__dict__", "__annotations__"):
                    continue
                try:
                    v = getattr(x, n)
                    r = w.val(v)
                except AttributeError:
                    r = None
                except BaseException as e:
                    r = {"err": [type(e).__name__, str(e)]}
                if '["o", null]' in json.dumps(r):  # an object that the tables do not name; the model says "absent" if it asks for it
                    continue
                attrs.append([[["o", i], n], r])
    typ = [x for x in objs if isinstance(x, type)]
    return {"bases": BASES, "types": ids(lambda x: isinstance(x, type)), "modules": ids(lambda x: type(x) is types.ModuleType), "callables": ids(lambda x: not isinstance(x, type) and type(x) is not Obj and callable(x)), "strs": ids(lambda x: isinstance(x, str)),
            "falses": ids(lambda x: type(x) in (Obj, CallObj) and not x), "partials": ids(lambda x: type(x) is functools.partial), "named": [[i, named_of(case, x)] for i, x in enumerate(objs) if isinstance(x, (type, REAL_FT, types.BuiltinFunctionType))],
            "fns": [[i, [w.val(x.__code__), list(x.__code__.co_freevars), [w.index(case.cells, c) for c in x.__closure__ or ()], next(k for k, g in enumerate(G) if g is x.__globals__), w.val(x.__defaults__), w.val(x.__kwdefaults__)]] for i, x in enumerate(objs) if type(x) is REAL_FT and x.__globals__ in G],
            "typeNames": names, "texts": texts, "reprs": reprs, "unparse": unparse, "parse": [[e, base.parse(w, e)] for e in ("x", " ", "(")], "attrs": attrs,
            "cells": [w.val(c.cell_contents) if c is not case.cells[0] and c is not case.cells[3] else None for c in case.cells],
            "builtins": [[w.val(x), w.names(x.__builtins__)] for x in objs if type(x) is REAL_FT and x.__globals__ in G], "globals": globs, "sysModules": [[["s", k], w.val(m)] for k, m in case.mods.items()],
            "vars": [[w.val(x), w.val(case.vars(x))] for x in typ], "names": [[w.val(x), x.__name__] for x in objs if type(x) is types.SimpleNamespace]}


FNS = ["rewrite", "trepr", "single", "a2s", "cann", "cann", "cann", "cann", "ceval", "ceval", "nspace", "dunder", "getcall", "getcall", "getann", "getann", "getann", "getann", "closure"]
STARS = ["*Ts", " *Ts", "\t\n*", "*", "", "a*", "\u3000*x", "\u200b*x", "x", "\x1c* a", "(*a)"]


def gen_case(rng):
    fn = rng.choice(FNS)
    case = Case(rng)
    w = case.w
    for x in (Odd, NoMod, Odd().meth, NoMod.mro, dict.fromkeys, base.f0, NoMod().__init__):
        case.add(x)
    ref = base.slots(F.__new__(F), arg="r", forward_is_class=False, resolved_str_cache="r")
    w.frs.append(ref)
    t1 = tl.Template("t", tl.Interpolation(1, "x", None, ""))
    case.trees = [al._template_to_ast(tl.Template("t", tl.Interpolation(1, e, None, ""))) for e in ("x", " ", "(")]
    v, f, owner, b, g, lo, extra = None, 1, None, False, None, None, []
    enc = w.val
    if fn == "rewrite":
        v = rng.choice(STARS)
        call = lambda: al._rewrite_star_unpack(v)
    elif fn in ("trepr", "single"):
        v = rng.choice([*case.objs, *case.objs, t1, ..., None, 1.5, "s", ref, 5, b"x"])
        call = lambda: (al.type_repr if fn == "trepr" else al._stringify_single)(v)
        enc = str if fn == "trepr" else w.val
    elif fn == "a2s":
        v = case.leaf([]) if rng.random() < .1 else {n: rng.choice([case.leaf([]), rng.choice(case.objs)]) for n in rng.sample("pqrs", rng.randrange(5))}
        extra = [v]
        call = lambda: al.annotations_to_string(v)
    elif fn in ("cann", "ceval"):
        v, f, b = case.annotate_fn(), fmt(rng, case), rng.random() < .3
        owner = rng.choice([None, None, 0, 1, 12, 6])
        o = None if owner is None else case.objs[owner]
        call = (lambda: al.call_evaluate_function(v, f, owner=o)) if fn == "ceval" else lambda: al.call_annotate_function(v, f, owner=o, _is_evaluate=b)
    elif fn == "nspace":
        class NS:
            def __getitem__(self, k):
                r = case.leaf([]) if rng.random() < .3 else err(rng)
                case.step("item", [["s", k]], case.ret(r))
                return case.give(r)

            def get(self, k, d):
                r = case.leaf([]) if rng.random() < .7 else err(rng)
                case.step("get", [["s", k], w.val(d)], case.ret(r))
                return case.give(r)
        call = lambda: al.get_annotate_from_class_namespace(NS())
    elif fn == "closure":
        v = case.annotate_fn()
        if type(v) is not REAL_FT:
            return None
        owner = rng.choice([None, 0, 1])
        b = rng.random() < .5
        d = SD({}, format=3)
        w.sds.append(d)
        before = w.state()
        call = lambda: al._build_closure(v, None if owner is None else case.objs[owner], owner == 1, d, allow_evaluation=b)

        def enc(r):
            return [r[0] and [["old", i] if (i := w.index(case.cells, c)) is not None else ["new", w.val(c.cell_contents)] for c in r[0]], w.cell(r[1])]
    else:
        v, f = an_obj(rng, case), fmt(rng, case)
        extra = [x for x in (5, 7, "x")]
        opt = lambda r: None if r is None else w.val(r)
        if fn == "dunder":
            call, enc = lambda: al._get_dunder_annotations(v), opt
        elif fn == "getcall":
            call, enc = lambda: al._get_and_call_annotate(v, f), opt
        else:
            b = rng.random() < .6
            if b and rng.random() < .9:
                f = rng.choice([1, al.Format.VALUE])
            g, lo = ({k: 1} if rng.random() < .3 else None for k in ("ug", "T"))
            call = lambda: al.get_annotations(v, globals=g, locals=lo, eval_str=b, format=f)
    if fn != "closure":
        before = w.state()

    def do():
        r = call()
        if fn in ("getann", "a2s") and type(r) is dict:
            assert r is not v and all(r is not x for x in case.held())
        w.state()
        return enc(r)
    r = case.running(do)
    after, script = w.state(), list(case.script)  # the tables below may call hooks again
    case.trees += [x.__ast_node__ for x in w.frs if isinstance(x.__ast_node__, ast.AST)]
    return {"mod": "corelibs", "fn": "annot." + fn, "T": tables(case, extra), "st": before, "script": script, "v": w.val(v), "format": w.val(ival(f)), "owner": owner, "b": b, "g": g and w.val(g), "lo": lo and w.val(lo), "expect": r if fn == "rewrite" else {"ok": [r, after, 0]}}


Case.held = lambda self: [x.attrs.get("__annotations__") for x in self.objs if type(x) in (Obj, CallObj)] + [x.__annotations__ for x in self.objs if type(x) is types.ModuleType and "__annotations__" in x.__dict__]


def run_python(c):
    r = c["expect"]
    if "ok" in r and c["fn"] == "annot.rewrite":
        return {"ok": r["ok"][1]}
    return r
