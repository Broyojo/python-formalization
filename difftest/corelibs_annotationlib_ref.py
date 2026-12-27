"""ForwardRef and _ExtraNameFixer: part of corelibs_annotationlib_diff.py. As in corelibs_annotationlib_fun.py, each call to outside is a step of a script that is written down when the real method runs."""

import annotationlib as al
import ast
import keyword
import types
import typing
import warnings

import corelibs_annotationlib_diff as base
import corelibs_annotationlib_fun as fun
from corelibs_annotationlib_diff import SD, F, S
from corelibs_annotationlib_fun import Obj, CallObj, err

TEXTS = ["x", "x", "a", "a", "b1", "zz", "g", "int", "x.y", "a[x]", "x + a", "x +", "*Ts", " *x", "if", "None", "T", "v1", "(x := a)", "f(x, k=a)", "[x for x in a]", "", "\u00e9", "q" * 201, "lambda a: x"]
CODES = base.CODES


class Lazy:
    """In the place of types.LazyImportType."""

    def __init__(self, case):
        self.case = case

    def resolve(self):
        return self.case.outside("resolve", [self.case.enc(self)])


class EqObj:
    """An object whose == is a step."""

    def __init__(self, case):
        self.case = case

    def __eq__(self, other):
        rng = self.case.rng
        return self.case.outside("eq", [self.case.enc(self), self.case.enc(other)], leaf=lambda: rng.choice([True, True, *self.case.bools, *self.case.bools, self.case.leaf([])]), bad=.15)

    __hash__ = object.__hash__


class BoolObj:
    """What an == can give: an object whose bool is a step."""

    def __init__(self, case):
        self.case = case

    def __bool__(self):
        return self.case.outside("bool", [self.case.enc(self)], leaf=lambda: self.case.rng.random() < .6, bad=.35)


class Case(fun.Case):
    locals = None

    def outside(self, kind, args, looks=(), leaf=None, bad=.3):
        r = err(self.rng) if self.rng.random() < bad else self.leaf([]) if leaf is None else leaf()
        self.step(kind, args, self.ret(r), looks)
        return self.give(r)

    def glob(self, g):
        i = self.w.index(self.globs, g)
        if i is None:
            assert g == {} and len(self.globs) == self.nglobs
            self.globs.append(g)
            i = self.nglobs
        return ["i", str(i)]

    def eval(self, code, globals, locals):
        c, g = ["i", str(self.w.index(CODES, code))], self.glob(globals)
        if type(locals) is SD:
            self.w.sds.append(locals)
            looks = [self.rng.choice(["x", "a", "b1", "zz", "g", "T"]) for _ in range(self.rng.randrange(4))]
            made = [v for v in [locals[n] for n in looks] if type(v) is S]
            return self.outside("evalf", [c, g, ["i", str(len(self.w.sds) - 1)]], looks, lambda: self.leaf(made))
        args = [c, g, ["b", locals is self.locals], self.enc(locals)]
        if self.rng.random() < .3:
            locals["w"] = 1
        try:
            return self.outside("evald", args, bad=.6)
        finally:
            self.step("after", [], self.enc(locals))

    def compile(self, text, name, mode):
        assert (name, mode) == ("<string>", "eval")
        if self.rng.random() < .3:
            r = self.rng.choice([SyntaxError("s"), IndentationError("i"), ValueError("v")])
        else:
            r = self.rng.randrange(len(CODES))
        self.step("compile", [["s", text]], self.ret(r))
        return CODES[self.give(r)]

    def hash(self, t):
        text, module, g, is_class, cell, owner, extra = t
        assert type(t) is tuple and len(cell) == 1
        ids = {id(c): i for i, c in enumerate(self.cells)}
        one = lambda c: ["n"] if c == id(None) else ["i", str(ids[c])]
        c = ["t", [["t", [["s", n], one(i)]] for n, i in cell[0]]] if type(cell[0]) is tuple else one(cell[0])
        gs = {id(None): ["n"], **{id(x): ["i", str(i)] for i, x in enumerate(self.globs)}}
        return self.outside("hash", [["s", text], self.enc(module), gs[g], self.enc(is_class), c, self.enc(owner), self.enc(extra)], leaf=lambda: self.rng.randrange(-5, 99))

    def running(self, f):
        case = self

        class Union:
            def __getitem__(self, ab):
                return case.outside("union", [case.enc(x) for x in ab])
        proxy = types.SimpleNamespace(CellType=types.CellType, FunctionType=types.FunctionType, BuiltinFunctionType=types.BuiltinFunctionType, ModuleType=types.ModuleType, UnionType=Union(), LazyImportType=Lazy)
        unparse, warn, deprecated, old = ast.unparse, typing._deprecation_warning_for_no_type_params_passed, warnings._deprecated, typing.evaluate_forward_ref

        def unparse_(t):
            case.trees.append(t)
            return unparse(t)

        def evalfwd(ref, *, globals, locals, type_params, _recursive_guard):
            return case.outside("evalfwd", [case.enc(x) for x in (ref, globals, locals, type_params, _recursive_guard)])
        real = al.builtins
        al.types, al.eval, al.vars, al.hash, al.compile, al.builtins = proxy, self.eval, self.vars, self.hash, self.compile, self.builtins
        ast.unparse, typing.evaluate_forward_ref = unparse_, evalfwd
        typing._deprecation_warning_for_no_type_params_passed = lambda n: case.outside("warn", [case.enc(n)], leaf=lambda: None, bad=.1)
        warnings._deprecated = lambda n, m, *, remove: case.outside("deprecated", [case.enc(n), case.enc(m), case.enc(remove)], leaf=lambda: None, bad=.1)
        fun.sys.modules.update(self.mods)
        try:
            return {"ok": f()}
        except BaseException as e:
            return {"exc": type(e).__name__, "msg": str(e)}
        finally:
            al.types, al.builtins = types, real
            del al.eval, al.vars, al.hash, al.compile
            ast.unparse, typing._deprecation_warning_for_no_type_params_passed, warnings._deprecated, typing.evaluate_forward_ref = unparse, warn, deprecated, old
            for k in self.mods:
                del fun.sys.modules[k]

    def vars(self, x):
        return {"v1": 1, "T": 2, "a": x}


def owners(rng, case):
    """Objects for __owner__ and owner=."""
    g = lambda: rng.choice([None, *case.globs, *case.globs, err(rng)])
    m = lambda: rng.choice(["annmod1", "annmod2", "annmod3", "annmod4", "nomod", "", None])
    tp = lambda: rng.choice([None, (), tuple(case.params()), tuple(case.params()), err(rng)])
    out = []
    for _ in range(3):
        k = rng.randrange(4)
        attrs = {n: f() for n, f in {"__globals__": g, "__dict__": g, "__type_params__": tp}.items() if rng.random() < .7}
        if k == 0:
            t = fun.Meta("C", (), {"ATTRS": {}, "__module__": m()})
            if rng.random() < .6:
                t.__type_params__ = tuple(case.params())
            out.append(t)
        elif k == 1:
            x = types.ModuleType("mm")
            x.__dict__.clear()
            x.__dict__.update({"x": 1})
            case.globs.append(x.__dict__)
            out.append(x)
        else:
            out.append((CallObj if k == 2 else Obj)(attrs))
    return [case.add(x) for x in out]


def a_ref(rng, case):
    """A ForwardRef with any slots."""
    opt = lambda p, f: f() if rng.random() < p else None
    v = lambda: rng.choice([None, 1, "s", *case.objs[:7], *case.lazies, *case.eqs, *case.eqs])
    names = lambda: {n: v() for n in rng.sample(["x", "a", "T", "zz"], rng.randrange(1, 4))}
    cell = lambda: rng.choice([rng.choice(case.cells), {n: rng.choice(case.cells) for n in rng.sample(["x", "a", "T", "zz"], rng.randrange(4))}])
    text = opt(.7, lambda: rng.choice(TEXTS))
    node = None
    if text is None and rng.random() < .8:
        node = ast.parse(rng.choice(["x", "x.y", "a[x]", "f(x, k=a)", "a"]), mode="eval").body
    return base.slots(F.__new__(F), arg=text, ast_node=node, code=opt(.2, lambda: rng.choice(CODES)), resolved_str_cache=opt(.15, lambda: rng.choice(TEXTS)), extra_names=opt(.35, names) if rng.random() < .9 else {}, cell=opt(.4, cell),
                      forward_is_argument=rng.random() < .5, forward_is_class=rng.choice([True, False, False, *case.eqs]), forward_module=rng.choice([None, None, None, "annmod1", "annmod2", "annmod3", "annmod4", "nomod", *case.eqs]),
                      globals=opt(.4, lambda: rng.choice(case.globs)), owner=opt(.4, lambda: rng.choice(case.owners)))


def near(rng, case, x):
    """The same slots, but for one or none."""
    y = F.__new__(F)
    for n in base.SLOTS:
        setattr(y, n, getattr(x, n))
    z = a_ref(rng, case)
    if rng.random() < .7:
        n = rng.choice(["__arg__", "__forward_module__", "__globals__", "__forward_is_class__", "__cell__", "__owner__", "__extra_names__"])
        setattr(y, n, getattr(z, n))
    for n in ("__cell__", "__extra_names__"):
        d = getattr(y, n)
        if type(d) is dict:
            setattr(y, n, dict(rng.sample(list(d.items()), len(d))))
    return y


FNS = ["init", "sub", "arg", "str", "str", "code", *["eval"] * 8, "old", "eq", "eq", "eq", "hash", "or", "ror", "repr", "fix", "vname", "visit"]


def gen_case(rng):
    fn = rng.choice(FNS)
    case = Case(rng)
    w = case.w
    case.trees = [al._template_to_ast(fun.tl.Template("t", fun.tl.Interpolation(1, e, None, ""))) for e in ("x", " ", "(")]
    case.lazies = [case.add(Lazy(case)) for _ in range(2)]
    case.eqs = [case.add(EqObj(case)) for _ in range(2)]
    case.bools = [case.add(BoolObj(case)) for _ in range(2)]
    case.globs.append({"x": case.lazies[0], "a": case.objs[0]})
    case.builtins = types.SimpleNamespace(b1=1, a=2, x=case.lazies[1])
    case.mods = {"annmod1": Obj({"__dict__": case.globs[0]}), "annmod2": Obj({"__dict__": err(rng)}), "annmod3": Obj({"__dict__": case.globs[1]}, False), "annmod4": Obj({})}
    for m in case.mods.values():
        case.add(m)
    case.owners = owners(rng, case)
    case.nglobs = len(case.globs)
    x = a_ref(rng, case)
    w.frs += [x, near(rng, case, x) if rng.random() < .8 else a_ref(rng, case)]
    v, lst, owner, enc, more = None, [], None, w.val, {}
    if fn == "init":
        v = rng.choice([*TEXTS, *TEXTS, case.objs[3], case.objs[4], 1, None, b"x", case.objs[0]])
        o = rng.choice([None, *case.owners])
        owner = w.index(case.objs, o) if o is not None else None
        kw = {n: f() for n, f in {"module": lambda: rng.choice(["annmod1", 5, None]), "is_argument": lambda: rng.choice([True, False, 1]), "is_class": lambda: rng.choice([True, False, "s"]), "owner": lambda: o}.items() if n == "owner" or rng.random() < .7}
        lst = [kw.get("module"), kw.get("is_argument", True), kw.get("is_class", False)]
        first = w.fr(x)

        def call():
            r = x.__init__(v, **kw)
            assert r is None
            new = w.fr(x)
            for n, s in before_slots.items():
                setattr(x, n, s)
            return new
        before_slots = {n: getattr(x, n) for n in base.SLOTS}
        enc = lambda r: r
        assert first == w.fr(x)
    elif fn == "sub":
        lst = [case.leaf([]) for _ in range(rng.randrange(3))]
        call = lambda: F.__init_subclass__(*lst, **{"k": 1})
    elif fn in ("arg", "str", "code", "repr"):
        call = {"arg": lambda: x.__forward_arg__, "str": lambda: x.__resolved_str__, "code": lambda: w.index(CODES, x.__forward_code__), "repr": lambda: repr(x)}[fn]
        enc = lambda r: r
    elif fn == "eval":
        g = rng.choice([None, None, *case.globs])
        case.locals = rng.choice([None, None, {}, {"x": 1}, {"a": case.lazies[0], "T": 3}])
        tps = rng.choice([None, None, [], case.params()])
        o = rng.choice([None, None, *case.owners])
        f = rng.choice([1, al.Format.VALUE, al.Format.VALUE, *[al.Format.FORWARDREF] * 4, al.Format.STRING, True, 2, "x", 0])
        owner, v = None if o is None else w.index(case.objs, o), fun.ival(f)
        more = {"g": None if g is None else w.index(case.globs, g), "lo": w.names(case.locals), "tps": tps and [w.val(p) for p in tps] if tps != [] else []}
        kw = {n: a for n, a in {"globals": g, "locals": case.locals, "type_params": tps, "owner": o, "format": f}.items() if a is not None}
        keep = None if case.locals is None else dict(case.locals)

        def call():
            try:
                return x.evaluate(**kw)
            finally:
                case.changed = keep != case.locals
    elif fn == "old":
        lst = [case.leaf([]) for _ in range(3)]
        tp = rng.choice([None, case.leaf([]), ()])
        more = {"tp": None if tp is None else w.val(tp)}
        call = lambda: x._evaluate(lst[0], lst[1], *([] if tp is None else [tp]), recursive_guard=lst[2])
    elif fn == "eq":
        v = rng.choice([*w.frs, w.frs[1], w.frs[1], w.frs[1], w.frs[1], 1, "x", case.objs[0]])
        call = lambda: F.__eq__(x, v)
        enc = lambda r: None if r is NotImplemented else w.val(r)
    elif fn == "hash":
        call, enc = lambda: F.__hash__(x), lambda r: r
    elif fn in ("or", "ror"):
        v = rng.choice([1, None, *w.frs, *case.objs[:4]])
        call = lambda: F.__or__(x, v) if fn == "or" else F.__ror__(x, v)
    else:
        names = {n: rng.choice([case.leaf([]), *case.objs[:5]]) for n in rng.sample(["x", "a", "f", "k", "zz"], rng.randrange(4))}
        node = ast.parse(rng.choice([t for t in TEXTS if fun_ok(t)]), mode="eval").body
        if fn == "vname":
            node = ast.Name(rng.choice(["x", "a", "zz", "q"]), rng.choice([ast.Load(), ast.Store()]))
            more = {"id": node.id}
        more |= {"names": w.names(names), "node": w.tree(node)}
        if fn == "fix":
            return {"mod": "corelibs", "fn": "annot.fix", "Q": tables(case), "T": fun.tables(case), "st": w.state(), "script": [], "v": ["n"], "l": [], "owner": None, "names": w.names(names),
                    "expect": {"ok": [[k, w.names(d)] for k, d in vars(al._ExtraNameFixer(names)).items() if d is names]}}
        fixer = al._ExtraNameFixer(names)
        call = lambda: fixer.visit_Name(node) if fn == "vname" else fixer.visit(node)
        enc = w.tree
    before = w.state()
    case.given += lst
    r = case.running(lambda: enc(call()))
    after, script = w.state(), list(case.script)
    if fn == "eval" and case.changed:  # the caller's dict changes only by eval itself
        assert any(s["k"] == "evald" and s["a"][2] == ["b", True] for s in script)
    case.trees += [y.__ast_node__ for y in w.frs if isinstance(y.__ast_node__, ast.AST)]
    extra = [v, "annmod1", "annmod2", "annmod3", "annmod4", "nomod", *TEXTS, *{y.__arg__ for y in w.frs} - {None}, *{y.__resolved_str_cache__ for y in w.frs} - {None}, *([] if r.get("ok") is None or fn != "str" else [r["ok"]])]
    return {"mod": "corelibs", "fn": "annot." + fn, "T": fun.tables(case, extra), "Q": tables(case), "st": before, "script": script, "v": w.val(v), "l": [w.val(y) for y in lst], "owner": owner, **more, "expect": {"ok": [r, after, 0]}}


def fun_ok(t):
    try:
        return bool(ast.parse(t, mode="eval"))
    except SyntaxError:
        return False


def tables(case):
    w = case.w
    texts = {*TEXTS, *(y.__arg__ for y in w.frs if y.__arg__ is not None)}
    index = lambda g: None if g is None else w.index(case.globs, g)

    def out(f):
        try:
            return f()
        except BaseException as e:
            return {"err": [type(e).__name__, str(e)]}

    def params(x):
        p = getattr(x, "__type_params__", None)
        return None if p is None else [w.val(y) for y in p]

    def parse(t):
        return w.tree(ast.parse(t, mode="eval").body)
    has = [x for x in case.objs if isinstance(x, (type, types.ModuleType, Obj)) and x is not int]
    return {"dattrs": [[[w.val(x), n], out(lambda: index(getattr(x, n, None)))] for x in has for n in ("__dict__", "__globals__") if not isinstance(x, type)],
            "tparams": [[w.val(x), out(lambda: params(x))] for x in has],
            "pnames": [[w.val(x), x.__name__] for x in case.objs if type(x) is types.SimpleNamespace], "varsOf": [[w.val(x), w.names(case.vars(x))] for x in has if isinstance(x, type)],
            "idents": [t for t in texts if t.isidentifier() and not keyword.iskeyword(t)], "builtin": w.names(vars(case.builtins)), "lazies": [w.index(case.objs, x) for x in case.lazies], "eqs": [w.index(case.objs, x) for x in case.eqs], "bools": [w.index(case.objs, x) for x in case.bools],
            "formats": [[w.val(f), str(NotImplementedError(f))] for f in (2, "x", 0)], "parseEval": [[t, out(lambda: parse(t))] for t in texts]}
