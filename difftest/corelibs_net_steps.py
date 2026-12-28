"""The functions of a module, each run alone, with every operation of the body on a value as a scripted step.

The source is the real one; only its expressions are replaced: a call, an operator, a comparison, an attribute, a subscript, an iterator and its items, the unpacking of a value, the truth of an object and a new list or dict are written to a log with their operands, and
give or raise something that is chosen when the case is made. So the control flow, the order of evaluation and the local names are Python's own, and all else is an outside, also `+` of two texts. The model gets the same answers as a tape and must have the same outcome and the same log.

* The name of a step is the source text with `_` for each operand: `_.find(_)`, `_ + _`, `domain_match(_, _)`, `STRICT_DATE_RE.search(_)`. A comparison of which only the truth is used gives a bool.
* None, bools, ints, texts and tuples that the body writes are values; their truth is known. A name of the module is itself; one that the module sets again (`volatile`) is a step each time that it is read.
* A method is looked up after the arguments are known. `'...' % (a, b)` and an f-string are one step with all their values. `a, b = v` asks for all items of `v`, whose number can be wrong. A function that the body makes is a value: its source text with what it takes from the body.
* What `__exit__` of a `with` gives is taken to be false. A generator expression is run to its end before the call that takes it. A dict comprehension is a value: its pairs.
"""

import ast


import corelibs_subprocess_steps as Q
import corelibs_threading as T
import steplib as L
from steplib import LEFT, S, X, Mod, obj

rnd = lambda *a: S.rng.choice(a)
val = lambda: rnd(None, obj(), obj(), obj(), obj(), obj(), 0, 1, "", "a")
OPS = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.In: "in", ast.NotIn: "not in"}
BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.FloorDiv: "//", ast.Mod: "%", ast.BitOr: "|", ast.BitAnd: "&", ast.BitXor: "^", ast.LShift: "<<", ast.RShift: ">>", ast.Pow: "**"}
const = lambda v: ast.Constant(v)
call = lambda f, *a: ast.Call(ast.Name(f, ast.Load()), list(a), [])


def xclasses(module, *more):
    """The exception classes of a module, and others by their names"""
    for n, c in {**{k: v for k, v in vars(module).items() if isinstance(v, type) and issubclass(v, BaseException)}, **dict(more)}.items():
        for b in reversed(c.__mro__[:-1]):
            m = n if b is c else b.__name__
            if m not in X and b is not BaseException:
                L.xclass(m, next(a.__name__ if a.__name__ in X else "Exception" for a in b.__mro__[1:]))


def names_in(args, name, kws):
    return name + "(" + ", ".join(["*_" if isinstance(a, ast.Starred) else "_" for a in args] + [f"{k.arg}=_" if k.arg else "**_" for k in kws]) + ")"


class Names:
    """What the names of a function are, and how a step is called: used by the harness and by whoever reads the source for the model"""

    def __init__(self, fn, volatile=()):
        self.fn, self.volatile = fn, set(volatile)
        self.globals = {x for y in ast.walk(fn) if isinstance(y, ast.Global) for x in y.names}
        inner = [x for x in ast.walk(fn) if isinstance(x, (ast.FunctionDef, ast.Lambda)) and x is not fn]
        skip = {id(z) for x in inner for z in ast.walk(x) if z is not x and z not in [d for d in x.args.defaults]}
        self.local = {a.arg for a in ast.walk(fn.args) if isinstance(a, ast.arg)}
        for x in ast.walk(fn):
            if id(x) in skip:
                continue
            if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store):
                self.local.add(x.id)
            if isinstance(x, ast.FunctionDef) and x is not fn:
                self.local.add(x.name)
            if isinstance(x, ast.ExceptHandler) and x.name:
                self.local.add(x.name)
            if isinstance(x, (ast.Import, ast.ImportFrom)):
                self.local |= {(a.asname or a.name).split(".")[0] for a in x.names}
        self.local -= self.globals

    def path(self, n):
        if isinstance(n, ast.Name):
            return None if n.id in self.local else n.id
        if isinstance(n, ast.Attribute):
            p = self.path(n.value)
            return p and f"{p}.{n.attr}"

    def moves(self, p):
        return p.split(".")[0] in self.volatile | self.globals or p in self.volatile

    def free(self, f):
        """What an inner function takes from this one, in the order of the names"""
        own = {a.arg for a in ast.walk(f.args) if isinstance(a, ast.arg)} | {y.id for y in ast.walk(f) if isinstance(y, ast.Name) and isinstance(y.ctx, ast.Store)}
        deft = [d.id for d in f.args.defaults if isinstance(d, ast.Name)] if isinstance(f, ast.FunctionDef) else []
        r = []
        for y in ast.walk(f):
            if isinstance(y, ast.Name) and y.id in self.local and (y.id not in own or y.id in deft) and y.id not in r:
                r.append(y.id)
        return sorted(r)

    def op_name(self, n):
        """The name of the step of a call, and its operands"""
        f = n.func
        vals = [a.value if isinstance(a, ast.Starred) else a for a in n.args] + [k.value for k in n.keywords]
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Call) and ast.unparse(f.value) == "super()":
            return names_in(n.args, f"super().{f.attr}", n.keywords), [ast.Name("self", ast.Load()), *vals]
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Constant):
            return names_in(n.args, f"{f.value.value!r}.{f.attr}", n.keywords), vals
        p = self.path(f)
        if p and not self.moves(p):
            return names_in(n.args, p, n.keywords), vals
        if isinstance(f, ast.Attribute):
            return names_in(n.args, "_." + f.attr, n.keywords), [f.value, *vals]
        return names_in(n.args, "_", n.keywords), [f, *vals]

    def text(self, n):
        """`'...' % x` and an f-string: the name of the step and its operands"""
        if isinstance(n, ast.JoinedStr):
            vals = [v for v in n.values if isinstance(v, ast.FormattedValue)]
            return "f" + repr("".join(v.value if isinstance(v, ast.Constant) else "{_" + ("!" + chr(v.conversion) if v.conversion > 0 else "") + (":" + v.format_spec.values[0].value if v.format_spec else "") + "}" for v in n.values)), [v.value for v in vals]
        r = n.right.elts if isinstance(n.right, ast.Tuple) else [n.right]
        return f"{n.left.value!r} % " + ("(" + ", ".join("_" for _ in r) + ("," if len(r) == 1 else "") + ")" if isinstance(n.right, ast.Tuple) else "_"), r

    def is_text(self, n):
        return isinstance(n, ast.JoinedStr) or isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Constant) and isinstance(n.left.value, str)


def dict_name(n):
    return "{" + ", ".join("_: _" if k else "**_" for k in n.keys) + "}", [y for x in zip(n.keys, n.values) for y in x if y]


def list_name(n):
    return ", ".join("*_" if isinstance(x, ast.Starred) else "_" for x in n.elts), [x.value if isinstance(x, ast.Starred) else x for x in n.elts]


def asks(names, n):
    """`isinstance(x, C)` and so on, of which only the truth is used: a class that the module names is part of the name of the step"""
    p, k = names.path(n.func), n.args[0]
    if any(isinstance(y, ast.Name) and y.id in names.local for x in n.args[1:] for y in ast.walk(x)):
        return f"{p}(_, _)", n.args
    return f"{p}({', '.join(['_'] + [ast.unparse(x) for x in n.args[1:]])})", [k]


def cut(s, o="_"):
    return f"[{'_' if s.lower else ''}:{'_' if s.upper else ''}{':_' if s.step else ''}]" if isinstance(s, ast.Slice) else "[_]"


def parts(s):
    return [x for x in (s.lower, s.upper, s.step) if x] if isinstance(s, ast.Slice) else [s]


class Steps(ast.NodeTransformer):
    def __init__(self, fn, volatile=()):
        self.n = Names(fn, volatile)
        self.truths = set()

    def asked(self, y):
        self.truths.add(id(y))
        if isinstance(y, ast.BoolOp):
            for z in y.values:
                self.asked(z)
        if isinstance(y, ast.UnaryOp) and isinstance(y.op, ast.Not):
            self.asked(y.operand)

    def step(self, name, vals):
        return call("_s", const(name), *[self.visit(v) for v in vals])

    def many(self, l):
        r = []
        for x in l:
            y = self.visit(x)
            r += y if isinstance(y, list) else [y]
        return r

    def visit_Name(self, n):
        if n.id in self.n.local or not isinstance(n.ctx, ast.Load):
            return n
        return self.glob(n.id)

    def glob(self, p):
        return call("_s", const(p)) if self.n.moves(p) else call("_g", const(p))

    def visit_Constant(self, n):
        return call("_g", const(repr(n.value))) if isinstance(n.value, (float, bytes)) or n.value is Ellipsis else n

    def visit_Attribute(self, n):
        p = self.n.path(n)
        if p and not self.n.moves(p):
            return self.glob(p)
        return call("_s", const("." + n.attr), self.visit(n.value))

    def visit_Subscript(self, n):
        return self.step("_" + cut(n.slice), [n.value, *parts(n.slice)])

    def visit_BinOp(self, n):
        if self.n.is_text(n):
            return self.step(*self.n.text(n))
        return self.step(f"_ {BIN[type(n.op)]} _", [n.left, n.right])

    def visit_JoinedStr(self, n):
        return self.step(*self.n.text(n))

    def visit_UnaryOp(self, n):
        if isinstance(n.op, ast.Not):
            self.asked(n.operand)
            return ast.UnaryOp(n.op, self.visit(n.operand))
        if isinstance(n.operand, ast.Constant):
            return const(-n.operand.value)
        return self.step("-_", [n.operand])

    def visit_IfExp(self, n):
        self.asked(n.test)
        return ast.IfExp(self.visit(n.test), self.visit(n.body), self.visit(n.orelse))

    def visit_Compare(self, n):
        t = id(n) in self.truths
        if len(n.ops) > 1:
            assert t
            if not all(isinstance(x, (ast.Constant, ast.Name)) for x in n.comparators[:-1]):
                (p, q), (m, e) = n.ops, n.comparators
                v = ast.Name("_mid", ast.Load())
                return ast.BoolOp(ast.And(), [call("_t", const(f"_ {OPS[type(p)]} _"), self.visit(n.left), ast.NamedExpr(ast.Name("_mid", ast.Store()), self.visit(m))), call("_t", const(f"_ {OPS[type(q)]} _"), v, self.visit(e))])
            r, l = [], n.left
            for o, x in zip(n.ops, n.comparators):
                r.append(ast.Compare(l, [o], [x]))
                l = x
            b = ast.BoolOp(ast.And(), r)
            self.asked(b)
            return self.visit(b)
        o, a, b = n.ops[0], n.left, n.comparators[0]
        if isinstance(o, (ast.Is, ast.IsNot)):
            return ast.Compare(self.visit(a), [o], [self.visit(b)])
        if isinstance(o, (ast.In, ast.NotIn)):
            c = call("_t", const("_ in _"), self.visit(a), self.visit(b))
            return ast.UnaryOp(ast.Not(), c) if isinstance(o, ast.NotIn) else c
        return call("_t" if t else "_s", const(f"_ {OPS[type(o)]} _"), self.visit(a), self.visit(b))

    def visit_List(self, n):
        return self.step("[" + ", ".join("*_" if isinstance(x, ast.Starred) else "_" for x in n.elts) + "]", [x.value if isinstance(x, ast.Starred) else x for x in n.elts])

    def visit_Dict(self, n):
        return self.step(*dict_name(n))

    def visit_Tuple(self, n):
        if any(isinstance(x, ast.Starred) for x in n.elts):
            t, v = list_name(n)
            return self.step(f"({t})", v)
        return self.generic_visit(n)

    def visit_Lambda(self, n):
        return call("_clo", const(ast.unparse(n)), *map(self.visit, n.args.defaults), *[ast.Name(x, ast.Load()) for x in self.n.free(n)])

    def visit_FunctionDef(self, n):
        if n is not self.n.fn:
            return ast.Assign([ast.Name(n.name, ast.Store())], call("_clo", const(ast.unparse(n)), *[ast.Name(x, ast.Load()) for x in self.n.free(n)]))
        a = n.args
        names = [ast.arg(x.arg) for x in a.posonlyargs + a.args + ([a.vararg] if a.vararg else []) + a.kwonlyargs + ([a.kwarg] if a.kwarg else [])]
        n.body = self.many(n.body)
        n.args = ast.arguments([], names, None, [], [], None, [])
        n.decorator_list, n.returns = [], None
        return n

    def visit_Call(self, n):
        p = self.n.path(n.func)
        if p in X and not n.keywords:
            return call("_x", const(p), *[self.visit(a) for a in n.args])
        if p == "bool" and len(n.args) == 1:
            return ast.Call(n.func, [self.visit(n.args[0])], [])
        if p in ("isinstance", "issubclass", "callable") or p == "hasattr" and isinstance(n.args[1], ast.Constant):
            t, v = asks(self.n, n)
            return call("_t", const(t), *map(self.visit, v))
        return self.step(*self.n.op_name(n))

    def visit_Yield(self, n):
        return self.step("yield _", [n.value])

    def visit_YieldFrom(self, n):
        return self.step("yield from _", [n.value])

    def store(self, t, v):
        """`t = v`, where `v` is done already or is evaluated first"""
        if isinstance(t, ast.Attribute):
            return [ast.Expr(call("_put", const(t.attr), v, self.visit(t.value)))]
        if isinstance(t, ast.Subscript):
            return [ast.Expr(call("_seti", v, const(f"_{cut(t.slice)} = _"), self.visit(t.value), *[self.visit(x) for x in parts(t.slice)]))]
        if isinstance(t, ast.Tuple):
            u = call("_unp", const(len(t.elts)), v)
            if all(isinstance(x, ast.Name) and x.id not in self.n.globals for x in t.elts):
                return [ast.Assign([t], u)]
            l = f"_l{len(ast.dump(t))}"
            return [ast.Assign([ast.Name(l, ast.Store())], u)] + [y for i, x in enumerate(t.elts) for y in self.store(x, ast.Subscript(ast.Name(l, ast.Load()), const(i), ast.Load()))]
        if t.id in self.n.globals:
            return [ast.Expr(call("_s", const(f"{t.id} = _"), v))]
        return [ast.Assign([t], v)]

    def visit_Assign(self, n):
        v = self.visit(n.value)
        if len(n.targets) == 1:
            return self.store(n.targets[0], v)
        return [ast.Assign([ast.Name("_many", ast.Store())], v)] + [y for t in n.targets for y in self.store(t, ast.Name("_many", ast.Load()))]

    def visit_NamedExpr(self, n):
        return ast.NamedExpr(n.target, self.visit(n.value))

    def visit_AugAssign(self, n):
        o, t = f"_ {BIN[type(n.op)]}= _", n.target
        if isinstance(t, ast.Name):
            return ast.Assign([t], call("_s", const(o), ast.Name(t.id, ast.Load()), self.visit(n.value)))
        assert isinstance(t, ast.Attribute) and isinstance(t.value, ast.Name)
        return self.store(t, call("_s", const(o), call("_s", const("." + t.attr), t.value), self.visit(n.value)))

    def visit_Delete(self, n):
        r = []
        for t in n.targets:
            if isinstance(t, ast.Attribute):
                r.append(ast.Expr(self.step(f"del _.{t.attr}", [t.value])))
            elif isinstance(t, ast.Subscript):
                r.append(ast.Expr(self.step(f"del _{cut(t.slice)}", [t.value, *parts(t.slice)])))
        return r or ast.Pass()

    def visit_If(self, n):
        self.asked(n.test)
        return ast.If(self.visit(n.test), self.many(n.body), self.many(n.orelse))

    def visit_While(self, n):
        self.asked(n.test)
        return ast.While(self.visit(n.test), self.many(n.body), self.many(n.orelse))

    def visit_For(self, n):
        it = call("_it", self.visit(n.iter))
        if isinstance(n.target, ast.Name):
            return ast.For(n.target, it, self.many(n.body), self.many(n.orelse))
        return ast.For(ast.Name("_item", ast.Store()), it, self.store(n.target, ast.Name("_item", ast.Load())) + self.many(n.body), self.many(n.orelse))

    def visit_ListComp(self, n):
        g, = n.generators
        for x in g.ifs:
            self.asked(x)
        g.iter = call("_it", self.visit(g.iter))
        if isinstance(g.target, ast.Tuple):
            g.iter = call("map", ast.Lambda(ast.arguments([], [ast.arg("v")], None, [], [], None, []), call("_unp", const(len(g.target.elts)), ast.Name("v", ast.Load()))), g.iter)
        g.ifs, n.elt = [self.visit(x) for x in g.ifs], self.visit(n.elt)
        return n

    def visit_GeneratorExp(self, n):
        return self.visit_ListComp(ast.ListComp(n.elt, n.generators))

    def visit_DictComp(self, n):
        return call("_dct", self.visit_ListComp(ast.ListComp(ast.Tuple([n.key, n.value], ast.Load()), n.generators)))

    def visit_With(self, n):
        i, = n.items
        return ast.With([ast.withitem(call("_with", self.visit(i.context_expr)), i.optional_vars)], self.many(n.body))

    def visit_Try(self, n):
        for h in n.handlers:
            if h.type is not None:
                h.type = ast.Tuple([call("_c", const(self.n.path(x))) for x in h.type.elts], ast.Load()) if isinstance(h.type, ast.Tuple) else call("_c", const(self.n.path(h.type)))
            h.body = self.many(h.body)
        return ast.Try(self.many(n.body), n.handlers, self.many(n.orelse), self.many(n.finalbody))

    def visit_Raise(self, n):
        if n.exc is None:
            return n
        e = self.visit(n.exc)
        e = e if isinstance(e, ast.Call) and e.func.id == "_x" else call("_raising", e)
        return ast.Raise(call("_from", e, self.visit(n.cause)) if n.cause else e, None)

    def visit_Assert(self, n):
        self.asked(n.test)
        return ast.If(ast.UnaryOp(ast.Not(), self.visit(n.test)), [ast.Raise(call("_x", const("AssertionError"), *([self.visit(n.msg)] if n.msg else [])), None)], [])

    def visit_Import(self, n):
        return [ast.Assign([ast.Name(x.asname or x.name.split(".")[0], ast.Store())], call("_s", const("import " + x.name))) for x in n.names]

    def visit_ImportFrom(self, n):
        return [ast.Assign([ast.Name(x.asname or x.name, ast.Store())], call("_s", const(f"from {n.module} import {x.name}"))) for x in n.names]

    def visit_Global(self, n):
        return ast.Pass()

    def visit_Expr(self, n):
        return ast.Pass() if isinstance(n.value, ast.Constant) else ast.Expr(self.visit(n.value))


L.xclass("UnboundLocalError", "Exception")


def step(name, *a):
    return L.step(name, a, S.cfg.kinds.get(name) or val)


def items(x):
    i = step("iter(_)", x)
    while True:
        try:
            v = L.step("next", [i], "next")
        except StopIteration:
            return
        yield v


def unpack(n, v):
    v = L.step("items", [v], lambda: tuple(val() for _ in range(rnd(*[n] * 30, n - 1, n + 1))))
    if len(v) != n:
        raise X["ValueError"](f"not enough values to unpack (expected {n}, got {len(v)})" if len(v) < n else f"too many values to unpack (expected {n}, got {len(v)})")
    return v


def raising(e):
    return e if isinstance(e, L.XBase) else X["TypeError"]("exceptions must derive from BaseException")


def put(f, v, o):
    L.step(f".{f}=", [o, v], val)


HELP = dict(_s=step, _t=lambda n, *a: L.step(n, a, "b"), _g=Mod, _x=lambda c, *a: X[c](*a), _c=X.__getitem__, _it=items, _unp=unpack, _put=put, _seti=lambda v, n, *a: step(n, *a, v), _with=Q.With, _clo=T.Clo, _raising=raising, _from=Q.E.frm, _dct=lambda l: T.Clo("dict", *l), bool=bool)


class Module:
    """The functions of a module, also those that a function makes, as `outer.inner`"""

    def __init__(self, module, volatile=(), edit={}, skip=()):
        self.skip = skip
        self.module, self.volatile, self.trees, self.fns, self.main, self.lines = module, volatile, {}, {}, {}, {}
        self.src = open(module.__file__).read()
        self.collect(ast.parse(self.src).body)

    def collect(self, body, prefix=""):
        for x in body:
            if isinstance(x, ast.ClassDef):
                self.collect(x.body, prefix + x.name + ".")
            elif isinstance(x, (ast.If, ast.Try)):
                self.collect(x.body, prefix)
                self.collect(x.orelse, prefix)
            elif isinstance(x, ast.FunctionDef):
                name = prefix + x.name + ("=" if any(ast.unparse(d).endswith(".setter") for d in x.decorator_list) else "$" if any(ast.unparse(d).endswith(".deleter") for d in x.decorator_list) else "")
                if name in self.trees or name in self.skip:  # of two functions in branches of an `if` the first counts
                    continue
                self.lines[name] = min([d.lineno for d in x.decorator_list] + [x.lineno]), x.end_lineno
                self.add(name, ast.get_source_segment(self.src, x))

    def add(self, name, src):
        self.trees[name] = src
        self.fns[name] = self.make(src)

    def make(self, src):
        x, = ast.parse(dedent(src)).body
        a = x.args
        names = a.posonlyargs + a.args + ([a.vararg] if a.vararg else []) + a.kwonlyargs + ([a.kwarg] if a.kwarg else [])
        left = {names.index(p): default(d) for p, d in [*zip((a.posonlyargs + a.args)[::-1], a.defaults[::-1]), *zip(a.kwonlyargs, a.kw_defaults)] if d is not None}
        x = Steps(x, self.volatile).visit(x)
        ns = dict(HELP)
        exec(compile(ast.fix_missing_locations(ast.Module([x], [])), self.module.__file__, "exec"), ns)
        f = ns[x.name]
        f.names, f.left = [a.arg for a in x.args.args], left
        return f

    def cfg(self, **c):
        c = {"raises": ["OSError", "ValueError", "KeyboardInterrupt"], "odds": {}, "kinds": {}, **c}
        return L.Cfg(self.module, set(), given=HELP, iters=True, exits=False, items={"next": val}, **c)

    def case(self, name, args, weight=1, **c):
        self.main[name] = (self.fns[name], args, self.cfg(**c), weight)


def dedent(src):
    """The source of a function, whose first line has lost its indent"""
    l = src.split("\n")
    k = min([len(x) - len(x.lstrip()) for x in l[1:] if x.lstrip().startswith(("def ", "return ", "raise ", "pass", "if ", "self", "for ", "try:", "global "))] or [4])
    k = k - (0 if l[0].startswith("@") else 4)
    return "\n".join([l[0]] + [x[k:] if x[:k].strip() == "" else x for x in l[1:]])


def default(d):
    """The value of a parameter that is left out"""
    return tuple(map(default, d.elts)) if isinstance(d, ast.Tuple) else d.value if isinstance(d, ast.Constant) else -d.operand.value if isinstance(d, ast.UnaryOp) else Mod(ast.unparse(d))


def play(f, args, cfg, rng, p):
    """One run: the arguments, the outcome with the log, and the tape"""
    S.rng, S.cfg, S.p = rng, cfg, p
    a = args()
    S.log, S.tape = [], []
    try:
        r = {"v": L.enc(f(*[f.left[i] if x is LEFT else x for i, x in enumerate(a)]))}
    except L.XBase as e:
        r = {"r": L.enc(e)}
    except UnboundLocalError as e:
        r = {"r": {"l": [9, L.T("UnboundLocalError"), [L.enc(str(e))]]}}
    return a, {"ok": [r, S.log]}, S.tape


def make(key, **named):
    main = {f"{n}:{k}": v for n, m in named.items() for k, v in m.main.items()}
    names = [n for n, v in main.items() for _ in range(v[3])]

    def gen_case(rng, name=None, p=None):
        name = name or rng.choice(names)
        f, args, cfg, _ = main[name]
        a, py, tape = play(f, args, cfg, rng, rng.choice([0, 0, .03, .1, .25]) if p is None else p)
        return dict(mod="corelibs", fn=f"{key}.{name}", args=[x if x is LEFT else L.enc(x) for x in a], py=py, tape=tape)
    gen_case.main = main
    return gen_case
