"""Runs the functions of Lib/email with everything outside of them replaced by steps, for corelibs_email.py. See steplib.py for the objects, the tape and the log.

The functions are compiled from the source of the module, in which each expression that asks something of an object is made a call of a helper here:
`x.name`, `x.name = v`, `x[i]`, `x[i:j]`, `x + y`, `x == y`, `x in y`, `len(x)`, `isinstance(x, T)`, `x.method(...)`, `f(...)`, `a, b = x`, `*x` in a tuple, `yield x`. A helper computes what Python itself knows (two texts, two ints, a real tuple or list) and makes a step of the rest.
The text of the step is the text of the expression with `_` for each operand. The order in which the operands are looked at is that of the source; a method is looked up together with the call. `**kw` of a definition is one argument, the list of its pairs, and the lists named in `lists` are
those that a body makes for itself: they stay real lists. `x in {a, b}` for constants is one step with that text. `{}` is a step that gives a new object; another dict display, and what a `**kw` holds, is a dict of its keys and values in order, which is no list for the model. Statements, loops, `and`, `or`, `not`, `try`, `with` and the truth of an object stay as they are in the source.
"""

import ast
import types

import steplib as L
import textlibs_loghandlers as LH
from steplib import LEFT, S, Mod, Ob, X, ob, obj

for n, b in [("GeneratorExit", "BaseException"), ("StopIteration", "Exception"), ("AssertionError", "Exception"), ("TypeError", "Exception"), ("binascii.Error", "ValueError"), ("errors.MessageError", "Exception"), ("HeaderWriteError", "errors.MessageError"), ("errors.MessageParseError", "errors.MessageError"), ("errors.HeaderParseError", "errors.MessageParseError"), ("UnicodeError", "ValueError"), ("UnicodeEncodeError", "UnicodeError"), ("UnicodeDecodeError", "UnicodeError"), ("errors.CharsetError", "errors.MessageError"), ("email.errors.HeaderDefect", "Exception")]:
    if n not in X:
        L.xclass(n, b)
X["errors.MultipartConversionError"] = type("errors.MultipartConversionError", (X["errors.MessageError"], X["TypeError"]), {})
call = lambda f, *a: ast.Call(ast.Name(f, ast.Load()), list(a), [])
const = ast.Constant
OPS = {ast.Lt: "<", ast.Gt: ">", ast.LtE: "<=", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
BIN = {ast.Add: "+", ast.Sub: "-", ast.Mod: "%", ast.Mult: "*", ast.BitAnd: "&", ast.FloorDiv: "//"}
NATIVE = {"str", "enumerate", "next", "zip", "any", "all", "range", "ord", "sum", "divmod", "reversed"}
NUMBERS = {"part_count", "_initial_size"}      # a method and an attribute of header.py whose values are ints


class Steps(ast.NodeTransformer):
    """`lists`: the names of the lists that the body keeps for itself, in all functions of the module or by the function's name"""

    def __init__(self, consts=(), lists=(), plain=()):
        """`plain`: the builtins, like `reversed`, that are steps of the model"""
        self.plain = plain
        self.consts, self.lists, self.inner = consts, lists, set()

    def visit_FunctionDef(self, n):
        a = n.args
        if getattr(self, "local", None):        # a function that the body makes: it is called as it is
            inner, self.inner = self.inner, set()
            n.body = [y for x in n.body for y in (lambda r: r if isinstance(r, list) else [r])(self.visit(x))]
            self.inner = inner
            return n
        self.inner = {x.name for x in ast.walk(n) if isinstance(x, ast.FunctionDef)} - {n.name}
        self.local = {x.id for x in ast.walk(n) if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)} | {x.arg for x in ast.walk(n) if isinstance(x, ast.arg)} | {x.name for x in ast.walk(n) if isinstance(x, ast.ExceptHandler) and x.name} | self.inner
        self.kw, self.name = a.kwarg and a.kwarg.arg, n.name
        self.mine = set(self.lists.get(n.name, ())) if isinstance(self.lists, dict) else set(self.lists)
        self.truths = set()
        for x in ast.walk(n):
            t = [x.test] if isinstance(x, (ast.If, ast.While, ast.IfExp, ast.Assert)) else x.ifs if isinstance(x, ast.comprehension) else [x.operand] if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.Not) else []
            if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id in ("any", "all"):
                t = [x.args[0].elt]
            for y in t:
                self.asked(y)
        for x in ast.walk(n):       # `r = a or b == c`, where only the truth of r is used
            if isinstance(x, ast.Assign) and isinstance(x.value, ast.BoolOp):
                self.asked(x.value)
        more = [ast.arg(x.arg) for x in (a.vararg, a.kwarg) if x]
        a.args, a.vararg, a.kwarg = a.args + more, None, None
        if a.kwonlyargs and more and a.defaults:        # `*, k=v, **kw` after arguments with a default value: `kw` is last; without one, it is before `k`
            assert a.args[-1] is more[-1]
            a.args = a.args[:-len(more)] + a.kwonlyargs + more
            a.defaults, a.kwonlyargs, a.kw_defaults = a.defaults + [d or const(None) for d in a.kw_defaults] + [const(None)] * len(more), [], []
        if a.kwonlyargs:
            assert not more or not a.defaults
            a.args, a.defaults, a.kwonlyargs, a.kw_defaults = a.args + a.kwonlyargs, a.defaults + [d or const(None) for d in a.kw_defaults], [], []
        n.body = [y for x in n.body for y in (lambda r: r if isinstance(r, list) else [r])(self.visit(x))]
        n.returns = None
        for x in a.args:
            x.annotation = None
        n.decorator_list = []
        return n

    def asked(self, y):
        self.truths.add(id(y))
        for z in y.values if isinstance(y, ast.BoolOp) else []:
            self.asked(z)

    def path(self, n):
        """`a.b.c` for a name of the module or a builtin"""
        if isinstance(n, ast.Name):
            return None if n.id in self.local or n.id in self.consts else n.id
        if isinstance(n, ast.Attribute):
            p = self.path(n.value)
            return p and f"{p}.{n.attr}"

    def visit_Name(self, n):
        if isinstance(n.ctx, ast.Load) and n.id not in self.local:
            return call("_exc", const(n.id)) if n.id in X else call("_glob", const(n.id))
        return n

    def visit_Attribute(self, n):
        assert isinstance(n.ctx, ast.Load)
        p = self.path(n)
        return call("_exc" if p in X else "_glob", const(p)) if p else call("_num", const("." + n.attr), self.visit(n.value)) if n.attr in NUMBERS else call("_attr", const(n.attr), self.visit(n.value))

    def visit_Subscript(self, n):
        s = n.slice
        if isinstance(s, ast.Slice):
            assert s.step is None or ast.unparse(s) == "::-1"
            t = "_[::-1]" if s.step else f"_[{'_' if s.lower else ''}:{'_' if s.upper else ''}]"
            return call("_step", const(t), self.visit(n.value), *[self.visit(x) for x in (s.lower, s.upper) if x])
        return call("_sub", self.visit(n.value), self.visit(s))

    def store(self, t, v):
        """`t = v`"""
        if isinstance(t, ast.Attribute):
            return [ast.Expr(call("_put", v, self.visit(t.value), const(t.attr)))]
        if isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name) and t.value.id in self.mine:
            t.slice = self.visit(t.slice)
            return [ast.Assign([t], v)]
        if isinstance(t, ast.Subscript):
            if isinstance(t.slice, ast.Slice):
                s = t.slice
                return [ast.Expr(call("_seti", v, const(f"_[{'_' if s.lower else ''}:{'_' if s.upper else ''}] = _"), self.visit(t.value), *[self.visit(x) for x in (s.lower, s.upper) if x]))]
            return [ast.Expr(call("_seti", v, const("_[_] = _"), self.visit(t.value), self.visit(t.slice)))]
        if isinstance(t, ast.Tuple):
            if all(isinstance(x, ast.Name) for x in t.elts):
                return [ast.Assign([t], call("_unpack", const(len(t.elts)), v))]
            self.count = getattr(self, "count", 0) + 1
            names = [f"_u{self.count}_{i}" for i in range(len(t.elts))]
            return [ast.Assign([ast.Tuple([ast.Name(x, ast.Store()) for x in names], ast.Store())], call("_unpack", const(len(names)), v))] + [y for x, m in zip(t.elts, names) for y in self.store(x, ast.Name(m, ast.Load()))]
        return [ast.Assign([t], v)]

    def visit_Assign(self, n):
        v = self.visit(n.value)
        if len(n.targets) > 1:
            if isinstance(n.value, ast.Constant):
                return [y for t in n.targets for y in self.store(t, v)]
            return [ast.Assign([ast.Name("_many", ast.Store())], v)] + [y for t in n.targets for y in self.store(t, ast.Name("_many", ast.Load()))]
        return self.store(n.targets[0], v)

    def visit_AugAssign(self, n):
        o = BIN[type(n.op)]
        if isinstance(n.target, ast.Subscript):
            return ast.Expr(call("_isub", const(o), self.visit(n.target.value), self.visit(n.target.slice), ast.Lambda(ast.arguments([], [], None, [], [], None, []), self.visit(n.value))))
        if isinstance(n.target, ast.Name):
            return ast.Assign([n.target], call("_iop", const(o), ast.Name(n.target.id, ast.Load()), self.visit(n.value)))
        assert isinstance(n.target, ast.Attribute) and isinstance(n.target.value, ast.Name)
        a = n.target
        return self.store(a, call("_iop", const(o), call("_attr", const(a.attr), a.value), self.visit(n.value)))

    def visit_For(self, n):
        n.iter = self.visit(n.iter)
        body = [y for x in n.body for y in (lambda r: r if isinstance(r, list) else [r])(self.visit(x))]
        if isinstance(n.target, ast.Tuple):
            body = self.store(n.target, ast.Name("_item", ast.Load())) + body
            n.target = ast.Name("_item", ast.Store())
        n.body = body
        n.orelse = [y for x in n.orelse for y in (lambda r: r if isinstance(r, list) else [r])(self.visit(x))]
        return n

    def visit_comprehension(self, n):
        n.iter = self.visit(n.iter)
        if isinstance(n.target, ast.Tuple):
            n.iter = call("_pairs", const(len(n.target.elts)), n.iter)
        n.ifs = [self.visit(x) for x in n.ifs]
        return n

    def visit_Delete(self, n):
        t, = n.targets
        if isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name) and t.value.id in self.mine:
            t.slice = self.visit(t.slice)
            return n
        if isinstance(t, ast.Attribute):
            return ast.Expr(call("_quiet", const(f"del _.{t.attr}"), self.visit(t.value)))
        return ast.Expr(call("_quiet", const("del _[_]"), self.visit(t.value), self.visit(t.slice)))

    def visit_BinOp(self, n):
        a, b = self.visit(n.left), self.visit(n.right)
        return call("_bin", const(BIN[type(n.op)]), a, b)

    def visit_Compare(self, n):
        t = const(id(n) in self.truths)
        a = self.visit(n.left)
        if len(n.ops) > 1:
            assert all(isinstance(x, (ast.Constant, ast.Name)) for x in n.comparators[:-1])
            r, l = [], a
            for o, x in zip(n.ops, n.comparators):
                r.append(call("_cmp", const(OPS[type(o)]), l, self.visit(x), const(True)))
                l = self.visit(x)
            return ast.BoolOp(ast.And(), r)
        o, b = n.ops[0], n.comparators[0]
        if isinstance(o, (ast.Is, ast.IsNot)):
            return ast.Compare(a, [o], [self.visit(b)])
        if isinstance(o, (ast.In, ast.NotIn)):
            if isinstance(b, ast.Set):
                return call("_test", const("_ in " + ast.unparse(b)), a)
            c = call("_oneof", a, self.visit(b)) if isinstance(b, (ast.Tuple, ast.List)) else call("_in", a, self.visit(b))
            return ast.UnaryOp(ast.Not(), c) if isinstance(o, ast.NotIn) else c
        return call("_cmp", const(OPS[type(o)]), a, self.visit(b), t)

    def visit_List(self, n):
        return n if not n.elts else self.generic_visit(n)

    def visit_Dict(self, n):
        if self.name == "__new__":      # `kwds`, which `parse` fills: an object of the outside
            return call("_step", const("{_: _}"), *[x for k, v in zip(n.keys, n.values) for x in (self.visit(k), self.visit(v))])
        return call("_step", const("{}")) if not n.keys else call("_dict", *[x for k, v in zip(n.keys, n.values) for x in (self.visit(k), self.visit(v))])

    def visit_DictComp(self, n):
        """the pairs, and the dict of them as a step"""
        return call("_step", const("dict(_)"), self.visit(ast.ListComp(ast.Tuple([n.key, n.value], ast.Load()), n.generators)))

    def visit_Starred(self, n):
        return ast.Starred(call("_items", self.visit(n.value)), n.ctx)

    def visit_Yield(self, n):
        return call("_step", const("yield _"), self.visit(n.value))

    def visit_YieldFrom(self, n):
        return call("_step", const("yield from _"), self.visit(n.value))

    def visit_Assert(self, n):
        return ast.If(ast.UnaryOp(ast.Not(), self.visit(n.test)), [ast.Raise(ast.Call(call("_exc", const("AssertionError")), [self.visit(n.msg)], []) if n.msg else call("_exc", const("AssertionError")), None)], [])

    def visit_Raise(self, n):
        n = self.generic_visit(n)
        return ast.Raise(call("_from", n.exc, n.cause), None) if n.cause else n

    def visit_Call(self, n):
        f, p = n.func, self.path(n.func)
        if ast.unparse(n) == "zip(*[iter(parts)] * 2)":
            return call("_twos", self.visit(n.args[0].value.left.elts[0].args[0]))
        if ast.unparse(n) == "max(map(len, lines), default=0)":
            return call("_longest", self.visit(n.args[0].args[1]))
        if p == "tuple" and n.args and isinstance(n.args[0], ast.GeneratorExp):
            return call("_tup", self.visit(ast.ListComp(n.args[0].elt, n.args[0].generators)))
        if isinstance(f, ast.Attribute) and f.attr in NUMBERS:
            return call("_num", const(f"_.{f.attr}()"), self.visit(f.value))
        if isinstance(f, ast.Name) and f.id == "super" and not n.args:
            return n
        text = lambda name: name + "(" + ", ".join(["*_" if isinstance(a, ast.Starred) else "_" for a in n.args] + [f"{k.arg}=_" if k.arg else "**_" for k in n.keywords]) + ")"
        if isinstance(f, ast.Attribute) and f.attr == "join" and isinstance(n.args[0], ast.GeneratorExp):     # `join` makes a list of it first
            n.args[0] = ast.ListComp(n.args[0].elt, n.args[0].generators)
        vals = [self.visit(a.value if isinstance(a, ast.Starred) else a) for a in n.args] + [self.visit(k.value) for k in n.keywords]
        if p in X:
            assert not n.keywords
            return ast.Call(call("_exc", const(p)), vals, [])
        if p == "isinstance":
            return call("_test", const(f"isinstance(_, {ast.unparse(n.args[1])})"), vals[0]) if self.path(n.args[1]) or isinstance(n.args[1], ast.Tuple) else call("_test", const("isinstance(_, _)"), *vals)
        if p == "hasattr":
            return call("_test", const(f"hasattr(_, {n.args[1].value!r})"), vals[0]) if isinstance(n.args[1], ast.Constant) else call("_test", const("hasattr(_, _)"), *vals)
        if p == "getattr" and isinstance(n.args[1], ast.Constant):
            return call("_attr", n.args[1], vals[0]) if len(vals) == 2 else call("_step", const(f"getattr(_, {n.args[1].value!r}, _)"), vals[0], vals[2])
        if p == "len":
            return call("_len", *vals)
        if p == "str" and len(vals) == 2:
            return call("_step", const("str(_, _)"), *vals)
        if isinstance(f, ast.Name) and f.id in self.inner:
            return ast.Call(f, vals, [])
        if p == "next" and len(vals) == 1:
            return call("_step", const("next(_)"), *vals)
        if p in NATIVE and p not in self.plain:
            return ast.Call(f, vals, [])
        if p:
            return call("_step", const(text(p)), *vals)
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id in self.mine | {self.kw}:
            assert not n.keywords
            return ast.Call(f, vals, [])
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Call) and isinstance(f.value.func, ast.Name) and f.value.func.id == "super":
            return call("_step", const(text(ast.unparse(f).replace(", self)", ", _)"))), ast.Name("self", ast.Load()), *vals)
        if isinstance(f, ast.Attribute):
            return call("_step", const(text(f"_.{f.attr}")), self.visit(f.value), *vals)
        return call("_step", const(text("_")), self.visit(f), *vals)


class Pairs(list):
    """What a `**kw` or a dict display holds"""
    items = lambda s: list(s)
    get = lambda s, k, d=None: next((v for m, v in s if m == k), d)

    def pop(s, k):
        for i, (m, v) in enumerate(s):
            if m == k:
                del s[i]
                return v
        raise X["KeyError"](k)


ENC = L.enc
L.enc = lambda x: {"l": [8, L.T("dict"), [L.enc(p) for p in x]]} if isinstance(x, Pairs) else ENC(x)       # a dict is no list
plain = lambda x: type(x) in (int, str)
real = lambda x: isinstance(x, (tuple, list))


def attr(n, x):
    if x is None:
        raise X["AttributeError"](f"'NoneType' object has no attribute '{n}'")
    return L.step("." + n, [x])


def put(v, x, n):
    L.quiet(f".{n}=", [x, v])


def cmp(op, a, b, truth):
    if plain(a) and plain(b):
        return {"<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b, "==": a == b, "!=": a != b}[op] if type(a) is type(b) or op in ("==", "!=") else 1 / 0
    return L.step(f"_ {op} _", [a, b], "b" if truth else S.cfg.kinds.get(f"_ {op} _"))


NUMS = {"-": lambda a, b: a - b, "%": lambda a, b: a % b, "&": lambda a, b: a & b, "*": lambda a, b: a * b, "//": lambda a, b: a // b}


def binary(op, a, b):
    if op == "*" and type(a) is str and type(b) is int:
        return a * b
    if plain(a) and plain(b) and type(a) is type(b) and (op == "+" or type(a) is int):
        return a + b if op == "+" else NUMS[op](a, b)
    return L.step(f"_ {op} _", [a, b])


def iop(op, a, b):
    if plain(a) and plain(b) and type(a) is type(b):
        return a + b if op == "+" else a - b
    return L.step(f"_ {op}= _", [a, b])


def isin(a, b):
    if isinstance(b, Pairs):
        return a in [k for k, _ in b]
    if type(b) is list:
        return any(y is a or cmp("==", y, a, True) for y in b)
    return a in b if type(a) is str and type(b) is str else L.step("_ in _", [a, b], "b")


def unpack(n, v):
    v = v if real(v) else L.step("items", [v])
    if len(v) != n:
        raise X["ValueError"](f"not enough values to unpack (expected {n}, got {len(v)})" if len(v) < n else f"too many values to unpack (expected {n}, got {len(v)})")
    return v


def twos(x):
    """`zip(*[iter(x)]*2)`"""
    it = iter(x)
    while True:
        try:
            a = next(it)
            b = next(it)
        except StopIteration:
            return
        yield a, b


def isub(op, l, i, v):
    """`l[i] op= v()`"""
    a = L.step("_[_]", [l, i])
    L.quiet("_[_] = _", [l, i, iop(op, a, v())])


def frm(v, e):
    BaseException.__setattr__(v, "n", None)
    L.quiet(".__cause__=", [v, e])
    return v


def longest(l):
    """`max(map(len, l), default=0)`"""
    return max([L.step("len(_)", [x], "n") for x in l], default=0)


HELP = {"_longest": longest, "_tup": tuple, "_twos": twos, "_isub": isub, "_num": lambda t, a: L.step(t, [a], "n"), "_dict": lambda *a: Pairs(zip(a[::2], a[1::2])), "_exc": X.__getitem__, "_attr": attr, "_put": put, "_seti": lambda v, t, *a: L.quiet(t, [*a, v]), "_sub": lambda x, i: x[i] if real(x) and type(i) is int and -len(x) <= i < len(x) else L.step("_[_]", [x, i]), "_step": lambda t, *a: L.step(t, a), "_quiet": lambda t, *a: L.quiet(t, a),
        "_test": lambda t, *a: L.step(t, a, "b"), "_cmp": cmp, "_bin": binary, "_iop": iop, "_in": isin, "_oneof": lambda x, l: any(x is y is None or cmp("==", x, y, True) for y in l), "_unpack": unpack, "_pairs": lambda n, i: map(lambda x: unpack(n, x), i),
        "_items": lambda x: x if real(x) else L.step("items", [x]), "_len": lambda x: len(x) if type(x) in (str, tuple, list) else L.step("len(_)", [x], "n"), "_from": frm, "str": str, "map": map, "BaseException": L.XBase}
rnd = lambda *a: S.rng.choice(a)
pick = lambda *v: lambda: S.rng.choice(v)
none = lambda: rnd(None, obj())
maybe = lambda: rnd(LEFT, None, obj())
flag = lambda: rnd(True, False, ob(1))
ns = lambda k, *more: lambda: [*(obj() for _ in range(k)), *(m() for m in more)]


def exn(name="ValueError"):
    """An exception object of the outside"""
    e = X[name]()
    e.n = S.rng.randrange(3)
    return e


def closed():
    """The end of a generator that has none itself: `close()` at a `yield`, most often after some passes"""
    if S.rng.random() < .35:
        e = exn("GeneratorExit")
        S.tape.append({"r": L.enc(e)})
        raise e
    return obj()


args_ = lambda: tuple(obj() for _ in range(S.rng.randrange(3)))
kwds = lambda *names: lambda: Pairs((k, obj()) for k in S.rng.sample(names, S.rng.randrange(len(names) + 1)))


class Module:
    """The functions of a module, and the cases for them"""

    def __init__(self, module, globs=(), consts={}, lists=(), odds={}, kinds={}, raises=(), ints={}, plain=()):
        self.module, self.main = module, {}
        self.fns = {}
        self.collect(ast.parse(open(module.__file__).read()).body, lambda: Steps(consts, lists, plain))
        glob = lambda p: consts[p] if p in consts else L.step(p) if p in globs else Mod(p)
        self.common = dict(given={**HELP, "_glob": glob}, odds=odds, kinds=kinds, raises=list(raises), ints=ints)

    def collect(self, body, steps, prefix=""):
        """Each function is made alone; a default value that is a name stays that name."""
        for x in body:
            if isinstance(x, ast.ClassDef):
                self.collect(x.body, steps, x.name + ".")
            elif isinstance(x, ast.FunctionDef):
                x = steps().visit(x)
                ns = {d.id: steps().consts[d.id] if d.id in steps().consts else Mod(d.id) for d in x.args.defaults if isinstance(d, ast.Name)}
                for i, d in enumerate(x.args.defaults):
                    if isinstance(d, ast.Attribute):
                        ns[f"_d{i}"] = Mod(ast.unparse(d))
                        x.args.defaults[i] = ast.Name(f"_d{i}", ast.Load())
                exec(compile(ast.fix_missing_locations(ast.Module([x], [])), self.module.__file__, "exec"), ns)
                assert prefix + x.name not in self.fns
                self.fns[prefix + x.name] = ns[x.name]

    def case(self, name, args, weight=1, **c):
        c["odds"] = {**self.common["odds"], **c.get("odds", {})}
        c["kinds"] = {"items": lambda: tuple(obj() for _ in range(rnd(2, 2, 2, 2, 2, 2, 1, 3))), **self.common["kinds"], **c.get("kinds", {})}
        c["ints"] = {**self.common["ints"], **c.get("ints", {})}
        c["never"] = c.get("never", set())
        c["raises"] = list(c.get("raises", [])) + self.common["raises"] + ["OSError", "ValueError", "KeyboardInterrupt"]
        assert name not in self.main
        self.main[name] = (self.fns[name], args, L.Cfg(self.module, set(), given=self.common["given"], iters=True, exits=False, **c), weight)


def make(*mods, key="emailmod", **named):
    """The functions of the modules `named` have the name of the module in front, as `audio:_what`."""
    main = {k: v for m in mods for k, v in m.main.items()} | {f"{n}:{k}": v for n, m in named.items() for k, v in m.main.items()}
    inner = LH.make(main, key)

    def gen_case(rng, name=None, p=None):
        c = inner(rng, name, p)
        c["mod"] = "corelibs"
        c["fn"] = c["fn"].split("/")[0]
        return c
    gen_case.main = main
    return gen_case
