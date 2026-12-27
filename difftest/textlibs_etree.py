"""Differential test: Lib/xml/etree/ElementTree.py against lean/PyLean/TextLibs/Et.

The functions are those of the source file, with every expression that asks something of an object made a call of a step: an attribute, a call, a comparison, a truth, an operator, an index, an iteration, a new list or dict, the text or the repr of an object. A step is written to a log with its arguments and gives something chosen when
the case is made, or raises. The model gets these outcomes as a tape and must give the same outcome and the same log. What Python itself does stays: the order in which the parts of a statement are computed, branches, loops, `try`, `finally`, `return`, `is`, the values of None, bools, ints, texts and tuples, and the list of indentations of
`indent`. `with m as x:` is `__enter__`, the block, and `__exit__` in each outcome. A generator is run to its end: `yield` is a step.

Usage: python3 difftest/textlibs_etree.py --cases 20000 --seed 1
"""

import ast
import re
import xml.etree.ElementTree as ET

import common
import steplib as L
from steplib import S, X, Mod, Ob, ob, obj, LEFT

for n_, b_ in [("SyntaxError", "Exception"), ("ParseError", "SyntaxError"), ("UnboundLocalError", "Exception")]:
    L.xclass(n_, b_)
CONF = {}
WS = " \t\r\n"
assert ET._XML_WHITESPACE == WS


class Clo:
    """A function that the body makes, by its name and what it takes"""

    def __init__(self, name, vals):
        self.name, self.vals = name, vals


enc0 = L.enc


def enc(x):
    if isinstance(x, Clo):
        return {"l": [8, L.T(x.name), [enc(v) for v in x.vals]]}
    if isinstance(x, tuple):
        return {"l": [6, [], [enc(v) for v in x]]}
    return enc0(x)


L.enc = enc
obs = lambda: S.rng.choice([obj, obj, obj, obj, obj, obj, lambda: None, lambda: None, lambda: "", lambda: "x", lambda: 0, lambda: True])()


def step(name, kind, *args):
    S.log.append([name, [enc(a) for a in args]])
    c, rng = CONF, S.rng
    if rng.random() < S.p:
        e = X[rng.choice(c["raises"])]()
        e.n = rng.randrange(3)
        S.tape.append({"r": enc(e)})
        raise e
    f = c["kinds"].get(name)
    if kind == "b":
        v = f(args) if f else rng.random() < c["odds"].get(name, .5)
        S.tape.append({"b": v})
    elif kind == "n":
        v = rng.choice(c["ints"].get(name, [0, 0, 1, 2, 5]))
        S.tape.append({"n": v})
    elif kind == "t":
        v = rng.choice(["", "a", "b/c"])
        S.tape.append({"t": L.T(v)})
    elif kind == "next":
        v = None if rng.random() < .35 else (f(args) if f else rng.choice([obs, lambda: (obs(), obs())])())
        if v is None:
            S.tape.append({"s": True})
            return StopIteration
        S.tape.append({"s": False, "o": enc(v)})
    elif kind in (2, 3):
        v = tuple(obs() for _ in range(kind))
        S.tape.append({"o": enc(v)})
    else:
        v = f(args) if f else obs()
        S.tape.append({"o": enc(v)})
    return v


def tr(x):
    return step("truth", "b", x) if isinstance(x, Ob) else True if isinstance(x, (Clo, L.XBase, Mod)) else bool(x)


def tx(x):
    return x if type(x) is str else str(x) if x is None or type(x) in (int, bool) else step("text", "t", x)


def it(o):
    i = step("iter(_)", "o", o)
    while (v := step("next", "next", i)) is not StopIteration:
        yield v


def unpack(n, v):
    return v if isinstance(v, tuple) and len(v) == n else step("unpack", n, v)


def exc(name, *a):
    e = X[name]()
    BaseException.args.__set__(e, a)
    return e


def hexed(c, t, i):
    c = tx(c)
    return f"<{c} {step('repr', 't', t)} at {i:#x}>"


def oneof(x, l):
    return any(step("_ == _", "b", x, y) for y in l)


NS = {"_st": step, "_tr": tr, "_tx": tx, "_it": it, "_un": unpack, "_exc": exc, "_clo": lambda n, *a: Clo(n, a), "_mod": Mod, "_hexed": hexed, "_oneof": oneof, "_X": X, "_XB": L.XBase, "_IE": IndexError}
MODS = {"sys", "io", "warnings", "contextlib", "ElementPath", "collections", "re", "weakref"}
CONST = {"_XML_WHITESPACE": WS}
TESTS = {"isinstance", "hasattr", "iselement"}
name = lambda n: ast.Name(n, ast.Load())
const = ast.Constant
call = lambda f, *a: ast.Call(name(f), list(a), [])
OPS = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
BIN = {ast.Add: "+", ast.Mult: "*", ast.Sub: "-", ast.Mod: "%"}


class Fn:
    """Makes the steps of one function"""

    def __init__(self, f, cells=()):
        a = f.args
        self.f, self.cells, self.k = f, set(cells), 0
        self.local = {x.id for x in ast.walk(f) if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)} | {x.arg for g in ast.walk(f) if isinstance(g, ast.arguments) for x in g.posonlyargs + g.args + g.kwonlyargs + [y for y in (g.vararg, g.kwarg) if y]}
        self.local |= {g.name for g in ast.walk(f) if isinstance(g, ast.ExceptHandler) and g.name} | {g.name for g in ast.walk(f) if isinstance(g, (ast.FunctionDef, ast.ClassDef)) and g is not f}
        self.local |= {a.asname or a.name for g in ast.walk(f) if isinstance(g, (ast.Import, ast.ImportFrom)) for a in g.names if "expat" in (a.name, a.asname)}
        self.local -= self.cells
        self.native = {"add_qname", "_indent_children"} & self.local
        params = a.posonlyargs + a.args
        d = [None] * (len(params) - len(a.defaults)) + a.defaults
        params, d = params + a.kwonlyargs, d + a.kw_defaults
        self.sig = "".join("v" if x is None or f.name == "handler" else "o" for x in d) + "v" * (bool(a.vararg) + bool(a.kwarg))
        fix = lambda x: x if x is None or isinstance(x, ast.Constant) else call("_mod", const("''.join" if ast.unparse(x) == "''.join" else ast.unparse(x)))
        rest = [ast.arg(x.arg) for x in (a.vararg, a.kwarg) if x]
        params = [ast.arg(x.arg) for x in params] + rest
        self.names = [x.arg for x in params]
        kw = [const(None) if x is None else fix(x) for x in d] + [const(None)] * len(rest)
        self.new = ast.FunctionDef(f.name, ast.arguments([], params, None, [], [], None, kw), self.body(f.body), [], None)

    def body(self, l):
        r = [y for x in l for y in self.s(x)]
        return r or [ast.Pass()]

    def st(self, text, *a, k="o"):
        return call("_st", const(text), const(k), *a)

    # expressions
    def dotted(self, n):
        """`io.StringIO` for a name of a module of the outside"""
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id in MODS and n.value.id not in self.local:
            return f"{n.value.id}.{n.attr}"

    def e(self, n):
        t = type(n).__name__
        return getattr(self, "e_" + t)(n)

    def e_Constant(self, n):
        return n

    def e_Name(self, n):
        if n.id in self.local or isinstance(n.ctx, ast.Store):
            return n
        if n.id in CONST:
            return const(CONST[n.id])
        if n.id in self.cells or n.id == "__name__":
            return self.st(n.id)
        return call("_mod", const("ProcessingInstruction" if n.id == "PI" else n.id))

    def e_Attribute(self, n):
        d = self.dotted(n)
        return self.st(d) if d else self.st("." + n.attr, self.e(n.value))

    def e_Tuple(self, n):
        return ast.Tuple([self.e(x) for x in n.elts], ast.Load())

    def e_List(self, n):
        return self.st({"[]": "[]", "[False]": "[_]"}.get(ast.unparse(n), "[[_]]"), *([self.e(n.elts[0])] if len(n.elts) == 1 and isinstance(n.elts[0], ast.Constant) else [self.e(n.elts[0].elts[0])] if n.elts else []))

    def e_Dict(self, n):
        if None in n.keys:
            return self.st("{" + ", ".join("**_" for _ in n.keys) + "}", *map(self.e, n.values))
        return self.st(ast.unparse(n))

    def e_Set(self, n):
        assert ast.unparse(n) == "{tag, *attrs}"
        return self.st("{_, *_}", self.e(n.elts[0]), self.e(n.elts[1].value))

    def e_Lambda(self, n):
        return call("_mod", const(ast.unparse(n)))

    def e_IfExp(self, n):
        return ast.IfExp(self.c(n.test), self.e(n.body), self.e(n.orelse))

    def e_BoolOp(self, n):
        assert isinstance(n.op, ast.Or) and len(n.values) == 2
        self.k += 1
        v = f"_t{self.k}"
        return ast.IfExp(call("_tr", ast.NamedExpr(ast.Name(v, ast.Store()), self.e(n.values[0]))), name(v), self.e(n.values[1]))

    def e_NamedExpr(self, n):
        return ast.NamedExpr(n.target, self.e(n.value))

    def e_JoinedStr(self, n):
        return ast.JoinedStr([x if isinstance(x, ast.Constant) else ast.FormattedValue(self.st("repr", self.e(x.value), k="t") if x.conversion == 114 else call("_tx", self.e(x.value)), -1, None) for x in n.values])

    def e_BinOp(self, n):
        if isinstance(n.op, ast.Mod) and isinstance(n.right, ast.Tuple):
            t = n.left.value
            if "%#x" in t:
                assert t == "<%s %r at %#x>"
                a = [self.e(x) for x in n.right.elts]
                a[2].args[1] = const("n")
                return call("_hexed", *a)
            if not re.search(r"%[^sr]", t):
                parts, vals = re.split("(%[sr])", t), list(n.right.elts)
                assert len(vals) == len(parts) // 2
                return self.e_JoinedStr(ast.JoinedStr([ast.FormattedValue(vals.pop(0), 114 if p == "%r" else -1, None) if i % 2 else const(p) for i, p in enumerate(parts) if p]))
        if isinstance(n.op, ast.Add) and isinstance(n.left, ast.Name) and n.left.id in ("level", "i") and isinstance(n.right, ast.Constant):
            return n
        if isinstance(n.left, ast.Constant) and isinstance(n.right, ast.Constant):
            return const(eval(ast.unparse(n)))
        return self.st(f"_ {BIN[type(n.op)]} _", self.e(n.left), self.e(n.right))

    def e_Subscript(self, n):
        if isinstance(n.value, ast.Name) and n.value.id == "indentations":
            return n
        if isinstance(n.slice, ast.Slice) or ast.unparse(n.slice) == "-1":
            return self.st(f"_[{ast.unparse(n.slice)}]", self.e(n.value))
        if isinstance(n.value, ast.Name) and n.value.id == "_serialize":
            return self.st("_serialize[_]", self.e(n.slice))
        return self.st("_[_]", self.e(n.value), self.e(n.slice))

    def e_Compare(self, n, k="o"):
        op, a, b = n.ops[0], n.left, n.comparators[0]
        if isinstance(op, (ast.Is, ast.IsNot)):
            return ast.Compare(self.e(a), [op], [self.e(b)])
        if isinstance(op, (ast.In, ast.NotIn)):
            if isinstance(b, ast.Tuple):
                r = call("_oneof", self.e(a), ast.Tuple(b.elts, ast.Load()))
            elif isinstance(b, ast.Name) and b.id not in self.local:
                r = self.st(f"_ in {b.id}", self.e(a), k="b")
            else:
                r = self.st("_ in _", self.e(a), self.e(b), k="b")
            return ast.UnaryOp(ast.Not(), r) if isinstance(op, ast.NotIn) else r
        if isinstance(a, ast.Call) and ast.unparse(a.func) == "len":
            return ast.Compare(self.e(a), [op], [b])
        return self.st(f"_ {OPS[type(op)]} _", self.e(a), self.e(b), k=k)

    def e_Yield(self, n):
        return self.st("yield", self.e(n.value))

    def e_YieldFrom(self, n):
        return self.st("yield from _", self.e(n.value))

    def e_Call(self, n):
        f = n.func
        d = self.dotted(f)
        if isinstance(f, ast.Attribute) and f.attr == "join" and isinstance(f.value, ast.Constant) and isinstance(n.args[0], ast.ListComp):
            c = n.args[0]
            g = c.generators[0]
            c = ast.ListComp(self.e(c.elt), [ast.comprehension(g.target, ast.GeneratorExp(call("_un", const(2), name("_y")), [ast.comprehension(ast.Name("_y", ast.Store()), call("_it", self.e(g.iter)), [], 0)]), [], 0)])
            return ast.Call(f, [c], [])
        if isinstance(f, ast.Name) and f.id in self.native or ast.unparse(f) == "indentations.append":
            return ast.Call(f, [self.e(a) for a in n.args], [])
        if isinstance(f, ast.Name) and f.id in X:
            return call("_exc", const(f.id), *map(self.e, n.args))
        text, vals = [], []
        for a in n.args:
            text.append("*_" if isinstance(a, ast.Starred) else "_")
            vals.append(self.e(a.value if isinstance(a, ast.Starred) else a))
        for k in n.keywords:
            if isinstance(k.value, ast.Lambda):
                text.append(f"key={ast.unparse(k.value)}")
            else:
                text.append(f"{k.arg}=_" if k.arg else "**_")
                vals.append(self.e(k.value))
        text = "(" + ", ".join(text) + ")"
        if d:
            return self.st(d + text, *vals)
        if isinstance(f, ast.Attribute) and f.attr == "__class__":
            return self.st("_" + text, self.e(f), *vals)
        if isinstance(f, ast.Attribute):
            return self.st("_." + f.attr + text, self.e(f.value), *vals)
        if f.id in self.cells:
            return self.st(f.id + text, *vals)
        if f.id in self.local:
            return self.st("_" + text, f, *vals)
        if f.id in ("isinstance", "hasattr"):
            return self.st(f"{f.id}(_, {ast.unparse(n.args[1])})", vals[0], k="b")
        if f.id == "getattr":
            return self.st(f"getattr(_, {ast.unparse(n.args[1])}, {ast.unparse(n.args[2])})", vals[0])
        return self.st(f.id + text, *vals, k="b" if f.id in TESTS else "n" if f.id in ("len", "id") else "o")

    # a condition
    def c(self, n):
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
            return ast.UnaryOp(ast.Not(), self.c(n.operand))
        if isinstance(n, ast.BoolOp):
            return ast.BoolOp(n.op, [self.c(x) for x in n.values])
        if isinstance(n, ast.Compare):
            return self.e_Compare(n, "b")
        if isinstance(n, ast.Constant) or isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in TESTS | {"len"} and n.func.id not in self.local:
            return self.e(n)
        return call("_tr", self.e(n))

    # statements
    def s(self, n):
        r = getattr(self, "s_" + type(n).__name__)(n)
        return r if isinstance(r, list) else [r]

    def s_Expr(self, n):
        return [] if isinstance(n.value, ast.Constant) else ast.Expr(self.e(n.value))

    def s_Return(self, n):
        return ast.Return(n.value and self.e(n.value))

    def s_Pass(self, n):
        return n

    s_Break = s_Pass

    def s_Nonlocal(self, n):
        return []

    def store(self, t, v):
        if isinstance(t, ast.Name):
            return [ast.Expr(self.st(f"{t.id} = _", v))] if t.id in self.cells else [ast.Assign([t], v)] + ([ast.Expr(self.st("wr = _", name("wr")))] if t.id == "wr" else [])
        if isinstance(t, ast.Attribute):
            return [ast.Expr(self.st(f".{t.attr}=", self.e(t.value), v))]
        if isinstance(t, ast.Tuple):
            return [ast.Assign([t], call("_un", const(len(t.elts)), v))]
        if isinstance(t.slice, ast.Slice):
            return [ast.Expr(self.st("_[:] = _", self.e(t.value), v))]
        return [ast.Expr(self.st("_[_] = _", self.e(t.value), self.e(t.slice), v))]

    def comp(self, t, c):
        """`x = {k: v for ... if ...}` and `x = [v for ...]` as the loops that they stand for"""
        g = c.generators[0]
        d = isinstance(c, ast.DictComp)
        x = [ast.Expr(self.st("_[_] = _", t, self.e(c.key), self.e(c.value)) if d else self.st("_.append(_)", t, self.e(c.elt)))]
        for i in g.ifs:
            x = [ast.If(self.c(i), x, [])]
        loop = self.loop(g.target, name("_l"), x)
        return [ast.Assign([ast.Name("_l", ast.Store())], self.e(g.iter)), ast.Assign([ast.Name("_d", ast.Store())], self.st("{}" if d else "[]")), *loop, ast.Assign([ast.Name(t.id, ast.Store())], name("_d"))]

    def s_Assign(self, n):
        v = n.value
        if isinstance(v, (ast.DictComp, ast.ListComp)):
            r = self.comp(name("_d"), v)
            r[-1] = ast.Assign([n.targets[0]], name("_d"))
            return r
        if isinstance(v, ast.List) and n.targets[0].__class__ is ast.Name and n.targets[0].id == "indentations":
            return ast.Assign(n.targets, ast.List([self.e(v.elts[0])], ast.Load()))
        self.k += 1
        x = f"_v{self.k}"
        r = [ast.Assign([ast.Name(x, ast.Store())], self.e(v))]
        for t in n.targets:
            if isinstance(t, ast.Tuple) and isinstance(v, ast.Tuple):
                for i, y in enumerate(t.elts):
                    r += self.store(y, ast.Subscript(name(x), const(i), ast.Load()))
            else:
                r += self.store(t, name(x))
        return r

    def s_AugAssign(self, n):
        t = n.target
        return [ast.Assign([ast.Name("_v", ast.Store())], self.st(f"_ {BIN[type(n.op)]}= _", self.st("." + t.attr, self.e(t.value)), self.e(n.value))), ast.Expr(self.st(f".{t.attr}=", self.e(t.value), name("_v")))]

    def s_Delete(self, n):
        r = []
        for t in n.targets:
            if isinstance(t, ast.Attribute):
                r.append(ast.Expr(self.st(f"del _.{t.attr}", self.e(t.value))))
            elif isinstance(t.slice, ast.Slice):
                r.append(ast.Expr(self.st("del _[:]", self.e(t.value))))
            else:
                r.append(ast.Expr(self.st("del _[_]", self.e(t.value), self.e(t.slice))))
        return r

    def s_If(self, n):
        return ast.If(self.c(n.test), self.body(n.body), self.body(n.orelse) if n.orelse else [])

    def s_While(self, n):
        return ast.While(self.c(n.test), self.body(n.body), [])

    def loop(self, target, o, body):
        if isinstance(target, ast.Tuple):
            self.k += 1
            x = f"_x{self.k}"
            return [ast.For(ast.Name(x, ast.Store()), call("_it", o), [ast.Assign([target], call("_un", const(len(target.elts)), name(x))), *body], [])]
        return [ast.For(target, call("_it", o), body, [])]

    def s_For(self, n):
        if isinstance(n.iter, ast.Call) and ast.unparse(n.iter.func) == "range":
            return ast.For(n.target, ast.Call(name("range"), [self.e(a) for a in n.iter.args], []), self.body(n.body), [])
        return self.loop(n.target, self.e(n.iter), self.body(n.body))

    def s_Raise(self, n):
        if n.cause:
            return [ast.Assign([ast.Name("_e", ast.Store())], self.e(n.exc)), ast.Expr(self.st(".__cause__=", name("_e"), self.e(n.cause))), ast.Raise(name("_e"), None)]
        return ast.Raise(self.e(n.exc), None)

    def s_Assert(self, n):
        return ast.If(ast.UnaryOp(ast.Not(), self.c(n.test)), [ast.Raise(call("_exc", const("AssertionError"), self.e(n.msg)), None)], [])

    def s_Try(self, n):
        hs = []
        for h in n.handlers:
            t, b = h.type, self.body(h.body)
            cls = lambda x: name("_IE") if x.id == "IndexError" else ast.Subscript(name("_X"), const(x.id), ast.Load())
            if isinstance(t, ast.Attribute):
                b = [ast.If(self.st("except _", name(h.name), self.e(t), k="b"), b, [ast.Raise(None, None)])]
                t = name("_XB")
            else:
                t = ast.Tuple([cls(x) for x in t.elts], ast.Load()) if isinstance(t, ast.Tuple) else cls(t)
            hs.append(ast.ExceptHandler(t, h.name, b))
        return ast.Try(self.body(n.body), hs, self.body(n.orelse) if n.orelse else [], self.body(n.finalbody) if n.finalbody else [])

    def s_With(self, n):
        i, = n.items
        self.k += 1
        m, f = f"_m{self.k}", f"_f{self.k}"
        return [ast.Assign([ast.Name(m, ast.Store())], self.e(i.context_expr)), ast.Assign([ast.Name(f, ast.Store())], self.st("_.__enter__()", name(m))),
                ast.Try(self.store(i.optional_vars, name(f)) + self.body(n.body), [], [], [ast.Expr(self.st("_.__exit__()", name(m)))])]

    def s_ImportFrom(self, n):
        a, = n.names
        r = self.st(ast.unparse(n))
        return ast.Assign([ast.Name(a.name, ast.Store())], r) if a.name == "expat" else ast.Expr(r)

    def s_Import(self, n):
        a, = n.names
        return ast.Assign([ast.Name(a.asname, ast.Store())], self.st(ast.unparse(n)))

    def s_FunctionDef(self, n):
        if n.name in self.native:
            return ast.FunctionDef(n.name, n.args, self.body(n.body), [], None)
        if n.name == "iterator":
            return ast.Assign([ast.Name("iterator", ast.Store())], self.st("def iterator", name("pullparser"), name("close_source")))
        assert n.name == "handler"
        a = n.args.args[-len(n.args.defaults):]
        t = [x.value for x in ast.walk(self.branch) if isinstance(x, ast.Constant)][0] if False else HANDLERS[n.lineno]
        return ast.Assign([ast.Name("handler", ast.Store())], call("_clo", const(t), *map(self.e, n.args.defaults)))

    def s_ClassDef(self, n):
        return ast.Assign([ast.Name(n.name, ast.Store())], self.st("class " + n.name, name("gen"), name("source"), name("close_source")))


TREE = ast.parse(open(ET.__file__).read()).body
HANDLERS, FNS = {}, {}


def add(key, f, cells=(), extra=()):
    if extra:       # the names that the function takes from the one around it
        f = ast.parse(ast.unparse(f)).body[0]
        f.args.args += [ast.arg(x) for x in extra]
        f.args.defaults = []
    x = Fn(f, cells)
    ns = dict(NS)
    exec(compile(ast.fix_missing_locations(ast.Module([x.new], [])), ET.__file__, "exec"), ns)
    assert key not in FNS
    FNS[key] = (ns[f.name], x.sig, x.names)


def collect(body, prefix=""):
    for x in body:
        if isinstance(x, ast.ClassDef):
            collect(x.body, x.name + ".")
        elif isinstance(x, ast.FunctionDef):
            if x.name == "_setevents":
                hs = [y for y in ast.walk(x) if isinstance(y, ast.FunctionDef) and y is not x]
                for y, t in zip(sorted(hs, key=lambda y: y.lineno), ["start", "end", "start-ns", "start-ns alone", "end-ns", "end-ns alone", "comment", "pi"], strict=True):
                    HANDLERS[y.lineno] = t
                    add("handler " + t, y)
            if x.name == "iterparse":
                inner = {y.name: y for y in ast.walk(x) if isinstance(y, ast.FunctionDef)}
                add("iterparse.iterator", inner["iterator"], {"close_source", "wr"}, ("pullparser",))
                close, dele = inner["close"], inner["__del__"]
                close.args.args = []
                dele.args.args, dele.args.defaults = dele.args.args[1:], []
                add("iterparse.close", close, {"close_source"}, ("source", "gen"))
                dele.args.args = [ast.arg("source")] + dele.args.args
                add("iterparse.__del__", dele, {"close_source"})
            add(prefix + x.name, x)


collect(TREE)
assert len(FNS) == 117 + 8 + 3, len(FNS)
SETS = {"_CDATA_CONTENT_ELEMENTS": sorted(ET._CDATA_CONTENT_ELEMENTS), "HTML_EMPTY": sorted(ET.HTML_EMPTY), "_serialize": sorted(ET._serialize), "_namespace_map": [list(x) for x in ET._namespace_map.items()]}

ALL = ["TypeError", "AttributeError", "KeyError", "ValueError", "OSError", "KeyboardInterrupt"]
xbase = lambda c: lambda a: (lambda e: (setattr(e, "n", S.rng.randrange(3)), e)[1])(X[c]())
none = lambda q=.5: lambda a: None if S.rng.random() < q else obj()
true = lambda a: obj()
pick = lambda *v: lambda a: S.rng.choice(v)
last = {"kinds": {"_.popleft()": lambda a: S.rng.choice([obj, obj, lambda: xbase("ParseError")(a), lambda: xbase("ValueError")(a)])(), "isinstance(_, Exception)": lambda a: isinstance(a[0], L.XBase)}, "odds": {"truth": .7}}
err = {"kinds": {"_.error(_)": xbase("SyntaxError"), "_[:1]": true}, "odds": {"_ == _": .85}, "raises": ALL + ["AttributeError"] * 3 + ["KeyError"] * 6}
CFG = {
    "Element.remove": dict(raises=["ValueError"] * 6 + ALL), "Element.__setitem__": dict(weight=2), "Element.extend": dict(weight=2), "Element.iter": dict(weight=2), "Element.itertext": dict(weight=3),
    "ElementTree.parse": dict(weight=4), "ElementTree.write": dict(weight=12, kinds={"._root": none(.1), "_.__enter__()": lambda a: (obj(), obs())}, odds={"_ in _serialize": .9, "truth": .5}),
    "_get_writer": dict(weight=8, raises=["AttributeError"] * 5 + ALL), "_namespaces": dict(weight=12, raises=["TypeError"] * 4 + ALL, kinds={".tag": pick(None, Mod("Comment"), Mod("ProcessingInstruction"), ob(1), ob(2)), "_.get(_)": none()}, odds={"isinstance(_, QName)": .3, "isinstance(_, str)": .6}),
    "_serialize_xml": dict(weight=14, kinds={".tag": pick(ob(1), ob(2), ob(1), ob(2), ob(3), ob(4), Mod("Comment"), Mod("ProcessingInstruction")), "_[_]": none(.15)}),
    "_serialize_html": dict(weight=14, kinds={".tag": pick(ob(1), ob(2), ob(1), ob(2), ob(3), ob(4), Mod("Comment"), Mod("ProcessingInstruction")), "_[_]": none(.15)}),
    "register_namespace": dict(weight=3, odds={"truth": .3}), "tostring": dict(weight=2), "dump": dict(weight=2),
    "indent": dict(weight=14, ints={"len(_)": [0, 0, 1, 2, 0]}, odds={"_ < _": .1}), "iterparse.iterator": dict(weight=4), "XMLPullParser.feed": dict(weight=2, raises=["ParseError"] * 5 + ["SyntaxError"] + ALL, kinds={"._parser": none(.1)}),
    "XMLPullParser.flush": dict(kinds={"._parser": none(.3)}), "XMLPullParser.read_events": dict(weight=2, **last), "XMLID": dict(weight=2), "TreeBuilder.close": dict(weight=2, ints={"len(_)": [0, 0, 0, 1]}, kinds={"._root": none(.2)}),
    "TreeBuilder._flush": dict(weight=5, kinds={".text": none(.8), ".tail": none(.8), "._last": none(.2)}, odds={"truth": .7}), "TreeBuilder.start": dict(weight=3), "TreeBuilder.end": dict(weight=3, odds={"_ == _": .8}), "TreeBuilder._handle_single": dict(weight=3),
    "XMLParser.__init__": dict(weight=8, raises=["ImportError"] * 4 + ["AttributeError"] * 2 + ALL), "XMLParser._setevents": dict(weight=8, odds={"_ == _": .3}), "XMLParser._fixname": dict(weight=3, raises=["KeyError"] * 6 + ALL),
    "XMLParser._start": dict(weight=3), "XMLParser._default": dict(weight=10, **err), "XMLParser._start_doctype": dict(weight=2), "XMLParser.close": dict(weight=5, raises=ALL + ["AttributeError"] * 3), "XMLParser.flush": dict(weight=3), "XMLParser.feed": dict(weight=2),
    "canonicalize": dict(weight=4, kinds={"io.StringIO()": true}), "C14NWriterTarget.__init__": dict(weight=4), "C14NWriterTarget._resolve_prefix_name": dict(weight=3), "C14NWriterTarget._qname": dict(weight=14), "C14NWriterTarget._flush": dict(weight=6, kinds={"._pending_start": none(.4)}),
    "C14NWriterTarget.start": dict(weight=5, kinds={"._exclude_tags": none(), "._qname_aware_tags": none()}, odds={"truth": .3, "_ in _": .4}), "C14NWriterTarget._start": dict(weight=30, kinds={"._exclude_attrs": none(.6), "._find_qname_aware_attrs": none(.4)}, odds={"truth": .65}),
    "C14NWriterTarget.end": dict(weight=4, odds={"truth": .3}, ints={"len(_)": [1, 2, 3]}), "C14NWriterTarget.comment": dict(weight=4), "C14NWriterTarget.pi": dict(weight=4), "C14NWriterTarget.start_ns": dict(weight=2), "XMLPullParser.__init__": dict(weight=2),
}
for n_ in ("_escape_cdata", "_escape_attrib", "_escape_attrib_html", "_escape_cdata_c14n", "_escape_attrib_c14n"):
    CFG[n_] = dict(weight=3, raises=ALL + ["TypeError"] * 3)
NAMES = [k for k in FNS for _ in range(CFG.get(k, {}).get("weight", 1))]


def make(rng, key, p=None):
    f, sig, names = FNS[key]
    c = CFG.get(key, {})
    S.rng, S.log, S.tape = rng, [], []
    CONF.update({"raises": c.get("raises", ALL), "kinds": c.get("kinds", {}), "odds": c.get("odds", {}), "ints": c.get("ints", {})})
    S.p = rng.choice([0, 0, .03, .1, .25]) if p is None else p
    a = [LEFT if k == "o" and rng.random() < .4 else obs() for k in sig]
    if key == "TreeBuilder.pi" and a[2] is None:
        a[2] = LEFT
    case = dict(mod="textlibs", fn=f"et.{key}", args=[x if x is LEFT else enc(x) for x in a])
    try:
        r = {"v": enc(f(**{n: x for n, x in zip(names, a, strict=True) if x is not LEFT}))}
    except L.XBase as e:
        r = {"r": enc(e)}
    except UnboundLocalError as e:
        r = {"r": {"l": [9, L.T("UnboundLocalError"), [enc(str(e))]]}}
    case["tape"], case["py"] = S.tape, {"ok": [r, S.log]}
    return case


def gen_case(rng):
    if rng.random() < .002:
        return dict(mod="textlibs", fn="et.sets", args=[], tape=[], py={"ok": SETS})
    return make(rng, rng.choice(NAMES))


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
