"""Runs the functions of Lib/subprocess.py, Lib/selectors.py and Lib/socketserver.py with everything outside of them replaced by steps. See corelibs_email_steps.py, which this file extends:

* definitions below `if _mswindows: ... else: ...` or `if hasattr(select, 'epoll'):` are found; of `_mswindows` the `else` side is taken. A setter has the name of the property and `=`.
* `with m as x:` calls `__enter__`, and in each outcome of the block `__exit__`, with None or the exception, as `_.__exit__(_)`. What `__exit__` gives is not looked at: it is taken to be false.
* `C(a, k=v)` for an exception class C has the dict of the keywords as its last argument.
* `'... %s ...' % (a, b)` is what the compiler makes of it: the text of `a`, then the text of `b`, each taken before the next expression is looked at; with a `%d` in it all values come first, and `%d` is the text of the value, as it is for each int that has no `__str__` of its own.
* a float of the source is the global of its text.
* `import x` is a step that gives the module; `bool(x)` is the truth of x; `[...].count(x)` compares each item that is not x itself.
* in the functions named in `fresh`, `[]` is a step that gives a new object.
"""

import ast
import re

import corelibs_email_steps as E
import steplib as L
from corelibs_email_steps import Pairs, args_, call, const, flag, kwds, maybe, none, ns, obj, pick, rnd, exn, LEFT, make
from steplib import S, X, Mod, ob

for n, b in [("SubprocessError", "Exception"), ("CalledProcessError", "SubprocessError"), ("TimeoutExpired", "SubprocessError"), ("ConnectionError", "OSError"), ("BrokenPipeError", "ConnectionError"), ("ChildProcessError", "OSError"),
             ("ProcessLookupError", "OSError"), ("InterruptedError", "OSError"), ("IndexError", "LookupError"), ("TimeoutError", "OSError")]:
    if n not in X:
        L.xclass(n, b)
S.G = {}
E.NATIVE.add("filter")
E.BIN.update({ast.BitOr: "|", ast.Div: "/"})


class With:
    def __init__(self, m):
        self.m = m

    def __enter__(self):
        return L.step("_.__enter__()", [self.m])

    def __exit__(self, t, e, tb):
        L.quiet("_.__exit__(_)", [self.m, e])


def sub(x, i):
    if isinstance(x, Pairs):
        return dict(x)[i]
    if type(x) is tuple and type(i) is int and not -len(x) <= i < len(x):
        raise X["IndexError"]("tuple index out of range")
    return E.HELP["_sub"](x, i)


def kwset(v, kw, k):
    for i, (m, _) in enumerate(kw):
        if m == k:
            kw[i] = (k, v)
            return
    kw.append((k, v))


def new(c, *a):
    """`C(..., k=v)`: the names and values of the keywords come last"""
    n, *a = a
    return c(*a[:len(a) - len(n)], Pairs(zip(n, a[len(a) - len(n):])))


def pct(f, *a):
    """`f % a` where `f` has a `%d`, so that all values are known before the first text; the text of an int is taken for it."""
    for x in a:
        f = re.sub("%[sd]", lambda m: str(x), f, count=1)
    return f


def cmp(op, a, b, truth):
    if type(a) is bool and type(b) is bool:
        return a == b if op == "==" else a != b
    return E.cmp(op, a, b, truth)


count = lambda l, v: sum(1 for x in l if x is v or cmp("==", x, v, True))      # `list.count`
def lazy(f, x):
    """`map(f, x)` in a loop or in `tuple(...)`: each item is asked for, and `f` called with it, when it is needed."""
    for y in x:
        yield L.step(f"{f}(_)", [y])


def stp(t, *a):
    return a[0][:a[1]] if t == "_[:_]" and type(a[0]) is str else L.step(t, a)


HELP = {**E.HELP, "_step": stp, "_lazy": lazy, "tuple": tuple, "_cmp": cmp, "_count": count, "_pct": pct, "_with": With, "_sub": sub, "_kwset": kwset, "_new": new}


class Steps(E.Steps):
    kw = property(lambda s: s._k, lambda s, v: None)
    fresh = ()

    def visit_FunctionDef(self, n):
        a = n.args
        if not getattr(self, "local", None):
            self._k = a.kwarg and a.kwarg.arg
            if a.vararg or a.kwonlyargs or a.kwarg:
                d = a.defaults + [x for x in a.kw_defaults]
                more = [ast.arg(a.vararg.arg)] if a.vararg else []
                if any(x is not None for x in d) or a.defaults:
                    d = [const(None)] * (len(more) if a.defaults else 0) + d + ([const(None)] if a.kwarg else [])
                a.args, a.defaults = a.args + more + a.kwonlyargs + ([ast.arg(a.kwarg.arg)] if a.kwarg else []), d
                a.vararg = a.kwarg = None
                a.kwonlyargs, a.kw_defaults = [], []
        return super().visit_FunctionDef(n)

    def visit_With(self, n):
        i, = n.items
        i.context_expr = call("_with", self.visit(i.context_expr))
        n.body = self.many(n.body)
        return n

    def many(self, l):
        return [y for x in l for y in (lambda r: r if isinstance(r, list) else [r])(self.visit(x))]

    def visit_Try(self, n):
        for h in n.handlers:
            if h.type is not None:
                h.type = self.visit(h.type)
            h.body = self.many(h.body)
        n.body, n.orelse, n.finalbody = self.many(n.body), self.many(n.orelse), self.many(n.finalbody)
        return n

    def visit_Constant(self, n):
        return call("_glob", const(ast.unparse(n))) if isinstance(n.value, float) else n

    def visit_List(self, n):
        return call("_step", const("[]")) if not n.elts and self.name in self.fresh else super().visit_List(n)

    def visit_BinOp(self, n):
        if isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Constant) and isinstance(n.right, ast.Tuple):
            if "%d" in n.left.value:
                return call("_pct", n.left, *[self.visit(x) for x in n.right.elts])
            p, v = re.split(r"%([sr])", n.left.value), iter(n.right.elts)
            return ast.JoinedStr([const(x) if i % 2 == 0 else ast.FormattedValue(self.visit(next(v)), ord(x), None) for i, x in enumerate(p) if x])
        return super().visit_BinOp(n)

    def lazy(self, n):
        return isinstance(n, ast.Call) and ast.unparse(n.func) == "map" and call("_lazy", const(ast.unparse(n.args[0])), self.visit(n.args[1]))

    def visit_For(self, n):
        x = self.lazy(n.iter)
        if x:
            n.iter = ast.Tuple([], ast.Load())
        n = super().visit_For(n)
        n.iter = x or n.iter
        return n

    def visit_Import(self, n):
        x, = n.names
        self.local.add(x.name)
        return ast.Assign([ast.Name(x.name, ast.Store())], call("_step", const(f"import {x.name}")))

    def visit_Call(self, n):
        p = self.path(n.func)
        if self.name == "list2cmdline" and ast.unparse(n) == "''.join(result)":      # a list of texts that the body made
            return n
        if p == "bool":
            return ast.Call(n.func, [self.visit(n.args[0])], [])
        if p == "tuple" and self.lazy(n.args[0]):
            return ast.Call(n.func, [self.lazy(n.args[0])], [])
        if p == "isinstance" and isinstance(n.args[1], ast.Tuple):
            t = ast.unparse(n.args[1])
            return call("_test", const(f"isinstance(_, {t})"), self.visit(n.args[0]))
        if p == "issubclass":
            return call("_test", const(f"issubclass(_, {ast.unparse(n.args[1])})"), self.visit(n.args[0]))
        if isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.List) and n.func.attr == "count":
            return call("_count", ast.List([self.visit(x) for x in n.func.value.elts], ast.Load()), self.visit(n.args[0]))
        if p in X and n.keywords:
            return call("_new", call("_exc", const(p)), ast.Tuple([const(k.arg) for k in n.keywords], ast.Load()), *[self.visit(a) for a in n.args], *[self.visit(k.value) for k in n.keywords])
        return super().visit_Call(n)

    def store(self, t, v):
        if isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name) and t.value.id == self.kw:
            return [ast.Expr(call("_kwset", v, t.value, self.visit(t.slice)))]
        return super().store(t, v)


class Module(E.Module):
    def __init__(self, module, fresh=(), **kw):
        self.steps = type("Steps", (Steps,), dict(fresh=fresh))
        super().__init__(module, **kw)
        self.common["given"] = {**self.common["given"], **{k: v for k, v in HELP.items() if k != "_glob"}}

    def collect(self, body, steps, prefix=""):
        old = steps()
        steps = steps if isinstance(old, Steps) else lambda: self.steps(old.consts, old.lists, old.plain)
        for x in body:
            if isinstance(x, ast.If):
                self.collect(x.orelse if ast.unparse(x.test) == "_mswindows" else x.body, steps, prefix)
            elif isinstance(x, ast.ClassDef):
                self.collect(x.body, steps, x.name + ".")
            elif isinstance(x, ast.FunctionDef):
                if any(ast.unparse(d).endswith(".setter") for d in x.decorator_list):
                    x.name = x.name + "="
                    y = x.name
                    x.name = "setter"
                    super().collect([x], steps, prefix)
                    self.fns[prefix + y] = self.fns.pop(prefix + "setter")
                else:
                    super().collect([x], steps, prefix)
