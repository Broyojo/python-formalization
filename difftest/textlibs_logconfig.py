"""Differential test: Lib/logging/config.py against lean/PyLean/TextLibs/Lf. See steplib.py for how the functions run, and textlibs_logging.py for the expressions that are made calls of a step.

Here also: each new empty list or dict is a step (but for the empty lists that select.select is called with); `x in y`; `l[:]` and `del l[:]`; `raise v from e` sets `__cause__` by a step; `e.__cause__`; `dict.get(self, ...)` and the like by their text; a call of a local name,
also with `*args` and `**kwargs`; `{k: d[k] for k in d if c}` as the loop that it stands for; `type(x) in (A, B, C)`; `f(v)` for a parameter `**kwargs` of a function is one object. The two classes that listen() makes are left out of its body: their methods are run alone.
No file, socket or thread is made.

Usage: python3 difftest/textlibs_logconfig.py --cases 20000 --seed 1
"""

import ast
import logging.config as C

import common
import steplib as L
import textlibs_logging as G
import textlibs_loghandlers as LH
from steplib import S, X, Mod, T, Ob, ob, obj, LEFT, Cfg

for n, b in [("configparser.ParsingError", "Exception"), ("NameError", "Exception"), ("DeprecationWarning", "Exception")]:
    L.xclass(n, b)
call = G.call


class Steps(G.Steps):
    def visit_FunctionDef(self, n):
        self.local = {x.id for x in ast.walk(n) if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)} | {a.arg for a in n.args.args}
        self.kwargs = n.args.kwarg and n.args.kwarg.arg
        n.body = [x for x in n.body if not isinstance(x, ast.ClassDef)]
        if self.kwargs:
            n.args.args, n.args.kwarg = n.args.args + [ast.arg(self.kwargs)], None
        ast.NodeTransformer.generic_visit(self, n)
        return n

    def visit_Constant(self, n):
        return n

    def visit_ExceptHandler(self, n):
        ast.NodeTransformer.generic_visit(self, n)
        return n

    def visit_List(self, n):
        self.generic_visit(n)
        return call("_list") if not n.elts and isinstance(n.ctx, ast.Load) else n

    def visit_Dict(self, n):
        assert not n.keys
        return call("_dict")

    def visit_Assign(self, n):
        c = n.value
        if isinstance(c, ast.DictComp):
            g, d = c.generators[0], n.targets[0].id
            loop = ast.parse(f"{d} = _dict()\nfor {ast.unparse(g.target)} in {ast.unparse(g.iter)}:\n if {ast.unparse(g.ifs[0])}:\n  {d}[{ast.unparse(c.key)}] = {ast.unparse(c.value)}")
            return [self.visit(x) for x in loop.body]
        self.generic_visit(n)
        return n

    def visit_Compare(self, n):
        self.generic_visit(n)
        op, r = n.ops[0], n.comparators[0]
        if isinstance(op, (ast.In, ast.NotIn)):
            c = call("_typein", n.left.args[0], ast.Constant(ast.unparse(r))) if isinstance(r, ast.Tuple) else call("_isin", n.left, r)
            return ast.UnaryOp(ast.Not(), c) if isinstance(op, ast.NotIn) else c
        return call("_cmp", ast.Constant(LH.OPS[type(op)]), n.left, r) if type(op) in LH.OPS else n

    def visit_Subscript(self, n):
        self.generic_visit(n)
        full = isinstance(n.slice, ast.Slice) and not (n.slice.lower or n.slice.upper or n.slice.step)
        return call("_all", n.value) if full and isinstance(n.ctx, ast.Load) else n

    def visit_Delete(self, n):
        return ast.Expr(call("_delall", self.visit(n.targets[0].value)))

    def visit_Attribute(self, n):
        self.generic_visit(n)
        return call("_cause", n.value) if n.attr == "__cause__" else n

    def visit_Raise(self, n):
        self.generic_visit(n)
        return ast.Raise(call("_from", n.exc, n.cause), None) if n.cause else n

    def visit_Assert(self, n):
        self.generic_visit(n)
        return ast.If(ast.UnaryOp(ast.Not(), n.test), [ast.Raise(ast.Name("AssertionError", ast.Load()), None)], [])

    def visit_Call(self, n):
        f = n.func
        if isinstance(f, ast.Attribute) and ast.unparse(f) == "select.select":
            n.args = [x if isinstance(x, ast.List) and not x.elts else self.visit(x) for x in n.args]
            return n
        self.generic_visit(n)
        text = lambda name: name + "(" + ", ".join(["*_" if isinstance(a, ast.Starred) else "_" for a in n.args] + [f"{k.arg}=_" if k.arg else "**_" for k in sorted(n.keywords, key=lambda k: not k.arg and 0)]) + ")"
        vals = [a.value if isinstance(a, ast.Starred) else a for a in n.args] + [k.value for k in n.keywords]
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id in ("dict", "list", "tuple", "ThreadingTCPServer"):
            return call("_step", ast.Constant(text(f"{f.value.id}.{f.attr}")), *vals)
        if isinstance(f, ast.Attribute) and f.attr == "__init__":
            return call("_step", ast.Constant("super().__init__()"), ast.Name("self", ast.Load()))
        star = any(isinstance(a, ast.Starred) for a in n.args) or any(k.arg is None for k in n.keywords)
        if isinstance(f, ast.Name) and f.id in self.local or star or isinstance(f, ast.Attribute) and f.attr in ("rcvr", "verify"):
            return call("_step", ast.Constant(text("_")), f, *vals)
        return n


LH.FNS.clear()
TREE = ast.parse(open(C.__file__).read()).body
NEST = [x for f in TREE if isinstance(f, ast.FunctionDef) and f.name == "listen" for x in f.body if isinstance(x, ast.ClassDef)]
LH.collect(C, TREE, Steps)
for x in NEST:      # as if the class were at the top of the module
    setattr(C, x.name, type(x.name, (), {}))
    LH.collect(C, [x], Steps)
    delattr(C, x.name)
F = dict(LH.FNS)


def frm(v, e):
    BaseException.__setattr__(v, "n", None)
    L.quiet(".__cause__=", [v, e])
    return v


def isin(a, b):
    return a in b if isinstance(a, str) and isinstance(b, str) else L.step("_ in _", [a, b], "b")


def builtin(n):
    f = lambda *a: L.step(f"{n}({L.sig(a, {})})", a)
    f.__name__ = n
    return f


GIVEN = {**{k: G.GIVEN[k] for k in ("_mod", "_list", "_dict", "issubclass", "_ValueError")}, "_cmp": LH.cmp, "_isin": isin, "_typein": lambda x, t: L.step(f"type(_) in {t}", [x], "b"), "_all": lambda x: L.step("_[:]", [x]), "_delall": lambda x: L.quiet("del _[:]", [x]),
         "_cause": lambda e: L.step(".__cause__", [e]), "_from": frm, "_step": lambda t, *a: L.step(t, a), "setattr": lambda *a: L.step("setattr(_, _, _)", a), "callable": lambda x: L.step("callable(_)", [x], "b"),
         **{n: builtin(n) for n in ("eval", "vars", "map", "list", "dict", "tuple", "sorted", "int", "__import__")}, "str": type("str", (), {"strip": Mod("str.strip"), "__new__": lambda c, x="": str(x)}), "__name__": "logging.config"}
OUT = {"logging", "os", "io", "re", "queue", "functools", "socket", "struct", "traceback", "threading", "IDENTIFIER", "ConvertingDict", "ConvertingList", "ConvertingTuple", "RESET_ERROR", "Server", "ConfigSocketReceiver", "ConfigStreamHandler", "ThreadingTCPServer"}
GLOBS = {"logging._lock", "logging.root", "logging._handlers", "logging._handlerList", "dictConfigClass", "_listener"}
METHODS = set("""read_file read split pop get append setLevel setFormatter setTarget keys sort remove index getint addHandler removeHandler clear match convert convert_with_key importer resolve groups end groupdict items configure_logger configure_root configure_handler
    configure_formatter configure_filter configure_custom addFilter update as_tuple add_filters add_handlers common_logger_config configure recv decode set fileno handle_request server_close serve_until_stopped""".split())
rnd, pick, maybe, none, ns = G.rnd, G.pick, G.maybe, G.none, G.ns
MAIN = {}


def case(name, args, weight=1, **c):
    f = F[name]
    c["odds"] = {"_ in _": .6, **c.get("odds", {})}
    c["kinds"] = {"_.match(_)": none, "int(_)": obj, **c.get("kinds", {})}
    c["raises"] = c.get("raises", []) + ["OSError", "ValueError", "KeyboardInterrupt"]
    c["given"] = GIVEN | c.get("given", {})
    c["dunder"] = {"__name__", "__dict__"}
    c["consts"] = {"logging.NOTSET": 0}
    c["never"] = set()
    MAIN[name] = (f, args, Cfg(C, OUT, globs=GLOBS, methods=METHODS, iters=True, dicts=True, **c), weight)


keys = {"next": lambda: (obj(), obj()) if any(x[0] == "_.items()" for x in S.log) else rnd(".", ob(1), ob(2), obj())}
opts = {"_.get(_, _, raw=_, fallback=_)": none, "_.get(_, _)": none, "_.pop(_, _)": none}
fmts = {"texts": ["", "a", "x 'format' y", "a 'stream' b", "x not configured yet"]}
case("fileConfig", ns(1, maybe, maybe, maybe), weight=6, raises=["configparser.ParsingError"] * 2, odds={"truth": .8, "isinstance(_, configparser.RawConfigParser)": .3})
case("_resolve", ns(1), weight=4, raises=["AttributeError"] * 3)
case("_strip_spaces", ns(1))
case("_create_formatters", ns(1), weight=6, kinds=opts)
case("_install_handlers", ns(2), weight=9, raises=["AttributeError", "NameError"], items={"next": lambda: (obj(), obj()) if sum(x[0] == "iter(_)" for x in S.log) > 1 else obj()}, odds={"issubclass(_, logging.handlers.MemoryHandler)": .6})
case("_handle_existing_loggers", ns(2, lambda: rnd(True, False, ob(1))), weight=4)
case("_install_loggers", ns(2, lambda: rnd(True, False, ob(1))), weight=12, odds={"_ < _": .6})
case("_clearExistingHandlers", ns(0))
case("valid_ident", ns(1), weight=2)
case("ConvertingMixin.convert_with_key", ns(3, lambda: rnd(LEFT, True, False, ob(1))), weight=3)
case("ConvertingMixin.convert", ns(2), weight=2)
case("ConvertingDict.__getitem__", ns(2))
case("ConvertingDict.get", ns(2, maybe), kinds={"dict.get(_, _, _)": none})
case("ConvertingDict.pop", ns(2, maybe))
case("ConvertingList.__getitem__", ns(2))
case("ConvertingList.pop", ns(1, maybe))
case("ConvertingTuple.__getitem__", ns(2))
case("BaseConfigurator.__init__", ns(2))
case("BaseConfigurator.resolve", ns(2), weight=5, raises=["AttributeError", "AttributeError", "ImportError", "ImportError"])
case("BaseConfigurator.ext_convert", ns(2))
case("BaseConfigurator.cfg_convert", ns(2), weight=9, raises=["TypeError"] * 3, odds={"truth": .75})
case("BaseConfigurator.convert", ns(2), weight=6, odds={"isinstance(_, str)": .9, "isinstance(_, dict)": .3, "isinstance(_, list)": .3, "isinstance(_, tuple)": .3, "truth": .8})
case("BaseConfigurator.configure_custom", ns(2), weight=6, kinds={"_.pop(_, _)": none}, items=keys)
case("BaseConfigurator.as_tuple", ns(2))
case("_is_queue_like_object", ns(1), weight=3, odds={"isinstance(_, (queue.Queue, queue.SimpleQueue))": .2, "isinstance(_, Queue)": .2, "callable(_)": .7})
case("DictConfigurator.configure", ns(1), weight=30, odds={"_ in _": .8, "_ != _": .15, "truth": .4, "_ < _": .6}, **fmts)
case("DictConfigurator.configure_formatter", ns(2), weight=6, kinds=opts, raises=["TypeError"] * 4, **fmts)
case("DictConfigurator.configure_filter", ns(2), weight=2)
case("DictConfigurator.add_filters", ns(3), weight=4)
case("DictConfigurator._configure_queue_handler", ns(3), weight=3)
case("DictConfigurator.configure_handler", ns(2), weight=40, kinds=opts, raises=["TypeError"] * 4, odds={"_ in _": .7, "issubclass(_, logging.handlers.MemoryHandler)": .3, "issubclass(_, logging.handlers.QueueHandler)": .5}, items=keys, **fmts)
case("DictConfigurator.add_handlers", ns(3), weight=3)
case("DictConfigurator.common_logger_config", ns(3, maybe), weight=5, kinds=opts)
case("DictConfigurator.configure_logger", ns(3, maybe), weight=3, kinds=opts)
case("DictConfigurator.configure_root", ns(2, maybe))
case("dictConfig", ns(1))
case("listen", ns(0, maybe, maybe))
case("ConfigStreamHandler.handle", ns(1), weight=9, ints={"len(_)": [4, 4, 4, 4, 2, 9]}, kinds={"_(_)": none, ".verify": none}, odds={"truth": .8, "_ < _": .4})
case("ConfigSocketReceiver.__init__", ns(1, maybe, maybe, maybe, maybe, maybe), weight=5)
case("ConfigSocketReceiver.serve_until_stopped", ns(1), weight=5, kinds={"select.select(_, _, _, _)": lambda: (obj(), obj(), obj())}, odds={"truth": .4})
case("Server.__init__", ns(5))
case("Server.run", ns(1), weight=4, stores={"_listener": L.ANY})
case("stopListening", ns(0), weight=2, stores={"_listener": None})
assert set(MAIN) == set(F) and len(F) == 38 + 5, (set(F) ^ set(MAIN), len(F))
gen_case = LH.make(MAIN, "lf")

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
