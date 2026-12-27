"""Differential test of Lib/annotationlib.py against lean/PyLean/CoreLibs/AnnotLib.

Usage: python3 difftest/corelibs_annotationlib_diff.py [--cases N] [--seed S]

The objects are real ones: _Stringifier and ForwardRef objects with random slots, _StringifierDict, templates, cells. Each case has the slots of all objects before and after the call.
"""

import annotationlib as al
import ast
import string.templatelib as tl
import sys
import types

import common

S, F, SD = al._Stringifier, al.ForwardRef, al._StringifierDict


class IntSub(int):
    pass


class StrSub(str):
    pass


def f0():
    pass


OBJS = [object(), int, len, f0, IntSub(3), StrSub("s"), frozenset([1]), types.SimpleNamespace(), range(3), tl]
OWNERS = [f0, IntSub, tl, "owner"]
GLOBS = [{}, {"a": 1}, globals()]
CELLS = [types.CellType(), types.CellType(1), types.CellType(f0)]
CODES = [compile("a", "", "eval"), compile("b", "", "eval")]
SLOTS = ["__arg__", "__forward_is_argument__", "__forward_is_class__", "__forward_module__", "__code__", "__ast_node__", "__globals__", "__extra_names__", "__cell__", "__owner__", "__stringifier_dict__", "__resolved_str_cache__"]
NAMES = ["a", "x", "int", "__classdict__", "C", "é"]
EXPRS = ["a", "x.b", " a ", "", " ", "\u00a0", "\u3000\t", "a b", "(", "1 if", "x[1]", "a, b", "f(a)", "lambda: 1", "*a", "a:=1", "a\n", "\x1f", "yield", "\u200b", "a)", "'q'", "\n  a\n b"]
BIN = {"add": "Add", "sub": "Sub", "mul": "Mult", "matmul": "MatMult", "truediv": "Div", "mod": "Mod", "lshift": "LShift", "rshift": "RShift", "or": "BitOr", "xor": "BitXor", "and": "BitAnd", "floordiv": "FloorDiv", "pow": "Pow"}
CMP = {"lt": "Lt", "le": "LtE", "eq": "Eq", "ne": "NotEq", "gt": "Gt", "ge": "GtE"}
UN = {"invert": "Invert", "pos": "UAdd", "neg": "USub"}


class World:
    """The numbers of the objects."""

    def __init__(self, objs=OBJS, owners=OWNERS, globs=GLOBS, cells=CELLS):
        self.frs, self.sds, self.objs, self.owners, self.globs, self.cells = [], [], objs, owners, globs, cells

    def index(self, l, x):
        return next(i for i, y in enumerate(l) if y is x)

    def opt(self, l, x):
        return None if x is None else self.index(l, x)

    def val(self, x):
        t = type(x)
        if t in (S, F):
            return ["st", self.index(self.frs, x)]
        if x is None:
            return ["n"]
        if t is bool:
            return ["b", x]
        if t is int:
            return ["i", str(x)]
        if t in (float, complex):
            return ["f", repr(x)]
        if t is str:
            return ["s", x]
        if t is bytes:
            return ["B", list(x)]
        if x is ...:
            return ["E"]
        if t is dict:
            return ["d", [[self.val(k), self.val(v)] for k, v in x.items()]]
        if t in (list, tuple, set):
            return [{list: "l", tuple: "t", set: "S"}[t], [self.val(y) for y in x]]
        if t is slice:
            return ["sl", self.val(x.start), self.val(x.stop), self.val(x.step)]
        if t is tl.Interpolation:
            return ["I", self.val(x.value), x.expression, x.conversion and ord(x.conversion), x.format_spec]
        if t is tl.Template:
            return ["T", [self.val(y) for y in x]]
        return ["o", self.index(self.objs, x)]

    def tree(self, x, field=None):
        if field in (("Constant", "value"), ("Interpolation", "str")):
            return ["v", self.val(x)]
        if isinstance(x, ast.AST):
            c = type(x).__name__
            return ["N", c, [self.tree(getattr(x, n), (c, n)) for n in x._fields]]
        if x is None:
            return ["0"]
        if isinstance(x, list):
            return ["q", [self.tree(y) for y in x]]
        return ["id", x] if type(x) is str else ["i", x]

    def names(self, d):
        return None if d is None else [[k, self.val(v)] for k, v in d.items()]

    def cell(self, c):
        return None if c is None else ["d", [[k, self.index(self.cells, v)] for k, v in c.items()]] if type(c) is dict else ["c", self.index(self.cells, c)]

    def node(self, n):
        return None if n is None else ["n", n] if type(n) is str else ["a", self.tree(n)]

    def fr(self, x):
        g = lambda n: getattr(x, n)
        return [type(x) is F, g("__arg__"), self.val(g("__forward_is_argument__")), self.val(g("__forward_is_class__")), self.val(g("__forward_module__")), self.opt(CODES, g("__code__")), self.node(g("__ast_node__")), self.opt(self.globs, g("__globals__")),
                self.names(g("__extra_names__")), self.cell(g("__cell__")), self.opt(self.owners, g("__owner__")), self.opt(self.sds, g("__stringifier_dict__")), g("__resolved_str_cache__")]

    def sd(self, d):
        return [self.names(dict(d)), self.names(d.namespace), self.opt(self.globs, d.globals), self.opt(self.owners, d.owner), self.val(d.is_class), [self.index(self.frs, x) for x in d.stringifiers], d.next_id, int(d.format)]

    def state(self):
        for d in self.sds:
            for x in d.stringifiers:
                if not any(x is y for y in self.frs):
                    self.frs.append(x)
        return [[self.fr(x) for x in self.frs], [self.sd(d) for d in self.sds]]


def slots(x, **kw):
    for n in SLOTS:
        setattr(x, n, None)
    for n, v in kw.items():
        setattr(x, f"__{n}__", v)
    return x


def const(rng):
    return rng.choice([None, True, False, 0, -1, 7, 2**70, 1.5, float("inf"), float("nan"), 2j, -0.0, "", "a b", "é'", b"", b"q\x00", ..., ...])


def part(rng, w, d):
    return rng.choice(["", "t", "{x}"]) if rng.random() < .4 else tl.Interpolation(value(rng, w, d - 1), rng.choice(EXPRS), rng.choice([None, "a", "r", "s"]), rng.choice(["", ">3", "{"]))


def value(rng, w, d):
    k = rng.randrange(12)
    if k < 3 and w.frs:
        return rng.choice(w.frs)
    if k == 3:
        return rng.choice(OBJS)
    if d <= 0 or k < 6:
        return const(rng)
    if k == 6:
        return slice(*(value(rng, w, d - 1) if rng.random() < .6 else None for _ in range(3)))
    if k == 7:
        return tl.Template(*(part(rng, w, d) for _ in range(rng.randrange(4)))) if rng.random() < .8 else part(rng, w, d)
    n = rng.randrange(4)
    key = lambda: rng.choice([const(rng), *w.frs, OBJS[1], (1, "a")])
    if k == 8:
        return {key(): value(rng, w, d - 1) for _ in range(n)}
    if k == 9:
        return {key() for _ in range(n)}
    return (list, tuple)[k - 10](value(rng, w, d - 1) for _ in range(n))


def tree(rng, w):
    return rng.choice([ast.Name("x"), ast.Attribute(ast.Name("x"), "b"), ast.Constant(value(rng, w, 0)), ast.Subscript(ast.Name("y"), ast.Tuple([ast.Name("z")])), ast.Starred(ast.Name("x"))])


def names(rng, w):
    return rng.choice([None, {}, {rng.choice(["n1", "n2", "__annotationlib_name_1__"]): value(rng, w, 1) for _ in range(rng.randrange(1, 4))}])


def cell(rng):
    return rng.choice([None, None, rng.choice(CELLS), {n: rng.choice(CELLS) for n in NAMES[:rng.randrange(4)]}])


def pick(rng, l):
    return rng.choice([None, *l])


def world(rng):
    w = World()
    for _ in range(rng.choice([1, 1, 2])):
        d = SD({n: const(rng) for n in rng.sample(NAMES, rng.randrange(3))}, globals=pick(rng, GLOBS), owner=pick(rng, OWNERS), is_class=rng.random() < .5, format=rng.choice([al.Format.STRING, al.Format.FORWARDREF, 3, 4]))
        d.next_id = rng.choice([1, 2, 10])
        w.sds.append(d)
    for _ in range(rng.randrange(1, 4)):
        d = rng.choice(w.sds)
        node = rng.choice(NAMES) if rng.random() < .5 else tree(rng, w)
        if rng.random() < .15:
            x = slots(F.__new__(F), arg=rng.choice(NAMES), forward_is_class=rng.random() < .5, resolved_str_cache=rng.choice([None, "z"]), code=pick(rng, CODES))
        else:
            x = S(node, pick(rng, GLOBS), pick(rng, OWNERS), rng.random() < .3, cell(rng), stringifier_dict=d, extra_names=names(rng, w))
            if rng.random() < .8:
                d.stringifiers.append(x)
        w.frs.append(x)
    return w


HELD = {}


def outcome(f, enc):
    try:
        return {"ok": enc(f())}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def parse(w, e):
    try:
        return w.tree(ast.parse(f"({e})", mode="eval").body)
    except Exception as x:
        return {"err": [type(x).__name__, str(x)]}


def exprs(x, out):
    """The expressions of all templates in x."""
    t = type(x)
    if t is tl.Template:
        out.update(p.expression for p in x.interpolations)
    elif t is dict:
        for k, v in x.items():
            exprs(k, out), exprs(v, out)
    elif t in (list, tuple, set):
        for y in x:
            exprs(y, out)
    elif t is slice:
        exprs((x.start, x.stop, x.step), out)
    return out


FNS = ["ctor", "lit", "tast", "tast", "conv", "conv", "conv", "convg", "convg", "getast", "make", "item", "item", "item", "attr", "call", "call", "iter", "repr", "fmt", "hash", "inits", "initd", "missing", "trans", "uname", "bin", "rbin", "cmp", "un"]


def gen_case(rng):
    k = rng.randrange(3)
    if k:
        return (fun if k == 1 else ref).gen_case(rng)
    fn = rng.choice(FNS)
    w = world(rng)
    own = [i for i, x in enumerate(w.frs) if type(x) is S]
    if not own:
        return None
    i = rng.choice(own)
    x = w.frs[i]
    h = {"w": w, "x": x, "v": value(rng, w, 2), "name": rng.choice(NAMES + ["foo", "_y"]), "l": [value(rng, w, 1) for _ in range(rng.randrange(4))], "ts": [tree(rng, w) for _ in range(rng.randrange(4))], "names": names(rng, w)}
    a = {}
    if fn in ("ctor", "lit", "tast"):
        h["t"] = tl.Template(*(part(rng, w, 2) for _ in range(rng.randrange(5))))
        h["l"] = list(h["t"])
    if fn == "make" and not h["ts"]:
        h["ts"] = [ast.Name("m")]
    if fn == "call":
        h["names"] = h["names"] or {}
    if fn == "inits":
        h["node"] = rng.choice([None, 3, *NAMES, *h["ts"]])
        a["node"] = w.node(h["node"] if isinstance(h["node"], (ast.AST, str)) else None)
    if fn in ("inits", "initd"):
        h["g"], h["o"] = pick(rng, GLOBS), pick(rng, OWNERS)
        a["g"], a["o"] = w.opt(GLOBS, h["g"]), w.opt(OWNERS, h["o"])
        h["names"] = h["names"] or {} if fn == "initd" else h["names"]
        if fn == "initd":
            i = rng.choice([1, 2, 3, 4])
    if fn in ("inits", "trans"):
        h["cell"] = cell(rng)
        a["cell"] = w.cell(h["cell"])
    if fn == "trans" and len(set(map(id, w.sds[0].stringifiers))) != len(w.sds[0].stringifiers):
        return None
    for k, tab in (("bin", BIN), ("rbin", BIN), ("cmp", CMP), ("un", UN)):
        if fn == k:
            n = rng.choice(list(tab))
            h["meth"], fn = f"__{'r' if k == 'rbin' else ''}{n}__", f"{k} {tab[n]}"
    h["i"] = i
    u = outcome(lambda: ast.unparse(x.__ast_node__), str)
    a.update(st=w.state(), i=i, v=w.val(h["v"]), name=h["name"], l=[w.val(y) for y in h["l"]], ts=[w.tree(t) for t in h["ts"]], names=w.names(h["names"]),
             env={"parse": [[e, parse(w, e)] for e in sorted(exprs(h["v"], exprs(h["l"], set())) | {p.expression for p in h["l"] if type(p) is tl.Interpolation} | exprs(list((h["names"] or {}).values()), set()))], "unparse": u.get("ok", {"err": [u.get("exc"), u.get("msg")]})})
    a["id"] = len(HELD)
    HELD[a["id"]] = h
    return {"mod": "corelibs", "fn": "annot." + fn, **a}


def run_python(c):
    if "T" in c:
        return fun.run_python(c)
    h = HELD.pop(c["id"])
    w, x, v, fn = h["w"], h["x"], h["v"], c["fn"][6:].split(" ")[0]
    pair = lambda r: [w.tree(r[0]), w.names(r[1])]
    if fn == "ctor":
        return outcome(lambda: al._template_to_ast_constructor(h["t"]), w.tree)
    if fn == "lit":
        return outcome(lambda: al._template_to_ast_literal(h["t"], tuple(h["ts"])), w.tree)
    if fn == "tast":
        return outcome(lambda: al._template_to_ast(h["t"]), w.tree)
    if fn == "inits":
        def init():
            new = S.__new__(S)
            assert new.__init__(h["node"], h["g"], h["o"], v, h["cell"], stringifier_dict=w.sds[0], extra_names=h["names"]) is None
            return new
        return outcome(init, w.fr)
    if fn == "initd":
        return outcome(lambda: SD(h["names"], globals=h["g"], owner=h["o"], is_class=v, format=h["i"]), w.sd)
    if fn == "trans":
        assert w.sds[0].transmogrify(h["cell"]) is None
        return {"ok": w.state()}

    def iterate():
        it = iter(x)
        r = [next(it)]
        assert next(it, w) is w
        return r

    def hashed():
        return next(k for k, y in enumerate(w.frs) if hash(x) == id(y))
    call, enc = {"conv": (lambda: x._Stringifier__convert_to_ast(v), pair), "convg": (lambda: x._Stringifier__convert_to_ast_getitem(v), pair), "getast": (lambda: x._Stringifier__get_ast(), w.tree),
                 "make": (lambda: x._Stringifier__make_new(h["ts"][0], h["names"]), w.val), "item": (lambda: x[v], w.val), "attr": (lambda: getattr(x, h["name"]), w.val), "call": (lambda: x(*h["l"], **h["names"]), w.val),
                 "iter": (iterate, lambda l: [w.val(y) for y in l]), "repr": (lambda: repr(x), str), "fmt": (lambda: x.__format__(h["name"]), str), "hash": (hashed, int), "missing": (lambda: w.sds[0][h["name"]], w.val),
                 "uname": (lambda: w.sds[0].create_unique_name(), str), "bin": (lambda: getattr(S, h["meth"])(x, v), w.val), "rbin": (lambda: getattr(S, h["meth"])(x, v), w.val), "cmp": (lambda: getattr(S, h["meth"])(x, v), w.val),
                 "un": (lambda: getattr(S, h["meth"])(x), w.val)}[fn]

    def enc2(r):
        w.state()  # the new objects get their numbers
        return enc(r)
    r = outcome(call, enc2)
    return {"ok": [r, w.state()]}


sys.modules["corelibs_annotationlib_diff"] = sys.modules[__name__]
import corelibs_annotationlib_fun as fun  # noqa: E402  (it uses the names above)
import corelibs_annotationlib_ref as ref  # noqa: E402

if __name__ == "__main__":
    common.main(gen_case, run_python)
