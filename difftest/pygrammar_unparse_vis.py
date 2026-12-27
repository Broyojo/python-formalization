"""With --part c, Python/ast_unparse.c against lean/PyLean/PyGrammar/Unparse/CVis/: the text that `compile` keeps for an annotation
under `from __future__ import annotations`, or its exception. A tree that the converter or the validator of Python/ast.c, or the
symbol table, refuses does not reach the unparser and is left out.

With --part py, `Unparser().visit(node)` of Lib/_ast_unparse.py against lean/PyLean/PyGrammar/Unparse/Vis/: the text or the exception, and the
unparser that is left: the parts of the source, the precedences, the type ignores, the indentation and the two flags.

The trees are parsed ones, and ones with fields that are missing, have a value of another type, or share a node. A case in which the
model reaches an operation outside its world (the `repr` of a node, `str.replace` of another type) is counted and left out."""

import __future__
import argparse
import ast
import json
import random
import struct
import sys
from _ast_unparse import Unparser

import common
import pygrammar_diff as PG

sys.setrecursionlimit(20000)

SNIPPETS = """x: int = 1
(x): int
(x.y): int = 3
x.y: int
a = b = c, d
a, b = 1,
a += 1; b -= 2; c **= 3; d //= 4; e @= 5; f >>= 1; g <<= 1; h |= 1; i ^= 2; j &= 3; k %= 1; l /= 2
return
return x, y
del a, b.c, d[0]
assert a
assert a, b
global a, b
nonlocal a
raise
raise a
raise a from b
import a, b.c as d
from . import a
from .a.b import c as d, e
from a import *
lazy import a
lazy from a import b
pass; break; continue
try: a
except: b
try: a
except A: b
except (A, B) as c: d
else: e
finally: f
try: a
except* A as b:\\n    try: c\\n    except D: e
try: a
finally: b
class A: pass
class A(B, C, metaclass=D, **k):\\n    'doc'\\n    x = 1
@a.b\\n@c\\nclass A[T, *U, **V](): u'doc'
class A[T: int = 3, *U = [1], **V = d]: '''a\\"\\"\\"b'''
def f(): pass
def f(a, b=1, /, c=2, *d, e, f=3, **g) -> int:\\n    'a'\\n    return
def f(*, a: int = 1, **k: str): pass
def f(*a: int): pass
def f(a, /): 'x"'
@d\\nasync def f[T](a: int): await x
for a, b in c: d
async for a in b, c: d\\nelse: e
for a in b:\\n  if c: d\\n  elif e: f\\n  elif g: h\\n  else: i
if a: b
if a: b\\nelse:\\n  if c: d\\n  e
while a: b\\nelse: c
with a: b
with a as b, c as (d, e), f: g
async with a as b: c
match a:\\n  case 1: b\\n  case None | True: c\\n  case -1 + 2j if d: e
match a, b:\\n  case [a, *b, *_]: b\\n  case (a | b) as c: d\\n  case {'a': b, 1: 2, **c}: d\\n  case {**c}: d\\n  case {}: e
match a:\\n  case A(): b\\n  case A.B(a, 2, c=d, e=(f | g)): b\\n  case A(x=1): b\\n  case _: c\\n  case (a as b) | c: d
type A = B
type A[T, *U] = T
lambda: 0
lambda a, b=1, /, *c, d, **e: (yield)
(lambda x: x)(1) if (lambda: 0) else (lambda: 1)
a if b else c if d else e
(a if b else c) if d else e
(a := 1)
f(a := 1, b=(c := 2))
a[b:=1]
x[a:b, c:d:e, ::f, :, *g]
x[()]
x[1,]
x[a, b]
x[(a, b), c]
{}
{1}
{1, *a}
{a: b, **c, d: e}
{**(a or b), **(c | d)}
[a for b in c if d if (e if f else g) for h, i in (j if k else l)]
(a async for b in c)
{a for b in c}
{a: b for c in d}
{**a for b in c}
[]
[a, *b]
()
(a,)
a, b
f(a, *b, c=d, **e)
f(a for b in c)
f((a, b), (yield))
1 .real; 1.0.real; 1j.x; True.x; (-1).x; 'a'.b
a.b.c(d)[e].f
(a + b) * c - d ** -e ** f
(a ** b) ** c
-a ** b
(-a) ** b
~a; +a; not a; not (not a); -(-a); -(not a); not a == b
(not a) == b
a < b <= c != d is e is not f in g not in h == i > j >= k
(a < b) < c
a and b or c and (d or e)
(a or b) or (c or d) or e
a or b or c or d or e or f or g or h or i or j or k or l or m or n or o or p
a | b ^ c & d << e >> f + g - h * i @ j / k % l // m ** n
await a ** b
(await a) ** (await b)
yield
x = yield a
yield from a
(yield from a) + (await b)
f'a{b!r:>{c}}d{{'
f"{a['b']}" f'{x:{y}}' 'z'
f'{ {1: 2} }{ {a for b in c} }'
f'''a\\n{b}'"'''
f'{"a" if b else "c"}'
f'{lambda: 1}'
f'{(lambda x: 1)}{a, b}{(yield)}{*a,}'
t'a{b!s:c}d'
t'{ {1} }{a=}'
t'{f"{x}"}{"y"}'
f'{f"{f'{x}'}"}'
f'{x:%H:%M"{y}"}'
rf'\\\\{a}'
f''
'a' 'b'; b'c'; u'd'; ...; None; 1e999; 1e999j; -0.0; 1.5e300
'''a\\nb'''
"\\t\\\\\\x00é\\u200b"
'"' "'"
x = 1 # type: int
for a in b: # type: int\\n    pass
def f(a): # type: (int) -> str\\n    pass
with a as b: # type: int\\n    pass
x = 1 # type: ignore[abc]
x = 1; y = 2 # type: ignore
global a
"""
SNIPPETS = [s.replace("\\n", "\n").replace("\\\\", "\\") for s in "\x00".join(SNIPPETS.splitlines()).split("\x00")]
SNIPPETS = "\n".join(SNIPPETS)


def split_snippets():
    out, cur = [], ""
    for line in SNIPPETS.splitlines():
        if cur and not line.startswith((" ", "except", "else", "elif", "finally")) and not cur.rstrip().split("\n")[-1].startswith("@"):
            out.append(cur)
            cur = ""
        cur += line + "\n"
    return out + [cur]


SNIPPETS = split_snippets()
BAD = [s for s in SNIPPETS if not s.startswith(("return", "nonlocal", "yield"))]


def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


EXTRA = ("type_params", "type_comment", "lineno", "kind")


def enc(v, ids):
    if v is None or type(v) is bool:
        return v
    t = type(v)
    if v is ...:
        return {"dots": True}
    if t is int:
        return {"i": hex(v) and big(v)}
    if t is float:
        return {"d": bits(v)}
    if t is complex:
        return {"z": [bits(v.real), bits(v.imag)]}
    if t is str:
        return {"s": [ord(c) for c in v]}
    if t is bytes:
        return {"b": list(v)}
    if t is list:
        return [enc(x, ids) for x in v]
    if t is tuple:
        return {"t": [enc(x, ids) for x in v]}
    assert isinstance(v, ast.AST), v
    names = dict.fromkeys(v._fields + EXTRA)
    return {"n": ids.setdefault(id(v), len(ids)), "c": t.__name__, "f": list(v._fields),
            "a": [[k, enc(getattr(v, k), ids)] for k in names if hasattr(v, k)]}


def big(i):
    old = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        return str(i)
    finally:
        sys.set_int_max_str_digits(old)


def enc_out(v, ids):
    if isinstance(v, ast.AST):
        return {"n": ids[id(v)]}
    if type(v) in (list, tuple):
        r = [enc_out(x, ids) for x in v]
        return r if type(v) is list else {"t": r}
    return enc(v, ids)


def scalar(rng):
    return rng.choice([None, None, True, False, 0, 1, -1, 2, 114, 97, 10 ** 9 * 10 ** 9, "", "a", "a b", "{x", "é'\"\n", "\\", 0.0, 2.5, float("inf"),
                       1j, b"a", ..., [], (), [None], ("a",), [1, "b"], (1, 2, 3), ("x", (1,)), "inf", ["a"], "u"])


def nodes_of(t):
    seen, out = set(), []
    todo = [t]
    while todo:
        n = todo.pop()
        if id(n) in seen:
            continue
        seen.add(id(n))
        out.append(n)
        for k in n._fields + EXTRA:
            v = getattr(n, k, None)
            todo += [x for x in (v if type(v) in (list, tuple) else [v]) if isinstance(x, ast.AST)]
    return out


class Ellipsis_(ast.AST):
    pass


Ellipsis_.__name__ = "Ellipsis"


def donor(rng, ns, target):
    if rng.random() < 0.05:
        return Ellipsis_()
    for _ in range(5):
        d = rng.choice(ns)
        if target not in nodes_of(d):
            return d
    return ast.Name("fresh", ast.Load())


def mutate(t, rng):
    ns = nodes_of(t)
    for _ in range(rng.choice([1, 1, 1, 2, 3])):
        n = rng.choice(ns)
        names = [k for k in n._fields + ("lineno", "type_comment") if k in n.__dict__]
        if not names:
            continue
        k, r = rng.choice(names), rng.random()
        v = getattr(n, k)
        if r < 0.2:
            delattr(n, k)
        elif type(v) is list and v and r < 0.7:
            v = list(v)
            i, r = rng.randrange(len(v)), rng.random()
            if r < 0.3:
                del v[i]
            elif r < 0.5:
                v[i] = scalar(rng)
            elif r < 0.7:
                v.insert(i, donor(rng, ns, n))
            elif r < 0.85:
                v = tuple(v)
            else:
                v = v[:1]
            setattr(n, k, v)
        elif type(v) is str and r < 0.5:
            setattr(n, k, rng.choice(["", "x", "x y", "{", "é", "\\'\"\n", "'''\"\"\"", "\ud800", "a\nb", "u"]))
        elif r < 0.7:
            setattr(n, k, scalar(rng))
        elif r < 0.85:
            setattr(n, k, donor(rng, ns, n))
        else:
            setattr(n, k, [donor(rng, ns, n) for _ in range(rng.randint(0, 2))])


def gen_case(rng):
    r = rng.random()
    if r < 0.55:
        s = rng.choice(SNIPPETS)
        if rng.random() < 0.2:
            s += rng.choice(SNIPPETS)
    elif r < 0.6:
        s = rng.choice(PG.UNP_EDGE)
    elif r < 0.75:
        s = PG.gen_source(rng)
    elif r < 0.995:
        s = rng.choice(PG.CORPUS)
    else:
        s = rng.choice(PG.LIBFILES).read_text(encoding="utf-8", errors="replace")
    mode = rng.choice(["exec", "exec", "exec", "exec", "eval", "single", "func_type"])
    if mode == "func_type":
        s = rng.choice(["() -> int", "(a, *b, **c) -> d | e", "(int) -> (yield)", s])
    try:
        t = ast.parse(s, mode=mode, type_comments=rng.random() < 0.5)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    if rng.random() < 0.65:
        mutate(t, rng)
    r = rng.random()
    if r < 0.15:
        t = rng.choice(nodes_of(t))
    elif r < 0.17:
        t = [t, scalar(rng), t]
    elif r < 0.18:
        t = scalar(rng)
    ids = {}
    return {"mod": "pygrammar", "fn": "unpvis", "v": enc(t, ids), "_t": (t, ids)}


def run_c(c):
    """The outcome of the unparser, or None if the tree does not reach it."""
    m = ast.fix_missing_locations(ast.Module([ast.AnnAssign(ast.Name("x", ast.Store()), c["_t"][0], None, 1)], []))
    try:
        ns = {}
        exec(compile(m, "x", "exec", flags=__future__.annotations.compiler_flag), ns)
        return {"out": {"ok": [ord(x) for x in ns["__annotations__"]["x"]]}}
    except (SystemError, TypeError, ValueError) as e:
        if type(e) is SystemError or str(e).startswith(("must be str, not", "Exceeds the limit")):
            return {"out": {"exc": type(e).__name__, "msg": str(e)}}
    except (SyntaxError, RecursionError, AttributeError):
        pass


OPS = [ast.And, ast.Or, ast.Add, ast.Sub, ast.Mult, ast.MatMult, ast.Div, ast.Mod, ast.Pow, ast.LShift, ast.RShift, ast.BitOr,
       ast.BitXor, ast.BitAnd, ast.FloorDiv, ast.Invert, ast.Not, ast.UAdd, ast.USub, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt,
       ast.GtE, ast.Is, ast.IsNot, ast.In, ast.NotIn]
LOAD = [ast.Load()]


def loads(t):
    """Every context that is not a `Load` where one is asked for."""
    for n in nodes_of(t):
        if isinstance(n, (ast.Name, ast.Attribute, ast.Subscript, ast.List, ast.Tuple, ast.Starred)):
            n.ctx = LOAD[0]
    for n in nodes_of(t):
        if isinstance(n, ast.comprehension) and isinstance(n.target, ast.AST):
            stores(n.target)
        if isinstance(n, ast.NamedExpr):
            stores(n.target)


def stores(n):
    if isinstance(n, (ast.Name, ast.Attribute, ast.Subscript, ast.List, ast.Tuple, ast.Starred)):
        n.ctx = ast.Store()
    for x in getattr(n, "elts", []) if isinstance(n, (ast.List, ast.Tuple)) else [n.value] if isinstance(n, ast.Starred) else []:
        stores(x)


def mutate_c(t, rng):
    """A change that the validator mostly lets through."""
    ns = [n for n in nodes_of(t) if isinstance(n, ast.expr)]
    for _ in range(rng.choice([1, 1, 2, 4])):
        n = rng.choice(ns)
        names = [k for k in n._fields if k != "ctx"]
        if isinstance(n, ast.Constant):
            n.value, n.kind = scalar_c(rng), rng.choice([None, None, "u", b"u"])
        elif isinstance(n, (ast.JoinedStr, ast.TemplateStr)) and rng.random() < 0.5:
            n.values.insert(rng.randint(0, len(n.values)), rng.choice([ast.Constant(scalar_c(rng)), ast.Constant("{a}\n'\"{"), donor(rng, ns, n),
                ast.Interpolation(donor(rng, ns, n), rng.choice(["{", "a", "", None, 5, b"{", "{1: 2}"]), rng.choice([-1, 114, 115, 97, 7, 0, -9]))]))
        elif isinstance(n, (ast.FormattedValue, ast.Interpolation)) and rng.random() < 0.5:
            n.conversion = rng.choice([-1, 114, 115, 97, 7, 0, -9])
        elif names:
            k = rng.choice(names)
            v = getattr(n, k, None)
            if isinstance(v, ast.expr) or v is None:
                setattr(n, k, donor(rng, ns, n))
            elif type(v) is list and v and isinstance(v[0], ast.expr):
                v = list(v)
                if rng.random() < 0.4:
                    v.append(donor(rng, ns, n))
                elif rng.random() < 0.5:
                    v[rng.randrange(len(v))] = donor(rng, ns, n)
                else:
                    v.pop()
                setattr(n, k, v)
            elif isinstance(v, (ast.operator, ast.unaryop, ast.boolop)):
                setattr(n, k, rng.choice([o for o in OPS if issubclass(o, type(v).__mro__[1])])())
    loads(t)


def scalar_c(rng):
    return rng.choice([None, True, 0, 1, -1, 10 ** 30, "", "a", "{x}", "é'\"\n", 0.0, 2.5, -0.0, float("inf"), float("-inf"), float("nan"), 1j,
                       complex(float("inf"), 1), complex(0, float("nan")), b"a", ..., (), (None,), (1, (2.5, "b"), ()), ((float("inf"),), ...),
                       1e300 * 10 ** 9])


def gen_case_c(rng):
    r = rng.random()
    if r < 0.6:
        s = rng.choice(SNIPPETS)
    elif r < 0.7:
        s = rng.choice(PG.UNP_EDGE)
    elif r < 0.9:
        s = PG.gen_source(rng)
    else:
        s = rng.choice(PG.CORPUS)
    try:
        t = ast.parse(s)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    es = [n for n in ast.walk(t) if isinstance(n, ast.expr)]
    if not es:
        return None
    t = rng.choice(es[:3] + [rng.choice(es)])
    if rng.random() < 0.6:
        mutate_c(t, rng)
    else:
        loads(t)
    ids = {}
    return {"mod": "pygrammar", "fn": "unpcvis", "v": enc(t, ids), "_t": (t, ids)}


def run_python(c):
    t, ids = c["_t"]
    u = Unparser()
    try:
        out = {"ok": [ord(x) for x in u.visit(t)]}
    except Exception as e:
        out = {"exc": type(e).__name__, "msg": str(e)}
    return {"out": out, "src": [enc_out(x, ids) for x in u._source], "ind": u._indent, "star": u._in_try_star, "inter": u._in_interactive,
            "ign": [[enc_out(k, ids), [ord(x) for x in v]] for k, v in u._type_ignores.items()],
            "prec": [[enc_out(k, ids), int(v)] for k, v in u._precedences.items()]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--part", choices=["py", "c"], default="py")
    args = ap.parse_args()
    rng = random.Random(args.seed)
    good = outside = excs = bad = 0
    kinds = {}
    for i in range(0, args.cases, 1000):  # in batches: whole library files make large trees
        part = []
        while len(part) < min(1000, args.cases - i):
            c = gen_case(rng) if args.part == "py" else gen_case_c(rng)
            if c is not None and (args.part == "py" or run_c(c) is not None):
                part.append(c)
        for c, lean in zip(part, common.run_lean([{k: v for k, v in c.items() if k != "_t"} for c in part])):
            lean = lean.get("ok", lean)
            if lean.get("out", {}).get("outside"):
                outside += 1
                continue
            py = run_python(c) if args.part == "py" else run_c(c)
            for n in nodes_of(c["_t"][0]) if isinstance(c["_t"][0], ast.AST) else []:
                kinds[type(n).__name__] = kinds.get(type(n).__name__, 0) + 1
            excs += "exc" in py["out"]
            out = lean.get("out", {})
            if out.get("msg", "").startswith("~") and py["out"].get("msg", "").startswith(out["msg"][1:]):
                out["msg"] = py["out"]["msg"]  # the end of the message is the repr of a node
            if py == lean:
                good += 1
            elif (bad := bad + 1) <= 20:
                keys = [k for k in py if py[k] != lean.get(k)]
                print(f"MISMATCH {json.dumps(c['v'])[:1500]}", *(f"  {k}: python {py[k]}\n     lean {lean.get(k)}" for k in keys[:2]), sep="\n",
                      file=sys.stderr)
    n = args.cases - outside
    print(f"node classes {len(kinds)}, rarest {sorted((v, k) for k, v in kinds.items())[:6]}")
    print(f"python {sys.version.split()[0]}: {good}/{n} agree, {excs} exceptions, {outside} outside the world")
    sys.exit(good != n)


if __name__ == "__main__":
    main()
