"""Differential test of _signature_strip_non_python_syntax and _signature_fromstr of Lib/inspect.py against lean/PyLean/CoreLibs/InspectMod/FromStr2.lean.

Usage: python3 difftest/corelibs_inspect_fromstr_diff.py [--cases N] [--seed S]

The case holds what tokenize, ast.parse, eval and ast.literal_eval answer; the program that is parsed, the rewritten trees and the sums are worked out here again, so that another text or tree has no answer in the model.
"""

import ast
import inspect
import sys
import tokenize
import types

import common

LOG = []


class Weird:
    def __getattr__(self, n):
        if n.startswith("_"):
            raise AttributeError(n)
        raise {"val": ValueError, "name": NameError}.get(n, AttributeError)(n)

    def __repr__(self):
        return "weird"


class Sub(inspect.Signature):
    pass


MOD = types.ModuleType("fromstr_mod")
MOD.__dict__.update(A=1, B="x", F=1.5, N=None, T=True, O=object, W=Weird(), Y=b"q", L=[1], S=types.SimpleNamespace(z=7, y=types.SimpleNamespace(k="deep")))
OTHER = types.ModuleType("fromstr_other")
OTHER.__dict__.update(A=5, Q=9)
MODS = {"fromstr_mod": MOD, "fromstr_other": OTHER}
sys.modules.update(MODS)
sys.modules["fromstr_none"] = None
sys.modules["B"] = "a module that is a str"
CLS = {3: inspect.Signature, 8: Sub}
NAMES = {"fromstr_mod": 30, "fromstr_other": 31, "fromstr_none": 32, "fromstr_absent": 33, "": 34}
DEFAULTS = ["1", "'a'", "None", "True", "-1", "A", "B", "F", "N", "T", "O", "W", "Y", "L", "S.z", "S.y.k", "S.no", "W.val", "W.name", "Q", "nosuch", "fromstr_other.Q", "fromstr_mod.A", "sys.maxsize", "sys", "A+1", "A + A", "A|2", "A-1", "B+'y'", "B+1", "'a'|A", "A*2",
            "(1, 2)", "(A, B)", "[]", "[A]", "{}", "{A: 1}", "{[]: 1}", "{1, 2}", "set()", "f(1)", "f(A)", "(1).real", "f().x", "x[0]", "A < 2", "-A", "+A", "not A", "1+2", "1+2j", "A+(1, 2)", "(A+1)-1", "A+nosuch", "nosuch*2", "lambda: 1", "lambda q: q", "(lambda: A)", "...", "b'z'", "1.5", "A if A else 2", "f'{A}'", "<no value>", "(y := 1)", "[q for q in A]"]


class Obj:
    def __init__(self, n, attrs):
        object.__setattr__(self, "_a", (n, attrs))

    def __getattribute__(self, n):
        k, attrs = object.__getattribute__(self, "_a")
        LOG.append(f"get {k} {n}")
        if n in attrs:
            v = attrs[n]
            if issubclass(type(v), Exception):
                raise v
            return v
        raise AttributeError(n)

    def __repr__(self):
        k = object.__getattribute__(self, "_a")[0]
        LOG.append(f"repr {k}")
        return f"<{k}>"


class Values:
    """Numbers for the values; two that are equal in type and repr are one."""

    def __init__(self):
        self.of = {}

    def __call__(self, v):
        return self.of.setdefault((type(v), repr(v)), (len(self.of) + 100, v))[0]


def exc(e):
    return [type(e).__name__, "" if type(e) is AttributeError else str(e)]


def answer(num, f):
    try:
        return num(f())
    except Exception as e:
        return exc(e)


SIMPLE = (str, int, float, bytes, bool, type(None))
KINDS = {}


class Work:
    """All that the model may ask about a tree."""

    def __init__(self, num, mod):
        self.num, self.mod, self.ev, self.ops, self.lits = num, mod, {}, {}, {}

    def value(self, s):
        d = {} if self.mod is None else self.mod.__dict__
        m = {None: 0, MOD: 20, OTHER: 21}[self.mod]
        self.ev[f"{m} {s}"] = answer(self.num, lambda: eval(s, dict(d)))
        self.ev[f"sys {s}"] = answer(self.num, lambda: eval(s, sys.modules.copy()))
        for k in (f"{m} {s}", f"sys {s}"):
            r = self.ev[k]
            if type(r) is int:
                v = next(v for n, v in self.num.of.values() if n == r)
                return ast.Constant(v) if isinstance(v, SIMPLE) else None
            if r[0] != "NameError":
                return None
        return None

    def dotted(self, n):
        if isinstance(n, ast.Name):
            return n.id
        if isinstance(n, ast.Attribute):
            s = self.dotted(n.value)
            return s and s + "." + n.attr

    def rewrite(self, n):
        """The rewritten tree, or None where it is an exception."""
        if isinstance(n, ast.Name):
            return self.value(n.id) if isinstance(n.ctx, ast.Load) else None
        if isinstance(n, ast.Attribute):
            s = self.dotted(n)
            return s and self.value(s)
        if isinstance(n, ast.BinOp):
            a = self.rewrite(n.left)
            b = a and self.rewrite(n.right)
            if not b or not isinstance(a, ast.Constant) or not isinstance(b, ast.Constant):
                return None
            op = type(n.op).__name__
            f = {"Add": lambda: a.value + b.value, "Sub": lambda: a.value - b.value, "BitOr": lambda: a.value | b.value}.get(op)
            if f is None:
                return None
            r = self.ops[f"{op} {self.num(a.value)} {self.num(b.value)}"] = answer(self.num, f)
            return ast.Constant(f()) if type(r) is int else None
        if isinstance(n, ast.Constant):
            return n
        new = {}
        for f, v in ast.iter_fields(n):
            if isinstance(v, list):
                v = [self.rewrite(x) if isinstance(x, ast.AST) else x for x in v]
                if None in [x for x, o in zip(v, getattr(n, f)) if o is not None]:
                    return None
            elif isinstance(v, ast.AST):
                v = self.rewrite(v)
                if v is None:
                    return None
            new[f] = v
        return type(n)(**new)

    def tree(self, n, key=False):
        """The tree for the model, or its key. Other nodes have a number for their class and all their fields that are no nodes."""
        if isinstance(n, ast.Constant):
            v = self.num(n.value)
            return f"c{v}" if key else ["c", v]
        if isinstance(n, ast.Name):
            return "n" if key else ["n", n.id, isinstance(n.ctx, ast.Load)]
        if isinstance(n, ast.Attribute):
            return "a" if key else ["a", self.tree(n.value), n.attr]
        if isinstance(n, ast.BinOp):
            return "b" if key else ["b", self.tree(n.left), type(n.op).__name__, self.tree(n.right)]
        rest = repr([type(n).__name__] + [(f, len(v) if isinstance(v, list) else v) for f, v in ast.iter_fields(n) if not isinstance(v, ast.AST)])
        k = KINDS.setdefault(rest, len(KINDS) + 1)
        cs = [self.tree(c, key) for c in ast.iter_child_nodes(n)]
        return f"({k}" + "".join(" " + c for c in cs) + ")" if key else ["k", k, *cs]

    def default(self, n):
        t = self.tree(n)
        r = self.rewrite(n)
        if r is not None:
            self.lits[self.tree(r, True)] = answer(self.num, lambda: ast.literal_eval(r))
        return t


def tokens(sig):
    lines, toks = [l for l in sig.split("\n") if l], []
    try:
        for t in tokenize.tokenize(iter([l.encode("ascii") for l in lines]).__next__):
            toks.append(["e" if t.type == tokenize.ENCODING else "o" if t.type == tokenize.OP else "x", t.string])
        return lines, toks, None
    except UnicodeEncodeError:
        return lines, [], None
    except Exception as e:
        return lines, toks, exc(e)


def program(toks):
    text = "".join(", " if s == "," else "" if (k, s) == ("o", "$") else s for k, s in toks[1:])
    return "def foo" + text.strip().replace("\n", "") + ": pass"


def world(c):
    a = {k: v for k, v in c["real"].items()}
    val = lambda v: {"none": None, "mod": MOD, "obj": 5, "raise": KeyError("k")}[v[1:]] if v and v[0] == "!" else v
    oc = Obj(11, {k: val(v) for k, v in c["realc"].items()})
    at = {k: oc if k == "__objclass__" and v == "!class" else val(v) for k, v in a.items()}
    return Obj(10, at)


def run(c):
    LOG.clear()
    try:
        if c["what"] == "strip":
            r = list(inspect._signature_strip_non_python_syntax(c["sig"]))
        else:
            s = inspect._signature_fromstr(CLS[c["cls"]], world(c), c["sig"], *([] if c["skip"] and len(c["sig"]) % 2 else [c["skip"]]))
            num = {(t, x): n for t, x, n in c["_numbers"]}
            assert s.return_annotation is inspect._empty
            r = [{v: k for k, v in CLS.items()}[type(s)], [[p.name, int(p.kind), None if p.default is inspect._empty else num[type(p.default).__name__, repr(p.default)], None] for p in s.parameters.values()]]
            assert all(p.annotation is inspect._empty for p in s.parameters.values())
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": "~" if type(e) is UnicodeEncodeError else "" if type(e) is AttributeError else str(e)}
    return {"ok": {"r": r, "log": list(LOG)}}


def text(rng):
    ps, names, seen = [], rng.sample(["a", "b", "c", "d", "e", "self", "module"], 6), False
    d = lambda: rng.choice(["", "=", " = "][1:]) + rng.choice(DEFAULTS)
    first = rng.choice(["", "$", "$", "$", "$ "])
    n = rng.randint(0, 5)
    slash, star, had = rng.choice([None, 1, 2, n]), rng.choice([None, None, 1, 2]), False
    for i in range(n):
        if i == slash:
            ps.append("/")
        if i == star:
            ps.append(rng.choice(["*", "*args", "$*args" if rng.random() < .1 else "*"]))
        q = rng.random() < (.8 if had else .35)
        had = had or q
        ps.append((first if i == 0 else "$" if rng.random() < .03 else "") + names[i] + (": int" if rng.random() < .02 else "") + (d() if q else ""))
    if rng.random() < .2:
        ps.append("**kw")
    s = "(" + rng.choice([", ", ",", ",\n", " ,  "]).join(ps) + rng.choice(["", "", "", ","]) + ")"
    r = rng.random()
    if r < .1:
        i = rng.randrange(len(s) + 1)
        s = s[:i] + rng.choice(["\n", " ", "é", "(", ")", "'", "$", ",", "#", "\\", "\t", "!", "?", "\0", "\n\n", "/"]) + s[i:]
    elif r < .13:
        s = rng.choice(["", "\n", "()", "$", "()$", "($)", "($a, $b)", "(a) -> int", "\n(a)\n", "  (a)", "('$')", "(a='$', $b)", "($)()", "(a", "x", "(): pass #", "($/)"])
    return s


def gen(rng):
    sig = text(rng)
    lines, toks, e = tokens(sig)
    c = {"mod": "corelibs", "fn": "inspect.fromstr", "what": "strip" if rng.random() < .15 else "sig", "sig": sig, "lines": lines, "toks": toks, "tokexc": e, "cls": rng.choice([3, 8]), "skip": rng.random() < .6}
    if c["what"] == "strip":
        return c
    if not sig:
        toks = [["e", ""]]
    m = lambda: rng.choice(["fromstr_mod"] * 5 + ["fromstr_other", "fromstr_none", "fromstr_absent", "", "!none", "!raise"])
    a, oc = {}, {}
    if rng.random() < .75:
        a["__module__"] = m()
    if rng.random() < .6:
        a["__objclass__"] = rng.choice(["!class", "!class", "!class", "!none"])
    if rng.random() < .8:
        oc["__module__"] = m()
    if rng.random() < .7:
        a["__self__"] = rng.choice(["!mod", "!obj", "!none", "!raise"])
    num = Values()
    n = lambda k, v: ["KeyError", "'k'"] if v == "!raise" else {"!none": 0, "!mod": 20, "!obj": 35, "!class": 11}.get(v, NAMES.get(v))
    attrs = [[f"10 {k}", n(k, v)] for k, v in a.items()] + [[f"11 {k}", n(k, v)] for k, v in oc.items()] + [["module 30", 20], ["module 31", 21], ["module 32", 0], ["module 33", 0]]
    name = a.get("__module__")
    if name in (None, "", "!none"):
        name = oc.get("__module__") if a.get("__objclass__") == "!class" else None
    w = Work(num, MODS.get(name))
    prog = program(toks)
    try:
        f = ast.parse(prog).body[0].args
        arg = lambda x: x and [x.arg, x.annotation is not None]
        tree = {"posonly": list(map(arg, f.posonlyargs)), "args": list(map(arg, f.args)), "defaults": list(map(w.default, f.defaults)), "vararg": arg(f.vararg), "kwonly": list(map(arg, f.kwonlyargs)), "kwdefaults": [x and w.default(x) for x in f.kw_defaults], "kwarg": arg(f.kwarg)}
    except Exception as x:
        tree = exc(x)
    L = lambda d: list(map(list, d.items()))
    return c | {"program": prog, "tree": tree, "eval": L(w.ev), "ops": L(w.ops), "lits": L(w.lits), "simple": [k for k, v in num.of.values() if isinstance(v, SIMPLE)], "attrs": attrs, "falsy": [0, 34],
                "real": a, "realc": oc, "_numbers": [[t.__name__, r, k] for (t, r), (k, _) in num.of.items()]}


if __name__ == "__main__":
    common.main(gen, run)
