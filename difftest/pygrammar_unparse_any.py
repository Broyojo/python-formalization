"""`ast.unparse`, `Unparser._write_constant` and `Unparser._write_ftstring_inner` on scripted objects (scripted.py), against
lean/PyLean/PyGrammar/Unparse/AnyObj.lean; the text of real constants and `ast._pad_whitespace` against AnyLaw.lean; and
annotations with f-strings, broken ones too, against `append_joinedstr` of CUnparse.lean."""

import __future__
import ast
import math
import struct
import sys

import common
import pygrammar_diff as PG
import scripted as X
from _ast_unparse import Unparser
from scripted import G, I, T, dec, g_raise, g_val, step

X.EXC["NameError"] = NameError
X.CLASSES.update(float=float, complex=complex, JoinedStr=ast.JoinedStr, Constant=ast.Constant, FormattedValue=ast.FormattedValue,
                 Interpolation=ast.Interpolation)
X.Base.__repr__ = lambda self: step("repr", self)


def call(self, *args, **kw):
    return step("call", self, *args, *(x for k, v in kw.items() for x in (G(k), v)))


X.Ext2.__call__ = X.G.__call__ = call


class Module:
    """`_ast_unparse` in `sys.modules`."""

    def __getattribute__(self, k):
        if k.startswith("__"):
            raise AttributeError(k)
        v = step("import", G("_ast_unparse"), G(k))
        X.ST.log.append([{"g": "global"}, X.enc(v)])
        return v


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(n):
    return struct.unpack("<d", struct.pack("<Q", n))[0]


FLOATS = [0.0, -0.0, 1.0, 0.1, 1e16, 1e15, 1e-4, 1e-5, 5e-324, 1.7976931348623157e308, math.inf, -math.inf, math.nan, -math.nan, 2.5, 1e22,
          123456789012345680.0, -1e100]


def g_float(rng):
    r = rng.random()
    if r < 0.6:
        return bits(rng.choice(FLOATS))
    return rng.getrandbits(64) if r < 0.8 else bits(rng.randint(-10 ** 6, 10 ** 6) / rng.choice([1, 8, 100]))


CH = ["a", "{", "}", "\\", "'", '"', "\n", "\t", "\f", "i", "n", "f", "é", "\ud800", "\x00", "\r", "\U0001f600", " "]


def g_text(rng):
    return X.cps("".join(rng.choice(CH) for _ in range(rng.randint(0, 8))))


def gen_const(rng, c):
    k = rng.choice(["none", "bool", "ellipsis", "int", "float", "float", "complex", "complex", "str", "str", "bytes"])
    v = {"none": lambda: None, "ellipsis": lambda: None, "bool": lambda: rng.random() < 0.5,
         "int": lambda: X.big(str, rng.choice([0, 7, -1, 2 ** 63, 10 ** 30, -10 ** 4299, 10 ** 4300, 10 ** 4300 - 1])),
         "float": lambda: g_float(rng), "complex": lambda: [g_float(rng), g_float(rng)], "str": lambda: g_text(rng),
         "bytes": lambda: [rng.choice([0, 9, 10, 13, 34, 39, 65, 92, 127, 255]) for _ in range(rng.randint(0, 5))]}[k]()
    c["c"] = [k, v]


def plain(rng):
    """No value whose `repr` needs the `repr` of its items."""
    while True:
        v = g_val(rng)
        if type(v) is not dict or not {"t", "l"} & set(v):
            return v


def ok_of(rng, p):
    return lambda v: {"ret": v} if rng.random() < p else g_raise(rng)


def text(rng):
    return T(rng.choice(["inf", "-inf", "nan", "infnan", "(inf+nanj)", "a", "", "{'}\"", "\\{\n", "nnan", "iinf"]))


def gen_constant(rng, c):
    ok = ok_of(rng, 1 if rng.random() < 0.6 else 0.9)
    v = {"e": rng.choice([1, 2, 100, 200])} if rng.random() < 0.75 else plain(rng)
    tape = []
    if type(v) is dict and "e" in v:
        k = rng.choice(["float", "complex", "str"])
        tape += [ok({"g": k})] if k == "float" else [ok({"g": "int"}), ok({"g": k})]
    tape.append(ok(rng.choice([{"e": 3}] * 9 + [None])))
    if type(v) is dict and "e" in v:
        tape.append(ok(text(rng) if rng.random() < 0.95 else plain(rng)))
    tape.append(ok(plain(rng)))
    c.update(v=v, tape=tape)


def gen_inner(rng, c):
    p = 1 if rng.random() < 0.6 else 0.9
    ok = ok_of(rng, p)
    spec = rng.choice([True, False, True, False, {"e": 5}, None, I(1)])
    v = {"e": rng.choice([1, 2, 100, 200])} if rng.random() < 0.95 else plain(rng)
    k = rng.choice(["JoinedStr", "JoinedStr", "Constant", "Constant", "FormattedValue", "Interpolation", "Name"])
    tape = []
    for q in ["JoinedStr", "Constant"]:
        tape.append(ok({"g": q} if q == k else rng.choice([{"g": "Name"}, None])))
        if q == k:
            break
    if k == "JoinedStr":
        vs = [plain(rng) for _ in range(rng.randint(0, 3))]
        if rng.random() < 0.6:
            tape.append(ok({rng.choice("tl"): vs}))
            for _ in vs:
                tape += [ok({"e": 6}), ok(plain(rng))]
        else:
            tape += [ok(rng.choice([{"e": 7}, plain(rng)])), ok({"e": 8})]
            for x in vs:
                tape += [ok(x), ok({"e": 6}), ok(plain(rng))]
            tape.append({"stop": None})
    else:
        if k == "Constant":
            t = text(rng)
            if rng.random() < 0.7:
                tape += [ok(t), ok(t if rng.random() < 0.9 else rng.choice([{"b": [97]}, None, I(3)]))]
                if spec == {"e": 5}:
                    tape.append(ok(rng.random() < 0.5))
                tape += [ok({"e": 6}), ok(plain(rng))]
                c.update(v=v, spec=spec, tape=tape)
                return
            if rng.random() < 0.5:  # a scripted text
                tape += [ok({"e": 9}), ok({"g": "str"}), ok({"e": 9})]
                tape += [ok(rng.choice([{"e": 9}] * 9 + [T("a'{")])) for _ in range(4)]
                if spec == {"e": 5}:
                    tape.append(ok(rng.random() < 0.5))
                tape += [ok({"e": 9}) for _ in range(rng.randint(0, 12))]
                c.update(v=v, spec=spec, tape=tape)
                return
            tape.append(ok(rng.choice([None, I(3), {"b": [97]}])))
        for q in ["FormattedValue", "Interpolation"]:
            tape.append(ok({"g": q} if q == k else None))
            if q == k:
                break
        tape += [ok({"e": 6}), ok(plain(rng))] if k != "Name" and k != "Constant" else [ok(text(rng))]
    c.update(v=v, spec=spec, tape=tape)


def gen_unparse(rng, c):
    init = rng.choice([None, None, {"e": 1}, {"e": 1}, {"e": 200}, {"g": "f"}])
    ok = ok_of(rng, 1 if rng.random() < 0.5 else 0.85)
    ne = {"exc": ["NameError", "x"]}
    tape = []
    if init is not None and init != {"e": 200}:
        tape = [ne if rng.random() < 0.3 else ok({"e": 2})]
    if init is None or tape[:1] == [ne]:
        a = ok(rng.choice([{"e": 3}] * 5 + [{"e": 200}, {"g": "f"}]))
        if a.get("exc", [""])[0] == "AttributeError":  # `from m import x` turns it into an ImportError
            a = ne
        tape += [a, ne if rng.random() < 0.1 else ok({"e": 2})]
    tape += [ok({"e": 4}), ok(g_val(rng))]
    if any(a.get("exc", [""])[0] == "AttributeError" for a in tape):
        tape = [ne if a.get("exc", [""])[0] == "AttributeError" else a for a in tape]
    c.update(init=init, v=g_val(rng), tape=tape)


def gen_joined(rng):
    """An f-string of an annotation, as a tree; `append_joinedstr` gets a wrong conversion too."""
    def values(depth):
        out = []
        for _ in range(rng.randint(0, 3)):
            r = rng.random()
            if r < 0.55:
                out.append(ast.Constant("".join(map(chr, g_text(rng))).replace("\ud800", "z")))
            elif depth and r < 0.65:
                out.append(ast.JoinedStr(values(depth - 1)))
            else:
                spec = ast.JoinedStr(values(depth - 1)) if depth and rng.random() < 0.5 else None
                out.append(ast.FormattedValue(ast.Name("x", ast.Load()), rng.choice([-1, -1, 97, 114, 115] * 4 + [5]), spec))
        return out
    e = ast.fix_missing_locations(ast.JoinedStr(values(2)))
    m = ast.Module([ast.AnnAssign(ast.Name("x", ast.Store()), e, None, 1)], [])
    try:
        ns = {}
        exec(compile(ast.fix_missing_locations(m), "x", "exec", __future__.annotations.compiler_flag), ns)
        r = {"ok": X.cps(ns["__annotations__"]["x"])}
    except SystemError as err:
        r = {"exc": "SystemError", "msg": str(err)}
    return {"mod": "pygrammar", "fn": "unparse.c", "tree": PG.enc(e), "_r": r}


def gen_case(rng):
    fn = rng.choice(["pad", "const", "text", "constant", "constant", "inner", "inner", "inner", "unparse", "joined"])
    if fn == "joined":
        return gen_joined(rng)
    c = {"mod": "pygrammar", "fn": "unpany." + fn, "lim": 4300, "init": None}
    if fn in ("pad", "text"):
        c.update(s=g_text(rng), spec=rng.random() < 0.5)
    else:
        {"const": gen_const, "constant": gen_constant, "inner": gen_inner, "unparse": gen_unparse}[fn](rng, c)
    return c


def constant(k, v):
    return {"none": lambda: None, "ellipsis": lambda: ..., "bool": lambda: v, "int": lambda: X.big(int, v), "float": lambda: unbits(v),
            "complex": lambda: complex(*map(unbits, v)), "str": lambda: "".join(map(chr, v)), "bytes": lambda: bytes(v)}[k]()


def written(f):
    u = Unparser()
    try:
        assert f(u) is None
    except ValueError as e:
        assert u._source == []
        return {"exc": "ValueError", "msg": str(e)}
    t, = u._source
    return {"ok": X.cps(t)}


def run_unparse(c):
    ast.__dict__.pop("_Unparser", None)
    if c["init"] is not None:
        ast._Unparser = dec(c["init"])
    old, sys.modules["_ast_unparse"] = sys.modules["_ast_unparse"], Module()
    try:
        return X.run(c, lambda: (ast.unparse(dec(c["v"])), getattr(ast, "_Unparser", None)))
    finally:
        sys.modules["_ast_unparse"] = old
        ast.__dict__.pop("_Unparser", None)


def run_python(c):
    fn = c["fn"][7:]
    if c["fn"] == "unparse.c":
        return c["_r"]
    if fn == "pad":
        return {"ok": X.cps(ast._pad_whitespace("".join(map(chr, c["s"]))))}
    if fn == "const":
        return written(lambda u: u._write_constant(constant(*c["c"])))
    if fn == "text":
        node = ast.Constant("".join(map(chr, c["s"])))
        return written(lambda u: u._write_ftstring_inner(node, c["spec"]))
    if fn == "unparse":
        return run_unparse(c)
    if fn == "constant":
        return X.run(c, lambda: Unparser._write_constant(X.Ext(0), dec(c["v"])))
    return X.run(c, lambda: Unparser._write_ftstring_inner(X.Ext(0), dec(c["v"]), dec(c["spec"])))


if __name__ == "__main__":
    common.main(gen_case, run_python)
