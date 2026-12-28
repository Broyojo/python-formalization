"""Difftest of Lib/symtable.py against lean/PyLean/CoreLibs/SymMod/Model.lean.

symbol: a real Symbol with any flags, namespaces and place; every method. calls: a sequence of calls on the objects that one memo gives: the
tables come from the real compiler (of sources made up here) or are objects with the same attributes and any flags, types and children; the
file names are objects that compare by a number, one of them without a hash; warnings.warn, _symtable.symtable are scripted and may raise.
Compared: each answer (objects by the order in which they are made, so that the same object must come again), every object afterwards, the log.
main: symtable.main(args) with scripted stdin, open, compiler and print.

Run: python3 difftest/corelibs_symtable.py --cases 20000 --seed 1
"""

import _symtable
import argparse
import gc
import json
import random
import symtable
import sys
import warnings
from types import SimpleNamespace as NS

import common
from corelibs_pstats import T, fix, wide
from corelibs_trace_files import Told, World, script

text = lambda t: "".join(map(chr, t))
KNOWN = (TypeError, ValueError, AssertionError, OverflowError)


def res(thunk, f=lambda x: x):
    try:
        v = thunk()
    except BaseException as e:
        if isinstance(e, Told):
            return ["ext", e.eid]
        if type(e) is KeyError:
            k, = e.args
            return ["KeyError", T(k)] if type(k) is str else ["KeyError", "obj", k.n]
        if type(e) not in KNOWN:
            raise
        return [type(e).__name__, T(str(e))]
    return ["ok", f(v)]


# ---- symbols

NAMES = ["a", "", "top", "it's", 'q"\'', "\ud800", "é", "x" * 50, "__m", "\n", "None"]
SCOPES = [0, 1, 1, 2, 3, 4, 5, 6, 15, 16, 17]


def flags(rng):
    f = rng.choice(SCOPES) << 12
    for _ in range(rng.choice([0, 1, 1, 2, 3, 6])):
        f |= rng.choice([1, 2, 4, 8, 16, 32, 64, 128, 134, 256, 512, 1024, 2048, 10 ** 4300 if rng.random() < 0.05 else 2, 2 ** 64])
    return f


def symbol_case(rng):
    spaces = rng.choice([None, None, [], [3], [1, 1], [1, 2, 3]])
    c = {"fn": "symbol", "name": T(rng.choice(NAMES)), "flags": flags(rng) if rng.random() < 0.9 else rng.getrandbits(17), "spaces": spaces}
    if rng.random() < 0.8:
        c["top"] = rng.random() < 0.5

    def go():
        kw = {"module_scope": c["top"]} if "top" in c else {}
        given = None if spaces is None else list(spaces)
        s = symtable.Symbol(text(c["name"]), c["flags"], *([] if given is None else [given]), **kw)
        p = vars(s)
        ns = s.get_namespaces()
        assert ns is given if given else ns == ()
        show = None if type(ns) is tuple else ns
        qs = [s.is_referenced, s.is_parameter, s.is_type_parameter, s.is_global, s.is_nonlocal, s.is_declared_global, s.is_local, s.is_annotated, s.is_free, s.is_cell, s.is_free_class, s.is_imported, s.is_assigned,
              s.is_comp_iter, s.is_comp_cell, s.is_namespace]
        before = dict(p)
        r = [[T(p["_Symbol__name"]), p["_Symbol__flags"], p["_Symbol__scope"], show, p["_Symbol__module_scope"]], T(s._scope_str()), [T(f) for f in s._flags_str()], T(repr(s)), T(s.get_name()), [q() for q in qs], show,
             res(s.get_namespace), symtable._get_scope(c["flags"])]
        assert all(type(q()) is bool for q in qs) and vars(s) == before
        return r
    return c, go


# ---- tables

def body(rng, d, kind):
    out, pad = [], "    " * d
    for _ in range(rng.randint(1, 4)):
        n = rng.choice(["f", "g", "top", "x", "__m", "_C__m", "K", "genexpr", "a"])
        r = rng.random()
        tp = rng.choice(["", "", "[T]", "[T: int, *Ts]"])
        if r < 0.3 and d < 4:
            out += [pad + rng.choice(["", "@d\n" + pad, "async "]) .replace("async ", "async ") + f"def {n}{tp}({rng.choice(['', 'self', 'a, *b, c=x, **k', 'a: x'])}):"] + body(rng, d + 1, "f")
        elif r < 0.5 and d < 4:
            out += [pad + f"class {n}{tp}{rng.choice(['', '(x)', '(metaclass=g)'])}:"] + body(rng, d + 1, "c")
        elif r < 0.58 and kind == "f":
            out.append(pad + rng.choice(["global z", "nonlocal_ = 1", "return a", "yield x", "import os.path as y, sys", "z = w"]))
        else:
            out.append(pad + rng.choice([f"{n} = 1", f"{n}: int = 2", "x + y", "import os", "from a import b as __m", f"y = [{n} for i in x if i]", f"y = ({n} for i in x)", f"q = lambda u: u + {n}", f"type {n}2{tp} = x", "del x",
                                         "print(__m)", f"[(lambda: i) for i in {n}]", "(v := 3)", "if x:\n" + pad + "    v: str", "pass"]))
    return out


def real(rng):
    while True:
        src = "\n".join(body(rng, 0, "m"))
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                return _symtable.symtable(src, "f", "exec", module=None)
        except SyntaxError:
            pass


class Fake:
    def __init__(self, *a):
        self.name, self.type, self.id, self.lineno, self.nested, self.symbols, self.children = a


def fake(rng, d=0, proper=False):
    n = rng.choice(["top", "a", "b", "it's", "é", "", "\ud800"])
    kids = [fake(rng, d + 1, proper) for _ in range(rng.choice([0, 1, 2, 3, 4]) if d < 3 and rng.random() < 0.7 / (d + 1) else 0)]
    if kids and rng.random() < 0.2:
        kids.append(rng.choice(kids))  # the same table a second time
    ks = list(dict.fromkeys(rng.choice(["a", "b", "top", "it's", "é", "", "zz", "\ud800"]) for _ in range(rng.randint(0, 6))))
    typ = rng.choice([0, 0, 0, 1, 1, 1, 2, 3, 4, 5, 5, 6] + ([] if proper else [-1, 7, 10 ** 4299, 10 ** 4300, -10 ** 4300]))
    return Fake(n, typ, rng.choice([0, 5, 2 ** 64, -3]), rng.choice([0, 1, 99, 10 ** 30]), rng.choice([0, 0, 1, 2, -1]), {k: flags(rng) for k in ks}, kids)


def dump(t, keys):
    k = keys.setdefault(id(t), len(keys))
    return [k, T(t.name), t.type, t.id, t.lineno, int(t.nested), [[T(a), b] for a, b in t.symbols.items()], [dump(c, keys) for c in t.children]]


def table(rng, proper=False):
    return real(rng) if rng.random() < 0.5 else fake(rng, 0, proper)


def every(t):
    yield t
    for c in t.children:
        yield from every(c)


class File:
    def __init__(self, n, c):
        self.n, self.c = n, c

    def __eq__(self, o):
        return self.n == o.n

    def __hash__(self):
        if self.n == 9 and self.c["badhash"]:
            raise {"TypeError": TypeError, "ValueError": ValueError}[text(self.c["badhash"][0])](text(self.c["badhash"][1]))
        return self.n

    def __format__(self, spec):
        assert spec == ""
        if self.n == 8:
            if self.c["badfmt"]:
                raise ValueError(text(self.c["badfmt"][1]))
            return "eight"
        return f"file{self.n}"


class Key:
    def __init__(self, n):
        self.n = n


class Unhashable:
    __hash__ = None


CACHES = ["_Function__params", "_Function__locals", "_Function__globals", "_Function__nonlocals", "_Function__frees", "_Function__cells", "_Class__methods"]
ORDER = ["params", "locals", "globals", "nonlocals", "frees", "cells"]
QUERY = dict(zip(ORDER, ["get_parameters", "get_locals", "get_globals", "get_nonlocals", "get_frees", "get_cells"]))


def calls_case(rng):
    tops = [table(rng) for _ in range(rng.choice([1, 1, 2]))]
    keys = {}
    dumps = [dump(t, keys) for t in tops]
    pool = list({id(t): t for top in tops for t in every(top)}.values())
    raws = [dump(t, keys) for t in pool] if len(pool) < 12 else dumps
    if raws is dumps:
        pool = tops
    names = sorted({n for t in pool for n in [*t.symbols, *(c.name for c in t.children)]}) + ["nope"]
    ops = []
    for _ in range(rng.randint(2, 14)):
        i = rng.choice([0, 0, 0, 1, 1, 2, 3, 4, 5, 7])
        k = rng.random()
        if not ops or k < 0.2:
            ops.append({"op": "table", "raw": rng.randrange(len(pool)), "file": rng.choice([0, 0, 0, 1, 8, 9])})
        elif k < 0.45:
            ops.append({"op": "look", "i": i, "name": rng.choice([["t", T(rng.choice(names))]] * 8 + [["o", 3], ["b", [T("TypeError"), T("unhashable type: 'Unhashable'")]]])})
        elif k < 0.5:
            ops.append({"op": "symtable", "raw": rng.randrange(len(pool)), "file": rng.choice([0, 1, 9]), "code": rng.randint(0, 5), "mode": rng.randint(0, 3), "module": rng.choice([None, None, 4])})
            if ops[-1]["module"] is None and rng.random() < 0.7:
                ops[-1]["short"] = 1  # the call without module
        elif k < 0.53:
            ops.append({"op": "drop"})
        elif k < 0.58:
            ops.append({"op": "check", "i": i, "name": T(rng.choice(names))})
        elif k < 0.61:
            ops.append({"op": "match", "i": i, "mask": rng.choice([0, 1, 2, 134, 4096])})
        else:
            ops.append({"op": rng.choice(["symbols", "children", "children", "simple", "simple", "methods", "methods", "methods"] + ORDER * 2), "i": i})
    c = script(rng, {"fn": "calls", "raws": raws, "ops": ops, "badhash": rng.choice([None, [T("TypeError"), T("no hash")], [T("ValueError"), T("bad")]]), "badfmt": rng.choice([None, None, [T("ValueError"), T("no text")]])}, 4)

    def go():
        w = World(c)
        objs, syms, seen, done = [], [], {}, [[], []]
        base = 0

        def tab(o):
            if id(o) not in seen:
                seen[id(o)] = len(objs)
                objs.append(o)
            return seen[id(o)]

        def tabs(l):
            assert type(l) is list
            return [tab(o) for o in l]

        def sym(s):
            if id(s) not in seen:
                tabs(list(vars(s)["_Symbol__namespaces"]))
                seen[id(s)] = len(syms)
                syms.append(s)
            return seen[id(s)]

        def show_tab(o):
            v = vars(o)
            assert v.keys() <= {"_table", "_filename", "_symbols", *CACHES}
            own = [v.get(k) for k in CACHES]
            assert all(x is None or type(x) is tuple for x in own)
            return [T(type(o).__name__), keys[id(o._table)], o._filename.n, [[T(k), sym(s)] for k, s in o._symbols.items()], [None if x is None else [T(a) for a in x] for x in own]]

        def show_sym(s):
            v = vars(s)
            n = v["_Symbol__namespaces"]
            return [T(v["_Symbol__name"]), v["_Symbol__flags"], v["_Symbol__scope"], None if n == () else tabs(n), v["_Symbol__module_scope"]]

        def dumped():
            return [done[0] + [show_tab(o) for o in objs[len(done[0]):]], done[1] + [show_sym(s) for s in syms[len(done[1]):]]]

        def simple(o):
            r = [res(lambda: T(repr(o))), res(lambda: T(str(o.get_type()))), o.get_id(), T(o.get_name()), o.get_lineno(), [o.is_optimized(), o.is_nested(), o.has_children()], [T(n) for n in o.get_identifiers()]]
            assert all(type(x) is bool for x in r[5]) and o.get_identifiers() == o._table.symbols.keys()
            try:
                assert type(o.get_type()) is symtable.SymbolTableType
            except (AssertionError, ValueError):
                assert r[1][0] != "ok"
            return r

        def one(op):
            nonlocal base, objs, syms
            f = op["op"]
            if f == "drop":
                done[:] = dumped()
                base = len(objs)
                objs, syms = [None] * len(objs), [None] * len(syms)
                seen.clear()
                gc.collect()
                return None
            if f == "table":
                return res(lambda: symtable._newSymbolTable(pool[op["raw"]], File(op["file"], c)), tab)
            if f == "symtable":
                file = File(op["file"], c)

                def csym(code, name, mode, *, module):
                    assert name is file
                    return w.val(["csym", code, name.n, mode, module], pool[op["raw"]])
                symtable._symtable = NS(**{**vars(_symtable), "symtable": csym})
                kw = {} if "short" in op else {"module": op["module"]}
                try:
                    return res(lambda: symtable.symtable(op["code"], file, op["mode"], **kw), tab)
                finally:
                    symtable._symtable = _symtable
            i = op["i"]
            if i < base or i >= len(objs):
                return "none"
            o = objs[i]
            if f in ["match", *ORDER] and type(o) is not symtable.Function or f == "methods" and type(o) is not symtable.Class:
                return "none"
            names = lambda l: [T(n) for n in l]
            if f == "look":
                k, v = op["name"]
                return res(lambda: o.lookup(text(v) if k == "t" else Key(v) if k == "o" else Unhashable()), sym)
            if f == "symbols":
                return res(o.get_symbols, lambda l: [sym(s) for s in l])
            if f == "children":
                return res(o.get_children, tabs)
            if f == "check":
                return res(lambda: o._SymbolTable__check_children(text(op["name"])), tabs)
            if f == "simple":
                return simple(o)
            if f == "match":
                return res(lambda: o._Function__idents_matching(lambda x: x & op["mask"]), names)
            if f == "methods":
                old = warnings.warn
                warnings.warn = lambda m, cat, stacklevel: w.val(["warn", T(m), T(cat.__name__), stacklevel])
                try:
                    return res(o.get_methods, names)
                finally:
                    warnings.warn = old
            return res(getattr(o, QUERY[f]), names)
        old = symtable._newSymbolTable
        symtable._newSymbolTable = symtable.SymbolTableFactory()
        try:
            out = [one(op) for op in ops]
            return [out, dumped(), w.log]
        finally:
            symtable._newSymbolTable = old
    return c, go


# ---- main

def main_case(rng):
    args = [rng.choice(["-", "a.py", "it's", "", "--help", "d/é.py", "a.py"]) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    tops = [table(rng, True) for _ in range(max(1, len(args)))]
    if len(tops) > 1 and rng.random() < 0.3:
        tops[1] = tops[0]  # the same object a second time
    keys = {}
    c = script(rng, {"fn": "main", "args": [T(a) for a in args], "tables": [dump(t, keys) for t in tops]}, 40)

    def go():
        w = World(c)
        left = iter(tops)

        class F:
            def __enter__(self):
                return self

            def __exit__(self, *a):
                w.val(["close"])

            def read(self):
                return w.val(["read"], 1)

        def opened(n, mode):
            return w.val(["open", T(n), T(mode)], F())

        def csym(code, name, mode, *, module):
            t = next(left)
            return w.val(["csym", code, T(name), T(mode), module is None], t)

        def out(*a):
            assert len(a) < 2
            w.val(["print", T(a[0]) if a else []])
        old, stdin = dict(vars(symtable)), sys.stdin
        sys.stdin = NS(read=lambda: w.val(["stdin"], 0))
        vars(symtable).update(open=opened, print=out, _symtable=NS(**{**vars(_symtable), "symtable": csym}), _newSymbolTable=symtable.SymbolTableFactory())
        try:
            return [res(lambda: symtable.main([text(a) for a in c["args"]])), w.log]
        finally:
            sys.stdin = stdin
            vars(symtable).clear()
            vars(symtable).update(old)
    return c, go


KINDS = [symbol_case, symbol_case, calls_case, calls_case, calls_case, main_case]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    bad, by, left = 0, {}, a.cases
    while left > 0:  # in parts: the tables of the cases are kept until they have run
        kinds = [rng.choice(KINDS) for _ in range(min(left, 2000))]
        left -= len(kinds)
        cases = [k(rng) for k in kinds]
        with wide():
            answers = list(common.run_lean([{"mod": "corelibs", **c, "fn": "sym." + c["fn"]} for c, _ in cases]))
        for k, (c, go), lo in zip(kinds, cases, answers):
            py = fix(go())
            le = lo.get("ok", lo)
            t = by.setdefault(k.__name__, [0, 0])
            t[0] += 1
            t[1] += py == le
            if py != le:
                bad += 1
                if bad <= 4:
                    with wide():
                        print("MISMATCH", json.dumps(c)[:1800], "\n PY", json.dumps(py)[:1800], "\n LE", json.dumps(le)[:1800], file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]}" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {a.cases - bad}/{a.cases} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
