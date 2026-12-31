"""Objects/typevarobject.c, the type aliases: lean/PyLean/CoreLibs/Tal against typing.TypeAliasType, typing.Generic and `class C[T]`.

A case is a list of operations. Aliases come from TypeAliasType(), called from a function with a module of its own or without one, and from `type A[T, *Ts, **P = B()] = F()`, at the top, in a class and in a function, with functions that
log the call, raise, give another answer the next time, or read the attribute that is being computed. The module typing is as it is, or cannot be imported, or lacks its functions, or has stand-ins that log their arguments."""

import sys
import types
import typing

import common
import corelibs_tva as tva
from corelibs_tva import S, Boom, Fake, act, dec
from typing import Generic, ParamSpec, TypeAliasType, TypeVar, TypeVarTuple

STANDINS = ["_generic_class_getitem", "_generic_init_subclass", "_GenericAlias", "Unpack"]
OLD = tva.enc


class K(Generic[TypeVar("Q")]):
    pass


def enc(x):
    t = type(x)
    if x is Generic:
        return "Generic"
    if x is K:
        return "K"
    if t is TypeAliasType:
        if id(x) not in S.names:
            S.names[id(x)] = "A%d" % S.aliases
            S.aliases += 1
        return S.names[id(x)]
    if t is types.GenericAlias or t.__name__ == "_GenericAlias":
        return "%s[%s]" % (enc(x.__origin__), enc(x.__args__))
    if t in (TypeVar, ParamSpec, TypeVarTuple) and id(x) not in S.names and x.__name__ in S.pending:
        S.names[id(x)] = S.pending[x.__name__]
        S.keep.append(x)
    return OLD(x)


tva.enc = enc


class O:
    """An object whose repr() is logged"""

    def __init__(self, n, bad):
        self.n, self.bad = n, bad

    def __repr__(self):
        S.log.append("repr o%d" % self.n)
        if self.bad:
            raise Boom("repr")
        return "<O%d>" % self.n


tva.O = O


def standin(name):
    def f(*args, **kw):
        S.log.append("%s(%s)" % (name, ", ".join([enc(x) for x in args] + ["%s=%s" % (k, enc(v)) for k, v in kw.items()])))
        return act(S.fns[name], name)
    return f


def typing_for(how):
    if how != 0:
        return tva.typing_for(how)
    m = tva.Fake("typing")
    for n in STANDINS[:-1]:
        setattr(m, n, standin(n))
    m.Unpack = tva.UnpackIn()
    return m


def brackets(ps):
    return "[%s]" % ", ".join({"tv": "", "ps": "**", "ts": "*"}[k] + n + ("" if d is None else " = F(%d)" % d) for k, n, d in ps) if ps else ""


def number(ps):
    """The statement makes its type parameters in their order, also when it fails afterwards and nobody sees them."""
    S.pending = {}
    for k, n, d in ps:
        i = k == "tv"
        S.pending[n] = "TP"[not i] + str(S.count[i])
        S.count[i] += 1


def own(ps, params):
    for (k, n, d), p in zip(ps, params):
        S.keep.append(p)
        enc(p)
        if d is not None:
            S.owner[d] = p


def fits(op, o):
    return op in ("make", "anew", "amake", "gen", "generic") or type(dec(o[1])) is TypeAliasType


def operate(op, o):
    if op == "make":
        return tva.operate(op, o)
    if op == "anew":
        kw = {k: dec(v) for k, v in zip(["type_params", "qualname"], o[3:]) if v is not None}
        return S.call(TypeAliasType, [dec(o[1]), dec(o[2])], kw)
    if op == "amake":
        name, qual, ps, e = o[1:]
        line = "type %s%s = F(%d)" % (name, brackets(ps), e)
        text = line
        if qual.startswith("K."):
            text = "class K:\n    %s\n%s = K.%s" % (line, name, name)
        elif qual.startswith("f."):
            text = "def f():\n    %s\n    return %s\n%s = f()" % (line, name, name)
        S.ns["F"] = tva.evaluator
        number(ps)
        exec(text, S.ns)
        a = S.ns[name]
        own(ps, a.__type_params__)
        S.owner[e] = a
        S.keep += [a, a.evaluate_value]
        S.names[id(a.evaluate_value)] = "f%d" % e
        return a
    if op == "gen":
        S.ns["F"] = tva.evaluator
        number(o[1])
        if sys.modules["typing"] is not typing:
            exec("class C%s: pass" % brackets(o[1]), S.ns)
            return S.ns["C"].__bases__[0]
        # what typing._GenericAlias() gives to the statement is the result; making the class can fail afterwards
        seen = []
        m = Fake("typing")
        m.Unpack, m._generic_init_subclass = typing.Unpack, typing._generic_init_subclass
        m._GenericAlias = lambda *a: seen.append(typing._GenericAlias(*a)) or seen[0]
        sys.modules["typing"] = m
        try:
            exec("class C%s: pass" % brackets(o[1]), S.ns)
        except TypeError:
            if not seen:
                raise
        return seen[0]
    if op == "generic":
        c = K if o[2] == "K" else Generic
        kw = {} if o[3] is None else {"k": dec(o[3])}
        f = c.__class_getitem__ if o[1] == "item" else c.__init_subclass__
        return f(*map(dec, o[4:]), **kw)
    x = dec(o[1])
    if op == "setmod":
        if len(o) == 2:
            del x.__module__
        else:
            x.__module__ = dec(o[2])
        return None
    if op == "sub":
        return x[dec(o[2])]
    if op == "repr":
        return repr(x)
    if op == "reduce":
        return x.__reduce__()
    if op == "iter":
        return iter(x)
    return getattr(x, {"value": "__value__", "evvalue": "evaluate_value", "params": "__parameters__", "tparams": "__type_params__", "module": "__module__"}[op])


COUNT = {}


def run_python(c):
    S.log, S.regs, S.names, S.count, S.keep, S.tuples, S.owner, S.calls, S.aliases, S.pending = [], [], {}, [0, 0], [], set(), {}, {}, 0, {}
    S.objs = [O(n, x) for n, x in enumerate(c["objs"])]
    S.evs, S.fns = c["evs"], dict(c["fns"])
    S.ns = {"__builtins__": __builtins__} if c["module"] is None else {"__name__": dec(c["module"])}
    exec(tva.CALLER, S.ns)
    S.call = S.ns["call"]
    fake = typing_for(c["how"])
    for o in c["ops"]:
        op = o[0]
        if not fits(op, o):
            S.log.append(op + " -> left out")
            S.regs.append(None)
            continue
        n = COUNT.setdefault(op, [0, 0])
        n[0] += 1
        sys.modules["typing"] = fake
        try:
            r = operate(op, o)
            sys.modules["typing"] = typing
            S.keep.append(r)
            S.regs.append(r)
            t = "%s %s %s %s" % (enc(r), enc(r.__name__), enc(r.__qualname__), enc(r.__type_params__)) if op in ("anew", "amake") else enc(r)
            n[1] += 1
        except AssertionError:
            raise
        except Exception as e:
            sys.modules["typing"] = typing
            S.regs.append(None)
            t = "!%s: %s" % (type(e).__name__, e)
        S.log.append("%s -> %s" % (op, t))
    return {"ok": S.log}


def gen_case(rng):
    def some(p, x):
        return x() if rng.random() < p else None

    how = rng.choice([3, 3, 3, 0, 0, 0, 1, 2])
    val = lambda: rng.choice([["none"], ["ty", "int"], ["ty", "str"], ["ty", "list"], ["str", "X"], ["i", 5], ["big"], ["nd"], ["t", []], ["t", [["ty", "int"], ["str", "a"]]], ["t", [["none"]]], ["sub", "Y"], ["o", rng.randrange(3)]])
    exc = lambda: ["exc", rng.choice(["Boom", "TypeError", "AttributeError", "ValueError"])]
    a = lambda good, bad=0.15: exc() if rng.random() < bad else ["val", good()]
    case = {"mod": "corelibs", "fn": "tal.run", "how": how, "module": rng.choice([["str", "m"], ["str", "m"], ["str", "pkg.mod"], ["none"], None, ["i", 3]]), "objs": [some(0.2, lambda: "Boom") for _ in range(3)],
            "fns": [[n, a(lambda: ["ty", rng.choice(["list", "int"])] if n == "_GenericAlias" else rng.choice([["i", 9], ["str", "ans"], ["o", 1], ["t", [["ty", "int"]]]]))] for n in STANDINS], "evs": [], "ops": []}
    ops, kinds = case["ops"], []

    def add(kind, *op):
        ops.append(list(op))
        kinds.append(kind)

    def ref(*ks):
        l = [i for i, k in enumerate(kinds) if k in ks]
        return ["r", rng.choice(l)] if l else None

    def ev(attr):
        case["evs"].append([[a(lambda: rng.choice([val(), ["ty", "int"], ["nd"]]), 0.2) for _ in range(rng.choice([1, 1, 2, 3]))], some(0.2, lambda: attr)])
        return len(case["evs"]) - 1

    def params(lo):
        ps, seen = [], False
        for i in range(rng.choice([lo, 1, 1, 2, 3])):
            k = rng.choice(["tv", "tv", "ps", "ts"])
            d = ev("__default__") if seen or rng.random() < 0.25 else None
            seen = seen or d is not None
            ps.append([k, "T%d" % i, d])
        return ps

    def alias():
        if rng.random() < 0.55:
            r = rng.random()
            ps = None if r < 0.35 else ["t", []] if r < 0.42 else rng.choice([["none"], ["i", 1], ["str", "ab"], ["o", 0]]) if r < 0.47 else ["t", [ref("p") if rng.random() < 0.95 else val() for _ in range(rng.choice([1, 1, 2, 3]))]]
            add("a", "anew", rng.choice([["str", "A"], ["str", "A"], ["sub", "B"]]) if rng.random() < 0.95 else val(), val(), ps, some(0.4, lambda: rng.choice([["none"], ["str", "K.A"], ["str", "K.A"], ["sub", "Q"], ["i", 1]])))
        else:
            n = rng.choice(["A", "Alias"])
            add("a", "amake", n, rng.choice([n, n, "K." + n, "f.<locals>." + n]), params(0), ev("__value__"))

    for _ in range(rng.choice([1, 2, 3])):
        add("p", "make", rng.choice(["tv", "tv", "ps", "ts"]), ["str", rng.choice(["T", "U"])], None, None, ev("__default__") if rng.random() < 0.4 else None)
    alias()
    for _ in range(rng.randrange(3, 11)):
        x = ref("a")
        op = rng.choice(["value", "value", "value", "evvalue", "params", "params", "tparams", "module", "module", "setmod", "repr", "reduce", "sub", "sub", "iter", "alias", "alias", "gen", "generic"])
        if op == "alias":
            alias()
        elif op == "setmod":
            add("", op, x, *([] if rng.random() < 0.3 else [val()]))
        elif op == "sub":
            add("", op, x, rng.choice([val(), val(), x]))
        elif op == "gen":
            add("", op, params(1))
        elif op == "generic" and how != 3:
            add("", op, rng.choice(["item", "sub"]), rng.choice(["Generic", "K"]), some(0.3, val), *[val() for _ in range(rng.choice([0, 1, 1, 2]))])
        elif op != "generic":
            add("", op, x)
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
