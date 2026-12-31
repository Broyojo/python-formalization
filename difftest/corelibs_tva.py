"""Objects/typevarobject.c, the type variables: lean/PyLean/CoreLibs/Tva against typing.TypeVar, ParamSpec and TypeVarTuple, P.args and P.kwargs, NoDefault and the constant evaluators.

A case is a list of operations. Type variables come from the constructors, called from a function with a module of its own or without one, and from `def f[T: A() = B()](): ...` with functions A and B that log the call, raise,
give another answer the next time, or read the attribute that is being computed. The module typing is as it is, or cannot be imported, or lacks its functions, or has stand-ins that log their arguments and give what the case says.
Objects of the class O log their special methods and can raise in them. ["r", k] is the result of operation k."""

import sys
import types
import typing
from typing import NoDefault, ParamSpec, ParamSpecArgs, ParamSpecKwargs, TypeVar, TypeVarTuple

import common


class Boom(Exception):
    pass


class S:
    pass


class SS(str):
    pass


BIG = type("B" + "\u00e9" * 40, (), {"__repr__": lambda s: "<big>"})()
TYPES = {"int": int, "str": str, "list": list, "NoneType": type(None)}
CLS = {"typing.TypeVar": TypeVar, "tv": TypeVar, "ps": ParamSpec, "ts": TypeVarTuple}
EXC = {"Boom": Boom, "TypeError": TypeError, "AttributeError": AttributeError, "ValueError": ValueError}
STANDINS = ["_type_check", "_typevar_subst", "_paramspec_subst", "_paramspec_prepare_subst", "_typevartuple_prepare_subst", "Unpack"]


def act(a, w):
    if a[0] == "exc":
        raise EXC[a[1]](w)
    return dec(a[1])


class O:
    def __init__(self, n, spec):
        self.n, (self.r, self.s, self.b, self.i, self.l, self.e) = n, spec

    def __repr__(self):
        S.log.append("repr o%d" % self.n)
        if self.r:
            raise EXC[self.r]("repr")
        return "<O%d>" % self.n

    def __str__(self):
        S.log.append("str o%d" % self.n)
        if self.s:
            raise EXC[self.s]("str")
        return "<S%d>" % self.n

    def __bool__(self):
        S.log.append("bool o%d" % self.n)
        return act(self.b, "bool")

    def __index__(self):
        S.log.append("index o%d" % self.n)
        return act(self.i, "index")

    def __len__(self):
        S.log.append("len o%d" % self.n)
        return act(self.l, "len")

    def __eq__(self, o):
        S.log.append("o%d == %s" % (self.n, enc(o)))
        return act(self.e, "eq")

    def __ne__(self, o):
        S.log.append("o%d != %s" % (self.n, enc(o)))
        return act(self.e, "eq")

    __hash__ = object.__hash__

    @property
    def __parameters__(self):
        S.log.append("get o%d __parameters__" % self.n)
        try:
            return act(S.params, "params")
        except AttributeError as e:
            raise AttributeError("params") from None


def dec(j):
    k = j[0]
    if k in ("none", "nd", "big"):
        return {"none": None, "nd": NoDefault, "big": BIG}[k]
    if k in ("b", "i", "str"):
        return j[1]
    if k == "sub":
        return SS(j[1])
    if k == "ty":
        return TYPES[j[1]]
    if k == "o":
        return S.objs[j[1]]
    if k == "r":
        return S.regs[j[1]]
    assert k == "t", j
    return tuple(map(dec, j[1]))


def enc(x):
    if x is None:
        return "None"
    if x is NotImplemented:
        return "NI"
    if x is NoDefault:
        return "ND"
    if x is BIG:
        return "big"
    if id(x) in S.names:
        return S.names[id(x)]
    t = type(x)
    if t in (bool, int):
        return str(x)
    if t is str:
        return "'%s'" % x
    if t is SS:
        return "sub(%s)" % str.__str__(x)
    if t is type:
        return x.__name__
    if t is O:
        return "o%d" % x.n
    if t is tuple:
        return "(%s)" % ", ".join(map(enc, x))
    if t in (ParamSpecArgs, ParamSpecKwargs):
        return "typing.%s(%s)" % (t.__name__, enc(x.__origin__))
    if t.__name__ == "_ConstEvaluator":
        return "const(%s)" % enc(x(1))
    if t.__name__ == "ForwardRef":
        return "FR(%s)" % x.__forward_arg__
    if t.__name__ == "_UnpackGenericAlias":
        return "Unpack[%s]" % enc(x.__args__[0])
    if t is type(iter(())):
        return "iter" + enc(tuple(x))
    if t is typing.Union:
        return "U[%s]" % ", ".join(map(enc, x.__args__))
    if t in (TypeVar, ParamSpec, TypeVarTuple):
        n = S.count[t is TypeVar]
        S.count[t is TypeVar] += 1
        S.names[id(x)] = "%s%d" % ("T" if t is TypeVar else "P", n)
        return S.names[id(x)]
    raise AssertionError(t)


def fields(x):
    a = "%s %s %d%d%d %s" % (enc(x), enc(x.__name__), x.__covariant__, x.__contravariant__, x.__infer_variance__, enc(x.__module__))
    return a if type(x) is TypeVar else a + " " + enc(x.__bound__)


class Fake(types.ModuleType):
    pass


def standin(name):
    def f(*args):
        S.log.append("%s(%s)" % (name, ", ".join(map(enc, args))))
        a = S.fns[name]
        if name != "_type_check" or a[0] == "exc":
            return act(a, name)
        x, msg = args
        if x is None:
            return type(None)
        if isinstance(x, str):
            return typing.ForwardRef(x)
        if type(x) is tuple:
            raise TypeError(f"{msg} Got {x!r:.100}.")
        return x
    return f


class UnpackIn:
    def __getitem__(self, x):
        S.log.append("Unpack[%s]" % enc(x))
        return act(S.fns["Unpack"], "Unpack")


def typing_for(how):
    if how == 3:
        return typing
    if how == 1:
        return None
    m = Fake("typing")
    if how == 0:
        for n in STANDINS[:-1]:
            setattr(m, n, standin(n))
        m.Unpack = UnpackIn()
    return m


def evaluator(n):
    acts, re = S.evs[n]
    k = S.calls[n] = S.calls.get(n, -1) + 1
    S.log.append("call f%d" % n)
    if re and k == 0:
        getattr(S.owner[n], re)
    r = act(acts[min(k, len(acts) - 1)], "ev")
    return r[0] if n in S.tuples else r


CALLER = "def call(f, args, kw):\n    return f(*args, **kw)\n"
NAMES = ["bound", "default", "covariant", "contravariant", "infer_variance"]


def operate(op, o):
    if op == "new":
        kind, name, cons = o[1], dec(o[2]), [dec(x) for x in o[3]]
        kw = {k: dec(v) for k, v in zip(NAMES, o[4:]) if v is not None}
        return S.call(CLS[kind], [name] + cons, kw)
    if op == "make":
        kind, name, b, c, d = o[1], o[2][1], o[3], o[4], o[5]
        t = {"tv": "", "ps": "**", "ts": "*"}[kind] + name
        if b is not None:
            t += ": F(%d)" % b
        if c is not None:
            t += ": (F(%d),)" % c
            S.tuples.add(c)
        if d is not None:
            t += " = F(%d)" % d
        ns = {"F": evaluator}
        exec("def g[%s](): pass" % t, ns)
        x = ns["g"].__type_params__[0]
        S.keep.append(x)
        for n, a in ((b, "evaluate_bound"), (c, "evaluate_constraints"), (d, "evaluate_default")):
            if n is not None:
                S.owner[n] = x
                e = getattr(x, a)
                S.keep.append(e)
                S.names[id(e)] = "f%d" % n
        return x
    if op == "prepare":
        S.params = o[4]
        return dec(o[1]).__typing_prepare_subst__(dec(o[2]), dec(o[3]))
    if op == "call":
        kw = {} if o[2] == ["none"] else {"k": dec(o[2])}
        return dec(o[1])(*map(dec, o[3:]), **kw)
    if op == "ndnew":
        kw = {} if o[1] == ["none"] else {"k": dec(o[1])}
        return type(NoDefault)(*map(dec, o[2:]), **kw)
    x = dec(o[1])
    y = dec(o[2]) if len(o) > 2 else None
    if op == "repr":
        return repr(x)
    if op == "reduce":
        return x.__reduce__()
    if op == "has":
        return x.has_default()
    if op == "mro":
        return x.__mro_entries__(y)
    if op == "subst":
        return x.__typing_subst__(y)
    if op == "or":
        return x | y
    if op == "iter":
        return iter(x)
    if op == "mkargs":
        return ParamSpecArgs(x)
    if op == "mkkwargs":
        return ParamSpecKwargs(x)
    if op == "cmp":
        return getattr(type(x), {"==": "__eq__", "!=": "__ne__", "<": "__lt__", ">=": "__ge__"}[o[3][1]])(x, y)
    if op == "pdefault":  # the check of the type parameters by TypeAliasType()
        typing.TypeAliasType("A", int, type_params=(x,))
        return x.__default__
    return getattr(x, {"default": "__default__", "bound": "__bound__", "cons": "__constraints__", "evbound": "evaluate_bound", "evcons": "evaluate_constraints", "evdefault": "evaluate_default", "args": "args", "kwargs": "kwargs"}[op])


COUNT = {}
PARAM = (TypeVar, ParamSpec, TypeVarTuple)
ATTR = (ParamSpecArgs, ParamSpecKwargs)


def fits(op, o):
    """Is the object, which can come from an operation that failed, one that has this operation? Both sides leave the others out."""
    if op in ("new", "make", "ndnew", "pdefault", "mkargs", "mkkwargs"):
        return True
    x = dec(o[1])
    if op == "or":
        return isinstance(x, (TypeVar, ParamSpec)) or isinstance(dec(o[2]), (TypeVar, ParamSpec))
    if op == "call":
        return type(x).__name__ == "_ConstEvaluator"
    if op == "repr":
        return isinstance(x, PARAM + ATTR) or x is NoDefault or type(x).__name__ == "_ConstEvaluator"
    if op == "reduce":
        return isinstance(x, PARAM) or x is NoDefault
    if op in ("bound", "cons", "evbound", "evcons"):
        return isinstance(x, TypeVar)
    if op == "iter":
        return isinstance(x, TypeVarTuple)
    if op in ("args", "kwargs"):
        return isinstance(x, ParamSpec)
    if op == "cmp":
        return isinstance(x, ATTR)
    if op == "mro":
        return isinstance(x, PARAM + ATTR)
    return isinstance(x, PARAM)


def run_python(c):
    S.log, S.regs, S.names, S.count, S.keep, S.tuples, S.owner, S.calls = [], [], {}, [0, 0], [], set(), {}, {}
    S.objs = [O(n, x) for n, x in enumerate(c["objs"])]
    S.evs, S.fns = c["evs"], dict(c["fns"])
    ns = {} if c["module"] is None else {"__name__": dec(c["module"])}
    if c["module"] is None:
        ns["__builtins__"] = __builtins__
    exec(CALLER, ns)
    S.call = ns["call"]
    fake = typing_for(c["how"])
    for o in c["ops"]:
        op = o[0]
        if not fits(op, o):
            S.log.append(op + " -> left out")
            S.regs.append(None)
            continue
        n = COUNT.setdefault(op + (" " + o[1] if op in ("new", "make") else ""), [0, 0])
        n[0] += 1
        sys.modules["typing"] = fake
        try:
            r = operate(op, o)
            sys.modules["typing"] = typing
            S.keep.append(r)
            S.regs.append(r)
            t = fields(r) if op in ("new", "make") else enc(r)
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

    how = rng.choice([3, 3, 3, 0, 0, 0, 0, 1, 2])
    simple = lambda: rng.choice([["none"], ["ty", "int"], ["ty", "str"], ["ty", "list"], ["str", "X"], ["i", 5], ["i", 0], ["big"], ["nd"], ["t", []], ["t", [["ty", "int"], ["str", "a"]]], ["t", [["none"]]], ["sub", "Y"], ["ty", "NoneType"]])
    obj = lambda: ["o", rng.randrange(3)]
    val = lambda: obj() if how != 3 and rng.random() < 0.3 else simple()
    exc = lambda: ["exc", rng.choice(["Boom", "TypeError", "AttributeError", "ValueError"])]
    a = lambda good, bad=0.15: exc() if rng.random() < bad else ["val", good()]
    big = [2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 10**30]
    num = lambda: ["i", rng.choice([0, 1, 1, 2, 3, 4, 4, 4, 4, 5, -1] + big)]
    case = {"mod": "corelibs", "fn": "tva.run", "how": how, "module": rng.choice([["str", "m"], ["str", "m"], ["str", "pkg.mod"], ["none"], None, ["i", 3]]),
            "objs": [[some(0.15, lambda: "Boom"), some(0.2, lambda: "Boom"), a(lambda: ["b", rng.random() < 0.5]), a(num), a(lambda: ["i", rng.choice([0, 1, 2, 3, -1, 2**63 - 1, 2**63])]), a(lambda: rng.choice([["b", True], ["b", False], ["i", 7], ["none"], ["str", "eq"]]))] for _ in range(3)],
            "fns": [[n, a(lambda: ["none"] if n == "_type_check" else rng.choice([["i", 9], ["str", "ans"], ["o", 1], ["t", [["ty", "int"]]]]))] for n in STANDINS], "evs": [], "ops": []}
    ops, kinds = case["ops"], []

    def add(kind, *op):
        ops.append(list(op))
        kinds.append(kind)

    def ref(*ks):
        l = [i for i, k in enumerate(kinds) if k in ks]
        return ["r", rng.choice(l)] if l else None

    def ev(attrs, tup=False):
        good = (lambda: ["t", [simple()]]) if tup else (lambda: rng.choice([simple(), ["ty", "int"], ["nd"]]))
        case["evs"].append([[a(good, 0.2) for _ in range(rng.choice([1, 1, 2, 3]))], some(0.2, lambda: rng.choice(attrs))])
        return len(case["evs"]) - 1

    def make(kind):
        if rng.random() < 0.55:
            name = rng.choice([["str", "T"], ["str", "T"], ["str", "Key"], ["sub", "Sub"], ["str", ""]]) if rng.random() < 0.95 else rng.choice([["none"], ["i", 1], ["big"], ["o", 0], ["nd"], ["t", []]])
            cons = []
            b = some(0.3, val)
            if kind == "tv" and rng.random() < 0.4:
                cons = [val() for _ in range(rng.choice([1, 2, 2, 2, 3]))]
                if rng.random() < 0.7:
                    b = None
            flags = [None, None, None]
            r = rng.random()
            if r < 0.4:
                flags[rng.randrange(3)] = ["b", True]
            elif r < 0.65:
                flags = [some(0.5, lambda: rng.choice([["b", True], ["b", False], ["i", 0], ["i", 2], ["none"], obj(), ["str", ""], ["str", "x"], ["t", []]])) for _ in range(3)]
            add(kind, "new", kind, name, cons, b, some(0.35, val), *flags)
        else:
            at = ["__bound__", "__constraints__", "__default__"] if kind == "tv" else ["__default__"]
            r = rng.random() if kind == "tv" else 1
            add(kind, "make", kind, ["str", rng.choice(["T", "Ts", "Key"])], ev(at) if r < 0.45 else None, ev(at, True) if 0.45 <= r < 0.7 else None, ev(at) if rng.random() < 0.5 else None)

    for _ in range(rng.choice([1, 2, 2, 3])):
        make(rng.choice(["tv", "tv", "ps", "ts"]))
    for _ in range(rng.randrange(3, 12)):
        x = ref("tv", "ps", "ts")
        k = kinds[x[1]]
        tv, ps, ts, at, c = ref("tv"), ref("ps"), ref("ts"), ref("at"), ref("c")
        op = rng.choice(["repr", "reduce", "default", "default", "evdefault", "evdefault", "has", "bound", "bound", "cons", "cons", "evbound", "evcons", "mro", "subst", "or", "prepare", "prepare", "iter", "args", "args", "mkargs", "cmp", "cmp", "call", "call", "call", "call", "call", "nd", "atrepr", "atrepr", "crepr", "pdefault", "atmro"])
        if op in ("repr", "reduce", "default", "has"):
            add("", op, x)
        elif op == "evdefault":
            add("c", op, x)
        elif op in ("bound", "cons") and tv:
            add("", op, tv)
        elif op in ("evbound", "evcons") and tv:
            add("c", op, tv)
        elif op == "mro":
            add("", op, x, simple())
        elif op == "atmro" and at:
            add("", "mro", at, simple())
        elif op == "subst" and (how != 3 or k != "ps"):
            add("", op, x, val())
        elif op == "or" and k != "ts":
            y = rng.choice([val(), x, ref("tv", "ps", "ts")])
            add("", op, *rng.choice([(x, y), (y, x)]))
        elif op == "prepare" and (how != 3 or k == "tv"):
            i = rng.choice([0, 0, 1, 1, 2])
            r = rng.random()
            ps_ = [ref("tv", "ps", "ts") if rng.random() < 0.5 else (obj() if rng.random() < 0.3 else ["ty", "int"]) for _ in range(i)] + [x if rng.random() < 0.9 else ["i", 1]]
            n = max(0, i + rng.choice([-1, 0, 0, 0, 1, 1]))
            args = ["t", [simple() for _ in range(n)]] if r < 0.85 else rng.choice([obj(), ["str", "ab"], ["i", 3], ["none"]])
            add("", op, x, obj() if rng.random() < 0.95 else ["none"], args, ["val", ["t", ps_]] if rng.random() < 0.9 else rng.choice([exc(), ["val", ["none"]]]))
        elif op == "iter" and ts:
            add("", op, ts)
        elif op == "args" and ps:
            add("at", rng.choice(["args", "kwargs"]), ps)
        elif op == "mkargs":
            add("at", rng.choice(["mkargs", "mkkwargs"]), rng.choice([x, obj(), ["i", 1], ["str", "P"], ["none"], ["ty", "int"]]))
        elif op == "cmp" and at:
            add("", op, at, rng.choice([ref("at"), ref("at"), ref("at"), x, ["i", 1]]), ["str", rng.choice(["==", "==", "==", "!=", "!=", "<", ">="])])
        elif op == "atrepr" and at:
            add("", "repr", at)
        elif op == "crepr" and c:
            add("", "repr", c)
        elif op == "call":
            if not c:
                add("c", "evdefault", x)
                c = ["r", len(ops) - 1]
            r = rng.random()
            args = [rng.choice([num(), num(), num(), ["b", True], obj(), ["none"], ["str", "4"]])] if r < 0.9 else [num() for _ in range(rng.choice([0, 2, 3]))]
            add("", op, c, ["none"] if rng.random() < 0.95 else ["i", 1], *args)
        elif op == "nd":
            r = rng.randrange(4)
            add("", *[["repr", ["nd"]], ["reduce", ["nd"]], ["ndnew", ["none"]], ["ndnew", rng.choice([["none"], ["i", 1]])] + [val() for _ in range(rng.randrange(2))]][r])
        elif op == "pdefault":
            add("", op, x if rng.random() < 0.8 else rng.choice([["none"], obj(), ["ty", "int"], ["i", 3]]))
    return case


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
