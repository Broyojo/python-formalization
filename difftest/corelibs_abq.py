"""The C part of abc.ABCMeta, Modules/_abc.c: lean/PyLean/CoreLibs/Abq against the C functions.

The whole file is compiled as it is, in corelibs_abq_shim.c, with stand-ins for the functions that it calls: each can answer anything, fail, and change the counter and the fields of each _abc_data, as Python code that it runs can. Before the cases, check() runs programs of their own (corelibs_abq_check.py) with python3 itself and its real module _abc."""

from pathlib import Path

import common
from corelibs_child import child
from corelibs_cln import build

shim = build("corelibs_abq_shim")


class Named:
    def __init__(self, name):
        self.name = name


class Odd(TypeError):
    pass


NULL = Named("NULL")
MODULE = Named("module")
DT, *DS = shim.setup(NULL, MODULE)
LABEL, NAMED = {}, {}


def name(t, o):
    LABEL[id(o)], NAMED[t] = t, o
    return o


name("NULL", NULL), name("module", MODULE), name("dt", DT)
for i, d in enumerate(DS):
    name("d%d" % i, d)
name("True", True), name("False", False), name("NotImplemented", NotImplemented), name("None", None)
TYPES = [name("t%d" % i, type("T%d" % i, (), {})) for i in range(5)]
OTHERS = [name("o%d" % i, Named("o")) for i in range(6)]
SETS = [name("s%d" % i, Named("s")) for i in range(6)]
REFS = [name("w%d" % i, Named("w")) for i in range(5)]
LISTS = [name("l%d" % i, [i]) for i in range(3)]
TUPLES = [name("p%d" % i, (i, i)) for i in range(4)]
INTS = [name("n%d" % i, int(str(12345678901 + i))) for i in range(3)] + [name("n3", type("I", (int,), {})(3))]
TYPEERRORS = [name("x0", TypeError("x")), name("x1", Odd("x"))]
EXCS = [*TYPEERRORS, *[name("x%d" % (i + 2), c("x")) for i, c in enumerate([ValueError, KeyError, RuntimeError, MemoryError, KeyboardInterrupt, AssertionError])]]
PLAIN = [*OTHERS, *TYPES, None, True, *INTS[:1]]
INFO = [[t, isinstance(o, type) + 2 * isinstance(o, tuple) + 4 * isinstance(o, list) + 8 * (type(o) is int) + 16 * isinstance(o, TypeError)] for t, o in NAMED.items()]

FNS = ["state", "counter", "increment", "version", "setversion", "new", "impl", "inset", "destroy", "add", "resetregistry", "resetcaches", "dump", "abstracts", "init", "register", "instancecheck", "checkregistry", "subclasscheck", "token", "exec", "pyinit"]
WEIGHT = [1, 1, 1, 1, 1, 2, 3, 4, 2, 4, 3, 4, 3, 10, 10, 10, 12, 8, 16, 1, 2, 1]
IMPL = ["getattr"]
ADD = ["newset", "ref", "callback", "add"]
INSET = ["ref", "contains"]
ABSTRACTS = ["newfrozen", "getattr", "items", "fast", "isabstract", "add", "attr", "iter", "next", "setattr"]
OUTSIDE = {"new": ["alloc"], "impl": IMPL, "inset": INSET, "destroy": ["discard"], "add": ADD, "resetregistry": IMPL + ["clear"], "resetcaches": IMPL + ["clear"], "dump": IMPL + ["newset", "pack"], "abstracts": ABSTRACTS, "init": ABSTRACTS + ["alloc", "setattr", "pop", "aslong"],
           "register": ["issubclass"] + IMPL + ADD, "instancecheck": IMPL + INSET + ["attr", "call", "istrue"], "checkregistry": INSET + ["newfrozen", "deref", "issubclass"] + ADD,
           "subclasscheck": IMPL + INSET + ["clear", "call", "newfrozen", "deref", "issubclass", "subclasses", "item"] + ADD, "token": ["int"], "exec": ["typespec"], "pyinit": ["moduledef"]}
NUMBERS = {"contains", "add", "discard", "clear", "isabstract", "issubclass", "istrue", "setattr", "aslong", "attr", "pop", "deref"}
NOW, LOG, ANSWERS = {}, [], []
COUNT, FAILED, WAYS, RESULT = {}, {}, {}, {}


def label(o):
    if id(o) in LABEL and NAMED[LABEL[id(o)]] is o:
        return LABEL[id(o)]
    if isinstance(o, BaseException):
        return "%s:%s" % (type(o).__name__, o)
    return str(o)


def shown(f):
    return " ".join([str(f[0]), label(f[1]), *[",".join([label(x) for x in d[:3]] + [str(d[3])]) for d in f[2:]]])


def now(kind, o):
    """A fact, as it is after the calls so far"""
    v = NOW["base"].get((kind, label(o)))
    for k, t, n, x in NOW["facts"]:
        if (k, t) == (kind, label(o)) and n <= len(ANSWERS):
            v = x
    return v


def tell(what, args):
    o = args[0]
    if what == "typeof":
        return NAMED[now("typeof", o) or "t0"], 0
    if what in ("size", "collection"):
        return NULL, int(now(what, o) or 0)
    if what == "at":
        l = NOW["items"].get(label(o), ["o0"])
        return NAMED[l[args[1] % len(l)]], 0
    if what == "entry":
        l = NOW["items"].get(label(o), [])
        return (NAMED[l[args[1]]] if args[1] < len(l) else NULL), 0
    if what == "alive":
        return NAMED[now("alive", o) or "NULL"], 0
    if what == "issubtype":
        return NULL, int(now("issubtype", o) == label(args[1]))
    LOG.append("%s(%s)" % (what, " ".join(map(label, args))))
    return NULL, 0


def usual(what, a):
    rng = NOW["rng"]
    some, odds = rng.choice, rng.random
    if what == "getattr":
        if a[1] == "_abc_impl":
            return some(DS[:2] * 20 + [OTHERS[0]]), 0
        if a[1] == "__bases__":
            return some(TUPLES * 10 + [LISTS[0]]), 0
        return some(OTHERS), 0
    if what in ("items", "subclasses"):
        return some(LISTS * 12 + ([TUPLES[0]] if what == "subclasses" else [])), 0
    if what == "fast":
        return some(TUPLES * 6 + LISTS[:1]), 0
    if what in ("newset", "newfrozen"):
        return some(SETS), 0
    if what in ("ref", "callback"):
        return some(REFS + OTHERS[:2]), 0
    if what == "next":
        NOW["names"] -= 1
        return (NULL, 0) if NOW["names"] < 0 else (some(PLAIN), 0)
    if what == "call":
        if a[1] == "__subclasshook__":
            return some([NotImplemented] * 8 + [True, False] * 2 + [None, OTHERS[1]]), 0
        return some([True, False, False, OTHERS[1], None]), 0
    if what == "item":
        return some(TYPES + OTHERS[:1]), 0
    if what == "alloc":
        return some(DS), 0
    if what == "typespec":
        return some([DT, TYPES[0]]), 0
    if what in ("iter", "pack", "int", "moduledef"):
        return some(OTHERS), 0
    if what == "contains":
        return NULL, int(odds() < 0.15)
    if what == "issubclass":
        return NULL, int(odds() < 0.12)
    if what in ("isabstract", "istrue"):
        return NULL, int(odds() < 0.5)
    if what == "discard":
        return NULL, some([0, 1])
    if what == "aslong":
        return NULL, some([0, 32, 64, 32, 64, 32, 96, 33, 1 << 62, -1, -32, -64, -33, -65, 97, 2**63 - 1, -2**63, rng.randint(-300, 300)])
    if what in ("add", "clear", "setattr"):
        return NULL, 0
    return {"attr": lambda: (some(PLAIN), 1) if odds() < 0.75 else (NULL, 0), "deref": lambda: (some(TYPES), 1) if odds() < 0.75 else (NULL, 0), "pop": lambda: (some(INTS[:3] * 4 + [INTS[3], None]), 1) if odds() < 0.8 else (NULL, 0)}[what]()


def told(what, args, exc, f):
    rng = NOW["rng"]
    LOG.append("%s(%s) %s %s" % (what, " ".join(map(label, args)), label(exc), shown(f)))
    n = NOW["nth"].get(what, 0)
    NOW["nth"][what] = n + 1
    o, k = usual(what, args)
    fail = NOW["fails"].get((what, n))
    if fail is not None:
        o, k, exc = NULL, -1 if what in NUMBERS else 0, fail
        NOW["failed"].add(what)
    elif exc is not NULL and rng.random() < 0.3:
        exc = NULL
    f = [f[0], f[1], *map(list, f[2:])]
    if rng.random() < 0.06:
        # Python code ran and used the class
        f[0] = (f[0] + rng.choice([1, 1, 2])) % 2**64
    if rng.random() < 0.05:
        rng.choice(f[2:])[rng.randrange(3)] = rng.choice(SETS + [NULL])
    if rng.random() < 0.05:
        rng.choice(f[2:])[3] = f[0]
    f = (f[0], f[1], *map(tuple, f[2:]))
    ANSWERS.append([label(o), k, label(exc), str(f[0]), label(f[1]), [[label(x) for x in d[:3]] + [str(d[3])] for d in f[2:]]])
    return o, k, exc, f


def gen_case(rng):
    some, odds = rng.choice, rng.random
    fn = rng.choices(FNS, WEIGHT)[0]
    NOW.clear()
    NOW.update(rng=rng, nth={}, fails={}, failed=set(), names=some([0, 1, 1, 2, 3, 5]), base={}, facts=[], items={})
    LOG.clear()
    ANSWERS.clear()
    if fn in OUTSIDE and odds() < 0.45:
        for _ in range(some([1, 1, 2])):
            k = some(OUTSIDE[fn])
            NOW["fails"][k, some([0, 0, 0, 1, 2]) if k in ("isabstract", "fast", "attr", "next", "deref", "issubclass", "item", "getattr", "setattr", "ref", "call", "contains", "add", "newset", "clear", "iter") else 0] = some(EXCS + TYPEERRORS * 2)
    base = NOW["base"]
    for o in DS:
        base["typeof", label(o)] = "dt"
    for o in [*OTHERS, *TYPES, None, True, *LISTS, *TUPLES, *INTS]:
        base["typeof", label(o)] = some(["t0", "t1", "t2"])
    for o in SETS:
        base["size", label(o)] = some([0, 1, 1, 2, 3])
        NOW["items"][label(o)] = [label(some(REFS)) for _ in range(some([0, 1, 1, 2, 3]))]
    for o in LISTS:
        base["size", label(o)] = some([0, 1, 1, 2, 3, 4])
        NOW["items"][label(o)] = [label(some(PLAIN)) for _ in range(3)]
    for o in TUPLES:
        base["size", label(o)] = 2 if odds() < 0.97 else some([0, 1, 3])
        NOW["items"][label(o)] = [label(some(PLAIN)) for _ in range(2)]
    for o in REFS + OTHERS[:2]:
        base["alive", label(o)] = some([label(some(SETS)), "NULL"])
    for o in TYPES:
        base["issubtype", label(o)] = some(["t0", "t1", "o0", "t2"]) if odds() < 0.4 else ""
        base["collection", label(o)] = some([0, 0, 32, 64, 96])
    for _ in range(some([0, 0, 0, 1, 2])):
        # a tuple does not change
        k = some([y for y in base if y[1][0] != "p"])
        x = base[some([y for y in base if y[0] == k[0]])]
        # only the three that are an _abc_data can have this type: C writes to the fields of such an object
        NOW["facts"].append([*k, rng.randint(1, 8), "t0" if x == "dt" and k[1][0] != "d" else x])
    a, b = some(TYPES + OTHERS[:1]), some(TYPES * 3 + OTHERS[:1])
    if fn == "instancecheck":
        b = some(PLAIN)
    elif fn in ("inset", "add", "checkregistry"):
        a = some(PLAIN)
    elif fn == "destroy":
        a, b = some(REFS), some(REFS)
    elif fn == "new":
        a = DT
    elif fn == "state":
        a = MODULE
    count = some([0, 1, 2, 5, 2**63, 2**64 - 1])
    version = lambda: count if odds() < 0.6 else max(count - 1, 0) if odds() < 0.7 else some([0, 2**64 - 1])
    full = some([0, 0.5, 0.8, 0.95])
    fields = (count, DT, *[(*[some(SETS) if odds() < full else NULL for _ in range(3)], version()) for _ in DS])
    impl, field, v, has = some(DS), rng.randrange(3), some([0, 1, 7, 2**64 - 1]), odds() < 0.93
    exc = some(EXCS) if odds() < 0.04 else NULL
    case = {"mod": "corelibs", "fn": "abq." + fn, "a": label(a), "b": label(b), "impl": label(impl), "field": field, "v": str(v), "has": int(has), "exc": label(exc), "fields": [str(count), "dt", [[label(x) for x in d[:3]] + [str(d[3])] for d in fields[2:]]], "info": INFO}
    r, left, f = shim.run(FNS.index(fn), a, b, impl, field, v, has, exc, fields, told, tell)
    case["answers"] = [list(y) for y in ANSWERS]
    case["facts"] = [[*k, 0, str(x)] for k, x in base.items()] + [[k, t, n, str(x)] for k, t, n, x in NOW["facts"]]
    case["items"] = [[k, v] for k, v in NOW["items"].items()]
    RESULT[id(case)] = {"ok": [" ".join(map(label, r)) if type(r) is tuple and id(r) not in LABEL else label(r), label(left), shown(f), *LOG]}
    for k in NOW["failed"]:
        FAILED[fn, k] = FAILED.get((fn, k), 0) + 1
    COUNT[fn] = COUNT.get(fn, 0) + 1
    t = RESULT[id(case)]["ok"]
    way = fn, t[0] if t[0] in ("NULL", "True", "False", "None", "-1", "0", "1", "-1 NULL", "0 NULL", "1 True") else "object", t[1] if ":" in t[1] else "raises" if t[1] != "NULL" else ""
    WAYS[way] = WAYS.get(way, 0) + 1
    return case


def run_python(c):
    return RESULT.pop(id(c))


def check():
    """Programs of their own, with python3 itself"""
    child([str(Path(__file__).with_name("corelibs_abq_check.py"))], "the classes are checked")


if __name__ == "__main__":
    check()
    try:
        common.main(gen_case, run_python)
    finally:
        # the cases of each function; the calls that fail in few of them; how often each end comes
        print(dict(sorted(COUNT.items())))
        print({"%s %s" % (k, w): "%d of %d" % (FAILED.get((k, w), 0), COUNT[k]) for k in COUNT for w in sorted(set(OUTSIDE.get(k, []))) if FAILED.get((k, w), 0) * 1000 < 1.5 * COUNT[k]})
        print({" ".join(k): v for k, v in sorted(WAYS.items(), key=lambda x: x[1])})
