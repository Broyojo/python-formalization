"""Differential test for CoreLibs: Lean model vs the running CPython.

One section per area. `CORELIBS_AREA=coll,rand` restricts the run to those areas;
the default is every area that has a generator:
  scripts/r env CORELIBS_AREA=coll python3 difftest/corelibs_diff.py --cases 50000 --seed 1
"""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import main, py_result  # noqa: E402

# ====== BEGIN AREA coll (Lib/collections/__init__.py (everything except OrderedDict)) ======
# Everything for this area stays between these two markers; prefix top-level names with coll_.
import collections as coll_collections  # noqa: E402
import collections.abc as coll_abc  # noqa: E402
import copy as coll_copy  # noqa: E402

coll_KEYS = ["a", "b", "c", "d", "e", "f"]
coll_EDGE = [0, 0, 1, -1, 2, -2, 3, 5, -5, 2**31, -2**31, 2**63 - 1, -2**63, 2**63, 2**64, -2**64]


def coll_int(rng):
    return rng.choice(coll_EDGE) if rng.random() < 0.3 else rng.randint(-4, 6)


def coll_items(rng, small=False):
    keys = rng.sample(coll_KEYS, rng.randint(0, len(coll_KEYS)))
    return [[k, rng.randint(-3, 5) if small else coll_int(rng)] for k in keys]


def coll_xs(rng, unhashable=False):
    xs = [rng.choice(coll_KEYS) for _ in range(rng.randint(0, 10))]
    if unhashable and xs and rng.random() < 0.1:
        xs.insert(rng.randrange(len(xs) + 1), "#L")
    return xs


def coll_src(rng, case):
    case["src"] = rng.choice(["none", "mapping", "iter"])
    if case["src"] == "mapping":
        case["items"] = coll_items(rng)
        case["mty"] = rng.choice(["dict", "dict", "mapping", "bad_items"])
    elif case["src"] == "iter":
        case["xs"] = coll_xs(rng, unhashable=True)
        case["fail"] = rng.random() < 0.2
    case["kw"] = coll_items(rng) if rng.random() < 0.3 else []


def coll_gen_ctr(rng):
    op = rng.choice(["new", "update", "update", "subtract", "count_py", "count_c", "count_c", "most_common",
                     "most_common", "elements", "copy", "reduce", "delitem", "getitem", "repr", "fromkeys",
                     "keep_positive", "pos", "neg", "add", "sub", "or", "and", "xor", "xor", "eq", "ne", "le",
                     "lt", "ge", "gt", "iadd", "isub", "ior", "iand", "ixor", "ixor",
                     "fromkeys", "xor_v", "xor_v", "xor_v", "ixor_v", "ixor_v", "ixor_v"])
    case = {"fn": "coll.ctr", "op": op, "a": coll_items(rng)}
    if op in ("xor_v", "ixor_v"):
        coll_gen_v(rng, case)
        return case
    if op in ("new", "update", "subtract"):
        coll_src(rng, case)
    if op in ("count_py", "count_c"):
        case["xs"] = coll_xs(rng, unhashable=True)
        case["fail"] = rng.random() < 0.2
        case["inst"] = rng.random() < 0.3
        case["slow"] = rng.random() < 0.3
    if op == "fromkeys":
        case["xs"] = coll_xs(rng)
        case["fail"] = rng.random() < 0.3
        case["cls"] = rng.choice(["Counter", "coll_SubCounter"])
        if rng.random() < 0.5:
            case["v"] = coll_int(rng)
    if op in ("delitem", "getitem"):
        case["e"] = rng.choice(coll_KEYS + ["#L"])
    if op == "most_common":
        case["n"] = rng.choice([None, None, 0, 1, 2, 3, 4, 5, 6, 7, 100, -1, -2, 2**63, -2**63])
    if op == "elements":
        case["a"] = coll_items(rng, small=True)
        if rng.random() < 0.1:
            case["a"].insert(rng.randrange(len(case["a"]) + 1),
                             ["z", rng.choice([2**63, -2**63 - 1, 2**64])])
    if op in ("add", "sub", "or", "and", "xor", "eq", "ne", "le", "lt", "ge", "gt"):
        r = rng.random()
        if r < 0.9:
            # bias towards equal/ordered pairs so that the comparisons are not all false
            case["b"] = coll_items(rng)
            if r < 0.3:
                d = dict(map(tuple, case["a"]))
                d.update({k: v + rng.randint(0, 1) for k, v in d.items()})
                case["b"] = [[k, v] for k, v in d.items()]
                rng.shuffle(case["b"])
            elif r < 0.45:
                case["b"] = [list(p) for p in case["a"] if p[1] != 0]
                rng.shuffle(case["b"])
    if op in ("iadd", "isub", "ior", "iand", "ixor"):
        case["bty"] = rng.choice(["Counter", "Counter", "Counter", "dict", "int"])
        case["b"] = coll_items(rng)
    return case


def coll_vint(rng):
    """A count for the `coll_V` cases: small, an edge int, or a value one of V's operators raises on."""
    r = rng.random()
    if r < 0.12:
        return rng.choice([91, 92, 93, 94])
    if r < 0.25:
        return rng.choice(coll_EDGE)
    return rng.randint(-4, 6)


def coll_vitems(rng):
    keys = rng.sample(coll_KEYS, rng.randint(0, len(coll_KEYS)))
    return [[k, coll_vint(rng)] for k in keys]


def coll_gen_v(rng, case):
    """`^` and `^=` with `coll_V` counts (raising `-`, `abs`, truth, `>`), subclass operands, and for `^=`
    a dict, an int, or a duck-typed operand whose `items()` may raise, yield an unhashable key, or end
    with an exception."""
    case["a"] = coll_vitems(rng)
    case["acls"] = rng.choice(["Counter", "coll_SubCounter"])
    if rng.random() < 0.3:
        d = dict(map(tuple, case["a"]))
        case["b"] = [[k, v + rng.randint(-1, 1) if v < 90 else v] for k, v in d.items()]
        rng.shuffle(case["b"])
    else:
        case["b"] = coll_vitems(rng)
    if case["op"] == "xor_v":
        case["bty"] = rng.choice(["Counter", "Counter", "coll_SubCounter", "int"])
    else:
        case["bty"] = rng.choice(["Counter", "Counter", "dict", "int", "io", "io"])
        if case["bty"] == "io":
            if rng.random() < 0.2:
                case["b"].insert(rng.randrange(len(case["b"]) + 1), ["#L", coll_vint(rng)])
            case["tail"] = rng.random() < 0.3


class coll_SubCounter(coll_collections.Counter):
    pass


class coll_V:
    """A count object: `-` raises ValueError on 91, `abs` ArithmeticError on 92, truth OSError on 93,
    `>` RuntimeError on 94 (the Lean `vNum`)."""
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = v

    def __sub__(self, o):
        if self.v == 91:
            raise ValueError("sub")
        return coll_V(self.v - (o.v if isinstance(o, coll_V) else o))

    def __abs__(self):
        if self.v == 92:
            raise ArithmeticError("abs")
        return coll_V(abs(self.v))

    def __bool__(self):
        if self.v == 93:
            raise OSError("bool")
        return self.v != 0

    def __gt__(self, o):
        if self.v == 94:
            raise RuntimeError("gt")
        return self.v > (o.v if isinstance(o, coll_V) else o)


class coll_IO:
    """A duck-typed `^=` operand: `items()` yields the pairs (`"#L"` as the unhashable `[1]`), then raises
    ValueError('boom') when `tail`; `other[k]` looks the hashable ones up."""

    def __init__(self, pairs, tail):
        self.pairs, self.tail = pairs, tail
        self.d = {k: v for k, v in pairs if k != "#L"}

    def items(self):
        for k, v in self.pairs:
            yield coll_el(k), v
        if self.tail:
            raise ValueError("boom")

    def __getitem__(self, k):
        return self.d[k]


def coll_venc(d):
    return [[k, v.v if isinstance(v, coll_V) else ["int", v]] for k, v in d.items()]


def coll_run_v(case):
    op = case["op"]
    cls = {"Counter": coll_collections.Counter, "coll_SubCounter": coll_SubCounter}
    a = coll_ctr([[k, coll_V(v)] for k, v in case["a"]], cls[case["acls"]])
    bv = [[k, coll_V(v)] for k, v in case["b"]]
    ty = case["bty"]
    if ty in cls:
        b = coll_ctr(bv, cls[ty])
    elif ty == "dict":
        b = dict(map(tuple, bv))
    elif ty == "io":
        b = coll_IO([tuple(p) for p in bv], case["tail"])
    else:
        b = 5
    if op == "xor_v":
        try:
            r = a.__xor__(b)
        except Exception as e:
            return {"ok": ["exc", type(e).__name__, str(e)]}
        if r is NotImplemented:
            return {"ok": "NI"}
        return {"ok": [type(r).__name__, r is not a and r is not b, coll_venc(r)]}
    try:
        r = coll_collections.Counter.__ixor__(a, b)
        exc, same = None, r is a
    except Exception as e:
        exc, same = [type(e).__name__, str(e)], None
    return {"ok": [type(a).__name__, coll_venc(a), exc, same]}


def coll_ctr(items, cls=None):
    c = (cls or coll_collections.Counter)()
    for k, v in items:
        dict.__setitem__(c, k, v)
    return c


def coll_enc(d):
    return [[k, v] for k, v in d.items()]


def coll_el(x):
    return [1] if x == "#L" else x


def coll_iter(xs, fail):
    for x in xs:
        yield coll_el(x)
    if fail:
        raise ValueError("boom")


class coll_Map(coll_abc.Mapping):
    """A Mapping that is not a dict: dict.update reads keys() and [] (bad: items() raises)."""
    def __init__(self, d, bad):
        self._d = d
        self._bad = bad

    def __getitem__(self, k):
        return self._d[k]

    def __iter__(self):
        return iter(self._d)

    def __len__(self):
        return len(self._d)

    def items(self):
        if self._bad:
            raise RuntimeError("items")
        return self._d.items()


def coll_src_arg(case):
    if case["src"] == "none":
        return None
    if case["src"] == "mapping":
        d = dict(map(tuple, case["items"]))
        mty = case.get("mty", "dict")
        return d if mty == "dict" else coll_Map(d, mty == "bad_items")
    return coll_iter(case["xs"], case.get("fail", False))


def coll_ipy_count(mapping, iterable):
    'Lib/collections/__init__.py:540-544, verbatim.'
    mapping_get = mapping.get
    for elem in iterable:
        mapping[elem] = mapping_get(elem, 0) + 1


class coll_SlowCounter(coll_collections.Counter):
    """Overrides `get`, which sends the C `_count_elements` down its slow path."""
    def get(self, *args):
        return super().get(*args)


def coll_out(thunk, state):
    """A mutating call: the state it leaves and the exception, as `[state, exc]`."""
    try:
        thunk()
        exc = None
    except Exception as e:
        exc = [type(e).__name__, str(e)]
    return [coll_enc(state), exc]


def coll_run_ctr(case):
    op = case["op"]
    if op in ("xor_v", "ixor_v"):
        return coll_run_v(case)
    a = coll_ctr(case["a"])
    Counter = coll_collections.Counter

    def body():
        if op == "new":
            return coll_enc(Counter(coll_src_arg(case), **dict(map(tuple, case["kw"]))))
        if op == "update":
            return coll_out(lambda: a.update(coll_src_arg(case), **dict(map(tuple, case["kw"]))), a)
        if op == "subtract":
            return coll_out(lambda: a.subtract(coll_src_arg(case), **dict(map(tuple, case["kw"]))), a)
        if op in ("count_py", "count_c"):
            m = coll_ctr(case["a"], coll_SlowCounter if case["slow"] else None)
            if case["inst"]:
                m.get = lambda k, d: dict.get(m, k, d) + 10
            f = coll_ipy_count if op == "count_py" else coll_collections._count_elements
            return coll_out(lambda: f(m, coll_iter(case["xs"], case["fail"])), m)
        if op == "most_common":
            r = a.most_common(case["n"]) if case["n"] is not None else a.most_common()
            return [list(p) for p in r]
        if op == "elements":
            out = []

            def drain():
                for x in a.elements():
                    out.append(x)
            r = coll_out(drain, {})
            return [out, r[1]]
        if op == "copy":
            c = a.copy()
            return [type(c).__name__, c is not a, coll_enc(c)]
        if op == "reduce":
            cls, args = a.__reduce__()
            assert len(args) == 1
            return [cls.__name__, type(args[0]).__name__, coll_enc(args[0])]
        if op == "delitem":
            del a[coll_el(case["e"])]
            return coll_enc(a)
        if op == "getitem":
            return a[coll_el(case["e"])]
        if op == "repr":
            return repr(a)
        if op == "fromkeys":
            C = {"Counter": Counter, "coll_SubCounter": coll_SubCounter}[case["cls"]]
            it = coll_iter(case["xs"], case["fail"])
            return coll_enc(C.fromkeys(it, case["v"]) if "v" in case else C.fromkeys(it))
        if op == "keep_positive":
            return coll_out(a._keep_positive, a)
        if op == "pos":
            return coll_enc(+a)
        if op == "neg":
            return coll_enc(-a)
        if op in ("add", "sub", "or", "and", "xor"):
            b = coll_ctr(case["b"]) if "b" in case else 5
            r = {"add": lambda: a + b, "sub": lambda: a - b, "or": lambda: a | b,
                 "and": lambda: a & b, "xor": lambda: a ^ b}[op]()
            return coll_enc(r)
        if op in ("eq", "ne", "le", "lt", "ge", "gt"):
            b = coll_ctr(case["b"]) if "b" in case else 5
            return {"eq": lambda: a == b, "ne": lambda: a != b, "le": lambda: a <= b,
                    "lt": lambda: a < b, "ge": lambda: a >= b, "gt": lambda: a > b}[op]()
        if op in ("iadd", "isub", "ior", "iand", "ixor"):
            ty = case["bty"]
            b = coll_ctr(case["b"]) if ty == "Counter" else (
                dict(map(tuple, case["b"])) if ty == "dict" else 5)
            f = {"iadd": Counter.__iadd__, "isub": Counter.__isub__, "ior": Counter.__ior__,
                 "iand": Counter.__iand__, "ixor": Counter.__ixor__}[op]
            return coll_out(lambda: f(a, b), a)
        raise AssertionError(op)
    return py_result(body)


class coll_CMMiss(coll_collections.ChainMap):
    def __missing__(self, key):
        return -1


class coll_UDPlain(coll_collections.UserDict):
    pass


class coll_UDMiss(coll_collections.UserDict):
    def __missing__(self, key):
        return -1


class coll_DictMiss(dict):
    def __missing__(self, key):
        return -1


class coll_UDRaise(coll_collections.UserDict):
    def __copy__(self):
        raise RuntimeError("nocopy")


class coll_UDRaiseMiss(coll_collections.UserDict):
    def __missing__(self, key):
        raise ValueError("miss")


def coll_pairs(case):
    for k, v in case["o"]:
        yield (k, v)
    if case.get("bad"):
        yield (1,)
    if case.get("fail"):
        raise ValueError("boom")


def coll_gen_pairs(items):
    for k, v in items:
        yield (k, v)
    raise ValueError("boom")


coll_UD_CLASSES = [coll_collections.UserDict, coll_UDPlain, coll_UDMiss]


def coll_d(items):
    return dict(map(tuple, items))


coll_CM_ODD_KEYS = ["a\\b", "it's", "q\"'x", "\t"]


def coll_gen_cm(rng):
    op = rng.choice(["new", "getitem", "get", "len", "iter", "contains", "bool", "repr", "repr_self",
                     "getitem_dd", "contains_dd", "fromkeys", "copy", "new_child", "parents", "setitem",
                     "delitem", "popitem", "pop", "clear", "ior", "ior", "or", "ror", "ror_bad"])
    n = rng.choice([0, 1, 1, 2, 2, 3, 4])
    keys = coll_KEYS + (coll_CM_ODD_KEYS if op in ("getitem", "delitem", "pop") else [])
    case = {"fn": "coll.cm", "op": op, "k": rng.choice(keys),
            "maps": [coll_items(rng, small=True) if rng.random() < 0.8 else [] for _ in range(n)]}
    if rng.random() < 0.4:
        case["d"] = rng.randint(-3, 3)
    if op in ("get", "getitem") and rng.random() < 0.5:
        case["sub"] = 1
    if op == "fromkeys":
        case["xs"] = coll_xs(rng)
        case["fail"] = rng.random() < 0.2
    if op in ("or", "ror", "new_child", "ior"):
        if rng.random() < 0.8:
            case["o"] = coll_items(rng, small=True)
    if op == "new_child":
        case["kw"] = coll_items(rng, small=True) if rng.random() < 0.5 else []
    if op == "ior":
        case["gen"] = rng.random() < 0.3
    return case


def coll_enc_cm(c):
    return [coll_enc(m) for m in c.maps]


class coll_BadMap(coll_abc.Mapping):
    """A Mapping whose [] raises, so dict(other) fails."""
    def __getitem__(self, k):
        raise LookupError("gi")

    def __iter__(self):
        return iter(["x"])

    def __len__(self):
        return 1


def coll_copy_bits(r, c):
    return [r is not c, r.maps[0] is not c.maps[0],
            len(r.maps) == len(c.maps) and all(x is y for x, y in zip(r.maps[1:], c.maps[1:])),
            coll_enc_cm(r)]


def coll_run_cm(case):
    op = case["op"]
    ChainMap = coll_collections.ChainMap
    cls = coll_CMMiss if case.get("sub") == 1 else ChainMap
    maps = [coll_d(m) for m in case["maps"]]
    c = cls(*maps)
    c.maps = maps
    k = case.get("k")
    d = case.get("d")

    def body():
        if op == "new":
            return coll_enc_cm(ChainMap(*maps))
        if op == "getitem":
            return c[k]
        if op in ("getitem_dd", "contains_dd"):
            if maps:
                c.maps = [coll_collections.defaultdict(int, maps[0])] + maps[1:]
            return c[k] if op == "getitem_dd" else (k in c)
        if op == "get":
            return c.get(k, d) if d is not None else c.get(k)
        if op == "len":
            return len(c)
        if op == "iter":
            return list(c)
        if op == "contains":
            return k in c
        if op == "bool":
            return bool(c)
        if op == "repr":
            return repr(c)
        if op == "repr_self":
            c.maps.append(c)
            return repr(c)
        if op == "fromkeys":
            return coll_enc_cm(ChainMap.fromkeys(coll_iter(case["xs"], case["fail"]), 0 if d is None else d))
        if op == "copy":
            return coll_copy_bits(c.copy(), c)
        if op == "new_child":
            m = coll_d(case["o"]) if "o" in case else None
            return coll_enc_cm(c.new_child(m, **coll_d(case["kw"])))
        if op == "parents":
            return coll_enc_cm(c.parents)
        if op == "setitem":
            c[k] = 0 if d is None else d
            return coll_enc_cm(c)
        if op == "delitem":
            del c[k]
            return coll_enc_cm(c)
        if op == "popitem":
            r = c.popitem()
            return [list(r), coll_enc_cm(c)]
        if op == "pop":
            r = c.pop(k, d) if d is not None else c.pop(k)
            return [r, coll_enc_cm(c)]
        if op == "clear":
            c.clear()
            return coll_enc_cm(c)
        if op == "ior":
            m0 = c.maps[0] if c.maps else None
            if "o" not in case:
                other = 5
            elif case.get("gen"):
                other = coll_gen_pairs(case["o"])
            else:
                other = coll_d(case["o"])
            try:
                r = c
                r |= other
                bits, exc = [r is c, r.maps[0] is m0], None
            except Exception as e:
                bits, exc = None, [type(e).__name__, str(e)]
            return [bits, coll_enc_cm(c), exc]
        if op == "ror_bad":
            return coll_enc_cm(ChainMap.__ror__(c, coll_BadMap()))
        if op == "or":
            return coll_copy_bits(c | (coll_d(case["o"]) if "o" in case else 5), c)
        if op == "ror":
            return coll_enc_cm((coll_d(case["o"]) if "o" in case else 5) | c)
        raise AssertionError(op)
    return py_result(body)


def coll_gen_ud(rng):
    op = rng.choice(["new", "len", "getitem", "setitem", "delitem", "iter", "contains", "get",
                     "repr", "or", "ror", "ior", "copy", "copy_dunder", "fromkeys", "pop",
                     "popitem", "setdefault", "clear", "items_contains", "reversed",
                     "dict_reversed", "dict_getitem",
                     "dict_pop", "dict_popitem", "dict_setdefault", "dict_items_contains",
                     "new_p", "getitem_p", "repr_self", "ior_p", "ior_p", "copy_p", "copy_p", "fromkeys_p"])
    case = {"fn": "coll.ud", "op": op, "a": coll_items(rng, small=True),
            "sub": rng.choice([0, 1, 2]), "k": rng.choice(coll_KEYS)}
    if op == "new_p":
        case["o"] = coll_items(rng, small=True)
        case["kw"] = coll_items(rng, small=True) if rng.random() < 0.5 else []
        case["bad"] = rng.random() < 0.2
        case["fail"] = rng.random() < 0.2
    if op == "ior_p":
        case["oty"] = rng.choice(["user", "dict", "gen", "int"])
        case["o"] = coll_items(rng, small=True)
    if op == "copy_p":
        case["raise"] = rng.random() < 0.3
    if op == "fromkeys_p":
        case["xs"] = coll_xs(rng)
        case["fail"] = rng.random() < 0.2
    if rng.random() < 0.5:
        case["d"] = rng.randint(-3, 3)
    if op in ("items_contains", "dict_items_contains") and rng.random() < 0.5:
        case["d"] = -1
    if op == "new":
        case["kw"] = coll_items(rng, small=True) if rng.random() < 0.5 else []
        if rng.random() < 0.7:
            case["o"] = coll_items(rng, small=True)
    if op in ("or", "ror"):
        case["oty"] = rng.choice(["user", "dict", "frozen", "int"])
        case["o"] = coll_items(rng, small=True)
    if op == "ior":
        case["o"] = coll_items(rng, small=True)
    if op == "fromkeys":
        case["xs"] = coll_xs(rng)
    return case


def coll_enc_ud(u):
    return [type(u).__name__, coll_enc(u.data)]


def coll_run_ud(case):
    op = case["op"]
    cls = coll_UD_CLASSES[case["sub"]]
    u = cls()
    u.data = coll_d(case["a"])
    k = case["k"]
    d = case.get("d")
    plain = (coll_DictMiss if case["sub"] == 2 else dict)(coll_d(case["a"]))

    def other():
        ty = case["oty"]
        if ty == "user":
            return coll_collections.UserDict(coll_d(case["o"]))
        if ty == "frozen":
            return frozendict(coll_d(case["o"]))
        return coll_d(case["o"]) if ty == "dict" else 5

    def body():
        if op == "new":
            src = coll_d(case["o"]) if "o" in case else None
            return coll_enc_ud(cls(src, **coll_d(case["kw"])))
        if op == "len":
            return len(u)
        if op == "getitem":
            return u[k]
        if op == "setitem":
            u[k] = 0 if d is None else d
            return coll_enc_ud(u)
        if op == "delitem":
            del u[k]
            return coll_enc_ud(u)
        if op == "iter":
            return list(u)
        if op == "contains":
            return k in u
        if op == "get":
            return u.get(k, d) if d is not None else u.get(k)
        if op == "repr":
            return repr(u)
        if op == "or":
            return coll_enc_ud(u | other())
        if op == "ror":
            if case["oty"] == "user":
                return coll_enc_ud(coll_collections.UserDict.__ror__(u, other()))
            return coll_enc_ud(other() | u)
        if op == "ior":
            r = u
            r |= coll_d(case["o"])
            return coll_enc_ud(r)
        if op == "copy":
            return coll_enc_ud(u.copy())
        if op == "copy_dunder":
            return coll_enc_ud(coll_copy.copy(u))
        if op == "fromkeys":
            return coll_enc_ud(cls.fromkeys(case["xs"], 0 if d is None else d))
        if op == "pop":
            r = u.pop(k, d) if d is not None else u.pop(k)
            return [r, coll_enc_ud(u)]
        if op == "popitem":
            r = u.popitem()
            return [list(r), coll_enc_ud(u)]
        if op == "setdefault":
            r = u.setdefault(k, 0 if d is None else d)
            return [r, coll_enc_ud(u)]
        if op == "clear":
            u.clear()
            return coll_enc_ud(u)
        if op == "items_contains":
            return (k, 0 if d is None else d) in u.items()
        if op == "reversed":
            return list(reversed(u))
        if op == "dict_reversed":
            return list(reversed(plain))
        if op == "dict_getitem":
            return plain[k]
        if op == "dict_pop":
            r = plain.pop(k, d) if d is not None else plain.pop(k)
            return [r, coll_enc(plain)]
        if op == "dict_popitem":
            r = plain.popitem()
            return [list(r), coll_enc(plain)]
        if op == "dict_setdefault":
            r = plain.setdefault(k, 0 if d is None else d)
            return [r, coll_enc(plain)]
        if op == "dict_items_contains":
            return (k, 0 if d is None else d) in plain.items()
        if op == "new_p":
            return coll_enc(cls(coll_pairs(case), **coll_d(case["kw"])).data)
        if op == "getitem_p":
            v = coll_UDRaiseMiss()
            v.data = coll_d(case["a"])
            return v[k]
        if op == "repr_self":
            u[k] = u
            return repr(u)
        if op == "ior_p":
            ty = case["oty"]
            o = {"user": lambda: coll_collections.UserDict(coll_d(case["o"])), "dict": lambda: coll_d(case["o"]),
                 "gen": lambda: coll_gen_pairs(case["o"]), "int": lambda: 5}[ty]()
            try:
                r = u
                r |= o
                assert r is u
                exc = None
            except Exception as e:
                exc = [type(e).__name__, str(e)]
            return [coll_enc_ud(u), exc]
        if op == "copy_p":
            v = (coll_UDRaise if case["raise"] else cls)()
            v.data = coll_d(case["a"])
            v.extra = 5
            try:
                c = v.copy()
                res = {"ok": [type(c).__name__, c is not v, c.data is not v.data, coll_enc(c.data),
                              len(vars(c)) - 1]}
            except Exception as e:
                res = {"exc": type(e).__name__, "msg": str(e)}
            return [coll_enc(v.data), res]
        if op == "fromkeys_p":
            return coll_enc_ud(cls.fromkeys(coll_iter(case["xs"], case["fail"]), 0 if d is None else d))
        raise AssertionError(op)
    return py_result(body)


class coll_ULPlain(coll_collections.UserList):
    pass


class coll_USPlain(coll_collections.UserString):
    pass


coll_IDX = [0, 1, 2, -1, -2, 3, 5, -5, 7, -7, 2**31, 2**63 - 1, -2**63, 2**63, -2**63 - 1, 2**64]


def coll_ints(rng):
    return [rng.randint(-2, 4) for _ in range(rng.randint(0, 7))]


def coll_slice_args(rng, case, names=("st", "sp", "se")):
    for name in names:
        if rng.random() < 0.6:
            v = rng.choice(coll_IDX)
            if name == names[-1] and v == 0 and rng.random() < 0.9:
                v = 1
            case[name] = v


def coll_slice_of(case, names=("st", "sp", "se")):
    return slice(*(case.get(n) for n in names))


class coll_BadBool:
    def __bool__(self):
        raise ValueError("b")


def coll_int_gen(xs, fail):
    yield from xs
    if fail:
        raise ValueError("boom")


class coll_RevList(list):
    """A list subclass whose __iter__ yields the items reversed."""
    def __iter__(self):
        return iter(list.__reversed__(self))


def coll_gen_ul(rng):
    op = rng.choice(["new", "repr", "lt", "le", "eq", "gt", "ge", "contains", "len", "getitem",
                     "getslice", "setitem", "setslice", "delitem", "delslice", "add", "radd",
                     "iadd", "mul", "imul", "copy", "copy_dunder", "append", "insert", "pop",
                     "remove", "clear", "count", "index", "reverse", "sort", "extend",
                     "gen_iadd", "gen_extend", "gen_add", "gen_radd", "gen_list_iadd", "init_sub",
                     "sort_p", "sort_p"])
    case = {"fn": "coll.ul", "op": op, "sub": rng.choice([0, 1]), "a": coll_ints(rng)}
    if op == "sort_p":
        case["npos"] = rng.choice([0, 0, 0, 1, 2, 3])
        if rng.random() < 0.6:
            case["rev"] = rng.choice([True, False, "bad"])
        case["keynone"] = rng.random() < 0.4
    if op.startswith("gen_") or op == "init_sub":
        case["o"] = coll_ints(rng)
        case["fail"] = rng.random() < 0.5
    if op in ("contains", "setitem", "append", "insert", "remove", "count", "index"):
        case["x"] = rng.randint(-2, 5)
    if op in ("getitem", "setitem", "delitem", "insert", "mul", "imul"):
        case["i"] = rng.choice(coll_IDX)
    if op in ("mul", "imul"):
        case["i"] = rng.choice([0, 1, 2, 3, -1, -2**63, 2**63, 2**62, 2**63 - 1])
        if rng.random() < 0.3:
            case["a"] = []
        # a one-item list times a huge count is a real allocation attempt in both sides
        if len(case["a"]) == 1 and case["i"] in (2**62, 2**63 - 1):
            case["i"] = 2
    if op == "pop" and rng.random() < 0.6:
        case["i"] = rng.choice(coll_IDX)
    if op in ("getslice", "setslice", "delslice"):
        coll_slice_args(rng, case)
    if op == "index":
        coll_slice_args(rng, case, ("st", "sp"))
    if op == "sort":
        case["r"] = rng.random() < 0.5
    if op == "setslice":
        case["o"] = coll_ints(rng)
    if op in ("new", "lt", "le", "eq", "gt", "ge", "add", "radd", "iadd", "extend"):
        if op != "new" or rng.random() < 0.8:
            case["oty"] = rng.choice(["user", "list", "tuple", "int"])
            case["o"] = coll_ints(rng)
            if rng.random() < 0.3:
                case["o"] = list(case["a"])
    return case


def coll_enc_ul(u):
    return [type(u).__name__, list(u.data)]


def coll_opnd(case):
    ty = case["oty"]
    if ty == "user":
        return coll_collections.UserList(case["o"])
    if ty == "list":
        return list(case["o"])
    return tuple(case["o"]) if ty == "tuple" else 5


def coll_run_ul(case):
    op = case["op"]
    cls = coll_ULPlain if case["sub"] else coll_collections.UserList
    u = cls(case["a"])
    x = case.get("x", 0)
    i = case.get("i", 0)

    def body():
        if op == "new":
            return coll_enc_ul(cls(coll_opnd(case)) if "oty" in case else cls())
        if op == "repr":
            return repr(u)
        if op in ("lt", "le", "eq", "gt", "ge"):
            o = coll_opnd(case)
            return {"lt": lambda: u < o, "le": lambda: u <= o, "eq": lambda: u == o,
                    "gt": lambda: u > o, "ge": lambda: u >= o}[op]()
        if op == "contains":
            return x in u
        if op == "len":
            return len(u)
        if op == "getitem":
            return u[i]
        if op == "getslice":
            return coll_enc_ul(u[coll_slice_of(case)])
        if op == "setitem":
            u[i] = x
            return coll_enc_ul(u)
        if op == "setslice":
            u[coll_slice_of(case)] = case["o"]
            return coll_enc_ul(u)
        if op == "delitem":
            del u[i]
            return coll_enc_ul(u)
        if op == "delslice":
            del u[coll_slice_of(case)]
            return coll_enc_ul(u)
        if op == "add":
            return coll_enc_ul(u + coll_opnd(case))
        if op == "radd":
            o = coll_opnd(case)
            return coll_enc_ul(u.__radd__(o))
        if op == "iadd":
            r = u
            r += coll_opnd(case)
            return coll_enc_ul(r)
        if op == "mul":
            return coll_enc_ul(u * i)
        if op == "imul":
            r = u
            r *= i
            return coll_enc_ul(r)
        if op == "copy":
            return coll_enc_ul(u.copy())
        if op == "copy_dunder":
            return coll_enc_ul(coll_copy.copy(u))
        if op == "append":
            u.append(x)
            return coll_enc_ul(u)
        if op == "insert":
            u.insert(i, x)
            return coll_enc_ul(u)
        if op == "pop":
            r = u.pop(i) if "i" in case else u.pop()
            return [r, coll_enc_ul(u)]
        if op == "remove":
            u.remove(x)
            return coll_enc_ul(u)
        if op == "clear":
            u.clear()
            return coll_enc_ul(u)
        if op == "count":
            return u.count(x)
        if op == "index":
            return u.index(x, *[v for v in (case.get("st", 0), case.get("sp", 2**63 - 1))])
        if op == "reverse":
            u.reverse()
            return coll_enc_ul(u)
        if op == "sort":
            u.sort(reverse=case["r"])
            return coll_enc_ul(u)
        if op == "extend":
            u.extend(coll_opnd(case))
            return coll_enc_ul(u)
        if op in ("gen_iadd", "gen_extend", "gen_list_iadd"):
            it = coll_int_gen(case["o"], case["fail"])
            tgt = list(u.data) if op == "gen_list_iadd" else u
            try:
                if op == "gen_extend":
                    tgt.extend(it)
                else:
                    tgt += it
                exc = None
            except Exception as e:
                exc = [type(e).__name__, str(e)]
            return [list(tgt) if op == "gen_list_iadd" else coll_enc_ul(u), exc]
        if op == "gen_add":
            return coll_enc_ul(u + coll_int_gen(case["o"], case["fail"]))
        if op == "gen_radd":
            return coll_enc_ul(u.__radd__(coll_int_gen(case["o"], case["fail"])))
        if op == "sort_p":
            kw = {}
            if case.get("keynone"):
                kw["key"] = None
            if "rev" in case:
                kw["reverse"] = coll_BadBool() if case["rev"] == "bad" else case["rev"]
            try:
                u.sort(*[1] * case["npos"], **kw)
                exc = None
            except Exception as e:
                exc = [type(e).__name__, str(e)]
            return [coll_enc_ul(u), exc]
        if op == "init_sub":
            return coll_enc_ul(type(u)(coll_RevList(case["o"])))
        raise AssertionError(op)
    return py_result(body)


coll_ALPHA = "abAB12 -_\t\n"
coll_UNI = [233, 0x2003, 0x3000, 0x85, 0x2028, 0x1f600, 0xff21]
coll_NUMS = ["12", " 7 ", "-3", "+4", "abc", "", "1_0", "1__0", "_1", "5"]


def coll_cps(rng, ascii_only=True, n=8):
    out = [ord(rng.choice(coll_ALPHA)) for _ in range(rng.randint(0, n))]
    if not ascii_only and rng.random() < 0.3:
        out[rng.randint(0, len(out)):0] = [rng.choice(coll_UNI)]
    return out


def coll_sarg(rng, s=None):
    r = rng.random()
    if s is None:
        s = coll_cps(rng, n=3)
    if r < 0.45:
        return {"k": "str", "s": s}
    if r < 0.85:
        return {"k": "user", "s": s}
    return {"k": "int", "s": [53]}


def coll_arg_of(a):
    if a is None:
        return None
    if a["k"] == "int":
        return 5
    t = "".join(map(chr, a["s"]))
    return coll_collections.UserString(t) if a["k"] == "user" else t


def coll_gen_us(rng):
    case_ops = ["capitalize", "casefold", "lower", "upper", "swapcase", "title"]
    pred_ops = ["isalpha", "isalnum", "isascii", "isdecimal", "isdigit", "isidentifier", "islower",
                "isnumeric", "isprintable", "isspace", "istitle", "isupper"]
    op = rng.choice(case_ops + pred_ops + [
        "new", "str", "getnewargs", "add", "radd", "rmod", "replace_kw", "str_replace_kw",
        "dformat", "encode_none", "eq", "lt", "le", "gt", "ge", "center", "ljust", "rjust", "zfill",
        "expandtabs", "count", "find", "rfind", "index", "rindex", "startswith", "endswith",
        "removeprefix", "removesuffix", "partition", "rpartition", "replace", "split", "rsplit",
        "splitlines", "strip", "lstrip", "rstrip", "join", "contains", "mul", "getitem", "getslice",
        "format", "format_map", "mod", "translate", "encode", "len", "hash", "repr", "toInt",
        "toFloat", "toComplex"] * 2)
    ascii_only = op not in ("count", "find", "rfind", "index", "rindex", "partition", "rpartition",
                            "split", "rsplit", "splitlines", "strip", "lstrip", "rstrip",
                            "replace", "len", "getitem", "getslice", "startswith", "endswith")
    s = coll_cps(rng, ascii_only)
    case = {"fn": "coll.us", "op": op, "sub": rng.choice([0, 1]), "s": s,
            "plain": rng.random() < 0.15}
    sub = s[rng.randint(0, len(s)):][:rng.randint(0, 3)] if rng.random() < 0.6 else None
    if op in ("new", "add", "radd", "eq", "lt", "le", "gt", "ge", "count", "find", "rfind",
              "index", "rindex", "removeprefix", "removesuffix", "partition", "rpartition",
              "contains", "startswith", "endswith", "replace", "replace_kw", "str_replace_kw"):
        case["a"] = coll_sarg(rng, sub)
    if op in ("replace", "replace_kw", "str_replace_kw"):
        case["b"] = coll_sarg(rng)
        if rng.random() < 0.6:
            case["w"] = rng.choice([-1, 0, 1, 2])
    if op in ("replace_kw", "str_replace_kw"):
        case["kw"] = rng.choice(["count", "maxsplit", "n"])
        case["w"] = rng.choice([0, 1, 2])
    if op in ("startswith", "endswith") and rng.random() < 0.3:
        case["tup"] = [coll_cps(rng, n=2) for _ in range(rng.randint(0, 3))]
    if op in ("count", "find", "rfind", "index", "rindex", "startswith", "endswith"):
        coll_slice_args(rng, case, ("st", "en"))
    if op in ("split", "rsplit", "strip", "lstrip", "rstrip") and rng.random() < 0.7:
        a = coll_sarg(rng, sub)
        if op in ("split", "rsplit") and rng.random() < 0.1:
            a["s"] = []
        case["a"] = a
    if op in ("split", "rsplit"):
        case["w"] = rng.choice([-1, -1, 0, 1, 2, 2**63 - 1])
    if op in ("center", "ljust", "rjust", "zfill", "expandtabs", "mul", "getitem"):
        case["w"] = rng.choice([0, 1, 2, 3, 5, 9, 12, -1, -2])
    if op == "mul" and rng.random() < 0.2 and len(s) != 1:
        case["w"] = rng.choice([2**62, 2**63 - 1, 2**63, -2**63 - 1])
    if op == "getitem" and rng.random() < 0.2:
        case["w"] = rng.choice(coll_IDX)
    if op in ("center", "ljust", "rjust") and rng.random() < 0.6:
        case["fill"] = coll_sarg(rng, coll_cps(rng, n=2))
    if op == "splitlines":
        case["keep"] = rng.random() < 0.5
    if op == "join":
        case["items"] = [coll_sarg(rng) if rng.random() < 0.4 else {"k": "str", "s": coll_cps(rng, n=3)}
                         for _ in range(rng.randint(0, 4))]
    if op == "getslice":
        coll_slice_args(rng, case, ("st", "en", "se"))
    if op == "format":
        case["s"] = list(map(ord, rng.choice(["x", "{}", "{}{}", "{0}", "{1}", "", "{a}", "{0}{a}"])))
        case["args"] = coll_ints(rng)[:2]
        case["kw"] = [["a", rng.randint(0, 9)]] if rng.random() < 0.5 else []
    if op == "format_map":
        case["s"] = list(map(ord, rng.choice(["x", "{a}", "{b}", ""])))
        case["m"] = [["a", rng.randint(0, 9)]]
        case["miss"] = rng.random() < 0.4
    if op == "mod":
        case["mk"] = rng.choice(["tuple", "single", "mapping", "user"])
        if case["mk"] == "mapping":
            case["s"] = list(map(ord, rng.choice(["x", "%(a)s", "%(a)d", "%%", "%(b)s"])))
            case["m"] = [["a", rng.randint(0, 9)]]
        elif case["mk"] == "user":
            case["s"] = list(map(ord, rng.choice(["x", "%s", "x%sy"])))
            case["us"] = coll_cps(rng, n=3)
        else:
            case["s"] = list(map(ord, rng.choice(["x", "%d", "%s%d", "%%", "", "%d%%"])))
            case["args"] = coll_ints(rng)[:2]
            case["v"] = rng.randint(-5, 5)
    if op == "rmod":
        case["t"] = list(map(ord, rng.choice(["5", "%s", "x%sy", "%s%s"])))
    if op == "translate":
        case["tk"] = rng.choice(["dict", "dict", "list", "bad"])
        if case["tk"] == "list":
            case["t"] = [[i, rng.choice([None, 120, "yz", i])] for i in range(rng.randint(0, 100))]
        else:
            case["t"] = [[ord(rng.choice(coll_ALPHA)), rng.choice([None, 120, "yz", ""])]
                         for _ in range(rng.randint(0, 3))]
            case["t"] = list({p[0]: p for p in case["t"]}.values())
        case["n"] = rng.choice([1, 1, 1, 1, 0, 2])
    if op == "encode":
        case["enc"] = rng.choice(["utf-8", "ascii", "nope"])
        case["err"] = rng.choice(["strict", "ignore"])
    if op == "dformat":
        case["spec"] = rng.choice(["", ">5", "s"])
    if op in ("toInt", "toFloat", "toComplex"):
        case["s"] = list(map(ord, rng.choice(coll_NUMS)))
    return case


def coll_enc_us(r):
    if isinstance(r, coll_collections.UserString):
        return {"us": [type(r).__name__, list(map(ord, r.data))]}
    if isinstance(r, bool) or isinstance(r, int):
        return r
    if isinstance(r, str):
        return {"str": list(map(ord, r))}
    if isinstance(r, bytes):
        return {"bytes": list(r)}
    if isinstance(r, list):
        return {"strs": [list(map(ord, x)) for x in r]}
    if isinstance(r, tuple):
        return {"tup": [list(map(ord, x)) for x in r]}
    raise AssertionError(type(r))


class coll_FMiss(dict):
    def __missing__(self, key):
        return -1


class coll_BadTable:
    def __getitem__(self, k):
        raise ValueError("t")


def coll_run_us(case):
    op = case["op"]
    t = "".join(map(chr, case["s"]))
    plain = case.get("plain") and op not in ("new", "str", "getnewargs", "add", "radd", "rmod",
                                             "replace_kw", "str_replace_kw", "dformat",
                                             "encode_none")
    u = t if plain else (coll_USPlain if case["sub"] else coll_collections.UserString)(t)
    a = coll_arg_of(case.get("a"))
    w = case.get("w")
    fill = coll_arg_of(case.get("fill"))
    st, en = case.get("st"), case.get("en")
    pad = () if "fill" not in case else (fill,)

    def se():
        # defaults when absent; None is accepted and means the same
        return (0 if st is None else st, 2**63 - 1 if en is None else en)

    def affix():
        if "tup" in case:
            return tuple("".join(map(chr, p)) for p in case["tup"])
        return a

    def body():
        if op == "new":
            return coll_enc_us(type(u)(a))
        if op == "str":
            return coll_enc_us(str(u))
        if op == "getnewargs":
            return coll_enc_us(u.__getnewargs__()[0])
        if op == "add":
            return coll_enc_us(u + a)
        if op == "radd":
            return coll_enc_us(u.__radd__(a))
        if op == "rmod":
            return coll_enc_us(5 % u if case["t"] == [53] else u.__rmod__("".join(map(chr, case["t"]))))
        if op == "replace_kw":
            return coll_enc_us(u.replace(a, coll_arg_of(case["b"]), **{case["kw"]: w}))
        if op == "str_replace_kw":
            return coll_enc_us(t.replace(a, coll_arg_of(case["b"]), **{case["kw"]: w}))
        if op == "dformat":
            return coll_enc_us(format(u, case["spec"]))
        if op == "encode_none":
            return coll_enc_us(u.encode(None, None))
        if op in ("eq", "lt", "le", "gt", "ge"):
            return {"eq": lambda: u == a, "lt": lambda: u < a, "le": lambda: u <= a,
                    "gt": lambda: u > a, "ge": lambda: u >= a}[op]()
        if op in ("capitalize", "casefold", "lower", "upper", "swapcase", "title", "isalpha",
                  "isalnum", "isascii", "isdecimal", "isdigit", "isidentifier", "islower",
                  "isnumeric", "isprintable", "isspace", "istitle", "isupper"):
            return coll_enc_us(getattr(u, op)())
        if op in ("center", "ljust", "rjust"):
            return coll_enc_us(getattr(u, op)(w, *pad))
        if op in ("zfill", "expandtabs"):
            return coll_enc_us(getattr(u, op)(w))
        if op in ("count", "find", "rfind", "index", "rindex"):
            return coll_enc_us(getattr(u, op)(a, *se()))
        if op in ("startswith", "endswith"):
            return coll_enc_us(getattr(u, op)(affix(), *se()))
        if op in ("removeprefix", "removesuffix", "partition", "rpartition"):
            return coll_enc_us(getattr(u, op)(a))
        if op == "replace":
            return coll_enc_us(u.replace(a, coll_arg_of(case["b"]), -1 if w is None else w))
        if op in ("split", "rsplit"):
            return coll_enc_us(getattr(u, op)(a, w))
        if op == "splitlines":
            return coll_enc_us(u.splitlines(case["keep"]))
        if op in ("strip", "lstrip", "rstrip"):
            return coll_enc_us(getattr(u, op)(a))
        if op == "join":
            return coll_enc_us(u.join([coll_arg_of(x) for x in case["items"]]))
        if op == "contains":
            return a in u
        if op == "mul":
            return coll_enc_us(u * w)
        if op == "getitem":
            return coll_enc_us(u[w])
        if op == "getslice":
            return coll_enc_us(u[slice(st, en, case.get("se"))])
        if op == "format":
            return coll_enc_us(u.format(*case["args"], **coll_d(case["kw"])))
        if op == "format_map":
            m = (coll_FMiss if case["miss"] else dict)(coll_d(case["m"]))
            return coll_enc_us(u.format_map(m))
        if op == "mod":
            mk = case["mk"]
            if mk == "tuple":
                return coll_enc_us(u % tuple(case["args"]))
            if mk == "single":
                return coll_enc_us(u % case["v"])
            if mk == "mapping":
                return coll_enc_us(u % coll_d(case["m"]))
            return coll_enc_us(u % coll_collections.UserString("".join(map(chr, case["us"]))))
        if op == "translate":
            tk = case["tk"]
            if tk == "list":
                table = [v for _, v in case["t"]]
            elif tk == "bad":
                table = coll_BadTable()
            else:
                table = coll_d(case["t"])
            return coll_enc_us(u.translate(*([table] * case["n"])))
        if op == "encode":
            return coll_enc_us(u.encode(case["enc"], case["err"]))
        if op == "len":
            return len(u)
        if op == "hash":
            return 0 if hash(u) == hash(t) else 1
        if op == "repr":
            return {"text": repr(u)}
        if op == "toInt":
            return int(u)
        if op == "toFloat":
            return {"text": repr(float(u))}
        if op == "toComplex":
            return {"text": repr(complex(u))}
        raise AssertionError(op)
    r = py_result(body)
    return r


coll_NT_NAMES = ["a", "b", "x", "y", "z", "count", "index", "match", "type", "self", "_a", "__b",
                 "_0", "_1", "class", "def", "None", "True", "1x", "a b", "", "a-b", "a_b",
                 "ﬁ", "fi", "a＿b", "\U0001d41d\U0001d41e\U0001d41f",
                 "\U0001d40d\U0001d428\U0001d427\U0001d41e", "\U0001d41a"]
coll_NT_GOOD = ["a", "b", "x", "y", "z", "count", "match", "self", "c1", "a_b"]
coll_NT_TYPES = ["T", "Point", "_T", "ﬁ", "class", "1x", "", "a b", "None"]
coll_NT_FSTRS = ["a b", "a,b", "a, b c", "  ", "", "a\tb\nc", "x,,y", "a a", "a,_b"]


def coll_gen_nt(rng):
    op = rng.choice(["create", "create", "call", "make", "replace", "repr", "asdict", "getnewargs",
                     "getattr", "roundtrip"])
    case = {"fn": "coll.nt", "op": op, "rename": rng.random() < 0.4}
    case["typename"] = "T" if op != "create" or rng.random() < 0.7 else rng.choice(coll_NT_TYPES)
    pool = coll_NT_NAMES if rng.random() < 0.5 else coll_NT_GOOD
    if rng.random() < 0.15:
        case["fstr"] = rng.choice(coll_NT_FSTRS)
        names = case["fstr"].replace(",", " ").split()
    else:
        names = [rng.choice(pool) for _ in range(rng.randint(0, 5))]
        if rng.random() < 0.6:
            names = list(dict.fromkeys(names))
        case["fields"] = names
    if rng.random() < 0.4:
        case["defaults"] = [rng.randint(0, 9) for _ in range(rng.randint(0, len(names) + 1))]
    n = len(names)
    if op == "call":
        case["vals"] = [rng.randint(0, 9) for _ in range(rng.randint(0, n + 1))]
        case["kw"] = [[rng.choice(names + ["q"]), rng.randint(0, 9)]
                      for _ in range(rng.randint(0, 2))]
        case["kw"] = [[k, v] for k, v in dict(case["kw"]).items()]
    else:
        case["vals"] = [rng.randint(0, 9) for _ in range(n)]
    if op == "make" and rng.random() < 0.3:
        case["vals"].append(1)
    if op == "replace":
        case["kw"] = [[rng.choice(names + ["q", "r"]), rng.randint(0, 9)]
                      for _ in range(rng.randint(0, 2))]
        case["kw"] = [[k, v] for k, v in dict(case["kw"]).items()]
    if op == "getattr":
        case["name"] = rng.choice(names + ["nope"])
    return case


def coll_run_nt(case):
    op = case["op"]
    fields = case.get("fstr", case.get("fields"))
    defaults = case.get("defaults")

    def body():
        T = coll_collections.namedtuple(case["typename"], fields, rename=case["rename"],
                                        defaults=defaults, module="m")
        assert T.__match_args__ == T._fields
        if op == "create":
            d = T.__new__.__defaults__
            return {"typename": T.__name__, "fields": list(T._fields),
                    "args": list(T.__new__.__code__.co_varnames[1:]),
                    "defaults": list(d) if d else [],
                    "fd": [[k, v] for k, v in T._field_defaults.items()], "doc": T.__doc__,
                    "newdoc": T.__new__.__doc__}
        vals = case["vals"]
        if op == "call":
            return list(T(*vals, **coll_d(case["kw"])))
        if op == "make":
            return list(T._make(vals))
        p = T._make(vals)
        if op == "replace":
            return list(p._replace(**coll_d(case["kw"])))
        if op == "repr":
            return repr(p)
        if op == "asdict":
            return coll_enc(p._asdict())
        if op == "getnewargs":
            return list(p.__getnewargs__())
        if op == "getattr":
            return getattr(p, case["name"])
        if op == "roundtrip":
            return list(T(**p._asdict()))
        raise AssertionError(op)
    return py_result(body)


coll_GENS = [coll_gen_ctr, coll_gen_cm, coll_gen_ud, coll_gen_ul, coll_gen_us, coll_gen_nt]
from test.support import import_helper as coll_import_helper  # noqa: E402
coll_pycoll = coll_import_helper.import_fresh_module('collections', blocked=['_collections'])
coll_POD = coll_pycoll.OrderedDict
assert hasattr(coll_POD.__setitem__, "__code__") and coll_POD is not coll_collections.OrderedDict


def coll_gen_od(rng):
    keys = coll_KEYS[:4]
    ops = []
    for _ in range(rng.randint(0, 9)):
        op = rng.choice(["set", "set", "set", "del", "pop", "popd", "popitem", "move", "setdefault",
                         "clear", "update"])
        k = rng.choice(keys + (["#L"] if rng.random() < 0.05 else []))
        ops.append([op, k, rng.randint(-3, 3), rng.random() < 0.5])
    fin = rng.choice(["none", "eq_od", "eq_dict", "repr", "reduce", "copy", "or", "ror", "fromkeys",
                      "iter_del", "views", "views", "init_kw",
                      "init2", "init2", "init2", "ior2", "ior2", "or2", "or2", "ror2", "ror2"])
    case = {"fn": "coll.od", "ops": ops, "fin": fin, "perm": rng.random() < 0.5,
            "xs": [rng.choice(keys) for _ in range(rng.randint(0, 4))],
            "ps": [[rng.choice(keys), rng.randint(-3, 3)] for _ in range(rng.randint(0, 4))],
            "kw": [[k, rng.randint(-3, 3)] for k in rng.sample(keys, rng.randint(0, 3))]}
    if fin in ("init2", "ior2", "or2", "ror2"):
        case["cls"] = rng.choice(["POD", "POD", "SubSet", "SubInit"])
        case["arg"] = coll_gen_odarg(rng, fin)
        case["kw"] = [[k, rng.randint(-3, 3)] for k in rng.sample(coll_KEYS[:5], rng.randint(0, 3))] \
            if fin == "init2" and rng.random() < 0.5 else []
    return case


def coll_gen_odarg(rng, fin):
    """The argument of `__init__`/`|=`/`|`/reflected `|`: a dict, a frozendict, a dict subclass with its own
    `__iter__`/`__getitem__`, a non-dict Mapping, an object with `keys()` (whose call may raise), one whose
    `__getattr__` raises, an iterable of pairs (bad items included), or an int."""
    kinds = ["dict", "fdict", "dsub", "map", "keys", "keyscall", "gattr", "pairs", "int"]
    k = rng.choice(kinds if fin in ("init2", "ior2") else ["dict", "dict", "fdict", "dsub", "dsub", "map", "pairs"])
    vals = [[x, rng.randint(-3, 3)] for x in rng.sample(coll_KEYS[:5], rng.randint(0, 4))]
    a = {"k": k, "vals": vals, "fail": None, "tail": rng.random() < 0.2}
    if k in ("dsub", "map", "keys") and vals and rng.random() < 0.3:
        a["fail"] = rng.choice(vals)[0]
    if k in ("map", "keys"):
        ks = [p[0] for p in vals]
        if ks and rng.random() < 0.3:
            ks.insert(rng.randrange(len(ks) + 1), rng.choice(ks))
        if rng.random() < 0.15:
            ks.insert(rng.randrange(len(ks) + 1), "#L")
        a["keys"] = ks
    if k == "pairs":
        ps = []
        for _ in range(rng.randint(0, 5)):
            r = rng.random()
            ps.append("bad3" if r < 0.07 else "badint" if r < 0.14 else
                      ["#L" if r < 0.2 else rng.choice(coll_KEYS[:5]), rng.randint(-3, 3)])
        a["pairs"] = ps
    return a


class coll_ODSubSet(coll_POD):
    def __setitem__(self, k, v):
        if k == "e":
            raise RuntimeError("si")
        super().__setitem__(k, v)


class coll_ODSubInit(coll_POD):
    def __init__(self, other=(), /, **kw):
        super().__init__()
        self["z"] = 0
        self.update(other, **kw)


class coll_ODMap(coll_abc.Mapping):
    def __init__(self, keys, vals, fail, tail):
        self.ks, self.d, self.fail, self.tail = keys, dict(map(tuple, vals)), fail, tail

    def __iter__(self):
        for k in self.ks:
            yield coll_el(k)
        if self.tail:
            raise ValueError("itail")

    def __getitem__(self, k):
        if k == self.fail:
            raise LookupError("gi")
        if isinstance(k, list):
            return 7
        return self.d[k]

    def __len__(self):
        return len(self.ks)


class coll_ODKeys:
    def __init__(self, keys, vals, fail, tail, kraise):
        self.m, self.kraise = coll_ODMap(keys, vals, fail, tail), kraise

    def keys(self):
        if self.kraise:
            raise OSError("keys")
        return iter(self.m)

    def __getitem__(self, k):
        return self.m[k]


class coll_ODDSub(dict):
    def __init__(self, vals, fail, tail):
        dict.__init__(self, map(tuple, vals))
        self.fail, self.tail = fail, tail

    def __iter__(self):
        yield from list(dict.keys(self))
        if self.tail:
            raise ValueError("itail")

    def __getitem__(self, k):
        if k == self.fail:
            raise LookupError("gi")
        return dict.__getitem__(self, k)


class coll_ODGA:
    def __getattr__(self, n):
        raise ValueError("ga")


def coll_odarg(a):
    k = a["k"]
    if k == "dict":
        return dict(map(tuple, a["vals"]))
    if k == "fdict":
        return frozendict(map(tuple, a["vals"]))
    if k == "dsub":
        return coll_ODDSub(a["vals"], a["fail"], a["tail"])
    if k == "map":
        return coll_ODMap(a["keys"], a["vals"], a["fail"], a["tail"])
    if k in ("keys", "keyscall"):
        return coll_ODKeys(a.get("keys", [p[0] for p in a["vals"]]), a["vals"], a["fail"], a["tail"],
                           k == "keyscall")
    if k == "gattr":
        return coll_ODGA()
    if k == "pairs":
        def gen():
            for p in a["pairs"]:
                yield ("x", 1, 0) if p == "bad3" else 5 if p == "badint" else (coll_el(p[0]), p[1])
            if a["tail"]:
                raise ValueError("itail")
        return gen()
    return 5


coll_OD_CLASSES = {"POD": coll_POD, "SubSet": coll_ODSubSet, "SubInit": coll_ODSubInit}


def coll_od_items(o):
    return [[k, dict.__getitem__(o, k)] for k in o]


def coll_run_od(case):
    od = coll_OD_CLASSES[case.get("cls", "POD")]()
    results = []
    exc = None
    for op, k, v, flag in case["ops"]:
        key = coll_el(k)
        try:
            if op == "set":
                od[key] = v
                r = None
            elif op == "del":
                del od[key]
                r = None
            elif op == "pop":
                r = od.pop(key)
            elif op == "popd":
                r = od.pop(key, v)
            elif op == "popitem":
                r = list(od.popitem(last=flag))
            elif op == "move":
                od.move_to_end(key, last=flag)
                r = None
            elif op == "setdefault":
                r = od.setdefault(key, v)
            elif op == "clear":
                od.clear()
                r = None
            else:
                od.update([(key, v), ("b", v + 1)])
                r = None
            results.append(r)
        except Exception as e:
            exc = [type(e).__name__, str(e)]
            break
    fin = case["fin"]
    try:
        if fin == "eq_od":
            items = coll_od_items(od)
            if case["perm"] and len(items) > 1:
                items = items[1:] + items[:1]
            out = od == coll_POD(items)
        elif fin == "eq_dict":
            items = coll_od_items(od)
            if case["perm"]:
                items = items[::-1]
            out = od == dict(items)
        elif fin == "repr":
            out = repr(od)
        elif fin == "reduce":
            cls, args, state, lst, it = od.__reduce__()
            out = [cls.__name__, list(args), state, lst, [list(p) for p in it]]
        elif fin == "copy":
            c = od.copy()
            out = [c is not od, type(c).__name__, coll_od_items(c)]
        elif fin == "or":
            out = coll_od_items(od | {"c": 9, "a": 8})
        elif fin == "ror":
            out = coll_od_items({"c": 9, "a": 8} | od)
        elif fin == "fromkeys":
            out = coll_od_items(coll_POD.fromkeys(case["xs"], 1))
        elif fin == "views":
            def three(rev):
                ks = list(reversed(od.keys())) if rev else list(od.keys())
                its = [list(p) for p in (reversed(od.items()) if rev else od.items())]
                vs = list(reversed(od.values())) if rev else list(od.values())
                return [{"ok": ks}, {"ok": its}, {"ok": vs}]
            out = [three(False), three(True)]
        elif fin == "init_kw":
            out = coll_od_items(coll_POD([tuple(p) for p in case["ps"]], **dict(map(tuple, case["kw"]))))
        elif fin in ("init2", "ior2", "or2", "ror2"):
            arg = coll_odarg(case["arg"])
            try:
                if fin == "init2":
                    coll_POD.__init__(od, arg, **dict(map(tuple, case["kw"])))
                    out = [None]
                elif fin == "ior2":
                    out = [coll_POD.__ior__(od, arg) is od]
                else:
                    before = coll_od_items(od)
                    r = coll_POD.__or__(od, arg) if fin == "or2" else coll_POD.__ror__(od, arg)
                    out = ["NI"] if r is NotImplemented else \
                        [type(r).__name__, r is not od, coll_od_items(r), coll_od_items(od) == before]
            except Exception as e:
                out = ["exc", type(e).__name__, str(e)]
        elif fin == "iter_del":
            it = iter(od)
            got = []
            try:
                k = next(it)
                got.append(k)
                del od[k]
                got.extend(it)
                out = [got, None]
            except StopIteration:
                out = [got, None]
            except Exception as e:
                out = [got, [type(e).__name__, str(e)]]
        else:
            out = None
        fin_res = {"ok": out}
    except Exception as e:
        fin_res = {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": [list(od), list(reversed(od)), coll_od_items(od), results, exc, fin_res]}


coll_RUNS = {"coll.od": coll_run_od, "coll.ctr": coll_run_ctr, "coll.cm": coll_run_cm, "coll.ud": coll_run_ud,
             "coll.ul": coll_run_ul, "coll.us": coll_run_us, "coll.nt": coll_run_nt}


def coll_gen(rng):
    if rng.random() < 1 / 7:
        return coll_gen_od(rng)
    return rng.choice(coll_GENS)(rng)


def coll_run(case):
    return coll_RUNS[case["fn"]](case)
# ====== END AREA coll ======

# ====== BEGIN AREA collabc (Lib/_collections_abc.py, Lib/collections/abc.py) ======
# Everything for this area stays between these two markers; prefix top-level names with collabc_.
import _collections_abc as collabc_A  # noqa: E402
from _collections_abc import _check_methods as collabc_check_methods  # noqa: E402

collabc_VALS = [0, 1, 2, 3, -1, 5, 7, 2**64, -2**63]


class collabc_E:
    """An int element whose __eq__ raises for the poisoned value, on the left."""
    bad = None
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = v

    def __eq__(self, o):
        if self.v == collabc_E.bad:
            raise ValueError("bad")
        return self.v == (o.v if isinstance(o, collabc_E) else o)

    def __hash__(self):
        return hash(self.v)


class collabc_Seq(collabc_A.Sequence):
    def __init__(self, xs, fail, badlen=False):
        self.xs, self.fail, self.badlen = xs, fail, badlen

    def __getitem__(self, i):
        if i == self.fail:
            raise ValueError("fail")
        return self.xs[i]

    def __len__(self):
        if self.badlen:
            raise ValueError("len")
        return len(self.xs)


collabc_LENEXC = {"TypeError": TypeError, "ValueError": ValueError}


class collabc_MSeq(collabc_A.MutableSequence):
    def __init__(self, xs, fail, lenexc=None):
        self.xs, self.fail, self.lenexc = list(xs), fail, lenexc

    def __getitem__(self, i):
        if i == self.fail:
            raise ValueError("fail")
        return self.xs[i]

    def __setitem__(self, i, v):
        self.xs[i] = v

    def __delitem__(self, i):
        del self.xs[i]

    def __len__(self):
        if self.lenexc:
            raise collabc_LENEXC[self.lenexc]("len")
        return len(self.xs)

    def insert(self, i, v):
        self.xs.insert(i, v)


def collabc_tail(xs):
    """An iterator that raises after its items."""
    yield from xs
    raise ValueError("itail")


class collabc_Set(collabc_A.MutableSet):
    bad = None
    uh = None
    itail = False

    def __init__(self, it=()):
        self.xs = []
        for x in it:
            if collabc_Set.uh is not None and x == collabc_Set.uh:
                raise TypeError("unhashable")
            if x not in self.xs:
                self.xs.append(x)

    def __contains__(self, x):
        if x == collabc_Set.bad:
            raise ValueError("bad")
        return x in self.xs

    def __iter__(self):
        return collabc_tail(list(self.xs)) if self.itail else iter(list(self.xs))

    def __len__(self):
        if getattr(self, "badlen", False):
            raise ValueError("len")
        return len(self.xs)

    def add(self, x):
        if x not in self.xs:
            self.xs.append(x)

    def discard(self, x):
        if x in self.xs:
            self.xs.remove(x)

    __hash__ = None


class collabc_GI:
    """Iterable through __getitem__ only: not an Iterable to the ABC."""

    def __init__(self, xs, tail):
        self.xs, self.tail = xs, tail

    def __getitem__(self, i):
        if i < len(self.xs):
            return self.xs[i]
        if self.tail:
            raise ValueError("itail")
        raise IndexError


class collabc_R:
    """Not iterable, with a reflected subtraction that gives a set."""

    def __init__(self, xs):
        self.xs = xs

    def __rsub__(self, o):
        s = collabc_Set()
        s.xs = list(self.xs)
        return s


class collabc_Map(collabc_A.MutableMapping):
    itail = False

    def __init__(self, items, fail, failkey=False):
        self.d, self.fail, self.failkey = dict(items), fail, failkey

    def __getitem__(self, k):
        if k == self.fail:
            if self.failkey:
                raise KeyError(k)
            raise ValueError("fail")
        return self.d[k]

    def __setitem__(self, k, v):
        self.d[k] = v

    def __delitem__(self, k):
        del self.d[k]

    def __iter__(self):
        return collabc_tail(list(self.d)) if self.itail else iter(list(self.d))

    def __len__(self):
        return len(self.d)


class collabc_MapO(collabc_Map):
    """A mapping whose own __contains__ differs from Mapping.__contains__."""

    def __contains__(self, k):
        return k % 2 == 0


class collabc_KeysLike:
    def __init__(self, pairs, fail, tail):
        self.d, self.fail, self.tail = dict(pairs), fail, tail

    def keys(self):
        return collabc_tail(list(self.d)) if self.tail else iter(list(self.d))

    def __getitem__(self, k):
        if k == self.fail:
            raise ValueError("fail")
        return self.d[k]


class collabc_BadAttr:
    def __getattr__(self, n):
        raise ValueError("ga")


class collabc_HSet(collabc_A.Set):
    """A Set that reports the given hashes, for Set._hash; None is an unhashable element."""

    def __init__(self, hashes, badlen=False):
        self.hs = [[0] if h is None else collabc_H(h) for h in hashes]
        self.badlen = badlen

    def __contains__(self, x):
        return x in self.hs

    def __iter__(self):
        return iter(self.hs)

    def __len__(self):
        if self.badlen:
            raise ValueError("len")
        return len(self.hs)


class collabc_H:
    def __init__(self, h):
        self.h = h

    def __hash__(self):
        return self.h


class collabc_Scripted:
    """Play a script of steps: each resumption consumes one."""

    def __init__(self, script):
        self.script = list(script)

    def step(self):
        if not self.script:
            return None
        k, v = self.script.pop(0)
        if k == "y":
            return v
        if k == "r":
            raise self.stop(v)
        if k == "exit":
            raise GeneratorExit
        raise ValueError(str(v))


def collabc_scripted(base, stop_exc, async_=False):
    class G(base):
        def __init__(self, script):
            self.s = collabc_Scripted(script)
            self.s.stop = stop_exc

        if async_:
            async def asend(self, v):
                if not self.s.script:
                    raise StopAsyncIteration(0)
                return self.s.step()

            async def athrow(self, typ, val=None, tb=None):
                if not self.s.script:
                    raise typ
                return self.s.step()

            def __aiter__(self):
                return self
        else:
            def send(self, v):
                if not self.s.script:
                    raise stop_exc(0)
                return self.s.step()

            def throw(self, typ, val=None, tb=None):
                if not self.s.script:
                    raise typ
                return self.s.step()

            def __await__(self):
                return iter(())
    return G


collabc_GenC = collabc_scripted(collabc_A.Generator, StopIteration)
collabc_CoroC = collabc_scripted(collabc_A.Coroutine, StopIteration)
collabc_AGenC = collabc_scripted(collabc_A.AsyncGenerator, StopAsyncIteration, async_=True)


def collabc_bytestring():
    """`ByteString` with the warning of the module's `__getattr__` out of the way: only the first read in a process gives it."""
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return collabc_A.ByteString


def collabc_drive(coro):
    """Run a coroutine that never suspends."""
    try:
        coro.send(None)
    except StopIteration as e:
        return e.value
    raise RuntimeError("suspended")


collabc_HOOKS = ["Hashable", "Awaitable", "Coroutine", "AsyncIterable", "AsyncIterator",
                 "AsyncGenerator", "Iterable", "Iterator", "Reversible", "Generator", "Sized",
                 "Container", "Collection", "Buffer", "Callable"]
collabc_METHODS = ["__hash__", "__await__", "send", "throw", "close", "__aiter__", "__anext__",
                   "asend", "athrow", "aclose", "__iter__", "__next__", "__reversed__", "__len__",
                   "__contains__", "__buffer__", "__call__", "__eq__", "other"]
collabc_STUBS = {
    "Awaitable.__await__": lambda: len(list(collabc_A.Awaitable.__await__(None))),
    "Iterable.__iter__": lambda: len(list(collabc_A.Iterable.__iter__(None))),
    "Reversible.__reversed__": lambda: len(list(collabc_A.Reversible.__reversed__(None))),
    "Iterator.__next__": lambda: collabc_A.Iterator.__next__(None),
    "Generator.send": lambda: collabc_A.Generator.send(None, 1),
    "Coroutine.send": lambda: collabc_A.Coroutine.send(None, 1),
    "AsyncIterable.__aiter__": lambda: collabc_A.AsyncIterable.__aiter__(None),
    "Buffer.__buffer__": lambda: collabc_A.Buffer.__buffer__(None, 0),
    "MutableSet.add": lambda: collabc_A.MutableSet.add(None, 1),
    "MutableSet.discard": lambda: collabc_A.MutableSet.discard(None, 1),
    "Mapping.__getitem__": lambda: collabc_A.Mapping.__getitem__(None, 1),
    "MutableMapping.__setitem__": lambda: collabc_A.MutableMapping.__setitem__(None, 1, 2),
    "MutableMapping.__delitem__": lambda: collabc_A.MutableMapping.__delitem__(None, 1),
    "Sequence.__getitem__": lambda: collabc_A.Sequence.__getitem__(None, 1),
    "MutableSequence.__setitem__": lambda: collabc_A.MutableSequence.__setitem__(None, 1, 2),
    "MutableSequence.__delitem__": lambda: collabc_A.MutableSequence.__delitem__(None, 1),
    "MutableSequence.insert": lambda: collabc_A.MutableSequence.insert(None, 1, 2),
}


def collabc_rand_class(rng):
    C = object
    for depth in range(rng.randrange(0, 4)):
        d = {}
        for m in rng.sample(collabc_METHODS, rng.randrange(0, 6)):
            d[m] = None if rng.random() < 0.25 else (lambda self: 0)
        C = type(f"C{depth}", (C,), d)
    return C


def collabc_full_class(rng, x):
    """A class defining exactly the methods of hook `x`, or all but one, so that True answers are frequent."""
    ms = list(collabc_A.__dict__[x].__subclasshook__.__func__.__code__.co_consts)
    ms = [m for m in ms if isinstance(m, str) and m.startswith(("_", "s", "t", "c", "a")) and m != x]
    if ms and rng.random() < .4:
        ms.remove(rng.choice(ms))
    d = {m: (None if rng.random() < .1 else (lambda self: 0)) for m in ms}
    return type("F", (object,), d)


def collabc_mro(C):
    return [[[k, v is None] for k, v in B.__dict__.items() if isinstance(k, str)]
            for B in C.__mro__]


def collabc_list(rng, n=7):
    return [rng.choice(collabc_VALS) if rng.random() < 0.3 else rng.randrange(-3, 6)
            for _ in range(rng.randrange(0, n))]


def collabc_uniq(xs):
    return list(dict.fromkeys(xs))


def collabc_opt(rng, xs):
    return None if rng.random() < 0.7 or not xs else rng.choice(xs)


collabc_ASYNC_STUBS = {
    "AsyncIterator.__anext__": lambda: collabc_A.AsyncIterator.__anext__(None),
    "AsyncGenerator.asend": lambda: collabc_A.AsyncGenerator.asend(None, 1),
}


def collabc_stub(name):
    if name in collabc_ASYNC_STUBS:
        c = py_result(collabc_ASYNC_STUBS[name])
        if "exc" in c:
            return {"callexc": c}
        return py_result(lambda: collabc_drive(c["ok"]))
    return py_result(collabc_STUBS[name])


class collabc_BadRepr(dict):
    def __repr__(self):
        raise ValueError("repr")


class collabc_NotStr(dict):
    def __repr__(self):
        return 5


collabc_TOBJ = [{"k": "cls", "n": "ValueError"}, {"k": "cls", "n": "KeyError"}, {"k": "cls_ude"},
                {"k": "cls_bad"}, {"k": "inst", "n": "ValueError"}, {"k": "func"}, {"k": "wtb"},
                {"k": "other"}]
collabc_CITEMS = ["int", "str", "bool", ["int"], {"t": ["int", "str"]}, "...", "~P"]


def collabc_gen(rng):
    r = rng.randrange(0, 25)
    xs = collabc_list(rng)
    idx = rng.choice(list(range(-len(xs) - 2, len(xs) + 3)) + [0, 1, -1])
    fail = None if rng.random() < 0.7 else rng.randrange(-2, len(xs) + 2)
    bad = None if rng.random() < 0.8 or not xs else rng.choice(xs)
    v = rng.choice(xs) if xs and rng.random() < 0.6 else rng.randrange(-3, 6)
    if r == 0:
        return {"fn": "collabc.check_methods", "mro": collabc_mro(collabc_rand_class(rng)),
                "methods": rng.sample(collabc_METHODS, rng.randrange(0, 4))}
    if r == 1:
        x = rng.choice(collabc_HOOKS)
        C = collabc_full_class(rng, x) if rng.random() < .5 else collabc_rand_class(rng)
        return {"fn": "collabc.hook", "mro": collabc_mro(C),
                "x": x, "cls": x if rng.random() < .7 else rng.choice(collabc_HOOKS)}
    if r == 2:
        if rng.random() < .5:
            return {"fn": "collabc.stub", "name": rng.choice(list(collabc_STUBS) + list(collabc_ASYNC_STUBS))}
        k = rng.randrange(0, 4)
        if k == 0:
            return {"fn": "collabc.list_remove", "xs": xs, "v": v, "bad": bad}
        act = rng.choice(["ignore", "always", "error"])
        if k == 1:
            return {"fn": "collabc.bytestring_new", "act": act,
                    "name": rng.choice(["ByteString", "Other", "bytestring"])}
        if k == 2:
            return {"fn": "collabc.bytestring_check", "answer": rng.random() < .5, "act": act}
        if rng.random() < .5:
            ys = [None if rng.random() < .15 else x for x in xs]
            return {"fn": "collabc.from_iterable", "kind": rng.choice(["set", "keys", "items"]), "xs": ys,
                    "tail": rng.random() < .2, "uh": collabc_opt(rng, xs)}
        return {"fn": "collabc.view_repr", "cls": rng.choice(["KeysView", "ItemsView", "ValuesView"]),
                "kind": rng.choice(["ok", "raise", "notstr"])}
    if r == 3:
        return {"fn": "collabc.throw", "typ": rng.choice(collabc_TOBJ),
                "val": None if rng.random() < .5 else rng.choice(collabc_TOBJ),
                "tb": rng.choice(["none", "tb", "bad"])}
    if r in (4, 5):
        script = [rng.choice([["y", 1], ["r", 7], ["exit", 0], ["e", 3]])
                  for _ in range(rng.randrange(0, 3))]
        if r == 4:
            return {"fn": "collabc.gen_close", "script": script,
                    "kind": rng.choice(["gen", "coro", "agen"])}
        return {"fn": rng.choice(["collabc.gen_next", "collabc.agen_next", "collabc.builtin_close",
                                  "collabc.builtin_aclose"]),
                "script": script[:1], "kind": rng.choice(["gen", "coro"])}
    if r == 6:
        if rng.random() < .35:
            a, b = rng.choice(["int", "str"]), rng.choice(["bool", "float"])
            shape = rng.choice(["tv", "param", "listlist", "pseq"])
            new = {"tv": [a, "int", b], "param": [{"t": [a, b]}, "int"], "listlist": [[a], [b]],
                   "pseq": [{"t": [a]}, [b]]}[shape]
            return {"fn": "collabc.callable_getitem", "shape": shape, "a": a, "b": b, "new": new}
        k = rng.randrange(0, 8)
        items = [rng.choice(collabc_CITEMS[:5]) for _ in range(rng.randrange(0, 4))]
        a = [items, {"t": items}, "...", "~P", "C", "int", "notpair",
             [rng.choice([["int"], ["int", "str"], "~P", "..."])]][k]
        return {"fn": "collabc.callable_new", "a": a, "r": rng.choice(["float", "...", ["int"]])}
    if r == 7:
        return {"fn": "collabc.seq_iter", "xs": xs, "fail": fail}
    if r == 8:
        return {"fn": "collabc.seq_reversed", "xs": xs, "fail": fail, "badlen": rng.random() < .15}
    if r in (9, 10):
        return {"fn": "collabc." + ("seq_contains" if r == 9 else "seq_count"), "xs": xs,
                "fail": fail, "bad": bad, "v": v}
    if r == 11:
        n = len(xs)
        start = rng.choice([0, 1, -1, n, -n, n + 1, -n - 1, n // 2, -2**70, 2**70])
        stop = rng.choice([None, 0, 1, -1, n, -n, n + 1, -n - 1, n // 2, -2**70, 2**70])
        return {"fn": rng.choice(["collabc.seq_index", "collabc.list_index"]), "xs": xs,
                "fail": fail, "bad": bad, "v": v, "start": start, "stop": stop,
                "badlen": rng.random() < .15}
    if r == 12:
        return {"fn": "collabc.mseq_append", "xs": xs, "v": v,
                "lenexc": None if rng.random() < .8 else rng.choice(["TypeError", "ValueError"])}
    if r == 13:
        return {"fn": "collabc.mseq_pop", "xs": xs, "i": idx, "fail": fail}
    if r == 14:
        return {"fn": rng.choice(["collabc.mseq_clear", "collabc.mseq_reverse"]), "xs": xs,
                "fail": fail}
    if r == 15:
        return {"fn": "collabc.mseq_extend", "xs": xs, "fail": fail,
                "vs": None if rng.random() < .3 else collabc_list(rng, 4),
                "vtail": rng.random() < .2, "iadd": rng.random() < .3,
                "lenexc": None if rng.random() < .7 else rng.choice(["TypeError", "ValueError"])}
    if r == 16:
        if rng.random() < .3:
            return {"fn": "collabc.module_getattr", "name": rng.choice(["ByteString", "ByteString", "Other"]),
                    "act": rng.choice(["ignore", "always", "error"])}
        return {"fn": "collabc.mseq_remove", "xs": xs, "v": v, "fail": fail, "bad": bad}
    a, b = collabc_uniq(xs), collabc_list(rng)
    kind = rng.choice(["set", "iter", "gi", "other", "rsub"])
    if kind in ("set", "rsub"):
        b = collabc_uniq(b)
    uh = None if rng.random() < .75 or not (a or b) else rng.choice(a + b)
    if r == 17:
        return {"fn": "collabc.set_cmp", "op": rng.choice(["le", "lt", "ge", "gt", "eq"]), "xs": a,
                "other": b, "okind": kind, "bad": bad, "badlen": rng.random() < .1, **collabc_tails(rng)}
    if r == 18:
        return {"fn": "collabc.set_op", "op": rng.choice(["and", "or", "sub", "rsub", "xor"]),
                "xs": a, "other": b, "okind": kind, "bad": bad, "uh": uh, **collabc_tails(rng)}
    if r == 19:
        return {"fn": "collabc.set_isdisjoint", "xs": a, "other": b, "okind": kind, "bad": bad,
                **collabc_tails(rng)}
    if r == 20:
        hs = rng.sample([0, 1, -1, -2, 2**61 - 1, -2**63, 2**63 - 1, 5, 2**32, 123456789, -77,
                         rng.randrange(-2**63, 2**63)], rng.randrange(0, 8))
        if rng.random() < .5:
            if hs and rng.random() < .3:
                hs[rng.randrange(len(hs))] = None
            return {"fn": "collabc.set_hash", "hashes": hs, "badlen": rng.random() < .1}
        return {"fn": "collabc.frozenset_hash", "hashes": [h for h in hs if h != -1],
                "nulls": rng.randrange(0, 9), "dummies": rng.randrange(0, 3)}
    if r == 21:
        return {"fn": "collabc.mset_op", "op": rng.choice(["ior", "iand", "ixor", "isub", "clear",
                                                           "remove", "pop"]),
                "xs": a, "other": b, "okind": kind, "bad": bad, "uh": uh, "v": v,
                "selfit": rng.random() < .2, **collabc_tails(rng)}
    d = [[k, rng.randrange(-2, 4)] for k in collabc_uniq(xs)]
    k = rng.choice(xs) if xs and rng.random() < .6 else rng.randrange(-3, 6)
    failk = None if rng.random() < .75 else rng.randrange(-3, 6)
    if r == 22:
        d2 = d if rng.random() < .5 else [[k2, rng.randrange(-2, 4)] for k2 in collabc_uniq(collabc_list(rng))]
        return {"fn": "collabc.map_op", "op": rng.choice(["get", "contains", "items", "values",
                                                          "valuecontains", "keyscontain",
                                                          "itemcontains", "eq"]),
                "d": d, "d2": d2, "k": k, "default": 99, "fail": failk, "failkey": rng.random() < .3,
                "bad": bad, "v": rng.randrange(-2, 4), "ovr": rng.random() < .3,
                "ikind": rng.choice(["tuple", "list", "short", "empty", "long", "dict3", "str3", "iter3",
                                     "sublist3", "gen2t", "gen1t", "none"]),
                "who": rng.choice(["abc", "dict"]), **collabc_tails(rng)}
    other = [[rng.randrange(-3, 6), rng.randrange(-2, 4)] for _ in range(rng.randrange(0, 4))]
    op = rng.choice(["pop", "popd", "popitem", "clear", "setdefault", "update_map", "update_keys",
                     "update_pairs", "update_hasattr"])
    if op in ("update_map", "update_keys"):
        other = [[k2, v2] for k2, v2 in dict(map(tuple, other)).items()]
    items = [rng.choice([p, p, "short", "long", "none", "str3", "empty"]) for p in other]
    return {"fn": "collabc.mmap_op", "op": op, "d": d, "k": k, "default": 99, "fail": failk,
            "ofail": None if rng.random() < .7 else rng.randrange(-3, 6),
            "kw": [], "other": other, "items": items, **collabc_tails(rng)}


def collabc_tails(rng):
    return {"selftail": rng.random() < .2, "otail": rng.random() < .2}


def collabc_self(cls, *args, tail):
    s = cls(*args)
    s.itail = tail
    return s


def collabc_operand(case):
    k = case["okind"]
    if k == "set":
        return collabc_self(collabc_Set, case["other"], tail=case["otail"])
    if k == "iter":
        return collabc_tail(case["other"]) if case["otail"] else iter(case["other"])
    if k == "gi":
        return collabc_GI(case["other"], case["otail"])
    if k == "rsub":
        return collabc_R(case["other"])
    return 5


def collabc_ret(v):
    return "NotImplemented" if v is NotImplemented else {"val": v}


def collabc_setret(v):
    return "NotImplemented" if v is NotImplemented else {"val": list(v.xs)}


def collabc_run_gen(cls, script, f):
    g = cls(script)
    r = py_result(lambda: f(g))
    return {"ok": {"r": r, "left": len(g.s.script)}}


def collabc_run(case):
    fn = case["fn"].split(".")[1]
    bad = case.get("bad")
    fail = case.get("fail")
    collabc_E.bad = bad
    collabc_Set.bad = bad
    collabc_Set.uh = None
    if fn == "check_methods":
        return {"ok": collabc_ret(collabc_check_methods(collabc_fake(case["mro"]),
                                                        *case["methods"]))}
    if fn == "hook":
        cls = getattr(collabc_A, case["cls"])
        hook = getattr(collabc_A, case["x"]).__dict__["__subclasshook__"].__func__
        return collabc_hook(cls, hook, case["mro"])
    if fn == "stub":
        return collabc_stub(case["name"])
    if fn == "agen_next":
        return collabc_agen_next([tuple(s) for s in case["script"]])
    if fn == "from_iterable":
        return collabc_from_iterable(case)
    if fn == "throw":
        return collabc_throw(case)
    if fn == "gen_close":
        script = [tuple(s) for s in case["script"]]
        if case["kind"] == "gen":
            return collabc_run_gen(collabc_GenC, script, lambda g: g.close())
        if case["kind"] == "coro":
            return collabc_run_gen(collabc_CoroC, script, lambda g: g.close())
        return collabc_run_gen(collabc_AGenC, script, lambda g: collabc_drive(g.aclose()))
    if fn == "builtin_close":
        return collabc_builtin_close([tuple(s) for s in case["script"]], case["kind"])
    if fn == "builtin_aclose":
        return collabc_builtin_aclose([tuple(s) for s in case["script"]])
    if fn == "callable_getitem":
        return collabc_getitem(case)
    if fn == "gen_next":
        return collabc_gen_next([tuple(s) for s in case["script"]])
    if fn == "callable_new":
        return collabc_callable(case)
    xs = [collabc_E(x) for x in case.get("xs", [])]
    raw = case.get("xs", [])
    if fn == "seq_iter":
        s = collabc_Seq(raw, fail)
        return py_result(lambda: list(iter(s)))
    if fn == "seq_reversed":
        s = collabc_Seq(raw, fail, case["badlen"])
        return py_result(lambda: list(reversed(s)))
    if fn == "seq_contains":
        s = collabc_Seq(xs, fail)
        return py_result(lambda: collabc_E(case["v"]) in s)
    if fn == "seq_count":
        s = collabc_Seq(xs, fail)
        return py_result(lambda: s.count(collabc_E(case["v"])))
    if fn == "seq_index":
        s = collabc_Seq(xs, fail, case["badlen"])
        return py_result(lambda: s.index(collabc_E(case["v"]), case["start"], case["stop"]))
    if fn == "list_index":
        def f():
            stop = case["stop"] if case["stop"] is not None else sys.maxsize
            try:
                return raw.index(case["v"], case["start"], stop)
            except ValueError:
                return None
        return collabc_plain(f)
    if fn == "mseq_append":
        s = collabc_MSeq(raw, None, case["lenexc"])
        return py_result(lambda: (s.append(case["v"]), s.xs)[1])
    if fn == "mseq_pop":
        s = collabc_MSeq(raw, fail)
        return py_result(lambda: [s.pop(case["i"]), s.xs])
    if fn == "mseq_clear":
        s = collabc_MSeq(raw, fail)
        return py_result(lambda: (s.clear(), s.xs)[1])
    if fn == "mseq_reverse":
        s = collabc_MSeq(raw, fail)
        return py_result(lambda: (s.reverse(), s.xs)[1])
    if fn == "mseq_extend":
        s = collabc_MSeq(raw, fail, case["lenexc"])
        vs = case["vs"]
        vals = s if vs is None else (collabc_tail(vs) if case["vtail"] else iter(vs))
        if case["iadd"]:
            return py_result(lambda: s.__iadd__(vals).xs)
        return py_result(lambda: (s.extend(vals), s.xs)[1])
    if fn == "mseq_remove":
        s = collabc_MSeq(xs, fail)

        def f():
            s.remove(collabc_E(case["v"]))
            return [e.v for e in s.xs]
        return py_result(f)
    if fn == "list_remove":
        ys = list(xs)

        def f():
            try:
                ys.remove(collabc_E(case["v"]))
            except ValueError as e:
                if str(e) != "list.remove(x): x not in list":
                    raise
                return None
            return [e.v for e in ys]
        return py_result(f)
    if fn == "module_getattr":
        import warnings
        g, B = vars(collabc_A), collabc_bytestring()
        del g["ByteString"]
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter(case["act"])
            r = py_result(lambda: None if getattr(collabc_A, case["name"]) is B else "other")
        loaded = "ByteString" in g
        g["ByteString"] = B
        return {"ok": [[[x.category.__name__, str(x.message)] for x in w], loaded, r]}
    if fn in ("bytestring_new", "bytestring_check"):
        import warnings
        B = collabc_bytestring()
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter(case["act"])
            if fn == "bytestring_new":
                r = py_result(lambda: (type(B)(case["name"], (), {}), None)[1])
            else:
                r = py_result(lambda: isinstance(b"" if case["answer"] else 1, B))
        return {"ok": [[[x.category.__name__, str(x.message)] for x in w], r]}
    if fn == "view_repr":
        cls = getattr(collabc_A, case["cls"])
        m = {"ok": dict, "raise": collabc_BadRepr, "notstr": collabc_NotStr}[case["kind"]]({1: 2})
        return py_result(lambda: repr(cls(m)))
    if fn == "set_cmp":
        s = collabc_self(collabc_Set, raw, tail=case["selftail"])
        s.badlen = case["badlen"]
        o = collabc_operand(case)
        m = {"le": s.__le__, "lt": s.__lt__, "ge": s.__ge__, "gt": s.__gt__, "eq": s.__eq__}
        return py_result(lambda: collabc_ret(m[case["op"]](o)))
    if fn == "set_op":
        s = collabc_self(collabc_Set, raw, tail=case["selftail"])
        o = collabc_operand(case)
        collabc_Set.uh = case["uh"]
        m = {"and": s.__and__, "or": s.__or__, "sub": s.__sub__, "rsub": s.__rsub__,
             "xor": s.__xor__}
        return py_result(lambda: collabc_setret(m[case["op"]](o)))
    if fn == "set_isdisjoint":
        s = collabc_self(collabc_Set, raw, tail=case["selftail"])
        o = collabc_operand(case)
        return py_result(lambda: s.isdisjoint(o))
    if fn == "set_hash":
        return py_result(lambda: collabc_A.Set._hash(collabc_HSet(case["hashes"], case["badlen"])))
    if fn == "frozenset_hash":
        return collabc_plain(lambda: hash(frozenset(collabc_H(h) for h in case["hashes"])))
    if fn == "mset_op":
        return collabc_mset(case, raw)
    if fn == "map_op":
        return collabc_map(case)
    if fn == "mmap_op":
        return collabc_mmap(case)
    raise ValueError(fn)


class collabc_Mro:
    def __init__(self, mro):
        self.__mro__ = mro


class collabc_DictHolder:
    def __init__(self, d):
        self.__dict__ = d


def collabc_fake(mro):
    # `_check_methods` reads C.__mro__ and B.__dict__ only.
    return collabc_Mro([collabc_DictHolder({k: (None if n else 1) for k, n in d}) for d in mro])


def collabc_hook(cls, hook, mro):
    return {"ok": collabc_ret(hook(cls, collabc_fake(mro)))}


def collabc_plain(f):
    return {"ok": f()}


class collabc_X(Exception):
    def __new__(cls):
        return 5


class collabc_W:
    def with_traceback(self, tb):
        return KeyError("w")


def collabc_tobj(a):
    if a is None:
        return None
    k = a["k"]
    if k == "cls":
        return {"ValueError": ValueError, "KeyError": KeyError}[a["n"]]
    if k == "cls_ude":
        return UnicodeDecodeError
    if k == "cls_bad":
        return collabc_X
    if k == "inst":
        return {"ValueError": ValueError, "KeyError": KeyError}[a["n"]]("x")
    if k == "func":
        return lambda: KeyError("k")
    if k == "wtb":
        return collabc_W()
    return 5


def collabc_throw(case):
    tb = None
    if case["tb"] == "tb":
        try:
            raise ValueError
        except ValueError as e:
            tb = e.__traceback__
    elif case["tb"] == "bad":
        tb = 5
    try:
        collabc_A.Generator.throw(None, collabc_tobj(case["typ"]), collabc_tobj(case["val"]), tb)
    except (ValueError, KeyError) as e:
        return {"ok": {"raised": type(e).__name__,
                       "tb": e.__traceback__.tb_next.tb_next is not None}}
    except (TypeError, AttributeError) as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def collabc_gen_next(script):
    g = collabc_GenC(script)
    try:
        r = {"y": next(g)}
    except StopIteration as e:
        r = {"r": e.value}
    except GeneratorExit as e:
        r = {"exc": "GeneratorExit", "msg": str(e)}
    except ValueError as e:
        r = {"exc": "ValueError", "msg": str(e)}
    return {"ok": {"r": r, "left": len(g.s.script)}}


def collabc_agen_next(script):
    g = collabc_AGenC(script)
    try:
        r = {"y": collabc_drive(g.__anext__())}
    except StopAsyncIteration as e:
        r = {"r": e.args[0] if e.args else None}
    except GeneratorExit as e:
        r = {"exc": "GeneratorExit", "msg": str(e)}
    except ValueError as e:
        r = {"exc": "ValueError", "msg": str(e)}
    return {"ok": {"r": r, "left": len(g.s.script)}}


def collabc_from_iterable(case):
    elems = [[0] if x is None else x for x in case["xs"]]
    it = collabc_tail(elems) if case["tail"] else iter(elems)
    if case["kind"] == "set":
        collabc_Set.uh = case["uh"]
        return py_result(lambda: collabc_Set._from_iterable(
            collabc_tail([x for x in case["xs"] if x is not None]) if case["tail"]
            else iter([x for x in case["xs"] if x is not None])).xs)
    cls = collabc_A.KeysView if case["kind"] == "keys" else collabc_A.ItemsView
    return py_result(lambda: sorted(cls._from_iterable(it)))


def collabc_real(step):
    k, v = step
    try:
        yield 0
    except GeneratorExit:
        if k == "y":
            yield v
        if k == "r":
            return v
        if k == "exit":
            raise
        raise ValueError(str(v))


class collabc_Aw:
    def __await__(self):
        yield 0


async def collabc_creal(step):
    k, v = step
    try:
        await collabc_Aw()
    except GeneratorExit:
        if k == "y":
            await collabc_Aw()
        if k == "r":
            return v
        if k == "exit":
            raise
        raise ValueError(str(v))


async def collabc_areal(step):
    k, v = step
    try:
        yield 0
    except GeneratorExit:
        if k == "y":
            yield v
        if k == "r":
            return
        if k == "exit":
            raise
        raise ValueError(str(v))


def collabc_builtin_close(script, kind):
    step = script[0] if script else ("exit", 0)
    if kind == "coro":
        g = collabc_creal(step)
        g.send(None)
    else:
        g = collabc_real(step)
        next(g)
    return {"ok": {"r": py_result(g.close), "left": 0}}


def collabc_builtin_aclose(script):
    g = collabc_areal(script[0] if script else ("exit", 0))
    collabc_drive(g.asend(None))
    return {"ok": {"r": py_result(lambda: collabc_drive(g.aclose())), "left": 0}}


def collabc_carg(a, P, C):
    if a == "...":
        return Ellipsis
    if a == "~P":
        return P
    if a == "C":
        return C
    if isinstance(a, list):
        return [collabc_carg(x, P, C) for x in a]
    if isinstance(a, dict):
        return tuple(collabc_carg(x, P, C) for x in a["t"])
    return {"int": int, "str": str, "bool": bool, "float": float}[a]


def collabc_cenc(x, P, C):
    if x is Ellipsis:
        return "..."
    if x is P:
        return "~P"
    if x is C:
        return "C"
    if isinstance(x, list):
        return [collabc_cenc(y, P, C) for y in x]
    if isinstance(x, tuple):
        return {"t": [collabc_cenc(y, P, C) for y in x]}
    return x.__name__


def collabc_callable(case):
    import typing
    P = typing.ParamSpec("P")
    C = typing.Concatenate[int, P]
    a = case["a"]
    item = (int, str, float) if a == "notpair" else (collabc_carg(a, P, C), collabc_carg(case["r"], P, C))

    def f():
        x = collabc_A._CallableGenericAlias(collabc_A.Callable, item)
        enc = lambda t: [collabc_cenc(y, P, C) for y in t]  # noqa: E731
        red = x.__reduce__()[1][1]
        return {"args": enc(x.__args__), "repr": py_result(lambda: repr(x)), "reduce": {"ok": enc(red)},
                "rt": py_result(lambda: enc(collabc_A._CallableGenericAlias(collabc_A.Callable, red).__args__))}
    return py_result(f)


def collabc_getitem(case):
    import typing
    names = {"int": int, "str": str, "bool": bool, "float": float}
    a, b = names[case["a"]], names[case["b"]]
    T, S = typing.TypeVar("T"), typing.TypeVar("S")
    P = typing.ParamSpec("P")
    shape = case["shape"]
    if shape == "tv":
        x = collabc_A.Callable[[T, int], S][a, b]
    elif shape == "param":
        x = collabc_A.Callable[P, int][[a, b]]
    elif shape == "listlist":
        x = collabc_A.Callable[[T], S][[a], [b]]
    else:
        x = collabc_A.Callable[P, T][[a], [b]]
    assert type(x) is collabc_A._CallableGenericAlias
    return {"ok": [collabc_cenc(t, P, None) for t in x.__args__]}


def collabc_mset(case, raw):
    s = collabc_self(collabc_Set, raw, tail=case["selftail"])
    fresh = collabc_operand(case)
    o = s if case["selfit"] else fresh
    collabc_Set.uh = case["uh"]
    op = case["op"]

    def f():
        if op == "ior":
            s.__ior__(fresh)
        elif op == "iand":
            s.__iand__(fresh)
        elif op == "ixor":
            s.__ixor__(o)
        elif op == "isub":
            s.__isub__(o)
        elif op == "clear":
            s.clear()
        elif op == "remove":
            s.remove(case["v"])
        else:
            s.pop()
        return s.xs
    return py_result(f)


def collabc_item(case):
    k, v = case["k"], case["v"]

    def gen(n):
        yield k
        if n == 2:
            yield v
        raise ValueError("itail")

    class LS(list):
        pass
    return {"tuple": lambda: (k, v), "list": lambda: [k, v], "short": lambda: (1,), "empty": lambda: (),
            "long": lambda: (1, 2, 3), "dict3": lambda: {1: 2, 3: 4, 5: 6}, "str3": lambda: "abc",
            "iter3": lambda: iter([1, 2, 3]), "sublist3": lambda: LS([1, 2, 3]), "gen2t": lambda: gen(2),
            "gen1t": lambda: gen(1), "none": lambda: 5}[case["ikind"]]()


def collabc_map(case):
    cls = collabc_MapO if case["ovr"] else collabc_Map
    m = collabc_self(cls, case["d"], case["fail"], case["failkey"], tail=case["selftail"])
    op, k = case["op"], case["k"]
    E = collabc_E
    if op == "get":
        return py_result(lambda: m.get(k, case["default"]))
    if op == "contains":
        return py_result(lambda: collabc_A.Mapping.__contains__(m, k))
    if op == "items":
        return py_result(lambda: [list(p) for p in m.items()])
    if op == "values":
        return py_result(lambda: list(m.values()))
    if op == "valuecontains":
        m2 = collabc_self(cls, [(a, E(b)) for a, b in case["d"]], case["fail"], case["failkey"],
                          tail=case["selftail"])
        return py_result(lambda: E(k) in m2.values())
    if op == "keyscontain":
        return py_result(lambda: k in m.keys())
    if op == "eq":
        o = collabc_self(collabc_Map, case["d2"], None, tail=case["otail"])
        return py_result(lambda: collabc_ret(m.__eq__(o)))
    item = collabc_item(case)
    if case["who"] == "abc":
        return py_result(lambda: item in m.items())
    return py_result(lambda: item in dict(case["d"]).items())


def collabc_pairitem(p):
    if isinstance(p, list):
        return tuple(p)
    return {"short": (1,), "long": (1, 2, 3), "none": 5, "str3": "abc", "empty": ()}[p]


def collabc_mmap(case):
    m = collabc_self(collabc_Map, case["d"], case["fail"], tail=case["selftail"])
    op, k = case["op"], case["k"]
    items = lambda: [list(p) for p in m.d.items()]  # noqa: E731
    if op == "pop":
        return py_result(lambda: [m.pop(k), items()])
    if op == "popd":
        return py_result(lambda: [m.pop(k, case["default"]), items()])
    if op == "popitem":
        return py_result(lambda: [list(m.popitem()), items()])
    if op == "clear":
        return py_result(lambda: (m.clear(), items())[1])
    if op == "setdefault":
        return py_result(lambda: [m.setdefault(k, case["default"]), items()])
    if op == "update_map":
        other = collabc_self(collabc_Map, [tuple(p) for p in case["other"]], case["ofail"], tail=case["otail"])
        return py_result(lambda: (m.update(other), items())[1])
    if op == "update_keys":
        other = collabc_KeysLike([tuple(p) for p in case["other"]], case["ofail"], case["otail"])
        return py_result(lambda: (m.update(other), items())[1])
    if op == "update_hasattr":
        return py_result(lambda: (m.update(collabc_BadAttr()), items())[1])
    its = [collabc_pairitem(p) for p in case["items"]]
    it = collabc_tail(its) if case["otail"] else iter(its)
    return py_result(lambda: (m.update(it), items())[1])
# ====== END AREA collabc ======

# ====== BEGIN AREA functools (Lib/functools.py, Modules/_functoolsmodule.c) ======
# Everything for this area stays between these two markers; prefix top-level names with functools_.
import abc as functools_abc  # noqa: E402
import operator as functools_operator  # noqa: E402
import warnings as functools_warnings  # noqa: E402
from test.support import import_helper as functools_ih  # noqa: E402

import gc as functools_gc  # noqa: E402
functools_C = functools_ih.import_fresh_module("functools", fresh=["_functools"])
functools_P = functools_ih.import_fresh_module("functools", blocked=["_functools"])


def functools_mod(case):
    return functools_C if case.get("twin") == "c" else functools_P


def functools_tilde(r, needle):
    """A message that embeds an object or a CPython-generated signature is a wildcard."""
    if "exc" in r and needle in r["msg"]:
        r["msg"] = "~" + r["msg"]
    return r


def functools_iter(case):
    def gen():
        yield from case["xs"]
        if case["itfail"]:
            raise ValueError("it")
    if case.get("iterraise") and not case["noniter"]:
        exc = {"TypeError": TypeError, "ValueError": ValueError}[case["iterraise"]]

        class Raises:
            def __iter__(self):
                raise exc("mine")
        return Raises()
    return 5 if case["noniter"] else gen()


def functools_build(m, s):
    if s["kind"] == "base":
        i = s["id"]
        return lambda *a, **k: [i, list(a), [[x, y] for x, y in k.items()]]
    if s["kind"] == "noncallable":
        return 5
    PH = m.Placeholder
    args = [PH if a == "PH" else a for a in s["args"]]
    kw = {k: (PH if v == "PH" else v) for k, v in s["kw"]}
    cls = m.partial
    if s["override"] is not None:
        o = s["override"]

        class S(m.partial):
            _o = o

            def __call__(self, *a, **k):
                return [o, list(a), [[x, y] for x, y in k.items()]]
        cls = S
    inner = functools_build(m, s["func"])
    p = cls(inner, *args, **kw)
    if s["dict"]:
        p.x = 1
    return p


def functools_fid_safe(f, m):
    if isinstance(f, m.partial):
        o = getattr(type(f), "_o", None)
        return {"partial": o}
    return f()[0]


def functools_obj(m, p, more, morekw):
    PH = m.Placeholder
    return {"func": functools_fid_safe(p.func, m),
            "args": ["PH" if a is PH else a for a in p.args],
            "kw": [[k, v] for k, v in p.keywords.items()],
            "call": py_result(lambda: p(*more, **dict(morekw)))}


def functools_run_fast(m, case):
    PH = m.Placeholder

    def conv(xs):
        return [PH if x == "PH" else x for x in xs]
    raw, items = tuple(conv(case["raw"])), conv(case["items"])

    class T(tuple):
        def __iter__(self):
            return iter(items)

    def f(*a):
        return [-1 if x is PH else x for x in a]
    if not case.get("vec", True):
        # an instance with `__call__` has no vectorcall, so `partial_setvectorcall` leaves `pto->vectorcall` NULL
        class Callee:
            def __call__(self, *a):
                return [-1 if x is PH else x for x in a]
        f = Callee()
    p = m.partial(f)
    p.__setstate__((f, T(raw), {}, None))
    more = case["more"]
    # plain calls: the interpreter passes PY_VECTORCALL_ARGUMENTS_OFFSET, which `p(*more)` does not
    if len(more) == 0:
        return p()
    if len(more) == 1:
        return p(more[0])
    if len(more) == 2:
        return p(more[0], more[1])
    return p(more[0], more[1], more[2])


def functools_run_kwhook(m, case):
    def f(**k):
        return [[str(x), y] for x, y in k.items()]
    stored = case["stored"]
    p = m.partial(f, **dict(stored))
    first = stored[0][0]
    # `p(**kw)` merges `kw` into a new dict first, which compares colliding keys too: only the stored key itself, which
    # no key of the call is, means that this is the lookup at Modules/_functoolsmodule.c:467
    stored_key = next(iter(p.keywords))

    class S(str):
        def __hash__(self):
            return hash(first)

        def __eq__(self, other):
            if other is stored_key and self.c is not None:
                c, self.c = self.c, None
                if c["hook"] == "raise":
                    raise ValueError("eq")
                if c["hook"] == "swap" and len(p.keywords) >= 2:
                    del p.keywords[next(reversed(p.keywords))]
                for i in range(c["n"]):
                    p.keywords[c["k"] + "z%d" % i] = 0
            return False
        __ne__ = None

    kw = {}
    for c in case["call"]:
        key = "".join(list(c["k"]))
        if c["hook"] != "none":
            key = S(key)
            key.c = c
        kw[key] = c["v"]
    return p(**kw)


def functools_run_partial(case):
    m = functools_mod(case)

    def go():
        p = functools_build(m, case["spec"])
        if not isinstance(p, m.partial):
            return "notpartial"
        return functools_obj(m, p, case["more"], case["morekw"])
    return py_result(go)


def functools_run_reduce(case):
    m = functools_mod(case)

    def go():
        p = functools_build(m, case["spec"])
        cls, ctor, state = p.__reduce__()
        q = cls(*ctor)
        q.__setstate__(state)
        return functools_obj(m, q, case["more"], [])
    return py_result(go)


def functools_spec(rng, depth):
    if depth == 0 or rng.random() < .3:
        return {"kind": "base", "id": rng.randrange(1, 4)}
    n = rng.randrange(0, 4)
    args = [("PH" if rng.random() < .35 else rng.randrange(-3, 9)) for _ in range(n)]
    kw = [[k, rng.randrange(0, 5)] for k in rng.sample(["a", "b"], rng.randrange(0, 3))]
    if rng.random() < .03 and kw:
        kw[0][1] = "PH"
    return {"kind": "partial", "func": functools_spec(rng, depth - 1), "args": args, "kw": kw,
            "override": rng.choice([None, None, None, None, 77]), "dict": rng.random() < .15}


def functools_pspec(rng):
    spec = functools_spec(rng, 3)
    if spec["kind"] == "base":
        spec = {"kind": "partial", "func": spec, "args": [], "kw": [], "override": None,
                "dict": False}
    spec["override"] = None
    return spec


functools_V = [(0, 0), (1, 0), (2, 0), (1, 1), (1, 2), (2, 2), (3, 0)]  # (value, type)


def functools_val(p):
    n, t = p
    return [n, float(n), str(n)][t]


def functools_lru_call(rng):
    args = [list(rng.choice(functools_V)) for _ in range(rng.randrange(0, 3))]
    kw = [[k, list(rng.choice(functools_V))] for k in rng.sample(["x", "y"], rng.randrange(0, 2))]
    return {"args": args, "kw": kw}


class functools_hookmeta(functools_abc.ABCMeta):
    pass


def functools_worlds(rng):
    """A random hierarchy: real classes, with virtual registrations applied later."""
    classes = [object]
    n = rng.randrange(2, 7)
    for i in range(1, n):
        k = rng.randrange(0, 3)
        bases = tuple(rng.sample(classes[1:], min(k, len(classes) - 1))) or (object,)
        abstract = rng.random() < .5
        try:
            if abstract or any(isinstance(b, functools_abc.ABCMeta) for b in bases):
                c = functools_abc.ABCMeta(f"C{i}", bases, {})
            else:
                c = type(f"C{i}", bases, {})
        except TypeError:
            continue
        classes.append(c)
    if rng.random() < .25 and len(classes) > 2:
        victim = rng.choice(classes[1:])

        def hook(cls, sub, v=victim):
            if sub is v:
                raise ValueError("hook")
            return NotImplemented
        classes.append(functools_abc.ABCMeta("H", (), {"__subclasshook__": classmethod(hook)}))
    return classes


def functools_issub(a, b):
    try:
        return issubclass(a, b)
    except ValueError:
        return True


def functools_vreg(abc_cls, c):
    try:
        abc_cls.register(c)
    except (ValueError, RuntimeError):
        pass


def functools_world_json(classes):
    idx = {c: i for i, c in enumerate(classes)}

    def members(cs):
        return [idx[c] for c in cs if c in idx]
    issub, bad = [], []
    for i, c in enumerate(classes):
        row = []
        for j, b in enumerate(classes):
            try:
                if issubclass(c, b):
                    row.append(j)
            except ValueError:
                bad.append([i, j])
        issub.append(row)
    pseudo_alias, pseudo_type = len(classes), len(classes) + 1
    return {"n": len(classes), "bad": bad,
            "bases": [members(c.__bases__) for c in classes] + [[], []],
            "mro": [members(c.__mro__) for c in classes] + [[], []],
            "subclasses": [members(c.__subclasses__()) if c is not object else []
                           for c in classes] + [[], []],
            "issub": issub + [[], []], "alias": [pseudo_alias], "notype": [pseudo_type],
            "abc": [i for i, c in enumerate(classes) if hasattr(c, "__abstractmethods__")]}


functools_HIER = {}
functools_ALIAS = list[int]
functools_NOTYPE = object()
functools_STEP = [["ret", 1], ["ret", 2], ["raise"]]


def functools_script(rng, n, calls):
    """`calls` is how many inner calls one script may make. The first may be the key itself, for
    re-entrancy, and a later one only a higher key, so that the recursion stays shallow."""
    out = []
    for _ in range(n):
        s = []
        if calls:
            k = len(out)
            for i in range(rng.randrange(0, calls + 1)):
                if i == 0:
                    s.append(["call", rng.randrange(k, n)])
                elif k + 1 < n:
                    s.append(["call", rng.randrange(k + 1, n)])
        else:
            if rng.random() < .1:
                s.append(["clear"])
        s.append(rng.choice([["ret", rng.randrange(0, 9)], ["ret", rng.randrange(0, 9)], ["raise"]]))
        out.append(s)
    return out


functools_SOURCES = [
    ("def g(x: int): pass", [["x", {"cls": 1}]]),
    ("def g(x: int | str): pass", [["x", {"union": [1, 2]}]]),
    ("def g(x: list[int]): pass", [["x", "other"]]),
    ("def g(x: 'Undefined'): pass", [["x", "fw"]]),
    ("def g(x: int | list[int]): pass", [["x", {"union": [1, None]}]]),
    ("def g(x) -> int: pass", [["return", {"cls": 1}]]),
    ("def g(x, y: str): pass", [["y", {"cls": 2}]]),
    ("def g(*, y: str): pass", [["y", {"cls": 2}]]),
    ("def g(x): pass", None),
]


def functools_gen_kwhook(rng):
    """Stored keywords, and call keywords whose `__eq__` may rewrite `p.keywords` inside `PyDict_Contains`, Modules/_functoolsmodule.c:467.
    `functools_kw_crashes` leaves out what the corelibs-partial-vectorcall-stale-kw-count finding turns into a crash."""
    stored = [[n, rng.randrange(0, 9)] for n in rng.sample(["ka", "kb", "kc"], rng.randrange(1, 4))]
    names = {n for n, _ in stored}
    call = []
    for i in range(rng.randrange(0, 5)):
        hook = rng.choice(["none", "none", "add", "swap", "raise"])
        name = "n%d" % i if hook != "none" or rng.random() < .5 else rng.choice(sorted(names))
        if any(c["k"] == name for c in call):
            name = "n%d" % i
        call.append({"k": name, "v": rng.randrange(0, 9), "hook": hook, "n": rng.randrange(0, 3)})
    if functools_kw_crashes(stored, call):
        for c in call:
            if c["hook"] in ("add", "swap"):
                c["hook"] = "none"
    return {"fn": "functools.partial_kwhook", "twin": "c", "stored": stored, "call": call}


def functools_kw_crashes(stored, call):
    d = [n for n, _ in stored]
    merged, tail = None, 0
    for c in call:
        if c["hook"] == "raise":
            return False
        adds = [c["k"] + "z%d" % i for i in range(c["n"])]
        if c["hook"] == "add":
            d = d + adds
        elif c["hook"] == "swap":
            d = (d[:-1] if len(d) >= 2 else d) + adds
        if c["k"] in d:
            merged = list(d) if merged is None else merged
        else:
            tail += 1
    n = len(merged if merged is not None else d)
    return n > len(stored) + tail or n < len(stored)


def functools_teardown_gen(rng):
    """placeholder_reduce through pickle, the weak-reference callbacks of partial_dealloc and lru_cache_dealloc,
    partial_setvectorcall on a stale state, and lru_cache_reduce with the instance's __qualname__."""
    w = rng.randrange(0, 4)
    if w == 0:
        return {"fn": "functools.ph_pickle", "bind": rng.choice(["self", "self", "other", "del"]),
                "pickler": rng.choice(["c", "py"]), "proto": rng.randrange(0, 6)}
    if w == 1:
        refs = [rng.choice(["basic", "cb", "cb", "cbr"]) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
        return {"fn": "functools.teardown", "obj": rng.choice(["partial", "lru3", "lruinf", "lru0"]),
                "dict": rng.random() < .3, "refs": refs}
    if w == 2:
        raw, items = rng.choice([[["PH", 1], [1]], [[1], ["PH"]], [[1], [5]], [[2], [3]], [[1, 2], [1, 2]],
                                 [["PH", 2], ["PH", 2]]])
        n = rng.randrange(0, 4)
        return {"fn": "functools.partial_fast", "twin": "c", "raw": raw, "items": items,
                "more": [10, 11, 12][:n], "vec": rng.random() < .5}
    qual = rng.choice(["str", "str", "str", "int", "del", "nodict", "raise"])
    return {"fn": "functools.lru_reduce", "qual": qual,
            "q": rng.choice(["t", "s", "u", "t.x", "a.<locals>.f", "", "t.<locals>"]),
            "max": rng.choice([None, 0, 3]), "pickler": rng.choice(["c", "py"]), "proto": rng.randrange(0, 6)}


def functools_ph_pickle(case):
    import functools as real
    import pickle
    ph = real.Placeholder
    saved = real.__dict__["Placeholder"]
    dumps = pickle.dumps if case["pickler"] == "c" else pickle._dumps
    try:
        if case["bind"] == "other":
            real.Placeholder = object()
        elif case["bind"] == "del":
            del real.Placeholder
        return py_result(lambda: pickle.loads(dumps(ph, protocol=case["proto"])) is ph)
    finally:
        real.Placeholder = saved


def functools_teardown(case):
    import functools as real
    import weakref
    log, errs = [], []
    if case["obj"] == "partial":
        o = real.partial(max, 1)
    else:
        o = real.lru_cache(maxsize={"lru3": 3, "lruinf": None, "lru0": 0}[case["obj"]])(lambda x: x)
    assert type(o).__module__ == "functools" and type(o) in (real.partial, real._lru_cache_wrapper)
    if case["dict"]:
        o.x = 1
    keep = []
    for k, r in enumerate(case["refs"]):
        if r == "basic":
            keep.append(weakref.ref(o))
        else:
            def cb(w, k=k, r=r):
                log.append([k, w() is None])
                if r == "cbr":
                    raise ValueError(str(k))
            keep.append(weakref.ref(o, cb))
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: errs.append([type(u.exc_value).__name__, str(u.exc_value)])
    try:
        del o
    finally:
        sys.unraisablehook = old
    return {"ok": [log, errs]}


def functools_lru_reduce(case):
    import functools as real
    import pickle
    import types
    mod = types.ModuleType("functools_lrumod")
    sys.modules["functools_lrumod"] = mod

    def f(x):
        return x
    w = real.lru_cache(maxsize=case["max"])(f)
    assert type(w) is real._lru_cache_wrapper
    w.__module__ = "functools_lrumod"
    mod.t = w
    mod.s = object()
    q = case["qual"]
    if q == "str":
        w.__qualname__ = case["q"]
    elif q == "int":
        w.__qualname__ = 7
    elif q == "del":
        del w.__qualname__
    elif q == "nodict":
        w.__dict__ = {}
    elif q == "raise":
        class K(str):
            def __hash__(self):
                return hash("__qualname__")

            def __eq__(self, o):
                raise KeyError("eq")
            __ne__ = None
        w.__dict__ = {K("x"): 1}
    rw = repr(w)

    def red():
        v = w.__reduce__()
        return ["str", v] if isinstance(v, str) else ["obj", type(v).__name__]
    dumps = pickle.dumps if case["pickler"] == "c" else pickle._dumps

    def norm(r):
        if "exc" in r:
            r["msg"] = r["msg"].replace(rw, "WR")
        return r
    try:
        return {"ok": [norm(py_result(red)),
                       norm(py_result(lambda: pickle.loads(dumps(w, protocol=case["proto"])) is w))]}
    finally:
        del sys.modules["functools_lrumod"]

# ---- functools.eff_*: the bodies that run user code, on scripted objects ----
# Every operation on a scripted object writes a line to a log and takes its outcome from a tape, as in
# lean/PyLean/CoreLibs/Functools/EffTape.lean; the outcome and the log are compared.
import inspect as functools_inspect  # noqa: E402
import types as functools_types  # noqa: E402

functools_SD_ONLY = bool(os.environ.get("FUNCTOOLS_SD"))
functools_EFF_ONLY = functools_SD_ONLY or bool(os.environ.get("FUNCTOOLS_EFF"))
functools_EFF_ERR = {"!A": (AttributeError, "a"), "!V": (ValueError, "v"), "!T": (TypeError, "t"), "!R": (RuntimeError, "r"),
                     "!S": (StopIteration, "")}
functools_EFF_GLOBS = {staticmethod: "staticmethod", functools_types.MethodType: "MethodType", int: "int", bool: "bool",
                       tuple: "tuple", dict: "dict", functools_P.partial: "partial",
                       functools_P.partialmethod: "partialmethod", DeprecationWarning: "DeprecationWarning",
                       functools_P.Placeholder: "Placeholder", functools_P._NOT_FOUND: "_NOT_FOUND",
                       functools_P._CacheInfo: "_CacheInfo"}
functools_EFF = functools_types.SimpleNamespace(tape=[], vals={}, log=[], objs={})


class functools_dsub(dict):
    pass


def functools_eff_pick(*keys):
    E = functools_EFF
    xs = next(E.vals[k] for k in keys if k in E.vals)
    v = xs[(E.tape.pop(0) if E.tape else 0) % len(xs)]
    if v in functools_EFF_ERR:
        c, m = functools_EFF_ERR[v]
        raise c(m)
    return v


def functools_eff_enc(x):
    enc = functools_eff_enc
    if x is None or x is True or x is False or x is NotImplemented:
        return str(x)
    t = type(x)
    if hasattr(t, "eff_label"):
        return t.eff_label
    if t is int:
        return "int:%d" % x
    if t is str:
        return "str:" + x
    for k, v in functools_EFF_GLOBS.items():
        if k is x:
            return "glob:" + v
    if t is tuple:
        return "tuple:" + ",".join(map(enc, x))
    if t is dict or t is functools_dsub:
        return ("dict:" if t is dict else "dsub:") + ",".join("%s=%s" % (k, enc(v)) for k, v in x.items())
    if t is functools_types.FunctionType:
        n = x.__code__.co_name
        if n == "<lambda>":
            d = x()
            assert list(d) == ["maxsize", "typed"]
            return "new:params(%s,%s)" % (enc(d["maxsize"]), enc(d["typed"]))
        return "new:" + n
    if t is functools_types.MappingProxyType:
        return "new:registry"
    if t is functools_types.MethodType and x.__name__ == "clear":
        return "new:_clear_cache"
    for op in functools_EFF_OPS:
        if x is getattr(object, op):
            return "objattr:" + op
    if t.__name__ == "K":
        return "new:key"
    raise AssertionError("no label for %s" % t)


functools_EFF_OPS = ["__lt__", "__le__", "__gt__", "__ge__"]


def functools_eff_dec(s):
    if s in ("None", "True", "False"):
        return {"None": None, "True": True, "False": False}[s]
    if len(s) == 2 and s[0] == "o":
        return functools_EFF.objs[s]
    kind, _, r = s.partition(":")
    if kind == "int":
        return int(r)
    if kind == "str":
        return r
    if kind == "names":
        return tuple(r.split(",")) if r else ()
    if kind == "glob":
        if r in functools_EFF_CLS:
            return functools_EFF_CLS[r]
        if r in functools_EFF.objs:
            return functools_EFF.objs[r]
        return next(k for k, v in functools_EFF_GLOBS.items() if v == r)
    if kind == "objattr":
        return getattr(object, r)
    if kind == "tuple":
        return tuple(functools_eff_dec(x) for x in r.split(",")) if r else ()
    if kind in ("dict", "dsub"):
        d = {k: functools_eff_dec(v) for k, v in (p.split("=") for p in r.split(","))} if r else {}
        return d if kind == "dict" else functools_dsub(d)
    raise AssertionError(s)


def functools_eff_note(line):
    functools_EFF.log.append(line)


def functools_eff_class(label, name, call=True):
    dec, enc, pick, note = functools_eff_dec, functools_eff_enc, functools_eff_pick, functools_eff_note

    def __getattribute__(self, a):
        note("get %s %s" % (label, a))
        return dec(pick(a, "get"))

    def __setattr__(self, a, v):
        note("set %s %s %s" % (label, a, enc(v)))
        pick("set")

    def __call__(self, *args, **kw):
        note("call %s(%s;%s)" % (label, ",".join(map(enc, args)), ",".join("%s=%s" % (k, enc(v)) for k, v in kw.items())))
        return dec(pick("call:" + label, "call"))

    def __bool__(self):
        note("bool " + label)
        return dec(pick("truth"))

    def __repr__(self):
        note("repr " + label)
        return dec(pick("repr"))

    def __format__(self, spec):
        assert spec == ""
        note("format " + label)
        return dec(pick("format"))

    def __setitem__(self, k, v):
        note("setitem %s %s %s" % (label, enc(k), enc(v)))
        pick("set")

    def __getitem__(self, k):
        note("item %s %s" % (label, enc(k)))
        return dec(pick("item"))

    def __iadd__(self, o):
        note("binop += %s %s" % (label, enc(o)))
        return dec(pick("binop"))

    def __len__(self):
        note("len " + label)
        return dec(pick("len"))

    def __iter__(self):
        note("iter " + label)
        return dec(pick("iter"))

    def __next__(self):
        note("next " + label)
        v = pick("next")
        if v == "stop":
            raise StopIteration
        return dec(v)

    ns = dict(__getattribute__=__getattribute__, __setattr__=__setattr__, __repr__=__repr__, __format__=__format__,
              __hash__=object.__hash__, eff_label=label, __module__="mod", __qualname__=name)
    if label == "o5":
        ns.update(__iter__=__iter__, __next__=__next__)
    else:
        ns.update(__bool__=__bool__, __setitem__=__setitem__, __getitem__=__getitem__, __iadd__=__iadd__,
                  __len__=__len__, __iter__=__iter__)
        for n, sym in [("lt", "<"), ("le", "<="), ("eq", "=="), ("ne", "!="), ("gt", ">"), ("ge", ">=")]:
            def f(self, o, sym=sym):
                note("cmp %s %s %s" % (label, sym, enc(o)))
                return dec(pick("cmp"))
            ns["__%s__" % n] = f
    if call and label != "o5":
        ns["__call__"] = __call__
    return type(name, (), ns)


def functools_eff_partial_sub(base):
    def __setattr__(self, a, v):
        functools_eff_note("set o4 %s %s" % (a, functools_eff_enc(v)))
        functools_eff_pick("set")
    return type("Sub", (base,), {"__setattr__": __setattr__, "eff_label": "o4"})


functools_EFF_CLS = {"Psub": functools_eff_partial_sub(functools_P.partial),
                     "PMsub": functools_eff_partial_sub(functools_P.partialmethod)}
for functools_k in range(6):
    functools_EFF.objs["o%d" % functools_k] = functools_eff_class(
        "o%d" % functools_k, "T%d" % functools_k, functools_k != 1)()
for functools_k in ["_partial_prepare_merger", "_lru_cache_wrapper", "warnings.warn"]:
    functools_EFF.objs[functools_k] = functools_eff_class("glob:" + functools_k, "G")()
# the module functions of _convert
functools_EFF_CONVERT = {}
for functools_k, functools_v in functools_P._convert.items():
    functools_EFF_CONVERT[functools_k] = [
        (o, functools_EFF.objs.setdefault(f.__code__.co_name, functools_eff_class("glob:" + f.__code__.co_name, "G")()))
        for o, f in functools_v]
functools_EFF_WARN = {"__name__": functools_P.__name__, "__file__": functools_P.__file__, "wraps": functools_P.wraps}
exec(compile("".join(open(functools_P.__file__).readlines()[1181:1196]), functools_P.__file__, "exec"), functools_EFF_WARN)

functools_EFF_VALS = {
    "get": ["o2", "o3", "!A", "!V", "o0", "!A"],
    "__class__": ["glob:staticmethod", "glob:MethodType", "glob:int", "o2", "!V", "glob:bool", "!A"],
    "set": ["ok", "ok", "ok", "!V", "!A", "!T"],
    "call": ["o2", "o3", "!V", "!T", "!A"],
    "truth": ["False", "True", "!V"],
    "cmp": ["True", "False", "o2", "!V"],
    "repr": ["str:r1", "str:r2", "!V", "!A"],
    "format": ["str:f1", "str:f2", "!V", "!A"],
    "iter": ["o5", "o5", "o5", "!V"],
    "next": ["stop", "o2", "o3", "o0", "!V", "!R"],
    "len": ["int:4", "int:4", "int:3", "int:7", "!V"],
    "item": ["o2", "glob:Placeholder", "!V"],
    "binop": ["o2", "o3", "!V"],
}
functools_EFF_FUNC = {  # a function, as far as its attributes are kept by another one
    "__module__": ["str:m", "!A", "!V"], "__name__": ["str:nm", "str:n2", "!A", "!V"],
    "__qualname__": ["str:qn", "!A", "!V"], "__doc__": ["None", "str:d", "!A", "!V"],
    "__annotate__": ["None", "!A", "!V"], "__type_params__": ["tuple:", "!A", "!V"],
    "__dict__": ["dict:", "dict:zz=int:3", "!A", "!V"]}


def functools_eff_c3_gen(rng):
    n = rng.randrange(3, 9)
    bases, mro = [[]], [[0]]
    while len(bases) < n:
        k = len(bases)
        b = rng.sample(range(1, k), min(k - 1, rng.choice([0, 1, 1, 2, 2, 3]))) or [0]
        try:
            m = functools_P._c3_merge([[k]] + [list(mro[x]) for x in b] + [list(b)])
        except RuntimeError:
            continue
        bases.append(b)
        mro.append(m)
    nomro, badmro = [n], [n + 1]
    types = [rng.randrange(1, n) for _ in range(rng.randrange(0, 5))]
    compose = rng.random() < .6
    if compose and rng.random() < .8:
        types = list(dict.fromkeys(types))
    if compose and rng.random() < .15:
        types.insert(rng.randrange(0, len(types) + 1), rng.choice([n, n + 1]))
    if not compose:
        types = list(dict.fromkeys(types)) if rng.random() < .8 else types
    return {"fn": "functools.eff_compose" if compose else "functools.eff_c3_mro", "bases": bases, "mro": mro,
            "subs": [rng.sample(range(1, n), rng.randrange(0, min(4, n))) for _ in range(n)], "nomro": nomro,
            "badmro": badmro, "types": types, "cls": rng.randrange(1, n),
            "tape": [rng.choice([0, 0, 1, 1, 2, 3]) if rng.random() < .97 else rng.randrange(0, 60)
                     for _ in range(rng.randrange(0, 60))]}


def functools_eff_out(r, log):
    """The outcome and the log; for an exception the log goes with the class, the message being compared by itself."""
    return {"ok": [r["ok"], log]} if "ok" in r else {"exc": "; ".join([r["exc"]] + log), "msg": r["msg"]}


def functools_eff_c3_run(case):
    tape, log = list(case["tape"]), []

    def pick(line, xs):
        log.append(line)
        v = xs[(tape.pop(0) if tape else 0) % len(xs)]
        if v == "!V":
            raise ValueError("v")
        if v == "!S":
            raise StopIteration
        return v

    class Meta(type):
        def __getattribute__(cls, a):
            i = type.__getattribute__(cls, "__dict__").get("i")
            if a == "__abstractmethods__":
                if not pick("abc %d" % i, [False, True, True, False, False, True, "!V"]):
                    raise AttributeError(a)
                return frozenset()
            if a == "__class__":
                r = pick("alias %d" % i, [0, 0, 0, 0, 1, "!V"])
                return functools_types.GenericAlias if r else Meta
            if a == "__subclasses__":
                k = case["subs"][i]
                return lambda: [cs[j] for j in pick("subs %d" % i, [k, k, k, [], "!V"])]
            return type.__getattribute__(cls, a)

        def __subclasscheck__(cls, c):
            ci = 0 if c is object else type.__getattribute__(c, "__dict__")["i"]
            return pick("sub %d %d" % (ci, type.__getattribute__(cls, "__dict__")["i"]), [False, True, True, False, "!V", "!S"])

    class NoMro:
        pass

    class BadMro:
        def __getattribute__(self, a):
            raise ValueError("m")
    cs = [object]
    for i, b in enumerate(case["bases"][1:], 1):
        cs.append(Meta("C%d" % i, tuple(cs[x] for x in b), {"i": i}))
        assert [cs.index(x) for x in type.__getattribute__(cs[i], "__mro__")] == case["mro"][i]
    cs += [NoMro(), BadMro()]
    f = functools_P._compose_mro if case["fn"].endswith("compose") else functools_P._c3_mro
    r = py_result(lambda: [next(i for i, c in enumerate(cs) if c is x)
                           for x in f(cs[case["cls"]], [cs[t] for t in case["types"]])])
    return functools_eff_out(r, log)


def functools_sd_gen(rng):
    """A singledispatch function, calls of its register and dispatch, and user code that calls them in the middle."""
    n = rng.randrange(3, 8)
    bases, mro = [[]], [[0]]
    while len(bases) < n:
        k = len(bases)
        b = rng.sample(range(1, k), min(k - 1, rng.choice([0, 1, 1, 2, 2]))) or [0]
        try:
            m = functools_P._c3_merge([[k]] + [list(mro[x]) for x in b] + [list(b)])
        except RuntimeError:
            continue
        bases.append(b)
        mro.append(m)
    subs = [[j for j in range(n) if i in bases[j]] if rng.random() < .7 else
            rng.sample(range(1, n), rng.randrange(0, min(4, n))) for i in range(n)]
    cl = lambda: rng.randrange(1, n) if rng.random() < .95 else 0  # noqa: E731
    unions = [rng.sample(range(0, n), rng.randrange(2, min(4, n) + 1)) for _ in range(3)]
    unions[2] = rng.sample(range(1, n), 1) + [60]
    if rng.random() < .3:
        unions[2].append(rng.choice([i for i in range(n) if i not in unions[2]]))
    hint = lambda: rng.choice([cl(), cl(), cl(), 50, 51, 52, 80, 60])  # noqa: E731
    funcs = []
    for _ in range(6):
        ann = rng.choice(["ok"] * 8 + ["missing", "none", "raise"])
        hs = [[85, hint()], [86, hint()]][rng.choice([0, 0, 1]):] if rng.random() < .9 else []
        funcs.append({"ann": ann, "hints": None if ann == "ok" and rng.random() < .1 else hs})
    first = lambda: rng.choice([cl(), cl(), cl(), cl(), 50, 51, 52, 60, 90, 91, 92] +  # noqa: E731
                               [70 + i for i in range(6)] * 2)
    impl = lambda: rng.choice([101, 102, 103, 104, 71])  # noqa: E731
    hooks = [rng.choice([[0, first(), rng.choice([99, impl(), impl(), impl()])], [0, cl(), impl()], [0, cl(), impl()],
                         [1, cl()], [2]]) for _ in range(5)]
    ops = []
    for _ in range(rng.randrange(1, 9)):
        r = rng.random()
        if r < .3:
            ops.append([0, cl(), impl()])
        elif r < .5:
            ops.append([0, first(), rng.choice([99, 99, impl()])] + ([impl()] if rng.random() < .5 else []))
        elif r < .93:
            ops.append([1, cl() if rng.random() < .9 else rng.choice([90, 91, 92, 93])])
        else:
            ops.append([2])
    hot, hook = rng.choice([.1, .3, .8]), rng.choice([0, .05, .2])
    return {"fn": "functools.eff_sd_ops", "bases": bases, "mro": mro, "subs": subs, "unions": unions, "funcs": funcs,
            "hooks": hooks, "ops": ops,
            "tape": [[rng.choice([0, 1, 1, 1, 2, 3, 4]) if rng.random() < .93 else rng.randrange(0, 72)
                      if rng.random() < hot else 0, rng.randrange(1, 6) if rng.random() < hook else 0]
                     for _ in range(rng.randrange(0, 150))]}


def functools_sd_run(case):
    import annotationlib
    import typing
    P = functools_P
    E = functools_types.SimpleNamespace(tape=[tuple(x) for x in case["tape"]], log=[], tok=0, depth=2, mute=0)
    attr = type.__getattribute__

    def scripted(line, outs):
        E.log.append(line)
        o, h = E.tape.pop(0) if E.tape else (0, 0)
        if h and E.depth:
            E.depth -= 1
            try:
                run(case["hooks"][h - 1])
            finally:
                E.depth += 1
        v = outs[o % len(outs)]
        if v in ("!A", "!V", "!K", "!S"):
            raise {"!A": AttributeError("a"), "!V": ValueError("v"), "!K": KeyError("k"), "!S": StopIteration()}[v]
        return v

    def ident(c):
        return 0 if c is object else attr(c, "__dict__")["i"]

    class Meta(type):
        def __getattribute__(cls, a):
            if E.mute:
                return attr(cls, a)
            i = ident(cls)
            if a == "__abstractmethods__":
                return scripted("abc %d" % i, ["!A", "ok", "ok", "!A", "ok", "!V"])
            if a == "__mro__":
                scripted("mro %d" % i, ["ok"] * 7 + ["!V", "!A"])
            if a == "__bases__":
                scripted("bases %d" % i, ["ok"] * 7 + ["!V"])
            if a == "__class__":
                return {"M": Meta, "GA": functools_types.GenericAlias, "UN": functools_types.UnionType}[
                    scripted("class %d" % i, ["M"] * 5 + ["GA", "UN", "!V", "!A", "!S"])]
            if a == "__subclasses__":
                def subclasses():
                    scripted("subs %d" % i, ["ok"] * 4 + ["!V"])
                    return [objs[j] for j in case["subs"][i]]
                return subclasses
            return attr(cls, a)

        def __subclasscheck__(cls, c):
            return scripted("sub %d %d" % (ident(c), ident(cls)), ["F", "T", "T", "F", "T", "F", "!V", "!K", "!S"]) == "T"

        def __repr__(cls):
            if not E.mute:
                scripted("repr %d" % ident(cls), ["ok"] * 3 + ["!V"])
            return "<C%d>" % ident(cls)

    class Obj:
        pass

    class KeyObj:
        def __hash__(self):
            raise KeyError("k")

    class Raises:
        @property
        def __annotate__(self):
            raise ValueError("v")
    E.mute = 1
    objs = {0: object, 60: list[int], 90: 5, 91: {1}, 92: Obj(), 93: KeyObj(), 99: None}
    for i, b in enumerate(case["bases"][1:], 1):
        objs[i] = Meta("C%d" % i, tuple(objs[x] for x in b), {"i": i})
        assert [ident(x) for x in attr(objs[i], "__mro__")] == case["mro"][i]
    for i, u in enumerate(case["unions"]):
        objs[50 + i] = typing.Union[tuple(objs[x] for x in u)]
        assert all(x is objs[y] or y == 60 for x, y in zip(objs[50 + i].__args__, u, strict=True))
    for i in range(101, 105):
        objs[i] = (lambda i: lambda *a: i)(i)
    names = {}
    for i, f in enumerate(case["funcs"]):
        hs = f["hints"]
        if f["ann"] == "missing":
            g = Obj()
        elif f["ann"] == "raise":
            g = Raises()
        elif f["ann"] == "none":
            def g(x):
                pass
        else:
            ns = {"o%d" % k: v for k, v in objs.items()}
            ns["bad"] = lambda: (_ for _ in ()).throw(ValueError("h"))
            sig = {85: "", 86: ""}
            for nm, h in hs or []:
                sig[nm] = {85: ":", 86: "->"}[nm] + ("Undefined" if h == 80 else "o%d" % h)
            exec("def g(x%s)%s: pass" % (sig[85], sig[86]), ns)
            g = ns["g"]
            if hs is None:
                g.__annotate__ = lambda format: ns["bad"]()
            elif not hs:
                g.__annotate__ = lambda format: {}
            else:
                got = typing.get_type_hints(g, format=annotationlib.Format.FORWARDREF)
                assert list(got) == [{85: "x", 86: "return"}[nm] for nm, _ in hs]
                for nm, h in hs:
                    if h == 80:
                        names[repr(got[{85: "x", 86: "return"}[nm]])] = 80
        objs[70 + i] = g
    default = objs[100] = lambda x: 100
    for k in [60, 50, 51, 52, 90, 91, 92, 93] + [70 + i for i in range(6)] + list(range(101, 105)):
        names[repr(objs[k])] = k
    f = P.singledispatch(default)
    E.mute = 0
    c = dict(zip(f.dispatch.__code__.co_freevars, f.dispatch.__closure__))
    ids = {id(v): k for k, v in objs.items()}

    def lab(x):
        if type(x) is functools_types.FunctionType and x.__qualname__ == "singledispatch.<locals>.register.<locals>.<lambda>":
            return 20000 + ids[id(x.__closure__[x.__code__.co_freevars.index("cls")].cell_contents)]
        return ids[id(x)]

    def run(op):
        if op[0] == 0:
            r = f.register(objs[op[1]]) if op[2] == 99 else f.register(objs[op[1]], objs[op[2]])
            return r(objs[op[3]]) if len(op) == 4 and lab(r) >= 20000 else r
        if op[0] == 1:
            return f.dispatch(objs[op[1]])
        E.tok += 1
        return object

    real_hints = typing.get_type_hints

    def hints(*a, **kw):
        assert kw == {"format": annotationlib.Format.FORWARDREF}
        E.mute += 1
        try:
            return real_hints(*a, **kw)
        finally:
            E.mute -= 1
    saved = P.get_cache_token
    P.get_cache_token, typing.get_type_hints = (lambda: E.tok), hints
    out = []
    try:
        for op in case["ops"]:
            try:
                r = lab(run(op))
            except RecursionError:
                raise
            except Exception as e:
                m = str(e)
                for k in sorted(names, key=len, reverse=True):
                    for after in [" is ", ". Use ", " not "]:  # where the texts of register have a repr
                        m = m.replace(" " + k + after, " <r%d>" % names[k] + after)
                r = [type(e).__name__, m]
            data = [[ids[id(k())], ids[id(v)]] for k, v in list(c["dispatch_cache"].cell_contents.data.items())]
            out.append([r, [[ids[id(k)], ids[id(v)]] for k, v in f.registry.items()], data, c["cache_token"].cell_contents])
    finally:
        P.get_cache_token, typing.get_type_hints = saved, real_hints
    return {"ok": [out, E.log]}


def functools_eff_gen(rng):
    if functools_SD_ONLY or rng.random() < .12:
        return functools_sd_gen(rng)
    if rng.random() < .2:
        return functools_eff_c3_gen(rng)
    if rng.random() < .03:
        kind, tn = rng.choice([("noweakref", "int"), ("noweakref", "str"), ("noweakref", "tuple"), ("noweakref", "list"),
                               ("unhashable", "set"), ("unhashable", "Unh"), ("plain", "Obj"), ("plain", "frozenset")])
        return {"fn": "functools.eff_sd_odd", "op": kind, "args": [tn, rng.choice(["none", "same", "changed"])], "kw": [],
                "tape": [], "vals": []}
    fn = rng.choice(["update_wrapper", "wraps", "warn_outer", "warn_inner", "lru", "lru_wrap", "total_ordering",
                     "key_cmp", "key_new", "init_subclass", "cached", "singledispatch", "sd_call", "sdm_init", "sdm_repr",
                     "get_repr", "get_getattr", "get_call", "get_call", "partial_new", "partial_new", "partial_new",
                     "partial_repr", "setstate", "setstate", "unwrap_pm", "unwrap_pm"])
    vals, args, kw, op = dict(functools_EFF_VALS), [], [], ""
    ob = lambda: rng.choice(["o2", "o3", "o0", "o2", "o1"])  # noqa: E731
    names = lambda: "names:" + ",".join(rng.sample(["__a__", "__b__", "__name__", "__dict__"], rng.randrange(0, 4)))  # noqa: E731
    kws = lambda ks: [[k, ob()] for k in rng.sample(ks, rng.randrange(0, len(ks) + 1))]  # noqa: E731
    depth, hot = rng.randrange(0, 40), rng.choice([.1, .3, .7])
    if fn == "update_wrapper":
        args = [ob(), ob(), names(), names()][:rng.choice([0, 1, 2, 2, 3, 4, 4, 4])]
        ks = ["wrapper", "wrapped"]
        kw = [[k, ob()] for k in rng.sample(ks, 1)] if rng.random() < .3 else []
        if rng.random() < .2:
            kw.append([rng.choice(["assigned", "updated"]), names()])
        if len(args) == 4 and rng.random() < .1:
            args.append(ob())
    elif fn == "wraps":
        ph = lambda x: "glob:Placeholder" if rng.random() < .1 else x  # noqa: E731
        args = [ph(ob()), rng.choice(["", ph(names())]), rng.choice(["", ph(names())])]
        args += [ob() for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]
        kw = [[k, ob()] for k in rng.sample(["wrapper", "wrapped"], 1)] if rng.random() < .2 else []
        if rng.random() < .2:
            kw.append([rng.choice(["assigned", "updated"]), names()])
    elif fn == "warn_outer":
        args = [rng.choice(["o2", "o3", "glob:Placeholder"])]
        vals.update(functools_EFF_FUNC)
    elif fn == "warn_inner":
        op = functools_P.__file__
        args = [ob() for _ in range(rng.randrange(1, 4))]
        kw = kws(["function", "sequence", "initial", "zz"])
    elif fn in ("lru", "lru_wrap"):
        vals["__class__"] = ["glob:MethodType", "glob:int", "glob:bool", "!V", "!A", "o2"]
        args = [rng.choice(["", "None", "int:5", "int:-3", "int:0", "True", "False", "str:x", "tuple:", "o1", ob(), ob()]),
                rng.choice(["", "True", "False", "int:1", "None", ob()]), ob()]
    elif fn == "total_ordering":
        args = [ob()]
        for o in functools_EFF_OPS:
            vals[o] = rng.choice([["objattr:" + o, "o2", "!V"], ["o2", "None", "!A", "objattr:" + o], ["!A", "None", "!V"]])
    elif fn == "key_cmp":
        op = rng.choice(["lt", "le", "eq", "ne", "gt", "ge"])
        args = [ob()] + (["key:" + ob(), rng.choice(["key:" + ob(), ob()])] if op == "ne" or rng.random() < .5 else [ob(), ob()])
    elif fn == "key_new":
        args = [ob()] + [ob() for _ in range(rng.choice([0, 1, 1, 2, 3]))]
        kw = rng.choice([[], [["obj", ob()]], [["zz", ob()]]])
    elif fn == "init_subclass":
        args = [ob() for _ in range(rng.randrange(1, 4))]
        kw = kws(["x", "metaclass"])
    elif fn == "cached":
        args = [ob(), rng.choice(["None", ob(), ob(), ob(), ob()])]
        vals["attrname"] = ["str:nm", "str:n2", "o2", "None", "!V", "!A"]
        vals["call"] = ["glob:_NOT_FOUND", "o2", "None", "glob:_NOT_FOUND", "!V", "!T"]
    elif fn in ("singledispatch", "sdm_init"):
        args = [rng.choice(["o2", "o3"])] if fn == "singledispatch" else [ob(), rng.choice([ob(), "o1", "o1"])]
        vals.update(functools_EFF_FUNC)
    elif fn == "sd_call":
        args = [rng.choice([ob(), "str:nm", "int:3", "None"]), ob()] + [ob() for _ in range(rng.randrange(0, 4))]
        kw = kws(["a", "b"])
    elif fn in ("sdm_repr", "get_repr"):
        args = [ob()]
        vals["_obj"] = ["None", "o2", "o3", "!V", "!A"]
        vals["__qualname__"] = vals["__name__"] = ["!A", "o2", "str:nm", "None", "!V"]
    elif fn == "get_getattr":
        args = [ob()]
        op = rng.choice(["__name__", "__qualname__", "__isabstractmethod__", "__annotations__", "__type_params__",
                         "__name__", "__wrapped__", "x", "__doc__"])
    elif fn == "get_call":
        args = [ob()] + [ob() for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))]
        kw = kws(["a", "b"])
        vals["_dispatch_arg_index"] = ["int:1", "int:0", "int:1", "int:-1", "int:2", "!V"]
        vals["_obj"] = vals["_cls"] = ["None", "o2", "!V"]
        vals["__get__"] = ["o2", "!A", "o3", "!V"]
        vals["call"] = ["o2", "o3", "o0", "o2", "!V", "!A", "o1"]
    elif fn == "partial_new":
        args = [rng.choice(["glob:Psub", "glob:PMsub"]), ob()] + [
            "glob:Placeholder" if rng.random() < .3 else ob() for _ in range(rng.choice([0, 1, 2, 2, 3, 4]))]
        kw = [[k, "glob:Placeholder" if rng.random() < .1 else ob()] for k in rng.sample("abc", rng.randrange(0, 3))]
        if rng.random() < .8:
            vals["__class__"] = ["glob:partial", "glob:partialmethod", "glob:partial", "glob:partialmethod", "o2", "!V", "!A"]
        vals["_phcount"] = ["int:0", "int:1", "int:2", "int:1", "int:3", "!V", "!A"]
        vals["args"] = ["tuple:", "tuple:o2,glob:Placeholder", "tuple:glob:Placeholder,o3", "o3", "!V", "!A"]
        vals["keywords"] = ["dict:", "dict:a=int:1,z=int:2", "dict:b=o3", "!V", "!A"]
        vals["call:glob:_partial_prepare_merger"] = ["o2", "tuple:int:1,o3", "tuple:int:0,None", "!V"]
        vals["binop"] = ["o2", "!V"]
    elif fn == "partial_repr":
        args = [ob()]
        vals["repr"] = ["str:r1", "str:r2", "!V", "!S"]
        vals["format"] = ["str:f1", "str:f2", "!V", "!S"]
    elif fn == "setstate":
        some = lambda *x: rng.choice(["None", "o2", "o3", *x])  # noqa: E731
        st = [rng.choice(["o2", "o3", "o1", "None"]),
              rng.choice(["o2", "o3", "tuple:", "None"]),
              some("dict:", "None"), some("dict:", "None")]
        args = [ob(), rng.choice(["None", "o2", "o3", "o2", "tuple:" + ",".join(rng.choice([st, st, st[:3], st + ["o2"]]))])]
        if "tuple:" in st:  # nested labels are not parsed
            args[1] = rng.choice(["o2", "o3"])
        vals["__class__"] = ["glob:tuple", "glob:tuple", "glob:tuple", "glob:tuple", "o2", "!V", "!A"]
        vals["next"] = rng.choice([["o2", "o3", "None", "!V"], ["o2", "stop", "None", "o3", "o1"]])
        vals["call:glob:_partial_prepare_merger"] = ["o2", "tuple:int:1,o3", "tuple:int:0,None", "!V"]
    elif fn == "unwrap_pm":
        args = [rng.choice([ob(), ob(), ob(), "None"])]
        vals["__class__"] = ["o2", "glob:partialmethod", "glob:partial", "glob:partialmethod", "glob:partial", "o3", "!V", "!A"]
        hot = rng.choice([.3, .6, .9])
    if fn in ("lru", "lru_wrap", "cached", "partial_new", "setstate", "get_call", "sd_call") and rng.random() < .5:
        hot = .15
    zero = 0
    tape = [rng.randrange(0, 420) if rng.random() < hot else zero for _ in range(depth)]
    if fn == "setstate":  # an empty tape answers "o2" forever, and tuple() of such an iterator does not end
        tape = tape + [1, 3] * 20
    return {"fn": "functools.eff_" + fn, "op": op, "args": args, "kw": kw, "tape": tape,
            "vals": [[k, v] for k, v in vals.items()]}


def functools_eff_cell(f, name, value):
    f.__closure__[f.__code__.co_freevars.index(name)].cell_contents = value


def functools_eff_odd(case):
    """`dispatch` of an object that is no class, with one class in the cache."""
    class Unh:
        __hash__ = None

    class Obj:
        pass

    class A(functools_abc.ABC):
        pass
    tn, token = case["args"]
    x = {"int": 5, "str": "s", "tuple": (), "list": [], "set": {1}, "Unh": Unh(), "Obj": Obj(), "frozenset": frozenset()}[tn]
    f = functools_P.singledispatch(lambda x: 0)
    f.dispatch(Obj)
    c = dict(zip(f.dispatch.__code__.co_freevars, f.dispatch.__closure__))
    if token != "none":
        c["cache_token"].cell_contents = functools_abc.get_cache_token()
    if token == "changed":
        A.register(Unh)
    r = py_result(lambda: f.dispatch(x))
    return functools_eff_out(r, [str(len(f.registry)), str(len(c["dispatch_cache"].cell_contents))])


def functools_eff_run(case):
    fn = case["fn"][len("functools.eff_"):]
    if fn in ("c3_mro", "compose"):
        return functools_eff_c3_run(case)
    if fn == "sd_odd":
        return functools_eff_odd(case)
    if fn == "sd_ops":
        return functools_sd_run(case)
    P, E = functools_P, functools_EFF
    E.tape, E.vals, E.log = list(case["tape"]), dict(case["vals"]), []
    dec, enc, op = functools_eff_dec, functools_eff_enc, case["op"]
    args = [None if a == "" or a.startswith("key:") else dec(a) for a in case["args"]]
    kw = {k: dec(v) for k, v in case["kw"]}

    def lru(*a):
        ks = {k: v for k, v, s in zip(["maxsize", "typed"], args, case["args"]) if s != ""}
        r = P.lru_cache(**ks)
        if type(r) is functools_types.FunctionType and r.__code__.co_name == "decorating_function":
            if a:
                return enc(r(*a))
            c = dict(zip(r.__code__.co_freevars, r.__closure__))
            return [enc(c["maxsize"].cell_contents), enc(c["typed"].cell_contents)]
        return enc(r) if a else [enc(r)]

    def wraps():
        ks = {k: v for k, v, s in zip(["wrapped", "assigned", "updated"], args, case["args"]) if s != ""}
        return enc(P.wraps(**ks)(*args[3:], **kw))

    def key_cmp():
        K = P.cmp_to_key(args[0])
        xs = [K(dec(s[4:])) if s.startswith("key:") else dec(s) for s in case["args"][1:]]
        if case["args"][1].startswith("key:"):
            return enc(getattr(functools_operator, op)(*xs))
        return enc(getattr(K, "__%s__" % op)(*xs))

    def key_new():
        k = P.cmp_to_key(args[0])(*args[1:], **kw)
        E.log.append("set new:key obj " + enc(k.obj))
        return enc(k)

    def sd_call():
        w = P.singledispatch(lambda: 0)
        functools_eff_cell(w, "funcname", args[0])
        functools_eff_cell(w, "dispatch", args[1])
        return enc(w(*args[2:], **kw))

    def sd():
        w = P.singledispatch(args[0])
        d = w.__dict__
        assert list(d)[:4] == ["register", "dispatch", "registry", "_clear_cache"] and list(d)[-1] == "__wrapped__"
        assert w.register.__code__.co_name == "register" and w.dispatch.__code__.co_name == "dispatch"
        assert dict(w.registry) == {object: args[0]} and d["__wrapped__"] is args[0]
        return enc(w)

    def warn_inner():
        w = P._warn_python_reduce_kwargs_for_test(lambda: 0)
        functools_eff_cell(w, "py_reduce", args[0])
        return enc(w(*args[1:], **kw))

    G, M = P._singledispatchmethod_get, P.singledispatchmethod
    run = {
        "update_wrapper": lambda: enc(P.update_wrapper(*args, **kw)),
        "wraps": wraps,
        "warn_outer": lambda: enc(functools_EFF_WARN["_warn_python_reduce_kwargs"](args[0])),
        "warn_inner": warn_inner,
        "lru": lru,
        "lru_wrap": lambda: lru(args[2]),
        "total_ordering": lambda: enc(P.total_ordering(args[0])),
        "key_cmp": key_cmp,
        "key_new": key_new,
        "init_subclass": lambda: P._PlaceholderType.__init_subclass__.__func__(*args, **kw),
        "cached": lambda: enc(P.cached_property.__get__(*args)),
        "singledispatch": sd,
        "sd_call": sd_call,
        "sdm_init": lambda: M.__init__(*args),
        "sdm_repr": lambda: M.__repr__(args[0]),
        "get_repr": lambda: G.__repr__(args[0]),
        "get_getattr": lambda: enc(G.__getattr__(args[0], op)),
        "get_call": lambda: enc(G.__call__(*args, **kw)),
        "partial_new": lambda: enc(P._partial_new(*args, **kw)),
        "partial_repr": lambda: P._partial_repr(args[0]),
        "setstate": lambda: P.partial.__setstate__(*args),
        "unwrap_pm": lambda: enc(P._unwrap_partialmethod(args[0])),
    }[fn]
    P._warn_python_reduce_kwargs_for_test = functools_EFF_WARN["_warn_python_reduce_kwargs"]
    saved = P._partial_prepare_merger, P._lru_cache_wrapper, P._convert, functools_warnings.warn
    if fn in ("partial_new", "setstate"):
        P._partial_prepare_merger = E.objs["_partial_prepare_merger"]
    P._lru_cache_wrapper, P._convert = E.objs["_lru_cache_wrapper"], functools_EFF_CONVERT
    functools_warnings.warn = E.objs["warnings.warn"]
    try:
        r = py_result(run)
    finally:
        P._partial_prepare_merger, P._lru_cache_wrapper, P._convert, functools_warnings.warn = saved
        del P._warn_python_reduce_kwargs_for_test
    if r.get("exc") == "RecursionError":
        raise AssertionError(case)
    return functools_eff_out(r, E.log)


def functools_gen(rng):
    if functools_EFF_ONLY or rng.random() < .3:
        return functools_eff_gen(rng)
    if functools_TEARDOWN_ONLY or rng.random() < .05:
        return functools_teardown_gen(rng)
    if functools_CROW_ONLY or rng.random() < .06:
        return functools_crow_gen(rng)
    if rng.random() < .1:
        return functools_descr_case(rng)
    if rng.random() < .12:
        return functools_lru_ptr(rng, rng.choice(["c", "py"]))
    r = rng.randrange(0, 27)
    twin = rng.choice(["c", "py"])
    if r == 0:
        xs = [rng.randrange(-3, 6) for _ in range(rng.randrange(0, 5))]
        return {"fn": "functools.reduce", "twin": twin, "xs": xs,
                "noniter": rng.random() < .1, "itfail": rng.random() < .2,
                "iterraise": rng.choice([None, None, None, None, "TypeError", "ValueError"]),
                "initial": rng.choice([None, 0, 7]), "kind": rng.choice(["add", "sub"]),
                "bad": rng.choice([None, None, 2])}
    if r == 1:
        return {"fn": "functools.reduce_wrapper", "werror": rng.random() < .3,
                "names": rng.sample(["function", "sequence", "initial"], rng.randrange(0, 4))}
    if r == 2:
        ops = ["__lt__", "__le__", "__gt__", "__ge__"]
        roots = rng.sample(ops, rng.randrange(0, 3))
        return {"fn": "functools.total_ordering", "roots": roots, "inherit": rng.random() < .3,
                "op": rng.choice(ops), "foreign": rng.random() < .15, "rootbad": rng.random() < .08,
                "res": rng.choice([0, 1, 2, 9]), "eq": rng.choice([0, 1, 3, 9]),
                "ne": rng.choice([0, 1, 4]),
                "setfail": rng.choice([None, None, None, rng.choice(ops)])}
    if r == 3:
        return {"fn": "functools.cmp_key", "twin": twin, "x": rng.randrange(0, 4),
                "other": rng.randrange(0, 4), "otherkind": rng.choice(["key", "key", "key", "duck", "plain"]),
                "op": rng.choice(["lt", "le", "eq", "ne", "gt", "ge"]),
                "bad": rng.choice([None, None, 1]), "res": rng.choice(["int", "int", "obj", "boom"])}
    if r == 4:
        pos = [1] * rng.randrange(0, 3)
        return {"fn": "functools.key_new", "twin": twin, "pos": pos,
                "kw": rng.choice([[], [], [["obj", 2]], [["x", 2]]])}
    if r in (5, 6, 7):
        return {"fn": "functools.partial", "twin": twin, "spec": functools_pspec(rng),
                "more": [rng.randrange(0, 9) for _ in range(rng.randrange(0, 4))],
                "morekw": [["b", 9]] if rng.random() < .3 else []}
    if r == 8:
        return {"fn": "functools.partial_reduce", "twin": twin, "spec": functools_pspec(rng),
                "more": [rng.randrange(0, 9) for _ in range(rng.randrange(0, 4))]}
    if r == 9:
        return {"fn": "functools.descr_get", "twin": twin, "spec": functools_pspec(rng),
                "obj": rng.choice([None, 3]),
                "more": [rng.randrange(0, 5) for _ in range(rng.randrange(0, 3))]}
    if r in (10, 11):
        return functools_setstate_case(rng, twin)
    if r == 12:
        n = rng.randrange(0, 4)
        return {"fn": "functools.partial_repr", "twin": twin, "funcbad": rng.random() < .2,
                "args": [rng.choice(["PH", 1, 2, -1, -2]) for _ in range(n - 1)] + [1] * (n > 0),
                "kw": rng.choice([[], [["a", 1]], [["a", 1], ["b", -1]], [["c", -2]],
                                  [[["sub", "a", "T"], 1]], [[["sub", "a", "b"], 2], ["c", 1]],
                                  [[["raise", "a"], 1]], [[["raise", "a"], -1]], [["a", 1], [["raise", "b"], -1]],
                                  [["b", -1], [["raise", "a"], 1]], [[["nonstr", "a"], -2]], [[["int", 7], 1]],
                                  [[["int", -3], -1], ["a", 1]], [[["int", 0], 2], [["sub", "z", ""], -2]]])}
    if r == 13:
        return {"fn": "functools.placeholder", "twin": twin, "name": rng.choice(["X", "Sub"]),
                "nargs": rng.choice([0, 0, 1])}
    if r in (14, 15):
        n = rng.randrange(0, 3)
        args = [("PH" if i < n - 1 and rng.random() < .5 else 7) for i in range(n)]
        if rng.random() < .05 and args:
            args[-1] = "PH"
        k = rng.randrange(0, 3)
        nest = [("PH" if i < k - 1 and rng.random() < .5 else 8) for i in range(k)]
        return {"fn": "functools.pm_get", "twin": twin,
                "kind": rng.choice(["fn", "fn", "classm", "staticm", "obj", "partial", "custom"]),
                "id": rng.randrange(1, 4), "args": args, "nest": nest,
                "kw": rng.choice([[], [["a", 1]]]), "morekw": rng.choice([[], [["b", 2]]]),
                "abstract": rng.choice(["none", "none", "true", "raise"]),
                "instance": rng.random() < .6,
                "get": rng.choice(["new", "self", "raise"]), "self": rng.choice(["none", "attr", "raise"]),
                "more": [rng.randrange(0, 5) for _ in range(rng.randrange(0, 4))]}
    if r == 16:
        def u(d):
            k = rng.choice(["leaf", "leaf", "part", "pm", "method", "bad"]) if d else "leaf"
            if k == "leaf":
                return {"k": "leaf", "id": rng.randrange(1, 4)}
            if k == "bad":
                return {"k": "bad"}
            return {"k": k, "f": u(d - 1)}
        return {"fn": "functools.unwrap", "obj": u(5)}
    if r == 17:
        return {"fn": "functools.make_key", "typed": False, **functools_lru_call(rng)}
    if r in (18, 19, 20):
        return functools_lru_case(rng, twin)
    if r == 21:
        k = rng.choice(["int", "int", "none", "callable", "other"])
        usable = k == "callable" or rng.random() < .85
        return {"fn": "functools.lru_dec", "twin": twin, "kind": k, "typedbool": rng.random() < .7,
                "n": rng.choice([-2**70, -1, 0, 1, 5, 2**63 - 1]), "callable": usable,
                "fail": usable and rng.random() < .1, "viacache": rng.random() < .15}
    if r == 22:
        seqs = [rng.sample(range(5), rng.randrange(0, 4)) for _ in range(rng.randrange(0, 4))]
        return {"fn": "functools.c3_merge", "seqs": seqs}
    if r == 23:
        classes = functools_worlds(rng)
        key = len(functools_HIER)
        for c in classes[1:]:
            if rng.random() < .3:
                targets = [t for t in classes[1:] if isinstance(t, functools_abc.ABCMeta)
                           and t.__name__ != "H" and not functools_issub(t, c)]
                if targets:
                    functools_vreg(rng.choice(targets), c)
        functools_HIER[key] = classes
        i = rng.randrange(len(classes))
        types = rng.sample(range(len(classes)), rng.randrange(0, len(classes) + 1))
        which = rng.choice(["c3_mro", "compose_mro", "find_impl"])
        if which == "find_impl" and 0 not in types:
            types.append(0)
        w = functools_world_json(classes)
        if rng.random() < .3 and which != "c3_mro":
            types.append(len(classes) + rng.randrange(0, 2))
        extra = {"abcs": [t for t in types if t in w["abc"]]} if which == "c3_mro" else {}
        return {"fn": "functools." + which, "key": key, "cls": i, "types": types, **w, **extra}
    if r == 24:
        return functools_dispatch_case(rng)
    if r == 25:
        return functools_register_case(rng)
    k = rng.randrange(0, 21)
    if k == 13:
        if rng.random() < .7:
            return functools_lru_ptr(rng, twin_pick(rng))
        if rng.random() < .5:
            return {"fn": "functools.lru_evict", "twin": twin_pick(rng), "arm": rng.random() < .7}
        return {"fn": "functools.key_hash", "twin": twin_pick(rng)}
    if k == 14:
        return {"fn": "functools.key_isinstance", "twin": twin_pick(rng)}
    if k == 15:
        return {"fn": "functools.partial_duck", "twin": twin_pick(rng),
                "pargs": [rng.randrange(0, 5) for _ in range(rng.randrange(0, 3))],
                "args": [rng.randrange(5, 9) for _ in range(rng.randrange(0, 3))]}
    if k == 16:
        vals = rng.sample([1, 2, 3, 4], rng.randrange(0, 4))
        return {"fn": "functools.repr_mut", "twin": twin_pick(rng), "vals": vals,
                "mut": rng.choice(vals + [None])}
    if k == 17:
        return {"fn": "functools.repr_read", "bad": rng.choice(["__module__", "__qualname__"])}
    if k == 18:
        return {"fn": "functools.pm_new_fail", "which": rng.choice(["get", "repr", "none"])}
    if k == 19:
        return functools_gen_kwhook(rng)
    if k == 20:
        # one stored argument after `__setstate__`, which a `phcount` from another tuple does not describe
        raw, items = rng.choice([[["PH", 1], [1]], [[1], ["PH"]], [[1], [5]], [[2], [3]]])
        return {"fn": "functools.partial_fast", "twin": "c", "raw": raw, "items": items,
                "more": [10, 11, 12][:rng.randrange(0, 4)], "vec": rng.random() < .5}
    if k == 9:
        return {"fn": "functools.make_key_meta", "n": rng.randrange(1, 3), "typed": rng.random() < .3,
                "bad": rng.random() < .5}
    if k == 10:
        return {"fn": "functools.lru_stacked", "twin": rng.choice(["c", "py"]), "m1": rng.randrange(0, 9),
                "m2": rng.randrange(0, 9), "t1": rng.random() < .5, "t2": rng.random() < .5}
    if k == 11:
        return {"fn": "functools.wraps_ph", "which": rng.choice(["wrapped", "assigned", "updated", "none"])}
    if k == 12:
        return {"fn": "functools.update_wrapper_fn", "attr": rng.choice(["a", "b"]), "entry": rng.choice(["x", "y"])}
    if k == 0:
        names = ["a", "b", "c"]
        return {"fn": "functools.update_wrapper", "viawraps": rng.random() < .3,
                "wrapper": functools_wrapper_spec(rng),
                "wrapped": {"attrs": [[k2, 10 + i] for i, k2 in enumerate(rng.sample(names, 2))],
                            "bad": rng.choice([None, None, None, "b"]),
                            "dictkind": rng.choice(["dict", "dict", "dict", "none", "bad"]),
                            "dict": rng.sample([["y", 5], ["z", 6], ["a", 7], ["__wrapped__", 8]], 2)},
                "assigned": rng.sample(names, rng.randrange(0, 4)),
                "updated": rng.choice([["__dict__"], ["__dict__"], [], ["missing"]])}
    if k == 1:
        return {"fn": "functools.cached_get", "name": rng.choice(["p", "p", None]),
                "func": rng.choice(["ok", "mutate", "raise", "writeraise"]),
                "dict": rng.choice(["rw", "rw", "rw", "none", "class", "frozen", "dictraises", "getfails",
                                    "setfails"]),
                "items": rng.choice([[], [["p", 1]], [["q", 1]]])}
    if k == 2:
        return {"fn": "functools.cached_init",
                "tbl": [["__doc__", rng.choice(["d", None, "RAISE"])],
                        ["__module__", rng.choice(["m", None, "RAISE"])]]}
    if k == 3:
        return {"fn": "functools.set_name", "attr": rng.choice([None, "a", "b"]), "name": "a"}
    if k in (4, 5):
        return functools_sdm_case(rng)
    if k == 6:
        return {"fn": "functools.sd_noarg", "tbl": [["__name__", rng.choice(["f", None, "RAISE"])]]}
    if k == 7:
        return {"fn": "functools.key_sig"}
    return {"fn": "functools.lru_misc", "q": "functools_mod"}


def functools_wrapper_spec(rng):
    hasdict = rng.random() < .85
    return {"dict": [["a", 1], ["y", 2]][:rng.randrange(0, 3)] if hasdict else [], "hasdict": hasdict,
            "setfail": rng.choice([None, None, None, "a", "__wrapped__"])}


def twin_pick(rng):
    return rng.choice(["c", "py"])


def functools_hashres(f):
    r = py_result(f)
    if "exc" in r:
        r["msg"] = "~unhashable type"
    return r


def functools_id(i):
    def f():
        return i
    return f


def functools_setstate_case(rng, twin):
    shape = rng.choice(["four"] * 8 + ["nottuple", "size"])
    state = {"shape": shape, "n": rng.choice([0, 3, 5])}
    raw = [("PH" if rng.random() < .35 else i) for i in range(rng.randrange(0, 4))]
    it = [("PH" if rng.random() < .3 else 10 + i) for i in range(rng.randrange(2, 5))]
    argkind = rng.choice(["tuple", "tuple", "tuple", "sub", "sub", "other"])
    state.update({"callable": rng.random() < .9, "raw": raw, "iter": it, "argkind": argkind,
                  "iterbad": rng.random() < .1, "kw": rng.choice(["none", "dict", "sub", "subbad", "other"]),
                  "iter2": None, "truth": rng.choice(["std", "std", "std", "no", "raise"]),
                  "lenv": rng.choice(["std", "std", "std", "raise"]),
                  "kwitems": rng.choice([[], [["a", 1]]]), "ns": rng.choice(["none", "dict", "other"]),
                  "nsitems": rng.choice([[], [["x", 1]]])})
    if argkind == "sub" and rng.random() < .3 and twin == "py":
        state["iter2"] = [("PH" if rng.random() < .3 else 20 + i) for i in range(rng.randrange(2, 4))]
    if argkind != "sub":
        state["iter"] = raw
    ph_raw = sum(1 for a in raw[:-1] if a == "PH")
    ph_it = sum(1 for a in state["iter"] if a == "PH")
    pyok = sum(1 for a in state["iter"] if a == "PH") == 0 or argkind != "sub"
    # a call of a C partial whose count differs from the slots of its tuple can read or write out of bounds:
    # the finding corelibs-partial-setstate-phcount, reproduced in its own process, not in this one. The
    # tuple must not hold one element either, where the fast path takes over.
    more = [rng.randrange(0, 9) for _ in range(rng.randrange(0, 4))]
    safe = argkind != "sub" or (twin == "py" and pyok and state["iter2"] is None and state["truth"] == "std") or \
        (twin == "c" and len(state["iter"]) >= 2 and
         (ph_it == ph_raw or (ph_it < ph_raw and len(more) <= ph_raw)))
    return {"fn": "functools.setstate", "twin": twin, "state": state, "more": more, "call": safe}


def functools_lru_ptr(rng, twin):
    """Two keys collide, so a dict operation on one of them with the other in the dict runs one `__eq__`, and the
    countdown set by `arm` picks which. The hook may call the wrapper, clear it, or raise."""
    n = rng.randrange(3, 8)
    pair = rng.sample(range(n), 2)
    ops = []
    for _ in range(rng.randrange(2, 16)):
        x = rng.random()
        if x < .05:
            ops.append("clear")
        elif x < .22:
            ops.append(["arm", rng.randrange(1, 6)])
        else:
            ops.append(rng.choice(pair) if rng.random() < .5 else rng.randrange(n))
    hook = [(["clear"] if rng.random() < .15 else ["call", rng.choice(pair) if rng.random() < .6 else rng.randrange(n)])
            for _ in range(rng.randrange(0, 3))]
    hook.append(rng.choice([["ret", 0], ["ret", 0], ["ret", 0], ["raise"]]))
    return {"fn": "functools.lru_ptr", "twin": twin, "maxsize": rng.randrange(1, 5), "ops": ops, "pair": pair,
            "hook": hook, "script": [[st for st in steps if st[0] != "call" or st[1] > k]
                                     for k, steps in enumerate(functools_script(rng, n, 1))],
            "hashes": [hash((1000 if k in pair else k,)) & (2 ** 64 - 1) for k in range(n)]}


def functools_lru_case(rng, twin):
    maxsize = rng.choice([None, 0, 1, 2, 3, 4])
    n = rng.randrange(2, 5)
    ops = ["clear" if rng.random() < .05 else rng.randrange(n) for _ in range(rng.randrange(0, 14))]
    stage = {k: rng.choice([None, None, None, "hash", "getk", "getk", "recheckk", "insertk", "insertk"])
             for k in range(n)}
    pick = lambda name: [k for k in range(n) if stage[k] == name]
    return {"fn": "functools.lru", "twin": twin, "maxsize": maxsize, "ops": ops,
            "scripta": functools_script(rng, n, 1 if maxsize in (0, 1) else 2),
            "scriptb": functools_script(rng, n, 0),
            "hash": pick("hash"), "getk": pick("getk"), "recheckk": pick("recheckk"),
            "insertk": pick("insertk")}


def functools_register_case(rng):
    k = rng.randrange(0, 4)
    if k == 0:
        return {"fn": "functools.register", "withfunc": rng.random() < .5,
                "first": {"k": "val", "v": rng.choice([{"cls": 1}, {"union": [1, 2]}, {"union": [1, None]},
                                                       "other"])}}
    src, hints = rng.choice(functools_SOURCES)
    return {"fn": "functools.register", "withfunc": rng.random() < .1,
            "first": {"k": "func", "hints": hints, "src": src}}


def functools_sdm_case(rng):
    if rng.random() < .3:
        # a real function underneath, so `_dispatch_arg_index`, Lib/functools.py:1066, can be 1
        return {"fn": "functools.sdm", "tbl": [["__qualname__", "A.f"], ["__name__", "f"], ["__module__", "m"], ["__doc__", "d"]],
                "callable": True, "hasget": True, "absbad": False, "isfunc": True, "reprbad": False,
                "kind": rng.choice(["fn", "classm", "staticm", "obj", "partial"]),
                "id": rng.randrange(1, 4), "obj": rng.choice([None, None, 501]), "what": "call", "name": "foo",
                "more": rng.choice([[], [1], [1, 2], [1, 2, 3]]), "register": rng.random() < .5,
                "badclass": rng.random() < .1}
    tbl = [["__qualname__", rng.choice(["A.f", None, "RAISE", "FMT"])],
           ["__name__", rng.choice(["f", None, None, "RAISE", "FMT"])],
           ["__module__", rng.choice(["m", None, "RAISE"])],
           ["__doc__", rng.choice(["d", None])], ["__annotations__", rng.choice([None, 7])]]
    return {"fn": "functools.sdm", "tbl": tbl, "callable": rng.random() < .8,
            "hasget": rng.choice([True, True, True, False, False, "raise"]), "reprbad": rng.random() < .3,
            "absbad": rng.random() < .2, "isfunc": False, "kind": rng.choice(["fn", "classm", "staticm", "obj", "partial"]),
            "id": rng.randrange(1, 4), "obj": rng.choice([None, 501, -1]),
            "what": rng.choice(["repr", "getrepr", "getattr", "call", "call", "abstract", "wrapped"]),
            "name": rng.choice(["__name__", "__qualname__", "__annotations__", "__isabstractmethod__", "foo", "__wrapped2__"]),
            "more": rng.choice([[], [1], [1, 2]]), "register": rng.random() < .5, "badclass": rng.random() < .1}


def functools_dispatch_case(rng):
    classes = functools_worlds(rng)
    m = rng.choice([functools_P])

    def f(x):
        return 1000
    d = m.singledispatch(f)
    worlds, ops, out = [], [], []

    def snap():
        worlds.append(functools_world_json(classes))
        return len(worlds) - 1

    w = snap()
    for step in range(rng.randrange(1, 8)):
        a = rng.randrange(0, 4)
        tok = functools_abc.get_cache_token()
        c = rng.randrange(1, len(classes)) if len(classes) > 1 else 0
        if a == 0 and len(classes) > 1:
            impl = 2000 + step
            cc = rng.random() < .3 and len(classes) > 2
            if cc:
                pick = rng.sample(range(1, len(classes)), 2)
                u = classes[pick[0]] | classes[pick[1]]
                d.register(u, lambda x, impl=impl: impl)
                ops.append({"op": "regu", "cs": pick, "impl": impl, "w": w, "token": tok})
            else:
                d.register(classes[c], lambda x, impl=impl: impl)
                ops.append({"op": "reg", "c": c, "impl": impl, "w": w, "token": tok})
        elif a == 1:
            targets = [t for t in classes[1:] if isinstance(t, functools_abc.ABCMeta)
                       and t.__name__ != "H" and not functools_issub(t, classes[c])]
            if targets and classes[c] is not object:
                functools_vreg(rng.choice(targets), classes[c])
                w = snap()
        else:
            cls = classes[rng.randrange(0, len(classes))]
            ops.append({"op": "disp", "c": classes.index(cls), "w": w, "token": tok})
            try:
                impl = d.dispatch(cls)
                out.append({"ok": impl(None)})
            except RuntimeError as e:
                msg = str(e)
                out.append({"exc": "RuntimeError",
                            "msg": "~Ambiguous dispatch" if msg.startswith("Ambiguous") else msg})
            except ValueError as e:
                out.append({"exc": "ValueError", "msg": str(e)})
    return {"fn": "functools.dispatch", "worlds": worlds, "ops": ops, "expect": out}


class functools_FmtStr(str):
    """A name that `update_wrapper` keeps, whose `__format__` raises."""

    def __format__(self, spec):
        raise ValueError("format")


class functools_reader:
    """An object whose attribute reads follow a table: a value, `None` for AttributeError, or RAISE."""

    def __init__(self, tbl, callable_=True):
        object.__setattr__(self, "_tbl", dict(tbl))

    def __getattribute__(self, k):
        t = object.__getattribute__(self, "_tbl")
        if k in t:
            v = t[k]
            if v == "RAISE":
                raise ValueError("read")
            if v is None:
                raise AttributeError(k)
            return functools_FmtStr(v) if v == "FMT" else v
        if k in ("__class__", "__call__", "__get__", "__wrapped__"):
            return object.__getattribute__(self, k)
        raise AttributeError(k)


def functools_reader_cls(callable_, hasget):
    body = {}
    if callable_:
        body["__call__"] = lambda self, *a: 0
    if hasget == "raise":
        body["__get__"] = property(lambda self: (_ for _ in ()).throw(ValueError("hasattr")))
    elif hasget:
        body["__get__"] = lambda self, o, t=None: self
    return type("R", (functools_reader,), body)


def functools_run(case):
    if case["fn"].startswith("functools.eff_"):
        return functools_eff_run(case)
    fn = case["fn"].split(".")[1]
    if fn.startswith("crow_"):
        return functools_crow_run(case)
    m = functools_mod(case)
    if fn == "reduce":
        bad, kind = case["bad"], case["kind"]

        def f(a, b):
            if b == bad:
                raise ValueError("f")
            return a + b if kind == "add" else a - b
        it = functools_iter(case)
        args = (f, it) if case["initial"] is None else (f, it, case["initial"])
        return py_result(lambda: m.reduce(*args))
    if fn == "lru_ptr":
        return functools_lru_ptr_run(case, m)
    if fn == "lru_evict":
        armed = [False]

        class Kk:
            def __init__(self, n, h):
                self.n, self.h = n, h

            def __hash__(self):
                return self.h

            def __eq__(self, o):
                if armed[0]:
                    raise ValueError("eq")
                return self is o
        a, b, d = Kk(1, 0), Kk(2, 0), Kk(3, 1)

        def user(k):
            if k is d and case["arm"]:
                armed[0] = True
            return k.n * 10
        f = m.lru_cache(maxsize=2)(user)
        out = []
        for key in (a, b, a, d, b):
            try:
                out.append(f(key))
            except ValueError:
                out.append("ValueError")
            armed[0] = False
        i = f.cache_info()
        return {"ok": [out, [i.hits, i.misses, i.currsize]]}
    if fn == "key_hash":
        K = m.cmp_to_key(lambda a, b: 0)
        return py_result(lambda: hash(K(1))) if False else functools_hashres(lambda: hash(K(1)))
    if fn == "key_isinstance":
        K = m.cmp_to_key(lambda a, b: 0)

        def go():
            return isinstance(K(1), K)
        r = py_result(go)
        if "exc" in r:
            r["msg"] = "~isinstance() arg 2 must be a type"
        return r
    if fn == "partial_kwhook":
        return py_result(lambda: functools_run_kwhook(m, case))
    if fn == "partial_fast":
        return py_result(lambda: functools_run_fast(m, case))
    if fn == "ph_pickle":
        return functools_ph_pickle(case)
    if fn == "teardown":
        return functools_teardown(case)
    if fn == "lru_reduce":
        return functools_lru_reduce(case)
    if fn == "partial_duck":
        P = m.partial
        inner = functools_id(1)
        pa = tuple(case["pargs"])

        class Fake:
            func = staticmethod(inner)
            args = pa
            keywords = {}
            _phcount = 0
            _merger = None
            __class__ = property(lambda s: P)

            def __call__(self):
                return 0
        fake = Fake()

        def go():
            p = P(fake, *case["args"])
            return [1 if p.func is inner else 9 if p.func is fake else -1, list(p.args)]
        return py_result(go)
    if fn == "repr_mut":
        P = m.partial
        hold = []

        class V:
            def __init__(self, v):
                self.v = v

            def __repr__(self):
                if self.v == case["mut"] and hold:
                    hold[0].keywords["zz"] = 0
                    hold.clear()
                return str(self.v)

        class F:
            def __repr__(self):
                return "f"

            def __call__(self):
                return 0
        p = P(F(), **{"k%d" % v: V(v) for v in case["vals"]})
        hold.append(p)
        return py_result(lambda: repr(p))
    if fn == "repr_read":
        bad = case["bad"]

        class Meta(type):
            def __getattribute__(cls, name):
                if name == bad:
                    raise ValueError("read")
                if name in ("__module__", "__qualname__"):
                    return name
                return super().__getattribute__(name)

        class S(functools_P.partial, metaclass=Meta):
            pass

        class F:
            def __repr__(self):
                return "f"

            def __call__(self):
                return 0
        return py_result(lambda: repr(S(F())))
    if fn == "pm_new_fail":
        w = case["which"]

        class Obj:
            def __getattr__(self, n):
                if n == "__get__" and w == "get":
                    raise ValueError("get")
                raise AttributeError(n)

            def __repr__(self):
                if w == "repr":
                    raise ValueError("repr")
                return "obj"

        def go():
            functools_P.partialmethod(Obj())
            return "pm"
        r = py_result(go)
        if r.get("exc") == "TypeError":
            r["msg"] = "~the first argument must be a callable or a descriptor"
        return r
    if fn == "make_key_meta":
        class M(type):
            def __eq__(self, o):
                return self is o

        class K(metaclass=M if case["bad"] else type):
            __hash__ = object.__hash__

        def go():
            functools_P._make_key(tuple(K() for _ in range(case["n"])), {}, case["typed"])
            return "key"
        r = py_result(go)
        if "exc" in r:
            r["msg"] = "~unhashable type"
        return r
    if fn == "lru_stacked":
        mod = functools_C if case["twin"] == "c" else functools_P
        inner = mod.lru_cache(maxsize=case["m1"], typed=case["t1"])(lambda x: x)
        outer = mod.lru_cache(maxsize=case["m2"], typed=case["t2"])(inner)
        p = outer.cache_parameters()
        return {"ok": [[p["maxsize"], p["typed"]],
                       1 if outer.cache_info is inner.cache_info or "cache_info" in outer.__dict__ else 2]}
    if fn == "wraps_ph":
        w = case["which"]
        ph = functools_P.Placeholder
        kw = {"assigned": (), "updated": ()}
        target = "x"
        if w == "wrapped":
            target = ph
        elif w != "none":
            kw[w] = ph

        def go():
            functools_P.wraps(target, **kw)
            return "partial"
        return py_result(go)
    if fn == "update_wrapper_fn":
        attr, entry = case["attr"], case["entry"]

        class Wd:
            __name__ = property(lambda self: attr)

        o = Wd()
        o.__dict__["__name__"] = entry

        def w():
            pass
        functools_P.update_wrapper(w, o)
        return {"ok": [w.__name__, w.__dict__.get("__name__")]}
    if fn == "reduce_wrapper":
        vals = {"function": lambda a, b: 1, "sequence": [1, 2], "initial": 0}
        kw = {k: vals[k] for k in case["names"]}
        kw2 = dict(kw)
        if "initial" in kw2 and "function" in kw2 and "sequence" in kw2:
            kw2["sequence"] = [1]
        with functools_warnings.catch_warnings(record=True) as w:
            functools_warnings.simplefilter("error" if case["werror"] else "always")
            r = py_result(lambda: functools_P.reduce(**kw2))
        if r.get("exc") == "TypeError":
            r["msg"] = "~reduce() missing"
        return {"ok": [r, str(w[0].message) if w else (r["msg"] if r.get("exc") == "DeprecationWarning" else None)]}
    if fn == "total_ordering":
        return functools_total(case)
    if fn == "cmp_key":
        return functools_cmp(case, m)
    if fn == "key_new":
        K = m.cmp_to_key(lambda a, b: 0)
        r = py_result(lambda: K(*case["pos"], **dict(case["kw"])).obj)
        return functools_tilde(functools_tilde(functools_tilde(r, "argument"), "keyword"), "missing")
    if fn == "partial":
        return functools_run_partial(case)
    if fn == "partial_reduce":
        return functools_run_reduce(case)
    if fn == "descr_get":
        def go():
            q = functools_build(m, case["spec"])
            return q.__get__(case["obj"], int)(*case["more"])
        return functools_tilde(py_result(go), "object is not callable")
    if fn == "setstate":
        return functools_setstate(case, m)
    if fn == "partial_repr":
        return functools_repr(case, m)
    if fn == "placeholder":
        return functools_placeholder(case, m)
    if fn == "pm_get":
        return functools_pm(case, m)
    if fn == "descr":
        return functools_descr(case)
    if fn == "unwrap":
        return functools_unwrap(case)
    if fn == "make_key":
        args = tuple(functools_val(p) for p in case["args"])
        kw = {k: functools_val(v) for k, v in case["kw"]}
        k = functools_P._make_key(args, kw, False)
        return {"ok": k if isinstance(k, int) else ("tuple" if not isinstance(k, str) else int(k))}
    if fn == "lru":
        return functools_lru(case, m)
    if fn == "lru_dec":
        return functools_lru_dec(case, m)
    if fn == "c3_merge":
        return py_result(lambda: functools_P._c3_merge([list(s) for s in case["seqs"]]))
    if fn in ("c3_mro", "compose_mro", "find_impl"):
        cs = list(functools_HIER[case["key"]]) + [functools_ALIAS, functools_NOTYPE]
        idx = {c: i for i, c in enumerate(cs)}
        cls = cs[case["cls"]]
        if fn == "c3_mro":
            return py_result(lambda: [idx[c] for c in functools_P._c3_mro(
                cls, [cs[a] for a in case["abcs"]])])
        if fn == "compose_mro":
            return py_result(lambda: [idx[c] for c in functools_P._compose_mro(
                cls, [cs[a] for a in case["types"]])])
        reg = {cs[t]: t + 1000 for t in case["types"]}
        return functools_tilde(py_result(lambda: functools_P._find_impl(cls, reg)), "Ambiguous dispatch")
    if fn == "dispatch":
        return {"ok": case["expect"]}
    if fn == "register":
        return functools_register(case)
    if fn == "sd_noarg":
        tbl = dict(case["tbl"])

        def go():
            cls = functools_reader_cls(True, False)
            return functools_P.singledispatch(cls(tbl))()
        return functools_tilde(py_result(go), "\0")
    if fn == "update_wrapper":
        return functools_update_wrapper(case)
    if fn == "cached_get":
        return functools_cached(case)
    if fn == "cached_init":
        return py_result(lambda: (functools_P.cached_property(functools_reader(case["tbl"]))).attrname) \
            if True else None
    if fn == "set_name":
        cp = functools_P.cached_property(lambda s: 1)
        cp.attrname = case["attr"]

        def go():
            cp.__set_name__(object, case["name"])
            return cp.attrname
        return functools_tilde(py_result(go), "Cannot assign the same")
    if fn == "sdm":
        return functools_sdm(case)
    if fn == "key_sig":
        return {"ok": functools_C.cmp_to_key(max).__text_signature__}
    if fn == "lru_misc":
        import copy
        wr = functools_C.lru_cache(functools_mod)
        assert copy.copy(wr) is wr and copy.deepcopy(wr) is wr
        assert wr.__get__(None, int) is wr and type(wr.__get__(1, int)).__name__ == "method"
        return {"ok": [wr.__reduce__()]}
    raise ValueError(fn)


def functools_norm(v, cls=None, obj=None):
    if isinstance(v, bool):
        return 101 if v else 100
    if isinstance(v, functools_R):
        return v.v
    return v


class functools_R:
    """A comparison result that is not a bool."""

    def __init__(self, v):
        self.v = v

    def __bool__(self):
        if self.v == 9:
            raise ValueError("bool")
        return self.v != 0


def functools_total(case):
    foreign, rootbad = case["foreign"], case["rootbad"]
    res, eqv, nev = case["res"], case["eq"], case["ne"]

    def root(s, o):
        if rootbad:
            raise ValueError("root")
        return NotImplemented if foreign else functools_R(res)
    body = {"__eq__": lambda s, o: functools_R(eqv), "__ne__": lambda s, o: functools_R(nev),
            "__hash__": None}
    for r in case["roots"]:
        body[r] = root
    setfail = case["setfail"]

    class Meta(type):
        def __setattr__(cls, k, v):
            if k == setfail:
                raise ValueError("set")
            super().__setattr__(k, v)
    if case["inherit"]:
        base = Meta("B", (), body)
        cls = Meta("T", (base,), {})
    else:
        cls = Meta("T", (), body)

    def go():
        c = functools_P.total_ordering(cls)
        v = getattr(c, case["op"])(c(), c())
        return "NotImplemented" if v is NotImplemented else {"val": functools_norm(v)}
    r = py_result(go)
    return r


class functools_cmpres(int):
    pass


def functools_cmp(case, m):
    bad, kind = case["bad"], case["res"]

    class Res:
        def __init__(self, v):
            self.v = v

        def __lt__(self, o):
            return self.w("lt", self.v < o)

        def __le__(self, o):
            return self.w("le", self.v <= o)

        def __eq__(self, o):
            return self.w("eq", self.v == o)

        def __ne__(self, o):
            return self.w("ne", self.v != o)

        def __gt__(self, o):
            return self.w("gt", self.v > o)

        def __ge__(self, o):
            return self.w("ge", self.v >= o)

        def w(self, op, b):
            if kind == "boom":
                raise ValueError("cmp0")
            if op == "ne":
                return 7
            return 1 if b else 0

    def cmp(a, b):
        if a == bad:
            raise ValueError("cmp")
        return a - b if kind == "int" else Res(a - b)
    K = m.cmp_to_key(cmp)
    x = K(case["x"])

    class Duck:
        obj = case["other"]
    ok = case["otherkind"]
    o = K(case["other"]) if ok == "key" else (Duck() if ok == "duck" else 5)
    op = getattr(functools_operator, case["op"])

    def go():
        v = op(x, o)
        if isinstance(v, bool):
            return 101 if v else 100
        return v
    r = py_result(go)
    if r.get("exc") == "AttributeError":
        r["msg"] = "~object has no attribute 'obj'"
    return r


def functools_repr(case, m):
    PH = m.Placeholder

    class V:
        def __init__(self, v):
            self.v = v

        def __repr__(self):
            if self.v == -1:
                raise ValueError("arg")
            return str(self.v)

    class F:
        def __call__(self):
            return 0

        def __repr__(self):
            if case["funcbad"]:
                raise ValueError("func")
            return "F"
    class K(str):
        def __str__(self):
            if self.mode == "raise":
                raise ValueError("key")
            if self.mode == "nonstr":
                return 5
            return self.text

    def key(k):
        if isinstance(k, str):
            return k
        if k[0] == "int":
            return k[1]
        o = K(k[1])
        o.mode = k[0]
        o.text = k[2] if k[0] == "sub" else ""
        return o
    p = m.partial(F())
    conv = lambda a: PH if a == "PH" else (p if a == -2 else V(a))
    args = tuple(conv(a) for a in case["args"])
    kw = {key(k): conv(v) for k, v in case["kw"]}
    p.__setstate__((p.func, args, kw, None))
    return functools_tilde(py_result(lambda: repr(p)), "__str__() must return a str")


def functools_ph_new(m, a, nargs):
    r = py_result(lambda: m._PlaceholderType(*[1] * nargs) is a)
    if "exc" in r and "positional argument" in r["msg"]:
        r["msg"] = "~takes 1 positional argument"
    return r


def functools_placeholder(case, m):
    a = m._PlaceholderType()
    b = m.Placeholder

    def sub():
        type(m._PlaceholderType)(case["name"], (m._PlaceholderType,), {})
    return {"ok": [a is b, repr(a), a.__reduce__(), py_result(sub),
                   functools_ph_new(m, a, case["nargs"])]}


class functools_targets:
    pass


def functools_pm(case, m):
    P = m.Placeholder
    args = [P if a == "PH" else a for a in case["args"]]
    nest = [P if a == "PH" else a for a in case["nest"]]
    i = case["id"]
    holder = {}

    def norm(a):
        if isinstance(a, holder["A"]):
            return 501
        if a is holder["A"]:
            return 502
        return a

    def target(*a, **k):
        return [i, [norm(x) for x in a], [[x, y] for x, y in k.items()]]
    kind = case["kind"]
    ab = case["abstract"]

    class Abs:
        """A plain callable with the `__isabstractmethod__` the case asks for."""

        def __call__(self, *a, **k):
            return target(*a, **k)

        @property
        def __isabstractmethod__(self):
            if ab == "raise":
                raise ValueError("abs")
            if ab == "true":
                return True
            raise AttributeError("__isabstractmethod__")

    class Func(Abs):
        def __get__(self, obj, cls=None):
            if obj is None:
                return self
            return functools_operator_bound(self, obj)

    def wrapf(x):
        return x

    def bound(f, o):
        class Mt(Abs):
            __self__ = o

            def __call__(self, *a, **k):
                return f(o, *a, **k)
        return Mt()
    functools_operator_bound = bound
    if kind == "fn":
        func = Func()
    elif kind == "classm":
        class Cm(Abs):
            __call__ = None

            def __get__(self, obj, cls=None):
                return bound(target, cls)
        func = Cm()
        if True:
            del_call = None
    elif kind == "staticm":
        class Sm(Abs):
            def __get__(self, obj, cls=None):
                return target
        func = Sm()
    elif kind == "obj":
        func = Abs()
    elif kind == "partial":
        class Pa(Abs):
            def __get__(self, obj, cls=None):
                return self if obj is None else bound(target, obj)
        func = Pa()
    else:
        ge, se = case["get"], case["self"]

        class Cu(Abs):
            def __get__(self, obj, cls=None):
                if ge == "raise":
                    raise ValueError("get")
                if ge == "self":
                    return self

                class New:
                    def __call__(self2, *a, **k):
                        return [i + 100, [norm(x) for x in a], [[x, y] for x, y in k.items()]]

                    @property
                    def __self__(self2):
                        if se == "raise":
                            raise ValueError("self")
                        if se == "attr":
                            return 700
                        raise AttributeError("__self__")
                return New()
        func = Cu()

    def go():
        pm = m.partialmethod(func, *args, **dict(case["kw"]))
        if nest:
            pm = m.partialmethod(pm, *nest)

        class A:
            h = pm
        holder["A"] = A
        got = pm.__get__(A() if case["instance"] else None, A)
        return got(*case["more"], **dict(case["morekw"]))
    r = py_result(go)
    if "exc" in r and "cls_or_self" in r["msg"]:
        r["msg"] = "~_method() missing 1 required positional argument: 'cls_or_self'"
    if "exc" in r and "object is not callable" in r["msg"]:
        r["msg"] = "~object is not callable"
    if "exc" in r and "must be a callable" in r["msg"]:
        r["msg"] = "~the first argument must be a callable or a descriptor"
    return r


def functools_unwrap(case):
    P = functools_P

    def mk(u):
        k = u["k"]
        if k == "leaf":
            def f():
                return u["id"]
            return f
        if k == "bad":
            class Bad:
                @property
                def __partialmethod__(self):
                    raise ValueError("read")
            return Bad()
        inner = mk(u["f"])
        if k == "part":
            o = object.__new__(P.partial)
            o.func = inner
            return o
        if k == "pm":
            o = object.__new__(P.partialmethod)
            o.func = inner
            return o

        class Met:
            pass
        o = Met()
        o.__partialmethod__ = inner
        return o

    def go():
        r = P._unwrap_partialmethod(mk(case["obj"]))
        return r() if type(r).__name__ == "function" else "method"
    return py_result(go)


def functools_setstate(case, m):
    PH = m.Placeholder
    st = case["state"]
    conv = lambda l: tuple(PH if a == "PH" else a for a in l)
    if st["shape"] == "nottuple":
        state = [1]
    elif st["shape"] == "size":
        state = (1,) * st["n"]
    else:
        fn = (lambda *a, **k: [1, list(a), [[x, y] for x, y in k.items()]]) if st["callable"] else 5
        ak = st["argkind"]
        if ak == "tuple":
            a = conv(st["raw"])
        elif ak == "sub":
            it, itbad = conv(st["iter"]), st["iterbad"]
            it2 = conv(st["iter2"]) if st["iter2"] is not None else None
            truth, lenv = st["truth"], st["lenv"]
            calls = []

            class T(tuple):
                def __iter__(self):
                    if itbad and not calls:
                        raise ValueError("iter")
                    calls.append(1)
                    return iter(it2 if it2 is not None and len(calls) > 1 else it)

                def __bool__(self):
                    if truth == "raise":
                        raise ValueError("truth")
                    return False if truth == "no" else tuple.__len__(self) != 0

                def __len__(self):
                    if lenv == "raise":
                        raise ValueError("len")
                    return tuple.__len__(self)
            a = T(conv(st["raw"]))
        else:
            a = list(conv(st["raw"]))
        ki = dict(st["kwitems"])
        kk = st["kw"]
        if kk == "none":
            kw = None
        elif kk == "dict":
            kw = ki
        elif kk == "sub":
            class D(dict):
                pass
            kw = D(ki)
        elif kk == "subbad":
            class D2(dict):
                def keys(self):
                    raise ValueError("conv")

                def __iter__(self):
                    raise ValueError("conv")
            kw = D2(ki)
        else:
            kw = 5
        ns = None if st["ns"] == "none" else (dict(st["nsitems"]) if st["ns"] == "dict" else 5)
        state = (fn, a, kw, ns)
    p = m.partial(lambda: 0)

    def go():
        p.__setstate__(state)
        _, _, rs = p.__reduce__()
        red = [["PH" if a is PH else a for a in rs[1]],
               [[k, v] for k, v in rs[2].items()] if rs[2] is not None else None,
               [[k, v] for k, v in rs[3].items()] if rs[3] is not None else None]
        if case["call"]:
            return [red, py_result(lambda: p(*case["more"]))]
        return [red, None]
    return py_result(go)


class functools_key:
    """A key whose hash is shared, so every lookup compares; `__eq__` raises when poisoned."""
    poison = None   # set of keys armed now, with the remaining compares

    def __init__(self, n, stage):
        self.n, self.stage = n, stage
        self.count = None

    def __hash__(self):
        if self.stage == "hash":
            raise TypeError("unhashable")
        return 0

    def __eq__(self, other):
        for k in (self, other):
            if k.count is not None:
                k.count -= 1
                if k.count <= 0:
                    k.count = None
                    raise ValueError("eq")
        return self.n == other.n


def functools_lru_ptr_run(case, m):
    box = {"left": None}

    def run(steps):
        for s in steps:
            if s[0] == "ret":
                return s[1]
            if s[0] == "raise":
                raise ValueError("f")
            if s[0] == "clear":
                box["w"].cache_clear()
            if s[0] == "call":
                try:
                    box["w"](keys[s[1]])
                except Exception:
                    pass
        return 0

    class Key:
        def __init__(self, n):
            self.n = n

        def __hash__(self):
            return 1000 if self.n in case["pair"] else self.n

        def __eq__(self, other):
            if box["left"] is not None:
                box["left"] -= 1
                if box["left"] == 0:
                    box["left"] = None
                    run(case["hook"])
            return self.n == other.n

    n = len(case["script"])
    keys = [Key(i) for i in range(n)]

    def user(key):
        return run(case["script"][key.n])
    box["w"] = w = m.lru_cache(maxsize=case["maxsize"])(user)
    out = []
    # bugs/corelibs-lru-evicted-hit-gc-hang.yaml: a case can leave the list with a cycle, and then the collector hangs on
    # this wrapper, so it stays off until `cache_clear` has cut the list
    gc_was_on = functools_gc.isenabled()
    functools_gc.disable()
    try:
        for op in case["ops"]:
            if op == "clear":
                w.cache_clear()
                continue
            if isinstance(op, list):
                box["left"] = op[1]
                continue
            r = py_result(lambda: w(keys[op]))
            i = w.cache_info()
            out.append([r.get("ok") if "ok" in r else r["exc"], i.hits, i.misses, i.currsize])
    finally:
        box["left"] = None
        w.cache_clear()
        if gc_was_on:
            functools_gc.enable()
    return {"ok": out}


def functools_lru(case, m):
    maxsize = case["maxsize"]
    box = {}
    current = []

    def run(steps):
        for s in steps:
            if s[0] == "ret":
                return s[1]
            if s[0] == "raise":
                raise ValueError("f")
            if s[0] == "clear":
                box["w"].cache_clear()
            if s[0] == "call":
                try:
                    call(s[1])
                except Exception:
                    pass
        return 0

    def f(key):
        if key.stage == "get":
            key.count = None
        mi = box["w"].cache_info().misses
        steps = case["scripta"][key.n] if mi % 2 == 1 else case["scriptb"][key.n]
        r = run(steps)
        size = box["w"].cache_info().currsize
        if key.stage == "recheck":
            key.count = 1
        elif key.stage == "insert" and maxsize is not None and size + 1 < maxsize + 0:
            key.count = size + 1
        return r

    def stage(n):
        for name, l in (("hash", "hash"), ("get", "getk"), ("recheck", "recheckk"), ("insert", "insertk")):
            if n in case[l]:
                return name
        return None

    def call(n):
        st = stage(n)
        if maxsize is None and st in ("recheck", "insert"):
            st = None
        if maxsize == 0:
            st = None
        key = functools_key(n, st)
        if st == "get":
            key.count = 1
        try:
            return box["w"](key)
        finally:
            key.count = None
    box["w"] = w = m.lru_cache(maxsize=maxsize)(f)
    out = []
    for op in case["ops"]:
        if op == "clear":
            w.cache_clear()
            continue
        r = py_result(lambda: call(op))
        if r.get("exc") == "TypeError":
            r["msg"] = "~unhashable"
        if r.get("exc") == "KeyError":
            r["msg"] = "~key"
        out.append(r)
    i = w.cache_info()
    return {"ok": [out, [i.hits, i.misses, i.maxsize, i.currsize]]}


def functools_lru_dec(case, m):
    k = case["kind"]
    fail = case["fail"]

    class F:
        def __call__(self):
            return 0

        @property
        def __module__(self):
            raise ValueError("read")
    user = (F() if fail else (lambda: 0)) if case["callable"] else 5
    arg = {"int": case["n"], "none": None, "callable": user, "other": 1.5}[k]
    typed = case["typedbool"]
    if k == "callable":
        typed = False if case["typedbool"] else 1

    def go():
        if case["viacache"]:
            w = m.cache(user)
        else:
            w = m.lru_cache(arg, typed)
            if k != "callable":
                w = w(user)
        p = w.cache_parameters()
        i = p["maxsize"]
        mode = "infinite" if i is None else "uncached" if i == 0 else int(i)
        return [mode, i, p["typed"]]
    return functools_tilde(py_result(go), "\0")


def functools_register(case):
    d = functools_P.singledispatch(lambda x: 1000)
    first = case["first"]
    table = {1: int, 2: str}
    funcarg = (lambda x: 7) if case["withfunc"] else None

    def val(v):
        if v == "other":
            return 5
        if "cls" in v:
            return table[v["cls"]]
        args = [table[a] if a is not None else list[int] for a in v["union"]]
        return args[0] | args[1]

    def go():
        if first["k"] == "val":
            r = d.register(val(first["v"]), funcarg)
        else:
            ns = {}
            exec(first["src"], ns)
            r = d.register(ns["g"], funcarg)
        keys = sorted({object: 0, int: 1, str: 2}[k] for k in d.registry)
        kind = "decorator" if getattr(r, "__name__", "") == "<lambda>" and funcarg is None \
            and first["k"] == "val" else "func"
        return [kind, keys]
    r = py_result(go)
    if "exc" in r and r["exc"] == "TypeError":
        msg = r["msg"]
        if "Use either" in msg:
            r["msg"] = "~Invalid first argument to `register()`: Use either `@register(some_class)`"
        elif "is not a class or union type" in msg:
            r["msg"] = "~Invalid first argument to `register()`. is not a class or union type."
        elif "not all arguments" in msg:
            r["msg"] = "~Invalid annotation: not all arguments are classes."
        elif "unresolved forward" in msg:
            r["msg"] = "~Invalid annotation: is an unresolved forward reference."
        elif "is not a class" in msg:
            r["msg"] = "~Invalid annotation: is not a class."
    return r


def functools_update_wrapper(case):
    wr, wd = case["wrapper"], case["wrapped"]
    setfail = wr["setfail"]

    class Base:
        __slots__ = ()

        def __setattr__(self, k, v):
            if k == setfail:
                raise ValueError("set")
            object.__setattr__(self, k, v)

    class WithDict(Base):
        pass

    class Slots(Base):
        __slots__ = ("a", "b", "c", "y", "__wrapped__")

    if wr["hasdict"]:
        wrapper = WithDict()
        for k, v in wr["dict"]:
            wrapper.__dict__[k] = v
    else:
        wrapper = Slots()
    attrs, bad, dk, dd = dict(wd["attrs"]), wd["bad"], wd["dictkind"], dict(wd["dict"])

    class W:
        def __getattribute__(self, k):
            if k == bad:
                raise ValueError("read")
            if k in attrs:
                return attrs[k]
            if k == "__dict__":
                if dk == "bad":
                    raise ValueError("dict")
                if dk == "none":
                    raise AttributeError(k)
                return dd
            if k == "__class__":
                return W
            raise AttributeError(k)
    wrapped = W()

    def go():
        if case["viawraps"]:
            r = functools_P.wraps(wrapped, tuple(case["assigned"]), tuple(case["updated"]))(wrapper)
        else:
            r = functools_P.update_wrapper(wrapper, wrapped, tuple(case["assigned"]), tuple(case["updated"]))
        fix = lambda v: 7 if v is wrapped else v
        if wr["hasdict"]:
            return [sorted([k, fix(v)] for k, v in r.__dict__.items()), []]
        slots = [[n, fix(getattr(r, n))] for n in Slots.__slots__ if hasattr(r, n)]
        return [[], sorted(slots)]
    res = py_result(go)
    if res.get("exc") == "AttributeError":
        res["msg"] = "~object has no attribute"
    return res


def functools_cached(case):
    class Plain:
        pass
    name, mode, dk, items = case["name"], case["func"], case["dict"], case["items"]

    class Custom:
        __slots__ = ("store",)

        def __init__(self, store):
            self.store = store

        @property
        def __dict__(self):
            if dk == "dictraises":
                raise ValueError("dict")
            return self.store

    class GetFails(dict):
        def get(self, *a):
            raise ValueError("get")

    class SetFails(dict):
        def __setitem__(self, k, v):
            raise ValueError("set")

    def func(self):
        d = self.__dict__
        if mode == "raise":
            raise ValueError("f")
        if mode == "writeraise":
            dict.__setitem__(d, "extra", 3)
            raise ValueError("f")
        if mode == "mutate":
            dict.__setitem__(d, "extra", 3)
            dict.__setitem__(d, name or "p", 9)
        return 5
    cp = functools_P.cached_property(func)
    cp.attrname = name
    if dk == "class":
        inst = None
    elif dk == "none":
        inst = type("S", (), {"__slots__": ()})()
    elif dk == "frozen":
        inst = functools_frozen(dict(items))
    elif dk == "dictraises":
        inst = Custom({})
    elif dk == "getfails":
        inst = Custom(GetFails(items))
    elif dk == "setfails":
        inst = Custom(SetFails(items))
    else:
        inst = Plain()
        inst.__dict__.update(items)

    def state():
        if dk in ("class", "none", "dictraises"):
            return None
        return sorted([k, x] for k, x in inst.__dict__.items())

    def go():
        v = cp.__get__(inst, Plain)
        if v is cp:
            return "self"
        return [v, state()]
    r = py_result(go)
    if "exc" in r and "No '__dict__'" in r["msg"]:
        r["msg"] = "~No '__dict__' attribute on instance"
    if "exc" in r and "does not support item assignment" in r["msg"]:
        r["msg"] = "~The '__dict__' attribute does not support item assignment"
    return {"ok": {"r": r, "d": state()}}


class functools_FrozenDict(dict):
    def __setitem__(self, k, v):
        raise TypeError("frozen")


class functools_frozen:
    __slots__ = ("__dict__",)

    def __init__(self, d):
        object.__setattr__(self, "__dict__", d)
        self.__class__ = functools_frozen
        functools_frozen_store[id(self)] = functools_FrozenDict(d)

    def __getattribute__(self, k):
        if k == "__dict__":
            return functools_frozen_store[id(self)]
        return object.__getattribute__(self, k)


functools_frozen_store = {}


def functools_sdm(case):
    i = case["id"]
    tbl = dict(case["tbl"])
    if case["absbad"]:
        tbl["__isabstractmethod__"] = "RAISE"
    cls = functools_reader_cls(case["callable"], case["hasget"])
    if case["reprbad"]:
        def bad_repr(self):
            raise ValueError("repr")
        cls.__repr__ = bad_repr
    if case["isfunc"]:
        def f(*a, **k):
            raise AssertionError("the dispatcher has its own implementation")
        f.__qualname__, f.__name__, f.__module__, f.__doc__ = tbl["__qualname__"], tbl["__name__"], tbl["__module__"], tbl["__doc__"]
    else:
        f = cls(tbl)
    what = case["what"]
    obj = case["obj"]

    class Obj:
        def __repr__(self):
            if obj == -1:
                raise ValueError("objrepr")
            return str(obj)

    class A:
        pass
    inst = None if obj is None else Obj()

    def norm(a):
        if a is inst:
            return obj
        if a is A:
            return 502
        return a

    def target(*a, **k):
        return [i, [norm(x) for x in a], []]
    kind = case["kind"]
    if kind == "fn":
        impl = target
    elif kind == "classm":
        impl = classmethod(target)
    elif kind == "staticm":
        impl = staticmethod(target)
    elif kind == "obj":
        class C:
            def __call__(self, *a, **k):
                return target(*a, **k)
        impl = C()
    else:
        impl = functools_P.partial(target)

    def go():
        s = functools_P.singledispatchmethod(f)
        # `impl` is what `object` dispatches to in the model too
        s.dispatcher.registry  # read only
        base = None
        s.dispatcher.register(object, impl)
        if what == "repr":
            return repr(s)
        if what == "abstract":
            return s.__isabstractmethod__ is not False and bool(s.__isabstractmethod__)
        g = s.__get__(inst, A)
        if what == "getrepr":
            return repr(g)
        if what == "getattr":
            try:
                v = g.__getattr__(case["name"])
            except AttributeError:
                return None
            return v
        if what == "wrapped":
            return g.__wrapped__ is f
        if case["register"]:
            g.register(int, impl)
        if case["badclass"]:
            class Bad:
                @property
                def __class__(self):
                    raise ValueError("cls")
            return g(*[Bad() for _ in case["more"]])
        return g(*case["more"])
    r = py_result(go)
    if "exc" in r and "is not callable or a descriptor" in r["msg"]:
        r["msg"] = "~is not callable or a descriptor"
    if "exc" in r and "has no attribute '__get__'" in r["msg"]:
        r["msg"] = "~object has no attribute '__get__'"
    return r


# --- descriptor bodies with object identity: Lean `Functools/Descr.lean`, case "functools.descr" ---
import pickle as functools_pickle  # noqa: E402
import types as functools_types  # noqa: E402

functools_ABS = ["absent", "attr", "attrsub", "raise", "true", "false", "obj"]


def functools_descr_case(rng):
    w = rng.choice(["pm", "pm", "pm", "sdm", "sdm", "ph"])
    if w == "ph":
        return {"fn": "functools.descr", "w": "ph", "single": rng.random() < .6}
    absv = rng.choice(functools_ABS)
    bool_ = rng.choice(["true", "false", "raise"])
    if w == "sdm":
        return {"fn": "functools.descr", "w": "sdm", "abs": absv, "bool": bool_,
                "unb": rng.choice(["sdm", "sdm", "del", "user"]), "sdfunc": rng.choice(["keep", "keep", "del"]),
                "sdreg": rng.choice(["none", "none", "shadow"]),
                "ufunc": rng.choice(["value", "attr", "raise"]), "ureg": rng.choice(["value", "attr", "raise"]),
                "instance": rng.random() < .5}
    n = rng.randrange(0, 4)
    args = [("PH" if i < n - 1 and rng.random() < .5 else 100 + i) for i in range(n)]
    getk = rng.choice(["absent", "none", "raise", "attrraise", "desc", "desc", "desc", "desc"])
    return {"fn": "functools.descr", "w": "pm", "twin": rng.choice(["c", "py"]), "abs": absv, "bool": bool_,
            "fcall": getk in ("absent", "raise", "attrraise") or rng.random() < .8,
            "getk": getk,
            "getr": rng.choice(["raise", "self", "new", "new", "new", "rebind", "rebindold", "delpm", "none"]),
            "ncall": rng.random() < .85, "nself": rng.choice(["absent", "raise", "attrsub", "value", "attr"]),
            "args": args, "kw": rng.choice([[], [["a", 110]], [["a", 110], ["b", 111]]]),
            "instance": rng.random() < .6, "abc": rng.random() < .3,
            "more": [120 + i for i in range(rng.randrange(0, 4))],
            "morekw": rng.choice([[], [["b", 130]], [["c", 131]]])}


class functools_AbsErr(AttributeError):
    pass


def functools_abs_ns(case):
    """`__isabstractmethod__` of `self.func` as the case asks, and the object `A` it may return."""
    spec, bspec = case["abs"], case["bool"]

    class A:
        def __bool__(self):
            if bspec == "raise":
                raise ValueError("bool")
            return bspec == "true"
    a = A()

    def get(self):
        if spec == "attr":
            raise AttributeError("abs")
        if spec == "attrsub":
            raise functools_AbsErr("abs")
        if spec == "raise":
            raise ValueError("abs")
        if spec == "true":
            return True
        if spec == "false":
            return False
        return a
    return ({} if spec == "absent" else {"__isabstractmethod__": property(get)}), a


def functools_lab(table, x):
    if type(x) is int and x >= 100:
        return x
    for k, v in table:
        if v is x:
            return k
    return "?"


def functools_descr(case):
    if case["w"] == "ph":
        return functools_descr_ph(case)
    if case["w"] == "sdm":
        return functools_descr_sdm(case)
    return functools_descr_pm(case)


def functools_descr_ph(case):
    P = functools_P
    x = P.Placeholder if case["single"] else object.__new__(P._PlaceholderType)
    ev = py_result(lambda: eval(repr(x), vars(P)) is P.Placeholder)
    saved = sys.modules["functools"]
    sys.modules["functools"] = P
    try:
        pk = py_result(lambda: functools_pickle._loads(functools_pickle._dumps(x)) is P.Placeholder)
    finally:
        sys.modules["functools"] = saved
    return {"ok": [ev, pk]}


def functools_descr_pm(case):
    m = functools_mod(case)
    PH = m.Placeholder
    ns, a = functools_abs_ns(case)
    S = type("S", (), {})()
    table = [(0, None), (1, False), (2, True), (24, a), (25, S)]
    holder = {}

    def rec(label):
        def call(self, *xs, **k):
            return [label, [functools_lab(table, x) for x in xs], [[x, functools_lab(table, y)] for x, y in k.items()]]
        return call

    f2 = type("F2", (), {"__call__": rec(23)})()
    nsN = {}
    if case["ncall"]:
        nsN["__call__"] = rec(22)
    nself = case["nself"]
    if nself != "absent":
        def sget(self):
            if nself == "raise":
                raise ValueError("self")
            if nself == "attrsub":
                raise functools_AbsErr("self")
            if nself == "attr":
                raise AttributeError("self")
            return S
        nsN["__self__"] = property(sget)
    N = type("N", (), nsN)()
    nsF = dict(ns)
    if case["fcall"]:
        nsF["__call__"] = rec(20)
    getk, getr = case["getk"], case["getr"]

    def raiser(exc):
        def get(self):
            raise exc("getattr")
        return property(get)
    if getk == "none":
        nsF["__get__"] = None
    elif getk == "raise":
        nsF["__get__"] = raiser(ValueError)
    elif getk == "attrraise":
        nsF["__get__"] = raiser(AttributeError)
    elif getk == "desc":
        def dget(self, obj, cls=None):
            pm = holder["pm"]
            if getr == "raise":
                raise ValueError("get")
            if getr == "self":
                return self
            if getr == "rebind":
                pm.func = f2
                return f2
            if getr == "rebindold":
                pm.func = f2
                return self
            if getr == "delpm":
                del pm.func
                return N
            if getr == "none":
                return None
            return N
        nsF["__get__"] = dget
    F = type("F", (), nsF)()
    O = type("O", (), {})()

    class C:
        pass
    table += [(11, O), (12, C), (20, F), (22, N), (23, f2)]
    args = [PH if x == "PH" else x for x in case["args"]]
    # the twin's module: its `partialmethod` uses that module's `partial` and `Placeholder`
    pm = m.partialmethod(F, *args, **dict(case["kw"]))
    holder["pm"] = pm
    table.append((10, pm))
    if case["abc"]:
        return {"ok": ["abc", py_result(lambda: "m" in functools_abc.ABCMeta("K", (), {"m": pm}).__abstractmethods__)]}
    r = py_result(lambda: pm.__get__(O if case["instance"] else None, C))
    if "exc" in r:
        return {"ok": ["get", r]}
    g = r["ok"]

    def lab(x):
        return functools_lab(table, x)
    if isinstance(g, m.partial):
        d = g.__dict__
        return {"ok": ["part", lab(g.func), ["PH" if x is PH else lab(x) for x in g.args],
                       [[k, lab(v)] for k, v in g.keywords.items()], lab(d["__self__"]) if "__self__" in d else None]}
    if isinstance(g, functools_types.MethodType):
        desc = ["bound", lab(g.__self__), g.__func__.__partialmethod__ is pm, lab(g.__func__.__isabstractmethod__)]
    else:
        desc = ["fn", g.__partialmethod__ is pm, lab(g.__isabstractmethod__)]
    return {"ok": desc + [py_result(lambda: g(*case["more"], **dict(case["morekw"])))]}


def functools_descr_sdm(case):
    P = functools_P
    ns, a = functools_abs_ns(case)
    nsF = dict(ns)
    nsF["__call__"] = lambda self, *xs: 0
    F = type("F", (), nsF)()
    V = type("V", (), {})()
    uf, ur = case["ufunc"], case["ureg"]

    def ufunc(self):
        if uf == "attr":
            raise AttributeError("ufunc")
        if uf == "raise":
            raise ValueError("ufunc")
        return F

    def ureg(self):
        if ur == "attr":
            raise AttributeError("ureg")
        if ur == "raise":
            raise ValueError("ureg")
        return V
    U = type("U", (), {"func": property(ufunc), "register": property(ureg)})()
    sd = P.singledispatchmethod(F)
    O = type("O", (), {})()

    class C:
        pass
    g = sd.__get__(O if case["instance"] else None, C)
    if case["sdfunc"] == "del":
        del sd.func
    if case["sdreg"] == "shadow":
        sd.register = V
    if case["unb"] == "del":
        del g.__dict__["_unbound"]
    elif case["unb"] == "user":
        g._unbound = U
    table = [(0, None), (1, False), (2, True), (24, a), (20, F), (26, V), (27, U), (40, sd)]

    def desc(r):
        if isinstance(r, functools_types.MethodType) and r.__func__ is P.singledispatchmethod.register:
            return ["bound", functools_lab(table, r.__self__)]
        return functools_lab(table, r)
    T = type(g)
    out = [py_result(lambda: functools_lab(table, T.__dict__["__wrapped__"].fget(g))),
           py_result(lambda: functools_lab(table, g.__wrapped__)),
           py_result(lambda: desc(T.__dict__["register"].fget(g))),
           py_result(lambda: desc(g.register)),
           py_result(lambda: functools_lab(table, sd.__isabstractmethod__)),
           py_result(lambda: "m" in functools_abc.ABCMeta("K", (), {"m": sd}).__abstractmethods__)]
    return {"ok": out}
# ---- C rows of Modules/_functoolsmodule.c (CoreLibs/Functools/C*.lean) ----
# FUNCTOOLS_CROW=1 generates only these cases.

functools_CROW_ONLY = bool(os.environ.get("FUNCTOOLS_CROW"))
# FUNCTOOLS_TEARDOWN=1 generates only the cases of functools_teardown_gen.
functools_TEARDOWN_ONLY = bool(os.environ.get("FUNCTOOLS_TEARDOWN"))
functools_EDGE = [0, 1, 2, -1, -5, 3, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, 10**30, -10**30]


class functools_KS(str):
    """A str subclass key: str's hash, and an __eq__ that raises or defers to str."""
    def __new__(cls, s, raises):
        o = super().__new__(cls, s)
        o.raises = raises
        return o

    __hash__ = str.__hash__

    def __eq__(self, other):
        if self.raises:
            raise ValueError("eq")
        return str.__eq__(self, other)


def functools_crow_key(k):
    name, sub = k
    return name if sub == 0 else functools_KS(name, sub == 2)


def functools_crow_kw(rng, names, nmax):
    out = []
    for n in rng.sample(names, rng.randrange(0, nmax + 1)):
        out.append([n, rng.choice([0, 0, 0, 1, 2])])
    return out


def functools_crow_parg(rng, ph):
    return "PH" if rng.random() < ph else rng.randrange(-3, 10)


def functools_crow_stale(rng):
    """A state for C's __setstate__ with a tuple subclass: the raw items are counted (no trailing Placeholder), the
    iteration is stored. The stored placeholders never outnumber the count, so no call or flattening reads out of
    bounds (corelibs-partial-setstate-phcount covers that crash)."""
    while True:
        raw = [functools_crow_parg(rng, .5) for _ in range(rng.randrange(1, 6))]
        if raw[-1] == "PH":
            continue
        it = [functools_crow_parg(rng, .35) for _ in range(rng.randrange(0, 6))]
        if it.count("PH") <= raw[:-1].count("PH"):
            return [raw, it]


def functools_crow_pspec(rng, depth, stale_ok=False):
    if depth == 0 or rng.random() < .35:
        return {"kind": "base", "id": rng.randrange(1, 4), "callable": rng.random() < .93}
    args = [functools_crow_parg(rng, .35) for _ in range(rng.randrange(0, 5))]
    kw = [[k, s, rng.randrange(0, 9)] for k, s in functools_crow_kw(rng, ["a", "b", "c"], 2)]
    spec = {"kind": "part", "fn": functools_crow_pspec(rng, depth - 1, stale_ok), "args": args, "kw": kw,
            "dict": rng.random() < .2}
    if stale_ok and rng.random() < .3:
        spec["stale"] = functools_crow_stale(rng)
    return spec


def functools_crow_gen(rng):
    r = rng.randrange(4)
    twin = rng.choice(["c", "py"])
    if r == 0:
        spec = functools_crow_pspec(rng, 3, twin == "c")
        if spec["kind"] == "base":
            spec = {"kind": "part", "fn": spec, "args": [], "kw": [], "dict": False}
        cargs = [functools_crow_parg(rng, .1) for _ in range(rng.randrange(0, 6))]
        ckw = [[k, s, rng.randrange(0, 9)] for k, s in functools_crow_kw(rng, ["a", "b", "d"], 2)]
        return {"fn": "functools.crow_partial", "twin": twin, "spec": spec, "cargs": cargs, "ckw": ckw}
    if r == 1:
        n = rng.choice([0, 1, 2, 3, 4, 5, 6, 7])
        its = []
        for i in range(n):
            its.append(rng.choice(["item"] * 6 + ["raise"]))
        calls = [[rng.random() < .15, rng.random() < .2, rng.random() < .2] for _ in range(n + 1)]
        return {"fn": "functools.crow_reduce", "twin": twin, "xs": [rng.randrange(-5, 9) for _ in range(n)],
                "its": its, "calls": calls,
                "getiter": rng.choice([None] * 8 + ["TypeError", "ValueError"]),
                "selfiter": rng.random() < .1,
                "init": rng.choice(["missing", "missing", "given", "sentinel"]), "initv": rng.randrange(-3, 5)}
    if r == 2:
        def tok(slot):
            if slot == 0:
                return rng.choice(["callable"] * 5 + ["noncallable"])
            if slot == 1:
                return rng.choice([None, None, "float", "str", "idxraise", "idxbig", True, False]
                                  + functools_EDGE)
            if slot == 2:
                return rng.choice([0, 1, "raise", "empty", "full"])
            return rng.choice(["ci"] * 6 + ["ciraise"])
        names = ["user_function", "maxsize", "typed", "cache_info_type"]
        if rng.random() < .25:
            # Conversion order against a later missing argument (getargs.c:1846-1875): typed converted at position 3
            # before cache_info_type is found missing, and typed by keyword never reached when maxsize is missing.
            if rng.random() < .6:
                pos = [tok(0), tok(1), rng.choice(["raise", "raise", 0, 1, "empty"])]
                kw = [] if rng.random() < .6 else [[rng.choice(["bogus", "cache_info", "typed"]), rng.choice([0, 1]), 1]]
            else:
                pos = [tok(0)]
                kw = [["typed", rng.choice([0, 0, 1, 2]), rng.choice(["raise", "raise", 0, 1])]]
            return {"fn": "functools.crow_lru_new", "pos": pos, "kw": kw, "calls": []}
        npos = rng.choice([0, 1, 2, 3, 4, 4, 4, 5])
        pos = [tok(i) if i < 4 else 7 for i in range(npos)]
        kwn = [n for n in names[npos:] if rng.random() < .85]
        if rng.random() < .15:
            kwn.append("bogus")
        rng.shuffle(kwn)
        kw = [[n, rng.choice([0, 0, 0, 1, 2]), tok(names.index(n)) if n in names else 1] for n in kwn]
        return {"fn": "functools.crow_lru_new", "pos": pos, "kw": kw,
                "calls": [rng.randrange(0, 3) for _ in range(rng.randrange(0, 5))]}
    npos = rng.choice([0, 1, 1, 1, 2, 3])
    kw = [[n, rng.choice([0, 0, 1, 2])] for n in rng.sample(["obj", "x", "o"], rng.choice([0, 0, 1, 1, 2]))]
    return {"fn": "functools.crow_key", "pos": [rng.randrange(-4, 5) for _ in range(npos)],
            "kw": [[n, s, rng.randrange(-4, 5)] for n, s in kw], "chain": rng.random() < .4,
            "other": rng.randrange(-4, 5), "factory": rng.random() < .3}


def functools_crow_ph(m, v):
    return m.Placeholder if v == "PH" else v


def functools_crow_unph(m, v):
    return "PH" if v is m.Placeholder else v


class functools_CrowRec:
    """A callable without vectorcall, so that a C partial over it goes through partial_call."""
    def __init__(self, i):
        self.i = i

    # No named parameter: binding a keyword to one would compare its name with ==, running a key's __eq__.
    def __call__(*a, **k):
        return ["call", a[0].i, list(a[1:]), [[str(x), type(x) is not str, v] for x, v in k.items()]]


def functools_crow_build(m, spec):
    if spec["kind"] == "base":
        return functools_CrowRec(spec["id"]) if spec["callable"] else 0
    f = functools_crow_build(m, spec["fn"])
    kw = {functools_crow_key((k, s)): functools_crow_ph(m, v) for k, s, v in spec["kw"]}
    p = m.partial(f, *[functools_crow_ph(m, a) for a in spec["args"]], **kw)
    if "stale" in spec:
        raw, it = ([functools_crow_ph(m, a) for a in l] for l in spec["stale"])

        class T(tuple):
            def __iter__(self):
                return iter(it)
        p.__setstate__((p.func, T(raw), p.keywords, None))
    if spec["dict"]:
        p.attr = 1
    return p


def functools_crow_partial(case):
    m = functools_mod(case)

    def go():
        p = functools_crow_build(m, case["spec"])
        ckw = {functools_crow_key((k, s)): v for k, s, v in case["ckw"]}
        out = p(*[functools_crow_ph(m, a) for a in case["cargs"]], **ckw)
        out[2] = [functools_crow_unph(m, a) for a in out[2]]
        out[3] = [[k, s, functools_crow_unph(m, v)] for k, s, v in out[3]]
        return out
    return py_result(go)


def functools_crow_reduce(case):
    m = functools_mod(case)
    nexts = [0]
    kept = []
    xs, its = case["xs"], case["its"]

    class It:
        def __iter__(self):
            if case["selfiter"]:
                raise ValueError("selfiter")
            return self

        def __next__(self):
            i = nexts[0]
            nexts[0] += 1
            if i >= len(xs):
                raise StopIteration
            if its[i] == "raise":
                raise ValueError("it")
            return xs[i]

    class Seq:
        def __iter__(self):
            if case["getiter"]:
                raise {"TypeError": TypeError, "ValueError": ValueError}[case["getiter"]]("mine")
            return it
    it = It()
    sent = 1000003

    def f(*a):
        raises, advance, keep = case["calls"][min(nexts[0], len(case["calls"]) - 1)]
        a = [sent if x is m._initial_missing else x for x in a]
        if keep:
            kept.append(list(a))
        if advance:
            try:
                next(it)
            except StopIteration:
                pass
        if raises:
            raise ValueError("f")
        return a[0] * 2 + a[1]
    args = [f, Seq()]
    if case["init"] == "given":
        args.append(case["initv"])
    elif case["init"] == "sentinel":
        args.append(m._initial_missing)
    r = py_result(lambda: m.reduce(*args))
    if "ok" in r and r["ok"] is m._initial_missing:
        r["ok"] = "SENTINEL"
    return {"ok": [r, nexts[0], kept]}


def functools_crow_lru_obj(tok):
    if tok == "callable":
        return lambda x: x * 10
    if tok == "noncallable":
        return 0
    if tok == "float":
        return 1.5
    if tok == "str":
        return "3"
    if tok == "idxraise":
        class IdxR:
            def __index__(self):
                raise ValueError("idx")
        return IdxR()
    if tok == "idxbig":
        class IdxB:
            def __index__(self):
                return 2**70
        return IdxB()
    if tok == "raise":
        class BoolR:
            def __bool__(self):
                raise ValueError("bool")
        return BoolR()
    if tok == "empty":
        return []
    if tok == "full":
        return [0]
    if tok == "ci":
        return lambda *a: list(a)
    if tok == "ciraise":
        def cir(*a):
            raise ValueError("ci")
        return cir
    return tok


def functools_crow_lru_new(case):
    W = functools_C._lru_cache_wrapper
    pos = [functools_crow_lru_obj(t) for t in case["pos"]]
    kw = {functools_crow_key((k, s)): functools_crow_lru_obj(t) for k, s, t in case["kw"]}
    r = py_result(lambda: W(*pos, **kw))
    if "exc" in r:
        return r
    w = r["ok"]
    outs = [py_result(lambda a=a: w(a)) for a in case["calls"]]
    return {"ok": [outs, py_result(lambda: w.cache_info())]}


def functools_crow_keycall(case):
    K = functools_C.cmp_to_key(lambda a, b: a - b)
    kw = {functools_crow_key((k, s)): v for k, s, v in case["kw"]}

    def go():
        k = K(*case["pos"], **kw)
        if case["chain"]:
            k = k(case["other"])
        cmpto = K if case["factory"] else K(case["other"])
        return [k.obj, py_result(lambda: k < cmpto), py_result(lambda: cmpto <= k)]
    return py_result(go)


def functools_crow_run(case):
    fn = case["fn"].split(".")[1]
    if fn == "crow_partial":
        return functools_crow_partial(case)
    if fn == "crow_reduce":
        return functools_crow_reduce(case)
    if fn == "crow_lru_new":
        return functools_crow_lru_new(case)
    return functools_crow_keycall(case)
# ====== END AREA functools ======

# ====== BEGIN AREA operator (Lib/operator.py, Modules/_operator.c, Lib/copy.py, Lib/abc.py) ======
# Everything for this area stays between these two markers; prefix top-level names with operator_.
import abc as operator_abc  # noqa: E402
import collections as operator_collections  # noqa: E402
import copy as operator_copy  # noqa: E402
import copyreg as operator_copyreg  # noqa: E402

class operator_FalsyReductor:
    """A dispatch_table entry that is callable but false; it reduces to a string, so `copy` returns `x`."""

    def __bool__(self):
        return False

    def __call__(self, o):
        return "name"


operator_registered = []        # classes put in copyreg.dispatch_table by one case, taken out after it
import types as operator_types  # noqa: E402
import _operator as operator_C  # noqa: E402
from test.support import import_helper as operator_ih  # noqa: E402

operator_P = operator_ih.import_fresh_module("operator", blocked=["_operator"])
operator_BIN = {"add": "+", "sub": "-", "mul": "*", "matmul": "@", "floordiv": "//",
                "truediv": "/", "mod": "%", "lshift": "<<", "rshift": ">>", "and_": "&",
                "xor": "^", "or_": "|", "pow": "**"}
operator_DUNDER = {k: k.rstrip("_") for k in operator_BIN}
operator_INAME = {"and_": "iand", "or_": "ior"}


def operator_mod(case):
    return operator_C if case.get("twin") == "c" else operator_P


def operator_slot(kind, tag):
    if kind == "val":
        return lambda *a: tag
    if kind == "ni":
        return lambda *a: NotImplemented
    if kind == "raise":
        def f(*a):
            raise ValueError("slot")
        return f
    return None


def operator_pair(case, name):
    d = operator_DUNDER[name]
    A = type("A", (), {k: v for k, v in [(f"__{d}__", operator_slot(case["l"], 1))] if v})
    r = {k: v for k, v in [(f"__r{d}__", operator_slot(case["r"], 2))] if v}
    B = type("B", (A,) if case["sub"] else (), r)
    return A, B


def operator_gen(rng):
    r = rng.randrange(0, 24)
    twin = rng.choice(["c", "py"])
    if r in (0, 1):
        name = rng.choice(list(operator_BIN))
        kinds = ["none", "val", "ni", "raise"]
        l, rr = rng.choice(kinds), rng.choice(kinds)
        sub = rng.random() < .3
        case = {"twin": twin, "name": name, "sym": operator_BIN[name], "l": l, "r": rr, "sub": sub}
        if r == 0:
            return {"fn": "operator.binop", **case}
        return {"fn": "operator.iop", **case, "i": rng.choice(kinds)}
    if r in (2, 3):
        kinds = ["list", "tuple", "int", "i", "idx", "plain"]
        return {"fn": "operator.seqop", "twin": twin, "name": rng.choice(["add", "mul", "iadd", "imul"]),
                "kv": rng.choice(kinds), "kw": rng.choice(kinds),
                "a": rng.randrange(0, 3), "b": rng.choice([0, 1, 2, -1])}
    if r == 4:
        same = rng.random() < .2
        kinds = ["val", "ni", "raise", "none"]
        return {"fn": "operator.cmp", "twin": twin, "op": rng.choice(["lt", "le", "eq", "ne", "gt", "ge"]),
                "l": rng.choice(kinds), "r": rng.choice(kinds), "sub": not same and rng.random() < .3,
                "same": same}
    if r == 5:
        return {"fn": "operator.truth", "twin": twin, "name": rng.choice(["truth", "not_"]),
                "k": rng.choice(["true", "false", "none", "booltrue", "boolfalse", "boolraise", "badbool",
                                 "nonebool", "len", "lenraise", "plain"]),
                "n": rng.choice([0, 1, 5, -1, 2**63, -2**63 - 1])}
    if r == 6:
        return {"fn": "operator.unary", "twin": twin, "name": rng.choice(["neg", "pos", "inv", "abs"]),
                "has": rng.choice(["val", "raise", "none"])}
    if r == 7:
        return {"fn": "operator.index", "twin": twin, "isint": rng.random() < .15,
                "slot": rng.choice(["none", "exact", "exact", "other", "raise"]),
                "inst": rng.choice(["none", "none", "none", "exact"]), "n": rng.choice([0, 1, -1, 2**70])}
    if r == 8:
        name = rng.choice(["getitem", "setitem", "delitem"])
        objs = ["deque", "user", "userraise", "int"]
        objs += ["cls", "cg", "cgraise"] if name == "getitem" else ["tuple"]
        return {"fn": "operator." + name, "twin": twin, "o": rng.choice(objs),
                "k": rng.choice(["int", "int", "idx", "bad", "str"]),
                "n": rng.choice([0, 1, 2, 3, -1, -3, -4, 2**63, -2**63 - 1])}
    if r == 9:
        kinds = ["list", "tuple", "dict", "seqadd", "radd", "plain", "int", "gar"]
        return {"fn": "operator.concat", "twin": twin, "a": rng.choice(kinds), "b": rng.choice(kinds),
                "inplace": rng.random() < .4}
    if r in (10, 11):
        xs = [rng.randrange(0, 4) for _ in range(rng.randrange(0, 6))]
        return {"fn": "operator.search", "name": rng.choice(["countOf", "indexOf", "contains"]), "twin": twin,
                "xs": xs, "b": rng.randrange(0, 4), "bad": rng.choice([None, None, None, 1]),
                "itfail": rng.random() < .2, "notiter": rng.choice(["no", "no", "no", "no", "type", "value"]),
                "slot": rng.choice(["none", "none", "true", "raise"])}
    if r == 12:
        return {"fn": "operator.length_hint", "twin": twin,
                "len": rng.choice([None, None, 3, 0, "raise"]),
                "hint": rng.choice([None, 0, 2, -1, "ni", "typeerror", "raise", "str", "true"]),
                "desc": rng.choice(["func", "func", "func", "static", "prop", "propraise", "descraise", "descattr", "meta"]),
                "dkind": rng.choice(["int", "int", "int", "bool", "other"]), "d": rng.choice([0, 7, -1])}
    if r == 13:
        xs = [rng.randrange(0, 9) for _ in range(rng.randrange(0, 5))]
        return {"fn": "operator.itemgetter", "twin": twin, "xs": xs, "obj": rng.choice(["tuple", "sub", "list"]),
                "items": [rng.choice([0, 1, 2, -1, -6, 5, 2**63, -2**63 - 1])
                          for _ in range(rng.randrange(1, 4))]}
    if r == 14:
        k = rng.randrange(0, 2)
        if k == 0:
            return {"fn": "operator.getter_repr", "twin": twin,
                    "items": [rng.choice([1, 2, -9]) for _ in range(rng.randrange(1, 4))]}
        return {"fn": "operator.arity", "twin": twin, "cls": rng.choice(["itemgetter", "attrgetter", "methodcaller"]),
                "call": rng.random() < .6, "nargs": rng.choice([0, 1, 1, 2]), "nkw": rng.choice([0, 0, 1])}
    if r == 15:
        names = ["a", "b.c", "x", "a.x", "", "a.", ".b", "a..b", 5, ["x", "real"]]
        return {"fn": "operator.attrgetter" if rng.random() < .3 else "operator.attr_call", "twin": twin,
                "attrs": [rng.choice(names[:-1]) for _ in range(rng.randrange(1, 3))]}
    if r == 16:
        k = rng.randrange(0, 5)
        if k == 0:
            return {"fn": "operator.mc_new", "twin": twin, "name": rng.choice([None, "BAD", "m"])}
        args = [rng.randrange(0, 5) for _ in range(rng.randrange(0, 9))]
        kw = [[n, rng.randrange(0, 5)] for n in rng.sample(["p", "q", "r"], rng.randrange(0, 3))]
        if k in (1, 2):
            return {"fn": "operator.mc_call", "twin": twin, "args": args, "kw": kw,
                    "bad": rng.choice(["no", "no", "getattr", "call"])}
        if k == 3:
            if rng.random() < .3 and args:
                args[0] = -9
            return {"fn": "operator.mc_repr", "twin": twin, "args": args, "kw": kw}
        return {"fn": "operator.mc_reduce", "twin": twin, "args": args, "kw": kw}
    if r == 17:
        def arg():
            k = rng.choice(["str", "str", "strsub", "bytes", "bytes", "int", "noncontig"])
            return {"k": k, "ascii": rng.random() < .8,
                    "data": [rng.randrange(97, 100) for _ in range(rng.randrange(0, 4))]}
        a = arg()
        return {"fn": "operator.digest", "a": a, "b": dict(a) if rng.random() < .3 else arg()}
    if r in (18, 19):
        return operator_graph(rng)
    if r == 20:
        return rng.choice([
            {"fn": "operator.call_op", "twin": twin, "args": [0] * rng.randrange(0, 3), "bad": rng.random() < .3,
             "kw": rng.random() < .3},
            {"fn": "operator.replace", "has": rng.choice(["ok", "raise", "none", "null"]),
             "obj": rng.randrange(-3, 4),
             "changes": [[k, rng.randrange(-5, 6)] for k in rng.sample(["a", "b", "c"], rng.randrange(0, 4))]}])
    if r == 21:
        names = ["f", "g", "h"]
        table = [[n, rng.choice(["abs", "no"])] for n in names]
        return {"fn": "operator.abstract", "update": rng.random() < .5,
                "parents": [rng.sample(names, rng.randrange(0, 3)) for _ in range(rng.randrange(1, 3))],
                "table": table, "own": [[n, rng.choice(["abs", "no", "no"])]
                                        for n in rng.sample(["u", "v"], rng.randrange(0, 2))]}
    if r == 22:
        return operator_abcmark_case(rng)
    return operator_abc_case(rng)


# ---- abc.abstractmethod, abstractclassmethod.__init__, abstractstaticmethod.__init__ (Lib/abc.py:7-25, :43-45,
# :63-65): the object decorated is a function, a builtin, a __slots__ instance, a plain object(), an object whose
# __setattr__ raises or does nothing, one with a read-only property or a not-writable getset for the name, or one
# whose __name__ raises (which classmethod's functools_wraps reads). ----
operator_MARK_KINDS = ["func", "builtin", "slots", "object", "raise", "ignore", "readonly", "smobj", "nameerr"]


def operator_abcmark_case(rng):
    form = rng.choice(["am", "am", "cminit", "sminit", "cmnew", "smnew"])
    kinds = [k for k in operator_MARK_KINDS if not (form.endswith("new") and k == "nameerr")]
    return {"fn": "operator.abcmark", "form": form, "obj": rng.choice(kinds)}


def operator_mark_obj(kind):
    def func():
        pass
    if kind == "func":
        return func
    if kind == "builtin":
        return len
    if kind == "slots":
        return type("S", (), {"__slots__": ()})()
    if kind == "object":
        return object()
    if kind == "raise":
        def sa(self, n, v):
            raise ValueError("set")
        return type("Q", (), {"__setattr__": sa})()
    if kind == "ignore":
        return type("I", (), {"__setattr__": lambda self, n, v: None})()
    if kind == "readonly":
        return type("R", (), {"__isabstractmethod__": property(lambda self: False)})()
    if kind == "smobj":
        return staticmethod(len)
    def name(self):
        raise ValueError("name")
    return type("N", (), {"__name__": property(name)})()


def operator_mark_flag(o):
    try:
        d = vars(o)
    except TypeError:
        return "nodict"
    return d.get("__isabstractmethod__", "missing")


def operator_abcmark_run(case):
    o = operator_mark_obj(case["obj"])
    form = case["form"]
    out = []
    try:
        if form == "am":
            r = operator_abc.abstractmethod(o)
            out = ["ok", r is o]
        elif form.endswith("new"):
            cls = operator_abc.abstractclassmethod if form == "cmnew" else operator_abc.abstractstaticmethod
            r = cls(o)
            out = ["ok", r.__func__ is o]
        else:
            def f0():
                pass
            cls = operator_abc.abstractclassmethod if form == "cminit" else operator_abc.abstractstaticmethod
            base = cls(f0)
            try:
                r = base.__init__(o)
                out = ["ok", r is None]
            except Exception as e:
                out = ["exc", type(e).__name__, str(e)]
            which = "o" if base.__func__ is o else "f0" if base.__func__ is f0 else "?"
            return {"ok": out + [operator_mark_flag(o), which]}
    except Exception as e:
        out = ["exc", type(e).__name__, str(e)]
    return {"ok": out + [operator_mark_flag(o)]}


def operator_spec(rng, n):
    size = rng.choice([2, 3, 3, 4, 5, 5, 1, 6])
    kind = rng.choice(["inst", "inst", "list", "dict"])
    # a state for a list or a dict `y` meets `y.__dict__`, which neither has
    return {"rv": "tuple", "size": size, "ctorfail": rng.random() < .1, "kind": kind,
            "args": [rng.randrange(0, n) for _ in range(rng.randrange(0, 3))] if kind == "inst" else [],
            "state": rng.randrange(0, n) if (kind == "inst" or rng.random() < .3) and size >= 3 and rng.random() < .5
            else None,
            "listiter": [rng.randrange(0, n)] if size >= 4 and rng.random() < .4 else None,
            "listfail": rng.random() < .2, "dictfail": rng.random() < .2,
            "dictiter": None, "setstate": rng.choice(["no", "no", "ok", "raise"]) if kind == "inst" else "no"}


def operator_state(rng, cells, ok):
    """A state for the default step of `_reconstruct` (no `__setstate__`), Lib/copy.py:258-266, built from new cells
    after the graph: a mapping or a sequence of pairs for `__dict__.update`, good or bad elements, a `(state,
    slotstate)` tuple whose slot keys are `str` or not, or something `update` cannot take. Returns its cell."""
    def add(c):
        cells.append(c)
        return len(cells) - 1

    def key():
        return add({"k": "str", "s": rng.choice(["a", "b", "f0"])}) if rng.random() < .85 else rng.choice(ok)

    def mapping(kind):
        # distinct keys, as a real dict has: `str` names, and at most one atom
        items = []
        for name in rng.sample(["a", "b", "f0"], rng.randrange(0, 3)):
            items += [add({"k": "str", "s": name}), rng.choice(ok)]
        if rng.random() < .2:
            items += [rng.choice(ok), rng.choice(ok)]
        return add({"k": kind, "items": items})

    def element():
        r = rng.random()
        if r < .55:
            return add({"k": rng.choice(["tuple", "list"]), "items": [key(), rng.choice(ok)]})
        if r < .7:
            return add({"k": "tuple", "items": [rng.choice(ok) for _ in range(rng.choice([1, 3]))]})
        if r < .8:
            return add({"k": "str", "s": rng.choice(["xy", "z", ""])})
        if r < .9:
            return mapping("dict")
        return rng.choice(ok)

    nones = [j for j in ok if cells[j]["n"] == 0]
    r = rng.random()
    if r < .3:
        return mapping(rng.choice(["dict", "dict", "fdict"]))
    if r < .55:
        return add({"k": rng.choice(["list", "tuple"]), "items": [element() for _ in range(rng.randrange(0, 3))]})
    if r < .85:
        first = mapping("dict") if rng.random() < .6 or not nones else rng.choice(nones)
        if rng.random() < .8:
            slot = mapping("dict")          # a frozendict is built after the tuples
        else:
            slot = rng.choice([mapping("dict"), add({"k": "list", "items": []}), rng.choice(nones or ok)])
        return add({"k": "tuple", "items": [first, slot]})
    if r < .95:
        return add({"k": "str", "s": rng.choice(["", "ab"])})
    return rng.choice(ok)


def operator_merge_graph(rng):
    """Dict stores that meet an equal key, which the general graphs reach only rarely: `memo` sends a dict key to an
    atom that may equal the other key (Lib/copy.py:201), or a reduce value's `dictiter` repeats a key's value
    (:279-281 and :283-284). `y[k] = v` then keeps one item, in the first key's place, with the last value."""
    cells = [{"k": "atom", "n": rng.randrange(0, 3)} for _ in range(3)]            # 0, 1, 2
    cells.append({"k": "hooked", "copier": "no", "tag": "3", "rv": "absent",       # 3: the key `memo` answers for
                  "deepcopier": rng.choice(["raise", "no"])})
    cells.append({"k": "hooked", "copier": "no", "tag": "4", "deepcopier": "no", "rv": "tuple", "size": 5,
                  "ctorfail": False, "kind": "dict", "args": [], "state": None, "listiter": None, "setstate": "no",
                  "dictiter": [[rng.randrange(0, 3), rng.randrange(0, 6)] for _ in range(rng.randrange(1, 4))]})
    items = [3, rng.randrange(0, 6), rng.randrange(0, 3), rng.randrange(0, 6)]
    if rng.random() < .5:
        items = items[2:] + items[:2]
    cells.append({"k": "dict", "items": items})                                     # 5
    root = rng.choice([4, 5, 5])
    return {"fn": "operator.deepcopy", "cells": cells, "root": root, "shallow": root == 4 and rng.random() < .3,
            "memo": [[3, rng.randrange(0, 3)]] if rng.random() < .8 else []}


def operator_state_graph(rng):
    """`_reconstruct`'s state step, `__setstate__`, `listiter` and `dictiter` (Lib/copy.py:252-284), which the general
    graphs reach rarely: one hooked object whose reduce value has the items, with a state that is `None`, an atom, or
    one built by `operator_state`, and iterators that may raise after their items."""
    cells = [{"k": "atom", "n": v} for v in (0, rng.randrange(1, 4), rng.randrange(0, 4))]     # cell 0 is `None`
    ok = [0, 1, 2]
    kind = rng.choice(["inst", "inst", "list", "dict"])
    size = rng.choice([3, 4, 5, 5])
    hooked = {"k": "hooked", "copier": "no", "tag": "3", "deepcopier": "no", "rv": "tuple", "size": size,
              "ctorfail": False, "kind": kind,
              "args": [rng.choice(ok) for _ in range(rng.randrange(0, 2))] if kind == "inst" else [],
              "state": None, "listiter": None, "dictiter": None,
              "setstate": rng.choice(["no", "no", "ok", "raise"]) if kind == "inst" else "no",
              "listfail": rng.random() < .3, "dictfail": rng.random() < .3,
              "via": rng.choice(["ex", "ex", "plain"]),
              "table": rng.choice([True, "falsy"]) if rng.random() < .3 else False}
    if rng.random() < .15:                     # no reduce value at all, or a false reductor
        hooked.update({"rv": "absent", "via": rng.choice(["ex", "falsy", "falsyex"]), "table": False})
    cells.append(hooked)                                                                       # cell 3
    r = rng.random()
    hooked["state"] = 0 if r < .2 else rng.choice(ok) if r < .3 else operator_state(rng, cells, ok)
    if size >= 4 and rng.random() < .6:
        hooked["listiter"] = [rng.choice(ok) for _ in range(rng.randrange(0, 3))]
    if size >= 5 and rng.random() < .6:
        hooked["dictiter"] = [[rng.choice(ok), rng.choice(ok)] for _ in range(rng.randrange(0, 3))]
    return {"fn": "operator.deepcopy", "cells": cells, "root": 3, "shallow": rng.random() < .4, "memo": []}


def operator_graph(rng):
    if rng.random() < .15:
        return operator_merge_graph(rng)
    if rng.random() < .2:
        return operator_state_graph(rng)
    n = rng.randrange(1, 7)
    cells = []
    for i in range(n):
        k = rng.choice(["atom", "atom", "list", "tuple", "dict", "fdict", "inst", "method", "cls", "meta", "hooked"])
        if k == "atom":
            cells.append({"k": k, "n": rng.randrange(0, 4)})
        elif k == "list":
            cells.append({"k": k, "items": [rng.randrange(0, n) for _ in range(rng.randrange(0, 3))]})
        elif k == "tuple":
            low = [j for j in range(i) if cells[j]["k"] != "tuple"] + list(range(i + 1, n))
            cells.append({"k": k, "items": rng.sample(low, min(len(low), rng.randrange(0, 3)))})
        elif k in ("dict", "fdict"):
            atoms = list({cells[j]["n"]: j for j in range(i) if cells[j]["k"] == "atom"}.values())
            items = []
            for key in rng.sample(atoms, min(len(atoms), 2)):
                items += [key, rng.randrange(0, n)]
            cells.append({"k": k, "items": items})
        elif k == "inst":
            # an attribute `f0` hides the class's method of that name from `getattr`, so from `copy` of a method
            cells.append({"k": k, "attrs": [[a, rng.randrange(0, n)]
                                            for a in rng.sample(["a", "b", "f0", "f1"], rng.randrange(0, 3))]})
        elif k == "method":
            # `f1` is no class's attribute, and its `__self__` may be anything but `None`
            cells.append({"k": k, "self": rng.randrange(0, n), "fn": rng.choice([0, 0, 1])})
        elif k in ("cls", "meta"):
            cells.append({"k": k})
        else:
            c = {"k": k, "copier": rng.choice(["no", "no", "ok", "raise"]), "tag": str(i),
                 "deepcopier": rng.choice(["no", "no", "ok", "raise"])}
            rv = rng.choice(["absent", "str", "raise", "tuple", "tuple", "tuple"])
            if rv == "tuple":
                c.update(operator_spec(rng, n))
            else:
                c.update({"rv": rv})
            # where the reduce value comes from: __reduce_ex__, __reduce__ behind __reduce_ex__ = None, a
            # copyreg.dispatch_table entry, or (with none) a false reductor
            c["via"] = rng.choice(["ex", "ex", "plain"] if rv != "absent" else ["ex", "falsy", "falsyex"])
            c["table"] = rng.choice([True, "falsy"]) if rv != "absent" and rng.random() < .25 else False
            cells.append(c)
    for i, c in enumerate(cells):
        if c["k"] == "method":
            ok = [j for j in range(n) if cells[j]["k"] == "inst" or c["fn"] == 1 and (
                cells[j]["k"] == "list" or cells[j]["k"] == "atom" and cells[j]["n"] != 0)]
            if ok:
                c["self"] = rng.choice(ok)
            else:
                cells[i] = {"k": "atom", "n": 0}
    for i, c in enumerate(cells):
        if c["k"] == "tuple":
            c["items"] = [j for j in c["items"] if cells[j]["k"] not in ("tuple", "method", "fdict")]
            # `()` is a singleton in CPython; the model's cells are distinct objects
            if not c["items"]:
                cells[i] = {"k": "atom", "n": 0}
    # a `frozendict` is built after the tuples, so its values are anything but another `frozendict` or a method
    for c in cells:
        if c["k"] == "fdict":
            it = c["items"]
            for v in range(1, len(it), 2):
                if cells[it[v]]["k"] in ("fdict", "method"):
                    it[v] = it[v - 1]
    # a method's self or a tuple item that loops through a hook has no answer to copy, so a hook's own
    # references go only to plain data
    for c in cells:
        if c["k"] == "hooked" and c["rv"] == "tuple":
            plain = [j for j in range(n) if cells[j]["k"] == "atom"] or [None]
            ok = [j for j in plain if j is not None]
            if not ok:
                c.update({"args": [], "state": None, "listiter": None})
                continue
            c["args"] = [rng.choice(ok) for _ in c["args"]]
            if c["state"] is not None:
                if c["setstate"] in ("ok", "raise"):
                    # `__setstate__` stores what it gets, so the state may lead back to the object itself
                    # through a list, which is the reason `memo[id(x)] = y` comes first in `_reconstruct`; the
                    # state may be `None` (the atom 0), and then `__setstate__` is not called, :252
                    c["state"] = rng.randrange(0, n)
                else:
                    c["state"] = operator_state(rng, cells, ok) if rng.random() < .8 else rng.choice(ok)
            if c["listiter"] is not None:
                c["listiter"] = [rng.randrange(0, n) if c["kind"] == "list" else rng.choice(ok)]
            distinct = list({cells[j]["n"]: j for j in ok}.values())
            if c["kind"] == "dict" and c["size"] >= 5 and rng.random() < .6:
                # sometimes keys of one value (two equal atoms, or one atom twice): `y[key] = value` makes one item
                keys = ([rng.choice(ok) for _ in range(2)] if rng.random() < .3
                        else rng.sample(distinct, min(len(distinct), 2)))
                c["dictiter"] = [[key, rng.randrange(0, n)] for key in keys]
    # a key whose `__deepcopy__` raises: which exception comes out says which of the key and the value was copied
    # first; when `memo` answers for the key instead, its copy can equal another key, and the two items merge
    raising = [j for j in range(n) if cells[j]["k"] == "hooked" and cells[j]["deepcopier"] == "raise"]
    for c in cells:
        if c["k"] == "dict" and raising and rng.random() < .5:
            c["items"] = [rng.choice(raising), rng.randrange(0, n)] + c["items"]
    memo = []
    if rng.random() < .3:
        for _ in range(2):
            a = rng.randrange(0, n)
            if cells[a]["k"] != "atom":
                memo.append([a, rng.randrange(0, n)])
    return {"fn": "operator.deepcopy", "cells": cells, "root": rng.randrange(0, n),
            "shallow": rng.random() < .3, "memo": memo}


def operator_f1(self):
    """A function no class here defines: `getattr(self, "f1")`, which `copy` of its method runs, fails."""
    return 1


operator_f1.__name__ = "f1"      # the model's `methName 1`


class operator_Atom(int):
    """An atom keeps its identity through both copies, like the model's atoms."""

    def __deepcopy__(self, memo):
        return self

    def __copy__(self):
        return self


class operator_Inst:
    def __init__(self, *args):
        for i, a in enumerate(args):
            setattr(self, f"k{i}", a)

    def f0(self):
        return 0


class operator_InstS(operator_Inst):
    def __setstate__(self, st):
        if type(self).fail:
            raise ValueError("setstate")
        self.__dict__["__state__"] = st


class operator_InstOk(operator_InstS):
    fail = False


class operator_InstBad(operator_InstS):
    fail = True


def operator_ctor(spec):
    def f(*args):
        if spec["ctorfail"]:
            raise ValueError("ctor")
        if spec["kind"] == "list":
            return []
        if spec["kind"] == "dict":
            return {}
        c = {"ok": operator_InstOk, "raise": operator_InstBad}.get(spec["setstate"], operator_Inst)
        return c(*args)
    return f


def operator_hooked(spec, objs):
    body = {}
    if spec["copier"] == "ok":
        body["__copy__"] = lambda s: operator_Atom(1)
    elif spec["copier"] == "raise":
        def cf(s):
            raise ValueError("copier" + spec["tag"])
        body["__copy__"] = cf
    if spec["deepcopier"] == "ok":
        body["__deepcopy__"] = lambda s, memo: operator_Atom(1)
    elif spec["deepcopier"] == "raise":
        def df(s, memo):
            raise ValueError("deepcopier" + spec["tag"])
        body["__deepcopy__"] = df
    rv = spec["rv"]

    def reduce_ex(s, proto):
        if rv == "str":
            return "name"
        if rv == "raise":
            raise ValueError("reduce")
        def it(xs, which):
            yield from xs
            if spec.get(which + "fail"):
                raise ValueError(which + "iter" + spec["tag"])
        t = [operator_ctor(spec), tuple(objs[j] for j in spec["args"]),
             objs[spec["state"]] if spec["state"] is not None else None,
             it([objs[j] for j in spec["listiter"]], "list") if spec["listiter"] is not None else None,
             it([(objs[a], objs[b]) for a, b in spec["dictiter"]], "dict") if spec["dictiter"] is not None else None,
             None]
        return tuple(t[:spec["size"]])
    # how it reduces, Lib/copy.py:84-96 and :139-152: a copyreg.dispatch_table entry, which must win over the
    # `__reduce_ex__` that then raises; `__reduce_ex__ = None` and the value from `__reduce__`; or a false reductor
    via = spec.get("via", "ex")
    falsy_table = spec.get("table") == "falsy" and rv != "absent"
    table = spec.get("table") is True and rv != "absent"
    if rv == "absent":
        body["__reduce_ex__"] = 0 if via == "falsyex" else None
        body["__reduce__"] = 0 if via == "falsy" else None
    elif table:
        def shadowed(s, proto):
            raise ValueError("shadowed")
        body["__reduce_ex__"] = shadowed
        body["__reduce__"] = None
    elif falsy_table:
        body["__reduce_ex__"] = reduce_ex
        body["__reduce__"] = None
    elif via == "plain":
        body["__reduce_ex__"] = None
        body["__reduce__"] = lambda s: reduce_ex(s, None)
    else:
        body["__reduce_ex__"] = reduce_ex
        body["__reduce__"] = None
    cls = type("Hooked", (), body)
    if table:
        operator_copyreg.dispatch_table[cls] = lambda o: reduce_ex(o, None)
        operator_registered.append(cls)
    elif falsy_table:
        # copy calls a false entry (`is not None`, Lib/copy.py:85), deepcopy skips it (`if reductor:`, :140)
        operator_copyreg.dispatch_table[cls] = operator_FalsyReductor()
        operator_registered.append(cls)
    return cls()


def operator_build_graph(cells):
    objs = {}
    for i, c in enumerate(cells):
        k = c["k"]
        if k == "atom":
            objs[i] = None if c["n"] == 0 else operator_Atom(c["n"])      # the atom 0 is `None`
        elif k == "str":
            objs[i] = c["s"]
        elif k == "list":
            objs[i] = []
        elif k == "dict":
            objs[i] = {}
        elif k == "inst":
            objs[i] = operator_Inst()
        elif k == "cls":
            objs[i] = operator_Empty
        elif k == "meta":
            objs[i] = operator_Meta("MetaCls", (), {})      # one object per cell, as `memo` keys on identity
        elif k == "hooked":
            objs[i] = operator_hooked(c, objs)
    for i, c in enumerate(cells):
        if c["k"] == "tuple":
            objs[i] = tuple(objs[j] for j in c["items"])
    for i, c in enumerate(cells):
        if c["k"] == "fdict":
            it = c["items"]
            objs[i] = frozendict({objs[a]: objs[b] for a, b in zip(it[::2], it[1::2])})
    for i, c in enumerate(cells):
        if c["k"] == "method":
            objs[i] = (objs[c["self"]].f0 if c.get("fn", 0) == 0
                       else operator_types.MethodType(operator_f1, objs[c["self"]]))
    for i, c in enumerate(cells):
        k = c["k"]
        if k == "list":
            objs[i].extend(objs[j] for j in c["items"])
        elif k == "dict":
            it = c["items"]
            for a, b in zip(it[::2], it[1::2]):
                objs[i][objs[a]] = objs[b]
        elif k == "inst":
            for a, j in c["attrs"]:
                setattr(objs[i], a, objs[j])
    return objs


def operator_render(o, seen):
    if o is None:
        return ["atom", 0]
    if isinstance(o, operator_Atom):
        return ["atom", int(o)]
    if isinstance(o, str):
        return ["str", o]
    if o is operator_Empty:
        return ["cls"]
    if isinstance(o, operator_Meta):
        return ["meta"]
    if type(o).__name__ == "Hooked":
        return ["hooked"]
    for i, s in enumerate(seen):
        if s is o:
            return ["ref", i]
    seen.append(o)
    if isinstance(o, list):
        return ["list", [operator_render(x, seen) for x in o]]
    if isinstance(o, tuple):
        return ["tuple", [operator_render(x, seen) for x in o]]
    if isinstance(o, operator_types.MethodType):
        return ["method", o.__func__.__name__, [operator_render(o.__self__, seen)]]
    if isinstance(o, operator_Inst):
        # the `__dict__` in insertion order, a key that is not a `str` rendered as an object, before its value
        out = []
        for k, v in o.__dict__.items():
            kj = k if isinstance(k, str) else operator_render(k, seen)
            out.append([kj, operator_render(v, seen)])
        return ["inst", out]
    out = []
    for k, v in o.items():
        out.append(operator_render(k, seen))
        out.append(operator_render(v, seen))
    return ["fdict" if isinstance(o, frozendict) else "dict", out]


class operator_hook_table:
    current = {}


def operator_abc_case(rng):
    n = rng.randrange(2, 5)
    table = {}

    def hook(cls, sub):
        v = table.get((cls._i, sub._i))
        if v == "raise":
            raise ValueError("hook")
        if v == "other":
            return 5
        return {"true": True, "false": False}.get(v, NotImplemented)
    classes = []
    for i in range(n + 2):
        bases = ()
        if i and i < n and rng.random() < .5:
            bases = (rng.choice(classes),)
        if i >= n:
            c = type(f"P{i}", (), {"_i": i})
        else:
            c = operator_abc.ABCMeta(f"C{i}", bases, {"_i": i, "__subclasshook__": classmethod(hook)})
        classes.append(c)
    for _ in range(rng.randrange(0, 3)):
        table[(rng.randrange(n), rng.randrange(n + 2))] = rng.choice(["true", "false", "other", "raise"])
    hooks = [[a, b, v] for (a, b), v in table.items()]
    idx = {c: i for i, c in enumerate(classes)}
    W = {"n": n, "mro": [[idx[m] for m in c.__mro__ if m in idx] for c in classes],
         "subs": [[idx[s] for s in c.__subclasses__() if s in idx] for c in classes]}
    ops = []
    for _ in range(rng.randrange(1, 7)):
        # a hook that lies can hide a cycle from `register`, and the check then recurses without end
        names = ["check", "check", "isinst", "isinst_noclass"] + ([] if hooks else ["reg"])
        ops.append({"op": rng.choice(names), "cls": rng.randrange(n), "sub": rng.randrange(n + 2),
                    "attr": rng.random() < .7})
    key = len(operator_HIER)
    operator_HIER[key] = classes
    return {"fn": "operator.abc", "key": key, "hooks": hooks, "ops": ops, **W}


operator_HIER = {}


def operator_run(case):
    fn = case["fn"].split(".")[1]
    m = operator_mod(case)
    if fn == "binop":
        A, B = operator_pair(case, case["name"])
        return py_result(lambda: getattr(m, case["name"])(A(), B()))
    if fn == "iop":
        A, B = operator_pair(case, case["name"])
        s = operator_slot(case["i"], 3)
        if s:
            setattr(A, f"__i{operator_DUNDER[case['name']]}__", s)
        name = operator_INAME.get(case["name"], "i" + case["name"])
        return operator_binmsg(py_result(lambda: getattr(m, name)(A(), B())))
    if fn == "seqop":
        return operator_seqop(case, m)
    if fn == "cmp":
        return operator_cmp(case, m)
    if fn == "truth":
        return operator_truth(case, m)
    if fn == "unary":
        name = case["name"]
        d = {"neg": "neg", "pos": "pos", "inv": "invert", "abs": "abs"}[name]
        s = {"val": lambda self: 4}.get(case["has"])
        if case["has"] == "raise":
            def s(self):
                raise ValueError("slot")
        cls = type("A", (), {f"__{d}__": s} if s else {})
        return py_result(lambda: getattr(m, name)(cls()))
    if fn == "index":
        return operator_index(case, m)
    if fn in ("getitem", "setitem", "delitem"):
        return operator_subscript(case, m, fn)
    if fn == "concat":
        return operator_concat(case, m)
    if fn == "search":
        return operator_search(case, m)
    if fn == "length_hint":
        return operator_hint(case, m)
    if fn == "itemgetter":
        items = case["items"]
        ob = {"tuple": tuple, "sub": type("T", (tuple,), {}), "list": list}[case["obj"]](case["xs"])

        def go():
            v = m.itemgetter(*items)(ob)
            return ["many", list(v)] if len(items) > 1 else ["one", v]
        return py_result(go)
    if fn == "getter_repr":
        class It:
            def __init__(self, v):
                self.v = v

            def __repr__(self):
                if self.v == -9:
                    raise ValueError("repr")
                return str(self.v)
        return py_result(lambda: repr(m.itemgetter(*[It(i) for i in case["items"]])))
    if fn == "arity":
        return operator_arity(case, m)
    if fn in ("attrgetter", "attr_call"):
        return operator_attr(case, m, fn)
    if fn == "mc_new":
        n = case["name"]

        def go():
            if n is None:
                m.methodcaller()
            return m.methodcaller(5 if n == "BAD" else n).__reduce__()[1][0]
        r = py_result(go)
        if "exc" in r and "missing 1 required" in r["msg"]:
            r["msg"] = "~" + r["msg"]
        return r
    if fn == "mc_call":
        bad = case["bad"]

        class O:
            def __getattr__(self, n):
                if bad == "getattr":
                    raise ValueError("getattr")

                def call(*a, **k):
                    if bad == "call":
                        raise ValueError("call")
                    return [list(a), [[x, y] for x, y in k.items()]]
                return call
        return py_result(lambda: m.methodcaller("m", *case["args"], **dict(case["kw"]))(O()))
    if fn == "mc_repr":
        class It:
            def __init__(self, v):
                self.v = v

            def __repr__(self):
                if self.v == -9:
                    raise ValueError("repr")
                return str(self.v)
        args = [It(a) for a in case["args"]]
        kw = {k: It(v) for k, v in case["kw"]}
        return py_result(lambda: repr(m.methodcaller("m", *args, **kw)))
    if fn == "mc_reduce":
        f = m.methodcaller("m", *case["args"], **dict(case["kw"]))
        r = f.__reduce__()
        if not case["kw"]:
            return {"ok": ["plain", list(r[1][1:])]}
        return {"ok": ["partial", [[k, v] for k, v in r[0].keywords.items()], list(r[1])]}
    if fn == "digest":
        def conv(a):
            if a["k"] in ("str", "strsub"):
                s = "".join(map(chr, a["data"])) + ("" if a["ascii"] else "é")
                return operator_DigestS(s) if a["k"] == "strsub" else s
            if a["k"] == "bytes":
                return bytes(a["data"])
            if a["k"] == "noncontig":
                # PyObject_GetBuffer(PyBUF_SIMPLE) refuses a strided view
                return memoryview(bytes(range(4)))[::2]
            return 5
        r = py_result(lambda: operator_C._compare_digest(conv(case["a"]), conv(case["b"])))
        if "exc" in r and "bytes-like" in r["msg"]:
            r["msg"] = "~" + r["msg"]
        return r
    if fn == "deepcopy":
        return operator_deep(case)
    if fn == "call_op":
        def target(*a, **k):
            if case["bad"]:
                raise ValueError("call")
            return len(a) + len(k)
        args = [target] + [0] * (len(case["args"]) - 1) if case["args"] else []
        kw = {"k": 1} if case["kw"] else {}
        return py_result(lambda: m.call(*args, **kw))
    if fn == "replace":
        h = case["has"]

        def rep(s, **k):
            if h == "raise":
                raise ValueError("replace")
            return s.v * 1000 + 10 * len(k) + sum(k.values())
        body = {"ok": {"__replace__": rep}, "raise": {"__replace__": rep}, "null": {"__replace__": None}}.get(h, {})
        cls = type("X", (), body)
        obj = cls()
        obj.v = case["obj"]
        return py_result(lambda: operator_copy.replace(obj, **dict(case["changes"])))
    if fn == "abstract":
        return operator_abstract(case)
    if fn == "abc":
        return operator_abc_run(case)
    if fn == "abcmark":
        return operator_abcmark_run(case)
    raise ValueError(fn)


class operator_Meta(type):
    pass


class operator_Empty:
    pass


def operator_binmsg(r):
    return r


def operator_seqop(case, m):
    class I(int):
        pass

    class Idx:
        def __index__(self):
            return 2

    class Plain:
        pass

    def mk(k, n):
        return {"list": lambda: [0] * n, "tuple": lambda: (0,) * n, "int": lambda: n, "i": lambda: I(n),
                "idx": Idx, "plain": Plain}[k]()
    a, b = mk(case["kv"], case["a"]), mk(case["kw"], case["b"]) if case["b"] >= 0 or case["kw"] in ("int", "i") \
        else mk(case["kw"], 0)

    def norm(x):
        if isinstance(x, list):
            return ["list", len(x)]
        if isinstance(x, tuple):
            return ["tuple", len(x)]
        if isinstance(x, int):
            return ["int", int(x)]
        return [{Idx: "idx", Plain: "plain"}[type(x)], 0]
    return py_result(lambda: norm(getattr(m, case["name"])(a, b)))


def operator_cmp(case, m):
    op = case["op"]
    refl = {"lt": "gt", "le": "ge", "gt": "lt", "ge": "le", "eq": "eq", "ne": "ne"}[op]

    def mk(kind, val):
        if kind == "val":
            return lambda s, o: val
        if kind == "raise":
            def f(s, o):
                raise ValueError("slot")
            return f
        return lambda s, o: NotImplemented
    ab = {"__hash__": None}
    if case["l"] != "none":
        ab[f"__{op}__"] = mk(case["l"], 1)
    br = {"__hash__": None}
    if case["r"] != "none":
        br[f"__{refl}__"] = mk(case["r"], 2)
    A = type("A", (), ab)
    B = type("B", (A,) if case["sub"] else (), br)

    def go():
        a = A()
        v = getattr(m, op)(a, a if case["same"] else B())
        return 101 if v is True else 100 if v is False else v
    return py_result(go)


def operator_truth(case, m):
    k, n = case["k"], case["n"]
    o = {"true": True, "false": False, "none": None}.get(k, 0)
    if k not in ("true", "false", "none"):
        body = {}
        if k == "booltrue":
            body["__bool__"] = lambda s: True
        elif k == "boolfalse":
            body["__bool__"] = lambda s: False
        elif k == "boolraise":
            def f(s):
                raise ValueError("bool")
            body["__bool__"] = f
        elif k == "badbool":
            body["__bool__"] = lambda s: 1
        elif k == "nonebool":
            body["__bool__"] = None
        elif k == "len":
            body["__len__"] = lambda s: n
        elif k == "lenraise":
            def g(s):
                raise ValueError("len")
            body["__len__"] = g
        o = type("T", (), body)()
    return py_result(lambda: getattr(m, case["name"])(o))


def operator_index(case, m):
    n = case["n"]

    def mk(k, v):
        def f(*a):
            if k == "exact":
                return v
            if k == "other":
                return "x"
            raise ValueError("index")
        return f
    if case["isint"]:
        if case["slot"] != "none":
            # an int subclass overriding __index__: Python's a.__index__() runs it, C answers PyLong_Check first
            o = type("I", (int,), {"__index__": mk(case["slot"], n + 2)})(n)
        else:
            o = operator_IntO(n)
    else:
        body = {"__slots__": ()} if False else {}
        if case["slot"] != "none":
            body["__index__"] = mk(case["slot"], n)
        o = type("O", (), body)()
    if case["inst"] != "none" and not case["isint"]:
        o.__index__ = mk(case["inst"], n + 1)
    elif case["inst"] != "none":
        return {"ok": ["int", n]} if case.get("twin") == "c" else {"ok": ["int", n + 1]}

    def go():
        v = m.index(o)
        return ["int", v] if isinstance(v, int) else ["other", type(v).__name__]
    return py_result(go)


class operator_IntO(int):
    pass


def operator_subscript(case, m, fn):
    o, k, n = case["o"], case["k"], case["n"]

    class Idx:
        def __index__(self):
            return 3

    class Bad:
        def __index__(self):
            raise ValueError("index")
    key = {"int": n, "idx": Idx(), "bad": Bad(), "str": "s"}[k]

    class U:
        def __getitem__(self, k):
            if o == "userraise":
                raise ValueError("get")
            return 7

        def __setitem__(self, k, v):
            if o == "userraise":
                raise ValueError("set")

        def __delitem__(self, k):
            if o == "userraise":
                raise ValueError("set")

    class C:
        pass

    def cgi(cls, item):
        if o == "cgraise":
            raise ValueError("cg")
        return 9
    obj = {"deque": lambda: operator_collections.deque([0, 1, 2]), "user": U, "userraise": U,
           "int": lambda: 5, "tuple": lambda: (1,), "cls": lambda: C,
           "cg": lambda: type("D", (), {"__class_getitem__": classmethod(cgi)}),
           "cgraise": lambda: type("D", (), {"__class_getitem__": classmethod(cgi)})}[o]()
    if fn == "setitem":
        return py_result(lambda: m.setitem(obj, key, 0))
    if fn == "delitem":
        return py_result(lambda: m.delitem(obj, key))
    return py_result(lambda: m.getitem(obj, key))


def operator_concat(case, m):
    class SeqAdd:
        def __getitem__(self, i):
            raise IndexError

        def __add__(self, o):
            return self

    class RAdd:
        def __getitem__(self, i):
            raise IndexError

        def __radd__(self, o):
            return self

    class Plain:
        def __add__(self, o):
            return self

    class GAR:
        # hasattr(a, '__getitem__') passes this ValueError on
        def __getattr__(self, name):
            raise ValueError("getattr")
    mk = {"list": list, "tuple": tuple, "dict": dict, "seqadd": SeqAdd, "radd": RAdd, "plain": Plain,
          "int": lambda: 5, "gar": GAR}
    names = {list: "list", tuple: "tuple", SeqAdd: "seqadd", RAdd: "radd", Plain: "plain"}
    a, b = mk[case["a"]](), mk[case["b"]]()
    f = m.iconcat if case["inplace"] else m.concat
    return py_result(lambda: names[type(f(a, b))])


def operator_search(case, m):
    bad, name = case["bad"], case["name"]

    class E:
        def __init__(self, v):
            self.v = v

        def __eq__(self, o):
            if self.v == bad:
                raise ValueError("eq")
            return self.v == o

    def gen():
        yield from (E(x) for x in case["xs"])
        if case["itfail"]:
            raise ValueError("it")
    ni = case["notiter"]
    if ni == "type":
        src = 5
    elif ni == "value":
        def it(s):
            raise ValueError("iter")
        src = type("I", (), {"__iter__": it})()
    else:
        src = gen()
    if name == "contains" and case["slot"] != "none":
        sl = case["slot"]

        def cf(s, o):
            if sl == "raise":
                raise ValueError("contains")
            return True
        src = type("C", (), {"__contains__": cf})()
    f = getattr(m, name)
    r = py_result(lambda: f(src, case["b"]))
    if "exc" in r and r["exc"] == "TypeError" and case.get("twin") == "py" and name != "contains":
        r["msg"] = "'int' object is not iterable"
    return r


# a str subclass whose tp_name is 'S', for the type names _compare_digest prints
operator_DigestS = type("S", (str,), {})


def operator_hint(case, m):
    ln, hint = case["len"], case["hint"]
    body = {}
    if ln == "raise":
        def f(s):
            raise ValueError("len")
        body["__len__"] = f
    elif ln is not None:
        body["__len__"] = lambda s: ln
    if hint is not None:
        def h(s):
            if hint == "typeerror":
                raise TypeError("hint")
            if hint == "raise":
                raise ValueError("hint")
            return {"ni": NotImplemented, "str": "x", "true": True}.get(hint, hint)
        desc = case.get("desc", "func")
        meta = None
        if desc in ("descraise", "descattr"):
            class D:
                # with an instance (C's lookup) the function; with none (Python's type(obj) lookup) an error
                def __get__(self, inst, owner):
                    if inst is None:
                        raise (ValueError if desc == "descraise" else AttributeError)("get")
                    return lambda: h(inst)
            body["__length_hint__"] = D()
        elif desc == "meta":
            # only Python's type(obj).__length_hint__ sees the metaclass
            meta = type("M", (type,), {"__length_hint__": lambda cls, o: h(o)})
        elif desc == "static":
            # C calls it with no argument; Python's call with obj is a TypeError
            body["__length_hint__"] = staticmethod(lambda: h(None))
        elif desc == "prop":
            # C's lookup runs the getter on obj and calls what it returns; Python calls the property object
            body["__length_hint__"] = property(lambda s: (lambda: h(s)))
        elif desc == "propraise":
            def g(s):
                raise TypeError("get")
            body["__length_hint__"] = property(g)
        else:
            body["__length_hint__"] = h
    else:
        meta = None
    obj = (meta or type)("O", (), body)()
    d = {"int": case["d"], "bool": bool(case["d"])}.get(case["dkind"], "x")
    return py_result(lambda: m.length_hint(obj, d))


def operator_arity(case, m):
    name, nargs, nkw = case["cls"], case["nargs"], case["nkw"]
    C = getattr(m, name)
    kw = {"x": 1} if nkw else {}
    arg0 = "a"

    class O:
        a = 1

        def __getitem__(self, i):
            return 1

        def a2(self):
            return 1
    if case["call"]:
        f = C("a")
        if name == "methodcaller":
            O.a = lambda s: None

        def go():
            f(*[O()] * nargs, **kw)
            return None
    else:
        def go():
            if name == "methodcaller" and case.get("twin") == "c":
                return None
            C(*[arg0] * nargs, **kw)
            return None
    r = py_result(go)
    if case.get("twin") == "c" and name == "methodcaller" and not case["call"]:
        return {"ok": None}
    if case.get("twin") == "py" and "exc" in r:
        r["msg"] = "~" + r["msg"]
    return r


def operator_attr(case, m, fn):
    class N:
        def __init__(self, path):
            self.path = path

        def __getattr__(self, n):
            if n in ("", "x"):
                raise AttributeError("no attribute")
            return N(self.path + "." + n)
    attrs = case["attrs"]

    def run():
        g = m.attrgetter(*attrs)
        v = g(N("o"))
        o = ["many", [x.path for x in v]] if isinstance(v, tuple) else ["one", v.path]
        if fn == "attr_call":
            return o
        return [o, list(g.__reduce__()[1])]

    def rdone():
        g = m.attrgetter(*attrs)
        try:
            v = g(N("o"))
            o = ["many", [x.path for x in v]] if isinstance(v, tuple) else ["one", v.path]
        except AttributeError:
            o = ["one", "fail"]
        return [o, list(g.__reduce__()[1])]
    r = py_result(run if fn == "attr_call" else rdone)
    if r.get("exc") == "AttributeError":
        r["msg"] = "~no attribute"
    return r


def operator_deep(case):
    objs = operator_build_graph(case["cells"])
    x = objs[case["root"]]
    memo = {}
    for a, b in case["memo"]:
        memo[id(objs[a])] = objs[b]

    def go():
        y = operator_copy.copy(x) if case["shallow"] else operator_copy.deepcopy(x, memo)
        seen = []
        out = operator_render(y, seen)
        keep = memo.get(id(memo)) if not case["shallow"] else None
        # memo[id(memo)], the list _keep_alive fills (Lib/copy.py:226-240), rendered after the copy
        return [out, y is x, None if keep is None else [operator_render(k, seen) for k in keep]]
    try:
        r = py_result(go)
    finally:
        for c in operator_registered:
            del operator_copyreg.dispatch_table[c]
        operator_registered.clear()
    if "exc" in r:
        if r["exc"] == "TypeError" and "_reconstruct" in r["msg"]:
            r["msg"] = "~_reconstruct()"
        if r["exc"] == "Error":
            r["msg"] = "~" + r["msg"]
        if r["exc"] == "AttributeError":
            r["msg"] = "~" + r["msg"]
    return r


def operator_abstract(case):
    table = dict(case["table"])
    own = dict(case["own"])

    def val(k):
        def f():
            return 0
        if k == "abs":
            f.__isabstractmethod__ = True
        return f
    bases = []
    for i, p in enumerate(case["parents"]):
        ns = {n: val("abs") for n in p}
        bases.append(operator_abc.ABCMeta(f"P{i}", (), ns))
    names = {n for p in case["parents"] for n in p}
    body = {**{n: val(table[n]) for n in names}, **{n: val(k) for n, k in own.items()}}
    if case["update"]:
        c = operator_abc.ABCMeta("C", tuple(bases), {})
        for n, f in body.items():
            setattr(c, n, f)
        operator_abc.update_abstractmethods(c)
        return {"ok": sorted(c.__abstractmethods__)}
    c = operator_abc.ABCMeta("C", tuple(bases), body)
    return {"ok": sorted(c.__abstractmethods__)}


def operator_abc_run(case):
    cs = operator_HIER[case["key"]]
    out = []
    for op in case["ops"]:
        a, b = cs[op["cls"]], cs[op["sub"]]
        if op["op"] == "reg":
            r = py_result(lambda: cs.index(a.register(b)))
        elif op["op"] == "isinst":
            inst = object.__new__(b)
            r = py_result(lambda: type(a).__instancecheck__(a, inst))
        elif op["op"] == "isinst_noclass":
            inst = object.__new__(b)
            err = AttributeError if op["attr"] else ValueError

            def getattribute(self, name, err=err):
                if name == "__class__":
                    raise err("no")
                return object.__getattribute__(self, name)
            b.__getattribute__ = getattribute
            try:
                r = py_result(lambda: type(a).__instancecheck__(a, inst))
            finally:
                del b.__getattribute__
        else:
            r = py_result(lambda: issubclass(b, a))
        out.append(r)
    return {"ok": out}
# ====== END AREA operator ======

# ====== BEGIN AREA enumdc (Lib/enum.py, Lib/dataclasses.py) ======
# Everything for this area stays between these two markers; prefix top-level names with enumdc_.
import collections as enumdc_collections  # noqa: E402
import dataclasses as enumdc_dc  # noqa: E402
import enum as enumdc_enum  # noqa: E402
import sys as enumdc_sys  # noqa: E402
import types as enumdc_types  # noqa: E402

enumdc_DEFS = [[["A", 1], ["B", 2], ["C", 4]], [["A", 1], ["C", 4]], [["A", 1], ["B", 2], ["AB", 3]],
               [["A", 1], ["AB", 3]], [["A", 1], ["X", 6]], [["B", 2], ["A", 1]],
               [["Z", 0], ["A", 1], ["B", 2]], [["A", 1], ["B", 2], ["X", 8]],
               [["C", 4], ["A", 1], ["B", 2]]]
enumdc_BOUND = {"strict": enumdc_enum.STRICT, "conform": enumdc_enum.CONFORM,
                "eject": enumdc_enum.EJECT, "keep": enumdc_enum.KEEP}


def enumdc_numrepr(kind):
    """The class's own _numeric_repr_ (Lib/enum.py:1560), or None for Flag's repr."""
    if kind == "hex":
        return hex
    if kind == "raise":
        def nr(n):
            raise LookupError("nr")
        return nr
    if kind == "tuple2":
        return lambda n: (n, n)
    if kind == "int10":
        return lambda n: n * 10
    return None


def enumdc_strhook(kind, exc):
    """A __str__ or __format__ of the class's own: returns 'S', raises exc, or returns 5."""
    if kind == "ok":
        return lambda self, *a: "S"
    if kind == "raise":
        def h(self, *a):
            raise exc
        return h
    if kind == "bad":
        return lambda self, *a: 5
    return None


def enumdc_hooks(F, case):
    """Set the hooks the case asks for on a fresh class: what a class body would define."""
    nr = enumdc_numrepr(case.get("numrepr"))
    if nr is not None:
        F._numeric_repr_ = nr
    st = enumdc_strhook(case.get("str"), LookupError("str"))
    if st is not None:
        F.__str__ = st
    fm = enumdc_strhook(case.get("fmt"), KeyError("fmt"))
    if fm is not None:
        F.__format__ = fm
    return F


def enumdc_gnumrepr(rng):
    return rng.choice([None, None, None, None, "hex", "raise", "tuple2", "int10"])


def enumdc_cls(case):
    return enumdc_hooks(enumdc_enum.Flag("F", [tuple(m) for m in case["members"]],
                                         boundary=enumdc_BOUND[case["boundary"]]), case)


def enumdc_out(x, F):
    if isinstance(x, F):
        return ["flag", x.value, x.name]
    return ["plain", x]


enumdc_OBJ = [object(), object(), object()]
enumdc_WORDS = ["A", "B", "C", "D", "name", "AB", "a", "Zed"]


def enumdc_gatom(rng):
    r = rng.randrange(0, 8)
    if r <= 3:
        return ["int", rng.choice([0, 1, 1, 2, 2, 3, 5, -1, 10, 2**63])]
    if r == 4:
        return ["str", rng.choice(["x", "y", "", "1"])]
    if r == 5:
        return ["obj", rng.randrange(0, 3)]
    return ["list", rng.randrange(0, 3)]


def enumdc_gval(rng, mode):
    """A class body value: `mode` 0 has auto and tuples of ints, so that `sorted` is exact; 1 has any tuple."""
    if mode == 1 and rng.random() < .05:
        return ["robj", rng.choice(["KeyError", "LookupError"]), rng.randrange(0, 2)]
    r = rng.randrange(0, 14)
    if r <= 4:
        return enumdc_gatom(rng)
    if r <= 7:
        if mode == 1:
            return enumdc_gatom(rng)
        return ["auto", rng.choice([None, None, None, 7, 1])]
    if r == 8:
        if mode == 0:
            return ["tup", [["int", rng.randrange(0, 4)] for _ in range(rng.randrange(0, 3))]]
        return ["tup", [enumdc_gatom(rng) for _ in range(rng.randrange(0, 3))]]
    if r == 9:
        if mode == 1:
            return ["tup", [enumdc_gatom(rng) for _ in range(rng.randrange(0, 3))]]
        return ["tup", [["auto", None]] + [rng.choice([["auto", None], ["auto", 4], ["int", 1], ["str", "s"]])
                                           for _ in range(rng.randrange(0, 3))]]
    if r == 10:
        v = enumdc_gval(rng, mode)
        while v[0] in ("member", "nonmember"):
            v = enumdc_gval(rng, mode)
        return ["member", v]
    if r == 11:
        return ["nonmember", enumdc_gatom(rng)]
    if r == 12:
        return ["descr", rng.randrange(0, 2)]
    return ["inner", rng.randrange(0, 2)]


def enumdc_gorder(rng, keys):
    l = list(keys)
    rng.shuffle(l)
    l = l[:rng.randrange(0, len(l) + 2)] + rng.choice([[], [], ["Q"]])
    if rng.random() < .5:
        return ["str", rng.choice([" ", ",", ", "]).join(l)]
    return ["names", l]


def enumdc_gbody(rng, kind):
    mode = rng.randrange(0, 2)
    body = []
    keys = ["A", "B", "C", "D"]
    if rng.random() < .1:
        body.append(["_generate_next_value_",
                     ["gen", rng.choice([["enum"], ["flag"], ["const", ["int", 7]],
                                         ["raises", "ValueError", "boom"]] if kind == "flag" else
                                        # Enum's own on a StrEnum body sorts str tuples, which the todo atom model of
                                        # Enum._generate_next_value_ does not order
                                        [["flag"], ["strEnum"], ["const", ["int", 7]], ["const", ["str", "k"]],
                                         ["raises", "ValueError", "boom"]] if kind == "strEnum" else
                                        [["enum"], ["flag"], ["strEnum"], ["const", ["int", 7]],
                                         ["const", ["str", "k"]], ["raises", "ValueError", "boom"]])]])
    if rng.random() < .08:
        body.append(["_ignore_", rng.choice([["str", "A B"], ["str", "C,D"], ["names", ["B"]], ["names", []],
                                             ["int", 1], ["str", "A\x1cB"], ["str", "C\x1fD"],
                                             ["str", "A\u3000B"]])])
    for _ in range(rng.randrange(0, 6)):
        k = rng.randrange(0, 40)
        if k < 28:
            key = rng.choice(keys)
        else:
            key = rng.choice(["name", "mro", "", "_C__x", "_C__x__", "_foo_", "_repr_x_", "__foo__", "_repr_y_",
                              "_ignore_", "_generate_next_value_", "X"])
        if kind == "flag":
            if key == "_generate_next_value_" or key == "_ignore_":
                v = ["names", ["B"]] if key == "_ignore_" else ["gen", ["flag"]]
            elif rng.random() < .3:
                v = ["auto", None]
            else:
                v = ["int", rng.choice([0, 1, 2, 3, 4, 5, 6, 8])]
        elif kind == "strEnum":
            r = rng.randrange(0, 7)
            if key == "_generate_next_value_" or key == "_ignore_":
                v = ["names", ["B"]] if key == "_ignore_" else ["gen", ["strEnum"]]
            elif r <= 2:
                v = ["str", rng.choice(["x", "y", "", "x"])]
            elif r == 3:
                v = ["auto", None]
            elif r == 4:
                v = enumdc_gatom(rng)
            else:
                v = ["tup", [rng.choice([["str", "a"], ["int", 1]]) for _ in range(rng.randrange(0, 6))]]
        elif key == "_generate_next_value_":
            v = ["gen", ["enum"]]
        elif key == "_ignore_":
            v = ["names", ["D"]]
        else:
            v = enumdc_gval(rng, mode)
        if key == "name" and v[0] == "nonmember" and v[1][0] == "list":
            v = ["nonmember", ["int", 1]]
        body.append([key, v])
    if rng.random() < .25:
        names = [b[0] for b in body if b[0] in keys]
        k = "_order_" if rng.random() < .8 else "__order__"
        body.append([k, enumdc_gorder(rng, names)])
    return body


def enumdc_gop(rng, kind, body):
    names = [b[0] for b in body] + ["A", "B", "Q"]
    r = rng.randrange(0, 15)
    if kind == "flag" and r in (1, 2, 3, 4, 7):
        r = 0
    if r == 0:
        return ["summary"]
    if r <= 2:
        a = rng.choice([b[1] for b in body if b[1][0] in ("int", "str", "obj", "list")] or [["int", 1]])
        more = [] if rng.random() < .8 else [enumdc_gatom(rng) for _ in range(rng.randrange(1, 3))]
        miss = rng.choice([["none"], ["none"], ["member", rng.choice(names)], ["other"], ["otherbad"], ["bexc"],
                           ["raises", "KeyError", "m"], ["raises", "ValueError", "m"]])
        return ["call", rng.choice([a, enumdc_gatom(rng)]), more, miss]
    if r == 3:
        return ["contains", rng.choice([b[1] for b in body if b[1][0] in ("int", "str", "obj", "list", "tup")
                                        and all(x[0] != "auto" for x in (b[1][1] if b[1][0] == "tup" else []))]
                                       or [["int", 1]])]
    if r == 4:
        return ["contains", enumdc_gatom(rng)]
    if r == 5:
        return ["callself", rng.choice(names)]
    if r == 6:
        return ["getitem", rng.choice(names)]
    if r == 7:
        return ["iter"]
    if r == 8:
        return ["setattr", rng.choice(names)]
    if r == 9:
        return ["delattr", rng.choice(names + ["_repr_x_", "X"])]
    if r == 10:
        return ["alias", rng.choice(names), rng.choice(names + ["W", "P"])]
    if r == 11:
        return ["valias", rng.choice(names), enumdc_gatom(rng)]
    if r == 12:
        return ["valias_call", rng.choice(names), enumdc_gatom(rng)]
    return ["unique"]


def enumdc_gclass(rng):
    kind = rng.choice(["plain", "plain", "plain", "plain", "flag", "strEnum"])
    body = enumdc_gbody(rng, kind)
    return {"fn": "enumdc.ec_class", "kind": kind, "body": body, "op": enumdc_gop(rng, kind, body),
            "badrepr": rng.choice([False] * 10 + [True, True, "ok", "ok"])}


def enumdc_gverify(rng):
    kind = rng.choice(["plain", "flag"])
    body = []
    for key in rng.sample(["A", "B", "C", "D", "E", "F"], rng.randrange(0, 6)):
        if rng.random() < .25:
            v = ["auto", None]
        elif kind == "flag":
            v = ["int", rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 12, 16])]
        else:
            v = ["int", rng.choice([-2, -1, 0, 1, 2, 3, 4, 5, 6])]
        body.append([key, v])
    return {"fn": "enumdc.ec_class", "kind": kind, "body": body,
            "op": ["verify", [rng.choice(["unique", "continuous", "named"]) for _ in range(rng.randrange(0, 4))]]}


def enumdc_gupdate(rng):
    items = []
    for _ in range(rng.randrange(0, 4)):
        items.append([rng.choice(["A", "B", "AB", "CD", "_x_", "_order_", "ABC"]),
                      rng.choice([["int", 1], ["auto", None], ["auto", 3], ["descr", 0], ["str", "s"],
                                  ["nonmember", ["int", 2]]])])
    more = [[rng.choice(["E", "F"]), rng.choice([["int", 2], ["auto", None]])]
            for _ in range(rng.randrange(0, 2))]
    mapping = rng.random() < .7
    if mapping:
        items = [[k, v] for k, v in dict((k, v) for k, v in items).items()]
    return {"fn": "enumdc.ec_update", "cls": rng.choice(["C", None]), "gen": rng.random() < .5, "members": items,
            "more": more, "mapping": mapping}


def enumdc_gcreate(rng):
    kind = rng.choice(["plain", "plain", "flag", "strEnum"])
    words = rng.sample(enumdc_WORDS, rng.randrange(0, 5))
    if rng.random() < .15:
        words = words + words[:1]
    r = rng.randrange(0, 3)
    if r == 0:
        names = ["text", rng.choice([" ", ",", ", ", "  ", "\x1c", "\x1f", ",\x1d", "\x1e ", "\x85", "\u3000",
                                     "\u2028", "\x0b"]).join(words)]
    elif r == 1:
        names = ["seq", words]
    else:
        names = ["pairs", [[w, ["int", rng.randrange(0, 4)] if kind != "strEnum" else ["str", "v"]] for w in words]]
    return {"fn": "enumdc.ec_create", "kind": kind, "start": rng.choice([1, 1, 0, 5]), "names": names}


def enumdc_gflag(rng):
    mixin = rng.random() < .5
    op = rng.choice(["or", "and", "xor", "in", "invert", "bool", "class_in", "class_in"])
    other = rng.choice([["same", rng.randrange(0, 8)], ["same", rng.randrange(0, 8)],
                        ["mixin", rng.randrange(-9, 20)], ["other", 0], ["none", 0]])
    if op == "class_in":
        other = rng.choice([["same", rng.randrange(-20, 40)], ["same", rng.randrange(-20, 40)], ["other", 0]])
    if mixin and other[0] == "none":
        other = ["other", 0]
    hook = lambda: rng.choice([None, None, None, "ok", "raise", "bad"]) if not mixin else None
    return {"fn": "enumdc.ec_flag", "members": rng.choice(enumdc_DEFS),
            "boundary": rng.choice(["strict", "conform", "eject", "keep"]), "mixin": mixin, "op": op,
            "v": rng.randrange(0, 8), "self_none": not mixin and rng.random() < .1, "other": other,
            "numrepr": enumdc_gnumrepr(rng), "str": hook(), "fmt": hook()}


def enumdc_gfield(rng, name, kind, plain_default=True):
    f = {"name": name, "kind": kind, "default": None, "unhash": False, "factory": None, "init": rng.random() < .85,
         "repr": rng.random() < .8, "hash": rng.choice([None, None, True, False]), "compare": rng.random() < .8,
         "kw": rng.choice([None, None, True, False])}
    r = rng.randrange(0, 8)
    if r <= 2:
        f["default"] = rng.randrange(0, 5)
    elif r == 3 and plain_default:
        f["factory"] = rng.randrange(5, 9)
    elif r == 4 and rng.random() < .3:
        f["default"] = rng.randrange(0, 5)
        f["unhash"] = True
    return f


def enumdc_gbase(rng):
    fields = []
    for name in rng.sample(["a", "b", "c", "d"], rng.randrange(0, 3)):
        kind = rng.choice(["plain", "plain", "plain", "classvar", "initvar"])
        f = enumdc_gfield(rng, name, kind, kind == "plain")
        f["unhash"] = f["unhash"] and kind != "plain"
        f["kw"] = None if kind == "classvar" else bool(f["kw"])
        f["init"] = True if kind == "classvar" else f["init"]
        fields.append(f)
    # A base must be a valid dataclass: no default before a field without one.
    seen = False
    for f in fields:
        if f["kind"] == "classvar" or f["kw"] or not f["init"]:
            continue
        if f["default"] is not None or f["factory"] is not None:
            seen = True
        elif seen:
            f["default"] = 1
    return {"fields": fields, "frozen": rng.random() < .3}


def enumdc_gdc(rng):
    params = {"init": rng.random() < .9, "repr": rng.random() < .9, "eq": rng.random() < .85, "order": rng.random() < .15,
              "unsafe_hash": rng.random() < .15, "frozen": rng.random() < .2, "match_args": rng.random() < .85,
              "kw_only": rng.random() < .15, "slots": rng.random() < .07, "weakref_slot": rng.random() < .03}
    if rng.random() < .7:
        params["weakref_slot"] = False
    bases = [enumdc_gbase(rng) for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))]
    frozen = rng.random()
    if frozen < .85 and bases:
        v = bases[0]["frozen"]
        for b in bases:
            b["frozen"] = v
        params["frozen"] = v
    anns = []
    for name in rng.sample(["a", "b", "c", "e", "f"], rng.randrange(0, 5)):
        kind = rng.choice(["plain", "plain", "plain", "plain", "classvar", "initvar"])
        r = rng.randrange(0, 5)
        if r <= 1:
            attr = ["missing"]
        elif r == 2:
            attr = ["value", rng.randrange(0, 5), rng.random() < .1]
        else:
            attr = ["field", enumdc_gfield(rng, name, kind)]
            if rng.random() < .9 and kind != "plain":
                attr[1]["factory"] = None
            if rng.random() < .9 and kind == "classvar":
                attr[1]["kw"] = None
        anns.append({"name": name, "kind": kind, "attr": attr})
    if rng.random() < .15:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "_", "kind": "kw", "attr": ["missing"]})
    if rng.random() < .03:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "__", "kind": "kw", "attr": ["missing"]})
    defined = [n for n in ["__repr__", "__eq__", "__lt__", "__setattr__", "__init__", "__match_args__"]
               if rng.random() < .06]
    names = []
    for b in bases:
        names += [f["name"] for f in b["fields"]]
    names += [a["name"] for a in anns if a["kind"] != "kw"]
    names = list(dict.fromkeys(names))
    r = rng.randrange(0, 6)
    if r <= 1:
        op = ["info"]
    else:
        params["init"] = True
        defined = [n for n in defined if n not in ("__init__", "__setattr__")]
        args = [rng.randrange(10, 20) for _ in range(rng.randrange(0, len(names) + 2))]
        kw = [[n, rng.randrange(20, 30)] for n in rng.sample(names, rng.randrange(0, len(names) + 1))]
        if rng.random() < .1:
            kw.append(["zz", 1])
        if r <= 3:
            args = args[:rng.randrange(0, len(args) + 1)]
            if rng.random() < .5:
                args, kw = [], [[n, rng.randrange(20, 30)] for n in names]
            op = ["init", args, kw]
        else:
            ch = [[n, rng.randrange(30, 40)] for n in rng.sample(names, rng.randrange(0, len(names) + 1))]
            if rng.random() < .7:
                args, kw = [], [[n, rng.randrange(20, 30)] for n in names]
            op = ["replace", args, kw, ch]
    return {"fn": "enumdc.dc_class", "params": params, "bases": bases, "anns": anns,
            "stray": "s" if rng.random() < .02 else None, "hash": rng.choice([None, None, None, None, False, True]),
            "defined": defined, "has_slots": op[0] == "info" and rng.random() < .1, "post": rng.random() < .2, "op": op}


def enumdc_gdcmro(rng):
    # Bases that share the names c and d, often with init=False and no default, and an own c that may be a field(init=False)
    # without a default: reading such a field on the instance falls through the MRO to the next class attribute, which a
    # ClassVar, an InitVar or a field of a later base left (Lib/dataclasses.py:628-632, 1085-1102).
    case = enumdc_gdc(rng)
    fz = case["params"]["frozen"]
    bases = []
    for _ in range(rng.randrange(1, 4)):
        fields = []
        for name in ["c", "d"][:rng.randrange(1, 3)]:
            kind = rng.choice(["plain", "plain", "classvar", "initvar"])
            f = enumdc_gfield(rng, name, kind, kind == "plain" and rng.random() < .3)
            f["unhash"] = False
            f["kw"] = None if kind == "classvar" else bool(f["kw"])
            f["init"] = True if kind == "classvar" else rng.random() < .4
            if f["factory"] is None and rng.random() < .4:
                f["default"] = None
            fields.append(f)
        if rng.random() < .4:
            fields[0].update({"kind": "plain", "init": False, "default": None, "factory": None, "kw": False})
        seen = False
        for f in fields:
            if f["kind"] == "classvar" or f["kw"] or not f["init"]:
                continue
            if f["default"] is not None or f["factory"] is not None:
                seen = True
            elif seen:
                f["default"] = 1
        bases.append({"fields": fields, "frozen": fz})
    anns = [a for a in case["anns"] if a["name"] != "c"]
    r = rng.random()
    if r < .35:
        own = enumdc_gfield(rng, "c", "plain", False)
        own.update({"init": False, "default": None, "factory": None, "unhash": False})
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "c", "kind": "plain", "attr": ["field", own]})
    elif r < .5:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "c", "kind": "plain", "attr": ["missing"]})
    elif r < .6:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "c", "kind": "plain", "attr": ["value", rng.randrange(0, 5), False]})
    merged = {}
    for b in bases:
        for f in b["fields"]:
            merged[f["name"]] = f["kind"] != "classvar" and f["init"]
    for a in anns:
        if a["kind"] != "kw":
            merged[a["name"]] = a["kind"] != "classvar" and (a["attr"][0] != "field" or a["attr"][1]["init"])
    names = list(merged)
    p = case["params"]
    defined = case["defined"]
    if rng.random() < .2:
        op = ["info"]
    else:
        p["init"] = True
        defined = [n for n in defined if n not in ("__init__", "__setattr__")]
        kw = [[n, rng.randrange(20, 30)] for n in names if (merged[n] and rng.random() < .85) or rng.random() < .05]
        if rng.random() < .6:
            op = ["init", [], kw]
        else:
            op = ["replace", [], kw, [[n, rng.randrange(30, 40)] for n in names if rng.random() < .2]]
    case.update({"bases": bases, "anns": anns, "defined": defined, "op": op,
                 "has_slots": op[0] == "info" and case["has_slots"]})
    return case


def enumdc_gdv(rng, depth):
    r = rng.randrange(0, 15 if depth > 0 else 4)
    if r == 0:
        return ["atom", rng.randrange(-3, 4)]
    if r == 1:
        return ["str", rng.choice(["x", "y", ""])]
    if r == 2:
        return ["copied", rng.randrange(0, 3)]
    if r == 3:
        return ["unhash", rng.randrange(0, 3)]
    items = lambda: [enumdc_gdv(rng, depth - 1) for _ in range(rng.randrange(0, 3))]
    if r in (4, 5):
        return ["list", items()]
    if r == 6:
        return ["tuple", items()]
    if r == 7:
        return ["named", items()]
    if r == 8:
        return ["listSub", items()]
    if r == 9:
        return ["tupleSub", items()]
    if r in (10, 11):
        return enumdc_ginst(rng, depth - 1)
    keys = {}
    for _ in range(rng.randrange(0, 3)):
        k = rng.choice([["atom", rng.randrange(0, 3)], ["str", "k"], ["copied", 1],
                        ["tuple", [["atom", rng.randrange(0, 2)]]],
                        ["inst", ["p"], [["atom", rng.randrange(0, 2)]]]])
        keys[str(k)] = k
    ks = list(keys.values())
    kind = ["dict", "dictSub", "defaultDict", "counter"][r - 12 if r <= 14 else 0]
    if rng.random() < .25:
        kind = "counter"
    elif rng.random() < .25:
        kind = "frozenDict"
    if kind == "counter":
        return [kind, ks, [["atom", rng.randrange(1, 3)] for _ in ks]]
    return [kind, ks, [enumdc_gdv(rng, depth - 1) for _ in ks]]


def enumdc_ginst(rng, depth):
    names = rng.sample(["p", "q", "r"], rng.randrange(0, 4))
    return ["inst", names, [enumdc_gdv(rng, depth) for _ in names]]


enumdc_ANNOTATIONS = ["", "  ", "[a]", ".a", "1", "a", "a.b", "a.b.c", "a.b.c.d", "a.x", "x", "x.y", " a . b [int]", "a\n.\tb",
                      "a.", "a..b", "a.b[int].c", "bad", "bad.x", "a.bad", "boom", "boom.x", "a.b -> c", "a b"]


def enumdc_gmisc(rng):
    r = rng.randrange(0, 9)
    if r == 7:
        return {"fn": "enumdc.dc_annotation", "s": rng.choice(enumdc_ANNOTATIONS)}
    if r == 8:
        return {"fn": "enumdc.dc_doc", "name": rng.choice(["C", "Point"]), "setfail": rng.random() < .15,
                "sig": rng.choice(["typeerror", "valueerror", "keyerror", "()", "(x: int) -> None", "(a, b) -> None -> None",
                                   "(x: 'int -> None') -> None"])}
    if r == 0:
        fs = [enumdc_gfield(rng, n, "plain") for n in rng.sample(["a", "b", "c", "d"], rng.randrange(0, 5))]
        return {"fn": "enumdc.dc_hash", "fields": fs}
    if r == 1:
        n = rng.randrange(0, 4)
        return {"fn": "enumdc.dc_eq", "terms": [rng.choice(["t", "t", "f", "raise"]) for _ in range(n)],
                "same": rng.random() < .1, "same_class": rng.random() < .85}
    if r == 2:
        n = rng.randrange(0, 4)
        a = [rng.randrange(0, 3) for _ in range(n)]
        return {"fn": "enumdc.dc_order", "a": a, "b": [rng.choice([x, rng.randrange(0, 3)]) for x in a],
                "op": rng.choice(["lt", "le", "gt", "ge"]), "same_class": rng.random() < .9}
    if r == 3:
        names = rng.sample(["a", "b", "c"], rng.randrange(0, 4))
        return {"fn": "enumdc.dc_frozen", "fields": names, "name": rng.choice(["a", "b", "z"]),
                "exact": rng.random() < .5, "del": rng.random() < .5}
    if r == 4:
        items = []
        for _ in range(rng.randrange(0, 4)):
            s = rng.choice(["a", "b", "a", "x1", "_y", "1a", "a-b", "", "class", "def", "None", "match", "type"])
            items.append(rng.choice([["name", s], ["named", s], ["name", s], ["named", s], ["notStr"], ["bad"]]))
        return {"fn": "enumdc.dc_make", "items": items}
    if r == 5:
        return {"fn": "enumdc.dc_asdict", "v": enumdc_ginst(rng, 3), "fact": rng.choice(["dict", "dictLike", "list"])}
    return {"fn": "enumdc.dc_astuple", "v": enumdc_ginst(rng, 3), "fact": rng.choice(["tuple", "list"])}


def enumdc_gboundrepr(rng):
    """A name or value bound to another member whose _value_ has a __repr__ that raises, with the class's own __repr__
    absent, raising, or returning (Lib/enum.py:1074, :1244)."""
    re = rng.choice(["KeyError", "LookupError", "ValueError", "TypeError", "TSub"])
    badrepr = rng.choice([False, True, "ok", "ok", "bad"])
    if rng.random() < .5:
        body = [["A", ["robj", re, 0]], ["B", ["int", 2]]]
        if rng.random() < .5:
            body.reverse()
        op = rng.choice([["alias", "B", "A"], ["alias", "A", "B"], ["alias", "B", "B"], ["alias", "A", "W"],
                         ["valias", "A", ["int", 2]], ["valias", "B", ["robj", re, 0]]])
        return {"fn": "enumdc.ec_class", "kind": "plain", "body": body, "op": op, "badrepr": badrepr}
    body = [["A", ["rint", 1, re]], ["B", ["int", 2]]]
    if rng.random() < .5:
        body.reverse()
    v3 = rng.choice([["int", 3], ["rint", 3, re]])
    op = rng.choice([["valias", "B", ["int", 1]], ["valias", "A", ["int", 2]], ["valias", "B", ["rint", 1, re]],
                     ["valias_call", "B", ["int", 1]], ["valias", "B", ["int", 3]],
                     ["valias2", "B", v3, "A"], ["valias2", "A", v3, "B"], ["valias2", "B", v3, "B"],
                     ["valias2", "B", ["rint", 1, re], "A"], ["valias2", "A", ["list", 7], "B"]])
    return {"fn": "enumdc.eh_class", "keys": enumdc_gkeys(rng), "kind": "plain", "body": body, "op": op,
            "badrepr": badrepr}


# enumdc.df_*: the bodies of Lib/dataclasses.py on scripted objects. Every operation on one writes a line to a log and takes
# its outcome from a tape, as in lean/PyLean/CoreLibs/EnumDC/DcEffTape.lean; the outcome, the log and the final contents of
# the case's own lists and dicts are compared. The functions are CPython's own code objects, run with a copy of the module's
# globals in which `sys`, `copy` and `__import__` are scripted.
import builtins as enumdc_builtins  # noqa: E402
import types as enumdc_types  # noqa: E402

enumdc_DF = enumdc_types.SimpleNamespace(tape=[], vals={}, log=[], objs={}, on=False, op="")
enumdc_DF_ERR = {"!A": (AttributeError, "a"), "!V": (ValueError, "v"), "!T": (TypeError, "t"), "!U": (UnicodeError, "u"),
                 "!S": (StopIteration, ""), "!K": (KeyboardInterrupt, "k")}
enumdc_DF_SLOTS = ["name", "type", "default", "default_factory", "init", "repr", "hash", "compare", "metadata", "kw_only",
                   "doc", "_field_type"]
enumdc_DF_GEN = type(x for x in ())
enumdc_DF_ITERS = (type(iter([])), type(iter(())), type(iter({})), type(iter({}.values())), type(iter({}.items())))


def enumdc_df_globs():
    import annotationlib
    import dataclasses as d
    g = {k: getattr(d, k) for k in ["MISSING", "_FIELD", "_FIELD_CLASSVAR", "_FIELD_INITVAR", "Field", "InitVar",
                                    "_HAS_DEFAULT_FACTORY", "_EMPTY_METADATA"]}
    g.update({t.__name__: t for t in (dict, list, tuple, int, str, object, frozendict)})
    g.update({"MemberDescriptorType": enumdc_types.MemberDescriptorType, "InitVarInst": d.InitVar(int),
              "Format.FORWARDREF": annotationlib.Format.FORWARDREF})
    return g


enumdc_DF_GLOB = {}


def enumdc_df_note(line):
    enumdc_DF.log.append(line)


def enumdc_df_raw(*keys):
    E = enumdc_DF
    xs = next(E.vals[k] for k in keys if k in E.vals)
    v = xs[(E.tape.pop(0) if E.tape else 0) % len(xs)]
    if v in enumdc_DF_ERR:
        c, m = enumdc_DF_ERR[v]
        raise c(m)
    return v


def enumdc_df_pick(*keys):
    return enumdc_df_dec(enumdc_df_raw(*keys))


def enumdc_df_dec(s):
    if s in ("None", "True", "False"):
        return {"None": None, "True": True, "False": False}[s]
    if s in enumdc_DF.objs:
        return enumdc_DF.objs[s]
    kind, _, r = s.partition(":")
    return int(r) if kind == "int" else r if kind == "str" else enumdc_DF_GLOB[r]


def enumdc_df_enc(x):
    enc = enumdc_df_enc
    t = type(x)
    if t is enumdc_DfMeta:
        return "c" + type.__getattribute__(x, "__dict__")["df_label"][1:]
    if type(t) is enumdc_DfMeta:
        return type.__getattribute__(t, "__dict__")["df_label"]
    if x is None or x is True or x is False:
        return str(x)
    for k, v in enumdc_DF_GLOB.items():
        if v is x:
            return "glob:" + k
    if t is int:
        return "int:%d" % x
    if t is str:
        return "str:" + x
    if t is list:
        return "[" + ",".join(map(enc, x)) + "]"
    if t is tuple:
        return "(" + ",".join(map(enc, x)) + ")"
    if t is dict:
        return "{" + ",".join(enc(k) + "=" + enc(v) for k, v in x.items()) + "}"
    if t is enumdc_types.MappingProxyType:
        return enc(dict(x))
    if t is enumdc_DF_GLOB["Field"]:
        return "F(" + ",".join(a + "=" + enc(getattr(x, a)) for a in enumdc_DF_SLOTS) + ")"
    raise AssertionError("no label for %s" % t)


class enumdc_DfMeta(type):
    def __getattribute__(cls, a):
        if not enumdc_DF.on:
            return type.__getattribute__(cls, a)
        enumdc_df_note("get %s %s" % (enumdc_df_enc(cls), a))
        return enumdc_df_pick(a, "get")

    def __setattr__(cls, a, v):
        enumdc_df_note("set %s %s %s" % (enumdc_df_enc(cls), a, enumdc_df_enc(v)))
        enumdc_df_raw("set")

    def __call__(cls, *args, **kw):
        return enumdc_df_call(enumdc_df_enc(cls), args, kw)


def enumdc_df_call(label, args, kw):
    note, enc = enumdc_df_note, enumdc_df_enc
    if enumdc_DF.op == "df_replace" and not args and label == enumdc_DF.objs.get("last_class"):
        note("callmap %s %s" % (label, enc(kw)))
    elif len(args) == 1 and type(args[0]) is enumdc_DF_GEN:
        note("callgen " + label)
        k = enumdc_df_raw("drain")
        xs = []
        while len(xs) < {"all": 60, "one": 1}.get(k, 0):
            try:
                xs.append(next(args[0]))
            except StopIteration:
                break
        note("got " + ",".join(map(enc, xs)))
    else:
        note("call %s(%s;%s)" % (label, ",".join(map(enc, args)), ",".join("%s=%s" % (k, enc(v)) for k, v in kw.items())))
    return enumdc_df_pick("call:" + label, "call")


def enumdc_df_class(i, kind):
    label = "o%d" % i
    note, enc, pick, raw = enumdc_df_note, enumdc_df_enc, enumdc_df_pick, enumdc_df_raw

    def __getattribute__(self, a):
        note("get %s %s" % (label, a))
        v = pick(a, "get")
        if a == "__class__":
            enumdc_DF.objs["last_class"] = enc(v)
        return v

    def __setattr__(self, a, v):
        note("set %s %s %s" % (label, a, enc(v)))
        raw("set")

    def __setitem__(self, k, v):
        note("setitem %s %s %s" % (label, enc(k), enc(v)))
        raw("set")

    def __next__(self):
        note("next " + label)
        if (v := raw("next")) == "stop":
            raise StopIteration
        return enumdc_df_dec(v)

    def __eq__(self, o):
        note("eq %s %s" % (label, enc(o)))
        return pick("eq")

    def __add__(self, o):
        note("add %s %s" % (label, enc(o)))
        return pick("add")

    def __hash__(self):
        if enumdc_DF.on:
            note("hash " + label)
            raw("hash")
        return object.__hash__(self)

    def op(name, key):
        def f(self, *_):
            note("%s %s" % (name, label))
            return pick(key)
        return f

    ns = {f.__name__: f for f in (__getattribute__, __setattr__, __setitem__, __next__, __eq__, __hash__, __add__)}
    ns.update(__bool__=op("bool", "truth"), __repr__=op("repr", "repr"), __format__=op("format", "format"),
              __str__=op("str", "str"), __iter__=op("iter", "iter"), df_label=label, __module__="mod",
              __qualname__="T%d" % i)
    if i != 1:
        ns["__call__"] = lambda self, *args, **kw: enumdc_df_call(label, args, kw)
    base = {"object": object, "list": list, "tuple": tuple, "dict": dict, "frozendict": frozendict}[kind]
    c = type.__call__(enumdc_DfMeta, "T%d" % i, (base,), ns)
    return c, base.__new__(c)


def enumdc_df_env():
    """CPython's functions over a copy of the module's globals."""
    import dataclasses as d

    class Modules:
        def get(self, k):
            r = enumdc_df_enc(k)
            enumdc_df_note("modules " + r)
            return enumdc_df_pick("modules:" + r, "modules")

        def __getitem__(self, k):
            assert k == "dataclasses"
            return d

    def deepcopy(x):
        enumdc_df_note("deepcopy " + enumdc_df_enc(x))
        return enumdc_df_pick("deepcopy")

    def imp(name, *a):
        assert name == "inspect"
        enumdc_df_note("import inspect")
        return enumdc_df_pick("import")
    G = dict(vars(d))
    G["sys"] = enumdc_types.SimpleNamespace(modules=Modules())
    G["copy"] = enumdc_types.SimpleNamespace(deepcopy=deepcopy)
    G["__builtins__"] = {**vars(enumdc_builtins), "__import__": imp}
    for k, f in vars(d).items():
        if type(f) is enumdc_types.FunctionType and f.__module__ == "dataclasses":
            G[k] = enumdc_types.FunctionType(f.__code__, G, k, f.__defaults__, f.__closure__)
            G[k].__kwdefaults__ = f.__kwdefaults__
    G["auto_get"] = enumdc_types.FunctionType(d._AutoDocstring.__get__.__code__, G)
    return G


enumdc_DF_G = {}


def enumdc_dfrun(case):
    E, op = enumdc_DF, case["fn"].split(".")[1]
    if not enumdc_DF_G:
        enumdc_DF_GLOB.update(enumdc_df_globs())
        enumdc_DF_G["G"] = enumdc_df_env()
    G = enumdc_DF_G["G"]
    E.on, E.op, E.tape, E.vals, E.log, E.objs = False, op, list(case["tape"]), dict(case["vals"]), [], {}
    for i in range(6):
        E.objs["c%d" % i], E.objs["o%d" % i] = enumdc_df_class(i, E.vals["kind:o%d" % i][0])
    dec, enc = enumdc_df_dec, enumdc_df_enc
    for i, (k, xs) in enumerate(case["heap"]):
        if k == "dict":
            x = {}
            for a, b in xs:
                x[dec(a)] = dec(b)
        elif k == "field":
            x = G["Field"](*[None] * 9)
            for a, b in xs:
                setattr(x, a, dec(b))
        else:
            x = [dec(y) for y in xs]
            x = tuple(x) if k == "tuple" else x
        E.objs["n%d" % i] = x
    args = case["args"]
    a = [None if x in ("", "self", "__dataclass_self__") else dec(x) for x in args]
    fac = {} if len(args) < 2 or args[1] == "" else {"dict_factory" if "dict" in op else "tuple_factory": a[1]}
    if op == "df_field":
        kw = {k: dec(v) for k, v in case["kw"]}
        f = lambda: enc(G["field"](**kw))  # noqa: E731
    elif op == "df_field_init":
        f = lambda: enc(G["_field_init"](a[0], a[1], a[2], args[3], a[4]))  # noqa: E731
    elif op == "df_init_fn":
        L = {k: tuple(dec(x) for x in case[k]) for k in ("fields", "std", "kwo")}
        f = lambda: enc(G["_init_fn"](L["fields"], L["std"], L["kwo"], a[0], a[1], args[2], a[3], a[4]))  # noqa: E731
    elif op == "df_get_type":
        G["_MODULE_IDENTIFIER_RE"] = None
        f = lambda: enc(G["_get_type_from_annotation"](a[0], a[1]))  # noqa: E731
    elif op == "df_get_field":
        f = lambda: enc(G["_get_field"](*a))  # noqa: E731
    elif op == "df_doc":
        f = lambda: enc(G["auto_get"](None, None, a[0]))  # noqa: E731
    elif op in ("df_asdict", "df_astuple"):
        f = lambda: enc(G[op[3:]](a[0], **fac))  # noqa: E731
    elif op == "df_replace":
        f = lambda: enc(G["replace"](a[0], **a[1]))  # noqa: E731
    else:
        f = lambda: enc(G["_" + op[3:]](a[0], a[1]))  # noqa: E731
    E.on = True
    try:
        r = {"ok": f()}
    except AssertionError as e:
        if str(e).startswith("no label"):
            raise
        r = {"exc": "AssertionError", "msg": str(e)}
    except BaseException as e:
        r = {"exc": type(e).__name__, "msg": str(e)}
    finally:
        E.on = False
    log = E.log + [enc(E.objs["n%d" % i]) for i in range(len(case["heap"]))]
    return {"ok": [r["ok"], log]} if "ok" in r else {"exc": "; ".join([r["exc"]] + log), "msg": r["msg"]}


enumdc_DF_BASE = {
    "get": ["int:3", "o2", "o3", "None", "!V", "str:s"], "set": ["ok", "ok", "ok", "ok", "!V", "!T"],
    "call": ["o3", "o2", "int:9", "o4", "!V", "!S"], "truth": ["True", "False", "!V"], "eq": ["False", "True", "!V"],
    "repr": ["str:r1", "str:r2", "!V", "!S"], "format": ["str:f1", "str:f2", "!V", "!S"], "iter": ["o5", "o5", "o4", "!V"],
    "next": ["stop", "o2", "o3", "!V"], "hash": ["ok", "ok", "ok", "!V", "!S"], "drain": ["all", "all", "all", "one", "zero"],
    "deepcopy": ["int:7", "o3", "!V", "!S"], "str": ["str:(x)", "!V"], "add": ["str:q", "o3", "!V"],
    "import": ["o4", "o4", "!V", "!T", "!A"], "modules": ["o3", "None", "!V"],
    "name": ["str:x", "str:y", "str:zz", "str:x", "str:y", "o2", "int:5", "!V"],
    "default": ["glob:MISSING", "int:3", "glob:MISSING", "o2", "None", "!V"],
    "default_factory": ["glob:MISSING", "glob:MISSING", "o3", "glob:list", "!V"],
    "init": ["True", "True", "False", "o2", "!V"],
    "_field_type": ["glob:_FIELD", "glob:_FIELD", "glob:_FIELD_INITVAR", "glob:_FIELD_CLASSVAR", "o3", "!V", "!S"],
}


def enumdc_dfgen(rng):
    op = rng.choice(os.environ["ENUMDC_DF_OP"].split(",") if os.environ.get("ENUMDC_DF_OP") else
                    ["field", "field_init", "init_fn", "init_fn", "get_type", "get_field", "get_field", "doc", "asdict",
                     "asdict_inner", "asdict_inner", "astuple", "astuple_inner", "astuple_inner", "replace", "replace"])
    vals, heap = dict(enumdc_DF_BASE), []
    kinds = ["object"] * 6
    case = {"fn": "enumdc.df_" + op}
    o = lambda: "o%d" % rng.randrange(6)  # noqa: E731
    if op == "field":
        heap = [["dict", [["str:k", "int:2"]]]]
        dom = {"default": ["int:3", "o2", "glob:MISSING", "None"], "default_factory": ["o3", "glob:list", "glob:MISSING", "None"],
               "metadata": ["n0", "None"], "kw_only": ["True", "False", "glob:MISSING"], "doc": ["str:d", "None"]}
        case["kw"] = [[k, rng.choice(dom.get(k, ["True", "False", "o2", "None"]))] for k in
                      ["default", "default_factory", "init", "repr", "hash", "compare", "metadata", "kw_only", "doc"]
                      if rng.random() < (.4 if k.startswith("default") else .5)]
        rng.shuffle(case["kw"])
        args = []
    elif op in ("field_init", "init_fn"):
        flag = lambda: rng.choice(["True", "False", "False", "o2"])  # noqa: E731
        if op == "field_init":
            heap = [["dict", []]]
            args = [o(), flag(), rng.choice(["n0", "n0", "o3"]), rng.choice(["self", "__dataclass_self__"]), flag()]
        else:
            fs = ["o%d" % i for i in rng.sample(range(6), rng.choice([0, 1, 1, 2, 2, 3]))]
            kwo = [f for f in fs if rng.random() < .3]
            case.update(fields=fs, std=[f for f in fs if f not in kwo], kwo=kwo)
            args = [flag(), rng.choice(["True", "False"]), "self", "o4", flag()]
            vals["add_fn"] = ["o3", "o3", "o2", "!A", "None"]
            if rng.random() < .7:
                vals.update({k: [x for x in vals[k] if x[0] != "!"] for k in ("name", "default", "default_factory", "init",
                                                                             "_field_type", "truth", "repr", "format")})
                vals["name"] = ["str:x", "str:y", "str:zz", "o2"]
                vals["_field_type"] = vals["_field_type"][:4]
    elif op == "get_type":
        vals["get"] = ["o2", "o3", "o4", "None", "!A", "!V", "!K", "glob:int"]
        vals["__module__"] = ["str:m", "None", "o3", "!A", "!V"]
        vals["modules"] = ["o3", "o2", "o3", "None", "!V", "!A", "glob:int"]
        ann = "".join(rng.choice(["a", "ab", "\u00e9", "1", "_", " ", ".", ".", ".", "[", "\u00a0", "\t", "x.y", "\u00b2", "\u0661",
                                  "\x1c", "\u2028", "-", "x . y", "\u6f22"]) for _ in range(rng.randrange(0, 8)))
        args = ["str:" + ann if rng.random() < .95 else rng.choice(["o3", "int:5"]), rng.choice(["c2", "o2"])]
    elif op == "get_field":
        fslots = {"name": "None", "type": "None", "default": rng.choice(["glob:MISSING", "int:3", "n0", "n1", "o2"]),
                  "default_factory": rng.choice(["glob:MISSING", "glob:MISSING", "glob:MISSING", "o3"]), "init": "True", "repr": "True",
                  "hash": "None", "compare": "True", "metadata": "glob:_EMPTY_METADATA",
                  "kw_only": rng.choice(["glob:MISSING", "glob:MISSING", "True"]), "doc": "None", "_field_type": "None"}
        heap = [["list", []], ["dict", []], ["field", [[k, v] for k, v in fslots.items()]]]
        hit = rng.random()
        vals["x"] = ["n2", "int:3", "!A", "o2", "n0", "n1", "o4", "!V", "glob:MISSING"]
        vals["get"] = ["glob:int", "o3", "None", "!A", "!V", "glob:InitVar"]
        vals["__module__"] = ["str:m", "!V"]
        vals["modules"] = ["o3", "o3", "None", "!V"]
        vals["modules:str:typing"] = ["o4", "o4", "None", "!V"]
        vals["ClassVar"] = ["glob:int", "!V", "o5"] if hit < .4 else ["o5", "o5", "o5", "!V"]
        vals["get_origin"] = ["o2", "o2", "!V", "o1"]
        vals["call"] = ["o3", "glob:int", "o5", "!V"]
        vals["truth"] = ["True", "True", "False", "!V"]
        vals["kw_only"] = ["glob:MISSING", "True", "!V"]
        vals["__hash__"] = ["o2", "None", "!V", "None"]
        vals["__class__"] = ["glob:int", "glob:Field", "glob:MemberDescriptorType", "glob:list", "o3", "glob:str", "!A", "!V", "glob:Field"]
        args = [rng.choice(["c0", "o0"]), "str:x", rng.choice(["glob:int", "glob:int", "glob:InitVar", "glob:InitVarInst", "o3",
                                                              "str:a.b[int]", "str:a", "str:[", "None"]),
                rng.choice(["True", "False", "o2"])]
    elif op == "doc":
        vals.update({"__name__": ["str:C", "str:C", "o3", "int:5", "!V", "!A"], "signature": ["o3", "o3", "o3", "o1", "!T", "!V", "!A"],
                     "call": ["o2", "o2", "str:(a: int) -> None", "!T", "!V", "!U", "!A", "!K", "!S"],
                     "str": ["str:(x: int, y: int = 3) -> None", "str:(f: g -> None = 1) -> None", "str: -> -> NoneNone", "str:", "!V",
                             "!T", "!U", "!A"]})
        args = [rng.choice(["c2", "o2"])]
    elif op == "replace":
        fs = ["o%d" % i for i in rng.sample(range(1, 6), rng.choice([0, 1, 2, 2, 3]))]
        heap = [["dict", [["str:" + k, rng.choice(["int:4", "o3"])] for k in rng.sample(["x", "y", "zz", "w"], rng.choice([0, 1, 1, 2]))]],
                ["dict", [["str:f%d" % i, f] for i, f in enumerate(fs)]], ["list", []]]
        vals["__dataclass_fields__"] = ["n1"] * 8 + ["!A", "!V", "o4"]
        vals["name"] = ["str:x", "str:y", "str:zz", "str:x", "str:y", "o2", "int:5", "!V", "n2"][:rng.choice([4, 9])]
        vals["__class__"] = ["c2", "o2", "o1", "int:3", "!V", "c0"]
        vals["_field_type"] = vals["_field_type"][:rng.choice([4, 7])]
        vals["default"] = ["glob:MISSING", "int:3", "o2", "!V"]
        args = ["o0", "n0"]
    else:
        names = {"object": 2, "list": 2, "tuple": 3, "dict": 3, "frozendict": 1}
        kinds = [rng.choice([k for k, n in names.items() for _ in range(n)]) for _ in range(6)]
        leaf = lambda: rng.choice(["int:3", "str:s", "None", "True", "int:4", o(), "glob:int"])  # noqa: E731
        heap = [["dict", [["str:f%d" % i, "o%d" % i] for i in rng.sample(range(6), rng.choice([0, 1, 2, 2, 3]))]]]
        for i in range(1, 6):
            it = lambda: "n%d" % rng.randrange(1, i) if i > 1 and rng.random() < .4 else leaf()  # noqa: E731
            k = rng.choice(["list", "tuple", "dict"]) if i != 4 else "tuple"
            n = rng.choice([0, 1, 2, 3]) if i != 4 else rng.choice([2, 2, 2, 2, 1, 3])
            if k == "dict":
                ks = [x for x in ("n%d" % j for j in range(1, i)) if heap[int(x[1:])][0] == "tuple" and enumdc_df_flat(heap, x)]
                heap.append(["dict", [[c, it()] for c in rng.sample(["str:a", "str:b", "int:3", "int:7"] + ks[:1] + ["o4"], n)]])
            else:
                heap.append([k, [it() for _ in range(n)]])
        n = lambda: "n%d" % rng.randrange(1, 6)  # noqa: E731
        vals["__dataclass_fields__"] = (["!A"] * 3 + ["n0"] * rng.choice([1, 4, 12]) + ["!V", "o4"])[:rng.choice([9, 40])]
        vals["_field_type"] = ["glob:_FIELD"] * 4 + ["glob:_FIELD_CLASSVAR", "o3", "!V", "!S"]
        vals["get"] = ["int:3", o(), n(), n(), "str:s", "!V", "!S"]
        vals["name"] = ["str:x", "str:y", "str:zz", "str:x", "str:y", "int:5", "!V", "o2"][:rng.choice([5, 8])]
        vals["items"] = ["o2", "o3", "o0", "!V"]
        vals["call"] = ["o3", n(), "int:9", o(), "n4", "!V", "!S"]
        vals["next"] = ["stop", "n4", "n4", "int:3", o(), n(), "str:ab", "!V"]
        vals["default_factory"] = ["!A", "!A", "o2", "None", "!V"]
        vals["_fields"] = ["!A", "n1", "!V", "None"]
        vals["__class__"] = ["o2", "glob:tuple", "glob:list", "glob:dict", "glob:frozendict", "!A", "!V", "glob:int"]
        first = n() if rng.random() < .4 and "inner" in op else o()
        fac = ["glob:dict", "glob:dict", "o2", "c3", "glob:list"] if "asdict" in op else ["glob:tuple", "glob:tuple", "o2", "c3", "glob:list"]
        args = [first, rng.choice(fac + ([] if "inner" in op else [""] * 3))]
    if rng.random() < .3:
        vals = {k: [x for x in v if x[0] != "!"] or v for k, v in vals.items()}
    vals.update({"kind:o%d" % i: [k] for i, k in enumerate(kinds)})
    hot = rng.choice([.4, .8, 1])
    case.update(args=args, heap=heap, vals=[[k, v] for k, v in vals.items()],
                tape=[rng.randrange(0, 60) if rng.random() < hot else 0 for _ in range(rng.randrange(0, 45))])
    return case


def enumdc_df_flat(heap, x):
    """A tuple that can be a key: no list or dict inside."""
    return not x.startswith("n") or heap[int(x[1:])][0] == "tuple" and all(enumdc_df_flat(heap, y) for y in heap[int(x[1:])][1])


def enumdc_gen(rng):
    if rng.random() < float(os.environ.get("ENUMDC_DF", ".08")):
        return enumdc_dfgen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_DM", ".02")):
        return enumdc_dmgen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_DZ", ".02")):
        return enumdc_dzgen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_DP", ".04")):
        return enumdc_dpgen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_D1", ".06")):
        return enumdc_d1gen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_E5", ".06")):
        return enumdc_e5gen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_E4", ".08")):
        return enumdc_e4gen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_E3", ".1")):
        return enumdc_e3gen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_E2", ".15")):
        return enumdc_e2gen(rng)
    if rng.random() < float(os.environ.get("ENUMDC_EM", ".25")):
        return enumdc_emgen(rng)
    if rng.random() < .03:
        return enumdc_gboundrepr(rng)
    r0 = rng.randrange(0, 52)
    if r0 >= 40:
        return enumdc_ehgen_case(rng)
    if r0 >= 33:
        return enumdc_gmisc(rng)
    if r0 >= 25:
        if r0 <= 26 and rng.random() < .6:
            return enumdc_gdcmro(rng)
        return enumdc_gdc(rng)
    if r0 <= 8:
        return enumdc_gclass(rng)
    if r0 == 9:
        return enumdc_gverify(rng)
    if r0 == 10:
        return enumdc_gupdate(rng)
    if r0 == 11:
        return enumdc_gcreate(rng)
    if r0 == 12:
        return {"fn": "enumdc.ec_scan",
                "bases": [rng.choice(["absent", "prop", "descr", "plain"]) for _ in range(rng.randrange(0, 5))]}
    if r0 == 13:
        return {"fn": "enumdc.ec_progress"} if rng.random() < .5 else {"fn": "enumdc.ec_verify_other"}
    if r0 <= 17:
        return enumdc_gflag(rng)
    r = rng.randrange(0, 12)
    if r <= 5:
        v = rng.randrange(-12, 20)
        w = rng.randrange(0, 16)
        base = {"members": rng.choice(enumdc_DEFS),
                "boundary": rng.choice(["strict", "conform", "eject", "keep"]), "v": v, "w": w,
                "numrepr": enumdc_gnumrepr(rng)}
        return {"fn": "enumdc." + ["flag_call", "flag_call", "flag_or", "flag_and", "flag_xor",
                                   "flag_invert"][r], **base}
    if r == 6:
        return {"fn": "enumdc.flag_iter", "members": rng.choice(enumdc_DEFS),
                "boundary": rng.choice(["strict", "conform", "keep"]), "v": rng.randrange(0, 16)}
    if r == 7:
        return {"fn": "enumdc.names", "s": rng.choice(["__a__", "_a_", "__", "___", "____", "_____",
                                                       "__a_", "_a__", "a", "", "_", "__ab__",
                                                       "_F__x", "_F__x__", "_F__x_", "_F__"])}
    if r == 8:
        n = rng.randrange(0, 40)
        return {"fn": "enumdc.bits", "n": n, "last": [rng.randrange(1, 9) for _ in range(rng.randrange(1, 4))],
                "count": rng.randrange(0, 3)}
    if r == 9:
        return {"fn": "enumdc.hash_action", "u": rng.random() < .5, "e": rng.random() < .5,
                "f": rng.random() < .5, "h": rng.random() < .5}
    fs = []
    for name in rng.sample(["a", "b", "c", "d"], rng.randrange(0, 5)):
        fs.append({"name": name, "default": rng.random() < .4, "init": rng.random() < .8,
                   "kw": rng.random() < .3})
    if r == 10:
        return {"fn": "enumdc.dc_init", "fields": fs}
    keep = [f for f in fs if f["init"]]
    return {"fn": "enumdc.dc_replace", "fields": fs,
            "changes": [f["name"] for f in rng.sample(fs, rng.randrange(0, len(fs) + 1))]}


def enumdc_make(fs):
    spec = []
    for f in fs:
        kw = {"init": f["init"], "kw_only": f["kw"]}
        if f["default"]:
            kw["default"] = 0
        spec.append((f["name"], int, enumdc_dc.field(**kw)))
    return enumdc_dc.make_dataclass("D", spec)


def enumdc_hash(case):
    u, e, f, h = case["u"], case["e"], case["f"], case["h"]
    ns = {"__hash__": (lambda s: 5)} if h else {}
    C = type("C", (), {"__annotations__": {"x": int}, **ns})
    try:
        D = enumdc_dc.dataclass(unsafe_hash=u, eq=e, frozen=f)(C)
    except TypeError:
        return {"ok": "exception"}
    v = D.__dict__.get("__hash__", "absent")
    if h:
        if v is ns["__hash__"]:
            return {"ok": "none"}
        return {"ok": "add"}
    if "__hash__" not in C.__dict__ or v == "absent":
        return {"ok": "none"}
    if v is None:
        return {"ok": "setNone" if e else "none"}
    return {"ok": "add"}


class enumdc_Descr:
    def __init__(self, i):
        self.i = i

    def __get__(self, obj, owner=None):
        return self


enumdc_ROBJS = {}
enumdc_INNERS = {}


def enumdc_dec(v, cls="C"):
    k = v[0]
    if k == "robj":
        return enumdc_ROBJS.setdefault((v[1], v[2]), enumdc_RObj(v[1], v[2]))
    if k == "int" or k == "str":
        return v[1]
    if k == "obj":
        return enumdc_OBJ[v[1]]
    if k == "list":
        return [v[1]]
    if k == "auto":
        return enumdc_enum.auto() if v[1] is None else enumdc_enum.auto(v[1])
    if k == "tup":
        return tuple(enumdc_dec(x, cls) for x in v[1])
    if k == "member":
        return enumdc_enum.member(enumdc_dec(v[1], cls))
    if k == "nonmember":
        return enumdc_enum.nonmember(enumdc_dec(v[1], cls))
    if k == "descr":
        return enumdc_Descr(v[1])
    if k == "inner":
        # one class per id, as the model's `.inner i` values are equal exactly when their ids are
        return enumdc_INNERS.setdefault((str(cls), v[1]),
                                        type("Inner", (), {"__qualname__": str(cls) + ".Inner", "i": v[1]}))
    if k == "names":
        return list(v[1])
    if k == "gen":
        g = v[1]
        if g[0] == "enum":
            return enumdc_enum.Enum._generate_next_value_
        if g[0] == "flag":
            return enumdc_enum.Flag._generate_next_value_
        if g[0] == "strEnum":
            return enumdc_enum.StrEnum._generate_next_value_
        if g[0] == "const":
            return lambda *a: enumdc_dec(g[1])

        def raiser(*a):
            raise {"ValueError": ValueError}[g[1]](g[2])
        return raiser
    raise ValueError(k)


def enumdc_enc(x):
    if isinstance(x, bool):
        raise ValueError(x)
    if isinstance(x, int):
        return ["int", x]
    if isinstance(x, str):
        return ["str", x]
    if isinstance(x, tuple):
        return ["tup", [enumdc_enc(i) for i in x]]
    if isinstance(x, list):
        if x and all(isinstance(i, int) for i in x):
            return ["list", x[0]]
        return ["names", list(x)]
    if isinstance(x, enumdc_Descr):
        return ["descr", x.i]
    if isinstance(x, enumdc_RObj):
        return ["robj", x.i]
    if isinstance(x, (enumdc_enum.nonmember, enumdc_enum.member)):
        return None
    if isinstance(x, enumdc_enum.auto):
        return ["auto"]
    if isinstance(x, type) and hasattr(x, "i"):
        return ["inner", x.i]
    if x in enumdc_OBJ:
        return ["obj", enumdc_OBJ.index(x)]
    if callable(x) or isinstance(x, staticmethod):
        return ["gen"]
    raise ValueError(x)


def enumdc_summary(C):
    flag = issubclass(C, enumdc_enum.Flag)
    return [list(C._member_names_),
            [[n, m._name_, enumdc_enc(m._value_)] for n, m in C._member_map_.items()],
            [[enumdc_enc(k), m._name_] for k, m in C._value2member_map_.items()],
            [enumdc_enc(v) for v in C._hashable_values_], [enumdc_enc(v) for v in C._unhashable_values_],
            [[k if isinstance(k, str) else "?", [enumdc_enc(x) for x in l]]
             for k, l in C._unhashable_values_map_.items()],
            [C._flag_mask_, C._singles_mask_, C._all_bits_] if flag else None]


enumdc_BASE = {"plain": enumdc_enum.Enum, "flag": enumdc_enum.Flag, "strEnum": enumdc_enum.StrEnum}


def enumdc_build(case):
    base = enumdc_BASE[case["kind"]]
    op = case["op"]
    ns = enumdc_enum.EnumType.__prepare__("C", (base,))
    if op[0] == "call":
        miss = op[3]

        def _missing_(cls, value):
            if miss[0] == "none":
                return None
            if miss[0] == "other":
                return 42
            if miss[0] == "otherbad":
                return enumdc_RObj("LookupError", 9)
            if miss[0] == "bexc":
                raise enumdc_BExc("b")
            if miss[0] == "member":
                return cls[miss[1]]
            raise {"KeyError": KeyError, "ValueError": ValueError}[miss[1]](miss[2])
        ns["_missing_"] = classmethod(_missing_)
    if case.get("badrepr") == "ok":
        def __repr__(self):
            return "ok"
        ns["__repr__"] = __repr__
    elif case.get("badrepr") == "bad":
        def __repr__(self):
            return 5
        ns["__repr__"] = __repr__
    elif case.get("badrepr"):
        def __repr__(self):
            raise LookupError
        ns["__repr__"] = __repr__
    for k, v in case["body"]:
        ns[k] = enumdc_dec(v)
    return enumdc_enum.EnumType("C", (base,), ns)


def enumdc_class(case):
    op = case["op"]
    k = op[0]

    def go():
        C = enumdc_build(case)
        if k == "summary":
            return enumdc_summary(C)
        if k == "call":
            if op[2] and not C._member_map_:
                return "functional"
            return C(enumdc_dec(op[1]), *[enumdc_dec(x) for x in op[2]])._name_
        if k == "callself":
            return C(C[op[1]])._name_
        if k == "contains":
            return enumdc_dec(op[1]) in C
        if k == "getitem":
            return C[op[1]]._name_
        if k == "iter":
            return [[m._name_ for m in C], [m._name_ for m in reversed(C)], len(C)]
        if k == "setattr":
            setattr(C, op[1], 1)
            return None
        if k == "delattr":
            delattr(C, op[1])
            return None
        if k == "alias":
            C[op[1]]._add_alias_(op[2])
            return enumdc_summary(C)
        if k == "valias":
            C[op[1]]._add_value_alias_(enumdc_dec(op[2]))
            return enumdc_summary(C)
        if k == "valias_call":
            C[op[1]]._add_value_alias_(enumdc_dec(op[2]))
            return C(enumdc_dec(op[2]))._name_
        if k == "unique":
            enumdc_enum.unique(C)
            return None
        checks = [{"unique": enumdc_enum.UNIQUE, "continuous": enumdc_enum.CONTINUOUS,
                   "named": enumdc_enum.NAMED_FLAGS}[k] for k in op[1]]
        enumdc_enum.verify(*checks)(C)
        return None
    try:
        return py_result(go)
    except enumdc_BExc as e:
        return {"exc": "BExc", "msg": str(e)}


def enumdc_update(case):
    def go():
        d = enumdc_enum.EnumDict(case["cls"])
        if case["gen"]:
            d._generate_next_value = enumdc_enum.Enum._generate_next_value_
        items = [(k, enumdc_dec(v, case["cls"])) for k, v in case["members"]]
        more = {k: enumdc_dec(v, case["cls"]) for k, v in case["more"]}
        d.update(dict(items) if case["mapping"] else items, **more)
        return [[[k, enumdc_enc(v)] for k, v in d.items()], d.member_names,
                [enumdc_enc(v) for v in d._last_values]]
    return py_result(go)


def enumdc_create(case):
    def go():
        base = enumdc_BASE[case["kind"]]
        kind, v = case["names"]
        names = [(k, enumdc_dec(x)) for k, x in v] if kind == "pairs" else v
        return enumdc_summary(base("C", names, start=case["start"]))
    return py_result(go)


def enumdc_scan(case):
    def go():
        mix = []
        for b in case["bases"]:
            ns = {"prop": {"P": enumdc_enum.property(lambda s: 1)}, "descr": {"P": enumdc_Descr(0)}, "plain": {"P": 5},
                  "absent": {}}[b]
            mix.append(type("M", (), ns))
        bases = tuple(mix) + (enumdc_enum.Enum,)
        ns = enumdc_enum.EnumType.__prepare__("E", bases)
        ns["A"] = 1
        E = enumdc_enum.EnumType("E", bases, ns)
        E.A._add_alias_("P")
        d = E.__dict__["P"]
        if isinstance(d, enumdc_enum.property):
            return [True, d._attr_type, E.__mro__[1:].index(d._cls_type)]
        return [False]
    return py_result(go)


def enumdc_new_in_progress():
    class E(enumdc_enum.Enum):
        def __new__(cls, v):
            return super().__new__(cls, v)
        A = 1
    return E.A._name_


def enumdc_flag(case):
    base = enumdc_enum.IntFlag if case["mixin"] else enumdc_enum.Flag
    members = [tuple(m) for m in case["members"]]
    F = enumdc_hooks(base("F", members + [("NONE", None)] if case["self_none"] or case["other"][0] == "none"
                          else members, boundary=enumdc_BOUND[case["boundary"]]), case)
    op = case["op"]
    okind, ov = case["other"]

    def go():
        if op == "class_in":
            return (ov if okind != "other" else "x") in F
        self = F.NONE if case["self_none"] else F(case["v"])
        if not isinstance(self, F):
            return "skip"
        if op in ("or", "and", "xor", "in"):
            if okind == "other":
                other = "x"
            elif okind == "mixin":
                other = ov
            elif okind == "none":
                other = F.NONE
            else:
                other = F(ov)
                if not isinstance(other, F):
                    return "skip"
            if op == "in":
                if case["self_none"]:
                    return "skip"
                return F.__contains__(self, other)
            r = {"or": F.__or__, "and": F.__and__, "xor": F.__xor__}[op](self, other)
            if r is NotImplemented:
                return "NotImplemented"
            return enumdc_out(r, F)
        if op == "invert":
            a = ~self
            return [enumdc_out(a, F), (~self) is a]
        if case["self_none"]:
            return "skip"
        return bool(self)
    return py_result(go)


def enumdc_fld(f):
    kw = {"init": f["init"], "repr": f["repr"], "hash": f["hash"], "compare": f["compare"]}
    if f["kw"] is not None:
        kw["kw_only"] = f["kw"]
    if f["default"] is not None:
        kw["default"] = [f["default"]] if f["unhash"] else f["default"]
    if f["factory"] is not None:
        v = f["factory"]
        kw["default_factory"] = lambda: v
    return enumdc_dc.field(**kw)


def enumdc_ann(kind):
    import typing
    return {"plain": int, "classvar": typing.ClassVar[int], "initvar": enumdc_dc.InitVar[int],
            "kw": enumdc_dc.KW_ONLY}[kind]


def enumdc_user(*a, **k):
    return None


enumdc_user.user = True


def enumdc_mkbase(b):
    ns = {"__annotations__": {f["name"]: enumdc_ann(f["kind"]) for f in b["fields"]}}
    for f in b["fields"]:
        ns[f["name"]] = enumdc_fld(f)
    return enumdc_dc.dataclass(frozen=b["frozen"])(type("B", (), ns))


def enumdc_plain(x):
    return x[0] if isinstance(x, list) else x


def enumdc_obj(C, o, seen):
    post = seen.get("post")
    return [[enumdc_plain(getattr(o, f.name, "unset")) for f in enumdc_dc.fields(C)],
            None if post is None else [enumdc_plain(x) for x in post]]


def enumdc_dcclass(case):
    op = case["op"]
    p = case["params"]
    seen = {}

    def go():
        bases = tuple(enumdc_mkbase(b) for b in reversed(case["bases"]))
        anns = {}
        ns = {}
        for a in case["anns"]:
            anns[a["name"]] = enumdc_ann(a["kind"])
            at = a["attr"]
            if at[0] == "value":
                ns[a["name"]] = [at[1]] if at[2] else at[1]
            elif at[0] == "field":
                ns[a["name"]] = enumdc_fld(at[1])
        ns["__annotations__"] = anns
        if case["stray"]:
            ns[case["stray"]] = enumdc_dc.field()
        for n in case["defined"]:
            ns[n] = () if n == "__match_args__" else enumdc_user
        if case["hash"] is True:
            ns["__hash__"] = enumdc_user
        elif case["hash"] is False:
            ns["__hash__"] = None
        if case["has_slots"]:
            ns["__slots__"] = ()
        if case["post"]:
            def __post_init__(self, *a):
                seen["post"] = list(a)
            ns["__post_init__"] = __post_init__
        C = enumdc_dc.dataclass(**p)(type("C", bases, ns))
        if op[0] == "info":
            sig = []
            kwl = []
            if p["init"] or "__init__" in case["defined"]:
                pass
            fl = list(C.__dataclass_fields__.values())
            kinds = {enumdc_dc._FIELD: "plain", enumdc_dc._FIELD_CLASSVAR: "classVar",
                     enumdc_dc._FIELD_INITVAR: "initVar"}
            has = lambda f: f.default is not enumdc_dc.MISSING or f.default_factory is not enumdc_dc.MISSING
            all_ = [f for f in fl if f._field_type is not enumdc_dc._FIELD_CLASSVAR]
            std, kwo = enumdc_dc._fields_in_init_order(all_)
            hash_ = C.__dict__.get("__hash__", "absent")
            state = hash_ if hash_ == "absent" else ("None" if hash_ is None else
                                                     ("user" if hash_ is enumdc_user else "gen"))
            names = ["__init__", "__repr__", "__eq__", "__lt__", "__le__", "__gt__", "__ge__", "__setattr__",
                     "__delattr__"]
            gen = [n for n in names if n in C.__dict__ and C.__dict__[n] is not enumdc_user]
            return [[[f.name, "PyLean.CoreLibs.EnumDC.FKind." + kinds[f._field_type],
                      None if f.kw_only is enumdc_dc.MISSING else f.kw_only,
                      None if f.default is enumdc_dc.MISSING else enumdc_plain(f.default),
                      f.default_factory is not enumdc_dc.MISSING] for f in fl],
                    [[f.name, has(f)] for f in std], [[f.name, has(f)] for f in kwo],
                    None if "__match_args__" in case["defined"] or not p["match_args"]
                    else list(C.__match_args__), state, gen]
        o = C(*op[1], **dict(op[2]))
        if op[0] == "init":
            return enumdc_obj(C, o, seen)
        return enumdc_obj(C, enumdc_dc.replace(o, **dict(op[3])), seen)
    return py_result(go)


class enumdc_Cp:
    def __init__(self, n):
        self.n = n

    def __eq__(self, o):
        return isinstance(o, enumdc_Cp) and self.n == o.n

    def __hash__(self):
        return hash(("cp", self.n))


class enumdc_L(list):
    pass


class enumdc_T(tuple):
    pass


class enumdc_D(dict):
    pass


enumdc_INST = {}
enumdc_NT = {}


def enumdc_dv(v):
    k = v[0]
    if k == "atom" or k == "str":
        return v[1]
    if k == "copied":
        return enumdc_Cp(v[1])
    if k == "unhash":
        return {v[1]}
    if k in ("list", "tuple", "named", "listSub", "tupleSub"):
        l = [enumdc_dv(x) for x in v[1]]
        if k == "list":
            return l
        if k == "tuple":
            return tuple(l)
        if k == "listSub":
            return enumdc_L(l)
        if k == "tupleSub":
            return enumdc_T(l)
        n = len(l)
        if n not in enumdc_NT:
            enumdc_NT[n] = enumdc_collections.namedtuple("N", ["f%d" % i for i in range(n)])
        return enumdc_NT[n](*l)
    if k == "inst":
        key = tuple(v[1])
        if key not in enumdc_INST:
            enumdc_INST[key] = enumdc_dc.make_dataclass("I", list(key), frozen=True)
        return enumdc_INST[key](*[enumdc_dv(x) for x in v[2]])
    pairs = [(enumdc_dv(a), enumdc_dv(b)) for a, b in zip(v[1], v[2])]
    if k == "dict":
        return dict(pairs)
    if k == "dictSub":
        return enumdc_D(pairs)
    if k == "frozenDict":
        return frozendict(pairs)
    if k == "defaultDict":
        return enumdc_collections.defaultdict(int, pairs)
    return enumdc_collections.Counter(dict(pairs))


def enumdc_dvenc(x):
    enc = enumdc_dvenc
    if isinstance(x, int):
        return ["atom", x]
    if isinstance(x, str):
        return ["str", x]
    if isinstance(x, enumdc_Cp):
        return ["copied", x.n]
    if isinstance(x, set):
        return ["unhash", next(iter(x))]
    if isinstance(x, enumdc_L):
        return ["listSub", [enc(i) for i in x]]
    if isinstance(x, list):
        return ["list", [enc(i) for i in x]]
    if isinstance(x, enumdc_T):
        return ["tupleSub", [enc(i) for i in x]]
    if isinstance(x, tuple) and hasattr(x, "_fields"):
        return ["named", [enc(i) for i in x]]
    if isinstance(x, tuple):
        return ["tuple", [enc(i) for i in x]]
    name = ("counter" if isinstance(x, enumdc_collections.Counter) else
            "defaultDict" if isinstance(x, enumdc_collections.defaultdict) else
            "dictSub" if isinstance(x, enumdc_D) else
            "frozenDict" if isinstance(x, frozendict) else "dict")
    return [name, [enc(k) for k in x.keys()], [enc(v) for v in x.values()]]


class enumdc_Boom(BaseException):
    pass


class enumdc_Node:
    def __init__(self, **kw):
        self.__dict__.update(kw)


class enumdc_Bad:
    def __getattr__(self, name):
        raise ValueError("get")


class enumdc_BoomAttr:
    def __getattr__(self, name):
        raise enumdc_Boom("get")


enumdc_LEAF = enumdc_Node(tag="a.b.c")
enumdc_MID = enumdc_Node(tag="a.b", c=enumdc_LEAF)
enumdc_TOP = enumdc_Node(tag="a", b=enumdc_MID)
enumdc_ANNMOD = enumdc_types.ModuleType("enumdc_annmod")
enumdc_ANNMOD.a, enumdc_ANNMOD.bad, enumdc_ANNMOD.boom = enumdc_TOP, enumdc_Bad(), enumdc_BoomAttr()
enumdc_sys.modules["enumdc_annmod"] = enumdc_ANNMOD


def enumdc_annotation(case):
    class K:
        pass
    K.__module__ = "enumdc_annmod"
    try:
        r = enumdc_dc._get_type_from_annotation(case["s"], K)
    except enumdc_Boom as e:
        return {"exc": "Boom", "msg": str(e)}
    tag = {id(enumdc_ANNMOD.bad): "bad", id(enumdc_ANNMOD.boom): "boom"}.get(id(r))
    return {"ok": None if r is None else (tag or r.tag)}


def enumdc_doc(case):
    import inspect
    name, sig = case["name"], case["sig"]

    class Meta(type):
        def __setattr__(cls, k, v):
            if case["setfail"]:
                raise AttributeError("set")
            type.__setattr__(cls, k, v)
    K = Meta(name, (), {})

    def signature(c, annotation_format=None):
        if sig == "typeerror":
            raise TypeError("sig")
        if sig == "valueerror":
            raise ValueError("sig")
        if sig == "keyerror":
            raise KeyError("sig")
        return sig
    saved = inspect.signature
    inspect.signature = signature
    try:
        return py_result(lambda: enumdc_dc._auto_docstring.__get__(None, K))
    finally:
        inspect.signature = saved


def enumdc_dcmisc(case, fn):
    if fn == "dc_annotation":
        return enumdc_annotation(case)
    if fn == "dc_doc":
        return enumdc_doc(case)

    def go():
        if fn == "dc_hash":
            fs = case["fields"]
            for f in fs:
                f["default"] = None
                f["factory"] = None
                f["unhash"] = False
            ns = {"__annotations__": {f["name"]: int for f in fs}}
            C = enumdc_dc.make_dataclass("H", [(f["name"], int, enumdc_dc.field(hash=f["hash"], compare=f["compare"]))
                                               for f in fs], unsafe_hash=True)
            vals = {f["name"]: 1000 + i for i, f in enumerate(fs)}
            h = hash(C(*vals.values()))
            names = [f["name"] for f in fs]
            for m in range(2 ** len(names)):
                sub = [n for i, n in enumerate(names) if m >> i & 1]
                if hash(tuple(vals[n] for n in sub)) == h:
                    return sub
            return "none"
        if fn == "dc_eq":
            terms = case["terms"]

            class E:
                def __init__(self, t):
                    self.t = t

                def __eq__(self, o):
                    if self.t == "raise":
                        raise ValueError("eq")
                    return 1 if self.t == "t" else 0
            names = ["f%d" % i for i in range(len(terms))]
            C = enumdc_dc.make_dataclass("Q", names)
            a = C(*[E(t) for t in terms])
            if case["same"]:
                return int(C.__eq__(a, a))
            b = C(*[E(t) for t in terms]) if case["same_class"] else 3
            r = C.__eq__(a, b)
            return "NotImplemented" if r is NotImplemented else int(r)
        if fn == "dc_order":
            names = ["f%d" % i for i in range(len(case["a"]))]
            C = enumdc_dc.make_dataclass("O", names, order=True)
            a = C(*case["a"])
            b = C(*case["b"]) if case["same_class"] else 3
            r = getattr(C, "__%s__" % case["op"])(a, b)
            return "NotImplemented" if r is NotImplemented else r
        if fn == "dc_frozen":
            C = enumdc_dc.make_dataclass("F", case["fields"], frozen=True)
            G = C if case["exact"] else type("G", (C,), {})
            o = G(*[1 for _ in case["fields"]])
            n = case["name"]
            if case["del"]:
                if not case["exact"] and n not in case["fields"]:
                    object.__setattr__(o, n, 1)
                delattr(o, n)
            else:
                setattr(o, n, 1)
            return None
        if fn == "dc_make":
            items = []
            for i in case["items"]:
                if i[0] == "name":
                    items.append(i[1])
                elif i[0] == "named":
                    items.append((i[1], int))
                elif i[0] == "notStr":
                    items.append((1, int))
                else:
                    items.append(("a", int, enumdc_dc.field(), 1))
            return [f.name for f in enumdc_dc.fields(enumdc_dc.make_dataclass("X", items))]
        o = enumdc_dv(case["v"])
        if fn == "dc_asdict":
            fact = {"dict": dict, "dictLike": lambda p: dict(p), "list": list}[case["fact"]]
            return enumdc_dvenc(enumdc_dc.asdict(o, dict_factory=fact))
        return enumdc_dvenc(enumdc_dc.astuple(o, tuple_factory={"tuple": tuple, "list": list}[case["fact"]]))
    return py_result(go)


class enumdc_KSub(KeyError):
    pass


class enumdc_TSub(TypeError):
    pass


class enumdc_KT(KeyError, TypeError):
    pass


class enumdc_BExc(BaseException):
    pass


enumdc_KSub.__name__ = enumdc_KSub.__qualname__ = "KSub"
enumdc_TSub.__name__ = enumdc_TSub.__qualname__ = "TSub"
enumdc_KT.__name__ = enumdc_KT.__qualname__ = "KT"
enumdc_BExc.__name__ = enumdc_BExc.__qualname__ = "BExc"
enumdc_EXC = {"KeyError": KeyError, "TypeError": TypeError, "ValueError": ValueError, "RuntimeError": RuntimeError,
              "KSub": enumdc_KSub, "TSub": enumdc_TSub, "KT": enumdc_KT, "LookupError": LookupError}


class enumdc_M(int):
    """A mixin whose own call raises: BExc for 'b', ValueError for a non-int; a subclass gets int 7 without _value_."""

    def __new__(cls, v):
        if cls is enumdc_M:
            if isinstance(v, str) and v == "b":
                raise enumdc_BExc("b")
            if type(v) is int:
                return int.__new__(enumdc_M, v)
            raise ValueError("v")
        return int.__new__(cls, 7)


class enumdc_K:
    """A member value whose __hash__ and __eq__ raise on request: `he` and `ee` name the exception class."""
    __slots__ = ("k", "he", "ee", "i")

    def __init__(self, k, he, ee, i):
        self.k, self.he, self.ee, self.i = k, he, ee, i

    def __hash__(self):
        if self.he:
            raise enumdc_EXC[self.he]("hash")
        return hash(self.k)

    def __eq__(self, o):
        if self.ee:
            raise enumdc_EXC[self.ee]("eq")
        if isinstance(o, enumdc_K):
            return o.k == self.k
        if isinstance(o, int):
            return o == self.k
        return NotImplemented

    def __lt__(self, o):
        if isinstance(o, enumdc_K):
            return self.k < o.k
        if isinstance(o, int):
            return self.k < o
        return NotImplemented

    def __gt__(self, o):
        if isinstance(o, enumdc_K):
            return self.k > o.k
        if isinstance(o, int):
            return self.k > o
        return NotImplemented

    def __repr__(self):
        return "K(%d)" % self.k

enumdc_K.__name__ = enumdc_K.__qualname__ = "K"


def enumdc_gkeys(rng):
    """The K objects of one case, by index: a key, and the exceptions of __hash__ and __eq__."""
    exc = [None, None, None, "KeyError", "TypeError", "ValueError", "RuntimeError", "KSub", "TSub", "TSub", "KT", "KT"]
    return [[rng.choice([0, 1, 1, 2, 3, -1]), rng.choice(exc) if rng.random() < .5 else None,
             rng.choice(exc) if rng.random() < .5 else None] for _ in range(rng.randrange(1, 4))]


def enumdc_gpv(rng, nkeys, strs=("x", "y", "")):
    r = rng.randrange(0, 10)
    if r <= 3:
        return ["int", rng.choice([0, 1, 1, 2, 3, -1, 5, 2**61 - 1, 2**61, -(2**61)])]
    if r <= 4:
        return ["str", rng.choice(strs)]
    if r <= 8:
        if rng.random() < .15:
            return rng.choice([["robj", rng.choice(["KeyError", "ValueError", "TypeError"]), rng.randrange(0, 3)],
                               ["rint", rng.choice([1, 2, 8, -1]), rng.choice(["KeyError", "ValueError"])],
                               ["pair", rng.choice([1, 2]), rng.choice(["KeyError", "LookupError"])]])
        return ["key", rng.randrange(0, nkeys)]
    return ["list", rng.randrange(0, 3)]


class enumdc_RObj:
    """No comparison, no bit_length, and a __repr__ that raises."""

    def __init__(self, re, i):
        self.re, self.i = re, i

    def __repr__(self):
        raise enumdc_EXC[self.re]("repr")


class enumdc_RI(int):
    """An int whose __repr__ raises."""

    def __new__(cls, n, re):
        x = int.__new__(cls, n)
        x.re = re
        return x

    def __repr__(self):
        raise enumdc_EXC[self.re]("repr")


enumdc_RObj.__name__ = enumdc_RObj.__qualname__ = "RObj"
enumdc_RI.__name__ = enumdc_RI.__qualname__ = "RI"


def enumdc_pv(v, objs):
    k = v[0]
    if k == "int" or k == "str":
        return v[1]
    if k == "key":
        return objs[v[1]]
    if k == "robj":
        return enumdc_RObj(v[1], v[2])
    if k == "rint":
        return enumdc_RI(v[1], v[2])
    if k == "pair":
        return (v[1], enumdc_RObj(v[2], 0))
    return [v[1]]


def enumdc_pvenc(x):
    if isinstance(x, enumdc_K):
        return ["key", x.i]
    if isinstance(x, list):
        return ["list", x[0]]
    if isinstance(x, enumdc_RObj):
        return ["robj", x.i]
    if isinstance(x, tuple):
        return ["pair", x[0], x[1].re]
    if isinstance(x, bool):
        raise ValueError(x)
    if isinstance(x, int):
        return ["int", x]
    return ["str", x]


def enumdc_gehclass(rng):
    keys = enumdc_gkeys(rng)
    n = len(keys)
    kind = rng.choice(["plain", "plain", "plain", "customnew", "initfail", "mnew"])
    names = rng.sample(["A", "B", "C", "D"], rng.randrange(0, 5))
    strs = ("x", "y", "", "7", "boom", "b") if kind != "plain" else ("x", "y", "")
    body = [[nm, enumdc_gpv(rng, n, strs)] for nm in names]
    if kind != "plain":
        # a tuple value is unpacked into the arguments of __new__ and __init__, which take one here
        body = [[k, ["int", 1] if v[0] == "pair" else v] for k, v in body]
    r = rng.randrange(0, 6)
    if r == 0:
        op = ["summary"]
    elif r == 1:
        miss = rng.choice([["none"], ["member", rng.choice(names + ["Q"])], ["other"], ["otherbad"], ["bexc"],
                           ["raises", "KeyError", "m"]])
        op = ["call", enumdc_gpv(rng, n, strs), miss]
    elif r == 2:
        op = ["contains", enumdc_gpv(rng, n, strs)]
    elif r == 3:
        op = ["valias", rng.choice(names + ["Q"]), enumdc_gpv(rng, n, strs)]
    elif r == 4:
        op = ["valias_call", rng.choice(names + ["Q"]), enumdc_gpv(rng, n, strs)]
    else:
        op = ["callself", rng.choice(names + ["Q"])]
    return {"fn": "enumdc.eh_class", "keys": keys, "kind": kind, "body": body, "op": op,
            "badrepr": kind == "plain" and rng.choice([False] * 8 + [True, "ok"])}


def enumdc_ehbuild(case, objs):
    kind = case["kind"]
    bases = ((int, enumdc_enum.Enum) if kind == "customnew" else (enumdc_M, enumdc_enum.Enum) if kind == "mnew"
             else (enumdc_enum.Enum,))
    ns = enumdc_enum.EnumType.__prepare__("C", bases)
    op = case["op"]
    if op[0] == "call":
        miss = op[2]

        def _missing_(cls, value):
            if miss[0] == "none":
                return None
            if miss[0] == "other":
                return 42
            if miss[0] == "otherbad":
                return enumdc_RObj("LookupError", 9)
            if miss[0] == "bexc":
                raise enumdc_BExc("b")
            if miss[0] == "member":
                return cls[miss[1]]
            raise KeyError(miss[2])
        ns["_missing_"] = classmethod(_missing_)
    if case.get("badrepr") == "ok":
        def __repr__(self):
            return "ok"
        ns["__repr__"] = __repr__
    elif case.get("badrepr") == "bad":
        def __repr__(self):
            return 5
        ns["__repr__"] = __repr__
    elif case.get("badrepr"):
        def __repr__(self):
            raise LookupError
        ns["__repr__"] = __repr__
    if kind == "customnew":
        def __new__(cls, v):
            return int.__new__(cls, 7)
        ns["__new__"] = __new__
    if kind == "initfail":
        def __init__(self, v):
            if v == "boom":
                raise ValueError("init")
        ns["__init__"] = __init__
    for k, v in case["body"]:
        ns[k] = enumdc_pv(v, objs)
    return enumdc_enum.EnumType("C", bases, ns)


def enumdc_ehsummary(C):
    return [list(C._member_names_),
            [[n, m._name_, enumdc_pvenc(m._value_)] for n, m in C._member_map_.items()],
            [[enumdc_pvenc(k), m._name_] for k, m in C._value2member_map_.items()],
            [enumdc_pvenc(v) for v in C._hashable_values_], [enumdc_pvenc(v) for v in C._unhashable_values_],
            [[k, [enumdc_pvenc(x) for x in l]] for k, l in C._unhashable_values_map_.items()]]


def enumdc_ehclass(case):
    objs = [enumdc_K(k, he, ee, i) for i, (k, he, ee) in enumerate(case["keys"])]
    op = case["op"]

    def go():
        C = enumdc_ehbuild(case, objs)
        k = op[0]
        if k == "summary":
            return enumdc_ehsummary(C)
        if k == "call":
            return C(enumdc_pv(op[1], objs))._name_
        if k == "contains":
            return enumdc_pv(op[1], objs) in C
        if k == "callself":
            return C(C[op[1]])._name_
        C[op[1]]._add_value_alias_(enumdc_pv(op[2], objs))
        if k == "valias2":
            C[op[3]]._add_value_alias_(enumdc_pv(op[2], objs))
            return enumdc_ehsummary(C)
        if k == "valias":
            return enumdc_ehsummary(C)
        return C(enumdc_pv(op[2], objs))._name_
    try:
        return py_result(go)
    except enumdc_BExc as e:
        return {"exc": "BExc", "msg": str(e)}


def enumdc_gehflag_in(rng):
    keys = enumdc_gkeys(rng)
    return {"fn": "enumdc.eh_flag_in", "keys": keys, "members": rng.choice(enumdc_DEFS),
            "boundary": rng.choice(["strict", "conform", "eject", "keep"]),
            "v": rng.choice([enumdc_gpv(rng, len(keys)), ["int", rng.randrange(-20, 40)], ["member", "A"]])}


def enumdc_ehflag_in(case):
    objs = [enumdc_K(k, he, ee, i) for i, (k, he, ee) in enumerate(case["keys"])]
    F = enumdc_cls(case)

    def go():
        v = case["v"]
        x = getattr(F, v[1]) if v[0] == "member" else enumdc_pv(v, objs)
        return x in F
    return py_result(go)


def enumdc_gsarg(rng):
    r = rng.randrange(0, 8)
    if r <= 2:
        return ["str", rng.choice(["x", "ascii", "latin-1", "strict", "ignore", "replace", "nope", ""])]
    if r <= 5:
        return [rng.choice(["bytes", "bytes", "bytearray", "memoryview"]),
                [rng.choice([120, 65, 0, 127, 128, 200, 255]) for _ in range(rng.randrange(0, 4))]]
    if rng.random() < .3:
        return ["pair", 1, rng.choice(["KeyError", "LookupError"])]
    return ["int", rng.choice([0, 1])]


def enumdc_gehstr(rng):
    n = rng.choice([0, 1, 1, 2, 2, 2, 3, 3, 3, 4])
    args = [enumdc_gsarg(rng) for _ in range(n)]
    if n >= 2 and rng.random() < .6:
        args[1] = ["str", rng.choice(["ascii", "latin-1", "nope"])]
        if n == 3 and rng.random() < .7:
            args[2] = ["str", rng.choice(["strict", "ignore", "replace"])]
        if rng.random() < .6:
            args[0] = [rng.choice(["bytes", "bytes", "bytearray", "memoryview"]),
                       args[0][1] if args[0][0] in ("bytes", "bytearray", "memoryview") else [120]]
    return {"fn": "enumdc.eh_strenum", "args": args}


def enumdc_sarg(a):
    if a[0] == "bytes":
        return bytes(a[1])
    if a[0] == "bytearray":
        return bytearray(a[1])
    if a[0] == "memoryview":
        return memoryview(bytes(a[1]))
    if a[0] == "pair":
        return (a[1], enumdc_RObj(a[2], 0))
    return a[1]


def enumdc_ehstr(case):
    def go():
        args = [enumdc_sarg(a) for a in case["args"]]
        ns = enumdc_enum.EnumType.__prepare__("S", (enumdc_enum.StrEnum,))
        ns["A"] = args[0] if len(args) == 1 else tuple(args)
        S = enumdc_enum.EnumType("S", (enumdc_enum.StrEnum,), ns)
        return S.A._value_
    return py_result(go)


def enumdc_gehgen(rng):
    keys = [[k, None, None] for k in (1, 3)]
    start = rng.choice([None, ["int", 1], ["int", 0], ["int", 5], ["str", "s"], ["key", 0]])
    last = [rng.choice([["int", rng.choice([0, 1, 2, 3, 4, 7, 8, -3, 2**70])], ["str", "x"], ["key", rng.randrange(0, 2)],
                        ["list", 1], ["robj", rng.choice(["ValueError", "KeyError"]), 0],
                        ["rint", 5, "KeyError"], ["pair", 1, "KeyError"]]) for _ in range(rng.randrange(0, 4))]
    if rng.random() < .5:
        last = [["int", rng.randrange(0, 40)] for _ in range(rng.randrange(0, 4))]
    return {"fn": "enumdc.eh_flag_gen", "keys": keys, "start": start, "count": rng.choice([0, 0, 1, 2, 3]),
            "last": last}


def enumdc_ehgen(case):
    objs = [enumdc_K(k, he, ee, i) for i, (k, he, ee) in enumerate(case["keys"])]

    def go():
        s = case["start"]
        r = enumdc_enum.Flag._generate_next_value_("x", None if s is None else enumdc_pv(s, objs), case["count"],
                                                  [enumdc_pv(v, objs) for v in case["last"]])
        return enumdc_pvenc(r)
    return py_result(go)


enumdc_IDEFS = enumdc_DEFS + [[["B", 2], ["A", 1], ["X", 12]], [["A", 1], ["X", 6], ["C", 8]],
                              [["B", 2], ["A", 1], ["X", 6], ["C", 4]], [["C", 4], ["X", 3]]]


def enumdc_gehiter(rng):
    return {"fn": "enumdc.eh_iter", "members": rng.choice(enumdc_IDEFS),
            "boundary": rng.choice(["strict", "conform", "keep", "eject"]),
            "calls": [rng.randrange(-4, 16) for _ in range(rng.randrange(0, 4))], "v": rng.randrange(0, 16),
            "numrepr": enumdc_gnumrepr(rng)}


def enumdc_ehiter(case):
    def go():
        F = enumdc_cls(case)
        for w in case["calls"]:
            F(w)
        x = F(case["v"])
        if not isinstance(x, F):
            return "plain"
        out = []
        for m in x:
            if m is None:
                out.append(None)
            elif m._name_ in F._member_map_ and F._member_map_[m._name_] is m:
                out.append(["member", m._name_])
            else:
                out.append(["pseudo", m._value_, m._name_])
        return [x._value_, out, len(x)]
    return py_result(go)


def enumdc_gehbits(rng):
    if rng.random() < .5:
        return {"fn": "enumdc.eh_bits", "arg": ["int", rng.choice([0, 1, -1, 5, 12, 255, -12, 2**64 + 3,
                                                                   rng.randrange(-50, 300)])]}
    if rng.random() < .3:
        return {"fn": "enumdc.eh_bits", "arg": ["rint", rng.choice([-1, 3, -5]), rng.choice(["KeyError", "ValueError"])]}
    return {"fn": "enumdc.eh_bits", "arg": ["member", rng.choice([0, 1, 6, -3, 12, 2**65])]}


def enumdc_ehbits(case):
    def go():
        a = case["arg"]
        if a[0] == "int":
            x = a[1]
        elif a[0] == "rint":
            x = enumdc_RI(a[1], a[2])
        else:
            x = enumdc_enum.IntEnum("N", [("X", a[1])]).X
        return list(enumdc_enum._iter_bits_lsb(x))
    return py_result(go)


def enumdc_gehverify(rng):
    kind = rng.choice(["plain", "plain", "flag"])
    vals = []
    for _ in range(rng.randrange(0, 6)):
        if kind == "flag":
            vals.append(["int", rng.choice([1, 2, 3, 4, 5, 6, 8, 12, 16, 32])])
        else:
            vals.append(rng.choice([["int", rng.choice([-2, -1, 0, 1, 2, 3, 4, 5])], ["int", rng.choice([1, 2, 3])],
                                    ["str", rng.choice(["a", "b", "x"])]]))
    target = rng.choice(["cls"] * 8 + ["int", "notcls_name", "notcls_noname"])
    checks = [rng.choice(["unique", "continuous", "continuous", "named"]) for _ in range(rng.randrange(0, 3))]
    case = {"fn": "enumdc.eh_verify", "kind": kind, "body": [["M%d" % i, v] for i, v in enumerate(vals)],
            "target": target, "checks": checks, "order": None}
    try:
        C = enumdc_ehvbuild(case)
        ev = [e.value for e in C]
        ins = []
        for x in ev:
            if x not in ins:
                ins.append(x)
        case["order"] = [ins.index(x) for x in set(ev)]
    except Exception:
        pass
    return case


def enumdc_ehvbuild(case):
    base = enumdc_enum.Flag if case["kind"] == "flag" else enumdc_enum.Enum
    ns = enumdc_enum.EnumType.__prepare__("C", (base,))
    for k, v in case["body"]:
        ns[k] = v[1]
    return enumdc_enum.EnumType("C", (base,), ns)


def enumdc_ehverify(case):
    def go():
        C = enumdc_ehvbuild(case)
        checks = [{"unique": enumdc_enum.UNIQUE, "continuous": enumdc_enum.CONTINUOUS,
                   "named": enumdc_enum.NAMED_FLAGS}[k] for k in case["checks"]]
        t = case["target"]
        x = {"cls": C, "int": int, "notcls_name": len, "notcls_noname": 42}[t]
        enumdc_enum.verify(*checks)(x)
        return None
    return py_result(go)


def enumdc_gehcall(rng):
    names = rng.sample(["A", "B"], rng.randrange(0, 3))
    body = [[nm, ["int", i + 1]] for i, nm in enumerate(names)]
    more = [] if rng.random() < .6 else [["str", "P Q"]] + [["int", 3]] * rng.randrange(0, 2)
    return {"fn": "enumdc.eh_call", "body": body, "value": rng.choice([["str", "X"], ["int", 1], ["int", 5]]),
            "more": more, "type": rng.random() < .5, "start": rng.choice([["int", 1], ["int", 1], ["int", 5], ["str", "s"]]),
            "boundary": rng.choice([None, None, "strict", "keep"]), "module": rng.choice([None, "m"]),
            "qualname": rng.choice([None, "q"])}


def enumdc_ehcall(case):
    def go():
        ns = enumdc_enum.EnumType.__prepare__("C", (enumdc_enum.Enum,))
        for k, v in case["body"]:
            ns[k] = v[1]
        C = enumdc_enum.EnumType("C", (enumdc_enum.Enum,), ns)

        def _create_(cls, class_name, names, *, module=None, qualname=None, type=None, start=1, boundary=None):
            return ["create", enumdc_pvenc(class_name), None if names is None else enumdc_pvenc(names),
                    type is not None, enumdc_pvenc(start), None if boundary is None else boundary.value, module, qualname]
        type.__setattr__(C, "_create_", classmethod(_create_))
        bd = {None: None, "strict": enumdc_enum.STRICT, "keep": enumdc_enum.KEEP}[case["boundary"]]
        r = C(case["value"][1], *[m[1] for m in case["more"]], type=int if case["type"] else None,
              start=case["start"][1], boundary=bd, module=case["module"], qualname=case["qualname"])
        if isinstance(r, list):
            return r
        return ["member", r._name_]
    return py_result(go)


def enumdc_ehgen_case(rng):
    r = rng.randrange(0, 16)
    if r <= 4:
        return enumdc_gehclass(rng)
    if r <= 6:
        return enumdc_gehflag_in(rng)
    if r <= 8:
        return enumdc_gehstr(rng)
    if r == 9:
        return enumdc_gehgen(rng)
    if r <= 11:
        return enumdc_gehiter(rng)
    if r == 12:
        return enumdc_gehbits(rng)
    if r <= 14:
        return enumdc_gehverify(rng)
    return enumdc_gehcall(rng)


def enumdc_ehrun(case):
    fn = case["fn"].split(".")[1]
    return {"eh_class": enumdc_ehclass, "eh_flag_in": enumdc_ehflag_in, "eh_strenum": enumdc_ehstr,
            "eh_flag_gen": enumdc_ehgen, "eh_iter": enumdc_ehiter, "eh_bits": enumdc_ehbits,
            "eh_verify": enumdc_ehverify, "eh_call": enumdc_ehcall}[fn](case)


# ---- enumdc em_*: helpers and member-level methods of Lib/enum.py (EnumMember.lean) ----

class enumdc_AttrSub(AttributeError):
    pass


class enumdc_KeySub(KeyError):
    pass


enumdc_AttrSub.__name__ = "AttrSub"
enumdc_KeySub.__name__ = "KeySub"


enumdc_EMEXC = {"AttributeError": AttributeError, "AttrSub": enumdc_AttrSub, "KeyError": KeyError,
              "KeySub": enumdc_KeySub, "TypeError": TypeError, "ValueError": ValueError, "LookupError": LookupError}


def enumdc_em_exc(cls, msg):
    e = enumdc_EMEXC[cls]
    return e(msg) if not issubclass(e, KeyError) else e(msg.strip("'"))


class enumdc_EMBoom:
    def __init__(self, cls, msg):
        self.e = (cls, msg)

    def __repr__(self):
        raise enumdc_em_exc(*self.e)

    __str__ = __repr__

    def __bool__(self):
        raise enumdc_em_exc(*self.e)


def enumdc_em_fn(k):
    def boomf(*a):
        raise KeyError('vr')
    return {"hex": hex, "boomf": boomf, "five": lambda *a: 5, "fget": lambda *a: 'got', "fset": lambda *a: 'set',
            "fdel": lambda *a: 'del'}[k]


def enumdc_em_atom(j, refs=None):
    if j is None or isinstance(j, (int, str)):
        return j
    k = j[0]
    if k == "boom":
        return enumdc_EMBoom(j[1], j[2])
    if k == "fn":
        return enumdc_em_fn(j[1])
    if k == "ref":
        return refs[j[1]]
    if k == "dict":
        return {a: enumdc_em_atom(b, refs) for a, b in j[1]}
    if k == "int":
        return j[1]
    raise ValueError(j)


def enumdc_em_obj(j, refs=None):
    if isinstance(j, list) and j and j[0] == "tup":
        return tuple(enumdc_em_atom(x, refs) for x in j[1])
    return enumdc_em_atom(j, refs)


def enumdc_em_enc(o):
    if o is None or isinstance(o, (int, str)) and not isinstance(o, bool):
        return o
    try:
        return repr(o)
    except Exception:
        return "?"


def enumdc_em_refs(case):
    """The objects `ref k` with the attribute table of the case."""
    table = {}
    for k, n, v in case.get("attrs", []):
        table.setdefault(k, {})[n] = v
    refs = {}

    class R:
        def __init__(self, k):
            object.__setattr__(self, "_k", k)

        def __getattribute__(self, n):
            k = object.__getattribute__(self, "_k")
            t = table.get(k, {})
            if n not in t:
                raise AttributeError(n)
            v = t[n]
            if isinstance(v, list) and v and v[0] == "raise":
                raise enumdc_em_exc(v[1], v[2])
            return enumdc_em_obj(v, refs)

        def __repr__(self):
            return "<R %d>" % object.__getattribute__(self, "_k")
    for k in range(10):
        refs[k] = R(k)
    return refs


def enumdc_em_vals(rng):
    return rng.choice([0, 1, -1, 5, 2, "a", "", "x'y", None, ["boom", "KeyError", "'b'"],
                       ["tup", []], ["tup", [3]], ["tup", [1, "a"]], ["tup", [["boom", "ValueError", "t"], 1]]])


def enumdc_em_int(rng):
    return rng.choice([0, 1, -1, 2, 3, 5, 8, 10, -8, -11, 255, -256, 2 ** 63, -2 ** 63, 2 ** 64 + 1, -2 ** 64,
                       rng.randrange(-1000, 1000), rng.randrange(-2 ** 70, 2 ** 70)])


def enumdc_emgen(rng):
    r = rng.randrange(0, 12)
    if r == 0:
        num = rng.choice([enumdc_em_int(rng)] * 6 + [["float"], ["idx"]])
        mb = rng.choice([None, None, rng.randrange(-2, 12), rng.randrange(0, 80), 2 ** 63, 2 ** 63 - 1 if False else 0,
                         ["frac", rng.randrange(-8, 40), rng.choice([1, 2, 4])], ["nan"], ["str"]])
        return {"fn": "enumdc.em_bin", "num": num, "mb": mb}
    if r == 1:
        return {"fn": "enumdc.em_high", "v": rng.choice([enumdc_em_int(rng)] * 4 + [["float"], ["flag"]])}
    if r == 2:
        p = rng.randrange(-9, 10)
        v = rng.choice([enumdc_em_int(rng), enumdc_em_int(rng), ["float", p, repr(p / 2)], ["none"],
                        ["member", rng.randrange(-5, 40)], ["mfloat", p, repr(p / 2)]])
        return {"fn": "enumdc.em_sfv", "v": v}
    if r == 3:
        cls = rng.choice(["C", "Color", "a_b", "", "X.Y"])
        name = rng.choice(["_C__x", "_C__x_", "_C__x__", "_C__", "_C___", "__x__", "_Color__a", "_Color__", "_a_b__z",
                           "__", "_X.Y__q", "x", "_C__xy_", "_C___x"])
        nm = rng.choice(["Inner", "D", "x"])
        q = rng.choice([cls + "." + nm, "Outer." + cls + "." + nm, "Outer" + cls + "." + nm, nm, cls + nm,
                        "a." + cls + "." + nm + ".b"])
        obj = rng.choice([["cls", q, nm], ["cls", q, nm], ["boom"], ["other"]])
        return {"fn": "enumdc.em_names", "cls": cls, "name": name, "obj": obj}
    if r == 4:
        attrs = []
        for n in ["__get__", "__set__", "__delete__"]:
            c = rng.choice(["ok", "absent", "attr", "attrsub", "key", "keysub"])
            if c == "ok":
                attrs.append([0, n, 1])
            elif c != "absent":
                attrs.append([0, n, ["raise", {"attr": "AttributeError", "attrsub": "AttrSub", "key": "KeyError",
                                               "keysub": "KeySub"}[c], "'d'"]])
        return {"fn": "enumdc.em_desc", "attrs": attrs}
    if r == 5:
        return {"fn": "enumdc.em_unpick", "dict": rng.random() < .5, "fail": rng.choice([0, 0, 1, 2]),
                "self": enumdc_em_vals(rng)}
    if r == 6:
        return {"fn": "enumdc.em_auto", "v": enumdc_em_vals(rng), "default": rng.random() < .2}
    if r == 7:
        attrs = []
        mm = rng.choice([["dict", [["A", "ma"], ["B", 3]]], ["raise", "KeyError", "'mm'"], ["raise", "AttributeError", "x"],
                         5, None])
        if mm is not None:
            attrs.append([1, "_member_map_", mm])
        attrs.append([2, rng.choice(["A", "Z"]), rng.choice(["c2", ["raise", "KeySub", "'c'"]])])
        attrs.append([3, "_value_", rng.choice([["ref", 4], ["raise", "ValueError", "v"]])])
        attrs.append([4, rng.choice(["A", "Z"]), rng.choice([9, ["raise", "AttrSub", "q"]])])
        attrs.append([1, "__name__", rng.choice(["Own", 4, ["raise", "KeyError", "'nm'"]])])
        c = {"fn": "enumdc.em_prop", "op": rng.choice(["get", "get", "get", "set", "del", "setname"]),
             "fget": rng.random() < .3, "fset": rng.random() < .4, "fdel": rng.random() < .4,
             "owner_none": rng.random() < .15, "via_class": rng.random() < .3, "attrs": attrs}
        if rng.random() < .3:
            c["member"] = rng.choice(["m", ""])
        at = rng.choice([None, None, "attr", "desc", "other"])
        if at is not None:
            c["attr_type"] = at
        if rng.random() < .85:
            c["pname"] = rng.choice(["A", "Z", "a'b"])
        if rng.random() < .8:
            c["clsname"] = rng.choice(["Color", "q\"x"])
        return c
    if r <= 9:
        name = rng.choice(["A", "B", "A|B", "A|8", "A|0x8", "8|A", "A||B", "", None, None, "x٣y", "٣|A"])
        if isinstance(name, str):
            value = rng.choice([1, 2, 3, 4, 6, 0, -1, -4, 2 ** 64, 9])
        else:
            value = rng.choice([1, 0, 6, -3, "s", None, ["tup", [1, 2]], ["boom", "KeyError", "'v'"], 2 ** 70])
        vr = rng.choice([None, None, ["fn", "five"], ["fn", "boomf"]] + ([["fn", "hex"]] if isinstance(value, int) else []))
        return {"fn": "enumdc.em_member", "cls": rng.choice(["F", "Color"]),
                "module": rng.choice(["m", "a.b.c", "", "pkg.", "x.y"]), "vr": vr, "keep": rng.random() < .5,
                "name": name, "value": value}
    if r == 10:
        return {"fn": "enumdc.em_format", "s": rng.choice(["Color.RED", "", "ab", "éx"]),
                "spec": rng.choice(["", ">10", "<3", "^9", "x>8", ".2", "10.3", "+", "#", "=10", "d", ",", "s", "0>4",
                                    " ", "z", "_", "-"])}
    return {"fn": "enumdc.em_strgen",
            "name": rng.choice(["RED", "Red", "red", "A_B", "X1", "İX", "ΣΑ", "ÉTÉ", "ABCΣ",
                                "ẞ", "ﬃ", "MiXeD_9"])}


def enumdc_emrun(case):
    E = enumdc_enum
    fn = case["fn"].split(".")[1]
    if fn == "em_bin":
        num = case["num"]
        if isinstance(num, list):
            if num[0] == "float":
                num = 2.5
            else:
                class I:
                    def __index__(self):
                        raise KeyError('i')
                num = I()
        mb = case["mb"]
        if isinstance(mb, list):
            mb = {"frac": lambda: mb[1] / mb[2], "nan": lambda: float("nan"), "str": lambda: "s"}[mb[0]]()
        return py_result(lambda: E.bin(num, mb))
    if fn == "em_high":
        v = case["v"]
        if isinstance(v, list):
            v = 2.5 if v[0] == "float" else E.Flag("F", ["A"]).A
        return py_result(lambda: E._high_bit(v))
    if fn == "em_sfv":
        v = case["v"]
        if isinstance(v, list):
            if v[0] == "float":
                v = v[1] / 2
            elif v[0] == "none":
                v = None
            elif v[0] == "member":
                v = E.Enum("N", [("X", v[1])]).X
            else:
                v = E.Enum("N", [("X", v[1] / 2)]).X
        return py_result(lambda: E.show_flag_values(v))
    if fn == "em_names":
        o = case["obj"]
        if o[0] == "cls":
            obj = type(o[2], (), {})
            obj.__qualname__ = o[1]
        elif o[0] == "boom":
            class B:
                @property
                def __class__(self):
                    raise KeyError('cls')
            obj = B()
        else:
            obj = 5
        return {"ok": [E._is_private(case["cls"], case["name"]),
                       py_result(lambda: E._is_internal_class(case["cls"], obj))]}
    if fn == "em_desc":
        refs = enumdc_em_refs(case)
        return py_result(lambda: E._is_descriptor(refs[0]))
    if fn == "em_unpick":
        log = []
        fail = case["fail"]

        def store(kind, k):
            if len(log) + 1 == fail:
                raise KeyError('st')
            log.append(kind + ":" + k)
        if case["dict"]:
            class Dct(dict):
                def __setitem__(self, k, v):
                    store("item", k)
            obj = Dct()
        else:
            class Obj:
                def __setattr__(self, k, v):
                    store("attr", k)
            obj = Obj()
        try:
            E._make_class_unpicklable(obj)
            out = {"ok": log}
        except Exception as e:
            out = {"exc": type(e).__name__, "msg": str(e), "log": log}
        d = {}
        E._make_class_unpicklable(d)
        brk = d['__reduce_ex__']
        slf = enumdc_em_obj(case["self"])
        return {"ok": [out, py_result(lambda: brk(slf, 2))]}
    if fn == "em_auto":
        v = enumdc_em_obj(case["v"])
        nv = object()
        return {"ok": [py_result(lambda: repr(E.auto() if case["default"] else E.auto(v))),
                       [vars(E.nonmember(v)).get("value", nv) is v and len(vars(E.nonmember(v))) == 1,
                        vars(E.member(v)).get("value", nv) is v and len(vars(E.member(v))) == 1,
                        vars(E._proto_member(v)).get("value", nv) is v and len(vars(E._proto_member(v))) == 1]]}
    if fn == "em_prop":
        refs = enumdc_em_refs(case)
        p = E.property(enumdc_em_fn("fget") if case["fget"] else None, enumdc_em_fn("fset") if case["fset"] else None,
                       enumdc_em_fn("fdel") if case["fdel"] else None)
        if "member" in case:
            p.member = case["member"]
        if "attr_type" in case:
            p._attr_type = case["attr_type"]
        p._cls_type = refs[2]
        if "pname" in case:
            p.name = case["pname"]
        if "clsname" in case:
            p.clsname = case["clsname"]
        owner = None if case["owner_none"] else refs[1]
        inst = None if case["via_class"] else refs[3]
        op = case["op"]
        if op == "get":
            return py_result(lambda: enumdc_em_enc(p.__get__(inst, owner)))
        if op == "set":
            return py_result(lambda: enumdc_em_enc(p.__set__(refs[3], 7)))
        if op == "setname":
            def st():
                return [getattr(p, "name", None), enumdc_em_enc(getattr(p, "clsname", None))]
            try:
                p.__set_name__(owner, "N")
                return {"ok": st()}
            except Exception as e:
                return {"ok": {"exc": type(e).__name__, "st": st()}}
        return py_result(lambda: enumdc_em_enc(p.__delete__(refs[3])))
    if fn == "em_member":
        vr = enumdc_em_obj(case["vr"])
        C = type(case["cls"], (), {"_value_repr_": staticmethod(vr) if vr is not None else None,
                                   "__module__": case["module"],
                                   "_boundary_": E.KEEP if case["keep"] else E.STRICT,
                                   "name": property(lambda self: self._name_)})
        o = C()
        o._name_ = enumdc_em_obj(case["name"])
        o._value_ = enumdc_em_obj(case["value"])
        return {"ok": [py_result(lambda: E.Enum.__repr__(o)), py_result(lambda: E.Enum.__str__(o)),
                       py_result(lambda: E.Flag.__repr__(o)), py_result(lambda: E.Flag.__str__(o)),
                       py_result(lambda: E.global_enum_repr(o)), py_result(lambda: E.global_flag_repr(o)),
                       py_result(lambda: enumdc_em_enc(E.global_str(o))), py_result(lambda: E.Flag.__bool__(o)),
                       py_result(lambda: E.Enum.__hash__(o) == hash(o._name_))]}
    if fn == "em_format":
        s = case["s"]

        class S:
            def __str__(self):
                return s
        return py_result(lambda: E.Enum.__format__(S(), case["spec"]))
    if fn == "em_strgen":
        return py_result(lambda: E.StrEnum._generate_next_value_(case["name"], 1, 0, []))
    raise ValueError(fn)


# ---- e2_*: group 2 of enum.py (EnumG2.lean, _dataclass_repr) ----
class enumdc_E2TE(TypeError):
    pass


def enumdc_e2_exc(cls, msg):
    return {"KeyError": KeyError, "TypeError": TypeError, "TE": enumdc_E2TE, "ValueError": ValueError}[cls](msg)


class enumdc_E2L:
    def __init__(self, c):
        self.c = c

    def __lt__(self, o):
        raise enumdc_e2_exc(self.c, "lt")

    __gt__ = __lt__

    def __repr__(self):
        return "<L %s>" % self.c


class enumdc_E2N:
    def __init__(self, k):
        self.k = k

    def __repr__(self):
        return "<N %d>" % self.k


class enumdc_E2A:
    def __init__(self, k, add, boom):
        self.k, self.add, self.boom = k, add, boom

    def __lt__(self, o):
        if isinstance(o, enumdc_E2A):
            return self.k < o.k
        if isinstance(o, (int, float)):
            return self.k < o
        return NotImplemented

    def __gt__(self, o):
        if isinstance(o, enumdc_E2A):
            return self.k > o.k
        if isinstance(o, (int, float)):
            return self.k > o
        return NotImplemented

    def __add__(self, o):
        raise enumdc_e2_exc(self.add, "add")

    def __repr__(self):
        if self.boom:
            raise ValueError("r")
        return "<A %d>" % self.k


def enumdc_e2_val(j):
    if isinstance(j, (int, str)):
        return j
    k = j[0]
    if k == "half":
        return j[1] / 2
    if k == "tup":
        return tuple(j[1])
    if k == "lb":
        return enumdc_E2L(j[1])
    if k == "noord":
        return enumdc_E2N(j[1])
    return enumdc_E2A(j[1], j[2], j[3])


def enumdc_e2_gval(rng):
    r = rng.random()
    if r < .4:
        return rng.choice([0, 1, -1, 2, 3, 5, -7, 2 ** 63, -2 ** 64, rng.randrange(-20, 20)])
    if r < .6:
        return ["half", rng.randrange(-12, 13)]
    if r < .68:
        return rng.choice(["", "a", "b", "ab", "é"])
    if r < .74:
        return ["tup", [rng.randrange(-2, 3) for _ in range(rng.randrange(0, 3))]]
    if r < .8:
        return ["lb", rng.choice(["KeyError", "TypeError", "TE", "ValueError"])]
    if r < .86:
        return ["noord", rng.randrange(0, 5)]
    return ["ab", rng.randrange(-6, 7), rng.choice(["KeyError", "TypeError", "TE", "ValueError"]), rng.random() < .3]


def enumdc_e2_dirdata(spec):
    E = enumdc_enum
    mix = {"none": (), "int": (int,), "str": (str,)}[spec["mixin"]]
    ns = {}
    for i, n in enumerate(spec["members"]):
        ns[n] = str(i + 1) if spec["mixin"] == "str" else i + 1
    if spec["meth"]:
        ns["m"] = lambda self: 1
        ns["_p"] = lambda self: 2
    if spec["prop"]:
        ns["pp"] = E.property(lambda self: 3)
    if spec["propnone"]:
        ns["qq"] = E.property(None)
    body = E.EnumType.__prepare__("C", mix + (E.Enum,))
    for k, v in ns.items():
        body[k] = v
    C = E.EnumType("C", mix + (E.Enum,), body)
    if spec["clsempty"]:
        type.__setattr__(C, "", 1)
    if not spec["members"]:
        return None
    m = getattr(C, spec["members"][0])
    for k in spec["inst"]:
        m.__dict__[k] = 1
    def kind(o):
        if isinstance(o, E.property):
            return "pf" if o.fget is not None else "pn"
        return "o"
    data = {"mixin": C._member_type_ is not object,
            "objdir": list(object.__dir__(m)) if C._member_type_ is not object else [],
            "inst": list(getattr(m, "__dict__", [])),
            "members": list(C._member_map_),
            "mro": [[[n, kind(o)] for n, o in c.__dict__.items()] for c in C.mro()]}
    return C, m, data


def enumdc_e2_gdir(rng):
    spec = {"mixin": rng.choice(["none", "none", "int", "str"]),
            "members": rng.sample(["A", "B", "pp", "zz", "m"], rng.randrange(1, 4)),
            "meth": rng.random() < .5, "prop": rng.random() < .5, "propnone": rng.random() < .3,
            "clsempty": rng.random() < .05,
            "inst": rng.sample(["zz", "_q", "A", "y", ""], rng.randrange(0, 3))}
    if "" in spec["inst"] and rng.random() < .7:
        spec["inst"].remove("")
    for n in ("pp", "m"):
        if n in spec["members"]:
            if (n == "pp" and spec["prop"]) or (n == "m" and spec["meth"]):
                spec["members"].remove(n)
    if not spec["members"]:
        spec["members"] = ["A"]
    _, _, data = enumdc_e2_dirdata(spec)
    c = {"fn": "enumdc.e2_dir", "spec": spec}
    c.update(data)
    return c


# ---- e2_* for the EnumType methods (EnumTypeG2.lean) ----
def enumdc_e2_pool():
    E = enumdc_enum
    import dataclasses

    class M0:
        pass

    class MN:
        def __new__(cls, *a):
            return object.__new__(cls)

    class MR:
        def __repr__(self):
            return "MR"

    class SubMN(MN):
        pass

    class SubM0(M0):
        pass

    @dataclasses.dataclass
    class DC:
        x: int = 0

    @dataclasses.dataclass(repr=False)
    class DCnr:
        x: int = 0

    class NM:
        __new_member__ = staticmethod(lambda cls, *a: None)

    class E0(E.Enum):
        pass

    class EM(E.Enum):
        A = 1

    class EI(E.IntEnum):
        pass

    class EIM(E.IntEnum):
        A = 1

    class EN(E.Enum):
        def __new__(cls, v):
            o = object.__new__(cls)
            o._value_ = v
            return o

    class FM(E.Flag):
        A = 1
    return [object, int, str, M0, MN, MR, SubMN, SubM0, DC, DCnr, NM, E.Enum, E0, EM, E.IntEnum, EI, EIM, EN,
            E.Flag, FM, E.StrEnum]


enumdc_E2POOL = None


def enumdc_e2_graph(bases):
    E = enumdc_enum
    allc, objs = [], []

    def cid(c):
        for i, x in enumerate(allc):
            if x is c:
                return i
        allc.append(c)
        return len(allc) - 1

    def oid(o):
        for i, x in enumerate(objs):
            if x is o:
                return i
        objs.append(o)
        return len(objs) - 1
    oid(None)
    cid(object)
    cid(E.Enum)
    for b in bases:
        for c in b.__mro__:
            cid(c)
    rows, own = [], []
    i = 0
    while i < len(allc):
        c = allc[i]
        isE = isinstance(c, E.EnumType)
        mt = cid(c._member_type_) if isE else 0
        vr = oid(c._value_repr_) if isE else 0
        names = [n for n in ("__new__", "__dataclass_fields__", "__repr__", "__dataclass_params__") if n in c.__dict__]
        dcr = bool(c.__dict__["__dataclass_params__"].repr) if "__dataclass_params__" in c.__dict__ else False
        own.append(oid(c.__dict__["__repr__"]) if "__repr__" in c.__dict__ else 0)
        rows.append([c is object, isE, bool(c._member_names_) if isE else False, mt, vr, names,
                     [cid(m) for m in c.__mro__], repr(c), dcr])
        i += 1
    return allc, objs, rows, own, cid, oid


def enumdc_e2_gcls(rng):
    global enumdc_E2POOL
    if enumdc_E2POOL is None:
        enumdc_E2POOL = enumdc_e2_pool()
    pool = enumdc_E2POOL
    idx = [rng.randrange(len(pool)) for _ in range(rng.choice([0, 1, 1, 2, 2, 2, 3]))]
    if idx and rng.random() < .6:
        idx[-1] = rng.choice([11, 12, 13, 14, 15, 16, 17, 18, 19, 20])
    return {"fn": "enumdc.e2_cls", "idx": idx}


def enumdc_e2_clsrun(case):
    E = enumdc_enum
    pool = enumdc_E2POOL or enumdc_e2_pool()
    bases = tuple(pool[i] for i in case["idx"])
    allc, objs, rows, own, cid, oid = enumdc_e2_graph(bases)

    def enc(f):
        return f
    r1 = py_result(lambda: E.EnumType._check_for_existing_members_("N", bases))
    r2 = py_result(lambda: (lambda t: None if t is None else cid(t))(E.EnumType._find_data_type_("N", bases)))
    r3 = py_result(lambda: [cid(x) for x in E.EnumType._get_mixins_("N", bases)])

    def dr():
        r = E.EnumType._find_data_repr_("N", bases)
        if r is None:
            return None
        if r is E._dataclass_repr:
            return "dc"
        return oid(r)
    r4 = py_result(dr)
    if "exc" in r2:
        r2["msg"] = "?"
    if "exc" in r3 and r3["msg"].startswith("too many"):
        r3["msg"] = "?"
    return {"ok": [r1, r2, r3, r4]}, rows, own, cid(object), cid(E.Enum)


def enumdc_e2_gnew(rng):
    return {"fn": "enumdc.e2_new", "cnewq": rng.random() < .25, "mti": rng.randrange(0, 7), "fei": rng.randrange(0, 6)}


def enumdc_e2_newdata(case):
    E = enumdc_enum

    class MN:
        def __new__(cls, *a):
            return object.__new__(cls)

    class NM:
        __new_member__ = staticmethod(lambda cls, *a: None)

    class EN(E.Enum):
        def __new__(cls, v):
            o = object.__new__(cls)
            o._value_ = v
            return o

    class ENM(E.Enum):
        A = 1
    mts = [object, int, str, MN, NM, E.Enum, float]
    fes = [None, E.Enum, E.IntEnum, EN, ENM, E.Flag]
    objs = []

    def oid(o):
        for i, x in enumerate(objs):
            if x is o:
                return i
        objs.append(o)
        return len(objs) - 1
    k = [oid(None), oid(None.__new__), oid(object.__new__), oid(E.Enum.__new__)]
    mt, fe = mts[case["mti"]], fes[case["fei"]]
    f = lambda cls, *a: None
    cd = {"__new__": f} if case["cnewq"] else {}
    attrs = []
    for o in (mt, fe):
        for m in ("__new_member__", "__new__"):
            attrs.append([oid(o), m, oid(getattr(o, m, None))])
    data = {"k": k, "attrs": attrs, "mt": oid(mt)}
    if fe is not None:
        data["fe"] = oid(fe)
    if case["cnewq"]:
        data["cnew"] = oid(f)
    return data, (cd, mt, fe), oid


def enumdc_e2_gtdir(rng):
    k = rng.randrange(0, 8)
    c = {"fn": "enumdc.e2_tdir", "k": k}
    if k < 7 and rng.random() < .7:   # never touch enum.Enum itself
        excs = [["KeyError", "'kd'"], ["ValueError", "vd"], ["AttributeError", "ad"], ["RuntimeError", "rd"],
                ["TypeError", "td"]]
        rng.shuffle(excs)
        c["raise"] = {w: excs.pop() for w in ("map", "names", "newm", "init", "mtype") if rng.random() < .3}
        if rng.random() < .3:
            c["initval"] = True
        if rng.random() < .3:
            c["mobj"] = rng.choice(["names", "raise"])
    return c


class enumdc_E2Raiser:
    def __init__(self, cls, msg):
        self.e = (cls, msg)

    def __get__(self, o, t):
        cls, msg = self.e
        raise {"KeyError": KeyError, "ValueError": ValueError, "AttributeError": AttributeError,
               "RuntimeError": RuntimeError, "TypeError": TypeError}[cls](msg.strip("'") if cls == "KeyError" else msg)


class enumdc_E2Getter:
    def __init__(self, v):
        self.v = v

    def __get__(self, o, t):
        return self.v


def enumdc_e2_look(thunk, conv=lambda v: v):
    try:
        return conv(thunk())
    except Exception as e:
        return ["raise", type(e).__name__, str(e)]


def enumdc_e2_tdirclass(case):
    C = enumdc_e2_tclasses()[case["k"]]
    rs = case.get("raise", {})
    if case.get("initval"):
        C.__init_subclass__ = enumdc_E2Getter(5)
    if "init" in rs:
        C.__init_subclass__ = enumdc_E2Raiser(*rs["init"])
    if "newm" in rs:
        C._new_member_ = enumdc_E2Raiser(*rs["newm"])
    if case.get("mobj"):
        mode = case["mobj"]

        class X:
            def __dir__(self):
                if mode == "raise":
                    raise LookupError("xd")
                return ["zq", "__class__", "ab"]
        C._member_type_ = enumdc_E2Getter(X())
    if "mtype" in rs:
        C._member_type_ = enumdc_E2Raiser(*rs["mtype"])
    if "names" in rs:
        C._member_names_ = enumdc_E2Raiser(*rs["names"])
    if "map" in rs:   # last: EnumType.__setattr__ reads _member_map_
        C._member_map_ = enumdc_E2Raiser(*rs["map"])
    return C


def enumdc_e2_tclasses():
    E = enumdc_enum

    class A(E.Enum):
        X = 1
        Y = 2
        Z = 1

    class B(E.IntEnum):
        P = 1

    class C(E.Flag):
        R = 1
        G = 2
        RG = 3
        W = 1

    class D(E.Enum):
        def __new__(cls, v):
            o = object.__new__(cls)
            o._value_ = v
            return o
        Q = 5

    class F(E.StrEnum):
        S = "s"

    class G(E.IntFlag):
        H = 4

    class H(E.Enum):
        pass
    return [A, B, C, D, F, G, H, E.Enum]


def enumdc_e2_tdirdata(case):
    E = enumdc_enum
    C = enumdc_e2_tdirclass(case)
    look = enumdc_e2_look
    return C, {"flag": issubclass(C, E.Flag), "mapkeys": look(lambda: list(C._member_map_.keys())),
               "names": look(lambda: list(C._member_names_)),
               "newm": look(lambda: C._new_member_ is not object.__new__),
               "init": look(lambda: C.__init_subclass__, lambda v: None),
               "mtype": look(lambda: C._member_type_ is object),
               "dirmix": look(lambda: dir(C._member_type_))}


def enumdc_e2_gmembers(rng):
    return {"fn": "enumdc.e2_members", "k": rng.randrange(0, 7),
            "var": rng.choice(["ok", "ok", "ok", "list", "tuple", "str", "int", "raise", "raiseK"])}


def enumdc_e2_membersclass(case):
    C = enumdc_e2_tclasses()[case["k"]]
    v = case["var"]
    if v != "ok":
        C._member_map_ = {"list": [1], "tuple": (1,), "str": "ab", "int": 3,
                          "raise": enumdc_E2Raiser("ValueError", "mv"),
                          "raiseK": enumdc_E2Raiser("KeyError", "'mk'")}[v]
    return C


def enumdc_e2_membersrun(C):
    """Make the proxy, then add a key to the mapping it wraps: a view shows it."""
    p = enumdc_enum.EnumType.__members__.fget(C)
    if isinstance(C.__dict__.get("_member_map_"), dict):
        C._member_map_["later_" + str(len(p))] = None
    return [k for k in p]


def enumdc_e2_membersdata(case):
    C = enumdc_e2_membersclass(case)
    m = enumdc_e2_look(lambda: C._member_map_, lambda v: None)
    try:
        mm = C._member_map_
        isinstance_map = not isinstance(mm, (list, tuple)) and hasattr(type(mm), "__getitem__")
        tn = type(mm).__name__
    except Exception:
        isinstance_map, tn = False, ""
    later = enumdc_e2_look(lambda: enumdc_e2_membersrun(enumdc_e2_membersclass(case)), lambda v: v)
    return {"map": m, "ismap": isinstance_map, "tpname": tn,
            "later": later if isinstance(later, list) and (not later or later[0] != "raise") else []}


def enumdc_e2_gpickle(rng):
    attrs = []
    for n in ("__class__", "_name_", "_value_"):
        if rng.random() < .9:
            attrs.append([0, n, rng.choice([3, "Q", "nm", ["raise", "ValueError", "pv"],
                                            ["raise", "KeyError", "'pk'"], ["raise", "AttributeError", n]])])
    return {"fn": "enumdc.e2_pickle", "which": rng.choice(["pk", "rx"]),
            "g": rng.choice(["builtin", "builtin", "rebind"]), "attrs": attrs}


def enumdc_e2gen(rng):
    r = rng.randrange(0, 10)
    if rng.random() < float(os.environ.get("ENUMDC_E2B", ".4")):
        r2 = rng.randrange(0, 12)
        if r2 < 5:
            c = enumdc_e2_gcls(rng)
            _, rows, own, o, e = enumdc_e2_clsrun(c)
            c.update({"cls": rows, "own": own, "object": o, "enum": e, "bases": list(range(0))})
            pool = enumdc_E2POOL
            allc, _, _, _, cid, _ = enumdc_e2_graph(tuple(pool[i] for i in c["idx"]))
            c["bases"] = [cid(pool[i]) for i in c["idx"]]
            return c
        if r2 < 8:
            c = enumdc_e2_gnew(rng)
            data, _, _ = enumdc_e2_newdata(c)
            c.update(data)
            return c
        if r2 < 9:
            c = enumdc_e2_gtdir(rng)
            c.update(enumdc_e2_tdirdata(c)[1])
            return c
        if r2 >= 10:
            if rng.random() < .5:
                c = enumdc_e2_gmembers(rng)
                c.update(enumdc_e2_membersdata(c))
                return c
            return enumdc_e2_gpickle(rng)
        k = rng.randrange(0, 8)
        C = enumdc_e2_tclasses()[k]
        return {"fn": "enumdc.e2_trepr", "k": k,
                "name": C.__name__, "flag": issubclass(C, enumdc_enum.Flag), "members": bool(C._member_names_)}
    if r < 5:
        n = rng.choice([0, 1, 1, 2, 2, 3, 4, 6, 70])
        vals = [enumdc_e2_gval(rng) for _ in range(n)]
        return {"fn": "enumdc.e2_gen", "vals": vals, "start": rng.choice([1, 0, "s", ["half", 3]])}
    if r < 8:
        names = rng.sample(["x", "y", "z", "w"], rng.randrange(0, 5))
        flags = [0, 1, 2, "", "s", None, ["boom", "KeyError", "'f'"]]
        fields = [[k, rng.choice(flags)] for k in names]
        attrs = []
        for k in names:
            if rng.random() < .9:
                attrs.append([0, k, rng.choice([0, 7, -3, "s", "q'r", None, ["tup", [1, "a"]], ["tup", [2]],
                                                ["boom", "ValueError", "rv"], ["raise", "AttributeError", "v"],
                                                ["raise", "KeyError", "'g'"]])])
        return {"fn": "enumdc.e2_dcrepr", "fields": "raise" if rng.random() < .05 else fields, "attrs": attrs}
    return enumdc_e2_gdir(rng)


def enumdc_e2run(case):
    E = enumdc_enum
    fn = case["fn"].split(".")[1]
    if fn == "e2_gen":
        vals = [enumdc_e2_val(v) for v in case["vals"]]
        start = enumdc_e2_val(case["start"])

        def go():
            r = E.Enum._generate_next_value_("x", start, len(vals), vals)
            return r if isinstance(r, int) and not isinstance(r, bool) else repr(r)
        return py_result(go)
    if fn == "e2_dcrepr":
        refs = enumdc_em_refs(case)
        fields = case["fields"]

        class F:
            def __init__(self, r):
                self.repr = r

        class D:
            def __getattribute__(self, n):
                if n == "__dataclass_fields__":
                    if fields == "raise":
                        raise KeyError("dcf")
                    return {k: F(enumdc_em_obj(v)) for k, v in fields}
                return getattr(refs[0], n)
        return py_result(lambda: E._dataclass_repr(D()))
    if fn == "e2_dir":
        _, m, _ = enumdc_e2_dirdata(case["spec"])
        return py_result(lambda: m.__dir__())
    if fn == "e2_cls":
        return enumdc_e2_clsrun(case)[0]
    if fn == "e2_new":
        data, (cd, mt, fe), oid = enumdc_e2_newdata(case)
        return py_result(lambda: (lambda r: [oid(r[0]), r[1], r[2]])(E.EnumType._find_new_(cd, mt, fe)))
    if fn == "e2_tdir":
        C, _ = enumdc_e2_tdirdata(case)
        return py_result(lambda: E.EnumType.__dir__(C))
    if fn == "e2_members":
        C = enumdc_e2_membersclass(case)
        return py_result(lambda: enumdc_e2_membersrun(C))
    if fn == "e2_pickle":
        refs = enumdc_em_refs(case)
        if case["which"] == "rx":
            return py_result(lambda: (lambda r: [enumdc_em_enc(r[0]), [enumdc_em_enc(x) for x in r[1]]])(
                E.Enum.__reduce_ex__(refs[0], 2)))
        if case["g"] == "rebind":
            E.getattr = 7
        try:
            return py_result(lambda: (lambda r: [r[0] is getattr, enumdc_em_enc(r[1][0]), enumdc_em_enc(r[1][1])])(
                E.pickle_by_enum_name(refs[0], 2)))
        finally:
            if case["g"] == "rebind":
                del E.getattr
    if fn == "e2_trepr":
        C = enumdc_e2_tclasses()[case["k"]]
        return {"ok": [repr(C), str(C.__signature__)]}
    raise ValueError(fn)


# ---- group 3: EnumType.__prepare__, global_enum, EnumType._convert_, _old_convert_ ----
enumdc_E3BOOM = [False]


class enumdc_E3AE(AttributeError):
    pass


enumdc_E3EXTRA = None


def enumdc_e3_pool():
    """The pool of group 2, then three enum classes whose `getattr(c, '_generate_next_value_')` raises KeyError('g'),
    raises a subclass of AttributeError (while enumdc_E3BOOM[0] is set), or gives a staticmethod object."""
    global enumdc_E2POOL, enumdc_E3EXTRA
    if enumdc_E2POOL is None:
        enumdc_E2POOL = enumdc_e2_pool()
    if enumdc_E3EXTRA is None:
        E = enumdc_enum

        class MBK(E.EnumType):
            def __getattribute__(cls, n):
                if n == "_generate_next_value_" and enumdc_E3BOOM[0]:
                    raise KeyError("g")
                return super().__getattribute__(n)

        class MBA(E.EnumType):
            def __getattribute__(cls, n):
                if n == "_generate_next_value_" and enumdc_E3BOOM[0]:
                    raise enumdc_E3AE("g")
                return super().__getattribute__(n)

        class EBK(E.Enum, metaclass=MBK):
            pass

        class EBA(E.Flag, metaclass=MBA):
            pass

        class ESM(E.Enum):
            _generate_next_value_ = staticmethod(staticmethod(lambda *a: 1))
        enumdc_E3EXTRA = [EBK, EBA, ESM]
    return enumdc_E2POOL + enumdc_E3EXTRA


def enumdc_e3_gprep(rng):
    pool = enumdc_e3_pool()
    idx = [rng.randrange(len(pool)) for _ in range(rng.choice([0, 0, 1, 1, 1, 2, 3]))]
    if idx and rng.random() < .7:
        idx[-1] = rng.choice([11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 21, 22, 23])
    return {"fn": "enumdc.e3_prep", "idx": idx, "none": (not idx) and rng.random() < .4}


def enumdc_e3_prepdata(case):
    E = enumdc_enum
    pool = enumdc_e3_pool()
    bases = tuple(pool[i] for i in case["idx"])
    allc, objs, rows, own, cid, oid = enumdc_e2_graph(bases)
    enumdc_E3BOOM[0] = True
    try:
        gat = []
        for c in allc:
            if isinstance(c, E.EnumType):
                try:
                    gat.append(["ok", oid(getattr(c, "_generate_next_value_"))])
                except Exception as e:
                    gat.append(["exc", type(e).__name__, str(e)])
            else:
                gat.append(["exc", "AttributeError", "x"])
        saved = E.Enum
        if case["none"]:
            E.Enum = None
        try:
            def go():
                d = E.EnumType.__prepare__("N", bases)
                g = d.__dict__["_generate_next_value"] if "_generate_next_value" in d.__dict__ else "absent"
                return [[[k, oid(v)] for k, v in d.items()], g if isinstance(g, str) else oid(g), d._cls_name,
                        list(d._member_names), len(d._last_values), list(d._ignore), d._auto_called]
            r = py_result(go)
        finally:
            E.Enum = saved
    finally:
        enumdc_E3BOOM[0] = False
    sm = [[i, oid(o.__func__)] for i, o in enumerate(list(objs)) if isinstance(o, staticmethod)]
    data = {"cls": rows, "bases": [cid(b) for b in bases], "object": cid(object), "enum": cid(E.Enum), "gat": gat,
            "sm": sm}
    return r, data


enumdc_E3CFG = {}
enumdc_E3MISSING = object()


class enumdc_E3TE(TypeError):
    pass


def enumdc_e3_exc(c, msg):
    return {"TypeError": TypeError, "enumdc_E3TE": enumdc_E3TE, "ValueError": ValueError, "KeyError": KeyError}[c](msg)


class enumdc_E3Boom:
    def __bool__(self):
        raise ValueError("b")


class enumdc_E3KB:
    def keys(self):
        raise TypeError("k")


class enumdc_E3IB:
    def __init__(self, m, j):
        self.m, self.j = m, j

    def keys(self):
        return list(self.m)

    def __getitem__(self, k):
        if list(self.m).index(k) >= self.j:
            raise KeyError(k)
        return self.m[k]


class enumdc_E3DS(dict):
    """A dict subclass keeping dict.__iter__: dict.update copies its stored items, never calling these."""

    def keys(self):
        raise TypeError("no keys")

    def __getitem__(self, k):
        return 42


class enumdc_E3DI(dict):
    """A dict subclass overriding __iter__: dict.update goes through keys() and __getitem__."""

    def __iter__(self):
        return iter(dict.keys(self))

    def __getitem__(self, k):
        return 42


class enumdc_E3KN:
    def keys(self):
        return 5


class enumdc_E3HB:
    @property
    def keys(self):
        raise ValueError("hb")


class enumdc_E3HA:
    def __init__(self, m):
        self.m = m

    @property
    def keys(self):
        raise AttributeError("ha")

    def __iter__(self):
        return iter(list(self.m.items()) + [("zz", 1, 2)])


class enumdc_E3LV:
    def __init__(self, m):
        self.m, self.ks = m, list(m)

    def keys(self):
        return self.ks

    def __getitem__(self, k):
        if self.ks and k == self.ks[0] and "zz" not in self.ks:
            self.ks.append("zz")
        return self.m[k] if k in self.m else 7


class enumdc_E3Hook:
    def __getattribute__(cls, n):
        cfg = enumdc_E3CFG.get(id(cls))
        if cfg is not None and n in cfg:
            a = cfg[n]
            if a == "boom":
                raise ValueError("m" if n == "__module__" else "mm")
            real = super().__getattribute__(n)
            if a == "dict":
                return dict(real)
            if a == "pairs":
                return list(real.items())
            if a == "keysboom":
                return enumdc_E3KB()
            if a.startswith("itemboom:"):
                return enumdc_E3IB(real, int(a[9:]))
            if a == "dsub":
                return enumdc_E3DS(real)
            if a == "diter":
                return enumdc_E3DI(real)
            if a == "frozen":
                return frozendict(real)
            if a == "keysni":
                return enumdc_E3KN()
            if a == "hasboom":
                return enumdc_E3HB()
            if a == "hasae":
                return enumdc_E3HA(real)
            if a == "live":
                return enumdc_E3LV(real)
            if a == "seqni":
                return list(real.items()) + [5]
            return real
        return super().__getattribute__(n)

    def __setattr__(cls, n, v):
        cfg = enumdc_E3CFG.get(id(cls))
        if cfg is not None and cfg.get("set" + n):
            raise ValueError(n)
        super().__setattr__(n, v)


class enumdc_E3MetaG(enumdc_E3Hook, enumdc_enum.EnumType):
    pass


class enumdc_E3MetaP(enumdc_E3Hook, type):
    pass


enumdc_E3BASES = None


def enumdc_e3_mkcls(kind, modattr):
    global enumdc_E3BASES
    E = enumdc_enum
    if enumdc_E3BASES is None:
        class GE(E.Enum, metaclass=enumdc_E3MetaG):
            pass

        class GF(E.Flag, metaclass=enumdc_E3MetaG):
            pass

        class GI(E.IntEnum, metaclass=enumdc_E3MetaG):
            pass

        class GIF(E.IntFlag, metaclass=enumdc_E3MetaG):
            pass
        enumdc_E3BASES = {"enum": GE, "flag": GF, "intenum": GI, "intflag": GIF}
    if kind == "plain":
        return enumdc_E3MetaP("P", (), {"__module__": modattr})
    return enumdc_E3BASES[kind]("X", [("A", 1), ("B", 2), ("C", 4)], module=modattr)


class enumdc_E3V:
    """A value: `==` raises `eq(...)` when set (else NotImplemented), `<`/`>` raise `lt(...)` when set (else
    NotImplemented), `__set_name__` raises ValueError('sn') when `sn`."""

    def __init__(self, eq, lt, sn):
        self.eq, self.lt, self.sn = eq, lt, sn

    def __eq__(self, o):
        if self.eq:
            raise enumdc_e3_exc(self.eq, "eq")
        return NotImplemented

    def __lt__(self, o):
        if self.lt:
            raise enumdc_e3_exc(self.lt, "lt")
        return NotImplemented

    __gt__ = __lt__
    __hash__ = object.__hash__

    def __set_name__(self, owner, name):
        if self.sn:
            raise ValueError("sn")


class enumdc_E3Src:
    def __init__(self, boom):
        if boom:
            self.boom = True

    def __getattribute__(self, n):
        if n == "__dict__" and "boom" in object.__getattribute__(self, "__dict__"):
            raise RuntimeError("d")
        return object.__getattribute__(self, n)


class enumdc_E3DB:
    @property
    def __dict__(self):
        raise RuntimeError("d")


def enumdc_e3_gtruth(rng):
    return rng.choice(["T", "F", "boom", "0", "x", "1"])


def enumdc_e3_truthval(t):
    return {"T": True, "F": False, "boom": enumdc_E3Boom(), "0": 0, "x": "x", "1": 1}[t]


def enumdc_e3_gmods(rng):
    mods = {}
    for k in ("pf_e3_mod", "pf_e3_mod2"):
        r = rng.random()
        if r < .8 or k == "pf_e3_mod" and r < .93:
            mods[k] = "mod"
        elif r < .95:
            mods[k] = "dictboom"
    return mods


def enumdc_e3_gclsspec(rng):
    kind = rng.choice(["enum", "flag", "intenum", "intflag", "plain", "enum", "flag"])
    modattr = rng.choice(["pf_e3_mod"] * 5 + ["pf_e3_mod2", "pf_e3_mod2", "pf_e3_nomod", 5])
    cfg = {}
    if rng.random() < .1:
        cfg["__module__"] = "boom"
    if kind != "plain" and rng.random() < .4:
        cfg["__members__"] = rng.choice(["dict", "pairs", "keysboom", "itemboom:0", "itemboom:1", "itemboom:2",
                                         "boom", "dsub", "diter", "frozen", "keysni", "hasboom", "hasae", "live",
                                         "seqni"])
    for n in ("__repr__", "__str__"):
        if rng.random() < .08:
            cfg["set" + n] = True
    return {"kind": kind, "modattr": modattr, "cfg": cfg}


def enumdc_e3_clsdata(spec):
    E = enumdc_enum
    X = enumdc_e3_mkcls(spec["kind"], spec["modattr"])
    return X, {"flag": issubclass(X, E.Flag), "repr": issubclass(X, E.ReprEnum),
               "names": list(X._member_map_) if spec["kind"] != "plain" else []}


def enumdc_e3_enc(v, objs):
    E = enumdc_enum
    if v is None:
        return None
    if v is E.global_flag_repr:
        return "gf"
    if v is E.global_enum_repr:
        return "ge"
    if v is E.global_str:
        return "gs"
    for i, o in enumerate(objs):
        if v is o:
            return ["o", i]
    if isinstance(v, E.Enum):
        return "m:" + v._name_
    if isinstance(v, type):
        return "cls"
    if isinstance(v, bool):
        return "?"
    if isinstance(v, int):
        return v
    if isinstance(v, float):
        return ["f", int(v * 2)]
    if isinstance(v, str):
        return "s:" + v
    return "?"


def enumdc_e3_modsetup(case, objs):
    import types as T
    saved = {k: enumdc_sys.modules.get(k, enumdc_E3MISSING) for k in ("pf_e3_mod", "pf_e3_mod2", "pf_e3_nomod")}
    for k in saved:
        enumdc_sys.modules.pop(k, None)
    mods = {}
    for k, kind in case["mods"].items():
        if kind == "mod":
            m = T.ModuleType(k)
            for n, v in case["preset"].get(k, []):
                m.__dict__[n] = enumdc_e3_val(v, objs)
        else:
            m = enumdc_E3DB()
        enumdc_sys.modules[k] = m
        mods[k] = m
    return saved, mods


def enumdc_e3_modrestore(saved):
    for k, v in saved.items():
        if v is enumdc_E3MISSING:
            enumdc_sys.modules.pop(k, None)
        else:
            enumdc_sys.modules[k] = v


def enumdc_e3_val(v, objs):
    if v is None or isinstance(v, int):
        return v
    if isinstance(v, str):
        return v[2:]
    k = v[0]
    if k == "f":
        return v[1] / 2
    if k == "o":
        return objs[v[1]]
    raise ValueError(v)


def enumdc_e3_nss(mods, src, objs):
    out = []
    for k in ("pf_e3_mod", "pf_e3_mod2"):
        m = mods.get(k)
        if isinstance(m, enumdc_types.ModuleType):
            out.append([[n, enumdc_e3_enc(v, objs)] for n, v in m.__dict__.items()])
        else:
            out.append(None)
    out.append(None if src is None else [[n, enumdc_e3_enc(v, objs)] for n, v in src.items()])
    return out


def enumdc_e3_gglob(rng):
    c = {"fn": "enumdc.e3_glob", "mods": enumdc_e3_gmods(rng), "objs": [],
         "preset": {"pf_e3_mod": [["A", 99]] if rng.random() < .3 else []}, "cls": enumdc_e3_gclsspec(rng),
         "us": None if rng.random() < .4 else enumdc_e3_gtruth(rng)}
    c.update(enumdc_e3_clsdata(c["cls"])[1])
    return c


def enumdc_e3_globrun(case):
    E = enumdc_enum
    objs = []
    saved, mods = enumdc_e3_modsetup(case, objs)
    try:
        X, _ = enumdc_e3_clsdata(case["cls"])
        enumdc_E3CFG[id(X)] = case["cls"]["cfg"]
        try:
            if case["us"] is None:
                out = py_result(lambda: E.global_enum(X) is X)
            else:
                us = enumdc_e3_truthval(case["us"])
                out = py_result(lambda: E.global_enum(X, update_str=us) is X)
        finally:
            del enumdc_E3CFG[id(X)]
        d = type.__getattribute__(X, "__dict__")
        rs = [enumdc_e3_enc(d.get(n), objs) if d.get(n) in (E.global_flag_repr, E.global_enum_repr, E.global_str)
              else "other" for n in ("__repr__", "__str__")]
        return {"ok": [out, rs, enumdc_e3_nss(mods, None, objs)]}
    finally:
        enumdc_e3_modrestore(saved)


# ---- _convert_ and _old_convert_ ----

enumdc_E3NAMES = ["a", "b", "c", "d", "e", "Zed", "__x__", "_s_", "__module__", "B2", "aa"]


def enumdc_e3_gvals(rng, n, objs):
    out = []
    for _ in range(n):
        r = rng.random()
        if r < .35:
            out.append(rng.choice([0, 1, -1, 2, 3, 5, 2 ** 63, -2 ** 64, rng.randrange(-5, 6)]))
        elif r < .5:
            out.append(["f", rng.randrange(-8, 9)])
        elif r < .58:
            out.append("s:" + rng.choice(["x", "y", ""]))
        elif r < .62:
            out.append(None)
        elif r < .72 and objs:
            out.append(["o", rng.randrange(len(objs))])
        else:
            if rng.random() < .1:
                objs.append(["nan"])
            else:
                objs.append(["v", rng.choice(["", "", "", "TypeError", "enumdc_E3TE", "ValueError"]),
                             rng.choice(["", "", "TypeError", "enumdc_E3TE", "ValueError", "KeyError"]),
                             rng.random() < .1])
            out.append(["o", len(objs) - 1])
    return out


def enumdc_e3_mkobjs(specs):
    out = []
    for s in specs:
        if s[0] == "nan":
            out.append(float("nan"))
        else:
            out.append(enumdc_E3V(s[1], s[2], s[3]))
    return out


def enumdc_e3_gconv(rng):
    objs = []
    which = rng.choice(["new", "new", "old"])
    mods = enumdc_e3_gmods(rng)
    names = rng.sample(enumdc_E3NAMES, rng.randrange(0, 7))
    vals = enumdc_e3_gvals(rng, len(names), objs)
    srckind = rng.choice([None, None, None, "obj", "0", "boom", "srcboom"])
    sitems = []
    if srckind == "obj":
        snames = rng.sample(enumdc_E3NAMES, rng.randrange(0, 6))
        sitems = [list(p) for p in zip(snames, enumdc_e3_gvals(rng, len(snames), objs))]
    allnames = (["__name__", "__doc__", "__package__", "__loader__", "__spec__"] + names if srckind != "obj"
                else [p[0] for p in sitems])
    acts = {}
    for n in allnames:
        r = rng.random()
        acts[n] = ("T" if r < .6 else "F" if r < .96 else
                   rng.choice(["raise", "boom", "mutate", "rep:" + rng.choice(allnames), "T"]))
    cls = enumdc_e3_gclsspec(rng)
    c = {"fn": "enumdc.e3_conv", "which": which, "mods": mods, "objs": objs,
         "preset": {"pf_e3_mod": [list(p) for p in zip(names, vals)]},
         "module": rng.choice(["pf_e3_mod"] * 10 + ["pf_e3_mod2", "pf_e3_mod2", "pf_e3_nomod", 5]),
         "name": rng.choice(["NewE", "a", "__x__"]), "src": srckind, "sitems": sitems, "acts": acts,
         "bnd": rng.choice([None, None, None, "strict", "0", "keep", "boom"]),
         "glob": rng.choice([None, None, "T", "T", "F", "0", "boom"]), "cls": cls}
    c.update(enumdc_e3_clsdata(cls)[1])
    return c


class enumdc_E3F:
    def __init__(self, acts, target):
        self.acts, self.target = acts, target

    def __call__(self, name):
        a = self.acts.get(name, "F")
        if a == "raise":
            raise ValueError("f")
        if a == "boom":
            return enumdc_E3Boom()
        if a == "mutate":
            self.target["zz"] = 1
            return True
        if a.startswith("rep:"):
            self.target[a[4:]] = 77
            return True
        return a == "T"


def enumdc_e3_convrun(case):
    E = enumdc_enum
    objs = enumdc_e3_mkobjs(case["objs"])
    saved, mods = enumdc_e3_modsetup(case, objs)
    log = []
    try:
        X, _ = enumdc_e3_clsdata(case["cls"])
        sk = case["src"]
        src = None
        if sk is None:
            source = None
        elif sk == "obj" or sk == "srcboom":
            source = enumdc_E3Src(sk == "srcboom")
            if sk == "obj":
                src = source.__dict__
                for n, v in case["sitems"]:
                    src[n] = enumdc_e3_val(v, objs)
        else:
            source = enumdc_e3_truthval(sk)
        m0 = mods.get(case["module"]) if isinstance(case["module"], str) else None
        target = src if sk == "obj" else (m0.__dict__ if isinstance(m0, enumdc_types.ModuleType) else {})
        filt = enumdc_E3F(case["acts"], target)
        kw = {}
        if case["src"] is not None:
            kw["source"] = source
        if case["bnd"] is not None:
            kw["boundary"] = {"strict": E.STRICT, "keep": E.KEEP}.get(case["bnd"]) or enumdc_e3_truthval(case["bnd"])
        real_type = type

        def rec_type(*a):
            if len(a) == 3:
                log.append(["mk", a[0], [[k, enumdc_e3_enc(v, objs)] for k, v in a[2].items()]])
            return real_type(*a)

        def rec_simple(etype=None, *, boundary=None, use_args=None):
            def conv(tmp):
                log.append(["se", etype is E.Enum, enumdc_e3_enc(boundary, objs)])
                return X
            return conv

        class ET:
            def __call__(self, name, members, module=None, boundary=None):
                log.append(["call", name, [[k, enumdc_e3_enc(v, objs)] for k, v in members],
                            enumdc_e3_enc(module, objs), enumdc_e3_enc(boundary, objs)])
                return X
        enumdc_E3CFG[id(X)] = case["cls"]["cfg"]
        try:
            if case["which"] == "new":
                if case["glob"] is not None:
                    kw["as_global"] = enumdc_e3_truthval(case["glob"])
                E.type = rec_type
                E._simple_enum, saved_se = rec_simple, E._simple_enum
                try:
                    out = py_result(lambda: E.Enum._convert_(case["name"], case["module"], filt, **kw) is X)
                finally:
                    del E.type
                    E._simple_enum = saved_se
            else:
                out = py_result(lambda: E._old_convert_(ET(), case["name"], case["module"], filt, **kw) is X)
        finally:
            del enumdc_E3CFG[id(X)]
        d = type.__getattribute__(X, "__dict__")
        rs = [enumdc_e3_enc(d.get(n), objs) if d.get(n) in (E.global_flag_repr, E.global_enum_repr, E.global_str)
              else "other" for n in ("__repr__", "__str__")]
        return {"ok": [out, rs, log, enumdc_e3_nss(mods, src, objs)]}
    finally:
        enumdc_e3_modrestore(saved)


def enumdc_e3gen(rng):
    r = rng.random()
    if r < float(os.environ.get("ENUMDC_E3PREP", ".3")):
        c = enumdc_e3_gprep(rng)
        c.update(enumdc_e3_prepdata(c)[1])
        return c
    if r < float(os.environ.get("ENUMDC_E3GLOB", ".55")):
        return enumdc_e3_gglob(rng)
    return enumdc_e3_gconv(rng)


def enumdc_e3run(case):
    fn = case["fn"].split(".")[1]
    if fn == "e3_prep":
        return enumdc_e3_prepdata(case)[0]
    if fn == "e3_glob":
        return enumdc_e3_globrun(case)
    if fn == "e3_conv":
        return enumdc_e3_convrun(case)
    raise ValueError(fn)


# ---- group 4: EnumType.__new__ ----
enumdc_E4REC = {}


class enumdc_E4Hook(type):
    """Next after EnumType in the metaclass's mro: `super().__new__` in EnumType.__new__ lands here, so the namespace
    passed to type.__new__ and the class right after it can be recorded."""
    def __new__(mcls, name, bases, ns, **kw):
        rec = enumdc_E4REC
        rec["arg"] = rec["enc"](list(ns.items()))
        rec["kw"] = sorted(kw)
        if rec.get("tnfail"):
            rec["tn"] = ["exc", "RuntimeError", "tn"]
            raise RuntimeError("tn")
        try:
            c = super().__new__(mcls, name, bases, ns, **kw)
        except Exception as e:
            rec["tn"] = ["exc", type(e).__name__, str(e)]
            raise
        rec["tn"] = ["ok", rec["snap"](c)]
        return c


class enumdc_E4M(enumdc_enum.EnumType, enumdc_E4Hook):
    pass


enumdc_E4KINDS = {
    "enum": lambda E: (E.Enum,), "int": lambda E: (E.IntEnum,), "str": lambda E: (E.StrEnum,),
    "flag": lambda E: (E.Flag,), "intflag": lambda E: (E.IntFlag,), "mixint": lambda E: (int, E.Enum),
    "mixstr": lambda E: (str, E.Enum), "mixintflag": lambda E: (int, E.Flag), "repr": lambda E: (E.ReprEnum,),
    "reprint": lambda E: (int, E.ReprEnum), "none": lambda E: (), "mixfloat": lambda E: (float, E.Enum),
}
enumdc_E4METH = ["__repr__", "__str__", "__format__", "__reduce_ex__"]
enumdc_E4FOPS = ["__or__", "__and__", "__xor__", "__ror__", "__rand__", "__rxor__", "__invert__"]
enumdc_E4NAMES = (enumdc_E4METH + enumdc_E4FOPS +
                  ["__new__", "__new_member__", "_boundary_", "_generate_next_value_", "_iter_member_by_def_"])
enumdc_E4MEM = ["A", "B", "C", "D", "E", "F"]


def enumdc_e4_gval(rng, kind):
    flag = "flag" in kind
    r = rng.random()
    if r < .06:
        return ["none"]
    if r < .12:
        return ["auto"]
    if r < .2:
        if flag:
            return ["t", [rng.randrange(-5, 9), rng.choice(["x", 1])]]
        return ["t", [rng.randrange(0, 4), rng.randrange(0, 4)]]
    if kind in ("str", "mixstr") or (r < .28 and (not flag or r < .23)):
        return ["s", rng.choice(["a", "b", "c", "1", "2", "a"])]
    if flag:
        return ["i", rng.choice([1, 2, 4, 8, 3, 6, 7, 0, -1, -2, -3, -8, 16, 5, rng.randrange(-20, 40)])]
    return ["i", rng.randrange(-3, 6)]


def enumdc_e4_gen(rng):
    kind = rng.choice(list(enumdc_E4KINDS) + ["flag", "flag", "intflag", "enum", "int"])
    body = []
    names = rng.sample(enumdc_E4MEM, rng.randrange(0, 5))
    if rng.random() < .07:
        names.insert(rng.randrange(len(names) + 1), rng.choice(["mro", ""]))
    if rng.random() < .03:
        names[0:0] = ["mro", ""]
    ign = []
    if rng.random() < .15:
        ign = rng.sample(["X", "Y", "Z"], rng.randrange(1, 3))
        body.append(["_ignore_", ["s", " ".join(ign)] if rng.random() < .5 else ["l", ign]])
    if rng.random() < .15:
        body.append(["_generate_next_value_", ["fn", "gnv"] if rng.random() < .6 else ["smfn", "gnv"]])
    if rng.random() < .15:
        body.append(["__new__", ["new", "int" if kind in ("int", "mixint", "intflag", "mixintflag", "reprint")
                                 else "str" if kind in ("str", "mixstr") else "obj"]])
    for n in names:
        body.append([n, enumdc_e4_gval(rng, kind)])
        if ign and rng.random() < .3:
            body.append([rng.choice(ign), ["i", 9]])
    for m in enumdc_E4METH + ["__or__", "__invert__"]:
        if rng.random() < .08:
            body.append([m, ["fn", m]])
    if rng.random() < .3:
        order = list(names)
        r = rng.random()
        if r < .3 and order:
            rng.shuffle(order)
        elif r < .45 and order:
            order.pop(rng.randrange(len(order)))
        elif r < .55:
            order.append(rng.choice(enumdc_E4MEM + ["Q"]))
        sep = rng.choice([" ", ",", ", ", "  "])
        body.append(["_order_", ["s", sep.join(order)] if rng.random() < .75 else ["l", order]])
    raw = []
    if names and rng.random() < .04:
        raw.append(["del", rng.choice(names)])
    if names and rng.random() < .04:
        raw.append(["ign", [rng.choice(names), "X"]])
    bnd = None
    if rng.random() < .3:
        bnd = rng.choice(["strict", "conform", "eject", "keep", "zero"])
    return {"fn": "enumdc.e4_new", "kind": kind, "body": body, "raw": raw, "bnd": bnd,
            "simple": rng.random() < .04, "tnfail": rng.random() < .04, "kw": rng.random() < .03}


def enumdc_e4_obj(v, fns):
    E = enumdc_enum
    tag = v[0]
    if tag == "none":
        return None
    if tag == "auto":
        return E.auto()
    if tag == "t":
        return tuple(v[1])
    if tag in ("s", "i"):
        return v[1]
    if tag == "l":
        return list(v[1])
    if tag in ("fn", "smfn"):
        f = fns.setdefault(v[1], (lambda *a, **k: 1))
        return staticmethod(f) if tag == "smfn" else f
    if tag == "new":
        base = {"int": int, "str": str, "obj": object}[v[1]]

        def __new__(cls, *args):
            if base is object:
                o = object.__new__(cls)
            elif base is str:
                o = str.__new__(cls, *args[:1])
            else:
                o = int.__new__(cls, len(args))
            o._value_ = args[0] if len(args) == 1 else args
            return o
        fns["__new__"] = __new__
        return __new__
    raise ValueError(v)


def enumdc_e4_exec(case):
    """Build the class of `case` with the recording metaclass; gives (the harness result, the data for the model)."""
    E = enumdc_enum
    bases = enumdc_E4KINDS[case["kind"]](E)
    allc, objs, rows, own, cid, oid = enumdc_e2_graph(bases + (E.Flag, E.ReprEnum))
    for c in list(allc) + [type(None), E.FlagBoundary, E.EnumType]:
        for v in vars(c).values():
            oid(v)
            if isinstance(v, (staticmethod, classmethod)):
                oid(v.__func__)
    for v in (E.STRICT, E.CONFORM, E.EJECT, E.KEEP, E._dataclass_repr, None.__new__, object.__new__, E.Enum.__new__,
              enumdc_E4M):
        oid(v)
    newbox = []

    def enc(v):
        if v is None:
            return ["none"]
        if type(v) is bool:
            return ["b", v]
        if type(v) is int:
            return ["i", v]
        if type(v) is str:
            return ["s", v]
        if type(v) is tuple:
            return ["t", [enc(x) for x in v]]
        if isinstance(v, type):
            return ["c", cid(v)]
        if newbox and isinstance(v, newbox[0]):
            return ["m", v._name_]
        if type(v) is E._proto_member:
            return ["p", enc(v.value)]
        if type(v) is enumdc_types.MethodType:
            return ["bm", enc(v.__func__), enc(v.__self__)]
        for i, x in enumerate(objs):
            if x is v:
                return ["r", i]
        if type(v) is staticmethod:
            return ["sm", enc(v.__func__)]
        if type(v) is list:
            return ["f", "list"]
        if type(v) is dict:
            return ["f", "dict"]
        return ["r", oid(v)]

    def encitems(items):
        return [[k, enc(v)] for k, v in items]

    def ga(c, n):
        try:
            return ["ok", enc(getattr(c, n))]
        except Exception as e:
            return ["exc", type(e).__name__, str(e)]

    def snap(c):
        newbox.append(c)
        mm = c.__dict__.get("_member_map_", {})
        return {"c": cid(c), "items": encitems(c.__dict__.items()), "mro": [cid(x) for x in c.__mro__],
                "mm": [[k, m._name_] for k, m in mm.items()], "names": list(c.__dict__.get("_member_names_", [])),
                "vals": [[m._name_, enc(m._value_)] for m in mm.values()],
                "inh": [[n, ga(c, n)] for n in enumdc_E4NAMES if n not in c.__dict__]}
    fns = {}
    rec = enumdc_E4REC
    rec.clear()
    rec["enc"] = encitems
    rec["snap"] = snap
    rec["tnfail"] = case["tnfail"]
    ns = enumdc_E4M.__prepare__("N", bases)
    for k, v in case["body"]:
        ns[k] = enumdc_e4_obj(v, fns)
    for op in case["raw"]:
        if op[0] == "del":
            if op[1] in ns:
                dict.__delitem__(ns, op[1])
        else:
            dict.__setitem__(ns, "_ignore_", list(op[1]))
    for f in fns.values():
        oid(f)
    lists = [[oid(v), list(v)] for k, v in ns.items()
             if type(v) in (list, tuple) and all(type(x) is str for x in v)]
    inp = [encitems(ns.items()), list(ns._member_names)]
    bnd = {None: None, "strict": E.STRICT, "conform": E.CONFORM, "eject": E.EJECT, "keep": E.KEEP,
           "zero": 0}[case["bnd"]]
    kw = {}
    if bnd is not None:
        kw["boundary"] = bnd
    if case["simple"]:
        kw["_simple"] = True
    if case["kw"]:
        kw["extra"] = 1
    setorder = list(set(ns._member_names) & {"mro", ""})
    data = {"cls": rows, "own": own, "object": cid(object), "enum": cid(E.Enum), "flag": cid(E.Flag),
            "reprenum": cid(E.ReprEnum), "bases": [cid(b) for b in bases], "meta": oid(enumdc_E4M),
            "dcrepr": oid(E._dataclass_repr),
            "k": [oid(None.__new__), oid(object.__new__), oid(E.Enum.__new__)],
            "ga": [[cid(c), n, ga(c, n)] for c in list(allc) for n in enumdc_E4NAMES],
            "sms": [i for i, o in enumerate(objs) if type(o) is staticmethod],
            "truth": [[i, bool(o)] for i, o in enumerate(objs) if isinstance(o, E.FlagBoundary)],
            "lists": lists, "inp": inp, "setorder": setorder,
            "bndo": None if bnd is None else enc(bnd), "kwnames": sorted(kw.keys() - {"boundary", "_simple"})}
    try:
        cls = enumdc_E4M("N", bases, ns, **kw)
        res = ["ok", encitems(cls.__dict__.items())]
    except Exception as e:
        res = ["exc", type(e).__name__, str(e)]
    data["tn"] = rec.get("tn")
    return {"ok": [rec.get("arg"), rec.get("kw", []), res]}, data


def enumdc_e4gen(rng):
    for _ in range(50):
        c = enumdc_e4_gen(rng)
        try:
            _, data = enumdc_e4_exec(c)
        except Exception:
            continue
        c.update(data)
        return c
    return None


# ---- group 5: _simple_enum ----
def enumdc_e5_gnv(name, start, count, last_values):
    if name == "E":
        raise ValueError("gnv")
    return count * 1000 + len(last_values) * 10 + len(name)


class enumdc_E5GEnum(enumdc_enum.Enum):
    _generate_next_value_ = staticmethod(enumdc_e5_gnv)


enumdc_E5KINDS = {"enum": lambda E: E.Enum, "int": lambda E: E.IntEnum, "str": lambda E: E.StrEnum,
                  "flag": lambda E: E.Flag, "intflag": lambda E: E.IntFlag, "genum": lambda E: enumdc_E5GEnum}
enumdc_E5METH = ["__repr__", "__str__", "__format__", "__reduce_ex__"]
enumdc_E5FOPS = ["__or__", "__xor__", "__and__", "__ror__", "__rxor__", "__rand__", "__invert__"]
enumdc_E5ET = ["_use_args_", "_member_type_", "_generate_next_value_", "_value_repr_", "_boundary_"] + enumdc_E5METH
enumdc_E5INH = enumdc_E5METH + ["__new__", "_iter_member_by_def_"]
enumdc_E5MEM = ["A", "B", "C", "D", "E", "F"]


def enumdc_e5_gval(rng, flag, strlike):
    r = rng.random()
    if r < .05:
        return ["none"]
    if r < .13:
        return ["auto"]
    if r < .2:
        return ["t", [rng.randrange(0, 4) for _ in range(rng.choice([0, 1, 1, 1, 2, 2, 3]))]]
    if r < .23:
        return ["l", [rng.randrange(0, 3)]]
    if r < .26:
        return ["b", rng.random() < .5]
    if r < .34 or (strlike and r < .85):
        return ["s", rng.choice(["a", "b", "1", "12", "-3", "a"])]
    if flag:
        return ["i", rng.choice([1, 2, 4, 8, 3, 6, 7, 0, -1, -2, -8, 16, 5, rng.randrange(-20, 40)])]
    return ["i", rng.randrange(-3, 6)]


def enumdc_e5_gen(rng):
    kind = rng.choice(list(enumdc_E5KINDS) + ["flag", "intflag", "enum", "int"])
    flag = kind in ("flag", "intflag")
    names = rng.sample(enumdc_E5MEM, rng.randrange(0, 6))
    if rng.random() < .1:
        names.insert(rng.randrange(len(names) + 1), rng.choice(["name", "value"]))
    body = [[n, enumdc_e5_gval(rng, flag, kind == "str")] for n in names]
    for i in range(1, len(body)):
        if rng.random() < .2:
            body[i][1] = list(body[rng.randrange(i)][1])
    extras = []
    if rng.random() < .15:
        extras.append(["__doc__", ["s", "doc"] if rng.random() < .5 else ["none"]])
    if rng.random() < .1 and kind != "str":
        extras.append(["__new__", ["new", "int" if kind in ("int", "intflag") else "obj"]])
    if rng.random() < .1:
        extras.append(["__init__", ["init"]])
    if rng.random() < .15:
        extras.append([rng.choice(["_x_", "__x__", "_N__p", "_N__p__"]), ["i", 5]])
    if rng.random() < .15:
        extras.append([rng.choice(["f", "_q"]), ["fn"] if rng.random() < .6 else ["i", 3]])
    if rng.random() < .08:
        extras.append([rng.choice(enumdc_E5METH), ["fn"]])
    for e in extras:
        body.insert(rng.randrange(len(body) + 1), e)
    return {"fn": "enumdc.e5_simple", "kind": kind, "body": body,
            "ua": rng.choice(["none"] * 6 + [True, False, 0, 1]),
            "bnd": rng.choice([None] * 6 + ["strict", "keep", "conform", "eject", "zero"])}


def enumdc_e5_exec(case):
    """Decorate a class built from `case` with the real `_simple_enum`, `enum.type` recording the call of :1824;
    gives (the harness result, the data for the model)."""
    E = enumdc_enum
    objs = []

    def oid(o):
        for i, x in enumerate(objs):
            if x is o:
                return i
        objs.append(o)
        return len(objs) - 1
    etype = enumdc_E5KINDS[case["kind"]](E)
    for o in (None, object, int, str, E.Enum, E.Flag, E.auto, E._auto_null, etype, object.__new__, int.__new__,
              str.__new__, E.Enum.__new__, E.STRICT, E.CONFORM, E.EJECT, E.KEEP, enumdc_e5_gnv):
        oid(o)
    for c in list(etype.__mro__) + [E.Flag, E.Enum, E.StrEnum, E.FlagBoundary]:
        for v in vars(c).values():
            oid(v)
            if isinstance(v, (staticmethod, classmethod)):
                oid(v.__func__)
    newc = []

    def enc(v):
        if v is None:
            return ["none"]
        if type(v) is bool:
            return ["b", v]
        if type(v) is int:
            return ["i", v]
        if type(v) is str:
            return ["s", v]
        if type(v) is tuple:
            return ["t", [enc(x) for x in v]]
        if type(v) is list:
            return ["l", [enc(x) for x in v]]
        if type(v) is dict:
            return ["d", [[enc(k), enc(x)] for k, x in v.items()]]
        if newc and type(v) is newc[0]:
            return ["m", v.__dict__.get("_name_")]
        if type(v) is E.auto:
            return ["auto", enc(v.value)]
        if type(v) is E.property:
            return ["prop", v.name, enc(v.member)]
        if type(v) is enumdc_types.MethodType:
            return ["bm", enc(v.__func__), enc(v.__self__)]
        return ["r", oid(v)]

    def ga(o, n):
        try:
            return ["ok", enc(getattr(o, n))]
        except Exception as e:
            return ["exc", type(e).__name__, str(e)]

    def mkval(v):
        tag = v[0]
        if tag == "none":
            return None
        if tag == "auto":
            return E.auto()
        if tag == "t":
            return tuple(v[1])
        if tag == "l":
            return list(v[1])
        if tag in ("s", "i", "b"):
            return v[1]
        if tag == "fn":
            return lambda *a, **k: 1
        if tag == "init":
            def __init__(self, *args):
                if args and args[0] == 3:
                    raise ValueError("init")
            return __init__
        if tag == "new":
            base = v[1]

            def __new__(cls, *args):
                o = object.__new__(cls) if base == "obj" else int.__new__(cls, len(args))
                o._value_ = args[0] if len(args) == 1 else args
                return o
            return __new__
        raise ValueError(v)
    ns = {"__module__": "m", "__qualname__": "N"}
    for k, v in case["body"]:
        ns[k] = mkval(v)
    cls = type("N", (), ns)
    oid(cls)
    vals = list(cls.__dict__.values())
    for v in vals:
        if isinstance(v, (staticmethod, classmethod)):
            oid(v)
            oid(v.__func__)
        elif not isinstance(v, (type(None), bool, int, str, tuple, list, E.auto)):
            oid(v)
    mt = etype._member_type_
    gal = ([(etype, n) for n in enumdc_E5ET] + [(mt, n) for n in ["__new__"] + enumdc_E5METH] +
           [(object, n) for n in enumdc_E5METH] + [(E.Flag, n) for n in enumdc_E5FOPS] + [(E.Enum, "__new__"),
                                                                                      (E.auto, "value")])
    for v in vals:
        if not isinstance(v, (type(None), bool, int, str, tuple, list, E.auto)):
            gal += [(v, n) for n in ("__get__", "__set__", "__delete__", "__func__")]
    gtab = [[oid(o), n, ga(o, n)] for o, n in gal]

    def scan(n):
        found = None
        for base in etype.__mro__:
            attr = base.__dict__.get(n)
            if attr is not None:
                if isinstance(attr, (E.property, enumdc_types.DynamicClassAttribute)):
                    found = attr
                    break
                elif E._is_descriptor(attr):
                    found = attr
        return bool(found)
    items = [[k, enc(v)] for k, v in cls.__dict__.items()]
    rec = {}
    real_type = type

    def rec_type(*a, **kw):
        rec["body"] = [[k, enc(v)] for k, v in a[2].items()]
        try:
            c = real_type(*a, **kw)
        except Exception as e:
            rec["tn"] = ["exc", real_type(e).__name__, str(e)]
            raise
        newc.append(c)
        rec["tn"] = ["ok", oid(c), [[k, enc(v)] for k, v in c.__dict__.items()],
                     [[n, ga(c, n)] for n in enumdc_E5INH if n not in c.__dict__], [oid(x) for x in c.__mro__]]
        rec["cls"] = c
        return c
    bnd = {None: None, "strict": E.STRICT, "keep": E.KEEP, "conform": E.CONFORM, "eject": E.EJECT,
           "zero": 0}[case["bnd"]]
    kw = {}
    if case["ua"] != "none":
        kw["use_args"] = case["ua"]
    if bnd is not None:
        kw["boundary"] = bnd
    E.type = rec_type
    try:
        try:
            E._simple_enum(etype, **kw)(cls)
            res = ["ok"]
        except Exception as e:
            res = ["exc", type(e).__name__, str(e)]
    finally:
        del E.type
    c = rec.get("cls")
    final = None
    if c is not None:
        seen = []
        for m in c.__dict__.get("_member_map_", {}).values():
            if not any(m is x for x in seen):
                seen.append(m)
        final = [[[k, enc(v)] for k, v in c.__dict__.items()],
                 [[enc(m.__dict__.get("_name_")),
                   enc(m.__dict__["_value_"]) if "_value_" in m.__dict__ else ["missing"],
                   enc(m.__dict__.get("_sort_order_")), m.__dict__.get("__objclass__") is c] for m in seen]]
    fnew = cls.__dict__.get("__new__")
    data = {"items": items, "etype": oid(etype), "object": oid(object), "flag": oid(E.Flag), "enum": oid(E.Enum),
            "auto": oid(E.auto), "autonull": oid(E._auto_null),
            "objnew": oid(object.__new__), "intnew": oid(int.__new__), "strnew": oid(str.__new__),
            "gnvenum": oid(E.Enum.__dict__["_generate_next_value_"].__func__),
            "gnvstr": oid(E.StrEnum.__dict__["_generate_next_value_"].__func__),
            "gnvcustom": oid(enumdc_e5_gnv),
            "cnew": None if fnew is None else [oid(fnew.__func__), "int" if case["kind"] in ("int", "intflag") else "obj"],
            "init": oid(cls.__dict__["__init__"]) if "__init__" in cls.__dict__ else None,
            "ga": gtab, "mro": [oid(x) for x in etype.__mro__],
            "scan": [[k, scan(k)] for k, _ in case["body"]],
            "truth": [[i, bool(o)] for i, o in enumerate(objs) if isinstance(o, E.FlagBoundary)],
            "uao": None if case["ua"] == "none" else enc(case["ua"]),
            "bndo": None if bnd is None else enc(bnd), "tn": rec.get("tn")}
    return {"ok": [res, rec.get("body"), final]}, data


def enumdc_e5gen(rng):
    for _ in range(50):
        c = enumdc_e5_gen(rng)
        try:
            _, data = enumdc_e5_exec(c)
        except Exception:
            continue
        c.update(data)
        return c
    return None


# ---- dp_: _process_class built for real (Lib/dataclasses.py:1002-1250), against DcProcessDiff.lean ----
import typing as enumdc_typing  # noqa: E402

enumdc_DPFAC = [(lambda k: (lambda: k))(k) for k in range(10)]


def enumdc_dpnewfield(nm):
    f = enumdc_dc.field()
    f.name = nm
    f.type = int
    f._field_type = enumdc_dc._FIELD
    f.kw_only = False
    return f


def enumdc_dpmut(h, d):
    # The hook's change to the `fields` dict object (DcProcessDiff.lean's dpMutDict).
    if h == "pop":
        if d:
            d.pop(next(iter(d)))
    elif h == "poplast":
        if d:
            d.pop(list(d)[-1])
    elif h == "rev":
        items = list(d.items())
        d.clear()
        d.update(reversed(items))
    elif h in ("add", "addself"):
        if d:
            nm = "zz" if h == "add" else "self"
            d[nm] = enumdc_dpnewfield(nm)


class enumdc_DPMeta(type):
    log = None
    target = None
    hook = None

    def __setattr__(cls, n, v):
        if enumdc_DPMeta.log is not None:
            enumdc_DPMeta.log.append(["C" if cls is enumdc_DPMeta.target else "N", "set", n, enumdc_dpkind(v)])
        super().__setattr__(n, v)
        h = enumdc_DPMeta.hook
        if h and cls is enumdc_DPMeta.target:
            if n == "__dataclass_fields__" and h in ("pop", "add", "addself", "rev"):
                enumdc_dpmut(h, v)
            elif n == "__replace__" and h == "popr":
                enumdc_dpmut("poplast", cls.__dict__["__dataclass_fields__"])

    def __delattr__(cls, n):
        if enumdc_DPMeta.log is not None:
            enumdc_DPMeta.log.append(["C" if cls is enumdc_DPMeta.target else "N", "del", n, ""])
        super().__delattr__(n)


def enumdc_dpkind(v):
    if v is None:
        return "None"
    if isinstance(v, bool):
        return "b:%s" % v
    if isinstance(v, int):
        return "i:%d" % v
    if isinstance(v, str):
        return "s:" + v
    if isinstance(v, tuple):
        return "t:" + ",".join(enumdc_dpkind(x) for x in v)
    if isinstance(v, dict):
        return "d:" + ",".join(v)
    if isinstance(v, enumdc_dc._DataclassParams):
        return "params"
    if v is enumdc_dc._auto_docstring:
        return "autodoc"
    if callable(v) and hasattr(v, "__name__"):
        return "f:" + v.__name__
    return "?:" + type(v).__name__


enumdc_FT = enumdc_dc.Field._field_type
enumdc_FNAME = enumdc_dc.Field.name
# The armed field hook: [action, k, reads counted, target class] (DcProcessDiff.lean's DPS.fhook/fhookK/fcount).
enumdc_HFSTATE = [None, 0, 0, None]


def enumdc_hfact(h, d, own):
    # DcProcessDiff.lean's dpFieldAct on the `fields` dict object.
    if h == "pop":
        if d:
            d.pop(list(d)[-1])
    elif h == "add":
        d["zz"] = enumdc_dpnewfield("zz")
    elif h == "delre":
        if own in d:
            v = d.pop(own)
            d[own] = v
    elif h == "delre0":
        if d:
            k = next(iter(d))
            v = d.pop(k)
            d[k] = v
    elif h == "set":
        if own in d:
            d[own] = d[own]


class enumdc_HF(enumdc_dc.Field):
    """A Field subclass whose `_field_type` getter, once the target class has `__dataclass_fields__` in its own dict,
    counts the read and runs the armed action on that dict at the k-th read (every read for k == 0)."""
    __slots__ = ()

    @property
    def _field_type(self):
        st = enumdc_HFSTATE
        if st[0] is not None and st[3] is not None:
            d = st[3].__dict__.get("__dataclass_fields__")
            if d is not None:
                st[2] += 1
                if st[1] == 0 or st[1] == st[2]:
                    enumdc_hfact(st[0], d, enumdc_FNAME.__get__(self))
        return enumdc_FT.__get__(self)

    @_field_type.setter
    def _field_type(self, v):
        enumdc_FT.__set__(self, v)


def enumdc_hfcopy(f):
    h = enumdc_HF.__new__(enumdc_HF)
    for slot in enumdc_dc.Field.__slots__:
        desc = enumdc_dc.Field.__dict__[slot]
        try:
            desc.__set__(h, desc.__get__(f))
        except AttributeError:
            pass
    return h


def enumdc_dpfield(f):
    kw = {}
    if f["default"] is not None:
        kw["default"] = [] if f["unhash"] else f["default"]
    if f["factory"] is not None:
        kw["default_factory"] = enumdc_DPFAC[f["factory"]]
    kw["init"] = f["init"]
    kw["repr"] = f["repr"]
    kw["hash"] = f["hash"]
    kw["compare"] = f["compare"]
    if f["kw"] is not None:
        kw["kw_only"] = f["kw"]
    r = enumdc_dc.field(**kw)
    return enumdc_hfcopy(r) if f.get("hooked") else r


def enumdc_dpann(kind):
    return {"plain": int, "classvar": enumdc_typing.ClassVar[int], "initvar": enumdc_dc.InitVar[int],
            "kw": enumdc_dc.KW_ONLY}[kind]


def enumdc_dpbuild(case):
    bases = []
    for i, b in enumerate(case["bases"]):
        if b["plain"]:
            ns = {}
            if b["post"]:
                ns["__post_init__"] = lambda self, *a: None
            bases.append(enumdc_DPMeta("P%d" % i, (), ns))
        else:
            ns = {"__annotations__": {}}
            for f in b["fields"]:
                ns["__annotations__"][f["name"]] = enumdc_dpann(f["kind"])
                ns[f["name"]] = enumdc_dpfield(f)
            bases.append(enumdc_dc.dataclass(frozen=b["frozen"])(enumdc_DPMeta("B%d" % i, (), ns)))
    ns = {"__annotations__": {}}
    if case["module"] != "here":
        ns["__module__"] = case["module"]
    for a in case["anns"]:
        ns["__annotations__"][a["name"]] = enumdc_dpann(a["kind"])
        at = a["attr"]
        if at[0] == "value":
            ns[a["name"]] = at[1]
        elif at[0] == "list":
            ns[a["name"]] = []
        elif at[0] == "field":
            ns[a["name"]] = enumdc_dpfield(at[1])
    if case["stray"] is not None:
        ns[case["stray"]] = enumdc_dc.field()
    for d in case["defined"]:
        if d == "__hashnone__":
            ns["__hash__"] = None
        elif d == "__doc__":
            ns["__doc__"] = "D"
        elif d == "__docempty__":
            ns["__doc__"] = ""
        elif d == "__slots__":
            ns["__slots__"] = ()
        elif d == "__match_args__":
            ns["__match_args__"] = ("q",)
        else:
            ns[d] = (lambda n: (lambda *a, **k: n))(d)
            ns[d].__name__ = d
    return enumdc_DPMeta("C", tuple(bases), ns)


def enumdc_dpinit(fields, std_fields, kw_only_fields, frozen, has_post_init, self_name, func_builder, slots):
    # The `_init_fn` stub (its own row); DcProcessDiff.lean's dpInitFn builds the same text.
    func_builder.add_fn('__init__', [self_name] + [f.name for f in std_fields] + [f.name for f in kw_only_fields],
                        ['  # ' + ','.join(f.name for f in fields) + '|' + repr(frozen) + '|' + repr(has_post_init)
                         + '|' + repr(slots), '  pass'])


def enumdc_dprun(case):
    C = enumdc_dpbuild(case)
    txts = []

    def spy(txt, g, ns):
        txts.append(txt)
        return exec(txt, g, ns)
    enumdc_DPMeta.log = log = []
    enumdc_DPMeta.target = C
    enumdc_DPMeta.hook = case.get("hook")
    enumdc_HFSTATE[:] = [case.get("fhook"), case.get("fhookk", 0), 0, C]
    enumdc_dc.exec = spy
    real_init = enumdc_dc._init_fn
    enumdc_dc._init_fn = enumdc_dpinit
    try:
        r = enumdc_dc.dataclass(**case["params"])(C)
        enumdc_HFSTATE[:] = [None, 0, 0, None]
        out = ["ok", [[n, f._field_type.name, enumdc_dpkind(f.kw_only)] for n, f in r.__dataclass_fields__.items()]]
    except Exception as e:
        out = ["exc", type(e).__name__, str(e)]
    finally:
        del enumdc_dc.exec
        enumdc_HFSTATE[:] = [None, 0, 0, None]
        enumdc_dc._init_fn = real_init
        enumdc_DPMeta.log = None
        enumdc_DPMeta.target = None
        enumdc_DPMeta.hook = None
    return {"ok": [out, log, txts]}


def enumdc_dpparam(rng, p):
    return rng.choice([True, False, 0, 1, None]) if rng.random() < .1 else p


def enumdc_dpgen(rng):
    params = {"init": rng.random() < .85, "repr": rng.random() < .85, "eq": rng.random() < .85,
              "order": rng.random() < .2, "unsafe_hash": rng.random() < .15, "frozen": rng.random() < .25,
              "match_args": rng.random() < .85, "kw_only": rng.random() < .15, "slots": rng.random() < .12,
              "weakref_slot": rng.random() < .05}
    params = {k: enumdc_dpparam(rng, v) for k, v in params.items()}
    # `_add_slots` has its own difftest (d1/dc_class cases): slots stays false here, weakref_slot does not.
    params["slots"] = rng.choice([False, False, 0, None])
    bases = []
    for i in range(rng.choice([0, 0, 1, 1, 2])):
        if rng.random() < .2:
            bases.append({"plain": True, "post": rng.random() < .5})
        else:
            b = enumdc_gbase(rng)
            b["plain"] = False
            b["frozen"] = rng.choice([params["frozen"], params["frozen"], True, False, 0, None])
            bases.append(b)
    anns = []
    for name in rng.sample(["a", "b", "c", "e", "f", "self"], rng.randrange(0, 5)):
        kind = rng.choice(["plain", "plain", "plain", "plain", "classvar", "initvar"])
        r = rng.randrange(0, 7)
        if r <= 1:
            attr = ["missing"]
        elif r <= 3:
            attr = ["value", rng.randrange(0, 5)]
        elif r == 4 and rng.random() < .3:
            attr = ["list"]
        else:
            attr = ["field", enumdc_gfield(rng, name, kind)]
            if rng.random() < .9 and kind != "plain":
                attr[1]["factory"] = None
            if rng.random() < .9 and kind == "classvar":
                attr[1]["kw"] = None
        anns.append({"name": name, "kind": kind, "attr": attr})
    # A `Field` subclass whose `_field_type` getter changes the `fields` dict while :1142 or :1171 iterates it.
    fhook = None
    fl = [a for a in anns if a["attr"][0] == "field"]
    if fl and rng.random() < .3:
        rng.choice(fl)["attr"][1]["hooked"] = True
        fhook = rng.choice(["pop", "add", "delre", "delre", "delre0", "set"])
    if rng.random() < .15:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "_", "kind": "kw", "attr": ["missing"]})
    if rng.random() < .03:
        anns.insert(rng.randrange(0, len(anns) + 1), {"name": "__", "kind": "kw", "attr": ["missing"]})
    defined = [n for n in ["__repr__", "__eq__", "__lt__", "__ge__", "__setattr__", "__delattr__", "__init__",
                           "__match_args__", "__replace__", "__hash__", "__hashnone__", "__post_init__", "__doc__",
                           "__docempty__", "__slots__"] if rng.random() < .05]
    if "__hash__" in defined and "__hashnone__" in defined:
        defined.remove("__hashnone__")
    if "__doc__" in defined and "__docempty__" in defined:
        defined.remove("__docempty__")
    return {"fn": "enumdc.dp_class", "params": params, "bases": bases, "anns": anns,
            "stray": "s" if rng.random() < .03 else None, "defined": defined,
            "module": "here" if rng.random() < .9 else "enumdc_no_such_module",
            # A metaclass `__setattr__` that changes the published `fields` dict (Lib/dataclasses.py:1123, and via
            # `C.__dict__` when `__replace__` is stored at :1167); it is read again at :1142, :1162 and :1171.
            "hook": rng.choice(["pop", "add", "addself", "rev", "popr"]) if rng.random() < .35 else None,
            "fhook": fhook, "fhookk": rng.choice([0, 1, 1, 2, 3, 4])}


# ---- dz_: the dict loops of fields() (Lib/dataclasses.py:1480) and _add_slots (:1395, :1417) run while hooks change the
# dict being iterated, against DcIterDiff.lean. A `Field` subclass hooks its `_field_type` (dz_fields, enumdc_HF) or its
# `name` (dz_slots, enumdc_HN) on the k-th read (every read for k == 0); a class member's `__wrapped__` property hooks
# the class `_add_slots` is iterating (enumdc_W, which learns it through `__set_name__`). ----
import types as enumdc_types  # noqa: E402

# The armed `name` hook: [action, k, reads counted, the fields dict it acts on].
enumdc_HNSTATE = [None, 0, 0, None]
# The armed `__wrapped__` hook: [action, k, reads counted].
enumdc_WSTATE = [None, 0, 0]
# Stores of `type` on a hooked field while armed: [armed, count].
enumdc_TSET = [False, 0]
enumdc_FTYPE = enumdc_dc.Field.__dict__["type"]


class enumdc_KE(KeyError):
    pass


class enumdc_HashRaise:
    # A `name` that is not a str: its `__hash__` (run by `newcls_ann[f.name]`, Lib/dataclasses.py:1419) raises.
    def __init__(self, exc):
        self.exc = exc

    def __hash__(self):
        raise self.exc("h")


class enumdc_HN(enumdc_dc.Field):
    __slots__ = ()

    @property
    def name(self):
        st = enumdc_HNSTATE
        n = enumdc_FNAME.__get__(self)
        if st[0] is not None:
            st[2] += 1
            if st[1] == 0 or st[1] == st[2]:
                # DcIterDiff.lean's zNameOut: the getter raises, or returns a name that is not a str.
                a = st[0]
                if a == "rKE":
                    raise KeyError("n")
                if a == "rKEs":
                    raise enumdc_KE("n")
                if a == "rTE":
                    raise TypeError("n")
                if a == "hKEs":
                    return enumdc_HashRaise(enumdc_KE)
                if a == "hVE":
                    return enumdc_HashRaise(ValueError)
                if a == "int":
                    return 5
                enumdc_hfact(a, st[3], n)
        return n

    @name.setter
    def name(self, v):
        enumdc_FNAME.__set__(self, v)

    @property
    def type(self):
        return enumdc_FTYPE.__get__(self)

    @type.setter
    def type(self, v):
        if enumdc_TSET[0]:
            enumdc_TSET[1] += 1
        enumdc_FTYPE.__set__(self, v)


class enumdc_W:
    def __set_name__(self, owner, name):
        self.owner = owner

    @property
    def __wrapped__(self):
        st = enumdc_WSTATE
        if st[0] is not None:
            st[2] += 1
            if st[1] == 0 or st[1] == st[2]:
                o = self.owner
                if st[0] == "add":
                    setattr(o, "zz", 1)
                elif st[0] == "set":
                    setattr(o, "w", self)
                elif st[0] == "del":
                    delattr(o, "__dataclass_params__")
        raise AttributeError("w")


def enumdc_dzhooked(cls):
    def mk():
        h = cls.__new__(cls)
        f = enumdc_dc.field()
        for slot in enumdc_dc.Field.__slots__:
            desc = enumdc_dc.Field.__dict__[slot]
            try:
                desc.__set__(h, desc.__get__(f))
            except AttributeError:
                pass
        return h
    return mk


def enumdc_dzbuild(case):
    hooked = enumdc_HF if case["fn"] == "enumdc.dz_fields" else enumdc_HN
    lines = ["class C:"]
    for f in case["fields"]:
        ann = {"plain": "int", "classvar": "ClassVar[int]", "initvar": "InitVar[int]"}[f["kind"]]
        if f["hooked"]:
            lines.append("    %s: %s = HOOKED()" % (f["name"], ann))
        elif f["default"] is not None:
            lines.append("    %s: %s = %d" % (f["name"], ann, f["default"]))
        else:
            lines.append("    %s: %s" % (f["name"], ann))
    mem = case.get("members", [])
    if "m" in mem:
        lines += ["    def m(self):", "        return 1"]
    if "sm" in mem:
        lines += ["    def sm(self):", "        return super().__repr__()"]
    if "p" in mem:
        lines += ["    @property", "    def p(self):", "        return super().__repr__()"]
    if "w" in mem:
        lines.append("    w = W()")
    ns = {"ClassVar": enumdc_typing.ClassVar, "InitVar": enumdc_dc.InitVar, "HOOKED": enumdc_dzhooked(hooked),
          "W": enumdc_W}
    exec("\n".join(lines), ns)
    return enumdc_dc.dataclass(**case.get("params", {}))(ns["C"])


def enumdc_dzdescribe(C):
    """C's namespace for DcIterDiff.lean: each key with what its value is, a function by its free variables and the
    group of its `__class__` cell (groups numbered as first seen: the members in order, a wrapper's wrapped function,
    a property's getter, then `__init__.__annotate__`); and the cells of the groups."""
    cells = []

    def fd(f):
        fv = list(f.__code__.co_freevars)
        g = None
        if "__class__" in fv:
            c = f.__closure__[fv.index("__class__")]
            g = next((i for i, x in enumerate(cells) if x is c), None)
            if g is None:
                cells.append(c)
                g = len(cells) - 1
        return [fv, g]
    desc = []
    for k, v in C.__dict__.items():
        if isinstance(v, enumdc_types.FunctionType):
            if hasattr(v, "__wrapped__"):
                desc.append([k, "wrap", fd(v.__wrapped__)])
            else:
                desc.append([k, "fn", fd(v)])
        elif isinstance(v, property):
            desc.append([k, "prop", fd(v.fget)])
        elif isinstance(v, enumdc_W):
            desc.append([k, "w", None])
        elif v is C.__dict__.get("__dataclass_fields__"):
            desc.append([k, "fd", None])
        else:
            desc.append([k, "other", None])
    ann = fd(C.__init__.__annotate__)
    return desc, ann, cells


def enumdc_dzgen(rng):
    kind = "dz_fields" if rng.random() < .4 else "dz_slots"
    names = rng.sample(["a", "b", "c", "d", "e", "f", "g"], rng.randrange(1, 8))
    fields = []
    for n in names:
        k = rng.choice(["plain", "plain", "plain", "plain", "classvar", "initvar"])
        fields.append({"name": n, "kind": k, "hooked": False,
                       "default": rng.randrange(5) if k == "classvar" and rng.random() < .5 else None})
    if rng.random() < .85:
        f = rng.choice(fields)
        f["hooked"], f["default"] = True, None
    case = {"fn": "enumdc." + kind, "fields": fields,
            "fh": rng.choice(["pop", "add", "delre", "delre", "delre0", "set"]),
            "fhk": rng.choice([0, 1, 1, 2, 2, 3, 4])}
    if kind == "dz_slots" and rng.random() < .4:
        # The name getter raises (any read: the one at :1356 propagates, the one in the try of :1418-1421 is caught
        # for a KeyError or subclass), or returns a non-str name on the read in that try only (the 2nd read; an
        # earlier non-str name would reach `_create_slots`, out of the model's scope).
        case["fh"] = rng.choice(["rKE", "rKEs", "rTE", "hKEs", "hVE", "int"])
        case["fhk"] = rng.choice([0, 1, 2, 2, 3]) if case["fh"].startswith("r") else 2
    if kind == "dz_slots":
        case["params"] = {"frozen": rng.random() < .3, "eq": rng.random() < .8, "repr": rng.random() < .8,
                          "order": rng.random() < .2, "unsafe_hash": rng.random() < .1,
                          "match_args": rng.random() < .8}
        case["params"]["order"] = case["params"]["order"] and case["params"]["eq"]
        case["members"] = [m for m in ["m", "sm", "p", "w"] if rng.random() < .5]
        case["weakref_slot"] = rng.random() < .2
        case["wh"] = rng.choice(["add", "set", "del", None])
        case["whk"] = rng.choice([0, 1, 1, 2])
        desc, ann, _ = enumdc_dzdescribe(enumdc_dzbuild(case))
        case["desc"], case["ann"] = desc, ann
    return case


def enumdc_dzrun(case):
    C = enumdc_dzbuild(case)
    if case["fn"] == "enumdc.dz_fields":
        enumdc_HFSTATE[:] = [case["fh"], case["fhk"], 0, C]
        try:
            out = ["ok", [enumdc_FNAME.__get__(f) for f in enumdc_dc.fields(C)]]
        except Exception as e:
            out = ["exc", type(e).__name__, str(e)]
        finally:
            enumdc_HFSTATE[:] = [None, 0, 0, None]
        return {"ok": [out, list(C.__dict__["__dataclass_fields__"])]}
    _, _, cells = enumdc_dzdescribe(C)
    fd = C.__dict__["__dataclass_fields__"]
    enumdc_HNSTATE[:] = [case["fh"], case["fhk"], 0, fd]
    enumdc_WSTATE[:] = [case["wh"], case["whk"], 0]
    enumdc_TSET[:] = [True, 0]
    try:
        nc = enumdc_dc._add_slots(C, case["params"]["frozen"], case["weakref_slot"], fd)
        enumdc_HNSTATE[:] = [None, 0, 0, None]
        enumdc_WSTATE[:] = [None, 0, 0]
        enumdc_TSET[0] = False
        out = ["ok", list(nc.__dict__), [i for i, c in enumerate(cells) if c.cell_contents is nc], enumdc_TSET[1]]
    except Exception as e:
        out = ["exc", type(e).__name__, str(e)]
    finally:
        enumdc_HNSTATE[:] = [None, 0, 0, None]
        enumdc_WSTATE[:] = [None, 0, 0]
        enumdc_TSET[:] = [False, 0]
    return {"ok": [out, list(fd)]}


# ---- dm_: make_dataclass (Lib/dataclasses.py:1649-1773) against DcMakeDiff.lean. Field specs are generated: exact
# `str`s, `str` subclasses whose `__hash__`/`__eq__`/`isidentifier` log and misbehave (enumdc_DmHV, _DmHT, _DmE, _DmI,
# _DmR), tuples and lists of every length, non-`str` names, objects whose `__len__` changes between calls, with or
# without `__iter__` (enumdc_DmW, _DmWN), a generator that may raise, and a non-iterable `fields`. The decorator is a
# stub that records its keywords, the class's `__module__` and namespace, and calls `cls.__annotate__` with formats
# (sys.modules without `typing` for FORWARDREF when the case says so), then returns the class, returns 7 or raises; the
# class it got is called again with VALUE after `make_dataclass` finished. `sys._getframemodulename`/`sys._getframe`
# are replaced or deleted per case until the decorator starts. ----
import annotationlib as enumdc_annlib  # noqa: E402

enumdc_DMLOG = []
enumdc_DMSTASH = [None]
enumdc_DMMOD = __name__
enumdc_DMSYS = [None, None]


def enumdc_dmtxt(o):
    return str.__str__(o)


class enumdc_DmHV(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        raise ValueError("h")


class enumdc_DmHT(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        raise TypeError("ht")


class enumdc_DmE(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        return 7

    def __eq__(self, other):
        enumdc_DMLOG.append(["eq", enumdc_dmtxt(self), enumdc_dmtxt(other) if isinstance(other, str) else "?"])
        return True


class enumdc_DmI(str):
    def isidentifier(self):
        enumdc_DMLOG.append(["isid", enumdc_dmtxt(self)])
        return 0


class enumdc_DmR(str):
    def isidentifier(self):
        enumdc_DMLOG.append(["isid", enumdc_dmtxt(self)])
        raise KeyError("i")


enumdc_DMCTR = [0]


class enumdc_DmC(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        enumdc_DMCTR[0] += 1
        return 8 * enumdc_DMCTR[0] + 3

    __eq__ = str.__eq__


class enumdc_DmK(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        enumdc_DMCTR[0] += 1
        return enumdc_DMCTR[0]

    __eq__ = str.__eq__


class enumdc_DmF(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        return 7

    def __eq__(self, other):
        enumdc_DMLOG.append(["eq", enumdc_dmtxt(self), enumdc_dmtxt(other) if isinstance(other, str) else "?"])
        return False


class enumdc_DmQ(str):
    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        return 7

    def __eq__(self, other):
        enumdc_DMLOG.append(["eq", enumdc_dmtxt(self), enumdc_dmtxt(other) if isinstance(other, str) else "?"])
        raise ValueError("eq")


class enumdc_DmTE(TypeError):
    pass


# `set` subclasses whose `__class__` claims `str` (so `isinstance(o, str)` holds and `o.isidentifier()` is called):
# `_PySet_Contains` and `frozenset.__contains__` retry a failed hash of a real `set` with `frozenset_hash_impl`
# (Objects/setobject.c:2549-2562, :2609-2619) when the exception is a `TypeError` or subclass; `set.add` does not.
class enumdc_DmSBase(set):
    __class__ = property(lambda s: str)

    def isidentifier(self):
        enumdc_DMLOG.append(["isid", self.kind])
        return True

    def __repr__(self):
        return "<" + self.kind + ">"


class enumdc_DmS(enumdc_DmSBase):
    kind = "S"


class enumdc_DmSH(enumdc_DmSBase):
    kind = "SH"

    def __hash__(self):
        enumdc_DMLOG.append(["hash", self.kind])
        raise enumdc_DmTE("sh")


class enumdc_DmSV(enumdc_DmSBase):
    kind = "SV"

    def __hash__(self):
        enumdc_DMLOG.append(["hash", self.kind])
        raise ValueError("sv")


class enumdc_DmSX(enumdc_DmSBase):
    kind = "SX"

    def __hash__(self):
        enumdc_DMLOG.append(["hash", self.kind])
        raise TypeError("sx")


class enumdc_DmSM(enumdc_DmSBase):
    kind = "SM"

    def __hash__(self):
        enumdc_DMLOG.append(["hash", self.kind])
        self.add(100 + len(self))
        raise TypeError("sm")


enumdc_DMSSET = {"S": enumdc_DmS, "SH": enumdc_DmSH, "SV": enumdc_DmSV, "SX": enumdc_DmSX, "SM": enumdc_DmSM}


class enumdc_DmT(str):
    def __new__(cls, t, h):
        o = str.__new__(cls, t)
        o.h = h
        return o

    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        return self.h

    def __eq__(self, other):
        enumdc_DMLOG.append(["eqT", enumdc_dmtxt(self)])
        return True


class enumdc_DmN(str):
    __class__ = property(lambda s: set)

    def __hash__(self):
        enumdc_DMLOG.append(["hash", enumdc_dmtxt(self)])
        raise TypeError("n")


enumdc_DMSUB = {"HV": enumdc_DmHV, "HT": enumdc_DmHT, "E": enumdc_DmE, "I": enumdc_DmI, "R": enumdc_DmR,
                "C": enumdc_DmC, "K": enumdc_DmK, "F": enumdc_DmF, "Q": enumdc_DmQ}
enumdc_DMSUBS = []


class enumdc_DmW:
    def __init__(self, lens, items):
        self.lens, self.items, self.k = lens, items, 0

    def __len__(self):
        n = self.lens[min(self.k, len(self.lens) - 1)]
        self.k += 1
        enumdc_DMLOG.append(["len", n])
        return n

    def __iter__(self):
        enumdc_DMLOG.append(["iter"])
        return iter(self.items)

    def __repr__(self):
        return "W"


class enumdc_DmWN:
    def __init__(self, lens, items):
        self.lens, self.items, self.k = lens, items, 0

    def __len__(self):
        n = self.lens[min(self.k, len(self.lens) - 1)]
        self.k += 1
        enumdc_DMLOG.append(["len", n])
        return n

    def __repr__(self):
        return "W"


class enumdc_DmB:
    pass


class enumdc_DmAE(AttributeError):
    pass


def enumdc_dmdec(x):
    k = x[0]
    if k == "s":
        return x[1]
    if k == "sub":
        o = enumdc_DMSUB[x[1]](x[2])
        enumdc_DMSUBS.append(o)
        return o
    if k == "re":
        return enumdc_DMSUBS[x[1]]
    if k in ("ss", "ts", "ns"):
        o = (enumdc_DMSSET[x[1]](x[2]) if k == "ss" else enumdc_DmT(x[1], x[2]) if k == "ts" else enumdc_DmN(x[1]))
        enumdc_DMSUBS.append(o)
        return o
    if k == "i":
        return x[1]
    if k == "none":
        return None
    if k == "tu":
        return tuple(enumdc_dmdec(y) for y in x[1])
    if k == "li":
        return [enumdc_dmdec(y) for y in x[1]]
    if k == "t":
        return {"int": int, "float": float}[x[1]]
    if k == "f":
        return enumdc_dc.field(default=x[1])
    if k == "w":
        return enumdc_DmW(x[1], [enumdc_dmdec(y) for y in x[2]])
    if k == "wn":
        return enumdc_DmWN(x[1], [enumdc_dmdec(y) for y in x[2]])
    raise ValueError(k)


def enumdc_dmenc(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return v
    if type(v) is int:
        return v
    if isinstance(v, enumdc_DmSBase):
        return ["o", "?"]
    if isinstance(v, str):
        return ["s", enumdc_dmtxt(v)]
    if v is enumdc_typing.Any:
        return ["any"]
    if isinstance(v, enumdc_annlib.ForwardRef):
        return ["fr"]
    if isinstance(v, type):
        return ["t", v.__name__]
    if isinstance(v, enumdc_dc.Field):
        return ["f", enumdc_dmenc(v.default)]
    if type(v) is dict:
        return ["d", [[enumdc_dmenc(a), enumdc_dmenc(b)] for a, b in v.items()]]
    return ["o", type(v).__name__]


enumdc_DMTYPEKEYS = frozenset(["__dict__", "__weakref__", "__doc__", "__annotate_func__", "__annotations_cache__",
                               "__firstlineno__", "__static_attributes__", "__qualname__"])


def enumdc_dmrestore():
    if enumdc_DMSYS[0] is not None:
        enumdc_sys._getframemodulename, enumdc_sys._getframe = enumdc_DMSYS
        enumdc_DMSYS[:] = [None, None]


def enumdc_dmpatch(case):
    enumdc_DMSYS[:] = [enumdc_sys._getframemodulename, enumdc_sys._getframe]
    gfm, gf = case["gfm"], case["gf"]

    def gfm_stub(depth):
        enumdc_DMLOG.append(["gfm"])
        if gfm == "none":
            return None
        if gfm == "empty":
            return ""
        if gfm == "zero":
            return 0
        if gfm == "x":
            return "xmod"
        if gfm == "ve":
            raise ValueError("gv")
        raise enumdc_DmAE("ga")

    class Frame:
        pass

    def gf_stub(depth):
        enumdc_DMLOG.append(["gf"])
        if gf == "ve":
            raise ValueError("gfv")
        if gf == "te":
            raise TypeError("gt")
        fr = Frame()
        fr.f_globals = {"__name__": "gmod"} if gf == "x" else {}
        return fr
    if gfm == "del":
        del enumdc_sys._getframemodulename
    elif gfm != "keep":
        enumdc_sys._getframemodulename = gfm_stub
    if gf == "del":
        del enumdc_sys._getframe
    elif gf != "keep":
        enumdc_sys._getframe = gf_stub


def enumdc_dmdeco(case):
    def deco(cls, **kw):
        enumdc_dmrestore()
        enumdc_DMSTASH[0] = cls
        items = [[enumdc_dmenc(k), enumdc_dmenc(v)] for k, v in cls.__dict__.items()
                 if not (type(k) is str and k in enumdc_DMTYPEKEYS)]
        enumdc_DMLOG.append(["deco", [[k, enumdc_dmenc(v)] for k, v in kw.items()], enumdc_dmenc(cls.__module__),
                             items, [b.__name__ for b in cls.__bases__]])
        for fmt in case["fmts"]:
            saved = None
            if case["notyping"] and fmt == 3:
                saved = enumdc_sys.modules.pop("typing")
            try:
                enumdc_DMLOG.append(["ann", fmt, enumdc_dmenc(cls.__annotate__(fmt))])
            except Exception as e:
                enumdc_DMLOG.append(["annexc", fmt, type(e).__name__, str(e)])
            finally:
                if saved is not None:
                    enumdc_sys.modules["typing"] = saved
        if case["mode"] == "raise":
            raise RuntimeError("deco")
        if case["mode"] == "ret7":
            return 7
        return cls
    return deco


def enumdc_dmfields(items, fail):
    for x in items:
        enumdc_DMLOG.append(["next"])
        yield x
    enumdc_DMLOG.append(["next"])
    if fail:
        raise RuntimeError("g")


def enumdc_dmrun(case):
    enumdc_DMLOG.clear()
    enumdc_DMSTASH[0] = None
    enumdc_DMCTR[0] = 0
    enumdc_DMSUBS.clear()
    items = [enumdc_dmdec(x) for x in case["items"]]
    fk = case["fields"]
    fields = items if fk == "list" else (enumdc_dmfields(items, fk == "genfail") if fk.startswith("gen") else 5)
    kw = {k: v for k, v in case["kw"]}
    if case["bases"]:
        kw["bases"] = (enumdc_DmB,)
    if case["ns"] == "None":
        kw["namespace"] = None
    elif case["ns"] is not None:
        kw["namespace"] = {k: v for k, v in case["ns"]}
    if case["module"] != "absent":
        kw["module"] = case["module"]
    kw["decorator"] = enumdc_dmdeco(case)
    enumdc_dmpatch(case)
    try:
        res = ["ok", enumdc_dmenc(enumdc_dc.make_dataclass("C", fields, **kw))]
    except Exception as e:
        res = ["exc", type(e).__name__, str(e)]
    finally:
        enumdc_dmrestore()
    post = None
    if enumdc_DMSTASH[0] is not None:
        C = enumdc_DMSTASH[0]
        try:
            post = ["ok", enumdc_dmenc(C.__annotate__(1)), enumdc_dmenc(C.__module__)]
        except Exception as e:
            post = ["exc", type(e).__name__, str(e)]
    return {"ok": [res, post, list(enumdc_DMLOG)]}


def enumdc_dmgname(rng):
    r = rng.random()
    if r < .7:
        t = rng.choice(["a", "b", "c", "x", "a", "b"])
    elif r < .82:
        t = rng.choice(["class", "def", "None", "if"])
    else:
        t = rng.choice(["1a", "", "a b", "_"])
    if rng.random() < .15:
        return ["sub", rng.choice(["HV", "HT", "E", "I", "R"]), t]
    return ["s", t]


def enumdc_dmgtype(rng):
    return rng.choice([["t", "int"], ["t", "float"], ["s", "int"], ["none"]])


def enumdc_dmgitem(rng):
    r = rng.random()
    if r < .45:
        return enumdc_dmgname(rng)
    name = enumdc_dmgname(rng) if rng.random() < .85 else rng.choice([["i", 5], ["none"], ["li", []]])
    if r < .65:
        return [rng.choice(["tu", "tu", "li"]), [name, enumdc_dmgtype(rng)]]
    if r < .82:
        return [rng.choice(["tu", "tu", "li"]),
                [name, enumdc_dmgtype(rng), rng.choice([["f", rng.randrange(3)], ["i", rng.randrange(3)]])]]
    if r < .88:
        return ["tu", rng.choice([[], [name], [name, ["t", "int"], ["i", 1], ["i", 2]]])]
    if r < .92:
        return rng.choice([["i", 5], ["none"]])
    lens = [rng.choice([1, 2, 3, 4, -1]) for _ in range(rng.randrange(1, 3))]
    items = [enumdc_dmgname(rng), ["t", "int"], ["f", 1], ["i", 9]][:rng.randrange(0, 5)]
    return [rng.choice(["w", "w", "wn"]), lens, items]


enumdc_DMKW = ["init", "repr", "eq", "order", "unsafe_hash", "frozen", "match_args", "kw_only", "slots",
               "weakref_slot"]


def enumdc_dmgen(rng):
    n = rng.choice([0, 1, 2, 2, 3, 3, 4, 5])
    fmts = [1, 2, 3, 4, 5]
    rng.shuffle(fmts)
    items = [enumdc_dmgitem(rng) for _ in range(n)]
    mix = False
    if rng.random() < .12:
        # `set` keys: the membership tests retry a failed hash of a real `set` (a `TypeError` or subclass) with
        # `frozenset_hash_impl`, so an always-equal `str` subclass (`T`) of that hash makes it a duplicate; `set.add`
        # has no retry; a `str` subclass claiming `set` as `__class__` (`N`) is not retried. No exact `str` key.
        mix = True
        specs = [(rng.choice(["S", "S", "SH", "SV", "SX", "SM"]), rng.sample(range(1, 7), rng.randrange(0, 4)))
                 for _ in range(rng.randrange(1, 3))]
        hs = []
        for k, es in specs:
            hs.append(hash(frozenset(es)))
            if k == "SM":
                hs += [hash(frozenset(es + [100 + len(es)])), hash(frozenset(es + [100 + len(es), 101 + len(es)]))]
        pool, items = [], []
        for _ in range(rng.randrange(1, 5)):
            r = rng.random()
            if pool and r < .15:
                nm = ["re", rng.randrange(len(pool))]
            elif specs and r < .55:
                k, es = specs.pop(0)
                nm = ["ss", k, es]
                pool.append(nm)
            elif r < .9:
                h = (rng.choice(hs) if rng.random() < .8 else
                     hash(frozenset(rng.sample(range(1, 7), rng.randrange(0, 3)))))
                nm = ["ts", rng.choice(["a", "b"]), h]
                pool.append(nm)
            else:
                nm = ["ns", rng.choice(["a", "b"])]
                pool.append(nm)
            r = rng.random()
            items.append(nm if r < .6 else (["tu", [nm, ["t", "int"]]] if r < .85 else
                                           ["tu", [nm, ["t", "int"], ["i", rng.randrange(3)]]]))
    elif rng.random() < .1:
        # two always-equal names of hash 7: `name in seen` compares them (`__eq__` runs, the second is a duplicate)
        items = [["sub", "E", rng.choice(["a", "b"])], ["s", "c"], ["sub", "E", rng.choice(["a", "x"])]][:rng.randrange(1, 4)]
    elif rng.random() < .25:
        # the hash containers' own rules: counter hashes (`C`: 8n+3, always slot 3 of a small table; `K`: n), constant
        # hashes with a logging `__eq__` (always true, false, raising), the same instance again; no exact `str` key
        # anywhere (their hashes differ per process, and so would the tables' layout)
        mix = True
        pool, items = [], []
        for _ in range(rng.randrange(1, 6)):
            if pool and rng.random() < .45:
                nm = ["re", rng.randrange(len(pool))]
            else:
                nm = ["sub", rng.choice(["C", "C", "C", "K", "K", "E", "F", "Q"]), rng.choice(["a", "b", "x"])]
                pool.append(nm)
            r = rng.random()
            items.append(nm if r < .5 else (["tu", [nm, ["t", "int"]]] if r < .75 else
                                           ["tu", [nm, ["t", "int"], ["i", rng.randrange(3)]]]))
    return {"fn": "enumdc.dm_make", "items": items,
            "fields": rng.choice(["list"] * 8 + ["gen", "gen", "genfail", "int"]),
            "kw": [[k, rng.random() < .5] for k in enumdc_DMKW if rng.random() < .3],
            "bases": rng.random() < .3,
            "ns": rng.choice([None, None, "None", []] if mix else
                             [None, None, "None", [], [["q", 1]], [["a", 2], ["__module__", "nsm"]], [["b", 3]]]),
            "module": rng.choice(["absent", "absent", None, "mm", 5]),
            "gfm": rng.choice(["keep", "keep", "none", "empty", "zero", "x", "del", "ve", "aes"]),
            "gf": rng.choice(["keep", "del", "ve", "te", "x", "nokey"]),
            "fmts": fmts[:rng.randrange(0, 5)], "notyping": rng.random() < .3,
            "mode": rng.choice(["ok", "ok", "raise", "ret7"]),
            "callermod": enumdc_DMMOD,
            "tfq": (enumdc_DmHT.__qualname__ if enumdc_DmHT.__module__ in ("builtins", "__main__")
                    else enumdc_DmHT.__module__ + "." + enumdc_DmHT.__qualname__)}


def enumdc_run(case):
    fn = case["fn"].split(".")[1]
    if fn.startswith("df_"):
        return enumdc_dfrun(case)
    if fn == "dm_make":
        return enumdc_dmrun(case)
    if fn.startswith("dz_"):
        return enumdc_dzrun(case)
    if fn == "dp_class":
        return enumdc_dprun(case)
    if fn.startswith("d1_"):
        return enumdc_d1run(case)
    if fn.startswith("e5_"):
        return enumdc_e5_exec(case)[0]
    if fn.startswith("e4_"):
        return enumdc_e4_exec(case)[0]
    if fn.startswith("e3_"):
        return enumdc_e3run(case)
    if fn.startswith("e2_"):
        return enumdc_e2run(case)
    if fn.startswith("em_"):
        return enumdc_emrun(case)
    if fn.startswith("eh_"):
        return enumdc_ehrun(case)
    if fn == "dc_class":
        return enumdc_dcclass(case)
    if fn in ("dc_hash", "dc_eq", "dc_order", "dc_frozen", "dc_make", "dc_asdict", "dc_astuple", "dc_annotation", "dc_doc"):
        return enumdc_dcmisc(case, fn)
    if fn == "ec_class":
        return enumdc_class(case)
    if fn == "ec_update":
        return enumdc_update(case)
    if fn == "ec_create":
        return enumdc_create(case)
    if fn == "ec_scan":
        return enumdc_scan(case)
    if fn == "ec_progress":
        return py_result(enumdc_new_in_progress)
    if fn == "ec_flag":
        return enumdc_flag(case)
    if fn == "ec_verify_other":
        def go():
            enumdc_enum.verify(enumdc_enum.UNIQUE)(int)
        return py_result(go)
    if fn.startswith("flag_"):
        F = enumdc_cls(case)
        v, w = case["v"], case.get("w", 0)
        if fn == "flag_call":
            return py_result(lambda: enumdc_out(F(v), F))
        if fn == "flag_iter":
            def go():
                x = F(v)
                return [x.value, [m.name if m is not None else None for m in x], len(x)]
            return py_result(go)

        def binop(f):
            def go():
                a = F(v)
                if not isinstance(a, F):
                    return "skip"
                b = F(w)
                if not isinstance(b, F):
                    return "skip"
                return enumdc_out(f(a, b), F)
            return py_result(go)
        if fn == "flag_or":
            return binop(lambda a, b: a | b)
        if fn == "flag_and":
            return binop(lambda a, b: a & b)
        if fn == "flag_xor":
            return binop(lambda a, b: a ^ b)
        return binop(lambda a, b: ~a)
    if fn == "names":
        s = case["s"]
        return {"ok": [enumdc_enum._is_dunder(s), enumdc_enum._is_sunder(s),
                       enumdc_enum._is_private("F", s)]}
    if fn == "bits":
        n = case["n"]
        last = case["last"]
        return {"ok": [enumdc_enum.show_flag_values(n), enumdc_enum._is_single_bit(n),
                       enumdc_enum._high_bit(n),
                       enumdc_enum.Flag._generate_next_value_("x", None, case["count"], last),
                       enumdc_enum.Enum._generate_next_value_("x", 1, case["count"], last)]}
    if fn == "hash_action":
        return enumdc_hash(case)
    if fn == "dc_init":
        return py_result(lambda: [f.name for f in enumdc_dc.fields(enumdc_make(case["fields"]))])
    if fn == "dc_replace":
        def go():
            D = enumdc_make(case["fields"])
            o = object.__new__(D)
            for f in case["fields"]:
                setattr(o, f["name"], 1)
            ch = {k: 2 for k in case["changes"]}
            seen = {}
            orig = D.__init__

            def spy(self, **kw):
                seen.update(kw)
            D.__init__ = spy
            enumdc_dc.replace(o, **ch)
            return sorted(seen)
        return py_result(go)
    raise ValueError(fn)


# ---- group d1: dataclasses helpers (DcHelpers.lean) ----
class enumdc_D1Boom:
    def __repr__(self):
        raise KeyError("r")

    def __format__(self, spec):
        raise KeyError("f")

    def __bool__(self):
        raise KeyError("b")


class enumdc_D1Txt:
    def __init__(self, t):
        self.t = t

    def __repr__(self):
        return self.t

    def __format__(self, spec):
        return "F" + self.t


enumdc_D1MARK = {"_FIELD": enumdc_dc._FIELD, "_FIELD_CLASSVAR": enumdc_dc._FIELD_CLASSVAR,
                 "_FIELD_INITVAR": enumdc_dc._FIELD_INITVAR}
enumdc_D1SLOTS = list(enumdc_dc.Field.__slots__)
enumdc_D1META = {None: None, "empty": {}, "kv": {"k": 1}, "list": [1], "int": 5, "tuple": (1,)}


def enumdc_d1atom(a):
    if a is None or isinstance(a, (int, str)):
        return a
    tag = a[0]
    if tag == "b":
        return a[1]
    if tag == "boom":
        return enumdc_D1Boom()
    if tag == "txt":
        return enumdc_D1Txt(a[1])
    if tag == "missing":
        return enumdc_dc.MISSING
    if tag == "mark":
        return enumdc_D1MARK[a[1]]
    raise ValueError(a)


def enumdc_d1gatom(rng):
    r = rng.random()
    if r < .2:
        return rng.choice([0, 1, -3, 12])
    if r < .4:
        return rng.choice(["x", "a b", "q'", ""])
    if r < .5:
        return None
    if r < .6:
        return ["b", rng.random() < .5]
    if r < .7:
        return ["boom"]
    if r < .85:
        return ["txt", rng.choice(["T", "<t>", ""])]
    return ["missing"]


def enumdc_d1gen(rng):
    k = rng.randrange(0, 8)
    A = enumdc_d1gatom
    if k == 0:
        return {"fn": "enumdc.d1_field", "default": rng.choice([["missing"], ["self"], A(rng), A(rng)]),
                "factory": rng.choice([["missing"], ["missing"], A(rng)]),
                "rest": [A(rng) for _ in range(4)],
                "meta": rng.choice([None, None, "empty", "kv", "list", "int", "tuple"]),
                "kw": rng.choice([["missing"], A(rng)]), "doc": A(rng),
                "name": rng.choice([None, "nm", "x", ["txt", "N"], ["boom"]]),
                "ft": rng.choice([None, ["mark", "_FIELD"], ["mark", "_FIELD_INITVAR"], ["txt", "W"], ["boom"]]),
                "del": rng.choice([None] * 6 + enumdc_D1SLOTS)}
    if k == 1:
        return {"fn": "enumdc.d1_params", "args": [A(rng) for _ in range(10)],
                "del": rng.choice([None] * 4 + ["init", "eq", "weakref_slot"])}
    if k == 2:
        return {"fn": "enumdc.d1_initvar", "t": rng.choice([["cls", "int"], ["cls", "str"], A(rng), A(rng)]),
                "unset": rng.random() < .1}
    if k == 3:
        return {"fn": "enumdc.d1_tuple", "obj": rng.choice(["self", "other", ["txt", "O"], ["boom"], 3]),
                "names": [rng.choice(["x", "y", "_z", ["txt", "N"], ["boom"], ["del"]])
                          for _ in range(rng.randrange(0, 4))]}
    if k == 4:
        return {"fn": "enumdc.d1_assign", "frozen": A(rng),
                "name": rng.choice(["x", "a_b", ["txt", "N"], ["boom"], 7]),
                "value": rng.choice(["v", "x", "__dataclass_dflt_x__()"]),
                "self": rng.choice(["self", "__dataclass_self__"])}
    if k == 5:
        calls = []
        for _ in range(rng.randrange(0, 4)):
            calls.append({"name": rng.choice(["__init__", "__repr__", "f", "h"]),
                          "args": rng.sample(["self", "a", "b=1", "*"], rng.randrange(0, 4)),
                          "body": rng.sample(["  pass", "  return 1", "  x=1"], rng.randrange(0, 3)),
                          "locals": rng.choice([None, [], [["k", 1]], [["k", 2], ["j", 3]]]),
                          "rt": rng.choice([None, 4]),
                          "oe": rng.choice([False, True, "msg", ""]), "ua": rng.random() < .3,
                          "dec": rng.choice([None, "@d", ""]), "af": rng.choice([None, 5])})
        return {"fn": "enumdc.d1_fb", "calls": calls}
    if k == 6:
        base = rng.choice(["object", "object", "int", "bytes"])
        sl = rng.choice(["absent", "str", "list", "tuple", "dict", "iter", "empty"]) if base == "object" else \
            rng.choice(["absent", "empty"])
        C = enumdc_d1slotcls(sl, base)
        return {"fn": "enumdc.d1_slots", "slots": sl, "base": base, "wo": C.__weakrefoffset__, "do": C.__dictoffset__}
    return {"fn": "enumdc.d1_fields", "fd": rng.choice(["dict", "dict", "missing", "none", "prop"]),
            "marks": [rng.choice(list(enumdc_D1MARK)) for _ in range(rng.randrange(0, 4))],
            "state": rng.choice([["list", rng.randrange(0, 4)], ["gen", rng.randrange(0, 3)], ["int", 0]]),
            "n": rng.randrange(1, 4)}


def enumdc_d1slotcls(sl, base):
    ns = {}
    if sl != "absent":
        ns["__slots__"] = {"str": "a", "list": ["a", "b"], "tuple": ("a",), "dict": {"a": 1, "b": 2},
                           "iter": iter(["a"]), "empty": ()}[sl]
    return type("C", ({"object": object, "int": int, "bytes": bytes}[base],), ns)


def enumdc_d1enc(v):
    if v is None or isinstance(v, (int, str)):
        return v
    return ["r", repr(v)]


def enumdc_d1run(case):
    fn = case["fn"].split(".")[1]
    E = enumdc_d1atom
    if fn == "d1_field":
        d = case["default"]
        try:
            f = enumdc_dc.Field(enumdc_dc.MISSING if d == ["self"] else E(d), E(case["factory"]),
                                *[E(a) for a in case["rest"]], enumdc_D1META[case["meta"]],
                                E(case["kw"]), E(case["doc"]))
        except Exception as e:
            f = enumdc_dc.Field.__new__(enumdc_dc.Field)
            try:
                enumdc_dc.Field.__init__(f, None, None, None, None, None, None, enumdc_D1META[case["meta"]],
                                         None, None)
            except Exception:
                pass
            return {"ok": ["init", type(e).__name__, str(e), [hasattr(f, n) for n in enumdc_D1SLOTS]]}
        if d == ["self"]:
            f.default = f
        if case["name"] is not None:
            f.name = E(case["name"])
        if case["ft"] is not None:
            f._field_type = E(case["ft"])
        if case["del"] is not None:
            delattr(f, case["del"])
        return {"ok": [py_result(lambda: repr(f)), py_result(lambda: enumdc_dc._init_param(f))]}
    if fn == "d1_params":
        p = enumdc_dc._DataclassParams(*[E(a) for a in case["args"]])
        if case["del"] is not None:
            delattr(p, case["del"])
        return py_result(lambda: repr(p))
    if fn == "d1_initvar":
        t = case["t"]
        x = {"int": int, "str": str}[t[1]] if isinstance(t, list) and t[0] == "cls" else E(t)
        iv = enumdc_dc.InitVar.__new__(enumdc_dc.InitVar) if case["unset"] else enumdc_dc.InitVar(x)

        class S(enumdc_dc.InitVar):
            pass
        g = S[x]
        return {"ok": [py_result(lambda: repr(iv)), type(g).__name__, g.type is x]}
    if fn == "d1_tuple":
        fs = []
        for n in case["names"]:
            f = enumdc_dc.field()
            if n == ["del"]:
                del f.name
            else:
                f.name = E(n)
            fs.append(f)
        return py_result(lambda: enumdc_dc._tuple_str(E(case["obj"]), fs))
    if fn == "d1_assign":
        return py_result(lambda: enumdc_dc._field_assign(E(case["frozen"]), E(case["name"]), case["value"],
                                                         case["self"]))
    if fn == "d1_fb":
        g = {"g": 0}
        fb = enumdc_dc._FuncBuilder(g)
        for c in case["calls"]:
            kw = {"locals": None if c["locals"] is None else dict(c["locals"]), "overwrite_error": c["oe"],
                  "unconditional_add": c["ua"], "decorator": c["dec"], "annotation_fields": c["af"]}
            if c["rt"] is not None:
                kw["return_type"] = c["rt"]
            fb.add_fn(c["name"], c["args"], c["body"], **kw)
        return {"ok": [fb.names, fb.src, fb.globals is g, [[k, v] for k, v in fb.locals.items()],
                       [[k, v] for k, v in fb.overwrite_errors.items()], list(fb.unconditional_adds),
                       [[k, [a, enumdc_d1enc(r)]] for k, (a, r) in fb.method_annotations.items()]]}
    if fn == "d1_slots":
        C = enumdc_d1slotcls(case["slots"], case["base"])
        return {"ok": [C.__weakrefoffset__, C.__dictoffset__, py_result(lambda: list(enumdc_dc._get_slots(C)))]}
    if fn == "d1_fields":
        n = case["n"]
        ns = {"__annotations__": {f"f{i}": int for i in range(n)}}
        P = enumdc_dc.dataclass(frozen=True, slots=True)(type("P", (), ns))
        o = P(*range(10, 10 + n))
        st = case["state"]

        def gen(k):
            for i in range(k):
                yield 20 + i
            raise KeyError("g")
        state = list(range(30, 30 + st[1])) if st[0] == "list" else gen(st[1]) if st[0] == "gen" else 5
        r1 = py_result(lambda: o.__getstate__())
        r2 = py_result(lambda: o.__setstate__(state))
        r3 = py_result(lambda: o.__getstate__())
        fd = case["fd"]
        cns = {}
        if fd == "dict":
            d = {}
            for i, m in enumerate(case["marks"]):
                f = enumdc_dc.field()
                f.name = f"m{i}"
                f._field_type = enumdc_D1MARK[m]
                d[f.name] = f
            cns["__dataclass_fields__"] = d
        elif fd == "none":
            cns["__dataclass_fields__"] = None
        elif fd == "prop":
            def boom(self):
                raise RuntimeError("p")
            cns["__dataclass_fields__"] = property(boom)
        X = type("X", (), cns)

        def names(r):
            return [f.name for f in r]
        return {"ok": [r1, r2, r3, py_result(lambda: names(enumdc_dc.fields(X))),
                       py_result(lambda: names(enumdc_dc.fields(X()))),
                       py_result(lambda: enumdc_dc.is_dataclass(X)), py_result(lambda: enumdc_dc.is_dataclass(X())),
                       py_result(lambda: enumdc_dc._is_dataclass_instance(X())),
                       py_result(lambda: enumdc_dc._is_dataclass_instance(X))]}
    raise ValueError(fn)
# ====== END AREA enumdc ======

# ====== BEGIN AREA misc (Lib/contextlib.py, Lib/numbers.py, Lib/keyword.py, Lib/types.py, Lib/weakref.py, Lib/graphlib.py, Lib/sched.py, Lib/queue.py) ======
# Everything for this area stays between these two markers; prefix top-level names with misc_.
import graphlib as misc_graphlib  # noqa: E402
import corelibs_graphlib_eff as misc_gleff  # noqa: E402


def misc_res(thunk):
    """One operation's outcome: ["ok", value] or ["exc", class, message]."""
    try:
        return ["ok", thunk()]
    except Exception as e:
        return ["exc", type(e).__name__, str(e)]


# --- graphlib ---

def misc_gl_dump(ts):
    return [[[i.node, i.npredecessors, list(i.successors)] for i in ts._node2info.values()],
            None if ts._ready_nodes is None else list(ts._ready_nodes),
            ts._npassedout, ts._nfinished]


def misc_gen_graphlib(rng):
    if rng.random() < 0.6:
        return misc_gleff.gen(rng)
    n = rng.choice([1, 2, 3, 4, 6, 8])
    nodes = list(range(n))
    def preds():
        return [rng.choice(nodes) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))]
    dag = rng.random() < 0.6
    def dag_preds(v):
        return [rng.randrange(v) for _ in range(rng.choice([0, 1, 1, 2]))] if v else []
    graph = None
    if rng.random() < 0.6:
        graph = []
        for v in rng.sample(nodes, rng.randint(0, n)):
            graph.append([v, dag_preds(v) if dag else preds()])
    ops = []
    for _ in range(rng.randint(0, 3)):
        v = rng.choice(nodes)
        ops.append(["add", v, dag_preds(v) if dag else preds()])
    style = rng.choice(["static", "drive", "drive", "chaos"])
    if style == "static":
        if rng.random() < 0.3:
            ops.append(["prepare"])
        ops.append(["static_order"])
        ops.append(["static_order"])
    elif style == "drive":
        ops.append(["prepare"])
        for _ in range(n + 2):
            ops.append(["is_active"])
            ops.append(["get_ready"])
            ops.append(["done_ready"])
        ops.append(["bool"])
    else:
        for _ in range(rng.randint(1, 12)):
            ops.append(rng.choice([
                ["prepare"], ["get_ready"], ["is_active"], ["bool"],
                ["done", [rng.choice(nodes + [99]) for _ in range(rng.randint(0, 3))]],
                ["add", rng.choice(nodes), preds()], ["done_ready"], ["static_order"]]))
    return {"fn": "misc.graphlib", "graph": graph, "ops": ops}


def misc_run_graphlib(case):
    if case.get("k") == "eff":
        return misc_gleff.run(case)
    graph = case["graph"]
    if graph is not None:
        graph = {k: v for k, v in graph}
    # The case's graph may repeat no key: rng.sample picks distinct nodes.
    ts = misc_graphlib.TopologicalSorter(graph)
    out = []
    last = []
    for op in case["ops"]:
        name = op[0]
        if name == "add":
            r = misc_res(lambda: ts.add(op[1], *op[2]))
        elif name == "prepare":
            r = misc_res(ts.prepare)
        elif name == "get_ready":
            r = misc_res(ts.get_ready)
            if r[0] == "ok":
                last = list(r[1])
                r = ["ok", last]
        elif name == "is_active":
            r = misc_res(ts.is_active)
        elif name == "bool":
            r = misc_res(lambda: bool(ts))
        elif name == "done":
            r = misc_res(lambda: ts.done(*op[1]))
        elif name == "done_ready":
            r = misc_res(lambda: ts.done(*last))
            last = []
        else:
            r = misc_res(lambda: list(ts.static_order()))
        out.append(r)
    out.append(misc_gl_dump(ts))
    return {"ok": out}


# --- sched ---

import sched as misc_sched  # noqa: E402

import corelibs_sched_eff as misc_schedeff  # noqa: E402


def misc_gen_sched(rng):
    if rng.random() < 0.7:
        return misc_schedeff.gen(rng)
    def tv(strs=0.05):
        return "x" if rng.random() < strs else rng.choice([0, 0, 1, 1, 2, 3, 5, -1, 2**63, -2**64])
    def act(depth=0):
        k = rng.random()
        if k < 0.6 or depth > 1:
            return ["log", rng.randint(0, 9)]
        if k < 0.7:
            return ["boom"]
        if k < 0.85:
            return ["enterabs", tv(), tv(), act(depth + 1)]
        return ["cancel", rng.randint(0, 5)]
    def args():
        return [rng.randint(0, 3) for _ in range(rng.randint(0, 2))]
    def kw():
        return None if rng.random() < 0.7 else [["a", 1], ["b", rng.randint(0, 3)]][:rng.randint(0, 2)]
    ops = []
    for _ in range(rng.randint(1, 12)):
        k = rng.random()
        if k < 0.45:
            ops.append(["enterabs", tv(), tv(), act(), args(), kw()])
        elif k < 0.6:
            ops.append(["enter", rng.choice([0, 1, 2, 5, -1, "x"]) if rng.random() < .2 else rng.randint(0, 4),
                        tv(), act(), args(), kw()])
        elif k < 0.7:
            ops.append(["cancel", rng.randint(0, 6)])
        elif k < 0.75:
            ops.append(["empty"])
        elif k < 0.85:
            ops.append(["queue"])
        else:
            ops.append(["run", rng.random() < 0.3, rng.choice([None, None, 0, 1])])
    return {"fn": "misc.sched", "tick": rng.choice([0, 0, 1, 2]), "ops": ops}


def misc_run_sched(case):
    if case.get("k") == "eff":
        return misc_schedeff.run(case)
    tick = case["tick"]
    w = {"clock": 0, "raise": None}
    log = []
    handles = []

    def timefunc():
        t = w["clock"]
        w["clock"] += tick
        return t

    def delayfunc(d):
        log.append(["delay", d])
        if w["raise"] is not None:
            if w["raise"] == 0:
                w["raise"] = None
                raise RuntimeError("delay failed")
            w["raise"] -= 1
            return
        if isinstance(d, int):
            w["clock"] += d

    sc = misc_sched.scheduler(timefunc, delayfunc)

    def action(a):
        tag = a[1] if a[0] == "log" else a[0]
        def f(*args, **kwargs):
            log.append(["call", tag, list(args), [list(kv) for kv in kwargs.items()]])
            if a[0] == "boom":
                raise RuntimeError("action failed")
            if a[0] == "enterabs":
                handles.append(sc.enterabs(a[1], a[2], action(a[3])))
            if a[0] == "cancel" and a[1] < len(handles):
                sc.cancel(handles[a[1]])
        return f

    def ev5(ev):
        return [ev.time, ev.priority, ev.sequence, list(ev.argument), [list(kv) for kv in ev.kwargs.items()]]

    def ev3(ev):
        return [ev.time, ev.priority, ev.sequence]

    out = []
    for op in case["ops"]:
        name = op[0]
        if name in ("enterabs", "enter"):
            kw = {} if op[5] is None else {"kwargs": dict(op[5])}
            f = sc.enterabs if name == "enterabs" else sc.enter
            def thunk():
                ev = f(op[1], op[2], action(op[3]), tuple(op[4]), **kw)
                handles.append(ev)
                return ev5(ev)
            r = misc_res(thunk)
        elif name == "cancel":
            r = misc_res(lambda: sc.cancel(handles[op[1]])) if op[1] < len(handles) else ["ok", None]
        elif name == "empty":
            r = misc_res(sc.empty)
        elif name == "queue":
            r = misc_res(lambda: [ev3(e) for e in sc.queue])
        else:
            w["raise"] = op[2]
            r = misc_res(lambda: sc.run(op[1]))
            w["raise"] = None
        out.append(r)
    out.append([[ev3(e) for e in sc._queue], next(sc._sequence_generator), w["clock"], log])
    return {"ok": out}


# --- queue ---
# A copy of Lib/queue.py (module misc_qcopy) whose `time` is a scripted clock, and whose conditions
# are real threading.Conditions that, when wait() releases the mutex, apply the next scripted state
# the "other threads" leave and release the waiter at once: wait() itself (its timeout conversion
# included) is CPython's own code. _PySimpleQueue's semaphore gets the same condition, and
# threading._time the same clock, during each call. The C SimpleQueue runs as is (only timeouts that
# raise or are tiny, so it never sleeps long).

import collections as misc_collections  # noqa: E402
import importlib.util as misc_ilu  # noqa: E402
import math as misc_qmath  # noqa: E402
import queue as misc_queue  # noqa: E402
import struct as misc_struct  # noqa: E402
import threading as misc_threading  # noqa: E402

misc_QSRC_PATH = misc_queue.__file__


def misc_load_queue(src=None, name="misc_qcopy"):
    if src is None:
        with open(misc_QSRC_PATH) as f:
            src = f.read()
    mod = misc_ilu.module_from_spec(misc_ilu.spec_from_loader(name, loader=None))
    exec(compile(src, misc_QSRC_PATH, "exec"), mod.__dict__)
    return mod


misc_qcopy = misc_load_queue()


class misc_QClockOut(Exception):
    pass


class misc_QBlocks(Exception):
    pass


def misc_f64(b):
    return misc_struct.unpack("<d", misc_struct.pack("<Q", b))[0]


def misc_bits(x):
    return misc_struct.unpack("<Q", misc_struct.pack("<d", x))[0]


class misc_QWorld:
    def __init__(self, clock=(), wakes=(), apply=None):
        self.clock, self.wakes, self.apply = list(clock), list(wakes), apply

    def time(self):
        if not self.clock:
            raise misc_QClockOut
        return self.clock.pop(0)

    def wake(self):
        if self.wakes:
            self.apply(self.wakes.pop(0))


class misc_QHolder:
    def __init__(self):
        self.world = misc_QWorld()


class misc_QCond(misc_threading.Condition):
    def __init__(self, lock, holder):
        super().__init__(lock)
        self._holder = holder
        self._release_save = self._fk_release_save

    def wait(self, timeout=None):
        if timeout is None and not self._holder.world.wakes:
            raise misc_QBlocks
        return super().wait(timeout)

    def _fk_release_save(self):
        self._lock.release()
        self._holder.world.wake()
        self._waiters[-1].release()


class misc_QRaiser:
    def __bool__(self):
        1 / 0


def misc_qres(thunk):
    try:
        return ["ok", thunk()]
    except misc_QBlocks:
        return ["exc", "<blocks forever>", ""]
    except misc_QClockOut:
        return ["exc", "<clock exhausted>", ""]
    except Exception as e:
        return ["exc", type(e).__name__, str(e)]


misc_Q_INTS = [0, 0, 1, 2, -1, -2, 10**10, 9223372036, 9223372037, 10**30, 10**400, -10**400, 2**63]
misc_Q_FLTS = [0.0, -0.0, 0.25, 0.5, 1.0, 1.5, 1e-10, -1e-10, -0.5, 1e10, 9223372036.854775,
               9223372036.854776, 1e300, misc_qmath.inf, -misc_qmath.inf, misc_qmath.nan]
misc_Q_CINTS = [0, 0, -1, -2, 10**10, 10**30, 2**63, 10**400, -10**400]
misc_Q_CFLTS = [0.0, -0.0, 1e-4, -1e-10, -0.5, 1e10, 1e300, misc_qmath.inf, -misc_qmath.inf, misc_qmath.nan]


def misc_gen_queue(rng):
    cls = rng.choice(["fifo", "fifo", "lifo", "prio", "prio", "pysimple", "pysimple", "csimple"])
    simple = cls.endswith("simple")
    maxsize = rng.choice([0, 0, -1, 1, 1, 2, 3, 5, 2**63])
    def item():
        return "x" if rng.random() < (0.1 if cls == "prio" else 0.02) else rng.randint(-3, 9)
    def tmo():
        k = rng.random()
        if k < 0.25:
            return None
        if cls == "csimple":
            return {"int": rng.choice(misc_Q_CINTS)} if k < 0.6 else {"flt": misc_bits(rng.choice(misc_Q_CFLTS))}
        if k < 0.55:
            return {"int": rng.choice(misc_Q_INTS)}
        if k < 0.65:
            return {"flt": misc_bits(rng.uniform(0, 3))}
        return {"flt": misc_bits(rng.choice(misc_Q_FLTS))}
    def blk():
        k = rng.random()
        return "raise" if k < 0.08 else (k < 0.65)
    def clock(t):
        c = rng.choice([0.0, 0.0, 1.0, 100.25, 0.1, 2.0**53, 1e300, -5.0, misc_qmath.inf])
        tv = None
        if t is not None:
            tv = t["int"] if "int" in t else misc_f64(t["flt"])
        out = [c]
        for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 4, 6])):
            k = rng.random()
            if k < 0.25 and tv is not None:
                try:
                    c = out[0] + tv
                except OverflowError:
                    pass
            elif k < 0.7:
                c = c + rng.choice([0.0, 0.25, 0.5, 1.0, 0.125])
            elif k < 0.8:
                c = c - rng.choice([1.0, 1e10, 1e300])
            elif k < 0.9:
                c = c + rng.choice([1e10, 1e300])
            else:
                c = rng.choice([misc_qmath.nan, misc_qmath.inf, 0.0, 3.0])
            out.append(c)
        if rng.random() < 0.05:
            out = []
        return [misc_bits(x) for x in out]
    def qstate():
        return {"queue": [item() for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))],
                "maxsize": rng.choice([maxsize, maxsize, maxsize, 0, 1, 2, -1]),
                "unf": rng.randint(0, 3), "sd": rng.random() < 0.15}
    def sqstate():
        n = rng.choice([0, 0, 1, 1, 2, 3])
        return {"queue": [item() for _ in range(n)],
                "count": n if rng.random() < 0.85 else rng.randint(0, 3)}
    def world(t):
        st = sqstate if simple else qstate
        return {"clock": clock(t), "wakes": [st() for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 3]))]}
    ops = []
    for _ in range(rng.randint(1, 16)):
        k = rng.random()
        if k < 0.3:
            t = tmo()
            ops.append(["put", item(), blk(), t, world(t)])
        elif k < 0.6:
            t = tmo()
            ops.append(["get", blk(), t, world(t)])
        elif k < 0.68:
            ops.append(["put_nowait", item()])
        elif k < 0.76:
            ops.append(["get_nowait"])
        elif k < 0.8:
            ops.append(["qsize"])
        elif k < 0.84:
            ops.append(["empty"])
        elif cls == "pysimple":
            ops.append(["set", sqstate()])
        elif simple:
            ops.append(["qsize"])
        elif k < 0.88:
            ops.append(["full"])
        elif k < 0.93:
            ops.append(["task_done"])
        elif k < 0.96:
            ops.append(["join"])
        else:
            ops.append(["shutdown", rng.random() < 0.5])
    return {"fn": "misc.queue", "cls": cls, "maxsize": maxsize, "ops": ops}


def misc_qblock(b):
    return misc_QRaiser() if b == "raise" else b


def misc_qtimeout(t):
    if t is None:
        return None
    return t["int"] if "int" in t else misc_f64(t["flt"])


def misc_run_queue(case):
    cls = case["cls"]
    H = misc_QHolder()
    if cls == "pysimple":
        q = misc_qcopy._PySimpleQueue()
        q._count._cond = misc_QCond(misc_threading.Lock(), H)
        def apply(st):
            q._queue = misc_collections.deque(st["queue"])
            q._count._value = st["count"]
    elif cls == "csimple":
        q = misc_queue.SimpleQueue()
        apply = None
    else:
        q = {"fifo": misc_qcopy.Queue, "lifo": misc_qcopy.LifoQueue,
             "prio": misc_qcopy.PriorityQueue}[cls](case["maxsize"])
        q.not_full = misc_QCond(q.mutex, H)
        q.not_empty = misc_QCond(q.mutex, H)
        q.all_tasks_done = misc_QCond(q.mutex, H)
        def apply(st):
            q.queue = misc_collections.deque(st["queue"]) if cls == "fifo" else list(st["queue"])
            q.maxsize = st["maxsize"]
            q.unfinished_tasks = st["unf"]
            q.is_shutdown = st["sd"]
    misc_qcopy.time = lambda: H.world.time()
    def call(w, thunk):
        H.world = misc_QWorld([misc_f64(b) for b in w["clock"]], w["wakes"], apply)
        saved = misc_threading._time
        misc_threading._time = lambda: H.world.time()
        try:
            return misc_qres(thunk)
        finally:
            misc_threading._time = saved
            H.world = misc_QWorld()
    out = []
    for op in case["ops"]:
        name = op[0]
        if name == "put":
            r = call(op[4], lambda: q.put(op[1], misc_qblock(op[2]), misc_qtimeout(op[3])))
        elif name == "get":
            if cls == "csimple" and op[1] is True and op[2] is None and q.qsize() == 0:
                r = ["exc", "<blocks forever>", ""]
            else:
                r = call(op[3], lambda: q.get(misc_qblock(op[1]), misc_qtimeout(op[2])))
        elif name == "put_nowait":
            r = misc_qres(lambda: q.put_nowait(op[1]))
        elif name == "get_nowait":
            r = misc_qres(q.get_nowait)
        elif name == "shutdown":
            r = misc_qres(lambda: q.shutdown(op[1]))
        elif name == "set":
            apply(op[1])
            r = ["ok", None]
        else:
            r = misc_qres(getattr(q, name))
        out.append(r)
    if cls == "pysimple":
        out.append([list(q._queue), q._count._value])
    elif cls == "csimple":
        out.append([q.get_nowait() for _ in range(q.qsize())])
    else:
        out.append([list(q.queue), q.maxsize, q.unfinished_tasks, q.is_shutdown])
    return {"ok": out}


# --- numbers ---

import math as misc_math  # noqa: E402
import numbers as misc_numbers  # noqa: E402
import corelibs_numbers_eff as misc_numeff  # noqa: E402

MISC_NUM_STUBS = {
    "Complex": ["__complex__", "real", "imag", "__add__", "__radd__", "__neg__", "__pos__",
                "__mul__", "__rmul__", "__truediv__", "__rtruediv__", "__pow__", "__rpow__",
                "__abs__", "conjugate", "__eq__"],
    "Real": ["__float__", "__trunc__", "__floor__", "__ceil__", "__round__", "__floordiv__",
             "__rfloordiv__", "__mod__", "__rmod__", "__lt__", "__le__"],
    "Rational": ["numerator", "denominator"],
    "Integral": ["__int__", "__pow__", "__lshift__", "__rlshift__", "__rshift__", "__rrshift__",
                 "__and__", "__rand__", "__xor__", "__rxor__", "__or__", "__ror__", "__invert__"],
}
MISC_NUM_MIXINS = ["Complex.__bool__", "Complex.__sub__", "Complex.__rsub__", "Real.__divmod__",
                   "Real.__rdivmod__", "Real.__complex__", "Real.real", "Real.imag",
                   "Real.conjugate", "Rational.__float__", "Integral.__index__",
                   "Integral.__float__", "Integral.numerator", "Integral.denominator"]
MISC_NUM_UNARY = {"__complex__", "real", "imag", "__neg__", "__pos__", "__abs__", "conjugate",
                  "__float__", "__trunc__", "__floor__", "__ceil__", "__round__", "numerator",
                  "denominator", "__int__", "__invert__"}
MISC_NUM_FAIL = ["__eq__", "__add__", "__neg__", "__pos__", "__floordiv__", "__mod__", "__float__",
                 "__int__", "numerator", "denominator"]


def misc_num_ops(base):
    """A concrete subclass of `base` wrapping an int; `fail` names methods that raise."""
    names = set()
    for c in base.__mro__:
        names |= set(getattr(c, "__abstractmethods__", ()))

    def check(self, name):
        if name in self.fail:
            raise ArithmeticError(name)

    def val(x):
        return x.v if hasattr(x, "v") else x

    impl = {
        "__eq__": lambda s, o: s.v == val(o),
        "__add__": lambda s, o: s.wrap(s.v + val(o)),
        "__neg__": lambda s: s.wrap(-s.v),
        "__pos__": lambda s: s.wrap(s.v),
        "__floordiv__": lambda s, o: s.wrap(s.v // val(o)),
        "__mod__": lambda s, o: s.wrap(s.v % val(o)),
        "__float__": lambda s: float(s.v),
        "__int__": lambda s: s.v,
    }
    ns = {"__slots__": ("v", "fail", "num", "den"), "__hash__": None}

    def init(self, v, fail=(), num=None, den=None):
        self.v, self.fail, self.num, self.den = v, fail, num, den
    ns["__init__"] = init
    ns["wrap"] = lambda self, v: type(self)(v, self.fail, self.num, self.den)

    def make(name):
        f = impl.get(name)

        def m(self, *a):
            check(self, name)
            if f is None:
                raise AssertionError("unexpected primitive " + name)
            return f(self, *a)
        return m

    for n in names | set(impl):
        if n in ("real", "imag", "numerator", "denominator"):
            continue
        ns[n] = make(n)
    if issubclass(base, misc_numbers.Rational) and not issubclass(base, misc_numbers.Integral):
        def num(self):
            check(self, "numerator")
            return self.num

        def den(self):
            check(self, "denominator")
            return self.den
        ns["numerator"] = property(num)
        ns["denominator"] = property(den)
    return type("Misc" + base.__name__, (base,), ns)


MISC_NUM_CLASSES = {b.__name__: misc_num_ops(b) for b in
                    (misc_numbers.Real, misc_numbers.Rational, misc_numbers.Integral)}


def misc_sf(x):
    neg = misc_math.copysign(1.0, x) < 0
    if x == 0:
        return [neg, 0, 0]
    m, e = misc_math.frexp(abs(x))
    return [neg, int(m * 2 ** 53), e - 53]


def misc_gen_numbers(rng):
    if rng.random() < 0.6:
        return misc_numeff.gen(rng)
    a = rng.choice([0, 1, -1, 2, -2, 3, 7, -7, 2 ** 53 + 1, 2 ** 63, -2 ** 64, rng.randint(-50, 50)])
    b = rng.choice([0, 1, -1, 2, -2, 3, 7, -7, 2 ** 53 + 1, 2 ** 63, -2 ** 64, rng.randint(-50, 50)])
    if rng.random() < 0.4:
        cls = rng.choice(list(MISC_NUM_STUBS))
        m = cls + "." + rng.choice(MISC_NUM_STUBS[cls])
    else:
        m = rng.choice(MISC_NUM_MIXINS)
    fail = [n for n in MISC_NUM_FAIL if rng.random() < 0.15]
    return {"fn": "misc.numbers", "m": m, "a": a, "b": b, "fail": fail}


def misc_run_numbers(case):
    if case.get("k") == "eff":
        return misc_numeff.run(case)
    cname, meth = case["m"].split(".")
    a, b, fail = case["a"], case["b"], case["fail"]
    cls = getattr(misc_numbers, cname)
    conc = MISC_NUM_CLASSES[{"Complex": "Real"}.get(cname, cname)]
    fail = frozenset(fail)
    if case["m"] == "Rational.__float__":
        x = conc(a, fail, a, b)
        def enc(v):
            return misc_sf(v)
    else:
        x = conc(a, fail)
        def enc(v):
            if hasattr(v, "v"):
                return v.v
            if isinstance(v, tuple):
                return [e.v for e in v]
            if isinstance(v, float):
                return misc_sf(v)
            if isinstance(v, complex):
                return [misc_sf(v.real), misc_sf(v.imag)]
            return v
    y = conc(b, fail)
    f = cls.__dict__[meth]
    if isinstance(f, property):
        f = f.fget
    if meth in MISC_NUM_UNARY or case["m"] == "Complex.__bool__" or meth == "__index__":
        return {"ok": misc_res(lambda: enc(f(x)))}
    return {"ok": misc_res(lambda: enc(f(x, y)))}


# --- keyword ---

import keyword as misc_keyword  # noqa: E402


def misc_gen_keyword(rng):
    pool = misc_keyword.kwlist + misc_keyword.softkwlist
    s = rng.choice(pool)
    k = rng.random()
    if k < 0.3:
        s = s + rng.choice(["", "x", " ", "_"])
    elif k < 0.4:
        s = s.upper()
    elif k < 0.5:
        s = rng.choice(["", "print", "exec", "self", "match_", "__debug__", "nonlocal ", "é"])
    return {"fn": "misc.keyword", "s": s}


def misc_run_keyword(case):
    s = case["s"]
    return {"ok": [misc_keyword.iskeyword(s), misc_keyword.issoftkeyword(s),
                   misc_keyword.kwlist, misc_keyword.softkwlist]}


# --- types ---
# misc.types, "k": "eff": every body of Lib/types.py on scripted objects. Every operation on one writes a line to a log and
# takes its outcome from a tape, as in lean/PyLean/CoreLibs/Misc/Types/EffTape.lean; the outcome and the log are compared.
# "k": "wrapper": _GeneratorWrapper around a real generator.

import _collections_abc as misc_cabc  # noqa: E402
import types as misc_types  # noqa: E402

misc_EFF = misc_types.SimpleNamespace(tape=[], vals={}, log=[], objs={}, ids={}, setup=True, bases=None)
misc_EFF_ERR = {"!A": (AttributeError, "a"), "!V": (ValueError, "v"), "!T": (TypeError, "t"), "!R": (RuntimeError, "r")}


class misc_X:
    pass


misc_EFF_GLOB = {"type": type, "int": int, "tuple": tuple, "object": object, "X": misc_X, "NoneType": type(None),
                 "FunctionType": misc_types.FunctionType, "CodeType": misc_types.CodeType,
                 "GeneratorType": misc_types.GeneratorType, "CoroutineType": misc_types.CoroutineType}


def misc_note(line):
    misc_EFF.log.append(line)


def misc_pick(*keys):
    E = misc_EFF
    xs = next(E.vals[k] for k in keys if k in E.vals)
    v = xs[(E.tape.pop(0) if E.tape else 0) % len(xs)]
    if v in misc_EFF_ERR:
        c, m = misc_EFF_ERR[v]
        raise c(m)
    return v


def misc_enc(x):
    if x is None or x is True or x is False:
        return str(x)
    if id(x) in misc_EFF.ids:
        return misc_EFF.ids[id(x)]
    t = type(x)
    if t is misc_EffMeta:
        return "type:T" + x.eff_label[1:]
    if hasattr(t, "eff_label"):
        return t.eff_label
    if t is int:
        return "int:%d" % x
    if t is str:
        return "str:" + x
    if t is tuple:
        return "tuple:" + ",".join(map(misc_enc, x))
    if t is dict:
        if "__orig_bases__" in x:  # a store into a real dict is not logged: check it here
            assert x["__orig_bases__"] is misc_EFF.bases
        return "dict:" + ",".join("%s=%s" % (k, misc_enc(v)) for k, v in x.items() if k != "__orig_bases__")
    if t is misc_types.CodeType:
        return "code:%d" % x.co_flags
    if t is misc_types.FunctionType:
        return "new:" + x.__code__.co_name
    if t is misc_types._GeneratorWrapper:
        d = x.__dict__
        assert set(d) == {"_GeneratorWrapper__wrapped", "_GeneratorWrapper__isgen", "__name__", "__qualname__"}
        return ["wrapper", misc_enc(d["_GeneratorWrapper__wrapped"]), str(d["_GeneratorWrapper__isgen"]).lower(),
                misc_enc(d["__name__"]), misc_enc(d["__qualname__"])]
    for k, v in misc_EFF_GLOB.items():
        if v is x:
            return "glob:" + k
    if t is type and x.__name__ == "N":
        return "new:class"
    raise AssertionError("no label for %s" % t)


def misc_keep(label, x):
    misc_EFF.ids[id(x)] = label
    misc_EFF.objs[label] = x
    return x


def misc_dec(s):
    if s in ("None", "True", "False"):
        return {"None": None, "True": True, "False": False}[s]
    if s in misc_EFF.objs:
        return misc_EFF.objs[s]
    kind, _, r = s.partition(":")
    if kind == "int":
        return int(r)
    if kind == "str":
        return r
    if kind == "glob":
        return misc_EFF_GLOB[r]
    if kind == "type":
        return type(misc_EFF.objs["o" + r[1:]])
    if kind == "tuple":
        return tuple(misc_dec(x) for x in r.split(",")) if r else ()
    if kind == "dict":
        return {k: misc_dec(v) for k, v in (p.split("=") for p in r.split(","))} if r else {}
    if kind == "code":
        return misc_EFF_FN[int(r)].__code__
    if kind == "fn":
        f = misc_EFF_FN[int(r)]
        return misc_keep(s, misc_types.FunctionType(f.__code__, globals(), "f"))
    if kind == "gen":
        g = misc_EFF_FN[int(r)]()
        g.__name__ = g.__qualname__ = "g"
        return misc_keep(s, g)
    if s == "coro":
        c = misc_eff_async()
        c.close()
        return misc_keep(s, c)
    if s == "abcgen":
        return misc_keep(s, MiscAbcGen())
    if s == "abcboth":
        return misc_keep(s, MiscAbcBoth())
    if s == "kbad":
        return misc_keep(s, misc_KBad())
    raise AssertionError(s)


class misc_KBad:
    def keys(self):
        misc_note("dict kbad")
        self.d = misc_dec(misc_pick("dict"))
        return self.d.keys()

    def __getitem__(self, k):
        return self.d[k]


def misc_eff_plain():
    pass


def misc_eff_gen():
    yield 1


async def misc_eff_async():
    pass


async def misc_eff_agen():
    yield 1


@misc_types.coroutine
def misc_eff_iter():
    yield 1


misc_EFF_FN = {f.__code__.co_flags: f for f in [misc_eff_plain, misc_eff_gen, misc_eff_async, misc_eff_agen, misc_eff_iter]}


class misc_EffMeta(type):
    def __subclasscheck__(cls, c):
        misc_note("sub %s %s" % (misc_enc(cls), misc_enc(c)))
        return misc_dec(misc_pick("sub"))


def misc_call_text(f, args, kw):
    return "call %s(%s;%s)" % (f, ",".join(map(misc_enc, args)), ",".join("%s=%s" % (k, misc_enc(v)) for k, v in kw.items()))


def misc_eff_class(label, name):
    note, pick, enc, dec = misc_note, misc_pick, misc_enc, misc_dec

    def __getattribute__(self, a):
        note("get %s %s" % (label, a))
        return dec(pick(a, "get"))

    def __setattr__(self, a, v):
        note("set %s %s %s" % (label, a, enc(v)))
        pick("set")

    def __call__(self, *args, **kw):
        note(misc_call_text(label, args, kw))
        return dec(pick("call:" + label, "call"))

    def __bool__(self):
        note("bool " + label)
        return dec(pick("truth"))

    def __repr__(self):
        note("repr " + label)
        return dec(pick("repr"))

    def __setitem__(self, k, v):
        note("setitem %s %s %s" % (label, enc(k), enc(v)))
        pick("set")

    def __getitem__(self, k):
        note("item %s %s" % (label, enc(k)))
        return dec(pick("item"))

    def __and__(self, o):
        note("binop & %s %s" % (label, enc(o)))
        return dec(pick("binop"))

    def __or__(self, o):
        note("binop | %s %s" % (label, enc(o)))
        return dec(pick("binop"))

    def __len__(self):
        note("len " + label)
        return dec(pick("len"))

    def __iter__(self):
        note("iter " + label)
        return dec(pick("iter"))

    def __next__(self):
        note("next " + label)
        v = pick("next")
        if v == "stop":
            raise StopIteration
        return dec(v)

    def __new__(cls, *args, **kw):
        if misc_EFF.setup:
            return object.__new__(cls)
        note(misc_call_text("type:T" + label[1:], args, kw))
        return dec(pick("call:type", "call"))

    @staticmethod
    def __prepare__(*args, **kw):
        note(misc_call_text("prep:T" + label[1:], args, kw))
        return dec(pick("prep"))

    ns = dict(__getattribute__=__getattribute__, __setattr__=__setattr__, __repr__=__repr__, __bool__=__bool__,
              __setitem__=__setitem__, __getitem__=__getitem__, __and__=__and__, __or__=__or__, __iter__=__iter__,
              __new__=__new__, __prepare__=__prepare__, __hash__=object.__hash__, eff_label=label, __module__="mod")
    if label == "o5":
        ns["__next__"] = __next__
    else:
        ns["__len__"] = __len__
    if label != "o1":
        ns["__call__"] = __call__
    return misc_EffMeta(name, (), ns)


misc_EFF_OBJS = {"o%d" % i: misc_eff_class("o%d" % i, n)()
                 for i, n in enumerate(["T0", "T1", "it's", "a\"'\\\n", 'q"', "T5"])}
misc_EFF.setup = False


class MiscAbcGen(misc_cabc.Generator):
    def send(self, v):
        raise StopIteration

    def throw(self, *a):
        raise StopIteration


class MiscAbcBoth(MiscAbcGen):
    def __await__(self):
        return iter(())


misc_cabc.Coroutine.register(MiscAbcBoth)


class misc_AbcMeta(type):
    """Stands for `_collections_abc.Generator` or `Coroutine` during a call: scripted on scripted objects, else the real one."""

    def __instancecheck__(cls, o):
        if hasattr(type(o), "eff_label"):
            misc_note("abc %s %s" % (cls.__name__, misc_enc(o)))
            return misc_dec(misc_pick("abc"))
        return isinstance(o, cls.real)


misc_EFF_ABC = [misc_AbcMeta(n, (), {"real": getattr(misc_cabc, n)}) for n in ("Generator", "Coroutine")]


def misc_eff_types_gen(rng, op):
    objs = ["o0", "o2", "o3", "o4"]
    o = lambda: rng.choice(objs)  # noqa: E731
    fl = ["int:%d" % n for n in [3, 35, 131, 291, 0x20, 0x100, 0x80, 0x180, 0x1a0, 0, 0x200, 2 ** 40 + 0x20]] + ["o4", "!V"]
    real = ["fn:%d" % n for n in misc_EFF_FN]
    code = ["code:%d" % n for n in misc_EFF_FN]
    vals = {
        "get": ["o2", "o3", "!A", "!V", "o0"], "set": ["ok", "ok", "ok", "ok", "!V", "!A"], "call": ["o2", "o3", "!V", "!T", "!A"],
        "__class__": ["o2", "glob:type", "glob:tuple", "glob:int", "!A", "!V"], "truth": ["False", "True", "True", "!V"],
        "iter": ["o5", "o5", "o5", "o5", "!V"], "next": ["stop", "o2", "o3", "o4", "o0", "!V"],
        "len": ["int:2", "int:0", "int:1", "int:5", "!T", "!V"], "item": ["o2", "o3", "o4", "!V"],
        "binop": ["o2", "int:0", "int:32", "!V"], "sub": ["False", "True", "True", "!V"], "repr": ["str:r", "!V"],
        "prep": ["o0", "o3", "o0", "!V"], "dict": ["dict:", "dict:a=o2", "dict:metaclass=type:T3,b=o4", "dict:b=o3,metaclass=o2", "!V", "!A"],
        "abc": ["True", "False", "True", "!V"], "__mro_entries__": ["o3", "o4", "o3", "!A", "o1", "!V"],
        "call:type": ["o2", "o3", "o4", "!V", "!T"]}
    tup = ["tuple:o3,o4", "tuple:", "tuple:o2", "tuple:o0,o2,o4", "o3", "int:5", "!V", "!T", "!A"]
    kw, args = [], []
    bases = lambda pool, n=4: "tuple:" + ",".join(rng.choice(pool) for _ in range(rng.randrange(n)))  # noqa: E731
    kwds = lambda: rng.choice(["None", "None", "dict:", "dict:metaclass=" + o(), "dict:metaclass=type:T%d" % rng.choice([0, 2, 3, 4]),  # noqa: E731
                               "dict:x=o4,metaclass=%s,a=o3" % rng.choice([o(), "type:T3", "glob:type"]), "dict:b=o2,a=o3", "kbad"])
    if op in ("resolve", "update"):
        vals["call:o3"] = vals["call:o4"] = tup + ["tuple:glob:int,o3"]
        if rng.random() < .6:
            vals["__class__"] = ["o2", "!A", "glob:tuple", "glob:int"] + ["glob:type", "!V"][:rng.randrange(3)]
        pool = objs + ["glob:int", "type:T2", "int:5", "str:x"]
        args = [bases(pool, 5) if op == "update" or rng.random() < .7 else o()]
    elif op == "calc":
        args = [rng.choice([o(), "glob:type", "type:T2", "type:T3", "type:T0"]), bases(objs + ["glob:int"]) if rng.random() < .7 else o()]
        vals["__bases__"] = ["o2", "!A", "!V"]
    elif op in ("prepare", "new"):
        vals["__prepare__"] = ["o2", "o0", "!A", "!A", "!V", "o1"]
        vals["call:o3"] = vals["call:o4"] = tup
        vals["call:o2"] = vals["call:o0"] = ["o0", "o3", "o4", "!V", "!A"]
        if rng.random() < .5:
            vals["__class__"] = ["o2", "glob:tuple", "glob:tuple", "glob:int", "!A", "glob:type", "!V"]
        args = ["str:N", bases(objs + (["glob:int"] if op == "prepare" else [])) if rng.random() < .75 else o(), kwds()]
        if op == "new":
            args.append(rng.choice(["None", "o0", "o2", "o1", "o3"]))
            if args[2] == "dict:x=o4,metaclass=glob:type,a=o3":
                args[2] = "None"
    elif op == "orig":
        args = [rng.choice(objs * 3 + ["glob:int", "None", "int:5", "str:x"])]
        vals["__dict__"] = vals["get"] + ["dict:"]
        vals["__dict__"] = [v for v in vals["__dict__"] if v != "dict:"]
        vals["__bases__"] = ["o2", "tuple:glob:object", "!A", "!V"]
    elif op.startswith("dca_"):
        f = lambda: rng.choice(["None", "o0", "o2", "o3"])  # noqa: E731
        vals.update({"fget": ["o2", "None", "o3", "!A", "!V"], "fset": ["o2", "None", "o3", "!A", "!V"],
                     "fdel": ["o2", "None", "o3", "!A", "!V"], "__doc__": ["None", "str:d", "str:", "o3", "!A", "!V"],
                     "overwrite_doc": ["True", "False", "o3", "!A", "!V"],
                     "__isabstractmethod__": ["True", "False", "o3", "None", "int:1", "!A", "!V"]})
        if rng.random() < .5:
            vals.update({k: [v for v in vals[k] if v[0] != "!"] for k in ["fget", "fset", "fdel", "__doc__", "overwrite_doc"]})
        me = o()
        args = {"dca_init": lambda: [me, f(), f(), f(), rng.choice(["None", "None", "str:", "str:D", "o3", "False"])],
                "dca_get": lambda: [me, rng.choice(["None", "o3", "int:5", "None"])],
                "dca_set": lambda: [me, rng.choice(["o3", "int:5"]), f()], "dca_delete": lambda: [me, rng.choice(["o3", "int:5"])]
                }.get(op, lambda: [me, f()])()
    elif op in ("gw_init", "gw_iter"):
        args = [o()] if rng.random() < .8 else [rng.choice(["gen:%d" % misc_eff_gen.__code__.co_flags, "abcgen", "abcboth", "coro"])]
        if args == ["coro"]:
            args = ["abcgen"]
        vals["__class__"] = ["glob:GeneratorType", "glob:GeneratorType", "o2", "glob:X", "glob:CoroutineType", "!A", "!V"]
        vals["__name__"] = ["str:n", "None", "o3", "!A", "!V"]
        vals["__qualname__"] = ["str:q", "int:5", "!A", "!A", "!V"]
    elif op == "cr_state":
        args = [o()]
        st = lambda: "str:" + "".join(rng.choice(["GEN_", "GEN", "G", "E", "N", "_", "CORO_", "x"]) for _ in range(rng.randrange(7)))  # noqa: E731
        vals["gi_state"] = [rng.choice(["str:GEN_CREATED", "str:GEN_RUNNING", "str:GEN_SUSPENDED", "str:GEN_CLOSED"]), st(), st(), st(), "o3", "int:5", "!A", "!V"]
    elif op.startswith("gi_"):
        args = [o()]
        vals["get"] = ["o2", "None", "int:1", "True", "str:s", "!A", "!V", "!T"]
    elif op in ("send", "throw", "close"):
        args = [o()] + {"send": [o()], "throw": [o() for _ in range(rng.randrange(1, 4))], "close": []}[op]
    elif op == "next":
        args = ["o5"]
    elif op == "coroutine":
        args = [rng.choice(objs * 3 + real + ["o1", "int:5", "None"])]
        vals.update(functools_EFF_FUNC)
        vals.update({"__class__": ["glob:FunctionType", "glob:FunctionType", "glob:CodeType", "glob:CodeType", "glob:X", "!V", "!A"],
                     "__code__": ["o3", "o3", "None", "!A", "!V"] + code, "co_flags": fl})
        if rng.random() < .6:
            vals["__class__"] = ["glob:FunctionType"] if rng.random() < .3 else ["glob:FunctionType"] * 8 + ["glob:X", "!V"]
            vals["__code__"] = code + ["o3", "!A"]
    else:
        assert op == "wrapped"
        g = [f.__code__.co_flags for f in (misc_eff_gen, misc_eff_iter)]
        vals["call"] = ["o3", "o4", "o0", "gen:%d" % g[0], "gen:%d" % g[1], "coro", "abcgen", "abcboth", "int:5", "None", "!V", "!T"]
        vals["__class__"] = ["glob:X", "glob:GeneratorType", "glob:GeneratorType", "glob:CoroutineType", "!V", "!A"]
        vals["gi_code"] = ["o3", "!A", "!V"] + code
        vals["co_flags"] = fl
        args = [o()] + [o() for _ in range(rng.randrange(3))]
        kw = [[k, o()] for k in rng.sample(["a", "b", "func"], rng.randrange(3))]
    if rng.random() < .3:  # runs that raise less often get further
        vals = {k: [x for x in v if x[0] != "!"] or v for k, v in vals.items()}
    return {"fn": "misc.types", "k": "eff", "op": op, "args": args, "kw": kw, "vals": [[k, v] for k, v in vals.items()],
            "tape": [rng.randrange(60) for _ in range(rng.randrange(40))]}


misc_EFF_OPS = ["resolve", "resolve", "update", "calc", "prepare", "prepare", "new", "new", "new", "orig", "dca_init", "dca_get",
                "dca_set", "dca_delete", "dca_getter", "dca_getter", "dca_setter", "dca_deleter", "gw_init", "gw_iter", "cr_state",
                "gi_code", "gi_frame", "gi_running", "gi_yieldfrom", "gi_suspended", "gi_state", "send", "throw", "close",
                "next", "coroutine", "coroutine", "wrapped", "wrapped"]


def misc_eff_types_run(case):
    E, T, op = misc_EFF, misc_types, case["op"]
    E.vals, E.tape, E.log, E.ids, E.bases = {k: v for k, v in case["vals"]}, list(case["tape"]), [], {}, None
    E.objs = dict(misc_EFF_OBJS)
    a = [misc_dec(x) for x in case["args"]]
    kw = {k: misc_dec(v) for k, v in case["kw"]}
    D = T.DynamicClassAttribute
    old = misc_cabc.Generator, misc_cabc.Coroutine
    if op == "wrapped":  # coroutine() of a plain function that passes the call on, so that only the call is logged
        call = T.coroutine(lambda *args, **kwargs: a[0](*args, **kwargs))

    def wrap():
        w = T._GeneratorWrapper(misc_X())
        w._GeneratorWrapper__wrapped = a[0]
        return w

    def build():
        def rec(name, bs, ns):
            return ("n" if "__orig_bases__" in ns else "") + misc_enc(bs)
        return __build_class__(lambda: None, "N", *a[0], metaclass=rec)

    def resolve():  # "n" marks a new tuple
        r = T.resolve_bases(a[0])
        return misc_enc(r) if r is a[0] else "n" + misc_enc(r)

    def new():
        E.bases = a[1]
        return misc_enc(T.new_class(*a))

    def prepare():
        given = dict(a[2]) if type(a[2]) is dict else None
        m, ns, k = T.prepare_class(*a)
        assert k is not a[2] and (given is None or list(a[2].items()) == list(given.items()))
        return [misc_enc(m), misc_enc(ns), misc_enc(k)]

    def it():
        w = T._GeneratorWrapper(a[0])
        n = len(E.log)
        r = w.__iter__()
        assert w.__await__() is r and len(E.log) == n
        return "self" if r is w else misc_enc(r)

    def coro():
        before = getattr(a[0], "__code__", None) if case["args"][0].startswith("fn:") else None
        r = T.coroutine(a[0])
        if before is not None and a[0].__code__ is not before:
            assert a[0].__code__ == before.replace(co_flags=before.co_flags | 0x100)
            E.log.append("set %s __code__ %s" % (case["args"][0], misc_enc(a[0].__code__)))
        return misc_enc(r)

    run = {
        "resolve": resolve, "update": build, "calc": lambda: misc_enc(T._calculate_meta(*a)),
        "prepare": prepare, "new": new, "orig": lambda: misc_enc(T.get_original_bases(a[0])),
        "dca_init": lambda: D.__init__(*a), "dca_get": lambda: misc_enc(D.__get__(*a)), "dca_set": lambda: D.__set__(*a),
        "dca_delete": lambda: D.__delete__(*a), "dca_getter": lambda: misc_enc(D.getter(*a)),
        "dca_setter": lambda: misc_enc(D.setter(*a)), "dca_deleter": lambda: misc_enc(D.deleter(*a)),
        "gw_init": lambda: misc_enc(T._GeneratorWrapper(a[0])), "gw_iter": it, "next": lambda: misc_enc(wrap().__next__()),
        "send": lambda: misc_enc(wrap().send(*a[1:])), "throw": lambda: misc_enc(wrap().throw(*a[1:])),
        "close": lambda: misc_enc(wrap().close()), "coroutine": coro, "wrapped": lambda: misc_enc(call(*a[1:], **kw)),
    }.get(op, lambda: misc_enc(getattr(wrap(), op)))
    try:
        if op == "wrapped":
            misc_cabc.Generator, misc_cabc.Coroutine = misc_EFF_ABC
        r = py_result(run)
    finally:
        misc_cabc.Generator, misc_cabc.Coroutine = old
    return functools_eff_out(r, E.log)


def misc_gen_types(rng):
    op = os.environ.get("MISC_TYPES_OP") or rng.choice(misc_EFF_OPS)
    if rng.random() < .97:
        return misc_eff_types_gen(rng, op)
    return {"fn": "misc.types", "k": "wrapper", "items": [rng.randint(1, 9) for _ in range(rng.randint(0, 3))],
            "ops": [rng.choice([["next"], ["next"], ["send", 0], ["send", 1], ["throw"], ["close"], ["attrs"]])
                    for _ in range(rng.randint(1, 7))]}


def misc_run_types(case):
    if case["k"] == "eff":
        return misc_eff_types_run(case)
    items = case["items"]

    def g():
        for x in items:
            yield x
    w = misc_types._GeneratorWrapper(g())
    out = []
    for op in case["ops"]:
        name = op[0]
        if name == "next":
            r = misc_res(lambda: next(w))
        elif name == "send":
            r = misc_res(lambda: w.send(op[1] or None))
        elif name == "throw":
            r = misc_res(lambda: w.throw(ValueError("thrown")))
        elif name == "close":
            r = misc_res(lambda: 0 if w.close() is None else 1)
        else:
            st = ["GEN_CREATED", "GEN_SUSPENDED", "GEN_CLOSED"].index(w.gi_state)
            assert w.cr_state == ["CORO_CREATED", "CORO_SUSPENDED", "CORO_CLOSED"][st]
            r = [["ok", 1 if w.gi_code is g.__code__ else 0], ["ok", 1 if w.gi_frame is not None else 0],
                 ["ok", 1 if w.gi_running else 0], ["ok", 1 if w.gi_yieldfrom is not None else 0],
                 ["ok", 1 if w.gi_suspended else 0], ["ok", st]]
        out.append(r)
    return {"ok": out}


# --- contextlib ---

import contextlib as misc_contextlib  # noqa: E402
import tempfile as misc_tempfile  # noqa: E402

sys.unraisablehook = lambda unraisable: None  # generators dropped mid-script


class MiscRt(RuntimeError):
    pass


class BadInit(Exception):
    def __init__(self):
        raise ValueError("init failed")


class MiscEG(ExceptionGroup):
    pass


class MiscDerEG(ExceptionGroup):
    def derive(self, excs):
        return MiscDerEG("d:" + self.message, excs)


class MiscBadEG(ExceptionGroup):
    def derive(self, excs):
        return 5


import abc as misc_abc  # noqa: E402


class MiscAbc(misc_abc.ABC):
    pass


MiscAbc.register(ValueError)


class MiscAbcExc(Exception, metaclass=misc_abc.ABCMeta):
    pass


MiscAbcExc.register(KeyError)


class MiscFailStack(misc_contextlib.ExitStack):
    fail = False

    def __init__(self):
        if MiscFailStack.fail:
            raise ValueError("init")
        super().__init__()


class MiscFailAStack(misc_contextlib.AsyncExitStack):
    def __init__(self):
        if MiscFailStack.fail:
            raise ValueError("init")
        super().__init__()


class MiscRawAgen:
    """An object used as `gen` that is no async generator: each call raises or returns an awaitable."""
    def __init__(self, steps):
        self.steps = list(steps)

    def _do(self, thrown=None):
        sp = self.steps.pop(0) if self.steps else ["stopa"]
        k = sp[0]
        if k == "val":
            async def v():
                return sp[1]
            return v()
        if k == "stop":
            raise StopIteration
        if k == "stopa":
            raise StopAsyncIteration
        if k == "raise":
            raise MISC_EXC[sp[1]]("raw")
        if thrown is not None:
            raise thrown
        raise RuntimeError("raw")

    def __anext__(self):
        return self._do()

    def athrow(self, v):
        return self._do(v)

    def aclose(self):
        return self._do()


def misc_init_func(fk):
    if fk == "raise":
        def f():
            raise ValueError("call")
        return f
    if fk == "nodoc":
        def f():
            yield 1
        return f
    if fk in ("docattr", "docval"):
        class F:
            @property
            def __doc__(self):
                raise (AttributeError if fk == "docattr" else ValueError)("doc")

            def __call__(self):
                def g():
                    yield 1
                return g()
        return F()

    def f():
        "D"
        yield 1
    return f


MISC_EXC = {c.__name__: c for c in
            (ValueError, KeyError, LookupError, RuntimeError, MiscRt, StopIteration,
             StopAsyncIteration, GeneratorExit, KeyboardInterrupt, BadInit)}


def misc_run_co(coro):
    """Drive a coroutine that never suspends."""
    try:
        coro.send(None)
    except StopIteration as e:
        return e.value
    raise AssertionError("coroutine suspended")


def misc_gen_of(script):
    def gen():
        thrown = None
        for step in script:
            k = step[0]
            if k == "y":
                try:
                    yield step[1]
                    thrown = None
                except BaseException as e:
                    thrown = e
            elif k == "ret":
                return
            elif k == "raise":
                raise MISC_EXC[step[1]]("gen")
            else:
                if thrown is not None:
                    raise thrown
                raise RuntimeError("nothing")
    return gen


def misc_agen_of(script):
    async def gen():
        thrown = None
        for step in script:
            k = step[0]
            if k == "y":
                try:
                    yield step[1]
                    thrown = None
                except BaseException as e:
                    thrown = e
            elif k == "ret":
                return
            elif k == "raise":
                raise MISC_EXC[step[1]]("gen")
            else:
                if thrown is not None:
                    raise thrown
                raise RuntimeError("nothing")
    return gen


def misc_arg0(e):
    return e.args[0] if e.args and isinstance(e.args[0], str) else ""


def misc_desc(e, labels, d=3):
    if e is None:
        return None
    if d == 0:
        return "..."
    for o, l in labels:
        if o is e:
            return l
    return [type(e).__name__, misc_arg0(e), misc_desc(e.__cause__, labels, d - 1),
            misc_desc(e.__context__, labels, d - 1)]


def misc_cres(thunk, labels):
    try:
        return ["ok", thunk()]
    except BaseException as e:
        return ["exc", misc_desc(e, labels)]


def misc_some_tb():
    try:
        raise ValueError
    except ValueError as e:
        return e.__traceback__


def misc_gen_ctx(rng):
    excs = ["ValueError", "KeyError", "RuntimeError", "MiscRt", "StopIteration",
            "StopAsyncIteration", "GeneratorExit", "KeyboardInterrupt"]
    def step():
        k = rng.random()
        if k < 0.45:
            return ["y", rng.randint(1, 9)]
        if k < 0.6:
            return ["ret"]
        if k < 0.8:
            return ["reraise"]
        return ["raise", rng.choice(excs)]
    def script():
        s = [["y", 1]] if rng.random() < 0.8 else []
        return s + [step() for _ in range(rng.randint(0, 3))]
    def body():
        return None if rng.random() < 0.4 else rng.choice(excs)
    kind = rng.choice(["gcm", "gcm", "gcm", "with", "deco", "suppress", "suppress", "stack", "stack",
                       "stack", "redirect", "chdir", "hook", "closing", "null", "init", "agraw",
                       "agraw", "aclosing", "wraps", "wraps"])
    case = {"fn": "misc.ctx", "k": kind}
    if kind == "gcm":
        case["async"] = rng.random() < 0.4
        case["script"] = script()
        ops = [["enter"]] if rng.random() < 0.9 else []
        for _ in range(rng.choice([1, 1, 1, 2])):
            k = rng.random()
            if k < 0.3:
                ops.append(["exit_none"])
            elif k < 0.8:
                ops.append(["exit_inst", rng.choice(excs), rng.random() < 0.5])
            else:
                ops.append(["exit_type", rng.choice(excs + ["BadInit"])])
        if rng.random() < 0.1:
            ops.append(["enter"])
        if rng.random() < 0.15:
            ops.insert(rng.randint(0, len(ops)), ["recreate"])
        case["ops"] = ops
    elif kind in ("with", "deco"):
        case["async"] = rng.random() < 0.4
        case["script"] = script()
        case["body"] = body()
    elif kind == "suppress":
        names = ["ValueError", "KeyError", "RuntimeError", "KeyboardInterrupt"]
        def tree(d=0):
            if d < 2 and rng.random() < 0.5 or d == 0 and rng.random() < .7:
                kids = [tree(d + 1) for _ in range(rng.randint(1, 3))]
                has_base = misc_tree_base(kids)
                c = "BaseExceptionGroup" if has_base else rng.choice(
                    ["ExceptionGroup", "MiscEG", "BaseExceptionGroup", "MiscDerEG", "MiscBadEG"])
                return ["group", c, kids]
            return ["leaf", rng.choice(names)]
        extra = ["MiscAbc", "MiscAbcExc", "tuple", "three"] if rng.random() < 0.5 else []
        case["classes"] = rng.sample(names + ["LookupError", "ExceptionGroup", "BaseExceptionGroup"] + extra,
                                     rng.randint(0, 3))
        case["tree"] = tree()
        case["with"] = rng.random() < 0.5
        case["exctype"] = rng.choice(["type"] * 8 + ["none", "int"])
        case["noinst"] = rng.random() < 0.08
    elif kind == "stack":
        a = rng.random() < 0.4
        case["async"] = a
        def beh(d=0):
            k = rng.random()
            if k < 0.4:
                return ["ret", rng.random() < 0.4]
            if k < 0.62:
                return ["raise", rng.choice(excs)]
            if k < 0.7:
                return ["stop"]
            if k < 0.85 or d > 0:
                return ["reraise"]
            return ["pushcb", beh(1), rng.randint(50, 60)]
        def abeh(asy):
            # a plain function where an awaitable is expected may only raise
            if asy and rng.random() < 0.3:
                return ["plain", rng.choice([["raise", rng.choice(excs)], ["stop"], ["reraise"]])]
            return beh()
        ops = []
        for i in range(rng.randint(0, 5)):
            k = rng.random()
            asy = a and rng.random() < 0.5
            if k < 0.25:
                ops.append(["push_fn", i, abeh(asy), asy])
            elif k < 0.5:
                kind2 = rng.choice(["push_cm", "push_cm", "push_static"])
                ops.append([kind2, i, abeh(asy) if kind2 == "push_static" else beh(), asy,
                            rng.choice(["static", "class", "noget"])])
                if rng.random() < .1:
                    ops.append(["push_descfail", asy])
            elif k < 0.75:
                ops.append(["callback", i, abeh(asy), asy])
            elif k < 0.9:
                ops.append(["enter_ctx", i, beh(), rng.randint(0, 9),
                            rng.choice(["ok"] * 6 + ["fail", "stop"]), a])
            else:
                ops.append(["enter_bad", a, rng.choice(["none", "noexit", "enterfail", "exitfail"]),
                            rng.random() < 0.5])
            if rng.random() < 0.1:
                ops.append(["pop_all", rng.random() < 0.3])
        if rng.random() < 0.8:
            exc = None if rng.random() < 0.4 else rng.choice(excs)
            ops.append(["exit", exc, exc is not None and rng.random() < 0.5])
        else:
            ops.append(["close"])
        case["ops"] = ops
    elif kind == "redirect":
        case["ops"] = [[rng.choice(["enter", "enter", "exit", "enter", "enter", "exit", "del"]),
                        rng.randint(0, 1)] for _ in range(rng.randint(1, 7))]
    elif kind == "chdir":
        case["paths"] = [rng.choice(["/usr", "/", "/nonexistent", "."]) for _ in range(2)]
        case["ops"] = [[rng.choice(["enter", "enter", "exit", "enter", "enter", "exit", "gone"]),
                        rng.randint(0, 1)] for _ in range(rng.randint(1, 7))]
    elif kind == "init":
        case["async"] = rng.random() < 0.5
        case["func"] = rng.choice(["gen", "nodoc", "raise", "docattr", "docval"])
    elif kind == "agraw":
        def rstep():
            k = rng.random()
            if k < 0.35:
                return ["val", rng.randint(1, 9)]
            if k < 0.5:
                return ["stop"]
            if k < 0.65:
                return ["stopa"]
            if k < 0.85:
                return ["raise", rng.choice(excs)]
            return ["reraise"]
        case["steps"] = [rstep() for _ in range(rng.randint(0, 4))]
        ops = [["enter"]] if rng.random() < 0.85 else []
        for _ in range(rng.choice([1, 1, 2])):
            k = rng.random()
            if k < 0.3:
                ops.append(["exit_none"])
            elif k < 0.8:
                ops.append(["exit_inst", rng.choice(excs)])
            else:
                ops.append(["exit_type", rng.choice(excs + ["BadInit"])])
        case["ops"] = ops
    elif kind == "aclosing":
        case["aclose"] = rng.choice(["ok", "ok", "raise", "stop"])
        case["body"] = body()
    elif kind == "wraps":
        vals = [["s", "x"], ["s", "y"], ["i", 5], ["none"], ["t", 1], ["t", 0], ["l"], ["fn"]]
        strs = [["s", "x"], ["s", "y"]]
        good = {"__module__": vals, "__doc__": vals, "__name__": strs, "__qualname__": strs,
                "__annotate__": [["none"], ["fn"]], "__type_params__": [["t", 1], ["t", 0]]}
        def wspec(n):
            k = rng.random()
            if k < 0.1:
                return ["attr"]
            if k < 0.14:
                return ["raise"]
            if k < 0.9:
                return ["val", rng.choice(good[n])]
            return ["val", rng.choice(vals)]
        names = ["__module__", "__name__", "__qualname__", "__doc__", "__annotate__", "__type_params__"]
        case["attrs"] = [[n, wspec(n)] for n in names]
        k = rng.random()
        if k < 0.1:
            case["dict"] = ["attr"]
        elif k < 0.15:
            case["dict"] = ["raise"]
        elif k < 0.2:
            case["dict"] = ["int"]
        else:
            keys = rng.sample(["__wrapped__", "__name__", "__doc__", "a", "b"], rng.randint(0, 3))
            case["dict"] = ["dict", [[kk, rng.choice(vals)] for kk in keys]]
        case["async"] = rng.random() < 0.5
        case["ph"] = rng.random() < 0.04
        case["with"] = rng.random() < 0.4
    elif kind == "hook":
        a = rng.random() < 0.5
        ms = ["__aenter__", "__aexit__"] if a else ["__enter__", "__exit__"]
        case["async"] = a
        case["exact"] = rng.random() < 0.8
        case["mro"] = [[[m, rng.random() < 0.3] for m in ms if rng.random() < 0.6]
                       for _ in range(rng.randint(1, 3))] + [[]]
    elif kind == "closing":
        case["fail"] = rng.random() < 0.3
        case["body"] = body()
    else:
        case["v"] = rng.randint(0, 9)
        case["body"] = body()
    return case


def misc_tree_base(kids):
    for k in kids:
        if k[0] == "leaf" and k[1] == "KeyboardInterrupt":
            return True
        if k[0] == "group" and (k[1] == "BaseExceptionGroup" and misc_tree_base(k[2])):
            return True
    return False


def misc_build_tree(t):
    if t[0] == "leaf":
        return MISC_EXC[t[1]]("leaf")
    cls = {"ExceptionGroup": ExceptionGroup, "BaseExceptionGroup": BaseExceptionGroup,
           "MiscEG": MiscEG, "MiscDerEG": MiscDerEG, "MiscBadEG": MiscBadEG}[t[1]]
    return cls("g", [misc_build_tree(c) for c in t[2]])


def misc_tree_enc(e, orig):
    if e is orig:
        return "orig"
    if isinstance(e, BaseExceptionGroup):
        return [type(e).__name__, e.message, [misc_tree_enc(c, orig) for c in e.exceptions]]
    return [type(e).__name__, misc_arg0(e)]


class MiscNoCM:
    pass


class MiscRaisingDescr:
    def __get__(self, o, t=None):
        raise ValueError("descr")


class MiscNoExit:
    def __enter__(self):
        raise AssertionError("not reached")

    async def __aenter__(self):
        raise AssertionError("not reached")


class MiscEnterFail:
    __enter__ = __aenter__ = MiscRaisingDescr()
    __exit__ = __aexit__ = MiscRaisingDescr()


class MiscExitFail:
    def __enter__(self):
        raise AssertionError("not reached")

    async def __aenter__(self):
        raise AssertionError("not reached")

    __exit__ = __aexit__ = MiscRaisingDescr()


class MiscPushFail:
    __exit__ = __aexit__ = MiscRaisingDescr()


def misc_raw_exit(f, kind):
    """A class whose `__exit__` reaches `_descriptor_get` as a class, as an object with no `__get__`, or as a staticmethod."""
    if kind == "class":
        class Raw:
            def __new__(cls, *a):
                return f(*a)
    elif kind == "noget":
        class Call:
            def __call__(self, *a):
                return f(*a)
        Raw = Call()
    else:
        Raw = staticmethod(f)

    class S:
        __exit__ = __aexit__ = Raw
    return S


def misc_stack_fn(run, log, tag, stack_ref):
    def f(*a):
        return run(a[1] if len(a) >= 2 else None)
    return f


def misc_run_stack(case):
    a = case["async"]
    Stack = MiscFailAStack if a else MiscFailStack
    box = [Stack()]
    log = []
    labels = []

    def behave(i, b, tag, d):
        log.append([i, tag, misc_desc(d, labels, 1)])
        if b[0] == "ret":
            return b[1]
        if b[0] == "raise":
            raise MISC_EXC[b[1]]("cb")
        if b[0] == "stop":
            raise StopIteration("cb")
        if b[0] == "reraise":
            if d is not None:
                raise d
            raise RuntimeError("nothing")
        i2, b2 = b[2], b[1]
        def f(*x):
            return behave(i2, b2, "s", x[1] if len(x) > 1 else None)
        box[0].push(f)
        return False

    def afn(i, b):
        if b[0] == "plain":
            def g(*x):
                return behave(i, b[1], "a", x[1] if len(x) > 1 else None)
            return g

        async def f(*x):
            return behave(i, b, "a", x[1] if len(x) > 1 else None)
        return f

    def fn(i, b):
        def f(*x):
            return behave(i, b, "s", x[1] if len(x) > 1 else None)
        return f

    def cm(i, b, v=None, fails="ok"):
        class C:
            def __enter__(self):
                if fails == "fail":
                    raise ValueError("enter")
                if fails == "stop":
                    raise StopIteration("enter")
                return v

            def __exit__(self, *x):
                return behave(i, b, "s", x[1])
        return C()

    def acm(i, b, v=None, fails="ok"):
        class C:
            async def __aenter__(self):
                if fails == "fail":
                    raise ValueError("enter")
                return v

            async def __aexit__(self, *x):
                return behave(i, b, "a", x[1])

        if fails == "stop":
            def plain_aenter(self):
                raise StopIteration("enter")
            C.__aenter__ = plain_aenter
        return C()

    out = []
    for op in case["ops"]:
        k = op[0]
        if k == "push_fn":
            f = afn(op[1], op[2]) if op[3] else fn(op[1], op[2])
            r = box[0].push_async_exit(f) if op[3] else box[0].push(f)
            out.append([op[1], r is f])
        elif k == "push_cm":
            f = acm(op[1], op[2]) if op[3] else cm(op[1], op[2])
            r = box[0].push_async_exit(f) if op[3] else box[0].push(f)
            out.append([op[1], r is f])
        elif k == "push_static":
            S = misc_raw_exit((afn if op[3] else fn)(op[1], op[2]), op[4])
            f = S()
            r = box[0].push_async_exit(f) if op[3] else box[0].push(f)
            out.append([op[1], r is f])
        elif k == "push_descfail":
            if op[1]:
                out.append(misc_cres(lambda: box[0].push_async_exit(MiscPushFail()) and None, labels))
            else:
                out.append(misc_cres(lambda: box[0].push(MiscPushFail()) and None, labels))
        elif k == "callback":
            f = afn(op[1], op[2]) if op[3] else fn(op[1], op[2])
            r = box[0].push_async_callback(f) if op[3] else box[0].callback(f)
            out.append([op[1], r is f])
        elif k == "enter_ctx":
            i, b, v, fails, is_async = op[1], op[2], op[3], op[4], op[5]
            if is_async:
                c = acm(i, b, v, fails)
                out.append(misc_cres(lambda: misc_run_co(box[0].enter_async_context(c)), labels))
            else:
                c = cm(i, b, v, fails)
                out.append(misc_cres(lambda: box[0].enter_context(c), labels))
        elif k == "enter_bad":
            bad = {"none": MiscNoCM, "noexit": MiscNoExit, "enterfail": MiscEnterFail, "exitfail": MiscExitFail}[op[2]]

            def call(bad=bad, isa=op[1]):
                if isa:
                    return misc_run_co(box[0].enter_async_context(bad()))
                return box[0].enter_context(bad())

            def in_except(call=call):
                try:
                    raise KeyError("handled")
                except KeyError:
                    return call()
            out.append(misc_cres(in_except if op[3] else call, labels))
        elif k == "pop_all":
            old = box[0]
            MiscFailStack.fail = op[1]
            try:
                box[0] = old.pop_all()
                out.append(len(old._exit_callbacks))
            except ValueError as e:
                out.append([["exc", misc_desc(e, labels)], len(old._exit_callbacks)])
            finally:
                MiscFailStack.fail = False
        elif k == "exit":
            exc = None if op[1] is None else MISC_EXC[op[1]]("body")
            if exc is not None:
                labels.append((exc, "value"))
            details = (None, None, None) if exc is None else (type(exc), exc, exc.__traceback__)
            def call():
                if a:
                    return misc_run_co(box[0].__aexit__(*details))
                return box[0].__exit__(*details)
            def run():
                if op[2]:
                    try:
                        raise exc
                    except BaseException:
                        return bool(call())
                return bool(call())
            out.append(misc_cres(run, labels))
        else:
            if a:
                out.append(misc_cres(lambda: misc_run_co(box[0].aclose()), labels))
            else:
                out.append(misc_cres(box[0].close, labels))
    return {"ok": [out, log, len(box[0]._exit_callbacks)]}


def misc_wraps_fn():
    pass


def misc_run_wraps(case):
    import functools
    log = []

    def mk(v):
        k = v[0]
        if k in ("s", "i"):
            return v[1]
        if k == "none":
            return None
        if k == "t":
            return tuple(range(v[1]))
        if k == "l":
            return [1]
        return misc_wraps_fn
    spec = {n: sp for n, sp in case["attrs"]}
    dspec = case["dict"]

    class G:
        def __call__(self):
            pass

        def __getattribute__(self, n):
            if n == "__dict__":
                log.append(n)
                k = dspec[0]
                if k == "attr":
                    raise AttributeError(n)
                if k == "raise":
                    raise ValueError(n)
                if k == "int":
                    return 5
                return {kk: mk(vv) for kk, vv in dspec[1]}
            if n in spec:
                log.append(n)
                sp = spec[n]
                if sp[0] == "attr":
                    raise AttributeError(n)
                if sp[0] == "raise":
                    raise ValueError(n)
                return mk(sp[1])
            return object.__getattribute__(self, n)
    obj = functools.Placeholder if case["ph"] else G()
    deco = misc_contextlib.asynccontextmanager if case["async"] else misc_contextlib.contextmanager

    def enc(v):
        if v is obj:
            return ["self"]
        if v is misc_wraps_fn:
            return ["fn"]
        if v is None:
            return ["none"]
        if isinstance(v, str):
            return ["s", v]
        if isinstance(v, int):
            return ["i", v]
        if isinstance(v, tuple):
            return ["t", len(v)]
        if isinstance(v, list):
            return ["l"]
        return ["?", repr(v)]

    def run():
        h = deco(obj)
        return [enc(h.__name__), enc(h.__qualname__), enc(h.__module__), enc(h.__doc__),
                enc(h.__annotate__), enc(h.__type_params__), [[k, enc(v)] for k, v in h.__dict__.items()]]
    labels = []
    if case["with"]:
        hexc = KeyError("handled")
        labels.append((hexc, "handled"))

        def run2():
            try:
                raise hexc
            except KeyError:
                return run()
        r = misc_cres(run2, labels)
    else:
        r = misc_cres(run, labels)
    return {"ok": [r, log]}


def misc_run_ctx(case):
    k = case["k"]
    if k == "cdeco":
        return misc_run_cdeco(case)
    if k == "wraps":
        return misc_run_wraps(case)
    if k == "gcm":
        a = case["async"]
        g = (misc_agen_of if a else misc_gen_of)(case["script"])
        cm = (misc_contextlib.asynccontextmanager if a else misc_contextlib.contextmanager)(g)()
        labels = []
        out = []
        for op in case["ops"]:
            n = op[0]
            if n == "enter":
                out.append(misc_cres((lambda: misc_run_co(cm.__aenter__())) if a else cm.__enter__, labels))
            elif n == "exit_none":
                def r():
                    v = misc_run_co(cm.__aexit__(None, None, None)) if a else cm.__exit__(None, None, None)
                    return v
                out.append(misc_cres(r, labels))
            elif n == "exit_inst":
                c = MISC_EXC[op[1]]
                v = c("body")
                labels.append((v, "value"))
                tb = misc_some_tb() if op[2] else None
                def r():
                    return misc_run_co(cm.__aexit__(c, v, tb)) if a else cm.__exit__(c, v, tb)
                out.append(misc_cres(r, labels))
                out.append(v.__traceback__ is tb)
            elif n == "recreate":
                out.append(misc_cres(lambda: (cm._recreate_cm(), "new")[1], labels))
            else:
                c = MISC_EXC[op[1]]
                def r():
                    return misc_run_co(cm.__aexit__(c, None, None)) if a else cm.__exit__(c, None, None)
                out.append(misc_cres(r, labels))
        frame = cm.gen.ag_frame if a else cm.gen.gi_frame
        finished = frame is None
        out.append(finished)
        return {"ok": out}
    if k == "with":
        a = case["async"]
        g = (misc_agen_of if a else misc_gen_of)(case["script"])
        cm = (misc_contextlib.asynccontextmanager if a else misc_contextlib.contextmanager)(g)()
        body = case["body"]
        def run():
            if a:
                async def co():
                    async with cm:
                        if body is None:
                            return 1
                        raise MISC_EXC[body]("body")
                return misc_run_co(co())
            with cm:
                if body is None:
                    return 1
                raise MISC_EXC[body]("body")
        r = misc_cres(run, [])
        frame = cm.gen.ag_frame if a else cm.gen.gi_frame
        return {"ok": [r, frame is None]}
    if k == "deco":
        a = case["async"]
        g = (misc_agen_of if a else misc_gen_of)(case["script"])
        cm = (misc_contextlib.asynccontextmanager if a else misc_contextlib.contextmanager)(g)()
        body = case["body"]
        if a:
            async def f():
                if body is None:
                    return 1
                raise MISC_EXC[body]("body")
            d = cm(f)
            return {"ok": [misc_cres(lambda: misc_run_co(d()), []), misc_cres(lambda: misc_run_co(d()), [])]}
        def f():
            if body is None:
                return 1
            raise MISC_EXC[body]("body")
        d = cm(f)
        return {"ok": [misc_cres(d, []), misc_cres(d, [])]}
    if k == "suppress":
        cs = {"ValueError": ValueError, "KeyError": KeyError, "RuntimeError": RuntimeError,
              "KeyboardInterrupt": KeyboardInterrupt, "LookupError": LookupError,
              "ExceptionGroup": ExceptionGroup, "BaseExceptionGroup": BaseExceptionGroup,
              "MiscAbc": MiscAbc, "MiscAbcExc": MiscAbcExc, "tuple": (ValueError, KeyError), "three": 3}
        s = misc_contextlib.suppress(*[cs[c] for c in case["classes"]])
        e = misc_build_tree(case["tree"])
        exctype = {"type": type(e), "none": None, "int": 3}[case["exctype"]]
        inst = None if case["noinst"] else e
        try:
            if case["with"]:
                try:
                    raise e
                except BaseException:
                    r = s.__exit__(exctype, inst, None)
            else:
                r = s.__exit__(exctype, inst, None)
            return {"ok": ["ok", r]}
        except BaseException as x:
            ctx = x.__context__
            return {"ok": ["exc", misc_tree_enc(x, e), None if ctx is None else misc_tree_enc(ctx, e), x is e]}
    if k == "stack":
        return misc_run_stack(case)
    if k == "redirect":
        objs = [object(), object(), object()]
        rs = [misc_contextlib.redirect_stdout(objs[1]), misc_contextlib.redirect_stdout(objs[2])]
        saved = sys.stdout
        sys.stdout = objs[0]
        out = []
        try:
            for op in case["ops"]:
                r = rs[op[1]]
                if op[0] == "enter":
                    try:
                        out.append(objs.index(r.__enter__()))
                    except AttributeError as e:
                        out.append(["exc", "AttributeError", str(e)])
                elif op[0] == "del":
                    if hasattr(sys, "stdout"):
                        del sys.stdout
                    out.append(None)
                else:
                    try:
                        r.__exit__(None, None, None)
                        out.append(objs.index(sys.stdout))
                    except IndexError as e:
                        out.append(["exc", "IndexError", str(e)])
                cur = objs.index(sys.stdout) if hasattr(sys, "stdout") else -1
                out.append([cur, [objs.index(o) for o in rs[0]._old_targets],
                            [objs.index(o) for o in rs[1]._old_targets]])
        finally:
            sys.stdout = saved
        return {"ok": out}
    if k == "chdir":
        saved = os.getcwd()
        os.chdir("/")
        cs = [misc_contextlib.chdir(p) for p in case["paths"]]
        out = []
        try:
            for op in case["ops"]:
                c = cs[op[1]]
                if op[0] == "enter":
                    out.append(misc_res(c.__enter__))
                elif op[0] == "gone":
                    d = misc_tempfile.mkdtemp()
                    os.chdir(d)
                    os.rmdir(d)
                    out.append(None)
                else:
                    out.append(misc_res(lambda: c.__exit__(None, None, None)))
                try:
                    out.append(os.getcwd())
                except FileNotFoundError:
                    out.append("<gone>")
        finally:
            os.chdir(saved)
        return {"ok": out}
    if k == "hook":
        bases = ()
        for d in reversed(case["mro"][:-1]):
            bases = (type("K", bases, {m: (None if isn else (lambda self: None)) for m, isn in d}),)
        cls = bases[0]
        base = misc_contextlib.AbstractAsyncContextManager if case["async"] else misc_contextlib.AbstractContextManager
        hook = base if case["exact"] else type("Sub", (base,), {"__exit__": None, "__aexit__": None})
        r = hook.__subclasshook__(cls)
        return {"ok": None if r is NotImplemented else r}
    if k == "init":
        cls = misc_contextlib._AsyncGeneratorContextManager if case["async"] else misc_contextlib._GeneratorContextManager
        f = misc_init_func(case["func"])
        return {"ok": misc_cres(lambda: cls(f, (), {}).__doc__, [])}
    if k == "agraw":
        steps = case["steps"]
        cm = misc_contextlib._AsyncGeneratorContextManager(lambda: MiscRawAgen(steps), (), {})
        labels = []
        out = []
        for op in case["ops"]:
            n = op[0]
            if n == "enter":
                out.append(misc_cres(lambda: misc_run_co(cm.__aenter__()), labels))
            elif n == "exit_none":
                out.append(misc_cres(lambda: misc_run_co(cm.__aexit__(None, None, None)), labels))
            elif n == "exit_inst":
                c = MISC_EXC[op[1]]
                v = c("body")
                labels.append((v, "value"))
                out.append(misc_cres(lambda: misc_run_co(cm.__aexit__(c, v, None)), labels))
            else:
                c = MISC_EXC[op[1]]
                out.append(misc_cres(lambda: misc_run_co(cm.__aexit__(c, None, None)), labels))
        return {"ok": out}
    if k == "aclosing":
        n = [0]
        kind = case["aclose"]
        class AT:
            def aclose(self):
                n[0] += 1
                if kind == "raise":
                    raise ValueError("close")
                if kind == "stop":
                    raise StopIteration

                async def ok():
                    return None
                return ok()
        body = case["body"]
        async def co():
            async with misc_contextlib.aclosing(AT()):
                if body is None:
                    return 1
                raise MISC_EXC[body]("body")
        r = misc_cres(lambda: misc_run_co(co()), [])
        return {"ok": [r, n[0]]}
    if k == "closing":
        n = [0]
        fail = case["fail"]
        class T:
            def close(self):
                n[0] += 1
                if fail:
                    raise ValueError("close")
        body = case["body"]
        def run():
            with misc_contextlib.closing(T()):
                if body is None:
                    return 1
                raise MISC_EXC[body]("body")
        r = misc_cres(run, [])
        return {"ok": [r, n[0]]}
    body = case["body"]
    def run():
        with misc_contextlib.nullcontext(case["v"]) as v:
            if body is None:
                return v
            raise MISC_EXC[body]("body")
    return {"ok": misc_cres(run, [])}


# --- weakref ---

import copy as misc_copy  # noqa: E402
import gc as misc_gc  # noqa: E402
import weakref as misc_weakref  # noqa: E402


class MiscW:
    def __init__(self, i, val):
        self.i, self.val = i, val

    def __eq__(self, other):
        return isinstance(other, MiscW) and self.val == other.val

    def __hash__(self):
        return hash(self.val)

    def __deepcopy__(self, memo):
        return self

    def m(self):
        pass


class MiscU:
    """Weakly referenceable, `__eq__` and no `__hash__`."""
    def __init__(self, i):
        self.i = i

    def __eq__(self, other):
        return self is other


for misc_c in ("MiscU",):
    globals()[misc_c].__module__ = "builtins"


class MiscHK:
    def __init__(self, i):
        self.i = i

    def __hash__(self):
        raise KeyError("h")


class MiscHV:
    def __init__(self, i):
        self.i = i

    def __hash__(self):
        raise ValueError("h")


class MiscEV:
    def __init__(self, i):
        self.i = i

    def __hash__(self):
        return 7

    def __eq__(self, other):
        raise ValueError("eqv")


class MiscN:
    def __init__(self, i):
        self.i = i

    def __hash__(self):
        return 7

    def __eq__(self, other):
        return False


def misc_wkd_objs(vals):
    objs = {i: MiscW(i, vals[i]) for i in range(4)}
    objs.update({4: MiscU(4), 5: MiscHK(5), 6: MiscHV(6), 7: MiscEV(7), 8: MiscEV(8), 9: MiscN(9)})
    return objs


class misc_KT:
    """A `WeakValueDictionary` key whose `__hash__` raises `TypeError`."""
    name = "T"

    def __hash__(self):
        raise TypeError("custom")

    def __repr__(self):
        return self.name


misc_KT.__name__ = misc_KT.__qualname__ = "HashTE"
misc_KT.__module__ = "builtins"


class misc_KH:
    def __init__(self, name, exc):
        self.name, self.exc = name, exc

    def __hash__(self):
        raise self.exc("h")

    def __repr__(self):
        return self.name


class misc_KE:
    def __init__(self, name):
        self.name = name

    def __hash__(self):
        return 7

    def __eq__(self, other):
        if self.name.startswith("EK"):
            raise KeyError("eq")
        if self.name.startswith("EV"):
            raise ValueError("eqv")
        return False

    def __repr__(self):
        return self.name

    def __deepcopy__(self, memo):
        return self


def misc_wvd_keys():
    keys = {"U": [1], "T": misc_KT(), "HK": misc_KH("HK", KeyError), "HV": misc_KH("HV", ValueError)}
    keys.update({n: misc_KE(n) for n in ["EK1", "EK2", "EV1", "EV2", "N1", "N2"]})
    return keys


MISC_WSPECIAL = ["U", "T", "HK", "HV", "EK1", "EK2", "EV1", "EV2", "N1", "N2"]


def misc_pv(o):
    return ["o", o.i] if hasattr(o, "i") else ["i", o]


def misc_gen_weakref(rng):
    kind = rng.choice(["wvd", "wvd", "wvd", "wkd", "wkd", "wkd", "wm", "keyed", "fin", "fin"])
    case = {"fn": "misc.weakref", "k": kind}
    n = 4
    case["vals"] = [rng.randint(0, 3) for _ in range(n + 16)]

    def pv():
        return ["o", rng.randrange(n)] if rng.random() < 0.9 else ["i", rng.randint(0, 3)]

    def key():
        return rng.choice(MISC_WSPECIAL) if rng.random() < 0.25 else rng.choice("abc")

    def kpv():
        return ["o", rng.randrange(10)] if rng.random() < 0.9 else ["i", 1]

    def other(items):
        r = rng.random()
        if r < 0.1:
            return None
        if r < 0.45:
            return ["map", items()]
        if r < 0.7:
            return ["seq", items()]
        return rng.choice([["hasattr"], ["itemsraise"], ["itemsmid", items()], ["notiter"],
                           ["badlen", items(), rng.randint(0, 3)], ["notseq", items(), rng.randint(0, 3)]])

    def gens(ops, kinds, nops):
        for _ in range(rng.randint(0, 3)):
            pos = rng.randint(0, len(ops))
            ops.insert(pos, ["gen", rng.choice(kinds)])
        ng = sum(1 for o in ops if o[0] == "gen")
        if ng:
            for _ in range(rng.randint(0, nops)):
                ops.insert(rng.randint(0, len(ops)), ["next", rng.randrange(ng)])
        # number the generators in creation order
        g = 0
        for o in ops:
            if o[0] == "gen":
                o.append(g)
                g += 1
        return ops

    if kind == "wvd":
        def items():
            return [[key(), pv()] for _ in range(rng.randint(0, 3))]
        case["eager"] = rng.random() < 0.6
        case["init"] = [[rng.choice("abc"), ["o", rng.randrange(n)]] for _ in range(rng.randint(0, 3))]
        ops = []
        for _ in range(rng.randint(1, 12)):
            kw = [[k, ["o", rng.randrange(n)]] for k in rng.sample("abc", rng.randint(0, 2))]
            ops.append(rng.choice([
                ["set", key(), pv()], ["set", key(), pv()], ["get_", key()], ["del", key()], ["len"],
                ["in", key()], ["copy"], ["deepcopy"], ["get", key(), pv()], ["vrefs"], ["popitem"],
                ["pop", key(), [pv() for _ in range(rng.randint(0, 3))]], ["setdefault", key(), pv()],
                ["update", other(items), kw], ["ior", other(items)],
                ["or", rng.choice([None, items()])], ["ror", rng.choice([None, items()])],
                ["kill", rng.randrange(n)], ["kill", rng.randrange(n)]]))
        case["ops"] = gens(ops, ["items", "keys", "values", "irefs"], 6)
    elif kind == "wkd":
        def items():
            return [[kpv(), rng.randint(0, 3)] for _ in range(rng.randint(0, 3))]
        case["eager"] = rng.random() < 0.6
        case["init"] = [[["o", rng.randrange(n)], rng.randint(0, 3)] for _ in range(rng.randint(0, 3))]
        ops = []
        for _ in range(rng.randint(1, 12)):
            ops.append(rng.choice([
                ["set", kpv(), rng.randint(0, 3)], ["set", kpv(), 1], ["get_", kpv()], ["del", kpv()],
                ["len"], ["copy"], ["deepcopy"], ["get", kpv(), 9], ["in", kpv()],
                ["krefs"], ["popitem"],
                ["pop", kpv(), [9, 8, 7][:rng.randint(0, 3)]], ["setdefault", kpv(), 7],
                ["update", other(items), rng.random() < 0.2], ["ior", other(items)],
                ["or", rng.choice([None, items()])], ["ror", rng.choice([None, items()])],
                ["kill", rng.randrange(10)], ["kill", rng.randrange(10)]]))
        case["ops"] = gens(ops, ["items", "keys", "values"], 6)
    elif kind == "wm":
        case["eqm"] = [rng.choice([0, 0, 1, 2, 3, 4]) for _ in range(n)]
        case["nem"] = [rng.choice([0, 0, 1, 2]) for _ in range(n)]
        ops = []
        for _ in range(rng.randint(1, 10)):
            i, j = rng.randrange(3), rng.randrange(3)
            ops.append(rng.choice([
                ["new", rng.randrange(n), 10 + rng.randrange(2), rng.random() < 0.5],
                ["new", rng.randrange(n), 10 + rng.randrange(2), rng.random() < 0.5],
                ["bad", rng.choice(["int", "onlyself", "raiseself", "funcint", "plain"])],
                ["call", i], ["eq", i, j], ["ne", i, j], ["eqo", i], ["alive", i],
                ["kill", rng.choice([rng.randrange(n), 10 + rng.randrange(2)])]]))
        case["ops"] = ops
    elif kind == "keyed":
        case["v"] = pv()
    else:
        spawned = [99]  # a finalizer is an object: each spawn gets an id of its own

        def fs(d=0):
            k = rng.random()
            if k < 0.45 or d > 1:
                return ["ret", rng.randint(0, 9)]
            if k < 0.6:
                return ["boom"]
            if k < 0.68:
                return ["boom2"]
            if k < 0.78:
                return ["base"]
            spawned[0] += 1
            return ["spawn", spawned[0], rng.randrange(n), fs(d + 1)]
        ops = []
        fid = 0
        for _ in range(rng.randint(1, 12)):
            k = rng.random()
            if k < 0.35:
                ops.append([rng.choice(["new", "new", "newsub"]), fid, pv(), fs()])
                fid += 1
            else:
                f = rng.randrange(fid + 1)
                ops.append(rng.choice([["call", f], ["detach", f], ["peek", f], ["alive", f],
                                       ["atexit", f],
                                       ["set_atexit", f, rng.choice([True, False, "bad", "s"])],
                                       ["repr", f], ["kill", rng.randrange(n)],
                                       ["kill", rng.randrange(n)], ["exit"]]))
        if rng.random() < 0.5:
            ops.append(["exit"])
        case["ops"] = ops
    return case


def misc_eres(thunk):
    try:
        return ["ok", thunk()]
    except Exception as e:
        return ["exc", type(e).__name__, str(e)]


class misc_BadHas:
    def __getattr__(self, name):
        raise ValueError("ga")


class misc_ItemsRaise:
    def items(self):
        raise ValueError("items")


class misc_ItemsMid:
    def __init__(self, items):
        self._items = items

    def items(self):
        yield from self._items
        raise ValueError("mid")


def misc_other(spec, conv):
    """The `other` of an update: `conv` turns a JSON item into a Python pair."""
    if spec is None:
        return None
    t = spec[0]
    if t == "map":
        return misc_MappingItems([conv(x) for x in spec[1]])
    if t == "seq":
        return [conv(x) for x in spec[1]]
    if t == "hasattr":
        return misc_BadHas()
    if t == "itemsraise":
        return misc_ItemsRaise()
    if t == "itemsmid":
        return misc_ItemsMid([conv(x) for x in spec[1]])
    if t == "notiter":
        return 5
    l = [conv(x) for x in spec[1]]
    pos = min(spec[2], len(l))
    l.insert(pos, (1, 2, 3) if t == "badlen" else 5)
    return l


def misc_other_items(spec):
    if spec is None or spec[0] in ("hasattr", "itemsraise", "notiter"):
        return []
    return spec[1]


def misc_wvd_kname(k):
    return k if isinstance(k, str) else ("U" if isinstance(k, list) else k.name)


class misc_Gens:
    """Generators of a script, with the object each one's frame holds."""
    def __init__(self):
        self.gens = []

    def held(self, i):
        return any(h == i for _, _, h in self.gens)

    def next(self, idx, enc):
        if idx >= len(self.gens):
            return "skip"
        g, kind, _ = self.gens[idx]
        try:
            y = next(g)
        except StopIteration:
            self.gens[idx][2] = None
            return "stop"
        j, h = enc(kind, y)
        self.gens[idx][2] = h
        return j


def misc_run_wvd(case, objs):
    dead = set()
    keys = misc_wvd_keys()
    gens = misc_Gens()

    def k_(name):
        return keys.get(name, name)

    def val(p):
        return objs[p[1]] if p[0] == "o" else p[1]

    def isdead(p):
        return p[0] == "o" and p[1] in dead

    def anydead(l):
        return any(isdead(v) for _, v in (l or []))

    def conv(x):
        return (k_(x[0]), val(x[1]))

    def dump(x):
        return [[misc_wvd_kname(k), misc_pv(v)] for k, v in x.items()]

    def enc(kind, y):
        if kind == "items":
            return [misc_wvd_kname(y[0]), misc_pv(y[1])], y[1].i
        if kind == "keys":
            return misc_wvd_kname(y), None
        if kind == "values":
            return misc_pv(y), y.i
        o = y()
        return [None if o is None else misc_pv(o)], None
    WVD = misc_weakref.WeakValueDictionary
    try:
        init = [(k, val(v)) for k, v in case["init"]]
        if case["eager"]:
            d = WVD(init)
        else:
            d = WVD()
            d._remove = lambda wr: None
            d.update(init)
        del init
    except TypeError as e:
        return {"ok": [["exc", "TypeError", str(e)]]}
    out = []
    for op in case["ops"]:
        n = op[0]
        if n == "set":
            r = "skip" if isdead(op[2]) else misc_eres(lambda: d.__setitem__(k_(op[1]), val(op[2])))
        elif n == "get_":
            r = misc_eres(lambda: misc_pv(d[k_(op[1])]))
        elif n == "del":
            r = misc_eres(lambda: d.__delitem__(k_(op[1])))
        elif n == "len":
            r = len(d)
        elif n == "in":
            r = misc_eres(lambda: k_(op[1]) in d)
        elif n == "copy":
            r = misc_eres(lambda: dump(d.copy()))
        elif n == "deepcopy":
            r = misc_eres(lambda: dump(misc_copy.deepcopy(d)))
        elif n == "get":
            r = "skip" if isdead(op[2]) else misc_eres(lambda: misc_pv(d.get(k_(op[1]), val(op[2]))))
        elif n == "vrefs":
            r = [None if x() is None else misc_pv(x()) for x in d.valuerefs()]
        elif n == "popitem":
            def f():
                k, v = d.popitem()
                return [misc_wvd_kname(k), misc_pv(v)]
            r = misc_eres(f)
        elif n == "pop":
            r = "skip" if any(isdead(a) for a in op[2]) else \
                misc_eres(lambda: misc_pv(d.pop(k_(op[1]), *[val(a) for a in op[2]])))
        elif n == "setdefault":
            r = "skip" if isdead(op[2]) else misc_eres(lambda: misc_pv(d.setdefault(k_(op[1]), val(op[2]))))
        elif n == "update":
            if anydead(misc_other_items(op[1]) + op[2]):
                r = "skip"
            else:
                kw = {k: val(v) for k, v in op[2]}
                r = misc_eres(lambda: d.update(misc_other(op[1], conv), **kw))
                del kw
        elif n == "ior":
            r = "skip" if anydead(misc_other_items(op[1])) else \
                misc_eres(lambda: (d.__ior__(misc_other(op[1], conv)), None)[1])
        elif n in ("or", "ror"):
            if anydead(op[1]):
                r = "skip"
            else:
                def f():
                    o = 5 if op[1] is None else misc_MappingItems([conv(x) for x in op[1]])
                    v = getattr(d, "__" + n + "__")(o)
                    return "NotImplemented" if v is NotImplemented else dump(v)
                r = misc_eres(f)
                if r == ["ok", "NotImplemented"]:
                    r = "NotImplemented"
        elif n == "gen":
            m = {"items": d.items, "keys": d.keys, "values": d.values, "irefs": d.itervaluerefs}
            gens.gens.append([m[op[1]](), op[1], None])
            r = None
        elif n == "next":
            r = gens.next(op[1], enc)
        else:
            if gens.held(op[1]):
                r = "held"
            else:
                dead.add(op[1])
                objs.pop(op[1], None)
                r = None
        out.append(r)
    out.append([[misc_wvd_kname(k), None if wr() is None else misc_pv(wr())] for k, wr in d.data.items()])
    return {"ok": out}


class misc_MappingItems(misc_cabc.Mapping):
    """A Mapping that keeps a list of items, repeated keys included, like the model's `other`."""

    def __init__(self, items):
        self._items = list(items)

    def __getitem__(self, k):
        for a, b in self._items:
            if a == k:
                return b
        raise KeyError(k)

    def __iter__(self):
        seen = []
        for a, _ in self._items:
            if a not in seen:
                seen.append(a)
        return iter(seen)

    def __len__(self):
        return len(list(iter(self)))

    def items(self):
        return list(self._items)


def misc_run_wkd(case, objs):
    dead = set()
    gens = misc_Gens()

    def key(p):
        return objs[p[1]] if p[0] == "o" else p[1]

    def isdead(p):
        return p[0] == "o" and p[1] in dead

    def conv(x):
        return (key(x[0]), x[1])

    def anydead(l):
        return any(isdead(k) for k, _ in (l or []))

    def dump(x):
        return [[misc_pv(k), v] for k, v in x.items()]

    def res(thunk):
        r = misc_eres(thunk)
        if r[0] == "exc" and r[1] == "KeyError" and "weakref" in r[2]:
            r[2] = "~"
        return r

    def enc(kind, y):
        if kind == "items":
            return [misc_pv(y[0]), y[1]], y[0].i
        if kind == "keys":
            return misc_pv(y), y.i
        return y, None
    WKD = misc_weakref.WeakKeyDictionary
    init = misc_MappingItems([(key(k), v) for k, v in case["init"]])
    if case["eager"]:
        d = WKD(init)
    else:
        d = WKD()
        d._remove = lambda wr: None
        d.update(init)
    del init
    out = []
    for op in case["ops"]:
        n = op[0]
        if n in ("set", "get_", "del", "get", "in", "pop", "setdefault") and isdead(op[1]):
            r = "skip"
        elif n == "set":
            r = res(lambda: d.__setitem__(key(op[1]), op[2]))
        elif n == "get_":
            r = res(lambda: d[key(op[1])])
        elif n == "del":
            r = res(lambda: d.__delitem__(key(op[1])))
        elif n == "len":
            r = len(d)
        elif n == "copy":
            r = res(lambda: dump(d.copy()))
        elif n == "deepcopy":
            r = res(lambda: dump(misc_copy.deepcopy(d)))
        elif n == "get":
            r = res(lambda: d.get(key(op[1]), op[2]))
        elif n == "in":
            r = res(lambda: key(op[1]) in d)
        elif n == "krefs":
            r = [None if x() is None else misc_pv(x()) for x in d.keyrefs()]
        elif n == "popitem":
            def f():
                k, v = d.popitem()
                return [misc_pv(k), v]
            r = res(f)
        elif n == "pop":
            r = res(lambda: d.pop(key(op[1]), *op[2]))
        elif n == "setdefault":
            r = res(lambda: d.setdefault(key(op[1]), op[2]))
        elif n == "update":
            if anydead(misc_other_items(op[1])):
                r = "skip"
            elif op[2]:
                r = res(lambda: d.update(misc_other(op[1], conv), a=1))
            else:
                r = res(lambda: d.update(misc_other(op[1], conv)))
        elif n == "ior":
            r = "skip" if anydead(misc_other_items(op[1])) else \
                res(lambda: (d.__ior__(misc_other(op[1], conv)), None)[1])
        elif n in ("or", "ror"):
            if anydead(op[1]):
                r = "skip"
            else:
                def f():
                    o = 5 if op[1] is None else misc_MappingItems([conv(x) for x in op[1]])
                    v = getattr(d, "__" + n + "__")(o)
                    return "NotImplemented" if v is NotImplemented else dump(v)
                r = res(f)
                if r == ["ok", "NotImplemented"]:
                    r = "NotImplemented"
        elif n == "gen":
            m = {"items": d.items, "keys": d.keys, "values": d.values}
            gens.gens.append([m[op[1]](), op[1], None])
            r = None
        elif n == "next":
            r = gens.next(op[1], enc)
        else:
            if gens.held(op[1]):
                r = "held"
            else:
                dead.add(op[1])
                objs.pop(op[1], None)
                r = None
        out.append(r)
    out.append([[None if k() is None else misc_pv(k()), v] for k, v in d.data.items()])
    return {"ok": out}


class misc_BadTruth:
    def __bool__(self):
        raise ValueError("truth")


class MiscWME:
    def __init__(self, i, val, eqm, nem):
        self.i, self.val, self.eqm, self.nem = i, val, eqm, nem

    def __eq__(self, other):
        if self.eqm == 1:
            raise ValueError("eq")
        if self.eqm == 2:
            return 0
        if self.eqm == 3:
            return "yes"
        if self.eqm == 4:
            return misc_BadTruth()
        return isinstance(other, MiscWME) and self.val == other.val

    def __ne__(self, other):
        if self.nem == 1:
            return "ne"
        if self.nem == 2:
            return 0
        r = self.__eq__(other)
        return r if r is NotImplemented else not r

    __hash__ = object.__hash__

    def m(self):
        pass


def misc_enc_rv(v):
    if isinstance(v, misc_BadTruth):
        return "BAD"
    return v


def misc_run_wm(case):
    vals = case["vals"]
    objs = {i: MiscWME(i, vals[i], case["eqm"][i], case["nem"][i]) for i in range(4)}
    funcs = {10: (lambda self: None), 11: (lambda self: None)}
    ids = {id(f): i for i, f in funcs.items()}
    ms = []
    fired = []
    out = []

    class OnlySelf:
        pass

    class RaiseSelf:
        @property
        def __self__(self):
            raise ValueError("selfattr")

    class FakeMeth:
        def __init__(self, a, b):
            self.__self__, self.__func__ = a, b

    def bad(kind):
        if kind == "int":
            return misc_types.MethodType(funcs.get(10, lambda s: None), 5)
        if kind == "onlyself":
            m = OnlySelf()
            m.__self__ = objs[0]
            return m
        if kind == "raiseself":
            return RaiseSelf()
        if kind == "funcint":
            return FakeMeth(objs[0], 3)
        return 5
    for op in case["ops"]:
        n = op[0]
        if n == "new":
            o, f = op[1], op[2]
            if o not in objs or f not in funcs:
                out.append("skip")
                continue
            idx = len(ms)

            def cb(wr, idx=idx):
                fired.append(idx)
            ms.append(misc_weakref.WeakMethod(misc_types.MethodType(funcs[f], objs[o]),
                                              cb if op[3] else None))
            out.append(idx)
        elif n == "bad":
            if op[1] in ("onlyself", "funcint") and 0 not in objs:
                out.append("skip")
                continue
            meth = bad(op[1])
            r = misc_eres(lambda: (misc_weakref.WeakMethod(meth), None)[1])
            if r[0] == "exc":
                r[2] = r[2].replace(str(type(meth)), "TP")
            del meth
            out.append(r)
        elif n == "call":
            if op[1] >= len(ms):
                out.append("skip")
            else:
                r = ms[op[1]]()
                out.append(None if r is None else [r.__self__.i, ids[id(r.__func__)]])
                del r
        elif n in ("eq", "ne"):
            if op[1] >= len(ms) or op[2] >= len(ms):
                out.append("skip")
            else:
                def f():
                    return getattr(ms[op[1]], "__" + n + "__")(ms[op[2]])
                r = misc_eres(f)
                if r == ["ok", NotImplemented]:
                    r = None
                elif r[0] == "ok":
                    r = ["ok", misc_enc_rv(r[1])]
                out.append(r)
        elif n == "eqo":
            if op[1] >= len(ms):
                out.append("skip")
            else:
                v = ms[op[1]].__eq__(5)
                out.append(None if v is NotImplemented else ["ok", v])
        elif n == "alive":
            out.append("skip" if op[1] >= len(ms) else ms[op[1]]._alive)
        else:
            fired.clear()
            objs.pop(op[1], None)
            funcs.pop(op[1], None)
            out.append(sorted(fired, reverse=True))
    return {"ok": out}


def misc_run_keyed(case):
    p = case["v"]
    log = []
    if p[0] == "i":
        return {"ok": misc_res(lambda: misc_weakref.KeyedRef(p[1], None, "k"))}
    o = MiscW(p[1], 0)
    r = misc_weakref.KeyedRef(o, log.append, "k")
    first = misc_pv(r())
    has_cb = r.__callback__ is not None
    del o
    assert log == [r]
    return {"ok": [r.key, first, None if r() is None else misc_pv(r()), has_cb]}


class misc_BadBool:
    def __bool__(self):
        raise ValueError("bool")


class MyFin(misc_weakref.finalize):
    __slots__ = ()


def misc_run_fin(case):
    fin = misc_weakref.finalize
    saved = dict(fin._registry), fin._shutdown, fin._dirty
    fin._registry.clear()
    fin._shutdown = False
    fin._dirty = False
    misc_gc.enable()
    vals = case["vals"]
    objs = {i: MiscW(i, vals[i]) for i in range(4)}
    fs = {}
    log = []
    hook_saved = sys.excepthook

    def hook(t, v, tb):
        log.append(["hook", t.__name__, str(v)])
        if str(v) == "boom2":
            raise RuntimeError("hook")
    sys.excepthook = hook
    spec = {}

    def mk(s):
        def f():
            log.append(["run", s, misc_gc.isenabled()])
            if s[0] == "ret":
                return s[1]
            if s[0] == "boom":
                raise ValueError("boom")
            if s[0] == "boom2":
                raise ValueError("boom2")
            if s[0] == "base":
                raise KeyboardInterrupt("base")
            if s[2] in objs:
                fs[s[1]] = fin(objs[s[2]], mk(s[3]))
        spec[f] = s
        return f

    def peek(r):
        return None if r is None else [misc_pv(r[0]), spec[r[1]]]

    def base_res(thunk):
        try:
            return ["ok", thunk()]
        except BaseException as e:
            return ["exc", type(e).__name__, str(e)]

    out = []
    try:
        for op in case["ops"]:
            n = op[0]
            f = fs.get(op[1]) if n in ("call", "detach", "peek", "alive", "atexit", "set_atexit", "repr") else None
            if n in ("new", "newsub"):
                p = op[2]
                if p[0] == "o" and p[1] not in objs:
                    out.append("skip")
                    continue
                o = objs[p[1]] if p[0] == "o" else p[1]
                cls = MyFin if n == "newsub" else fin

                def build():
                    fs[op[1]] = cls(o, mk(op[3]))
                out.append(misc_res(build))
                del o
            elif n == "kill":
                objs.pop(op[1], None)
                out.append(None)
            elif n == "exit":
                r = base_res(fin._exitfunc)
                out.append(r)
            elif f is None:
                # a finalizer that was never created: every query sees a dead one
                out.append({"call": ["ok", None], "detach": None, "peek": None, "alive": False,
                            "atexit": False, "set_atexit": ["ok", None],
                            "repr": "<finalize object at ADDR; dead>"}[n])
            elif n == "call":
                out.append(base_res(f))
            elif n == "detach":
                out.append(peek(f.detach()))
            elif n == "peek":
                out.append(peek(f.peek()))
            elif n == "alive":
                out.append(f.alive)
            elif n == "atexit":
                out.append(f.atexit)
            elif n == "set_atexit":
                v = {"bad": misc_BadBool(), "s": "s"}.get(op[2], op[2]) if isinstance(op[2], str) else op[2]
                out.append(misc_eres(lambda: setattr(f, "atexit", v)))
            else:
                t = f.peek()
                r = repr(f).replace(hex(id(f)), "ADDR")
                if t is not None:
                    r = r.replace(hex(id(t[0])), "OBJ")
                del t
                out.append(r)
        reg = [next(k for k, v in fs.items() if v is f2) for f2 in fin._registry]
        r = [out, log, reg, fin._shutdown, fin._dirty, misc_gc.isenabled()]
    finally:
        fin._registry.clear()
        fin._registry.update(saved[0])
        fin._shutdown, fin._dirty = saved[1], saved[2]
        sys.excepthook = hook_saved
        misc_gc.enable()
    return {"ok": r}


def misc_run_weakref(case):
    k = case["k"]
    hook_saved = sys.unraisablehook
    sys.unraisablehook = lambda u: None
    try:
        if k == "wvd":
            return misc_run_wvd(case, {i: MiscW(i, case["vals"][i]) for i in range(4)})
        if k == "wkd":
            return misc_run_wkd(case, misc_wkd_objs(case["vals"]))
        if k == "wm":
            return misc_run_wm(case)
        if k == "keyed":
            return misc_run_keyed(case)
        return misc_run_fin(case)
    finally:
        sys.unraisablehook = hook_saved


import inspect as misc_inspect  # noqa: E402


# ---- ContextDecorator.__call__ / AsyncContextDecorator.__call__ (Lib/contextlib.py:87-118, :129-164). The decorated
# object is a plain function, a scripted generator, a function marked as a coroutine function that returns an
# awaitable over a scripted generator, a scripted async generator, function-like objects whose __code__ flags say
# generator (returning a list), async generator and coroutine at once, or coroutine and generator at once, one whose
# __code__ raises, and a non-callable whose __name__ raises. The context manager logs _recreate_cm, enter and exit,
# and may raise in each or return a true value or one whose __bool__ raises. The wrapper is then driven by a list of
# requests: send, throw, close (asend, athrow, aclose for an async generator). ----
def misc_cd_gen_of(script, log, subs, is_async):
    if is_async:
        async def agen():
            log.append("start")
            subs.append(sys._getframe().f_generator)
            thrown = None
            for step in script:
                k = step[0]
                if k == "y":
                    try:
                        yield step[1]
                        thrown = None
                    except BaseException as e:
                        thrown = e
                elif k == "ret":
                    return
                elif k == "raise":
                    raise MISC_EXC[step[1]]("gen")
                else:
                    if thrown is not None:
                        raise thrown
                    raise RuntimeError("nothing")
        return agen

    def gen():
        log.append("start")
        subs.append(sys._getframe().f_generator)
        thrown = None
        for step in script:
            k = step[0]
            if k == "y":
                try:
                    yield step[1]
                    thrown = None
                except BaseException as e:
                    thrown = e
            elif k == "ret":
                return
            elif k == "raise":
                raise MISC_EXC[step[1]]("gen")
            else:
                if thrown is not None:
                    raise thrown
                raise RuntimeError("nothing")
    return gen


class MiscCdAw:
    def __init__(self, script, log, subs):
        self.it = misc_cd_gen_of(script, log, subs, False)

    def __await__(self):
        return self.it()


class MiscCdBool:
    def __bool__(self):
        raise ValueError("bool")


def misc_cd_exit_result(spec, log, t):
    log.append("exit:" + (t.__name__ if t is not None else "None"))
    x = spec["exit"]
    if x.startswith("raise:"):
        raise MISC_EXC[x[6:]]("exit")
    return {"false": False, "true": True, "boolraise": MiscCdBool()}[x]


class MiscCdCM(misc_contextlib.ContextDecorator):
    def __init__(self, spec, log):
        self.spec, self.log = spec, log

    def _recreate_cm(self):
        self.log.append("rec")
        if self.spec["rec"] == "raise":
            raise ValueError("rec")
        return self

    def __enter__(self):
        self.log.append("enter")
        if self.spec["enter"]:
            raise MISC_EXC[self.spec["enter"]]("enter")
        return 5

    def __exit__(self, t, v, tb):
        return misc_cd_exit_result(self.spec, self.log, t)


class MiscCdACM(misc_contextlib.AsyncContextDecorator):
    def __init__(self, spec, log):
        self.spec, self.log = spec, log

    def _recreate_cm(self):
        self.log.append("rec")
        if self.spec["rec"] == "raise":
            raise ValueError("rec")
        return self

    async def __aenter__(self):
        self.log.append("enter")
        if self.spec["enter"]:
            raise MISC_EXC[self.spec["enter"]]("enter")
        return 5

    async def __aexit__(self, t, v, tb):
        return misc_cd_exit_result(self.spec, self.log, t)


def misc_cd_func(f, log, subs):
    k = f["k"]
    if k == "plain":
        def plain():
            if f["body"] is None:
                return 1
            raise MISC_EXC[f["body"]]("body")
        return plain
    if k == "gen":
        return misc_cd_gen_of(f["script"], log, subs, False)
    if k == "agen":
        return misc_cd_gen_of(f["script"], log, subs, True)
    if k == "coro":
        def co():
            if f["callraise"]:
                raise ValueError("call")
            return MiscCdAw(f["script"], log, subs)
        return misc_inspect.markcoroutinefunction(co)
    if k == "nameerr":
        class NameErr:
            @property
            def __name__(self):
                raise ValueError("name")
        return NameErr()
    if k == "codeerr":
        class CodeErr:
            __name__ = "ce"

            @property
            def __code__(self):
                raise ValueError("code")

            def __call__(self):
                return 1
        return CodeErr()

    def g():
        yield
    async def ag():
        yield
    flags = {"genlist": g.__code__.co_flags,
             "both": ag.__code__.co_flags | misc_inspect.CO_COROUTINE,
             "cogen": misc_inspect.CO_COROUTINE | misc_inspect.CO_GENERATOR}[k]

    class FnLike:
        __name__ = "fl"
        __code__ = g.__code__.replace(co_flags=flags)
        __defaults__ = None
        __kwdefaults__ = None

        def __call__(self):
            if k == "genlist":
                return [1, 2]
            if k == "both":
                return misc_cd_gen_of(f["script"], log, subs, True)()
            if f["callraise"]:
                raise ValueError("call")
            return MiscCdAw(f["script"], log, subs)
    return FnLike()


def misc_cd_outer(cls, fk):
    if fk in ("agen", "both"):
        return "agen"
    if fk in ("coro", "cogen"):
        return "coro"
    if fk in ("gen", "genlist"):
        return "agen" if cls == "async" else "gen"
    return "coro" if cls == "async" else "plain"


def misc_gen_cdeco(rng):
    excs = ["ValueError", "KeyError", "RuntimeError", "StopIteration", "StopAsyncIteration", "GeneratorExit",
            "KeyboardInterrupt"]

    def script():
        def step():
            k = rng.random()
            if k < 0.5:
                return ["y", rng.randint(1, 9)]
            if k < 0.62:
                return ["ret"]
            if k < 0.82:
                return ["reraise"]
            return ["raise", rng.choice(excs)]
        s = [["y", 1]] if rng.random() < 0.8 else []
        return s + [step() for _ in range(rng.randint(0, 4))]
    cls = rng.choice(["sync", "async"])
    fk = rng.choice(["plain", "plain", "gen", "gen", "gen", "coro", "coro", "agen", "agen", "agen", "genlist",
                     "both", "cogen", "codeerr", "nameerr"])
    f = {"k": fk}
    if fk == "plain":
        f["body"] = None if rng.random() < 0.5 else rng.choice(excs)
    if fk in ("gen", "coro", "agen", "both", "cogen"):
        f["script"] = script()
    if fk in ("coro", "cogen"):
        f["callraise"] = rng.random() < 0.15
    ex = rng.random()
    cm = {"rec": "raise" if rng.random() < 0.08 else "ok",
          "enter": rng.choice(excs) if rng.random() < 0.12 else None,
          "exit": "false" if ex < 0.4 else "true" if ex < 0.65 else "boolraise" if ex < 0.75
          else "raise:" + rng.choice(excs)}
    outer = misc_cd_outer(cls, fk)
    thr = [e for e in excs if outer != "agen" or e != "GeneratorExit"]
    reqs = []
    k = rng.random()
    if outer in ("gen", "coro") and k < 0.07:
        reqs.append(["throw", rng.choice([e for e in thr if e != "StopIteration"])])
    elif k < 0.13:
        reqs.append(["close"])
    else:
        reqs.append(["send", None])
    for _ in range(rng.randint(0, 5)):
        k = rng.random()
        if k < 0.45:
            reqs.append(["send", None])
        elif k < 0.6:
            reqs.append(["send", rng.randint(1, 9)])
        elif k < 0.85:
            reqs.append(["throw", rng.choice(thr)])
        else:
            reqs.append(["close"])
    return {"fn": "misc.ctx", "k": "cdeco", "cls": cls, "func": f, "cm": cm, "reqs": reqs}


def misc_cd_drive(outer, obj, reqs, labels):
    out = []
    for i, r in enumerate(reqs):
        ex = None
        if r[0] == "throw":
            ex = MISC_EXC[r[1]]("thrown")
            labels.append((ex, "t%d" % i))
        try:
            if outer == "agen":
                aw = obj.asend(r[1]) if r[0] == "send" else obj.athrow(ex) if r[0] == "throw" else obj.aclose()
                try:
                    aw.send(None)
                    res = ["susp"]
                except StopIteration as e:
                    res = ["ok", None] if r[0] == "close" else ["y", e.value]
                except StopAsyncIteration:
                    res = ["stop", None]
            elif r[0] == "close":
                res = ["ok", obj.close()]
            else:
                try:
                    res = ["y", obj.send(r[1]) if r[0] == "send" else obj.throw(ex)]
                except StopIteration as e:
                    res = ["stop", e.value]
        except BaseException as e:
            res = ["exc", misc_desc(e, labels)]
        out.append(res)
        frame = obj.ag_frame if outer == "agen" else obj.cr_frame if outer == "coro" else obj.gi_frame
        # after aclose() an async generator is marked closed whatever its frame did: stop there
        if frame is None or outer == "agen" and r[0] == "close":
            break
    return out


def misc_run_cdeco(case):
    log, subs = [], []
    f = misc_cd_func(case["func"], log, subs)
    cm = (MiscCdACM if case["cls"] == "async" else MiscCdCM)(case["cm"], log)
    try:
        d = cm(f)
    except BaseException as e:
        return {"ok": ["decorate", misc_desc(e, []), list(log)]}
    name = d.__code__.co_name
    if name == "inner" and case["cls"] == "sync":
        res = misc_cres(d, [])
        return {"ok": [name, res, list(log), []]}
    outer = {"asyncgen_inner": "agen", "async_inner": "coro", "gen_inner": "agen" if case["cls"] == "async" else "gen",
             "inner": "coro"}[name]
    obj = d()
    res = misc_cd_drive(outer, obj, case["reqs"], [])
    fins = [(g.ag_frame if hasattr(g, "ag_frame") else g.gi_frame) is None for g in subs]
    # copy the log now: finalizing an unfinished wrapper later runs __exit__ again
    out = {"ok": [name, res, list(log), fins]}
    del obj
    return out


MISC_GENS = [misc_gen_graphlib, misc_gen_sched, misc_gen_queue, misc_gen_numbers,
             misc_gen_keyword, misc_gen_types, misc_gen_ctx, misc_gen_weakref, misc_gen_cdeco]
MISC_RUNS = {"misc.graphlib": misc_run_graphlib, "misc.sched": misc_run_sched,
             "misc.queue": misc_run_queue, "misc.numbers": misc_run_numbers,
             "misc.keyword": misc_run_keyword, "misc.types": misc_run_types,
             "misc.ctx": misc_run_ctx, "misc.weakref": misc_run_weakref}


MISC_ONLY = os.environ.get("MISC_ONLY")


def misc_gen(rng):
    gens = [g for g in MISC_GENS if not MISC_ONLY or MISC_ONLY in g.__name__]
    return rng.choice(gens)(rng)


def misc_run(case):
    return MISC_RUNS[case["fn"]](case)
# ====== END AREA misc ======

# ====== BEGIN AREA calstat (Lib/calendar.py, Lib/statistics.py) ======
# Everything for this area stays between these two markers; prefix top-level names with calstat_.
# --- calendar ---------------------------------------------------------------
import calendar as calstat_calendar
import contextlib as calstat_ctx
import datetime as calstat_dt
import io as calstat_io
import locale as calstat_locale
import os as calstat_os
import sys as calstat_sys
import types as calstat_types
import warnings as calstat_warnings
import _colorize as calstat_colorize

calstat_YEARS = [0, 1, 2, 3, 4, -1, -2, -3, -4, 100, 400, -100, -400, 399, 401, 1582, 1900, 1970,
                 2000, 2001, 2023, 2024, 2100, 2400, 9996, 9998, 9999, 10000, 10001, 10400,
                 2 ** 31, -2 ** 31, 2 ** 63, -2 ** 63, 2 ** 64, -2 ** 64, 10 ** 30]
calstat_THEME = calstat_types.SimpleNamespace(calendar=calstat_types.SimpleNamespace(
    header="\x1b[1m", highlight="\x1b[30m\x1b[43m", weekday="\x1b[36m", reset="\x1b[0m"))
calstat_REAL_GET_THEME = calstat_colorize.get_theme


def calstat_year(rng):
    r = rng.random()
    if r < 0.5:
        return rng.choice(calstat_YEARS)
    if r < 0.9:
        return rng.randint(-3000, 12000)
    return rng.randint(-10 ** 12, 10 ** 12)


def calstat_month(rng):
    r = rng.random()
    if r < 0.9:
        return rng.randint(1, 12)
    return rng.choice([0, 13, -1, -12, 100, 2 ** 31, -2 ** 31 - 1, 2 ** 63, -2 ** 64])


def calstat_fw(rng):
    r = rng.random()
    if r < 0.8:
        return rng.randint(0, 6)
    return rng.choice([-1, -6, -7, -8, 7, 8, 13, 14, 700, 2 ** 31, -2 ** 63, 2 ** 64 + 3])


def calstat_small(rng):
    return rng.choice([-3, -1, 0, 1, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15])


def calstat_week(rng):
    n = rng.choice([0, 1, 7, 7, 7, 3])
    return [[rng.choice([0, 0, 1, 9, 10, 28, 31, 100, -5]), rng.randint(0, 6)] for _ in range(n)]


def calstat_hl(rng, y, m):
    r = rng.random()
    if r < 0.2:
        return None
    if r < 0.7 and 1 <= y <= 9999 and isinstance(m, int) and 1 <= m <= 12:
        return [y, m, rng.randint(1, 28)]
    return [rng.randint(1, 9999), rng.randint(1, 12), rng.randint(1, 28)]


def calstat_ymfw(rng):
    return {"y": calstat_year(rng), "m": calstat_month(rng), "fw": calstat_fw(rng)}


def calstat_gen_cal(rng):
    c = {}
    names = ["isleap", "leapdays", "weekday", "weekday", "monthrange", "monthrange", "_monthlen",
             "_prevmonth", "_nextmonth", "getfirstweekday", "iterweekdays", "itermonthdates",
             "itermonthdays", "itermonthdays2", "itermonthdays3", "itermonthdays4",
             "monthdatescalendar", "monthdays2calendar", "monthdayscalendar", "yeardatescalendar",
             "yeardays2calendar", "yeardayscalendar", "loc_get", "formatstring", "format", "timegm",
             "o.exc", "o.exc", "o.validate", "o.setfw", "o.getattr", "o.tab", "o.tab", "o.tab", "o.iter", "o.iter",
             "o.iter", "o.iter", "o.mat", "o.year", "o.init", "o.init", "o.demolocale", "o.demolocale",
             "o.locinit", "o.method", "o.method", "o.default", "o.dl", "o.dl", "o.dl", "o.real",
             "t.formatday", "t.formatweek", "t.prweek", "t.formatweekday", "t.formatweekheader",
             "t.formatmonthname", "t.formatmonth", "t.prmonth", "t.formatyear", "t.pryear",
             "h.formatday", "h.formatweek", "h.formatweekday", "h.formatweekheader",
             "h.formatmonthname", "h.formatmonth", "h.formatyear", "h.formatyearpage", "h.formatmonthpage",
             "d.formatweek", "d.formatmonth",
             "d.formatmonth", "d.formatyear", "d.formatyear", "main", "main", "main", "main",
             "ts.formatweek", "ts.formatweekheader", "ts.formatmonth", "ts.formatyear", "ha.formatday",
             "ha.formatweekday", "ha.formatmonthname", "ha.formatmonth", "ha.formatyear", "hs.formatweek",
             "hs.formatweekheader", "hs.formatmonth", "hs.formatyear", "d.formatday", "d.formatweekheader",
             "d.formatmonthname", "d.get_theme", "d.formatday", "d.formatmonthname",
             "tf.formatyear", "tf.formatyear", "df.formatyear", "df.formatyear", "hf.formatyear",
             "hf.formatyear"]
    fn = names[rng.randrange(len(names))]
    c = calstat_ymfw(rng)
    if fn == "leapdays":
        c = {"a": calstat_year(rng), "b": calstat_year(rng)}
    elif fn == "weekday":
        c["d"] = rng.choice([1, 15, 28, 29, 30, 31, 0, 32, -1, 2 ** 31, -2 ** 31 - 1, 2 ** 63,
                             rng.randint(1, 31)])
    elif fn in ("yeardatescalendar", "yeardays2calendar", "yeardayscalendar", "h.formatyear",
                "h.formatyearpage"):
        c["y"] = rng.choice([calstat_year(rng), rng.randint(1, 9999), 1, 9999])
        c["width"] = calstat_small(rng)
        if fn == "h.formatyearpage":
            c["css"] = rng.choice([None, "calendar.css", "a&b.css", "café.css", "€.css"])
            c["encoding"] = rng.choice([None, "utf-8", "ascii", "latin-1", "nope", "cp037"])
    elif fn == "h.formatmonthpage":
        c["css"] = rng.choice([None, "calendar.css", "a&b.css", "café.css", "€.css"])
        c["encoding"] = rng.choice([None, "utf-8", "ascii", "latin-1", "nope", "cp037"])
    elif fn.startswith("o."):
        c = calstat_gen_o(rng, fn[2:], c)
    elif fn == "loc_get":
        c = {"table": rng.choice(["day_name", "day_abbr", "month_name", "month_abbr"]),
             "i": rng.randint(-15, 15)}
    elif fn in ("formatstring", "format"):
        c = {"cols": [rng.choice(["", "a", "abc", "January", "12345678", " x ", "\u00e9t\u00e9"])
                      for _ in range(rng.randint(0, 4))],
             "colwidth": calstat_small(rng), "spacing": calstat_small(rng)}
        if rng.random() < 0.15:
            c["fail"] = rng.randint(0, len(c["cols"]))
    elif fn == "timegm":
        c = {"t": [rng.choice([1970, 1, 9999, 0, 10000, 2000, 2024, rng.randint(1, 9999)]),
                   calstat_month(rng), rng.randint(-40, 400), rng.randint(-30, 30),
                   rng.randint(-100, 100), rng.randint(-100, 100), 1, 2, 3][:rng.choice([9, 9, 9, 6, 6, 7, 5, 3, 1, 0])]}
        if c["t"] and rng.random() < 0.1:
            c["t"][0] = calstat_year(rng)
    elif fn in ("t.formatday", "d.formatday"):
        c = {"d": rng.choice([0, 1, 9, 10, 31, -5, 100, -10, 12345]), "wd": rng.randint(0, 6),
             "width": calstat_small(rng)}
        if rng.random() < 0.1:
            c["dexp"] = rng.choice([4299, 4300])
        if fn == "d.formatday":
            c["hd"] = rng.choice([None, 0, 1, 9, 31, c["d"], c["d"]])
    elif fn in ("t.formatweek", "t.prweek", "ts.formatweek", "hs.formatweek"):
        c = {"week": calstat_week(rng), "width": calstat_small(rng)}
        if rng.random() < 0.15:
            c["fail"] = rng.randint(0, len(c["week"]))
    elif fn == "t.formatweekday":
        c = {"d": rng.randint(-9, 9), "width": calstat_small(rng)}
    elif fn in ("t.formatweekheader", "ts.formatweekheader", "d.formatweekheader"):
        c["width"] = calstat_small(rng)
    elif fn == "d.formatmonthname":
        c["width"] = calstat_small(rng) * 3
        c["withyear"] = rng.random() < 0.7
        c["hl"] = calstat_hl(rng, c["y"], c["m"])
    elif fn == "d.get_theme":
        c["out"] = rng.choice([True, False, "raise"])
        c["err"] = rng.choice([True, False, "raise"])
    elif fn == "t.formatmonthname":
        c["width"] = calstat_small(rng) * 3
        c["withyear"] = rng.random() < 0.7
    elif fn in ("t.formatmonth", "t.prmonth", "d.formatmonth", "ts.formatmonth"):
        c["w"] = calstat_small(rng)
        c["l"] = rng.choice([-1, 0, 1, 2, 3])
        if fn == "d.formatmonth":
            c["hl"] = calstat_hl(rng, c["y"], c["m"])
    elif fn in ("t.formatyear", "t.pryear", "d.formatyear", "ts.formatyear", "tf.formatyear", "df.formatyear"):
        c["w"] = calstat_small(rng)
        c["l"] = rng.choice([-1, 0, 1, 2])
        c["c"] = calstat_small(rng)
        c["m"] = rng.choice([-1, 0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 3, 3])
        if fn in ("d.formatyear", "df.formatyear"):
            c["hl"] = calstat_hl(rng, c["y"], rng.randint(1, 12))
        if fn in ("tf.formatyear", "df.formatyear"):
            c["y"] = rng.choice([c["y"], rng.randint(1, 9999)])
            c["fm"] = rng.choice([-1, -1, 1, 2, 5, 12])
            c["fd"] = rng.choice([-1, -1, 0, 1, 15, 28, 31])
            c["ins"] = rng.choice([-1, -1, -1, 0, 1, 2, 5])
    elif fn == "hf.formatyear":
        c["y"] = rng.choice([calstat_year(rng), rng.randint(1, 9999)])
        c["width"] = calstat_small(rng)
        c["fails"] = sorted(rng.sample(range(1, 13), rng.choice([0, 1, 2, 3])))
    elif fn in ("h.formatday", "ha.formatday"):
        c = {"d": rng.choice([0, 1, 31, -5]), "wd": rng.randint(-9, 9)}
        if rng.random() < 0.1:
            c["dexp"] = rng.choice([4299, 4300])
    elif fn == "h.formatweek":
        c = {"week": calstat_week(rng)}
        if rng.random() < 0.15:
            c["fail"] = rng.randint(0, len(c["week"]))
    elif fn in ("h.formatweekday", "ha.formatweekday"):
        c = {"d": rng.randint(-9, 9)}
    elif fn in ("h.formatmonthname", "h.formatmonth", "ha.formatmonthname", "ha.formatmonth", "hs.formatmonth"):
        c["withyear"] = rng.random() < 0.7
    elif fn in ("ha.formatyear", "hs.formatyear"):
        c["y"] = rng.choice([calstat_year(rng), rng.randint(1, 9999)])
        c["width"] = calstat_small(rng)
    elif fn == "d.formatweek":
        c = {"week": calstat_week(rng), "width": calstat_small(rng),
             "hd": rng.choice([None, 0, 1, 9, 31])}
        if rng.random() < 0.15:
            c["fail"] = rng.randint(0, len(c["week"]))
    elif fn == "main":
        c = {"width": rng.choice([2, 2, 3, 0, -1, 5]), "lines": rng.choice([1, 1, 2, 0, -1]),
             "spacing": rng.choice([6, 6, 0, 1, 3, -2]), "months": rng.choice([3, 3, 1, 2, 4, 0, -1, 12]),
             "css": rng.choice(["calendar.css", "x.css", "café.css"]),
             "locale": rng.choice([None, None, None, "", "C", "C", "bogus_XX"]),
             "encoding": rng.choice([None, None, "utf-8", "ascii", "latin-1", "nope", "cp037"]),
             "type": rng.choice(["text", "text", "html"]), "fw": rng.choice([0, 0, 6, 1, 7, -1, 9]),
             "year": rng.choice([None, 2000, 2024, rng.randint(1, 9999), 0, 10000, 9999, 1]),
             "today": [rng.choice([2024, 2000, rng.randint(1, 9999)]), rng.randint(1, 12),
                       rng.randint(1, 28)]}
        c["month"] = None if c["year"] is None or rng.random() < 0.4 else rng.choice(
            [0, 13, -1, rng.randint(1, 12), rng.randint(1, 12), rng.randint(1, 12)])
        c["nobuf"] = rng.random() < 0.2
        c["nowrite"] = rng.random() < 0.15
        c["wfail"] = rng.random() < 0.15
        c["gtfail"] = rng.random() < 0.15
    c["fn"] = "calstat." + fn
    if "fw" not in c:
        c["fw"] = calstat_fw(rng)
    return c


def calstat_lists(v):
    if isinstance(v, (list, tuple)):
        return [calstat_lists(x) for x in v]
    if isinstance(v, calstat_dt.date):
        return [v.year, v.month, v.day]
    if isinstance(v, int) and not isinstance(v, bool):
        return int(v)
    return v


def calstat_out(f):
    buf = calstat_io.StringIO()
    with calstat_ctx.redirect_stdout(buf):
        f()
    return buf.getvalue()


class calstat_Stop(Exception):
    pass


def calstat_main(c):
    args = [f"--width={c['width']}", f"--lines={c['lines']}", f"--spacing={c['spacing']}",
            f"--months={c['months']}", f"--css={c['css']}", f"--type={c['type']}",
            f"--first-weekday={c['fw']}"]
    if c["locale"] is not None:
        args.append(f"--locale={c['locale']}")
    if c["encoding"] is not None:
        args.append(f"--encoding={c['encoding']}")
    if c["year"] is not None:
        args.append(f"--")
        args.append(str(c["year"]))
        if c["month"] is not None:
            args.append(str(c["month"]))
    today = c["today"]

    class D(calstat_dt.date):
        @classmethod
        def today(cls):
            return cls(*today)
    saved = calstat_calendar.datetime
    calstat_calendar.datetime = calstat_types.SimpleNamespace(
        date=D, MINYEAR=calstat_dt.MINYEAR, MAXYEAR=calstat_dt.MAXYEAR)
    log = []
    out = calstat_Out(log, c)
    saved_gt = calstat_colorize.get_theme
    if c["gtfail"]:
        def gt(**k):
            raise ValueError("I/O operation on closed file.")
        calstat_colorize.get_theme = gt
    try:
        with calstat_ctx.redirect_stdout(out), calstat_ctx.redirect_stderr(calstat_io.StringIO()):
            try:
                ret = calstat_calendar.main(args)
                res = {"log": log, "ret": None if ret is None else repr(ret)}
            except SystemExit as e:
                res = {"log": log, "exc": "SystemExit", "msg": str(e.code)}
            except Exception as e:
                res = {"log": log, "exc": type(e).__name__,
                       "msg": "~" if isinstance(e, UnicodeEncodeError) else str(e)}
    finally:
        calstat_calendar.datetime = saved
        calstat_colorize.get_theme = saved_gt
    return res


class calstat_Buf:
    def __init__(self, out):
        self._out = out

    def write(self, b):
        self._out._log.append(["b", bytes(b).hex()])
        if self._out._c["wfail"]:
            raise OSError("wfail")
        return len(b)


class calstat_Out:
    """A sys.stdout that records each write: without `buffer` (nobuf), without `write` (nowrite),
    or whose writes raise OSError after being recorded (wfail)."""

    def __init__(self, log, c):
        self._log, self._c = log, c

    @property
    def buffer(self):
        if self._c["nobuf"]:
            raise AttributeError("nobuf")
        return calstat_Buf(self)

    @property
    def write(self):
        if self._c["nowrite"]:
            raise AttributeError("nowrite")
        return self._write

    def _write(self, s):
        self._log.append(["t", s.encode("utf-8").hex()])
        if self._c["wfail"]:
            raise OSError("wfail")
        return len(s)

    def flush(self):
        pass


def calstat_table(c):
    return getattr(calstat_calendar, c["table"])


# The parts with state, exceptions part-way and overridable calls (CalObj.lean): cases `calstat.o.*`.
calstat_NAMES = ["C", "a", "b", "u", "", "bad"]


def calstat_big(rng):
    return rng.choice([[10, 4299], [10, 4300], [-10, 4299], [-10, 4301]])


def calstat_gen_rep(rng):
    return {"exc": rng.choice(["r1", "r2"])} if rng.random() < 0.2 else {"ok": rng.choice(["x", "[1, 2]", "'%r'", "None", ""])}


def calstat_gen_env(rng):
    env = {"set": {n: rng.choice([n, n, n, "u2"]) for n in calstat_NAMES if n != "bad" and rng.random() < 0.8},
           "build": {k: rng.choice(["a", "b", "bad"]) for k in ("a|x", "None|x") if rng.random() < 0.8},
           "cur": rng.choice(["C", "C", "a", "b"])}
    if "" in env["set"]:
        env["set"][""] = "u"
    if rng.random() < 0.8:
        env["set"][env["cur"]] = env["cur"]
    return env


def calstat_gen_cval(rng):
    return rng.choice([None, None, ["i", rng.choice([0, 1, 6, 9, -1, 2 ** 70])], ["s", rng.choice(calstat_NAMES)],
                       ["p", "a", "x"], ["p", None, "x"], ["p", "z", "x"], ["d", 2024, 2, 29]])


def calstat_gen_loc(rng):
    return rng.choice([None, ["s", rng.choice(calstat_NAMES)], ["s", rng.choice(calstat_NAMES)], ["p", "a", "x"],
                       ["p", None, "x"], ["p", "z", "x"]])


def calstat_gen_args(rng, params):
    pos = [calstat_gen_cval(rng) for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 4]))]
    keys = rng.sample(params + ["zzz", "Locale"], rng.choice([0, 0, 1, 1, 2]))
    return pos, [[k, calstat_gen_cval(rng)] for k in keys]


def calstat_gen_o(rng, fn, c):
    fwx = {"exc": "fw"} if rng.random() < 0.15 else {"ok": calstat_fw(rng)}
    if fn == "exc":
        k = rng.choice(["int", "int", "obj", "tuple", "new"])
        return {"cls": rng.choice(["month", "weekday"]), "k": k,
                "m": rng.choice([0, 13, -1, 7, 2 ** 70, rng.randint(-10 ** 6, 10 ** 6)]),
                "big": calstat_big(rng) if rng.random() < 0.3 else None, "r": calstat_gen_rep(rng),
                "rs": [calstat_gen_rep(rng) for _ in range(rng.choice([0, 1, 1, 2, 3]))]}
    if fn == "validate":
        return {"m": calstat_month(rng), "big": calstat_big(rng) if rng.random() < 0.3 else None}
    if fn == "setfw":
        return {"c0": rng.choice([0, 3, 6, 9]), "m": rng.choice([0, 1, 5, 6, 7, -1, 100, 2 ** 64]),
                "big": calstat_big(rng) if rng.random() < 0.2 else None}
    if fn == "getattr":
        return {"name": rng.choice(["January", "February", "March", "xyz", "january", ""]), "raise": rng.random() < 0.4}
    if fn == "tab":
        big = [2 ** 63, 2 ** 63 - 1, -2 ** 63, -2 ** 63 - 1, 2 ** 70]
        c = {"tab": rng.choice(["month", "day"]), "init": rng.random() < 0.9, "stub": rng.random() < 0.6,
             "fmt": rng.choice(["%B", "%A", "%b", "%a", "x", "", "%d/%m", "%Y %B"]),
             "bad": rng.sample(range(0, 13), rng.choice([0, 0, 0, 1, 2])),
             "ik": rng.choice(["int", "int", "int", "slice", "slice", "index", "indexexc", "other"]),
             "i": rng.choice([rng.randint(-15, 15), rng.randint(-15, 15), rng.choice(big)]), "tn": rng.choice(["str", "NoneType", "float"])}
        for k in ("start", "stop"):
            c[k] = rng.choice([None, None, rng.randint(-16, 16), rng.randint(-16, 16), rng.choice(big)])
        c["step"] = rng.choice([None, None, 1, 2, -1, -3, 0, 5, 2 ** 70, -2 ** 70])
        return c
    if fn in ("iter", "mat"):
        c["meth"] = rng.choice(["iterweekdays", "itermonthdates", "itermonthdays", "itermonthdays2", "itermonthdays3",
                                "itermonthdays4"] if fn == "iter" else
                               ["monthdatescalendar", "monthdays2calendar", "monthdayscalendar"])
        c["fwx"] = fwx
        c["src"] = None
        c["then"] = None
        if c["meth"] in ("itermonthdays", "itermonthdays4") and rng.random() < 0.6:
            # the property changes, or starts to raise, once `at` items have been yielded
            c["then"] = {"at": rng.choice([1, 2, 7, 15, 27, 28, 30, 31, rng.randint(1, 42)]),
                         "fwx": {"exc": "later"} if rng.random() < 0.3 else {"ok": rng.randint(-9, 9)}}
        if rng.random() < 0.6:
            n = rng.choice([0, 1, 3, 7, 8, 14, 15])
            if c["meth"] in ("itermonthdates", "itermonthdays4", "monthdatescalendar"):
                bad = rng.random() < 0.4 and c["meth"] != "monthdatescalendar"
                items = [[rng.choice([1, 9999, 2024]), rng.randint(1, 12), rng.randint(1, 28)] for _ in range(n)]
                if bad and n:
                    items[rng.randrange(n)] = rng.choice([[0, 1, 1], [10000, 1, 1], [2024, 13, 1], [2023, 2, 29], [2 ** 31, 0, 0],
                                                          [5, 2 ** 40, 1], [5, 1, -2 ** 31 - 1], [5, 1, 0]])
            elif c["meth"] == "monthdays2calendar":
                items = [[rng.randint(0, 31), rng.randint(0, 6)] for _ in range(n)]
            else:
                items = [rng.randint(-3, 40) for _ in range(n)]
            c["src"] = {"items": items, "stop": rng.choice([None, None, "stop"]), "call": rng.random() < 0.1}
        else:
            c["y"] = rng.choice([c["y"], 1, 9999, 0, 10000])
        return c
    if fn == "year":
        return {"meth": rng.choice(["yeardatescalendar", "yeardays2calendar", "yeardayscalendar"]), "y": calstat_year(rng),
                "width": rng.choice([0, -1, 1, 2, 3, 5, 12, 13, 2 ** 70, -2 ** 70]),
                "bad": rng.sample(range(1, 13), rng.choice([0, 0, 1, 2, 3]))}
    if fn == "init":
        pos, kw = calstat_gen_args(rng, ["firstweekday"])
        return {"cls": rng.choice(["cal", "demo"]), "hd": calstat_gen_cval(rng), "hdgiven": bool(pos) or rng.random() < 0.7,
                "pos": pos, "kw": kw}
    if fn == "demolocale":
        pos, kw = calstat_gen_args(rng, ["firstweekday", "locale"])
        return {"env": calstat_gen_env(rng), "hd": calstat_gen_cval(rng), "hdgiven": bool(pos) or rng.random() < 0.7,
                "pos": pos, "kw": kw}
    if fn == "locinit":
        return {"env": calstat_gen_env(rng), "cls": rng.choice(["text", "html"]), "n": rng.choice([0, 1, 2, 2]),
                "fwv": calstat_gen_cval(rng), "loc": calstat_gen_loc(rng)}
    if fn == "method":
        return {"env": calstat_gen_env(rng), "cls": rng.choice(["text", "html"]), "meth": rng.choice(["wd", "mn"]),
                "noloc": rng.random() < 0.1, "loc": calstat_gen_loc(rng), "y": rng.randint(1, 3), "m": rng.randint(0, 13),
                "width": rng.randint(0, 5), "wy": rng.choice([True, False, None])}
    if fn == "default":
        return {"env": calstat_gen_env(rng)}
    if fn == "dl":
        return {"env": calstat_gen_env(rng), "op": rng.choice(["enter", "exit", "run", "run", "run", "nested", "again"]),
                "loc": calstat_gen_loc(rng), "to": rng.choice([None, None, ["s", rng.choice(calstat_NAMES)]]),
                "raise": rng.random() < 0.4}
    if fn == "real":
        return {"cur": rng.choice(["C", "C.utf8", "en_US.utf8"]), "user": rng.choice(["C", "C.utf8", "bogus_XX"]),
                "loc": rng.choice([None, ["s", ""], ["s", "C"], ["s", "C.utf8"], ["s", "bogus_XX"], ["s", "en_US.utf8"],
                                   ["p", "C", "UTF-8"], ["p", "en_US", "UTF-8"], ["p", "xx_YY", "UTF-8"], ["p", "C", None]]),
                "op": rng.choice(["default", "run", "text", "html"])}
    raise KeyError(fn)


def calstat_r(thunk):
    """A nested outcome; a message that str() cannot make, or that the model does not render, is `~`."""
    try:
        return {"ok": thunk()}
    except Exception as e:
        try:
            m = str(e)
        except ValueError:
            m = "~"
        return {"exc": type(e).__name__, "msg": "~" if "unexpected keyword argument" in m else m}


def calstat_bigint(c):
    return c["m"] if c.get("big") is None else (1 if c["big"][0] > 0 else -1) * 10 ** c["big"][1]


class calstat_Rep:
    def __init__(self, r):
        self.r = r

    def __repr__(self):
        if "exc" in self.r:
            raise ValueError(self.r["exc"])
        return self.r["ok"]


class calstat_Idx:
    def __init__(self, i, exc):
        self.i, self.exc = i, exc

    def __index__(self):
        if self.exc:
            raise ValueError("index")
        return self.i


class calstat_FakeLocale:
    """The `locale` module as the model's `LocSys`: a table of names, and `LC_TIME`."""
    LC_TIME = "LC_TIME"

    class Error(Exception):
        pass

    def __init__(self, env):
        self.env, self.cur = env, env["cur"]

    def setlocale(self, category, locale=None):
        assert category == "LC_TIME"
        if locale is None:
            return self.cur
        if isinstance(locale, tuple):
            k = f"{locale[0]}|{locale[1]}"
            if k not in self.env["build"]:
                raise TypeError("build " + k)
            locale = self.env["build"][k]
        assert isinstance(locale, str)
        if locale not in self.env["set"]:
            raise self.Error("unsupported locale setting")
        self.cur = self.env["set"][locale]
        return self.cur


def calstat_cval(v):
    if v is None:
        return None
    if v[0] in ("i", "s"):
        return v[1]
    if v[0] == "p":
        return (v[1], v[2])
    return calstat_dt.date(*v[1:])


def calstat_uncval(v):
    if v is None:
        return None
    if isinstance(v, int):
        return ["i", v]
    if isinstance(v, str):
        return ["s", v]
    if isinstance(v, tuple):
        return ["p", *v]
    return ["d", v.year, v.month, v.day]


def calstat_attrs(o):
    d = dict(vars(o))
    return [[k, calstat_uncval(d.pop(k))] if k in d else None
            for k in ("_firstweekday", "locale", "highlight_day")] + sorted(d)


def calstat_iterate(it, o=None):
    """`list(it)` with the exception it ends with; `o.yielded` is the number of items so far."""
    out = []
    try:
        for x in it:
            out.append(calstat_lists(x))
            if o is not None:
                o.yielded = len(out)
    except Exception as e:
        return {"items": out, "stop": [type(e).__name__, str(e)]}
    return {"items": out, "stop": None}


def calstat_srcgen(src, conv):
    for x in src["items"]:
        yield conv(x)
    if src["stop"] is not None:
        raise ValueError(src["stop"])


def calstat_override(c):
    """A Calendar whose `firstweekday`, and the iterator that `meth` uses, are overridden."""
    t = c.get("then")
    if t and c["src"] is None and "ok" in c["fwx"] and "ok" in t["fwx"]:
        # nothing overridden: `setfirstweekday` between two next() calls
        class Cal(calstat_calendar.Calendar):
            def __setattr__(self, name, value):
                if name != "yielded":
                    super().__setattr__(name, value)
                elif value == t["at"]:
                    self.setfirstweekday(t["fwx"]["ok"])
        return Cal(c["fwx"]["ok"])

    class O(calstat_calendar.Calendar):
        @property
        def firstweekday(self):
            t = c.get("then")
            fwx = t["fwx"] if t and self.__dict__.get("yielded", 0) >= t["at"] else c["fwx"]
            if "exc" in fwx:
                raise ValueError(fwx["exc"])
            return fwx["ok"] % 7 if c["src"] is None else fwx["ok"]
    if c["src"] is not None:
        name = {"itermonthdates": "itermonthdays3", "itermonthdays2": "itermonthdays", "itermonthdays4": "itermonthdays3",
                "monthdatescalendar": "itermonthdates", "monthdays2calendar": "itermonthdays2",
                "monthdayscalendar": "itermonthdays"}.get(c["meth"])
        conv = {"monthdatescalendar": lambda t: calstat_dt.date(*t), "monthdayscalendar": int,
                "itermonthdays2": int}.get(c["meth"], tuple)

        def src(self, year, month):
            if c["src"]["call"]:
                raise ValueError("call")
            return calstat_srcgen(c["src"], conv)
        if name:
            setattr(O, name, src)
    return O.__new__(O)


def calstat_run_o(c, fn):
    cal = calstat_calendar
    if fn == "exc":
        cls = cal.IllegalMonthError if c["cls"] == "month" else cal.IllegalWeekdayError
        attr = c["cls"]
        if c["k"] == "new":
            e = cls.__new__(cls)
            return [hasattr(e, attr), calstat_r(lambda: str(e))]
        x = {"int": lambda: calstat_bigint(c), "obj": lambda: calstat_Rep(c["r"]),
             "tuple": lambda: tuple(calstat_Rep(q) for q in c["rs"])}[c["k"]]()
        e = cls(x)
        return [getattr(e, attr) is x, calstat_r(lambda: str(e))]
    if fn == "validate":
        m = calstat_bigint(c)
        try:
            return ["none", cal._validate_month(m)]
        except cal.IllegalMonthError as e:
            return [e.month == m, calstat_r(lambda: str(e))]
    if fn == "setfw":
        old = cal.firstweekday()
        try:
            cal.c.firstweekday = c["c0"]
            try:
                r = ["none", cal.setfirstweekday(calstat_bigint(c))]
            except cal.IllegalWeekdayError as e:
                r = [e.weekday == calstat_bigint(c), calstat_r(lambda: str(e))]
            return [r, cal.c._firstweekday]
        finally:
            cal.c.firstweekday = old
    if fn == "getattr":
        log = []

        def warn(message, category=None, stacklevel=1):
            log.append([str(message), category.__name__, stacklevel])
            if c["raise"]:
                raise category(message)
        saved = calstat_warnings.warn
        calstat_warnings.warn = warn
        try:
            r = calstat_r(lambda: getattr(cal, c["name"]))
        finally:
            calstat_warnings.warn = saved
        return [log, r]
    if fn == "tab":
        cls, at = (cal._localized_month, "_months") if c["tab"] == "month" else (cal._localized_day, "_days")
        if c["stub"]:
            def bound(d):
                def strftime(f):
                    k = d.month if at == "_months" else d.day
                    if k in c["bad"]:
                        raise ValueError(f"strf{k}")
                    return f"{d.year}-{d.month}-{d.day}:{f}"
                return strftime
            fs = [f if f.__name__ == "<lambda>" else bound(calstat_dt.date(2001, k if at == "_months" else 1,
                                                                            1 if at == "_months" else k + 1))
                  for k, f in enumerate(getattr(cls, at))]
            cls = type(cls.__name__, (cls,), {at: fs})
        t = cls(c["fmt"]) if c["init"] else cls.__new__(cls)
        i = {"int": c["i"], "slice": slice(c["start"], c["stop"], c["step"]), "index": calstat_Idx(c["i"], False),
             "indexexc": calstat_Idx(c["i"], True), "other": {"str": "a", "NoneType": None, "float": 1.0}[c["tn"]]}[c["ik"]]
        return [len(t), calstat_r(lambda: t[i])]
    if fn == "iter":
        o = calstat_override(c)
        args = () if c["meth"] == "iterweekdays" else (c["y"], c["m"])
        return calstat_iterate(getattr(o, c["meth"])(*args), o)
    if fn == "mat":
        return [calstat_r(lambda: calstat_lists(getattr(calstat_override(c), c["meth"])(c["y"], c["m"])))]
    if fn == "year":
        name = {"yeardatescalendar": "monthdatescalendar", "yeardays2calendar": "monthdays2calendar",
                "yeardayscalendar": "monthdayscalendar"}[c["meth"]]

        def month(self, y, m):
            if m in c["bad"]:
                raise ValueError(f"m{m}")
            return [[int(m)]]
        o = type("O", (cal.Calendar,), {name: month})()
        return [calstat_r(lambda: calstat_lists(getattr(o, c["meth"])(c["y"], c["width"])))]
    if fn == "init":
        pos, kw = [calstat_cval(v) for v in c["pos"]], {k: calstat_cval(v) for k, v in c["kw"]}
        if c["cls"] == "cal":
            return [calstat_r(lambda: calstat_attrs(cal.Calendar(*pos, **kw)))]
        hd = [calstat_cval(c["hd"])] if c["hdgiven"] else []
        return [calstat_r(lambda: calstat_attrs(cal._CLIDemoCalendar(*hd, *pos, **kw)))]
    if fn == "real":
        calstat_os.environ["LC_ALL"] = c["user"]
        L = calstat_locale
        L.setlocale(L.LC_TIME, c["cur"])
        loc = calstat_cval(c["loc"])
        try:
            if c["op"] == "default":
                r = calstat_r(cal._get_default_locale)
            elif c["op"] == "run":
                def f():
                    with cal.different_locale(loc):
                        return L.setlocale(L.LC_TIME, None)
                r = calstat_r(f)
            else:
                cls = cal.LocaleTextCalendar if c["op"] == "text" else cal.LocaleHTMLCalendar
                r = calstat_r(lambda: calstat_attrs(cls(3, loc)))
            return [r, L.setlocale(L.LC_TIME, None)]
        finally:
            L.setlocale(L.LC_TIME, "C")
    saved = cal._locale
    cal._locale = fake = calstat_FakeLocale(c["env"])
    try:
        if fn == "default":
            r = calstat_r(cal._get_default_locale)
        elif fn == "demolocale":
            pos, kw = [calstat_cval(v) for v in c["pos"]], {k: calstat_cval(v) for k, v in c["kw"]}
            hd = [calstat_cval(c["hd"])] if c["hdgiven"] else []
            r = calstat_r(lambda: calstat_attrs(cal._CLIDemoLocaleCalendar(*hd, *pos, **kw)))
        elif fn == "locinit":
            cls = cal.LocaleTextCalendar if c["cls"] == "text" else cal.LocaleHTMLCalendar
            args = [calstat_cval(c["fwv"]), calstat_cval(c["loc"])][:c["n"]]
            r = calstat_r(lambda: calstat_attrs(cls(*args)))
        elif fn == "method":
            r = calstat_locmethod(c, fake)
        else:
            return calstat_dl(c, fake)
        return [r, fake.cur]
    finally:
        cal._locale = saved


def calstat_locmethod(c, fake):
    """The locale classes over a stub that `super()` finds and that shows the current LC_TIME."""
    cal = calstat_calendar
    text = c["cls"] == "text"

    class Stub(cal.TextCalendar if text else cal.HTMLCalendar):
        def formatweekday(self, *a):
            if a[0] == 13:
                raise ValueError("sup " + fake.cur)
            return "|".join([fake.cur, *map(str, a)])

        def formatmonthname(self, *a):
            if a[1] == 13:
                raise ValueError("sup " + fake.cur)
            return "|".join([fake.cur, *map(str, a)])
    base = cal.LocaleTextCalendar if text else cal.LocaleHTMLCalendar
    cls = type(base.__name__, (base, Stub), {})
    o = cls.__new__(cls)
    if not c["noloc"]:
        o.locale = calstat_cval(c["loc"])
    w = [c["width"]] if text else []
    if c["meth"] == "wd":
        return calstat_r(lambda: o.formatweekday(c["m"], *w))
    return calstat_r(lambda: o.formatmonthname(c["y"], c["m"], *w, *([] if c["wy"] is None else [c["wy"]])))


def calstat_dl(c, fake):
    d = calstat_calendar.different_locale(calstat_cval(c["loc"]))

    def body():
        seen = fake.cur
        if c["to"] is not None:
            fake.setlocale("LC_TIME", calstat_cval(c["to"]))
        if c["raise"]:
            raise ValueError("body " + seen)
        return seen

    def run(f):
        with d:
            return f()
    if c["op"] == "enter":
        r = calstat_r(d.__enter__)
    elif c["op"] == "exit":
        r = calstat_r(d.__exit__)
    elif c["op"] == "run":
        r = calstat_r(lambda: run(body))
    elif c["op"] == "nested":
        r = calstat_r(lambda: run(lambda: run(body)))
    else:
        r1 = calstat_r(lambda: run(body))
        r = [r1, calstat_r(lambda: run(body))]
    return [r, d.oldlocale, calstat_uncval(d.locale), fake.cur]


class calstat_TSub(calstat_calendar.TextCalendar):
    def formatday(self, day, weekday, width):
        return f"<{day}|{weekday}|{width}>"

    def formatweekday(self, day, width):
        return f"[{day}:{width}]"

    def formatmonthname(self, theyear, themonth, width, withyear=True):
        return f"{{{theyear},{themonth},{width},{withyear}}}"


class calstat_HAttr(calstat_calendar.HTMLCalendar):
    cssclasses = ["c0", "c1", "c2", "c3", "c4", "c5", "c6"]
    cssclasses_weekday_head = ["h0", "h1", "h2", "h3", "h4", "h5", "h6"]
    cssclass_noday = "ND"
    cssclass_month_head = "MH"
    cssclass_month = "M"
    cssclass_year_head = "YH"
    cssclass_year = "Y"


def calstat_fail_week(c, theweek):
    theweek = list(theweek)
    if any(d == c["fd"] for d, _ in theweek):
        raise ValueError("d" + ",".join(str(d) for d, _ in theweek))
    return theweek


def calstat_fail_rows(c, rows):
    if 0 <= c["ins"] <= len(rows):
        rows.insert(c["ins"], [])
    return rows


class calstat_Rec:
    """Records the calls made on self from outside any recorded method: the calls formatyear
    itself makes, not those the methods make on self in turn."""
    _depth = 0

    def _rec(self, ev, f):
        if self._depth == 0:
            self._log.append(ev)
        self._depth += 1
        try:
            return f()
        finally:
            self._depth -= 1


def calstat_wk(theweek):
    return [[d, wd] for d, wd in theweek]


def calstat_TFail(c):
    class TF(calstat_Rec, calstat_calendar.TextCalendar):
        def formatweekheader(self, width):
            return self._rec(["fwh", width], lambda: super(TF, self).formatweekheader(width))

        def formatmonthname(self, theyear, themonth, width, withyear=True):
            def f():
                if themonth == c["fm"]:
                    raise ValueError(f"m{themonth}")
                return super(TF, self).formatmonthname(theyear, themonth, width, withyear)
            return self._rec(["fmn", theyear, themonth, width, withyear], f)

        def formatweek(self, theweek, width):
            return self._rec(["fw", calstat_wk(theweek), width],
                             lambda: super(TF, self).formatweek(calstat_fail_week(c, theweek), width))

        def yeardays2calendar(self, year, width=3):
            return self._rec(["ydc", year, width],
                             lambda: calstat_fail_rows(c, super(TF, self).yeardays2calendar(year, width)))
    t = TF(c["fw"])
    t._log = []
    return t


def calstat_DFail(c):
    class DF(calstat_Rec, calstat_calendar._CLIDemoCalendar):
        def _get_theme(self):
            return self._rec(["gt"], lambda: super(DF, self)._get_theme())

        def formatweekheader(self, width):
            return self._rec(["fwh", width], lambda: super(DF, self).formatweekheader(width))

        def formatmonthname(self, theyear, themonth, width, withyear=True):
            def f():
                if themonth == c["fm"]:
                    raise ValueError(f"m{themonth}")
                return super(DF, self).formatmonthname(theyear, themonth, width, withyear)
            return self._rec(["fmn", theyear, themonth, width, withyear], f)

        def formatweek(self, theweek, width, *, highlight_day=None):
            return self._rec(["fw", calstat_wk(theweek), width, highlight_day],
                             lambda: super(DF, self).formatweek(calstat_fail_week(c, theweek), width,
                                                                highlight_day=highlight_day))

        def yeardays2calendar(self, year, width=3):
            return self._rec(["ydc", year, width],
                             lambda: calstat_fail_rows(c, super(DF, self).yeardays2calendar(year, width)))
    hl = c.get("hl")
    d = DF(calstat_dt.date(*hl) if hl else None, c["fw"])
    d._log = []
    return d


def calstat_logged(obj, f):
    r = py_result(lambda: calstat_lists(f()))
    return {"log": obj._log, "r": r}


def calstat_HFail(c):
    class HF(calstat_calendar.HTMLCalendar):
        def formatmonth(self, theyear, themonth, withyear=True):
            if themonth in c["fails"]:
                raise ValueError(f"m{themonth}")
            return super().formatmonth(theyear, themonth, withyear)
    return HF(c["fw"])


class calstat_HSub(calstat_HAttr):
    def formatday(self, day, weekday):
        return f"<{day}|{weekday}>"

    def formatweekday(self, day):
        return f"[{day}]"

    def formatmonthname(self, theyear, themonth, withyear=True):
        return f"{{{theyear},{themonth},{withyear}}}"


def calstat_gweek(c):
    week = c["week"]
    if "fail" not in c:
        return week

    def g():
        yield from week[:c["fail"]]
        raise ValueError("boom")
    return g()


def calstat_gcols(c):
    cols = c["cols"]
    if "fail" not in c:
        return cols

    def g():
        yield from cols[:c["fail"]]
        raise ValueError("boom")
    return g()


def calstat_day(c):
    return 10 ** c["dexp"] if "dexp" in c else c["d"]


def calstat_get_theme(c):
    saved = calstat_colorize.can_colorize, calstat_colorize.get_theme
    def can_colorize(*, file=None):
        f = calstat_sys.stdout if file is None else file
        v = c["out"] if f is calstat_sys.stdout else c["err"] if f is calstat_sys.stderr else False
        if v == "raise":
            raise ValueError("I/O operation on closed file.")
        return v
    calstat_colorize.can_colorize = can_colorize
    calstat_colorize.get_theme = calstat_REAL_GET_THEME
    try:
        t = calstat_calendar._CLIDemoCalendar()._get_theme().calendar
    finally:
        calstat_colorize.can_colorize, calstat_colorize.get_theme = saved
    return [t.header, t.highlight, t.weekday, t.reset]


def calstat_run_cal_inner(c, fn):
    cal = calstat_calendar
    C = cal.Calendar(c["fw"])
    T = cal.TextCalendar(c["fw"])
    H = cal.HTMLCalendar(c["fw"])
    TS = calstat_TSub(c["fw"])
    HA = calstat_HAttr(c["fw"])
    HS = calstat_HSub(c["fw"])
    y, m = c.get("y"), c.get("m")
    hl = c.get("hl")
    D = cal._CLIDemoCalendar(calstat_dt.date(*hl) if hl else None, c["fw"])
    if fn == "isleap":
        return bool(cal.isleap(y))
    if fn == "leapdays":
        return cal.leapdays(c["a"], c["b"])
    if fn == "weekday":
        return cal.weekday(y, m, c["d"])
    if fn == "monthrange":
        return list(cal.monthrange(y, m))
    if fn == "_monthlen":
        return cal._monthlen(y, m)
    if fn == "_prevmonth":
        return list(cal._prevmonth(y, m))
    if fn == "_nextmonth":
        return list(cal._nextmonth(y, m))
    if fn == "getfirstweekday":
        return C.getfirstweekday()
    if fn == "iterweekdays":
        return list(C.iterweekdays())
    if fn == "itermonthdates":
        return list(C.itermonthdates(y, m))
    if fn == "itermonthdays":
        return list(C.itermonthdays(y, m))
    if fn == "itermonthdays2":
        return list(C.itermonthdays2(y, m))
    if fn == "itermonthdays3":
        return list(C.itermonthdays3(y, m))
    if fn == "itermonthdays4":
        return list(C.itermonthdays4(y, m))
    if fn in ("monthdatescalendar", "monthdays2calendar", "monthdayscalendar"):
        return getattr(C, fn)(y, m)
    if fn in ("yeardatescalendar", "yeardays2calendar", "yeardayscalendar"):
        return getattr(C, fn)(y, c["width"])
    if fn.startswith("o."):
        return calstat_run_o(c, fn[2:])
    if fn == "loc_get":
        return calstat_table(c)[c["i"]]
    if fn == "formatstring":
        return cal.formatstring(calstat_gcols(c), c["colwidth"], c["spacing"])
    if fn == "format":
        return calstat_out(lambda: cal.format(calstat_gcols(c), c["colwidth"], c["spacing"]))
    if fn == "timegm":
        return cal.timegm(tuple(c["t"]))
    if fn == "t.formatday":
        return T.formatday(calstat_day(c), c["wd"], c["width"])
    if fn == "t.formatweek":
        return T.formatweek(calstat_gweek(c), c["width"])
    if fn == "t.prweek":
        return calstat_out(lambda: T.prweek(calstat_gweek(c), c["width"]))
    if fn == "ts.formatweek":
        return TS.formatweek(calstat_gweek(c), c["width"])
    if fn == "ts.formatweekheader":
        return TS.formatweekheader(c["width"])
    if fn == "ts.formatmonth":
        return TS.formatmonth(y, m, c["w"], c["l"])
    if fn == "ts.formatyear":
        return TS.formatyear(y, c["w"], c["l"], c["c"], c["m"])
    if fn == "ha.formatday":
        return HA.formatday(calstat_day(c), c["wd"])
    if fn == "ha.formatweekday":
        return HA.formatweekday(c["d"])
    if fn == "ha.formatmonthname":
        return HA.formatmonthname(y, m, c["withyear"])
    if fn == "ha.formatmonth":
        return HA.formatmonth(y, m, c["withyear"])
    if fn == "ha.formatyear":
        return HA.formatyear(y, c["width"])
    if fn == "hs.formatweek":
        return HS.formatweek(calstat_gweek(c))
    if fn == "hs.formatweekheader":
        return HS.formatweekheader()
    if fn == "hs.formatmonth":
        return HS.formatmonth(y, m, c["withyear"])
    if fn == "hs.formatyear":
        return HS.formatyear(y, c["width"])
    if fn == "tf.formatyear":
        t = calstat_TFail(c)
        return calstat_logged(t, lambda: t.formatyear(y, c["w"], c["l"], c["c"], c["m"]))
    if fn == "df.formatyear":
        d = calstat_DFail(c)
        return calstat_logged(d, lambda: d.formatyear(y, c["w"], c["l"], c["c"], c["m"]))
    if fn == "hf.formatyear":
        return calstat_HFail(c).formatyear(y, c["width"])
    if fn == "d.formatday":
        return D.formatday(calstat_day(c), c["wd"], c["width"], highlight_day=c["hd"])
    if fn == "d.formatweekheader":
        return D.formatweekheader(c["width"])
    if fn == "d.formatmonthname":
        return D.formatmonthname(y, m, c["width"], c["withyear"])
    if fn == "d.get_theme":
        return calstat_get_theme(c)
    if fn == "t.formatweekday":
        return T.formatweekday(c["d"], c["width"])
    if fn == "t.formatweekheader":
        return T.formatweekheader(c["width"])
    if fn == "t.formatmonthname":
        return T.formatmonthname(y, m, c["width"], c["withyear"])
    if fn == "t.formatmonth":
        return T.formatmonth(y, m, c["w"], c["l"])
    if fn == "t.prmonth":
        return calstat_out(lambda: T.prmonth(y, m, c["w"], c["l"]))
    if fn == "t.formatyear":
        return T.formatyear(y, c["w"], c["l"], c["c"], c["m"])
    if fn == "t.pryear":
        return calstat_out(lambda: T.pryear(y, c["w"], c["l"], c["c"], c["m"]))
    if fn == "h.formatday":
        return H.formatday(calstat_day(c), c["wd"])
    if fn == "h.formatweek":
        return H.formatweek(calstat_gweek(c))
    if fn == "h.formatweekday":
        return H.formatweekday(c["d"])
    if fn == "h.formatweekheader":
        return H.formatweekheader()
    if fn == "h.formatmonthname":
        return H.formatmonthname(y, m, c["withyear"])
    if fn == "h.formatmonth":
        return H.formatmonth(y, m, c["withyear"])
    if fn == "h.formatyear":
        return H.formatyear(y, c["width"])
    if fn == "h.formatyearpage":
        return H.formatyearpage(y, c["width"], c["css"], c["encoding"]).hex()
    if fn == "h.formatmonthpage":
        return H.formatmonthpage(y, m, css=c["css"], encoding=c["encoding"]).hex()
    if fn == "d.formatweek":
        return D.formatweek(calstat_gweek(c), c["width"], highlight_day=c["hd"])
    if fn == "d.formatmonth":
        return D.formatmonth(y, m, c["w"], c["l"])
    if fn == "d.formatyear":
        return D.formatyear(y, c["w"], c["l"], c["c"], c["m"])
    if fn == "main":
        return calstat_main(c)
    raise KeyError(fn)


def calstat_run_cal(c):
    fn = c["fn"].split(".", 1)[1]
    saved = calstat_colorize.get_theme
    calstat_colorize.get_theme = lambda **k: calstat_THEME

    def thunk():
        return calstat_lists(calstat_run_cal_inner(c, fn))
    try:
        r = py_result(thunk)
    except BaseException:
        raise
    finally:
        calstat_colorize.get_theme = saved
    if r.get("exc") == "calstat_Stop":
        r["exc"] = "SystemExit"
    return r


calstat_locale.setlocale(calstat_locale.LC_TIME, "C")

# --- statistics -------------------------------------------------------------
import enum as calstat_enum
import math as calstat_math
import random as calstat_random
import statistics as calstat_st
from decimal import Decimal as calstat_D
# Which `decimal` this interpreter imported: the C `_decimal` or the `_pydecimal` fallback. Messages differ.
calstat_DECIMPL = "c" if calstat_sys.modules.get("_decimal") is not None else "py"
from fractions import Fraction as calstat_F


class calstat_MyInt(int):
    pass


class calstat_MyFloat(float):
    pass


class calstat_MyFrac(calstat_F):
    pass


class calstat_MyDec(calstat_D):
    pass


class calstat_Lvl(calstat_enum.IntEnum):
    LOW = 1
    MID = 2
    HIGH = 3
    TOP = 5


class calstat_Abc:
    def __init__(self, n, d):
        self.numerator, self.denominator = n, d


calstat_USER_CLASSES = {
    "MyInt": (calstat_MyInt, ["MyInt", "int"], None),
    "MyFloat": (calstat_MyFloat, ["MyFloat", "float"], None),
    "MyFrac": (calstat_MyFrac, ["MyFrac", "Fraction"], None),
    "MyDec": (calstat_MyDec, ["MyDec", "Decimal"], None),
    "Lvl": (calstat_Lvl, ["Lvl", "IntEnum", "int"], [1, 2, 3, 5]),
}


for calstat_k, calstat_v in calstat_USER_CLASSES.items():
    calstat_v[0].__name__ = calstat_k


def calstat_ratio_str(x):
    n, d = x.as_integer_ratio()
    return f"{n}/{d}"


def calstat_fstr(x):
    if x != x:
        return "nan"
    if x in (calstat_math.inf, -calstat_math.inf):
        return "inf" if x > 0 else "-inf"
    if x == 0:
        return "-0" if calstat_math.copysign(1.0, x) < 0 else "0"
    return calstat_ratio_str(float(x))


def calstat_dstr(x):
    if x.is_snan():
        return "snan"
    if x.is_nan():
        return "nan"
    if x.is_infinite():
        return "inf" if x > 0 else "-inf"
    return calstat_ratio_str(x)


def calstat_enc(x):
    """Encode a Python value the way the Lean handler prints one."""
    if isinstance(x, bool):
        return "i:" + str(int(x))
    if isinstance(x, int):
        return "i:" + str(int(x))
    if isinstance(x, float):
        return "f:" + calstat_fstr(x)
    if isinstance(x, calstat_F):
        return "q:" + calstat_ratio_str(x)
    if isinstance(x, calstat_D):
        return "d:" + calstat_dstr(x)
    if isinstance(x, str):
        return "s:" + x
    if x is None:
        return "n:"
    return "o:" + type(x).__name__


def calstat_res(x):
    return [type(x).__name__, calstat_enc(x)]


def calstat_spec(x):
    """The JSON spec of a value for the case; bool keeps its class."""
    if isinstance(x, bool):
        return "b:" + str(int(x))
    return calstat_enc(x)


def calstat_obj(spec):
    """Build the Python object of a spec."""
    if isinstance(spec, dict):
        base = calstat_obj(spec["v"])
        return calstat_USER_CLASSES[spec["c"]][0](base)
    tag, body = spec[:2], spec[2:]
    if tag == "i:" and len(body) > 4000:
        old = calstat_sys.get_int_max_str_digits()
        calstat_sys.set_int_max_str_digits(0)
        try:
            return int(body)
        finally:
            calstat_sys.set_int_max_str_digits(old)
    if tag == "i:":
        return int(body)
    if tag == "b:":
        return body == "1"
    if tag == "q:":
        return calstat_F(body)
    if tag == "f:":
        if body in ("nan", "inf", "-inf"):
            return float(body)
        if body == "0":
            return 0.0
        if body == "-0":
            return -0.0
        n, d = body.split("/")
        return float(calstat_F(int(n), int(d)))
    if tag == "d:":
        if body == "nan":
            return calstat_D("NaN")
        if body == "snan":
            return calstat_D("sNaN")
        if body == "inf":
            return calstat_D("Infinity")
        if body == "-inf":
            return calstat_D("-Infinity")
        n, d = body.split("/")
        # value-exact construction of a terminating decimal
        with calstat_D_ctx():
            return calstat_D(int(n)) / calstat_D(int(d))
    if tag == "s:":
        return body
    if tag == "n:":
        return None
    if tag == "a:":
        n, d = body.split("/")
        return calstat_Abc(int(n), int(d))
    raise KeyError(spec)


def calstat_D_ctx():
    import decimal
    ctx = decimal.Context(prec=400)
    return decimal.localcontext(ctx)


def calstat_user(name, spec):
    cls, mro, members = calstat_USER_CLASSES[name]
    return {"c": name, "mro": mro, "m": members, "v": spec}


calstat_FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, 0.25, 1.5, 2.0, 3.0, 0.1, 0.2, 0.3, 1e-3, 1e10, 1e16, 2.0 ** 53,
                  1e308, -1e308, 1.7976931348623157e308, 5e-324, 2.2250738585072014e-308, 1e-300, 1e300]
calstat_INTS = [0, 1, -1, 2, 3, 4, 5, 7, 10, -3, 100, 2 ** 31, 2 ** 53 + 1, 2 ** 63, -2 ** 63, 2 ** 64,
                10 ** 30, 10 ** 400, -10 ** 400]


def calstat_float(rng):
    r = rng.random()
    if r < 0.45:
        return rng.choice(calstat_FLOATS)
    if r < 0.8:
        return rng.uniform(-10, 10)
    return rng.uniform(-1, 1) * 10.0 ** rng.randint(-300, 300)


def calstat_int(rng):
    return rng.choice(calstat_INTS) if rng.random() < 0.3 else rng.randint(-20, 20)


def calstat_frac(rng):
    return calstat_F(rng.randint(-30, 30), rng.randint(1, 12))


def calstat_dec(rng):
    return calstat_D(rng.randint(-2000, 2000)).scaleb(-rng.randint(0, 4))


def calstat_value_spec(rng, kind):
    if kind == "int":
        return calstat_spec(calstat_int(rng))
    if kind == "smallint":
        return calstat_spec(rng.randint(-6, 9))
    if kind == "posint":
        return calstat_spec(rng.randint(1, 30))
    if kind == "bool":
        return calstat_spec(rng.random() < 0.5)
    if kind == "float":
        return calstat_spec(calstat_float(rng))
    if kind == "unitfloat":
        return calstat_spec(rng.uniform(-3, 3))
    if kind == "posfloat":
        return calstat_spec(rng.uniform(0.001, 50))
    if kind == "frac":
        return calstat_spec(calstat_frac(rng))
    if kind == "posfrac":
        return calstat_spec(calstat_F(rng.randint(1, 30), rng.randint(1, 12)))
    if kind == "dec":
        return calstat_spec(calstat_dec(rng))
    if kind == "specialf":
        return calstat_spec(rng.choice([calstat_math.inf, -calstat_math.inf, float("nan")]))
    if kind == "speciald":
        return "d:" + rng.choice(["nan", "inf", "-inf", "snan"])
    if kind == "str":
        return "s:" + rng.choice(["red", "blue", "x"])
    if kind == "none":
        return "n:"
    if kind == "myint":
        return calstat_user("MyInt", calstat_spec(rng.randint(-9, 9)))
    if kind == "myfloat":
        return calstat_user("MyFloat", calstat_spec(rng.uniform(-9, 9)))
    if kind == "myfrac":
        return calstat_user("MyFrac", calstat_spec(calstat_frac(rng)))
    if kind == "mydec":
        return calstat_user("MyDec", calstat_spec(calstat_dec(rng)))
    if kind == "lvl":
        return calstat_user("Lvl", calstat_spec(rng.choice([1, 2, 3, 5])))
    raise KeyError(kind)


calstat_MIXES = [["smallint"], ["smallint"], ["int"], ["posint"], ["float"], ["unitfloat"], ["unitfloat"],
                 ["posfloat"], ["frac"], ["frac"], ["posfrac"], ["dec"], ["smallint", "frac"], ["smallint", "float"],
                 ["frac", "unitfloat"], ["smallint", "dec"], ["bool", "smallint"], ["bool"], ["myint"],
                 ["myint", "smallint"], ["myfloat", "unitfloat"], ["myfrac", "frac"], ["mydec", "dec"], ["lvl"],
                 ["unitfloat", "specialf"], ["dec", "speciald"], ["frac", "dec"], ["unitfloat", "dec"],
                 ["smallint", "str"], ["str"], ["none", "smallint"], ["myfloat", "myint"], ["myint", "frac"]]


def calstat_data(rng, mixes=calstat_MIXES, maxn=9):
    mix = rng.choice(mixes)
    n = rng.choice([0, 1, 2, 2, 3, 3, 4, 5, 6, 7, maxn])
    return [calstat_value_spec(rng, rng.choice(mix)) for _ in range(n)]


calstat_NUMMIX = [["smallint"], ["int"], ["posint"], ["float"], ["unitfloat"], ["unitfloat"], ["posfloat"], ["frac"],
                  ["posfrac"], ["smallint", "frac"], ["smallint", "unitfloat"], ["bool", "smallint"],
                  ["unitfloat", "specialf"]]
calstat_SIMPLE = [["smallint"], ["int"], ["float"], ["unitfloat"], ["unitfloat"], ["frac"], ["dec"],
                  ["smallint", "frac"], ["smallint", "unitfloat"], ["frac", "unitfloat"], ["bool", "smallint"],
                  ["unitfloat", "specialf"], ["str"], ["none", "smallint"], ["myint"], ["myfloat"]]
calstat_KERNELS = ["normal", "gauss", "logistic", "sigmoid", "rectangular", "uniform", "triangular", "parabolic",
                   "epanechnikov", "quartic", "biweight", "triweight", "cosine"]
calstat_ERFC_NAMES = ("erfc",)


def calstat_nd(rng):
    mu = rng.choice([0.0, 1.0, -2.5, rng.uniform(-10, 10), 1e300, 0.1])
    sigma = rng.choice([1.0, 0.5, 2.0, 0.0, rng.uniform(0.01, 10), 3.0, 1e-300])
    return [calstat_fstr(mu), calstat_fstr(sigma)]


def calstat_ndobj(l):
    return calstat_st.NormalDist(calstat_obj("f:" + l[0]), calstat_obj("f:" + l[1]))


def calstat_const(rng):
    return calstat_value_spec(rng, rng.choice(["smallint", "unitfloat", "frac", "float", "bool"]))


calstat_ONLY = os.environ.get("CALSTAT_FNS")


def calstat_add_src(rng, c, key="src", seq=False):
    """A fallible iterable for the case: a list, or one whose iteration or len() raises."""
    srcs = ["list", "list", "tuple", "fail", "listsub_iter", "listsub_fail", "badlen"]
    if not seq:
        srcs += ["iter", "gen"]
    c[key] = rng.choice(srcs)
    c["exc"] = rng.choice([["ValueError", "boom"], ["TypeError", "bad"], ["RuntimeError", "rt"],
                           ["MyValueError", "mv"], ["MyTypeError", "mt"]])


def calstat_gen_stat(rng):
    fns = ["s._exact_ratio", "s._isfinite", "s._coerce", "s._sum", "s._ss", "s._ss", "s._convert", "s._fail_neg", "s._rank", "s._rank",
           "s._integer_sqrt_of_frac_rto", "s._float_sqrt_of_frac", "s._float_sqrt_of_frac",
           "s._decimal_sqrt_of_frac", "s._mean_stdev", "s._sqrtprod",
           "s.mean", "s.mean", "s.fmean", "s.fmean", "s.fmean_it", "s.fmean_it", "s.fmean_it", "s.quantiles_it", "s._fail_neg_gen", "s.nd.setstate",
           "s._sqrtprod", "s.correlation", "s._decimal_sqrt_of_frac", "s.quantiles", "s.geometric_mean", "s.harmonic_mean", "s.harmonic_mean", "s.median", "s.median_low",
           "s.median_high", "s.median_grouped", "s.mode", "s.multimode", "s.variance", "s.variance", "s.pvariance",
           "s.stdev", "s.pstdev", "s.covariance", "s.correlation", "s.correlation", "s.linear_regression",
           "s.linear_regression", "s.quantiles", "s.quantiles", "s.kde", "s.kde", "s.kde_random", "s.kernel", "s.kernel",
           "s.nd.init", "s.nd.from_samples", "s.nd.samples", "s.nd.pdf", "s.nd.cdf", "s.nd.inv_cdf",
           "s.nd.quantiles", "s.nd.overlap", "s.nd.zscore", "s.nd.props", "s.nd.add", "s.nd.sub", "s.nd.addc",
           "s.nd.subc", "s.nd.mulc", "s.nd.divc", "s.nd.rsubc", "s.nd.pos", "s.nd.neg", "s.nd.eq", "s.nd.hash",
           "s.nd.repr", "s.nd.state", "s.nd2", "s.nd2", "s.nd2", "s.nd2"]
    if calstat_ONLY:
        fns = calstat_ONLY.split(",")
    fn = rng.choice(fns)
    c = {}
    if fn == "s._isfinite":
        c["x"] = calstat_value_spec(rng, rng.choice(["int", "float", "frac", "dec", "bool", "specialf", "speciald", "str", "none"]))
    elif fn == "s._exact_ratio":
        kind = rng.choice(["smallint", "float", "frac", "dec", "bool", "specialf", "speciald", "str", "none"])
        c["x"] = calstat_value_spec(rng, kind)
        if rng.random() < 0.1:
            c["x"] = f"a:{rng.randint(-9, 9)}/{rng.randint(1, 9)}"
    elif fn == "s._coerce":
        names = ["int", "bool", "float", "Fraction", "Decimal", "MyInt", "MyFloat", "MyFrac", "MyDec"]
        pick2 = [rng.choice(names), rng.choice(names)]
        c["T"], c["S"] = [calstat_cls_spec(n) for n in pick2]
    elif fn == "s._sum":
        c["data"] = calstat_data(rng)
    elif fn == "s._ss":
        c["data"] = calstat_data(rng)
        c["c"] = None
        if rng.random() < 0.4:
            c["c"] = calstat_value_spec(rng, rng.choice(["smallint", "frac", "unitfloat", "dec"]))
    elif fn == "s._convert":
        c["T"] = calstat_cls_spec(rng.choice(["int", "float", "Fraction", "Decimal", "MyInt", "MyFloat", "MyFrac", "Lvl"]))
        c["x"] = calstat_spec(calstat_F(rng.randint(-9, 9), rng.choice([1, 1, 2, 3])))
    elif fn == "s._fail_neg":
        c["data"] = calstat_data(rng, [["smallint"], ["frac"], ["unitfloat"]])
    elif fn == "s._rank":
        c["data"] = calstat_data(rng, [["smallint"], ["unitfloat"], ["frac"], ["smallint", "frac"],
                                       ["unitfloat", "specialf"], ["str"]], 12)
        c["reverse"] = rng.random() < 0.3
        c["ties"] = rng.choice(["average", "average", "average", "min"])
        c["start"] = calstat_spec(rng.choice([1, 0, 2, -1.5, 0.5, 1.0]))
        if rng.random() < 0.4:
            calstat_add_src(rng, c)
        if rng.random() < 0.3:
            c["keyfail"] = rng.choice([-1, 0, 1, 2, 5])
        if rng.random() < 0.1:
            c["start"] = rng.choice(["s:x", "n:", calstat_spec(calstat_dec(rng)), "i:" + str(10 ** 400)])
    elif fn == "s._integer_sqrt_of_frac_rto":
        c["n"] = rng.choice([0, 1, 2, 3, 4, 15, 16, 17, rng.randint(0, 10 ** 30), 10 ** 40])
        c["m"] = rng.choice([1, 1, 2, 3, 4, rng.randint(1, 10 ** 10)])
    elif fn == "s._float_sqrt_of_frac":
        c["n"] = rng.choice([0, 1, 2, 3, rng.randint(1, 10 ** 30), rng.randint(1, 10 ** 700), 2 ** 2100])
        c["m"] = rng.choice([1, 2, 3, rng.randint(1, 10 ** 30), rng.randint(1, 10 ** 700)])
    elif fn == "s._decimal_sqrt_of_frac":
        c["n"] = rng.choice([0, 1, 2, 3, rng.randint(1, 10 ** 30), rng.randint(1, 10 ** 60), -rng.randint(1, 100)])
        c["m"] = rng.choice([1, 2, 3, rng.randint(1, 10 ** 30)])
        if c["n"] < 0:
            c["m"] = -c["m"]
        if rng.random() < 0.3:
            # exact squares of 29-digit values: ties, and their neighbours
            k = rng.randint(10 ** 28, 10 ** 29 - 1)
            k = k - k % 10 + rng.choice([5, 5, 5, 4, 6, 0])
            scale = 10 ** rng.randint(20, 32)
            c["n"], c["m"] = k * k, scale * scale
    elif fn == "s._mean_stdev":
        c["data"] = calstat_data(rng, calstat_NUMMIX + [["dec"], ["dec", "speciald"], ["frac", "dec"], ["str"],
                                                        ["unitfloat", "dec"]])
        if rng.random() < 0.4:
            calstat_add_src(rng, c)
    elif fn == "s._sqrtprod":
        pool = [0.0, 1.0, 2.0, 1e308, 1e-308, 5e-324, 1e200, 1e-200, 3.0, calstat_math.inf, float("nan")]
        c["x"] = calstat_fstr(rng.choice(pool + [rng.uniform(0, 10)]))
        c["y"] = calstat_fstr(rng.choice(pool + [rng.uniform(0, 10)]))
        if rng.random() < 0.5:
            # products in and around the subnormal range, where only sqrt(x*y) == 0 is rescaled
            e = rng.randint(-1100, -1000)
            a = rng.randint(-600, 0)
            x = calstat_math.ldexp(rng.uniform(0.5, 1), a)
            y = calstat_math.ldexp(rng.uniform(0.5, 1), e - a)
            if rng.random() < 0.3:
                x, y = 10 * 2.0 ** -540, 10 * 2.0 ** -538
            c["x"], c["y"] = calstat_fstr(x), calstat_fstr(y)
    elif fn in ("s.mean", "s.variance", "s.pvariance", "s.stdev", "s.pstdev"):
        c["data"] = calstat_data(rng)
        if fn != "s.mean":
            c["c"] = None
            if rng.random() < 0.3:
                c["c"] = calstat_value_spec(rng, rng.choice(["smallint", "frac", "unitfloat", "dec"]))
    elif fn == "s.fmean":
        c["data"] = calstat_data(rng, calstat_NUMMIX)
        c["weights"] = None
        c["iter"] = rng.random() < 0.3
        if rng.random() < 0.5:
            n = len(c["data"]) if rng.random() < 0.9 else rng.randint(0, 4)
            c["weights"] = [calstat_value_spec(rng, rng.choice(["smallint", "unitfloat", "frac"])) for _ in range(n)]
    elif fn == "s.nd.setstate":
        c["state"] = [calstat_value_spec(rng, rng.choice(["smallint", "float", "frac", "str", "none", "dec"]))
                      for _ in range(rng.choice([0, 1, 2, 2, 2, 3, 4]))]
    elif fn == "s._fail_neg_gen":
        c["data"] = calstat_data(rng, [["smallint"], ["frac"], ["unitfloat"], ["smallint", "str"], ["unitfloat", "specialf"],
                                       ["dec", "speciald"]])
    elif fn == "s.quantiles_it":
        c["data"] = calstat_data(rng, calstat_NUMMIX + [["str"]], 8)
        c["n"] = rng.choice([1, 2, 3, 4, 5, 0, -1])
        c["method"] = rng.choice(["exclusive", "inclusive", "bogus"])
        c["src"] = rng.choice(["list", "tuple", "iter", "fail", "fail", "gen"])
        c["exc"] = rng.choice([["ValueError", "boom"], ["TypeError", "bad"], ["RuntimeError", "rt"],
                               ["MyTypeError", "mt"]])
    elif fn == "s.fmean_it":
        mix = rng.choice([["smallint"], ["int"], ["unitfloat"], ["float"], ["frac"], ["smallint", "frac"], ["bool", "smallint"],
                          ["unitfloat", "specialf"], ["str"], ["dec"]])
        c["data"] = calstat_data(rng, [mix])
        c["src"] = rng.choice(["list", "tuple", "iter", "fail", "fail", "badlen", "badlen", "gen",
                               "listsub_iter", "listsub_fail"])
        excs = [["ValueError", "boom"], ["TypeError", "bad"], ["RuntimeError", "rt"], ["MyTypeError", "mt"],
                ["MyValueError", "mv"]]
        c["exc"] = rng.choice(excs)
        c["weights"] = None
        if rng.random() < 0.5:
            n = len(c["data"]) if rng.random() < 0.8 else rng.randint(0, 5)
            c["weights"] = [calstat_value_spec(rng, rng.choice(["smallint", "smallint", "unitfloat", "frac"])) for _ in range(n)]
            if rng.random() < 0.15:
                c["weights"] = [calstat_spec(rng.choice([1, -1])) for _ in range(n)]
                c["weights"] = c["weights"][:-1] + [calstat_spec(-sum(int(x[2:]) for x in c["weights"][:-1]))] if n else []
            c["wsrc"] = rng.choice(["list", "tuple", "iter", "fail", "gen", "listsub_iter", "listsub_fail",
                                    "listsub_fail"])
            c["wexc"] = rng.choice(excs)
            if c["src"] == "badlen":
                c["src"] = "list"
    elif fn == "s.geometric_mean":
        c["data"] = calstat_data(rng, [["posint"], ["posfloat"], ["posfrac"], ["posint", "posfrac"], ["smallint"], ["unitfloat"],
                                       ["posfloat", "specialf"], ["int"], ["float"], ["none"]])
    elif fn == "s.harmonic_mean":
        mix = rng.choice([["posint"], ["posint"], ["smallint"], ["posfloat"], ["posfrac"], ["frac"], ["dec"], ["posfrac", "posint"],
                          ["float"], ["unitfloat", "specialf"], ["str"]])
        c["data"] = calstat_data(rng, [mix])
        c["weights"] = None
        if rng.random() < 0.5:
            n = len(c["data"]) if rng.random() < 0.9 else rng.randint(0, 4)
            wmix = rng.choice([["posint"], ["smallint"], ["posfrac"], ["posfloat"]])
            c["weights"] = [calstat_value_spec(rng, rng.choice(wmix)) for _ in range(n)]
    elif fn in ("s.median", "s.median_low", "s.median_high"):
        c["data"] = calstat_data(rng, calstat_SIMPLE + [["dec"], ["unitfloat", "specialf"]], 12)
    elif fn == "s.median_grouped":
        c["data"] = calstat_data(rng, [["smallint"], ["unitfloat"], ["frac"], ["smallint", "unitfloat"], ["unitfloat", "specialf"]], 12)
        c["interval"] = rng.choice(["f:1/1", "i:1", "i:2", "i:10", "f:1/2", "q:1/3", "s:abc", "n:", "f:0", "i:0",
                                    "s:2.5", "i:" + str(10 ** 400), "f:nan", "d:1/4"])
        if rng.random() < 0.2:
            c["data"] = calstat_data(rng, [["str"], ["smallint", "str"], ["dec", "speciald"], ["frac", "dec"]], 8)
        if rng.random() < 0.4:
            calstat_add_src(rng, c)
    elif fn in ("s.mode", "s.multimode"):
        c["data"] = calstat_data(rng, [["smallint"], ["bool", "smallint"], ["str"], ["smallint", "frac"], ["smallint", "str"]], 14)
        if rng.random() < 0.5:
            c["data"] = [calstat_value_spec(rng, "bool") if rng.random() < 0.5 else calstat_spec(rng.randint(0, 3))
                         for _ in range(rng.randint(0, 10))]
    elif fn in ("s.covariance", "s.correlation", "s.linear_regression"):
        mix = rng.choice([["smallint"], ["unitfloat"], ["posfloat"], ["frac"], ["smallint", "unitfloat"], ["float"], ["int"],
                          ["unitfloat", "specialf"], ["dec"]])
        c["x"] = calstat_data(rng, [mix])
        n = len(c["x"]) if rng.random() < 0.93 else rng.randint(0, 5)
        c["y"] = [calstat_value_spec(rng, rng.choice(mix)) for _ in range(n)]
        if rng.random() < 0.2 and c["x"]:
            c["x"] = [c["x"][0]] * len(c["x"])
        if fn in ("s.correlation", "s.covariance", "s.linear_regression") and rng.random() < 0.15:
            # exactly proportional data whose sums of squares are normal but whose product underflows
            k = rng.randint(2, 6)
            ex, ey = rng.randint(-400, -200), rng.randint(-400, -200)
            base = [rng.randint(-9, 9) for _ in range(k)]
            c["x"] = [calstat_spec(calstat_math.ldexp(b, ex)) for b in base]
            c["y"] = [calstat_spec(calstat_math.ldexp(b * rng.choice([1, 2, 3, -1]), ey)) for b in base]
        if fn == "s.correlation":
            c["method"] = rng.choice(["linear", "linear", "ranked", "ranked", "bogus"])
        if fn == "s.linear_regression":
            c["proportional"] = rng.random() < 0.4
        if fn == "s.covariance":
            if rng.random() < 0.1:
                c["x"] = [calstat_value_spec(rng, rng.choice(["str", "dec", "none", "frac", "smallint"])) for _ in c["x"]]
            if rng.random() < 0.4:
                calstat_add_src(rng, c, "xsrc", True)
            if rng.random() < 0.4:
                calstat_add_src(rng, c, "ysrc", True)
    elif fn == "s.quantiles":
        c["data"] = calstat_data(rng, calstat_NUMMIX + [["str"], ["dec"]], 12)
        c["n"] = rng.choice([1, 2, 3, 4, 4, 5, 7, 10, 20, 0, -1])
        c["method"] = rng.choice(["exclusive", "exclusive", "inclusive", "inclusive", "bogus"])
        if rng.random() < 0.2:
            v = calstat_spec(rng.choice([0.1, 0.3, 0.7, 1 / 3, 1e300, rng.uniform(-5, 5)]))
            c["data"] = [v] * rng.randint(1, 6)
    elif fn in ("s.kde", "s.kde_random"):
        if fn == "s.kde":
            mix = rng.choice([["smallint"], ["unitfloat"], ["smallint", "unitfloat"], ["frac"], ["unitfloat", "str"],
                              ["smallint", "dec"], ["smallint", "frac"], ["unitfloat", "speciald"], ["bool", "smallint"]])
        else:
            mix = rng.choice([["smallint"], ["unitfloat"], ["smallint", "unitfloat"], ["frac"], ["unitfloat", "frac"]])
        c["data"] = calstat_data(rng, [mix])
        hs = [1, 1.5, 0.5, 2, 0, -1, 0.25, 3.0, True, float("nan")]
        c["h"] = calstat_spec(rng.choice(hs + [calstat_F(1, 2), calstat_F(-1, 3)] + ([calstat_F(3, 1), calstat_D(1), calstat_D("0.5")]
                                                                               if fn == "s.kde" else [])))
        if rng.random() < 0.1:
            c["h"] = rng.choice(["s:x", "n:", "i:1" + "0" * 5000, "i:-1" + "0" * 5000, "d:nan",
                                 calstat_spec(calstat_D(2)), calstat_spec(-0.0), calstat_spec(float("inf"))])
        c["kernel"] = rng.choice(calstat_KERNELS + ["bogus"])
        states = [list(c["data"])]
        for _ in range(2):
            st2 = list(states[-1])
            r = rng.random()
            if r < 0.15:
                st2.append(calstat_spec(rng.randint(-3, 3)))
            elif r < 0.2 and st2:
                st2.pop()
            elif r < 0.23:
                st2 = []
            elif r < 0.26 and fn == "s.kde":
                st2.append("s:x")
            elif r < 0.32 and fn == "s.kde":
                st2.append(rng.choice([calstat_spec(calstat_dec(rng)), calstat_spec(calstat_frac(rng)), "d:nan"]))
            states.append(st2)
        ncalls = rng.randint(0, 3)
        if fn == "s.kde":
            c["cumulative"] = rng.random() < 0.5
            xs = [0, 1, -1, 0.5, rng.uniform(-6, 6), rng.uniform(-6, 6), 100.0, -100.0, float("nan"), 2]
            xs_exotic = [calstat_frac(rng), calstat_F(1, 3), calstat_dec(rng), calstat_dec(rng), calstat_D("NaN"),
                         calstat_D("sNaN"), calstat_D("Infinity"), calstat_D("-Infinity"), calstat_D(0), 10 ** 400,
                         True, float("inf")]
            c["calls"] = [[rng.choice(states), calstat_spec(rng.choice(xs if rng.random() < 0.6 else xs_exotic))]
                          for _ in range(ncalls)]
            if rng.random() < 0.05:
                c["calls"].append([states[0], "s:x"])
        else:
            c["calls"] = [rng.choice(states) for _ in range(ncalls)]
            c["seed"] = rng.choice([rng.randint(0, 10 ** 6), "abc", 2.5, -7, rng.randint(0, 10 ** 30)])
            if rng.random() < 0.05:
                c["seed"] = [1]
            c["events"], c["seederr"] = calstat_record_rand(c)
    elif fn == "s.kernel":
        c["kernel"] = rng.choice(calstat_KERNELS)
        c["which"] = rng.choice(["pdf", "cdf", "invcdf"])
        if c["which"] == "invcdf":
            c["t"] = calstat_fstr(rng.choice([0.5, 0.25, 0.75, 0.1, 0.9, 1e-3, 0.999, 0.0106, 0.499, rng.uniform(0.0001, 0.9999)]))
        else:
            c["t"] = calstat_fstr(rng.choice([0.0, -0.0, 1.0, -1.0, 0.5, -0.5, rng.uniform(-1, 1), rng.uniform(-1, 1)]))
    elif fn == "s.nd2":
        c["X"] = calstat_nd2(rng)
        op = rng.choice(["add", "sub", "mul", "div", "cdf", "zscore", "inv_cdf", "quantiles", "samples",
                         "overlap", "variance", "repr", "init", "pyinv"])
        c["op"] = op
        if op in ("add", "sub", "mul", "div", "overlap"):
            if rng.random() < 0.4:
                c["o"] = {"nd": calstat_nd2(rng)}
            else:
                c["o"] = {"v": rng.choice([calstat_const(rng), calstat_const(rng), "s:x", "n:", "i:0",
                                           "i:" + str(10 ** 400), calstat_spec(0.0), calstat_spec(-0.0),
                                           calstat_spec(calstat_dec(rng)), calstat_spec(float("nan")), calstat_spec(-2.5)])}
        elif op in ("cdf", "zscore"):
            c["x"] = rng.choice([calstat_const(rng), calstat_spec(rng.uniform(-6, 6)), "s:x", "n:",
                                 "i:" + str(10 ** 400), calstat_spec(calstat_dec(rng)), calstat_spec(float("inf"))])
        elif op == "inv_cdf":
            c["x"] = rng.choice([calstat_spec(rng.random()), calstat_spec(0.5), calstat_spec(0.0), calstat_spec(1.0),
                                 calstat_spec(float("nan")), "s:x", "n:", calstat_spec(calstat_dec(rng)), calstat_const(rng),
                                 calstat_spec(calstat_F(1, 3)), "i:" + str(10 ** 400), calstat_spec(1e-300)])
        elif op == "quantiles":
            c["x"] = rng.choice([calstat_spec(rng.randint(-1, 12)), calstat_spec(2.0), "s:x", "b:1"])
        elif op == "samples":
            c["x"] = rng.choice([calstat_spec(rng.randint(-1, 4)), calstat_spec(2.0), "i:" + str(2 ** 63),
                                 "i:" + str(-2 ** 63), "i:" + str(-2 ** 63 - 1), "i:" + str(10 ** 30),
                                 calstat_spec(calstat_F(3, 1)), calstat_spec(calstat_dec(rng)), "s:2"])
            c["seed"] = rng.randint(0, 10 ** 6)
            if rng.random() < 0.3:
                c["seedv"] = rng.choice(["s:abc", calstat_spec(2.5), "q:1/3", calstat_spec(calstat_dec(rng)),
                                         "b:1", "i:" + str(c["seed"])])
            sd = calstat_obj(c["seedv"]) if "seedv" in c else c["seed"]
            try:
                r2 = calstat_random.Random(sd)
                c["us"] = [calstat_fstr(r2.random()) for _ in range(5)]
            except TypeError:
                c["us"] = []
        elif op == "init":
            c["mu"] = rng.choice([calstat_const(rng), "s:x", "n:", "i:" + str(10 ** 400), calstat_spec(calstat_dec(rng))])
            c["sigma"] = rng.choice([calstat_const(rng), calstat_const(rng), "s:x", "n:", calstat_spec(calstat_dec(rng)),
                                     calstat_spec(float("nan")), calstat_spec(-1.5), "i:" + str(10 ** 400)])
        elif op == "pyinv":
            p = rng.choice([rng.random(), 0.5, 0.025, 0.975, 1e-10, 1 - 1e-10, 1e-300, rng.uniform(0.07, 0.93),
                            rng.uniform(0.0, 0.07), 1e-12])
            c["pms"] = [calstat_fstr(p), calstat_fstr(rng.uniform(-5, 5)), calstat_fstr(rng.uniform(0.1, 5))]
    elif fn == "s.nd.init":
        c["mu"] = rng.choice([calstat_const(rng), "s:x", "n:", "i:" + str(10 ** 400)])
        c["sigma"] = rng.choice([calstat_const(rng), calstat_const(rng), "s:x"])
    elif fn == "s.nd.from_samples":
        c["data"] = calstat_data(rng, calstat_NUMMIX)
    elif fn == "s.nd.samples":
        c["X"] = calstat_nd(rng)
        c["seed"] = rng.randint(0, 10 ** 6)
        r2 = calstat_random.Random(c["seed"])
        c["us"] = [calstat_fstr(r2.random()) for _ in range(rng.randint(0, 3))]
    elif fn in ("s.nd.pdf", "s.nd.cdf", "s.nd.zscore"):
        c["X"] = calstat_nd(rng)
        c["x"] = calstat_spec(rng.choice([0, 1, -1, 0.5, rng.uniform(-6, 6), calstat_F(1, 3), 2.5]))
    elif fn == "s.nd.inv_cdf":
        c["X"] = calstat_nd(rng)
        c["x"] = calstat_spec(rng.choice([0.5, 0.0, 1.0, -1, 2, 0.1, 0.9, rng.random(), rng.random(), 1e-10, 1 - 1e-10, 1e-300]))
    elif fn == "s.nd.quantiles":
        c["X"] = calstat_nd(rng)
        c["n"] = rng.choice([0, 1, 2, 3, 4, 10])
    elif fn in ("s.nd.overlap", "s.nd.add", "s.nd.sub", "s.nd.eq"):
        c["X"] = calstat_nd(rng)
        c["Y"] = c["X"] if rng.random() < 0.15 else calstat_nd(rng)
    elif fn in ("s.nd.addc", "s.nd.subc", "s.nd.mulc", "s.nd.divc", "s.nd.rsubc"):
        c["X"] = calstat_nd(rng)
        c["x"] = rng.choice([calstat_const(rng), calstat_const(rng), "s:x", "i:0", "i:" + str(10 ** 400)])
    elif fn == "s.nd.repr":
        c["X"] = calstat_nd(rng)
        if rng.random() < 0.4:
            c["cls"] = rng.choice(["Sub", "MyNormal", "N2"])
    else:
        c["X"] = calstat_nd(rng)
    c["fn"] = "calstat." + fn
    c["dec"] = calstat_DECIMPL
    if fn in ("s.kde", "s.kernel", "s.nd.cdf", "s.nd.overlap", "s.nd2"):
        c["erfc"] = calstat_record_erfc(c, fn)
    return c


def calstat_cls_spec(name):
    if name in calstat_USER_CLASSES:
        return {"c": name, "mro": calstat_USER_CLASSES[name][1], "m": calstat_USER_CLASSES[name][2]}
    return {"c": name, "mro": {"bool": ["bool", "int"]}.get(name, [name])}


calstat_BUILTIN = {"int": int, "bool": bool, "float": float, "Fraction": calstat_F, "Decimal": calstat_D}


def calstat_cls(spec):
    n = spec["c"]
    return calstat_USER_CLASSES[n][0] if n in calstat_USER_CLASSES else calstat_BUILTIN[n]


def calstat_record_erfc(c, fn):
    table = []
    real = calstat_math.erfc

    def rec(x):
        r = real(x)
        table.append([calstat_fstr(x), calstat_fstr(r)])
        return r
    calstat_st.erfc = rec
    try:
        py_result(lambda: calstat_stat_call(c, fn[2:]))
    finally:
        calstat_st.erfc = real
    return table


def calstat_L(k):
    return [calstat_obj(s) for s in k]


class calstat_MyTypeError(TypeError):
    pass


class calstat_MyValueError(ValueError):
    pass


calstat_MyTypeError.__name__ = "MyTypeError"
calstat_MyValueError.__name__ = "MyValueError"
calstat_EXC = {"ValueError": ValueError, "TypeError": TypeError, "RuntimeError": RuntimeError,
               "MyTypeError": calstat_MyTypeError, "MyValueError": calstat_MyValueError}


def calstat_exc(spec):
    return calstat_EXC[spec[0]](spec[1])


class calstat_FailIter:
    """An iterator (no `__len__`) that yields `items` and then raises `exc` from `__next__`."""

    def __init__(self, items, exc):
        self.items = list(items)
        self.exc = exc

    def __iter__(self):
        return self

    def __next__(self):
        if self.items:
            return self.items.pop(0)
        raise self.exc


class calstat_BadLen:
    """An iterable whose `__len__` raises `exc`."""

    def __init__(self, items, exc):
        self.items = list(items)
        self.exc = exc

    def __len__(self):
        raise self.exc

    def __iter__(self):
        return iter(self.items)


def calstat_gen_stop(items):
    """A generator whose body lets a StopIteration escape: PEP 479 turns it into RuntimeError."""
    yield from items
    raise StopIteration


class calstat_ListIterErr(list):
    """A list subclass whose `__iter__` raises."""

    def __iter__(self):
        raise self.exc


class calstat_ListFail(list):
    """A list subclass whose iterator raises after the items."""

    def __iter__(self):
        return calstat_FailIter(list.__iter__(self), self.exc)


def calstat_src(items, src, exc):
    if src in ("listsub_iter", "listsub_fail"):
        obj = (calstat_ListIterErr if src == "listsub_iter" else calstat_ListFail)(items)
        obj.exc = calstat_exc(exc)
        return obj
    if src == "list":
        return list(items)
    if src == "tuple":
        return tuple(items)
    if src == "iter":
        return iter(items)
    if src == "fail":
        return calstat_FailIter(items, calstat_exc(exc))
    if src == "badlen":
        return calstat_BadLen(items, calstat_exc(exc))
    if src == "gen":
        return calstat_gen_stop(items)
    raise KeyError(src)


class calstat_Script:
    """What `_random.Random(seed)` is replaced by in `kde_random`: scripted draws."""

    def __init__(self, draws, data):
        self.draws = list(draws)
        self.data = data
        self.cur = None

    def choice(self, data):
        self.cur = self.draws.pop(0)
        return data[self.cur[0]]

    def random(self):
        return calstat_obj("f:" + self.cur[1])


class calstat_RandRec(calstat_random.Random):
    """random.Random that logs what getrandbits() and random() return."""

    def __init__(self, seed, log):
        self.log = log
        super().__init__(seed)

    def getrandbits(self, k):
        r = super().getrandbits(k)
        self.log.append(["g", str(r)])
        return r

    def random(self):
        r = super().random()
        self.log.append(["r", calstat_fstr(r)])
        return r


def calstat_seed(s):
    return s


def calstat_doc(f, h):
    if isinstance(h, (calstat_D, calstat_enum.Enum)):
        return None
    return f.__doc__


def calstat_record_rand(c):
    """The draws a kde_random case makes, and the TypeError of a bad seed."""
    log = []
    try:
        calstat_RandRec(calstat_seed(c["seed"]), [])
        err = None
    except TypeError as e:
        err = str(e)
    st = calstat_st
    saved = st._random
    st._random = calstat_types.SimpleNamespace(Random=lambda seed: calstat_RandRec(seed, log))
    try:
        d = calstat_L(c["data"])
        f = st.kde_random(d, calstat_obj(c["h"]), c["kernel"], seed=c["seed"])
        for ds in c["calls"]:
            d[:] = calstat_L(ds)
            try:
                f()
            except Exception:
                pass
    except Exception:
        pass
    finally:
        st._random = saved
    return log, err


def calstat_nds(c):
    return calstat_ndobj(c["X"])


def calstat_ndpair(n):
    return [calstat_fstr(n.mean), calstat_fstr(n.stdev)]


def calstat_nd2(rng):
    """[class name, mu, sigma] of an instance; sigma may be negative (set through __setstate__)."""
    cls = rng.choice(["NormalDist", "NormalDist", "Sub", "N2"])
    if rng.random() < 0.15:
        # names past the %.50s / %.100s cuts of the C TypeErrors, multibyte at the cut
        cls = rng.choice(["\u00e9" * 30, "A" * 60, "A" * 49 + "\u00e9", "\u00e9" * 60, "A" * 99 + "\u00e9",
                          "\u00e9" * 120])
    mu = rng.choice([0.0, 1.0, -2.5, rng.uniform(-10, 10), 1e300, 0.1, -0.0, float("nan"), float("inf")])
    sigma = rng.choice([1.0, 0.5, 2.0, 0.0, rng.uniform(0.01, 10), 3.0, 1e-300, -1.0, -0.0, float("nan"),
                        float("inf"), 1e-160])
    return [cls, calstat_fstr(mu), calstat_fstr(sigma)]


calstat_ND_SUBS = {}


def calstat_nd2obj(l):
    st = calstat_st
    if l[0] == "NormalDist":
        cls = st.NormalDist
    else:
        cls = calstat_ND_SUBS.get(l[0])
        if cls is None:
            cls = calstat_ND_SUBS[l[0]] = type(l[0], (st.NormalDist,), {"__slots__": ()})
    X = cls.__new__(cls)
    X.__setstate__((float(calstat_obj("f:" + l[1])), float(calstat_obj("f:" + l[2]))))
    return X


def calstat_nd2enc(r):
    mu, sigma = r.__getstate__()
    return [type(r).__name__, calstat_fstr(mu), calstat_fstr(sigma)]


calstat_PYSTAT = None


def calstat_pystat():
    """statistics with the pure-Python _normal_dist_inv_cdf (the C import blocked)."""
    global calstat_PYSTAT
    if calstat_PYSTAT is None:
        import importlib.util
        saved = calstat_sys.modules.get("_statistics", "missing")
        calstat_sys.modules["_statistics"] = None
        try:
            spec = importlib.util.spec_from_file_location("calstat_pystatistics", calstat_st.__file__)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
        finally:
            if saved == "missing":
                del calstat_sys.modules["_statistics"]
            else:
                calstat_sys.modules["_statistics"] = saved
        calstat_PYSTAT = mod
    return calstat_PYSTAT


def calstat_nd2_call(c):
    st = calstat_st
    X = calstat_nd2obj(c["X"])
    op = c["op"]
    if op in ("add", "sub", "mul", "div", "overlap"):
        o = c["o"]
        y = calstat_nd2obj(o["nd"]) if "nd" in o else calstat_obj(o["v"])
        if op == "overlap":
            return calstat_fstr(X.overlap(y))
        meth = {"add": X.__add__, "sub": X.__sub__, "mul": X.__mul__, "div": X.__truediv__}[op]
        r = meth(y)
        if r is NotImplemented:
            raise TypeError("NotImplemented")
        return calstat_nd2enc(r)
    if op in ("cdf", "zscore", "inv_cdf"):
        return calstat_fstr(getattr(X, op)(calstat_obj(c["x"])))
    if op == "quantiles":
        return [calstat_fstr(v) for v in X.quantiles(calstat_obj(c["x"]))]
    if op == "samples":
        sd = calstat_obj(c["seedv"]) if "seedv" in c else c["seed"]
        return [calstat_fstr(v) for v in X.samples(calstat_obj(c["x"]), seed=sd)]
    if op == "variance":
        return calstat_fstr(X.variance)
    if op == "repr":
        return repr(X)
    if op == "init":
        return calstat_ndpair(st.NormalDist(calstat_obj(c["mu"]), calstat_obj(c["sigma"])))
    if op == "pyinv":
        p, mu, sigma = (float(calstat_obj("f:" + v)) for v in c["pms"])
        return calstat_fstr(calstat_pystat()._normal_dist_inv_cdf(p, mu, sigma))
    raise KeyError(op)


def calstat_stat_call(c, fn):
    st = calstat_st
    if fn == "_exact_ratio":
        r = st._exact_ratio(calstat_obj(c["x"]))
        return [r[0], r[1]] if r[1] is not None else [calstat_res(r[0]), None]
    if fn == "_isfinite":
        return bool(st._isfinite(calstat_obj(c["x"])))
    if fn == "_coerce":
        return st._coerce(calstat_cls(c["T"]), calstat_cls(c["S"])).__name__
    if fn == "_sum":
        T, total, n = st._sum(calstat_L(c["data"]))
        return [T.__name__, calstat_res(total), n]
    if fn == "_ss":
        d = calstat_L(c["data"])
        T, ss, cc, n = st._ss(d, None if c["c"] is None else calstat_obj(c["c"]))
        return [T.__name__, calstat_res(ss), calstat_res(cc), n]
    if fn == "_convert":
        return calstat_res(st._convert(calstat_obj(c["x"]), calstat_cls(c["T"])))
    if fn == "_fail_neg":
        return [calstat_res(x) for x in st._fail_neg(calstat_L(c["data"]))]
    if fn == "_rank":
        kw = {}
        if "keyfail" in c:
            calls = [0]

            def key(x):
                calls[0] += 1
                if calls[0] - 1 == c["keyfail"]:
                    raise ValueError("key")
                return x
            kw["key"] = key
        data = calstat_src(calstat_L(c["data"]), c.get("src", "list"), c.get("exc"))
        r = st._rank(data, reverse=c["reverse"], ties=c["ties"], start=calstat_obj(c["start"]), **kw)
        return [calstat_res(x) for x in r]
    if fn == "_integer_sqrt_of_frac_rto":
        return st._integer_sqrt_of_frac_rto(c["n"], c["m"])
    if fn == "_float_sqrt_of_frac":
        return calstat_fstr(st._float_sqrt_of_frac(c["n"], c["m"]))
    if fn == "_decimal_sqrt_of_frac":
        return calstat_res(st._decimal_sqrt_of_frac(c["n"], c["m"]))
    if fn == "_mean_stdev":
        a, b = st._mean_stdev(calstat_src(calstat_L(c["data"]), c.get("src", "list"), c.get("exc")))
        return [calstat_fstr(a), calstat_fstr(b)]
    if fn == "_sqrtprod":
        return calstat_fstr(st._sqrtprod(calstat_obj("f:" + c["x"]), calstat_obj("f:" + c["y"])))
    if fn == "mean":
        return calstat_res(st.mean(calstat_L(c["data"])))
    if fn == "fmean":
        w = c["weights"]
        d = calstat_L(c["data"])
        return calstat_res(st.fmean(iter(d) if c["iter"] else d, None if w is None else calstat_L(w)))
    if fn == "nd.setstate":
        Z = st.NormalDist()
        Z.__setstate__(tuple(calstat_L(c["state"])))
        return [calstat_res(Z._mu), calstat_res(Z._sigma)]
    if fn == "_fail_neg_gen":
        out = []
        try:
            for v in st._fail_neg(calstat_L(c["data"])):
                out.append(calstat_res(v))
            end = None
        except Exception as e:
            end = type(e).__name__
        return [out, end]
    if fn == "quantiles_it":
        d = calstat_src(calstat_L(c["data"]), c["src"], c.get("exc"))
        return [calstat_res(x) for x in st.quantiles(d, n=c["n"], method=c["method"])]
    if fn == "fmean_it":
        d = calstat_src(calstat_L(c["data"]), c["src"], c.get("exc"))
        w = None
        if c["weights"] is not None:
            w = calstat_src(calstat_L(c["weights"]), c["wsrc"], c.get("wexc"))
        return calstat_res(st.fmean(d, w))
    if fn == "geometric_mean":
        return calstat_fstr(st.geometric_mean(calstat_L(c["data"])))
    if fn == "harmonic_mean":
        w = c["weights"]
        return calstat_res(st.harmonic_mean(calstat_L(c["data"]), None if w is None else calstat_L(w)))
    if fn in ("median", "median_low", "median_high", "mode"):
        return calstat_res(getattr(st, fn)(calstat_L(c["data"])))
    if fn == "median_grouped":
        d = calstat_src(calstat_L(c["data"]), c.get("src", "list"), c.get("exc"))
        return calstat_fstr(st.median_grouped(d, calstat_obj(c["interval"])))
    if fn == "multimode":
        return [calstat_res(x) for x in st.multimode(calstat_L(c["data"]))]
    if fn in ("variance", "pvariance", "stdev", "pstdev"):
        return calstat_res(getattr(st, fn)(calstat_L(c["data"]), None if c["c"] is None else calstat_obj(c["c"])))
    if fn == "covariance":
        x = calstat_src(calstat_L(c["x"]), c.get("xsrc", "list"), c.get("exc"))
        y = calstat_src(calstat_L(c["y"]), c.get("ysrc", "list"), c.get("exc"))
        return calstat_res(st.covariance(x, y))
    if fn == "correlation":
        return calstat_res(st.correlation(calstat_L(c["x"]), calstat_L(c["y"]), method=c["method"]))
    if fn == "linear_regression":
        r = st.linear_regression(calstat_L(c["x"]), calstat_L(c["y"]), proportional=c["proportional"])
        return [calstat_res(r.slope), calstat_res(r.intercept)]
    if fn == "quantiles":
        return [calstat_res(x) for x in st.quantiles(calstat_L(c["data"]), n=c["n"], method=c["method"])]
    if fn == "kde":
        d = calstat_L(c["data"])
        h = calstat_obj(c["h"])
        f = st.kde(d, h, c["kernel"], cumulative=c["cumulative"])
        out = []
        for ds, x in c["calls"]:
            d[:] = calstat_L(ds)
            out.append(py_result(lambda: calstat_res(f(calstat_obj(x)))))
        return [calstat_doc(f, h), out]
    if fn == "kde_random":
        log = []
        saved = st._random
        st._random = calstat_types.SimpleNamespace(Random=lambda seed: calstat_RandRec(seed, log))
        try:
            d = calstat_L(c["data"])
            h = calstat_obj(c["h"])
            f = st.kde_random(d, h, c["kernel"], seed=calstat_seed(c["seed"]))
            out = []
            for ds in c["calls"]:
                d[:] = calstat_L(ds)
                out.append(py_result(lambda: calstat_res(f())))
            return [calstat_doc(f, h), out]
        finally:
            st._random = saved
    if fn == "kernel":
        return calstat_fstr(st._kernel_specs[c["kernel"]][c["which"]](calstat_obj("f:" + c["t"])))
    if fn == "nd2":
        return calstat_nd2_call(c)
    if fn == "nd.init":
        return calstat_ndpair(st.NormalDist(calstat_obj(c["mu"]), calstat_obj(c["sigma"])))
    if fn == "nd.from_samples":
        return calstat_ndpair(st.NormalDist.from_samples(calstat_L(c["data"])))
    if fn == "nd.samples":
        return [calstat_fstr(x) for x in calstat_nds(c).samples(len(c["us"]), seed=c["seed"])]
    if fn in ("nd.pdf", "nd.cdf", "nd.zscore"):
        return calstat_res(getattr(calstat_nds(c), fn[3:])(calstat_obj(c["x"])))
    if fn == "nd.inv_cdf":
        return calstat_fstr(calstat_nds(c).inv_cdf(calstat_obj(c["x"])))
    if fn == "nd.quantiles":
        return [calstat_fstr(x) for x in calstat_nds(c).quantiles(c["n"])]
    if fn == "nd.overlap":
        return calstat_fstr(calstat_nds(c).overlap(calstat_ndobj(c["Y"])))
    if fn == "nd.props":
        X = calstat_nds(c)
        return [calstat_fstr(v) for v in (X.mean, X.median, X.mode, X.stdev, X.variance)]
    if fn == "nd.add":
        return calstat_ndpair(calstat_nds(c) + calstat_ndobj(c["Y"]))
    if fn == "nd.sub":
        return calstat_ndpair(calstat_nds(c) - calstat_ndobj(c["Y"]))
    if fn == "nd.addc":
        v = calstat_obj(c["x"])
        return calstat_ndpair(calstat_nds(c) + v)
    if fn == "nd.subc":
        return calstat_ndpair(calstat_nds(c) - calstat_obj(c["x"]))
    if fn == "nd.mulc":
        return calstat_ndpair(calstat_nds(c) * calstat_obj(c["x"]))
    if fn == "nd.divc":
        return calstat_ndpair(calstat_nds(c) / calstat_obj(c["x"]))
    if fn == "nd.rsubc":
        return calstat_ndpair(calstat_obj(c["x"]) - calstat_nds(c))
    if fn == "nd.pos":
        return calstat_ndpair(+calstat_nds(c))
    if fn == "nd.neg":
        return calstat_ndpair(-calstat_nds(c))
    if fn == "nd.eq":
        return calstat_nds(c) == calstat_ndobj(c["Y"])
    if fn == "nd.hash":
        X = calstat_nds(c)
        return hash(X)
    if fn == "nd.repr" and c.get("cls"):
        sub = type(c["cls"], (st.NormalDist,), {"__slots__": ()})
        X = calstat_nds(c)
        return repr(sub(X.mean, X.stdev))
    if fn == "nd.repr":
        return repr(calstat_nds(c))
    if fn == "nd.state":
        X = calstat_nds(c)
        s = X.__getstate__()
        Y = st.NormalDist()
        Y.__setstate__(s)
        return [calstat_fstr(s[0]), calstat_fstr(s[1]), calstat_ndpair(Y)]
    raise KeyError(fn)


def calstat_run_stat(c):
    fn = c["fn"].split(".", 2)[2]
    real = calstat_math.erfc
    table = c.get("erfc")
    return py_result(lambda: calstat_stat_call(c, fn))

def calstat_gen(rng):
    if rng.random() < calstat_CAL_SHARE:
        return calstat_gen_cal(rng)
    return calstat_gen_stat(rng)


def calstat_run(c):
    if c["fn"].startswith("calstat.s."):
        return calstat_run_stat(c)
    return calstat_run_cal(c)


calstat_CAL_SHARE = float(os.environ.get("CALSTAT_CAL_SHARE", "0.25"))
# ====== END AREA calstat ======

# ====== BEGIN AREA rand (Lib/random.py, Modules/_randommodule.c) ======
# Everything for this area stays between these two markers; prefix top-level names with rand_.
import _random as rand_c  # noqa: E402
import corelibs_rand_obj as rand_obj_cases  # noqa: E402
import contextlib as rand_contextlib  # noqa: E402
import io as rand_io  # noqa: E402
import math as rand_math  # noqa: E402
import operator as rand_operator  # noqa: E402
import os as rand_os  # noqa: E402
import pickle as rand_pickle  # noqa: E402
import random as rand_random  # noqa: E402
import struct as rand_struct  # noqa: E402
import warnings as rand_warnings  # noqa: E402

rand_NAN_BITS = 0x7ff8000000000000


def rand_ienc(n):
    """JSON cannot carry ints past the 4300-digit limit: those cross as hex strings."""
    return n if abs(n) < 10**4000 else {"x": hex(n)}


def rand_idec(v):
    return int(v["x"], 16) if isinstance(v, dict) else v


def rand_bits(x):
    if x != x:
        return rand_NAN_BITS
    return rand_struct.unpack('<Q', rand_struct.pack('<d', x))[0]


def rand_float(b):
    return rand_struct.unpack('<d', rand_struct.pack('<Q', b))[0]


def rand_optf(b):
    return None if b is None else rand_float(b)


class rand_Sub(rand_random.Random):
    """Overrides random() only, so __init_subclass__ picks _randbelow_without_getrandbits."""

    def random(self):
        return super().random()


class rand_I(int):
    """An int subclass whose __abs__ must not be called (bpo-31478)."""

    def __abs__(self):
        raise RuntimeError("called")


class rand_H:
    def __init__(self, h):
        self.h = h

    def __hash__(self):
        return self.h


class rand_BadMod:
    """__mod__ raises ValueError, the only way into Lib/random.py:194."""

    def __mod__(self, other):
        raise ValueError("no")


def rand_mk(case):
    cls = rand_Sub if case.get("sub") else rand_random.Random
    r = cls(rand_idec(case.get("seed", 0)))
    for _ in range(case.get("burn", 0)):
        rand_c.Random.getrandbits(r, 32)
    return r


def rand_fp(r):
    st = rand_c.Random.getstate(r)
    return [st[624], st[0], st[311], st[623], rand_c.Random.getrandbits(r, 32)]


def rand_py(thunk):
    res = py_result(thunk)
    if "exc" in res:
        m = res["msg"]
        if res["exc"] == "ValueError" and (m.startswith("expected ") or m == "math domain error"):
            res["msg"] = "~domain"
        if res["exc"] == "UnicodeEncodeError":
            res["msg"] = "~surrogate"
    return res


def rand_wrap(res, r):
    return {"ok": {"r": res, "fp": rand_fp(r)}}


def rand_obj(ty):
    return {"float": 1.5, "NoneType": None, "str": "a", "bytes": b"x", "list": [1], "BadMod": rand_BadMod()}[ty]


def rand_arg(d):
    if "i" in d:
        return rand_idec(d["i"])
    if "b" in d:
        return d["b"]
    if "fl" in d:
        return rand_float(d["fl"])
    return rand_obj(d["o"])


def rand_elems(xs):
    return [rand_obj(x) if isinstance(x, str) else x for x in xs]


def rand_num(d):
    return rand_float(d["f"]) if "f" in d else rand_idec(d["i"])


def rand_call(case, thunk):
    r = rand_mk(case)
    return rand_wrap(rand_py(lambda: thunk(r)), r)


def rand_f(case, name, *keys):
    args = [rand_float(case[k]) for k in keys]
    return rand_call(case, lambda r: rand_bits(getattr(r, name)(*args)))


def rand_stub(r):
    real = rand_os.urandom

    def stub(n):
        if not isinstance(n, int) or n < 0 or n >= 2**20:
            return real(n)
        return bytes(rand_c.Random.getrandbits(r, 32) >> 24 for _ in range(n))
    return stub


def rand_sys(case, thunk):
    r = rand_mk(case)
    sr = rand_random.SystemRandom()
    saved = rand_random._urandom
    rand_random._urandom = rand_stub(r)
    try:
        res = rand_py(lambda: thunk(sr))
    finally:
        rand_random._urandom = saved
    return rand_wrap(res, r)


def rand_carg(case):
    k = case["kind"]
    if k == "int":
        return rand_idec(case["n"])
    if k == "intsub":
        return rand_I(rand_idec(case["n"]))
    if k == "hash":
        return rand_H(case["h"])
    return [1]


def rand_seedobj(case):
    k = case["kind"]
    if k == "none":
        return None
    if k == "int":
        return rand_idec(case["n"])
    if k == "intsub":
        return case["obj_bool"] if "obj_bool" in case else rand_I(rand_idec(case["n"]))
    if k == "float":
        return rand_float(case["x"])
    if k == "str":
        return ''.join(map(chr, case["b"]))
    if k == "bytes":
        return bytes(case["b"])
    if k == "bytearray":
        return bytearray(case["b"])
    return (1, 2)


def rand_h_cseed(c):
    r = rand_mk(c)
    return rand_wrap(rand_py(lambda: rand_c.Random.seed(r, rand_carg(c))), r)


def rand_h_cinit(c):
    r = rand_mk(c)
    res = {"ok": None}
    try:
        o = rand_c.Random(rand_carg(c))
    except Exception as e:
        res = {"exc": type(e).__name__, "msg": str(e)}
        o = r
    return rand_wrap(res, o)


def rand_h_getstate(c):
    r = rand_mk(c)
    acc = 0
    for i, x in enumerate(rand_c.Random.getstate(r)):
        acc = (acc + x * (i + 1)) % (2**61 - 1)
    return rand_wrap({"ok": acc}, r)


def rand_h_csetstate(c):
    r = rand_mk(c)
    st = tuple(rand_elems(c["xs"])) if c["ikind"] == "tuple" else list(rand_elems(c["xs"]))
    return rand_wrap(rand_py(lambda: rand_c.Random.setstate(r, st)), r)


def rand_state(c):
    sk = c["skind"]
    if sk == "notsub":
        return 3 if c["sty"] == "int" else None
    if sk == "emptytuple":
        return ()
    if sk == "emptylist":
        return []
    ik = c["ikind"]
    if ik == "tuple":
        inner = tuple(rand_elems(c["xs"]))
    elif ik == "list":
        inner = rand_elems(c["xs"])
    else:
        inner = 5
    full = (c["vobj"], inner, rand_optf(c.get("gauss")), 0, 0)
    return full[:c["len"]]


def rand_obj_result(res, r):
    g = r.gauss_next
    return {"ok": {"v": rand_wrap(res, r), "o": {"gauss": None if g is None else rand_bits(g)}}}


def rand_h_pysetstate(c):
    r = rand_mk(c)
    r.gauss_next = rand_optf(c.get("gauss0"))
    st = rand_state(c)
    return rand_obj_result(rand_py(lambda: r.setstate(st)), r)


def rand_h_pyseed(c):
    r = rand_mk(c)
    r.gauss_next = 1.5
    x = rand_seedobj(c)
    return rand_obj_result(rand_py(lambda: r.seed(x, version=c["version"])), r)


def rand_h_pickle(c):
    r = rand_mk(c)
    r.gauss_next = rand_optf(c.get("gauss0"))
    r2 = rand_pickle.loads(rand_pickle.dumps(r))
    return rand_obj_result({"ok": None}, r2)


def rand_h_new(c):
    o = rand_c.Random.__new__(rand_c.Random)
    for _ in range(c["skip"]):
        o.getrandbits(32)
    words = [o.getrandbits(32) for _ in range(c["n"])]
    return rand_wrap({"ok": words}, o)


def rand_h_time_pid(c):
    now, mono, pid = c["now"], c["mono"], c["pid"]
    key = [now & 0xffffffff, (now >> 32) & 0xffffffff, pid & 0xffffffff,
           mono & 0xffffffff, (mono >> 32) & 0xffffffff]
    o = rand_c.Random(sum(w << (32 * i) for i, w in enumerate(key)))
    return rand_wrap({"ok": key}, o)


def rand_randrange(r, c):
    kw = {}
    if "stop" in c and c["stop"] is not None:
        kw["stop"] = rand_arg(c["stop"])
    if "step" in c and c["step"] is not None:
        kw["step"] = rand_arg(c["step"])
    return r.randrange(rand_arg(c["start"]), **kw)


def rand_shuffle(r, c):
    imm = c.get("imm")
    if imm == "tuple":
        r.shuffle(tuple(c["x"]))
        return c["x"]
    if imm == "str":
        r.shuffle(''.join(map(str, c["x"])))
        return c["x"]
    y = list(c["x"])
    r.shuffle(y)
    return y


def rand_sample(r, c):
    pop = set(c["pop"]) if c["seqkind"] == "set" else list(c["pop"])
    counts = c.get("counts")
    if isinstance(counts, str):
        counts = rand_obj(counts) if counts != "int" else 5
    elif counts is not None:
        counts = [1.5 if x is None else x for x in counts]
    return r.sample(pop, c["k"], counts=counts)


def rand_choices(r, c):
    pop = list(c["pop"])
    w = c["weights"]
    if isinstance(w, dict):
        w = rand_arg(w["wint"]) if "wint" in w else rand_obj(w["wother"])
    elif w is not None:
        w = [rand_num(x) for x in w]
    cum = c["cum"]
    if cum is not None:
        cum = [rand_num(x) for x in cum]
    return r.choices(pop, w, cum_weights=cum, k=c["k"])


def rand_h_gauss(c):
    def go(r):
        r.gauss_next = rand_optf(c.get("gauss0"))
        v = r.gauss(rand_float(c["a"]), rand_float(c["b"]))
        n = r.gauss_next
        return {"v": rand_bits(v), "next": None if n is None else rand_bits(n)}
    return rand_call(c, go)


def rand_h_without(c):
    def go(r):
        with rand_warnings.catch_warnings():
            rand_warnings.simplefilter("error" if c.get("werr") else "ignore")
            return r._randbelow_without_getrandbits(c["n"])
    return rand_call(c, go)


rand_warnings.filterwarnings("ignore", message="Underlying random", category=UserWarning)


def rand_setsize(k):
    s = 21
    if k > 5:
        s += 4 ** rand_math.ceil(rand_math.log(k * 3, 4))
    return s


def rand_h_init_subclass(c):
    made, out = [], []
    for i, spec in enumerate(c["classes"]):
        d = {}
        if spec.get("rb"):
            d["_randbelow"] = lambda self, n: 0
            d["_randbelow"].__name__ = spec["rb"]
        if spec["gb"]:
            d["getrandbits"] = lambda self, k: 0
        if spec["rnd"]:
            d["random"] = lambda self: 0.0
        bases = tuple(rand_random.Random if b == -1 else made[b] for b in spec["bases"])
        cls = type(f"C{i}", bases, d)
        made.append(cls)
        f = getattr(cls, "_randbelow", None)
        out.append(f.__name__ if f is not None else None)
    return {"ok": {"r": {"ok": out}, "fp": rand_fp(rand_mk(c))}}


def rand_h_hooks(c):
    ran = []

    def mixin(name):
        def hook(cls, **kw):
            ran.append(name)
            super(M, cls).__init_subclass__(**kw)
        M = type(name, (), {"__init_subclass__": classmethod(hook)})
        return M
    bases = []
    for b in c["bases"]:
        bases.append(rand_random.Random if b == "Random" else mixin(b))
    kw = {k: 1 for k in c["kwargs"]}
    try:
        cls = type("C", tuple(bases), {}, **kw)
        hooks = []
        for k in cls.__mro__[1:]:
            if "__init_subclass__" in k.__dict__:
                hooks.append("random" if k is rand_random.Random else "object" if k is object else k.__name__)
        c["hooks"] = hooks
        res = {"ok": ran}
    except TypeError as e:
        res = {"exc": "TypeError", "msg": str(e)}
    return {"ok": {"r": res, "fp": rand_fp(rand_mk(c))}}


def rand_gen_hooks(rng, c):
    names = [f"M{i}" for i in range(rng.randrange(0, 4))]
    bases = names + ["Random"]
    rng.shuffle(bases)
    c["bases"] = bases
    c["kwargs"] = rng.choice([[], [], ["flag"], ["a", "b"]])
    # the hook list is the class's MRO after it; it does not depend on the keywords
    order = []
    try:
        probe = type("C", tuple(rand_random.Random if b == "Random" else type(b, (), {}) for b in bases), {})
    except TypeError:
        return None
    for k in probe.__mro__[1:]:
        if k is rand_random.Random:
            order.append("random")
        elif k is object:
            order.append("object")
        elif k.__name__ in names:
            order.append(k.__name__)
    c["hooks"] = order
    return c


def rand_h_main(c):
    r = rand_random._inst
    r.seed(rand_idec(c.get("seed", 0)))
    for _ in range(c.get("burn", 0)):
        rand_c.Random.getrandbits(r, 32)

    def go():
        out = rand_random.main(c["argv"])
        if isinstance(out, float):
            return {"f": rand_bits(out)}
        if isinstance(out, int):
            return {"i": rand_ienc(out)}
        if out.startswith("usage:"):
            return {"s": "HELP"}
        return {"s": out}
    return rand_wrap(rand_py(go), r)


rand_handlers = {
    "obj": lambda c: rand_obj_cases.run(c, rand_fp, py_result),
    "words": lambda c: rand_call(c, lambda r: [r.getrandbits(32) for _ in range(c["n"])]),
    "random": lambda c: rand_call(c, lambda r: (lambda xs: {"bits": [rand_bits(x) for x in xs],
                                                            "nums": [int(x * 2**53) for x in xs]})(
        [r.random() for _ in range(c["n"])])),
    "getrandbits": lambda c: rand_call(c, lambda r: rand_ienc(r.getrandbits(rand_arg(c["k"])))),
    "cseed": rand_h_cseed,
    "cinit": rand_h_cinit,
    "getstate": rand_h_getstate,
    "csetstate": rand_h_csetstate,
    "pysetstate": rand_h_pysetstate,
    "pyseed": rand_h_pyseed,
    "pickle": rand_h_pickle,
    "new": rand_h_new,
    "time_pid": rand_h_time_pid,
    "randbelow_with": lambda c: rand_call(c, lambda r: r._randbelow_with_getrandbits(c["n"])),
    "randbelow_without": rand_h_without,
    "randbytes": lambda c: rand_call(c, lambda r: list(r.randbytes(rand_arg(c["n"])))),
    "randrange": lambda c: rand_call(c, lambda r: rand_ienc(rand_randrange(r, c))),
    "randint": lambda c: rand_call(c, lambda r: rand_ienc(r.randint(rand_arg(c["a"]), rand_arg(c["b"])))),
    "choice": lambda c: rand_call(c, lambda r: r.choice(c["pop"])),
    "choice_obj": lambda c: rand_call(c, lambda r: r.choice(dict(zip(c["keys"], c["vals"])))),
    "shuffle": lambda c: rand_call(c, lambda r: rand_shuffle(r, c)),
    "sample": lambda c: rand_call(c, lambda r: rand_sample(r, c)),
    "sample_range": lambda c: rand_call(c, lambda r: r.sample(range(c["n"]), c["k"])),
    "setsize": lambda c: rand_call(c, lambda r: rand_setsize(c["k"])),
    "choices": lambda c: rand_call(c, lambda r: rand_choices(r, c)),
    "uniform": lambda c: rand_f(c, "uniform", "a", "b"),
    "triangular": lambda c: rand_call(c, lambda r: rand_bits(r.triangular(
        rand_float(c["a"]), rand_float(c["b"]), rand_optf(c.get("c"))))),
    "normalvariate": lambda c: rand_f(c, "normalvariate", "a", "b"),
    "gauss": rand_h_gauss,
    "lognormvariate": lambda c: rand_f(c, "lognormvariate", "a", "b"),
    "expovariate": lambda c: rand_f(c, "expovariate", "a"),
    "vonmisesvariate": lambda c: rand_f(c, "vonmisesvariate", "a", "b"),
    "gammavariate": lambda c: rand_f(c, "gammavariate", "a", "b"),
    "betavariate": lambda c: rand_f(c, "betavariate", "a", "b"),
    "paretovariate": lambda c: rand_f(c, "paretovariate", "a"),
    "weibullvariate": lambda c: rand_f(c, "weibullvariate", "a", "b"),
    "lgamma": lambda c: rand_call(c, lambda r: rand_bits(rand_math.lgamma(rand_float(c["x"])))),
    "binomialvariate": lambda c: rand_call(c, lambda r: r.binomialvariate(c["n"], rand_float(c["p"]))),
    "sys_random": lambda c: rand_sys(c, lambda sr: rand_bits(sr.random())),
    "sys_getrandbits": lambda c: rand_sys(c, lambda sr: rand_ienc(sr.getrandbits(rand_arg(c["k"])))),
    "sys_randbytes": lambda c: rand_sys(c, lambda sr: list(sr.randbytes(rand_arg(c["n"])))),
    "sys_randrange": lambda c: rand_sys(c, lambda sr: rand_ienc(rand_randrange(sr, c))),
    "sys_seed": lambda c: rand_sys(c, lambda sr: sr.seed(1, 2, x=3)),
    "sys_state": lambda c: rand_sys(c, lambda sr: sr.getstate()),
    "init_subclass": rand_h_init_subclass,
    "init_subclass_hooks": rand_h_hooks,
    "main": rand_h_main,
}


def rand_run(case):
    return rand_handlers[case["fn"].split(".", 1)[1]](case)


rand_INTS = [0, 1, -1, 2, -2, 3, 7, 8, 31, 32, 33, 63, 64, 65, 255, 256, 1000, 2**31 - 1, 2**31, 2**32 - 1,
             2**32, 2**32 + 1, 2**53 - 1, 2**53, 2**53 + 1, 2**63 - 1, 2**63, -2**63, 2**64 - 1, 2**64, -2**64,
             2**128 + 5, 10**30, -10**30, 10**4300 - 1, 10**4300, -10**4300]
rand_SMALL_FLOATS = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, 3.0, 10.0, 1e-3, 0.25, 0.9, 1.5, 100.0, 1e-300, 1e300]
rand_ALL_FLOATS = rand_SMALL_FLOATS + [float('inf'), float('-inf'), float('nan'), 5e-324, -5e-324, 1.7976931348623157e308,
                                       -1.7976931348623157e308, 2.2250738585072014e-308, 2.225073858507201e-308,
                                       1 - 2**-53, 1 + 2**-52, -1e-310]


def rand_seed_val(rng):
    if rng.random() < 0.7:
        return rng.getrandbits(rng.choice([8, 32, 64, 256]))
    return rand_ienc(rng.choice([0, 1, -1, 2, 42, 2**32 - 1, 2**32, 2**32 + 1, 2**64 - 1, 2**64, -2**64, 2**63,
                                 2**128 + 5, (1 << 2000) + 3, (1 << 20000) + 1, 2**31, 2**19937 - 1]))


def rand_burn(rng):
    return rng.choice([0, 0, 1, 2, 3, 623, 624, 625, 1247, 1248, rng.randrange(1400)])


def rand_base(rng, name):
    return {"fn": "rand." + name, "seed": rand_seed_val(rng), "burn": rand_burn(rng)}


def rand_intarg(rng, vals=None, others=("float", "NoneType", "str", "bytes")):
    p = rng.random()
    if p < 0.05:
        return {"b": rng.random() < 0.5}
    if p < 0.1:
        return {"o": rng.choice(others)}
    if vals is not None and rng.random() < 0.5:
        return {"i": rand_ienc(rng.choice(vals))}
    if rng.random() < 0.5:
        return {"i": rand_ienc(rng.choice(rand_INTS))}
    return {"i": rng.randrange(-300, 301)}


def rand_clamp(d, lo, hi, *big):
    """Keep ints in [lo, hi] or among `big`, so that no case tries a huge allocation that may succeed."""
    if "i" not in d:
        return d
    v = rand_idec(d["i"])
    if v in big or v <= hi:
        return d
    return {"i": rand_ienc(big[int(v) % len(big)])}


def rand_pos(rng):
    p = rng.random()
    if p < 0.4:
        return rng.randrange(1, 300)
    if p < 0.7:
        return 1 << rng.randrange(1, 130)
    if p < 0.85:
        return (1 << rng.randrange(1, 130)) + rng.randrange(-1, 2) + 1
    return rng.getrandbits(rng.randrange(1, 200)) + 1


def rand_pop(rng, n=None):
    if n is None:
        n = rng.choice([0, 1, 2, 3, 5, 6, 7, 21, 22, 40, rng.randrange(120)])
    return [rng.randrange(1000) for _ in range(n)]


def rand_gen_core(rng, c):
    fn = c["fn"]
    if fn == "rand.words":
        c["n"] = rng.choice([1, 2, 3, 623, 624, 625, 1300])
    elif fn == "rand.random":
        c["n"] = rng.choice([1, 2, 3, 312, 313])
    elif fn == "rand.getrandbits":
        c["k"] = rand_intarg(rng, [0, 1, 2, 31, 32, 33, 63, 64, 65, 95, 96, 97, 1000, 19937, -1,
                                   2**64 - 1, 2**64, -2**64, 2**60, 2**63], ("float", "NoneType", "str"))
        c["k"] = rand_clamp(c["k"], 0, 2**20, 2**64 - 1, 2**63, 2**64, 2**60, 2**128)
    elif fn in ("rand.cseed", "rand.cinit"):
        k = rng.choice(["int", "int", "intsub", "hash", "unhashable"])
        c["kind"] = k
        if k in ("int", "intsub"):
            c["n"] = rand_seed_val(rng)
        elif k == "hash":
            c["h"] = rng.choice([0, 1, -2, 2**63 - 1, -2**63, rng.getrandbits(63), -rng.getrandbits(63) - 2])
        else:
            c["ty"] = "list"
    elif fn == "rand.time_pid":
        c["now"] = rng.choice([0, 1, -1, 1 << 62, -(1 << 62), rng.getrandbits(62), -rng.getrandbits(62)])
        c["mono"] = rng.getrandbits(62) | (1 << 40)
        c["pid"] = rng.getrandbits(32) + 1
    elif fn == "rand.new":
        c["n"] = rng.choice([1, 3, 700])
        c["skip"] = rng.choice([0, 1, 623, 624, 625, 1300])


def rand_state_xs(rng, c):
    base = list(rand_random.Random(rand_idec(c["seed"])).getstate()[1])
    n = rng.random()
    if n < 0.1:
        base = base[:rng.choice([0, 1, 624])]
    elif n < 0.15:
        base = base + [0]
    elif n < 0.5:
        base[624] = rng.choice([-1, 0, 1, 311, 623, 624, 625, 2**31, 2**63 - 1, 2**63, -2**63 - 1, 2**64,
                                "float", "NoneType"])
    elif n < 0.8:
        i = rng.choice([0, 1, 311, 623])
        base[i] = rng.choice([-1, 2**32 - 1, 2**32, 2**64 - 1, 2**64, -2**64, "float", "NoneType"])
    return base


def rand_gen_state(rng, c):
    fn = c["fn"]
    if fn == "rand.csetstate":
        c["ikind"] = rng.choice(["tuple"] * 5 + ["list"])
        c["xs"] = rand_state_xs(rng, c)
    elif fn == "rand.pysetstate":
        c["gauss0"] = rng.choice([None, rand_bits(0.25)])
        p = rng.random()
        if p < 0.05:
            c["skind"] = "notsub"
            c["sty"] = rng.choice(["int", "NoneType"])
        elif p < 0.1:
            c["skind"] = rng.choice(["emptytuple", "emptylist"])
        else:
            c["skind"] = "seq"
            c["len"] = rng.choice([3, 3, 3, 3, 3, 3, 1, 2, 4, 5])
            vobj, vval = rng.choice([(3, 3), (3, 3), (3, 3), (2, 2), (2, 2), (3.0, 3), (2.0, 2), (1, 1), (0, 0),
                                     (True, 1), (4, 4), ("3", None), ("x", None), (2.5, None)])
            c["vobj"], c["vval"], c["vtext"] = vobj, vval, str(vobj)
            c["ikind"] = rng.choice(["tuple", "tuple", "tuple", "list", "other"])
            c["ity"] = "int"
            c["gauss"] = rng.choice([None, rand_bits(1.5)])
            c["xs"] = rand_state_xs(rng, c)
            if vval == 2 and rng.random() < 0.3:
                i = rng.randrange(625) if c["xs"] else 0
                if c["xs"]:
                    c["xs"][i % len(c["xs"])] = rng.choice(["BadMod", "NoneType", "float", -1, -2**70, 2**70])
    elif fn == "rand.pickle":
        c["gauss0"] = rng.choice([None, rand_bits(0.25)])
    elif fn == "rand.pyseed":
        c["version"] = rng.choice([2, 2, 2, 1, 1, 0, 3])
        k = rng.choice(["none_skip", "int", "intsub", "float", "str", "bytes", "bytearray", "other"])
        if k == "none_skip":
            k = "int"
        c["kind"] = k
        if k in ("int", "intsub"):
            c["n"] = rand_seed_val(rng)
            if k == "intsub" and rng.random() < 0.3:
                c["n"] = 1
                c["obj_bool"] = True
        elif k == "float":
            x = rng.choice(rand_SMALL_FLOATS + [rng.random(), float('inf'), float('-inf')])
            c["x"] = rand_bits(x)
            c["h"] = hash(x)
        elif k in ("str", "bytes", "bytearray"):
            n = rng.choice([0, 1, 2, 3, 55, 111, 112, 127, 128, 129, 300])
            top = 256 if k != "str" else rng.choice([128, 256, 0x800, 0x10000, 0x110000])
            b = [rng.randrange(top) for _ in range(n)]
            if k == "str" and rng.random() < 0.1 and b:
                b[rng.randrange(n)] = rng.randrange(0xD800, 0xE000)
            elif k == "str":
                b = [x if not 0xD800 <= x < 0xE000 else 65 for x in b]
            c["b"] = b
            if k == "str":
                c["h"] = hash(''.join(map(chr, b)))
            elif k == "bytes":
                c["h"] = hash(bytes(b))


def rand_gen_exact(rng, c):
    fn = c["fn"]
    c["sub"] = rng.random() < 0.3 and fn in ("rand.randrange", "rand.randint", "rand.choice", "rand.shuffle",
                                             "rand.sample", "rand.sample_range", "rand.main")
    if fn == "rand.randbelow_with":
        c["n"] = rand_pos(rng)
    elif fn == "rand.randbelow_without":
        c["n"] = rand_pos(rng) if rng.random() < 0.8 else rng.choice([2**53 - 1, 2**53, 2**53 + 1, 2**60, 10**400])
        c["werr"] = rng.random() < 0.3
    elif fn == "rand.randbytes":
        c["n"] = rand_intarg(rng, [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 1000, -1, 2**61, 2**62, 2**64])
        c["n"] = rand_clamp(c["n"], 0, 2**17, 2**61, 2**62, 2**64)
    elif fn == "rand.randrange":
        c["start"] = rand_intarg(rng)
        if rng.random() < 0.8:
            c["stop"] = rand_intarg(rng)
            if rng.random() < 0.6:
                c["step"] = rand_intarg(rng, [1, -1, 2, -2, 0, 3, 10, 2**64, -2**64, 2**100])
        elif rng.random() < 0.3:
            c["step"] = rand_intarg(rng, [1, 1, 2])
    elif fn == "rand.randint":
        c["a"] = rand_intarg(rng)
        c["b"] = rand_intarg(rng)
    elif fn == "rand.choice":
        c["pop"] = rand_pop(rng)
    elif fn == "rand.choice_obj":
        c["keys"] = rng.choice([[0, 1], [0, 2], [5], [1, 0, 2], [0]])
        c["vals"] = [rng.randrange(100) for _ in c["keys"]]
    elif fn == "rand.shuffle":
        c["x"] = rand_pop(rng)
        if rng.random() < 0.15:
            c["imm"] = rng.choice(["tuple", "str"])
            c["x"] = [rng.randrange(10) for _ in range(rng.choice([0, 1, 2, 3, 9]))]
    elif fn == "rand.sample":
        c["pop"] = rand_pop(rng)
        c["seqkind"] = rng.choice(["list"] * 19 + ["set"])
        n = len(c["pop"])
        p = rng.random()
        c["k"] = rng.choice([-1, 0, 1, n - 1, n, n + 1, rng.randrange(n + 1), rng.randrange(n + 1), 5, 6, 7])
        if p < 0.4:
            q = rng.random()
            if q < 0.03:
                c["counts"] = "int"
            elif q < 0.06:
                c["counts"] = [1] * (n + 1)
            elif q < 0.5:
                c["counts"] = [rng.randrange(6) for _ in range(n)]
                c["k"] = rng.randrange(sum(c["counts"]) + 2)
            elif q < 0.7:
                c["counts"] = [rng.randrange(-3, 6) for _ in range(n)]
                c["k"] = rng.randrange(0, max(1, sum(c["counts"]) + 2))
            elif q < 0.8:
                c["counts"] = [rng.choice([None, 1, 2]) for _ in range(n)]
            elif q < 0.9:
                c["counts"] = [2**rng.randrange(62, 66) for _ in range(n)]
                c["k"] = rng.randrange(0, 5)
            else:
                c["counts"] = [rng.randrange(40) for _ in range(n)]
                c["k"] = rng.randrange(0, max(1, sum(c["counts"])))
    elif fn == "rand.sample_range":
        c["n"] = rng.choice([0, 1, 21, 22, 40, 100, 1000, 10**6, 2**31, 2**62, 2**63 - 1, 2**63, 2**64, 10**30])
        c["k"] = rng.choice([0, 1, 2, 5, 6, 7, 20, 21, 22, 30, 100, 300])
    elif fn == "rand.setsize":
        c["k"] = rng.choice([0, 1, 5, 6, 7, 8, 21, 22, 85, 86, 341, 342, 1365, 1366, 5461, 5462,
                             rng.randrange(10**6), rng.randrange(2**40), (4**rng.randrange(1, 20) + 2) // 3,
                             (4**rng.randrange(1, 20) - 1) // 3])
    elif fn == "rand.choices":
        c["pop"] = rand_pop(rng)
        c["seqkind"] = "list"
        n = len(c["pop"])
        c["k"] = rng.choice([-1, 0, 1, 2, 5, 20])
        c["weights"], c["cum"] = None, None
        p = rng.random()

        def num():
            q = rng.random()
            if q < 0.5:
                return {"i": rng.randrange(0, 6)}
            if q < 0.9:
                return {"f": rand_bits(rng.choice([0.0, 0.5, 1.5, 1e-3, rng.random()]))}
            return rng.choice([{"i": -1}, {"i": 2**70}, {"i": 10**400}, {"f": rand_bits(float('inf'))},
                               {"f": rand_bits(float('nan'))}, {"f": rand_bits(-0.5)}])
        if p < 0.3:
            pass
        elif p < 0.6:
            c["weights"] = [num() for _ in range(n)]
        elif p < 0.8:
            acc, cum = 0, []
            for _ in range(n):
                acc += rng.randrange(0, 4)
                cum.append({"i": acc})
            c["cum"] = cum
        elif p < 0.9:
            c["cum"] = [num() for _ in range(n)]
        elif p < 0.93:
            c["weights"] = [num() for _ in range(n + 1)]
        elif p < 0.96:
            c["weights"] = {"wint": rng.choice([{"i": 2}, {"b": True}])}
        elif p < 0.98:
            c["weights"] = {"wother": "float"}
        else:
            c["weights"] = [{"i": 1} for _ in range(n)]
            c["cum"] = [{"i": 1} for _ in range(n)]


def rand_gen_dist(rng, c):
    fn = c["fn"]

    def f(pool=rand_ALL_FLOATS):
        return rand_bits(rng.choice(pool + [rng.uniform(-5, 5)]))

    def pos(pool=(0.01, 0.1, 0.5, 0.9, 1.0, 1.0, 1.1, 2.0, 3.5, 20.0, 200.0, 1e4, 1e-3, 1e-5, 1e300)):
        return rand_bits(rng.choice(list(pool) + [rng.random() + 1e-3, rng.uniform(1, 50)]))
    if fn in ("rand.uniform", "rand.normalvariate", "rand.lognormvariate", "rand.gauss"):
        c["a"], c["b"] = f(), f()
        if fn == "rand.gauss":
            c["gauss0"] = rng.choice([None, None, rand_bits(0.75)])
    elif fn == "rand.triangular":
        c["a"], c["b"] = f(), f()
        c["c"] = rng.choice([None, c["a"], c["b"], f()])
    elif fn in ("rand.expovariate", "rand.paretovariate"):
        c["a"] = f()
    elif fn == "rand.weibullvariate":
        c["a"], c["b"] = f(), f()
    elif fn == "rand.vonmisesvariate":
        c["a"] = f()
        c["b"] = rand_bits(rng.choice([0.0, 1e-7, 1e-6, 2e-6, 0.5, 1.0, 4.0, 100.0, 1e6, -1.0, float('inf')]))
    elif fn == "rand.gammavariate":
        c["a"], c["b"] = pos(), pos()
        if rng.random() < 0.15:
            c["a"] = rand_bits(rng.choice([0.0, -1.0, -0.0]))
        elif rng.random() < 0.15:
            c["b"] = rand_bits(rng.choice([0.0, -1.0, float('nan'), float('inf')]))
    elif fn == "rand.betavariate":
        c["a"], c["b"] = pos(), pos()
        if rng.random() < 0.05:
            c["b"] = rand_bits(-1.0)
    elif fn == "rand.lgamma":
        c["x"] = rand_bits(float(rng.choice([1, 2, 3, 4, 5, 6, 7, rng.randrange(1, 40), rng.randrange(1, 3000),
                                             rng.randrange(1, 10**7), 2**53, 10**20])) + rng.choice([0.0, 0.0, 0.5]))
    elif fn == "rand.binomialvariate":
        c["n"] = rng.choice([-1, 0, 1, 2, 3, 10, 19, 20, 21, 100, 1000, 10**6, 10**15, 2**53, 2**64, 10**400])
        c["p"] = rand_bits(rng.choice([0.0, -0.0, 1.0, 0.5, 0.1, 0.9, 1e-9, 1 - 1e-9, 0.3, 0.7, 1.5, -0.1, 1e-20,
                                       float('nan'), float('inf'), rng.random()]))


def rand_gen_sys(rng, c):
    fn = c["fn"]
    if fn == "rand.sys_getrandbits":
        c["k"] = rand_intarg(rng, [0, 1, 7, 8, 9, 16, 17, -1, 2**70], ("float", "NoneType", "str"))
        c["k"] = rand_clamp(c["k"], 0, 2**15, 2**70)
        if rng.random() < 0.15:
            c["k"] = {"fl": rand_bits(rng.choice([-1.5, -0.0, 0.0, 2.5, 8.0, -1.0, float('inf'), float('-inf'),
                                                 float('nan'), -5e-324, 5e-324, 1e300, -1e300]))}
    elif fn == "rand.sys_randbytes":
        c["n"] = rand_intarg(rng, [0, 1, 2, 7, 8, -1, 2**70], ("float", "NoneType", "str"))
        c["n"] = rand_clamp(c["n"], 0, 2**15, 2**70)
    elif fn == "rand.sys_randrange":
        c["start"] = {"i": rand_pos(rng) if rng.random() < 0.8 else rng.choice([0, -1])}
        if rng.random() < 0.5:
            c["stop"] = {"i": c["start"]["i"] + rng.randrange(-1, 100)}
            if rng.random() < 0.2:
                c["start"] = {"i": 5000}


def rand_gen_subclass(rng, c):
    specs, made = [], []
    for i in range(rng.randrange(1, 6)):
        mixin = rng.random() < 0.25
        if mixin or not made:
            bases = [] if mixin else [-1]
        else:
            k = rng.randrange(1, min(3, len(made)) + 1)
            bases = rng.sample(range(len(made)), k)
            if rng.random() < 0.3:
                bases.insert(rng.randrange(len(bases) + 1), -1)
        spec = {"bases": bases, "mixin": mixin, "gb": rng.random() < 0.3, "rnd": rng.random() < 0.3}
        if not mixin and rng.random() < 0.15:
            spec["rb"] = f"custom{i}"
        d = {}
        for name, flag in (("getrandbits", spec["gb"]), ("random", spec["rnd"]), ("_randbelow", spec.get("rb"))):
            if flag:
                d[name] = lambda self, *a: 0
        try:
            cls = type(f"G{i}", tuple(rand_random.Random if b == -1 else made[b] for b in bases), d)
        except TypeError:
            return None
        made.append(cls)
        mro = []
        for k_ in cls.__mro__:
            if k_ is rand_random.Random:
                break
            if k_ is not object:
                mro.append(made.index(k_))
        spec["mro"] = mro
        spec["random"] = issubclass(cls, rand_random.Random)
        specs.append(spec)
    c["classes"] = specs
    return c


def rand_gen_main(rng, c):
    p = rng.random()
    if p < 0.5:
        val = rng.choice(["0", "-5", "1", "5", "10", "1.5", "-1.5", "0.0", "1e3", "inf", "nan", "-inf", "a b c", "abc",
                          " ", "", "  x  ", "1_000", "-1", "-" + "1" + "0" * 400, "1" + "0" * 400, "1" + "0" * 5000,
                          str(rng.randrange(-20, 200)), str(rng.uniform(-3, 3))])
        argv = ["--", val] if val.startswith("-") and rng.random() < 0.5 else [val]
    elif p < 0.65:
        argv = [rng.choice(["a", "b", "1", "2.5"]) for _ in range(rng.randrange(2, 6))]
    elif p < 0.75:
        argv = [rng.choice(["-c", "--choice"])] + [rng.choice(["a", "b", "c"]) for _ in range(rng.randrange(1, 5))]
    elif p < 0.85:
        argv = [rng.choice(["-i", "--integer"]), str(rng.choice([0, 1, 5, -3, 100]))]
    elif p < 0.93:
        argv = [rng.choice(["-f", "--float"]), rng.choice(["0", "1.5", "-2.5", "100"])]
    elif p < 0.97:
        argv = []
    else:
        argv = ["--test", rng.choice(["0", "0", "1", "-1", "-7"]), rng.choice(["5", "a"])]
    c["argv"] = argv
    try:
        with rand_contextlib.redirect_stderr(rand_io.StringIO()):
            args, _ = rand_random._parse_args(argv)
    except SystemExit:
        return None

    def inp(x):
        try:
            ai = int(x)
        except ValueError:
            ai = None
        try:
            af = rand_bits(float(x))
        except ValueError:
            af = None
        return {"asint": ai, "asfloat": af, "words": x.split()}
    c["choice"] = args.choice
    c["integer"] = args.integer
    c["float"] = None if args.float is None else rand_bits(args.float)
    c["test"] = args.test
    c["input"] = [inp(x) for x in args.input]
    c["inputstrs"] = list(args.input)
    return c


rand_GROUPS = {
    rand_gen_core: ["words", "random", "getrandbits", "cseed", "cinit", "getstate", "new", "time_pid"],
    rand_gen_state: ["csetstate", "pysetstate", "pyseed", "pickle"],
    rand_gen_exact: ["randbelow_with", "randbelow_without", "randbytes", "randrange", "randrange", "randint",
                     "choice", "choice_obj", "shuffle", "sample", "sample", "sample", "sample_range", "setsize",
                     "choices", "choices"],
    rand_gen_dist: ["uniform", "triangular", "normalvariate", "gauss", "lognormvariate", "expovariate",
                    "vonmisesvariate", "gammavariate", "betavariate", "paretovariate", "weibullvariate",
                    "binomialvariate", "binomialvariate", "lgamma"],
    rand_gen_sys: ["sys_random", "sys_getrandbits", "sys_randbytes", "sys_randrange", "sys_seed", "sys_state"],
}
rand_TABLE = [(g, n) for g, names in rand_GROUPS.items() for n in names]


def rand_gen(rng):
    if rng.random() < 0.3:
        return rand_obj_cases.gen(rng)
    p = rng.random()
    if p < 0.03:
        return rand_gen_subclass(rng, rand_base(rng, "init_subclass"))
    if p < 0.045:
        return rand_gen_hooks(rng, rand_base(rng, "init_subclass_hooks"))
    if p < 0.09:
        c = rand_base(rng, "main")
        c["sub"] = False
        return rand_gen_main(rng, c)
    g, n = rng.choice(rand_TABLE)
    c = rand_base(rng, n)
    r = g(rng, c)
    return c if r is None else r
# ====== END AREA rand ======

# ====== BEGIN AREA warn (Python/_warnings.c, Lib/_py_warnings.py) ======
import json as warn_json  # noqa: E402
import contextvars as warn_contextvars  # noqa: E402
import io as warn_io  # noqa: E402
import builtins as warn_builtins  # noqa: E402
import re as warn_re  # noqa: E402
from test.support import import_helper as warn_ih  # noqa: E402

# The process's own warnings machinery, as the other areas left it, before this area touches it.
# The warn cases rebind `sys.modules['warnings']` to `warn_c` (whose `_showwarnmsg` they leave a
# no-op) and empty the interpreter's filters list in place; C `warn` looks up `filters`,
# `defaultaction`, `onceregistry` and `_showwarnmsg` on `sys.modules['warnings']`. Left that way,
# every later case of another area that records a warning with the stock `catch_warnings(record=True)`
# records nothing. `warn_restore_std` puts this back after the warmup and after each warn case.
warn_STD_MODS = {k: sys.modules.get(k) for k in ("warnings", "_warnings", "_py_warnings")}
warn_STD_FILTERS_OBJ = warn_STD_MODS["warnings"].filters
warn_STD_FILTERS = list(warn_STD_FILTERS_OBJ)


def warn_restore_std():
    """Give the other areas the process warnings state they had before this area ran.

    Their Lean models assume a warning reaches the stock `warnings` module: each such case
    records with `catch_warnings(record=True)` under `simplefilter("always")` (or `"error"`), so
    the default filters, the once registry and any `__warningregistry__` do not decide the outcome.
    """
    for k, v in warn_STD_MODS.items():
        if v is None:
            sys.modules.pop(k, None)
        else:
            sys.modules[k] = v
    std = warn_STD_MODS["warnings"]
    std.filters = warn_STD_FILTERS_OBJ
    warn_STD_FILTERS_OBJ[:] = warn_STD_FILTERS


warn_py = warn_ih.import_fresh_module('_py_warnings')
warn_py._set_module(warn_py)
warn_c = warn_ih.import_fresh_module("warnings", fresh=["_warnings", "_py_warnings"])
warn_c._set_module(warn_c)
warn_PYG = warn_c.catch_warnings.__init__.__globals__   # the _py_warnings module warn_c uses


class warn_W1(UserWarning):
    pass


class warn_Meta(type):
    def __subclasscheck__(cls, sub):
        raise KeyError('boom')


class warn_Odd(UserWarning, metaclass=warn_Meta):
    pass


class warn_BadInit(UserWarning):
    def __init__(self, *a):
        raise ValueError("bad message")


warn_W1.__name__ = "W1"
warn_BadInit.__name__ = "BadInit"
warn_CATS = [Warning, UserWarning, warn_W1, DeprecationWarning, warn_Odd, warn_BadInit]


class warn_LieW(UserWarning):
    """A Warning whose `__class__` gives DeprecationWarning (category 6)."""

    @property
    def __class__(self):
        return DeprecationWarning


class warn_LieU(str):
    @property
    def __class__(self):
        return UserWarning


class warn_LieI(str):
    @property
    def __class__(self):
        return int


class warn_RaiseS(str):
    @property
    def __class__(self):
        raise ValueError("cls")


class warn_RaiseA(str):
    @property
    def __class__(self):
        raise AttributeError("cls")


class warn_AE(AttributeError):
    pass


warn_LieW.__name__ = "LieW"
warn_AE.__name__ = "AE"
# the registry keys of the warn_explicit and warn cases can also hold LieW
warn_CATS_WE = warn_CATS + [warn_LieW]
warn_MSGS = {"lieU": warn_LieU, "lieI": warn_LieI, "raise": warn_RaiseS, "raiseA": warn_RaiseA}


def warn_install_getattr(mod, spec):
    """A module `__getattr__` that raises what `spec` names for an attribute, AttributeError else."""
    def ga(name):
        k = spec.get(name)
        if k == "key":
            raise KeyError("k")
        if k == "ae":
            raise warn_AE("a")
        raise AttributeError(f"module {mod.__name__!r} has no attribute {name!r}")
    mod.__getattr__ = ga


class warn_Bad:
    def match(self, *a):
        raise ValueError("bad pattern")


warn_ACTS = ["error", "ignore", "always", "all", "default", "module", "once"]
warn_TEXTS = ["a", "ab", "b", "A", "xb"]


def warn_gen_we(rng):
    def pat(mod):
        return rng.choice([None, None, "a", "ab", ".*b", "x"] + (["m"] if mod else []) +
                          (["RAISE"] if rng.random() < .1 else []) +
                          ([rng.choice(["PLAIN:a", "PLAIN:m", "PLAIN:ab", "PLAIN:x.a"])] if rng.random() < .1 else []))
    fs = []
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        fs.append([rng.choice(warn_ACTS + (["bogus"] if rng.random() < .05 else []) + ([5] if rng.random() < .03 else [])
                              + ([["u"]] if rng.random() < .03 else [])),
                   pat(False),
                   rng.choice([0, 1, 1, 2, 3] + ([4] if rng.random() < .1 else [])), pat(True),
                   rng.choice([0, 0, 0, 1, 2] + ([2**63, 2**64] if rng.random() < .05 else [])
                              + (["5"] if rng.random() < .03 else [])),
                   rng.choice(["tuple"] * 30 + ["list", "short"])])
    text = rng.choice(warn_TEXTS)
    cat = rng.choice([0, 1, 2, 3] + ([5] if rng.random() < .05 else []))
    ln = rng.choice([0, 1, 1, 2, -1] + ([2**31, -2**31 - 1, 2**31 - 1] if rng.random() < .05 else []) +
                    ([["obj", rng.choice(["s5", "f", "x"])]] if rng.random() < .04 else []))

    def entries():
        es = []
        k = rng.random()
        if k < .5:
            es.append(["v", "cur"])
        elif k < .7:
            es.append(["v", "stale"])
        elif k < .75:
            es.append(["v", rng.choice([2**64, -2**64, 2**63])])
        elif k < .78:
            es.append(["v", "true"])
        for _ in range(rng.choice([0, 0, 1, 2])):
            t = rng.choice([text, rng.choice(warn_TEXTS)])
            c = rng.choice([cat, rng.choice([0, 1, 2, 3])])
            v = rng.choice([1, 1, 0])
            if rng.random() < .5:
                es.append(["t", t, c, rng.choice([ln if isinstance(ln, int) else 5, 0, 1]), v])
            else:
                es.append(["p", t, c, v])
        # one entry per key, as a dict
        seen, out = set(), []
        for e in es:
            key = tuple(e[:-1]) if e[0] != "v" else ("v",)
            if key not in seen:
                seen.add(key)
                out.append(e)
        return out
    reg = None if rng.random() < .25 else ("obj" if rng.random() < .03 else
                                          {"map": entries()} if rng.random() < .03 else entries())
    once = entries() if rng.random() < .5 else []
    module = rng.choice([["omit"], ["omit"], ["none"], ["s", "a"], ["s", "m"], ["s", "x.a"], ["s", "b"]] +
                        ([["obj"]] if rng.random() < .05 else []))
    extra = {}
    if rng.random() < .25:
        k = rng.random()
        if k < .15:
            extra["ctx"] = True
        if rng.random() < .1:
            extra["tuple"] = True
        if rng.random() < .15:
            extra["dfltdel"] = True
        if rng.random() < .2:
            extra["oncek"] = rng.choice(["int", "deleted"])
        if rng.random() < .3:
            extra["show"] = rng.choice(["deleted", "noncallable", "nowm"])
        if rng.random() < .3:
            extra["globs"] = rng.choice(["int", "empty", "bad"])
        ga = {}
        if extra.get("dfltdel") and rng.random() < .5:
            ga["defaultaction"] = rng.choice(["key", "ae"])
        if extra.get("oncek") == "deleted" and rng.random() < .5:
            ga["onceregistry"] = rng.choice(["key", "ae"])
        if extra.get("show") == "deleted" and rng.random() < .5:
            ga["_showwarnmsg"] = rng.choice(["key", "ae"])
        if extra.get("show") == "nowm" and rng.random() < .5:
            ga["WarningMessage"] = rng.choice(["key", "ae"])
        if ga:
            extra["getattr"] = ga
    if rng.random() < .1:
        extra["msg"] = rng.choice(["lieU", "lieI", "raise", "raiseA"] + (["inst", "instlie"] if cat != 5 else []))
    if rng.random() < .06:
        imp = rng.choice(["raise", "none"])
        if imp == "raise" or (extra.get("oncek") != "int" and not extra.get("ctx") and not extra.get("tuple")
                              and "getattr" not in extra):
            extra["imp"] = imp
    dflt = rng.choice(["default", "default", "always", "error", "ignore", "once", "module"] +
                      (["bogus"] if rng.random() < .03 else []) + ([5] if rng.random() < .02 else []))
    if extra.get("imp") == "none" and not isinstance(dflt, str):
        dflt = "default"
    if "imp" in extra:
        # the import under a pending OverflowError (a version outside C long) is out of the model's
        # scope (Model.lean): keep the versions in range
        def fit(es):
            return [["v", "cur"] if e[0] == "v" and isinstance(e[1], int) else e for e in es]
        once = fit(once)
        if isinstance(reg, list):
            reg = fit(reg)
        elif isinstance(reg, dict):
            reg = {"map": fit(reg["map"])}
    return {"fn": "warn." + rng.choice(["c", "py"]), "filters": fs, **extra,
            "dflt": dflt,
            "text": text, "cat": cat, "filename": rng.choice(["a.py", "m.py", "<s>", "", "pkg/a.py",
                                                              "x/__init__.py", "g", "b.py"]),
            "lineno": ln, "module": module, "reg": reg, "once": once,
            "showraise": rng.random() < .05}


def warn_pat(p, ci):
    if p is None:
        return None
    if p == "RAISE":
        return warn_Bad()
    if p.startswith("PLAIN:"):
        return p[6:]
    return warn_re.compile(p, warn_re.I if ci else 0)


def warn_item(f):
    fields = ([] if f[0] == ["u"] else f[0], warn_pat(f[1], True), warn_CATS[f[2]], warn_pat(f[3], False), f[4])
    if f[5] == "list":
        return list(fields)
    if f[5] == "short":
        return fields[:3]
    return fields


warn_LINES = {"s5": "5", "f": 5.5, "x": "x"}


def warn_norm(msg):
    for prefix, rep in (("Can't compare", "~Can't compare str and object"),
                        ("action must be a string", "~action must be a string"),
                        ("warnings.defaultaction must be a string", "~warnings.defaultaction must be a string"),
                        ("_warnings.defaultaction must be a string", "~warnings.defaultaction must be a string")):
        if msg.startswith(prefix):
            return rep
    if msg.endswith("object has no attribute 'get'"):
        return "~object has no attribute 'get'"
    # the Python twin under test is the module `_py_warnings`; as `warnings` its name is `warnings`
    return msg.replace("module '_py_warnings'", "module 'warnings'")


def warn_key(e):
    if e[0] == "t":
        return (e[1], warn_CATS_WE[e[2]], e[3])
    if e[0] == "p":
        return (e[1], warn_CATS_WE[e[2]])
    return "version"


def warn_mkdict(es, cur):
    d = {}
    for e in es:
        if e[0] == "v":
            v = e[1]
            d["version"] = cur if v == "cur" else cur - 1 if v == "stale" else True if v == "true" else v
        else:
            d[warn_key(e)] = e[-1]
    return d


def warn_enc(d, cur):
    out = []
    for k, v in d.items():
        if k == "version":
            out.append(["v", "cur" if v == cur else "stale" if v == cur - 1 else int(v)])
        elif len(k) == 3:
            out.append(["t", str(k[0]), warn_CATS_WE.index(k[1]), k[2], int(v)])
        else:
            out.append(["p", str(k[0]), warn_CATS_WE.index(k[1]), int(v)])
    return sorted(out, key=lambda e: warn_json.dumps(e, separators=(',', ':')))


class warn_Map:
    """A mapping registry that is not a dict: `get`, `clear` and item assignment."""

    def __init__(self, d):
        self.d = d

    def get(self, k, default=None):
        return self.d.get(k, default)

    def clear(self):
        self.d.clear()

    def __setitem__(self, k, v):
        self.d[k] = v


class warn_BadLoader:
    def get_source(self, name):
        raise ValueError("no source")


warn_BAD_GLOBALS_LOADER = warn_BadLoader()


def warn_globals(kind):
    if kind == "int":
        return 5
    if kind == "empty":
        return {}
    import types
    return {"__name__": "m", "__loader__": warn_BAD_GLOBALS_LOADER,
            "__spec__": types.SimpleNamespace(name="m", loader=warn_BAD_GLOBALS_LOADER)}


warn_ONCE_C = warn_c.onceregistry
warn_ONCE_PY = warn_py.onceregistry
warn_FILTERS_C = warn_c.filters
warn_FILTERS_PY = warn_py.filters


def warn_run_we(case):
    return warn_contextvars.copy_context().run(warn_run_we1, case)


class warn_YMeta(type):
    def mro(cls):
        return [cls, UnicodeEncodeError, BaseException, object]


class warn_Y(UnicodeEncodeError, metaclass=warn_YMeta):
    """In UnicodeEncodeError's MRO but, by its metaclass, not under UnicodeError or ValueError."""

    def __str__(self):
        return "y"


def warn_mk_y(*a):
    return warn_Y("utf-8", "x", 0, 1, "r")


warn_Y.__name__ = "Y"
# `except Exception` does not catch a Y (its MRO leaves Exception out), so the harness catches both.
warn_EXC = (Exception, warn_Y)

# The Python twin's filters version starts at 1, where a registry version `True` (== 1) would encode
# as "cur" or "stale" (the model's version is symbolic and large); start it above both.
for _ in range(3):
    warn_py._filters_mutated()


def warn_run_we1(case):
    import linecache
    linecache.clearcache()
    twin = case["fn"].split(".")[1]
    mod = warn_c if twin == "c" else warn_py
    sys.modules['warnings'] = warn_c
    mod.filters = warn_FILTERS_C if mod is warn_c else warn_FILTERS_PY
    items = [warn_item(f) for f in case["filters"]]
    mod.filters[:] = items
    mod._filters_mutated()
    if twin == "c":
        probe = {}
        mod.filters[:] = []
        mod.defaultaction = "ignore"
        mod.warn_explicit("probe", UserWarning, "p", 1, registry=probe)
        mod.filters[:] = items
        cur = probe["version"]
    else:
        cur = mod._filters_version
    mod.defaultaction = case["dflt"]
    if case.get("tuple"):
        mod.filters = tuple(items)
    if case.get("ctx") and twin == "c":
        mod._warnings_context.set(warn_PYG["_Context"](mod.filters))
    if case.get("imp") == "none" and twin == "c" and not case.get("dfltdel"):
        # C reads `defaultaction` once here, so the value it caches is the current one: with
        # `sys.modules['warnings']` None its lookup finds nothing and uses that cache
        # (the filters list is emptied in place: C caches the list object, and with
        # sys.modules['warnings'] None it searches that cached list)
        saved_show, saved_f = mod._showwarnmsg, list(mod.filters)
        mod._showwarnmsg = lambda m: None
        mod.filters[:] = []
        try:
            mod.warn_explicit("probe2", UserWarning, "p", 1, registry={})
        except warn_EXC:
            pass
        finally:
            mod._showwarnmsg = saved_show
            mod.filters[:] = saved_f
    if case.get("dfltdel"):
        del mod.defaultaction

    shown = []

    def show(m):
        if case["showraise"]:
            raise ValueError("show failed")
        shown.append(m)
    sk = case.get("show", "ok")
    saved_wm = mod.WarningMessage
    if sk == "deleted":
        if hasattr(mod, "_showwarnmsg"):
            del mod._showwarnmsg
    elif sk == "noncallable":
        mod._showwarnmsg = 5
    else:
        mod._showwarnmsg = show
        if sk == "nowm":
            del mod.WarningMessage
    reg = (None if case["reg"] is None else 5 if case["reg"] == "obj" else
           warn_Map(warn_mkdict(case["reg"]["map"], cur)) if isinstance(case["reg"], dict) else
           warn_mkdict(case["reg"], cur))
    once_d = warn_ONCE_C if mod is warn_c else warn_ONCE_PY
    mod.onceregistry = once_d
    once_d.clear()
    once_d.update(warn_mkdict(case["once"], cur))
    ok = case.get("oncek", "dict")
    if ok == "int":
        mod.onceregistry = 5
    elif ok == "deleted":
        del mod.onceregistry
    kw = {}
    if case["module"][0] == "none":
        kw["module"] = None
    elif case["module"][0] == "s":
        kw["module"] = case["module"][1]
    elif case["module"][0] == "obj":
        kw["module"] = 5
    if reg is not None:
        kw["registry"] = reg
    gk = case.get("globs", "none")
    if gk != "none":
        kw["module_globals"] = warn_globals(gk)
    mk = case.get("msg", "str")
    message = (warn_MSGS[mk](case["text"]) if mk in warn_MSGS else
               warn_CATS[case["cat"]](case["text"]) if mk == "inst" else
               warn_LieW(case["text"]) if mk == "instlie" else case["text"])
    if "getattr" in case:
        warn_install_getattr(mod, case["getattr"])
    imp = case.get("imp")
    real_import = warn_builtins.__import__

    def bad_import(name, *a, **k):
        if name == "warnings":
            raise RuntimeError("no import")
        return real_import(name, *a, **k)
    err, old_err = warn_io.StringIO(), sys.stderr
    sys.stderr = err
    try:
        ln = case["lineno"]
        if isinstance(ln, list):
            ln = warn_LINES[ln[1]]
        if imp == "raise":
            warn_builtins.__import__ = bad_import
        elif imp == "none":
            sys.modules['warnings'] = None
        try:
            mod.warn_explicit(message, warn_CATS[case["cat"]], case["filename"], ln, **kw)
        finally:
            warn_builtins.__import__ = real_import
            sys.modules['warnings'] = warn_c
            mod.__dict__.pop("__getattr__", None)
        out = ["ok", True]
    except warn_EXC as e:
        msg = str(e)
        if isinstance(e, SystemError):
            msg = "~returned a result with an exception set"
        elif isinstance(e, RuntimeError) and msg.startswith("Unrecognized action"):
            msg = "~Unrecognized action in warnings.filters"
        else:
            msg = warn_norm(msg)
        out = ["exc", type(e).__name__, msg]
    finally:
        sys.stderr = old_err
    printed = err.getvalue() != ""
    if out[0] == "ok":
        out = ["ok", bool(shown) or printed]
    once = warn_enc(once_d, cur)
    mod.onceregistry = once_d
    mod.WarningMessage = saved_wm
    mod._showwarnmsg = lambda m: None
    mod.filters = warn_FILTERS_C if mod is warn_c else warn_FILTERS_PY
    mod.filters[:] = []
    mod.defaultaction = "default"
    regd = reg if isinstance(reg, dict) else reg.d if isinstance(reg, warn_Map) else None
    return {"ok": [out, None if regd is None else warn_enc(regd, cur), once, printed]}


def warn_warmup():
    # A Python callback that raises while C warn_explicit has an OverflowError left set reports
    # its own exception, except on the first such call in a process, which reports SystemError
    # (measured on 3.15.2). The model describes the steady state, so run those paths once here.
    base = {"fn": "warn.c", "dflt": "always", "text": "a", "cat": 1, "filename": "a.py", "lineno": 1,
            "once": [], "showraise": False, "module": ["s", "m"], "reg": [["v", 2**64]]}
    for fs in ([["always", "RAISE", 1, None, 0, "tuple"]], [["always", None, 1, "RAISE", 0, "tuple"]],
               [["always", None, 4, None, 0, "tuple"]]):
        for module in (["s", "m"], ["omit"]):
            for _ in range(3):
                warn_run_we(dict(base, filters=fs, module=module))


warn_warmup()
warn_restore_std()

# --- filters-list API, the lock, -W options (Warn/Filters.lean, Warn/Option.lean) ---
import io as warn_io  # noqa: E402
import subprocess as warn_subprocess  # noqa: E402
import os as warn_os  # noqa: E402


class warn_MyOSError(OSError):
    pass


class warn_MyValueError(ValueError):
    pass


warn_MyOSError.__name__ = "MyOSError"
warn_MyValueError.__name__ = "MyValueError"


class warn_Other:
    """A filters-list element that is not a filter item; its `__eq__` gives `r`."""

    def __init__(self, i, r):
        self.i, self.r = i, r

    def __eq__(self, o):
        if self.r == "raise":
            raise KeyError("eq")
        if self.r == "verr":
            raise ValueError("eq")
        if self.r == "uerr":
            raise UnicodeError("eq")
        if self.r == "unsup":
            raise warn_io.UnsupportedOperation("eq")
        if self.r == "myverr":
            raise warn_MyValueError("eq")
        if self.r == "yerr":
            raise warn_mk_y()
        return self.r == "t"

    __hash__ = object.__hash__


# object ids: categories 0-5 as above, then more classes, a non-class object and a function
warn_OBJS = warn_CATS + [PendingDeprecationWarning, ImportWarning, ResourceWarning, RuntimeWarning,
                         int, ValueError, 5, print, SyntaxWarning, OSError, warn_py._OptionError,
                         warn_py.WarningMessage]


def warn_oid(o):
    for i, x in enumerate(warn_OBJS):
        if x is o:
            return i
    raise AssertionError(o)


def warn_rx_enc(p):
    return None if p is None else [p.pattern, bool(p.flags & warn_re.I)]


def warn_elem_enc(e):
    if isinstance(e, warn_Other):
        return ["o", e.i]
    a, m, c, d, ln = e
    return ["i", a, warn_rx_enc(m), warn_oid(c), warn_rx_enc(d), int(ln)]


def warn_cont_enc(mod):
    f = mod.__dict__.get("filters", warn_SENT)
    if f is warn_SENT:
        return ["deleted"]
    return ["list" if isinstance(f, list) else "tuple", [warn_elem_enc(e) for e in f]]


def warn_elem_mk(e):
    if e[0] == "o":
        return warn_Other(e[1], e[2])
    rx = (lambda r: None if r is None else warn_re.compile(r[0], warn_re.I if r[1] else 0))
    return (e[1], rx(e[2]), warn_OBJS[e[3]], rx(e[4]), e[5])


def warn_cver():
    """The C filters version: what already_warned stores in a stale registry."""
    probe = {}
    old = getattr(warn_c, "_showwarnmsg", lambda m: None)
    warn_c._showwarnmsg = lambda m: None
    try:
        warn_c.warn_explicit("probe", UserWarning, "p", 1, module="probe", registry=probe)
    except Exception:
        pass
    finally:
        warn_c._showwarnmsg = old
    return probe["version"]


def warn_ver(mod):
    return warn_cver() if mod is warn_c else mod._filters_version


warn_STRS = ["", "a", "x.*", "(", "a{4294967296}", "[", "__main__", "mod"]


def warn_gen_elem(rng):
    if rng.random() < .15:
        return ["o", rng.randrange(3), rng.choice(["t", "f", "f", "raise", "verr", "uerr", "unsup", "myverr", "yerr"])]
    rx = (lambda ci: None if rng.random() < .6 else [rng.choice(["a", "x.*", "__main__"]), ci])
    return ["i", rng.choice(warn_ACTS), rx(True), rng.choice([0, 1, 3, 12]), rx(False), rng.choice([0, 0, 1, 2])]


def warn_gen_act(rng):
    k = rng.random()
    if k < .8:
        return ["s", rng.choice(warn_ACTS)]
    if k < .9:
        return ["s", rng.choice(["bogus", "", "Error", "it's", "a\xa0b"])]
    if k < .95:
        return ["o", rng.choice(["5", "None"])]
    return ["u"]


def warn_gen_line(rng):
    k = rng.random()
    if k < .85:
        return ["i", rng.choice([0, 0, 1, 2, -1, 2**70])]
    if k < .93:
        return ["b", rng.random() < .5]
    return ["o"]


def warn_gen_str(rng):
    return ["o"] if rng.random() < .05 else ["s", rng.choice(warn_STRS)]


def warn_gen_filt(rng):
    twin = rng.choice(["filt_c", "filt_py"])
    k = rng.random()
    if k < .8:
        init = ["list", [warn_gen_elem(rng) for _ in range(rng.choice([0, 1, 2, 3]))]]
    elif k < .9:
        init = ["tuple", [warn_gen_elem(rng) for _ in range(rng.choice([0, 1, 2]))]]
    else:
        init = ["deleted"] + ([rng.choice(["key", "ae"])] if rng.random() < .4 else [])
    ops = []
    for _ in range(rng.choice([1, 2, 3, 4])):
        r = rng.random()
        cat = rng.choice([0, 1, 2, 3, 3, 10, 12, 13])
        if r < .45:
            ops.append(["fw", warn_gen_act(rng), warn_gen_str(rng), cat, warn_gen_str(rng), warn_gen_line(rng),
                        rng.random() < .3])
        elif r < .75:
            ops.append(["sf", warn_gen_act(rng), cat, warn_gen_line(rng), rng.random() < .3])
        elif r < .82:
            ops.append(["reset"])
        elif r < .87:
            ops.append(["mut"])
        else:
            ops.append([rng.choice(["acq", "rel", "mlh", "oacq", "orel"])])
    return {"fn": "warn." + twin, "init": init, "ops": ops}


def warn_res(thunk):
    try:
        thunk()
        return ["ok"]
    except warn_EXC as e:
        return ["exc", type(e).__name__, str(e)]


def warn_act_mk(a):
    return a[1] if a[0] == "s" else (5 if a[1] == "5" else None) if a[0] == "o" else []


def warn_line_mk(ln):
    return ln[1] if ln[0] in ("i", "b") else "5"


def warn_str_mk(s):
    return s[1] if s[0] == "s" else 5


def warn_set_cont(mod, init):
    if init[0] == "deleted":
        mod.__dict__.pop("filters", None)
        if len(init) > 1:
            warn_install_getattr(mod, {"filters": init[1]})
    else:
        xs = [warn_elem_mk(e) for e in init[1]]
        mod.filters = xs if init[0] == "list" else tuple(xs)


import queue as warn_queue  # noqa: E402
import threading as warn_threading  # noqa: E402

warn_HQ_IN, warn_HQ_OUT = warn_queue.Queue(), warn_queue.Queue()


def warn_helper():
    while True:
        f = warn_HQ_IN.get()
        warn_HQ_OUT.put(warn_res(f))


warn_threading.Thread(target=warn_helper, daemon=True).start()


def warn_in_helper(f):
    warn_HQ_IN.put(f)
    return warn_HQ_OUT.get()


def warn_run_filt(case):
    mod = warn_c if case["fn"] == "warn.filt_c" else warn_py
    sys.modules['warnings'] = warn_c
    warn_set_cont(mod, case["init"])
    v0 = warn_ver(mod)
    depth, odepth = 0, 0
    outs = []
    for op in case["ops"]:
        k = op[0]
        if mod is warn_c and ((odepth > 0 and k in ("fw", "sf", "reset", "mut", "acq")) or
                              (depth > 0 and k == "oacq")):
            outs.append(["blocked"])
            continue
        if k == "fw":
            f = (lambda op=op: mod.filterwarnings(warn_act_mk(op[1]), warn_str_mk(op[2]), warn_OBJS[op[3]],
                                                  warn_str_mk(op[4]), warn_line_mk(op[5]), op[6]))
        elif k == "sf":
            f = (lambda op=op: mod.simplefilter(warn_act_mk(op[1]), warn_OBJS[op[2]], warn_line_mk(op[3]), op[4]))
        elif k == "reset":
            f = mod.resetwarnings
        elif k == "mut":
            f = mod._filters_mutated
        elif k in ("acq", "oacq"):
            f = (mod._acquire_lock if mod is warn_c else (lambda: None))
        elif k in ("rel", "orel"):
            f = (mod._release_lock if mod is warn_c else (lambda: None))
        else:
            f = mod._filters_mutated_lock_held
        r = warn_in_helper(f) if k in ("oacq", "orel") else warn_res(f)
        if mod is warn_c and r == ["ok"]:
            depth += {"acq": 1, "rel": -1}.get(k, 0)
            odepth += {"oacq": 1, "orel": -1}.get(k, 0)
        outs.append(r)
    for _ in range(odepth):
        warn_in_helper(warn_c._release_lock)
    for _ in range(depth):
        warn_c._release_lock()
    mod.__dict__.pop("__getattr__", None)
    cont = warn_cont_enc(mod)
    dv = warn_ver(mod) - v0
    mod.filters = []
    return {"ok": [outs, cont, dv]}


# -W options: run on the warnings module itself (the startup configuration), filters starting empty
warn_OPT_ACTS = ["", "d", "default", "a", "al", "all", "alw", "i", "ignore", "m", "o", "e", "error", "x",
                 "Ignore", "always ", "defaults", " once"]
warn_OPT_MSGS = ["", "abc", "a.b", "/a.*b/", "/(/", "(", "/", "//", " x ", "/a{4294967296}/", "a{4294967296}",
                 "/[/", "a\xa0b", " a", "it's"]
warn_OPT_CATS = ["", "Warning", "UserWarning", "DeprecationWarning", "RuntimeWarning", "int", "ValueError",
                 "print", "None", "Foo", "0", "builtins.UserWarning", "builtins.print", "os.path", "os.sep",
                 "os.error", "os.path.sep", "warnings.filters", "warnings._OptionError", "nosuch.X", ".X",
                 "x..Y", "os.", "warnings.Foo", " UserWarning ", "builtins.", "..X"]
warn_OPT_MODS = ["", "mod", "a.b", "/x.*/", "/(/", "/a{4294967296}/", "__main__", "/"]
warn_OPT_LINES = ["", "0", "5", "-1", "-0", "5_0", "٥", "x", "1.5", " 7 ", "+3", "_5",
                  "99999999999999999999", "0x10", "１２", "5__0", "5_",
                  # `\x1c`-`\x1f`: stripped by `str.strip()` around the field, refused by `int()` inside it
                  "\x1c7", "7\x1f", "\x1c 7", "7\x1c5", "\x1d-1\x1e"]


def warn_gen_opt(rng):
    args = []
    for _ in range(rng.choice([1, 1, 2, 3])):
        fields = [rng.choice(warn_OPT_ACTS), rng.choice(warn_OPT_MSGS), rng.choice(warn_OPT_CATS),
                  rng.choice(warn_OPT_MODS), rng.choice(warn_OPT_LINES)]
        n = rng.choice([1, 2, 3, 3, 4, 5, 5, 5, 6])
        if n == 6:
            fields.append("x")
        args.append(":".join(fields[:n]))
    return {"fn": "warn.opt", "args": args}


def warn_run_opt(case):
    sys.modules['warnings'] = warn_c
    warn_c.filters = []
    err, old = warn_io.StringIO(), sys.stderr
    sys.stderr = err
    try:
        out = warn_res(lambda: warn_c._processoptions(case["args"]))
    finally:
        sys.stderr = old
    lines = err.getvalue().splitlines(keepends=True)
    cont = warn_cont_enc(warn_c)
    warn_c.filters = []
    return {"ok": [lines, out, cont]}


# the C initial filters list and the Python `_setup_defaults` result, each in a fresh interpreter
warn_DEFAULTS = None


def warn_run_defaults(case):
    global warn_DEFAULTS
    if warn_DEFAULTS is None:
        src = ("import sys, json\n"
               "sys.modules['_warnings'] = None if sys.argv[1] == 'py' else sys.modules.get('_warnings')\n"
               "import warnings, re\n"
               "ids = {DeprecationWarning: 3, PendingDeprecationWarning: 6, ImportWarning: 7, ResourceWarning: 8}\n"
               "def m(p):\n"
               "    return None if p is None else ['plain', p] if isinstance(p, str) else [p.pattern, bool(p.flags & re.I)]\n"
               "print(json.dumps([[a, m(x), ids[c], m(d), l] for a, x, c, d, l in warnings.filters]))\n")
        warn_DEFAULTS = {}
        for t in ("c", "py"):
            r = warn_subprocess.run([sys.executable, "-I", "-c", src, t], capture_output=True, text=True,
                                    env={k: v for k, v in warn_os.environ.items() if k != "PYTHONWARNINGS"})
            warn_DEFAULTS[t] = warn_json.loads(r.stdout)
    return {"ok": warn_DEFAULTS[case["twin"]]}


def warn_gen_defaults(rng):
    return {"fn": "warn.defaults", "twin": rng.choice(["c", "py"])}


def warn_gen(rng):
    if os.environ.get("WARN_CAPI"):
        return warn_gen_capi(rng)
    if os.environ.get("WARN_FMT"):
        return warn_gen_fmtarea(rng)
    k = rng.random()
    if k < .2:
        return warn_gen_fmtarea(rng)
    k = rng.random()
    if k < .3:
        return warn_gen_we(rng)
    if k < .5:
        return warn_gen_filt(rng)
    if k < .65:
        return warn_gen_opt(rng)
    if k < .8:
        return warn_gen_call(rng)
    if k < .995:
        return warn_gen_ctx(rng)
    return warn_gen_defaults(rng)


def warn_run(case):
    try:
        return warn_run1(case)
    finally:
        warn_restore_std()


def warn_run1(case):
    fn = case["fn"]
    if fn.startswith("warn.capi_"):
        return warn_run_capi(case)
    if fn in ("warn.fmt", "warn.fimpl", "warn.wm", "warn.show", "warn.mf", "warn.depinit", "warn.depcall",
              "warn.depfn", "warn.unaw", "warn.cshow"):
        return warn_run_fmtarea(case)
    if fn in ("warn.c", "warn.py"):
        return warn_run_we(case)
    if fn in ("warn.filt_c", "warn.filt_py"):
        return warn_run_filt(case)
    if fn == "warn.opt":
        return warn_run_opt(case)
    if fn in ("warn.call_c", "warn.call_py"):
        return warn_run_call(case)
    if fn == "warn.ctx":
        return warn_run_ctx(case)
    return warn_run_defaults(case)


# --- warnings.warn: the stack walk and the context (Warn/WarnCall.lean) ---
import _thread as warn_thread  # noqa: E402
import functools as warn_functools  # noqa: E402
import collections as warn_collections  # noqa: E402

warn_FNAMES = ["a/m.py", "lib/b.py", "importlib/_bootstrap.py", "<frozen importlib._bootstrap_external>",
               "importlib/util.py", "x_bootstrap.py", "zz.py"]
warn_PFX = [["s", "a/"], ["s", "lib"], ["s", "importlib"], ["s", "<"], ["s", ""], ["s", "zz"],
            ["t", ["a/", "zz"]], ["o"]]
warn_SL = [-2**40, -1, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 2**31, 2**64]


def warn_gen_call(rng):
    ng = rng.choice([1, 2, 3])
    gl = [[rng.choice(["m", "m", "n", "none", "obj", "missing"]),
           rng.choice(["missing", "missing", "empty", "stale", "none", "obj"])] for _ in range(ng)]
    frames = [[rng.choice(warn_FNAMES), rng.randrange(ng), rng.randrange(3)]
              for _ in range(rng.choice([0, 1, 2, 3, 3, 4, 5]))]
    k = rng.random()
    skip = (["o"] if k < .03 else ["t", []] if k < .6 else
            ["t", [rng.choice(warn_PFX[:-1] + ([warn_PFX[-1]] if rng.random() < .2 else []))
                   for _ in range(rng.choice([1, 1, 2]))]])
    cat = rng.choice([["none"], ["none"], ["c", 1], ["c", 3], ["c", 5], ["c", 10], ["c", 18], ["obj", "str"],
                      ["obj", "od"]])
    msg = rng.choice([["s", "m"], ["s", "m"], ["w", 1, "wm"], ["w", 2, "w1"]] +
                     ([rng.choice([["lie", "m"], ["raise", "m"], ["raiseA", "m"], ["wlie", "wl"]])]
                      if rng.random() < .15 else []))
    return {"fn": "warn." + rng.choice(["call_c", "call_py"]), "globals": gl, "frames": frames,
            "sl": rng.choice(warn_SL), "skip": skip, "cat": cat, "msg": msg}


warn_CALL_CATS = {1: UserWarning, 3: DeprecationWarning, 5: warn_BadInit, 10: int,
                  18: warn_collections.OrderedDict}
warn_SENT = object()


def warn_mk_globals(spec, cur):
    name, reg = spec
    g = {}
    if name != "missing":
        g["__name__"] = {"m": "m", "n": "n", "none": None, "obj": 5}[name]
    if reg != "missing":
        g["__warningregistry__"] = {"empty": {}, "stale": {"version": cur - 1}, "none": None, "obj": 5}[reg]
    return g


def warn_enc_reg(g, cur):
    r = g.get("__warningregistry__", warn_SENT)
    if r is warn_SENT:
        return ["missing"]
    if r is None:
        return ["none"]
    if not isinstance(r, dict):
        return ["obj"]
    return ["dict", warn_enc(r, cur)]


# The bottom frame of the thread: a function of its own file and globals, so the generated frames
# and this one are the whole stack (the model's frame "<top>", line 3, globals k+2).
warn_TOPG = {"__name__": "top"}
exec(compile("def top(nxt, box, done, E=None):\n    try:\n        nxt()\n        box.append(['ok'])\n"
             "    except E as e:\n        box.append(['exc', type(e).__name__, str(e)])\n"
             "    finally:\n        done.release()\n", "<top>", "exec"), warn_TOPG)
warn_TOPG["top"].__defaults__ = (warn_EXC,)


def warn_run_call(case):
    isc = case["fn"] == "warn.call_c"
    mod = warn_c if isc else warn_py
    sys.modules['warnings'] = warn_c
    mod.filters[:] = []
    mod.defaultaction = "default"
    cur = warn_cver() if isc else mod._filters_version
    gls = [warn_mk_globals(s, cur) for s in case["globals"]]
    extra = [sys.__dict__, warn_py.__dict__, warn_TOPG]
    for g in extra:
        g.pop("__warningregistry__", None)
    shown = []
    mod._showwarnmsg = lambda m: shown.append(m)
    msg = case["msg"]
    message = (msg[1] if msg[0] == "s" else warn_LieU(msg[1]) if msg[0] == "lie" else
               warn_RaiseS(msg[1]) if msg[0] == "raise" else warn_RaiseA(msg[1]) if msg[0] == "raiseA" else
               warn_LieW(msg[1]) if msg[0] == "wlie" else (UserWarning if msg[1] == 1 else warn_W1)(msg[2]))
    c = case["cat"]
    category = (None if c[0] == "none" else warn_CALL_CATS[c[1]] if c[0] == "c" else
                "abc" if c[1] == "str" else warn_collections.OrderedDict())
    sk = case["skip"]
    skip = ['a'] if sk[0] == "o" else tuple(
        p[1] if p[0] == "s" else tuple(p[1]) if p[0] == "t" else 5 for p in sk[1])
    nxt = warn_functools.partial(mod.warn, message, category, case["sl"], skip_file_prefixes=skip)
    for fname, gi, blank in case["frames"]:
        ns = gls[gi]
        before = dict(ns)
        exec(compile("\n" * blank + "def _f(nxt):\n    return nxt()\n", fname, "exec"), ns)
        f = ns.pop("_f")
        for k in list(ns):
            if k not in before and k != "__builtins__":
                del ns[k]
        nxt = warn_functools.partial(f, nxt)
    done = warn_thread.allocate_lock()
    done.acquire()
    box = []

    warn_TOPG.pop("__warningregistry__", None)
    warn_thread.start_new_thread(warn_TOPG["top"], (nxt, box, done))
    done.acquire()
    out = box[0]
    if out[0] == "ok":
        out = ["ok", bool(shown)]
    else:
        out = [out[0], out[1], warn_norm(out[2])]
    sh = None
    if shown:
        m = shown[0]
        fn = "PYW" if m.filename == warn_py.__file__ else m.filename
        mo = m.module
        sh = [fn, m.lineno, mo if isinstance(mo, str) or mo is None else ["obj"]]
    regs = [warn_enc_reg(g, cur) for g in gls + extra]
    for g in extra:
        g.pop("__warningregistry__", None)
    for g in gls:
        g.pop("__builtins__", None)
    mod._showwarnmsg = warn_c._showwarnmsg if False else (lambda m: None)
    return {"ok": [out, sh, regs]}


# --- catch_warnings, the contexts, _showwarnmsg (Warn/Context.lean) ---
import contextvars as warn_contextvars  # noqa: E402
import io as warn_io  # noqa: E402



class warn_ErrFile:
    def __init__(self, exc):
        self.exc = exc

    def write(self, s):
        raise self.exc("write failed")


import types as warn_types  # noqa: E402

warn_OTHERMOD = warn_types.ModuleType("othermod")


def warn_gen_ctx(rng):
    ops = []
    ncw = 0
    for _ in range(rng.choice([2, 3, 4, 5, 6, 8])):
        r = rng.random()
        if r < .2 or ncw == 0:
            a = None if rng.random() < .6 else warn_gen_act(rng)
            ops.append(["new", rng.random() < .5, a, rng.choice([0, 1, 3, 12]), warn_gen_line(rng),
                        rng.random() < .3])
            ncw += 1
        elif r < .45:
            ops.append(["enter", rng.randrange(ncw)])
        elif r < .65:
            ops.append(["exit", rng.randrange(ncw)])
        elif r < .8:
            ops.append(["show", rng.randrange(100)])
        elif r < .88:
            ops.append(["sf", warn_gen_act(rng), rng.choice([0, 1, 3]), ["i", 0], rng.random() < .3])
        elif r < .95:
            ops.append(["setshow", rng.choice(["orig", "user", "noncallable", "deleted", "userraise"])])
        else:
            v = rng.choice(["ok", "ok", "nosys", "swap"])
            if rng.random() < .5:
                ops.append(["repr", rng.randrange(ncw), v])
            else:
                ops.append(["mrepr", rng.random() < .5, v])
    return {"fn": "warn.ctx", "use": rng.random() < .5,
            "filters": [warn_gen_elem(rng) for _ in range(rng.choice([0, 1, 2]))],
            "show": rng.choice(["orig", "orig", "orig", "user", "noncallable", "deleted", "userraise"]),
            "impl": rng.choice(["orig", "orig", "orig", "user", "noncallable", "userraise"]),
            "stderr": rng.choice(["ok", "ok", "ok", "none", "oserr", "keyerr", "brokenpipe", "unsupported",
                                  "myoserr", "yerr"]),
            "fmt": rng.choice(["raise", "deleted", "ret", "ret", "none", "show", "impl", "log"])
            if rng.random() < .3 else "orig", "ops": ops,
            **({"fdel": True} if rng.random() < .1 else {}),
            **({"getattr": {a: rng.choice(["key", "ae"]) for a in ["showwarning", "formatwarning", "filters"]
                            if rng.random() < .5}} if rng.random() < .2 else {})}


def warn_run_ctx(case):
    return warn_contextvars.copy_context().run(warn_run_ctx1, case)


def warn_run_ctx1(case):
    sys.modules['warnings'] = warn_c
    mod = warn_c
    old_use, old_stderr = warn_PYG["_use_context"], sys.stderr
    orig_show, orig_impl = warn_PYG["showwarning"], warn_PYG["_showwarnmsg_impl"]
    mod.showwarning, mod._showwarnmsg_impl = orig_show, orig_impl
    warn_PYG["_use_context"] = case["use"]
    shown = []
    def raising_hook(*a):
        raise ValueError("hook failed")
    hooks = {"user": lambda *a: shown.append(["hook", 1]), "noncallable": 5, "userraise": raising_hook}
    init = [warn_elem_mk(e) for e in case["filters"]]
    mod.filters = init
    if case.get("fdel"):
        del mod.filters
    if case["show"] == "deleted":
        del mod.showwarning
    elif case["show"] != "orig":
        mod.showwarning = hooks[case["show"]]
    if case["impl"] == "user":
        mod._showwarnmsg_impl = lambda m: shown.append(["hook", 2])
    elif case["impl"] == "userraise":
        mod._showwarnmsg_impl = raising_hook
    elif case["impl"] == "noncallable":
        mod._showwarnmsg_impl = 5
    err = warn_io.StringIO()
    sys.stderr = {"ok": err, "none": None, "oserr": warn_ErrFile(OSError),
                  "keyerr": warn_ErrFile(KeyError), "brokenpipe": warn_ErrFile(BrokenPipeError),
                  "unsupported": warn_ErrFile(warn_io.UnsupportedOperation),
                  "myoserr": warn_ErrFile(warn_MyOSError),
                  "yerr": warn_ErrFile(warn_mk_y)}[case["stderr"]]
    if case.get("fmt") == "raise":
        def raising_fmt(*a):
            raise ValueError("fmt failed")
        mod.formatwarning = raising_fmt
    elif case.get("fmt") == "deleted":
        del mod.formatwarning
    elif case.get("fmt") in ("ret", "none", "show", "impl", "log"):
        mod.formatwarning = {"ret": lambda *a: "FMT\n", "none": lambda *a: None, "show": mod._showwarning_orig,
                             "impl": orig_impl, "log": [].append}[case["fmt"]]
    if "getattr" in case:
        warn_install_getattr(mod, case["getattr"])
    v0 = warn_cver()
    cws, logs, outs = [], [], []

    def logid(lst):
        for i, x in enumerate(logs):
            if x is lst:
                return i
        logs.append(lst)
        return len(logs) - 1
    try:
        for op in case["ops"]:
            k = op[0]
            try:
                if k == "new":
                    kw = {"record": op[1]}
                    if op[2] is not None:
                        kw.update(action=warn_act_mk(op[2]), category=warn_OBJS[op[3]],
                                  lineno=warn_line_mk(op[4]), append=op[5])
                    cws.append(mod.catch_warnings(**kw))
                    outs.append(["ok"])
                elif k == "enter":
                    log = cws[op[1]].__enter__()
                    outs.append(["ok", None if log is None else logid(log)])
                elif k == "exit":
                    cws[op[1]].__exit__(None, None, None)
                    outs.append(["ok"])
                elif k == "show":
                    sizes = [len(x) for x in logs]
                    n0, e0 = len(shown), err.tell()
                    m = mod.WarningMessage(str(op[1]), UserWarning, "f.py", 1)
                    warn_PYG["_showwarnmsg"](m)
                    grew = [i for i, x in enumerate(logs) if len(x) > sizes[i]]
                    if grew:
                        res = ["log", grew[0]]
                    elif len(shown) > n0:
                        res = shown[-1]
                    elif err.tell() > e0:
                        text = err.getvalue()[e0:]
                        res = ["written", "dflt" if text == warn_PYG["_formatwarnmsg_impl"](m) else ["s", text]]
                    else:
                        cand = None
                        impl = getattr(mod, "_showwarnmsg_impl", None)
                        if isinstance(getattr(impl, "__self__", None), list):
                            cand = impl.__self__
                        ctx = mod._get_context()
                        if cand is None and ctx.log is not None:
                            cand = ctx.log
                        res = ["log", logid(cand)] if cand is not None and m in cand else ["lost"]
                    outs.append(["ok", res])
                elif k == "sf":
                    mod.simplefilter(warn_act_mk(op[1]), warn_OBJS[op[2]], warn_line_mk(op[3]), op[4])
                    outs.append(["ok"])
                elif k == "setshow":
                    if op[1] == "deleted":
                        mod.__dict__.pop("showwarning", None)
                    else:
                        mod.showwarning = {"orig": mod._showwarning_orig, **hooks}[op[1]]
                    outs.append(["ok"])
                else:
                    cw = (cws[op[1]] if k == "repr" else
                          mod.catch_warnings(record=op[1], module=warn_OTHERMOD))
                    saved = sys.modules["warnings"]
                    if op[2] == "nosys":
                        del sys.modules["warnings"]
                    elif op[2] == "swap":
                        sys.modules["warnings"] = warn_OTHERMOD
                    try:
                        r = repr(cw)
                    finally:
                        sys.modules["warnings"] = saved
                    outs.append(["ok", r.replace(repr(warn_c), "<W>").replace(repr(warn_OTHERMOD), "<X>")])
            except warn_EXC as e:
                outs.append(["exc", type(e).__name__, str(e)])
        sw = mod.__dict__.get("showwarning", warn_SENT)
        swk = ("deleted" if sw is warn_SENT else "orig" if sw is mod._showwarning_orig else
               "user" if sw is hooks["user"] else "noncallable" if sw is hooks["noncallable"] else
               "userraise" if sw is raising_hook else "other")
        imp = mod._showwarnmsg_impl
        impk = ("orig" if imp is orig_impl else "noncallable" if isinstance(imp, int) else
                "userraise" if imp is raising_hook else
                ["log", logid(imp.__self__)] if isinstance(getattr(imp, "__self__", None), list) else "user")
        try:
            fin = [warn_elem_enc(e) for e in mod._get_filters()]
        except warn_EXC as e:
            fin = ["exc", type(e).__name__, str(e)]
        final = [fin, mod.__dict__.get("filters") is init, swk, impk,
                 warn_cver() - v0, [[str(getattr(x, "message", x)) for x in lg] for lg in logs]]
    finally:
        sys.stderr = old_stderr
        warn_PYG["_use_context"] = old_use
        mod.__dict__.pop("__getattr__", None)
        mod.showwarning, mod._showwarnmsg_impl = orig_show, orig_impl
        mod.formatwarning = warn_PYG["formatwarning"]
        mod.filters = []
    return {"ok": [outs, final]}


# --- formatting and showing, WarningMessage, _match_filename, deprecated, _deprecated and
# _warn_unawaited_coroutine (Warn/Fmt.lean, MatchFn.lean, Depr.lean, Unawaited.lean; DiffFmt.lean) ---
# Objects: None, a str, an int ({"i": n}, or {"p": k, "neg": b} for -/+10**k), or {"o": k}: k = 0..4
# are the objects of warn_FOBJ (their format/str/repr/bool/strip/write/__name__ are listed in
# DiffFmt.lean), 10..14 the categories of warn_FCAT, 5..7 the `message` objects of deprecated.
import inspect as warn_inspect  # noqa: E402


class warn_BE(BaseException):
    pass


warn_BE.__name__ = "BE"


class warn_MyOS(OSError):
    pass


warn_MyOS.__name__ = "MyOSError"
warn_FEXC = (Exception, warn_BE)
warn_ATT = []


class warn_O0:
    def __format__(self, spec):
        return "F0"

    def __str__(self):
        return "S0"

    def __repr__(self):
        return "R0"

    def __bool__(self):
        return True

    def strip(self):
        return "st0"

    def write(self, t):
        warn_ATT.append([0, t])


class warn_O1:
    def __format__(self, spec):
        raise ValueError("f1")

    def __str__(self):
        raise KeyError("s1")

    def __repr__(self):
        raise TypeError("r1")

    def __bool__(self):
        raise ZeroDivisionError("b1")

    def strip(self):
        raise IndexError("t1")

    def write(self, t):
        warn_ATT.append([1, t])
        raise OSError("w1")

    @property
    def __name__(self):
        raise RuntimeError("n1")


class warn_O2:
    __name__ = "nm2"

    def __format__(self, spec):
        return "F2"

    def __str__(self):
        return "S2"

    def __repr__(self):
        return "R2"

    def __bool__(self):
        return False

    def strip(self):
        return warn_FOBJ[0]

    def write(self, t):
        warn_ATT.append([2, t])
        raise ValueError("w2")


class warn_O3:
    def __format__(self, spec):
        return "F3"

    def __str__(self):
        return "S3"

    def __repr__(self):
        raise warn_BE("r3")

    def __bool__(self):
        return True

    def strip(self):
        return 7

    def write(self, t):
        warn_ATT.append([3, t])
        raise warn_MyOS("w3")

    @property
    def __name__(self):
        return 42


class warn_O4:
    def __format__(self, spec):
        return "F4"

    def __str__(self):
        return "S4"

    def __repr__(self):
        return "R4"

    def __bool__(self):
        return True

    def strip(self):
        return None

    def write(self, t):
        warn_ATT.append([4, t])
        raise warn_BE("w4")

    @property
    def __name__(self):
        raise AttributeError("a4")


for _i, _c in enumerate([warn_O0, warn_O1, warn_O2, warn_O3, warn_O4]):
    _c.__name__ = "O%d" % _i
warn_FOBJ = [warn_O0(), warn_O1(), warn_O2(), warn_O3(), warn_O4()]


class warn_FalsyMeta(type):
    def __bool__(cls):
        return False


class warn_BoolRaiseMeta(type):
    def __bool__(cls):
        raise warn_BE("cb")


class warn_NameRaiseMeta(type):
    @property
    def __name__(cls):
        raise RuntimeError("cn")


class warn_NameIntMeta(type):
    @property
    def __name__(cls):
        return 42


warn_FCAT = {10: UserWarning,
             11: warn_FalsyMeta("FW", (UserWarning,), {}),
             12: warn_BoolRaiseMeta("CB", (UserWarning,), {}),
             13: warn_NameRaiseMeta("CN", (UserWarning,), {}),
             14: warn_NameIntMeta("CI", (UserWarning,), {})}


class warn_StrSub(str):
    pass


class warn_LieStr:
    @property
    def __class__(self):
        return str


class warn_RaiseCls:
    @property
    def __class__(self):
        raise RuntimeError("cls")


warn_DMSG = {5: warn_StrSub("sub"), 6: warn_LieStr(), 7: warn_RaiseCls()}


def warn_fobj(v):
    if v is None:
        return None
    if isinstance(v, str):
        return v
    if "i" in v:
        return v["i"]
    if "p" in v:
        return -(10 ** v["p"]) if v["neg"] else 10 ** v["p"]
    k = v["o"]
    if k < 5:
        return warn_FOBJ[k]
    if k < 10:
        return warn_DMSG[k]
    return warn_FCAT[k]


def warn_fenc(x):
    """Encode an object the harness made (or a str/int/None the code made)."""
    if x is None:
        return None
    if type(x) is str:
        return x
    if type(x) is int:
        return {"i": x} if abs(x) < 10 ** 300 else {"big": True}
    for i, o in enumerate(warn_FOBJ):
        if x is o:
            return {"o": i}
    for k, o in list(warn_DMSG.items()) + list(warn_FCAT.items()):
        if x is o:
            return {"o": k}
    return {"other": type(x).__name__}


def warn_fexc(e):
    return ["exc", type(e).__name__, str(e)]


WARN_SCHARS = ["a", "b", " ", "\t", "　", "\x85", "\x1c", "\n", "\r", "'", '"', "\\", "é", " ", "x",
               "<", ">", ".", "/", "\x00", "\x7f", "\U0001F600"]


def warn_gen_s(rng, n=6):
    return "".join(rng.choice(WARN_SCHARS) for _ in range(rng.randint(0, n)))


def warn_gen_o(rng, objs=(0, 1, 2, 3, 4)):
    k = rng.random()
    if k < .15:
        return None
    if k < .45:
        return warn_gen_s(rng)
    if k < .6:
        r = rng.random()
        if r < .1:
            return {"p": rng.choice([4299, 4300, 5000]), "neg": rng.random() < .5}
        return {"i": rng.choice([0, 1, -1, 7, 2**63, -2**63, 10**20, rng.randint(-50, 50)])}
    return {"o": rng.choice(objs)}


def warn_gen_cat(rng):
    k = rng.random()
    if k < .6:
        return {"o": rng.choice([10, 10, 11, 12, 13, 14])}
    return warn_gen_o(rng)


def warn_gen_lc(rng):
    return rng.choice(["none", "raise", "be", "empty", "text", "text", "obj2", "obj0", "obj3"])


def warn_gen_frames(rng):
    return [[warn_gen_o(rng), warn_gen_o(rng)] for _ in range(rng.randint(0, 3))]


def warn_gen_fmt(rng):
    fn = rng.choice(["fmt", "fimpl", "show", "wm"])
    c = {"fn": "warn." + fn, "message": warn_gen_o(rng), "category": warn_gen_cat(rng),
         "filename": warn_gen_o(rng), "lineno": warn_gen_o(rng),
         "line": None if rng.random() < .4 else warn_gen_o(rng), "lc": warn_gen_lc(rng)}
    if fn in ("fimpl", "wm"):
        c["source"] = None if rng.random() < .3 else warn_gen_o(rng)
        c["tm"] = rng.choice(["none", "off", "onnone", "raisetr", "betr", "tb", "tb", "raisetb", "betb", "offtb"])
        c["frames"] = warn_gen_frames(rng)
    if fn == "wm":
        c["file"] = warn_gen_o(rng)
        c["module"] = warn_gen_o(rng)
        c["sub"] = rng.random() < .2
    if fn == "show":
        c["file"] = None if rng.random() < .5 else warn_gen_o(rng)
        c["ctx"] = rng.choice(["global", "global", "fresh", "list", "missing", "missingctx"])
        c["stderr"] = rng.choice([None, "del", {"o": 0}, {"o": 0}, {"o": 1}, {"o": 2}, {"o": 3}, {"o": 4}, "s"])
        if rng.random() < .1:
            # a fresh interpreter with -X context_aware_warnings=1 and the real catch_warnings:
            # plain arguments only (the harness objects do not exist there)
            c.update({"ctx": rng.choice(["aw_missing", "aw_missing", "aw_record", "aw_gmissing"]),
                      "message": warn_gen_plain(rng), "category": rng.choice([{"o": 10}, {"o": 10}, None, "x", ""]),
                      "filename": warn_gen_plain(rng), "lineno": warn_gen_plain(rng),
                      "line": None if rng.random() < .5 else warn_gen_plain(rng), "file": None, "stderr": None})
    return c


def warn_gen_plain(rng):
    k = rng.random()
    if k < .2:
        return None
    if k < .7:
        return warn_gen_s(rng)
    return {"i": rng.choice([0, 1, -1, 7, 2**63, rng.randint(-50, 50)])}


# showwarning in a fresh interpreter with context-aware warnings: the current context inside
# catch_warnings is a _Context (Fmt.CtxCls), outside it the _GlobalContext
WARN_AW_SCRIPT = r"""
import sys, json, warnings
c = json.loads(sys.argv[1])
assert sys.flags.context_aware_warnings
def obj(v):
    if v is None or isinstance(v, str):
        return v
    if "i" in v:
        return v["i"]
    return UserWarning
def enc(x):
    if x is None or type(x) is str:
        return x
    if type(x) is int:
        return {"i": x}
    if x is UserWarning:
        return {"o": 10}
    return {"other": type(x).__name__}
a = [obj(c[k]) for k in ("message", "category", "filename", "lineno")]
line = obj(c["line"])
mode = c["ctx"]
try:
    if mode == "aw_record":
        with warnings.catch_warnings(record=True) as w:
            warnings.showwarning(*a, None, line)
        m = w[0]
        r = ["ok", ["logged", len(w)] + [enc(getattr(m, k)) for k in
             ("message", "category", "filename", "lineno", "file", "line", "source", "module", "_category_name")]]
    elif mode == "aw_missing":
        with warnings.catch_warnings():
            ctx = warnings._get_context()
            del ctx.log
            try:
                warnings.showwarning(*a, None, line)
                r = ["ok", ["done"]]
            finally:
                ctx.log = None
    else:
        ctx = warnings._get_context()
        del ctx.log
        try:
            warnings.showwarning(*a, None, line)
            r = ["ok", ["done"]]
        finally:
            ctx.log = None
except Exception as e:
    r = ["exc", type(e).__name__, str(e)]
print(json.dumps(r))
"""


def warn_run_aw(case):
    p = warn_subprocess.run([sys.executable, "-I", "-X", "context_aware_warnings=1", "-c", WARN_AW_SCRIPT,
                             warn_json.dumps(case)], capture_output=True, text=True,
                            env={k: v for k, v in warn_os.environ.items() if k != "PYTHONWARNINGS"})
    if p.returncode != 0:
        return {"ok": [["crash", p.stderr[-300:]], []]}
    return {"ok": [warn_json.loads(p.stdout), []]}


class warn_FakeMod:
    pass


def warn_fake_getline(kind):
    def getline(fn, ln, module_globals=None):
        if kind == "raise":
            raise ValueError("lc")
        if kind == "be":
            raise warn_BE("lc")
        if kind == "empty":
            return ""
        if kind == "obj2":
            return warn_FOBJ[2]
        if kind == "obj0":
            return warn_FOBJ[0]
        if kind == "obj3":
            return warn_FOBJ[3]
        return "  code " + (fn if type(fn) is str else "?") + " \t"
    return getline


def warn_fake_tm(kind, frames):
    m = warn_FakeMod()
    fr = [warn_types.SimpleNamespace(filename=warn_fobj(a), lineno=warn_fobj(b)) for a, b in frames]

    def is_tracing():
        if kind == "raisetr":
            raise ValueError("tr")
        if kind == "betr":
            raise warn_BE("tr")
        return kind not in ("off", "offtb")

    def get_object_traceback(src):
        if kind == "raisetb":
            raise KeyError("tb")
        if kind == "betb":
            raise warn_BE("tb")
        return fr if kind in ("tb", "offtb") else None
    m.is_tracing = is_tracing
    m.get_object_traceback = get_object_traceback
    return m


class warn_SubWM(warn_py.WarningMessage):
    def __str__(self):
        return "SUB"


def warn_run_fmt(case):
    if case.get("ctx", "").startswith("aw_"):
        return warn_run_aw(case)
    saved = {k: sys.modules.get(k, warn_SENT) for k in ("linecache", "tracemalloc")}
    saved_err = sys.stderr
    saved_ctx = warn_py.__dict__.get("_get_context")
    warn_ATT.clear()
    try:
        if case["lc"] == "none":
            sys.modules["linecache"] = None
        else:
            lm = warn_FakeMod()
            lm.getline = warn_fake_getline(case["lc"])
            sys.modules["linecache"] = lm
        tm = case.get("tm", "none")
        sys.modules["tracemalloc"] = None if tm == "none" else warn_fake_tm(tm, case.get("frames", []))
        a = [warn_fobj(case[k]) for k in ("message", "category", "filename", "lineno")]
        line = warn_fobj(case["line"])
        fn = case["fn"]
        try:
            if fn == "warn.fmt":
                r = ["ok", warn_py.formatwarning(*a, line=line)]
            elif fn == "warn.fimpl":
                m = warn_py.WarningMessage(*a, None, line, warn_fobj(case["source"]))
                r = ["ok", warn_py._formatwarnmsg_impl(m)]
            elif fn == "warn.wm":
                cls = warn_SubWM if case["sub"] else warn_py.WarningMessage
                m = cls(*a, warn_fobj(case["file"]), line, warn_fobj(case["source"]), warn_fobj(case["module"]))
                outs = [warn_fenc(m._category_name)]
                for f in (lambda: m.__str__() if not case["sub"] else warn_py.WarningMessage.__str__(m), m.__repr__):
                    try:
                        outs.append(["ok", f()])
                    except warn_FEXC as e:
                        outs.append(warn_fexc(e))
                r = ["ok", outs]
            else:
                ctx = case["ctx"]
                if ctx == "list":
                    c = warn_py._Context([])
                    c.log = []
                elif ctx == "missing":
                    c = object.__new__(warn_py._GlobalContext)
                elif ctx == "missingctx":
                    c = warn_py._Context([])
                    del c.log
                elif ctx == "fresh":
                    c = warn_py._GlobalContext()
                else:
                    c = warn_py._global_context
                warn_py._get_context = lambda: c
                se = case["stderr"]
                if se == "del":
                    del sys.stderr
                else:
                    sys.stderr = "s" if se == "s" else warn_fobj(se)
                try:
                    warn_py.showwarning(*a, warn_fobj(case["file"]), line)
                finally:
                    sys.stderr = saved_err
                if ctx == "list":
                    m = c.log[0]
                    r = ["ok", ["logged", len(c.log)] + [warn_fenc(getattr(m, k)) for k in
                                                        ("message", "category", "filename", "lineno", "file",
                                                         "line", "source", "module", "_category_name")]]
                else:
                    r = ["ok", ["done"]]
        except warn_FEXC as e:
            r = warn_fexc(e)
        return {"ok": [r, list(warn_ATT)]}
    finally:
        sys.stderr = saved_err
        for k, v in saved.items():
            if v is warn_SENT:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
        if saved_ctx is not None:
            warn_py._get_context = saved_ctx


# _match_filename
WARN_MF_PARTS = ["pkg", "mod", "a.b", "__init__", "x", "İ", "K", "M", "P", "init", ""]
WARN_MF_SEPS = ["/", "\\", ".", ""]
WARN_MF_SUF = [".py", ".PY", ".Py", ".pyw", ".PYW", ".pyc", "", "", "py", ".pyK", "/__init__.py", "\\__INIT__.py",
               "/__init__", "\\__init__.pyw", ".pYw"]


def warn_gen_mf_name(rng):
    k = rng.random()
    if k < .08:
        return ""
    if k < .18:
        return rng.choice(["<string>", "<", ">", "<x", "x>", "<>", "<a.py>"])
    s = ""
    for _ in range(rng.randint(0, 3)):
        s += rng.choice(WARN_MF_PARTS) + rng.choice(WARN_MF_SEPS)
    return s + rng.choice(WARN_MF_PARTS) + rng.choice(WARN_MF_SUF)


def warn_gen_mf(rng):
    tgt = rng.choice(["mod", "pkg", "pkg.mod", "x", "a", "b", "__init__", "pkg.mod.py", "<unknown>", "<string>",
                      "", "İ", "P"])
    pk = rng.choice(["lit", "lit", "end", "end", "caret", "any", "fake"])
    p = [pk, tgt]
    if pk == "fake":
        p.append(rng.choice(["f", "raise", "braise", "t"]))
    return {"fn": "warn.mf", "pat": p, "filename": warn_gen_mf_name(rng), "win": rng.random() < .4}


class warn_FalsyMatch:
    def __bool__(self):
        return False


class warn_RaiseBoolMatch:
    def __bool__(self):
        raise warn_BE("mb")


class warn_TrueMatch:
    pass


class warn_FakePat:
    def __init__(self, tgt, kind):
        self.tgt, self.kind = tgt, kind

    def match(self, s, pos=None):
        if not s[pos or 0:].startswith(self.tgt):
            return None
        if self.kind == "raise":
            raise ValueError("pm")
        return {"f": warn_FalsyMatch, "braise": warn_RaiseBoolMatch, "t": warn_TrueMatch}[self.kind]()


def warn_run_mf(case):
    pk, tgt = case["pat"][0], case["pat"][1]
    if pk == "lit":
        p = warn_re.compile(warn_re.escape(tgt))
    elif pk == "end":
        p = warn_re.compile(warn_re.escape(tgt) + r"\z")
    elif pk == "caret":
        p = warn_re.compile("^" + warn_re.escape(tgt))
    elif pk == "any":
        p = warn_re.compile(".*")
    else:
        p = warn_FakePat(tgt, case["pat"][2])
    try:
        r = ["ok", warn_py._match_filename(p, case["filename"], MS_WINDOWS=case["win"])]
    except warn_FEXC as e:
        r = warn_fexc(e)
    return {"ok": r}


# deprecated.__init__, deprecated.__call__ and what it installs
def warn_gen_depinit(rng):
    return {"fn": "warn.depinit", "message": warn_gen_o(rng, (0, 1, 5, 6, 7)), "category": warn_gen_o(rng),
            "stacklevel": warn_gen_o(rng)}


def warn_run_depinit(case):
    try:
        d = warn_py.deprecated(warn_fobj(case["message"]), category=warn_fobj(case["category"]),
                               stacklevel=warn_fobj(case["stacklevel"]))
        r = ["ok", [warn_fenc(d.message), warn_fenc(d.category), warn_fenc(d.stacklevel)]]
    except warn_FEXC as e:
        r = warn_fexc(e)
    return {"ok": r}


WARN_DEP_ARGS = ["plain", "newc", "isub", "isubsm", "int", "func", "afunc", "builtin", "five", "bad", "str", "lam"]


def warn_gen_depcall(rng):
    return {"fn": "warn.depcall", "arg": rng.choice(WARN_DEP_ARGS),
            "msg": rng.choice(["m", "use B", "", "é'\""]),
            "category": rng.choice(["DW", "DW", "UW", None]),
            "stacklevel": rng.choice([{"i": 1}, {"i": 1}, {"i": 2}, {"i": 0}, {"i": -1}, None, "x",
                                      {"i": 10**30}, {"o": 0}])}


def warn_mk_dep_arg(kind):
    if kind == "plain":
        class P:
            pass
        return P
    if kind == "newc":
        class N:
            def __new__(cls, *a, **k):
                return super().__new__(cls)
        return N
    if kind == "isub":
        class I:
            def __init_subclass__(cls, **kw):
                super().__init_subclass__(**kw)
        return I
    if kind == "isubsm":
        class J:
            @staticmethod
            def __init_subclass__(*a, **kw):
                return None
        return J
    if kind == "int":
        return int
    if kind == "func":
        def f(x=0):
            return x + 1
        return f
    if kind == "afunc":
        async def g(x=0):
            return x
        return g
    if kind == "builtin":
        return len
    if kind == "five":
        return 5
    if kind == "bad":
        return warn_FOBJ[1]
    if kind == "str":
        return "s"
    return lambda x=0: x + 2


def warn_run_depcall(case):
    calls = []

    def rec_warn(message, category=None, stacklevel=1, source=None, *, skip_file_prefixes=()):
        calls.append([warn_fenc(message), None if category is None else category.__name__, warn_fenc(stacklevel)])
    saved = warn_py.__dict__["warn"]
    warn_py.warn = rec_warn
    try:
        cat = {"DW": DeprecationWarning, "UW": UserWarning, None: None}[case["category"]]
        arg = warn_mk_dep_arg(case["arg"])
        steps = []
        try:
            d = warn_py.deprecated(case["msg"], category=cat, stacklevel=warn_fobj(case["stacklevel"]))
            res = d(arg)
            kind = ("same" if res is arg else "wrapper")
            steps.append(["ok", kind])
        except warn_FEXC as e:
            steps.append(warn_fexc(e))
            res = None
        dep = getattr(arg, "__deprecated__", None) if case["arg"] not in ("int", "builtin") else None
        steps.append(dep)
        if res is not None:
            if isinstance(res, type):
                for thunk in (lambda: res(), lambda: res(1), lambda: type("S", (res,), {}),
                              lambda: type("S", (res,), {})()):
                    try:
                        thunk()
                        steps.append(["ok"])
                    except warn_FEXC as e:
                        steps.append(warn_fexc(e))
                    steps.append(list(calls))
                    calls.clear()
            elif callable(res):
                steps.append(warn_inspect.iscoroutinefunction(res))
                try:
                    v = res(1)
                    if warn_inspect.iscoroutine(v):
                        v.close()
                        v = "coro"
                    steps.append(["ok", v])
                except warn_FEXC as e:
                    steps.append(warn_fexc(e))
                steps.append(list(calls))
                calls.clear()
        return {"ok": steps}
    finally:
        warn_py.warn = saved
        warn_FOBJ[1].__dict__.pop("__deprecated__", None)


# _deprecated
def warn_gen_depfn(rng):
    def comp():
        return rng.choice([0, 1, 2, 3, 14, 15, 16, -1, 10**20])
    rem = [comp() for _ in range(rng.choice([0, 1, 2, 2, 2, 2, 3]))]
    if rem and rng.random() < .05:
        rem[0] = {"p": 5000}
    return {"fn": "warn.depfn", "name": warn_gen_s(rng, 4) or "n",
            "message": rng.choice([None, None, "custom {name}:{remove}", "{name!r}|{remove}", "{nope}"]),
            "remove": rem,
            "ver": [rng.choice([2, 3, 4]), rng.choice([13, 14, 15, 16]), 2,
                    rng.choice(["alpha", "beta", "candidate", "final"]), 0]}


def warn_run_depfn(case):
    calls = []

    def rec_warn(message, category=None, stacklevel=1, source=None, *, skip_file_prefixes=()):
        calls.append([message, category.__name__, stacklevel])
    saved = warn_py.__dict__["warn"]
    warn_py.warn = rec_warn
    try:
        rem = tuple(10 ** 5000 if isinstance(x, dict) else x for x in case["remove"])
        kw = {} if case["message"] is None else {"message": case["message"]}
        try:
            warn_py._deprecated(case["name"], remove=rem, _version=tuple(case["ver"]), **kw)
            r = ["ok", calls]
        except warn_FEXC as e:
            r = warn_fexc(e)
        return {"ok": r}
    finally:
        warn_py.warn = saved


# _warn_unawaited_coroutine
def warn_gen_unaw(rng):
    fns = ["a.py", "<stdin-3>", "<stdin>", "<stdin-", "b"]
    names = ["f", "<module>", "g"]
    if rng.random() < .3:
        origin = None
    else:
        origin = []
        for _ in range(rng.randint(0, 7)):
            if origin and rng.random() < .5:
                origin.append(list(origin[-1]))
            else:
                origin.append([rng.choice(fns), rng.choice([1, 2, 3]), rng.choice(names)])
    return {"fn": "warn.unaw", "qualname": rng.choice(["co", "A.co", "é"]), "origin": origin,
            "lc": rng.choice(["ok", "ok", "ok", "raise"]), "imp": rng.random() < .05,
            "lines": {f"{fn}:{ln}": warn_gen_s(rng, 8) for fn in fns for ln in (1, 2, 3)}}


def warn_run_unaw(case):
    calls = []

    def rec_warn(message, category=None, stacklevel=1, source=None, *, skip_file_prefixes=()):
        calls.append([message, category.__name__, stacklevel, source is coro])  # noqa: F821
    saved = warn_py.__dict__["warn"]
    saved_mods = {k: sys.modules.get(k, warn_SENT) for k in ("linecache", "traceback")}
    coro = warn_types.SimpleNamespace(__qualname__=case["qualname"],
                                      cr_origin=None if case["origin"] is None else tuple(tuple(t) for t in case["origin"]))
    warn_py.warn = rec_warn
    try:
        lm = warn_FakeMod()

        def getline(fn, ln):
            if case["lc"] == "raise" and ln == 3:
                raise ValueError("gl")
            return case["lines"][f"{fn}:{ln}"]
        lm.getline = getline
        sys.modules["linecache"] = lm
        if case["imp"]:
            sys.modules["traceback"] = None
        try:
            warn_py._warn_unawaited_coroutine(coro)
            r = ["ok", calls]
        except warn_FEXC as e:
            r = warn_fexc(e)
        return {"ok": r}
    finally:
        warn_py.warn = saved
        for k, v in saved_mods.items():
            if v is warn_SENT:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v


def warn_gen_fmtarea(rng):
    k = rng.random()
    if k < .45:
        return warn_gen_fmt(rng)
    if k < .6:
        return warn_gen_mf(rng)
    if k < .67:
        return warn_gen_depinit(rng)
    if k < .8:
        return warn_gen_depcall(rng)
    if k < .87:
        return warn_gen_depfn(rng)
    if k < .94:
        return warn_gen_unaw(rng)
    return warn_gen_cshow(rng)


def warn_cpify(x):
    """Every str as its code points: the line protocol splits on U+2028, U+0085 and the like."""
    if isinstance(x, str):
        return {"cp": [ord(c) for c in x]}
    if isinstance(x, list):
        return [warn_cpify(y) for y in x]
    if isinstance(x, dict):
        return {k: warn_cpify(v) for k, v in x.items()}
    return x


def warn_run_fmtarea(case):
    return warn_cpify(warn_run_fmtarea1(case))


def warn_run_fmtarea1(case):
    fn = case["fn"]
    if fn == "warn.mf":
        return warn_run_mf(case)
    if fn == "warn.depinit":
        return warn_run_depinit(case)
    if fn == "warn.depcall":
        return warn_run_depcall(case)
    if fn == "warn.depfn":
        return warn_run_depfn(case)
    if fn == "warn.unaw":
        return warn_run_unaw(case)
    if fn == "warn.cshow":
        return warn_run_cshow(case)
    return warn_run_fmt(case)


# --- C show_warning, the fallback printer (Warn/ShowC.lean, DiffShowC.lean), in a fresh interpreter
# whose warnings._showwarnmsg is deleted: warn_explicit(text, category, filename, lineno, module='m',
# module_globals=G) with an "always" filter. Objects: text 20 (str raises), 21 (str is 'T21');
# categories 30 UserWarning, 31 (__name__ raises), 32 (__name__ is 42), 33 (__name__ is object 20); sys.stderr a recorder
# (its write raises OSError for the text `fail`), None, deleted, or a str. G's loader gives the lines
# `src`; the file wcs_m.py in the working directory has the lines `file`. The file name is an exact str or
# an instance of a str subclass (`fnsub`) whose __str__ is inherited, returns 'OTHER', '<string>', a str
# subclass 'SUB', raises ValueError, or returns 5.
WARN_CS_CHARS = ["x", "=", "1", " ", " ", "\t", "#", "é", "　", "y"]
WARN_CS_FCHARS = WARN_CS_CHARS + ["\x0c", "\x0b", "\x85", " ", "\xa0"]


def warn_gen_csline(rng, chars):
    return "".join(rng.choice(chars) for _ in range(rng.randint(0, 6)))


def warn_gen_cshow(rng):
    c = {"fn": "warn.cshow",
         "text": rng.choice([None, "hello", "", "a b", {"i": rng.choice([0, -7, 2**64])}, {"o": 20}, {"o": 21}]),
         "category": {"o": rng.choice([30] * 8 + [31, 32, 33])},
         "filename": rng.choice(["wcs_m.py", "wcs_m.py", "nofile.py", "<string>", "<wcs_m.py>", "", "<x"]),
         "lineno": rng.choice([-1, 0, 1, 1, 2, 2, 3, 4, 5, 7, 2**31 - 1, -2**31]),
         "stderr": rng.choice(["rec"] * 12 + ["none", "del", "s"]),
         "fnsub": rng.choice(["exact"] * 6 + ["same", "other", "ang", "sub", "raise", "nonstr"]),
         "mg": rng.random() < .5,
         "src": [warn_gen_csline(rng, WARN_CS_CHARS) for _ in range(rng.randint(0, 5))] + ["end"],
         "file": None if rng.random() < .2 else
         [warn_gen_csline(rng, WARN_CS_FCHARS) for _ in range(rng.randint(0, 5))] + ["end"]}
    c["fail"] = rng.choice([None] * 10 + [c["filename"], ":%d: " % c["lineno"], ": ", "\n", "  ", "UserWarning",
                            "hello", "T21", "42", "None", "OTHER", "SUB", "<string>", rng.choice(c["src"]),
                            rng.choice(c["file"] or ["end"]).lstrip(" \t\x0c")])
    return c


WARN_CS_SCRIPT = r"""
import sys, json, types, warnings
c = json.loads(sys.argv[1])
class BadName(type):
    @property
    def __name__(cls):
        raise RuntimeError("cn")
class IntName(type):
    @property
    def __name__(cls):
        return 42
class W31(UserWarning, metaclass=BadName):
    pass
class W32(UserWarning, metaclass=IntName):
    pass
class StrName(type):
    @property
    def __name__(cls):
        return T20()
class W33(UserWarning, metaclass=StrName):
    pass
class T20:
    def __str__(self):
        raise ValueError("t20")
class T21:
    def __str__(self):
        return "T21"
OBJ = {20: T20(), 21: T21(), 30: UserWarning, 31: W31, 32: W32, 33: W33}
class FSame(str):
    pass
class FOther(str):
    def __str__(self):
        return "OTHER"
class FAng(str):
    def __str__(self):
        return "<string>"
class Plain(str):
    pass
class FSub(str):
    def __str__(self):
        return Plain("SUB")
class FRaise(str):
    def __str__(self):
        raise ValueError("fs")
class FNonStr(str):
    def __str__(self):
        return 5
FN = {"exact": str, "same": FSame, "other": FOther, "ang": FAng, "sub": FSub, "raise": FRaise,
      "nonstr": FNonStr}
def obj(v):
    if v is None or isinstance(v, str):
        return v
    if "i" in v:
        return v["i"]
    return OBJ[v["o"]]
out = []
fail = c["fail"]
class Rec:
    def write(self, s):
        if s == fail:
            raise OSError("w")
        out.append(str.__str__(s))
G = None
if c["mg"]:
    src = "\n".join(c["src"])
    class L:
        def get_source(self, name):
            return src
    ld = L()
    G = {"__name__": "m", "__loader__": ld, "__spec__": types.SimpleNamespace(name="m", loader=ld)}
warnings.simplefilter("always")
del warnings._showwarnmsg
se = c["stderr"]
saved = sys.stderr
if se == "rec":
    sys.stderr = Rec()
elif se == "none":
    sys.stderr = None
elif se == "del":
    del sys.stderr
else:
    sys.stderr = "s"
try:
    warnings.warn_explicit(obj(c["text"]), obj(c["category"]), FN[c.get("fnsub", "exact")](c["filename"]),
                           c["lineno"], module="m",
                           registry=None, module_globals=G)
    r = "ok"
except BaseException as e:
    r = type(e).__name__
sys.stderr = saved
print(json.dumps({"written": out, "r": r}))
"""
warn_CS_DIR = None


def warn_run_cshow(case):
    global warn_CS_DIR
    if warn_CS_DIR is None:
        import tempfile
        warn_CS_DIR = tempfile.mkdtemp(prefix="warn_cs_")
    path = warn_os.path.join(warn_CS_DIR, "wcs_m.py")
    if case["file"] is None:
        if warn_os.path.exists(path):
            warn_os.remove(path)
    else:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(case["file"]) + "\n")
    p = warn_subprocess.run([sys.executable, "-I", "-c", WARN_CS_SCRIPT, warn_json.dumps(case)], capture_output=True,
                            text=True, cwd=warn_CS_DIR,
                            env={k: v for k, v in warn_os.environ.items() if k != "PYTHONWARNINGS"})
    if p.returncode != 0 or p.stderr not in ("", "lost sys.stderr\n"):
        return {"ok": ["crash", p.returncode, p.stderr[-300:]]}
    d = warn_json.loads(p.stdout)
    return {"ok": [d["written"], p.stderr == "lost sys.stderr\n", d["r"]]}


# --- the C API (Warn/Capi.lean, DiffCapi.lean): PyErr_WarnEx, PyErr_Warn, PyErr_WarnFormat,
# PyErr_ResourceWarning, PyErr_WarnExplicitObject, PyErr_WarnExplicit, PyErr_WarnExplicitFormat through
# ctypes (a private PyDLL handle per function), the unawaited async generator method and coroutine
# warnings through real objects dropped from a generated stack, get_source_line through
# _warnings.warn_explicit(module_globals=G) with a patched _bless_my_loader, and the fork hooks through
# os.fork. Only under WARN_CAPI=1. Categories (index): 1 UserWarning, 3 DeprecationWarning, 5 BadInit,
# 8 ResourceWarning, 9 RuntimeWarning, 10 the int 5, 11 ValueError, 12 W1; sources: 0..2 objects,
# 100 the async generator, 101 the coroutine. Every case runs with empty filters and a chosen
# defaultaction; _showwarnmsg records.
import ctypes as warn_ctypes  # noqa: E402
import io as warn_cio  # noqa: E402
import builtins as warn_builtins  # noqa: E402

warn_CAPI_CATS = {1: UserWarning, 3: DeprecationWarning, 5: warn_BadInit, 8: ResourceWarning, 9: RuntimeWarning,
                  10: 5, 11: ValueError, 12: warn_W1}
warn_CAPI_SRCS = [type("Src%d" % i, (), {})() for i in range(3)]
warn_CAPI_ACTS = ["default", "default", "always", "ignore", "error", "error", "once", "module"]
warn_CAPI_SL = [-2**63, -2**40, -1, 0, 1, 1, 1, 2, 2, 3, 4, 2**31, 2**63 - 1]
warn_CAPI_TXT = [b"m", b"ab", b"", b"caf\xc3\xa9", b"\xe2\x80\xa8x", b"\xc2\x85", b"a\x80b", b"\xff", b"\xed\xa0\x80",
                 b"\xe2\x82", b"\xf0\x9f\x98\x80", b"\xc0\xaf", b"x%y"]


# a bottom frame like warn_TOPG["top"] that keeps the call's return value (nxt() is on line 3)
exec(compile("def topr(nxt, box, done, E=None):\n    try:\n        r = nxt()\n        box.append(['ok', r])\n"
             "    except E as e:\n        box.append(['exc', type(e).__name__, str(e)])\n"
             "    finally:\n        done.release()\n", "<top>", "exec"), warn_TOPG)
warn_TOPG["topr"].__defaults__ = (warn_EXC,)


def warn_capi_fn(name, restype=warn_ctypes.c_int, argtypes=None):
    f = getattr(warn_ctypes.PyDLL(None), name)
    f.restype = restype
    if argtypes is not None:
        f.argtypes = argtypes
    return f


def warn_capi_ptr(o):
    return warn_ctypes.c_void_p(None if o is None else id(o))


def warn_capi_cat(c):
    return None if c is None else warn_CAPI_CATS[c]


def warn_capi_catidx(k):
    for i, c in warn_CAPI_CATS.items():
        if c is k:
            return i
    return -1


class warn_CapiObj:
    """%S / %R arguments: str() and repr() give a text, raise, or return a non-str."""

    def __init__(self, s, r):
        self.s, self.r = s, r

    def __str__(self):
        return warn_capi_beh(self.s)

    def __repr__(self):
        return warn_capi_beh(self.r)


def warn_capi_beh(b):
    if b[0] == "t":
        return b[1]
    if b[0] == "ve":
        raise ValueError(b[1])
    if b[0] == "rt":
        raise RuntimeError(b[1])
    return 5


warn_CAPI_BEH = [["t", "S0"], ["t", "é\u2028"], ["t", ""], ["ve", "sv"], ["rt", "sr"], ["int"]]


def warn_capi_gen_fmt(rng):
    ps = []
    for _ in range(rng.randint(0, 4)):
        k = rng.random()
        if k < .3:
            lit = rng.choice([b"a", b"x y", b"!", b"\xc3\xa9", b"\x7f", b"\x80"]) if rng.random() < .2 else \
                rng.choice([b"a", b"x y", b"!", b"m=", b"<", b"'"])
            ps.append(["lit", list(lit)])
        elif k < .37:
            ps.append(["pct"])
        elif k < .5:
            ps.append(["s", list(rng.choice(warn_CAPI_TXT))])
        elif k < .62:
            ps.append(["d", rng.choice([0, 1, -1, 42, 2**31 - 1, -2**31])])
        elif k < .72:
            ps.append(["U", rng.choice(["u", "é", "", "\u2028"])])
        else:
            ps.append([rng.choice(["S", "R"]), rng.randrange(len(warn_CAPI_BEH)), rng.randrange(len(warn_CAPI_BEH))])
    return ps


def warn_capi_fmt_args(ps):
    fmt = b""
    args = []
    for p in ps:
        if p[0] == "lit":
            fmt += bytes(p[1])
        elif p[0] == "pct":
            fmt += b"%%"
        elif p[0] == "s":
            fmt += b"%s"
            args.append(warn_ctypes.c_char_p(bytes(p[1])))
        elif p[0] == "d":
            fmt += b"%d"
            args.append(warn_ctypes.c_int(p[1]))
        elif p[0] == "U":
            fmt += b"%U"
            args.append(warn_ctypes.py_object(p[1]))
        else:
            fmt += b"%" + p[0].encode()
            args.append(warn_ctypes.py_object(warn_CapiObj(warn_CAPI_BEH[p[1]], warn_CAPI_BEH[p[2]])))
    return fmt, args


def warn_capi_gen_stack(rng, case):
    ng = rng.choice([1, 2, 3])
    case["globals"] = [[rng.choice(["m", "m", "n", "none", "obj", "missing"]),
                        rng.choice(["missing", "missing", "empty", "stale", "none", "obj"])] for _ in range(ng)]
    case["frames"] = [[rng.choice(warn_FNAMES), rng.randrange(ng), rng.randrange(3)]
                      for _ in range(rng.choice([0, 1, 1, 2, 3, 4]))]
    case["act"] = rng.choice(warn_CAPI_ACTS)
    return case


def warn_capi_gen_cat(rng, null=True):
    return rng.choice(([None, None] if null else []) + [1, 3, 5, 8, 9, 9, 10, 11])


warn_CAPI_QUAL = [["p", "q"], ["p", "f.<locals>.g"], ["p", "é"], ["rr", "q"], ["sr", "q"]]
warn_CAPI_UFN = ["ok", "ok", "rw", "rwsub", "ve", "del", "ga", "gae"]


def warn_gen_capi(rng):
    k = rng.random()
    if k < .2:
        return warn_capi_gen_stack(rng, {"fn": "warn.capi_ex", "cat": warn_capi_gen_cat(rng),
                                         "text": list(rng.choice(warn_CAPI_TXT)), "sl": rng.choice(warn_CAPI_SL)})
    if k < .32:
        return warn_capi_gen_stack(rng, {"fn": "warn.capi_fmt", "cat": warn_capi_gen_cat(rng),
                                         "sl": rng.choice(warn_CAPI_SL), "ps": warn_capi_gen_fmt(rng)})
    if k < .42:
        return warn_capi_gen_stack(rng, {"fn": "warn.capi_res", "src": rng.choice([None, None, 0, 1, 2]),
                                         "sl": rng.choice(warn_CAPI_SL), "ps": warn_capi_gen_fmt(rng)})
    if k < .5:
        return warn_capi_gen_stack(rng, {"fn": "warn.capi_agen", "qual": rng.choice(warn_CAPI_QUAL),
                                         "meth": rng.choice(["asend", "athrow", "aclose"])})
    if k < .6:
        return warn_capi_gen_stack(rng, {"fn": "warn.capi_coro", "qual": rng.choice(warn_CAPI_QUAL),
                                         "ufn": rng.choice(warn_CAPI_UFN),
                                         "imp": rng.choice(["ok", "ok", "ok", "raise", "none"])})
    if k < .85:
        return warn_capi_gen_x(rng)
    if k < .98:
        return warn_capi_gen_gsl(rng)
    return {"fn": "warn.capi_fork", "who": rng.choice(["none", "self", "other"]), "n": rng.randrange(3)}


def warn_capi_gen_x(rng):
    fn = rng.choice(["xo", "x", "x", "xf", "xf"])
    case = {"fn": "warn.capi_" + fn, "act": rng.choice(warn_CAPI_ACTS),
            "cat": rng.choice([None, 1, 3, 5, 9, 10, 11]) if fn != "xf" or rng.random() < .03
            else rng.choice([1, 3, 5, 9, 10, 11]),
            "ln": rng.choice([0, 1, 2, -1, 7, 2**31 - 1, -2**31]),
            "reg": rng.choice(["null", "none", "empty", "stale", "seen", "obj"])}
    if fn == "xo":
        case["msg"] = rng.choice([["s", "m"], ["s", "ab"], ["w", 1, "wm"], ["w", 12, "w1"]])
        case["file"] = rng.choice(["a.py", "<x>", "é.py"])
        case["modv"] = rng.choice([["null"], ["s", "m"], ["s", "mod"], ["none"], ["obj"]])
    else:
        case["file"] = list(rng.choice([b"a.py", b"<x>", b"\xc3\xa9.py"]))
        case["modv"] = rng.choice([None, None, list(b"m"), list(b"mod"), list(b"\xff"), list(b"a\xc3")])
        if fn == "x":
            case["text"] = list(rng.choice(warn_CAPI_TXT))
        else:
            case["ps"] = warn_capi_gen_fmt(rng) if case["cat"] is not None else [["lit", [120]]]
    return case


def warn_run_capi(case):
    return warn_cpify(warn_run_capi1(case))


def warn_run_capi1(case):
    fn = case["fn"]
    if fn in ("warn.capi_xo", "warn.capi_x", "warn.capi_xf"):
        return warn_run_capi_x(case)
    if fn == "warn.capi_gsl":
        return warn_run_capi_gsl(case)
    if fn == "warn.capi_fork":
        return warn_run_capi_fork(case)
    return warn_run_capi_stack(case)


def warn_capi_enc_reg(r, cur):
    if not isinstance(r, dict):
        return None
    out = []
    for k, v in r.items():
        if k == "version":
            out.append(["v", "cur" if v == cur else "stale" if v == cur - 1 else int(v)])
        elif len(k) == 3:
            out.append(["t", str(k[0]), warn_capi_catidx(k[1]), k[2], int(v)])
        else:
            out.append(["p", str(k[0]), warn_capi_catidx(k[1]), int(v)])
    return sorted(out, key=lambda e: warn_json.dumps(e, separators=(',', ':'), ensure_ascii=False))


def warn_capi_enc_g(g, cur):
    r = g.get("__warningregistry__", warn_SENT)
    if r is warn_SENT:
        return ["missing"]
    if r is None:
        return ["none"]
    if not isinstance(r, dict):
        return ["obj"]
    return ["dict", warn_capi_enc_reg(r, cur)]


def warn_capi_enc_src(s, ag, co):
    if s is None:
        return None
    for i, o in enumerate(warn_CAPI_SRCS):
        if s is o:
            return i
    if s is ag:
        return 100
    if s is co:
        return 101
    return -1


def warn_capi_shown(m, ag=None, co=None):
    mo = m.module
    return [m.filename if isinstance(m.filename, str) else ["obj"], m.lineno,
            mo if isinstance(mo, str) or mo is None else ["obj"], str(m.message),
            warn_capi_catidx(m.category), warn_capi_enc_src(m.source, ag, co)]


def warn_capi_setup(act):
    sys.modules['warnings'] = warn_c
    warn_c.filters[:] = []
    warn_c.defaultaction = act
    warn_c.onceregistry.clear()
    cur = warn_cver()
    shown = []
    warn_c._showwarnmsg = lambda m: shown.append(m)
    return cur, shown


async def warn_capi_agen_fn():
    yield 1


async def warn_capi_coro_fn():
    pass


class warn_QualRR(str):
    def __repr__(self):
        raise ValueError("qr")


class warn_QualSR(str):
    def __str__(self):
        raise RuntimeError("qs")


class warn_RWSub(RuntimeWarning):
    pass


warn_RWSub.__name__ = "RWSub"


def warn_capi_mkqual(q):
    return q[1] if q[0] == "p" else warn_QualRR(q[1]) if q[0] == "rr" else warn_QualSR(q[1])


def warn_capi_ufn(kind, calls):
    def ok(coro):
        calls.append(1)

    def rw(coro):
        raise RuntimeWarning("rw")

    def rwsub(coro):
        raise warn_RWSub("rws")

    def ve(coro):
        raise ValueError("v")
    return {"ok": ok, "rw": rw, "rwsub": rwsub, "ve": ve}.get(kind)


def warn_run_capi_stack(case):
    fn = case["fn"]
    cur, shown = warn_capi_setup(case["act"])
    gls = [warn_mk_globals(s, cur) for s in case["globals"]]
    extra = [sys.__dict__, warn_py.__dict__, warn_TOPG]
    for g in extra:
        g.pop("__warningregistry__", None)
    keep = []
    ag = co = None
    ret = []
    unr = []
    calls = []
    saved_hook = sys.unraisablehook
    saved_ufn = warn_c.__dict__.get("_warn_unawaited_coroutine", warn_SENT)
    saved_getattr = warn_c.__dict__.get("__getattr__", warn_SENT)
    saved_import = warn_builtins.__import__
    saved_stderr = sys.stderr
    err = warn_cio.StringIO()
    reprs = None
    if fn in ("warn.capi_ex", "warn.capi_fmt", "warn.capi_res"):
        if fn == "warn.capi_ex":
            f = warn_capi_fn("PyErr_WarnEx", argtypes=[warn_ctypes.c_void_p, warn_ctypes.c_char_p,
                                                       warn_ctypes.c_ssize_t])
            args = (warn_capi_ptr(warn_capi_cat(case["cat"])), bytes(case["text"]), case["sl"])
        else:
            fmt, va = warn_capi_fmt_args(case["ps"])
            keep.append(va)
            if fn == "warn.capi_fmt":
                f = warn_capi_fn("PyErr_WarnFormat")
                args = (warn_capi_ptr(warn_capi_cat(case["cat"])), warn_ctypes.c_ssize_t(case["sl"]),
                        warn_ctypes.c_char_p(fmt), *va)
            else:
                f = warn_capi_fn("PyErr_ResourceWarning")
                src = None if case["src"] is None else warn_CAPI_SRCS[case["src"]]
                args = (warn_capi_ptr(src), warn_ctypes.c_ssize_t(case["sl"]), warn_ctypes.c_char_p(fmt), *va)

        inner = warn_functools.partial(f, *args)
    else:
        qual = warn_capi_mkqual(case["qual"])
        box = []
        if fn == "warn.capi_agen":
            ag = warn_capi_agen_fn()
            ag.__qualname__ = qual
            m = case["meth"]
            box.append(ag.asend(None) if m == "asend" else ag.athrow(ValueError) if m == "athrow" else ag.aclose())
            try:
                reprs = ["ok", repr(ag)]
            except Exception as e:
                reprs = ["exc", type(e).__name__, str(e)]
        else:
            c = warn_capi_coro_fn()
            c.__qualname__ = qual
            try:
                reprs = ["ok", repr(c)]
            except Exception as e:
                reprs = ["exc", type(e).__name__, str(e)]
            box.append(c)
            del c
            k = case["ufn"]
            if k in ("del", "ga", "gae"):
                warn_c.__dict__.pop("_warn_unawaited_coroutine", None)
                if k != "del":
                    def ga(name, k=k):
                        if name == "_warn_unawaited_coroutine":
                            raise KeyError("k") if k == "ga" else warn_AE("a")
                        raise AttributeError(name)
                    warn_c.__getattr__ = ga
            else:
                warn_c._warn_unawaited_coroutine = warn_capi_ufn(k, calls)
        sys.unraisablehook = lambda u: unr.append([type(u.exc_value).__name__, str(u.exc_value), u.err_msg])
        imp = case.get("imp", "ok")
        inner = warn_functools.partial(box.clear)
    nxt = inner
    for fname, gi, blank in case["frames"]:
        ns = gls[gi]
        before = dict(ns)
        exec(compile("\n" * blank + "def _f(nxt):\n    return nxt()\n", fname, "exec"), ns)
        f_ = ns.pop("_f")
        for kk in list(ns):
            if kk not in before and kk != "__builtins__":
                del ns[kk]
        nxt = warn_functools.partial(f_, nxt)
    done = warn_thread.allocate_lock()
    done.acquire()
    box2 = []
    warn_TOPG.pop("__warningregistry__", None)
    imp = case.get("imp", "ok")
    try:
        if imp == "raise":
            def hook(name, *a, **kw):
                if name == "warnings":
                    raise RuntimeError("no import")
                return saved_import(name, *a, **kw)
            warn_builtins.__import__ = hook
        elif imp == "none":
            sys.modules["warnings"] = None
        sys.stderr = err
        warn_thread.start_new_thread(warn_TOPG["topr"], (nxt, box2, done))
        done.acquire()
    finally:
        sys.stderr = saved_stderr
        warn_builtins.__import__ = saved_import
        sys.modules["warnings"] = warn_c
        sys.unraisablehook = saved_hook
        if saved_ufn is warn_SENT:
            warn_c.__dict__.pop("_warn_unawaited_coroutine", None)
        else:
            warn_c._warn_unawaited_coroutine = saved_ufn
        if saved_getattr is warn_SENT:
            warn_c.__dict__.pop("__getattr__", None)
        else:
            warn_c.__getattr__ = saved_getattr
    out = box2[0]
    if out[0] == "ok":
        ret = out[1]
        out = ["ok", bool(shown) or err.getvalue() != ""]
        if ret not in (0, None):
            out = ["ret", ret]
    else:
        out = [out[0], out[1], out[2]]
    sh = warn_capi_shown(shown[0], ag, warn_SENT) if shown else None
    if shown and fn == "warn.capi_coro" and shown[0].source is not None:
        sh[5] = 101
    regs = [warn_capi_enc_g(g, cur) for g in gls + extra]
    for g in extra:
        g.pop("__warningregistry__", None)
    for g in gls:
        g.pop("__builtins__", None)
    warn_c._showwarnmsg = lambda m: None
    res = [out, sh, regs]
    if fn in ("warn.capi_agen", "warn.capi_coro"):
        rt = reprs[1] if reprs[0] == "ok" else None
        res += [[[n, m, None if em is None else em[:-len(rt)] + "<REPR>" if rt and em.endswith(rt) else em]
                 for n, m, em in unr], calls != []]
    return {"ok": res}


def warn_capi_x_reg(kind, cur):
    return {"null": None, "none": None, "empty": {}, "stale": {"version": cur - 1},
            "seen": {"version": cur, ("m", RuntimeWarning, 1): 1, ("m", UserWarning, 7): 1}, "obj": 5}[kind]


import signal as warn_signal

WARN_CAPI_XF_NULL = r"""
import ctypes, json, sys
f = ctypes.PyDLL(None).PyErr_WarnExplicitFormat
f.restype = ctypes.c_int
a = json.loads(sys.argv[1])
# the registry: NULL, None, a dict (empty, stale or seen: a NULL category dies before reading it)
# or the int 5
reg = None if a[3] == "null" else ctypes.py_object({"none": None, "obj": 5}.get(a[3], {}))
try:
    r = f(None, bytes(a[0]), ctypes.c_int(a[1]), None if a[2] is None else bytes(a[2]), reg, b"x")
    print(json.dumps(["ok", False] if r == 0 else ["ret", r]))
except Exception as e:
    print(json.dumps(["exc", type(e).__name__, str(e)]))
"""


def warn_run_capi_x(case):
    fn = case["fn"]
    cur, shown = warn_capi_setup(case["act"])
    reg = warn_capi_x_reg(case["reg"], cur)
    regp = None if case["reg"] == "null" else reg
    cat = warn_capi_ptr(warn_capi_cat(case["cat"]))
    keep = [reg]
    try:
        if fn == "warn.capi_xo":
            f = warn_capi_fn("PyErr_WarnExplicitObject", argtypes=[warn_ctypes.c_void_p] * 3 + [warn_ctypes.c_int] +
                             [warn_ctypes.c_void_p] * 2)
            m = case["msg"]
            msg = m[1] if m[0] == "s" else (UserWarning if m[1] == 1 else warn_W1)(m[2])
            mo = case["modv"]
            mod = {"null": warn_SENT, "s": mo[-1], "none": None, "obj": 5}[mo[0]]
            keep += [msg, mod]
            r = f(cat, warn_capi_ptr(msg), warn_capi_ptr(case["file"]), case["ln"],
                  None if mod is warn_SENT else warn_ctypes.c_void_p(id(mod)),
                  None if regp is None else warn_capi_ptr(regp))
        elif fn == "warn.capi_x":
            f = warn_capi_fn("PyErr_WarnExplicit", argtypes=[warn_ctypes.c_void_p, warn_ctypes.c_char_p,
                                                             warn_ctypes.c_char_p, warn_ctypes.c_int,
                                                             warn_ctypes.c_char_p, warn_ctypes.c_void_p])
            r = f(cat, bytes(case["text"]), bytes(case["file"]), case["ln"],
                  None if case["modv"] is None else bytes(case["modv"]), None if regp is None else warn_capi_ptr(regp))
        else:
            fmt, va = warn_capi_fmt_args(case["ps"])
            keep.append(va)
            args = (cat, warn_ctypes.c_char_p(bytes(case["file"])), warn_ctypes.c_int(case["ln"]),
                    warn_ctypes.c_char_p(None if case["modv"] is None else bytes(case["modv"])),
                    None if regp is None else warn_capi_ptr(regp), warn_ctypes.c_char_p(fmt), *va)
            if case["cat"] is None:
                # a NULL category, in a child process, whose death by a signal is the outcome
                p = warn_subprocess.run([sys.executable, "-I", "-c", WARN_CAPI_XF_NULL,
                                         warn_json.dumps([case["file"], case["ln"], case["modv"], case["reg"]])],
                                        capture_output=True, text=True)
                # (the child passes a registry of the case's kind: it dies or fails before
                # warn_explicit reads its contents, so the case's registry is reported untouched)
                rg = warn_capi_enc_reg(reg, cur) if isinstance(reg, dict) and regp is not None else None
                if p.returncode < 0:
                    sig = warn_signal.Signals(-p.returncode).name
                    return {"ok": [["exc", sig, "PyObject_CallOneArg(NULL, message)"], None, rg]}
                return {"ok": [warn_json.loads(p.stdout), None, rg]}
            r = warn_capi_fn("PyErr_WarnExplicitFormat")(*args)
        out = ["ok", bool(shown)] if r == 0 else ["ret", r]
    except warn_EXC as e:
        out = ["exc", type(e).__name__, str(e)]
    finally:
        warn_c._showwarnmsg = lambda m: None
    sh = warn_capi_shown(shown[0]) if shown else None
    return {"ok": [out, sh, warn_capi_enc_reg(reg, cur) if isinstance(reg, dict) and regp is not None else None]}


# get_source_line: names "m", "pkg.m", None (n), 7 (i); a loader maps each to a get_source outcome.
warn_CAPI_SRC_CH = ["a", " ", "x", "\n", "\r", "\r\n", "\x0b", "\x0c", "\x1c", "\x85", "\u2028", "é", "\t"]


def warn_capi_gen_src(rng):
    k = rng.random()
    if k < .55:
        return ["str", "".join(rng.choice(warn_CAPI_SRC_CH) for _ in range(rng.randint(0, 9)))]
    return [rng.choice(["none", "bytes", "imp", "mnf", "myimp", "ve"])]


def warn_capi_gen_gsl(rng):
    return {"fn": "warn.capi_gsl", "dict": rng.choice(["dict", "dict", "frozen"]),
            "spec": rng.choice(["missing", "none", "noname", "namenone", "m", "pkg.m", "int", "ae", "ve", "eq"]),
            "name": rng.choice(["missing", "m", "pkg.m", "none", "int", "eq"]),
            "bless": rng.choice(["src", "src", "src", "src", "none", "nogs", "gsve", "gsae", "raise"]),
            "srcs": {k: warn_capi_gen_src(rng) for k in ["m", "pkg.m", "n", "i"] if rng.random() < .8},
            "ln": rng.choice([-1, 0, 1, 1, 2, 2, 3, 4, 6, 2**31 - 1, -2**31])}


class warn_CapiBadKey:
    def __init__(self, target):
        self.h = hash(target)

    def __hash__(self):
        return self.h

    def __eq__(self, other):
        raise RuntimeError("eq")


class warn_MyImportError(ImportError):
    pass


warn_MyImportError.__name__ = "MyImportError"


class warn_CapiSpec:
    def __init__(self, kind):
        self.kind = kind

    def __getattr__(self, a):
        if a != "name" or self.kind == "noname":
            raise AttributeError(a)
        if self.kind == "ae":
            raise warn_AE("a")
        if self.kind == "ve":
            raise ValueError("sn")
        return {"namenone": None, "m": "m", "pkg.m": "pkg.m", "int": 7}[self.kind]


def warn_capi_key(name):
    return "m" if name == "m" else "pkg.m" if name == "pkg.m" else "n" if name is None else "i" if name == 7 else "?"


class warn_CapiLoader:
    def __init__(self, kind, srcs):
        self.kind, self.srcs = kind, srcs

    def __getattr__(self, a):
        if a != "get_source" or self.kind == "nogs":
            raise AttributeError(a)
        if self.kind == "gsve":
            raise ValueError("gs")
        if self.kind == "gsae":
            raise warn_AE("a")
        return self.get_source_

    def get_source_(self, name):
        s = self.srcs.get(warn_capi_key(name), ["ve"])
        if s[0] == "str":
            return s[1]
        if s[0] == "none":
            return None
        if s[0] == "bytes":
            return b"x"
        if s[0] == "imp":
            raise ImportError("imp")
        if s[0] == "mnf":
            raise ModuleNotFoundError("mnf")
        if s[0] == "myimp":
            raise warn_MyImportError("my")
        raise ValueError("nosrc")


def warn_run_capi_gsl(case):
    cur, shown = warn_capi_setup("always")
    d = {}
    sp, nm = case["spec"], case["name"]
    if sp == "eq":
        d[warn_CapiBadKey("__spec__")] = 0
    elif sp != "missing":
        d["__spec__"] = None if sp == "none" else warn_CapiSpec(sp)
    if nm == "eq":
        d[warn_CapiBadKey("__name__")] = 0
    elif nm != "missing":
        d["__name__"] = {"m": "m", "pkg.m": "pkg.m", "none": None, "int": 7}[nm]
    G = frozendict(d) if case["dict"] == "frozen" else d
    b = case["bless"]

    def bless(g):
        if b == "raise":
            raise RuntimeError("bless")
        if b == "none":
            return None
        return warn_CapiLoader(b, case["srcs"])
    ext = sys.modules["_frozen_importlib"]._bootstrap_external
    saved = ext._bless_my_loader
    ext._bless_my_loader = bless
    try:
        warn_c.warn_explicit("msg", UserWarning, "f.py", case["ln"], module="m", registry=None, module_globals=G)
        r = ["ok", shown[0].line if shown else "NOT SHOWN"]
    except warn_EXC as e:
        r = ["exc", type(e).__name__, str(e)]
    finally:
        ext._bless_my_loader = saved
        warn_c._showwarnmsg = lambda m: None
    return {"ok": r}


def warn_run_capi_fork(case):
    import _warnings
    import signal
    warn_c.filters[:] = [("ignore", None, Warning, None, 0)]
    n = case["n"] + 1
    who = case["who"]
    started = warn_thread.allocate_lock()
    started.acquire()
    if who == "self":
        for _ in range(n):
            _warnings._acquire_lock()
    elif who == "other":
        def holder():
            for _ in range(n):
                _warnings._acquire_lock()
            started.release()
            import time
            time.sleep(.3)
            for _ in range(n):
                _warnings._release_lock()
        warn_thread.start_new_thread(holder, ())
        started.acquire()
    rfd, wfd = warn_os.pipe()
    pid = warn_os.fork()
    if pid == 0:
        try:
            warn_os.close(rfd)
            signal.alarm(3)
            try:
                _warnings._filters_mutated_lock_held()
                held = True
            except RuntimeError:
                held = False
            rel = 0
            for _ in range(6):
                try:
                    _warnings._release_lock()
                    rel += 1
                except RuntimeError:
                    break
            _warnings._acquire_lock()
            _warnings._release_lock()
            warn_os.write(wfd, warn_json.dumps([held, rel, True]).encode())
        finally:
            warn_os._exit(0)
    warn_os.close(wfd)
    data = b""
    while True:
        chunk = warn_os.read(rfd, 1000)
        if not chunk:
            break
        data += chunk
    warn_os.close(rfd)
    _, status = warn_os.waitpid(pid, 0)
    if who == "self":
        for _ in range(n):
            _warnings._release_lock()
    elif who == "other":
        _warnings._acquire_lock()
        _warnings._release_lock()
    warn_c.filters[:] = []
    if not data:
        return {"ok": ["child", status]}
    return {"ok": warn_json.loads(data)}


# @@WARN_EXT@@
# ====== END AREA warn ======


AREAS = {name: (globals()[name + "_gen"], globals()[name + "_run"])
         for name in ['coll', 'collabc', 'functools', 'operator', 'enumdc', 'misc', 'calstat', 'rand', 'warn']}
selected = os.environ.get("CORELIBS_AREA")
ACTIVE = [a for a in (selected.split(",") if selected else AREAS) if AREAS[a][0] is not None]


def gen_case(rng):
    case = AREAS[rng.choice(ACTIVE)][0](rng)
    if case is not None:
        case["mod"] = "corelibs"
    return case


def run_python(case):
    return AREAS[case["fn"].split(".")[0]][1](case)


if __name__ == "__main__":
    main(gen_case, run_python)
