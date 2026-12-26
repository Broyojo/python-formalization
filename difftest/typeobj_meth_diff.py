"""Differential test of meth_richcompare, meth_hash, meth_reduce, meth_dealloc and cfunction_enter_call
(`Objects/methodobject.c`) and method_richcompare, method_hash and method_dealloc (`Objects/classobject.c`)
against `TypeObj/MethObj.lean`.

Built-in methods are made with PyCMethod_New, so that `__self__` can be NULL and two methods can share a C function
under two names. `__eq__` and `__hash__` of the function of a bound method, the frame's builtins and the weak reference
callbacks are scripts, which log their call and may raise or let an object go. The two hashes run on buffers with any
address in them, xor -1 included.
"""

import ctypes
import gc
import re
import sys
import types
import weakref
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402
from typeobj_descr_diff import BD, HASH, INT, LOG, P, PO, RICH, VP, MethodDef, result, slot, word  # noqa: E402

CF, MT = type(len), types.MethodType
HASHC, HASHM = (slot(T, HASH, ctypes.c_ssize_t, VP) for T in (CF, MT))
RICHC, RICHM = (slot(T, RICH, PO, VP, VP, INT) for T in (CF, MT))
P.PyCMethod_New.restype = PO
P.PyCMethod_New.argtypes = [VP, VP, VP, VP]
KEEP = {}
ONE = {f: MethodDef.from_address(word(id(f), 16)).meth for f in (len, repr, callable, any)}  # METH_O
FNS = list(ONE.values())


def cfunction(name, fn, self, module=None, cls=None, flags=8):
    k = (name, fn, flags)
    if k not in KEEP:
        KEEP[k] = MethodDef(name.encode(), fn, flags, None)
    a = lambda o: None if o is None else id(o)
    return P.PyCMethod_New(ctypes.addressof(KEEP[k]), a(self), a(module), a(cls))


# ---------------------------------------------------------------- the comparisons

class Loud(int):
    """Equal to everything; its methods are never to run."""
    def __eq__(self, o):
        LOG.append("self-eq")
        return True

    def __hash__(self):
        LOG.append("self-hash")
        return 1


class Liar:
    __class__ = property(lambda self: LOG.append("class") or CF)


SELF = {"e1": Loud(1), "e2": Loud(1), "s1": "".join(["a", "b"]), "s2": "".join(["a", "b"]), "t1": tuple([1]), "t2": tuple([1])}
OTHER = {"x5": 5, "xw": "abc".__len__, "xn": None, "xf": lambda: 0, "xl": Liar(), "xd": str.lower}
OPS = [0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 5]


def gen_cmp(rng):
    def side():
        if rng.random() < 0.1:
            return rng.choice(list(OTHER))
        return {"name": rng.choice(["f", "g"]), "fn": rng.randrange(3), "self": rng.choice([None, *SELF]), "big": rng.random() < 0.2}
    a = side()
    b = side() if rng.random() < 0.4 or isinstance(a, str) else {**a, **rng.choice([{}, {"name": "g"}, {"fn": 1}, {"big": True}, {
        "self": rng.choice([None, *SELF])}])}
    return {"mod": "typeobj", "fn": "mth_cmp", "a": a, "b": b, "op": rng.choice(OPS), "same": rng.random() < 0.3}


def token(r):
    return "NotImplemented" if r is NotImplemented else r


def run_cmp(c):
    LOG.clear()

    def mk(x):
        if isinstance(x, str):
            return OTHER[x]
        big = {"cls": int, "flags": 0x282} if x["big"] else {}
        return cfunction(x["name"], FNS[x["fn"]], SELF.get(x["self"]), **big)
    a = mk(c["a"])
    b = a if c["same"] and c["a"] == c["b"] else mk(c["b"])
    r = token(RICHC(id(a), id(b), c["op"]))
    if c["op"] == 2 and r is True:
        assert a == b and hash(a) == hash(b)
    assert not LOG
    return r


class Bad:
    def __bool__(self):
        LOG.append("bool")
        raise KeyError("b")


EQ = {}
RES = {"True": True, "False": False, "NotImplemented": NotImplemented, "None": None, "5": 5, "0": 0, "bad": Bad()}


class F:
    def __init__(self, name):
        self.name = name

    def __call__(self):
        pass

    def __eq__(self, o):
        LOG.append(f"eq:{self.name}:{o.name}")
        if EQ[self.name] == "raise":
            raise ValueError("eq")
        return RES[EQ[self.name]]

    def __hash__(self):
        LOG.append("hash:f")
        if EQ["hash"] == "raise":
            raise ValueError("h")
        return int(EQ["hash"])


class G(F):
    pass


FUNC = {"f0": F("f0"), "f1": F("f1"), "f2": G("f2")}


def gen_mcmp(rng):
    def side():
        if rng.random() < 0.08:
            return rng.choice(list(OTHER))
        return {"func": rng.choice(list(FUNC)), "self": rng.choice(list(SELF))}
    a = side()
    b = side() if rng.random() < 0.5 or isinstance(a, str) else {**a, **rng.choice([{}, {"func": rng.choice(list(FUNC))}])}
    return {"mod": "typeobj", "fn": "mth_mcmp", "a": a, "b": b, "op": rng.choice(OPS),
            "eqs": {f: rng.choice(["True", "True", "True", "raise", *RES]) for f in FUNC}}


def run_mcmp(c):
    LOG.clear()
    EQ.update(c["eqs"])
    mk = lambda x: OTHER[x] if isinstance(x, str) else MT(FUNC[x["func"]], SELF[x["self"]])
    a, b = mk(c["a"]), mk(c["b"])
    r = result(lambda: token(RICHM(id(a), id(b), c["op"])))
    return {"r": r, "log": list(LOG)}


# ---------------------------------------------------------------- the hashes

ADDR = [0, 1, 15, 16, 17, 2 ** 64 - 1, 2 ** 64 - 17, 2 ** 64 - 16, 2 ** 63, 2 ** 60, 2 ** 63 - 1]
ror4 = lambda a: a >> 4 | (a & 15) << 60
signed = lambda a: a - 2 ** 64 if a >> 63 else a


def addr(rng):
    return rng.choice(ADDR) if rng.random() < 0.4 else rng.randrange(2 ** 64)


def gen_hash(rng):
    a = addr(rng)
    b = rng.choice([a, a ^ (2 ** 64 - 1), addr(rng), addr(rng), FNS[0]])
    return {"mod": "typeobj", "fn": "mth_hash", "self": str(a), "meth": str(b)}


def run_hash(c):
    ml = MethodDef(b"f", int(c["meth"]) or None, 4, None)
    buf = (ctypes.c_size_t * 7)(1, id(CF), ctypes.addressof(ml), int(c["self"]))
    return str(HASHC(ctypes.addressof(buf)))


def gen_mhash(rng):
    a = addr(rng)
    h = rng.choice([signed(ror4(a) ^ (2 ** 64 - 1)), signed(ror4(a)), signed(addr(rng)), 0, 1, -2, "raise"])
    return {"mod": "typeobj", "fn": "mth_mhash", "self": str(a), "hash": str(-2 if h == -1 else h)}


def run_mhash(c):
    LOG.clear()
    EQ["hash"] = c["hash"]
    buf = (ctypes.c_size_t * 6)(1, id(MT), id(FUNC["f0"]), int(c["self"]))
    return {"r": result(lambda: str(HASHM(ctypes.addressof(buf)))), "log": list(LOG)}


# ---------------------------------------------------------------- __reduce__

class Mod(types.ModuleType):
    pass


class ModLiar:
    __class__ = types.ModuleType


RSELF = {"mod": sys, "mod2": Mod("m"), "five": 5, "liar": ModLiar(), "type": types.ModuleType, "None": None}


def gen_reduce(rng):
    return {"mod": "typeobj", "fn": "mth_reduce", "name": rng.choice(["f", "upper", "é", "%s", ""]), "self": rng.choice([None, *RSELF]),
            "builtins": rng.choice(["normal", "dict", "empty", "raise", "key", "attr", "ret"])}


def run_reduce(c):
    LOG.clear()
    k = c["name"], FNS[0], 8
    KEEP.setdefault(k, MethodDef(c["name"].encode(), FNS[0], 8, None))
    x = P.PyCMethod_New(ctypes.addressof(KEEP[k]), None if c["self"] is None else id(RSELF[c["self"]]), None, None)
    m = c["builtins"]
    b = {"normal": vars(sys.modules["builtins"]), "dict": {"getattr": 7}, "empty": {}}.get(m)
    g = {"__builtins__": BD(m) if b is None else b, "x": x}
    code = compile("r = x.__reduce__()", "x", "exec")

    def call():
        exec(code, g)
        r = g["r"]
        if type(r) is str:
            return r
        f, (o, n) = r
        assert type(r) is tuple and type(r[1]) is tuple and o is RSELF[c["self"]]
        return [{getattr: "getattr", 7: "7"}[f], c["self"], n]
    return {"r": result(call), "log": list(LOG)}


# ---------------------------------------------------------------- the call

def gen_enter(rng):
    return {"mod": "typeobj", "fn": "mth_enter", "over": rng.random() < 0.05, "ml": rng.randrange(4), "pad": rng.randrange(20)}


ARG = [1, 0]
WANT = [2, "[1, 0]", False, True]


class It:
    def __iter__(self):
        RUN[-1] += 1
        return iter([0])


RUN = []


def deep():
    RUN.append(0)
    return min(It(), key=lambda _: deep())


def overflow(pad):
    """The error of the innermost call of deep(), when it is the call of min itself that was refused."""
    if pad:
        out = []
        [0].sort(key=lambda _: out.append(overflow(pad - 1)))
        return out[0]
    RUN.clear()
    try:
        deep()
    except RecursionError as e:
        tb = e.__traceback__
        while tb.tb_next:
            tb = tb.tb_next
        inner = tb.tb_frame.f_code is deep.__code__ and RUN[-1] == 0
        return {"cls": type(e).__name__, "msg": re.sub(r"used \d+ kB", "used 1 kB", str(e))} if inner else None


def run_enter(c):
    if c["over"]:
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(10 ** 9)
        try:
            # an overflow can also be met by It.__iter__, whose text ends in "kB)"
            seen = [overflow((c["pad"] + i) % 40) for i in range(40)]
        finally:
            sys.setrecursionlimit(old)
        assert {x["msg"][-4:] for x in seen if x} <= {" kB)", "ject"}, seen
        return next(x for x in seen if x and x["msg"].endswith("object"))
    f = cfunction("h", FNS[c["ml"]], None)
    r = f(ARG)
    return next(i for i, w in enumerate(WANT) if type(w) is type(r) and w == r)


# ---------------------------------------------------------------- the deallocators

class Fin:
    def __init__(self, name):
        self.name = name

    def __call__(self):
        pass

    def __del__(self):
        LOG.append(f"del:{self.name}")


OBJ = ["o0", "o1", "o2"]


def gen_dealloc(rng):
    refs = [{"id": f"c{i}", "x": rng.random() < 0.3, "release": rng.sample(OBJ, rng.choice([0, 0, 1, 2]))} for i in range(rng.randint(0, 4))]
    if rng.random() < 0.5:
        refs.insert(0, None)
    c = {"mod": "typeobj", "refs": refs, "held": rng.sample(OBJ, rng.randint(0, 3)), "self": rng.choice(OBJ)}
    if rng.random() < 0.4:
        return {**c, "fn": "mth_mdealloc", "func": rng.choice(OBJ)}
    pick = [None, *OBJ]
    return {**c, "fn": "mth_dealloc", "self": rng.choice(pick), "module": rng.choice(pick), "cls": rng.choice(pick)}


def run_dealloc(c):
    objs = {o: Fin(o) for o in OBJ}
    if c["fn"] == "mth_dealloc":
        get = lambda k: objs.get(c[k])
        m = cfunction("d", FNS[0], get("self"), get("module"), get("cls"), 0x282 if c["cls"] else 4)
    else:
        m = MT(objs[c["func"]], objs[c["self"]])
    held = {o: objs[o] for o in c["held"]}
    objs = None
    refs = []

    def callback(r):
        def run(ref):
            LOG.append(f"cb:{r['id']}:{'false' if ref() is None else 'true'}")
            for o in r["release"]:
                held.pop(o, None)
            if r["x"]:
                raise ValueError(r["id"])
        return run
    # the newest reference comes first, after the one without a callback
    for r in reversed(c["refs"]):
        refs.append(weakref.ref(m) if r is None else weakref.ref(m, callback(r)))
    un = []
    hook, sys.unraisablehook = sys.unraisablehook, lambda u: un.append(f"{type(u.exc_value).__name__}:{u.exc_value}")
    LOG.clear()
    try:
        del m
        out = {"log": list(LOG), "unraisable": un}
    finally:
        sys.unraisablehook = hook
    assert all(r() is None for r in refs)
    return out


GEN = [(0.2, gen_cmp), (0.42, gen_mcmp), (0.5, gen_hash), (0.6, gen_mhash), (0.7, gen_reduce), (0.73, gen_enter), (1, gen_dealloc)]
RUNS = {"mth_cmp": run_cmp, "mth_mcmp": run_mcmp, "mth_hash": run_hash, "mth_mhash": run_mhash, "mth_reduce": run_reduce,
        "mth_enter": run_enter, "mth_dealloc": run_dealloc, "mth_mdealloc": run_dealloc}


def gen_case(rng):
    r = rng.random()
    return next(g for p, g in GEN if r < p)(rng)


if __name__ == "__main__":
    gc.disable()
    main(gen_case, lambda c: {"ok": RUNS[c["fn"]](c)}, default_cases=20000)
