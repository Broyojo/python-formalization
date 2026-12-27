"""Differential test: Lib/_weakrefset.py against lean/PyLean/TextLibs/Ws.

A method runs on a fake self in a copy of the module whose globals are fakes, as in textlibs_traceback.py: each step is written to a log and takes what
it does from a tape. The model runs over the same tape and must give the same outcome and the same log. The generator expressions that a method gives to
a call are caught there and run as cases of their own ("gen").

Usage: python3 difftest/textlibs_weakset.py --cases 20000 --seed 1
"""

import _weakrefset as REAL
import importlib.util
from types import SimpleNamespace

import common
import textlibs_traceback as B
from textlibs_traceback import dec, enc, fn, op, res

_spec = importlib.util.spec_from_file_location("weakrefset_under_test", REAL.__file__)
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)
S = M.WeakSet
METHODS = {"copy", "discard", "add", "clear", "pop", "remove", "update", "difference_update", "symmetric_difference_update", "intersection_update", "issubset", "issuperset", "intersection",
           "__isub__", "__iand__", "__ixor__"}
NAMES = [n for n, f in vars(S).items() if callable(f) and f.__name__ == n and n not in ("__class_getitem__",)]
UNARY = {"__len__", "__reduce__", "clear", "copy", "pop", "__repr__", "__iter__"}
VOID = {"__init__", "remover", "__iter__", "add", "clear", "remove", "discard", "update", "difference_update", "intersection_update", "symmetric_difference_update", "gen"}


class Fake(B.Fake):
    __slots__ = ()

    def __getattr__(self, name):
        return fn("_." + name, self) if name in METHODS else res(op("." + name, self), "o")

    @property
    def __class__(self):
        if B.FN[0] == "ws.__reduce__":
            return res(op(".__class__", self))
        f = fn("_.__class__", self)
        f.owner = self
        return f

    def __getstate__(self):
        return res(op("_.__getstate__()", self))

    def __eq__(self, o):
        return res(op("_ == _", self, o))

    def __lt__(self, o):
        return res(op("_ < _", self, o))

    def __gt__(self, o):
        return res(op("_ > _", self, o))
    __hash__ = object.__hash__


def obj(n):
    if n not in B.OBJ:
        B.OBJ[n] = type.__call__(B.Meta, "Fake", (Fake,), {"__slots__": ()})(n)
    return B.OBJ[n]


def ref_map(f, o):
    assert f is BASE["ref"]
    return res(op("map(ref, _)", o))


BASE = {
    "ref": fn("ref"), "set": lambda *a: res(op("set(_)", *a)) if a else obj(51), "list": fn("list"), "len": lambda x: op("len(_)", x).get("i", 0), "map": ref_map,
    "isinstance": lambda o, c: op("isinstance(_, _.__class__)", o, c.owner)["b"], "repr": lambda x: "".join(map(chr, op("repr(_)", x)["t"]))}


def call(c, a):
    f = c["fn"][3:]
    if f == "remover":
        x = SimpleNamespace()
        old, M.ref = M.ref, lambda x: None
        S.__init__(x)
        M.ref = old
        return x._remove(*a)
    if f == "gen":
        tape, B.TAPE[:] = B.TAPE[:], [{"o": [4, 62], "b": False, "t": [], "stop": True} for _ in range(4)]
        getattr(S, c["of"])(*a)
        B.LOG.clear()
        B.TAPE[:] = tape
        return B.run_gen(B.GEN[-1])
    r = getattr(S, f)(*[x for x in a if x is not common])
    return B.run_gen(r) if f == "__iter__" else r


def run_python(c):
    B.obj = obj
    B.LOG.clear(), B.OBJ.clear(), B.GEN.clear()
    B.TAPE[:] = [dict(i) for i in c["tape"]]
    B.FN[0] = c["fn"]
    old = {n: M.__dict__.get(n, common) for n in BASE}
    M.__dict__.update(BASE)
    try:
        r = call(c, [common if x is None else dec(x) for x in c["args"]])
        assert c["fn"][3:] not in VOID or r is None
        r = None if c["fn"][3:] in VOID else enc(r)
    except Exception as e:
        r = [type(e).__name__, "m" if e.args == ("m",) else str(e)]
    finally:
        for n, v in old.items():
            if v is common:
                del M.__dict__[n]
            else:
                M.__dict__[n] = v
    return {"ok": [r, [list(x) for x in B.LOG]]}


def gen_case(rng):
    f = rng.choice([*NAMES, "remover", "gen", "gen", "gen", "pop", "__iter__"])
    ob = lambda: [4, rng.randrange(10)]
    a = [ob()] if f in UNARY else [ob(), rng.choice([ob(), ob(), None, [0]])] if f == "__init__" else [ob(), ob()]
    if len(a) == 2 and rng.random() < .2 and f != "__init__":
        a[1] = a[0]
    c = dict(mod="textlibs", fn="ws." + f, args=a)
    if f == "gen":
        c["of"] = rng.choice(["__isub__", "__iand__", "issubset", "issuperset", "__ixor__", "intersection", "union"])
        if c["of"] in ("__isub__", "__ixor__") and a[0] == a[1]:
            a[1] = [4, (a[0][1] + 1) % 10]
    raises, stop = rng.choice([.01, .1]), rng.choice([.05, .3])
    item = lambda **k: {"o": ob(), "b": rng.random() < .6, "t": B.T(rng.choice(["", "a", "{x}"])), "stop": rng.random() < stop, "i": rng.choice([0, 0, 1, 2, 7])} | k
    dead = lambda: rng.random() < .4
    if f in ("pop", "__iter__"):
        tape = [] if f == "pop" else [item(), item(), item()]
        for _ in range(rng.randrange(9)):
            d = dead()
            tape += [item(), item(), item(o=[0]) if d else item()] if f == "pop" else [item(), item(o=[0])] if d else [item(), item(), item()]
    else:
        tape = [item() for _ in range(rng.randrange(30))]
        if f == "remover" and tape and dead():
            tape[0]["o"] = [0]
    tape = [{"raise": [rng.choice(["KeyError", "TypeError", "RuntimeError", "ValueError"]), "m"]} if rng.random() < raises else i for i in tape]
    if f == "__contains__" and tape and rng.random() < .3:
        tape[0] = {"raise": [rng.choice(["TypeError", "TypeError", "RuntimeError"]), "m"]}
    c["tape"] = tape + [{"raise": ["RuntimeError", "end"]}]
    return c


if __name__ == "__main__":
    assert len(NAMES) == 30, NAMES
    common.main(gen_case, run_python)
