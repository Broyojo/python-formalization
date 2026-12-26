"""Differential test of the iterators of `Objects/iterobject.c` over arbitrary objects, against
lean/PyLean/Bytecode/IterObjAny.lean: PySeqIter_New, iter_iternext, PyCallIter_New,
calliter_iternext, calliter_reduce, PyAnextAwaitable_New, anextawaitable_getiter and
anextawaitable_iternext.

`__getitem__`, the callable, the sentinel's `__eq__` and the frame's builtins are scripts: each
call logs, may use the same iterator again (`next`, `__setstate__`), and answers or raises
(subclasses of IndexError, StopIteration and StopAsyncIteration too). `tp_iternext` is called by
address, so an end without an exception is told apart from a raised StopIteration. After every
step the iterator is read back.

Left out: a `__getitem__` that exhausts its own iterator and then raises IndexError or
StopIteration (Objects/iterobject.c:80 releases a reference it no longer has); the script raises
ValueError('guard') there, in the model too.
"""

import ctypes
import gc
import sys
import types
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402

warnings.simplefilter("ignore")
P, VP, PO = ctypes.pythonapi, ctypes.c_void_p, ctypes.py_object
P.PySeqIter_New.restype = P.PyCallIter_New.restype = PO
P.PySeqIter_New.argtypes = [PO]
P.PyCallIter_New.argtypes = [PO, PO]
LOG = []
NULL = object()


def step(it):
    """tp_iternext: NULL is `NULL` with no exception."""
    f = ctypes.PYFUNCTYPE(VP, VP)(ctypes.c_size_t.from_address(id(type(it)) + 224).value)
    p = f(id(it))
    if p is None:
        return NULL
    r = ctypes.cast(p, PO).value
    P.Py_DecRef(PO(r))
    return r


class MyIE(IndexError):
    pass


class MySI(StopIteration):
    pass


class MySA(StopAsyncIteration):
    pass


EXC = {"IndexError": IndexError, "MyIE": MyIE, "StopIteration": StopIteration, "MySI": MySI, "ValueError": ValueError,
       "OverflowError": OverflowError, "StopAsyncIteration": StopAsyncIteration, "MySA": MySA, "KeyError": KeyError}


def outcome(f):
    try:
        r = f()
        return "NULL" if r is NULL else ["ok", r]
    except BaseException as e:
        return ["exc", type(e).__name__, e.args[0] if type(e) is KeyError else str(e)]


def play(sc, it):
    """Run a script of a callback of the iterator `it`."""
    for e in sc.get("eff", []):
        if e[0] == "next":
            try:
                LOG.append(f"n:{next(it)}")
            except BaseException as x:
                LOG.append(f"n!{type(x).__name__}")
        else:
            it.__setstate__(int(e[1]))


BIG = [0, 1, 2, 5, 2 ** 63 - 1, 2 ** 63 - 1, 2 ** 63 - 2, -1]


def gen_effs(r, kinds):
    if r.random() < 0.6:
        return []
    return [["next"] if r.choice(kinds) == "next" else ["set", str(r.choice(BIG))] for _ in range(r.randint(1, 2))]


# ---------------------------------------------------------------- iter(seq)

class Seq:
    def __init__(self, scripts):
        self.scripts = list(scripts)

    def __getitem__(self, i):
        LOG.append(f"get:{i}")
        sc = self.scripts.pop(0) if self.scripts else {"x": "IndexError"}
        play(sc, self.it)
        if "r" in sc:
            return sc["r"]
        x = EXC[sc["x"]]
        if issubclass(x, (IndexError, StopIteration)) and len(self.it.__reduce__()) == 2:
            raise ValueError("guard")
        raise x("s")


def gen_seq(r):
    scs = [{"eff": gen_effs(r, ["next", "set"]), **({"r": r.randrange(10)} if r.random() < 0.7 else
            {"x": r.choice(["IndexError", "MyIE", "StopIteration", "MySI", "ValueError", "OverflowError", "KeyError"])})}
           for _ in range(r.randint(1, 6))]
    ops = [["next"] if r.random() < 0.85 else ["set", str(r.choice(BIG))] for _ in range(r.randint(1, 7))]
    return {"mod": "bytecode", "fn": "itany_seq", "scripts": scs, "ops": ops, "capi": r.random() < 0.5}


def run_seq(c):
    LOG.clear()
    s = Seq(c["scripts"])
    s.it = it = P.PySeqIter_New(s) if c["capi"] else iter(s)
    out = []

    def show():
        x = it.__reduce__()
        assert x[0] is iter and (x[1] == ((),) or x[1][0] is s)
        return x[2] if len(x) == 3 else None
    out.append(show())
    for op in c["ops"]:
        r = outcome(lambda: step(it) if op[0] == "next" else it.__setstate__(int(op[1])))
        out.append([r, show()])
    return {"out": out, "log": list(LOG)}


class DictSub(dict):
    pass


class HasGet:
    def __getitem__(self, i):
        LOG.append("called")
        raise IndexError


NEWS = {"int": 5, "none": None, "dict": {}, "dictsub": DictSub(), "set": {1}, "object": object(), "list": [1], "tuple": (),
        "str": "ab", "getitem": HasGet(), "range": range(3), "proxy": types.MappingProxyType({}), "bytes": b"x"}
# tp_as_sequence->sq_item, and dict and its subclasses are refused
IS_SEQ = ["list", "tuple", "str", "getitem", "range", "bytes"]


def gen_new(r):
    if r.random() < 0.6:
        return {"mod": "bytecode", "fn": "itany_new", "kind": "seq", "a": r.choice(list(NEWS)), "b": "", "seqs": IS_SEQ}
    return {"mod": "bytecode", "fn": "itany_new", "kind": r.choice(["call", "anext"]), "a": r.choice(list(NEWS)),
            "b": r.choice(list(NEWS)), "seqs": IS_SEQ}


def run_new(c):
    LOG.clear()
    a, b = NEWS[c["a"]], NEWS.get(c["b"])
    name = lambda x: next(k for k, v in NEWS.items() if v is x)
    if c["kind"] == "anext":
        o = anext(AI(a), b)
        w = [ctypes.cast(ctypes.c_void_p.from_address(id(o) + off), PO).value for off in (16, 24)]
        return {"r": [name(w[0]), name(w[1])], "log": list(LOG)}

    def f():
        if c["kind"] == "seq":
            it = P.PySeqIter_New(a)
            assert type(it) is type(iter(HasGet()))
            red = it.__reduce__()
            return [name(red[1][0]), red[2]]
        red = P.PyCallIter_New(a, b).__reduce__()
        return [name(red[1][0]), name(red[1][1])]
    r = outcome(f)
    return {"r": r[1] if r[0] == "ok" else r, "log": list(LOG)}


# ---------------------------------------------------------------- iter(callable, sentinel)

class Sent:
    def __init__(self, scripts):
        self.scripts = list(scripts)

    def __eq__(self, o):
        LOG.append(f"eq:{'sent' if o is self else o}")
        sc = self.scripts.pop(0) if self.scripts else {"r": False}
        play(sc, self.it)
        if "x" in sc:
            raise EXC[sc["x"]]("q")
        return {"NotImpl": NotImplemented, "two": 2, "empty": ""}.get(sc["r"], sc["r"])

    def __repr__(self):
        return "sent"


class BD(dict):
    def __getitem__(self, k):
        LOG.append(f"look:{k}")
        sc, it = dict.__getitem__(self, "_")
        play(sc, it)
        if "x" in sc:
            raise EXC[sc["x"]](k)
        return sc["r"]


def gen_call(r):
    ans = lambda p, vals, xs: {"r": r.choice(vals)} if r.random() < p else {"x": r.choice(xs)}
    calls = [{"eff": gen_effs(r, ["next"]), **ans(0.8, [1, 2, 3, 4, "sent"], ["StopIteration", "MySI", "ValueError", "IndexError"])}
             for _ in range(r.randint(1, 7))]
    eqs = [{"eff": gen_effs(r, ["next"]) if r.random() < 0.6 else [],
            **ans(0.85, [False, False, False, "NotImpl", "empty", True, "two"], ["StopIteration", "ValueError"])}
           for _ in range(r.randint(0, 7))]
    ops = []
    for _ in range(r.randint(1, 7)):
        if r.random() < 0.75:
            ops.append(["next"])
        else:
            m = r.choice(["normal", "dict", "empty", "sub", "sub"])
            ops.append(["reduce", m, {"eff": gen_effs(r, ["next"]), **ans(0.6, [7], ["ValueError", "KeyError", "StopIteration"])}])
    return {"mod": "bytecode", "fn": "itany_call", "calls": calls, "eqs": eqs, "ops": ops, "capi": r.random() < 0.5}


def run_call(c):
    LOG.clear()
    calls = list(c["calls"])
    sent = Sent(c["eqs"])

    def f():
        LOG.append("call")
        sc = calls.pop(0) if calls else {"x": "StopIteration"}
        play(sc, it)
        if "x" in sc:
            raise EXC[sc["x"]]("c")
        return sent if sc["r"] == "sent" else sc["r"]
    sent.it = it = P.PyCallIter_New(f, sent) if c["capi"] else iter(f, sent)

    def red(m, sc):
        b = {"normal": {"iter": iter}, "dict": {"iter": 7}, "empty": {}}.get(m)
        g = {"__builtins__": BD(_=(sc, it)) if b is None else b, "it": it}
        exec("r = it.__reduce__()", g)
        x = g["r"]
        assert len(x) == 2 and type(x) is tuple
        live = x[1] != ((),)
        assert not live or (x[1][0] is f and x[1][1] is sent and len(x[1]) == 2)
        return ["iter" if x[0] is iter else x[0], live]
    out = []
    for op in c["ops"]:
        r = outcome(lambda: step(it) if op[0] == "next" else red(op[1], op[2]))
        if r[0] == "ok" and r[1] is sent:
            r = ["ok", "sent"]
        # by identity: the tuple comparison would call __eq__
        out.append([r, len(it.__reduce__()[1]) == 2])
    return {"out": out, "log": list(LOG)}


# ---------------------------------------------------------------- anext(aiter, default)

class AI:
    def __init__(self, w):
        self.w = w

    def __anext__(self):
        return self.w


class Yield:
    def __init__(self, v):
        self.v = v

    def __await__(self):
        yield self.v


def finish(e):
    if e[0] == "x":
        raise EXC[e[1]]("e")
    return e[1]


async def coro(items, end):
    for v in items:
        await Yield(v)
    return finish(end)


@types.coroutine
def cogen(items, end):
    for v in items:
        yield v
    return finish(end)


def plain():
    yield 1


async def agen(items):
    for v in items:
        yield v


class It:
    def __init__(self, scripts):
        self.scripts = list(scripts)

    def __iter__(self):
        return self

    def __next__(self):
        LOG.append("step")
        sc = self.scripts.pop(0) if self.scripts else {"x": "StopIteration"}
        if "x" in sc:
            raise EXC[sc["x"]]("i")
        return sc["r"]


class Iterable:
    """No iterator: it has no __next__."""
    def __iter__(self):
        return iter([1])


class Aw:
    __module__ = "pf"
    __qualname__ = "O.Aw"

    def __init__(self, c):
        self.c, self.aw = c, list(c["aw"])
        self.it = It(c["its"])
        self.lst = iter(c["items"])

    def __await__(self):
        LOG.append("await")
        k = self.aw.pop(0) if self.aw else "it"
        if k in EXC:
            raise EXC[k]("a")
        if k in ("coro", "cogen"):
            x = (coro if k == "coro" else cogen)([], ["r", None])
            x.close()
            return x
        return {"it": lambda: self.it, "list": lambda: self.lst, "fresh": lambda: iter([7, 8]), "int": lambda: 5,
                "none": lambda: None, "iterable": Iterable}[k]()


Iterable.__module__, Iterable.__qualname__ = "pf", "Q.Iterable"
LONG = {f"long{n}": type(n_, (), {})() for n, n_ in enumerate(["x" * 100, "y" * 101, "é" * 60, "z" * 98 + "€€"])}
DFLT = {"D": "D", "None": None, "tuple": (1, 2), "empty": (), "exc": ValueError("dv")}


def gen_anext(r):
    end = lambda: r.choice([["r", 0], ["r", None], ["r", 6], ["x", "ValueError"], ["x", "StopAsyncIteration"], ["x", "StopAsyncIteration"], ["x", "MySA"]])
    return {"mod": "bytecode", "fn": "itany_anext", "w": r.choice(["aw"] * 8 + ["coro"] * 3 + ["cogen"] * 2 + ["asend"] * 2 + ["gen", "int", *LONG]),
            "items": [r.randrange(9) for _ in range(r.randint(0, 3))], "end": end(),
            "aw": [r.choice(["it"] * 9 + ["list"] * 4 + ["fresh", "int", "none", "iterable", "coro", "cogen", "ValueError", "StopAsyncIteration", "StopIteration"])
                   for _ in range(r.randint(0, 5))],
            "its": [{"r": r.randrange(9)} if r.random() < 0.5 else {"x": r.choice(["StopIteration", "MySI", "StopAsyncIteration", "MySA", "ValueError"])}
                    for _ in range(r.randint(0, 5))],
            "dflt": r.choice(list(DFLT)), "n": r.randint(1, 6), "names": {k: type(v).__name__ for k, v in LONG.items()}}


def run_anext(c):
    LOG.clear()
    k = c["w"]
    g = None
    if k == "asend":
        g = agen(c["items"])
    w = (Aw(c) if k == "aw" else coro(c["items"], c["end"]) if k == "coro" else cogen(c["items"], c["end"]) if k == "cogen"
         else g.__anext__() if k == "asend" else plain() if k == "gen" else 5 if k == "int" else LONG[k])
    d = DFLT[c["dflt"]]
    a = anext(AI(w), d)
    assert not LOG and [ctypes.c_size_t.from_address(id(a) + o).value for o in (16, 24)] == [id(w), id(d)]
    out = []
    for _ in range(c["n"]):
        try:
            r = step(a)
            out.append("NULL" if r is NULL else ["ok", r])
        except StopIteration as e:
            v = e.value
            if type(e) is StopIteration and v is d and d is not None:
                out.append("default")
            else:
                out.append(["exc", type(e).__name__, v])
        except BaseException as e:
            out.append(["exc", type(e).__name__, str(e)])
    if k == "coro":
        w.close()
    return {"out": out, "log": list(LOG)}


RUN = {"itany_seq": run_seq, "itany_new": run_new, "itany_call": run_call, "itany_anext": run_anext}


def gen_case(r):
    x = r.random()
    return (gen_seq if x < 0.32 else gen_new if x < 0.38 else gen_call if x < 0.7 else gen_anext)(r)


if __name__ == "__main__":
    gc.disable()
    main(gen_case, lambda c: {"ok": RUN[c["fn"]](c)}, default_cases=20000)
