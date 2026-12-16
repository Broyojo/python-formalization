"""Differential test of the methods of `iter(seq)` (`__length_hint__`, `__reduce__`,
`__setstate__`, with `__next__`) and of the `anext(aiter, default)` awaitable (`send`,
`throw`, `close`), Objects/iterobject.c, against the models in
lean/PyLean/Bytecode/IterObjMethods.lean.

Sequences whose `__len__` raises, lies, returns a non-int or re-enters the iterator
(`__setstate__`, `next`, exhausting it); `__setstate__` with huge, negative and non-int
arguments; `__reduce__` under replaced builtins (`iter` rebound, missing, a dict subclass
whose `__getitem__` raises or moves the iterator). For `anext`, awaitables whose `__await__`
raises, returns a non-iterator or an iterator lacking `send`/`throw`/`close`, native
coroutines, and non-awaitables, driven without asyncio: the awaitable's methods are called
directly. Each case runs in this process and records the outcome and the order of the
Python-level calls; the model must reproduce both exactly.
"""

import sys
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main

warnings.simplefilter("ignore")

BIG = [0, 1, -1, 2, 3, 5, -5, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, -2**64, 10**30]


def exc(e):
    return ["exc", type(e).__name__, str(e)]


# ---------------------------------------------------------------- iter(seq)

class Seq:
    def __init__(self, script):
        self.script = script

    def __getitem__(self, i):
        a = self.script[i] if 0 <= i < len(self.script) else -1
        if a == -1:
            raise IndexError("out")
        if a == -2:
            raise StopIteration
        if a == -3:
            raise ValueError("v")
        return a


class IntSub(int):
    pass


class Idx:
    def __index__(self):
        return 1


def mk_arg(a):
    k, v = a
    if k == "i":
        return v
    if k == "b":
        return bool(v)
    if k == "isub":
        return IntSub(v)
    return {"f": 2.5, "s": "3", "idx": Idx(), "none": None}[k]


def mk_len(mode, holder):
    k, v = mode

    def length(self):
        it = holder[0]
        if k == "honest":
            return len(self.script)
        if k == "lie":
            return v
        if k == "bool":
            return True
        if k == "raise":
            raise ValueError("len")
        if k == "str":
            return "x"
        if k == "float":
            return 2.0
        if k == "set":
            it.__setstate__(v)
            return len(self.script)
        if k == "exhaust":
            for _ in it:
                pass
            return len(self.script)
        if k == "next":
            next(it)
            return len(self.script)
        raise AssertionError(k)
    return length


class BD(dict):
    def __getitem__(self, key):
        mode, holder = dict.__getitem__(self, "__mode")
        it = holder[0]
        if mode == "sub_raise":
            raise ValueError("bd")
        if mode == "sub_key":
            raise KeyError(key)
        if mode == "sub_exhaust":
            for _ in it:
                pass
            return "I"
        if mode == "sub_set":
            it.__setstate__(1)
            return "I"
        raise AssertionError(mode)


def enc_reduce(r, seq):
    f = r[0]
    fe = "iter" if f is iter else f
    if len(r) == 2:
        assert r[1] == ((),)
        return ["red", fe, None, None]
    assert r[1] == (seq,) and len(r) == 3
    return ["red", fe, "seq", r[2]]


def run_seqiter(case):
    holder = [None]
    attrs = {}
    if case["len"][0] != "none":
        attrs["__len__"] = mk_len(case["len"], holder)
    cls = type("S", (Seq,), attrs)
    seq = cls(case["script"])
    it = iter(seq)
    holder[0] = it
    out = []
    for op, arg in case["ops"]:
        try:
            if op == "next":
                out.append(["ok", next(it)])
            elif op == "hint":
                h = it.__length_hint__()
                out.append(["ok", "NotImplemented" if h is NotImplemented else h])
            elif op == "set":
                r = it.__setstate__(mk_arg(arg))
                assert r is None
                out.append(["ok", None])
            else:
                b = case["builtins"]
                if b == "normal":
                    r = it.__reduce__()
                else:
                    bd = {"dict42": lambda: {"iter": 42}, "empty": dict}.get(b)
                    bd = bd() if bd else BD(__mode=(b, holder))
                    g = {"__builtins__": bd, "it": it}
                    exec("r = it.__reduce__()", g)
                    r = g["r"]
                out.append(enc_reduce(r, seq))
        except StopIteration as e:
            out.append(exc(e))
        except Exception as e:
            out.append(exc(e))
    return out


SCRIPT = [0, 1, 7, 9, -1, -2, -3]
LENS = [("none", 0), ("honest", 0), ("honest", 0), ("bool", 0), ("raise", 0), ("str", 0),
        ("float", 0), ("exhaust", 0), ("next", 0)]
ARGS = [("f", 0), ("s", 0), ("idx", 0), ("none", 0), ("b", 1), ("b", 0), ("isub", 2), ("isub", -3)]
BUILTINS = ["normal", "normal", "dict42", "empty", "sub_raise", "sub_key", "sub_exhaust", "sub_set"]


def gen_seqiter(r):
    script = [r.choice(SCRIPT) for _ in range(r.randint(0, 5))]
    ln = r.choice(LENS + [("lie", r.choice(BIG)), ("set", r.choice(BIG))])
    ops = []
    for _ in range(r.randint(1, 8)):
        op = r.choice(["next", "next", "hint", "hint", "set", "reduce"])
        arg = ("i", r.choice(BIG + [len(script)])) if r.random() < 0.7 else r.choice(ARGS)
        ops.append([op, list(arg)])
    return dict(mod="bytecode", fn="seqiter_m", script=script, len=[ln[0], str(ln[1])],
                builtins=r.choice(BUILTINS), ops=[[o, [a[0], str(a[1])]] for o, a in ops])


def decode_seqiter(case):
    c = dict(case)
    c["ops"] = [[o, (a[0], int(a[1]))] for o, a in case["ops"]]
    c["len"] = (case["len"][0], int(case["len"][1]))
    return c


# ---------------------------------------------------------------- anext

LOG = []


class TupSub(tuple):
    pass


def enc(v):
    if v is None or isinstance(v, (int, str)) and not isinstance(v, bool):
        return v
    if isinstance(v, TupSub):
        return {"ts": [enc(x) for x in v]}
    if isinstance(v, tuple):
        return {"t": [enc(x) for x in v]}
    if isinstance(v, list):
        return {"l": [enc(x) for x in v]}
    if v is ValueError:
        return {"cls": "ValueError"}
    if isinstance(v, ValueError):
        return {"inst": str(v)}
    raise AssertionError(repr(v))


def dec(j):
    if j is None or isinstance(j, (int, str)):
        return j
    if "ts" in j:
        return TupSub(dec(x) for x in j["ts"])
    if "t" in j:
        return tuple(dec(x) for x in j["t"])
    if "l" in j:
        return [dec(x) for x in j["l"]]
    if "cls" in j:
        return ValueError
    if "inst" in j:
        return ValueError(j["inst"])
    raise AssertionError(j)


def mk_it(modes):
    attrs = {"__iter__": lambda self: self, "__next__": lambda self: 0}
    for m in ("send", "throw", "close"):
        mode = modes[m]
        if mode == "missing":
            continue
        if mode == "nocall":
            attrs[m] = 5
            continue

        def meth(self, *args, m=m, mode=mode):
            LOG.append(f"{m}:{len(args)}")
            if mode == "ret":
                return ("r", m, args)
            if mode == "valerr":
                raise ValueError(m)
            if mode == "sai":
                raise StopAsyncIteration(m)
            if mode == "stop":
                raise StopIteration(m)
            raise AssertionError(mode)
        attrs[m] = meth
    return type("It", (), attrs)()


class Aw:
    def __init__(self, mode, it):
        self.mode, self.it = mode, it

    def __await__(self):
        LOG.append("await")
        if self.mode == "it":
            return self.it
        if self.mode == "raise":
            raise ValueError("aw")
        if self.mode == "sai":
            raise StopAsyncIteration("aw")
        if self.mode == "nonit":
            return 5
        if self.mode == "coro":
            c = co_ret()
            c.close()
            return c
        raise AssertionError(self.mode)


async def co_ret():
    return "cv"


async def co_sai():
    raise StopAsyncIteration


async def co_raise():
    raise ValueError("c")


class AI:
    def __init__(self, w):
        self.w = w

    def __anext__(self):
        return self.w


def run_anext(case):
    LOG.clear()
    kind = case["wrapped"]
    if kind == "int":
        w = 5
    elif kind.startswith("coro_"):
        w = {"coro_ret": co_ret, "coro_sai": co_sai, "coro_raise": co_raise}[kind]()
    else:
        w = Aw(kind, mk_it(case["it"]))
    aw = anext(AI(w), "D")
    args = [dec(a) for a in case["args"]]
    try:
        v = getattr(aw, case["meth"])(*args)
        res = ["ok", enc(v)]
    except StopIteration as e:
        res = ["exc", "StopIteration", str(e), enc(e.value)]
    except Exception as e:
        res = ["exc", type(e).__name__, str(e), None]
    if kind.startswith("coro_"):
        w.close()
    return {"res": res, "log": list(LOG)}


SEND_ARGS = [None, 5, "s", {"t": []}, {"t": [1]}, {"t": [1, 2]}, {"l": [1, 2]}, {"ts": [3, 4]}]
THROW_ARGS = [[{"cls": "ValueError"}], [{"cls": "ValueError"}, {"inst": "t"}], [],
              [{"cls": "ValueError"}, {"inst": "t"}, None], [1, 2, 3]]
IT_MODES = ["missing", "nocall", "ret", "ret", "valerr", "sai", "stop"]


def gen_anext(r):
    kind = r.choice(["int", "it", "it", "it", "it", "raise", "sai", "nonit", "coro",
                     "coro_ret", "coro_sai", "coro_raise"])
    meth = r.choice(["send", "send", "throw", "close"])
    if meth == "send":
        args = [r.choice(SEND_ARGS)]
    elif meth == "throw":
        args = r.choice(THROW_ARGS[:4] if kind.startswith("coro_") else THROW_ARGS)
    else:
        args = []
    it = {m: r.choice(IT_MODES) for m in ("send", "throw", "close")}
    return dict(mod="bytecode", fn="anext_m", wrapped=kind, it=it, meth=meth, args=args)


def gen_case(r):
    return gen_seqiter(r) if r.random() < 0.55 else gen_anext(r)


def run_python(case):
    if case["fn"] == "seqiter_m":
        return {"ok": run_seqiter(decode_seqiter(case))}
    return {"ok": run_anext(case)}


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=17000)
