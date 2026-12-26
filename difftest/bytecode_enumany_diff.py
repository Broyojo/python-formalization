"""Differential test of `enumerate` (Objects/enumobject.c:20-289) over arbitrary objects, against
lean/PyLean/Bytecode/EnumObj.lean: enum_new_impl, check_keyword, enumerate_vectorcall, enum_next, enum_next_long,
increment_longindex_lock_held and enum_reduce.

`enumerate(*pos, **kw)` runs with every number of arguments and any keywords (a subclass of str with its own `__str__`
too), and `Sub(...)`, `enumerate.__new__(Sub, ...)` reach enum_new_impl by `tp_new`. `start` is an int near the edges of
Py_ssize_t, an instance of a subclass, an object with a scripted `__index__`, or none of these. The scripts of the wrapped
iterator log, raise, and call `next` on the same `enumerate`, keeping or dropping the pair. `tp_iternext` is called by
address, so an end without an exception is told apart from a StopIteration. Each pair is compared with its index, its item
and whether it is the tuple `en_result` of the `enumerate`; the pairs that were kept are compared again at the end.

Not reached: failing allocations.
"""

import ctypes
import gc
import json
import sys
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from bytecode_iterany_diff import NULL, step  # noqa: E402
from common import main  # noqa: E402

LOG = []
S = None  # the running case
EXC = {e.__name__: e for e in (IndexError, StopIteration, ValueError, TypeError, OverflowError, KeyError)}
LONG = ["T", "x" * 199, "y" * 201, "é" * 101, "z" * 198 + "€"]


class State:
    pass


def answer(sc, msg):
    LOG.append(msg)
    if "x" in sc:
        raise EXC[sc["x"]](msg)
    return make(sc["r"]) if type(sc["r"]) is dict else sc["r"]


class KwS(str):
    def __str__(self):
        return answer(self.sc, "str")


class Sub(enumerate):
    pass


def nxt():
    return step(S.en)


def show(p):
    return f"{p[0]},{json.dumps(p[1])}"


def is_result(p):
    return id(p) == ctypes.c_size_t.from_address(id(S.en) + 32).value


class It:
    def __iter__(self):
        LOG.append("iter")
        return self

    def __next__(self):
        sc = S.steps.pop(0) if S.steps else {"x": "StopIteration"}
        LOG.append("next")
        for keep in sc.get("eff", []):
            try:
                p = nxt()
            except BaseException as e:
                LOG.append(f"n!{type(e).__name__}")
                continue
            if p is NULL:
                LOG.append("n!NULL")
                continue
            LOG.append(f"n:{show(p)}:{str(is_result(p)).lower()}")
            if keep:
                S.kept.append(p)
            del p
        if "x" in sc:
            raise EXC[sc["x"]]("i")
        return sc["r"]


def cls(name, **ns):
    return type(name, (), {"__module__": "pf", **ns})


def make(o):
    k = o["k"]
    if k == "int":
        return int(o["v"])
    if k == "bool":
        return o["v"] == "1"
    if k == "isub":
        return type(o["name"], (int,), {"__module__": "pf"})(int(o["v"]))
    if k == "float":
        return 1.5
    if k == "none":
        return None
    if k == "str":
        return ""
    if k == "list":
        return list(o["items"])
    if k == "idx":
        return cls(o["name"], __index__=lambda self: answer(o["sc"], "index"))()
    if k == "plain":
        return cls(o["name"])()
    if k == "iter":
        return cls(o["name"], __iter__=lambda self: answer(o["sc"], "iter"))()
    if k == "seq":
        return cls(o["name"], __getitem__=lambda self, i: o["items"][i])()
    return type(o["name"], (It,), {"__module__": "pf"})()


# --- generation ---

M = 2 ** 63


def g_int(r):
    return r.choice([0, 0, 1, -1, 5, M - 1, M - 2, M - 3, M, M + 1, -M, -M - 1, -M - 2, 2 ** 64, -2 ** 70, r.randint(-99, 99)])


def g_name(r):
    return r.choice(LONG) if r.random() < 0.15 else "T"


def g_any(r):
    return r.choice([{"k": "float"}, {"k": "none"}, {"k": "str"}, {"k": "plain", "name": g_name(r)}])


def g_intlike(r):
    return r.choice([{"k": "int", "v": str(g_int(r))}, {"k": "isub", "name": g_name(r), "v": str(g_int(r))},
                     {"k": "bool", "v": r.choice("01")}])


def g_start(r):
    x = r.random()
    if x < 0.55:
        return {"k": "int", "v": str(g_int(r))}
    if x < 0.65:
        return g_intlike(r)
    if x < 0.92:
        sc = {"r": g_intlike(r) if r.random() < 0.85 else g_any(r)} if r.random() < 0.8 else {"x": r.choice(list(EXC))}
        return {"k": "idx", "name": g_name(r), "sc": sc}
    return g_any(r)


def g_items(r):
    return [r.choice([1, 2, "a", None, 7]) for _ in range(r.randint(0, 5))]


def g_iterable(r):
    x = r.random()
    if x < 0.55:
        return {"k": "it", "name": "It"}
    if x < 0.67:
        return {"k": "list", "items": g_items(r)}
    if x < 0.76:
        return {"k": "seq", "name": g_name(r), "items": g_items(r)}
    if x < 0.94:
        sc = {"x": r.choice(list(EXC))} if r.random() < 0.3 else {
            "r": {"k": "it", "name": "It"} if r.random() < 0.6 else r.choice([g_any(r), {"k": "list", "items": []}])}
        return {"k": "iter", "name": g_name(r), "sc": sc}
    return r.choice([{"k": "int", "v": "3"}, g_any(r)])


def g_kw(r, name):
    if r.random() < 0.12:
        name = r.choice(["iterable", "start", "x", "", "Start", "é", "it er"])
    k = {"t": name}
    if r.random() < 0.15:
        k["sc"] = {"r": r.choice(["zz", "", name])} if r.random() < 0.7 else {"x": r.choice(list(EXC))}
    return k


def gen_case(r):
    it, st = g_iterable(r), g_start(r)
    c = {"mod": "bytecode", "fn": "enumany", "via": r.choice(["call"] * 5 + ["enumerate", "Sub"]), "pos": [], "kw": [],
         "act": r.choice(["ok", "ok", "error", "raise"])}
    if c["via"] != "call":
        c["pos"] = [it, st] if r.random() < 0.8 else [it]
    else:
        x = r.random()
        if x < 0.25:
            c["pos"] = [it, st]
        elif x < 0.35:
            c["pos"] = [it]
        elif x < 0.55:
            c["pos"], c["kw"] = [it], [[g_kw(r, "start"), st]]
        elif x < 0.65:
            c["kw"] = [[g_kw(r, "iterable"), it]]
        elif x < 0.8:
            c["kw"] = [[g_kw(r, "iterable"), it], [g_kw(r, "start"), st]]
        elif x < 0.93:
            c["kw"] = [[g_kw(r, "start"), st], [g_kw(r, "iterable"), it]]
        else:
            n = r.randint(0, 5)
            p = r.randint(0, n)
            c["pos"] = [r.choice([it, st]) for _ in range(p)]
            c["kw"] = [[g_kw(r, k), r.choice([it, st])] for k in r.sample(["iterable", "start", "x", "y", "z"], n - p)]
        if len({k["t"] for k, _ in c["kw"]}) < len(c["kw"]):
            return None
    c["steps"] = [{"eff": [r.random() < 0.4 for _ in range(r.randint(1, 2))] if r.random() < 0.25 else [],
                   **({"r": r.choice([1, 2, "a", None, 7])} if r.random() < 0.8 else {"x": r.choice(list(EXC))})}
                  for _ in range(r.randint(0, 8))]
    ops = []
    for _ in range(r.randint(1, 9)):
        x = r.random()
        ops.append(["next", r.random() < 0.4] if x < 0.75 else ["release", r.randrange(3)] if x < 0.85 else
                   ["reduce"] if x < 0.95 else ["rebuild"])
    c["ops"] = ops
    return c


# --- the run ---

KIND = {"list_iterator": "listit", "iterator": "seqit", "str_ascii_iterator": "strit", "str_iterator": "strit"}


def exc(e):
    return ["exc", type(e).__name__, e.args[0] if type(e) is KeyError else str(e)]


def reduced():
    t, (it, i) = S.en.__reduce__()
    assert type(i) is int and t is type(S.en)
    return [t.__name__, KIND.get(type(it).__name__, "it"), str(i)]


def run(c):
    global S
    S = State()
    S.steps, S.kept, S.en = list(c["steps"]), [], None
    pos = [make(o) for o in c["pos"]]
    kw = {}
    for k, v in c["kw"]:
        key = k["t"]
        if "sc" in k:
            key = KwS(key)
            key.sc = k["sc"]
        kw[key] = make(v)
    try:
        if c["via"] == "call":
            S.en = enumerate(*pos, **kw)
        elif c["via"] == "Sub" and len(c["ops"]) % 2:
            S.en = Sub(*pos)
        else:
            S.en = enumerate.__new__(Sub if c["via"] == "Sub" else enumerate, *pos)
    except Exception as e:
        return {"new": exc(e), "log": list(LOG)}
    del pos, kw
    first, out = reduced(), []
    for op in c["ops"]:
        if op[0] == "next":
            try:
                p = nxt()
            except Exception as e:
                out.append(exc(e))
                continue
            if p is NULL:
                out.append("NULL")
                continue
            assert type(p) is tuple and len(p) == 2 and type(p[0]) is int
            out.append(["ok", show(p), is_result(p)])
            if op[1]:
                S.kept.append(p)
            del p
        elif op[0] == "release":
            del S.kept[op[1]:op[1] + 1]
        elif op[0] == "rebuild":
            t, a = S.en.__reduce__()
            S.en = t(*a)
        else:
            out.append(reduced())
    return {"new": first, "out": out, "kept": [show(p) for p in S.kept], "log": list(LOG)}


def run_python(c):
    LOG.clear()
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["act"] == "error" else "always")

        def showwarning(message, category, filename, lineno, file=None, line=None):
            LOG.append(f"w:{category.__name__}:{message}:1")
            if c["act"] == "raise":
                raise ValueError("w")
        warnings.showwarning = showwarning
        return {"ok": run(c)}


if __name__ == "__main__":
    gc.disable()
    main(gen_case, run_python, default_cases=20000)
