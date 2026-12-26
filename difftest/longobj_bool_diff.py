"""Differential test of `bool(...)` and `~bool` (Objects/boolobject.c:29-84) over arbitrary objects, against
lean/PyLean/LongObj/BoolObjAny.lean: bool_vectorcall (a call), bool_new (`bool.__new__(bool, ...)`) and bool_invert.

The arguments are True, False, None, numbers, containers, and objects with a scripted `__bool__` or `__len__` that logs,
raises, or returns anything; `__bool__ = None` too. `~v` runs under filters that show, ignore or raise the warning and with
a `warnings.showwarning` that raises; its category, text and place (stack level 1 is the line of the `~`) are compared."""

import operator
import sys
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main  # noqa: E402

LOG = []
EXC = {e.__name__: e for e in (ValueError, TypeError, StopIteration, IndexError, OverflowError, AttributeError)}
LONG = ["T", "x" * 200, "y" * 201, "é" * 101, "z" * 199 + "€"]


def method(name, sc):
    def f(self):
        LOG.append(name)
        if "x" in sc:
            raise EXC[sc["x"]](name)
        return make(sc["r"])
    return f


def make(o):
    k = o["k"]
    if k == "bool":
        return o["v"] == "1"
    if k == "int":
        return int(o["v"])
    if k == "none":
        return None
    if k == "float":
        return 0.5
    if k == "str":
        return o["v"]
    if k == "list":
        return list(o["v"])
    if k == "isub":
        return type(o["name"], (int,), {"__module__": "pf"})(int(o["v"]))
    ns = {"__module__": "pf"}
    for key in ("bool", "len", "index"):
        if key in o:
            ns[f"__{key}__"] = None if o[key] is None else method(key, o[key])
    return type(o["name"], (), ns)()


def g_name(r):
    return r.choice(LONG) if r.random() < 0.15 else "T"


def g_int(r):
    return str(r.choice([0, 0, 1, 2, -1, -2, 2 ** 63 - 1, 2 ** 63, 2 ** 64, -2 ** 63, -2 ** 63 - 1, 2 ** 31, 2 ** 32]))


def g_plain(r):
    return r.choice([{"k": "bool", "v": "1"}, {"k": "bool", "v": "0"}, {"k": "none"}, {"k": "int", "v": g_int(r)},
                     {"k": "isub", "name": g_name(r), "v": g_int(r)}, {"k": "float"}, {"k": "str", "v": r.choice(["", "a"])},
                     {"k": "list", "v": r.choice(["", "ab"])}, {"k": "obj", "name": g_name(r)}])


def g_script(r, val):
    return {"x": r.choice(list(EXC))} if r.random() < 0.2 else {"r": val()}


def g_arg(r):
    if r.random() < 0.3:
        return g_plain(r)
    o = {"k": "obj", "name": g_name(r)}
    x = r.random()
    if x < 0.6:
        o["bool"] = None if r.random() < 0.08 else g_script(
            r, lambda: {"k": "bool", "v": r.choice("01")} if r.random() < 0.6 else g_plain(r))
    if x > 0.4:
        def val():
            y = r.random()
            if y < 0.6:
                return {"k": "int", "v": g_int(r)}
            if y < 0.8:
                return {"k": "obj", "name": g_name(r), "index": g_script(r, lambda: g_plain(r))}
            return g_plain(r)
        o["len"] = g_script(r, val)
    return o


def gen_case(r):
    act = r.choice(["ok", "ok", "ignore", "error", "raise"])
    if r.random() < 0.1:
        return {"mod": "longobj", "fn": "bool_invert_warn", "act": act, "a": r.random() < 0.5, "op": r.random() < 0.5}
    n = r.choice([0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 7])
    return {"mod": "longobj", "fn": "bool_call", "via": r.choice(["call", "new"]), "act": act,
            "args": [g_arg(r) for _ in range(n)], "nkw": r.choice([0] * 9 + [1, 2])}


TILDE = {op: compile("\n\n" + src, "<level 1>", "eval") for op, src in ((False, "~v"), (True, "op(v)"))}


def run_python(c):
    LOG.clear()
    with warnings.catch_warnings():
        warnings.simplefilter({"error": "error", "ignore": "ignore"}.get(c["act"], "always"))

        def showwarning(message, category, filename, lineno, file=None, line=None):
            level = 1 if c["fn"] == "bool_call" or (filename, lineno) == ("<level 1>", 3) else f"{filename}:{lineno}"
            LOG.append(f"w:{category.__name__}:{message}:{level}")
            if c["act"] == "raise":
                raise ValueError("w")
        warnings.showwarning = showwarning
        try:
            if c["fn"] == "bool_invert_warn":
                r = eval(TILDE[c["op"]], {"v": c["a"], "op": operator.invert})
                assert type(r) is int
                out = {"ret": str(r)}
            else:
                args = [make(o) for o in c["args"]]
                kw = dict(zip(("x", "object"), (1, 2))) if c["nkw"] == 2 else {"x": 1} if c["nkw"] else {}
                r = bool.__new__(bool, *args, **kw) if c["via"] == "new" else bool(*args, **kw)
                assert r is True or r is False
                out = {"ret": r}
        except Exception as e:
            out = {"exc": type(e).__name__, "msg": str(e)}
        return {"ok": [out, list(LOG)]}


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=20000)
