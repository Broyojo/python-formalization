"""Lib/genericpath.py on scripted objects and globals (scripted.py), against lean/PyLean/TextLibs/Gp/Path.lean; `_commonprefix` and
`_splitext` also with the real globals on str, bytes and lists.

    python3 difftest/textlibs_genericpath.py [--cases N] [--seed S]
"""
import builtins
import genericpath as M
import sys
import types

import common
import scripted as X
from scripted import G, I, T, dec, step

Base = X.Base
for _op, _name in (("__ne__", "ne"), ("__lt__", "lt"), ("__gt__", "gt")):
    setattr(Base, _op, (lambda n: lambda s, o: step(n, s, o))(_name))
Base.__repr__ = lambda s: step("repr", s)


class Endless(BaseException):
    """An iterator is asked when the tape is empty: it would give None for ever."""


def _next(self):
    if not X.ST.tape:
        raise Endless
    return step("next", self)


Base.__next__ = _next
ONE = ["exists", "lexists", "isfile", "isdir", "islink", "isjunction", "isdevdrive", "getsize", "getmtime", "getatime", "getctime"]
TWO = ["samestat", "samefile", "sameopenfile"]


class FakeTuple(type):
    """The global `tuple`: a scripted call, and the real class for `isinstance`."""

    def __call__(cls, *args):
        return step("call", G("tuple"), *args)

    def __instancecheck__(cls, o):
        return builtins.isinstance(o, tuple)


FT = FakeTuple("FT", (), {})


def warn(msg, category, stacklevel):
    return step("call", G("warnings.warn"), msg, G(category.__name__), stacklevel)


def patched(thunk):
    ns = lambda m, *names: types.SimpleNamespace(**{n: G(f"{m}.{n}") for n in names})
    new = {"os": ns("os", "stat", "lstat", "fstat", "fspath"), "stat": ns("stat", "S_ISREG", "S_ISDIR", "S_ISLNK"),
           "min": G("min"), "max": G("max"), "map": G("map"), "tuple": FT}
    old, missing = {}, object()
    for k, v in new.items():
        old[k] = vars(M).get(k, missing)
        setattr(M, k, v)
    w = sys.modules["warnings"]
    sys.modules["warnings"] = types.SimpleNamespace(warn=warn)
    try:
        return thunk()
    finally:
        sys.modules["warnings"] = w
        for k, v in old.items():
            if v is missing:
                delattr(M, k)
            else:
                setattr(M, k, v)


def gv(rng):
    r = rng.random()
    if r < .6:
        return {"e": rng.randint(1, 7)}
    return rng.choice([None, True, False, I(rng.randint(-3, 9)), I(rng.choice(X.HUGE)), T(rng.choice(["", "a", "xyz"])), {"b": [97]}])


def gact(rng, p):
    return {"ret": gv(rng)} if rng.random() < p else X.g_raise(rng)


def gen_case(rng):
    fn = rng.choice(ONE + TWO + ["commonprefix", "_commonprefix", "_splitext", "_check_arg_types", "__reduce__"] * 3 + ["real_cp", "real_se"] * 4)
    real = fn.startswith("real")
    p = rng.choice([1, .9, .6])
    tape = [gact(rng, p) for _ in range(rng.randint(0, 20))]
    if fn in ONE or fn == "__reduce__":
        args = [gv(rng) if fn != "__reduce__" else {"e": 1}]
        if fn == "__reduce__" and tape:   # the class is an object of the script
            tape[0] = {"ret": {"e": 2}} if "ret" in tape[0] else tape[0]
    elif fn in TWO:
        args = [{"e": 1}, {"e": 2}]
        if fn != "samestat":
            args = [gv(rng), gv(rng)]
            for i in range(min(2, len(tape))):
                if "ret" in tape[i]:
                    tape[i] = {"ret": {"e": 3 + i}}
    elif fn in ("commonprefix", "_commonprefix"):
        item = lambda: rng.choice([{rng.choice("tl"): [gv(rng) for _ in range(rng.randrange(3))]}, T("ab"), {"e": 5}])
        args = [rng.choice([{rng.choice("tl"): [item() for _ in range(rng.randint(0, 3))]}, {"e": 1}, gv(rng)])]
        if rng.random() < .6:   # min and max give real sequences
            a = [gv(rng) for _ in range(rng.randrange(5))]
            b = [x if rng.random() < .9 else gv(rng) for x in a + [gv(rng)]][:rng.randint(0, 5)]
            s = rng.choice([[{"l": a}, {"l": b}], [T("abcd"[:rng.randrange(5)]), T(rng.choice(["abcd", "abd", "b"]))]])
            args = [{"l": [{"l": []}]}]
            tape = [{"ret": x} for x in s] + tape
            if fn == "commonprefix":
                tape = [gact(rng, p)] + tape
    elif fn == "_splitext":
        t = "".join(rng.choice("..ab/\\") for _ in range(rng.randrange(7)))
        args = [rng.choice([T(t), {"e": 1}, {"e": 1}]), T("/"), rng.choice([None, T("\\"), {"e": 2}]) , T(".")]
        if args[0] == {"e": 1}:   # rfind gives an int, slices give scripted objects or the dot
            num = lambda: {"ret": rng.choice([I(rng.randint(-1, 5)), I(rng.randint(-1, 5)), {"e": 6}])}
            args[2] = rng.choice([None, T("\\")])
            tape = [{"ret": {"e": 3}}, num()] * (1 if args[2] is None else 2) + ([] if args[2] is None else [num()]) + [{"ret": {"e": 3}}, num()] + \
                [{"ret": rng.choice([T("."), {"e": 4}, True, False, I(1)])} for _ in range(rng.randrange(12))] + tape
            if rng.random() < .3:
                tape[rng.randrange(len(tape))] = X.g_raise(rng)
        elif args[2] == {"e": 2}:
            tape = [{"ret": rng.random() < .3}] + tape
    elif fn == "_check_arg_types":
        a = lambda: rng.choice([T("a"), T(""), {"b": [97]}, None, I(3), {"e": 1}, {"l": []}, True])
        good = lambda: rng.choice([T("a"), {"b": []}])
        args = [rng.choice([T("join"), T("join"), {"e": 7}])] + [good() if rng.random() < .8 else a() for _ in range(rng.randrange(5))]
        tape = [rng.choice([{"ret": rng.choice([{"g": "str"}, {"g": "bytes"}, {"g": "int"}, {"e": 2}, T("n")])}, a]) for a in tape]
    if real:
        tape = []
        if fn == "real_cp":
            al = rng.choice(["ab", "abc/"])
            word = lambda n=5: "".join(rng.choice(al) for _ in range(rng.randrange(n)))
            pre = word()
            kind = rng.choice("sssbbl")
            one = lambda: T(pre + word()) if kind == "s" else {"b": X.cps(pre + word())} if kind == "b" else \
                {"tl"[rng.random() < .97]: [T(c) for c in pre] + [T(word(3)) for _ in range(rng.randrange(3))]}
            items = [one() for _ in range(rng.randrange(6))]
            if rng.random() < .1 and items:
                items[rng.randrange(len(items))] = rng.choice([I(3), None, {"b": [97]}, T("a")])
            args = [T(word())] if rng.random() < .1 else [{rng.choice("tl"): items}]
        else:
            t = "".join(rng.choice("..ab/\\") for _ in range(rng.randrange(9)))
            mk = T if rng.random() < .6 else lambda s: {"b": X.cps(s)}
            args = [mk(t), *(mk(c) for c in rng.choice(["/\\", "\\/"])), mk(".")]
            if rng.random() < .5:
                args[2] = None
        fn = {"real_cp": "_commonprefix", "real_se": "_splitext"}[fn]
    c = {"mod": "textlibs", "fn": "genericpath." + fn, "real": real, "args": args, "tape": tape, "lim": 4300}
    return c if in_model(c) else None


def in_model(c):
    """No operation that the scripted world leaves out (an attribute of a class or a built-in value, a class as
    a text, a comparison of tuples), or for which it has another message (an index past the end of bytes, the repr of bytes)."""
    try:
        r = run_python(c)["ok"][0]
    except Endless:
        return False
    return not ("msg" in r and ("has no attribute" in r["msg"] or r["msg"].endswith("not type") or "<class" in r["msg"] or "not b'" in r["msg"] or r["msg"] == "index out of range" or
                              "'tuple' and 'tuple'" in r["msg"]))


def run_python(c):
    fn = c["fn"][12:]
    args = [dec(a) for a in c["args"]]
    f = M._commonprefix if fn == "_commonprefix" else type(M.ALL_BUT_LAST).__reduce__ if fn == "__reduce__" else getattr(M, fn)
    if fn == "__reduce__" and len(c["tape"]) % 2:
        f = type(M.ALLOW_MISSING).__reduce__
    return X.run(c, (lambda: f(*args)) if c["real"] else lambda: patched(lambda: f(*args)))


if __name__ == "__main__":
    common.main(gen_case, run_python)
