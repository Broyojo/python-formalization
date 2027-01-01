"""The options -W and -X in sys for C code, Python/sysmodule.c: lean/PyLean/CoreLibs/Syo against the C functions.

Each case has a dict of its own in the place of the dict of sys, with a list, a dict, another object or nothing under the name. Without a thread state, as before the start of the interpreter, the texts go to lists in C, which are read too."""

import sys

import common
from corelibs_cln import build

shim = build("corelibs_sya_shim")
NULL = shim.NULL
FNS = ["getWarn", "reset", "addWarnErr", "addWarnUnicode", "addWarn", "hasWarn", "getX", "addXErr", "addX", "getXPublic"]
COUNT = {}
RESULT = {}


class LSub(list):
    pass


class DSub(dict):
    pass


class Bad:
    """A key that is found under a word and raises when it is compared"""
    def __init__(self, word, e):
        self.word, self.e = word, e

    def __hash__(self):
        return hash(self.word)

    def __eq__(self, o):
        raise self.e


def tell(e):
    return [type(e).__name__, str(e)]


def error(rng):
    return rng.choice([ValueError("v"), KeyError("k"), TypeError("t"), KeyboardInterrupt(), RuntimeError("")])


def label(v):
    return "s:" + v if isinstance(v, str) else repr(v)


WORDS = ["a", "dev", "utf8", "importtime", "", "é", "日本", "ignore::X", "error", "x\U0001f40d"]


def text(rng):
    r = rng.random()
    w = rng.choice(WORDS)
    if r < 0.35:
        return w
    if r < 0.8:
        return w + "=" + rng.choice(["", "1", "True", "b=c", "=", "é", "a b"])
    if r < 0.9:
        return w + rng.choice(["\x01", "\x01=b", "=\x01"])
    return rng.choice(["=", "==", "=a", "a==b", "a=b=c=d"])


def gen_case(rng):
    i = rng.randrange(10)
    fn = FNS[i]
    x = i > 5
    key = "_xoptions" if x else "warnoptions"
    kind = rng.choice(["right"] * 8 + ["sub", "sub", "empty", "missing", "missing", "other", "other", "raises", "nodict"])
    c = {"mod": "corelibs", "fn": "syo." + fn, "nodict": kind == "nodict", "missing": kind == "missing", "bad": None, "baditem": None, "badname": ""}
    c["thread"] = i not in (1, 4, 8) or rng.random() < 0.75
    t = text(rng)
    option = rng.choice([text(rng), text(rng), 5, None, b"w"])
    words = [rng.choice(WORDS) for _ in range(rng.randrange(1, 4))]
    if kind == "other":
        o = rng.choice([("a",), None, 5, "text", [] if x else {}, ["w"] if x else {"w": 1}])
    elif x:
        o = {} if kind == "empty" else {w: rng.choice([True, "v"]) for w in words}
        if rng.random() < 0.1:
            e = error(rng)
            w = t.split("=")[0]
            if w not in o:
                c["baditem"], c["badname"] = tell(e), w
                o[Bad(w, e)] = 0
        if kind == "sub":
            o = DSub(o)
    else:
        o = [] if kind == "empty" else words
        if kind == "sub":
            o = LSub(o)
    c["list"], c["isdict"] = isinstance(o, list), isinstance(o, dict)
    c["text"] = [0x110000 if ch == "\x01" else ord(ch) for ch in t]
    c["option"] = label(option)

    def inside(v):
        if isinstance(v, dict):
            return [[label(k), label(y)] for k, y in v.items() if type(k) is not Bad]
        return [[label(y), ""] for y in v] if isinstance(v, list) else []

    c["old"] = inside(o)
    pre = [rng.choice(["a", "b=c", "é", ""]) for _ in range(rng.choice([0, 1, 2]))]
    c["pre"] = [list(map(ord, p)) for p in pre]
    d = {"another": 1}
    if kind == "raises":
        e = error(rng)
        d[Bad(key, e)] = o
        c["bad"] = tell(e)
    elif kind != "missing":
        d[key] = o
    r, v, e, warn, xs = shim.options(i, NULL if kind == "nodict" else d, c["thread"], pre, t, option)
    now = None if kind in ("raises", "nodict") else d.get(key, NULL)
    new = now if now is not None and now is not o and now is not NULL else None
    cur = "none" if kind == "nodict" or now is NULL else "old" if kind == "raises" or now is o else "new"
    if new is None and v is not NULL and v is not o:
        new = v
    if new is not None and type(new) is not (dict if x else list):
        cur = "wrong type"
    res = [("NULL" if v is NULL else "old" if v is o else "new" if v is new else "?") if i in (0, 6, 9) else str(r) if r != -9 else "-"]

    def pairs(l):
        return "[" + ", ".join("(%s, %s)" % tuple(p) for p in l) + "]"

    res += ["-" if e is None else "%s: %s" % tuple(tell(e)), cur, pairs(inside(o)), pairs(inside(new)), str(warn), str(xs)]
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += e is None and r != -1 and v is not None and kind not in ("raises", "nodict")
    RESULT[id(c)] = {"ok": res}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
