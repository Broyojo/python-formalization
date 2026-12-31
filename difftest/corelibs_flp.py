"""The proxy of frame.f_locals, Objects/frameobject.c: lean/PyLean/CoreLibs/Flp against the methods and slots of FrameLocalsProxy.

A frame is made by PyFrame_New() for a code object whose variables have the names and kinds of the case, and the shim corelibs_flp_shim.c puts values and cells into its fast locals. All calls of a case work on the
same two frames, through three proxies or more, two of them of the same frame; after each call the test reads the fast locals, the cells, f_extra_locals and f_overwritten_fast_locals. An object is told by its place
in the table of the case."""

import importlib.util
import operator
import re
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_flp_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_flp_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_flp_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
NULL = shim.NULL
COUNT = {}
log = []


class SubKeyError(KeyError):
    pass


XS = [ValueError("a"), KeyError("b"), SubKeyError("c"), TypeError("d")]
FL = type((lambda: sys._getframe().f_locals)())
now = {}


def place(o):
    for i, v in enumerate(now["vals"]):
        if v is o:
            return i
    return -1


def shown(o):
    if o is NULL:
        return "NULL"
    i = place(o)
    return "v%d" % i if i >= 0 else "? %r" % (o,)


class Stand:
    def __hash__(self):
        log.append("hash %d" % place(self))
        if isinstance(self.h, int):
            raise XS[self.h]
        return hash(self.h)

    def __eq__(self, other):
        log.append("eq %d %d" % (place(self), place(other)))
        w = self.how
        if w[0] == "raise":
            raise XS[w[1]]
        if w[0] == "poke":
            shim.poke(now["vals"][w[1]], w[2], NULL if w[3] is None else now["vals"][w[3]])
        return w[0] == "yes"


class SSub(Stand, str):
    def __repr__(self):
        return str.__repr__(self)


class Obj(Stand):
    def __repr__(self):
        log.append("repr %d" % place(self))
        if self.r is not None:
            raise XS[self.r]
        return "<o%d>" % place(self)


class DSub(dict):
    kind = 1

    def keys(self):
        if self.kind in (2, 3):
            log.append("keys %d" % place(self))
            if self.kind == 2:
                raise XS[self.arg]
            return [now["vals"][i] for i in self.ks]
        return dict.keys(self)

    def __getitem__(self, key):
        if self.kind == 4:
            log.append("item %d %d" % (place(self), place(key)))
            raise XS[self.arg]
        return dict.__getitem__(self, key)


# %T puts the module before the name, unless it is builtins or __main__.
SSub.__module__ = Obj.__module__ = DSub.__module__ = "odd"


def template():
    pass


def frame(names, kinds):
    co = template.__code__.replace(co_varnames=tuple(names), co_nlocals=len(names))
    # read before the kinds change, which co_varnames depends on
    names = co.co_varnames
    return shim.make(co, bytes(kinds), {"__builtins__": __builtins__}), names


def make(case):
    vals = [None] * len(case["vals"])
    now["vals"] = vals
    for f in case["frames"]:
        fr, names = frame([case["vals"][n][1] for n in f["names"]], f["kinds"])
        vals[f["at"]] = fr
        for n, s in zip(f["names"], names):
            vals[n] = s
    for i, v in enumerate(case["vals"]):
        k = v[0]
        if k == "bool":
            vals[i] = v[1]
        elif k == "ni":
            vals[i] = NotImplemented
        elif k == "int":
            vals[i] = int(v[1])
        elif k == "name" and vals[i] is None:
            vals[i] = sys.intern(v[1])
        elif k == "str":
            vals[i] = "".join(list(v[1]))
        elif k == "ssub":
            vals[i] = SSub(v[1])
            vals[i].h, vals[i].how = v[1], v[2]
        elif k == "obj":
            vals[i] = Obj()
            vals[i].h, vals[i].how, vals[i].r = v[1:]
        elif k == "list":
            vals[i] = []
        elif k == "cell":
            vals[i] = types.CellType()
        elif k == "proxy":
            vals[i] = FL(vals[v[1]])
    for i, v in enumerate(case["vals"]):
        if v[0] == "dict":
            # The items are put in without a comparison: no two keys of a case have the same hash.
            vals[i] = {} if v[2] == 0 else DSub()
            for a, b in v[1]:
                dict.__setitem__(vals[i], vals[a], vals[b])
            if v[2]:
                vals[i].kind, vals[i].arg, vals[i].ks = v[2:]
    for c, o in case["cells"]:
        if o is not None:
            vals[c].cell_contents = vals[o]
    for f in case["frames"]:
        for i, o in enumerate(f["fast"]):
            if o is not None:
                shim.poke(vals[f["at"]], i, vals[o])
    for i, v in enumerate(case["vals"]):
        small = v[0] in ("none", "bool", "ni") or v[0] == "int" and 0 <= int(v[1]) <= 100
        assert v[0] == "name" or shim.immortal(vals[i]) == small, v
    return vals


def exc(e):
    for i, x in enumerate(XS):
        if x is e:
            return "E%d" % i
    if type(e) is KeyError and len(e.args) == 1 and place(e.args[0]) >= 0:
        return "key v%d" % place(e.args[0])
    return "%s: %s" % (type(e).__name__, e.args[0] if len(e.args) == 1 else e.args)


def lst(l):
    return "[" + ", ".join(map(shown, l)) + "]"


def prs(l):
    return "[" + ", ".join("%s: %s" % (shown(a), shown(b)) for a, b in l) + "]"


def ans(r):
    if place(r) >= 0:
        return shown(r)
    if type(r) is list:
        return "pairs " + prs(r) if r and type(r[0]) is tuple else "list " + lst(r)
    if type(r) is type(iter([])):
        return "iter " + lst(list(r))
    if type(r) is dict:
        return "dict " + prs(r.items())
    if type(r) is FL:
        for f in now["frames"]:
            if (r == FL(f)) is True:
                return "proxy of " + shown(f)
    if type(r) is str:
        return "str " + re.sub("<cell at 0x[0-9a-f]+: [^>]*>", "cell", r)
    if type(r) is int:
        return str(r)
    return "? %r" % (r,)


def slot(op, a, b, n=0):
    r, e = shim.slot(op, a, b, n)
    if r is NULL:
        raise e
    return (str(r) if op == "in" else ans(r)) + ("" if e is NULL else " with " + exc(e))


def call(o, a):
    op, p = o["op"], a[0] if a else None
    if op == "getitem":
        return shown(p[a[1]])
    if op == "setitem":
        operator.setitem(p, a[1], a[2])
        return "0"
    if op == "delitem":
        operator.delitem(p, a[1])
        return "0"
    if op in ("in", "or", "ior", "cmp"):
        return slot(op, a[0], a[1], o["n"])
    if op == "contains":
        return ans(p.__contains__(a[1]))
    if op == "len":
        return str(len(p))
    if op == "iter":
        return ans(iter(p))
    if op == "reversed":
        return ans(p.__reversed__())
    if op == "repr":
        return ans(repr(p))
    if op == "new":
        return ans(FL(*a, **{"k%d" % i: 1 for i in range(o["n"])}))
    if op == "f_locals":
        return ans(p.f_locals)
    r = getattr(p, op)(*a[1:])
    # The empty list of items() is told as that of pairs.
    return "pairs []" if op == "items" and r == [] else ans(r)


def improper(case, vals):
    return any(k == 128 and o is not NULL and type(o) is not types.CellType for f in case["frames"] for k, o in zip(f["kinds"], shim.dump(vals[f["at"]])[0]))


def run_python(case):
    vals = make(case)
    now["frames"] = [vals[f["at"]] for f in case["frames"]]
    res = []
    for o in case["ops"]:
        if improper(case, vals):
            res.append("skip")
            continue
        c = COUNT.setdefault(o["op"], [0, 0])
        c[0] += 1
        log.clear()
        try:
            r = call(o, [vals[i] for i in o["a"]])
            c[1] += " with " not in r
        except Exception as e:
            r = "raise " + exc(e)
        # The probes of a small dict can come to an entry again, by the random hashes of str; so a comparison counts once in a row of comparisons, here and in Lean.
        called, row = [], set()
        for c in log:
            if c[:2] != "eq":
                row.clear()
            elif c in row:
                continue
            else:
                row.add(c)
            called.append(c)
        called = "[" + ", ".join(called) + "]"
        fs = []
        for f in now["frames"]:
            fast, extra, saved = shim.dump(f)
            fs.append("%s %s %s" % (lst(fast), "NULL" if extra is NULL else prs(extra.items()), "NULL" if saved is NULL else lst(saved)))
        cs = []
        for c, _ in case["cells"]:
            try:
                cs.append(shown(vals[c].cell_contents))
            except ValueError:
                cs.append("NULL")
        res.append("%s | %s | [%s] | [%s]" % (r, called, ", ".join(fs), ", ".join(cs)))
    return {"ok": res}


NAMES = ["aa", "bb", "cc", "dd", "it's"]
MORE = ["new", "zz", "q\u00e9"]


def gen_case(rng):
    vals, small = [["none"], ["bool", True], ["bool", False], ["ni"]], {}

    def add(v):
        key = repr(v)
        if v[0] in ("name",) or v[0] == "int" and 0 <= int(v[1]) <= 100:
            if key not in small:
                small[key] = len(vals)
                vals.append(v)
            return small[key]
        vals.append(v)
        return len(vals) - 1

    odd = rng.random() < 0.35
    names = [add(["name", n]) for n in NAMES + MORE]
    at = [add(["frame"]), add(["frame"])]
    proxies = [add(["proxy", at[0]]), add(["proxy", at[0]]), add(["proxy", at[1]])]
    plain = [add(["int", str(rng.choice([0, 1, 5, 7, 100000, 10**20, -300]))]) for _ in range(4)] + [add(["str", rng.choice(["text", "", "aa", "it's"][:1] + ["aa", "it's"])]), add(["obj", "val", ["no"], None]), 0, 1] + [proxies[0], proxies[2]]
    cells = [[add(["cell"]), rng.choice([None] + plain)] for _ in range(3)]
    frames = []
    for f in range(2):
        n = rng.choice([0, 1, 2, 3, 4, 5])
        ns = rng.sample(names[:5], n)
        if n > 1 and rng.random() < 0.04:
            ns[-1] = ns[0]
        kinds, fast = [], []
        for _ in range(n):
            k = rng.choice([0x20, 0x20, 0x26, 0x20, 0x40, 0x60, 0x66, 0x80, 0x30, 0x50])
            w = rng.random()
            kinds.append(k)
            if k == 0x80:
                fast.append(rng.choice(cells)[0] if w < 0.95 else None)
            elif k & 0x40:
                fast.append(rng.choice(cells)[0] if w < 0.7 else rng.choice(plain) if w < 0.85 else None)
            else:
                fast.append(None if w < 0.3 else rng.choice(plain) if w < 0.98 else rng.choice(cells)[0])
        frames.append({"at": at[f], "names": ns, "kinds": kinds, "fast": fast})

    def how(self_ok=True):
        w = rng.random()
        if w < 0.35:
            return ["yes"]
        if w < 0.6:
            return ["no"]
        if w < 0.75:
            return ["raise", rng.randrange(4)]
        f = rng.choice(frames)
        ks = [i for i, k in enumerate(f["kinds"]) if k != 0x80]
        return ["poke", f["at"], rng.choice(ks), rng.choice([None] + plain)] if ks else ["no"]

    def key():
        w = rng.random()
        if w < 0.45:
            f = rng.choice(frames)
            return rng.choice(f["names"] or names)
        if w < 0.6:
            return rng.choice(names)
        if w < 0.75:
            return add(["str", rng.choice(NAMES + MORE)])
        if not odd:
            return rng.choice([add(["int", str(rng.choice([1, 5, 100000]))]), 0, rng.choice(names)])
        w = rng.random()
        if w < 0.4:
            return add(["ssub", rng.choice(NAMES + MORE), how()])
        if w < 0.85:
            return add(["obj", rng.choice(NAMES + MORE) if rng.random() < 0.9 else rng.randrange(4), how(), None if rng.random() < 0.7 else rng.randrange(4)])
        return rng.choice([add(["list"]), proxies[0]])

    def mapping():
        w = rng.random()
        if w < 0.35:
            return rng.choice(proxies)
        if w < 0.45:
            return rng.choice(plain[:8])
        items, texts = [], set()
        for _ in range(rng.choice([0, 1, 1, 2, 3])):
            k = key()
            v = vals[k]
            t = v[1] if v[0] in ("name", "str", "ssub", "obj") else repr(v)
            if t in texts or isinstance(t, int) or v[0] in ("list", "proxy"):
                continue
            texts.add(t)
            items.append([k, rng.choice(plain)])
        kind = rng.choice([0, 0, 0, 0, 1, 1, 2, 3, 4])
        return add(["dict", items, kind, rng.randrange(4), [i[0] for i in items] + [key() for _ in range(rng.choice([0, 0, 1]))] if kind == 3 else []])

    ops = []
    for _ in range(rng.choice([1, 2, 3, 4, 6])):
        op = rng.choice(["getitem", "getitem", "setitem", "setitem", "setitem", "delitem", "in", "contains", "keys", "values", "items", "len", "iter", "reversed", "copy", "repr", "get", "get", "setdefault", "setdefault", "pop", "pop", "update", "update", "or", "ior", "cmp", "cmp", "new", "f_locals"])
        # The limit of the entries: after the first assignment to a free variable whose place is empty, as frame.clear() leaves it, a second one is outside, and a merge can hold two.
        if op in ("update", "ior") and any(k == 0x80 and o is None for f in frames for k, o in zip(f["kinds"], f["fast"])):
            op = "setitem"
        p, n = rng.choice(proxies), 0
        fr = frames[vals[p][1] == at[1]]
        if op in ("delitem", "pop") and rng.random() < 0.5:
            # An extra name that is there: it is assigned first.
            t = rng.choice(MORE + NAMES)
            k = add(["name", t])
            ops.append({"op": "setitem", "a": [p, k, rng.choice(plain)], "n": 0})
            a = [p, rng.choice([k, add(["str", t])])] + ([rng.choice(plain)] if op == "pop" and rng.random() < 0.4 else [])
        elif op == "getitem" and fr["names"] and rng.random() < 0.5:
            full = [n for n, o in zip(fr["names"], fr["fast"]) if o is not None]
            a = [p, rng.choice(full or fr["names"])]
        elif op in ("getitem", "delitem", "in", "contains"):
            a = [p, key()]
        elif op == "setitem":
            a = [p, key(), rng.choice(plain)]
        elif op in ("get", "setdefault", "pop"):
            a = [p] + [key(), rng.choice(plain), rng.choice(plain)][: rng.choice([1, 1, 1, 2, 2, 2, 0, 3])]
        elif op in ("update", "ior", "cmp"):
            a, n = [p, mapping()], rng.choice([2, 2, 2, 3, 3, 0, 1, 4, 5])
        elif op == "or":
            m = mapping()
            a = [p, m] if rng.random() < 0.7 else [m, p]
        elif op == "new":
            a = [rng.choice([at[0], at[1], at[0], at[1], rng.choice(plain)]) for _ in range(rng.choice([1, 1, 1, 1, 1, 1, 0, 2]))]
            n = rng.choice([0, 0, 0, 0, 0, 1, 2])
        elif op == "f_locals":
            a = [rng.choice(at)]
        else:
            a = [p]
        ops.append({"op": op, "a": a, "n": n})
    return {"mod": "corelibs", "fn": "flp.run", "vals": vals, "frames": frames, "cells": cells, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
