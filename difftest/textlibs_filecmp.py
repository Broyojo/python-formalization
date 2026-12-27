"""Differential test: Lib/filecmp.py against lean/PyLean/TextLibs/Fc.

A body runs in a copy of the module whose globals are fakes, as in textlibs_traceback.py: each step is written to a log and takes what it does from a
tape. The model runs over the same tape and must give the same outcome and the same log. `phase1` runs on lists of names, with str.lower as normcase.

Usage: python3 difftest/textlibs_filecmp.py --cases 20000 --seed 1
"""

import builtins
import filecmp as REAL
import importlib.util
import stat
import sys
from types import SimpleNamespace

import common
import textlibs_traceback as B
from textlibs_traceback import Names, T, dec, enc, fn, op, res, seq

_spec = importlib.util.spec_from_file_location("filecmp_under_test", REAL.__file__)
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)
D, F = M.dircmp, {n: getattr(M, n) for n in ["clear_cache", "cmp", "_sig", "_do_cmp", "cmpfiles", "_cmp", "_filter", "demo"]}
METHODS = {"read", "sort", "append", "values", "phase4", "phase4_closure", "report", "report_full_closure"}


class Fake(B.Fake):
    __slots__ = ()

    def __getattr__(self, name):
        if name in METHODS:
            return fn("_." + name, self)
        if name == "methodmap":
            return {k: fn(f"dircmp.{v.__name__}") for k, v in D.methodmap.items()}
        return res(op("." + name, self), "o")

    @property
    def __class__(self):
        return fn("_.__class__", self)

    def __enter__(self):
        return res(op("_.__enter__()", self))

    def __exit__(self, t, v, tb):
        return res(op("_.__exit__()" if t is None else "_.__exit__(error)", self))

    def __eq__(self, o):
        return op("_ == _", self, o)["b"]

    def __setitem__(self, k, v):
        op("_[_] = _", self, k, v)
    __hash__ = object.__hash__


def obj(n):
    if n not in B.OBJ:
        B.OBJ[n] = type.__call__(B.Meta, "Fake", (Fake,), {"__slots__": ()})(n)
    return B.OBJ[n]


B.obj = obj


class Cache:
    def clear(self):
        op("_cache.clear()")

    def get(self, k):
        return res(op("_cache.get(_)", k))

    def __len__(self):
        return 1 / 0

    def __setitem__(self, k, v):
        op("_cache[_] = _", k, v)


CACHE = Cache()


def length(x):
    return op("len(_cache)").get("i", 0) if x is CACHE else op("len(_)", x).get("i", 0)


BASE = {
    "_cache": CACHE, "len": length, "clear_cache": fn("clear_cache", void=True), "_sig": fn("_sig"), "_do_cmp": fn("_do_cmp"), "open": fn("open"), "_filter": fn("_filter"), "cmpfiles": fn("cmpfiles"),
    "_cmp": lambda *a: op("_cmp(_, _, _)", *a).get("i", 0), "print": fn("print", void=True), "dircmp": fn("dircmp"),
    "os": Names("os", ["stat", "listdir"], curdir=M.os.curdir, pardir=M.os.pardir, path=Names("os.path", ["join"])),
    "stat": Names("stat", ["S_IFMT"], S_IFREG=stat.S_IFREG, S_ISDIR=fn("stat.S_ISDIR", field="b"), S_ISREG=fn("stat.S_ISREG", field="b"))}
IMPORT = builtins.__import__


class Argv:
    def __getitem__(self, i):
        assert i == slice(1, None)
        return res(op("sys.argv[1:]"))


def importer(name, g=None, *a):
    if g is not M.__dict__:
        return IMPORT(name, g, *a)
    return {"sys": SimpleNamespace(argv=Argv()), "getopt": SimpleNamespace(getopt=fn("getopt.getopt"), GetoptError=IMPORT("getopt").GetoptError)}[name]


def opts(names, a):
    return {n: v for n, v in zip(names, a) if v is not common}


FNS = {
    "clear": F["clear_cache"], "cmp": lambda a, b, *r: F["cmp"](a, b, **opts(["shallow"], r)), "sig": F["_sig"], "doCmp": F["_do_cmp"], "init": lambda s, a, b, *r: D.__init__(s, a, b, **opts(["ignore", "hide", "shallow"], r)),
    "phase0": D.phase0, "phase2": D.phase2, "phase3": D.phase3, "phase4": D.phase4, "closure": D.phase4_closure, "report": D.report, "partial": D.report_partial_closure, "full": D.report_full_closure,
    "cmpfiles": lambda a, b, c, *r: F["cmpfiles"](a, b, c, **opts(["shallow"], r)), "cmp_": lambda a, b, s: F["_cmp"](a, b, s, abs=fn("abs"), cmp=fn("cmp")), "filter": F["_filter"], "demo": F["demo"]}


def phase1(c):
    x = SimpleNamespace(left_list=["".join(map(chr, t)) for t in c["left"]], right_list=["".join(map(chr, t)) for t in c["right"]])
    old, M.os = M.os, SimpleNamespace(path=SimpleNamespace(normcase=str.lower))
    try:
        D.phase1(x)
    finally:
        M.os = old
    return {"ok": [[T(n) for n in l] for l in (x.common, x.left_only, x.right_only)]}


def run_python(c):
    f = c["fn"][3:]
    if f == "phase1":
        return phase1(c)
    B.LOG.clear(), B.OBJ.clear(), B.GEN.clear()
    B.TAPE[:] = [dict(i) for i in c["tape"]]
    B.FN[0] = "fc"
    old = {n: M.__dict__.get(n, common) for n in BASE}
    M.__dict__.update(BASE)
    if f == "demo":
        builtins.__import__ = importer
    try:
        a = [common if x is None else dec(x) for x in c["args"]]
        r = D.__getattr__(a[0], "".join(map(chr, c["name"]))) if f == "getattr" else FNS[f](*a)
        r = enc(r) if f in ("cmp", "sig", "doCmp", "getattr", "cmpfiles", "cmp_", "filter") else None
    except BaseException as e:
        r = [type(e).__name__, "~unpack" if "unpack" in str(e) else str(e)]
    finally:
        builtins.__import__ = IMPORT
        for n, v in old.items():
            if v is common:
                del M.__dict__[n]
            else:
                M.__dict__[n] = v
    return {"ok": [r, [list(x) for x in B.LOG]]}


def gen_case(rng):
    f = rng.choice([*FNS, "getattr", "phase1", "phase2", "cmp"])
    if f == "phase1":
        names = lambda: [T("".join(rng.choice("aAbB") for _ in range(rng.choice([1, 1, 2])))) for _ in range(rng.randrange(7))]
        return dict(mod="textlibs", fn="fc.phase1", left=names(), right=names())
    ob = lambda: [4, rng.randrange(10)]
    maybe = lambda *v: None if rng.random() < .4 else rng.choice([ob(), *v])
    args = {"clear": lambda: [], "demo": lambda: [], "cmp": lambda: [ob(), ob(), maybe([1, 0], [1, 1])], "doCmp": lambda: [ob(), ob()], "filter": lambda: [ob(), ob()], "init": lambda: [ob(), ob(), ob(), maybe([0]), maybe([0]), maybe([1, 0])],
            "cmpfiles": lambda: [ob(), ob(), ob(), maybe([1, 0])], "cmp_": lambda: [ob(), ob(), ob()]}.get(f, lambda: [ob()])()
    c = dict(mod="textlibs", fn="fc." + f, args=args)
    if f == "getattr":
        c["name"] = T(rng.choice([*D.methodmap, "x", "", "left", "phase0"]))
    raises, often, stop = rng.choice([.01, .1]), rng.choice([.1, .5, .8]), rng.choice([.05, .3])
    tape = []
    for k in range(rng.randrange(60)):
        if rng.random() < raises:
            tape.append({"raise": [rng.choice(["OSError", "OSError", "ValueError", "TypeError", "RuntimeError"]), "m"]})
            continue
        i = {"o": ob(), "b": rng.random() < often, "t": [], "stop": rng.random() < stop, "i": rng.choice([0, 1, 2, 0, 1, 2, 0, 1, 2, -1, -2, -3, -4, 3])}
        if f == "cmp":
            i.update(i=rng.choice([0, 99, 100, 101, 102]))
        if f == "cmp_" and rng.random() < .5:
            i["o"] = rng.choice([[1, 0], [1, 1], [2, 0], [2, -1]])
        if f == "phase3" and k == 4 or f == "demo" and k == 1:
            i["o"] = seq(5, [obj(rng.randrange(9)) for _ in range(rng.choice([2, 3, 3, 3, 4] if f == "phase3" else [2, 2, 2, 2, 3]))])
        if f == "demo":
            i["i"] = rng.choice([2, 2, 2, 1, 0, 3])
        if f in ("getattr",) and rng.random() < .1:
            i["o"] = [6, 0]
        tape.append(i)
    if f == "cmp" and len(tape) > 13:  # what the cache has
        sh = args[2]
        k = 12 if sh in (None, [1, 1]) else 11 if sh == [1, 0] else 13 if tape[8].get("b") else 12
        if "o" in tape[k]:
            tape[k]["o"] = rng.choice([[0], [0], [0], [1, 0], [1, 1]])
    c["tape"] = tape + [{"raise": ["TypeError", "end"]}]
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
