"""Difftest of a part of Lib/trace.py against lean/PyLean/CoreLibs/TraceMod/: _Ignore.names, CoverageResults.update and is_ignored_filename,
_find_lines_from_code, _find_lines (on code compiled from generated programs and on code objects made up here), Trace.run, runctx, runfunc
(with scripted settrace, exec and function, each of which may raise) and localtrace_count.

Run: python3 difftest/corelibs_trace.py --cases 20000 --seed 1
"""

import dis
import inspect
import json
import random
import sys
import trace
from types import SimpleNamespace as NS

import common
from corelibs_profile import Ext, answer, call_args, ext, first, given, program, res
from corelibs_pstats import T, fix


def names_case(rng):
    words = ["cmp", "cmpcache", "cmp.a", "Spam", "Spam.Eggs", "a", "", ".", "<string>", "a.b.c", "é"]
    dirs = ["/usr/local", "/usr", "/", "a//b/", ".", "", "/usr/local.py", "//x"]
    files = [None, "/usr/local/x.py", "/usr/local.py", "/usr/locale/x", "/a.py", "//x/y", "a/b/c.py", "./x", "/", "", "/usr/local.py/z"]
    mods, ds = [rng.choice(words) for _ in range(rng.choice([0, 1, 2, 3]))], [rng.choice(dirs) for _ in range(rng.choice([0, 1, 2]))]
    s = trace._Ignore(rng.choice([mods, tuple(mods)]) if mods or rng.random() < 0.5 else None, ds or rng.choice([None, []]))
    asks = [(rng.choice(files), rng.choice(words)) for _ in range(rng.choice([1, 2, 5]))]
    c = {"mod": "corelibs", "fn": "trace.names", "mods": [T(m) for m in s._mods], "dirs": [T(d) for d in s._dirs], "asks": [[None if a is None else T(a), T(b)] for a, b in asks]}
    return c, lambda: [[[s.names(a, b), [[T(k), v] for k, v in s._ignore.items()]] for a, b in asks]]


def ignored_case(rng):
    n = "".join(rng.choice("<>a") for _ in range(rng.randint(0, 4)))
    return {"mod": "corelibs", "fn": "trace.ignored", "name": T(n)}, lambda: [trace.CoverageResults().is_ignored_filename(n)]


def update_case(rng):
    def d(one):
        return {rng.choice("abcdef"): 1 if one and rng.random() < 0.8 else rng.choice([0, 1, 2, -3, 10 ** 20]) for _ in range(rng.choice([0, 1, 2, 4]))}
    a, b = [(d(0), d(1), d(1)) for _ in range(2)]
    j = lambda r: [[[T(k), v] for k, v in x.items()] for x in r]
    itself = rng.random() < 0.1
    c = {"mod": "corelibs", "fn": "trace.update", "a": j(a), "b": None if itself else j(b)}

    def go():
        x, y = (trace.CoverageResults(q, r, callers=s) for q, r, s in (a, b))
        assert x.update(x if itself else y) is None
        assert itself or (y.counts, y.calledfuncs, y.callers) == b
        return j((x.counts, x.calledfuncs, x.callers))
    return c, go


def lines_case(rng):
    if rng.random() < 0.5:
        code = compile(program(rng), "p.py", "exec")
    else:
        def make(d):
            table = b"".join(bytes([0x80 | rng.choice([13, 13, 15]) << 3 | rng.randint(0, 7)]) for _ in range(rng.choice([1, 2, 4])))
            # entries of kind 13 (a line, no columns) have the change of the line as a signed varint; kind 15 has no line
            table = b"".join(bytes([x]) + (bytes([rng.choice([0, 2, 3, 4, 8])]) if (x >> 3) & 15 == 13 else b"") for x in table)
            f = (lambda: 0).__code__
            return f.replace(co_linetable=table, co_code=f.co_code[:2] * 40, co_firstlineno=rng.randint(1, 6),
                             co_consts=tuple(make(d - 1) if d and rng.random() < 0.5 else rng.choice([None, 1, "x"]) for _ in range(rng.choice([0, 1, 3]))))
        code = make(3)
    lines = lambda c: [n for _, n in dis.findlinestarts(c)]
    tree = lambda c: [lines(c), [tree(k) if inspect.iscode(k) else None for k in c.co_consts]]
    strs = {rng.randint(1, 12): 1 for _ in range(rng.choice([0, 1, 4]))}
    c = {"mod": "corelibs", "fn": "trace.lines", "code": tree(code), "strs": list(strs)}
    return c, lambda: [[[k, v] for k, v in f(code, strs).items()] for f in (trace._find_lines_from_code, trace._find_lines)]


def count_case(rng):
    key = lambda: (rng.choice(["a.py", "b.py", ""]), rng.choice([1, 2]))
    d = {key(): rng.choice([1, 5, 0]) for _ in range(rng.randint(0, 3))}
    why, (f, n) = rng.choice(["line", "line", "return", "exception", "opcode", ""]), key()
    j = lambda x: [[[T(a), b], v] for (a, b), v in x.items()]
    c = {"mod": "corelibs", "fn": "trace.count", "counts": j(d), "why": T(why), "file": T(f), "line": n}

    def go():
        t = trace.Trace(count=1, trace=0)
        t.counts = d
        r = t.localtrace(NS(f_code=NS(co_filename=f), f_lineno=n), why, None)
        assert r == t.localtrace == t.localtrace_count and t.counts is d
        return [0, j(d)]
    return c, go


def run_case(rng):
    c = {"mod": "corelibs", "fn": "trace.run", "which": rng.choice(["run", "runctx", "runctx", "runfunc"]), "cmd": T("x = 1"),
         "g": rng.choice([None, 5]), "l": rng.choice([None, 5, 6])}
    opts = {k: rng.random() < 0.4 for k in ("count", "trace", "countfuncs", "countcallers")}
    c["hook"] = "globaltrace_trackcallers" if opts["countcallers"] else "globaltrace_countfuncs" if opts["countfuncs"] else "globaltrace_lt" if opts["count"] or opts["trace"] else None
    c["args"], c["kw"] = call_args(rng)
    for k, p in {"t1": 0.1, "t0": 0.1, "s1": 0.1, "s0": 0.1, "x": 0.4}.items():
        c[k] = rng.choice([5, 6, 7]) if rng.random() < p else None

    def go():
        log = []

        def say(x, *a):
            log.append([*a])
            if c[x] is not None:
                raise ext(c[x])
        t = trace.Trace(**opts)
        dicts = {5: {"id": 5}, 6: {"id": 6}}

        def settrace(k):
            def f(h):
                assert h is None or h.__self__ is t and h.__func__ is vars(trace.Trace)[h.__name__]
                say(k[0] + "01"[h is not None], k, h and h.__name__)
            return f

        def execute(cmd, g, l):
            import __main__
            def which(d, new):
                if d is __main__.__dict__:
                    return 0
                return d["id"] if d else new
            assert g is not l or c["which"] == "run" or c["g"] == c["l"] == 5
            say("x", "exec", T(cmd), which(g, "g"), which(l, "l"))

        def func(*a, **k):
            ref = lambda x: "self" if x is t else x
            say("x", "call", 3, [ref(x) for x in a], [[T(n), ref(x)] for n, x in k.items()])
            return 103
        m = trace.__dict__
        saved = m["sys"], m["threading"]
        m.update(sys=NS(settrace=settrace("sys")), threading=NS(settrace=settrace("thread")), exec=execute)
        try:
            if c["which"] == "runfunc":
                a, k = given(c, t)
                r = res(lambda: answer(t.runfunc(func, *a, **k), t))
            elif c["which"] == "run":
                r = res(lambda: answer(t.run("x = 1"), t))
            else:
                r = res(lambda: answer(t.runctx("x = 1", *([] if c["g"] is c["l"] is None else [dicts.get(c["g"]), dicts.get(c["l"])])), t))
        finally:
            m["sys"], m["threading"] = saved
            del m["exec"]
        return [r, log]
    return c, go


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    kinds = [rng.choice([names_case, ignored_case, update_case, lines_case, count_case, run_case, run_case]) for _ in range(a.cases)]
    cases = [k(rng) for k in kinds]
    bad, by = 0, {}
    for k, (c, go), lo in zip(kinds, cases, common.run_lean([c for c, _ in cases])):
        py = fix(go())
        le = lo.get("ok", lo)
        t = by.setdefault(k.__name__, [0, 0])
        t[0] += 1
        t[1] += py == le
        if py != le:
            bad += 1
            if bad <= 4:
                print("MISMATCH", json.dumps(c)[:3000], "\n ", first(py, le), file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]}" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {a.cases - bad}/{a.cases} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
