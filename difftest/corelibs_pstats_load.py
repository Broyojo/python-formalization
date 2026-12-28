"""Difftest of the loading half of Lib/pstats.py, and of its ProfileBrowser, against lean/PyLean/CoreLibs/PstatsMod/Load.lean.

The source of the module runs as `__main__` (the browser exists only there). The real constructors, methods and commands run; `open`,
`marshal`, `os.stat`, `time.ctime` and `sys.stdout` of the module are scripted, log each call, and raise what the case says. Compared: the
result, the exception with its arguments, the object, the browser, and the log in order.

Run: python3 difftest/corelibs_pstats_load.py --cases 20000 --seed 1
"""

import io
import json
import pstats
import random
import re
import struct
import sys
from types import SimpleNamespace as NS

import common
import corelibs_pstats as base
from corelibs_pstats import CS, E, F, T, O, ST


def as_main():
    with open(pstats.__file__, encoding="utf-8") as f:
        code = compile(f.read(), pstats.__file__, "exec")
    g = {"__name__": "__main__", "__file__": pstats.__file__}
    old = sys.argv, sys.stdin, sys.stdout
    sys.argv, sys.stdin, sys.stdout = ["pstats"], io.StringIO(""), io.StringIO()
    try:
        exec(code, g)
        said = sys.stdout.getvalue()
    finally:
        sys.argv, sys.stdin, sys.stdout = old
    assert said == "Welcome to the profile statistics browser.\n% \nGoodbye.\n", said
    return g


G = as_main()
Stats, SampledStats, Browser = G["Stats"], G["SampledStats"], G["ProfileBrowser"]
MARK = ("__sampled__",)


class Ext(Exception):
    pass


EXC = {1: lambda: FileNotFoundError(2, "No such file or directory"), 2: lambda: OSError("only one"), 3: lambda: EOFError("EOF read where object expected"), 4: lambda: ValueError("bad marshal data"),
       5: lambda: KeyboardInterrupt(), 7: lambda: Ext("stream"), 8: lambda: OSError(28, "No space left on device"), 9: lambda: PermissionError(13, "Permission denied", "x"),
       20: lambda: ValueError("not enough values to unpack (expected 5, got 2)")}
EXCS = []
for _i, _f in EXC.items():
    _e = _f()
    EXCS.append({"id": _i, "os": isinstance(_e, OSError), "exc": isinstance(_e, Exception), "str": T(str(_e)), "cls": T(type(_e).__name__), "arg1": T(str(_e.args[1])) if len(_e.args) > 1 else None})


def boom(i):
    e = EXC[i]()
    e.my_id = i
    return e


class Other:
    def __init__(self, i):
        self.i = i

    def __repr__(self):
        return f"<obj {self.i}>"


class World:
    """The scripted outside; `c` is the case."""

    def __init__(self, c, raws, prof_raws):
        self.c, self.raws, self.prof_raws, self.log, self.writes = c, raws, prof_raws, [], 0
        self.names = ["".join(map(chr, f["name"])) for f in c["files"]]

    def file(self, name):
        return self.c["files"][self.names.index(name)] if name in self.names else None

    def install(self):
        G["open"], G["marshal"] = self.open, NS(load=self.load, dump=self.dump)
        G["os"], G["time"] = NS(path=__import__("os").path, stat=self.stat), NS(ctime=lambda t: t)
        G["sys"] = NS(stdout=self.stream(0))

    def stream(self, i, truth=True):
        world = self

        class St:
            n = i

            def write(self, t):
                k, world.writes = world.writes, world.writes + 1
                if k == world.c["fail"]:
                    raise boom(world.c["wexc"])
                world.log.append(["write", self.n, T(t)])

            def __bool__(self):
                return truth
        return St()

    def open(self, name, mode):
        self.log.append(["open", T(name), mode])
        f = self.file(name)
        if f is None:
            raise boom(1)
        if f["open"]:
            raise boom(f["open"][1])
        n, world = self.names.index(name), self

        class Fd:
            i = n

            def __enter__(self):
                return self

            def __exit__(self, *a):
                world.log.append(["close", n])
                if f["close"]:
                    raise boom(f["close"][1])
        return Fd()

    def load(self, fd):
        self.log.append(["load", fd.i])
        r = self.raws[fd.i]
        if type(r) is int:
            raise boom(r)
        return dict(r)

    def dump(self, d, fd):
        self.log.append(["dump", fd.i, ST(d)])
        e = self.c["files"][fd.i]["dump"]
        if e:
            raise boom(e[1])

    def stat(self, name):
        self.log.append(["stamp", T(name)])
        f = self.file(name)
        if f is None or f["stamp"] is None:
            raise boom(5 if len(name) % 2 and not self.c["fn"].endswith("cmd") and not self.c["fn"].endswith("browser") else 1)
        return NS(st_mtime="".join(map(chr, f["stamp"])))

    def prof(self, i):
        p, world = self.c["profs"][i], self

        class Prof:
            def create_stats(self):
                world.log.append(["create", i])
                if p["create"]:
                    raise boom(p["create"][1])

            @property
            def stats(self):
                world.log.append(["get", i])
                r = world.prof_raws[i]
                if type(r) is int:
                    raise boom(r)
                return dict(r)

            @stats.setter
            def stats(self, v):
                assert v == {}
                world.log.append(["clear", i])
                if p["clear"]:
                    raise boom(p["clear"][1])
        return Prof()


NAMES = ["a.prof", "/tmp/b", "é", "x y", "none"]


def raw(rng):
    """(dict, its JSON); at times an exception number"""
    if rng.random() < 0.15:
        i = rng.choice([1, 2, 3, 4, 5, 9])
        return i, ["exc", ["ext", i]]
    kind = rng.choice([0, 1, 1])
    d = {base.func(rng): base.entry(rng, kind) for _ in range(rng.choice([0, 1, 1, 2, 3]))}
    if rng.random() < 0.3:
        d[MARK] = True
    if rng.random() < 0.15:
        d[base.func(rng)] = rng.choice([7, (1, 2)])
    items = list(d.items())
    rng.shuffle(items)
    return dict(items), ["ok", raw_json(dict(items))]


def raw_json(d, short=False):
    out = []
    for k, v in d.items():
        if k == MARK:
            out.append(["m"] if short else ["m", ["TypeError", T("cannot unpack non-iterable bool object")]])
        elif type(v) is int:
            out.append(["b"] if short else ["b", ["TypeError", T("cannot unpack non-iterable int object")]])
        elif len(v) == 2:
            out.append(["b"] if short else ["b", ["ext", 20]])
        else:
            out.append(["e", F(k), E(v)])
    return out


def opt(rng, p, ids):
    return ["ext", rng.choice(ids)] if rng.random() < p else None


def obj(rng):
    """An object of the classes of the module"""
    o = base.obj(rng)
    o.__class__ = SampledStats if type(o) is base.SampledStats else Stats
    if rng.random() < 0.3 and not o.sort_arg_dict:
        o.get_sort_arg_defs()
    return o


def J(o):
    r = base.J(o)
    r["sampled"] = type(o) is SampledStats
    r["sortarg"] = [[T(k), [list(p) for p in v[0]], T(v[1])] for k, v in o.sort_arg_dict.items()]
    return r


def full(o):
    r = O(o)
    r[1].sort()
    return [type(o) is SampledStats, r]


def norm(v):
    """top_level of the model as a set, wherever an object stands"""
    if isinstance(v, list):
        if len(v) == 2 and type(v[0]) is bool and isinstance(v[1], list) and len(v[1]) == 11:
            v[1][1].sort()
        else:
            for x in v:
                norm(x)
    return v


CMDS = ["do_add", "do_add", "do_read", "do_read", "do_read", "do_reverse", "do_strip", "do_sort", "do_sort", "do_EOF", "do_quit", "do_stats", "do_stats", "do_callees", "do_callers", "generic_help", "help_add", "help_callees",
        "help_callers", "help_EOF", "help_quit", "help_read", "help_reverse", "help_sort", "help_stats", "help_strip", "help_help"]
FNS = ["load", "new", "new", "add", "add", "dump", "factory", "browser", "sortkey", "complete", "postcmd", "small"] + ["cmd"] * 14
TERMS = ["1", "2", "0", "-1", "0.5", ".1", "1.5", "-.5", "1.0", "nan", "inf", "f", "(", "a.py", "1_0", "+3", "\u0663", "0.0", "-0.0", "1e-1", "g$", "**", "a{99999999999999}", "1e400"]
WORDS = ["calls", "cu", "time", "name", "c", "nfl", "samples", "x", "stdname", "ti", "p"]


def res(thunk):
    try:
        return ["ok", thunk()]
    except BaseException as e:
        i = getattr(e, "my_id", None)
        if i is None and type(e) is ValueError and str(e) == "not enough values to unpack (expected 5, got 2)":
            i = 20
        if i is not None:
            return ["ext", i]
        if type(e) is KeyError:
            k = e.args[0]
            return ["KeyError", F(k) if type(k) is tuple else T(k)]
        if type(e) in (TypeError, IndexError, ValueError, OverflowError, RecursionError):
            return [type(e).__name__, T(str(e))]
        raise


def make(rng):
    fn = rng.choice(FNS)
    c = {"mod": "corelibs", "fn": "pstats_load." + fn, "excs": EXCS, "files": [], "profs": [], "treprs": [], "split": [], "ints": [], "floats": [], "pats": [],
         "fail": rng.randint(0, 12) if rng.random() < 0.15 else None, "wexc": rng.choice([7, 8])}
    raws, prof_raws = [], []
    for n in NAMES[:4]:
        r, j = raw(rng)
        raws.append(r)
        s = rng.choice([None, "Mon Dec 28", "Tue"])
        c["files"].append({"name": T(n), "open": opt(rng, 0.1, [1, 2, 9, 5]), "raw": j, "close": opt(rng, 0.05, [8, 4]), "stamp": None if s is None else T(s), "dump": opt(rng, 0.2, [4, 8])})
        c["treprs"] += [[T(t), T(repr(t))] for t in (n, f"{s}    {n}")]
    for _ in range(2):
        r, j = raw(rng)
        prof_raws.append(r)
        c["profs"].append({"create": opt(rng, 0.1, [4, 8]), "raw": j, "clear": opt(rng, 0.1, [4, 8])})
    w = World(c, raws, prof_raws)

    def arg():
        r = rng.random()
        if r < 0.1:
            return None, ["n", 0]
        if r < 0.55:
            n = rng.choice(NAMES)
            return n, ["f", T(n)]
        if r < 0.85:
            i = rng.randint(0, 1)
            return w.prof(i), ["p", i]
        i = rng.randint(3, 9)
        return Other(i), ["o", i]

    def item():
        if rng.random() < 0.5:
            o, i = obj(rng), rng.randint(3, 9)
            cls = type(o)
            j = ["s", J(o), i]
            # the repr of an object of the class, with a number in place of its address
            NUM[id(o)] = i
            KEEP.append(o)
            assert type(o) is cls
            return o, j
        return arg()
    if fn == "load":
        a, c["arg"] = arg()
        o = obj(rng)
        if rng.random() < 0.4:
            o.stats, o.files = {}, []
        c["o"] = J(o)

        def go():
            w.install()
            return [res(lambda: o.load_stats(a)), type(o) is SampledStats, raw_json(o.stats, True), [T(f) for f in o.files], w.log]
        return c, go
    if fn == "new":
        its = [item() for _ in range(rng.choice([0, 1, 1, 2, 3]))]
        c["items"], c["sampled"] = [j for _, j in its], rng.random() < 0.3
        s = rng.choice([None, (1, True), (2, False)])
        c["stream"] = s

        def go():
            w.install()

            def run():
                o = (SampledStats if c["sampled"] else Stats)(*[a for a, _ in its], **({} if s is None else {"stream": w.stream(*s)}))
                return [full(o), o.stream.n]
            return [res(run), w.log]
        return c, go
    if fn == "add":
        o = obj(rng)
        its = [(o, ["self"]) if rng.random() < 0.15 else item() for _ in range(rng.choice([0, 1, 1, 2, 3]))]
        c["o"], c["items"] = J(o), [j for _, j in its]

        def go():
            w.install()
            r = res(lambda: None if o.add(*[a for a, _ in its]) is o else 1)
            return [r, full(o), w.log]
        return c, go
    if fn == "dump":
        o, n = obj(rng), rng.choice(NAMES)
        c["o"], c["name"] = J(o), T(n)

        def go():
            w.install()
            return [res(lambda: o.dump_stats(n)), w.log]
        return c, go
    if fn == "factory":
        r, j = raw(rng)
        while type(r) is int:
            r, j = raw(rng)
        c["raw"] = j[1]

        def go():
            w.install()
            before = list(r.items())
            v = res(lambda: full(G["stats_factory"](r)))
            assert list(r.items()) == before or MARK not in r
            return [v, w.log]
        return c, go
    if fn == "sortkey":
        vs = [rng.choice(["a", "b", "calls", "", "é"]) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
        m = {k: k for k in rng.sample(["a", "b", "z"], rng.randint(0, 2))}
        c["values"], c["map"] = [T(v) for v in vs], [[T(k), T(k)] for k in m]

        def go():
            class K(str):
                pass
            K._value2member_map_ = {}
            for k in m:
                K._value2member_map_[k] = x = str.__new__(K, k)
                x._all_values = ()

            def mem(x):
                assert type(x) is K
                return [T(str.__str__(x)), [T(v) for v in x._all_values]]

            def run():
                x = G["SortKey"].__dict__["_new_member_"].__func__(K, *vs) if hasattr(G["SortKey"].__dict__["_new_member_"], "__func__") else G["SortKey"]._new_member_(K, *vs)
                assert x._value_ == vs[0]
                return mem(x)
            r = res(run)
            return [r, [[T(k), mem(x)] for k, x in K._value2member_map_.items()]]
        return c, go
    b = object.__new__(Browser)
    if fn == "complete":
        t = rng.choice(["", "c", "ca", "t", "n", "x", "std", "calls", "callsx", "f"])
        c["line"] = T(t)
        return c, lambda: [T(x) for x in b.complete_sort(t, "sort " + t, 5, 5)]
    if fn == "postcmd":
        c["stop"] = rng.choice([0, 1, 2])
        return c, lambda: b.postcmd(c["stop"], "x")
    if fn == "small":
        kind = rng.choice(["comp", "shim", "create"])
        attrs = {k: rng.randint(0, 9) for k in rng.sample(["stats", "comp_select_list", "x"], rng.randint(0, 3))}
        c["kind"], c["attrs"], c["value"] = kind, [[T(k), v] for k, v in attrs.items()], rng.randint(0, 9)

        def go():
            x = object.__new__(G["TupleComp" if kind == "comp" else "StatsLoaderShim"])
            for k, v in attrs.items():
                setattr(x, k, v)
            r = x.create_stats() if kind == "create" else x.__init__(c["value"])
            return [r, [[T(k), v] for k, v in x.__dict__.items()]]
        return c, go
    if fn == "browser":
        p = rng.choice([None, "", *NAMES])
        c["profile"] = None if p is None else T(p)

        def go():
            w.install()

            def run():
                x = Browser() if p is None else Browser(p)
                assert x.stream is G["sys"].stdout
                return [T(x.prompt), None if x.stats is None else full(x.stats)]
            return [res(run), w.log]
        return c, go
    name = rng.choice(CMDS)
    c["name"] = name
    o = obj(rng) if rng.random() < 0.8 else None
    prompt = rng.choice(["% ", "a.prof% ", "/tmp/b% ", "none% ", "é% "])
    if name in ("do_add", "do_read"):
        line = rng.choice([*NAMES, *NAMES, "", ""])
    elif name == "do_sort":
        line = " ".join(rng.choice(WORDS) for _ in range(rng.choice([0, 1, 1, 2]))) + rng.choice(["", " ", "  "])
    else:
        line = rng.choice(["", " "]) + rng.choice([" ", "\t"]).join(rng.choice(TERMS) for _ in range(rng.choice([0, 0, 1, 1, 2, 3])))
    c["o"], c["prompt"], c["line"] = None if o is None else J(o), T(prompt), T(line)
    c["split"] = [[T(line), [T(t) for t in line.split()]]]
    sels = []
    for t in line.split():
        try:
            c["ints"].append([T(t), int(t)])
            sels.append((int(t), ["i", int(t)]))
            continue
        except ValueError:
            pass
        try:
            x = float(t)
            bits = struct.unpack("<Q", struct.pack("<d", x))[0]
            c["floats"].append([T(t), bits])
            sels.append((x, ["f", bits]))
            continue
        except ValueError:
            sels.append((t, ["t", T(t)]))
    c.update(base.outside(sels, base.texts({*(o.stats if o else ()), *(o and o.fcn_list or [])})))

    def go():
        w.install()
        b.prompt, b.stats, b.stream = prompt, o, G["sys"].stdout
        if o is not None:
            o.stream = b.stream
        r = res(lambda: getattr(b, name)(*([line] if name.startswith("do_") else [])))
        return [r, T(b.prompt), None if b.stats is None else full(b.stats), w.log]
    return c, go


NUM, KEEP = {}, []
Stats.__repr__ = lambda self: f"<obj {NUM.get(id(self), '?')}>"


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    cases = [make(rng) for _ in range(a.cases)]
    bad, by = 0, {}
    with base.wide():
        out = list(common.run_lean([c for c, _ in cases]))
    for (c, go), lo in zip(cases, out):
        fn = c["fn"].split(".")[1]
        fn = c["name"] if fn == "cmd" else fn
        py = base.fix(go())
        le = norm(lo["ok"]) if "ok" in lo else lo
        t = by.setdefault(fn, [0, 0])
        t[0] += 1
        t[1] += py == le
        if py != le:
            bad += 1
            if bad <= 6:
                c = {k: v for k, v in c.items() if k != "excs"}
                with base.wide():
                    print("MISMATCH", json.dumps(c)[:3000], "\n  python", json.dumps(py)[:2000], "\n  lean  ", json.dumps(le)[:2000], file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]}" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {len(cases) - bad}/{len(cases)} agree")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
