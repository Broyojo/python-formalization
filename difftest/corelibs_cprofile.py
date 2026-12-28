"""Difftest of Lib/profiling/tracing/__init__.py (cProfile) and of `main` in it and in Lib/profile.py against lean/PyLean/CoreLibs/ProfMod/.

`methods`: the real methods on an object whose enable, disable and getstats are scripted, log each call and may raise. `real`: a generated
program under the real C profiler; its getstats() is given to the model and the stats of create_stats are compared. `main`: the real function
with the real option parser; abspath, open_code, compile, runctx and print_usage are scripted. Compared: the result, the exception with its
arguments, the stats after every call, sys.argv, sys.path, sys.stdout, __main__, and the log in order.

Run: python3 difftest/corelibs_cprofile.py --cases 20000 --seed 1
"""

import contextlib
import importlib.machinery
import importlib.util
import io
import json
import marshal
import optparse
import os
import random
import runpy
import sys
import textwrap  # noqa: F401 (optparse needs it while sys.path is replaced)
from types import SimpleNamespace as NS

import common
from corelibs_profile import Ext, answer, call_args, first, given, decode, number, profile, program, sort_arg, tracing
from corelibs_pstats import BIG, LONG, F, N, ST, T, fix, wide


def ext(n):
    return BrokenPipeError(32, "x") if n == 9 else KeyboardInterrupt(n) if n == 5 else Ext(n)


def res(thunk):
    try:
        return ["ok", thunk()]
    except Ext as e:
        return ["ext", e.args[0]]
    except KeyboardInterrupt:
        return ["ext", 5]
    except BrokenPipeError:
        return ["ext", 9]
    except SystemExit as e:
        return ["SystemExit", T(str(e.code))]
    except KeyError as e:
        a = e.args[0]
        return ["KeyError", F(a) if isinstance(a, tuple) else T(a) if isinstance(a, str) else int(a)]
    except (TypeError, IndexError, ValueError, ZeroDivisionError, OverflowError) as e:
        return [type(e).__name__, T(str(e))]


@contextlib.contextmanager
def patched(*items):
    """Attributes set for a while"""
    none, old = object(), []
    for o, k, v in items:
        old.append((o, k, vars(o).get(k, none)))
        setattr(o, k, v)
    try:
        yield
    finally:
        for o, k, v in reversed(old):
            delattr(o, k) if v is none else setattr(o, k, v)


LABELS = [("a.py", 1, "f"), ("a.py", 1, "<lambda>"), ("d/a.py", 1, "f"), ("b/c.py", 7, "g"), ("<string>", 1, "__init__"), ("~", 0, "<len>"), ("", 0, "")]
NAMES = ["<built-in method builtins.len>", "<method 'x' of 'y'>", "<len>", "f", ""]


def ids(codes):
    m = {}
    return lambda c: m.setdefault(id(c), len(m))


def centries(l):
    num = ids(l)

    def code(c):
        return [num(c), T(c)] if isinstance(c, str) else [num(c), T(c.co_filename), c.co_firstlineno, T(c.co_name)]
    return [[code(e.code), e.callcount, e.reccallcount, N(e.totaltime), N(e.inlinetime), None if e.calls is None else
             [[code(s.code), s.callcount, s.reccallcount, N(s.totaltime), N(s.inlinetime)] for s in e.calls]] for e in l]


def methods_case(rng):
    codes = []
    for _ in range(rng.choice([0, 1, 2, 4, 7])):
        codes.append("".join(list(rng.choice(NAMES))) if rng.random() < 0.3 else NS(**dict(zip(("co_filename", "co_firstlineno", "co_name"), rng.choice(LABELS)))))
    ints = rng.random() < 0.4
    cnt = lambda: rng.choice([0, 1, 1, 2, 3, 10]) if rng.random() < 0.99 else rng.choice(BIG[-2:] + LONG[:2])

    def one(c, **k):
        return NS(code=c, callcount=cnt() + 1, reccallcount=cnt(), totaltime=number(rng, ints), inlinetime=number(rng, ints), **k)
    entries = [one(c, calls=None if rng.random() < 0.3 else [one(rng.choice(codes) if rng.random() < 0.95 else "gone") for _ in range(rng.choice([0, 1, 2, 5]))]) for c in codes]
    if entries and rng.random() < 0.03:
        entries.append(one(rng.choice(codes), calls=None))
    c = {"mod": "corelibs", "fn": "prof.cprofile", "entries": centries(entries)}
    for k, p in {"on": 0.06, "off": 0.06, "getx": 0.06, "progx": 0.3, "openx": 0.1, "dumpx": 0.1, "closex": 0.1}.items():
        c[k] = rng.choice([5, 7, 8]) if rng.random() < p else None
    c["fail"] = rng.randint(0, 30) if rng.random() < 0.1 else None
    ops = []
    for _ in range(rng.choice([1, 2, 4])):
        o = {"op": rng.choice(["snapshot", "create", "enter", "exit", "run", "runctx", "runcall", "print", "print", "dump"]), "cmd": T(rng.choice(["f()", "out.prof", ""]))}
        o["args"], o["kw"] = call_args(rng) if o["op"] == "runcall" else (rng.choice([[None, None, None], [1, 2, 9]]), [])
        if o["op"] == "print":
            o["_sort"], o["sort"] = sort_arg(rng) if rng.random() < 0.8 else (None, None)
        ops.append(o)
    c["ops"] = [{k: v for k, v in o.items() if k[0] != "_"} for o in ops]

    def go():
        log, writes = [], [0]

        def say(x, *a):
            log.append([*a] if len(a) > 1 else a[0])
            if x is not None and c[x] is not None:
                raise ext(c[x])

        class P(tracing.Profile):
            def enable(self):
                say("on", "on")

            def disable(self):
                say("off", "off")

            def getstats(self):
                say("getx", "get")
                return entries

        def execute(cmd, g, l):
            gi, li = [0 if d is sys.modules["__main__"].__dict__ else d["id"] for d in (g, l)]
            say("progx", "exec", T(cmd), gi, li)

        class Fd:
            def __enter__(self):
                return self

            def __exit__(self, *a):
                say("closex", "close")

        def opens(name, mode):
            assert mode == "wb"
            say("openx", "open", T(name))
            return Fd()

        def func(*a, **k):
            ref = lambda x: "self" if x is p else x
            say("progx", "call", 3, [ref(x) for x in a], [[T(n), ref(x)] for n, x in k.items()])
            return 103

        class Out:
            def write(self, t):
                k, writes[0] = writes[0], writes[0] + 1
                if k == c["fail"]:
                    raise Ext(7)
                log.append(["write", T(t)])
        p = P()
        out = []
        with patched((tracing, "exec", execute), (tracing, "open", opens), (marshal, "dump", lambda d, f: say("dumpx", "dump", ST(d))), (sys, "stdout", Out())):
            for o in ops:
                cmd = "".join(map(chr, o["cmd"]))

                def run():
                    op = o["op"]
                    if op == "runcall":
                        a, k = given(o, p)
                        return answer(p.runcall(func, *a, **k), p)
                    r = {"snapshot": p.snapshot_stats, "create": p.create_stats, "enter": p.__enter__, "exit": lambda: p.__exit__(*o["args"]), "run": lambda: p.run(cmd),
                         "runctx": lambda: p.runctx(cmd, {"id": 5}, {"id": 6}), "print": lambda: p.print_stats(*[o["_sort"]] * (o["sort"] is not None)), "dump": lambda: p.dump_stats(cmd)}[op]()
                    return answer(r, p)
                r = res(run)
                out.append([r, ST(p.stats) if "stats" in p.__dict__ else None])
        return [out, log, [F(tracing.label(e.code)) for e in entries]]
    return c, go


def real_case(rng):
    g = {}
    exec(compile(program(rng), "p.py", "exec"), g)
    if rng.random() < 0.4:
        exec("a, b = (lambda d: len('a')), (lambda d: a(d) or abs(d))\ndef f0(d):\n    a(d); b(d); b(d); getattr(1, 'real')", g)
    p = tracing.Profile()
    try:
        p.runcall(g["f0"], rng.randint(1, 3))
    except KeyError:
        pass
    p.create_stats()
    entries = p.getstats()
    c = {"mod": "corelibs", "fn": "prof.cprofile", "entries": centries(entries), "fail": None, "ops": [{"op": "create", "cmd": []}], **dict.fromkeys(["on", "off", "getx", "progx", "openx", "dumpx", "closex"])}
    out = [[[["ok", None], ST(p.stats)]], ["off", "get"], [F(tracing.label(e.code)) for e in entries]]
    return c, lambda: out


def val(x):
    return ["t", T(x)] if isinstance(x, str) else x


def parser(p):
    opts = [o for o in p.option_list if o.dest is not None]
    for o in opts:
        assert o.action in ("store", "store_true") and o.type == ("choice" if o.choices else "string" if o.action == "store" else None)
    return [T(p.usage), p.allow_interspersed_args, [[[T(n) for n in o._short_opts + o._long_opts], T(o.dest), T(o.help), val(p.defaults[o.dest]), o.action == "store_true", [T(x) for x in o.choices or []]] for o in opts]]


def gval(x):
    if isinstance(x, importlib.machinery.ModuleSpec):
        assert x.loader is None
        return ["spec", T(x.name), T(x.origin)]
    assert x is None or x is runpy.run_module or isinstance(x, str), x
    return "run_module" if x is runpy.run_module else val(x)


TOKENS = ["-o", "out", "-m", "-m", "-s", "time", "bad", "2", "x.py", "x.py", "a/b.py", "/x", "//y", "a//z.py", "a/", "/", "///", "", "-h", "--outfile=zz", "--sort", "calls", "--", "-mfoo", "é/ü.py", "../q/.x"]


def main_case(rng):
    mod = rng.choice([profile, tracing])
    argv = ["prog.py"][:rng.choice([1] * 30 + [0])]
    if argv and rng.random() < 0.5:
        argv += [*rng.choice([[], ["-o", "o/p"]]), *rng.choice([[], ["-s", "time"], ["-m"]])]
    argv += [rng.choice(TOKENS) for _ in range(rng.choice([0, 1, 1, 2, 4]))]
    path = rng.choice([[], ["/lib"], ["", "a"]])
    c = {"mod": "corelibs", "fn": "prof.main", "c": mod is tracing, "argv": [T(a) for a in argv], "path": [T(a) for a in path], "abs": T("/w/out"), "parsed": None, "code": [], "new": []}
    for k, p in {"usagex": 0.1, "absx": 0.05, "openx": 0.07, "readx": 0.07, "compx": 0.07, "closex": 0.07, "runx": 0.4}.items():
        c[k] = rng.choice([5, 7, 9, 9]) if rng.random() < p else None
    errno = rng.choice([32, 32, 0, None])
    c["errno"] = errno
    add = rng.choice([[], [], ["new"]])
    c["addpath"] = [T(a) for a in add]
    log = []

    def say(x, *a):
        log.append([*a] if len(a) > 1 else a[0])
        if c[x] is not None:
            raise ext(c[x])

    class Parser(optparse.OptionParser):
        def print_usage(self, file=None):
            assert file is None
            say("usagex", "usage", parser(self))

        def parse_args(self):
            log.append(["parse", parser(self), [T(a) for a in sys.argv[1:]]])
            with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
                self.print_usage = lambda file=None: None
                try:
                    o, args = super().parse_args()
                except SystemExit as e:
                    c["code"] = T(str(e.code))
                    raise
                finally:
                    del self.print_usage
            c["parsed"] = [None if o.outfile is None else T(o.outfile), o.module, val(o.sort), [T(a) for a in args]]
            if args:
                new = importlib.util.module_from_spec(importlib.machinery.ModuleSpec("__main__", None, origin=args[0]))
                c["new"] = [[T(k), gval(v)] for k, v in new.__dict__.items()]
            return o, args

    class Fd:
        def __enter__(self):
            return self

        def __exit__(self, *a):
            say("closex", "close")

        def read(self):
            say("readx", "read")
            return 11

    def abspath(f):
        say("absx", "abspath", T(f))
        return "/w/out"

    def open_code(f):
        say("openx", "open", T(f))
        return Fd()

    def comp(src, name, mode, module=None):
        assert mode == "exec" and module in (None, "__main__")
        say("compx", "compile", src, T(name), module is not None)
        return 12
    main_module = sys.modules["__main__"]

    def runctx(code, globs, loc, outfile, sort):
        assert loc is None
        assert c["parsed"][1] == isinstance(code, str)
        sys.path[:0] = add
        log.append(["runctx", val(code), "module" if globs is sys.modules["__main__"].__dict__ else "own", [[T(k), gval(v)] for k, v in globs.items()], None if outfile is None else T(outfile), val(sort)])
        if c["runx"] == 9:
            raise BrokenPipeError() if errno is None else BrokenPipeError(errno, "pipe")
        if c["runx"] is not None:
            raise ext(c["runx"])
    out, args, paths = io.StringIO(), list(argv), list(path)
    try:
        with patched((optparse, "OptionParser", Parser), (os.path, "abspath", abspath), (io, "open_code", open_code), (mod, "compile", comp), (mod, "runctx", runctx),
                     (sys, "argv", args), (sys, "path", paths), (sys, "stdout", out)):
            r = res(lambda: parser(mod.main()))
            assert sys.argv is args and sys.path is paths and sys.stdout in (out, None)
            state = [[T(a) for a in args], [T(a) for a in paths], sys.stdout is out, sys.modules["__main__"] is not main_module]
    finally:
        sys.modules["__main__"] = main_module
    result = [r, state, log]
    return c, lambda: result


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    kinds = [rng.choice([methods_case] * 4 + [real_case] + [main_case] * 4) for _ in range(a.cases)]
    cases = [k(rng) for k in kinds]
    bad, by = 0, {}
    with wide():
        answers = common.run_lean([c for c, _ in cases])
    for k, (c, go), lo in zip(kinds, cases, answers):
        py = fix(go())
        le = decode(lo["ok"]) if "ok" in lo else lo
        t = by.setdefault(k.__name__, [0, 0])
        t[0] += 1
        t[1] += py == le
        if py != le:
            bad += 1
            if bad <= 4:
                with wide():
                    print("MISMATCH", json.dumps(c)[:3000], "\n ", first(py, le), file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]}" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {a.cases - bad}/{a.cases} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
