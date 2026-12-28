"""Difftest of Lib/trace.py against lean/PyLean/CoreLibs/TraceMod/{Names,Init,Hooks,Source,Write}.lean: _modname, _fullmodname, the constructors,
Trace.results, the functions that sys.settrace calls, _find_strings, _find_executable_linenos, write_results_file, write_results and main (with
the real argparse on a command line).

The real functions run. What they call outside (files, tokenize, compile, pickle, linecache, gc.get_referrers, os.makedirs, the clock, the
streams, bool() and repr() of objects made up here) is scripted: each call is logged with its arguments, and each may raise the next exception
of the script. Compared: the answer or the exception, the objects afterwards, and the log in order.

Run: python3 difftest/corelibs_trace_files.py --cases 20000 --seed 1
"""

import argparse
import dis
import inspect
import json
import posixpath
import random
import sys
import trace
import types
from types import SimpleNamespace as NS

import common
from corelibs_pstats import N, T, fix, wide


class Told:
    """Exceptions of the script, by number: 10-19 OSError, 20 EOFError, 21 ValueError, 6 SystemExit, 5 no Exception at all"""


def exc(w, n):
    base = OSError if 10 <= n < 20 else {20: EOFError, 21: ValueError, 5: BaseException, 6: SystemExit}.get(n, Exception)
    c = type("Told", (Told, base), {"__str__": lambda self: w.val(["str", n], f"boom{n}")})
    e = c()
    e.eid = n
    return e


class World:
    def __init__(self, c):
        self.log, self.script, self.bools = [], list(c.get("script", ())), list(c.get("bools", ()))

    def val(self, entry, v=None):
        self.log.append(entry)
        n = self.script.pop(0) if self.script else None
        if n is not None:
            raise exc(self, n)
        return v

    def bool(self, entry):
        self.val(entry)
        return self.bools.pop(0) if self.bools else True


class Obj:
    def __init__(self, w, n):
        self.w, self.n = w, n

    def __bool__(self):
        return self.w.bool(["bool", self.n])

    def __repr__(self):
        return self.w.val(["repr", self.n], "<obj>")


class File:
    def __init__(self, w, **k):
        self.w = w
        self.__dict__.update(k)

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.w.val(["close"])

    def readline(self):
        raise AssertionError

    def write(self, t):
        self.w.val(["write", T(t)])

    def read(self):
        return self.w.val(["read"], self.text)


def res(thunk, f=lambda x: x):
    try:
        v = thunk()
    except BaseException as e:
        if isinstance(e, Told):
            return ["ext", e.eid]
        if type(e) is SystemExit:
            return ["SystemExit", T(str(e.code))]
        if type(e) not in (TypeError, ValueError, IndexError, AttributeError, OverflowError, UnicodeEncodeError):
            raise
        return [type(e).__name__, T(str(e))]
    return ["ok", f(v)]


class Patched:
    """Names of the module trace, for the time of a call; the real stdout is replaced, since print() asks sys for it."""

    def __init__(self, w, **k):
        self.k, self.w = k, w

    def __enter__(self):
        self.old, self.stdout = dict(trace.__dict__), sys.stdout
        w = self.w
        trace.__dict__.update(self.k)
        sys.stdout = NS(write=lambda t: w.val(["out", T(t)]))

    def __exit__(self, *a):
        sys.stdout = self.stdout
        trace.__dict__.clear()
        trace.__dict__.update(self.old)


def stderr(w, **k):
    return NS(stderr=NS(write=lambda t: w.val(["err", T(t)])), **k)


HUGE = [10 ** 4300, -10 ** 4300, 10 ** 4300 - 1]
WORDS = ["a.py", "/a/b.py", "a.pyc", "/q/x.pyc", ".pyc", "<string>", "<", "<>", "", "é/ü.py", "/a/b/c", "\ud800.py", "/", "a.b.c", "/a/", "..x", "%s", "x" * 300]


def name(rng):
    if rng.random() < 0.6:
        return rng.choice(WORDS)
    return "".join(rng.choice(["/", ".", "a", "b", ".py", ".pyc", "<", ">", " "]) for _ in range(rng.randint(0, 6)))


def script(rng, c, n=6):
    k = rng.choice([0, 0, 1, 1, 2])
    c["script"] = [None] * rng.randint(0, 14) if rng.random() < 0.5 else [None] * rng.randint(0, n)
    for _ in range(k):
        c["script"] += [rng.choice([1, 5, 10, 11, 12, 20, 21])] + [None] * rng.choice([0, 0, 1, 2, 5])
    c["bools"] = [rng.random() < 0.5 for _ in range(rng.randint(0, 5))]
    return c


def ob(rng):
    r = rng.random()
    if r < 0.25:
        return None
    if r < 0.5:
        return rng.choice([0, 1, 1, 2, -1] + ([rng.choice(HUGE)] if rng.random() < 0.1 else []))
    return ["t", T(rng.choice(["", "a", "counts", "é'", "%s"]))] if r < 0.75 else ["o", rng.randint(1, 5)]


def real(w, o):
    if isinstance(o, list):
        return "".join(map(chr, o[1])) if o[0] == "t" else Obj(w, o[1])
    return o


def shown(o):
    return ["t", T(o)] if isinstance(o, str) else ["o", o.n] if isinstance(o, Obj) else o


def text(l):
    return "".join(map(chr, l))


def item(rng):
    r = rng.random()
    if r < 0.9:
        return ["t", T(rng.choice(["/a", "/a/", "/", "", "a", "/a/b", ".", "/q", "/usr/lib"]) if rng.random() < 0.8 else name(rng))]
    return ["b", None] if r < 0.95 else ["e", [T("TypeError"), T("expected str, bytes or os.PathLike object, not int")]]


def items(l):
    return [text(v) if k == "t" else b"/a" if k == "b" else 5 for k, v in l]


def modname_case(rng):
    k = rng.choice("sssbbpo")
    n = name(rng) if k != "b" else name(rng).replace("\ud800", "x")
    v = {"b": lambda: list(n.encode("latin-1")), "o": lambda: rng.choice(["int", "NoneType", "list"])}.get(k, lambda: T(n))()
    c = {"fn": "modname", "path": [k, v]}

    class P:
        def __fspath__(self):
            return n
    x = n if k == "s" else n.encode("latin-1") if k == "b" else P() if k == "p" else {"int": 5, "NoneType": None, "list": [1]}[v]
    return c, lambda: [res(lambda: trace._modname(x), lambda r: [isinstance(r, bytes), list(r) if isinstance(r, bytes) else T(r)])]


def full_case(rng):
    path = [item(rng) for _ in range(rng.randint(0, 5))]
    n = name(rng)
    if rng.random() < 0.4:
        n = rng.choice(["/a", "/a/b", "/q", "a", "/usr/lib/"]) + rng.choice(["", "/", "/m.py", "/p/m.py", "//m.py", "/p/.m", ".py", "/p/q/r.x.py"])
    c = {"fn": "full", "name": T(n), "path": path}

    def go():
        w = World(c)
        with Patched(w, sys=NS(path=items(path))):
            return [res(lambda: trace._fullmodname(n), T)]
    return c, go


class Seq:
    def __init__(self, truth, l, stop):
        self.truth, self.l, self.stop = truth, l, stop

    def __bool__(self):
        if isinstance(self.truth, bool):
            return self.truth
        raise exc(World({}), self.truth)

    def __iter__(self):
        yield from self.l
        if self.stop is not None:
            raise exc(World({}), self.stop)


def arg(rng, dirs):
    if rng.random() < 0.2:
        return None
    l = [["t", T(rng.choice(["a", "b", "a.b", "", "/x//y/", "./a/..", "//z", "é"]))] for _ in range(rng.choice([0, 1, 2, 3]))]
    if rng.random() < 0.1:
        l.insert(rng.randint(0, len(l)), ["e", [T("TypeError"), T("_path_normpath: path should be string, bytes or os.PathLike, not int" if dirs else "cannot use 'dict' as a set element (unhashable type: 'dict')")]])
    return [bool(l), l, None] if rng.random() < 0.7 else [rng.choice([True, True, False, 7]), l, rng.choice([None, None, 8])]


def arg_real(rng, a, dirs):
    if a is None:
        return None
    l = [text(v) if k == "t" else 5 if dirs else {} for k, v in a[1]]
    return rng.choice([l, tuple(l)]) if a[0] is bool(l) and a[2] is None else Seq(a[0], l, a[2])


def ignored(s):
    return [sorted(T(m) for m in s._mods), [T(d) for d in s._dirs], [[T(k), v] for k, v in s._ignore.items()]]


def ignoreinit_case(rng):
    m, d = arg(rng, 0), arg(rng, 1)
    a, b = arg_real(rng, m, 0), arg_real(rng, d, 1)
    return {"fn": "ignoreinit", "mods": m, "dirs": d}, lambda: [res(lambda: trace._Ignore(a, b), ignored)]


def number(rng):
    return rng.choice([1, 1, 2, 7, 0, -3, 99999, 123456] + ([rng.choice(HUGE)] if rng.random() < 0.03 else []))


def loaded(rng, keys):
    r = rng.random()
    if r < 0.7:
        return [None if rng.random() < 0.15 else [[k(rng), number(rng)] for _ in range(rng.randint(0, 3))] for k in keys]
    if r < 0.85:
        return [rng.choice([0, 1, 2, 4, 5, 12])]
    return rng.choice([[T("TypeError"), T("cannot unpack non-iterable int object")], [T("ValueError"), T("too many values to unpack (expected 3)")]])


def unique(x):
    out = {}
    for k, v in x:
        out.setdefault(json.dumps(k), [k, v])
    return list(out.values())


def loaded_real(rng, l, back):
    if len(l) == 3:
        return rng.choice([tuple, list])(None if d is None else {b(k): v for k, v in d} for b, d in zip(back, l))
    if len(l) == 1:
        return rng.choice([lambda: (0,) * l[0], lambda: [0] * l[0], lambda: dict.fromkeys(range(l[0]))])()
    return 5 if text(l[0]) == "TypeError" else iter([1, 2, 3, 4])


def reader(w, value):
    def op(n, mode):
        assert mode == "rb"
        w.val(["open", shown(n), "rb"])
        return File(w)

    def load(f):
        assert isinstance(f, File)
        w.val(["load"])
        return value
    return dict(open=op, pickle=NS(load=load), sys=stderr(w))


def reprs(*texts):
    return [[T(t), T(repr(t))] for t in dict.fromkeys(texts)]


def cov(s, ks, given, others):
    d = lambda x, f: [[f(k), v] for k, v in x.items()]
    return [d(s.counts, ks[0]), d(s.calledfuncs, ks[1]), d(s.callers, ks[2]), d(s.counter, ks[0]), shown(s.infile), shown(s.outfile), s.counts is given, *others]


def word(rng):
    return T(rng.choice(["a", "b", "c", ""]))


def covinit_case(rng):
    l = loaded(rng, [word] * 3)
    if len(l) == 3:
        l = [x and unique(x) for x in l]
    ds = [None if rng.random() < 0.3 else unique([[word(rng), number(rng)] for _ in range(rng.randint(0, 3))]) for _ in range(3)]
    i, o = ob(rng) if rng.random() < 0.8 else ["t", T("counts")], ob(rng)
    c = script(rng, {"fn": "covinit", "loaded": l, "counts": ds[0], "called": ds[1], "callers": ds[2], "infile": i, "outfile": o, "reprs": reprs(text(i[1])) if isinstance(i, list) and i[0] == "t" else []})
    value = loaded_real(rng, l, [text] * 3)

    def go():
        w = World(c)
        a, b, d = [None if x is None else {text(k): v for k, v in x} for x in ds]
        kw = {k: v for k, v in dict(counts=a, calledfuncs=b, infile=real(w, i), callers=d, outfile=real(w, o)).items() if v is not None}
        with Patched(w, **reader(w, value)):
            r = res(lambda: trace.CoverageResults(**kw), lambda s: cov(s, [T] * 3, a if a is not None else 0, [s.calledfuncs is b, s.callers is d]))
        assert b is None or [[T(k), v] for k, v in b.items()] == ds[1]
        assert d is None or [[T(k), v] for k, v in d.items()] == ds[2]
        return [r, w.log]
    return c, go


FILES = ["a.py", "/a/b.py", "/a/b.pyc", "<string>", "", "/m", "b.py", "/a/b/c.x", "é", "<>", ".pyc", "/a"]


def jkey(rng):
    return [T(rng.choice(FILES)), rng.choice([1, 2, 3, 10, 0, -1])]


def jfn(rng):
    f = rng.choice(["a.py", "/a/b.py", "b.py", "", "é"])
    return [T(f), T(rng.choice(["a", "b", ""])) if f else None, T(rng.choice(["f", "g", "C.f", "", "<module>"]))]


def jpair(rng):
    return [jfn(rng), jfn(rng)]


def rkey(j):
    return (text(j[0]), j[1])


def rfn(j):
    return (text(j[0]), None if j[1] is None else text(j[1]), text(j[2]))


def rpair(j):
    return (rfn(j[0]), rfn(j[1]))


def pkey(k):
    return [T(k[0]), k[1]]


def pfn(k):
    return [T(k[0]), None if k[1] is None else T(k[1]), T(k[2])]


def ppair(k):
    return [pfn(k[0]), pfn(k[1])]


def table(rng, k, n=4):
    return unique([[k(rng), number(rng)] for _ in range(rng.randint(0, n))])


def dic(d, f):
    return {f(k): v for k, v in d}


def undic(d, f):
    return [[f(k), v] for k, v in d.items()]


def clock(rng):
    return N(rng.choice([0, 0.0, -0.0, 1, 5, 1.5, 0.125, 0.375, 1e300, -3.25, float("nan"), float("inf"), 10 ** 400, 2 ** 1024 - 2 ** 970, rng.random() * 100, rng.uniform(-1, 1), 2.675]))


def num(j):
    import struct
    return j[1] if j[0] == "i" else float("nan") if j[1] == "nan" else struct.unpack("<d", struct.pack("<Q", j[1]))[0]


def jnum(j):
    return ["f", 0x7ff8000000000000] if j[1] == "nan" else j


def tracer(rng):
    known = unique([[T(rng.choice(["b", "a", "<string>", "c"])), rng.choice([0, 1])] for _ in range(rng.randint(0, 2))])
    return {"infile": ob(rng), "outfile": ob(rng), "ignore": [list(map(T, rng.sample(["a", "b", "x", "C"], rng.randint(0, 2)))), list(map(T, rng.sample(["/a", "/usr", "", "."], rng.randint(0, 2)))), known],
            "counts": table(rng, jkey), "called": table(rng, jfn), "callers": table(rng, jpair), "trace": ob(rng), "start": rng.choice([None, jnum(clock(rng))]), "loc": rng.choice(["localtrace_trace"] * 4 + [None])}


def tracer_real(w, j):
    t = trace.Trace()
    t.infile, t.outfile, t.trace = real(w, j["infile"]), real(w, j["outfile"]), real(w, j["trace"])
    t.ignore._mods, t.ignore._dirs, t.ignore._ignore = {text(m) for m in j["ignore"][0]}, [text(d) for d in j["ignore"][1]], dic(j["ignore"][2], text)
    t.counts, t._calledfuncs, t._callers = dic(j["counts"], rkey), dic(j["called"], rfn), dic(j["callers"], rpair)
    t.start_time = None if j["start"] is None else num(j["start"])
    if j["loc"] is None:
        del t.localtrace
    else:
        t.localtrace = getattr(t, j["loc"])
    return t


def results_case(rng):
    l = loaded(rng, [jkey, jfn, jpair])
    if len(l) == 3:
        l = [x and unique(x) for x in l]
    t = tracer(rng)
    i = t["infile"]
    c = script(rng, {"fn": "results", "tracer": t, "loaded": l, "reprs": reprs(text(i[1])) if isinstance(i, list) and i[0] == "t" else []})
    value = loaded_real(rng, l, [rkey, rfn, rpair])

    def go():
        w = World(c)
        x = tracer_real(w, t)
        before = dict(vars(x))
        with Patched(w, **reader(w, value)):
            r = res(x.results, lambda s: cov(s, [pkey, pfn, ppair], x.counts, [s.calledfuncs is x._calledfuncs, s.callers is x._callers]))
        assert all(vars(x)[k] is v for k, v in before.items()) and vars(x).keys() == before.keys()
        return [r, undic(x.counts, pkey), undic(x._calledfuncs, pfn), undic(x._callers, ppair), w.log]
    return c, go


def init_case(rng):
    c = script(rng, {"fn": "init", "clock": jnum(clock(rng))})
    for k in ("count", "trace", "countfuncs", "countcallers", "infile", "outfile", "timing"):
        if rng.random() < 0.45:
            c[k] = ob(rng)
    seqs = {}
    for d, k in enumerate(("ignoremods", "ignoredirs")):
        if rng.random() < 0.4:
            c[k] = arg(rng, d)
            seqs[k] = arg_real(rng, c[k], d)

    def go():
        w = World(c)
        kw = {k: real(w, c[k]) for k in ("count", "trace", "countfuncs", "countcallers", "infile", "outfile", "timing") if k in c}

        def out(t):
            assert t.pathtobasename == t._caller_cache == {}
            for h in ("globaltrace", "localtrace"):
                assert h not in vars(t) or getattr(t, h).__self__ is t
            return [shown(t.infile), shown(t.outfile), ignored(t.ignore), undic(t.counts, pkey), t.donothing, shown(t.trace), undic(t._calledfuncs, pfn), undic(t._callers, ppair),
                    None if t.start_time is None else N(t.start_time)] + [getattr(t, h).__name__ if h in vars(t) else None for h in ("globaltrace", "localtrace")]
        with Patched(w, _time=lambda: w.val(["clock"], num(c["clock"]))):
            return [res(lambda: trace.Trace(**kw, **seqs), out), w.log]
    return c, go


class Code:
    def __init__(self, n, file, name):
        self.n, self.co_filename, self.co_name = n, file, name


def outer(rng, codes):
    """Things that refer to each other: codes by number, functions, dicts and other objects"""
    things = []
    ids = {k: [10 * (j + 1) + i for i in range(3)] for j, k in enumerate("fdo")}
    some = lambda k: rng.sample(ids[k], rng.choice([0, 1, 1, 1, 1, 1, 2])) + (rng.sample(ids[rng.choice("fdo")], 1) if rng.random() < 0.3 else [])
    for n in codes:
        things.append([n, "c", some("f")])
    for k, n in (("f", "d"), ("d", "o"), ("o", "o")):
        things += [[i, k, some(n)] for i in ids[k]]
    return {"things": things, "clock": jnum(clock(rng)), "text": T(rng.choice(["", "x = 1\n", "\ty\n", "é"]))}


def outer_real(w, c, codes):
    objs = dict(codes)

    class Thing:
        def __init__(self, n):
            self.n = n

        @property
        def __bases__(self):
            if not w.bool(["bases", self.n]):
                raise AttributeError
            return ()

        @property
        def __name__(self):
            return w.val(["name", self.n], f"C{self.n}")
    for n, k, _ in c["things"]:
        if k != "c":
            objs[n] = {"f": lambda: types.FunctionType((lambda: 0).__code__, {}), "d": dict, "o": lambda: Thing(n)}[k]()
    refs = {n: r for n, _, r in c["things"]}

    def referrers(*a):
        x, = a
        n = next(n for n, y in objs.items() if y is x)
        return w.val(["refs", n], [objs[r] for r in refs[n]])

    def getline(f, n):
        return w.val(["getline", T(f), n], text(c["text"]))
    return dict(gc=NS(get_referrers=referrers), linecache=NS(getline=getline), _time=lambda: w.val(["clock"], num(c["clock"])))


def frame(rng, code=None):
    g = rng.random()
    return {"code": rng.randint(0, 2) if code is None else code, "file": T(name(rng) if rng.random() < 0.6 else rng.choice(FILES)), "name": T(rng.choice(["f", "<module>", "", "é", "%s"])),
            "line": rng.choice([1, 2, 10, 0, -1, 10 ** 20] + ([rng.choice(HUGE)] if rng.random() < 0.1 else [])),
            "gfile": None if g < 0.1 else rng.choice([0, 5, -1]) if g < 0.2 else ["t", T(name(rng) if g < 0.6 else rng.choice(["/a/b.py", "x/c.py", "b.py", "/usr/lib/d.py", ""]))]}


def frame_real(codes, f, back=None):
    code = codes.setdefault(f["code"], Code(f["code"], text(f["file"]), text(f["name"])))
    g = f["gfile"]
    return NS(f_code=code, f_lineno=f["line"], f_back=back, f_globals={} if g is None else {"__file__": text(g[1]) if isinstance(g, list) else g})


def cache(rng):
    return [] if rng.random() < 0.6 else [[n, rng.choice([None, T("K"), T("")])] for n in rng.sample([0, 1, 2], rng.randint(1, 2))]


def cache_of(t, codes):
    return [[k.n, None if v is None else T(v)] for k, v in t._caller_cache.items()]


def set_cache(t, codes, c):
    t._caller_cache = {codes.setdefault(n, Code(n, "?", "?")): None if v is None else text(v) for n, v in c}


def why(rng, w):
    return T(rng.choice([w] * 6 + ["return", "line", "call", "exception", ""]))


def function_case(rng):
    f = frame(rng)
    c = script(rng, {"fn": "function", "frame": f, "cache": cache(rng), **outer(rng, [0, 1, 2])})

    def go():
        w, codes, t = World(c), {}, trace.Trace()
        fr = frame_real(codes, f)
        set_cache(t, codes, c["cache"])
        with Patched(w, **outer_real(w, c, codes)):
            r = res(lambda: t.file_module_function_of(fr), pfn)
        return [r, cache_of(t, codes), w.log]
    return c, go


def track_case(rng):
    f = frame(rng)
    b = None if rng.random() < 0.15 else frame(rng)
    if b and b["code"] == f["code"]:
        b["file"], b["name"] = f["file"], f["name"]
    cs = table(rng, jpair)
    c = script(rng, {"fn": "track", "frame": f, "back": b, "why": why(rng, "call"), "callers": cs, "cache": cache(rng), **outer(rng, [0, 1, 2])}, 14)

    def go():
        w, codes, t = World(c), {}, trace.Trace(countcallers=1)
        t._callers = d = dic(cs, rpair)
        fr = frame_real(codes, f, b and frame_real(codes, b))
        set_cache(t, codes, c["cache"])
        with Patched(w, **outer_real(w, c, codes)):
            r = res(lambda: t.globaltrace(fr, text(c["why"]), None))
        assert t._callers is d and not t._calledfuncs and not t.counts
        return [r, undic(d, ppair), cache_of(t, codes), w.log]
    return c, go


def countfuncs_case(rng):
    f = frame(rng)
    cs = table(rng, jfn)
    if f["file"] and rng.random() < 0.3:
        f["file"], f["name"] = T("a.py"), T("f")
    c = script(rng, {"fn": "countfuncs", "frame": f, "why": why(rng, "call"), "called": cs, "cache": cache(rng), **outer(rng, [0, 1, 2])})

    def go():
        w, codes, t = World(c), {}, trace.Trace(countfuncs=1)
        t._calledfuncs = d = dic(cs, rfn)
        fr = frame_real(codes, f)
        set_cache(t, codes, c["cache"])
        with Patched(w, **outer_real(w, c, codes)):
            r = res(lambda: t.globaltrace(fr, text(c["why"]), None))
        assert t._calledfuncs is d and not t._callers and not t.counts
        return [r, undic(d, pfn), cache_of(t, codes), w.log]
    return c, go


def hook_case(rng):
    f, t = frame(rng), tracer(rng)
    which = rng.choice(["globaltrace_lt", "localtrace_trace", "localtrace_trace_and_count"])
    if rng.random() < 0.3 and t["counts"]:
        f["file"], f["line"] = t["counts"][0][0]
    c = script(rng, {"fn": "hook", "which": which, "tracer": t, "frame": f, "why": why(rng, "call" if which == "globaltrace_lt" else "line"), **outer(rng, [])})

    def go():
        w, codes = World(c), {}
        x = tracer_real(w, t)
        fr = frame_real(codes, f)
        before = dict(vars(x))

        def out(r):
            assert r is None or r == x.localtrace
            return r and "loc"
        with Patched(w, **outer_real(w, c, codes)):
            r = res(lambda: getattr(x, which)(fr, text(c["why"]), None), out)
        assert all(vars(x)[k] is v for k, v in before.items()) and vars(x).keys() == before.keys()
        assert undic(x._calledfuncs, pfn) == t["called"] and undic(x._callers, ppair) == t["callers"]
        i = x.ignore
        return [r, [sorted(T(m) for m in i._mods), [T(d) for d in i._dirs], undic(i._ignore, T)], undic(x.counts, pkey), w.log]
    return c, go


def tree(c):
    return [[n for _, n in dis.findlinestarts(c)], [tree(k) if inspect.iscode(k) else None for k in c.co_consts]]


def make(rng, d):
    table = b""
    for _ in range(rng.choice([1, 2, 4])):
        kind = rng.choice([13, 13, 15])  # 13: a line without columns, whose change is a signed varint; 15: no line
        table += bytes([0x80 | kind << 3 | rng.randint(0, 7)]) + (bytes([rng.choice([0, 2, 3, 4, 8])]) if kind == 13 else b"")
    f = (lambda: 0).__code__
    return f.replace(co_linetable=table, co_code=f.co_code[:2] * 40, co_firstlineno=rng.randint(1, 6),
                     co_consts=tuple(make(rng, d - 1) if d and rng.random() < 0.5 else rng.choice([None, 1, "x"]) for _ in range(rng.choice([0, 1, 3]))))


def files(rng, n):
    toks, line = [], 1
    for _ in range(rng.randint(0, 6)):
        end = line + rng.choice([0, 0, 1, 3])
        toks.append([rng.choice([3, 3, 3, 5, 5, 4, 1, 61]), line, end])
        line = end + rng.choice([0, 1])
    code = compile("def f():\n  'doc'\n  return [x\n for x in y]\nclass A:\n  z = 1", "p", "exec") if rng.random() < 0.2 else make(rng, 2)
    c = {"tokens": toks, "stop": 9 if rng.random() < 0.1 else None, "reprs": reprs(n), "text": T(rng.choice(["", "x = 1", "é"])), "enc": T(rng.choice(["utf-8", "latin-1"])), "code": tree(code)}
    return c, code


def files_real(w, c, code):
    def op(n, mode="r", encoding=None):
        assert mode in ("r", "w")
        w.val([{"r": "open", "w": "create"}[mode], T(n), None if encoding is None else T(encoding)])
        return File(w)

    def source(n):
        w.val(["source", T(n)])
        return File(w, text=text(c["text"]), encoding=text(c["enc"]))

    def tokens(readline):
        assert isinstance(readline.__self__, File)
        w.log.append(["tokens"])

        def g():
            for t, a, b in c["tokens"]:
                yield t, "''", (a, 0), (b, 5), "''"
            if c["stop"] is not None:
                raise exc(w, c["stop"])
        return g()

    def comp(p, n, mode):
        assert mode == "exec"
        return w.val(["compile", T(p), T(n)], code)
    return dict(open=op, tokenize=NS(open=source, generate_tokens=tokens), compile=comp, sys=stderr(w))


def strings_case(rng):
    n = name(rng)
    c, code = files(rng, n)
    script(rng, c).update(fn="strings", name=T(n), encoding=rng.choice([None, T("utf-8")]))

    def go():
        w = World(c)
        with Patched(w, **files_real(w, c, code)):
            return [res(lambda: trace._find_strings(n, *([] if c["encoding"] is None else [text(c["encoding"])])), lambda d: [[k, v] for k, v in d.items()]), w.log]
    return c, go


def exec_case(rng):
    n = name(rng)
    c, code = files(rng, n)
    script(rng, c).update(fn="exec", name=T(n))

    def go():
        w = World(c)
        with Patched(w, **files_real(w, c, code)):
            return [res(lambda: trace._find_executable_linenos(n), lambda d: [[k, v] for k, v in d.items()]), w.log]
    return c, go


def file_case(rng):
    n = name(rng)
    c, code = files(rng, n)
    lines = [rng.choice(["x = 1\n", "\tif a:\n", "", "a\tb\r\tc\n", "#pragma NO COVER\n", "y  #pragma NO COVER z", "# pragma NO COVER\n", "é\t\n", "\f\tz\n"]) for _ in range(rng.randint(0, 6))]
    hit = [[k, number(rng)] for k in rng.sample(range(-1, 9), rng.randint(0, 4))]
    tab = [[k, rng.choice([0, 1])] for k in rng.sample([None, *range(9)], rng.randint(0, 6))]
    script(rng, c, 12).update(fn="file", name=T(n), lines=[T(l) for l in lines], lnotab=tab, hit=hit, encoding=rng.choice([None, T("utf-8")]))

    def go():
        w = World(c)
        a = [] if c["encoding"] is None else [text(c["encoding"])]
        with Patched(w, **files_real(w, c, code)):
            return [res(lambda: trace.CoverageResults().write_results_file(n, lines, dict(tab), dict(hit), *a), list), w.log]
    return c, go


def write_case(rng):
    counts = table(rng, jkey, rng.choice([0, 1, 3, 6]))
    c = script(rng, {"fn": "write", "counts": counts, "called": table(rng, jfn, rng.choice([0, 1, 5])), "callers": table(rng, jpair, rng.choice([0, 1, 6])), "outfile": ob(rng), "path": [item(rng) for _ in range(rng.randint(0, 3))],
                     "extra": [rng.choice([0, 3, 7, 1000, 1000000, 3]) for _ in range(rng.randint(0, 3))]}, 40)
    for k in ("show_missing", "summary", "ignore_missing_files"):
        if rng.random() < 0.6:
            c[k] = ob(rng)
    if rng.random() < 0.5:
        c["coverdir"] = rng.choice([None, T("/out"), T("out/"), T("")])

    def go():
        w = World(c)

        class Results(trace.CoverageResults):
            def write_results_file(self, path, lines, lnotab, lines_hit, encoding=None):
                n, m = len(lines_hit), len(path) % (len(c["extra"]) + 1)
                return w.val(["file", T(path), [T(l) for l in lines], undic(lnotab, int), undic(lines_hit, int), T(encoding)], (n, c["extra"][m] if m < len(c["extra"]) else n))
        s = Results(dic(counts, rkey), dic(c["called"], rfn), callers=dic(c["callers"], rpair))
        s.outfile = real(w, c["outfile"])

        def op(n, mode):
            w.val(["openRead", T(n)] if mode == "rb" else {"wb": ["openWrite", shown(n)]}[mode])
            return File(w)

        def detect(readline):
            assert isinstance(readline.__self__, File)
            return w.val(["detect"], ("utf-9", []))

        def dump(x, f, p):
            assert isinstance(f, File) and p == 1 and x[0] is s.counts and x[1] is s.calledfuncs and x[2] is s.callers and len(x) == 3
            w.val(["dump", undic(x[0], pkey), undic(x[1], pfn), undic(x[2], ppair)])

        def makedirs(d, exist_ok=False):
            w.val(["makedirs", T(d), exist_ok])
        path = NS(**vars(posixpath))
        path.isfile = lambda n: w.bool(["isfile", T(n)])
        path.abspath = lambda n: w.val(["abspath", T(n)], n if n.startswith("/") else "/cwd/" + n)
        kw = {k: real(w, c[k]) for k in ("show_missing", "summary", "ignore_missing_files") if k in c}
        if "coverdir" in c:
            kw["coverdir"] = c["coverdir"] and text(c["coverdir"]) if c["coverdir"] != [] else ""
        m = dict(open=op, os=NS(path=path, sep="/", altsep=None, makedirs=makedirs), sys=stderr(w, path=items(c["path"])), pickle=NS(dump=dump), tokenize=NS(detect_encoding=detect),
                 linecache=NS(getlines=lambda n: w.val(["getlines", T(n)], [n, "x"])), _find_executable_linenos=lambda n: w.val(["lnotab", T(n)], {len(n): 1}))
        with Patched(w, **m):
            r = res(lambda: s.write_results(**kw))
        assert undic(s.counts, pkey) == counts and undic(s.calledfuncs, pfn) == c["called"] and undic(s.callers, ppair) == c["callers"]
        return [r, w.log]
    return c, go


FLAGS = ["-c", "--count", "-t", "--trace", "-l", "--listfuncs", "-T", "--trackcalls", "-r", "--report", "-R", "--no-report", "-m", "--missing", "-s", "--summary", "-g", "--timing", "--module"]
VALUED = ["-f", "--file", "-C", "--coverdir", "--ignore-module", "--ignore-dir"]
VALUES = ["a", "", "a,b", " a , b,,c.d ", "/x//y:$prefix/lib:~/z", "$exec_prefix/$prefix$prefix", "~", "$HOME:.", "a:b:", "\u2003m\x1f", "counts", "--", "-x", "-1", "a b", "é", "..", "$prefi$prefix"]


def command(rng):
    args = []
    if rng.random() < 0.6:  # one that is accepted
        args = rng.choice([["-c"], ["-t"], ["-ct"], ["-l"], ["-T"], ["--count", "-s"], ["-r", "-f", "counts"], ["-rsm", "--file=x"], ["-lT"]]) + rng.choice([[], [], ["-R"] if rng.random() < 0.3 else [], ["-m"], ["-g"], ["--module"], ["-C", "dir"], ["-f", "a"]])
        for _ in range(rng.choice([0, 0, 1, 2])):
            args += [rng.choice(["--ignore-module", "--ignore-dir"]), rng.choice([v for v in VALUES if v[:1] != "-"])]
        return args + ["-", "p.py", "d/p.py", "/d/e/p.py", "", "m.n", "é.py"][rng.randint(0, 6):][:1] + [rng.choice(["x", "-c", "--report", "-z", "--", "-f", "", "--re", "-1"]) for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    for _ in range(rng.choice([1, 1, 2, 2, 3, 4])):
        r = rng.random()
        if r < 0.55:
            args.append(rng.choice(["-c", "-t", "-l", "-T"] * 3 + FLAGS))
        elif r < 0.6:
            args.append(rng.choice(["--cou", "--re", "--no", "--t", "--ignore", "--mod", "--file", "-ct", "-cts", "-cR", "-lTfx", "-fx", "-f", "-C", "--version", "-h", "--help", "-V", "--nope", "--count=1", "-", "--sum", "-5"]))
        else:
            o, v = rng.choice(VALUED), rng.choice(VALUES)
            args += [f"{o}={v}"] if rng.random() < 0.4 and o.startswith("--") else [o + v] if rng.random() < 0.2 and v else [o, v]
    if rng.random() < 0.8:
        args.append(rng.choice(["p.py", "d/p.py", "/d/e/p.py", "", "m.n", "--", "é.py"]))
        args += [rng.choice(["x", "-c", "--report", "-z", "--", "-f", "", "--re", "-1"]) for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    return args


def main_case(rng):
    args = command(rng)
    zero = rng.choice(["p.py", "é'", ""])
    pick = lambda: [[T(v), T(rng.choice(["/home/u", "", "q$prefix", "$exec_prefixx"]))] for v in rng.sample(["~", "$HOME", "a", ".", "~/z"], 2)]
    c = script(rng, {"fn": "main", "args": [T(a) for a in args], "vars": pick(), "user": pick(), "lib": T(rng.choice(["/usr/lib", "$exec_prefix", ""])), "exec": T(rng.choice(["/usr/lib64", "$prefix", ""])),
                     "zero": T(repr(zero)), "filename": T(rng.choice(["/m.py", ""])), "parent": T(rng.choice(["", "pkg"]))}, 12)

    def go():
        w = World(c)

        class Parser:
            def error(self, m):
                w.val(["error", T(m)])
                raise SystemExit(2)

            def print_help(self, file=None):
                w.val(["help"])

            def _print_message(self, m, file=None):
                assert file is sys.stdout and m.endswith("\n")
                w.val(["text", T(m[:-1])])

        class Results:
            def __init__(self, n):
                self.n = n

            def write_results(self, *a):
                m, s, d = a
                w.val(["write", self.n, m, s, None if d is None else T(d)])

        def coverage(infile, outfile):
            return w.val(["coverage", T(infile), T(outfile)], Results(1))
        opt = lambda t: None if t is None else T(t)

        def tracer(a, b, countfuncs, countcallers, ignoremods, ignoredirs, infile, outfile, timing):
            return w.val(["tracer", a, b, countfuncs, countcallers, [T(m) for m in ignoremods], [T(d) for d in ignoredirs], opt(infile), opt(outfile), timing],
                         NS(runctx=runctx, results=lambda: w.val(["results", 2], Results(3))))
        code, loader = NS(co_filename=text(c["filename"]), n=7), NS(n=8)
        spec = NS(parent=text(c["parent"]), loader=loader, n=9)

        def runctx(k, g, l):
            assert g is l
            w.val(["runctx", 2, k.n, [[T(a), ["t", T(b)] if isinstance(b, str) else ["o", b.n] if b is not None else None] for a, b in g.items()]])

        class First:
            def __getitem__(self, i):
                assert i == 0
                return w.val(["argv0"], zero)

        class Path:
            def __setitem__(self, i, d):
                assert i == 0
                w.val(["path0", T(d)])

        class Sys:
            path = Path()

            @property
            def argv(self):
                return First()

            @argv.setter
            def argv(self, l):
                assert type(l) is list
                w.log.append(["argv", [T(a) for a in l]])

            def exit(self, t):
                raise SystemExit(t)
        path = NS(**vars(posixpath))
        table = lambda k: {text(a): text(b) for a, b in c[k]}
        path.expandvars = lambda t: w.val(["vars", T(t)], table("vars").get(t, t))
        path.expanduser = lambda t: w.val(["user", T(t)], table("user").get(t, t))

        def compiled(s, n, mode):
            assert s == "source" and mode == "exec"
            return w.val(["compile", T(n)], NS(n=6))
        import runpy
        P = argparse.ArgumentParser
        old = [vars(P)[k] for k in ("error", "print_help", "_print_message")], sys.argv, runpy._get_module_details
        P.error, P.print_help, P._print_message = Parser.error, Parser.print_help, Parser._print_message
        sys.argv = ["trace.py", *args]
        runpy._get_module_details = lambda n: w.val(["details", T(n)], (n, spec, code))
        run = trace.main
        try:
            with Patched(w, os=NS(path=path, pathsep=":", sep="/"), sys=Sys(), sysconfig=NS(get_path=lambda n: w.val(["path", T(n)], text(c["lib" if n == "stdlib" else "exec"]))), CoverageResults=coverage, Trace=tracer,
                         io=NS(open_code=lambda n: w.val(["open_code", T(n)], File(w, text="source"))), compile=compiled):
                return [res(run), w.log]
        finally:
            (P.error, P.print_help, P._print_message), sys.argv, runpy._get_module_details = old
    return c, go


KINDS = [modname_case, full_case, ignoreinit_case, covinit_case, results_case, init_case, init_case, function_case, track_case, countfuncs_case, hook_case, hook_case, hook_case, strings_case, exec_case, file_case, write_case, write_case, write_case] + [main_case] * 4


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    kinds = [rng.choice(KINDS) for _ in range(a.cases)]
    cases = [k(rng) for k in kinds]
    bad, by = 0, {}
    with wide():
        answers = list(common.run_lean([{"mod": "corelibs", **c, "fn": "trace." + c["fn"]} for c, _ in cases]))
    for k, (c, go), lo in zip(kinds, cases, answers):
        py = fix(go())
        le = lo.get("ok", lo)
        t = by.setdefault(k.__name__, [0, 0, 0])
        t[0] += 1
        t[1] += py == le
        t[2] += py[0][0] != "ok"
        if py != le:
            bad += 1
            if bad <= 4:
                with wide():
                    print("MISMATCH", json.dumps(c)[:1500], "\n PY", json.dumps(py)[:1500], "\n LE", json.dumps(le)[:1500], file=sys.stderr)
    print(", ".join(f"{k} {v[1]}/{v[0]} ({v[2]} raise)" for k, v in sorted(by.items())))
    print(f"python {sys.version.split()[0]}: {a.cases - bad}/{a.cases} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
