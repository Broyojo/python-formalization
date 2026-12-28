"""Difftest of Modules/_lsprof.c against lean/PyLean/CoreLibs/LsprofMod/Model.lean.

A case is a sequence of calls on one real _lsprof.Profiler: the constructor (again too), the callbacks that sys.monitoring calls, called directly
with code objects of our own and real builtins and method descriptors, enable, disable, clear, getstats. The timer is an object of ours: each call of
it answers an int, a float, an object with __index__ or __float__, another object or raises, and may call the profiler itself; so may
sys.unraisablehook. sys.monitoring is an object that writes down its calls and may raise, or is gone. Compared: each answer or exception (getstats sorted,
floats by their bits) and the log of all that was called; a getstats() inside a timer too, without its times. Without a timer the times are the clock's and are left out. "nomem" is a call of the
profiler during which the first allocation fails (_testcapi.set_nomemory); it is left out where _testcapi is missing.

In half of the cases the profiler is destroyed at the end, often while it is enabled: what sys.setprofile had is gone then, which an audit hook writes down
and may refuse, and no timer is called. The names, fields and docs of the three types, of the module and its attributes are compared once.

Run: python3 difftest/corelibs_lsprof.py --cases 20000 --seed 1
"""

import _lsprof
import argparse
import codecs
import gc
import weakref
import json
import math
import random
import struct
import sys
import types

import common
from corelibs_pstats import T, fix, wide

try:
    from _testcapi import remove_mem_hooks, set_nomemory
except ImportError:
    set_nomemory = None

bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
unbits = lambda n: struct.unpack("<d", struct.pack("<Q", n))[0]
text = lambda t: "".join(map(chr, t))


class Told(Exception):
    pass


def told(n):
    e = Told(n)
    e.eid = n
    return e


class Code:
    __slots__ = ("n",)

    def __init__(self, n):
        self.n = n


CODES = [Code(n) for n in range(6)]


# ---- builtins: what is called, its first argument, and what the model is told of it: [method definition, name, self, module]

class BadRepr:
    def __repr__(self):
        raise told(0)


class Shown:
    def __repr__(self):
        return "shown é\U0001f600"


class L1(list):
    append = BadRepr()


class L2(list):
    append = Shown()


class L3(list):
    pass


def bare():
    m = types.ModuleType("x")
    del m.__dict__["__name__"]
    return m


def function():
    pass


MISSING = []  # a list, so that list.append could be bound to it: the profiler that has it as its "missing" does not, one whose constructor failed does
APPEND = "<method 'append' of 'list' objects>"
LEN = [101, T("len"), [], ["s", T("builtins")]]
SQRT = [102, T("sqrt"), [], ["s", T("math")]]


def app(shown):
    return [103, T("append"), [shown if shown is None else T(shown)], []]


MODULES = [("m", ["s", T("m")]), ("builtins", ["s", T("builtins")]), ("", ["s", []]), ("é%s", ["s", T("é%s")]), (None, ["o"]), (5, ["o"]), (types.ModuleType("mod"), ["m", T("mod")]), (types.ModuleType("builtins"), ["m", T("builtins")]),
           (bare(), ["e"])]
KEEP = object()
STRICT, IGNORE = codecs.lookup_error("strict"), codecs.lookup_error("ignore")  # m_self is NULL


def callables(rng):
    """(the object, its first argument, the __module__ to give it, the model's callable, the model's argument: 0 is MISSING)"""
    r = rng.randrange(15)
    arg, narg = rng.choice([(MISSING, 0), (5, 1)])
    if r == 0:
        return len, arg, KEEP, ["c", LEN], narg
    if r == 1:
        return math.sqrt, arg, KEEP, ["c", SQRT], narg
    if r == 2:
        return [].append, arg, KEEP, ["c", app(APPEND)], narg
    if r == 3:
        c, s = rng.choice([(L1, None), (L2, "shown é\U0001f600"), (L3, APPEND)])
        return list.append.__get__(c()), arg, KEEP, ["c", app(s)], narg
    if r == 4:
        return list.append, MISSING, KEEP, ["d", app(APPEND)], 0
    if r == 5:
        c, s = rng.choice([(L1, None), (L2, "shown é\U0001f600"), (L3, APPEND), (list, APPEND)])
        return list.append, c(), KEEP, ["d", app(s)], 1
    if r == 6:
        return list.append, 5, KEEP, ["d", None], 1
    if r == 7:
        return function, arg, KEEP, ["o"], narg
    if r == 8:
        return list.__len__, [], KEEP, ["o"], 1  # a slot wrapper is no method descriptor
    if r == 9:
        return dict.__dict__["fromkeys"], dict, KEEP, ["o"], 1  # nor is a class method's
    if r == 10:
        return dict.fromkeys, arg, KEEP, ["c", [104, T("fromkeys"), [], []]], narg
    m, j = rng.choice(MODULES)
    if r == 11:  # a builtin without self
        return STRICT, arg, m, ["c", [105, T("strict_errors"), None, j]], narg
    if r == 12:
        return IGNORE, arg, KEEP, ["c", [106, T("ignore_errors"), None, []]], narg
    if r == 13:  # a static method: __self__ says None, but the m_self of it is the type, and type has no maketrans
        return str.maketrans, arg, m, ["c", [107, T("maketrans"), [], j]], narg
    return math.sqrt, arg, m, ["c", [102, T("sqrt"), [], j]], narg


# ---- cases

BIG = [2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1, 2 ** 64, 10 ** 30, 9223372036, 9223372037, -9223372036, -9223372037, 2 ** 53 + 1, 2 ** 62, 10 ** 4400]
FLOATS = [0.0, -0.0, 1.5, 0.1, -0.1, 1e-9, 1e-10, -1e-10, 0.9999999999, 9223372036.854775, 9223372036.854776, 9223372036.854774, -9223372036.854776, -9223372036.854778, 1e300, float("inf"), float("-inf"), float("nan"), 5e-324, 123.456789012345]


def answer(rng):
    r = rng.random()
    if r < 0.45:
        return ["i", rng.randint(-5, 1000) if rng.random() < 0.85 else rng.choice(BIG)]
    if r < 0.65:
        return ["f", bits(rng.choice(FLOATS) if rng.random() < 0.5 else rng.uniform(-10, 1000))]
    if r < 0.75:
        return ["x", rng.randint(-5, 100) if rng.random() < 0.7 else rng.choice(BIG)]
    if r < 0.8:
        return rng.choice([["xe", rng.randint(1, 9)], ["xt", [T("OverflowError"), T("mine")]], ["xt", [T("ValueError"), T("mine")]]])
    if r < 0.88:
        return ["l", T(rng.choice(["Li", "L" * 60, "é" * 30, "L" * 250, "é" * 101])), bits(rng.choice(FLOATS))]
    if r < 0.91:
        return ["le", T("Li"), rng.randint(1, 9)]
    if r < 0.95:
        return ["o", T(rng.choice(["NoneType", "str", "O", "O" * 49 + "é", "O" * 50, "O" * 51, "O" * 199 + "é", "\U0001f600" * 60, "O" * 201]))]
    return ["e", rng.randint(1, 9)]


def op(rng, inner=False, live=()):
    k = rng.choice(["start"] * 8 + ["throw"] + ["return"] * 7 + ["ccall"] * 5 + ["creturn"] * 4 + ["getstats"] * 2 + (["enable", "disable", "clear", "init"] * (3 if inner else 1)) + ([] if inner else ["disable", "lose", "find"] + ["nomem"] * (set_nomemory is not None)))
    o = {"op": k}
    if k in ("start", "throw", "return"):
        o["code"] = rng.randrange(6) if rng.random() < 0.4 else rng.randrange(3)
        if k == "return" and live and rng.random() < 0.7:
            o["code"] = live[-1]
    elif k in ("ccall", "creturn"):
        o["real"] = callables(rng)
        o["f"], o["arg"] = o["real"][3:]
    elif k == "enable":
        o["args"] = [] if rng.random() < 0.4 else [rng.random() < 0.7, rng.random() < 0.7]
    elif k == "init":
        o["args"] = init(rng) if rng.random() < 0.9 else []
    return o


def init(rng, times=False):
    unit = rng.choice([0.0, 0.0, 1.0, 1e-3, 1e-9, 2.5, -1.0, -0.0, 5e-324, float("nan"), float("inf"), 1e300])
    return [rng.choice([1, 1, 2] + [None] * (not times)), bits(unit), rng.random() < 0.8, rng.random() < 0.8]


def case(rng):
    times = rng.random() < 0.85
    ops = [{"op": "init", "args": init(rng, times) if times or rng.random() < 0.7 else []}]
    live = []
    for _ in range(rng.choice([2, 5, 10, 20, 40])):
        o = op(rng, live=live)
        if o["op"] == "init" and times and (not o["args"] or o["args"][0] is None):
            o["args"] = init(rng, True)
        if o["op"] in ("start", "throw"):
            live.append(o["code"])
        elif o["op"] == "return" and live:
            live.pop()
        ops.append(o)
        if o["op"] == "ccall" and rng.random() < 0.7:
            ops.append({**o, "op": "creturn"})
        if rng.random() < 0.1:
            ops.append({"op": "getstats"})
    ends = rng.random() < 0.5
    if ends and rng.random() < 0.8:
        ops += [{"op": "find"}, {"op": "enable", "args": []}] * (rng.random() < 0.7) + [{"op": "start", "code": rng.randrange(3)} for _ in range(rng.choice([0, 0, 1, 3]))]
    else:
        ops += [{"op": "find"}, {"op": "disable"}, {"op": "getstats"}]
    ints = rng.random() < 0.5
    answers = []
    t = 0
    for _ in range(rng.choice([0, 30, 80])):
        if ints and rng.random() < 0.95:
            t += rng.randint(0, 50)
            a = ["i", t]
        else:
            a = answer(rng)
        some = lambda q: [op(rng, True) for _ in range(rng.randint(1, 3))] if rng.random() < q else []
        answers.append([a, some(0.08), some(0.2)])
    script = [None] * (rng.choice([0, 5, 14, 20, 40]) if rng.random() < 0.6 else rng.randint(20, 40))
    if rng.random() < 0.4:
        script += [rng.randint(1, 9)] + [None] * rng.randint(0, 20) + [rng.choice([None, 3])]
    c = {"times": times, "ops": ops, "answers": answers, "script": script}
    if ends:
        c["end"] = rng.choice([None, None, 4])
    return c


# ---- CPython

def make(a):
    k, v = a[0], a[-1]

    def boom():
        raise told(v)
    if k == "e":
        boom()
    if k == "i":
        return v
    if k == "f":
        return unbits(v)
    if k == "x":
        return type("X", (), {"__index__": lambda self: v, "__float__": lambda self: 77.0})()
    if k == "xe":
        return type("X", (), {"__index__": lambda self: boom()})()
    if k == "xt":
        def fail(self):
            raise {"OverflowError": OverflowError, "ValueError": ValueError}[text(v[0])](text(v[1]))
        return type("X", (), {"__index__": fail})()
    if k == "l":
        return type(text(a[1]), (), {"__float__": lambda self: unbits(v)})()
    if k == "le":
        return type(text(a[1]), (), {"__float__": lambda self: boom()})()
    name = text(v)
    return None if name == "NoneType" else "7" if name == "str" else type(name, (), {})()


def pexc(e):
    if isinstance(e, Told):
        return ["ext", e.eid]
    assert type(e) in (TypeError, OverflowError, ValueError, RuntimeError, MemoryError), e
    return [type(e).__name__, T(str(e))]


class Monitoring:
    def __init__(self, run):
        self._run = run

    def use_tool_id(self, tool, name):
        self._run.step(["use", tool, T(name)])

    def register_callback(self, tool, event, f):
        assert f is None or f.__self__ is self._run.p
        self._run.step(["register", tool, event, None if f is None else T(f.__name__)])

    def set_events(self, tool, events):
        self._run.step(["set", tool, events])

    def free_tool_id(self, tool):
        self._run.step(["free", tool])

    @property
    def MISSING(self):
        self._run.step(["MISSING"])
        return MISSING


class Timer:
    def __init__(self, run, n):
        self.run, self.n = run, n

    def __repr__(self):
        return f"<T{self.n}>"

    def __call__(self):
        run = self.run
        run.log.append(["timer", self.n])
        if not run.answers:
            run.hook = []
            return 0
        a, ops, run.hook = run.answers.pop(0)
        run.inner(ops)
        return make(a)


def row(times, e):
    code, n, recs, tt, it, *rest = e
    code = ["t", T(code)] if type(code) is str else ["c", code.n]
    t = (lambda x: "nan" if x != x else bits(x)) if times else (lambda x: None)
    assert type(n) is type(recs) is int and type(tt) is type(it) is float
    r = [code, n, recs, t(tt), t(it)]
    if rest:
        assert rest[0] is None or type(rest[0]) is list
        r.append(None if rest[0] is None else rows(times, rest[0]))
    return r


def rows(times, l):
    return sorted((row(times, e) for e in l), key=lambda j: json.dumps(j, separators=(",", ":")))


ARMED = []  # the run whose profiler is being destroyed


def audit(event, args):
    if ARMED and event == "sys.setprofile":
        ARMED[0].refuse()


def noprofile(*a):
    pass


class Run:
    def __init__(self, c):
        self.c, self.log, self.script, self.answers, self.hook = c, [], list(c["script"]), list(c["answers"]), []
        self.timers = {n: Timer(self, n) for n in (1, 2)}
        run = self

        class P(_lsprof.Profiler):
            def __getattribute__(self, name):
                if run.attrs and name.startswith("_") and name.endswith("_callback"):
                    run.step(["attr", T(name)])
                return super().__getattribute__(name)
        self.attrs = False
        self.p = P.__new__(P)
        self.mon = Monitoring(self)

    def step(self, e):
        self.log.append(e)
        n = self.script.pop(0) if self.script else None
        if n is not None:
            raise told(n)

    def inner(self, ops):
        for o in ops:
            r = self.call(o, False)
            self.log.append(["inner", r])

    def refuse(self):
        self.log.append(["setprofile"])
        self.said += 1
        if self.c["end"] is not None:
            raise told(self.c["end"])

    def end(self):
        """Destroys the profiler; the thread has a profile function."""
        n, enabled = weakref.ref(self.p), None
        gc.collect(0)
        self.said = 0
        sys.setprofile(noprofile)
        ARMED.append(self)
        try:
            self.p = None
        finally:
            ARMED.clear()
            left = sys.getprofile()
            sys.setprofile(None)
        assert n() is None
        assert self.said <= 1 and left is (None if self.said and self.c["end"] is None else noprofile), (left, self.said)

    def unraisable(self, u):
        if u.err_msg == "Exception ignored while destroying _lsprof profiler":
            assert u.object is None
            self.log.append(["destroying", pexc(u.exc_value)])
            return
        t = [t for t in self.timers.values() if u.err_msg == f"Exception ignored while calling _lsprof timer {t!r}"]
        assert len(t) == 1 and u.object is None, u
        self.log.append(["unraisable", t[0].n, pexc(u.exc_value)])
        self.inner(self.hook)

    def call(self, o, times):
        p, k = self.p, o["op"]
        try:
            if k == "start":
                r = p._pystart_callback(CODES[o["code"]], 0)
            elif k == "throw":
                r = p._pythrow_callback(CODES[o["code"]], 0, None)
            elif k == "return":
                r = p._pyreturn_callback(CODES[o["code"]], 0, None)
            elif k in ("ccall", "creturn"):
                f, arg, module = o["real"][:3]
                g = p._ccall_callback if k == "ccall" else p._creturn_callback
                old = f.__module__ if module is not KEEP else None
                if module is not KEEP:
                    f.__module__ = module
                try:
                    r = g(CODES[0], 0, f, arg)
                finally:
                    if module is not KEEP:
                        f.__module__ = old
            elif k == "getstats":
                l = p.getstats()
                assert type(l) is list
                return ["ok", rows(times, l)]
            elif k == "enable":
                self.attrs = True
                r = p.enable(*o["args"])
            elif k == "disable":
                r = p.disable()
            elif k == "clear":
                r = p.clear()
            elif k == "init":
                a = o["args"]
                kw = {} if not a else dict(timeunit=unbits(a[1]), subcalls=a[2], builtins=a[3])
                if a and a[0] is not None:
                    kw["timer"] = self.timers[a[0]]
                r = p.__init__(**kw)
            elif k == "lose":
                sys.__dict__.pop("monitoring", None)
                return None
            elif k == "find":
                sys.monitoring = self.mon
                return None
            else:
                self.nomem()
                return None
            assert r is None
            return ["ok", None]
        except Exception as e:
            return pexc(e)
        finally:
            self.attrs = False

    def nomem(self):
        f, c, p = _lsprof.Profiler._pystart_callback, Code(-1), self.p
        set_nomemory(0, 1)
        try:
            f(p, c, 0)
        finally:
            remove_mem_hooks()

    def go(self):
        real, hook = sys.monitoring, sys.unraisablehook
        sys.monitoring, sys.unraisablehook = self.mon, self.unraisable
        try:
            r = [self.call(o, self.c["times"]) for o in self.c["ops"]]
            if "end" in self.c:
                self.end()
            return [r, self.log]
        finally:
            sys.monitoring, sys.unraisablehook = real, hook


def module():
    P, E, S = _lsprof.Profiler, _lsprof.profiler_entry, _lsprof.profiler_subentry
    names = [n for n in vars(_lsprof) if not n.startswith("__")]
    assert names == ["Profiler", "profiler_entry", "profiler_subentry"], names  # in the order in which they were added
    assert (P.__module__, E.__module__, S.__module__) == ("_lsprof",) * 3
    full = lambda t: T(f"{t.__module__}.{t.__qualname__}")
    methods = [n for n, v in vars(P).items() if type(v) is type(P.clear)]
    fields = lambda t: [[T(n), T(vars(t)[n].__doc__)] for n in t.__match_args__]
    assert E.n_fields == 6 and S.n_fields == 5 and E.n_unnamed_fields == S.n_unnamed_fields == 0
    flags = P.__flags__
    doc = f"Profiler{P.__text_signature__}\n--\n\n{P.__doc__}"
    seq = lambda t: [full(t), t.__doc__ and T(t.__doc__), fields(t), t.n_sequence_fields]
    return [[[full(P), T(doc), [T(n) for n in methods], bool(flags >> 10 & 1), bool(flags >> 14 & 1), bool(flags >> 8 & 1)], seq(E), seq(S)], [0, 1, 2], T(_lsprof.__name__), T(_lsprof.__doc__), [T(n) for n, v in vars(_lsprof).items() if isinstance(v, types.BuiltinFunctionType)]]


def strip(l):
    return [{k: v for k, v in o.items() if k != "real"} for o in l]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    bad, left, seen = 0, a.cases, {}
    sys.addaudithook(audit)
    want = module()
    got = list(common.run_lean([{"mod": "corelibs", "fn": "lsprof.module"}]))[0].get("ok")
    assert want == got, (want, got)
    while left > 0:
        n = min(left, 2000)
        left -= n
        cases = [case(rng) for _ in range(n)]
        sent = [{**c, "mod": "corelibs", "fn": "lsprof.calls", "ops": strip(c["ops"]), "answers": [[x, strip(y), strip(z)] for x, y, z in c["answers"]]} for c in cases]
        with wide():
            answers = list(common.run_lean(sent))
        for c, s, lo in zip(cases, sent, answers):
            py = fix(Run(c).go())
            le = lo.get("ok", lo)
            for o, r in zip(c["ops"], py[0]):
                k = o["op"] + (":" + r[0] if r else "")
                seen[k] = seen.get(k, 0) + 1
            for e in py[1]:
                seen["log " + e[0]] = seen.get("log " + e[0], 0) + 1
            if py != le:
                bad += 1
                if bad <= 3:
                    with wide():
                        if type(le) is list:
                            i = next((i for i, (x, y) in enumerate(zip(py[0], le[0])) if x != y), None)
                            j = next((j for j, (x, y) in enumerate(zip(py[1], le[1])) if x != y), 0)
                            print("MISMATCH at", i, json.dumps(s["ops"][:(i or 0) + 1])[-1500:], "\n PY", json.dumps(py[0][i] if i is not None else py[1][max(j - 3, 0):j + 2])[:1500], "\n LE", json.dumps(le[0][i] if i is not None else le[1][max(j - 3, 0):j + 2])[:1500], file=sys.stderr)
                        else:
                            print("ERROR", le, file=sys.stderr)
    print(", ".join(f"{k} {v}" for k, v in sorted(seen.items())))
    print(f"python {sys.version.split()[0]}: {a.cases - bad}/{a.cases} agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
