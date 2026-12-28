"""Difftest of Lib/profile.py (and of Lib/profiling/tracing/_utils.py, whose body is the same) against lean/PyLean/CoreLibs/ProfMod/.

The real Profile objects and methods run. The clock is a script of ints, floats or tuples, and some readings raise. Events come from frames
made up here (also ones that do not fit the stack; now and then a line of more than 4300 digits), and, for `real` cases, from `sys.setprofile` while generated Python functions run. For
run, runctx, runcall, calibrate, print_stats and dump_stats the module's `exec`, `sys.setprofile`, `open` and `marshal` are scripted and log
each call: which hook is set, the arguments of the function, what comes back (the object itself by identity). `copy` gives dicts of callers
that are objects to snapshot_stats, and compares which object is where. `script` runs a code object, as `python -m profile -s word file` does, and
sorts its stats. Compared after every call: the result, the exception with its arguments, every attribute, and the log in order.

Run: python3 difftest/corelibs_profile.py --cases 20000 --seed 1
"""

import json
import random
import sys
import warnings
from types import SimpleNamespace as NS

import common
from corelibs_pstats import BIG, LONG, E, F, N, ST, T, fix, wide

with warnings.catch_warnings():
    warnings.simplefilter("ignore")
    import profile
import pstats
import profiling.tracing as tracing
import profiling.tracing._utils as tutils

ATTR = {}


class Ext(Exception):
    pass


def ext(n):
    return SystemExit(3) if n == 6 else KeyboardInterrupt(n) if n == 5 else Ext(n)


def res(thunk):
    try:
        return ["ok", thunk()]
    except Ext as e:
        return ["ext", e.args[0]]
    except KeyboardInterrupt as e:
        return ["ext", 5]
    except SystemExit:
        return ["ext", 6]
    except KeyError as e:
        a = e.args[0]
        return ["KeyError", F(a) if isinstance(a, tuple) else T(a) if isinstance(a, str) else int(a)]
    except AssertionError as e:
        a = e.args[0]
        return ["AssertionError", T(a[0]), F(a[1]), [key(f) for f in a[2:]]]
    except (TypeError, IndexError, ValueError, ZeroDivisionError, OverflowError) as e:
        return [type(e).__name__, T(str(e))]


class Frame:
    def __init__(self, n, code):
        self.n, self.f_back = n, None
        self.f_code = NS(co_filename=code[0], co_firstlineno=code[1], co_name=code[2])


KEYS = {}


def key(f):
    if f is None:
        return 0
    if isinstance(f, profile.Profile.fake_frame):
        return 2 * f.my_id + 2
    return 2 * (f.n if isinstance(f, Frame) else KEYS[f]) + 1


COUNT = [0]
_init = profile.Profile.fake_frame.__init__


def _counted(self, code, prior):
    self.my_id = COUNT[0]
    COUNT[0] += 1
    _init(self, code, prior)


def dump(p):
    cur, c = [], p.cur
    while c is not None:
        assert type(c) is tuple and len(c) == 6
        cur.append([N(c[0]), N(c[1]), N(c[2]), F(c[3]), key(c[4])])
        c = c[5]
    d = p.dispatcher
    return [[[F(k), [v[0], v[1], N(v[2]), N(v[3]), [[F(g), n] for g, n in v[4].items()]]] for k, v in p.timings.items()], cur, T(p.cmd), T(p.c_func_name), N(p.bias), N(p.t),
            ST(p.stats) if hasattr(p, "stats") else None, {"trace_dispatch_i": "i", "trace_dispatch": "two", "trace_dispatch_l": "l"}[getattr(d, "__name__", "")]]


def number(rng, ints):
    if ints:
        return rng.choice([0, 1, 2, 3, 5, 8, 100, -4])
    return rng.choice([0.0, 0.1, 0.25, 1.5, 1e-9, 7, 2.0 ** 53, -0.5, rng.random(), rng.random() * 100])


def clock(rng, timer, n):
    ints, k, l = rng.random() < 0.4, rng.choice([2, 2, 2, 1, 3, 4, 0]), []
    bad = rng.random() < 0.15
    now = 0
    for i in range(n):
        if bad and rng.random() < 0.05:
            l.append(["x", 1 + rng.randint(0, 3)])
        elif timer == "parts":
            m = k if rng.random() < 0.99 else rng.choice([0, 1, 2, 3])
            l.append(["l", [number(rng, ints) for _ in range(m)]])
        else:
            now = now + abs(number(rng, ints)) if rng.random() < 0.95 else number(rng, ints)
            l.append(["n", now])
    return l


HOOKS = {"trace_dispatch_i": "i", "trace_dispatch": "two", "trace_dispatch_l": "l", "trace_dispatch_mac": "mac"}


class Script:
    """The clock, and the outside of the object"""

    def __init__(self, c, readings):
        self.c, self.readings, self.i, self.log, self.writes, self.p = c, readings, 0, [], 0, None
        self.inner = False

    def tick(self, name):
        self.log.append(name)
        if self.i == len(self.readings):
            raise Ext(98)
        k, v = self.readings[self.i]
        self.i += 1
        if k == "x":
            raise Ext(v)
        return tuple(v) if k == "l" else v

    def timer(self):
        return self.tick("timer")

    def cpu(self):
        return self.tick("cpu")

    def ref(self, x):
        return "self" if x is self.p else x

    def raises(self, k):
        if self.c[k] is not None:
            raise ext(self.c[k])

    def setprofile(self, f):
        # calibrate makes a profiler of its own
        assert f is None or (f.__self__ is self.p) != self.inner and f.__func__ is vars(profile.Profile)[f.__name__]
        self.log.append("off" if f is None else ["hook", HOOKS[f.__name__]])
        self.fn = f
        self.raises("off" if f is None else "on")

    def play(self):
        for e in self.c["prog"]:
            self.fire(self.fn, e)
        self.raises("progx")

    def fire(self, fn, e):
        for f, b in zip(self.frames, e["back"]):
            f.f_back = None if b is None else self.frames[b]
        fn(self.frames[e["frame"]], e["ev"], Arg(e["name"]))

    def exec(self, cmd, g, l):
        import __main__
        gi = 0 if g is __main__.__dict__ else 1 if g is profile.__dict__ else g["id"]
        li = 0 if l is __main__.__dict__ else 2 if "f1" in l else l["id"]
        self.log.append(["exec", T(cmd), gi, li])
        self.play()

    def open(self, name, mode):
        assert mode == "wb"
        self.log.append(["open", T(name)])
        self.raises("openx")
        world = self

        class Fd:
            def __enter__(self):
                return self

            def __exit__(self, *a):
                world.log.append("close")
                world.raises("closex")
        return Fd()

    def marshal(self, d, f):
        self.log.append(["dump", ST(d)])
        self.raises("dumpx")

    def write(self, t):
        k, self.writes = self.writes, self.writes + 1
        if k == self.c["fail"]:
            raise Ext(7)
        self.log.append(["write", T(t)])


class Arg:
    def __init__(self, name):
        self.name = name

    @property
    def __name__(self):
        if self.name is None:
            raise Ext(50)
        return "".join(map(chr, self.name))


class Func:
    def __init__(self, world):
        self.world = world

    def __repr__(self):
        self.world.raises("reprx")
        return "<func 3>"

    def __call__(self, /, *a, **k):
        self.world.log.append(["call", 3, [self.world.ref(x) for x in a], [[T(n), self.world.ref(x)] for n, x in k.items()]])
        self.world.play()
        return 103


def call_args(rng):
    """Arguments by identity: None, the profiler itself, other objects"""
    one = lambda: rng.choice([None, "self", 1, 2, 9])
    return [one() for _ in range(rng.choice([0, 1, 1, 2, 3]))], [[T(k), one()] for k in rng.sample(["b", "func", "self", "args", "é"], rng.choice([0, 1, 1, 2]))]


def answer(r, p):
    assert r is None or r is p or type(r) is int
    return "self" if r is p else r


def given(o, p):
    real = lambda x: p if x == "self" else x
    return [real(x) for x in o["args"]], {"".join(map(chr, k)): real(x) for k, x in o["kw"]}


CODES = [("a.py", 1, "f"), ("a.py", 5, "g"), ("b/c.py", 1, "f"), ("a.py", 9, "f1"), ("x", 2, "h"), ("", 0, "len"), ("profile", 0, "profiler")]


class Walk:
    """Events of a plausible program, now and then a wrong one"""

    def __init__(self, rng, n, odd):
        self.rng, self.n, self.odd = rng, n, odd
        self.back = [None] * n
        self.stack, self.c = [], 0

    def event(self):
        rng = self.rng
        e = {"how": "d", "name": None}
        if rng.random() < self.odd:
            e.update(ev=rng.choice(["call", "return", "exception", "c_call", "c_return", "c_exception", "line", "opcode"]), frame=rng.randrange(self.n))
            if rng.random() < 0.3:
                self.back[rng.randrange(self.n)] = rng.choice([None, *range(self.n)])
        elif self.c:
            e.update(ev=rng.choice(["c_return", "c_return", "c_exception"]), frame=self.stack[-1])
            self.c = 0
        elif self.stack and rng.random() < 0.5:
            r = rng.random()
            if r < 0.6:
                e.update(ev="return", frame=self.stack.pop())
            elif r < 0.75:
                e.update(ev="exception", frame=self.stack[-1])
                if len(self.stack) > 1 and rng.random() < 0.5:
                    self.stack.pop()
                    e["frame"] = self.stack[-1]
            else:
                e.update(ev="c_call", frame=self.stack[-1])
                self.c = 1
        else:
            free = [i for i in range(self.n) if i not in self.stack]
            if not free:
                e.update(ev="return", frame=self.stack.pop())
            else:
                i = rng.choice(free)
                self.back[i] = self.stack[-1] if self.stack else None
                self.stack.append(i)
                e.update(ev="call", frame=i)
        if e["ev"] == "c_call":
            e["name"] = T(rng.choice(["len", "print", "f"])) if rng.random() < 0.98 else None
        e["back"] = list(self.back)
        return e


def sort_arg(rng):
    def one():
        r = rng.random()
        if r < 0.5:
            i = rng.choice([-1, 0, 1, 2, 3])
            return i, ["i", i]
        s = rng.choice(["time", "calls", "cumulative", "name", "nfl", "bad", "cum"])
        return s, ["t", T(s)]
    if rng.random() < 0.6:
        a, j = one()
        return a, ["one", j]
    l = [one() for _ in range(rng.choice([0, 1, 1, 2]))]
    return tuple(a for a, _ in l), ["tuple", [j for _, j in l]]


def cj(readings):
    return [[k, v if k == "x" else [N(x) for x in v] if k == "l" else N(v)] for k, v in readings]


def outside(rng, c):
    for k, p in {"on": 0.03, "off": 0.03, "openx": 0.1, "dumpx": 0.1, "closex": 0.1, "reprx": 0.05, "progx": 0.3}.items():
        c[k] = rng.choice([5, 6, 7, 8]) if rng.random() < p else None
    c["fail"] = rng.randint(0, 30) if rng.random() < 0.1 else None


def object_case(rng):
    timer = rng.choice(["off", "scalar", "scalar", "parts", "parts"])
    codes = [rng.choice(CODES) for _ in range(rng.choice([2, 4, 6]))]
    if rng.random() < 0.03:
        codes[0] = ("a.py", rng.choice(LONG), "f")
    walk = Walk(rng, len(codes), rng.choice([0, 0, 0.05, 0.4]))
    c = {"mod": "corelibs", "fn": "prof.object", "timer": timer, "codes": [F(f) for f in codes]}
    cls = 0 if rng.random() < 0.8 else number(rng, False)
    bias = None if rng.random() < 0.7 else number(rng, rng.random() < 0.5)
    outside(rng, c)
    ops = []
    kind = rng.choice(["events", "events", "handlers", "mixed", "mixed", "calibrate"])
    for _ in range(rng.choice([0, 1, 5, 12, 25])) if kind != "calibrate" else range(rng.choice([0, 0, 3])):
        e = walk.event()
        e["op"] = "event"
        if rng.random() < 0.2 and timer != "off":
            e["how"] = rng.choice(["i", "mac", "l"]) if timer == "scalar" else rng.choice(["two", "l"])
        if kind == "handlers" and rng.random() < 0.6 and e["ev"] not in ("line", "opcode"):
            t = number(rng, rng.random() < 0.5)
            e.update(op="handler", t=N(t), _t=t)
        ops.append(e)
        if kind == "mixed" and rng.random() < 0.15:
            ops.append({"op": rng.choice(["set_cmd", "simulate", "complete", "snapshot", "create"]), "cmd": T(rng.choice(["x = 1", "", "é"]))})
    prog = Walk(rng, len(codes), rng.choice([0, 0, 0.1]))
    c["prog"] = [prog.event() for _ in range(rng.choice([0, 2, 6, 15]))]
    if kind == "calibrate":
        good = rng.random() < 0.8
        m = rng.choice([0, 1, 2, 3, -1])
        codes = [("p.py", 512, "f"), ("p.py", 508, "f1"), ("p.py", 1, "<module>")]
        c["codes"] = [F(f) for f in codes]
        for o in ops:
            o["how"] = "d"
            o["frame"] %= 3
            o["back"] = [None if b is None else b % 3 for b in (o["back"] * 3)[:3]]
        if good:
            ev = lambda e, f: {"how": "d", "name": None, "ev": e, "frame": f, "back": [2, 0, None]}
            c["prog"] = [ev("call", 2), ev("call", 0)] + [ev("call", 1), ev("return", 1)] * max(m, 0) + [ev("return", 0), ev("return", 2)]
            c["progx"] = None
        else:
            for o in c["prog"]:
                o["frame"] %= 3
                o["back"] = [None if b is None else b % 3 for b in (o["back"] * 3)[:3]]
        ops.append({"op": "calibrate", "exact": rng.random() < 0.95, "cls": N(cls), "_cls": cls, "m": m, "verbose": rng.random() < 0.6})
    elif rng.random() < 0.7:
        for _ in range(rng.choice([1, 1, 2])):
            o = {"op": rng.choice(["run", "runctx", "runcall", "print", "print", "dump"]), "cmd": T(rng.choice(["f()", "out.prof"]))}
            if o["op"] == "runcall":
                o["args"], o["kw"] = call_args(rng)
            if o["op"] == "print":
                o["_sort"], o["sort"] = sort_arg(rng) if rng.random() < 0.8 else (None, None)
            ops.append(o)
    readings = clock(rng, timer, 2 * len(ops) + 4 * len(c["prog"]) + 12 if rng.random() < 0.97 else 5)
    if timer != "off" and kind == "calibrate":
        # both clocks are read: they share one script of numbers
        timer = c["timer"] = "scalar"
        readings = clock(rng, timer, 200)
    c.update(clock=cj(readings), sums=[[[N(x) for x in v], N(sum(v))] for k, v in readings if k == "l"], clsbias=N(cls), bias=None if bias is None else N(bias))
    c["ops"] = [{k: v for k, v in o.items() if k[0] != "_"} for o in ops]

    def go():
        world = Script(c, readings)
        world.frames = [Frame(i, f) for i, f in enumerate(codes)]
        COUNT[0] = 0
        sub = type("Sub", (profile.Profile,), {})
        g = profile.__dict__
        saved = {k: g.get(k, ATTR) for k in ("sys", "time", "exec", "open", "marshal")}
        stdout = sys.stdout
        g.update(sys=NS(setprofile=world.setprofile), time=NS(process_time=world.cpu), exec=world.exec, open=world.open, marshal=NS(dump=world.marshal))
        profile.Profile.fake_frame.__init__ = _counted
        profile.Profile.bias = cls
        try:
            sys.stdout = world
            box = []
            falsy = rng.choice([None, 0, ()])
            r = res(lambda: box.append(profile.Profile({"off": falsy, "scalar": world.timer, "parts": world.timer}[timer], bias)))
            if r[0] != "ok":
                return [r, [], world.log]
            p = world.p = box[0]
            out = [dump(p)]
            for o in ops:
                def run():
                    op = o["op"]
                    cmd = "".join(map(chr, o.get("cmd", [])))
                    if op == "event":
                        world.fire({"d": p.dispatcher, "two": p.trace_dispatch, "i": p.trace_dispatch_i, "mac": p.trace_dispatch_mac, "l": p.trace_dispatch_l}[o["how"]], o)
                    elif op == "handler":
                        for f, b in zip(world.frames, o["back"]):
                            f.f_back = None if b is None else world.frames[b]
                        return p.dispatch[o["ev"]](p, world.frames[o["frame"]], o["_t"])
                    elif op == "runcall":
                        a, k = given(o, p)
                        return answer(p.runcall(Func(world), *a, **k), p)
                    elif op == "run":
                        return answer(p.run(cmd), p)
                    elif op == "runctx":
                        return answer(p.runctx(cmd, {"id": 5}, {"id": 6}), p)
                    elif op == "calibrate":
                        if not o["exact"]:
                            p.__class__ = sub
                        world.inner = True
                        try:
                            return N(p.calibrate(o["m"], *[True] * o["verbose"]))
                        finally:
                            p.__class__ = profile.Profile
                            world.inner = False
                    else:
                        r = {"set_cmd": lambda: p.set_cmd(cmd), "simulate": lambda: p.simulate_call(cmd), "complete": p.simulate_cmd_complete, "snapshot": p.snapshot_stats, "create": p.create_stats,
                             "print": lambda: p.print_stats(*[o["_sort"]] * (o["sort"] is not None)), "dump": lambda: p.dump_stats(cmd)}[op]()
                        assert r is None
                r = res(run)
                out.append([r, dump(p)])
            return [None, out, world.log]
        finally:
            sys.stdout = stdout
            profile.Profile.bias = 0
            profile.Profile.fake_frame.__init__ = _init
            for k, v in saved.items():
                if v is ATTR:
                    del g[k]
                else:
                    g[k] = v
    return c, go


def program(rng):
    """Python functions that call each other, C functions and generators, and raise"""
    n, src = rng.randint(1, 5), []
    for i in range(n):
        body = [f"def f{i}(d):", "    if d <= 0: return 0"]
        for _ in range(rng.randint(1, 4)):
            j = rng.randrange(n)
            body.append("    " + rng.choice([f"f{j}(d - 1)", "len('abc')", "sorted([2, 1], key=lambda x: x)", f"list(g{j}(d - 1))", f"next(g{j}(d - 1), None)",
                                             "try: int('x')\n    except ValueError: pass", f"try: f{j}(d - 2); raise KeyError\n    except KeyError: pass", "[x for x in range(2)]"]))
        body += ["    if d == 1 and " + rng.choice(["True", "False", "False"]) + ": raise KeyError"]
        body += [f"def g{i}(d):", f"    yield f{rng.randrange(n)}(d)", "    yield 2"]
        src += body
    return "\n".join(src)


def real_case(rng):
    """A program under the real sys.setprofile; the events are recorded and given to the model."""
    g = {}
    exec(compile(program(rng), "p.py", "exec"), g)
    depth, timer = rng.randint(1, 3), rng.choice(["scalar", "parts"])
    c = {"mod": "corelibs", "fn": "prof.object", "timer": timer, **dict.fromkeys(["on", "off", "openx", "dumpx", "closex", "reprx", "progx", "fail"])}
    readings = clock(rng, timer, 4000)
    readings = [r for r in readings if r[0] != "x"]
    if timer == "parts":
        sizes = [len(r[1]) for r in readings]
        size = max(sorted({*sizes}), key=sizes.count)
        readings = [r for r in readings if len(r[1]) == size]
    script = Script(c, readings)
    KEYS.clear()
    COUNT[0] = 0
    frames, evs = [], []
    profile.Profile.fake_frame.__init__ = _counted
    try:
        p = profile.Profile(script.timer)
        first = dump(p)
        real = p.dispatcher

        def rec(frame, ev, arg):
            for f in (frame, frame.f_back, p.cur[-2]):
                if f is not None and not isinstance(f, profile.Profile.fake_frame) and f not in KEYS:
                    KEYS[f] = len(frames)
                    frames.append(f)
            evs.append({"how": "d", "frame": KEYS[frame], "ev": ev, "name": T(arg.__name__) if ev == "c_call" else None, "back": [None if f.f_back not in KEYS else KEYS[f.f_back] for f in frames]})
            assert len(evs) < 1500
            real(frame, ev, arg)
        p.dispatcher = rec
        err = None
        fn = g["f0"]
        try:
            r = ["ok", 103]
            p.runcall(fn, depth)
        except KeyError:
            r = ["ext", 9]
            c["progx"] = 9
        finally:
            sys.setprofile(None)
        del p.dispatcher
        p.dispatcher = real
        middle = dump(p)
        s = res(p.create_stats)
        last = dump(p)
    except AssertionError as e:
        if e.args:
            raise
        return real_case(rng)
    finally:
        profile.Profile.fake_frame.__init__ = _init
    # the name of the command is the repr of the function
    name = repr(fn)
    c.update(codes=[F((f.f_code.co_filename, f.f_code.co_firstlineno, f.f_code.co_name)) for f in frames], prog=evs, clock=cj(readings[:script.i + 1]),
             sums=[[[N(x) for x in v], N(sum(v))] for k, v in readings[:script.i + 1] if k == "l"], clsbias=N(0), bias=None,
             ops=[{"op": "set_cmd", "cmd": T(name)}, {"op": "runcall", "args": [depth], "kw": []}, {"op": "create"}])
    out = [None, [first, None, [r, middle], [s, last]], None]
    return c, lambda: out


def utils_case(rng):
    which = rng.choice(["run", "runctx", "mrun", "mrunctx", "show"])
    cmd, file = "x = 1", rng.choice([None, None, "out", ""])
    s = None if rng.random() < 0.3 else sort_arg(rng)
    c = {"mod": "corelibs", "fn": "prof.utils", "which": which, "cmd": T(cmd), "file": None if file is None else T(file), "sort": s and s[1]}
    for k, p in {"newx": 0.1, "runx": 0.6, "showx": 0.2}.items():
        c[k] = rng.choice([5, 6, 6, 7]) if rng.random() < p else None
    mod = rng.random() < 0.5

    def go():
        log = []

        def say(k, *a):
            log.append([k, *a] if a else k)
            x = c[{"new": "newx", "run": "runx", "runctx": "runx"}.get(k, "showx")]
            if x is not None:
                raise ext(x)

        class P:
            def __init__(self):
                say("new")

            def run(self, t):
                say("run", 4, T(t))
                return self

            def runctx(self, t, a, b):
                say("runctx", 4, T(t), a, b)
                return self

            def dump_stats(self, f):
                say("dump", 4, T(f))

            def print_stats(self, s):
                j = lambda a: T(a) if isinstance(a, str) else a
                say("print", 4, ["tuple", [j(a) for a in s]] if isinstance(s, tuple) else j(s))
        U = profile._Utils if mod else tutils._Utils
        M = profile if mod else tracing
        opts = {} if s is None else {"sort": s[0]}
        if file is not None:
            opts["filename"] = file
        u = U(P)
        assert u.__dict__ == {"profiler": P}
        old, M.Profile = M.Profile, P
        try:
            sort = -1 if s is None else s[0]
            r = res({"run": lambda: u.run(cmd, file, sort), "runctx": lambda: u.runctx(cmd, 5, 6, file, sort), "mrun": lambda: M.run(cmd, **opts), "mrunctx": lambda: M.runctx(cmd, 5, 6, **opts),
                     "show": lambda: u._show(object.__new__(P), file, sort)}[which])
        finally:
            M.Profile = old
        return [r, log]
    return c, go


def code_case(rng):
    a, n, b = rng.choice(["profile", "a'b", "", "\n"]), rng.choice([0, 7, -1, 10 ** 20, *LONG]), rng.choice(["f", "<x>", "\\"])
    c = {"mod": "corelibs", "fn": "prof.code", "file": T(a), "line": n, "name": T(b), "reprs": [[T(x), T(repr(x))] for x in (a, b)]}

    def go():
        x = profile.Profile.fake_code(a, n, b)
        f = profile.Profile.fake_frame(x, c)
        assert f.__dict__ == {"f_code": x, "f_back": c} and f.f_code is x and f.f_back is c
        assert len(x.__dict__) == 4
        return [res(lambda: T(repr(x))), T(x.co_filename), x.co_line, T(x.co_name), x.co_firstlineno]
    return c, go


def copy_case(rng):
    """snapshot_stats with dicts of callers that are objects, one of them for two functions now and then"""
    funcs = rng.sample([*{*CODES}, ("z", 3, "z")], rng.choice([0, 1, 2, 4]))
    mem = [{rng.choice(CODES): rng.choice([1, 2, 3, 0, -1, 10 ** 20]) for _ in range(rng.choice([0, 1, 2]))} for _ in funcs] + [{}]
    addr = [i if rng.random() < 0.9 else rng.randrange(len(mem)) for i in range(len(funcs))]
    timings = {f: (rng.choice([1, 2, 5]), rng.choice([0, 1]), number(rng, True), number(rng, False), mem[a]) for f, a in zip(funcs, addr)}
    items = lambda d: [[F(k), n] for k, n in d.items()]
    c = {"mod": "corelibs", "fn": "prof.copy", "mem": [items(d) for d in mem], "timings": [[F(f), v[0], v[1], N(v[2]), N(v[3]), a] for (f, v), a in zip(timings.items(), addr)]}

    def go():
        p = profile.Profile()
        p.timings = timings
        assert p.snapshot_stats() is None and p.timings is timings
        objs = list(mem)

        def at(d):
            for i, x in enumerate(objs):
                if x is d:
                    return i
            objs.append(d)
            return len(objs) - 1
        table = lambda t: [[F(k), v[0], v[1], N(v[2]), N(v[3]), at(v[4])] for k, v in t.items()]
        return [table(timings), table(p.stats), [items(d) for d in objs]]
    return c, go


def script_case(rng):
    """The stats of a code object, sorted with a word, as `python -m profile -s word script.py` does"""
    code = compile(program(rng) + f"\nf0({rng.randint(0, 2)})", "s.py", "exec")
    readings = [r for r in clock(rng, "scalar", 5000) if r[0] != "x"]
    script = Script(None, readings)
    p = profile.Profile(script.timer)
    try:
        p.runctx(code, {}, {})
    except (KeyError, RecursionError, NameError):
        pass
    finally:
        sys.setprofile(None)
    s = pstats.Stats(p)
    word = rng.choice([*pstats.Stats.sort_arg_dict_default])
    if rng.random() < 0.5:
        s.strip_dirs()
    items = list(s.stats.items())
    assert items[0][0] == ("profile", 0, "profiler") and items[1][0] == ("profile", 0, code) and items[1][0][2] is code
    # callers with the code object play no part in sorting
    clean = lambda e: E((*e[:4], {}))
    c = {"mod": "corelibs", "fn": "prof.script", "word": T(word), "repr": T(repr(code)), "e": clean(items[0][1]), "f": clean(items[1][1]), "rest": [[F(k), clean(v)] for k, v in items[2:]]}
    return c, lambda: res(lambda: [[T(a), b, 77 if n is code else T(n)] for a, b, n in s.sort_stats(word).fcn_list])


def decode(x):
    """The model writes a number as the byte 1 and its value."""
    if isinstance(x, list):
        if x and x[0] == 1 and len(x) > 2 and x[1] in (102, 105) and all(type(a) is int for a in x):
            import struct
            s = "".join(map(chr, x[2:]))
            return T(str(int(s)) if x[1] == 105 else "nan" if s == "nan" else repr(struct.unpack("<d", struct.pack("<Q", int(s)))[0]))
        return [decode(a) for a in x]
    return x


def first(a, b, at=""):
    """Where the two answers part"""
    if isinstance(a, list) and isinstance(b, list):
        for i, (x, y) in enumerate(zip(a, b)):
            if x != y:
                return first(x, y, f"{at}.{i}")
    return f"at {at}: python {json.dumps(a)[:1500]}\n   lean {json.dumps(b)[:1500]}"


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    cases = [rng.choice([object_case] * 6 + [real_case, utils_case, utils_case, code_case, copy_case, script_case])(rng) for _ in range(a.cases)]
    bad, by = 0, {}
    with wide():
        answers = common.run_lean([c for c, _ in cases])
    for (c, go), lo in zip(cases, answers):
        py = fix(go())
        le = decode(lo["ok"]) if "ok" in lo else lo
        real = c["fn"] == "prof.object" and py[2] is None
        if real and "ok" in lo:
            le[2] = None
            le[1][1] = None
        kinds = ["real"] if real else [o["op"] for o in c["ops"]] if "ops" in c else [c["fn"].split(".")[1]]
        for k in {*kinds}:
            t = by.setdefault(k, [0, 0])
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
