"""Differential test of Lib/bdb.py: random programs of breakpoints, commands and events on one Bdb, against the model.

    python3 difftest/textlibs_bdb.py --cases 20000 --seed 1

A case has frames, files, the scripts of the user methods (which give commands, set breakpoints, or raise) and up to 25 operations. Compared are the answer or exception (type and arguments) of each, and at the end the whole state: Breakpoint.next,
bplist, bpbynumber, every Breakpoint, all fields of the Bdb, f_trace, f_trace_opcodes and f_trace_lines of the frames, and the calls of the user methods. The Bdb, Breakpoint, linecache, reprlib and fnmatch are the real ones. The frames are objects
with the attributes that the module reads, so that any chain and any line can be tried; sys.settrace and sys._getframe of the module are replaced for this.
The tracer of the monitoring backend is replaced by one that logs its calls, and what its start_trace is given; so is what sys.settrace is given. Some ints have 4300, 4301 or 5001 digits. run, runctx, runeval and runcall run a program that follows a script, by the real exec and eval.

A part of the cases uses the real sys.monitoring and sys.settrace. bd.tracer: two _MonitoringTracer objects on real frames and code objects; only threading.current_thread is replaced, and the callbacks are called by the test, with real tracebacks. bd.monitor: random real programs
run under a tracer, and another tool of sys.monitoring writes down all events; the model is given these and has to say which calls the trace functions get. bd.backend: start_trace and stop_trace of a Bdb. bd.demo: bpprint, Tdb, foo, bar, set_trace of the module, and test() itself under sys.settrace."""

import collections
import linecache
import reprlib
import sys
import types

import bdb
import common
import dis
import threading

SEEN = collections.Counter()
MADE = []
NAMES = ["/a.py", "/d/b.py", "b.py", "./b.py", "../a.py", "<x>", "<string>", "<>", "/none.py", "/d//b.py", "<"]
CONDS = [None, None, None, None, "", "True", "[0]", "0", "''", "n", "1/0", "x y", "zz"]
_init = bdb.Breakpoint.__init__


HUGE = [10**4300, 10**4300 - 1, -(10**4300), 1 - 10**4300, 10**5000]


def num(n):
    """A long int as json and the model take it: json could not write it, for more than 4300 digits."""
    return n if n is None or type(n) is bool or abs(n) < 10**100 else ("-" if n < 0 else "+") + hex(abs(n))[2:]


def unnum(s):
    return (-1 if s[0] == "-" else 1) * int(s[1:], 16) if type(s) is str else s


def init(self, *a, **k):
    MADE.append(self)
    _init(self, *a, **k)


bdb.Breakpoint.__init__ = init


class Frame:
    def __init__(self, i, back, line, code, mod, trace, ops, lns):
        self.i, self.f_back, self.f_lineno, self.f_code, self.f_trace_opcodes, self.f_trace_lines = i, back, line, code, ops, lns
        self.f_globals = {} if mod is None else {"__name__": mod}
        self.f_locals = {"n": i % 2}
        self.t = "old" if trace else None

    @property
    def f_trace(self):
        return self.t

    @f_trace.setter
    def f_trace(self, v):
        self.t = v

    @f_trace.deleter
    def f_trace(self):
        self.t = None


class Code:
    def __init__(self, file, name, first, gen, lines):
        self.co_filename, self.co_name, self.co_firstlineno, self.co_flags, self.l = file, name, first, 0x20 if gen else 3, lines

    def co_lines(self):
        return iter([(0, 2, None)] + [(2, 4, x) for x in self.l])


class Boom(Exception):
    pass


class D(bdb.Bdb):
    case = None

    def __init__(self, *a, **k):
        self.log, self.calls = [], 0
        super().__init__(*a, **k)

    def script(self, c):
        self.log.append(c)
        k = self.calls
        self.calls += 1
        s = self.case["scripts"]
        if k < len(s):
            for o in s[k]:
                self.op(o)

    def prog(self, *args, **kwds):
        assert (TOOL if self.backend == "monitoring" else ON)[0] == "trace_dispatch"
        tag = args[0] if args and type(args[0]) is str else "".join("%d," % x for x in args) + ";" + "".join("%s=%d," % p for p in kwds.items())
        self.log.append(["call", 0, tag])
        self.calls += 1
        for o in self.todo:
            self.op(o)
        return 7

    def renew(self, skip, backend):
        """The constructor again on this object, which keeps what it does not set; a bad backend leaves a Bdb that nobody has, so that nothing is kept of it."""
        old = dict(self.__dict__)
        try:
            bdb.Bdb.__init__(self, skip, backend)
        except ValueError:
            self.__dict__.clear()
            self.__dict__.update(old)
            raise

    def user_line(self, f):
        self.script(["line", f.i])

    def user_call(self, f, a):
        self.script(["call", f.i, a])

    def user_return(self, f, v):
        self.script(["return", f.i, v])

    def user_exception(self, f, e):
        self.script(["exception", f.i, e[0].__name__, e[2] is not None])

    def user_opcode(self, f):
        self.script(["opcode", f.i])

    def op(self, o):
        fr, B, k, a = self.frames, bdb.Breakpoint, o[0], list(o[1:])
        if k in ("set", "clear", "until", "line", "get", "gets", "prune", "entry", "mk", "ignore", "hits", "number"):
            a[1] = unnum(a[1])
        if k in ("getnum", "clearnum") and type(a[0]) is list:
            a[0] = unnum(a[0][0])
        if k == "mk":
            B(a[0], a[1])
            return None
        if k == "switch":
            return self.start_trace() if a[0] else self.stop_trace()
        if k == "set":
            return self.set_break(a[0], a[1], a[2], a[3], a[4])
        if k in ("deleteMe", "enable", "disable", "ignore", "hits", "number", "format"):
            if a[0] >= len(MADE):
                return None
            b = MADE[a[0]]
            if k in ("ignore", "hits", "number"):
                setattr(b, k, a[1])
                return None
            return [b.bpformat(), str(b)] if k == "format" else getattr(b, k)()
        if k == "getnum":
            return MADE.index(self.get_bpbynumber(a[0]))
        if k == "gets":
            return [MADE.index(b) for b in self.get_breaks(*a)]
        if k == "reset":
            return B.clearBreakpoints()
        if k == "cd":
            CWD[0] = a[0]
            return None
        if k == "until":
            return self.set_until(fr[a[0]], a[1])
        if k in ("next", "return"):
            return getattr(self, "set_" + k)(fr[a[0]])
        if k == "continue":
            CUR[0] = None if a[0] is None else fr[a[0]]
            return self.set_continue()
        if k == "line":
            fr[a[0]].f_lineno = a[1]
            return None
        if k == "settrace":
            CUR[0] = None if a[0] is None else fr[a[0]]
            return self.set_trace(None if a[1] is None else fr[a[1]])
        if k == "newbdb":
            old = self.monitoring_tracer, self.backend
            try:
                self.renew(*a)
            finally:
                self.monitoring_tracer, self.backend = (self.stub, "monitoring") if self.backend == "monitoring" else (None, "settrace") if self.backend == "settrace" else old
            return None
        if k == "resetbdb":
            return self.reset()
        if k == "quitexc":
            raise bdb.BdbQuit
        if k == "run":
            main = sys.modules["__main__"].__dict__
            main["prog_"], main["tag_"] = self.prog, "m"
            self.todo = a[4]
            g = {"prog_": self.prog, "tag_": "g"} if a[1] else None
            l = {"prog_": self.prog, "tag_": "l"} if a[2] else None
            SEEN[a[0]] += 1
            if a[0] == "runcall":
                return self.runcall(self.prog, *a[5], **dict(a[6]))
            text = "\0" if a[3] else "prog_(tag_)"
            if a[0] == "run" and self.calls % 2 and not a[3]:
                text = compile(text, "<c>", "exec")
            return getattr(self, a[0])(text, g, l)
        if k == "raise":
            raise KeyError("boom")
        if k in ("stop", "break", "any"):
            return getattr(self, {"stop": "stop_here", "break": "break_here", "any": "break_anywhere"}[k])(fr[a[0]])
        if k == "event":
            arg = a[2]
            if a[1] == "exception":
                cls = {"StopIteration": StopIteration, "GeneratorExit": GeneratorExit}.get(arg[0], ValueError)
                arg = (cls, cls(), "tb" if arg[1] else None)
            r = self.trace_dispatch(fr[a[0]], a[1], arg)
            assert r is None or r == self.trace_dispatch
            return r is not None
        if k == "stack":
            t = None
            for i, l in reversed(a[1]):
                t = types.SimpleNamespace(tb_frame=fr[i], tb_lineno=l, tb_next=t)
            s, i = self.get_stack(None if a[0] is None else fr[a[0]], t)
            return [[[f.i, num(l)] for f, l in s], i]
        if k == "entry":
            f = fr[a[0]]
            if a[2] is not None:
                f.f_locals["__return__"] = a[4]
            try:
                return self.format_stack_entry((f, a[1]), a[3])
            finally:
                f.f_locals.pop("__return__", None)
        m = {"clear": "clear_break", "clearnum": "clear_bpbynumber", "clearfile": "clear_all_file_breaks", "clearall": "clear_all_breaks", "get": "get_break", "getfile": "get_file_breaks", "canonic": "canonic",
             "load": "_load_breaks", "prune": "_prune_breaks", "step": "set_step", "stepinstr": "set_stepinstr", "quit": "set_quit"}[k]
        r = getattr(self, m)(*a)
        return [num(x) for x in r] if k == "getfile" else r


class Clear(D):
    def do_clear(self, arg):
        self.clear_bpbynumber(arg)


CUR, CWD, ON, TOOL = [None], ["/"], [None], [None]


def settrace(f):
    ON[0] = None if f is None else f.__name__


def tooltrace(f):
    TOOL[0] = None if f is None else f.__name__


def run_python(case):
    if case["fn"] == "bd.tracer":
        return tracer_case(case)
    if "_py" in case:
        return case["_py"]
    if case["fn"] == "bd.demo":
        return demo_case(case)
    old = bdb.sys, bdb.print if hasattr(bdb, "print") else None, bdb.os.getcwd
    bdb.sys = types.SimpleNamespace(settrace=settrace, _getframe=lambda: types.SimpleNamespace(f_back=CUR[0]), monitoring=old[0].monitoring)
    bdb.print = lambda *a: None
    bdb.os.getcwd = lambda: CWD[0]
    try:
        bdb.Breakpoint.clearBreakpoints()
        MADE.clear()
        CWD[0], ON[0], TOOL[0], CUR[0] = case["cwd"], "trace_dispatch" if case["on"] else None, "trace_dispatch" if case["tool"] else None, None
        linecache.clearcache()
        for f, l in case["files"]:
            linecache.cache[f] = (0, None, l, f)
        d = (D if case["base"] else Clear)(skip=case["skip"])
        d.case = case
        d.stub = types.SimpleNamespace(disable_current_event=lambda: d.log.append("disable"), restart_events=lambda: d.log.append("restart"), update_local_events=lambda: None, start_trace=tooltrace, stop_trace=lambda: tooltrace(None))
        if case["mon"]:
            d.backend, d.monitoring_tracer = "monitoring", d.stub
        d.stopframe = d.returnframe = None
        d.stoplineno, d.quitting, d.currentbp = 0, False, None
        d.frames = fr = []
        for i, (b, line, file, name, first, gen, lines, mod, tr, ops, lns) in enumerate(case["frames"]):
            fr.append(Frame(i, None if b is None else fr[b], line, Code(file, name, first, gen, lines), mod, tr, ops, lns))
        d.botframe = None if case["bot"] is None else fr[case["bot"]]
        d.frame_trace_lines_opcodes = {fr[i]: (l, o) for i, l, o in case["saved"]}
        out = []
        for o in case["ops"]:
            try:
                out.append(d.op(o))
            except Exception as e:
                SEEN["digits" if "4300" in str(e) else type(e).__name__] += 1
                out.append(["exc", type(e).__name__, [[x[0], num(x[1])] if type(x) is tuple else x for x in e.args]])
        B, ix = bdb.Breakpoint, lambda f: None if f is None else f.i
        bps = [[b.file, num(b.line), b.temporary, b.cond, b.funcname, num(b.func_first_executable_line), b.enabled, num(b.ignore), num(b.hits), num(b.number)] for b in MADE]
        state = [B.next, [[k[0], num(k[1]), [MADE.index(b) for b in v]] for k, v in B.bplist.items()], [None if b is None else MADE.index(b) for b in B.bpbynumber], bps,
                 [[k, [num(x) for x in v]] for k, v in d.breaks.items()], [[k, v] for k, v in d.fncache.items()],
                 [ix(d.stopframe), ix(d.returnframe), num(d.stoplineno), d.quitting, ix(d.cmdframe), num(d.cmdlineno), ix(d.botframe), ix(d.enterframe), d.trace_opcodes, ix(d.frame_returning), num(d.currentbp)],
                 [[f.i, l, o] for f, (l, o) in d.frame_trace_lines_opcodes.items()], [[num(f.f_lineno), f.t is not None, f.f_trace_opcodes, f.f_trace_lines] for f in fr], [ON[0], TOOL[0]], d.log]
        SEEN["user calls"] += d.calls
        SEEN["breakpoints"] += len(MADE)
        return {"ok": [out, state]}
    finally:
        bdb.sys, bdb.os.getcwd = old[0], old[2]
        del bdb.print


# ---- the tracer of the monitoring backend, on the real sys.monitoring ----
MON = sys.monitoring
EV = {n: getattr(MON.events, n) for n in ["PY_START", "PY_RESUME", "PY_THROW", "LINE", "JUMP", "PY_RETURN", "PY_YIELD", "PY_UNWIND", "RAISE", "STOP_ITERATION", "INSTRUCTION"]}


EXCS = [ValueError, KeyError, StopIteration, KeyboardInterrupt]


class Fun:
    """A trace function; every third is false"""

    def __init__(self, i, do):
        self.i, self.do = i, do

    def __bool__(self):
        return self.i % 3 != 2

    def __call__(self, frame, event, arg):
        return self.do(self, frame, event, arg)


def quiet(f):
    """Runs f inside a callback of sys.monitoring, where no event comes: the test can set events without being traced itself."""
    out = []

    def cb(code, offset):
        try:
            out.append(f())
        except BaseException as e:
            out.append(e)

    def go():
        pass
    MON.use_tool_id(4, "difftest")
    try:
        MON.register_callback(4, EV["PY_START"], cb)
        MON.set_local_events(4, go.__code__, EV["PY_START"])
        go()
    finally:
        MON.free_tool_id(4)
    if isinstance(out[0], BaseException):
        raise out[0]
    return out[0]


def names(bits):
    return [n for n, e in EV.items() if bits & e]


SOURCE = """def f(self, go):
    v = None
    x = [1,
  2]
    while True:
        c = go(sys._getframe(), v)
        if c is None: break
        try:
            v = None, c[0](*c[1])
        except Exception as e:
            v = e, None%s
"""


def nested(case, work):
    """Real frames, one calling the next, that run the codes of the case. The generator work(frames, codes) gives what the innermost is to call itself."""
    n, frames, codes = len(case["frames"]), [], []
    for k in range(case["codes"]):
        space = {"sys": sys}
        exec(compile(SOURCE % ("\n    x = 3" * k), "<code%d>" % k, "exec"), space)
        codes.append(space["f"])

    def go(frame, v):
        frames.insert(0, frame)
        i = n - 1 - len(frames)
        codes[case["frames"][i][3]](case["who"](case["frames"][i][4]), go if i else last)

    def last(frame, v):
        if len(frames) < n:
            frames.insert(0, frame)
            gen.append(work(frames, [c.__code__ for c in codes]))
        try:
            return gen[0].send(v)
        except StopIteration:
            return None
    gen = []
    codes[case["frames"][-1][3]](case["who"](case["frames"][-1][4]), go if n > 1 else last)


def tracer_case(case):
    tr = [bdb._MonitoringTracer(), bdb._MonitoringTracer()]
    case["who"] = lambda i: None if i is None else tr[i]
    log, out, restarts, thread, now = [], [], [], [0], [None]
    old = bdb.threading, MON.restart_events

    def work(frames, codes):
        excs, tbs = [], []

        def triple(arg):
            ix = lambda l, x: next(i for i, y in enumerate(l) if y is x)
            c, e, tb = arg
            return ["exc", ix(EXCS, c), ix(excs, e), None if tb is None else ix(tbs, tb)]

        def do(fun, frame, event, arg):
            muts, res = case["script"][len(log) % len(case["script"])]
            log.append([fun.i, frames.index(frame), event, arg if arg is None else triple(arg) if event == "exception" else ["val", arg]])
            for m in muts:
                mut(tr[now[0]], m)
            if res == "raise":
                raise ValueError("boom")
            return fun_of(res)
        fun_of = lambda i: None if i is None else Fun(i, do)

        def mut(t, m):
            if m[0] == "trace":
                frames[m[1]].f_trace = fun_of(m[2])
            elif m[0] in ("lines", "ops"):
                setattr(frames[m[1]], "f_trace_" + {"lines": "lines", "ops": "opcodes"}[m[0]], m[2])
            elif m[0] == "disable":
                t.disable_current_event()
            elif m[0] == "stop":
                t.stop_trace()
            elif m[0] == "restart":
                t.restart_events()
            elif m[0] == "start":
                try:
                    t.start_trace(fun_of(m[1]))
                except ValueError:
                    pass
            elif MON.get_tool(t._tool_id) is not None:
                MON.free_tool_id(t._tool_id)

        def op(o):
            t = tr[o[1]]
            now[0] = o[1]
            if o[0] == "start":
                thread[0] = o[3]
                t.start_trace(fun_of(o[2]))
            elif o[0] == "init":
                t.__init__()
            elif o[0] == "update":
                if o[2] is None:  # called from here; the test's own frames have no trace function
                    t.update_local_events()
                else:
                    t.update_local_events(frames[o[2]])
            elif o[0] == "id":
                t._tool_id = o[2]
            elif o[0] == "name":
                t._name = o[2]
            elif o[0] == "take":
                if MON.get_tool(t._tool_id) is None:
                    MON.use_tool_id(t._tool_id, "other")
            elif o[0] == "local":
                if MON.get_tool(t._tool_id) is not None:
                    MON.set_local_events(t._tool_id, codes[o[2]], EV["LINE"])
            elif o[0] == "set":
                f = frames[o[2]]
                f.f_trace, f.f_trace_lines, f.f_trace_opcodes = fun_of(o[3]), o[4], o[5]
            elif o[0] == "lineno":
                return t._get_lineno(codes[o[4]], o[3])
            elif o[0] == "fire":
                thread[0], ev, a = o[3], EV[o[2]], o[4]
                func = t.callback_wrapper(getattr(t, t.EVENT_CALLBACK_MAP[ev] + "_callback"), ev)
                args = [0]
                if a and a[0] == "val":
                    args = [0, a[1]]
                elif a and a[0] == "jump":
                    args = a[1:3]
                elif a:
                    e = EXCS[a[2]]("e")
                    excs.append(e)
                    assert len(excs) - 1 == a[1]
                    tb = None
                    if a[3] is not None:
                        for i in reversed(a[3][1]):
                            tb = types.TracebackType(tb, frames[i], 0, 1)
                        e.__traceback__ = tb
                    tbs.append(tb)
                    args = [0, e]
                elif o[2] == "LINE":
                    args = [1]
                return func, [frames[0].f_code, *args]
            else:
                mut(t, o)

        def look():
            for c in codes:  # get_local_events gives the events of before a clear_tool_id until the code runs again (Python/instrumentation.c:1723-1732), or another tool sets events
                MON.set_local_events(4, c, EV["LINE"])
                MON.set_local_events(4, c, 0)

            def tool(i):
                name, cbs = MON.get_tool(i), []
                for e in EV.values():
                    f = None
                    if name is not None:
                        f = MON.register_callback(i, e, None)
                        MON.register_callback(i, e, f)
                    if f is not None:  # which tracer, which of its methods, and the event that the wrapper has
                        free = dict(zip(f.__code__.co_freevars, (c.cell_contents for c in f.__closure__)))
                        assert free["func"] == f.__wrapped__ and free["self"] is f.__wrapped__.__self__
                        f = [tr.index(free["self"]), free["func"].__name__.removesuffix("_callback"), names(free["event"])[0]]
                    cbs.append(f)
                return [name, cbs, names(MON.get_events(i)) if name is not None else [], [names(MON.get_local_events(i, c)) if name is not None else [] for c in codes]]
            num_of = lambda f: None if f is None else f.i
            return [[tool(0), tool(2)], len(restarts), [[num_of(f.f_trace), f.f_trace_lines, f.f_trace_opcodes] for f in frames],
                    [[t._tool_id, t._name, num_of(t._tracefunc), t._disable_current_event, t._tracing_thread, t._enabled] for t in tr]]
        try:
            for i, (t, l, p, _, _) in enumerate(case["frames"]):
                op(["set", 0, i, t, l, p])
            for o in case["ops"]:
                try:
                    r = op(o)
                    if o[0] == "fire":
                        e, r = yield r
                        if e:
                            raise e
                        r = "DISABLE" if r is MON.DISABLE else r
                except Exception as e:
                    SEEN["tracer " + type(e).__name__] += 1
                    r = ["exc", type(e).__name__, list(e.args)]
                if o[0] == "fire":
                    SEEN["fired"] += 1
                out.append([r, look()])
        finally:
            for f in frames:
                f.f_trace = None
    bdb.threading = types.SimpleNamespace(current_thread=lambda: thread[0])
    MON.restart_events = lambda: (restarts.append(1), old[1]())
    try:
        quiet(lambda: nested(case, work))
    finally:
        bdb.threading, MON.restart_events = old
        for i in (0, 2):
            if MON.get_tool(i) is not None:
                MON.free_tool_id(i)
        del case["who"]
    return {"ok": [out, log]}



def gen_tracer(rng):
    n, codes = rng.randrange(1, 5), rng.randrange(1, 4)
    b = lambda p=.5: rng.random() < p
    fun = lambda: rng.choice([None, 0, 1, 2, 3, 4])
    frames = [[fun(), b(.8), b(.3), rng.randrange(codes), rng.choice([None, None, None, 0, 1])] for _ in range(n)]

    def mut():
        return rng.choice([["trace", rng.randrange(n), fun()], ["lines", rng.randrange(n), b()], ["ops", rng.randrange(n), b()], ["disable"], ["disable"], ["stop"], ["restart"], ["start", rng.randrange(5)], ["free"]])
    script = [[[mut() for _ in range(rng.choice([0, 0, 0, 1, 1, 2]))], "raise" if b(.12) else fun()] for _ in range(6)]
    ops, excs = [], 0
    for _ in range(rng.randrange(1, 14)):
        who, k = rng.choice([0, 0, 0, 1]), rng.random()
        if k < .2 or not ops and b(.8):
            ops.append(["start", who, rng.randrange(5), rng.choice([1, 1, 1, 2])])
        elif k < .7:
            ev = rng.choice(list(EV))
            arg = None
            if ev in ("PY_RETURN", "PY_YIELD"):
                arg = ["val", rng.randrange(9)]
            elif ev == "JUMP":
                arg = ["jump", rng.randrange(0, 60, 2), rng.randrange(0, 60, 2), None]
                if b(.6):
                    arg[2] = max(0, arg[1] - rng.choice([0, 2, 4, 10]))
            elif ev in ("RAISE", "STOP_ITERATION"):
                arg = ["exc", excs, rng.randrange(len(EXCS)), rng.choice([None, [excs, [rng.randrange(n) for _ in range(rng.randrange(1, 4))]]])]
                excs += 1
            ops.append(["fire", who, ev, rng.choice([1, 1, 1, 1, 2]), arg])
        else:
            ops.append(rng.choice([["init", who], ["stop", who], ["stop", who], ["disable", who], ["disable", who], ["restart", who], ["update", who, rng.randrange(n)], ["update", who, None], ["update", who, None], ["id", who, rng.choice([0, 2])], ["name", who, rng.choice(["bdbtracer", "other", ""])], ["take", who], ["take", who], ["free", who], ["local", who, rng.randrange(codes)], ["local", who, rng.randrange(codes)],
                                   ["set", who, rng.randrange(n), fun(), b(.8), b(.3)], ["lineno", who, None, rng.randrange(-2, 70), rng.randrange(codes)]]))
    case = {"mod": "textlibs", "fn": "bd.tracer", "frames": frames, "codes": codes, "script": script, "ops": ops}
    starts = []
    for k in range(codes):  # what dis gives for each code object, for _get_lineno
        space = {}
        exec(compile(SOURCE % ("\n    x = 3" * k), "<code%d>" % k, "exec"), space)
        starts.append([list(x) for x in dis.findlinestarts(space["f"].__code__)])
    for o in ops:
        if o[0] == "lineno":
            o[2] = starts[o[4]]
        elif o[0] == "fire" and o[2] == "JUMP":
            o[4][3] = starts[frames[0][3]]
    return case


PROGRAMS = """
def f0(n):
    s = 0
    for i in range(n):
        s += i
    return s

def f1(n):
    while n: n -= 1
    return n

def f2(n):
    for i in range(n):
        yield i
        if i == 2:
            return

def f3(n):
    t = 0
    for x in f2(n):
        t += x
    return [y for y in f2(n)]

def f4(n):
    try:
        f5(n)
    except ValueError:
        return f0(n)
    finally:
        n = 0

def f5(n):
    if n > 1:
        raise ValueError(n)
    return f5(n + 1)

def f6(n):
    g = f2(5)
    next(g)
    try:
        g.throw(KeyError)
    except KeyError:
        g.close()
    return sum(x for x in range(n))

def f7(n):
    return n if n < 1 else f7(n - 1)
"""


def gen_monitor(rng):
    """A real program under the real tracer; another tool of sys.monitoring writes down all events, for the model"""
    space = {}
    exec(compile(PROGRAMS, "<programs>", "exec"), space)
    codes, frames, raw, log, vals, excs, tbs, types_ = [], [], [], [], [], [], [], []
    for k in range(8):
        codes.append(space["f%d" % k].__code__)
    codes += [c for k in codes for c in k.co_consts if isinstance(c, types.CodeType)]
    answers = [[rng.choice([None, 1, 1, 3, 2]), rng.random() < .9, rng.random() < .2] for _ in codes]
    disable = [i for i in range(60) if rng.random() < rng.choice([0, .1, .5])]
    ix = lambda l, x: next((i for i, y in enumerate(l) if y is x), None)

    def number(l, x):
        i = ix(l, x)
        if i is None:
            i = len(l)
            l.append(x)
        return i

    def do(fun, frame, event, arg):
        k = ix(codes, frame.f_code)
        if k is None:
            return None
        if len(log) in disable:
            t.disable_current_event()
        log.append([fun.i, number(frames, frame), event, None if arg is None and event != "return" else ["exc", number(types_, arg[0]), number(excs, arg[1]), None if arg[2] is None else number(tbs, arg[2])] if event == "exception" else ("ret", arg)])
        a = answers[k]
        if a[0] is not None and event == "call":
            frame.f_trace_lines, frame.f_trace_opcodes = a[1:]
        return None if a[0] is None else Fun(a[0], do)

    def recorder(name):
        def cb(code, *args):
            if ix(codes, code) is None:
                return
            f = sys._getframe(1)
            chain, off = [], f.f_lasti
            while f:
                if ix(codes, f.f_code) is not None:
                    chain.append([number(frames, f), ix(codes, f.f_code)])
                f = f.f_back
            arg = None
            if name in ("PY_RETURN", "PY_YIELD"):
                arg = ["val", repr(args[1])]
            elif name == "JUMP":
                arg = ["jump", args[0], args[1], [list(x) for x in dis.findlinestarts(code)]]
                off = args[0]
            elif name in ("RAISE", "STOP_ITERATION"):
                e = args[1]
                arg = ["exc", number(excs, e), number(types_, e.__class__), None if e.__traceback__ is None else [number(tbs, e.__traceback__), []]]
            raw.append([name, chain, off, arg])
        return cb
    t = bdb._MonitoringTracer()
    MON.use_tool_id(5, "recorder")
    MON.use_tool_id(3, "first")
    try:
        for c in codes:  # a second tool that comes later makes the first lose its INSTRUCTION events (gh-157900), so there are two from the start
            MON.set_local_events(3, c, EV["PY_RETURN"])
        bits = 0
        for n, e in EV.items():
            MON.register_callback(5, e, recorder(n))
            bits |= e
        for c in codes:
            MON.set_local_events(5, c, bits & ~bdb._MonitoringTracer.GLOBAL_EVENTS)
        prog = [(space["f%d" % rng.randrange(8)], rng.randrange(5)) for _ in range(rng.randrange(1, 4))]
        MON.set_events(5, bdb._MonitoringTracer.GLOBAL_EVENTS)
        t.start_trace(Fun(0, do))
        for f, n in prog:
            try:
                r = f(n)
                if isinstance(r, types.GeneratorType):
                    list(r)
            except ValueError:
                pass
        t.stop_trace()
    finally:
        MON.free_tool_id(5)
        MON.free_tool_id(3)
        if MON.get_tool(0) is not None:
            MON.free_tool_id(0)
    for e in raw:
        if e[3] and e[3][0] == "val":
            e[3][1] = vals.index(e[3][1]) if e[3][1] in vals else vals.append(e[3][1]) or len(vals) - 1
    out = [[a, b, c, d if type(d) is not tuple else None if d[1] is None else ["val", vals.index(repr(d[1]))]] for a, b, c, d in log]
    # A returned None and an unwind look the same to the trace function: the model writes null for both
    SEEN["real events"] += len(raw)
    SEEN["real calls"] += len(log)
    return {"mod": "textlibs", "fn": "bd.monitor", "raw": raw, "answers": answers, "disable": disable, "_py": {"ok": out}, "none": vals.index("None") if "None" in vals else None}


def gen_backend(rng):
    """start_trace and stop_trace of a Bdb with the real sys.settrace and sys.monitoring"""
    mon = rng.random() < .5
    b = bdb.Bdb(backend="monitoring" if mon else "settrace")
    b.reset()
    out = []

    def look():
        t = b.monitoring_tracer
        g = sys.gettrace()
        m = t and t._enabled and MON.get_tool(0) == "bdbtracer" and MON.get_events(0) == t.GLOBAL_EVENTS and t._tracefunc
        out.append([g and ("trace_dispatch" if g == b.trace_dispatch else "other"), m and ("trace_dispatch" if m == b.trace_dispatch else "other") or None])
    b.start_trace()
    look()
    b.stop_trace()
    look()
    SEEN["real backends"] += 1
    return {"mod": "textlibs", "fn": "bd.backend", "mon": mon, "_py": {"ok": out}}


# ---- bpprint, Tdb, foo, bar, test and set_trace of the module ----
class File:
    """A file, 1 or 2, that logs each write; the script says what the write does to sys.stdout, or that it raises."""

    def __init__(self, i, log, script):
        self.i, self.log, self.script = i, log, script

    def write(self, text):
        a = self.script[len(self.log) % len(self.script)] if self.script else ""
        self.log.append([self.i, text])
        if a == "raise":
            raise OSError("full")
        if a:
            stdout(a, self.log, self.script)


def stdout(a, log, script):
    if a == "lost":
        if hasattr(sys, "stdout"):
            del sys.stdout
    else:
        sys.stdout = None if a == "none" else File(2 if a == "other" else 1, log, script)


class NoText:
    def __str__(self):
        raise KeyError("str")

    def __mul__(self, n):
        return self


def value(v):
    return {"int": lambda: unnum(v[1]), "text": lambda: v[1], "none": lambda: None, "bad": NoText}[v[0]]()


def unnum(x):
    return int(x, 16) if type(x) is str else x


def demo_case(case):
    old, cwd, log = sys.stdout, bdb.os.getcwd, []

    def go(f):
        stdout(case["std"], log, case["script"])
        try:
            r = f()
        except Exception as e:
            SEEN["demo " + type(e).__name__] += 1
            r = ["exc", type(e).__name__, list(e.args)]
        now = "lost" if not hasattr(sys, "stdout") else "none" if sys.stdout is None else "file" if sys.stdout.i == 1 else "other"
        sys.stdout = old
        return [r, log, now]
    try:
        if case["op"] == "bpprint":
            bdb.Breakpoint.clearBreakpoints()
            f, l, t, c, fu, en, ig, hi, nu = case["bp"]
            b = bdb.Breakpoint(f, unnum(l), t, c, fu)
            b.enabled, b.ignore, b.hits, b.number = en, unnum(ig), unnum(hi), unnum(nu)
            o = case["out"]
            return {"ok": go((lambda: b.bpprint()) if o is None else lambda: b.bpprint(File(o, log, case["script"])))}
        if case["op"] == "foo":
            return {"ok": go(lambda: bdb.foo(value(case["arg"])))}
        if case["op"] == "bar":
            return {"ok": go(lambda: str(bdb.bar(value(case["arg"]))))}
        if case["op"] == "tdb":
            linecache.clearcache()
            for f, l in case["files"]:
                linecache.cache[f] = (0, None, l, f)
            bdb.os.getcwd = lambda: case["cwd"]
            t = bdb.Tdb()
            t.reset()
            t.quitting, t.breaks = True, {"/q": [1]} if case["breaks"] else {}
            frame = types.SimpleNamespace(f_code=types.SimpleNamespace(co_name=case["name"], co_filename=case["file"]), f_lineno=unnum(case["line"]), f_globals={})
            m = case["meth"]
            args = {"call": (frame, value(case["arg"])), "line": (frame,), "return": (frame, value(case["arg"])), "exception": (frame, value(case["arg"]))}[m]
            before = sys.gettrace()
            sys.settrace(Fun(0, lambda *a: None))
            try:
                r = go(lambda: getattr(t, "user_" + m)(*args))
                on = sys.gettrace()
            finally:
                sys.settrace(before)
            return {"ok": r + [[t.quitting, t.stoplineno, on and "trace_dispatch", [[a, b] for a, b in t.fncache.items()]]]}
        return set_trace_case(case)
    finally:
        sys.stdout, bdb.os.getcwd = old, cwd


def set_trace_case(case):
    """The module's set_trace, called in real frames"""
    bdb.Breakpoint.clearBreakpoints()
    for f, l in case["bps"]:
        bdb.Breakpoint(f, l)
    given, chain, n = [], [], case["depth"]

    def go(i):
        f = sys._getframe()
        t, f.f_trace_lines, f.f_trace_opcodes = case["frames"][1 + i]
        if t:
            f.f_trace = lambda *a: None
        chain.insert(0, f)
        if i:
            go(i - 1)
        else:
            f = f.f_back
            while f:
                if f not in chain:
                    chain.append(f)
                f = f.f_back
            bdb.set_trace()
    old = bdb.sys
    bdb.sys = types.SimpleNamespace(settrace=given.append, _getframe=sys._getframe, monitoring=MON)
    try:
        go(n - 1)
    finally:
        bdb.sys = old
    d = given[-1].__self__
    frames = [next(iter(d.frame_trace_lines_opcodes))] + chain  # the first is the frame of set_trace
    ix = lambda f: None if f is None else next(i for i, x in enumerate(frames) if x is f)
    out = [None, [[f, list(l)] for f, l in d.breaks.items()], [ix(d.botframe), ix(d.stopframe), ix(d.returnframe), d.stoplineno, d.quitting, ix(d.cmdframe), d.cmdlineno, d.trace_opcodes, ix(d.enterframe), given[-1].__name__],
           [[f.f_trace is not None, f.f_trace_lines, f.f_trace_opcodes] for f in frames], [[ix(f), l, o] for f, (l, o) in d.frame_trace_lines_opcodes.items()]]
    assert frames[0].f_code is bdb.set_trace.__code__ and given[0] is None and len(given) == 2
    for f in chain:
        f.f_trace, f.f_trace_lines, f.f_trace_opcodes = None, True, False
    case["frames"] += [[False, True, False]] * (len(frames) - len(case["frames"]))
    bdb.Breakpoint.clearBreakpoints()
    return {"ok": out}


def gen_demo(rng):
    b = lambda p=.5: rng.random() < p
    op = rng.choice(["bpprint", "bpprint", "foo", "bar", "tdb", "tdb", "tdb", "set_trace"])
    case = {"mod": "textlibs", "fn": "bd.demo", "op": op, "std": rng.choice(["file", "file", "file", "file", "file", "none", "lost", "other"]), "script": rng.choice([[], [], [], [rng.choice(["", "", "", "raise", "none", "lost", "other"]) for _ in range(rng.randrange(1, 14))]])}
    ints = lambda: rng.choice([0, 1, 10, -3, rng.randrange(10**6), num(rng.choice(HUGE)), num(10**4299), num(10**400), num(1 - 10**4299)])
    if op == "bpprint":
        small = lambda: num(rng.choice(HUGE)) if b(.04) else rng.choice([0, 1, 2, 3, 12345])
        case |= {"out": rng.choice([None, None, 1, 2, 7]), "bp": [rng.choice(NAMES), small(), b(), rng.choice([None, "", "x > 1"]), rng.choice([None, "f"]), b(), small(), 0 if b() else abs_num(small()), abs_num(small())]}
    elif op in ("foo", "bar"):
        k = rng.random()
        case["arg"] = ["none"] if k < .1 else ["bad"] if k < .2 else ["text", rng.choice(["", "ab", "x\n"])] if k < .35 else ["int", ints()]
    elif op == "tdb":
        f = [n for n in NAMES if n[0] == "/" and "//" not in n]
        case |= {"meth": rng.choice(["call", "line", "line", "return", "exception"]), "name": rng.choice(["f", "", "<module>"]), "file": rng.choice(NAMES), "line": rng.choice([0, 1, 2, 3, 9, -1, num(rng.choice(HUGE))]), "cwd": rng.choice(["/", "/d", "/d/e"]),
                 "files": [[x, [rng.choice(["x = 1\n", "  y\t\n", "\n", " z", "\u3000w\x1f\n"]) for _ in range(rng.randrange(4))]] for x in {rng.choice(f), "/d/b.py"}], "breaks": b(), "arg": rng.choice([["none"], ["bad"], ["text", "(1, 2)"], ["int", ints()]])}
        case["files"].sort()
    else:
        case["depth"] = n = rng.randrange(1, 5)
        case |= {"bps": [[rng.choice(NAMES), rng.randrange(1, 5)] for _ in range(rng.randrange(5))], "frames": [[False, True, False]] + [[b(.3), b(.7), b(.3)] for _ in range(n)]}
        case["_py"] = set_trace_case(case)  # this adds the frames of the test itself to the case
    return case


def abs_num(x):
    return x.replace("-", "+") if type(x) is str else x


def gen_test(rng):
    """test() of the module, with the real sys.settrace. What trace_dispatch is given is kept, and what the program prints between."""
    import io
    out, events, frames = io.StringIO(), [], []
    at = [0]
    orig, old = bdb.Bdb.trace_dispatch, sys.stdout

    def text():
        t = out.getvalue()[at[0]:]
        if t:
            events.append(["text", [], frame_of(None), t])

    def frame_of(f):
        if f is None:
            return [None, 0, "", "", 0, False, [], None, False, False, True]
        c = f.f_code
        return [None, f.f_lineno, c.co_filename, c.co_name, c.co_firstlineno, bool(c.co_flags & 0x2a0), [], f.f_globals.get("__name__"), False, False, True]

    def dispatch(self, frame, event, arg):
        if self.quitting:
            return orig(self, frame, event, arg)
        text()
        chain, f = [], frame
        while f:
            chain.append(f)
            f = f.f_back
        for f in reversed(chain):
            if not any(f is x for x in frames):
                frames.append(f)
        events.append([event, [next(i for i, x in enumerate(frames) if x is f) for f in chain], frame_of(frame), str(arg)])
        try:
            return orig(self, frame, event, arg)
        finally:
            at[0] = len(out.getvalue())
    bdb.Breakpoint.clearBreakpoints()
    bdb.Tdb.trace_dispatch = dispatch
    sys.stdout = out
    try:
        r = bdb.test()
    finally:
        sys.stdout = old
        del bdb.Tdb.trace_dispatch
    t = sys.gettrace()
    text()
    SEEN["real test()"] += 1
    used = sorted({e[2][2] for e in events if e[2][2] and e[2][2][0] != "<"})
    return {"mod": "textlibs", "fn": "bd.demo", "op": "test", "events": events, "files": [[f, linecache.getlines(f)] for f in used], "cwd": bdb.os.getcwd(), "_py": {"ok": [r, out.getvalue(), t]}}


def gen_op(rng, nf, inner):
    f, l, n = rng.choice(NAMES[:5] * 3 + NAMES), rng.randrange(-1, 8), rng.randrange(nf)
    if rng.random() < .6:
        f = rng.choice(NAMES[:3])
    b = lambda p=.5: rng.random() < p
    if b(.03):
        l = num(rng.choice(HUGE))
    nr = rng.choice([[num(x)] for x in HUGE] + ["1" * 4300, "1" * 4301]) if b(.03) else rng.choice([None, "", "0", "x", " 1 ", "+2", "-1", "1_0", "\u0663", "99999999999999999999", [0], [-1], [1], [2], [3], [4], [-2], [-9]] + ["1", "2", "3", "4", "5"] * 3)
    cmd = [["until", n, rng.choice([None, None, l])], ["step"], ["step"], ["stepinstr"], ["next", n], ["next", n], ["return", n], ["continue", rng.choice([None, n, n])], ["quit"]]
    brk = [["set", f, l, b(.3), rng.choice(CONDS), rng.choice([None, None, "", "f", "g"])]] * 6 + [["clear", f, l], ["clear", f, l], ["clearnum", nr], ["clearnum", nr], ["clearfile", f], ["clearall"]]
    k = rng.randrange(8)
    if k == 0:
        return rng.choice(cmd)
    if k <= 2:
        return rng.choice(brk)
    if k == 3 or inner:
        return rng.choice([["enable", rng.randrange(5)], ["disable", rng.randrange(5)], ["ignore", rng.randrange(5), rng.choice([-1, 0, 1, 2, 1000])], ["ignore", rng.randrange(5), l], ["hits", rng.randrange(5), l if type(l) is int and l >= 0 or l in (num(HUGE[0]), num(HUGE[1])) else 1], ["mk", f, l], ["switch", b()], ["line", n, l], ["line", n, l], ["line", n, l]] + ([["raise"], ["quitexc"]] if inner else [["cd", rng.choice(["/", "/d", "//", "/d/e"])], ["load"]]))
    if k == 4 and b(.3):
        return rng.choice([["settrace", n, rng.choice([None, n, rng.randrange(nf)])], ["settrace", n, None], ["resetbdb"], ["newbdb", rng.choice([None, [], ["m"], ["*", "z"]]), rng.choice(["settrace", "monitoring", "settrace", "monitoring", "", "x'"])]]
                          + [["run", rng.choice(["run", "runctx", "runeval", "runcall"]), b(), b(), b(.1), [gen_op(rng, nf, True) for _ in range(rng.randrange(4))], [rng.randrange(9) for _ in range(rng.randrange(3))], [[x, rng.randrange(9)] for x in ("k", "a", "self_") if b(.4)]]] * 4 + [["number", rng.randrange(5), num(rng.choice([3, 7, HUGE[0], HUGE[1], HUGE[4]]))]])
    if k == 4:
        return rng.choice([["getnum", nr], ["get", f, l], ["gets", f, l], ["getfile", f], ["canonic", f], ["format", rng.randrange(4)], ["prune", f, l]] + [["reset"], ["deleteMe", rng.randrange(5)]] * b(.2))
    if k == 5:
        v = rng.choice(["v", 7, [1, 2], "x" * 60])
        t = [[rng.randrange(nf), rng.randrange(9)] for _ in range(rng.randrange(4))]
        s = rng.choice([None, n, n, n])
        if t and s is not None and b():
            t[0][0] = s
        return rng.choice([["stop", n], ["break", n], ["break", n], ["any", n], ["stack", s, t], ["stack", s, t], ["entry", n, rng.choice([None, l, l]), *rng.choice([(None, ": "), (reprlib.repr(v), "\n-> ")]), v]])
    e = rng.choice(["line"] * 5 + ["call", "call", "return", "return", "exception", "exception", "opcode", "what"])
    return ["event", n, e, rng.choice([None, "a"]) if e == "call" else "r" if e == "return" else [rng.choice(["StopIteration", "GeneratorExit", "ValueError"]), b()] if e == "exception" else None]


def gen_case(rng):
    k = rng.random()
    if k < .2:
        return gen_tracer(rng)
    if k < .25:
        return gen_monitor(rng)
    if k < .26:
        return gen_backend(rng)
    if k < .4:
        return gen_demo(rng)
    if k < .401:
        return gen_test(rng)
    nf = rng.randrange(1, 6)
    frames = []
    for i in range(nf):
        lines = sorted(rng.sample(range(1, 8), rng.randrange(1, 6)))
        frames.append([rng.choice([None] + [i - 1] * 6 + list(range(i))) if i else None, rng.choice(lines + [0]), rng.choice(NAMES[:3] * 3 + NAMES), rng.choice(["f", "f", "g", "<module>", ""]), rng.choice([lines[0], lines[0], 1, 3]), rng.random() < .3, lines,
                       rng.choice([None, "m", "m", "pkg.sub", ""]), rng.random() < .3, rng.random() < .2, rng.random() < .8])
    file = lambda n: ["l%d\n" % i if i % 3 else rng.choice(["  x = %d \n" % i, "\t\x1f\n", "\n"]) for i in range(1, n + 1)]
    files = [["/a.py", file(7)], ["/d/b.py", file(6)], ["/b.py", file(4)], ["<x>", file(3)]]
    scripts = [[gen_op(rng, nf, True) for _ in range(rng.choice([0, 1, 1, 2, 3]))] for _ in range(8)]
    return {"mod": "textlibs", "fn": "bd.run", "frames": frames, "files": files, "base": rng.random() < .2, "scripts": scripts, "ops": [gen_op(rng, nf, False) for _ in range(rng.randrange(1, 26))],
            "skip": rng.choice([[]] * 4 + [["m"], ["pkg.*", "z"], ["?"], ["*"]]), "mon": rng.random() < .4, "on": rng.random() < .8, "tool": rng.random() < .5, "cwd": rng.choice(["/", "/d", "/d/e"]), "bot": rng.choice([None, 0, 0, 0, rng.randrange(nf)]),
            "saved": [[i, rng.random() < .5, rng.random() < .5] for i in range(nf) if rng.random() < .3]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print("seen:", sorted(SEEN.items()))
