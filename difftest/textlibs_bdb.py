"""Differential test of Lib/bdb.py: random programs of breakpoints, commands and events on one Bdb, against the model.

    python3 difftest/textlibs_bdb.py --cases 20000 --seed 1

A case has frames, files, the scripts of the user methods (which give commands, set breakpoints, or raise) and up to 25 operations. Compared are the answer or exception (type and arguments) of each, and at the end the whole state: Breakpoint.next,
bplist, bpbynumber, every Breakpoint, all fields of the Bdb, f_trace, f_trace_opcodes and f_trace_lines of the frames, and the calls of the user methods. The Bdb, Breakpoint, linecache, reprlib and fnmatch are the real ones. The frames are objects
with the attributes that the module reads, so that any chain and any line can be tried; sys.settrace and sys._getframe of the module are replaced for this.
The tracer of the monitoring backend is replaced by one that logs its calls, and what its start_trace is given; so is what sys.settrace is given. Some ints have 4300, 4301 or 5001 digits. run, runctx, runeval and runcall run a program that follows a script, by the real exec and eval."""

import collections
import linecache
import reprlib
import sys
import types

import bdb
import common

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
