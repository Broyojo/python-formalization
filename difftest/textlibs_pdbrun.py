"""The commands of pdb that move in the stack and that let the program run: cases for difftest/textlibs_pdb.py.

The methods are those of a real Pdb, with the real bdb, shlex, linecache and reprlib. The frames are objects with the attributes that pdb and bdb read, so that any chain, any line and any answer to an assignment of f_lineno can be tried.
signal.signal, input, sys.settrace and the frame that sys._getframe gives in bdb are replaced; sys.argv and sys.ps1 are the real ones, set for the case."""

import bdb
import cmd
import inspect
import io
import linecache
import os
import pdb
import sys
import types

from textlibs_pdbcmds import D, FILES, METHODS, big, codes, doc, line


# The bdb model has an int for each line; this one stands for None, and is only compared where bdb keeps it.
NOLINE = -777


class Frame:
    def __init__(self, i, back, lineno, code, ops, lns, trace, globals_, rv, jumps):
        self.i, self.f_back, self.l, self.f_code, self.f_trace_opcodes, self.f_trace_lines, self.t = i, back, lineno, code, ops, lns, trace
        self.f_globals, self.f_locals, self.jumps = globals_, {} if rv is None else {"__return__": rv}, jumps

    @property
    def f_lineno(self):
        return self.l

    @f_lineno.setter
    def f_lineno(self, n):
        if self.l is None:  # frame_lineno_set: only a 'line' event lets it, and a line event has a line
            raise ValueError("can only jump from a 'line' trace event")
        r = self.jumps[n] if n in self.jumps else n
        if isinstance(r, BaseException):
            raise r
        self.l = r

    @property
    def f_trace(self):
        return "f" if self.t else None

    @f_trace.setter
    def f_trace(self, v):
        self.t = v is not None

    @f_trace.deleter
    def f_trace(self):
        self.t = False


class Value:
    def __init__(self, r):
        self.r = r

    def __repr__(self):
        if isinstance(self.r, BaseException):
            raise self.r
        return self.r


def exc(e):
    return ["exc", [type(e).__name__, [str(x) for x in e.args]]]


def int_text(rng):
    return rng.choice(["", "0", "1", "2", "3", "-1", "-2", "-9", "7", "99", " 2 ", "1_0", "٣", "x", "1.0", "+1", "1 2", "9" * 4300, "9" * 4301, "%s", "'", "é\n", str(2**63), "\\"])


def argument(rng):
    return rng.choice([""] * 6 + ["x", "1", " ", "é%s"])


def op(rng, n):
    k = rng.choice(["where", "where", "trace", "entry", "select", "up", "up", "down", "down", "until", "until", "step", "next", "return", "continue", "continue", "run", "run", "jump", "jump", "jump", "quit", "quit", "EOF", "conv", "hits", "onecmd", "onecmd"])
    if k in ("where", "up", "down", "until", "jump"):
        return [k, int_text(rng)]
    if k == "trace":
        return [k, rng.choice([None, [None], [0], [1], [-1], [2], [-2], [50], [-50], [10**30]])]
    if k == "entry":
        return [k, rng.randrange(n), rng.choice([None, 0, 1, 2, 3, 6, 9, 10**4299, 10**4300]), rng.choice([None, None, ": ", "", "(", "\n% "])]
    if k == "select":
        return [k, rng.choice([-1, 0, 1, 2, 3, 9])]
    if k == "run":
        return [k, rng.choice(["", "", "a b", "'a b' c", "'a", "\"x\\\"y\" z", "a\\", " ", "é", "#c d", "a 'b", "''", "%s '"])]
    if k == "conv":
        return [k, rng.randrange(n), rng.choice(["_frame", "a", "é"]), rng.randrange(n)]
    if k == "hits":
        return [k]
    if k == "onecmd":
        return [k, rng.choice(["_pdbcmd_x a  b ", "_pdbcmd_x", "_pdbcmd_y a ", "_pdbcmd", "_pdbcmd! x", "_pdbcmdé", " _pdbcmd_x a", line(rng), line(rng)]), rng.choice([None, None, ["ValueError", ["v"]], ["KeyboardInterrupt", []]])]
    return [k, argument(rng)]


def steps(rng, seen):
    n = rng.randrange(1, 6)
    globals_ = [{"__name__": "m%d" % i} for i in range(3)]
    jumps = {}
    for x in [0, 1, 2, 3, 7, -1, 99, 10, 10**4300 - 1, 2**63]:
        jumps[x] = rng.choice([x, x, x + 1 if x < 99 else x, ValueError("can't jump into the middle of a block"), ValueError("line %s comes before the current code block" % (x if x < 100 else "big"))] + [ValueError(), RuntimeError("r")] * (rng.random() < .3))
    for x in (-2, -9):
        jumps[x] = ValueError("line %d comes before the current code block" % x)
    frames, raw = [], []
    for i in range(n):
        c = [rng.choice([D + "/a.py", D + "/pkg/b.py", "a.py", "<string>", "", "/nope.py", D + "/empty.py", "./a.py"]), rng.choice(["f", "<module>", "", "é"]), 1, rng.random() < .3, []]
        code = types.SimpleNamespace(co_filename=c[0], co_name=c[1], co_firstlineno=1, co_flags=rng.choice([0x20, 0x80, 0x200]) if c[3] else 3, co_lines=lambda: [])
        back = None if i == 0 or rng.random() < .1 else i - 1
        l, tr, ops, lns = rng.choice([1, 2, 3, 6, 9]), rng.random() < .5, rng.random() < .3, rng.random() < .7
        l = None if rng.random() < .15 else l
        rv = rng.choice([None, None, None, "None", "'r'", "é", "x" * 25, KeyboardInterrupt(), KeyboardInterrupt()])
        g = rng.randrange(3)
        frames.append(Frame(i, None if back is None else frames[back], l, code, ops, lns, tr, globals_[g], None if rv is None else Value(rv), jumps))
        raw.append(([back, NOLINE if l is None else l, *c, globals_[g]["__name__"], tr, ops, lns], g, exc(rv) if isinstance(rv, BaseException) else rv))
    pick = lambda: rng.choice([None] + list(range(n)))
    bot, enter, caller, opcodes, current, breaks = pick(), pick(), pick(), rng.random() < .3, rng.choice([None, 0, 1, 1, 2]), rng.random() < .5
    saved = [[i, rng.random() < .5, rng.random() < .5] for i in range(n) if rng.random() < .3]
    stack = [[i, rng.choice([frames[i].l, frames[i].l, None, 10**4299, 10**4300] if rng.random() < .2 else [frames[i].l])] for i in range(n)] if rng.random() < .95 else []
    index = rng.choice([0, max(0, len(stack) - 1), max(0, len(stack) - 1), rng.randrange(len(stack)) if stack else 0])
    cur = stack[index][0] if stack and rng.random() < .9 else rng.choice([None, None, 0])
    mode, nosigint, colorize, queue, lastcmd = rng.choice([None, "cli", "inline", "inline"]), rng.random() < .5, rng.random() < .4, rng.choice([[], ["x"]]), rng.choice(["", "n", "p é"])
    cmds = rng.choice([[], [[1, ["p x", "c"]]], [[1, []], [2, ["silent"]]]])
    argv, prompt, defining = rng.choice([[], ["prog"], ["prog", "old", "é"]]), rng.choice(["(Pdb) ", ""]), rng.random() < .3
    bnum = rng.choice([None, 1, 2])
    replies = [rng.choice(["y", "Y ", "n", " N\n", "", "yes", "no", "x", "\u0130", EOFError(), KeyboardInterrupt(), "n", "y"]) for _ in range(rng.randrange(5))]
    sig, ps1, prefix = rng.choice([None, None, ValueError("signal only works in main thread"), OSError("o")]), rng.random() < .3, rng.choice(["\n-> ", "\n-> ", ": "])
    ops = [op(rng, n) for _ in range(rng.randrange(1, 7))]

    out = io.StringIO()
    p = pdb.Pdb(stdin=io.StringIO(), stdout=out, readrc=False, nosigint=nosigint, mode=mode, backend="settrace")
    ix = lambda f: None if f is None else f.i
    ln = lambda f: NOLINE if f is not None and f.l is None else None
    fr = lambda i: None if i is None else frames[i]
    p.botframe, p.enterframe, p.trace_opcodes, p.currentbp, p.breaks = fr(bot), fr(enter), opcodes, current, {"f": [1]} if breaks else {}
    p.frame_trace_lines_opcodes = {frames[i]: (a, b) for i, a, b in saved}
    p.stopframe = p.returnframe = p.cmdframe = p.cmdlineno = None
    p.stoplineno, p.quitting = 0, False
    p.stack, p.curindex, p.curframe, p.lineno = [(frames[i], l) for i, l in stack], index, fr(cur), 5
    p.colorize, p.cmdqueue, p.lastcmd, p.commands, p.prompt, p.commands_defining, p.commands_bnum = colorize, list(queue), lastcmd, {k: list(v) for k, v in cmds}, prompt, defining, bnum
    p._colorize_code = lambda t: "<" + t + ">"
    docs = {}
    for k in ["step", "next", "return", "continue", "jump"]:
        def fake():
            pass
        fake.__doc__ = getattr(pdb.Pdb, "do_" + k).__doc__ if rng.random() < .3 else None if rng.random() < .2 else doc(rng)
        fake.__name__ = getattr(pdb.Pdb, "do_" + k).__name__
        setattr(p, "do_" + k, fake)
        docs["do_" + k] = inspect.getdoc(fake)
    state = {"on": True, "handler": 1, "replies": list(replies)}
    handlers = {p.sigint_handler: 0}

    def signal_(s, h):
        assert s == 2
        if sig is not None:
            raise sig
        old = state["handler"]
        state["handler"] = handlers[h]
        return old

    def settrace(f):
        assert f is None
        state["on"] = False

    def input_(q):
        assert q == "Quitting pdb will kill the process. Quit anyway? [y/n] "
        r = state["replies"].pop(0) if state["replies"] else EOFError()
        if isinstance(r, BaseException):
            raise r
        return r
    files = {}
    real = linecache.getlines

    def spy(name, g=None):
        assert type(g) is dict and "__name__" in g
        files[name] = list(real(name, None))
        return files[name]

    def do(o):
        k, a = o[0], o[1:]
        f = lambda name, *x: getattr(pdb.Pdb, name)(p, *x)
        if k == "trace":
            return f("print_stack_trace", *([] if a[0] is None else a[0]))
        if k == "entry":
            return f("print_stack_entry", (frames[a[0]], a[1]), *([] if a[2] is None else [a[2]]))
        if k == "select":
            return f("_select_frame", a[0])
        if k == "conv":
            return f("set_convenience_variable", frames[a[0]], a[1], frames[a[2]])
        if k == "hits":
            return f("bp_commands", None)
        if k == "onecmd":
            def say(w, r):
                def go(t):
                    out.write(w + t + "\n")
                    if a[1]:
                        raise {"ValueError": ValueError, "KeyboardInterrupt": KeyboardInterrupt}[a[1][0]](*a[1][1])
                    return r
                return go
            base = say("base:", 7)
            cmd.Cmd.onecmd, old = lambda self, t: base(t), cmd.Cmd.onecmd
            p._pdbcmd_x = say("x:", 8)
            try:
                return f("onecmd", a[0])
            finally:
                cmd.Cmd.onecmd = old
        return f("do_" + k, a[0])

    def look():
        return [[ix(p.stopframe), ix(p.returnframe), big(p.stoplineno), p.quitting, ix(p.cmdframe), big(p.cmdlineno) if ln(p.cmdframe) is None else NOLINE if p.cmdlineno is None else ["a line"], p.trace_opcodes, p.currentbp, state["on"]],
                [[big(NOLINE if f.l is None else f.l), f.t, f.f_trace_opcodes, f.f_trace_lines] for f in frames], [f.i for f in p.frame_trace_lines_opcodes],
                [[[f.i, big(l)] for f, l in p.stack], p.curindex, ix(p.curframe), p.lineno, p._user_requested_quit, list(p.cmdqueue), p.lastcmd],
                [[k, list(v)] for k, v in p.commands.items()], [[i, [[k, v.i] for k, v in globals_[i]["__pdb_convenience_variables"].items()]] for i in ORDER],
                list(sys.argv), state["handler"], pdb.Pdb._previous_sigint_handler, len(state["replies"])]
    ORDER = []

    def order():
        for i, g in enumerate(globals_):
            if "__pdb_convenience_variables" in g and i not in ORDER:
                ORDER.append(i)
    res = []
    keep = pdb.signal, bdb.sys, sys.argv, os.getcwd(), pdb.line_prefix, pdb.Pdb._previous_sigint_handler
    pdb.signal, pdb.input, pdb.line_prefix = types.SimpleNamespace(signal=signal_, SIGINT=2), input_, prefix
    bdb.sys = types.SimpleNamespace(settrace=settrace, _getframe=lambda: types.SimpleNamespace(f_back=fr(caller)))
    sys.argv, pdb.Pdb._previous_sigint_handler = list(argv), None
    if ps1:
        sys.ps1 = "> "
    linecache.clearcache()
    linecache.getlines = spy
    os.chdir(D)
    try:
        for o in ops:
            out.seek(0)
            out.truncate()
            try:
                r = do(o)
            except BaseException as e:
                if type(e) in (KeyError, NameError) and o[0] != "onecmd":
                    raise
                r = ["exc", type(e).__name__, [] if type(e) is KeyError else [str(x) for x in e.args]]
            order()
            seen[o[0] + " " + (r[1] if type(r) is list else "ok")] += 1
            text = out.getvalue()
            for m in ("Jump failed", "Invalid count", "Invalid frame", "Oldest", "Newest", "is smaller", "Cannot run", "is disabled", "bottom frame", "lineno is None"):
                if m in text:
                    seen["says " + m] += 1
            res.append([r, text, look()])
    finally:
        linecache.getlines = real
        linecache.clearcache()
        os.chdir(keep[3])
        pdb.signal, bdb.sys, sys.argv, _, pdb.line_prefix, pdb.Pdb._previous_sigint_handler = keep
        del pdb.input
        if ps1:
            del sys.ps1
    wire = lambda o: [o[0], None if o[1] is None else [big(o[1][0])]] if o[0] == "trace" else [o[0], o[1], big(o[2]), o[3]] if o[0] == "entry" else o
    every = {x: x for x in range(-60, 60)} | jumps
    # one table for the model: the pairs of a trace argument are [value]
    ops_ = [["trace", None if o[1] is None else o[1][0], o[1] is not None] if o[0] == "trace" else o for o in map(wire, ops)]
    return codes({"mod": "textlibs", "fn": "pdb.steps", "ops": ops_, "frames": [r[0] for r in raw], "globals": [r[1] for r in raw], "rvs": [r[2] for r in raw], "files": list(files.items()),
                  "jumps": [[big(k), exc(v) if isinstance(v, BaseException) else big(v)] for k, v in every.items()], "docs": list(docs.items()), "methods": list(METHODS.items()), "caller": caller, "sigErr": None if sig is None else exc(sig)[1], "ps1": ps1, "prefix": prefix,
                  "cwd": D, "bdb": [bot, enter, opcodes, current, breaks, saved],
                  "pdb": [[[i, big(l)] for i, l in stack], index, cur, 5, mode, nosigint, colorize, queue, lastcmd, cmds, argv, [exc(r) if isinstance(r, BaseException) else r for r in replies], prompt, defining, bnum], "noLines": [f.i for f in frames if f.l is None], "_py": res})
