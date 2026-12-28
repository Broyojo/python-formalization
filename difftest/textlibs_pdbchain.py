"""What pdb does with a line before it runs, with a chain of exceptions, and at a stop, with what the Bdb calls: cases for difftest/textlibs_pdb.py.

The methods are those of a real Pdb; the frames, tracebacks and exceptions have the attributes that pdb reads, so that any chain can be tried, one that is a circle too. dis.findlinestarts and tokenize are the real ones; what they give goes to the model. ==, repr and os.path.getmtime get random answers or exceptions, written down in order as in textlibs_pdbshow.py."""

import bdb
import dis
import io
import linecache
import os
import pdb
import token
import tokenize
import types

from textlibs_pdbcmds import big, codes
from textlibs_pdbshow import World

FILES = {"/a.py": ["x = 1\n", "  y\n", "\n", "z -> 1\n"], "/b.py": ["b\n"], "<string>": [], "c.py": ["c\n"] * 9}
LINES = ["$a", "$a + $b", "p $a", "x = '$a'", "$", "$ a", "$$a", "$a$b", "a$b.c", "$1", "$a.$b", "f($x, '$y') # $z", "'$a", "(", "($a", "$é = 1", "x", "", "  $a  ", "\t$a", "$if", "f'{$a}'", "$a\n$b", "\"\"\"$a", "$a ? $b", "!$a", "[$_frame, $a_1]", "$a;; $b", "$a\\", "x\x00$a", "$a )"]
WORDS = ["a", "b", "p", "%1", "%2", "x", "alias", "$a", ";;", "'q;;r'", "é", "%*", "n;;s", ";;", "a b", "c", "\u3000", "%1%2"]
BODIES = ["p %1", "p %*", "%*", "%1", "%2 %1", "b %1", "b %*", "n;; s", "c", "p %1;;%*", "alias z %1", "x", "p $a", "p '%1' %3", "%1 %2 %3 %4 %5 %6 %7 %8 %9", "%10", "a%1", "é", "%%1", "%1 %1 %*"]


class Frame(types.SimpleNamespace):
    __hash__ = object.__hash__


class Value:
    def __init__(self, i):
        self.i = i

    def __repr__(self):
        return f"v{self.i}"


def chain(rng, seen):
    w = World(rng)
    n = rng.randrange(1, 5)
    globals_ = [{"__name__": "k" if i else "m"} for i in range(3)]
    frames, raw = [], []
    for i in range(n):
        back = None if i == 0 or rng.random() < .15 else rng.randrange(i)
        lines = [(2 * j, 2 * j + 2, rng.choice([1, 2, 3, 9, None])) for j in range(rng.randrange(5))]
        code = types.SimpleNamespace(co_filename=rng.choice(list(FILES)), co_name="f", co_flags=3, co_lines=lambda lines=lines: iter(lines), co_firstlineno=1)
        g = rng.randrange(3)
        frames.append(Frame(i=i, f_back=None if back is None else frames[back], f_lineno=rng.choice([1, 2, 4, 7]), f_code=code, f_globals=globals_[g], f_locals={}, f_trace=None, f_trace_opcodes=False, f_trace_lines=True))
        raw.append([back, frames[i].f_lineno, code.co_filename, g])

    def make_tb():
        if rng.random() < .25:
            return None, None
        t, wire = None, []
        for _ in range(rng.randrange(1, 4)):
            f = rng.choice(frames)
            t = types.SimpleNamespace(tb_frame=f, tb_lineno=rng.choice([1, 2, 5]), tb_lasti=rng.randrange(-1, 10), tb_next=t)
            wire.insert(0, [f.i, t.tb_lineno, [list(x) for x in dis.findlinestarts(f.f_code)], t.tb_lasti])
        return t, wire

    class X(Exception):
        def __init__(self, i, d):
            self.i, self.d = i, d
        __cause__ = property(lambda self: self.d["cause"])
        __context__ = property(lambda self: self.d["context"])
        __suppress_context__ = property(lambda self: self.d["suppress"])
        __traceback__ = property(lambda self: self.d["tb"])
        __hash__ = object.__hash__

        def __eq__(self, other):
            b = rng.random() < .1
            return w.ask("same", [self.i, other.i], lambda: (b, b), .04)

        def __repr__(self):
            t = rng.choice(["X()", "X(%d)" % self.i, "é" * 80, "x" * 81, "y" * 200])
            return w.ask("repr", [self.i], lambda: (t, t), .1)
    m = rng.randrange(1, 7)
    xs = [X(i, {}) for i in range(m)]
    rawx = []
    for i, x in enumerate(xs):
        t, wire = make_tb()
        far = lambda: rng.choice([None, i + 1 if i + 1 < m else None, i + 1 if i + 1 < m else None, rng.randrange(m)])
        c, k, s = far(), far(), rng.random() < .3
        x.d.update(cause=None if c is None else xs[c], context=None if k is None else xs[k], suppress=s, tb=t)
        rawx.append([c, k, s, wire])
    out = io.StringIO()
    p = pdb.Pdb(stdin=io.StringIO(), stdout=out, readrc=False, nosigint=True, backend="settrace")
    fr = lambda i: None if i is None else frames[i]
    pick = lambda: rng.choice([None] + list(range(n)))
    bot, cur = pick(), pick()
    word = lambda: "".join(rng.choice(["", " ", " ", "  ", "\t"]) + rng.choice(WORDS) for _ in range(rng.randrange(6)))
    names = rng.sample(["a", "b", "x", "p", "é", "c", "alias"], rng.randrange(5))
    aliases = [[k, rng.choice(BODIES)] for k in names]
    queue, rc = rng.choice([[], ["q1"], ["q1", "q2"]]), [rng.choice(["p 1", "", "  ", "# c", " #d", "x # y", "\n", "n\n"]) for _ in range(rng.randrange(4))]
    task, held = rng.choice([None, 500]), [rng.randrange(m) for _ in range(rng.randrange(1, 4))] if rng.random() < .8 else []
    held_ix = rng.randrange(len(held)) if held else 0
    mtimes = [[f, rng.randrange(3)] for f in FILES if rng.random() < .3]
    conv = [[g, [["old", 7]]] for g in range(3) if rng.random() < .4]
    depth = rng.choice([999, 999, 999, 1, 2, 3, 4, 0])
    if depth != 999:
        p.MAX_CHAINED_EXCEPTION_DEPTH = depth
    p.botframe, p.curframe, p.aliases, p.cmdqueue, p.rcLines, p._current_task = fr(bot), fr(cur), dict(aliases), list(queue), list(rc), task and types.SimpleNamespace(i=task)
    p.lineno = 5
    p._chained_exceptions, p._chained_exception_index, p._file_mtime_table = tuple(xs[i] for i in held), held_ix, {f: float(t) for f, t in mtimes}
    p.stack, p.curindex, p.tb_lineno, p.fncache = [], 0, {}, {}
    stopf, stopl, enter, opcodes, current, skip = pick(), rng.choice([-1, 0, 2, 4]), rng.choice([None, None, rng.randrange(n)]), rng.random() < .4, rng.choice([None, 0, 1, 2]), rng.choice([[], [], [], ["m"], ["k", "m"]])
    main = rng.choice(list(FILES))
    main = main if main[:1] in "/<" else os.getcwd() + "/" + main
    waits, allow, previous, cmds = rng.random() < .3, rng.random() < .3, rng.choice([None, 3, 7]), rng.choice([[], [[1, ["p x", "c"]]], [[1, []], [2, ["silent"]]]])
    p.stopframe, p.stoplineno, p.enterframe, p.trace_opcodes, p.skip, p._wait_for_mainpyfile, p.mainpyfile, p.allow_kbdint, p.commands, p.lastcmd = fr(stopf), stopl, fr(enter), opcodes, set(skip) or None, waits, main, allow, dict(cmds), "z"
    p.breaks = {}
    if current is not None:
        p.currentbp = current
    on, now = [False], {}

    class Handler:
        def __init__(self, i):
            self.i = i

        def __bool__(self):  # 7 is like SIG_DFL, which is 0
            return self.i != 7

    def set_signal(number, h):
        if now["sig"] is not None:
            raise now["sig"]
        on[1:] = [h.i]

    def current_task():
        if isinstance(now["task"], BaseException):
            raise now["task"]
        return now["task"] and types.SimpleNamespace(i=now["task"])

    def format_only(e):
        l = rng.choice([["X: a\n"], ["  ^\n", " X: b \n"], ["é"], [""]])
        return w.ask("lines", [e.i], lambda: (l, l), .1)
    wire_e = lambda e: None if e is None else [type(e).__name__, [str(x) for x in e.args]]
    maybe = lambda r: rng.choice([ValueError("v"), KeyboardInterrupt(), OSError("o")]) if rng.random() < r else None
    for g, l in conv:
        globals_[g]["__pdb_convenience_variables"] = {k: types.SimpleNamespace(i=v) for k, v in l}

    def op():
        k = rng.choice(["vars", "vars", "precmd", "precmd", "precmd", "precmd", "chain", "chain", "chain", "hold", "forget", "reset", "save", "setup", "setup", "exceptions", "exceptions", "exceptions", "exceptions"] + ["interaction"] * 5 + ["task", "sigint", "sigint", "set_trace", "set_trace"] + ["user"] * 8)
        if k == "vars":
            return [k, rng.choice(LINES)], None
        if k == "precmd":
            return [k, word() if rng.random() < .8 else rng.choice(LINES)], None
        if k == "chain":
            if rng.random() < .8:
                return [k, ["x", rng.randrange(m)]], None
            t, wire = make_tb()
            return [k, ["t", wire]], t
        if k == "hold":
            return [k, [rng.randrange(m) for _ in range(rng.randrange(4))], rng.choice([None, ["ValueError", ["v"]]])], None
        if k == "save":
            return [k, pick()], None
        if k == "setup":
            t, wire = make_tb()
            return [k, pick(), wire], t
        if k == "exceptions":
            return [k, rng.choice(["", "", "0", "0", "1", "2", " 1 ", "-1", "9", "x", "1.0", "1_0", "9" * 4301])], None
        if k in ("interaction", "task"):
            t = rng.choice([None, None, 501, RuntimeError("no loop"), RecursionError("deep"), ValueError("t")])
            tw = [wire_e(t), isinstance(t, RuntimeError)] if isinstance(t, BaseException) else t
            if k == "task":
                return [k, tw], t
            tb, wire = make_tb()
            x = ["x", rng.randrange(m)] if rng.random() < .4 else ["t", wire]
            e, sig = maybe(.2), rng.choice([None, None, None, ValueError("main thread"), TypeError("sig")])
            f = pick()
            return [k, f, x, rng.choice(["empty", "more", "first", "stay"]), wire_e(e), tw, wire_e(sig)], (tb, e, t, sig)
        if k == "sigint":
            return [k, pick(), rng.randrange(n)], None
        if k == "set_trace":
            return [k, pick(), rng.choice([None, [], ["p 1", "# x"]]), rng.randrange(n)], None
        if k == "user":
            tb, wire = make_tb()
            e = maybe(.2)
            return [k, rng.choice(["call", "line", "line", "return", "exception"]), rng.randrange(n), rng.randrange(m), rng.randrange(2), wire, rng.random() < .3, wire_e(e)], (tb, e)
        return [k], None
    ops = [op() for _ in range(rng.randrange(1, 7))]
    # an alias that leads to itself never ends in pdb; no such line is run
    tokens = {}
    real_tokens = tokenize.generate_tokens

    class Endless(BaseException):
        pass

    def generate(readline):
        text = readline.__self__.getvalue()
        l = tokens[text] = [[], None]
        try:
            for t in real_tokens(io.StringIO(text).readline):
                l[0].append([t.type == token.OP, t.type == token.NAME, t.string, list(t.start), list(t.end)])
                yield t
        except Exception as e:
            l[1] = [type(e).__name__, [str(x) for x in e.args]]
            raise

    class Aliases(dict):
        """The aliases; a ninth use within one command shows a line that would go on for ever, and may double at each use"""
        used = 0

        def __getitem__(self, k):
            Aliases.used += 1
            if Aliases.used > 8:
                raise Endless
            return dict.__getitem__(self, k)
    p.aliases = Aliases(aliases)

    def getmtime(name):
        t = rng.randrange(3)
        return w.ask("mtime", [name], lambda: (t, float(t)))

    def do(o, t):
        k, a = o[0], o[1:]
        f = lambda name, *x: getattr(pdb.Pdb, name)(p, *x)
        if k == "vars":
            return f("_replace_convenience_variables", a[0])
        if k == "precmd":
            Aliases.used = 0
            return f("precmd", a[0])
        if k == "chain":
            l, t = f("_get_tb_and_exceptions", xs[a[0][1]] if a[0][0] == "x" else t)
            assert type(l) is tuple
            r = None if t is None else []
            while t:
                r.append([t.tb_frame.i, t.tb_lineno])
                t = t.tb_next
            return [[x.i for x in l], r]
        if k == "hold":
            with p._hold_exceptions(tuple(xs[i] for i in a[0])):
                p.message(f"{p._chained_exception_index} {len(p._chained_exceptions)}")
                if a[1]:
                    raise ValueError(*a[1][1])
            return None
        if k == "save":
            return f("_save_initial_file_mtime", fr(a[0]))
        if k == "setup":
            return f("setup", fr(a[0]), t)
        if k == "task":
            now["task"] = t
            r = f("_get_asyncio_task")
            return r and r.i
        if k == "interaction":
            tb, e, now["task"], now["sig"] = t

            def loop():
                p.message(f"{p._chained_exception_index} {len(p._chained_exceptions)} {len(p.cmdqueue)}")
                if a[2] == "empty":
                    p.cmdqueue.clear()
                elif a[2] == "more":
                    p.cmdqueue.append("x")
                elif a[2] == "first":
                    del p.cmdqueue[:1]
                if e is not None:
                    raise e
            p._cmdloop = loop
            return f("interaction", fr(a[0]), xs[a[1][1]] if a[1][0] == "x" else tb)
        if k == "sigint":
            now["caller"] = fr(a[1])
            return f("sigint_handler", 2, fr(a[0]))
        if k == "set_trace":
            now["caller"] = fr(a[2])
            if a[0] is None and rng.random() < .5:
                return pdb.Pdb.set_trace(p, commands=a[1])
            return pdb.Pdb.set_trace(p, fr(a[0]), commands=a[1])
        if k == "user":
            tb, e = t
            g = frames[a[1]]

            def interaction(frame, x):
                s = f"interaction {None if frame is None else frame.i}"
                if x is None:
                    s += " None"
                while x:
                    s += f" {x.tb_frame.i}"
                    x = x.tb_next
                p.message(s)
                if e is not None:
                    raise e
            p.interaction = interaction
            keep, g.f_lineno = g.f_lineno, None if a[5] else g.f_lineno
            try:
                if a[0] == "call":
                    g.f_lineno = keep
                    return f("user_call", g, None)
                if a[0] == "line":
                    return f(rng.choice(["user_line", "user_opcode"]), g)
                if a[0] == "return":
                    return f("user_return", g, Value(a[2]))
                return f("user_exception", g, (StopIteration if a[3] else X, xs[a[2]], tb))
            finally:
                g.f_lineno = keep
                del p.interaction
        return f({"exceptions": "do_exceptions"}.get(k, k), *a)

    ix = lambda f: None if f is None else f.i
    p.returnframe, p.quitting, p.cmdframe, p.cmdlineno = None, False, None, None

    def look():
        return [list(p.cmdqueue), list(p.rcLines), [x.i for x in p._chained_exceptions], p._chained_exception_index, p.lineno, [[f.i, l] for f, l in p.stack], p.curindex, None if p.curframe is None else p.curframe.i,
                [[f.i, l] for f, l in p.tb_lineno.items()], [[g, [[k, v.i] for k, v in globals_[g]["__pdb_convenience_variables"].items()]] for g in range(3) if "__pdb_convenience_variables" in globals_[g]], [[k, int(v)] for k, v in p._file_mtime_table.items()],
                None if p.botframe is None else p.botframe.i, None if p.stopframe is None else p.stopframe.i, p.stoplineno, len(w.log),
                [ix(p.returnframe), ix(p.enterframe), p.quitting, ix(p.cmdframe), p.cmdlineno, p.trace_opcodes, on[0], getattr(p, "currentbp", None), p._wait_for_mainpyfile, pdb.Pdb._last_pdb_instance is p, ix(p._current_task), on[1] if on[1:] else 1, ix(pdb.Pdb._previous_sigint_handler)],
                [[f.f_trace is not None, f.f_trace_opcodes, f.f_trace_lines, [[k, [v.i] if k == "__return__" else [int(v[0] is StopIteration), v[1].i]] for k, v in f.f_locals.items()]] for f in frames], [f.i for f in p.frame_trace_lines_opcodes]]
    res, kept = [], []
    keep = linecache.getlines, tokenize.generate_tokens, pdb.os, pdb.sys, bdb.sys, pdb.signal, pdb.asyncio, pdb.traceback, pdb.Pdb._previous_sigint_handler, pdb.Pdb._last_pdb_instance
    linecache.getlines, tokenize.generate_tokens = lambda name, g=None: FILES.get(name) or FILES.get(name[len(os.getcwd()) + 1:], []), generate
    pdb.os = types.SimpleNamespace(path=types.SimpleNamespace(getmtime=getmtime))
    getframe = lambda: types.SimpleNamespace(f_back=now["caller"])
    pdb.sys = types.SimpleNamespace(_getframe=getframe)
    bdb.sys = types.SimpleNamespace(settrace=lambda f: on.__setitem__(0, f is not None), _getframe=None)
    pdb.signal = types.SimpleNamespace(signal=set_signal, SIGINT=2)
    pdb.asyncio = types.SimpleNamespace(current_task=current_task)
    pdb.traceback = types.SimpleNamespace(format_exception_only=format_only)
    pdb.Pdb._previous_sigint_handler, pdb.Pdb._last_pdb_instance = previous and Handler(previous), None
    try:
        for o, t in ops:
            out.seek(0)
            out.truncate()
            try:
                r = do(o, t)
            except Endless:
                seen["chain endless alias"] += 1
                r = ["exc", "modelFuel", []]
            except BaseException as e:
                if type(e) in (AssertionError, AttributeError, UnboundLocalError) and str(e) != "main exception must have a traceback":
                    raise
                r = ["exc", type(e).__name__, [str(x) for x in e.args]]
            seen["chain " + o[0] + (" " + o[1] if o[0] == "user" else "") + " " + (r[1] if type(r) is list and r[:1] == ["exc"] else "ok")] += 1
            for m_ in ("Not enough", "Too many", "More than", "Did not find", "cannot jump", "No exception", "must be an integer", "  - ", "..."):
                if m_ in out.getvalue():
                    seen["tells " + m_] += 1
            kept.append(o)
            res.append([r, out.getvalue(), look()])
    finally:
        linecache.getlines, tokenize.generate_tokens, pdb.os, pdb.sys, bdb.sys, pdb.signal, pdb.asyncio, pdb.traceback, pdb.Pdb._previous_sigint_handler, pdb.Pdb._last_pdb_instance = keep
    cwd = os.getcwd()
    return codes({"mod": "textlibs", "fn": "pdb.chain", "ops": kept, "log": w.log, "frames": raw, "excs": rawx, "tokens": [[k, v] for k, v in tokens.items()], "files": [[f if f[:1] in "/<" else cwd + "/" + f, l] for f, l in FILES.items()], "max": depth, "cwd": cwd,
                  "pdb": [bot, cur, aliases, queue, rc, task, held, held_ix, mtimes, conv], "bdb": [stopf, stopl, enter, opcodes, current, skip, waits, main, allow, previous, cmds], "_py": res})
