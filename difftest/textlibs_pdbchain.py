"""What pdb does with a line before it runs, with a chain of exceptions, and at a stop: cases for difftest/textlibs_pdb.py.

The methods are those of a real Pdb; the frames, tracebacks and exceptions have the attributes that pdb reads, so that any chain can be tried, one that is a circle too. dis.findlinestarts and tokenize are the real ones; what they give goes to the model. ==, repr and os.path.getmtime get random answers or exceptions, written down in order as in textlibs_pdbshow.py."""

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


def chain(rng, seen):
    w = World(rng)
    n = rng.randrange(1, 5)
    globals_ = [{} for _ in range(3)]
    frames, raw = [], []
    for i in range(n):
        back = None if i == 0 or rng.random() < .15 else rng.randrange(i)
        lines = [(2 * j, 2 * j + 2, rng.choice([1, 2, 3, 9, None])) for j in range(rng.randrange(5))]
        code = types.SimpleNamespace(co_filename=rng.choice(list(FILES)), co_name="f", co_flags=3, co_lines=lambda lines=lines: iter(lines), co_firstlineno=1)
        g = rng.randrange(3)
        frames.append(Frame(i=i, f_back=None if back is None else frames[back], f_lineno=rng.choice([1, 2, 4, 7]), f_code=code, f_globals=globals_[g], f_locals={}))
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
    p.stopframe, p.stoplineno, p.lineno = None, 0, 5
    p._chained_exceptions, p._chained_exception_index, p._file_mtime_table = tuple(xs[i] for i in held), held_ix, {f: float(t) for f, t in mtimes}
    p.stack, p.curindex, p.tb_lineno, p.fncache = [], 0, {}, {}
    for g, l in conv:
        globals_[g]["__pdb_convenience_variables"] = {k: types.SimpleNamespace(i=v) for k, v in l}

    def op():
        k = rng.choice(["vars", "vars", "precmd", "precmd", "precmd", "precmd", "chain", "chain", "chain", "hold", "forget", "reset", "save", "setup", "setup", "exceptions", "exceptions", "exceptions", "exceptions"])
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
        return f({"exceptions": "do_exceptions"}.get(k, k), *a)

    def look():
        return [list(p.cmdqueue), list(p.rcLines), [x.i for x in p._chained_exceptions], p._chained_exception_index, p.lineno, [[f.i, l] for f, l in p.stack], p.curindex, None if p.curframe is None else p.curframe.i,
                [[f.i, l] for f, l in p.tb_lineno.items()], [[g, [[k, v.i] for k, v in globals_[g]["__pdb_convenience_variables"].items()]] for g in range(3) if "__pdb_convenience_variables" in globals_[g]], [[k, int(v)] for k, v in p._file_mtime_table.items()],
                None if p.botframe is None else p.botframe.i, None if p.stopframe is None else p.stopframe.i, p.stoplineno, len(w.log)]
    res, kept = [], []
    keep = linecache.getlines, tokenize.generate_tokens, pdb.os
    linecache.getlines, tokenize.generate_tokens = lambda name, g=None: FILES.get(name) or FILES.get(name[len(os.getcwd()) + 1:], []), generate
    pdb.os = types.SimpleNamespace(path=types.SimpleNamespace(getmtime=getmtime))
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
                if type(e) in (AssertionError, AttributeError, UnboundLocalError):
                    raise
                r = ["exc", type(e).__name__, [str(x) for x in e.args]]
            seen["chain " + o[0] + " " + (r[1] if type(r) is list and r[:1] == ["exc"] else "ok")] += 1
            for m_ in ("Not enough", "Too many", "More than", "Did not find", "cannot jump", "No exception", "must be an integer", "  - ", "..."):
                if m_ in out.getvalue():
                    seen["tells " + m_] += 1
            kept.append(o)
            res.append([r, out.getvalue(), look()])
    finally:
        linecache.getlines, tokenize.generate_tokens, pdb.os = keep
    cwd = os.getcwd()
    return codes({"mod": "textlibs", "fn": "pdb.chain", "ops": kept, "log": w.log, "frames": raw, "excs": rawx, "tokens": [[k, v] for k, v in tokens.items()], "files": [[f if f[:1] in "/<" else cwd + "/" + f, l] for f, l in FILES.items()], "max": depth, "cwd": cwd,
                  "pdb": [bot, cur, aliases, queue, rc, task, held, held_ix, mtimes, conv], "_py": res})
