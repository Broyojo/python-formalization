"""The commands of pdb for breakpoints: cases for difftest/textlibs_pdb.py.

Each case is one Pdb on its own StringIO and a list of commands (do_break and the others, called as onecmd does), or of helpers. The files, the links and sys.path are real; so are linecache, tokenize, bdb and compile. What pdb asks of the outside (os.path.exists, os.readlink, compile, eval, input) is recorded while it runs, and the model gets these tables; it fails when it asks for something else."""

import atexit
import builtins
import dis
import functools
import inspect
import io
import linecache
import os
import random
import shutil
import sys
import tempfile
import traceback
import types

import bdb
import pdb

D = os.path.realpath(tempfile.mkdtemp(prefix="pdb"))
atexit.register(shutil.rmtree, D, True)
SRC = {
    "a.py": "import os\n\ndef f(x):\n    '''doc'''\n    # c\n    return x\n\nclass C:\n    def m(self):\n        return 1\nf(1)\n",
    "pkg/b.py": "'''doc\n'''\ndef g(): return 1\nasync def h():\n    pass\n  \nx = 1",
    "sp ace.py": "def f(): pass\nq = 1\n",
    "bé.py": "def é():\n    return 1\n",
    "empty.py": "",
    "self.py": "def self():\n    return 2\n",
}
os.mkdir(D + "/pkg")
for n, s in SRC.items():
    with open(f"{D}/{n}", "w", encoding="utf-8") as fp:
        fp.write(s)
os.symlink(D + "/pkg", D + "/lnk")
os.symlink(D + "/lnk", D + "/lnk2")
os.symlink("pkg", D + "/rel")
FILES = [[f"{D}/{n}", s.splitlines(True)] for n, s in SRC.items()]
for f in FILES:
    if f[1] and not f[1][-1].endswith("\n"):
        f[1][-1] += "\n"
FILES += [[f"{D}/lnk/b.py", FILES[1][1]], [f"{D}/lnk2/b.py", FILES[1][1]], [f"{D}/rel/b.py", FILES[1][1]]]
VIRTUAL = "/virtual/v.py"
VSRC = "def v():\n    return 1\n\n# c\nw = 2\n"


class Loader:
    def get_source(self, name):
        return VSRC


class Odd:
    """An object whose attributes are what the test wants; a missing one raises the exception"""

    def __init__(self, **k):
        self.__dict__.update(k)

    def __getattr__(self, n):
        if n in ("__func__", "__code__", "__globals__") and self.__dict__.get("bad") == n:
            raise KeyError(n)
        raise AttributeError(n)


def space(name, src):
    g = {"__name__": "__main__"}
    exec(compile(src, name, "exec"), g)
    return g


GA, GB, GS = space(D + "/a.py", SRC["a.py"]), space(D + "/pkg/b.py", SRC["pkg/b.py"]), space("<string>", "def s(): return 1\n")
GV = {"__name__": "v", "__loader__": Loader()}
exec(compile(VSRC, VIRTUAL, "exec"), GV)
GC = [GA, GB, GS, GV]
for g in GC:
    g.update(fa=GA["f"], gb=GB["g"], sv=GS["s"], vv=GV["v"], K=GA["C"], k=GA["C"](), n=3, t="f", lam=eval("lambda: 0", GA), len=len, part=functools.partial(GA["f"], 1),
             o1=Odd(__func__=GB["g"], __code__=1), o2=Odd(bad="__func__", __code__=GB["g"].__code__, __globals__=GB), o3=Odd(__code__=GB["h"].__code__), o4=Odd(__code__=5, __globals__=GB),
             o5=Odd(__code__=GB["h"].__code__, __globals__=GA), o6=Odd(__func__=Odd(__func__=GA["f"], __code__=GB["g"].__code__, __globals__=GB)))
NOWHERE = {"__name__": "x"}
CODES = {"No": 0}
METHODS = {n: getattr(pdb.Pdb, n).__name__ for n in dir(pdb.Pdb) if n.startswith("do_")}
SPACE = ["", " ", "  ", "\t", "\u3000", "\n"]


def code_of(c):
    return [c.co_name, c.co_firstlineno, [[i.opname, i.positions.lineno] for i in dis.get_instructions(c)]]


def look(o, name, f):
    try:
        v = getattr(o, name)
    except AttributeError:
        return "no"
    except Exception:
        return "raises"
    return f(v)


def describe(o, deep=True):
    """What the model is told of an object"""
    num = lambda g: [next((i for i, x in enumerate(GC) if x is g), 50)] if type(g) is dict else "raises"
    return [look(o, "__func__", lambda f: describe(f, False)) if deep else "no", look(o, "__code__", lambda c: [c.co_filename, code_of(c)] if isinstance(c, types.CodeType) else "raises"), look(o, "__globals__", num)]


def name_of(rng):
    return rng.choice(["f", "f", "g", "h", "C", "m", "C.m", "é", "fa", "gb", "sv", "vv", "K", "k.m", "K.m", "n", "t", "lam", "len", "part", "o1", "o2", "o3", "o4", "o5", "o6", "a", "a.f", "a.C", "b.g", "b.h", "pkg.b", "b.nope", "self", "self.f", "self.a.f", "self.self", "a.f.x", "'f'", "' f '", "'a.f'", "'f", "'f' 'g'", "''", ".", "f.", "nope", "1/0", "f(", "__import__('sys').exit()",
                       "x y", "é.é", "bé.é", "%s", "f\n", "None", "v", "v.v"])


def file_of(rng):
    return rng.choice(["a", "a.py", D + "/a.py", D + "/a", "b", "pkg.b", "pkg/b.py", "b.py", "bé", "sp ace.py", "sp ace", "empty", "nope", "nope.py", "/nope.py", "", " a.py ", "a.py:", "C:\\a.py", D + "/lnk/b.py", "./a.py", "pkg/../a.py", "%d", "'a'", VIRTUAL, "<string>", "..a", D + "/pkg"])


def number(rng):
    return rng.choice([str(rng.randrange(1, 13)), str(rng.randrange(1, 13)), str(rng.randrange(1, 7)), "0", "-1", "-2", "99", "1_0", "+3", "٣", "\u30003 ", "x", "", "1.0", "0x3", "1" * 4300, "9" * 4301, str(2**63), "3 4"])


def condition(rng):
    return rng.choice(["x > 1", "1", "", "  x", "x,y", "x:", "(", "é", "x = 1", "'\0'", "1\n2", "x > 1:2", "%s", "0x", "'a", "\\", "a b", "\ud800", "f(1, 2):3"])


def place(rng):
    r = rng.random()
    if r < .35:
        p = number(rng)
    elif r < .65:
        p = file_of(rng) + rng.choice(["", " "]) + ":" + rng.choice(["", " "]) + number(rng)
    else:
        p = name_of(rng)
    if rng.random() < .25:
        p += rng.choice([",", " , ", ", ", ",\t"]) + condition(rng)
    if rng.random() < .03:
        p = rng.choice([",", ", 1", ",3", ":", ":3", "a:b:3", "3,", " "]) + rng.choice(["", p])
    return p


def bp(rng):
    return rng.choice(["1", "1", "2", "2", "3", "3", "4", "-1", "-2", "0", "9", "x", "01", "1_0", "٢", "7" * 4301, "5" * 4299, "-9"])


def line(rng):
    return rng.choice(["end", "end", "silent", "EOF", "", "  ", "c", "cont", "continue 1", "n", "s", "r", "q", "unt", "j 3", "p x", "p  x ", "x = 1", "x=1", "print(x)", "print (x)", "print('a;b')", "f'{x}'", "!x = 1", "!c", "?", "? p", "{1}", ";", " end ", "end x", "silent x", "commands 1", "é = 1", "shell", "help", "$a", "x[1:2]", "do", "default", "c;; n",
                       "step", "return", "jump", "quit", "until", "exit", "next", "run", "end\x00", "x" * 200, "\u3000c", "p\tx", "p\u3000x"])


def op(rng):
    k = rng.random()
    if k < .3:
        return [rng.choice(["break", "break", "break", "tbreak"]), "" if rng.random() < .12 else place(rng)]
    if k < .45:
        return [rng.choice(["enable", "disable"]), rng.choice(SPACE[:3]).join(bp(rng) for _ in range(rng.choice([0, 1, 1, 2, 3])))]
    if k < .55:
        return ["condition", rng.choice(["", " ", bp(rng), bp(rng) + " " + condition(rng), bp(rng) + " " + condition(rng), bp(rng) + "\t" + condition(rng), "  1 x"])]
    if k < .65:
        return ["ignore", rng.choice(["", " ", bp(rng), bp(rng) + rng.choice(SPACE[1:]) + rng.choice(["0", "1", "2", "-1", "x", "30", "9" * 4300, "9" * 4301, "-" + "9" * 4300, "1_1"]), "1 2 3", bp(rng) + "  5 "])]
    if k < .75:
        return ["clear", rng.choice(["", bp(rng), bp(rng) + " " + bp(rng), file_of(rng) + ":" + number(rng), D + "/a.py:" + number(rng), D + "/pkg/b.py:" + rng.choice("37"), " "])]
    if k < .85:
        return ["commands", rng.choice(["", "", bp(rng), bp(rng), " 1", "1 2"]), [line(rng) if rng.random() < .93 else "\0del" for _ in range(rng.randrange(5))], rng.choice([None, None, "KeyboardInterrupt", "KeyboardInterrupt", "SystemExit"])]
    return rng.choice([
        lambda: ["line", line(rng)],
        lambda: ["silence", "x"],
        lambda: ["last", line(rng)],
        lambda: ["lookup", file_of(rng)],
        lambda: ["lineinfo", name_of(rng)],
        lambda: ["check", rng.choice(FILES + [[VIRTUAL], ["<string>"], ["/nope.py"]])[0], rng.choice([-1, 0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 2**70]), rng.choice([None, 0, 3])],
        lambda: ["default"],
        lambda: ["hit", rng.randrange(4), rng.choice([0, 1, 2, 10**20])],
        lambda: ["hit", rng.randrange(4), 1],
        lambda: ["confirm", rng.choice(["Clear all breaks? ", "", "é"]), rng.choice(["no", " YES\n", ""])],
        lambda: ["doc", doc(rng), rng.random() < .5],
        lambda: ["message", rng.choice(["", "a", "a\nb", "é%s"]), rng.choice([None, "", "x"])],
        lambda: ["error", rng.choice(["", "a", "a\nb", "é%s"])],
        lambda: ["compile", condition(rng)],
    ])()


def doc(rng):
    return "".join(rng.choice(["a b", "  c", "", "", " ", "\t", "é"]) + rng.choice(["\n", "\n", "\r\n", "\x0b", "\u2028", ""]) for _ in range(rng.randrange(6)))


class Done(Exception):
    pass


def cmds(rng, seen):
    """One case"""
    here = rng.choice([[D + "/a.py", 0]] * 4 + [[D + "/pkg/b.py", 1], ["<string>", 2], [VIRTUAL, 3], ["", 0], [D + "/nope.py", 2], ["a.py", 0]])
    frame = None
    if rng.random() < .95:
        NOWHERE.clear()
        g = GC[here[1]]
        g["F"] = []
        exec(compile("F.append(__import__('sys')._getframe())", here[0], "exec"), g)
        frame = g.pop("F")[0]
    mainpy = rng.choice(["", "", D + "/a.py", D + "/pkg/b.py"])
    prompt = rng.choice(["(Pdb) ", "(Pdb) ", "", "é> "])
    queue = rng.choice([[], [], ["x"], ["x", "_pdbcmd_print_frame_status"], ["_pdbcmd_print_frame_status"], ["_pdbcmd_print_frame_status", "x"]])
    path = [rng.choice([D, D, D + "/pkg", D + "/lnk", D + "/lnk2", D + "/rel", "", "/none", D + "/", "."]) for _ in range(rng.randrange(1, 4))]
    ops = [["break", place(rng)] for _ in range(rng.randrange(3))] + [op(rng) for _ in range(rng.randrange(1, 6))]
    if rng.random() < .5:
        ops[:0] = [["break", rng.choice(["fa", "gb", f"{D}/a.py:6", f"{D}/a.py:1", f"{D}/pkg/b.py:3, x > 1"])] for _ in range(rng.randrange(1, 4))]
    ops = [o + [None] * (4 - len(o)) for o in ops]
    evals, exists_, links, conds, execs, inputs = {}, {}, {}, {}, {}, {}
    out = io.StringIO()
    bdb.Breakpoint.clearBreakpoints()
    p = pdb.Pdb(stdin=io.StringIO(), stdout=out, readrc=False, nosigint=True, backend="settrace")
    p.curframe, p.mainpyfile, p.prompt, p.cmdqueue = frame, mainpy, prompt, list(queue)
    p.lastcmd = ""
    docs = {}
    for n in ["do_enable", "do_disable", "do_condition", "do_ignore", "do_commands"]:
        def fake():
            pass
        fake.__doc__ = getattr(pdb.Pdb, n).__doc__ if rng.random() < .3 else None if rng.random() < .2 else doc(rng)
        setattr(p, n, fake)
        docs[n] = inspect.getdoc(fake)

    def spy_compile(text, filename, mode):
        try:
            c = compile(text, filename, mode)
        except BaseException as e:
            if mode == "eval":
                conds[text] = [type(e).__name__, isinstance(e, Exception), traceback.format_exception_only(e)]
            else:
                execs[text, filename] = None
            raise
        if mode == "eval":
            conds[text] = None
        else:
            execs[text, filename] = [code_of(x) for x in c.co_consts if isinstance(x, types.CodeType)]
        return c

    def spy_eval(text, g, l):
        assert g is frame.f_globals and type(l) is type(frame.f_locals)
        evals[text] = None
        v = eval(text, g, l)
        evals[text] = describe(v)
        return v

    def spy_input(text):
        r = rng.choice(["y", "yes", " YES \n", "Y", "n", "", "no", "yess", "\u212a\u0130\n", "\u039f\u03a3 ", EOFError(), KeyboardInterrupt()])
        if text in inputs:
            r = inputs[text]
        inputs[text] = r
        if isinstance(r, BaseException):
            raise r
        return r
    real_lines = linecache.getlines
    cached, tables = {}, []

    def spy_lines(name, g=None):
        r = real_lines(name, g)
        k = name, None if g is None else next(i for i, x in enumerate(GC) if x is g)
        assert cached.setdefault(k, list(r)) == r, k
        return r
    real = os.path.exists, os.path.islink, os.path.abspath
    all_bps = []

    def spy_exists(x):
        exists_[x] = r = real[0](x)
        return r

    def spy_link(x):
        r = real[1](x)
        if r:
            links[x] = os.readlink(x)
        return r

    def look_at():
        for b in bdb.Breakpoint.bpbynumber:
            if b is not None and not any(b is x for x in all_bps):
                all_bps.append(b)
        place_ = lambda b: next(i for i, x in enumerate(all_bps) if x is b)
        return [[b and place_(b) for b in bdb.Breakpoint.bpbynumber], [[b.file, big(b.line), b.temporary, b.cond, b.funcname, b.func_first_executable_line, b.enabled, big(b.ignore), big(b.hits), b.number] for b in all_bps],
                [[f, [big(x) for x in l]] for f, l in p.breaks.items()], [[big(k), list(l)] for k, l in p.commands.items()], p.commands_defining, big(p.commands_bnum), p.prompt, list(p.cmdqueue), p.lastcmd]

    def loop(lines, exc):
        out.write(p.prompt + ("+" if p.commands_defining else "-"))
        for l in lines:
            if l == "\0del":  # a loop that takes the entry out
                p.commands.pop(p.commands_bnum, None)
                continue
            if p.handle_command_def(l):
                return
        if exc:
            raise getattr(builtins, exc)()

    def do(o):
        k, a, b, c = o
        d = lambda n, *x: getattr(pdb.Pdb, n)(p, *x)
        if k in ("break", "tbreak", "enable", "disable", "condition", "ignore", "clear"):
            assert d("do_" + k, a) is None
        elif k == "commands":
            p.cmdloop = lambda: loop(b, c)
            assert d("do_commands", a) is None
        elif k == "line":
            return p.handle_command_def(a)
        elif k == "silence":
            p._pdbcmd_silence_frame_status(a)
        elif k == "last":
            p._pdbcmd_restore_lastcmd(a)
        elif k == "lookup":
            return p.lookupmodule(a)
        elif k == "lineinfo":
            r = p.lineinfo(a)
            return None if r == (None, None, None) else list(r)
        elif k == "check":
            r = p.checkline(a, b, None if c is None else GC[c])
            return r
        elif k == "default":
            return p.defaultFile()
        elif k == "hit":
            if a < len(all_bps):
                all_bps[a].hits = b
        elif k == "confirm":
            return p._prompt_for_confirmation(a, b)
        elif k == "doc":
            return p._help_message_from_doc(a, b) if b else p._help_message_from_doc(a)
        elif k == "message":
            p.message(a, *([] if b is None else [b]))
        elif k == "error":
            p.error(a)
        elif k == "compile":
            r = p._compile_error_message(a)
            assert repr(r) == (str(r) if type(r) is pdb._rstr else "''")
            return [type(r).__name__, str(r)]
    res = []
    old_path, cwd = sys.path, os.getcwd()
    pdb.compile, pdb.eval, pdb.input = spy_compile, spy_eval, spy_input
    os.chdir(D)
    os.path.exists, os.path.islink, linecache.getlines = spy_exists, spy_link, spy_lines
    try:
        sys.path = path
        for o in ops:
            linecache.clearcache()
            cached.clear()
            out.seek(0)
            out.truncate()
            try:
                r = do(o)
            except BaseException as e:
                r = ["exc", type(e).__name__]
                if type(e) in (AssertionError, NameError):
                    raise
            seen[o[0] + " " + (r[1] if type(r) is list and r[0] == "exc" else "ok")] += 1
            text = out.getvalue()
            for m in ("not found from", "Bad lineno", "Invalid condition", "not a function", "End of file", "Blank or", "does not exist", "Breakpoint ", "Will ignore", "aborted", "Deleted", "Num Type"):
                if m in text:
                    seen["says " + m] += 1
            res.append([r, text, look_at()])
            tables.append([[f, g, l] for (f, g), l in cached.items()])
    finally:
        os.path.exists, os.path.islink = real[:2]
        linecache.getlines = real_lines
        os.chdir(cwd)
        sys.path = old_path
        del pdb.compile, pdb.eval, pdb.input
        linecache.clearcache()
        bdb.Breakpoint.clearBreakpoints()
    wire = lambda o: ["hit", o[1], o[2]] if o[0] == "hit" else [o[0], o[1], big(o[2]) if o[0] == "check" else o[2], o[3]]
    return codes({"mod": "textlibs", "fn": "pdb.cmds", "ops": [wire(o) for o in ops], "evals": list(evals.items()), "exists": list(exists_.items()), "links": list(links.items()), "conds": list(conds.items()), "docs": list(docs.items()),
            "methods": list(METHODS.items()) if any(o[0] in ("commands", "line") for o in ops) else [], "inputs": [[k, [type(v).__name__] if isinstance(v, BaseException) else v] for k, v in inputs.items()], "files": FILES, "cached": tables,
            "execs": [[t, f, c] for (t, f), c in execs.items()], "globals": here[1] if frame else None, "path": path, "cwd": D, "curfile": here[0], "main": mainpy, "prompt": prompt, "queue": queue, "_py": res})


def big(n):
    return n if type(n) is not int or abs(n) < 10**100 else f"{'-' if n < 0 else '+'}{abs(n):x}"


def codes(x):
    """A text with a lone surrogate goes as its code points; JSON has no other way that Lean reads"""
    if type(x) is str:
        return {"u": [ord(c) for c in x]} if any(0xd800 <= ord(c) < 0xe000 for c in x) else x
    if type(x) is dict:
        return {k: codes(v) for k, v in x.items()}
    return [codes(v) for v in x] if type(x) in (list, tuple) else x
