"""The commands of pdb that print values and lines, display, and the aliases: cases for difftest/textlibs_pdb.py.

The methods are those of a real Pdb. What they ask of the outside (eval, repr, pprint.pformat, !=, the attributes that whatis reads, inspect.getsourcelines, linecache.getlines, os.path.getmtime) gets a random answer, a value or an exception, and is written down in order with its arguments; the model gets this list, and fails when it asks for something else or in another order."""

import inspect
import io
import linecache
import os
import pdb
import pprint
import traceback
import types

from textlibs_pdbcmds import big, codes, doc
from textlibs_pdbrun import int_text

FILES = ["/a.py", "/b.py", "<string>", "a.py", "", "/é.py"]
EXPRS = ["x", "y", "x", "a.b", "é", "f(1, 2)", "x y", " x", "%s", "1", "(", "'"]
LINES = ["def f():\n", "    x = 1  \n", "\n", "\tq\n", "é", "  # c\x0c\n", "    return x\r\n", ""]


def exceptions(rng):
    return rng.choice([ValueError("v"), ValueError(), ValueError("a\nb  "), NameError("name 'x' is not defined"), OSError(2, "No such file"), OSError("could not get source code"), TypeError("module, class"), KeyError("k"), KeyboardInterrupt(), SystemExit("s"), IndentationError("i"), UnicodeDecodeError("utf-8", b"\xff", 0, 1, "bad"), GeneratorExit()])


def raised(e):
    return [type(e).__name__, [str(x) for x in e.args], isinstance(e, Exception), traceback.format_exception_only(e)]


class World:
    """The log of the calls, and the answers"""

    def __init__(self, rng):
        self.rng, self.log, self.on = rng, [], False
        self.calm = rng.random() < .4

    def ask(self, kind, args, make, rate=.25):
        """An answer: (what goes to the model, what goes to pdb)"""
        if not self.calm and self.rng.random() < rate:
            e = exceptions(self.rng)
            self.log.append([kind, args, ["exc", raised(e), str(e), isinstance(e, OSError), isinstance(e, TypeError)]])
            raise e
        wire, value = make()
        self.log.append([kind, args, wire])
        return value


class Truth:
    """What `__code__` gives"""

    def __init__(self, w, truth, name):
        self.t, self.n = truth, name

    def __bool__(self):
        if isinstance(self.t, BaseException):
            raise self.t
        return self.t

    @property
    def co_name(self):
        if isinstance(self.n, BaseException):
            raise self.n
        return self.n


class Frame(types.SimpleNamespace):
    __hash__ = object.__hash__


def attr(e):
    return ["exc", raised(e)] if isinstance(e, BaseException) else e


def make_class(w):
    rng = w.rng

    class Meta(type):
        def __repr__(cls):
            return w.ask("type", [w.last], lambda: (lambda t: (t, t))(rng.choice(["<class 'int'>", "T", "é"])))

    class V(metaclass=Meta):
        def __init__(self, i):
            object.__setattr__(self, "i", i)

        def __getattribute__(self, name):
            if name == "i" or not w.on:
                return object.__getattribute__(self, name)
            w.last = object.__getattribute__(self, "i")

            def code():
                t = rng.choice([True, True, False, exceptions(rng)] if rng.random() < .4 else [True])
                n = rng.choice(["f", "é", "<lambda>", exceptions(rng)] if rng.random() < .4 else ["m"])
                return [attr(t), attr(n)], Truth(w, t, n)
            if name == "__func__":
                class Func:
                    @property
                    def __code__(self_):
                        return w.ask("method", [w.last], code, .6)
                if rng.random() < .3 and not w.calm:  # __func__ itself raises
                    return w.ask("method", [w.last], None, 2)
                return Func()
            if name == "__code__":
                return w.ask("code", [w.last], code, .6)
            if name == "__class__":
                c = rng.random() < .5
                return w.ask("istype", [w.last], lambda: (c, type if c else rng.choice([int, V, "type", None])))
            if name == "__module__":
                w.q = rng.choice(["m", "é.a", None])
                return w.ask("qual", [w.last], lambda: ([str(w.q), "Q.r"], w.q))
            if name == "__qualname__":
                return "Q.r"
            return object.__getattribute__(self, name)

        def __ne__(self, other):
            wire = lambda v: ["f", str(v)] if type(v) is pdb._rstr else ["o", v.i]
            b = rng.random() < .6
            return w.ask("ne", sorted([wire(self), wire(other)]), lambda: (b, b if rng.random() < .5 else [0] * b))
        __hash__ = object.__hash__
    return V


def op(rng, n):
    e = lambda: rng.choice(EXPRS)
    some = lambda: e() if rng.random() < .85 else ""
    none = lambda: "" if rng.random() < .85 else rng.choice(["x", "1", "%s"])
    k = rng.choice(["args", "retval", "getval", "except", "excepthook", "msg", "repr", "repr", "hook", "p", "p", "pp", "list", "list", "list", "list", "longlist", "longlist", "source", "source", "lines", "lines", "getlines", "whatis", "whatis", "whatis", "display", "display", "display", "display", "undisplay", "undisplay",
                    "show", "show", "show", "status", "nostack", "validate", "cundisplay", "cunalias", "alias", "alias", "alias", "alias", "unalias", "frame"])
    if k in ("args", "retval", "longlist"):
        return [k, none()]
    if k in ("getval", "p", "pp", "source", "whatis", "display", "undisplay"):
        return [k, some()]
    if k == "except":
        return [k, e(), rng.choice([None, None, rng.randrange(n)]), rng.random() < .3]
    if k == "excepthook":
        return [k, None if rng.random() < .3 else exceptions(rng)]
    if k == "msg":
        return [k, e(), rng.random() < .5]
    if k == "repr":
        return [k, rng.choice([["o", rng.randrange(5)], ["f", "** raised é **"]]), e()]
    if k == "hook":
        return [k, rng.choice([None, 1, 2])]
    if k == "list":
        t = lambda: int_text(rng)
        return [k, rng.choice(["", "", "", ".", ".", t(), t(), t() + "," + t(), t() + ", " + t(), "1,2,3", ",", "2,4", "3,1", "0,5", "-3,2", "-5,-1", "4, 0", "1,-1", " ", " .", "1000", "1,1000"])]
    if k == "lines":
        return [k, [rng.choice(LINES) for _ in range(rng.randrange(5))], rng.choice([1, 2, 7, 98, 998, 9999, -1, -2, -100, 0, 10**4300 - 2, 10**4300, -10**4300]), rng.choice([None, [], [1, 3], [2, 99, -1]]), rng.choice([None, None, rng.randrange(n)])]
    if k == "getlines":
        return [k, rng.choice([["o", 1], ["r", rng.randrange(n)]])]
    if k in ("cundisplay", "cunalias"):
        return [k, rng.choice(["", "x", "a", "p", "é", "zz"])]
    if k == "alias":
        return [k, rng.choice(["", " ", "a", "p1", "é", "zz", "a  b", "a x %1", "p1 %1 %2", "p1 %2", "a %1 %3", "a %* %3", "é  %10 %2", "zz\u3000x", "b " + "".join(f"%{i} " for i in range(1, 10)), "b %9", "b %0", "b %%2", "b %2 %1", "B x", "aa y"])]
    if k == "unalias":
        return [k, rng.choice(["", " ", "a", "p1 x", "é", "zz"])]
    if k == "frame":
        return [k, rng.choice([None] + list(range(n)) * 3)]
    return [k]


def show(rng, seen):
    w = World(rng)
    V = make_class(w)
    n = rng.randrange(1, 4)
    params, frames, raw = [], [], []
    for i in range(n):
        names = rng.sample(["a", "b", "é", "self", "c", "d", "e"], 7)
        q = [rng.randrange(3), rng.randrange(3), rng.random() < .3, rng.random() < .3]
        if rng.random() < .05:
            names = names[:1]
        l = {k: V(rng.randrange(5)) for k in rng.sample(names, rng.randrange(len(names) + 1))}
        if rng.random() < .5:
            l["__return__"] = V(rng.randrange(5))
        code = types.SimpleNamespace(co_argcount=q[0], co_kwonlyargcount=q[1], co_flags=3 | 4 * q[2] | 8 * q[3], co_varnames=tuple(names), co_filename=rng.choice(FILES))
        line = rng.choice([1, 2, 3, 4, 7, 9, 12, 100, None])
        frames.append(Frame(i=i, f_code=code, f_locals=l, f_globals={"i": i}, f_lineno=line, f_back=None))
        raw.append([-777 if line is None else line, code.co_filename, [*q, names], [[k, v.i] for k, v in l.items()]])
    out = io.StringIO()
    p = pdb.Pdb(stdin=io.StringIO(), stdout=out, readrc=False, nosigint=True, backend="settrace")
    fr = lambda i: None if i is None else frames[i]
    cur = rng.choice([None] + list(range(n)) * 4)
    lineno, colorize, prompt = rng.choice([None, None, 1, 3, 11]), rng.random() < .3, rng.choice(["(Pdb) ", ""])
    breaks = {p.canonic(f): sorted(rng.sample(range(1, 12), rng.randrange(1, 4))) for f in FILES if rng.random() < .4}
    tbs = [[i, rng.choice([1, 2, 3, 8, None])] for i in range(n) if rng.random() < .4]
    mtimes = [[f, rng.randrange(3)] for f in FILES if rng.random() < .6]
    p.curframe, p.lineno, p.colorize, p.prompt, p.breaks, p.fncache = fr(cur), lineno, colorize, prompt, breaks, {}
    p.tb_lineno, p._file_mtime_table, p.stack, p.curindex = {frames[i]: l for i, l in tbs}, {f: float(t) for f, t in mtimes}, [], 0
    p._colorize_code = lambda t: "<" + t + ">"
    docs = {}
    for k in ["args", "retval", "p", "pp", "longlist", "source", "whatis", "unalias"]:
        def fake():
            pass
        fake.__doc__ = getattr(pdb.Pdb, "do_" + k).__doc__ if rng.random() < .3 else None if rng.random() < .2 else doc(rng)
        fake.__name__ = "do_" + k
        setattr(p, "do_" + k, fake)
        docs["do_" + k] = inspect.getdoc(fake)
    conds = {}
    for x in EXPRS:
        try:
            compile(x, "<stdin>", "eval")
            conds[x] = None
        except Exception as e:
            conds[x] = [type(e).__name__, True, traceback.format_exception_only(e)]
    ops = [op(rng, n) for _ in range(rng.randrange(1, 9))]
    files = {f: [rng.choice(LINES) for _ in range(rng.choice([0, 1, 3, 5, 12, 20]))] for f in FILES}

    def eval_(t, g, l):
        assert l is frames[g["i"]].f_locals
        v = rng.randrange(5)
        old = [y for d in p.displaying.values() for y in d.values() if type(y) is V]
        same = rng.choice(old) if old and rng.random() < .4 else V(100 + len(w.log))
        return w.ask("eval", [t, g["i"]], lambda: (same.i, same))

    def text(kind):
        def f(v):
            if type(v) is pdb._rstr:
                assert kind == "repr"
                return repr(v)
            return w.ask(kind, [v.i], lambda: (lambda t: (t, t))(rng.choice(["1", "'r'", "é\n", "", "%s", "V()"])))
        return f

    def source(o):
        t = [rng.choice(LINES) for _ in range(rng.randrange(6))]
        m = rng.choice([0, 0, 1, 3, 9, 98, 998])
        return w.ask("source", ["r", o.i] if type(o) is Frame else ["o", o.i], lambda: ([t, m], (t, m)))

    def getlines(name, g):
        return w.ask("lines", [name, g["i"]], lambda: (files[name], files[name]))

    def getmtime(name):
        t = rng.randrange(3)
        return w.ask("mtime", [name], lambda: (t, float(t)))

    def do(o):
        k, a = o[0], o[1:]
        f = lambda name, *x, **y: getattr(pdb.Pdb, name)(p, *x, **y)
        dress = lambda v: v if v is None else v.i if type(v) is V else ["f", str(v)]
        if k == "getval":
            return dress(f("_getval", a[0]))
        if k == "except":
            return dress(f("_getval_except", a[0], *([fr(a[1])] if a[1] is not None or a[2] else [])))
        if k == "excepthook":
            if a[0] is None:
                return f("_error_exc")
            try:
                raise a[0]
            except BaseException:
                return f("_error_exc")
        if k == "msg":
            return f("_msg_val_func", a[0], text("pformat" if a[1] else "repr"))
        if k == "repr":
            return f("_safe_repr", V(a[0][1]) if a[0][0] == "o" else pdb._rstr(a[0][1]), a[1])
        if k == "hook":
            return f("displayhook", None if a[0] is None else V(a[0]))
        if k == "lines":
            return f("_print_lines", list(a[0]), a[1], *([] if a[2] is None and a[3] is None else [a[2] or []]), **({} if a[3] is None else {"frame": frames[a[3]]}))
        if k == "getlines":
            return f("_getsourcelines", V(a[0][1]) if a[0][0] == "o" else frames[a[0][1]])
        if k == "cundisplay":
            return f("complete_undisplay", a[0], "undisplay x", 1, 2)
        if k == "cunalias":
            return f("complete_unalias", a[0], "unalias x", 1, 2)
        if k == "status":  # with a stack print_stack_trace is a test of its own (textlibs_pdbrun.py)
            p.print_stack_trace = lambda count: out.write("trace %d\n" % count) and None
            try:
                return f("_pdbcmd_print_frame_status", "")
            finally:
                del p.print_stack_trace
        if k == "frame":
            p.curframe = fr(a[0])
            return None
        return f({"show": "_show_display", "validate": "_validate_file_mtime", "nostack": "_pdbcmd_print_frame_status"}.get(k) or "do_" + k, *(a or ([""] if k == "nostack" else [])))
    val = lambda v: ["f", str(v)] if type(v) is pdb._rstr else ["o", v.i]

    def look():
        return [p.lastcmd, big(p.lineno), [[None if f is None else f.i, [[k, val(v)] for k, v in d.items()]] for f, d in p.displaying.items()], [list(x) for x in p.aliases.items()], [[k, int(v)] for k, v in p._file_mtime_table.items()], len(w.log)]
    res = []
    keep = linecache.getlines, inspect.getsourcelines, pprint.pformat, pdb.os
    pdb.eval, pdb.repr = eval_, text("repr")
    linecache.getlines, inspect.getsourcelines, pprint.pformat = getlines, source, text("pformat")
    pdb.os = types.SimpleNamespace(path=types.SimpleNamespace(getmtime=getmtime))
    w.on = True
    try:
        for o in ops:
            out.seek(0)
            out.truncate()
            try:
                r = do(o)
                if type(r) is tuple:
                    r = list(r)
            except BaseException as e:
                if type(e) in (AssertionError, UnboundLocalError):
                    raise
                r = ["exc", type(e).__name__, [str(x) for x in e.args]]
            seen["show " + o[0] + " " + (r[1] if type(r) is list and r[:1] == ["exc"] else "ok")] += 1
            for m in ("*** repr(", "** raised", "[old:", "EOF]", "WARNING", "Class", "Method", "Function", ">>", "->", "consecutive", "undefined", "Unable", "Currently", "not displaying", "Error in argument"):
                if m in out.getvalue():
                    seen["prints " + m] += 1
            res.append([r, out.getvalue(), look()])
    finally:
        w.on = False
        linecache.getlines, inspect.getsourcelines, pprint.pformat, pdb.os = keep
        del pdb.eval, pdb.repr
    wire = lambda o: [o[0], None if o[1] is None else raised(o[1])] if o[0] == "excepthook" else [o[0], o[1], big(o[2]), *o[3:]] if o[0] == "lines" else o
    return codes({"mod": "textlibs", "fn": "pdb.show", "ops": [wire(o) for o in ops], "log": w.log, "frames": raw, "docs": list(docs.items()), "conds": list(conds.items()), "cwd": os.getcwd(),
                  "pdb": [cur, lineno, colorize, prompt, [[k, v] for k, v in breaks.items()], tbs, mtimes], "noLines": [f.i for f in frames if f.f_lineno is None], "_py": res})
