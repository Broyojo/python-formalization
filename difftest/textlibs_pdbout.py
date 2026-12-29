"""The parts of Lib/pdb.py that mostly call others, for textlibs_pdb.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The model gets the same answers one after the other, and has to make the same calls with the same arguments."""

import sys

import cmd
import code
import os
import pdb
import types


class Obj:
    def __init__(self, n):
        self.n = n


class Shape(Exception):
    pass


class KI2(KeyboardInterrupt):
    pass


class EOF2(EOFError):
    pass


EXC = [KeyboardInterrupt, KeyboardInterrupt, KI2, EOFError, EOF2, OSError, FileNotFoundError, ValueError, UnicodeDecodeError, SyntaxError, IndentationError, OverflowError, ImportError, ModuleNotFoundError, AttributeError, RuntimeError,
       SystemExit, GeneratorExit, IndexError, KeyError, TypeError, BaseException]


def make(c, text):
    e = c.__new__(c)
    e.args = (text,)
    return e


def val(x):
    if x is None or isinstance(x, bool):
        return x
    if isinstance(x, int):
        return {"i": x}
    if isinstance(x, str):
        return x if not any(0xd800 <= ord(c) < 0xe000 or c in "\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029" for c in x) else {"u": [ord(c) for c in x]}
    if isinstance(x, Obj):
        return {"o": x.n}
    if isinstance(x, frozenset):
        return "".join(sorted(x))
    if isinstance(x, dict):
        return {"d": [[val(k), val(v)] for k, v in x.items()]}
    if isinstance(x, (list, tuple)):
        return [val(v) for v in x]
    if isinstance(x, pdb.Pdb):
        return {"m": "self"}
    if isinstance(x, (types.MethodType, types.FunctionType)):
        return {"m": x.__name__}
    if isinstance(x, types.CodeType):
        return {"m": x.co_name}
    raise Shape(type(x))


class World:
    """The outside: self.script has what each call gave"""

    def __init__(self, rng, bad=.12, sets=()):
        self.rng, self.bad, self.sets, self.log, self.script, self.files, self.n = rng, bad, sets, [], [], [], 100

    outside = False

    def obj(self):
        self.n += 1
        return Obj(self.n)

    def some(self):
        r = self.rng
        return r.choice([None, True, False, 0, 1, -1, "", "x", [], {}, self.obj(), self.obj(), self.obj()])

    def call(self, name, args=(), kw={}, give=None, exc=None):
        self.log.append([name, [val(a) for a in args], [[k, val(v)] for k, v in kw.items()]])
        r, changed = self.rng, []
        if self.sets and r.random() < .1:
            holder, prefix, names = r.choice(self.sets)
            n, v = r.choice(names)(self)
            setattr(holder, n, v)
            changed = [[prefix + n, val(v)]]
        if r.random() < self.bad:
            c = r.choice(exc or EXC) if r.random() < .7 else r.choice(EXC)
            e = make(c, "'await' outside function" if self.outside and r.random() < .6 else r.choice(["", "m", "é %s"]))
            if isinstance(e, SyntaxError):
                e.msg = e.args[0]
            if type(e) is KeyError:
                e.args = ()
            self.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], changed])
            e.known = True
            raise e
        v = give(self) if callable(give) else self.some() if give is None else give
        self.script.append(["ok", val(v), changed])
        return v

    def fn(self, name, give=None, exc=None):
        return lambda *a, **k: self.call(name, a, k, give, exc)


def word(rng):
    return rng.choice(["", "p", "x", "do_x", "break", "xy", "é", "self", "a.b", "__x__", "q" * 90])


def text(rng):
    return "".join(rng.choice([" ", " ", "\t", "\n", "a", "p", "x y", "\r", "\x1a", ":", "é", "\u3000", "\x0c", "\u2028", "  ", "if x:"]) for _ in range(rng.randrange(6)))


def anystr(w):
    return text(w.rng)


def number(w):
    return w.rng.choice([0, 1, 2, 3, 5, 9, -1])


class Patch:
    """Attributes for the time of a with statement"""

    def __init__(self, *what):
        self.what = what

    def __enter__(self):
        self.old = [(o, n, o.__dict__.get(n, self)) for o, n, v in self.what]
        for o, n, v in self.what:
            setattr(o, n, v)

    def __exit__(self, *a):
        for o, n, v in reversed(self.old):
            if v is self:
                delattr(o, n)
            else:
                setattr(o, n, v)


class Finder:
    """`import readline` and the like, as a call"""

    def __init__(self, w, table):
        self.w, self.table = w, table

    def __call__(self, name, globals=None, locals=None, fromlist=(), level=0):
        if name in self.table and globals and globals.get("__name__") == "pdb":
            return self.table[name]()
        return IMPORT(name, globals, locals, fromlist, level)


IMPORT = __import__


def bare(w, cls=pdb.Pdb):
    return cls.__new__(cls)


def pyrepl_module(w, names):
    """The module _pyrepl of pdb, with functions of the world"""
    m = types.SimpleNamespace(utils=types.SimpleNamespace(**names), readline=types.SimpleNamespace(_ReadlineWrapper=lambda **k: wrapper(w, w.call("_ReadlineWrapper", (), k, lambda w: w.obj())), ReadlineConfig=lambda **k: w.call("ReadlineConfig", (), k, lambda w: w.obj())))
    return m


class Wrapper(Obj):
    w = None

    def get_completer(self):
        return self.w.call("get_completer", (self,))

    def set_completer(self, c):
        return self.w.call("set_completer", (self, c))

    def get_line_buffer(self):
        return self.w.call("get_line_buffer", (self,), {}, anystr)

    def get_begidx(self):
        return self.w.call("get_begidx", (self,), {}, number)

    def get_endidx(self):
        return self.w.call("get_endidx", (self,), {}, number)

    def get_reader(self):
        o = self.w.call("get_reader", (self,), {}, lambda w: Reader(w))
        return o

    def multiline_input(self, more, a, b):
        return self.w.call("multiline_input", (self, more, a, b), {}, anystr, [EOFError, EOF2])


class Reader(Obj):
    def __init__(self, w):
        w.n += 1
        self.__dict__.update(n=w.n, w=w)

    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v))


def wrapper(w, o=None):
    x = Wrapper(o.n if o else w.obj().n)
    x.w = w
    return x


class Std(Obj):
    """A file that has a fileno and can be read by lines"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def fileno(self):
        return self.w.call("fileno", (self,), {}, number)


# Each function below gives (args, with, attrs, names, run, files): attrs are the attributes that the model gets, names those that are compared.
def parsed(w):
    r = w.rng
    c = r.choice([None, "", word(r), word(r), word(r)])
    return (c, r.choice([None, "", "a"]), r.choice([None, "", "x", "x y"]))


def helper(w, names):
    """An instance of Pdb for the methods that ask it for do_x and complete_x"""
    r = w.rng
    p = types.SimpleNamespace()
    attrs = []
    for n in names:
        if r.random() < .5:
            continue
        v = None if r.random() < .1 else w.obj()
        attrs.append(["pdb." + n, val(v)])
        setattr(p, n, v)
    return p, attrs


def op_replace(w):
    r = w.rng
    p = bare(w)
    have = {n: w.some() for n in "abcd" if r.random() < .85}
    p.__dict__.update(have)
    w.sets = [(p, "self.", [lambda w: (w.rng.choice("abcd"), w.some())])]
    change = {n: w.some() for n in r.sample("abcd", r.randrange(4))}

    def run():
        with p._replace_attribute(change):
            return w.call("body")
    return [], [["self." + k, val(v)] for k, v in change.items()], p, "self.", list("abcd"), run


def loop_pdb(w):
    r = w.rng
    p = bare(w)
    p.stdin, p.use_rawinput, p.prompt, p.allow_kbdint = w.obj(), r.random() < .5, "(Pdb) ", r.random() < .5
    if r.random() < .97:
        p.pyrepl_input = r.choice([None, w.obj()])
    w.sets = [(p, "self.", [lambda w: ("prompt", "(com) "), lambda w: ("stdin", w.obj()), lambda w: ("allow_kbdint", False), lambda w: ("pyrepl_input", None), lambda w: ("use_rawinput", 1)])]
    return p, ["stdin", "use_rawinput", "prompt", "allow_kbdint", "pyrepl_input"]


def op_maybe(w):
    p, names = loop_pdb(w)

    def run():
        with p._maybe_use_pyrepl_as_stdin():
            return w.call("body")
    return [], None, p, "self.", names, run


def op_cmdloop(w):
    p, names = loop_pdb(w)
    w.bad = w.rng.choice([.1, .5, .8])
    p.cmdloop = w.fn("self.cmdloop", None, [KeyboardInterrupt, KeyboardInterrupt, KI2])
    p.message = w.fn("self.message")
    return [], None, p, "self.", names, p._cmdloop


def available(w):
    r = w.rng

    def imported():
        return types.SimpleNamespace(CAN_USE_PYREPL=w.call("import _pyrepl.main CAN_USE_PYREPL", (), {}, None, [ImportError, ModuleNotFoundError]))
    return Patch((os, "getenv", w.fn("os.getenv", lambda w: w.rng.choice([None, None, "", "1", "0"])))), {"_pyrepl.main": imported}


def op_available(w):
    env, table = available(w)

    def run():
        with env, Patch((pdb.__builtins__ if isinstance(pdb.__builtins__, types.ModuleType) else sys.modules["builtins"], "__import__", Finder(w, table))):
            return pdb._pyrepl_available()
    return [], None, None, "self.", [], run


BUILTINS = sys.modules["builtins"]


def op_replInit(w):
    p = bare(w, pdb.PdbPyReplInput)
    a = (w.obj(), Std(w), Std(w), w.rng.choice(["(Pdb) ", ""]))
    w.sets = [(p, "self.", [lambda w: ("readline_wrapper", wrapper(w)), lambda w: ("prompt", "z")])]

    def run():
        table = {"_pyrepl.readline": lambda: (w.call("import _pyrepl.readline"), pyrepl_module(w, {}))[1]}
        with Patch((BUILTINS, "__import__", Finder(w, table)), (pdb, "_PdbInteractiveConsole", w.fn("_PdbInteractiveConsole")), (os, "isatty", w.fn("os.isatty", lambda w: w.rng.random() < .8))):
            return p.__init__(*a)
    return a, None, p, "self.", ["pdb_instance", "prompt", "console", "readline_wrapper"], run


def repl(w):
    p = bare(w, pdb.PdbPyReplInput)
    r = w.rng
    p.prompt = r.choice(["(Pdb) ", "", "abc", "(com) ", "((Pdb)) "])
    p.readline_wrapper = wrapper(w)
    w.sets = [(p, "self.", [lambda w: ("readline_wrapper", wrapper(w)), lambda w: ("prompt", "> ")])]
    return p


def op_moreLines(w):
    p = repl(w)
    p.pdb_instance, attrs = helper(w, ["do_" + n for n in ["p", "x", "break", "xy", "é", "self", "a.b", "__x__", "do_x", ""]])
    p.pdb_instance.parseline = w.fn("parseline", parsed)
    p.console = types.SimpleNamespace(more_lines=w.fn("console.more_lines"))
    t = w.rng.choice([text(w.rng), text(w.rng), "\x1a", " \x1a\n"])
    # readline hands its more_lines to multiline_input
    got = []

    class Take:
        def get_completer(self): pass
        def set_completer(self, c): pass

        def multiline_input(self, more, *a):
            got.append(more)
            return ""
    p.readline_wrapper = Take()
    p.readline()
    return [t], None, p, "self.", [], lambda: got[0](t), attrs


def op_readline(w):
    p = repl(w)
    return [], None, p, "self.", ["prompt", "readline_wrapper"], p.readline


def op_complete(w):
    p = repl(w)
    r = w.rng
    names = [n for n in ["p", "x", "break", "xy", "é", "self", "a.b", "__x__", "do_x"]]
    p.pdb_instance, attrs = helper(w, ["complete_" + n for n in names])
    q = p.pdb_instance
    many = lambda w: w.rng.choice([None, [], ["a"], ["a", "b"], ["a", 1, None]])
    for n in list(vars(q)):
        setattr(q, n, w.fn(n, many))
    q.completedefault, q.completenames = w.fn("completedefault", many), w.fn("completenames", many)
    q.parseline = w.fn("parseline", parsed)
    if r.random() < .8:
        p.completion_matches = many(w)
    t, i = word(r), r.choice([0, 0, 0, 1, 2, 3, -1, -2, -4, 10 ** 30])
    return [t, i], None, p, "self.", ["completion_matches", "readline_wrapper"], lambda: p.complete(t, i), attrs


def op_genColors(w):
    p = repl(w)
    p.pdb_instance, attrs = helper(w, ["do_" + n for n in ["p", "x", "a", "é", "if"]])
    t = text(w.rng)

    def run():
        with Patch((pdb, "_pyrepl", pyrepl_module(w, {"gen_colors": w.fn("_pyrepl.utils.gen_colors", lambda w: [w.obj() for _ in range(w.rng.randrange(3))])}))):
            return [x if isinstance(x, Obj) else [x.span.start, x.span.end, x.tag] for x in p.gen_colors(t)]
    return [t], None, p, "self.", [], run, attrs


def op_consoleInit(w):
    p = bare(w, pdb._PdbInteractiveConsole)
    a = w.rng.choice([(), (w.some(), w.some())])

    def run():
        with Patch((code.InteractiveConsole, "__init__", lambda self, **k: w.call("InteractiveConsole.__init__", (), k))):
            return p.__init__(*a)
    return a, None, p, "self.", ["_message"], run


def op_write(w):
    p = bare(w, pdb._PdbInteractiveConsole)
    p._message = None if w.rng.random() < .5 else w.fn("self._message")
    d = text(w.rng)

    def run():
        with Patch((code.InteractiveConsole, "write", lambda self, *a: w.call("InteractiveConsole.write", a))):
            return p.write(d)
    attrs = [["self._message", None if p._message is None else {"m": "message"}]]
    return [d], None, None, "self.", [], run, attrs


def op_consoleMore(w):
    p = bare(w, pdb._PdbInteractiveConsole)
    w.bad = .6
    p.compile = w.fn("self.compile", lambda w: w.rng.choice([None, w.obj(), 0, ""]), [OverflowError, SyntaxError, ValueError, UnicodeDecodeError, IndentationError])
    t = text(w.rng)
    return [t], None, None, "self.", [], lambda: p.more_lines(t)


class FrameO(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    @property
    def f_locals(self):
        return self.w.call("f_locals", (self,))


def warn(w):
    import _py_warnings
    return Patch((_py_warnings._wm, "warn", lambda m, category, stacklevel: w.call("warn", (m,), {}, None, [DeprecationWarning])))


def op_localsGet(w):
    p = bare(w)
    p.curframe = None if w.rng.random() < .2 else FrameO(w)

    def run():
        with warn(w):
            return p.curframe_locals
    return [], None, p, "self.", ["curframe"], run


def op_localsSet(w):
    p = bare(w)
    v = w.some()
    p.curframe = None

    def run():
        with warn(w):
            p.curframe_locals = v
    return [v], None, p, "self.", ["curframe"], run


def op_colorize(w):
    p = bare(w)
    r = w.rng
    p.colorize = r.choice([True, True, False, None, 1])
    v = text(r)
    m = None if r.random() < .2 else pyrepl_module(w, {"gen_colors": lambda *a: listed(w, a), "disp_str": w.fn("_pyrepl.utils.disp_str", lambda w: ([text(w.rng) for _ in range(w.rng.randrange(3))], w.some()))})

    def run():
        with Patch((pdb, "_pyrepl", m)):
            return p._colorize_code(v)
    return [v], None, p, "self.", ["colorize"], run, [["pdb._pyrepl", None if m is None else {"m": "_pyrepl"}]]


def listed(w, a):
    return w.call("_pyrepl.utils.gen_colors", a, {}, lambda w: [w.obj() for _ in range(w.rng.randrange(3))])


class RcFile(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        r = w.rng
        self.w, self.lines = w, [text(r) for _ in range(r.randrange(4))]
        self.end = None if r.random() < .7 else make(r.choice([OSError, IsADirectoryError, UnicodeDecodeError, KeyboardInterrupt]), "end")
        w.files.append([self.n, [val(l) for l in self.lines], None if self.end is None else [[k.__name__ for k in type(self.end).__mro__], str(self.end) if type(self.end) is not UnicodeDecodeError else "end"]])

    def __iter__(self):
        yield from self.lines
        if self.end is not None:
            raise self.end

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.w.call("close", (self,), {}, None, [OSError])


INIT = ["completekey", "stdin", "stdout", "skip", "nosigint", "readrc", "mode", "backend", "colorize"]
SELF = ["use_rawinput", "prompt", "aliases", "displaying", "mainpyfile", "_wait_for_mainpyfile", "tb_lineno", "mode", "colorize", "pyrepl_input", "allow_kbdint", "nosigint", "identchars", "rcLines", "commands", "commands_defining", "commands_bnum",
        "async_shim_frame", "async_awaitable", "_chained_exceptions", "_chained_exception_index", "_current_task", "lineno", "stack", "curindex", "curframe", "_user_requested_quit", "stdin", "stdout"]


def op_init(w):
    r = w.rng
    p = bare(w)
    w.bad = r.choice([0, .03, .1])
    a = {n: w.some() for n in INIT if r.random() < .4}
    system = [w.obj(), w.obj()]
    if r.random() < .2:
        a["stdin"] = system[0]
    env, table = available(w)
    rl = types.SimpleNamespace(set_completer_delims=w.fn("readline.set_completer_delims", None, [ImportError]))
    table["readline"] = lambda: (w.call("import readline", (), {}, None, [ImportError, ModuleNotFoundError]), rl)[1]
    if r.random() < .9:  # what cmd.Cmd.__init__ leaves
        p.stdin, p.stdout = w.obj(), w.obj()
    w.sets = [(p, "self.", [lambda w: ("stdin", w.obj()), lambda w: ("prompt", "z"), lambda w: ("curframe", 1), lambda w: ("mode", 1), lambda w: ("use_rawinput", 1)])]
    path = lambda w: w.rng.choice(["/a/.pdbrc", "/b/.pdbrc"])

    def run():
        old = sys.stdin, sys.stdout
        try:
            with env, Patch((BUILTINS, "__import__", Finder(w, table)), (pdb, "get_default_backend", w.fn("get_default_backend")), (pdb.bdb.Bdb, "__init__", lambda self, **k: w.call("bdb.Bdb.__init__", (), k)),
                            (cmd.Cmd, "__init__", lambda self, *x: w.call("cmd.Cmd.__init__", x)), (pdb, "sys", types.SimpleNamespace(audit=w.fn("sys.audit"), stdin=system[0], stdout=system[1])),
                            (pdb._colorize, "can_colorize", w.fn("_colorize.can_colorize")), (pdb, "PdbPyReplInput", w.fn("PdbPyReplInput")),
                            (os.path, "expanduser", w.fn("os.path.expanduser", path)), (os.path, "abspath", w.fn("os.path.abspath", path)), (pdb, "open", w.fn("open", lambda w: RcFile(w), [OSError, FileNotFoundError, PermissionError]))):
                return p.__init__(**a)
        finally:
            sys.stdin, sys.stdout = old
    return [], [[k, val(v)] for k, v in a.items()], p, "self.", SELF, run, [["sys.stdin", val(system[0])], ["sys.stdout", val(system[1])]]


# How a line is read and run
def op_autoIndent(w):
    p = bare(w)
    p.completenames = w.obj()
    got = []
    rl = types.SimpleNamespace(set_startup_hook=lambda *a: got.extend(a), get_current_history_length=w.fn("readline.get_current_history_length", number), get_history_item=w.fn("readline.get_history_item", lambda w: w.rng.choice([None, text(w.rng), text(w.rng), text(w.rng) + ":"])),
                               insert_text=w.fn("readline.insert_text"))
    with Patch((BUILTINS, "__import__", Finder(w, {"readline": lambda: rl}))):
        with p._enable_multiline_input():
            pass
    return [], None, None, "self.", [], got[0]


def op_multiline(w):
    p = bare(w)
    p.completenames = w.obj()  # the class has the method, so that it is never missing
    w.sets = [(p, "self.", [lambda w: ("completenames", w.obj())])]
    w.bad = w.rng.choice([.1, .4])
    rl = types.SimpleNamespace(set_startup_hook=w.fn("readline.set_startup_hook"))

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, {"readline": lambda: (w.call("import readline", (), {}, None, [ImportError, ModuleNotFoundError]), rl)[1]}))):
            with p._enable_multiline_input():
                return w.call("body")
    return [], None, p, "self.", ["completenames"], run


SOURCES = ["x", "x = 1", "[y for y in l]", "if x:\n  y\n", "lambda: x", 'f"""a\n\n  b"""', "", "\n", "é", "\u3000\n a", "x\x0cy", "await f()"]


class Code(Obj):
    """A code object of the outside"""
    w = None

    @property
    def co_consts(self):
        return self.w.call("co_consts", (self,), {}, lambda w: tuple(w.rng.choice([None, 1, "a", w.obj(), (lambda: 0).__code__, op_init.__code__]) for _ in range(w.rng.randrange(5))))

    @property
    def co_freevars(self):
        return self.w.call("co_freevars", (self,), {}, lambda w: tuple(w.rng.sample(["x", "y", "l", "__pdb_eval__", "gone"], w.rng.randrange(4))))


def coded(w):
    c = Code(w.obj().n)
    c.w = w
    return c


def some_names(w):
    r = w.rng
    return {n: w.some() for n in r.sample(["x", "y", "l", "é", "__pdb_eval__", "__pdb_locals", "a" * 80, "write_back"], r.randrange(5))}


class Mapping(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def update(self, d):
        return self.w.call("update", (self, d))

    def __or__(self, other):
        return self.w.call("|", (self, other), {}, some_names)


def op_closure(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    p.message = w.fn("self.message")
    src, g, l = r.choice(SOURCES), w.obj(), Mapping(w)

    def execute(*a, **k):
        if not k:
            w.call("exec", a, {}, None, [SyntaxError, RuntimeError])
            a[2]["__pdb_outer"] = lambda: w.call("__pdb_outer", (), {}, coded)
            return
        back = some_names(w)
        if r.random() < .95:
            back["__pdb_eval__"] = w.obj()
        left = w.call("exec", a, {"closure": [[c.cell_contents] for c in k["closure"]]}, [w.some(), back])
        a[2]["__pdb_eval__"].update(result=left[0], write_back=left[1])

    def run():
        with Patch((pdb, "exec", execute), (pdb, "dict", w.fn("dict", some_names)), (pdb, "repr", w.fn("repr", anystr)), (pdb, "compile", w.fn("compile", coded, [SyntaxError, IndentationError, ValueError]))):
            return p._exec_in_closure(src, g, l)
    return [src, g, l], None, None, "self.", [], run


def op_execAwait(w):
    p = bare(w)
    src, g, l = w.rng.choice(SOURCES), Mapping(w), Mapping(w)
    p.async_awaitable = None

    def execute(src, ns):
        w.call("exec", (src, ns))
        ns["__pdb_await"] = w.fn("__pdb_await")

    def run():
        with Patch((pdb, "exec", execute)):
            return p._exec_await(src, g, l)
    return [src, g, l], None, p, "self.", ["async_awaitable"], run


class File(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def write(self, t):
        return self.w.call("write", (self, t))

    def flush(self):
        return self.w.call("flush", (self,))

    def readline(self):
        return self.w.call("readline", (self,), {}, lambda w: w.rng.choice(["", "x\n", "  y\r\n", "\n", text(w.rng), text(w.rng) + "\n"]))


class Within:
    """A context manager of the outside"""

    def __init__(self, w, name, args):
        self.w, self.name, self.args = w, name, args

    def __enter__(self):
        self.w.call("enter " + self.name, self.args)

    def __exit__(self, c, e, tb):
        self.w.call("exit " + self.name, (None if c is None else c.__name__,))


def op_readCode(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.02, .05, .2])
    p.use_rawinput, p.stdin, p.stdout, p.lastcmd, p.async_shim_frame = r.choice([True, False, 1]), File(w), File(w), "old", r.choice([None, w.obj()])
    w.sets = [(p, "self.", [lambda w: ("use_rawinput", w.rng.random() < .5), lambda w: ("stdout", File(w)), lambda w: ("stdin", File(w)), lambda w: ("async_shim_frame", w.obj()), lambda w: ("lastcmd", "z")])]
    p._enable_multiline_input = lambda *a: Within(w, "_enable_multiline_input", a)
    line = r.choice(["x", "if x:", "", "await f()", "  ", "é"])
    odds = r.choice([.2, .5, .9])

    def compiled(t, *a):
        if r.random() < .15:
            old, w.bad, w.outside = w.bad, 1, True
            try:
                return w.call("codeop.compile_command", (t,) + a, {}, None, [SyntaxError, SyntaxError, IndentationError])
            finally:
                w.bad, w.outside = old, False
        return w.call("codeop.compile_command", (t,) + a, {}, lambda w: None if r.random() < odds else w.obj())

    def run():
        with Patch((pdb, "codeop", types.SimpleNamespace(compile_command=compiled)), (pdb, "input", w.fn("input", anystr, [EOFError, KeyboardInterrupt, EOF2, KI2])), (pdb, "print", w.fn("print"))):
            return p._read_code(line)
    return [line], None, p, "self.", ["use_rawinput", "stdin", "stdout", "lastcmd", "async_shim_frame"], run


class FrameD(FrameO):
    """A frame whose names can be read, each time as a call"""
    kind = staticmethod(lambda w: w.obj())

    @property
    def f_locals(self):
        return self.w.call("f_locals", (self,), {}, self.kind)

    @property
    def f_globals(self):
        return self.w.call("f_globals", (self,), {}, self.kind)


def op_default(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.02, .1, .3])
    p.curframe = None if r.random() < .04 else FrameD(w)
    p.stdin, p.stdout = w.obj(), w.obj()
    p.displayhook = displayhook
    system = types.SimpleNamespace(stdin=w.obj(), stdout=w.obj(), displayhook=w.obj())
    before = [["sys." + n, val(v)] for n, v in vars(system).items()]
    w.sets = [(p, "self.", [lambda w: ("stdin", w.obj()), lambda w: ("stdout", w.obj()), lambda w: ("curframe", FrameD(w))]), (system, "sys.", [lambda w: ("stdout", w.obj()), lambda w: ("displayhook", w.obj()), lambda w: ("stdin", w.obj())])]
    p._read_code = w.fn("self._read_code", lambda w: r.choice([(None, None, False), (w.obj(), "x", False), (w.obj(), "", False), (w.obj(), "x", False), (None, "await x", True)]))
    p._exec_await, p._exec_in_closure, p._error_exc = w.fn("self._exec_await"), w.fn("self._exec_in_closure"), w.fn("self._error_exc")
    line = r.choice(["x", "!x", "! x ", "", "!", "!!x", " !x", "!\u3000x\n", text(r)])

    def run():
        with Patch((pdb, "sys", system), (pdb, "exec", w.fn("exec"))):
            return p.default(line)
    return [line], None, p, "self.", ["stdin", "stdout", "curframe"], run, before, [("sys." + n, system, n) for n in vars(system)]


def displayhook():
    pass


def op_newDebugger(w):
    p = bare(w)
    p.completekey, p.stdin, p.stdout = w.some(), w.obj(), w.obj()

    def run():
        old = pdb.Pdb
        with Patch((pdb, "Pdb", w.fn("Pdb"))):
            return old._create_recursive_debugger(p)
    return [], None, p, "self.", ["completekey", "stdin", "stdout"], run


class Debugger(Obj):
    def __init__(self, w):
        self.__dict__.update(n=w.obj().n, w=w)

    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v))

    @property
    def run(self):
        return self.w.call("run", (self,))

    @property
    def lastcmd(self):
        return self.w.call("lastcmd", (self,))


def op_debug(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.02, .1])
    p.curframe = None if r.random() < .04 else FrameD(w)
    p.prompt, p.lastcmd = r.choice(["(Pdb) ", "((Pdb)) ", "", " \t", "\u3000é\n", text(r)]), "old"
    w.sets = [(p, "self.", [lambda w: ("curframe", FrameD(w)), lambda w: ("prompt", "z "), lambda w: ("lastcmd", "u")])]
    for n in ["_print_invalid_arg", "stop_trace", "message", "_error_exc", "start_trace"]:
        setattr(p, n, w.fn("self." + n))
    p._create_recursive_debugger = w.fn("self._create_recursive_debugger", Debugger)
    a = r.choice(["", "x", "f(1)", " "])

    def run():
        with Patch((pdb, "sys", types.SimpleNamespace(call_tracing=w.fn("sys.call_tracing")))):
            return p.do_debug(a)
    return [a], None, p, "self.", ["curframe", "prompt", "lastcmd"], run


class ConsoleO(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def interact(self, **k):
        return self.w.call("interact", (self,), k, None, [SystemExit])


def op_interact(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.02, .1])
    p.curframe = None if r.random() < .04 else FrameD(w)
    if p.curframe:
        p.curframe.kind = some_names
    p.pyrepl_input = r.choice([None, w.obj()])
    w.sets = [(p, "self.", [lambda w: ("pyrepl_input", None), lambda w: ("pyrepl_input", w.obj())])]
    p.message = message_of(w)
    p._enable_rlcompleter = lambda *a: Within(w, "_enable_rlcompleter", a)
    table = {"_pyrepl.simple_interact": lambda: (w.call("import _pyrepl.simple_interact", (), {}, None, [ImportError]), types.SimpleNamespace(run_multiline_interactive_console=w.fn("run_multiline_interactive_console", None, [SystemExit])))[1]}
    a = w.some()

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, table)), (pdb, "_PdbInteractiveConsole", w.fn("_PdbInteractiveConsole", ConsoleO))):
            return p.do_interact(a)
    return [a], None, p, "self.", ["curframe", "pyrepl_input"], run


def message_of(w):
    def message(*a):
        return w.call("self.message", a)
    return message


class Aw(Obj):
    """Something to wait for"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __await__(self):
        self.w.call("await", (self,))
        return iter(())


class SelfFrame(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    @property
    def f_back(self):
        return self.w.call("f_back", (self,))


def op_async(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.01, .05, .2])
    p.async_awaitable, p.async_shim_frame = None if r.random() < .9 else w.obj(), None
    p.breaks, p.returnframe, p.stoplineno, p.stopframe = r.choice([{}, {"f": [1]}]), r.choice([None, None, w.obj()]), r.choice([-1, -1, 0, 3]), w.obj()
    w.sets = [(p, "self.", [lambda w: ("breaks", {}), lambda w: ("breaks", {"g": [2]}), lambda w: ("returnframe", w.obj()), lambda w: ("stoplineno", 5)])]
    for n in ["set_trace", "stop_trace", "set_continue", "start_trace", "_error_exc"]:
        setattr(p, n, w.fn("self." + n))
    p.set_enterframe = lambda *a: Within(w, "set_enterframe", a)
    turns = [0]

    def dispatch(*a):
        turns[0] += 1
        sets, w.sets, again = w.sets, [(p, "self.", [lambda w: ("async_awaitable", Aw(w))])], r.random() < .6 and turns[0] < 50
        try:
            # the change has to come when the await command was given
            old, r.random = r.random, Chance(r, again)
            return w.call("self.trace_dispatch", a)
        finally:
            r.random, w.sets = old, sets
    p.trace_dispatch = dispatch
    a = r.choice([(), (None,), (w.obj(),), (None, r.choice([None, ["p x"]])), (w.obj(), ["p x", "c"])])

    def run():
        with Patch((pdb, "sys", types.SimpleNamespace(_getframe=w.fn("sys._getframe", SelfFrame)))):
            c = p.set_trace_async(*a[:1], **({"commands": a[1]} if a[1:] else {}))
            try:
                c.send(None)
            except StopIteration as e:
                return e.value
            raise AssertionError("it waits")
    return list(a), None, p, "self.", ["async_awaitable", "async_shim_frame", "breaks", "returnframe", "stoplineno", "stopframe"], run


class Chance:
    """The first answer decides whether an attribute changes, the others are those of the generator"""

    def __init__(self, r, first):
        self.f, self.first = type(r).random.__get__(r), first

    def __call__(self):
        first, self.first = self.first, None
        return self.f() if first is None else 0 if first else 1


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"init": 4, "cmdloop": 2, "complete": 2}


def out(rng, seen):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = World(rng)
    args, extra, holder, prefix, names, run, *more = OPS[name](w)
    attrs = [[prefix + n, val(v)] for n, v in vars(holder).items() if n in names] if holder is not None else []
    attrs += more[0] if more else []
    try:
        r = ["ok", val(run())]
        seen["out %s ok" % name] += 1
    except Shape:
        raise
    except BaseException as e:
        if type(e).__name__ == "Shape":
            raise
        text_ = "end" if type(e) is UnicodeDecodeError and e.args == ("end",) else str(e)
        r = ["exc", type(e).__name__, text_]
        seen["out %s %s" % (name, type(e).__name__)] += 1
    also = more[1] if more[1:] else []
    left = [([val(vars(holder)[n])] if n in vars(holder) else None) for n in names] if holder is not None else []
    left += [[val(vars(o)[n])] for _, o, n in also]
    return {"mod": "textlibs", "fn": "pdb.out", "op": name, "args": [val(a) for a in args], "with": extra, "attrs": attrs, "script": w.script, "files": w.files, "names": [prefix + n for n in names] + [a[0] for a in also], "_py": [r, w.log, left]}
