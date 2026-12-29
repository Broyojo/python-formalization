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
    if isinstance(x, bytes):
        return [{"m": "bytes"}, x.decode("latin-1")]
    if isinstance(x, float):
        return {"m": repr(x)}
    if isinstance(x, frozenset):
        return "".join(sorted(x))
    if isinstance(x, dict):
        return {"d": [[val(k), val(v)] for k, v in x.items()]}
    if isinstance(x, BaseException):
        return [[k.__name__ for k in type(x).__mro__], str(x)]
    if isinstance(x, type):
        return {"m": x.__name__}
    if isinstance(x, (list, tuple)):
        return [val(v) for v in x]
    if isinstance(x, (set, SelectorKey)):
        return [{"m": "set"}] + sorted(x) if isinstance(x, set) else val(x.fileobj)
    if isinstance(x, pdb.Pdb):
        return {"m": "self"}
    if isinstance(x, (types.MethodType, types.FunctionType)):
        return {"m": x.__name__}
    if isinstance(x, types.CodeType):
        return {"m": x.co_name}
    raise Shape(type(x))


class SelectorKey:
    """What select gives for a file; it is known by this file"""

    def __init__(self, fileobj):
        self.fileobj = fileobj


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
        if self.sets and r.random() < (.4 if name == "hash" else .1):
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


def told(w, name="self._error_exc"):
    """A function that asks for the handled exception by itself: this is written down with the call"""
    return lambda *a, **k: w.call(name, a, {**k, "sys.exception()": sys.exception()})


class Left(list):
    """The arguments without a default; left has the others, None for one that is left out"""

    def __init__(self, args, *left):
        super().__init__(args)
        self.left = [None if x is LEFT else [x] for x in left]


LEFT = object()


def given(w, *names, some=None):
    """For each name an argument, or LEFT, and a call of f that gives the others by place or by name"""
    r = w.rng
    values = {n: LEFT if r.random() < .45 else (some or (lambda w, n: w.some()))(w, n) for n in names}

    def call(f, *first):
        a, k, place = list(first), {}, r.random() < .5
        for n, v in values.items():
            if v is LEFT:
                place = False
            elif place:
                a.append(v)
            else:
                k[n] = v
        return f(*a, **k)
    return list(values.values()), call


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
    a, call = given(w, "ns", "message")

    def run():
        with Patch((code.InteractiveConsole, "__init__", lambda self, **k: w.call("InteractiveConsole.__init__", (), k))):
            return call(p.__init__)
    return Left([], *a), None, p, "self.", ["_message"], run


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


class Leaving(Within):
    """Its exit raises, now and then, just the SyntaxError that _read_code looks for"""

    def __exit__(self, *a):
        w, old = self.w, self.w.bad
        if w.rng.random() < .15:
            w.bad, w.outside = 1, True
        try:
            if w.outside:
                w.call("exit " + self.name, (None if a[0] is None else a[0].__name__,), {}, None, [SyntaxError])
            else:
                super().__exit__(*a)
        finally:
            w.bad, w.outside = old, False


def op_readCode(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.02, .05, .2])
    p.use_rawinput, p.stdin, p.stdout, p.lastcmd, p.async_shim_frame = r.choice([True, False, 1]), File(w), File(w), "old", r.choice([None, w.obj()])
    w.sets = [(p, "self.", [lambda w: ("use_rawinput", w.rng.random() < .5), lambda w: ("stdout", File(w)), lambda w: ("stdin", File(w)), lambda w: ("async_shim_frame", w.obj()), lambda w: ("lastcmd", "z")])]
    p._enable_multiline_input = lambda *a: Leaving(w, "_enable_multiline_input", a)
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
    p._exec_await, p._exec_in_closure, p._error_exc = w.fn("self._exec_await"), w.fn("self._exec_in_closure"), told(w)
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
    for n in ["_print_invalid_arg", "stop_trace", "message", "start_trace"]:
        setattr(p, n, w.fn("self." + n))
    p._error_exc = told(w)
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
    for n in ["set_trace", "stop_trace", "set_continue", "start_trace"]:
        setattr(p, n, w.fn("self." + n))
    p._error_exc = told(w)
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
    by = r.random() < .3
    f, c = r.choice([LEFT, None, w.obj(), w.obj()]), r.choice([LEFT, None, ["p x"], ["p x", "c"], []])

    def run():
        with Patch((pdb, "sys", types.SimpleNamespace(_getframe=w.fn("sys._getframe", SelfFrame)))):
            waits = p.set_trace_async(*([] if f is LEFT or by else [f]), **{n: v for n, v in {"frame": f if by else LEFT, "commands": c}.items() if v is not LEFT})
            try:
                waits.send(None)
            except StopIteration as e:
                return e.value
            raise AssertionError("it waits")
    return Left([], f, c), None, p, "self.", ["async_awaitable", "async_shim_frame", "breaks", "returnframe", "stoplineno", "stopframe"], run


class Chance:
    """The first answer decides whether an attribute changes, the others are those of the generator"""

    def __init__(self, r, first):
        self.f, self.first = type(r).random.__get__(r), first

    def __call__(self):
        first, self.first = self.first, None
        return self.f() if first is None else 0 if first else 1


# Help and completion
class Doc(Obj):
    """Something with a __doc__ that is asked for as a call"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    @property
    def __doc__(self):
        return self.w.call("__doc__", (self,), {}, lambda w: w.rng.choice([None, "", text(w.rng), " x\n\n  y\n"]))


def op_help(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([.05, .4])
    a = r.choice(["", "p", "x", "exec", "é'", "__doc__", "a b", "q" * 90])
    attrs = [["sys.flags.optimize", val(r.choice([0, 0, 1, 2, 3]))]]
    if r.random() < .5:
        setattr(p, "help_" + a, w.fn("self.help_" + a, None, [AttributeError, KeyError]))
        attrs.append(["self.help_" + a, {"o": 1}])
    elif a in ("exec", "pdb"):
        a = "x"
    if r.random() < .7:
        c = Doc(w)
        setattr(p, "do_" + a, c)
        attrs.append(["self.do_" + a, val(c)])
    elif a == "p":
        a = "nothing"
    p.error, p.message, p._help_message_from_doc = w.fn("self.error"), w.fn("self.message"), w.fn("self._help_message_from_doc")

    def run():
        with Patch((cmd.Cmd, "do_help", lambda self, *a: w.call("cmd.Cmd.do_help", a)), (pdb, "sys", types.SimpleNamespace(flags=types.SimpleNamespace(optimize=attrs[0][1]["i"])))):
            return p.do_help(a)
    return [a], None, None, "self.", [], run, attrs


def op_helpExec(w):
    p = bare(w)
    p.help_exec, p.message = Doc(w), w.fn("self.message")
    return [], None, p, "self.", ["help_exec"], lambda: pdb.Pdb.help_exec(p)


def op_helpPdb(w):
    p = bare(w)

    def run():
        with Patch((pdb, "help", w.fn("help"))):
            return p.help_pdb()
    return [], None, None, "self.", [], run


class Completing(pdb.Pdb):
    """rlcompleter of pdb is a property, so that an instance cannot have another one"""
    w = None

    @property
    def rlcompleter(self):
        return self.w.call("rlcompleter", (), {}, Maker)


class Maker(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __call__(self, ns):
        return self.w.call("Completer", (self, ns), {}, Completer)


class Completer(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    @property
    def complete(self):
        if self.w.bound:
            return self.w.call("bound complete", (self,))
        return lambda t, i: self.w.call("complete", (self, t, i), {}, lambda w: None if w.rng.random() < .3 else w.rng.choice([t, "x", w.obj()]))


def readline_of(w):
    rl = types.SimpleNamespace(get_completer=w.fn("readline.get_completer"), set_completer=w.fn("readline.set_completer"), get_begidx=w.fn("readline.get_begidx", number))
    return {"readline": lambda: (w.call("import readline", (), {}, None, [ImportError, ModuleNotFoundError]), rl)[1]}


def op_rlcompleter(w):
    p = bare(w)
    if w.rng.random() < .2:
        p._rlcompleter = w.obj()
    table = readline_of(w) | {"rlcompleter": lambda: types.SimpleNamespace(Completer=w.call("from rlcompleter import Completer", (), {}, None, [ImportError]))}

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, table))):
            return p.rlcompleter
    return [], None, p, "self.", ["_rlcompleter"], run


def four(w):
    return [w.rng.choice(["", "x", "p", "$x", "é"]), w.some(), w.some(), w.some()]


def op_completenames(w):
    p = bare(w)
    r = w.rng
    p.aliases = {n: w.some() for n in r.sample(["x", "xy", "p", "$x1", "é", "q"], r.randrange(5))}
    w.sets = [(p, "self.", [lambda w: ("aliases", {"x9": "p 1"})])]
    p._complete_expression, p.completedefault = w.fn("self._complete_expression"), w.fn("self.completedefault")
    a = four(w)

    def run():
        with Patch((cmd.Cmd, "completenames", lambda self, *a: w.call("cmd.Cmd.completenames", a, {}, lambda w: r.choice([[], [], ["p"], ["pp", w.obj()]])))):
            return p.completenames(*a)
    return a, None, p, "self.", ["aliases"], run


FILES = ["a.py", "A.PY", "b.pyw", "b.PyW", "c.pyc", "py", ".py", "é.pY", "d.p\u212a", "\u0130.py", "x", "", "a.py ", "pyw", "/d/e.PYW"]


def op_location(w):
    p = bare(w)
    r = w.rng
    p._complete_expression = w.fn("self._complete_expression", lambda w: r.choice([[], ["x"], ["f", w.obj()]]))
    a = four(w)
    a[1] = r.choice(["b x", "b x:", "b x,", "b x: ", "b x,\t", "", ":", "b x:1", text(r)])
    isfile = lambda w: r.random() < .7

    def run():
        with Patch((pdb.glob, "glob", w.fn("glob.glob", lambda w: r.sample(FILES, r.randrange(5)))), (pdb.glob, "escape", w.fn("glob.escape", anystr)), (os.path, "isdir", w.fn("os.path.isdir", lambda w: r.random() < .3)), (os.path, "isfile", w.fn("os.path.isfile", isfile))):
            return p._complete_location(*a)
    return a, None, None, "self.", [], run


def op_bpnumber(w):
    p = bare(w)
    r = w.rng
    l = [None] + [r.choice([None, w.obj()]) for _ in range(r.choice([0, 1, 3, 13, 30, 120]))]

    def run():
        with Patch((pdb.bdb.Breakpoint, "bpbynumber", l)):
            return p._complete_bpnumber(a, "b", 0, 0)
    a = r.choice(["", "1", "2", "10", "0", "x", "3", "01", "-1"])
    return [a], None, None, "self.", [], run, [["Breakpoint.bpbynumber", val(l)]]


def globals_with(w):
    r = w.rng
    d = some_names(w)
    if r.random() < .6:
        d["__pdb_convenience_variables"] = {n: w.some() for n in r.sample(["x", "xy", "_frame", "é", ""], r.randrange(4))}
    return d


class Dir(Obj):
    pass


def op_expression(w):
    p = bare(w)
    r = w.rng
    w.bad = r.choice([0, .05, .2])
    p.curframe = None if r.random() < .05 else FrameD(w)
    if p.curframe:
        p.curframe.kind = globals_with
    t = r.choice(["", "x", "l", "$", "$x", "$_f", "x.", "x.a", "x.a.b", "$x.", "$x.a.b.c", ".", "..", "gone.a", "é", "__pdb", "x..y", "$.a"])

    def run():
        with Patch((pdb, "getattr", w.fn("getattr", None, [AttributeError])), (pdb, "dir", w.fn("dir", lambda w: r.sample(["a", "ab", "b", "__x__", "é", "y"], r.randrange(6))))):
            return p._complete_expression(t, "p", 0, 0)
    return [t], None, p, "self.", ["curframe"], run


def op_indentation(w):
    p = bare(w)
    rl = readline_of(w)

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, rl))):
            return p._complete_indentation("", "", 0, 0)
    return [], None, None, "self.", [], run


def op_multilineNames(w):
    p = bare(w)
    p._complete_indentation, p.completedefault = w.fn("self._complete_indentation"), w.fn("self.completedefault")
    a = four(w)
    a[0] = w.rng.choice(["", " ", "\t", "\u3000", "x", " x", text(w.rng)])
    return a, None, None, "self.", [], lambda: p.complete_multiline_names(*a)


def completing(w):
    p = bare(w, Completing)
    p.__dict__["w"] = w
    w.bound = False
    return p


def op_completedefault(w):
    p = completing(w)
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    p.curframe = None if r.random() < .05 else FrameD(w)
    t = r.choice(["", "x", "$", "$x", "$_f", "é"])
    if p.curframe:
        p.curframe.kind = globals_with if t[:1] == "$" else Mapping
    return [t], None, p, "self.", ["curframe"], lambda: p.completedefault(t, "p", 0, 0)


def op_enableCompleter(w):
    p = completing(w)
    w.bound = True
    w.bad = w.rng.choice([.05, .3])
    ns = w.obj()

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, readline_of(w)))):
            with p._enable_rlcompleter(ns):
                return w.call("body")
    return [ns], None, None, "self.", [], run


# The targets
def op_scriptInit(w):
    p = bare(w, pdb._ScriptTarget)
    r = w.rng
    p._check, p._safe_realpath = w.fn("self._check"), w.fn("self._safe_realpath")
    system = types.SimpleNamespace(path=[w.some() for _ in range(r.randrange(4))], flags=types.SimpleNamespace(safe_path=r.random() < .3))
    before = [["sys.path", val(system.path)], ["sys.flags.safe_path", val(system.flags.safe_path)]]
    t = w.obj()

    def run():
        with Patch((pdb, "sys", system), (os.path, "dirname", w.fn("os.path.dirname"))):
            return p.__init__(t)
    return [t], None, p, "self.", ["_target"], run, before, [("sys.path", system, "path")]


NAMES = ["x.py", "", "é", "a b", "/x/y.py", "it's", "x\n", "\ud800", "q" * 300]


def exiting(w):
    return types.SimpleNamespace(exit=w.fn("sys.exit", None, [SystemExit]))


def op_scriptCheck(w):
    t = w.rng.choice(NAMES)

    def run():
        with Patch((pdb, "sys", exiting(w)), (pdb, "print", w.fn("print")), (os.path, "exists", w.fn("os.path.exists")), (os.path, "isdir", w.fn("os.path.isdir"))):
            return pdb._ScriptTarget._check(t)
    return [t], None, None, "self.", [], run


def op_safeRealpath(w):
    t = w.obj()

    def run():
        with Patch((os.path, "realpath", w.fn("os.path.realpath")), (os.path, "exists", w.fn("os.path.exists"))):
            return pdb._ScriptTarget._safe_realpath(t)
    return [t], None, None, "self.", [], run


class Bytes(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: w.rng.choice(["b''", "b'x\\n'", 'b"\\xff\'"']))


class CodeFile(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.w.call("close", (self,))

    def read(self):
        return self.w.call("read", (self,), {}, Bytes)


def targeted(w, cls, what, target, extra=(), more=()):
    p = bare(w, cls)
    names = ["_target", "_code", "_spec"]
    if w.rng.random() < .97:
        p._target = target
    if cls is not pdb._ScriptTarget:
        p._code, p._spec = Module(w), Module(w)
    if what in ("__repr__",):
        run = lambda: cls.__repr__(p)
    else:
        def run():
            with Patch(*extra):
                return getattr(p, what)
    return [cls.__name__], None, p, "self.", names, run, list(more)


class Module(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    co_filename = property(lambda self: self.w.call("co_filename", (self,)))
    parent = property(lambda self: self.w.call("parent", (self,)))
    loader = property(lambda self: self.w.call("loader", (self,)))


def op_targetRepr(w):
    return targeted(w, w.rng.choice([pdb._ScriptTarget, pdb._ModuleTarget, pdb._ZipTarget]), "__repr__", w.rng.choice(NAMES))


def op_scriptFilename(w):
    return targeted(w, pdb._ScriptTarget, "filename", w.obj())


def op_scriptCode(w):
    return targeted(w, pdb._ScriptTarget, "code", w.rng.choice(NAMES), [(pdb.io, "open_code", w.fn("io.open_code", CodeFile))])


def op_scriptNamespace(w):
    b = w.obj()
    return targeted(w, pdb._ScriptTarget, "namespace", w.obj(), [(pdb, "__builtins__", b)], [["pdb.__builtins__", val(b)]])


def op_moduleFilename(w):
    return targeted(w, w.rng.choice([pdb._ModuleTarget, pdb._ZipTarget]), "filename", w.obj())


def op_moduleCode(w):
    return targeted(w, w.rng.choice([pdb._ModuleTarget, pdb._ZipTarget]), "code", w.obj())


def op_moduleNamespace(w):
    b = w.obj()
    return targeted(w, w.rng.choice([pdb._ModuleTarget, pdb._ZipTarget]), "namespace", w.obj(), [(pdb, "__builtins__", b), (os.path, "normcase", w.fn("os.path.normcase")), (os.path, "abspath", w.fn("os.path.abspath"))], [["pdb.__builtins__", val(b)]])


def runpy_of(w):
    three = lambda w: (w.obj(), w.obj(), w.obj())
    m = types.SimpleNamespace(_get_module_details=w.fn("runpy._get_module_details", three, [ImportError, ModuleNotFoundError, RuntimeError]), _get_main_module_details=w.fn("runpy._get_main_module_details", three, [ImportError, ModuleNotFoundError, RuntimeError]))
    return {"runpy": lambda: (w.call("import runpy"), m)[1]}


def init_target(w, cls):
    p = bare(w, cls)
    r = w.rng
    w.bad = r.choice([.05, .4])
    t = w.obj()
    system = exiting(w)
    system.path = [w.some() for _ in range(r.randrange(3))]
    before = [["sys.path", val(system.path)]]

    def run():
        with Patch((pdb, "sys", system), (pdb, "print", w.fn("print")), (pdb.traceback, "print_exc", told(w, "traceback.print_exc")), (os.path, "realpath", w.fn("os.path.realpath")), (BUILTINS, "__import__", Finder(w, runpy_of(w)))):
            return p.__init__(t)
    return [t], None, p, "self.", ["_target", "_spec", "_code"], run, before, [("sys.path", system, "path")]


def op_moduleInit(w):
    return init_target(w, pdb._ModuleTarget)


def op_zipInit(w):
    return init_target(w, pdb._ZipTarget)


# The functions of the module, and main
class Target(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    filename = property(lambda self: self.w.call("filename", (self,)))
    namespace = property(lambda self: self.w.call("namespace", (self,)))
    code = property(lambda self: self.w.call("code", (self,)))


def op_runTarget(w):
    p = bare(w)
    t = Target(w)
    p.canonic, p.run, p._file_mtime_table = w.fn("self.canonic"), w.fn("self.run"), types.SimpleNamespace(clear=w.fn("self._file_mtime_table.clear"))
    m = types.SimpleNamespace(clear=w.fn("__main__.__dict__.clear"), update=w.fn("__main__.__dict__.update"))

    class Main:
        @property
        def __dict__(self):
            return m

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, {"__main__": lambda: (w.call("import __main__"), Main())[1]}))):
            return p._run(t)
    return [t], None, p, "self.", ["_wait_for_mainpyfile", "_user_requested_quit", "mainpyfile"], run


class Instance(Obj):
    """A Pdb of the outside: its methods are calls that begin with it"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __getattr__(self, n):
        if n == "rcLines":
            return types.SimpleNamespace(extend=lambda *a: self.w.call("rcLines.extend", (self,) + a))
        if n == "_user_requested_quit":
            return self.w.call(n, (self,), {}, lambda w: w.rng.random() < .5)
        if n == "set_trace_async":
            return lambda *a, **k: self.w.call(n, (self,) + a, k, Aw)
        return lambda *a, **k: self.w.call(n, (self,) + a, k, None, self.exc.get(n))

    exc = {"_run": [pdb.Restart, pdb.Restart, SystemExit, KeyboardInterrupt, RuntimeError], "interaction": [pdb.Restart]}


def new_pdb(w, last=LEFT):
    class Meta(type):
        def __call__(self, *a, **k):
            return w.call("Pdb", a, k, Instance)
    return (pdb, "Pdb", Meta("Pdb", (), {} if last is LEFT else {"_last_pdb_instance": last}))


def defaulted(f, first, names, patches=lambda w: []):
    """An operation whose arguments with a default are given or left out"""
    def op(w):
        a = [w.some() for _ in range(first)]
        left, call = given(w, *names)

        def run():
            with Patch(new_pdb(w), *patches(w)):
                return call(f, *a)
        return Left(a, *left), None, None, "self.", [], run
    return op


def simple(name, f, patches=lambda w: [], args=lambda w: [w.some() for _ in range(w.rng.randrange(1, 4))]):
    def op(w):
        a = args(w)

        def run():
            with Patch(new_pdb(w), *patches(w)):
                return f(*a)
        return a, None, None, "self.", [], run
    return op


op_modRun = defaulted(pdb.run, 1, ["globals", "locals"])
op_modRuneval = defaulted(pdb.runeval, 1, ["globals", "locals"])
op_modRunctx = simple("runctx", pdb.runctx, lambda w: [(pdb, "run", w.fn("pdb.run"))], lambda w: [w.some(), w.some(), w.some()])
op_modTest = simple("test", pdb.test, lambda w: [(pdb, "run", w.fn("pdb.run"))], lambda w: [])
op_modPostMortem = defaulted(pdb.post_mortem, 0, ["t"], lambda w: [(pdb, "_post_mortem", w.fn("pdb._post_mortem"))])
op_permission = simple("exit", pdb.exit_with_permission_help_text, lambda w: [(pdb, "print", w.fn("print")), (pdb, "sys", exiting(w))], lambda w: [])


def op_modRuncall(w):
    a, k = [w.some() for _ in range(w.rng.randrange(4))], {n: w.some() for n in w.rng.sample(["x", "self_", "func"], w.rng.randrange(3))}

    def run():
        with Patch(new_pdb(w)):
            return pdb.runcall(*a, **k)
    return a, [[n, val(v)] for n, v in k.items()], None, "self.", [], run


def tracing(w, f):
    r = w.rng
    last = None if r.random() < .5 else LEFT if r.random() < .05 else Instance(w)
    k = {}
    if r.random() < .6:
        k["header"] = r.choice([None, "", "x", w.obj()])
    if r.random() < .6:
        k["commands"] = r.choice([None, ["p 1"], []])

    def run():
        with Patch(new_pdb(w, last), (pdb, "sys", types.SimpleNamespace(_getframe=w.fn("sys._getframe", SelfFrame)))):
            c = f(**k)
            if f is pdb.set_trace_async:
                try:
                    c.send(None)
                except StopIteration as e:
                    return e.value
            return c
    return Left([], k.get("header", LEFT), k.get("commands", LEFT)), None, None, "self.", [], run, [["Pdb._last_pdb_instance", val(last)]] if last is not LEFT else []


def raw(f):
    """The arguments of these cases are written already"""
    def op(w):
        c = list(f(w))
        c[0] = Written(c[0])
        return c
    return op


class Written(list):
    pass


op_modSetTrace = lambda w: tracing(w, pdb.set_trace)
op_modSetTraceAsync = lambda w: tracing(w, pdb.set_trace_async)


class Tb(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    @property
    def __traceback__(self):
        return self.w.call("__traceback__", (self,), {}, lambda w: w.rng.choice([None, Tb(w)]))


def op_postMortem(w):
    r = w.rng
    t, p = None if r.random() < .5 else Tb(w), Instance(w)

    def run():
        with Patch((pdb, "isinstance", lambda o, c: w.call("isinstance " + c.__name__, (o,), {}, lambda w: r.random() < .5)), (pdb, "sys", types.SimpleNamespace(exception=w.fn("sys.exception", lambda w: r.choice([None, Tb(w)]))))):
            return pdb._post_mortem(t, p)
    return [t, p], None, None, "self.", [], run


def op_modPm(w):
    system = types.ModuleType("sys")
    attrs = []
    if w.rng.random() < .8:
        system.last_exc = w.obj()
        attrs = [["sys.last_exc", val(system.last_exc)]]

    def run():
        with Patch((pdb, "sys", system), (pdb, "post_mortem", w.fn("pdb.post_mortem"))):
            return pdb.pm()
    return [], None, None, "self.", [], run, attrs


def op_modHelp(w):
    d = w.rng.choice([None, "", "x"])

    def run():
        with Patch((pdb, "__doc__", d), (BUILTINS, "__import__", Finder(w, {"pydoc": lambda: (w.call("import pydoc"), types.SimpleNamespace(pager=w.fn("pydoc.pager")))[1]}))):
            return pdb.help()
    return [], None, None, "self.", [], run, [["pdb.__doc__", d]]


class Opts(Obj):
    def __init__(self, w):
        self.__dict__.update(n=w.obj().n, w=w)

    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v))

    module = property(lambda self: self.w.call("module", (self,)), lambda self, v: self.w.call("setattr", (self, "module", v)))
    pid = property(lambda self: self.w.call("pid", (self,), {}, lambda w: w.rng.choice([0, 1, 12345, -3, 10 ** 30])))
    commands = property(lambda self: self.w.call("commands", (self,)))


class Parser(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def words(self, w):
        return [w.rng.choice(["-p", "--pid", "-m", "--", "-x", "--y", "a.py", "1", "", "é", "-"]) for _ in range(w.rng.randrange(5))]

    def add_argument(self, *a, **k):
        return self.w.call("add_argument", (self,) + a, k)

    def parse_known_args(self):
        return self.w.call("parse_known_args", (self,), {}, lambda w: (Opts(w), self.words(w)))

    def parse_args(self, a):
        return self.w.call("parse_args", (self, a), {}, Opts, [SystemExit])

    def error(self, m):
        return self.w.call("error", (self, m), {}, None, [SystemExit])

    def print_help(self):
        return self.w.call("print_help", (self,))


def op_parseArgs(w):
    import argparse
    w.bad = w.rng.choice([.02, .1])
    m = types.SimpleNamespace(ArgumentParser=lambda **k: w.call("ArgumentParser", (), k, Parser), RawDescriptionHelpFormatter=argparse.RawDescriptionHelpFormatter)

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, {"argparse": lambda: (w.call("import argparse"), m)[1]})), (pdb, "sys", exiting(w))):
            return pdb.parse_args()
    return [], None, None, "self.", [], run, [["pdb._usage", val(pdb._usage)]]


def op_main(w):
    r = w.rng
    w.bad = r.choice([.02, .1, .3])
    system = exiting(w)
    system.argv = ["pdb.py", "x"]
    w.sets = [(system, "sys.", [lambda w: ("argv", w.rng.choice([["a", "b", "c"], [], ["é"]]))])]
    made = lambda name: (pdb, name, w.fn(name, Target))
    words = lambda w: (Opts(w), [r.choice(["a.py", "b.pyz", "", "c d", ".pyz", "e.PYZ"]) for _ in range(r.randrange(4))])

    def asked(o, n, d):
        return w.call("getattr", (o, n, d), {}, lambda w: r.choice([None, None, None, w.obj()]))

    def run():
        with Patch(new_pdb(w), (pdb, "sys", system), (pdb, "print", w.fn("print")), (pdb, "parse_args", w.fn("pdb.parse_args", words)), (pdb, "getattr", asked), (pdb, "attach", w.fn("attach", None, [RuntimeError, PermissionError, OSError, NotImplementedError])),
                   (pdb, "exit_with_permission_help_text", w.fn("exit_with_permission_help_text")), made("_ModuleTarget"), made("_ZipTarget"), made("_ScriptTarget"), (pdb._colorize, "can_colorize", w.fn("_colorize.can_colorize")),
                   (pdb.traceback, "print_exception", w.fn("traceback.print_exception"))):
            return pdb.main()
    return [], None, None, "self.", [], run, [["sys.argv", val(system.argv)]], [("sys.argv", system, "argv")]


# _PdbServer: a Pdb whose commands come from a client
SERVER = getattr(pdb, "_PdbServer", None)


class SockFile(Obj):
    """The file of the socket, and the socket"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def write(self, b):
        return self.w.call("write", (self, b), {}, None, [OSError, BrokenPipeError, ValueError])

    def flush(self):
        return self.w.call("flush", (self,), {}, None, [OSError, BrokenPipeError, ValueError])

    def readline(self):
        return self.w.call("readline", (self,), {}, lambda w: w.rng.choice([ServerLine(w)] * 9 + ["", b"", None]))

    def close(self):
        return self.w.call("close", (self,), {}, None, [OSError, BrokenPipeError])

    def settimeout(self, t):
        return self.w.call("settimeout", (self, t))

    def shutdown(self, how):
        return self.w.call("shutdown", (self, how))

    def recv(self, n):
        return self.w.call("recv", (self, n), {}, lambda w: w.rng.choice([b"", b"x", b"xyz", b"\0"]), [TimeoutError])


class ServerLine(Obj):
    """An object whose texts are calls"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: word(w.rng))

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: word(w.rng))

    def __format__(self, spec):
        return self.w.call("format", (self,), {}, lambda w: word(w.rng))


class Message(dict):
    w = None

    def __format__(self, spec):
        return self.w.call("format", (self,), {}, lambda w: word(w.rng))


def server(w, **attrs):
    p = bare(w, SERVER)
    p.__dict__.update(attrs)
    return p


def up(w, name, exc=None, give=None):
    """super().name"""
    return (pdb.Pdb, name, lambda self, *a, **k: w.call("super()." + name, a, k, give, exc))


def op_serverInit(w):
    r = w.rng
    p = server(w)
    w.bad = r.choice([0, .1, .4])
    f = w.obj()
    a, call = given(w, "signal_server", "owns_sockfile", "colorize", some=lambda w, n: r.choice([None, "", ("localhost", {}), w.obj()]) if n == "signal_server" else w.some())
    k = {n: w.some() for n in r.sample(["mode", "backend", "x"], r.randrange(3))}
    p._start_signal_listener = w.fn("self._start_signal_listener")
    w.sets = [(p, "self.", [lambda w: ("colorize", w.obj()), lambda w: ("_write_failed", True)])]

    def run():
        with Patch(up(w, "__init__")):
            return call(lambda *x, **y: p.__init__(*x, **y, **k), f)
    return Left([f], *a), [[n, val(v)] for n, v in k.items()], p, "self.", ["_owns_sockfile", "_interact_state", "_sockfile", "_command_name_cache", "_write_failed", "colorize"], run


def op_protocol(w):
    r = w.rng
    a = [r.choice([3, 0, 15, 16, 255, 256, 4096, r.randrange(70000)]), r.choice([15, 14, 0, 9, 16, 255, 256, 70000, r.randrange(300)])]

    def run():
        with Patch((pdb, "sys", types.SimpleNamespace(version_info=types.SimpleNamespace(major=a[0], minor=a[1])))):
            return SERVER.protocol_version()
    return a, None, None, "self.", [], run


def payload(w):
    """What a client or the server may send, and what comes near to it"""
    r = w.rng
    words = lambda: r.choice([[], ["a"], ["a", "b", ""], ["a", 1], [None], "ab", {}])
    s = lambda: r.choice(["", "x", "info", "é", "x", "x", "x", 1, None, ["x"]])
    d = {}
    for n, f in r.sample([("message", s), ("type", s), ("help", s), ("prompt", s), ("state", s), ("completions", words), ("command_list", words), ("x", s)], r.choice([0, 1, 1, 2, 2, 3, 4])):
        d[n] = f()
    if r.random() < .3:
        d.update({"message": s(), "type": s()} if r.random() < .5 else {"state": s(), "prompt": s()})
    return d


def op_ensureValid(w):
    m = Message(payload(w))
    m.w = w
    p = server(w)
    return [], [[k, val(v)] for k, v in m.items()], None, "self.", [], lambda: p._ensure_valid_message(m)


def op_send(w):
    r = w.rng
    d = payload(w)
    p = server(w, _write_failed=False)
    w.bad = r.choice([.05, .3])
    if r.random() < .97:
        p._sockfile = SockFile(w)
    p._ensure_valid_message = w.fn("self._ensure_valid_message", None, [AssertionError])
    w.sets = [(p, "self.", [lambda w: ("_sockfile", SockFile(w))])]

    def run():
        with Patch((pdb, "json", types.SimpleNamespace(dumps=w.fn("json.dumps", lambda w: r.choice(["{}", '{"help": "x\\u00e9"}', '{"a": [1]}']), [TypeError, ValueError])))):
            return p._send(**d)
    return [], [[k, val(v)] for k, v in d.items()], p, "self.", ["_sockfile", "_write_failed"], run


def sender(w, give=None):
    return lambda *a, **k: w.call("self._send", a, k, give, [AssertionError, TypeError])


def op_serverMessage(w):
    p = server(w, _send=sender(w))
    a = [ServerLine(w)] + w.rng.choice([[], [""], ["\n"], ["é "]])
    return Left(a[:1], *(a[1:] or [LEFT])), None, None, "self.", [], lambda: p.message(*a) if w.rng.random() < .5 else p.message(a[0], **dict(zip(["end"], a[1:])))


def op_serverError(w):
    p = server(w, _send=sender(w))
    a = [ServerLine(w)]
    return a, None, None, "self.", [], lambda: p.error(*a)


def op_getInput(w):
    r = w.rng
    w.bad = r.choice([0, .1, .3])
    p = server(w, _command_name_cache=r.choice([[], [], ["a"]]))
    w.sets = [(p, "self.", [lambda w: ("_command_name_cache", ["zz"]), lambda w: ("_command_name_cache", [])])]
    p.completenames, p._send, p._read_reply = w.fn("self.completenames", lambda w: r.choice([[], ["b", "c"]])), sender(w), w.fn("self._read_reply")
    a = [r.choice(["(Pdb) ", "", ">>> "]), r.choice(["pdb", "pdb", "pdb", "commands", "interact", "", "PDB"])]
    return a, None, p, "self.", ["_command_name_cache"], lambda: p._get_input(*a)


def asks(w):
    """The payload of a line of the client"""
    r = w.rng
    s = lambda: r.choice(["x", "", "é", "x", "x", "x", 1, None])
    n = lambda: r.choice([0, 1, 5, 2, -1, True, False, 10 ** 30, "1", None])
    whole = lambda: {k: v() for k, v in {"text": s, "line": s, "begidx": n, "endidx": n, "more": s}.items() if r.random() < .95}
    d = {}
    for k in r.sample(["reply", "signal", "complete", "x"], r.choice([0, 1, 1, 1, 1, 2, 3])):
        d[k] = {"reply": s, "x": s, "signal": lambda: r.choice(["INT", "EOF", "int", "", "TERM", 1, None]), "complete": lambda: r.choice([whole(), whole(), whole(), None, [], "x", {}])}[k]()
    return r.choice([d] * 12 + [None, [], 1, "reply", ["reply"], True])


def op_readReply(w):
    import json
    r = w.rng
    w.bad = r.choice([.01, .05, .2])
    p = server(w, _sockfile=SockFile(w), _write_failed=r.random() < .03)
    w.sets = [(p, "self.", [lambda w: ("_write_failed", w.rng.random() < .3), lambda w: ("_sockfile", SockFile(w))])]
    p.error, p._complete_any, p._send = w.fn("self.error"), w.fn("self._complete_any"), sender(w)

    def run():
        with Patch((pdb, "json", types.SimpleNamespace(loads=w.fn("json.loads", asks, [json.JSONDecodeError, json.JSONDecodeError, UnicodeDecodeError, RecursionError]), JSONDecodeError=json.JSONDecodeError))):
            return p._read_reply()
    return [], None, p, "self.", ["_sockfile", "_write_failed"], run


def op_completeAny(w):
    r = w.rng
    p = types.SimpleNamespace(_interact_state=r.choice([None, None, None, {}, {"ns": 1}]))
    for n in ["completenames", "completedefault"]:
        setattr(p, n, w.fn("self." + n))
    have = ["complete_" + n for n in ["break", "p", "é", "x"] if r.random() < .7]
    for n in have:
        setattr(p, n, w.fn("self." + n))
    p.parseline = w.fn("self.parseline", lambda w: (r.choice(["break", "p", "é", "x", "", None, "q" * 90]), None, "x"))
    a = [r.choice(["x", ""]), r.choice(["b x", "", "p"]), r.choice([0, False, 1, 2, True, -1]), r.choice([0, 3])]
    return a, None, p, "self.", ["_interact_state"] + have, lambda: SERVER._complete_any(p, *a)


def op_serverLoop(w):
    r = w.rng
    w.bad = r.choice([.08, .15, .3])
    p = server(w, cmdqueue=r.choice([[], [], ["a"], ["a", "b", ""]]), _interact_state=r.choice([None, None, None, {"ns": {}}, {}]), prompt="(Pdb) ", commands_defining=r.random() < .3, intro=r.choice([None, None, "", ServerLine(w)]))
    w.sets = [(p, "self.", [lambda w: ("cmdqueue", []), lambda w: ("cmdqueue", ["z", "y"]), lambda w: ("_interact_state", {}), lambda w: ("_interact_state", None), lambda w: ("prompt", "(com) "), lambda w: ("commands_defining", True), lambda w: ("intro", ServerLine(w))])]
    for n in ["preloop", "postloop", "message", "_run_in_python_repl", "precmd", "onecmd"]:
        setattr(p, n, w.fn("self." + n))
    p._get_input = lambda **k: w.call("self._get_input", (), k, None, [EOFError, EOF2, KeyboardInterrupt, KI2])
    p.postcmd = w.fn("self.postcmd", lambda w: r.choice([None, False, "", 0, True, 1, w.obj()]))
    a = r.choice([[], [], [None], [""], [ServerLine(w)]])
    return Left([], *(a or [LEFT])), None, p, "self.", ["cmdqueue", "_interact_state", "prompt", "commands_defining", "intro"], lambda: p.cmdloop(*a) if r.random() < .5 else p.cmdloop(**dict(zip(["intro"], a)))


def op_detach(w):
    r = w.rng
    w.bad = r.choice([.1, .7])
    p = server(w, quitting=True, _owns_sockfile=r.choice([True, True, False]), _sockfile=SockFile(w))
    c = types.SimpleNamespace(_last_pdb_instance=w.obj())
    before = [["Pdb._last_pdb_instance", val(c._last_pdb_instance)]]

    def run():
        with Patch((pdb, "Pdb", c)):
            return p.detach()
    return [], None, p, "self.", ["quitting", "_owns_sockfile", "_sockfile"], run, before, [("Pdb._last_pdb_instance", c, "_last_pdb_instance")]


def op_serverPostloop(w):
    p = server(w, quitting=w.rng.random() < .5, detach=w.fn("self.detach"))
    w.sets = [(p, "self.", [lambda w: ("quitting", True), lambda w: ("quitting", False)])]

    def run():
        with Patch(up(w, "postloop")):
            return p.postloop()
    return [], None, p, "self.", ["quitting"], run


def op_serverStdin(w):
    p = server(w, prompt="(Pdb) ", pyrepl_input=w.obj(), stdin=w.obj(), use_rawinput=True)

    def run():
        with p._maybe_use_pyrepl_as_stdin():
            return w.call("body")
    return [], None, p, "self.", ["prompt", "pyrepl_input", "stdin", "use_rawinput"], run


def op_clearing(w):
    n, a = w.rng.choice(["do_debug", "do_alias", "do_unalias"]), w.some()
    p = server(w, _command_name_cache=["a"])
    w.sets = [(p, "self.", [lambda w: ("_command_name_cache", ["b"])])]

    def run():
        with Patch(up(w, n)):
            return getattr(p, n)(a)
    return Written([n, val(a)]), None, p, "self.", ["_command_name_cache"], run


def op_serverHelp(w):
    p = server(w, _send=sender(w))
    a = w.some()
    return [a], None, None, "self.", [], lambda: p.do_help(a) if w.rng.random() < .5 else p.do_h(a)


def op_interactHook(w):
    p = server(w, message=w.fn("self.message"))
    b = types.SimpleNamespace(_=w.obj())
    before = [["builtins._", val(b._)]]
    a = w.rng.choice([None, ServerLine(w), ServerLine(w)])

    def run():
        with Patch((pdb, "builtins", b)):
            return p._interact_displayhook(a)
    return [a], None, None, "self.", [], run, before, [("builtins._", b, "_")]


class Compiler(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __call__(self, t):
        return self.w.call("compiler", (self, t), {}, lambda w: w.rng.choice([None, w.obj(), w.obj()]), [SyntaxError, OverflowError])


def op_runInRepl(w):
    r = w.rng
    state = lambda: r.choice([{"compiler": Compiler(w), "ns": {"a": w.obj()}}] * 6 + [{"compiler": Compiler(w)}, {"ns": {}}])
    p = server(w, _interact_state=r.choice([state()] * 8 + [None, {}]), _error_exc=told(w))
    system = types.SimpleNamespace(displayhook=w.obj())
    before = [["sys.displayhook", val(system.displayhook)]]
    w.sets = [(p, "self.", [lambda w: ("_interact_state", state())]), (system, "sys.", [lambda w: ("displayhook", w.obj())])]
    a = r.choice(["x", "", "if x:\n  y", "é"])

    def run():
        with Patch((pdb, "sys", system), (pdb, "exec", w.fn("exec"))):
            return p._run_in_python_repl(a)
    return [a], None, p, "self.", ["_interact_state"], run, before, [("sys.displayhook", system, "displayhook")]


def op_serverInteract(w):
    p = server(w, _interact_state=None, message=w.fn("self.message"), curframe=None if w.rng.random() < .05 else FrameD(w))
    if p.curframe:
        p.curframe.kind = some_names
    a = w.some()

    def run():
        with Patch((pdb, "codeop", types.SimpleNamespace(CommandCompiler=w.fn("codeop.CommandCompiler")))):
            return p.do_interact(a)
    return [a], None, p, "self.", ["_interact_state", "curframe"], run


def op_newServer(w):
    p = server(w, colorize=w.some())
    if w.rng.random() < .95:
        p._sockfile = w.obj()

    def run():
        with Patch((pdb, "_PdbServer", w.fn("_PdbServer"))):
            return SERVER._create_recursive_debugger(p)
    return [], None, p, "self.", ["colorize", "_sockfile"], run


def op_confirm(w):
    w.bad = .5
    p = server(w)
    p._get_input = lambda **k: w.call("self._get_input", (), k, None, [EOFError, EOF2, KeyboardInterrupt, KI2])
    a = [w.rng.choice(["Clear? ", ""]), w.some()]
    return a, None, None, "self.", [], lambda: p._prompt_for_confirmation(*a)


def op_serverRun(w):
    p = server(w, error=w.fn("self.error"))
    a = w.some()
    return [a], None, None, "self.", [], lambda: p.do_run(a) if w.rng.random() < .5 else p.do_restart(a)


def op_serverExc(w):
    r = w.rng
    p = server(w, _interact_state=r.choice([None, {}, {"ns": {}}, {"ns": {}}]), message=w.fn("self.message"))
    w.sets = [(p, "self.", [lambda w: ("_interact_state", {"x": 1})])]

    def run():
        with Patch(up(w, "_error_exc"), (pdb, "isinstance", lambda o, c: w.call("isinstance " + c.__name__, (o,), {}, lambda w: r.random() < .6)), (pdb, "sys", types.SimpleNamespace(exception=w.fn("sys.exception")))):
            return p._error_exc()
    return [], None, p, "self.", ["_interact_state"], run


def op_serverDefault(w):
    r = w.rng
    p = server(w, _error_exc=told(w))
    a = r.choice(["x", "!x", "!!x", "", "!", " !x", "! x", text(r)])

    def run():
        with Patch(up(w, "default"), (pdb, "codeop", types.SimpleNamespace(compile_command=w.fn("codeop.compile_command", lambda w: r.choice([None, w.obj(), w.obj()]), [SyntaxError])))):
            return p.default(a)
    return [a], None, None, "self.", [], run


class Thread(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def start(self):
        return self.w.call("start", (self,))

    def join(self):
        return self.w.call("join", (self,))

    def is_set(self):
        return self.w.call("is_set", (self,), {}, lambda w: w.rng.random() < .15)

    def set(self):
        return self.w.call("set", (self,))


def op_startListener(w):
    a = w.rng.choice([w.obj(), None, "x"])

    def run():
        with Patch((pdb, "threading", types.SimpleNamespace(Event=w.fn("threading.Event", Thread), Thread=w.fn("threading.Thread", Thread))), (pdb, "socket", types.SimpleNamespace(create_connection=w.fn("socket.create_connection", SockFile))),
                   (pdb, "atexit", types.SimpleNamespace(register=w.fn("atexit.register")))):
            return SERVER._start_signal_listener(a)
    return [a], None, None, "self.", [], run


def inner(w):
    """listener and stop_thread, as _start_signal_listener hands them out"""
    got = {}
    event, thread = Thread(w), Thread(w)
    thread.start = lambda: None

    def made(**k):
        got.update(k)
        return thread
    with Patch((pdb, "threading", types.SimpleNamespace(Event=lambda: event, Thread=made)), (pdb, "socket", types.SimpleNamespace(create_connection=lambda a, timeout: None)), (pdb, "atexit", types.SimpleNamespace(register=lambda f: got.update(stop=f)))):
        SERVER._start_signal_listener(None)
    return event, thread, got


def op_listener(w):
    event, _, got = inner(w)
    w.bad = w.rng.choice([.03, .1, .3])
    s = SockFile(w)

    def run():
        with Patch((pdb, "socket", types.SimpleNamespace(timeout=TimeoutError, SHUT_WR=1)), (pdb, "signal", types.SimpleNamespace(raise_signal=w.fn("signal.raise_signal", None, [KeyboardInterrupt]), SIGINT=2))):
            return got["target"](s)
    return [event, s], None, None, "self.", [], run


def op_stopThread(w):
    event, thread, got = inner(w)
    return [event, thread], None, None, "self.", [], lambda: got["stop"]()


# The client, _connect and attach
CLIENT = pdb._PdbClient


def client(w, **attrs):
    p = bare(w, CLIENT)
    p.__dict__.update(attrs)
    return p


class End(SockFile):
    """An end of a socket, a file, a listener, a selector: each method is a call"""

    def sendall(self, b):
        return self.w.call("sendall", (self, b), {}, None, [OSError, BrokenPipeError, ValueError])

    def recv(self, n):
        return self.w.call("recv", (self, n), {}, lambda w: w.rng.choice([b"", b"ab", b"x\n", b"\n", b"a\nb\nc", b"\xe9", b"\r"]), [OSError])

    def fileno(self):
        return self.w.call("fileno", (self,), {}, number)

    def setblocking(self, b):
        return self.w.call("setblocking", (self, b))

    def makefile(self, mode):
        return self.w.call("makefile", (self, mode), {}, End)

    def accept(self):
        return self.w.call("accept", (self,), {}, lambda w: (End(w), w.some()))

    def getsockname(self):
        return self.w.call("getsockname", (self,), {}, lambda w: ("127.0.0.1", w.rng.choice([1, 40001, 65535])))

    def register(self, o, events):
        return self.w.call("register", (self, o, events))

    def select(self):
        return self.w.call("select", (self,), {}, self.ready)

    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, lambda w: w.rng.choice([self, self, End(w)]))

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, None if c is None else c.__name__))

    @property
    def name(self):
        return self.w.call("name", (self,), {}, lambda w: w.rng.choice(["/tmp/x", "", "/tmp/\xe9 y"]))


def json_of(w, loads=None):
    import json
    return types.SimpleNamespace(loads=loads, dumps=w.fn("json.dumps", lambda w: w.rng.choice(['"p x"', '""', '{"reply": "a\\u00e9  "}', '"a\\n b"']), [TypeError, ValueError]), JSONDecodeError=json.JSONDecodeError)


def op_clientInit(w):
    p = client(w)
    a = [w.some() for _ in range(3)]
    w.sets = [(p, "self.", [lambda w: ("pid", w.obj()), lambda w: ("state", "pdb"), lambda w: ("sigint_received", True)])]

    def run():
        with Patch((pdb, "Pdb", w.fn("Pdb"))):
            return p.__init__(*a) if w.rng.random() < .5 else p.__init__(**dict(zip(["pid", "server_socket", "interrupt_sock"], a)))
    return a, None, p, "self.", ["pid", "read_buf", "signal_read", "signal_write", "sigint_received", "raise_on_sigint", "server_socket", "interrupt_sock", "pdb_instance", "pdb_commands", "completion_matches", "state", "write_failed", "multiline_block"], run


def client_payload(w):
    while not isinstance(d := asks(w), dict):
        pass
    m = Message(d)
    m.w = w
    return m


def op_clientValid(w):
    m = client_payload(w)
    p = client(w)
    return [], [[k, val(v)] for k, v in m.items()], None, "self.", [], lambda: p._ensure_valid_message(m)


def op_clientSend(w):
    r = w.rng
    d = client_payload(w)
    p = client(w, write_failed=r.choice([False, False, True]))
    w.bad = r.choice([.05, .3])
    if r.random() < .95:
        p.server_socket = End(w)
    p._ensure_valid_message = w.fn("self._ensure_valid_message", None, [AssertionError])
    w.sets = [(p, "self.", [lambda w: ("server_socket", End(w))])]

    def run():
        with Patch((pdb, "json", json_of(w))):
            return p._send(**d)
    return [], [[k, val(v)] for k, v in d.items()], p, "self.", ["server_socket", "write_failed"], run


def op_clientReadline(w):
    r = w.rng
    w.bad = r.choice([0, .03, .1])
    p = client(w, sigint_received=r.random() < .08, read_buf=r.choice([b"", b"", b"ab", b"a\nb", b"\n", b"\n\n"]), signal_read=End(w), server_socket=End(w))
    buf = lambda w: ("read_buf", w.rng.choice([b"", b"q", b"q\nz"]))
    w.sets = [(p, "self.", [lambda w: ("sigint_received", True), lambda w: ("sigint_received", False), buf, buf, lambda w: ("server_socket", End(w)), lambda w: ("signal_read", End(w))])]
    old = [p.signal_read, p.server_socket]

    def ready(w):
        return [(SelectorKey(r.choice([p.signal_read, p.server_socket, p.server_socket, w.obj()] + old)), 1) for _ in range(r.choice([0, 1, 1, 1, 2, 3]))]

    def selector(w):
        e = End(w)
        e.ready = ready
        return e

    def run():
        with Patch((pdb, "selectors", types.SimpleNamespace(DefaultSelector=w.fn("selectors.DefaultSelector", selector), EVENT_READ=1))):
            return p._readline()
    return [], None, p, "self.", ["sigint_received", "read_buf", "signal_read", "server_socket"], run


def op_readInput(w):
    p = client(w, multiline_block=w.some())
    p._sigint_raises_keyboard_interrupt = lambda *a: Within(w, "_sigint_raises_keyboard_interrupt", a)
    a = [w.rng.choice(["(Pdb) ", "", None]), w.rng.choice([True, False])]
    w.sets = [(p, "self.", [lambda w: ("multiline_block", 5)])]

    def run():
        with Patch((pdb, "input", w.fn("input", anystr, [EOFError, KeyboardInterrupt]))):
            return p.read_input(*a) if w.rng.random() < .5 else p.read_input(a[0], multiline_block=a[1])
    return a, None, p, "self.", ["multiline_block"], run


class Inst(Obj):
    """pdb_instance"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def parseline(self, line):
        return self.w.call("parseline", (self, line), {}, parsed)

    def do_help(self, a):
        return self.w.call("do_help", (self, a))


def op_readCommand(w):
    r = w.rng
    w.bad = r.choice([0, .05, .15])
    state = lambda: r.choice(["dumb", "pdb", "pdb", "pdb", "interact", "PDB"])
    p = client(w, state=state(), pdb_instance=Inst(w), pdb_commands=set(r.sample(["p", "break", "x", "", "\xe9"], r.randrange(4))))
    w.sets = [(p, "self.", [lambda w: ("state", state()), lambda w: ("pdb_commands", {"p", "x"}), lambda w: ("pdb_instance", Inst(w))])]
    line = lambda w: r.choice([text(r), text(r), "p x", "!p x", "! \t p", "!!x", "!", "", " ", "\u3000\t", " !x", "if x:", "\n"])
    p.read_input = lambda *a, **k: w.call("self.read_input", a, k, line, [EOFError, KeyboardInterrupt])
    a = r.choice(["(Pdb) ", "", ">>> ", "\xe9", "((Pdb)) ", "..."])

    def run():
        with Patch((pdb, "codeop", types.SimpleNamespace(compile_command=w.fn("codeop.compile_command", lambda w: r.choice([None, None, w.obj()]), [SyntaxError, ValueError, OverflowError])))):
            return p.read_command(a)
    return [a], None, p, "self.", ["state", "pdb_instance", "pdb_commands"], run


def op_promptForReply(w):
    r = w.rng
    p = client(w, _send=sender(w))
    odd = r.random() < .6
    p.read_command = lambda *a: w.call("self.read_command", a, {}, None, [EOFError, EOF2, KeyboardInterrupt, KI2, SyntaxError, RuntimeError, SystemExit] if odd else [SyntaxError, IndentationError, OverflowError])
    w.bad = r.choice([.1, .4])
    a = r.choice(["(Pdb) ", "", None])

    def run():
        with Patch((pdb, "traceback", types.SimpleNamespace(format_exception_only=w.fn("traceback.format_exception_only", lambda w: r.choice([["RuntimeError: m\n"], ["  x\n", "    ^\n", "SyntaxError: \xe9  \n"], ["\n"], ["\u3000a b\t\n"], ["a"]] * 4 + [[]])))), (pdb, "print", w.fn("print"))):
            return p.prompt_for_reply(a)
    return [a], None, None, "self.", [], run


def op_clientCompletion(w):
    r = w.rng
    w.bad = r.choice([.05, .15, .4])
    p = client(w)
    table = readline_of(w)
    a = r.choice([None, w.obj()])

    class Readline:
        get_completer, set_completer, parse_and_bind = map(staticmethod, [w.fn("readline.get_completer"), w.fn("readline.set_completer"), w.fn("readline.parse_and_bind")])
        backend = property(lambda self: w.call("readline.backend", (), {}, lambda w: r.choice(["editline", "readline", "", None])))

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, {"readline": lambda: (table["readline"](), Readline())[1]}))):
            with p.readline_completion(a):
                return w.call("body", (), {}, None, [ImportError, KeyboardInterrupt, SystemExit])
    return [a], None, None, "self.", [], run


def signals(w, **more):
    return types.SimpleNamespace(SIGINT=2, **more)


def op_onSigint(w):
    got = []
    p = client(w)
    with Patch((pdb, "signal", signals(w, signal=lambda n, h: got.append(h), set_wakeup_fd=lambda *a, **k: -1)), (pdb, "socket", types.SimpleNamespace(socketpair=lambda: (types.SimpleNamespace(setblocking=lambda b: 0, close=lambda: 0, fileno=lambda: 0),) * 2))):
        with p._sigint_handler():
            pass
    p.__dict__.clear()
    p.sigint_received = w.rng.random() < .5
    if w.rng.random() < .95:
        p.raise_on_sigint = w.some()
    a = [2, w.obj()]
    return a, None, p, "self.", ["sigint_received", "raise_on_sigint"], lambda: got[0](*a)


def op_sigintHandler(w):
    r = w.rng
    w.bad = r.choice([0, .05, .15, .4])
    p = client(w, signal_read=None, signal_write=None)
    w.sets = [(p, "self.", [lambda w: ("signal_write", End(w)), lambda w: ("signal_read", End(w))])]

    def run():
        with Patch((pdb, "signal", signals(w, signal=w.fn("signal.signal"), set_wakeup_fd=w.fn("signal.set_wakeup_fd"))), (pdb, "socket", types.SimpleNamespace(socketpair=w.fn("socket.socketpair", lambda w: (End(w), End(w)))))):
            with p._sigint_handler():
                return w.call("body")
    return [], None, p, "self.", ["signal_read", "signal_write"], run


def op_sigintRaises(w):
    w.bad = .3
    p = client(w, sigint_received=w.rng.choice([False, False, False, True, None, 1]), raise_on_sigint=w.rng.random() < .2)
    w.sets = [(p, "self.", [lambda w: ("sigint_received", True), lambda w: ("raise_on_sigint", False)])]

    def run():
        with p._sigint_raises_keyboard_interrupt():
            return w.call("body")
    return [], None, p, "self.", ["sigint_received", "raise_on_sigint"], run


def op_clientLoop(w):
    r = w.rng
    w.bad = r.choice([.03, .1, .2])
    p = client(w, write_failed=r.random() < .05)
    w.sets = [(p, "self.", [lambda w: ("write_failed", True), lambda w: ("write_failed", False)])]
    p._sigint_handler = lambda *a: Within(w, "_sigint_handler", a)
    p.readline_completion = lambda *a: Within(w, "readline_completion", a)
    p._readline = w.fn("self._readline", lambda w: r.choice([ServerLine(w)] * 9 + [b"", b""]), [KeyboardInterrupt, KI2])
    p.send_interrupt, p.process_payload = w.fn("self.send_interrupt"), w.fn("self.process_payload")

    def run():
        with Patch((pdb, "json", json_of(w, w.fn("json.loads", None, [pdb.json.JSONDecodeError, pdb.json.JSONDecodeError, UnicodeDecodeError, RecursionError]))), (pdb, "print", w.fn("print"))):
            return p.cmdloop()
    return [], None, p, "self.", ["write_failed"], run


def op_sendInterrupt(w):
    p = client(w, interrupt_sock=w.rng.choice([None, End(w)]))
    if w.rng.random() < .9:
        p.pid = w.rng.choice([1, 40000])

    def run():
        with Patch((pdb, "os", types.SimpleNamespace(kill=lambda pid, n: w.call("os.kill", (pid, int(n)), {}, None, [ProcessLookupError])))):
            return p.send_interrupt()
    return [], None, p, "self.", ["interrupt_sock", "pid"], run


def shaped(w, x):
    """A value of JSON whose format is a call; its class has the name of the real one, which stands in messages"""
    if x is None or isinstance(x, bool):
        return x
    f = lambda self, spec: w.call("format", (self,), {}, lambda w: word(w.rng))
    return type(type(x).__name__, (type(x),), {"__format__": f})(x)


def op_processPayload(w):
    r = w.rng
    p = client(w, state="dumb", pdb_commands={"a"}, prompt_for_reply=w.fn("self.prompt_for_reply"))
    if r.random() < .97:
        p.pdb_instance = Inst(w)
    d = payload(w)
    if r.random() < .3:
        d["command_list"] = r.choice([["b", "a", "b"], [], ["\U0001f600", "\uffff", "a", "ab", ""], "ba", "", {"x": 1, "a": None}, None, 5, True, False, ["a", 1], ["x"] * 3])
    if r.random() < .3:
        d.update(prompt=r.choice(["(Pdb) ", ""]), state=r.choice(["pdb", "interact", "commands", "dumb", "", "confirm"]))
    if r.random() < .2:
        d.update(message=r.choice(["m", "", "a\n"]), type=r.choice(["info", "error", "error", "Error"]))
    d = shaped(w, r.choice([d] * 12 + [["command_list"], "help", 5]))

    def run():
        with Patch((pdb, "print", w.fn("print"))):
            return p.process_payload(d)
    return [d], None, p, "self.", ["state", "pdb_commands", "pdb_instance"], run


def op_clientComplete(w):
    r = w.rng
    w.bad = r.choice([0, 0, .03, .1])
    many = lambda: r.choice([["a", "b"], ["x"], [], ["ab", 1, None], "ab", "", {}, {"0": "x"}, None, 5, True, ["a", "b", "c"]])
    state = lambda: r.choice(["pdb", "pdb", "interact", "interact", "dumb"])
    p = client(w, state=state(), multiline_block=r.choice([False, False, True]), write_failed=r.random() < .04)
    if r.random() < .9:
        p.completion_matches = many()
    w.sets = [(p, "self.", [lambda w: ("state", state()), lambda w: ("write_failed", True), lambda w: ("write_failed", False), lambda w: ("multiline_block", True), lambda w: ("completion_matches", ["z"])])]
    p._send, p._readline = sender(w), w.fn("self._readline", lambda w: r.choice([ServerLine(w)] * 9 + [b""]), [KeyboardInterrupt])
    a = [r.choice(["x", "", None]), r.choice([0, 0, 0, 0, 1, 2, -1, -2, -3, 10 ** 30, -10 ** 30])]
    answer = lambda w: shaped(w, r.choice([{"completions": many()}] * 9 + [{}, {"x": 1}, ["completions"], ["x"], [], "completions", "a completions b", "completion", "", 5, None, True]))
    rl = types.SimpleNamespace(get_line_buffer=w.fn("readline.get_line_buffer", anystr), get_begidx=w.fn("readline.get_begidx", number), get_endidx=w.fn("readline.get_endidx", number))

    def run():
        with Patch((BUILTINS, "__import__", Finder(w, {"readline": lambda: (w.call("import readline", (), {}, None, [ImportError]), rl)[1]})), (pdb, "json", json_of(w, w.fn("json.loads", answer, [ValueError])))):
            return p.complete(*a)
    return a, None, p, "self.", ["state", "multiline_block", "write_failed", "completion_matches"], run


class Remote(Obj):
    def __init__(self, w, versions):
        super().__init__(w.obj().n)
        self.w, self.versions = w, versions

    def error(self, t):
        return self.w.call("error", (self, t))

    def protocol_version(self):
        return self.w.call("protocol_version", (self,), {}, self.versions)

    def set_trace(self, **k):
        return self.w.call("set_trace", (self,), k)


def op_connect(w):
    r = w.rng
    w.bad = r.choice([0, .05, .15])
    last = r.choice([None, None, None, w.obj()]) if r.random() < .97 else LEFT
    version = r.choice([0x030f00f0, 0x030f00f0, 0, 15, 16, -1, -0x030f00f0, 0xffffffff, 1 << 32, 1 << 70, -(1 << 28), 0xabcdef])
    k = {"host": r.choice(["localhost", w.obj()]), "port": r.choice([1, 65535, None]), "frame": w.obj(), "commands": r.choice(["", "p x", "p x\nc", "a\r\nb\n\n", "\n", "a\x0bb\u2028c"]), "version": version, "signal_raising_thread": r.choice([True, False, False]), "colorize": r.random() < .5}
    versions = lambda w: r.choice([version, version, 0x030f00f0, 0x031000f0, 0, -5, 1 << 33])

    def run():
        with Patch((pdb, "socket", types.SimpleNamespace(create_connection=w.fn("socket.create_connection", End))), (pdb, "_PdbServer", w.fn("_PdbServer", lambda w: Remote(w, versions))),
                   (pdb, "weakref", types.SimpleNamespace(finalize=lambda o, f: w.call("weakref.finalize", (o, [f.__func__, f.__self__])))), new_pdb(w, last)):
            return pdb._connect(**k)
    return list(k.values()), None, None, "self.", [], run, [["Pdb._last_pdb_instance", val(last)]] if last is not LEFT else []


class Loop(Obj):
    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def cmdloop(self):
        return self.w.call("cmdloop", (self,), {}, None, [KeyboardInterrupt])


def op_attach(w):
    """No other process is touched: each function that would reach one is a call of the outside"""
    r = w.rng
    w.bad = r.choice([0, 0, .03, .1])
    pid = r.choice([1, 40000])
    commands = r.choice([LEFT, (), ["p x"], ["p x", "", "c"], ("\xe9\n", "a")])
    system = types.SimpleNamespace(platform=r.choice(["win32", "linux", "darwin", "Win32"]), remote_exec=w.fn("sys.remote_exec", None, [PermissionError, RuntimeError]))

    def run():
        with Patch((pdb, "socket", types.SimpleNamespace(create_server=w.fn("socket.create_server", End))), (pdb, "tempfile", types.SimpleNamespace(NamedTemporaryFile=w.fn("tempfile.NamedTemporaryFile", End))),
                   (pdb, "sys", system), (pdb, "_colorize", types.SimpleNamespace(can_colorize=w.fn("_colorize.can_colorize", lambda w: r.random() < .5))), (pdb, "json", json_of(w)),
                   (pdb, "_PdbServer", types.SimpleNamespace(protocol_version=w.fn("_PdbServer.protocol_version", lambda w: r.choice([0x030f00f0, 0])))), (pdb, "_PdbClient", w.fn("_PdbClient", Loop)),
                   (pdb, "os", types.SimpleNamespace(stat=lambda n: types.SimpleNamespace(st_mode=w.call("os.stat st_mode", (n,), {}, lambda w: r.choice([0o100600, 0o100644, 0, 0o177777, 1 << 40]))), chmod=w.fn("os.chmod")))):
            return pdb.attach(pid) if commands is LEFT else pdb.attach(pid, commands) if r.random() < .5 else pdb.attach(commands=commands, pid=pid)
    return Left([pid], commands), None, None, "self.", [], run, [["sys.platform", system.platform]]


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
CLIENTS = ["clientInit", "clientValid", "clientSend", "clientReadline", "readInput", "readCommand", "promptForReply", "clientCompletion", "onSigint", "sigintHandler", "sigintRaises", "clientLoop", "sendInterrupt", "processPayload", "clientComplete", "connect", "attach"]
WEIGHTS = {**dict.fromkeys(CLIENTS, 4), "init": 4, "cmdloop": 2, "complete": 2, "main": 3, "parseArgs": 2}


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
    return {"mod": "textlibs", "fn": "pdb.out", "op": name, "args": args if isinstance(args, Written) else [val(a) for a in args], "left": [None if x is None else [val(x[0])] for x in getattr(args, "left", [])], "with": extra, "attrs": attrs, "script": w.script, "files": w.files, "names": [prefix + n for n in names] + [a[0] for a in also], "_py": [r, w.log, left]}
