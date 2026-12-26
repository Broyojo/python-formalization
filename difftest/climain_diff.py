"""Difftest of small entry points against recorded runs: `_parse_args` of Lib/random.py, `main` of Lib/base64.py, Lib/quopri.py and
Lib/ast.py, `_main` of Lib/tokenize.py, and math_integer_exec of Modules/mathintegermodule.c.

The real function runs on a scripted `sys`, scripted files, streams and tokenizers. Every operation on them picks its outcome at
random, a value or an exception, and is written to a trace. The model (lean/PyLean/CoreLibs/Cli/Replay.lean) has to ask for the same
operations with the same arguments in the same order, and end the same way. `_compile` of Lib/tokenize.py runs on sequences of calls.

CLI_ONLY=random,base64,quopri,tokenize,ast,exec,compile picks areas."""

import _colorize
import _imp
import argparse
import ast
import base64
import difflib
import importlib.machinery
import importlib.util
import io
import os
import quopri
import random
import re
import struct
import sys
import tokenize

import common

REAL_SYS = sys
CLASSES = ["OSError", "FileNotFoundError", "PermissionError", "ValueError", "TypeError", "RuntimeError", "KeyboardInterrupt", "SystemExit",
           "IndentationError", "TabError", "SyntaxError", "TokenError", "MemoryError", "UnicodeDecodeError", "GeneratorExit", "IndexError"]


def cps(s):
    return [ord(c) for c in s]


def enc(v):
    if v is None or v is True or v is False or type(v) is int:
        return v
    if type(v) is str:
        return {"s": cps(v)}
    if type(v) is bytes:
        return {"b": list(v)}
    return {"o": object.__getattribute__(v, "_id")}


class Run:
    """The world of one run."""

    def __init__(self, rng, perr):
        self.rng, self.perr = rng, perr
        self.trace, self.excargs, self.n, self.on = [], [], 0, True

    def new_id(self):
        self.n += 1
        return self.n

    def obj(self, cls=None):
        return (cls or Obj)(self)

    def exc(self, avoid=()):
        name = self.rng.choice([c for c in CLASSES if c not in avoid])
        base = tokenize.TokenError if name == "TokenError" else getattr(__builtins__, name)
        msg = f"m{self.new_id()}"
        e = SCRIPTED[name].__new__(SCRIPTED[name])
        e._run, e._msg = self, msg
        # the items of err.args: a message, and a place
        args = [self.rng.choice([self.obj(), "text \u00e9", 7, None]), self.obj()][:self.rng.choice([2, 2, 2, 2, 1, 0])]
        e.args = tuple(args)
        self.excargs.append([msg, [enc(a) for a in args]])
        assert issubclass(SCRIPTED[name], base)
        return e

    def do(self, name, args, value, perr=None, avoid=(), encode=enc):
        """The operation `name`: an exception, or `value()`."""
        if not self.on:
            return value()
        if self.rng.random() < (self.perr if perr is None else perr):
            e = self.exc(avoid)
            self.trace.append([name, args, {"e": [type(e).__name__, e._msg]}])
            raise e
        v = value()
        self.trace.append([name, args, {"v": encode(v)}])
        return v

    def any(self):
        """An object of any kind."""
        return self.rng.choice([self.obj, self.obj, lambda: None, lambda: 3, lambda: "str", lambda: b"by"])()


class Obj:
    """A scripted object: attributes in GET are objects, the methods in METH are called without arguments."""
    GET = ("buffer", "write", "readline")
    METH = ("isatty", "read", "close")

    def __init__(self, run):
        self.__dict__.update(_run=run, _id=run.new_id())

    def __getattr__(self, name):
        run = self._run
        if name in self.GET:
            return run.do("get", [enc(self), name], run.obj)
        if name in self.METH:
            return lambda: run.do("meth", [enc(self), name], self.answer(name))
        raise AttributeError(name)

    def answer(self, name):
        return (lambda: self._run.rng.choice([True, False, self._run.obj()])) if name == "isatty" else self._run.any

    def __bool__(self):
        return self._run.do("truth", [enc(self)], lambda: self._run.rng.random() < 0.5)

    def __call__(self, text):
        return self._run.do("call", [enc(self), enc(text)], self._run.any)

    def __enter__(self):
        self._run.do("enter", [enc(self)], lambda: None)
        return self

    def __exit__(self, *a):
        self._run.do("exit", [enc(self)], lambda: None)

    def __str__(self):
        return self._run.do("text", [enc(self)], lambda: "obj")

    def __int__(self):
        n = self._run.rng.choice([0, -1, 12])
        return self._run.do("decimal", [enc(self)], lambda: n, avoid=("TypeError",), encode=lambda v: enc(str(v)))

    def __getitem__(self, i):
        assert i == slice(1, 3)
        return self._run.do("slice13", [enc(self)], self._run.obj)

    def __iter__(self):
        run = self._run
        return iter(run.do("pair", [enc(self)], lambda: tuple(run.rng.choice([run.obj, lambda: 5, lambda: -2])() for _ in "ab"),
                           encode=lambda p: [enc(x) for x in p]))


def scripted(name):
    base = tokenize.TokenError if name == "TokenError" else __builtins__[name] if isinstance(__builtins__, dict) else getattr(__builtins__, name)

    def text(self):
        return self._run.do("exctext", [[type(self).__name__, self._msg]], lambda: f"text of {self._msg}")
    return type(name, (base,), {"__str__": text})


if isinstance(__builtins__, dict):
    import builtins as __builtins__  # noqa: A004
SCRIPTED = {c: scripted(c) for c in CLASSES}


class Sys:
    """`sys`: `argv`, the streams, `exit`."""

    def __init__(self, run, argv):
        self.__dict__.update(_run=run, _argv=argv)

    def __getattr__(self, name):
        run = self._run
        if name == "argv":
            return run.do("argv", [], lambda: list(self._argv), encode=lambda l: [cps(a) for a in l])
        if name == "exit":
            return REAL_SYS.exit
        if name in ("stdin", "stdout", "stderr"):
            return run.do("attr", [name], run.obj)
        raise AttributeError(name)

    def __setattr__(self, name, v):
        assert name == "stdout"
        self._run.do("set_stdout", [enc(v)], lambda: None)


class ArgparseSys(Sys):
    """The `sys` of argparse. Which stream a message goes to is part of `print_help` and `print_error`, checked in `argparse_ops`."""

    def __getattr__(self, name):
        return name if name in ("stdout", "stderr") else super().__getattr__(name)


class patched:
    """Attributes of modules, set for a while; a name that is not there is a global in front of a builtin."""

    def __init__(self, *items):
        self.items = items

    def __enter__(self):
        self.old = [(m, n, m.__dict__.get(n, self)) for m, n, _ in self.items]
        for m, n, v in self.items:
            setattr(m, n, v)

    def __exit__(self, *a):
        for m, n, v in self.old:
            delattr(m, n) if v is self else setattr(m, n, v)


def finish(run, f, encode=lambda v: None):
    """The outcome of `f()`."""
    try:
        r = {"ok": encode(f())}
    except BaseException as e:
        run.on = False
        if isinstance(e, AssertionError) and not hasattr(e, "_msg"):
            raise
        r = {"exc": type(e).__name__, "msg": getattr(e, "_msg", None) or str(e)}
    run.on = False
    return r


def recorder(run, name, value, perr=None):
    return lambda *a: run.do(name, [enc(x) for x in a], value, perr)


def file_ops(run, module, f):
    """`open` and `print` as globals of `module`."""
    def open_(path, mode):
        assert mode == "rb"
        return run.do("open", [enc(path)], f, perr=0.25)

    def print_(o):
        run.do("print", [enc(o) if not isinstance(o, BaseException) else enc(str(o))], lambda: None)
    return [(module, "open" if module is not tokenize else "_builtin_open", open_), (module, "print", print_)]


# ---- argparse ----------------------------------------------------------------------------------------------------------------------

def int_table(args):
    out = {}
    for a in args:
        for i in range(len(a) + 1):
            for j in range(i + 1, len(a) + 1):
                try:
                    out[a[i:j]] = int(a[i:j])
                except ValueError:
                    pass
    return [[cps(k), v] for k, v in out.items() if abs(v) < 2 ** 200]


def float_table(args):
    out = {}
    for a in args:
        for i in range(len(a) + 1):
            for s in (a[i:],):
                try:
                    out[s] = struct.unpack("<Q", struct.pack("<d", float(s)))[0]
                except ValueError:
                    pass
    return [[cps(k), v] for k, v in out.items()]


MODES = ("exec", "single", "eval", "func_type")


def env_of(args):
    close = {}
    for a in args:
        for i in range(len(a) + 1):
            m = difflib.get_close_matches(a[i:], MODES, 1)
            if m:
                close[a[i:]] = m[0]
    return {"ints": int_table(args), "floats": float_table(args), "digits": sorted({ord(c) for a in args for c in a if re.match(r"\d", c)}),
            "closest": [[cps(k), cps(v)] for k, v in close.items()]}


def argparse_ops(run, asys):
    def error_text(parser, message, file=None):
        assert file == "stderr"
        head = f"{parser.prog}: error: "
        assert message.startswith(head) and message.endswith("\n")
        run.do("print_error", [enc(message[len(head):-1])], lambda: None)

    def prog(p=None):
        run.do("new_parser", [], lambda: None, perr=0.02)
        return "prog"
    P = argparse.ArgumentParser
    return [(argparse, "_sys", asys), (argparse, "_prog_name", prog),
            (P, "print_help", lambda parser, file=None: run.do("print_help", [], lambda: None)),
            (P, "print_usage", lambda parser, file=None: None), (P, "_print_message", error_text),
            (P, "_get_theme", lambda parser, file=None: argparse._colorless_theme),
            (P, "format_help", lambda parser, *a, **k: run.do("format_help", [], lambda: "the help"))]


def aval(v):
    if type(v) is float:
        return {"f": struct.unpack("<Q", struct.pack("<d", v))[0]}
    if type(v) is list:
        return [cps(x) for x in v]
    return enc(v)


def dump_parser(p):
    group = [a for g in p._mutually_exclusive_groups for a in g._group_actions]
    out = []
    for a in p._actions:
        kind = {"_StoreAction": "store", "_HelpAction": "help"}.get(type(a).__name__, a.const)
        ty = {None: "str", str: "str", int: "int", float: "float"}[a.type]
        dflt = None if a.default is argparse.SUPPRESS else aval(a.default)
        out.append([[cps(o) for o in a.option_strings], a.dest, None if a.metavar is None else cps(a.metavar), a.nargs, kind, ty, dflt,
                    aval(a.const), None if a.choices is None else [cps(c) for c in a.choices],
                    None if a.help is argparse.SUPPRESS else cps(a.help), a in group])
    return {"ok": [p.formatter_class.__name__, out]}


def real_parser(f):
    """The parser that `f` makes."""
    class Got(Exception):
        pass

    def grab(self, args=None, namespace=None):
        raise Got(self)
    with patched((argparse.ArgumentParser, "parse_args", grab)):
        try:
            f()
        except Got as e:
            return dump_parser(e.args[0])


def word(rng, opts):
    """An argument that is made of the options, their beginnings, and values."""
    vals = ["1", "-1", "0", "3.5", "-.5", "1e3", "nan", "a", "", "x y", "-x y", "10_0", " 7 ", "\u0663", "-\u0663", "+4", "exec", "evl", "eval",
            "3.8", "3.", ".8", "3.8.1", "f.py", "-", "3.x", "=", "=1", "inf", "single", "é"]
    k = rng.random()
    if k < 0.4:
        return rng.choice(vals)
    if k < 0.46:
        return "--"
    o = rng.choice(opts)
    if k < 0.7:
        return o
    if o.startswith("--"):
        if rng.random() < 0.5:
            o = o[:rng.randint(2, len(o))]
        return o if rng.random() < 0.4 else o + "=" + rng.choice(vals)
    if k < 0.85:
        return o + rng.choice(vals)
    short = [x[1] for x in opts if not x.startswith("--")]
    return "-" + "".join(rng.choice(short + list("x=-1")) for _ in range(rng.randint(1, 4))) + rng.choice(vals + [""] * 20)


def cli_args(rng, opts):
    args = [word(rng, opts) for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5]))]
    if rng.random() < 0.6:  # one option after the other without trouble
        args = [a for a in args if not a.startswith("-") or a in opts]
    return args


def argparse_case(rng, mod, fn, opts, run_it):
    run = Run(rng, rng.choice([0, 0, 0.05, 0.2]))
    args = cli_args(rng, opts)
    given = rng.random() < 0.6
    argv = args if given else ["prog"] + args if rng.random() < 0.97 else []
    asys = ArgparseSys(run, argv)
    got = run_it(run, asys, args if given else None)
    return {"mod": mod, "fn": fn, "args": [cps(a) for a in args] if given else None, "trace": run.trace, "excargs": run.excargs,
            **env_of(args), "_got": got}


class Random:
    OPTS = ["-c", "--choice", "-i", "--integer", "-f", "--float", "--test", "-h", "--help"]

    @classmethod
    def gen(cls, rng):
        if rng.random() < 0.001:
            return {"mod": "corelibs", "fn": "rand.parser", "_got": real_parser(lambda: random._parse_args([]))}

        def run_it(run, asys, args):
            with patched(*argparse_ops(run, asys)):
                return finish(run, lambda: random._parse_args(args), lambda r: [[[k, aval(v)] for k, v in vars(r[0]).items()], cps(r[1])])
        return argparse_case(rng, "corelibs", "rand.parse_args", cls.OPTS, run_it)


class Ast:
    OPTS = ["-m", "--mode", "--no-type-comments", "-a", "--include-attributes", "-i", "--indent", "--feature-version", "-O", "--optimize",
            "--show-empty", "-h", "--help"]

    @classmethod
    def gen(cls, rng):
        if rng.random() < 0.001:
            return {"mod": "pygrammar", "fn": "astmain.parser", "_got": real_parser(lambda: ast.main([]))}

        def run_it(run, asys, args):
            def parse(source, name, mode, *, type_comments, feature_version, optimize):
                fv = feature_version if feature_version is None else list(feature_version)
                return run.do("parse", [enc(source), enc(name), enc(mode), type_comments, fv, optimize], run.any)

            def dump(tree, *, include_attributes, color, indent, show_empty):
                return run.do("dump", [enc(tree), include_attributes, enc(color), indent, show_empty], run.any)

            ops = argparse_ops(run, asys) + file_ops(run, ast, run.obj) + [
                (ast, "parse", parse), (ast, "dump", dump),
                (_colorize, "can_colorize", lambda *, file: run.do("can_colorize", [enc(file)], run.any))]
            with patched(*ops):
                REAL_SYS.modules["sys"] = Sys(run, [])
                try:
                    return finish(run, lambda: ast.main(args))
                finally:
                    REAL_SYS.modules["sys"] = REAL_SYS
        return argparse_case(rng, "pygrammar", "astmain.main", cls.OPTS, run_it)


class Lines:
    """The iterator of `_format_tokens`."""

    def __init__(self, run):
        self._run, self._id, self.left = run, run.new_id(), run.rng.choice([0, 1, 3])

    def __iter__(self):
        return self

    def __next__(self):
        run = self._run
        if self.left == 0:
            run.trace.append(["next", [enc(self)], {"v": {"end": True}}])
            raise StopIteration
        self.left -= 1
        return run.do("next", [enc(self)], run.any)


class Tokenize:
    OPTS = ["-e", "--exact", "-h", "--help"]

    @classmethod
    def gen(cls, rng):
        if rng.random() < 0.001:
            return {"mod": "pygrammar", "fn": "tokmain.parser", "_got": real_parser(lambda: tokenize._main([]))}

        def run_it(run, asys, args):
            def ctokens(readline, *, extra_tokens):
                assert extra_tokens is True
                return run.do("ctokens", [enc(readline)], run.obj)

            def lines(tokens, *, color, exact):
                assert color is True
                return run.do("lines", [enc(tokens), exact], lambda: Lines(run))
            ops = argparse_ops(run, asys) + file_ops(run, tokenize, run.obj) + [
                (tokenize, "sys", Sys(run, [])), (tokenize, "list", lambda x: x),
                (tokenize, "tokenize", lambda r: run.do("tokenize", [enc(r)], run.obj, perr=0.3)),
                (tokenize, "_generate_tokens_from_c_tokenizer", ctokens), (tokenize, "_format_tokens", lines)]
            with patched(*ops):
                return finish(run, lambda: tokenize._main(args))
        return argparse_case(rng, "pygrammar", "tokmain.main", cls.OPTS, run_it)


# ---- getopt ------------------------------------------------------------------------------------------------------------------------

def getopt_args(rng, letters, files):
    def w():
        k = rng.random()
        if k < 0.55:
            return "-" + "".join(rng.choice(letters) for _ in range(rng.choice([1, 1, 1, 2, 3])))
        if k < 0.6:
            return rng.choice(["--", "--help", "--x=1", "--=", "-x", "-" + letters[0] + "-", "-:", "--\u00e9"])
        return rng.choice(files)
    return [w() for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 4]))]


class Stream(Obj):
    """A binary file or stream of base64 or quopri."""
    LINES = [b"", b"YQ==\n", b"YWJj\n", b"a\n", b"abc" * 19, b"x" * 57, b"=3D =\n", b"a \t\n", b"Y", b"=C3=A9", b".\n", "YQ==\n", "\u00e9", 0, None,
             5, b"q" * 100 + b"\n"]

    def data(self):
        run = self._run
        left = self.__dict__.setdefault("_left", run.rng.choice([0, 1, 1, 2, 3]))
        if left == 0:
            return b""
        self.__dict__["_left"] = left - 1
        return run.rng.choice(self.LINES)


class B64Stream(Stream):
    GET = ("buffer",)
    METH = ("isatty", "close")

    def __getattr__(self, name):
        run = self._run
        if name == "read":
            return lambda *a: run.do("read" if a else "meth", [enc(self), a[0] if a else "read"], self.data)
        if name == "readline":
            return lambda: run.do("readline", [enc(self)], self.data)
        if name == "write":
            return lambda v: run.do("write", [enc(self), enc(v)], run.any)
        if name == "buffer":
            return run.do("get", [enc(self), name], lambda: run.obj(B64Stream))
        return super().__getattr__(name)


class QStream(Stream):
    GET = ("buffer",)
    METH = ("close",)

    def __getattr__(self, name):
        run = self._run
        if name == "read":
            return lambda: run.do("fread", [enc(self)], self.data)
        if name == "readline":
            return lambda: run.do("freadline", [enc(self)], self.data)
        if name == "write":
            if self.__dict__.get("_stderr"):
                return run.do("get", [enc(self), name], run.obj)
            w = run.do("writer", [enc(self)], run.obj)
            f = lambda v: run.do("fwrite", [enc(w), enc(v)], run.any)  # noqa: E731
            return f
        if name == "buffer":
            return run.do("get", [enc(self), name], lambda: run.obj(QStream))
        return super().__getattr__(name)


class StreamSys(Sys):
    KIND = None

    def __getattr__(self, name):
        run = self._run
        if name in ("stdin", "stdout", "stderr"):
            o = run.do("attr", [name], lambda: run.obj(self.KIND))
            o.__dict__["_stderr"] = name == "stderr"
            return o
        return super().__getattr__(name)


class B64Sys(StreamSys):
    KIND = B64Stream


class QSys(StreamSys):
    KIND = QStream


def getopt_case(rng, fn, module, letters, sys_cls, extra, more=()):
    run = Run(rng, rng.choice([0, 0, 0.03, 0.15]))
    argv = ["prog\u00e9"] + getopt_args(rng, letters, ["f", "-", "", "g.txt", "a b", "\u00e9"]) if rng.random() < 0.98 else []
    with patched(*file_ops(run, module, lambda: run.obj(sys_cls.KIND)), *more(run)):
        REAL_SYS.modules["sys"] = sys_cls(run, argv)
        try:
            got = finish(run, module.main)
        finally:
            REAL_SYS.modules["sys"] = REAL_SYS
    return {"mod": "textlibs", "fn": fn, "trace": run.trace, "excargs": run.excargs, "_got": got, **extra}


class Base64:
    @classmethod
    def gen(cls, rng):
        return getopt_case(rng, "base64.main", base64, "eduh" if rng.random() < 0.3 else "edu", B64Sys, {}, lambda run: [
            (io, "BytesIO", lambda d: run.do("bytesio", [enc(d)], lambda: run.obj(B64Stream)))])


class Quopri:
    @classmethod
    def gen(cls, rng):
        a2b, b2a = rng.random() < 0.7, rng.random() < 0.7
        return getopt_case(rng, "quopri.main", quopri, rng.choice(["td", "t", "d"]), QSys, {"a2b": a2b, "b2a": b2a}, lambda run: [
            (quopri, "a2b_qp", quopri.a2b_qp if a2b else None), (quopri, "b2a_qp", quopri.b2a_qp if b2a else None)])


# ---- _math_integer -----------------------------------------------------------------------------------------------------------------

class Func:
    """What stands for a function of the module."""

    def __init__(self, run):
        self.__dict__.update(_run=run, _id=run.new_id())

    def __setattr__(self, name, v):
        self._run.do("setattr", [enc(self), name, v], lambda: None)


class Exec:
    SPEC = None

    @classmethod
    def gen(cls, rng):
        if cls.SPEC is None:
            cls.SPEC = importlib.util.find_spec("_math_integer")
        builtin = cls.SPEC.loader is importlib.machinery.BuiltinImporter
        m = (_imp.create_builtin if builtin else _imp.create_dynamic)(cls.SPEC)
        run = Run(rng, rng.choice([0, 0.05, 0.2]))
        run.n = 0
        before = m.__name__
        # the functions are gone, so each lookup goes to the `__getattr__` of the module
        for n in ("comb", "factorial", "gcd", "isqrt", "lcm", "perm"):
            delattr(m, n)
        m.__getattr__ = lambda n: run.do("getattr", [{"o": 0}, n], lambda: Func(run))
        m.__name__ = "other"
        got = finish(run, lambda: (_imp.exec_builtin if builtin else _imp.exec_dynamic)(m))
        assert m.__name__ == "math.integer", (before, m.__name__)
        return {"mod": "mathint", "fn": "exec", "trace": [["setattr", [{"o": 0}, "__name__", "math.integer"], {"v": None}]] + run.trace,
                "_got": got}


class Compile:
    """`_compile`: a sequence of calls on a new cache, with `re.compile` replaced by a function that logs."""
    ARGS = ["a", "b", b"a", "(", 5, 5.0, None, [], {}, "\u00e9", "", True, 1]

    @classmethod
    def gen(cls, rng):
        size = rng.choice([3, 10, 200])
        pool = [rng.choice(cls.ARGS) for _ in range(size)] if size < 200 else [f"p{i}" for i in range(rng.choice([126, 129, 131]))]
        calls = []
        for i in range(size + rng.randint(0, 20) if size < 200 else 170):
            k = rng.random()
            e = pool[i % len(pool)] if size == 200 and rng.random() < 0.9 else rng.choice(pool)
            calls.append(([e], {}) if k < 0.85 else ([], {"expr": e}) if k < 0.93 else rng.choice(
                [([], {}), ([e, "b"], {}), ([e], {"expr": "b"}), ([], {"exp": e})]))
        tokenize._compile.cache_clear()
        seen = []

        def key(o):
            """The number of an argument: equal and hashable ones have the same."""
            for i, x in enumerate(seen):
                if x is o or (type(o).__hash__ and type(x).__hash__ and x == o and hash(x) == hash(o)):
                    return i
            seen.append(o)
            return len(seen) - 1
        log, outs, table = [], [], {}

        class Re:
            UNICODE = re.UNICODE

            @staticmethod
            def compile(expr, flags):
                log.append([key(expr), int(flags)])
                try:
                    r = re.compile(expr, flags)
                except Exception as e:
                    table[key(expr)] = [type(e).__name__, str(e)]
                    raise
                table.setdefault(key(expr), len(log))
                return Compiled(len(log), r)
        enc_calls = []
        with patched((tokenize, "re", Re)):
            for a, k in calls:
                enc_calls.append([[key(x) for x in a], [[n, key(x)] for n, x in k.items()]])
                try:
                    r = tokenize._compile(*a, **k).n
                except Exception as e:
                    r = type(e).__name__
                i = tokenize._compile.cache_info()
                outs.append([r, i.hits, i.misses, i.currsize])
        tokenize._compile.cache_clear()
        fast = [type(o) in (int, str) for o in seen]
        hashes = [None if type(o).__hash__ else f"unhashable type: '{type(o).__name__}'" for o in seen]
        errs = [table[i][0] if isinstance(table.get(i), list) else None for i in range(len(seen))]
        return {"mod": "pygrammar", "fn": "tokmain.compile", "calls": enc_calls, "fast": fast, "hashes": hashes, "errs": errs,
                "_got": {"ok": [outs, log]}}


class Compiled:
    def __init__(self, n, r):
        assert r.flags & re.UNICODE or isinstance(r.pattern, bytes)
        self.n = n


AREAS = {"random": Random, "base64": Base64, "quopri": Quopri, "tokenize": Tokenize, "ast": Ast, "exec": Exec, "compile": Compile}
only = os.environ.get("CLI_ONLY")
names = [n for n in AREAS if not only or n in only.split(",")]
if not only:
    names += ["random", "base64", "quopri", "tokenize", "ast"] * 4


def gen_case(rng):
    return AREAS[rng.choice(names)].gen(rng)


def run_python(case):
    return case["_got"]


if __name__ == "__main__":
    common.main(gen_case, run_python)
