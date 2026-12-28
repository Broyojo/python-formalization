"""Differential test: bodies of the text libraries run in the world of values of lean/PyLean/TextLibs/Rt/Val.lean.

Each case calls the function of CPython directly, on real objects, and the mirrored body on
the same values: the arguments, the attributes of the objects that the body reads, and what
it leaves in them. An exception is compared with its class and its arguments, except where a
case says that only the class is compared.

Usage: python3 difftest/textlibs_values_v.py --cases 20000 --seed 1
"""

import filecmp
import io
import linecache
import logging
import logging.config
import logging.handlers
import operator
import optparse
import os
import pathlib
import pickle
import shutil
import sys
import tempfile
import traceback
import types
import warnings
import weakref

import common
from email._parseaddr import AddressList

S = lambda t: {"s": [ord(c) for c in t]}


class Name(str):
    """A constant of a module"""


def enc(v, ids={}):
    if v is None:
        return None
    if id(v) in ids:
        return {"o": ids[id(v)]}
    if isinstance(v, bool):
        return {"b": v}
    if isinstance(v, int):
        return {"i": v}
    if isinstance(v, Name):
        return {"n": str(v)}
    if isinstance(v, str):
        return S(v)
    if isinstance(v, bytes):
        return {"y": list(v)}
    if isinstance(v, tuple):
        return {"t": [enc(x, ids) for x in v]}
    if isinstance(v, list):
        return {"l": [enc(x, ids) for x in v]}
    if isinstance(v, dict):
        return {"d": [[enc(a, ids), enc(b, ids)] for a, b in v.items()]}
    raise TypeError(v)


def outcome(go, ids={}, only_class=False):
    try:
        return ["ok", enc(go(), ids)]
    except Exception as e:
        if only_class:
            return ["raise", type(e).__name__]
        a = [str(e.msg), e.option_id] if isinstance(e, optparse.OptionError) else list(e.args)
        return ["raise", {"e": type(e).__name__, "a": [enc(x, ids) for x in a]}]


def case(args, go, heap=(), see=(), ids={}, x=(), only_class=False):
    """`heap`: (number, attribute, value) before; `see`: (number, attribute, reader) after"""
    c = {"args": [enc(a, ids) for a in args], "heap": [[n, a, enc(v, ids)] for n, a, v in heap], "x": [enc(v, ids) for v in x], "see": [[n, a] for n, a, _ in see]}
    r = outcome(go, ids, only_class)
    c["_py"] = {"ok": [r] + [enc(f(), ids) for _, _, f in see]}
    c["_class"] = only_class
    return c


def text(rng, n=12, chars="aabc  -_\n\tA\u00e9%"):
    return "".join(rng.choice(chars) for _ in range(rng.randrange(n)))


def words(rng, n=8):
    return "".join(rng.choice(["a", "bb", "ccc", "dddddddddddddd", "e-f", "%default", "g."]) + rng.choice([" ", " ", "  ", "\n", "-", "\t"]) for _ in range(rng.randrange(n)))


# optparse


def usage(rng):
    p = optparse.OptionParser(usage="x")
    u = rng.choice([None, optparse.SUPPRESS_USAGE, "usage: " + text(rng), "Usage: " + text(rng), "USAGE: x", "usage:" + text(rng), "usage: usage: ", " usage: a", text(rng), "", "usag\u00e9: "])
    if u is None:
        a = None
    elif u is optparse.SUPPRESS_USAGE:
        a = Name("SUPPRESS_USAGE")
    else:
        a = u
    return case([K(0), a], lambda: p.set_usage(u), [(0, "usage", "x")], [(0, "usage", lambda: p.usage)])


class K:
    """The object with this number"""
    def __init__(self, n):
        self.n = n


_enc = enc


def enc(v, ids={}):
    return {"o": v.n} if isinstance(v, K) else _enc(v, ids)


def heading(rng):
    f = optparse.TitledHelpFormatter()
    f.level = rng.choice([0, 0, 1, 1, 2, 3, -1, -2, -3])
    h = text(rng)
    return case([K(0), h], lambda: f.format_heading(h), [(0, "level", f.level)])


def optstr(rng):
    return rng.choice(["-a", "-b", "--ab", "--a-b", "--a_b", "---", "--", "-", "", "x", "ab", "--a", "---a", "-\u00e9", "--\u00e9-", "- ", "a-b", "--a-b-c"])


ACTIONS = ("store", "store_const", "store_true", "append", "count", "callback", "help", "version", "foo")


def option(rng, i=0, good=False):
    o = optparse.Option.__new__(optparse.Option)
    short, long_ = ["-a", "-b", "-\u00e9"], ["--ab", "--a-b", "--c-d-e", "--\u00e9_x"]
    o._short_opts = rng.sample(short, rng.randrange(3))
    o._long_opts = rng.sample(long_, rng.randrange(3 if o._short_opts else 1, 4))
    o.action = rng.choice(ACTIONS)
    o.type = rng.choice([None, None, "string", "int"])
    o.dest = rng.choice([None, None, "x_y", "", "a-b"]) if not good else rng.choice(["x_y", "ab1", "a"])
    o.metavar = rng.choice([None, "", "FILE", "a b", "%s"])
    return o, [(i, a, getattr(o, a)) for a in ("_short_opts", "_long_opts", "action", "type", "dest", "metavar")] + [(i, "STORE_ACTIONS", optparse.Option.STORE_ACTIONS), (i, "TYPED_ACTIONS", optparse.Option.TYPED_ACTIONS)]


def dest(rng):
    o, h = option(rng)
    return case([K(0)], o._check_dest, h, [(0, "dest", lambda: o.dest), (0, "_long_opts", lambda: o._long_opts)])


def fill(rng):
    f = optparse.IndentedHelpFormatter()
    f.width, f.current_indent = rng.choice([0, 5, 11, 12, 13, 14, 15, 20, 30, 78, -3]), rng.choice([0, 1, 2, 4, 9, 30])
    t = words(rng)
    return case([K(0), t], lambda: f._format_text(t), [(0, "width", f.width), (0, "current_indent", f.current_indent)])


def finit(rng):
    e = rng.choice([None, "50", "80", "0", " 30 ", "x", "", "-5", "+22", "1_0", "\u0663\u0661", "1.5", "2", "44"])
    w = rng.choice([None, None, None, 10, 20, 24, 28, 44, 100, 0, -1])
    i, m = rng.choice([0, 1, 2, 2, 4, 30, -1]), rng.choice([24, 24, 0, 5, 40, 100, -4])
    os.environ.pop("COLUMNS", None)
    if e is not None:
        os.environ["COLUMNS"] = e
    f = optparse.HelpFormatter.__new__(optparse.HelpFormatter)
    sf = rng.choice([True, False, 1])
    see = [(0, a, (lambda a: lambda: getattr(f, a))(a)) for a in ("parser", "indent_increment", "help_position", "max_help_position", "width", "current_indent", "level", "help_width", "short_first", "default_tag", "_short_opt_fmt", "_long_opt_fmt")]
    r = case([K(0), i, m, w, sf], lambda: f.__init__(i, m, w, sf), [], see, x=[] if e is None else [e])
    os.environ.pop("COLUMNS", None)
    return r


def num(rng):
    t = rng.choice(["", "", "0", "0x", "0X", "0b", "0B", "0o", "0O", "-", "+", " ", "00", "0x0", "0b0b", "0b_"]) + "".join(rng.choice("0011279afF_ x8b") if rng.random() < 0.4 else rng.choice("0123456789") for _ in range(rng.randrange(7)))
    if rng.random() < 0.002:
        t = rng.choice(["0x", "", "0"]) + "1" * rng.choice([4300, 4301])
    return case([t], lambda: optparse._parse_num(t, int), only_class=True)


def setopt(rng):
    o = optparse.Option.__new__(optparse.Option)
    o._short_opts, o._long_opts = rng.choice([[], ["-z"]]), rng.choice([[], ["--zz"]])
    h = [(0, "_short_opts", K(1)), (0, "_long_opts", K(2)), (1, "[]", list(o._short_opts)), (2, "[]", list(o._long_opts))]
    l = [optstr(rng) if rng.random() < 0.5 else rng.choice(["-a", "--ab", "-b", "--a-b"]) for _ in range(rng.randrange(5))]
    real = optparse.OptionError.__init__

    def go():
        try:
            o._set_opt_strings(l)
        except optparse.OptionError as e:
            e.option_id = K(0)
            raise
    return case([K(0), l], go, h, [(1, "[]", lambda: o._short_opts), (2, "[]", lambda: o._long_opts)])


def formatter(rng):
    f = optparse.IndentedHelpFormatter(short_first=rng.random() < 0.5)
    f._short_opt_fmt = "%s" + rng.choice(["", " ", "=", ", "]) + "%s"
    f._long_opt_fmt = "%s" + rng.choice(["=", " ", ""]) + "%s"
    return f, [(9, a, getattr(f, a)) for a in ("_short_opt_fmt", "_long_opt_fmt", "short_first", "default_tag", "NO_DEFAULT_VALUE")]


def strings(rng):
    o, h = option(rng, 0, True)
    f, h2 = formatter(rng)
    return case([K(9), K(0)], lambda: f.format_option_strings(o), h + h2)


def foption(rng):
    f, h = formatter(rng)
    o = optparse.Option("-a")
    o.dest = rng.choice(["x", "y"])
    o.help = rng.choice([None, "", " ", "\n", words(rng), words(rng), words(rng), "a %default b %default"])
    s = rng.choice(["-a", "-a X, --ab=X", "-b", "--long-name-of-it", "-" + "a" * rng.randrange(1, 12)])
    f.option_strings = {o: s}
    f.help_position, f.current_indent, f.help_width = rng.choice([4, 6, 8, 10, 12, 24]), rng.choice([0, 2, 4]), rng.choice([11, 12, 20, 40])
    h += [(9, "help_position", f.help_position), (9, "current_indent", f.current_indent), (9, "help_width", f.help_width), (0, "help", o.help), (0, "dest", o.dest), (9, "option_strings", K(3))]
    if rng.random() < 0.5:
        f.parser = None
        h.append((9, "parser", None))
    else:
        f.parser = types.SimpleNamespace(defaults=rng.choice([{}, {"x": 5}, {"x": None}, {"x": "a b", "y": -3}, {"x": True}]))
        h += [(9, "parser", K(4)), (4, "defaults", f.parser.defaults)]
    c = case([K(9), K(0)], lambda: f.format_option(o), h)
    c["heap"].append([3, "[]", {"d": [[{"o": 0}, S(s)]]}])
    return c


# logging and shutil


def internal(rng):
    f = rng.choice([logging._srcfile, logging._srcfile + "x", "x" + logging._srcfile, "<frozen importlib._bootstrap>", "<frozen importlib._bootstrap_external>", "importlib", "_bootstrap", "", "/a/importlib/_bootstrap.py", "_bootstrap importlib", "_bootstrapimportlib", "importli_bootstrap", "importlib_bootstra", "a//b/../c.py"])
    if rng.random() < 0.3:
        f = "".join(rng.choice(["importlib", "_bootstrap", "a", "/", "import", "_boot", "strap"]) for _ in range(rng.randrange(5)))
    fr = types.SimpleNamespace(f_code=types.SimpleNamespace(co_filename=f))
    return case([K(0)], lambda: logging._is_internal_frame(fr), [(0, "f_code", K(1)), (1, "co_filename", f)], x=[logging._srcfile])


def percent(rng):
    t = "".join(rng.choice(["%", "%(", "(", ")", "name", "a_1", "#", "0", "+", " ", "-", "*", "12", ".", ".3", "s", "d", "D", "X", "q", "%%", "a", "\n"]) for _ in range(rng.randrange(8)))
    if rng.random() < 0.6:
        t += "%(" + rng.choice(["m", "a b", "", "9_", "m)"]) + ")" + rng.choice(["", "-", "0", "+ #", "00"]) + rng.choice(["", "*", "5", "12", "05", "**"]) + rng.choice(["", ".", ".*", ".3", ".12", ".*3", "..1"]) + rng.choice(list("diouxefgcrsa%DSXqyn .")) + rng.choice(["", "x", "%"])
    s = logging.PercentStyle("x")
    s._fmt = t
    return case([K(0)], s.validate, [(0, "_fmt", t), (0, "validation_pattern", Name("validation_pattern")), (0, "default_format", s.default_format)])


def ident(rng):
    t = "".join(rng.choice(["a", "Z", "_", "0", "9", "-", " ", "\n", ".", "z1", "A_"]) for _ in range(rng.randrange(5))) + rng.choice(["", "", "", "\n", "\n\n"])
    return case([t], lambda: logging.config.valid_ident(t))


SYS = logging.handlers.SysLogHandler


def priority(rng):
    h = SYS.__new__(SYS)
    n = lambda names: rng.choice(names + ["zz", ""]) if rng.random() < 0.4 else rng.choice([0, 1, 3, 7, 8, 9, 23, 24, 184, -1, -8, -9, 255, 2**31, 2**64 + 5, -2**65 - 3, rng.randrange(-300, 300)])
    f, p = n(list(SYS.facility_names)), n(list(SYS.priority_names))
    return case([K(0), f, p], lambda: h.encodePriority(f, p), [(0, "facility_names", SYS.facility_names), (0, "priority_names", SYS.priority_names)])


class Lines:
    def format(self, r):
        return r + "\n"


def buffer(rng):
    l = [text(rng, 5) for _ in range(rng.choice([0, 0, 1, 2, 3, 5]))]
    if rng.random() < 0.4:
        b, x = logging.BufferingFormatter(Lines()), []
    else:
        x = [text(rng, 4), text(rng, 4)]
        b = type("B", (logging.BufferingFormatter,), {"formatHeader": lambda self, r: x[0], "formatFooter": lambda self, r: x[1]})(Lines())
    return case([K(0), l], lambda: b.format(l), [(0, "linefmt", Name("linefmt"))], x=x)


class Odd(Exception):
    def __str__(self):
        return self.args[0]


def excinfo(rng):
    c = rng.choice([ValueError, KeyError, Odd, SyntaxError, Odd])
    try:
        try:
            if rng.random() < 0.3:
                raise OSError("x\n")
        except OSError:
            raise c("y\n")
        raise c(rng.choice(["", "m", "m\n", "m\n\n", "\n", "a\nb", " ", "é\r"]))
    except Exception:
        ei = sys.exc_info()
    if rng.random() < 0.1:
        ei = (None, None, None)
    f = io.StringIO()
    traceback.print_exception(*ei, file=f)
    c = case([K(0)], lambda: logging.Formatter().formatException(ei), x=[f.getvalue()])
    c["args"].append({"t": [None, None, None]})
    return c


def fmt(rng):
    f = logging.Formatter(rng.choice(["%(message)s", "%(message)s\n", "%(asctime)s %(message)s", "%(levelname)s", "%(message)s %(name)s"]), rng.choice([None, "%Y"]))
    r = logging.LogRecord("n", rng.choice([10, 40]), "p", 1, text(rng, 5) + rng.choice(["", "\n", "%s"]), None, rng.choice([None, None, (None, None, None), ()]))
    if rng.random() < 0.5:
        try:
            raise Odd(rng.choice(["x", "a\nb", "y\n"]))
        except Odd:
            r.exc_info = sys.exc_info()
    r.exc_text = rng.choice([None, None, None, "", "old", "old\n"])
    r.stack_info = rng.choice([None, None, "", "Stack", "\n", "S\n"])
    if rng.random() < 0.2:
        f.formatException = lambda ei: ""
    info = None if r.exc_info is None else (1,) if r.exc_info else ()
    e, st = r.exc_text, r.stack_info
    g = logging.makeLogRecord(r.__dict__)
    g.message = g.getMessage()
    if f.usesTime():
        g.asctime = f.formatTime(g, f.datefmt)
    x = [g.message, f.usesTime(), f.formatTime(g, f.datefmt), f.formatMessage(g), f.formatException(r.exc_info) if r.exc_info else ""]
    see = [(1, a, lambda a=a: getattr(r, a)) for a in ["message", "exc_text"] + (["asctime"] if f.usesTime() else [])]
    return case([K(0), K(1)], lambda: f.format(r), [(0, "datefmt", f.datefmt), (1, "exc_info", info), (1, "exc_text", e), (1, "stack_info", st)], see, x=x)


HANDLER = logging.handlers.SocketHandler("localhost", None)


def pickled(rng):
    """No connection is made: only `makePickle` is called."""
    r = logging.LogRecord("n", 10, "p", 1, text(rng, 5) + rng.choice(["", "%s", "x" * rng.choice([1, 250, 70000])]), None, rng.choice([None, None, (None, None, None), (), False]))
    if "%s" in r.msg and r.msg.count("%") == 1 and rng.random() < 0.7:
        r.args = rng.choice([("a",), (5,), (None,)])
    if rng.random() < 0.5:
        try:
            raise Odd("x")
        except Odd:
            r.exc_info = sys.exc_info()
    r.created = r.msecs = r.relativeCreated = 0  # floats are not in the world of values
    for a in ("message", "extra", "exc_text"):
        if rng.random() < 0.3:
            setattr(r, a, rng.choice(["old", "", 3, [1, None]]) if a != "exc_text" else "old")
    if rng.random() < 0.1:
        del r.stack_info
        r.stack_info = None

    def items():
        return {k: (((1,) if v else v) if k == "exc_info" else v) for k, v in r.__dict__.items()}

    before = items()
    ids = {}
    msg = r.getMessage()
    if r.exc_info:
        g = logging.makeLogRecord(r.__dict__)
        HANDLER.format(g)
        g.exc_info = (1,)
        after = {k: v for k, v in g.__dict__.items()}
        # makeLogRecord sets the attributes in the order of a new record: those of r come first, as in r
        after = {k: after[k] for k in [*r.__dict__, *(k for k in after if k not in r.__dict__)]}
    else:
        after = {}
    raw = HANDLER.makePickle(r)
    return case([K(0), K(1)], lambda: raw, [(1, "exc_info", before["exc_info"]), (1, "__dict__", before)], [(1, "__dict__", items)], ids, x=[raw[4:], pickle.loads(raw[4:]), msg, after])


def some_path(rng):
    return "".join(rng.choice(["/", "/", "//", "a", "bc", "b", ".", "..", "é", " "]) for _ in range(rng.randrange(8)))


def basename(rng):
    p = some_path(rng)
    return case([p], lambda: shutil._basename(p))


def destinsrc(rng):
    a = rng.choice(["", "/", "/var/run", "/var/run/", "/proc/self/cwd"]) + some_path(rng)
    b = rng.choice([a, a + rng.choice(["/x", "x", "/", "/..", "/../"]), "/run/q", some_path(rng), "/" + some_path(rng), a[:-1]])
    return case([a, b], lambda: shutil._destinsrc(a, b), x=[a, os.path.realpath(a), b, os.path.realpath(b)])


# traceback


def typestr(rng):
    t = traceback.TracebackException(ValueError, ValueError("x"), None)
    t._have_exc_type = h = rng.random() < 0.9
    t.exc_type_module = m = rng.choice(["__main__", "builtins", "", "a.b", "__main__ ", "main", None, 5, "\u00e9"])
    t.exc_type_qualname = q = text(rng, 5)
    return case([K(0)], lambda: t.exc_type_str, [(0, "_have_exc_type", h), (0, "exc_type_module", m), (0, "exc_type_qualname", q)])


CODES = [compile(s, "f", "exec") for s in ["pass", "x = 1\ny = [a for a in b if c(a,\n 2)]\n", "def f():\n  return 1 + g(2)\ntry:\n  f()\nexcept E as e:\n  raise\n"]]


def position(rng):
    c = rng.choice(CODES)
    l = list(c.co_positions())
    i = rng.choice([0, 1, -1, -2, -100, 2 * len(l) - 1, 2 * len(l) - 2, 2 * len(l), 2 * len(l) + 1, 2**62, rng.randrange(2 * len(l) + 2)])
    return case([K(0), i], lambda: traceback._get_code_position(c, i), [(0, "positions", l)], only_class=True)


def frame(rng, go):
    f = rng.choice(["f.py", "<stdin>", "<", "", "a<b>", "<x>"])
    one = lambda: rng.choice(["", "  ", "\t", " a ", "b c", "x\x0c", "\u00a0z\u2003", "#", "\x1c"]) + rng.choice(["\n", "\n", "\n", " \n"])
    n, m = rng.randrange(5), rng.randrange(5)
    co = compile("pass\n" * rng.randrange(1, 3), f, "exec")
    linecache.cache.clear()
    linecache._interactive_cache.clear()
    linecache.cache[f] = (0, None, [one() for _ in range(n)], f)
    if rng.random() < 0.8:
        linecache._interactive_cache[linecache._make_key(co)] = (0, None, [one() for _ in range(m)], f)
    a, b = rng.choice([None, 0, 1, 1, 1, 2, 3, -1, 6]), rng.choice([None, 0, 1, 2, 3, 4, 5, -1])
    old = rng.choice([None, None, None, "", "\n", " x \n y", "a", text(rng, 9)])
    s = traceback.FrameSummary(f, a, "n", lookup_line=False)
    s.end_lineno, s._lines = b, old
    s._code = c = rng.choice([None, co, co])
    x = [(i, linecache.getline(f, i), linecache._getline_from_code(co, i)) for i in range(-1, 8)]
    return case([K(0)], lambda: go(s), [(0, "filename", f), (0, "_code", None if c is None else Name("code")), (0, "_lines", old), (0, "lineno", a), (0, "end_lineno", b)], [(0, "_lines", lambda: s._lines)], x=x)


def emit(rng):
    c = traceback._ExceptionPrintContext()
    c.exception_group_depth = d = rng.choice([0, 0, 1, 2, 3])
    one = lambda: "".join(rng.choice(["a", " ", "\n", "\n", "\r", "\r\n", "\x0b", "\u2028", "\x85", "b c", "\t"]) for _ in range(rng.randrange(8)))
    t = one() if rng.random() < 0.5 else [one() for _ in range(rng.randrange(4))]
    x = rng.choice([[], [None], ["+"], [""], ["|"], ["ab"]])
    out = []
    return case([K(0), t], lambda: out.extend(c.emit(t if isinstance(t, str) else iter(t), *x)), [(0, "exception_group_depth", d), (1, "out", [])], [(1, "out", lambda: out)], x=x)


# filecmp

DIR = tempfile.TemporaryDirectory()


def files(rng, go, more=False):
    names = ["a", "b"]
    n = rng.choice([0, 1, 2, 5, 9]) if rng.random() < 0.93 else rng.choice([8191, 8192, 8193, 16384, 16385])
    one = bytes(rng.randrange(256) for _ in range(min(n, 9))).ljust(n, b"x")
    two = rng.choice([one, one, one[:-1] + b"?", one[:-1], one + b"\n", b"?" + one[1:], one[:8192] + b"y" * (n - 8192)])
    t = rng.choice([0, 5, 10**9])
    x = []
    for name, data, when in zip(names, [one, two], [t, rng.choice([t, t, t + 1])]):
        p = os.path.join(DIR.name, name)
        if os.path.isdir(p):
            os.rmdir(p)
        elif os.path.exists(p):
            os.remove(p)
        kind = rng.choice(["file"] * 12 + ["dir", "none"])
        if kind == "file":
            with open(p, "wb") as f:
                f.write(data)
        elif kind == "dir" and more:
            os.mkdir(p)
        else:
            continue
        os.chmod(p, rng.choice([0o644, 0o600, 0o755]) if kind == "file" else 0o700)
        os.utime(p, (when, when))
        st = os.stat(p)
        assert st.st_mtime == when
        x.append((p, st.st_mode, when, data if kind == "file" else b""))
    p, q = [os.path.join(DIR.name, rng.choice([a, a, a, b])) for a, b in [("a", "b"), ("b", "a")]]
    if not more:
        return case([p, q], lambda: go(p, q), x=x, only_class=True)
    c = filecmp._cache
    c.clear()
    for i in range(rng.choice([0, 0, 0, 1, 3, 99, 100, 101, 102])):
        c[("f%d" % i, "g", (1, 2, 3), (4, 5, 6))] = i % 2 == 0
    if rng.random() < 0.3 and all(os.path.exists(f) for f in (p, q)):
        c[(p, q, filecmp._sig(os.stat(p)), filecmp._sig(os.stat(q)))] = rng.random() < 0.5
    ints = lambda v: {ints_of(a): b for a, b in v.items()}
    ints_of = lambda v: tuple(ints_of(y) for y in v) if isinstance(v, tuple) else int(v) if isinstance(v, float) else v
    sh = rng.choice([[], [], [True], [False], [False], [0], [None], ["x"]])
    return case([p, q, *sh], lambda: go(p, q, *sh), [(0, "[]", ints(c))], [(0, "[]", lambda: ints(c))], x=x, only_class=True)


# pathlib


def suffixes(rng):
    p = pathlib.PurePosixPath("".join(rng.choice([".", ".", "..", "a", "tar", "gz", " ", "\u00e9", "/"]) for _ in range(rng.randrange(8))))
    return case([K(0)], lambda: p.suffixes, [(0, "name", p.name)])


def pattern(rng):
    t = "".join(rng.choice(["/", "/", "//", ".", ".", "..", "*", "**", "a", "b.py", "\u00e9", "'", "[!x]"]) for _ in range(rng.randrange(7)))
    c = pathlib.PurePosixPath
    return case([K(0), t], lambda: c._parse_pattern(t), [(0, "parser", K(0)), (0, "sep", "/"), (0, "altsep", None)])


def uri(rng):
    one = lambda: "".join(rng.choice(["/", "/", "a", "Z9", "_.-~", " ", "%", "%41", "?", "#", "\u00e9", "\u20ac", "\U0001f600", "\udcff", "\x7f", "\n", ":", ".", "..", "+", "@"]) for _ in range(rng.randrange(8)))
    raw = [rng.choice(["", "/", "//", "/", "///"]) + one() for _ in range(rng.choice([1, 1, 1, 2, 3]))]
    p = pathlib.PurePosixPath(*raw)

    def go():
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            return pathlib.PurePath.as_uri(p)

    return case([K(0)], go, [(0, "parser", Name("posixpath")), (0, "_raw_paths", list(p._raw_paths)), (0, "drive", p.drive), (0, "str", str(p))], x=[os.fsencode(str(p))])


# _weakrefset


class Item:
    """Two items with the same number are equal."""
    def __init__(self, n):
        self.n = n

    def __eq__(self, o):
        return isinstance(o, Item) and self.n == o.n

    def __hash__(self):
        return hash(self.n % 3)


class Bare:
    __slots__ = ("n",)
    __init__, __eq__, __hash__ = Item.__init__, Item.__eq__, Item.__hash__


OPS = {
    "isub": lambda a, b: a.__isub__(b), "iand": lambda a, b: a.__iand__(b), "ixor": lambda a, b: a.__ixor__(b), "le": lambda a, b: a.issubset(b),
    "lt": lambda a, b: a.__lt__(b), "ge": lambda a, b: a.issuperset(b), "gt": lambda a, b: a.__gt__(b), "eq": lambda a, b: a.__eq__(b),
    "inter": lambda a, b: a.intersection(b), "union": lambda a, b: a.union(b), "disjoint": lambda a, b: a.isdisjoint(b),
}


def weak(rng, op):
    alive, m = [], rng.choice([3, 5, 9])

    def new(n):
        alive.append(Bare(n) if n >= 100 else Item(n))
        return alive[-1]
    sets = [rng.sample(range(m), rng.randrange(m)) for _ in range(rng.randrange(1, 4))]
    ws = [weakref.WeakSet([new(n) for n in l]) for l in sets]
    x = rng.randrange(len(ws))
    if rng.random() < 0.6:
        j = rng.randrange(len(ws))
        c, o = {"ws": j}, ws[j]
    else:
        l = [100 + rng.randrange(2) if rng.random() < 0.1 else rng.choice(sets[x] + list(range(m))) for _ in range(rng.randrange(7))]
        o = [new(n) for n in l]
        c = {"l": l}
        if rng.random() < 0.5:
            o = iter(o)
    num = lambda s: sorted(i.n for i in s)
    try:
        r = OPS[op](ws[x], o)
        if r is NotImplemented:
            a = ["notimpl"]
        elif isinstance(r, bool):
            a = ["bool", r]
        else:
            k = [i for i, w in enumerate(ws) if w is r]
            a = ["old", k[0]] if k else ["new", num(r)]
    except Exception as e:
        a = ["raise", type(e).__name__]
    return {"sets": sets, "x": x, **c, "_py": {"ok": [a, [num(w) for w in ws]]}}


GEN = {"usage": usage, "heading": heading, "dest": dest, "text": fill, "init": finit, "num": num, "setopt": setopt, "strings": strings, "option": foption, "internal": internal, "percent": percent, "ident": ident, "priority": priority, "buffer": buffer, "excinfo": excinfo, "basename": basename, "destinsrc": destinsrc,
       "typestr": typestr, "position": position, "lines": lambda r: frame(r, lambda s: s._set_lines()), "line": lambda r: frame(r, lambda s: s.line), "emit": emit, "docmp": lambda r: files(r, filecmp._do_cmp), "cmp": lambda r: files(r, filecmp.cmp, True),
       "format": fmt, "pickle": pickled, "suffixes": suffixes, "pattern": pattern, "uri": uri}


ADDR = {"add": operator.add, "sub": operator.sub, "iadd": operator.iadd, "isub": operator.isub}


def addr(rng, op):
    """AddressLists 0 to 2; two of them may share a list object, and the operands may be one object."""
    key = lambda n: ("n%d" % (n // 2), "x%d@y" % (n % 2))
    lists = [[rng.randrange(5) for _ in range(rng.randrange(7))] for _ in range(3)]
    dat = rng.choice([[0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 0, 2]])
    b = rng.choice([1, 1, 1, 2, 0])
    objs = [[key(n) for n in l] for l in lists]
    als = [AddressList(None) for _ in range(3)]
    for a, d in zip(als, dat):
        a.addresslist = objs[d]
    num = lambda l: [2 * int(x[0][1:]) + int(x[1][1]) for x in l]
    r = ADDR[op](als[0], als[b])
    k = [i for i in range(3) if r is als[i]]
    return {"lists": lists, "dat": dat, "b": b, "_py": {"ok": [["old", k[0]] if k else ["new", num(r.addresslist)], [num(o) for o in objs]]}}


def gen_case(rng):
    if rng.random() < 0.08:
        op = rng.choice(list(ADDR))
        return {"mod": "textlibs", "fn": "rta." + op, **addr(rng, op)}
    if rng.random() < 0.3:
        op = rng.choice(list(OPS))
        return {"mod": "textlibs", "fn": "rtw." + op, **weak(rng, op)}
    fn = rng.choice(list(GEN))
    return {"mod": "textlibs", "fn": "rtv." + fn, **GEN[fn](rng)}


def agree(py, lean, _old=common.agree):
    if "ok" in py and "ok" in lean and isinstance(py["ok"][0][-1], str) and py["ok"][0][0] == "raise" and isinstance(lean["ok"][0][-1], dict):
        l = lean["ok"]
        return l[0][0] == "raise" and l[0][1].get("e") == py["ok"][0][1] and l[1:] == py["ok"][1:]
    return _old(py, lean)


def run_lean(cases, _old=common.run_lean):
    sys.set_int_max_str_digits(0)  # the calls of CPython are done; only the numbers of the cases are written now
    return _old(cases)


common.agree = agree
common.run_lean = run_lean
if __name__ == "__main__":
    common.main(gen_case, lambda c: c["_py"])
