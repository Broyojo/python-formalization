"""Differential test of Lib/fileinput.py.

    python3 difftest/textlibs_fileinput.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_tracemalloc.py: each function runs as it is with objects of the test, whose attributes, methods and operators the outside gives. The class FileInput, os and sys are calls of the
outside there. No file is opened, renamed or removed, and sys.stdout stays as it is.
"""

import fileinput as I
import sys
import types

import common
import textlibs_http_files as F
import textlibs_tracemalloc as M
import textlibs_unittest as U
from textlibs_pdbout import Left, Patch, given
from textlibs_smtplib import Token, meth
from textlibs_tracemalloc import X
from textlibs_unittest import boolish

NS = types.SimpleNamespace
F.OPS.clear()
F.WEIGHTS.clear()
FI, K = I.FileInput, F.L.K
some = lambda w: w.some()
text_or = lambda w: w.rng.choice(["", "a\n", "é", b"", b"a", w.some()])
count = lambda w: w.rng.choice([0, 1, 1, 2, 5, True, 10 ** 30, w.some()])
a_file = lambda w: w.rng.choice([None, None, X(w, {"close": meth(), "fileno": meth(lambda w: w.rng.choice([0, 3, w.some()]), None)}), X(w, {"close": meth(), "fileno": meth()}), w.some()])


class Input(X):
    """self: a method may be missing where the body asks for it, and `del` is asked."""

    def __delattr__(self, n):
        self.w.call("delattr", (self, n), {}, lambda w: None, [AttributeError])


Input.__name__ = "AnObject"
ATTRS = {"_savestdout": a_file, "_output": a_file, "_file": a_file, "_isstdin": boolish, "_backupfilename": lambda w: w.rng.choice([None, 0, "a.bak", w.some()]), "_backup": lambda w: w.rng.choice(["", ".b", w.some()]),
         "_filename": some, "_filelineno": count, "_startlineno": count, "_readline": meth(text_or), "nextfile": meth(), "close": meth(), **{n: meth() for n in ("filename", "lineno", "filelineno", "fileno", "isfirstline", "isstdin")}}
BAD = (0, 0, .02, .05, .15)


def me(w, gives={}):
    return Input(w, {**ATTRS, **gives})


def outside(w):
    return Patch((I, "os", NS(unlink=w.fn("os.unlink", None, [OSError, FileNotFoundError]))), (I, "sys", F.Named(w, "sys")))


class Deaf(list):
    """No attribute counts as the right side of an operator: `self._filelineno == 1`"""

    def append(self, x):
        pass


def first_line(o):
    o.w.read = Deaf()
    return FI.isfirstline(o)


def op(name, f, *fixed, **k):
    F.op(name, f, *fixed, outside=outside, self_=me, bad=BAD, **k)


def of_module(name, f, first=lambda w: [], left=(), weight=1):
    """A function of the module, with _state as it was before and as it is afterwards; with first, f gives the function"""
    def run_op(w):
        w.bad = w.rng.choice(BAD)
        state = w.rng.choice([None, *[me(w)] * 5, w.some()])
        a = first(w)
        l, call = given(w, *left, some=lambda w, n: w.some())

        def start():
            I._state = state
            with Patch((I, "FileInput", M.Class(w, "FileInput"))):
                return w.born(call(f(*a) if a else f))
        return Left(a, *l), None, [], start, [["fileinput._state", M.val(state)]], [("fileinput.", I, "_state")]
    F.OPS[name], F.WEIGHTS[name] = run_op, weight


SEVEN = {n: getattr(I, n) for n in ("nextfile", "filename", "lineno", "filelineno", "fileno", "isfirstline", "isstdin")}


def start_input(*a, **k):
    """mode and what follows it go by name only."""
    names = ("files", "inplace", "backup")
    return I_input(*a[:3], **dict(zip(("mode", "openhook", "encoding", "errors"), a[3:])), **k)


I_input = I.input
of_module("input", start_input, left=("files", "inplace", "backup", "mode", "openhook", "encoding", "errors"), weight=3)
of_module("closeAll", I.close, weight=2)
of_module("via", SEVEN.get, lambda w: [w.rng.choice(list(SEVEN))], weight=5)
op("viaClose", FI.__del__)
op("exitM", FI.__exit__, some, some, some)
op("itself", lambda o: FI.__iter__(o) if o.w.rng.random() < .5 else FI.__enter__(o), weight=.3)
op("closeM", FI.close, weight=1.5)
op("nameM", FI.filename, weight=.4)
op("fileLine", FI.filelineno, weight=.4)
op("stdinM", FI.isstdin, weight=.4)
op("lineM", FI.lineno, weight=2)
op("noMinus", FI.fileno, weight=2)
op("firstLine", first_line)
op("nextTurns", FI.__next__, weight=4)
op("readTurns", FI.readline, weight=4)
op("nextfile", FI.nextfile, weight=8)

MODES = lambda w: w.rng.choice(["r", "rb", "", "br", None, b"rb", w.some(), w.some()])


def hook(name, f, first, names, weight=1):
    """hook_compressed or hook_encoded, with the modules that they import"""
    def run_op(w):
        w.bad = w.rng.choice(BAD)
        a = first(w)
        l, call = given(w, *names, some=lambda w, n: w.rng.choice([None, "utf-8", "", w.some()]))
        ext = lambda w: w.rng.choice([".gz", ".gz", ".bz2", ".bz2", ".txt", "", w.some()])
        path = types.SimpleNamespace(splitext=w.fn("os.path.splitext", lambda w: w.rng.choice([("a", ext(w))] * 9 + [("a",), None, w.some()]), [TypeError]))
        a_module = lambda w: X(w, {"open": meth(), "BZ2File": meth()})

        def start():
            with Patch((I, "os", NS(path=path)), (I, "io", NS(TextIOWrapper=w.fn("io.TextIOWrapper", some, [LookupError, ValueError]))), (I, "open", w.fn("open", some, [OSError, LookupError, FileNotFoundError]))), \
                 Patch(F.importing(w, "gzip", a_module)), Patch(F.importing(w, "bz2", a_module)):
                return w.born(call(f(a)))
        return Left(a, *l), None, [], start, []
    F.OPS[name], F.WEIGHTS[name] = run_op, weight


def parts(h):
    return h.__name__, *(c.cell_contents for c in h.__closure__)


hook("compressed", lambda a: lambda *v, **k: I.hook_compressed(*a, **dict(zip(("encoding", "errors"), v)), **k), lambda w: [w.some(), MODES(w)], ("encoding", "errors"), 6)
hook("encoded", lambda a: lambda *v, **k: parts(I.hook_encoded(*a, *v, **k)), lambda w: [w.some()], ("errors",), .4)
hook("hooked", lambda a: lambda *v, **k: I.hook_encoded(a[0], *v, **k)(*a[1:]), lambda w: [w.some(), w.some(), MODES(w)], ("errors",))


# ---- __init__, _readline and _test
is_object = lambda x: isinstance(x, (X, K.Texts))


def cut(l, i):
    """A slice of a list of the test is known by its members: the law does not say that it is a new object."""
    r = list.__getitem__(l, i)
    return U.with_w(type(l)(r), l.w) if type(i) is slice else r


U.Lis.__getitem__ = cut


def a_class(w):
    def f(x, c):
        return w.call("isinstance", (x, c), {}, boolish_only) if type(c) is Token and is_object(x) else type(c) is not Token and isinstance(x, c)
    return f


boolish_only = lambda w: w.rng.random() < .5
names_of = lambda w: w.rng.choice(["a", "-", "-", "é", b"a", b"-", 5, X(w)])
some_names = lambda w: [names_of(w) for _ in range(w.rng.choice([0, 1, 1, 2, 3]))]
a_mode = lambda w: w.rng.choice(["r", "r", "r", "r", "rb", "rb", "rb", "w", "", "b", "rbr", None, 5, b"r", X(w), X(w)])


class Os(F.Named):
    """os: its functions are calls by their names, and its constants are asked"""

    def __init__(self, w, fns):
        super().__init__(w, "os", {n: lambda w: w.rng.choice([0, 1, 64, 512, 2 ** 40, w.rng.randrange(1 << 20)]) for n in ("O_CREAT", "O_WRONLY", "O_TRUNC", "O_BINARY")})
        object.__setattr__(self, "fns", fns)

    def __getattribute__(self, n):
        fns = object.__getattribute__(self, "__dict__").get("fns", {})
        return fns[n] if n in fns else super().__getattribute__(n)


def system(w):
    errors = [OSError, FileNotFoundError, PermissionError, ValueError]
    fns = {n: w.fn("os." + n, some, errors) for n in ("unlink", "rename", "open", "fdopen", "chmod")}
    fns["fspath"] = w.fn("os.fspath", lambda w: w.rng.choice(["a", "é", "", b"a", b"", X(w)]), [TypeError])
    fns["fstat"] = w.fn("os.fstat", lambda w: w.rng.choice([X(w, {"st_mode": lambda w: w.rng.choice([33188, 0, X(w)])})] * 9 + [None, 5]), errors)
    fns["PathLike"] = Token("os.PathLike")
    argv = lambda w: w.rng.choice([["p", "a"], ["p"], [], ("p", "b", "c"), "pab", "p", None, X(w)])
    stream = lambda w: w.rng.choice([X(w, {"buffer": some, "readline": some})] * 5 + [None])
    gives = {"argv": lambda w: U.lis(w, *a) if type(a := argv(w)) is list else a, "flags": lambda w: X(w, {"warn_default_encoding": boolish}), "stdin": stream, "stdout": stream}
    return Patch((I, "os", Os(w, fns)), (I, "sys", F.Named(w, "sys", gives)), (I, "open", w.fn("open", lambda w: X(w, {"fileno": meth(lambda w: 3), "readline": some}), errors)), (I, "isinstance", a_class(w)),
                 (I, "callable", lambda x: w.call("callable", (x,), {}, boolish_only) if is_object(x) else callable(x)), (I, "tuple", lambda x: w.call("tuple", (x,), {}, lambda w: tuple(some_names(w)), [TypeError]) if is_object(x) else tuple(x)),
                 F.importing(w, "warnings", lambda w: X(w, {"warn": meth()})))


def start_self(o, *a, **k):
    """mode and what follows it go by name only."""
    names = ("files", "inplace", "backup")
    o.w.mine.update({id(x): x for x in (*a, *k.values())})      # no list or dict that the body made
    return FI.__init__(o, *a[:3], **dict(zip(("mode", "openhook", "encoding", "errors"), a[3:])), **k)


FILES = {"files": lambda w: w.rng.choice([None, None, "a", "", "-", K.Texts(w, "a"), K.Texts(w, ""), b"ab", b"", 5, 0, 1.5, 0.0, True, {"a": 1}, {}, *[X(w)] * 6, *[tuple(some_names(w)), U.lis(w, *some_names(w))] * 4]),
         "inplace": boolish, "backup": lambda w: w.rng.choice(["", ".b", w.some()]), "mode": a_mode, "openhook": lambda w: w.rng.choice([None, None, 0, "", "x", 5, 1.5, (1,), U.lis(w), *[X(w)] * 6]),
         "encoding": lambda w: w.rng.choice([None, None, "utf-8", "", w.some()]), "errors": some}
F.op("initM", start_self, left=tuple(FILES), some=FILES, self_=me, bad=(0, 0, .02, .05), outside=system, weight=12)
LINE = {"_files": lambda w: w.rng.choice([tuple(some_names(w)), tuple(some_names(w)), tuple(some_names(w)), U.lis(w, *some_names(w)), "a-", (), None, 5, X(w)]), "_mode": lambda w: w.rng.choice(["r", "r", "r", "r", "rb", "rb", "rb", "", "b", None, b"r", X(w)]),
        "_filename": lambda w: w.rng.choice(["a", "a", "-", "-", names_of(w)]), "_encoding": lambda w: w.rng.choice([None, None, "utf-8", "", w.some()]), "_errors": some, "_inplace": boolish, "_write_mode": some,
        "_backup": lambda w: w.rng.choice(["", "", ".b", ".b", b".b", b"", 5, None, 0, 1.5, (), X(w), bytearray(b"x")]), "_openhook": lambda w: w.rng.choice([None, None, None, 0, 5, "x", *[X(w)] * 6]), "lineno": meth(count), "_file": lambda w: X(w, {"fileno": meth(lambda w: 3), "readline": some})}


def deaf(o):
    o.w.read = Deaf()
    return FI._readline(o)


F.op("readlineM", deaf, self_=lambda w, g: me(w, LINE), bad=(0, 0, .02, .05, .15), outside=system, weight=25)


class Source(X):
    """What input() gives: its lines come one at a time."""
    __iter__ = lambda self: self.w.call("iter", (self,), {}, Lines)


class Lines(X):
    def __next__(self):
        r = self.w.rng
        if r.random() < .3:
            self.w.bad, old = 1, self.w.bad
            try:
                return self.w.call("next", (self,), {}, None, [StopIteration] * 5 + [OSError])
            finally:
                self.w.bad = old
        part = lambda w: r.choice(["a", "\n", "\r", "", X(w), None])
        return self.w.call("next", (self,), {}, lambda w: r.choice(["a\n", "a\r\n", "\n", "\r", "\r\n", "\n\r", "\n\n", "a\r\r\n", "", "é", "a\n", "a\r\n", None, 5, X(w, items=part), X(w, items=part), U.lis(w, "a", "\n")]), [OSError])


Source.__name__ = Lines.__name__ = "AnObject"


def options(w):
    r = w.rng
    opt = lambda: r.choice([("-i", ""), ("-b", ".x"), ("-b", X(w)), ("-i", ""), ("-b", ""), ("-x", 5), (X(w), 1), (5, 5)] * 4 + [("-i",), "-i", "ib", None, X(w)])
    l = [opt() for _ in range(r.randrange(4))]
    return r.choice([(U.lis(w, *l), U.lis(w, "a"))] * 12 + [(tuple(l), X(w)), (5, 5), (None,), "ab", None])


def told(w):
    w.read = Deaf()
    number = lambda w: w.rng.choice([0, 1, 7, 10 ** 30, True, 10 ** 4300] + [3] * 9 + [None, "x", X(w)])
    word = lambda w: w.rng.choice(["a", "é", "<stdin>", None, 5, X(w)])
    fns = {"lineno": number, "filelineno": number, "filename": word, "isfirstline": boolish, "print": None, "input": lambda w: Source(w)}
    argv = lambda w: w.rng.choice([U.lis(w, "p", "-i"), U.lis(w, "p"), ("p", "b", "c"), None, X(w)])
    return Patch(*[(I, n, w.fn(n, g)) for n, g in fns.items()], (I, "sys", F.Named(w, "sys", {"argv": argv})), F.importing(w, "getopt", lambda w: X(w, {"getopt": meth(options)})))


F.op("demo", I._test, outside=told, bad=(0, 0, 0, .02, .05), weight=8)

U.OPS.clear()
U.OPS.update(F.OPS)
U.WEIGHTS.clear()
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(rng):
    c = U.gen_case(rng)
    c["fn"] = "fileinput.run"
    return c


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
