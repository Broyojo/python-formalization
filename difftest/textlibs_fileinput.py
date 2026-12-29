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
from textlibs_smtplib import meth
from textlibs_tracemalloc import X
from textlibs_unittest import boolish

NS = types.SimpleNamespace
F.OPS.clear()
F.WEIGHTS.clear()
FI = I.FileInput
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
