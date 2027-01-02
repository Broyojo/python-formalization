"""Differential test of Lib/code.py.

    python3 difftest/textlibs_codemod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The modules sys, builtins and traceback, and exec(), print(), input(), issubclass(), import and the classes that are made are stand-ins that write down what is asked of them and give or raise something made at random: no code is compiled or run, and nothing is printed or read.
"""

import builtins
import code as K
import sys

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"excepthook": .4}
BAD = [RuntimeError, ValueError, KeyboardInterrupt]
ENDS = [SystemExit, SystemExit, KeyboardInterrupt, KeyboardInterrupt, ValueError, RuntimeError]
U.ERR += [SystemExit, EOFError, OSError, MemoryError]
KINDS = [SyntaxError] * 6 + [IndentationError, ValueError, KeyError]


class System(Mod):
    """A module of which an attribute can be deleted"""
    __delattr__ = lambda self, n: self.w.call("delattr", (self, n), {}, None, [AttributeError])


class Lines(C.Each):
    """self.buffer, whose append() is called and which is joined"""
    def __getattribute__(self, n):
        return self.w.call("getattr", (self, n), {}, meth(None, [MemoryError, TypeError]), [AttributeError]) if n == "append" else super().__getattribute__(n)


class Input(X):
    """self.raw_input, which ends by an exception after a few lines"""
    def __call__(self, *a):
        w = self.w
        w.__dict__["lines"] = w.__dict__.get("lines", 0) + 1
        was = w.bad, w.calm
        if w.lines > 3 or w.rng.random() < .3:
            w.bad, w.calm = 2, 0
        try:
            return w.call("()", (self, *a), {}, text, [EOFError] * 6 + ENDS)
        finally:
            w.bad, w.calm = was


class Shown:
    """The traceback of e as sys.__excepthook__() gets it: with e.__context__, and with 1 when it does not begin with the frame of the method"""
    def __init__(self, e, tb):
        names = []
        while tb:
            names.append(tb.tb_frame.f_code)
            tb = tb.tb_next
        self.val = [{"m": "exc.__traceback__"}, U.val(e), None if e.__context__ is None else {"m": "exc.__context__"}, {"i": 1 - names.count(K.InteractiveInterpreter._showtraceback.__code__) if names else 1}]


T.VALUES[Shown] = lambda x: x.val


def own(old):
    """A call of sys.excepthook or sys.__excepthook__"""
    def call(self, *a, **k):
        try:
            return old(self, *(*a[:2], Shown(a[1], a[2])) if len(a) == 3 and isinstance(a[1], BaseException) else a, **k)
        except BaseException as e:
            e.__context__ = KeyError("handled before")
            raise
    return call


X.__call__ = own(X.__call__)


class Me(P.A.Me):
    """self, whose class is asked for, and which is given new lists and dicts"""
    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == K.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, lambda w: X(w, {"__name__": title}), [AttributeError])
        return super().__getattribute__(n)

    def __setattr__(self, n, v):
        w = object.__getattribute__(self, "w")
        if type(v) in (list, dict) and id(v) not in w.mine and id(v) not in U.NEW:
            U.NEW[id(v)] = len(w.log), 0, v
        super().__setattr__(n, v)


for c in (System, Lines, Input, Me):
    c.__name__ = c.__qualname__ = "AnObject"
title = most(r_("InteractiveConsole", "é", ""), r_(None, 5, X, (1,)))
text = most(r_("x = 1", "if 1:", "a\nb", "é", ""), some)
source = r_("x = 1", "a\nb\nc", "a\r\nb\rc\x0bd\x0ce\x1cf\x1dg\x1eh\x85i\u2028j\u2029k", "a\n", "", "\n", "\n\n", "é", "x\r", "one\ntwo\n\nfour")
other = r_(None, None, b"1", b"a\nb\rc\x0bd\r\ne\x85", bytearray(b"x\ny\nz"), b"", 5, True, lambda w: X(w, {"splitlines": meth(lambda w: known([w.rng.choice(["a", "b", ""]) for _ in range(w.rng.randrange(5))]), [TypeError])}))
number = most(r_(1, 1, 2, 3, 0, None), r_(-1, -5, 4, 11, 12, 13, True, 10 ** 30, lambda w: flt(w, 1.0), "a", (1,)))
value = lambda w: X(w, {"with_traceback": meth(lambda w: X(w, {"text": most(r_(None, None, ""), some), "lineno": number}), [TypeError])})
handled = lambda w: w.rng.choice([(w.rng.choice(KINDS), value(w), X(w, {"tb_next": r_(None, X)}))] * 9 + [(None, None, None)])
name = most(r_("<input>", "", None), r_("é", X, 5))


def second(w):
    """self.buffer: first the object that is appended to, and then what is joined"""
    w.__dict__["reads"] = w.__dict__.get("reads", 0) + 1
    if w.reads == 1:
        return Lines(w, text)
    return known([w.rng.choice(["a", "if 1:", "", "é"]) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .7 else Lines(w, r_("a", "a", "é", "", None)) if w.rng.random() < .9 else w.rng.choice([None, 5, ("a", "b"), "ab", ("a", 5)])


more = most(r_(False, False, True, 0, 1), some)
ME = {"locals": some, "compile": lambda w: X(w, ret=most(r_(None, X), some)) if w.rng.random() < .7 else meth(X, [SyntaxError, SyntaxError, OverflowError, ValueError, *ENDS])(w), "showsyntaxerror": meth(None, BAD), "runcode": meth(None, ENDS), "showtraceback": meth(None, BAD), "_showtraceback": meth(None, BAD),
      "_excepthook": meth(None, BAD), "write": meth(None, [OSError, KeyboardInterrupt, SystemExit, ValueError]), "resetbuffer": meth(None, BAD), "local_exit": r_(False, False, True, True, X, 0), "buffer": second, "filename": some, "runsource": meth(more, BAD),
      "raw_input": Input, "push": meth(more, [*ENDS, EOFError]), "name": title, "eof": title}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=None, exc=BAD: w.fn(n, give, list(exc))
    real, hook = builtins.__import__, X(w, ret=None)

    def importing(n, g=None, l=None, names=(), level=0):
        if g and g.get("__name__") == K.__name__ and n == "readline":
            return w.call("import", (n,), {}, None, [ImportError, ImportError, ModuleNotFoundError, RuntimeError])
        return real(n, g, l, names, level)
    own_ = lambda w: X(w, ret=most(r_(None), some))
    SYS = {"ps1": r_(">>> ", "$ ", None, X), "ps2": r_("... ", "", X), "version": most(r_("3.15.2 (main)"), some), "platform": most(r_("linux", "darwin", "win32"), r_(None, X, 5)), "stderr": lambda w: X(w, {"write": meth(None, [OSError, ValueError])}),
           "excepthook": lambda w: hook if w.rng.random() < .5 else meth(None, [*ENDS, TypeError, TypeError, TypeError])(w), "__excepthook__": lambda w: hook if w.rng.random() < .6 else own_(w)}
    sys_ = System(w, "sys", SYS)
    sys_.__dict__["held"] = {"exc_info": fn("sys.exc_info", handled, [])}
    subclass = lambda a, b: w.call("issubclass", (a, b), {}, lambda w: issubclass(a, b) if isinstance(a, type) else w.rng.choice([True, False]), [TypeError])
    make = {"SystemExit": lambda w: SystemExit(w.rng.choice(["", "x", "é"]))}
    return V.Both(P.out(w), Patch(
        (K, "sys", sys_), (K, "builtins", System(w, "builtins", {"exit": X, "quit": r_(X, X, None)})), (K, "traceback", NS(format_exception=fn("traceback.format_exception", most(lambda w: known([w.rng.choice(["a\n", "é", ""]) for _ in range(w.rng.randrange(4))]), r_(lambda w: C.Each(w, r_("a", None)), None, 5, "ab", ("a", 5)))))),
        (K, "exec", fn("exec", None, ENDS)), (K, "print", fn("print", None, [OSError, ValueError])), (K, "input", fn("input", text, [EOFError, KeyboardInterrupt])), (K, "issubclass", subclass), (K, "CommandCompiler", fn("CommandCompiler", X)), (K, "Quitter", fn("Quitter", X)) if w.op == "K.talk" else (K, "Quitter", K.Quitter),
        *([(K, "InteractiveConsole", fn("InteractiveConsole", lambda w: X(w, {"interact": meth(None, ENDS)})))] if w.op == "K.top" else []), *([(K, "SystemExit", fn("SystemExit", make["SystemExit"], [MemoryError]))] if w.op == "K.call" else []), (builtins, "__import__", importing)))


def add(n, f, *fixed, mine=True, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **({"self_": lambda w, gives={}: Me(w, ME)} if mine else P.free), **k})


def syntax(o, filename=P, source=P):
    """showsyntaxerror() takes source by its name only."""
    return K.InteractiveInterpreter.showsyntaxerror(o, *[] if filename is P else [filename], **{} if source is P else {"source": source})


def make(o, locals=P, filename=P, local_exit=P):
    """__init__() takes local_exit by its name only."""
    return K.InteractiveConsole.__init__(o, **{n: v for n, v in (("locals", locals), ("filename", filename), ("local_exit", local_exit)) if v is not P})


I, O, Q = K.InteractiveInterpreter, K.InteractiveConsole, K.Quitter
none = lambda f: most(r_(None), f)
add("K.init", I.__init__, **opt(locals=none(some)))
add("K.source", I.runsource, text, weight=3, **opt(filename=name, symbol=r_("single", "exec", X)))
add("K.run", I.runcode, some, weight=2)
add("K.syntax", syntax, weight=3, **opt(filename=name, source=text))
add("K.trace", I.showtraceback, weight=2)
typ = lambda w: w.rng.choice([*KINDS, None])
add("K.show", I._showtraceback, typ, value, r_(None, X), most(source, other), weight=10)
add("K.format", I._excepthook, typ, value, r_(None, X), weight=2)
add("K.write", I.write, text)
add("K.make", make, weight=2, **opt(locals=none(some), filename=name, local_exit=r_(True, False, X)))
add("K.reset", O.resetbuffer, weight=.3)
add("K.talk", O.interact, weight=14, **opt(banner=r_(None, None, "", "hello", "é", X, 5, (1, 2), lambda w: known([1])), exitmsg=r_(None, None, "", "bye", X, 5, (1,), (), (1, 2), ((1, 2),), lambda w: known([1]), lambda w: known({1: 2}), b"", b"x")))
add("K.push", O.push, text, weight=4, **opt(filename=name, _symbol=r_("single", "exec", X)))
add("K.input", O.raw_input, **opt(prompt=text))
add("K.quitter", Q.__init__, text)
add("K.repr", Q.__repr__, weight=2)
add("K.call", Q.__call__, **opt(code=r_(None, 0, 1, "x", X)))
add("K.top", K.interact, mine=False, weight=3, **opt(banner=r_(None, "", X), readfunc=r_(None, None, X), local=r_(None, X), exitmsg=r_(None, "", X), local_exit=r_(True, False, X)))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
