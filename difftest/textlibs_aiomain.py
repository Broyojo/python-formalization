"""Differential test of Lib/asyncio/__main__.py.

    python3 difftest/textlibs_aiomain.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiowire.py. The console, the loop, the futures, the modules and the files are stand-ins that write down what is asked of them: nothing is compiled or run, and no thread or loop is started. The global variables of the module are set for each case, and what they are afterwards is compared too.
"""

import asyncio.__main__ as M
import builtins
import types

import common
import textlibs_aiowire as Y
from textlibs_cpprocess import Mod
from textlibs_aiowire import A, CANCEL, F, N, NS, Patch, T, U, X, boolish, known, maybe, meth, no, nothing, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
Y.C.World.aims = {"await": .2}
Exit = type("SystemExit", (SystemExit,), {"__module__": "builtins", "code": property(lambda e: Y.NOW[0].call("exc.code", (e,), {}, r_(None, 0, 1, 2, "bye", X), []), lambda e, v: None)})
for l in (U.P.EXC, U.ERR):      # a SystemExit here is one whose code is asked
    l[:] = [Exit if issubclass(e, SystemExit) else e for e in l]
ENDS = [Exit, Exit, KeyboardInterrupt, KeyboardInterrupt, ValueError, RuntimeError, CANCEL, GeneratorExit, StopIteration]
CONSOLE, THREAD = M.AsyncIOInteractiveConsole, M.REPLThread
STATES = {"return_code": r_(0, 1, None), "repl_future": maybe(X), "keyboard_interrupted": r_(False, False, True, True, X), "CAN_USE_PYREPL": r_(True, True, True, False, False, X)}
CALLBACK = next(c for c in CONSOLE.runcode.__code__.co_consts if isinstance(c, types.CodeType))


def function(f, old=T.VALUES[types.FunctionType]):
    """The function callback of runcode(): it is known by what it holds on to."""
    if f.__code__ is not CALLBACK:
        return old(f)
    code, future, me = (U.val(c.cell_contents) for c in f.__closure__)
    return [{"m": "callback"}, me, code, future]


T.VALUES[types.FunctionType] = function


class File(X):
    __enter__ = lambda self: self.w.call("with", (self,), {}, lambda w: X(w, {"read": meth(r_("x = 1", "", "é"), [OSError, UnicodeDecodeError])}))
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, None, [OSError])


class Flags(X):
    """The flags of the compiler when they are no int"""
    __ior__ = lambda self, o: self.w.call("|=", (self, o), {}, X, [TypeError])


File.__name__ = File.__qualname__ = Flags.__name__ = Flags.__qualname__ = "AnObject"
future = lambda w: X(w, {"result": meth(some, ENDS), "set_result": nothing(RuntimeError), "set_exception": nothing(RuntimeError, TypeError)})
loop = lambda w: X(w, {"stop": nothing(RuntimeError), "create_task": meth(X, [RuntimeError, *ENDS]), "call_soon_threadsafe": nothing(RuntimeError)})
console = lambda w: X(w, {"write": nothing(OSError, ValueError), "showtraceback": nothing(OSError), "interact": nothing(*ENDS), "locals": some})
STATES.update(console=console, loop=loop)
ME = {"locals": some, "loop": loop, "context": X, "write": nothing(OSError, ValueError), "showtraceback": nothing(OSError), "STATEMENT_FAILED": X,
      "compile": lambda w: X(w, {"compiler": lambda w: X(w, {"flags": r_(0, 512, 512, 8192, 8704, 16384, 2 ** 40 + 5, Flags)})})}
theme = lambda w: X(w, {"syntax": lambda w: X(w, {n: r_("<%s>" % n, "", "é", None, 5) for n in ("prompt", "reset", "keyword")})})


def importing(w):
    real = builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        if n == "tokenize":
            w.call("import", (n,), {}, None, [ImportError])
            return NS(open=w.fn("tokenize.open", lambda w: File(w) if w.rng.random() < .98 else None, [OSError, SyntaxError]))
        give = {"run_multiline_interactive_console": meth(None, [*ENDS, Exit, Exit]), "_get_reader": meth(lambda w: X(w, {"threading_hook": maybe(lambda w: X(w, {"add": nothing(RuntimeError)}), .3)}), [RuntimeError])}[names[0]]
        return NS(**{names[0]: w.call("import", (n, tuple(names)), {}, give, [ImportError, ImportError])})
    return f


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    sys_ = Mod(w, "sys", {"flags": lambda w: X(w, {"quiet": r_(False, False, 0, 1, True), "ignore_environment": r_(False, False, False, 0, 1, True)}), "version": r_("3.15.2 (main)", "é", X), "platform": r_("linux", "darwin"), "ps1": r_("$ ", "$ ", ">>> ", "", None, 5, X)})
    sys_.__dict__["held"] = {"audit": fn("sys.audit", None)}
    return Patch((M, "sys", sys_), (M, "super", lambda *a: NS(__init__=fn("super().__init__", None, [TypeError]))), (M, "contextvars", NS(copy_context=fn("contextvars.copy_context", X))), (M, "concurrent", NS(futures=NS(Future=fn("concurrent.futures.Future", future)))),
                 (M, "types", NS(FunctionType=fn("types.FunctionType", meth(some, ENDS), [TypeError]))), (M, "inspect", NS(iscoroutine=fn("inspect.iscoroutine", r_(True, True, False, X), []))), (M, "futures", NS(_chain_future=fn("futures._chain_future", None, [TypeError, RuntimeError, KeyboardInterrupt]))),
                 (M, "os", NS(getenv=fn("os.getenv", r_("start.py", "start.py", "start.py", "é.py", "", None)))), (M, "get_theme", fn("get_theme", theme)), (M, "compile", fn("compile", X, [SyntaxError, ValueError])), (M, "exec", fn("exec", None, ENDS)),
                 (M, "warnings", NS(filterwarnings=fn("warnings.filterwarnings", None, [AssertionError]))), (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, self_=None):
    def outside(w):
        w.op, Y.NOW[0] = name, w
        return out(w)
    F.op(name, f, *fixed, self_=self_, outside=outside, bad=(0, 0, 0, .02, .08), weight=weight)
    made = F.OPS.pop(name)

    def run_op(w):
        old, new = {n: getattr(M, n, None) for n in STATES}, {n: g(w) for n, g in STATES.items()}
        args, holder, names, run, *_ = made(w)
        if w.rng.random() < .3:
            w.sets = [(M, "main.", [lambda w, n=n: (n, STATES[n](w)) for n in STATES])]

        def start():
            for n in STATES:
                setattr(M, n, new[n])
            return run()
        w.after = [*w.after, lambda: [setattr(M, n, old[n]) for n in STATES]]
        return args, holder, names, start, [["main." + n, U.val(new[n])] for n in STATES], [("main.", M, n) for n in STATES]
    F.OPS[name] = run_op


me = lambda w, gives={}: X(w, ME)
fun("armInit", CONSOLE.__init__, some, loop, self_=me)
fun("armCallback", lambda o, c, f: types.FunctionType(CALLBACK, M.__dict__, "callback", None, tuple(types.CellType({"self": o, "code": c, "future": f}[n]) for n in CALLBACK.co_freevars))(), X, future, self_=me, weight=3)
fun("armRun", CONSOLE.runcode, X, self_=me, weight=3)
fun("armThread", THREAD.run, self_=me, weight=8)
fun("armBreak", THREAD.interrupt, self_=me)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    import sys
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
