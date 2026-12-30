"""Differential test of Lib/multiprocessing/context.py.

    python3 difftest/textlibs_mpcontext.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpsync.py. The modules that a method imports, os, sys, getattr(), type(), _tls and the contexts for the start methods are objects that write down what is asked of them, so no process, pipe,
semaphore or manager is made. WIN is a second copy of the module, made with sys.platform == "win32", for the classes and functions of Windows; it uses nothing that is not on this system.
"""

import builtins
import multiprocessing.context as M
import sys
import types

import common
import textlibs_mpsync as S
from textlibs_mpsync import BAD, C, F, Me, Mod, NS, Named, Num, Patch, T, Text, U, Word, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
U.ERR += [NotImplementedError]
WIN = types.ModuleType("multiprocessing.context")
WIN.__file__, WIN.__package__ = M.__file__, "multiprocessing"
here, sys.platform = sys.platform, "win32"
try:
    with open(M.__file__, encoding="utf-8") as _f:
        exec(compile(_f.read(), M.__file__, "exec"), vars(WIN))
finally:
    sys.platform = here
assert "ForkContext" not in vars(WIN) and "ForkContext" in vars(M)
BASE, DEFAULT = M.BaseContext, M.DefaultContext


class Self(Me, M.DefaultContext, WIN.DefaultContext):
    """self, also for super()"""


class Odd(X):
    """A name of a start method whose comparison may raise StopIteration"""

    def __ne__(self, o):
        if self.w.rng.random() < .1:
            self.w.stop("!=", (self, o))
        return self.w.call("!=", (self, o), {}, boolish, [TypeError])
    __hash__ = object.__hash__


Self.__name__ = Self.__qualname__ = Odd.__name__ = Odd.__qualname__ = "AnObject"
a_function = lambda w: Named(w, "a_function")      # a start method that is a function, by mistake; its repr() is asked
method = r_("fork", "spawn", "forkserver", "fork", "spawn", "forkserver", "Fork", "", None, None, Text("spawn"), Word, X, 5, True, (), ("spawn",), ("a", 1), ("%s", 2), lambda w: known([]), lambda w: known(["fork"]), lambda w: ("a", known([1])), lambda w: known({}), b"fork", lambda w: flt(w, 1.5), b"", (b"fork", None), 10 ** 5000, -10 ** 4300, (10 ** 5000,), 10 ** 4299, a_function, lambda w: (a_function(w), 1), lambda w: (("spawn", (X(w),)), 1))
started = r_("fork", "spawn", "forkserver", "spawn", None, None, Text("spawn"), Word, Odd, Odd, 5, "")
flag = r_(True, True, False, boolish)
ctx = lambda w: X(w, {"_name": started, "get_start_method": meth(started, BAD), "Process": lambda w: X(w, {"_Popen": meth(some, BAD), "_after_fork": meth(some, BAD)})}) if w.rng.random() < .97 else None
ME = {"get_context": meth(ctx, [ValueError, KeyboardInterrupt]), "get_start_method": meth(started, [ValueError]), "_name": started, "_actual_context": lambda w: ctx(w) if w.rng.random() < .5 else None, "_default_context": ctx}
me = lambda w, gives={}: Self(w, ME)
MANAGER = lambda w: X(w, {"start": meth(None, BAD)})


def importing(w):
    real = builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if level != 1 or not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        assert len(names) == 1
        give = lambda w: X(w, {"_has_writeable_tempdir": meth(flag, BAD)}) if names[0] == "util" else meth(MANAGER if names[0] == "SyncManager" else some, [*BAD, TypeError])(w)
        return NS(**{names[0]: w.call("import", (n or ".", tuple(names)), {}, give, [ImportError])})
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    default = Mod(w, "_default_context")
    default.__dict__["held"] = {"get_context": fn("_default_context.get_context", ctx)}
    same = {"os": NS(cpu_count=fn("os.cpu_count", r_(1, 8, 64, None, X))), "sys": Mod(w, "sys", {"platform": r_("linux", "linux", "darwin", Text("darwin"), Word)}), "getattr": fn("getattr", r_(None, False, True, True, X, X)), "_tls": Named(w, "_tls"),
            "type": fn("type", lambda w: X(w, {"__name__": r_("Lock", "Queue", "é", "Lock", Text("L"), ("a",), (1, 2), some)})), "_default_context": default, "get_spawning_popen": fn("get_spawning_popen", r_(None, X)), "_get_platform_default_context": fn("_get_platform_default_context", ctx)}
    held = lambda names: {n: Named(w, f"_concrete_contexts['{n}']", {"_check_available": meth(None, BAD)}) for n in names}
    return Patch(*[(m, n, v) for m in (M, WIN) for n, v in same.items()], (M, "_concrete_contexts", held(["fork", "spawn", "forkserver"])), (WIN, "_concrete_contexts", held(["spawn"])), (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op with a value of the global reduction, which may be missing"""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        new = [] if w.rng.random() < .05 else [X(w, {"HAVE_SEND_HANDLE": flag}) if w.rng.random() < .95 else None]
        args, holder, names, run, *_ = made(w)
        old = M.reduction

        def start():
            del M.reduction
            for v in new:
                M.reduction = v
            return run()
        w.after = [*w.after, lambda: setattr(M, "reduction", old)]
        return args, holder, names, start, [["context.reduction", U.val(v)] for v in new], [("context.", M, "reduction")]
    F.OPS[name] = run_op


truth = r_(True, False, None, 0, 1, "", "a", X, X, lambda w: known({}), lambda w: known([1]), lambda w: known({"a": 1}))
number = r_(0, 1, 5, None, True, X, -1)
opt = lambda **k: {"left": tuple(k), "some": k}
for n, f in dict(cpuCount=BASE.cpu_count, managerM=BASE.Manager, lockM=BASE.Lock, rlockM=BASE.RLock, eventM=BASE.Event, simpleQueueM=BASE.SimpleQueue, getLog=BASE.get_logger, allowPickling=BASE.allow_connection_pickling, reducerGet=BASE.reducer.fget, baseThere=BASE._check_available,
                 forkserverThere=M.ForkServerContext._check_available, platformCtx=DEFAULT.__dict__["_default_context"].func).items():
    fun(n, f)
fun("pipeC", BASE.Pipe, **opt(duplex=truth))
fun("conditionM", BASE.Condition, **opt(lock=r_(None, X)))
fun("semaphoreM", BASE.Semaphore, **opt(value=number))
fun("boundedM", BASE.BoundedSemaphore, **opt(value=number))
fun("queueM", BASE.Queue, **opt(maxsize=number))
fun("joinableM", BASE.JoinableQueue, **opt(maxsize=number))
fun("barrierM", BASE.Barrier, number, weight=2, **opt(action=r_(None, X), timeout=number))
fun("poolM", BASE.Pool, weight=4, **opt(processes=number, initializer=r_(None, X), initargs=r_((), (1,), X, lambda w: known([1])), maxtasksperchild=number))
more = r_((), (1,), (1, None), lambda w: (X(w), "a", 3))
code = r_("i", "d", X, None)
fun("rawValue", lambda o, t, l: BASE.RawValue(o, t, *l), code, more)
fun("rawArray", BASE.RawArray, code, number)
only = lambda l, k: {"lock": l[0]} if l else k
fun("valueM", lambda o, t, a, *l, **k: BASE.Value(o, t, *a, **only(l, k)), code, more, weight=2, **opt(lock=truth))
fun("arrayM", lambda o, t, n, *l, **k: BASE.Array(o, t, n, **only(l, k)), code, number, weight=2, **opt(lock=truth))
fun("freezeM", BASE.freeze_support, weight=4)
fun("logErr", BASE.log_to_stderr, **opt(level=number))
fun("setExe", BASE.set_executable, some)
fun("setPreload", lambda o, l, *a, **k: BASE.set_forkserver_preload(o, l, **({"on_error": a[0]} if a else k)), r_(lambda w: known(["__main__"]), X, None), **opt(on_error=r_("ignore", "warn", "fail", X, None)))
win = r_(False, False, True)
of = lambda w: WIN if w else M
fun("getCtx", lambda o, w, *a, **k: of(w).BaseContext.get_context(o, *a, **k), win, weight=8, **opt(method=method))
fun("getName", BASE.get_start_method, **opt(allow_none=truth))
fun("setFixed", BASE.set_start_method, method, **opt(force=truth))
fun("reducerSet", BASE.reducer.fset, some)
fun("spawnFork", lambda w: of(w).SpawnProcess._after_fork(), win, self_=None)
fun("procPopen", M.Process._Popen, some, self_=None)
fun("procFork", M.Process._after_fork, self_=None)
fun("defaultInit", DEFAULT.__init__, **opt(context=r_(None, X, 0, "")))
fun("getDefault", lambda o, w, *a, **k: of(w).DefaultContext.get_context(o, *a, **k), win, weight=6, **opt(method=method))
fun("setDefault", DEFAULT.set_start_method, method, weight=6, **opt(force=truth))
fun("startName", DEFAULT.get_start_method, weight=4, **opt(allow_none=truth))
fun("allNames", lambda o, w: of(w).DefaultContext.get_all_start_methods(o), win, weight=5)
for n, k in dict(forkPopen=M.ForkProcess, spawnPopen=M.SpawnProcess, winPopen=WIN.SpawnProcess, serverPopen=M.ForkServerProcess).items():
    fun(n, k._Popen, some, self_=None)
fun("platformDefault", M._get_platform_default_context, self_=None, weight=4)
fun("windowsDefault", WIN._get_platform_default_context, self_=None)
Hidden = type("KeyError", (KeyError,), {"__str__": lambda e: "~", "known": True})
within = lambda x: isinstance(x, (U.P.Obj, float)) or type(x) is int and len(format(abs(x), "x")) > 3560 and abs(x) >= 10 ** 4300 or type(x) in (tuple, list, dict) and any(map(within, x))


def forced(m, w):
    """The text of a KeyError would ask an object, a function, a float or a long int in it for its repr(); nobody has done so."""
    try:
        return FORCE[w](m)
    except KeyError as e:
        if getattr(e, "known", False):       # one of the outside
            raise
        assert len(e.args) == 1 and e.args[0] is m
        if within(m):
            raise Hidden(m) from None
        raise


fun("forceStart", forced, method, win, self_=None, weight=4)
FORCE = {False: M._force_start_method, True: WIN._force_start_method}
fun("getPopen", M.get_spawning_popen, self_=None)
fun("setPopen", M.set_spawning_popen, some, self_=None)
fun("mustSpawn", M.assert_spawning, some, self_=None, weight=3)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
