"""Differential test of Lib/multiprocessing/process.py.

    python3 difftest/textlibs_mpprocess.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpsync.py. os, sys, threading, itertools, util, context, connection, traceback, next(), set(), dict(), type(), _dangling, _exitcode_to_name and the globals of the module are objects that write
down what is asked of them, so no process is started, no signal is sent and nothing waits.
"""

import builtins
import multiprocessing.process as M
import sys

import common
import textlibs_mpsync as S
from textlibs_mpsync import BAD, C, F, Mod, NS, Named, Num, Patch, T, Text, U, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
U.ERR += [NotImplementedError]
for l in (U.P.EXC, U.ERR):      # a SystemExit here is one whose code is asked
    l[:] = [e for e in l if not issubclass(e, SystemExit)]
BASE, PARENT, MAIN, KEY = M.BaseProcess, M._ParentProcess, type(M._current_process), M.AuthenticationString
GLOBALS = ("_current_process", "_parent_process", "_process_counter", "_children")
exit_code = r_(None, 0, 1, 2, -9, True, False, 10 ** 4300, "bye", "", X, (1, 2), lambda w: flt(w, 1.0), lambda w: known([1]))


def exc_code(e):
    """The first answer is kept: a code does not change its kind."""
    w = T.NOW[0]
    first = getattr(e, "first", None) or [exit_code(w)]
    e.first = first
    return w.call("exc.code", (e,), {}, lambda w: first[0], [])


Exit = type("SystemExit", (SystemExit,), {"__module__": "builtins", "code": property(exc_code, lambda e, v: None)})


class Me(X):
    """self; to delete an attribute is a call too."""

    def __delattr__(self, n):
        self.w.call("delattr", (self, n), {}, None, [AttributeError])


class Pid(X):
    """What os.getpid() gives when it is no int; it is always the right side of a comparison, and is written there."""
    __eq__, __ne__ = [(lambda n: lambda self, o: self.w.call(n, (o, self), {}, boolish, [TypeError]))(n) for n in ("==", "!=")]
    __hash__ = object.__hash__


class Group(C.Each):
    """The set of the children"""


Me.__name__ = Me.__qualname__ = Pid.__name__ = Pid.__qualname__ = Group.__name__ = Group.__qualname__ = "AnObject"
polled = r_(None, None, None, 0, 1, -9, -15, X)
popen = lambda w: X(w, {"poll": meth(polled, BAD), "wait": meth(polled, BAD), "pid": r_(4242, 4243, X, None, (1,), ()), "sentinel": r_(7, 8, X), **{n: meth(None, BAD) for n in ("interrupt", "terminate", "kill", "close")}})
maybe_popen = lambda w: popen(w) if w.rng.random() < .65 else None
child = lambda w: X(w, {"_popen": maybe_popen}) if w.rng.random() < .97 else w.rng.choice([None, 5])
pid = r_(*[100] * 9, 101, None, X)
text = r_("Process-1", "é", "it's", "", "MainProcess", Text("P"))
name = lambda w: text(w) if w.rng.random() < .8 else w.rng.choice([None, 5, (), (1,), (1, 2), X(w), known([1])])
number = r_(1, 2, 3, 10, X)
class Ident(C.Each):
    """An identity whose iter() can raise StopIteration too, which no generator turns into a RuntimeError"""

    def __iter__(self):
        if self.w.rng.random() < .9:
            return super().__iter__()
        before, self.w.bad = self.w.bad, 1
        try:
            return self.w.call("iter", (self,), {}, lambda w: None, [StopIteration])
        finally:
            self.w.bad = before


identity = r_((), (), (1,), (1, 2), (1, 2, 3), (1, 2, 3), ("a", None), lambda w: (X(w), 1), lambda w: known([1]), None, lambda w: Ident(w, number), lambda w: Ident(w, number))
key = r_(b"secret", X, None)
config = lambda w: C.Dict(w, {"get": meth(boolish, BAD), "copy": meth(X, BAD)}, key) if w.rng.random() < .96 else None
args = r_((), (1,), (1, "a"), lambda w: (X(w), 2), lambda w: known([1, 2]), lambda w: C.Each(w, some), lambda w: C.Each(w, some), None, 5, "ab", lambda w: known({"a": 1}))
kwargs = r_(lambda w: known({}), lambda w: known({"a": 1}), lambda w: known({"a": 1, "b": None}))
ME = {"_closed": r_(*[False] * 9, True, X), "_popen": maybe_popen, "_parent_pid": pid, "_identity": identity, "_config": config, "name": name, "_name": name, "_target": r_(None, X, X, 0), "_args": args, "_kwargs": lambda w: kwargs(w) if w.rng.random() < .95 else None, "daemon": boolish,
      "_sentinel": r_(7, 8, X), "_parent_name": name, "_pid": pid, "_start_method": r_(None, None, "fork", "spawn", X), "_check_closed": meth(None, [ValueError]), "_Popen": meth(popen, BAD), "_after_fork": meth(None, [*BAD, Exit]), "run": meth(some, [*BAD, Exit, Exit, Exit, Exit])}
me = lambda w, gives={}: Me(w, ME)
STATES = {"_current_process": lambda w: X(w, ME), "_parent_process": r_(None, X), "_process_counter": X, "_children": lambda w: group(w) if w.rng.random() < .97 else None}


def group(w):
    g = Group(w, child)
    g.__dict__["gives"] = {**g.__dict__.get("gives", {}), "discard": meth(None, BAD), "add": meth(None, BAD)}
    return g


def importing(w):
    real = builtins.__import__
    fn = lambda n, give=None, exc=BAD: w.fn(n, give, list(exc))
    util = NS(_close_stdin=fn("util._close_stdin", None, [*BAD, Exit]), info=fn("util.info"), _flush_std_streams=fn("util._flush_std_streams"), _run_after_forkers=fn("util._run_after_forkers"), _finalizer_registry=NS(clear=fn("util._finalizer_registry.clear")))

    def f(n, g=None, l=None, names=(), level=0):
        if not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        ask = lambda *a: w.call("import", a, {}, None, [ImportError])
        if not names:
            ask(n)
            return NS(print_exc=fn("traceback.print_exc"))
        if level and not n:
            ask(".", tuple(names))
            return NS(util=util, context=NS(_force_start_method=fn("context._force_start_method")))
        return NS(**{names[0]: w.call("import", (n, tuple(names)), {}, meth(r_(None, X), BAD) if n == "context" else meth(boolish, BAD), [ImportError])})
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    threads = Mod(w, "threading", {"_HAVE_THREAD_NATIVE_ID": r_(True, True, False, X)})
    threads.__dict__["held"] = {"main_thread": fn("threading.main_thread", lambda w: X(w, {"_set_native_id": meth(None, BAD)})), "_shutdown": fn("threading._shutdown", None)}
    return Patch(*[(M, n, v) for n, v in {
        "os": NS(getpid=fn("os.getpid", r_(*[100] * 9, Pid)), urandom=fn("os.urandom", b"r" * 32)), "sys": Mod(w, "sys", {"stderr": lambda w: X(w, {"write": meth(None, BAD)}) if w.rng.random() < .95 else None}), "threading": threads, "itertools": NS(count=fn("itertools.count", X)),
        "next": fn("next", r_(1, 2, 3, 77), [StopIteration, TypeError]), "set": fn("set", X), "dict": fn("dict", X, [TypeError, ValueError]), "type": fn("type", lambda w: X(w, {"__name__": r_("Process", "ForkProcess", "é", Text("P"), None if w.op == "prReprM" else "C")})),
        "_dangling": Named(w, "_dangling", {"add": meth(None, BAD)}), "_exitcode_to_name": Named(w, "_exitcode_to_name", {"get": meth(r_("-SIGKILL", "-SIGTERM", 1, 0, X, (1, 2)), [TypeError])}), "_cleanup": fn("_cleanup", None), "_ParentProcess": fn("_ParentProcess", X),
        "AuthenticationString": Named(w, "AuthenticationString") if w.op == "prKeyReduce" else fn("AuthenticationString", X, [TypeError, ValueError])}.items()], (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op whose globals are set before and read behind; self may be the current process."""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        w.op = name
        new = {n: STATES[n](w) for n in GLOBALS}
        args, holder, names, run, *_ = made(w)
        if args and type(args[0]) is Me and w.rng.random() < .25:
            new["_current_process"] = args[0]
        old = {n: getattr(M, n) for n in GLOBALS}

        def start():
            for n, v in new.items():
                setattr(M, n, v)
            return run()

        def back():
            for n, v in old.items():
                setattr(M, n, v)
        w.after = [*w.after, back]
        return args, holder, names, start, [["process." + n, U.val(v)] for n, v in new.items()], [("process.", M, n) for n in GLOBALS]
    F.OPS[name] = run_op


def reduced(b):
    r = KEY(b).__reduce__()
    assert type(r[1][0]) is bytes
    return r


truth = r_(True, False, None, 0, 1, "", "a", X, X, lambda w: known({}), lambda w: known([1]), lambda w: known({"a": 1}))
opt = lambda **k: {"left": tuple(k), "some": k}
fun("prCurrentProcess", M.current_process, self_=None)
fun("prParentProcess", M.parent_process, self_=None)
fun("prActiveKids", M.active_children, self_=None, weight=2)
fun("prCleanupP", M._cleanup, self_=None, weight=4)


def begun(o, *a, **k):
    """daemon is given by its name."""
    if len(a) == 6:
        a, k = a[:5], {"daemon": a[5]}
    BASE.__init__(o, *a, **k)


fun("prProcInit", begun, weight=16, bad=(0, 0, 0, .01, .03), **opt(group=lambda w: None if w.rng.random() < .93 else w.rng.choice([0, X(w), "a"]), target=r_(None, X), name=lambda w: w.rng.choice([None, None, "", text(w), name(w)]), args=args, kwargs=r_(None, kwargs, kwargs, X, 0, 5, lambda w: known([])), daemon=truth))
for n, f in dict(prNoPopen=BASE._Popen, prCheckOpen=BASE._check_closed, prInterruptM=BASE.interrupt, prTerminateM=BASE.terminate, prKillM=BASE.kill, prNameGet=BASE.name.fget, prDaemonGet=BASE.daemon.fget, prKeyGet=BASE.authkey.fget, prExitGet=BASE.exitcode.fget, prSentinelGet=BASE.sentinel.fget, prParentAlive=PARENT.is_alive,
                 prParentIdent=PARENT.ident.fget, prMainInit=MAIN.__init__, prMainClose=MAIN.close).items():
    fun(n, f)
fun("prRunM", BASE.run, weight=4)
fun("prStartM", BASE.start, weight=12, bad=(0, 0, 0, .01, .03))
fun("prJoinM", BASE.join, weight=4, **opt(timeout=S.N.number))
fun("prIsAlive", BASE.is_alive, weight=4)
fun("prCloseM", BASE.close, weight=3)
fun("prNameSet", BASE.name.fset, name)
fun("prDaemonSet", BASE.daemon.fset, truth)
fun("prKeySet", BASE.authkey.fset, key)
fun("prIdentGet", BASE.ident.fget, weight=2)
fun("prReprM", BASE.__repr__, weight=16, bad=(0, 0, 0, .01, .03))
fun("prBoot", BASE._bootstrap, weight=30, bad=(0, 0, .02, .05, .1), **opt(parent_sentinel=r_(None, 7, X)))
fun("prForked", BASE._after_fork, self_=None)
fun("prKeyReduce", reduced, r_(b"", b"secret", b"\0\xff'"), self_=None)
fun("prParentInit", PARENT.__init__, name, pid, some)
fun("prParentJoin", PARENT.join, **opt(timeout=S.N.number))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
