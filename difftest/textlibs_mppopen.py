"""Differential test of Lib/multiprocessing/popen_fork.py, popen_spawn_posix.py and popen_forkserver.py.

    python3 difftest/textlibs_mppopen.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. os, atexit, util, spawn, the pickler, wait(), the fork server, open() and self are objects that write down what is asked of them: nothing is forked, started or signalled, and no
descriptor of the test process is touched. os._exit() comes back here.
"""

import multiprocessing.connection as K
import multiprocessing.popen_fork as M
import multiprocessing.popen_forkserver as V
import multiprocessing.popen_spawn_posix as P
import multiprocessing.resource_tracker as Q
import multiprocessing.util
import sys
import types

import common
import textlibs_mpreduction as R
from textlibs_mpreduction import D_BAD
from textlibs_mpserver import C, F, NS, Named, Patch, T, U, X, flt, known, meth, r_, real, some
from textlibs_mptracker import Lock

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
assert M.Popen.poll.__defaults__ == V.Popen.poll.__defaults__ == (1,)
R.NAMES.update({multiprocessing.util.close_fds: {"m": "util.close_fds"}, multiprocessing.util._exit_function: {"m": "util._exit_function"}})
bad = [OSError, ValueError, KeyboardInterrupt]
Odd = R.Odd
number = lambda w: w.rng.randrange(3, 9)
pipe = r_(*[lambda w: (w.rng.randrange(3, 9), w.rng.randrange(10, 20))] * 90, lambda w: (X(w), X(w)), lambda w: (None, 5), lambda w: (6, None), None, (1,), (1, 2, 3))


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))
    child = [ChildProcessError, OSError, ValueError]
    waited = r_(*[lambda w: (77, w.rng.choice([0, 256, 9]))] * 8, *[(0, 0)] * 4, lambda w: (Odd(w), 0), lambda w: (Odd(w), X(w)), None, (1,))
    os_ = NS(waitpid=fn("os.waitpid", waited, child), waitstatus_to_exitcode=fn("os.waitstatus_to_exitcode", r_(0, 1, -9, X), [ValueError]), kill=fn("os.kill", None, [ProcessLookupError, ProcessLookupError, PermissionError, OSError, TypeError]), pipe=fn("os.pipe", pipe), WNOHANG=1,
             fork=fn("os.fork", r_(0, 77, 77, Odd), bad), close=fn("os.close", None, bad), _exit=fn("os._exit", None, [SystemExit]), dup=fn("os.dup", number))
    util = NS(_flush_std_streams=fn("util._flush_std_streams", None, bad), close_fds=multiprocessing.util.close_fds, _exit_function=multiprocessing.util._exit_function, Finalize=fn("util.Finalize", lambda w: X(w), [TypeError, KeyboardInterrupt]), spawnv_passfds=fn("util.spawnv_passfds", r_(77, X), bad))
    buffer = lambda w: X(w, {"getbuffer": meth(some, [BufferError])})
    files = [(m, n, fn(n, g, e)) for m in (P, V) for n, g, e in (("open", lambda w: w.rng.choice([File(w)] * 30 + [None]), bad), ("set_spawning_popen", None, [RuntimeError]))]
    signals = {n: getattr(R.H.signal, n) for n in ("SIGINT", "SIGTERM", "SIGKILL")}
    same = {"os": os_, "util": util, "io": NS(BytesIO=fn("io.BytesIO", buffer, [MemoryError])), "reduction": NS(dump=fn("reduction.dump", None, [TypeError, KeyboardInterrupt])),
            "spawn": NS(get_preparation_data=fn("spawn.get_preparation_data", some, [RuntimeError]), get_command_line=fn("spawn.get_command_line", some, bad), get_executable=fn("spawn.get_executable", r_(b"/bin/py", None)))}
    server = NS(get_inherited_fds=fn("forkserver.get_inherited_fds", r_(*[lambda w: known([w.rng.randrange(20) for _ in range(w.rng.randrange(1, 5))])] * 9, None, (), Odd, 5), []), connect_to_new_process=fn("forkserver.connect_to_new_process", pipe, bad),
                read_signed=fn("forkserver.read_signed", r_(0, 1, 77, -9), [OSError, EOFError, EOFError, ValueError]))
    return Patch((M, "os", os_), (M, "util", util), (M, "signal", NS(**signals)), (M, "atexit", NS(_clear=fn("atexit._clear", None, bad), register=fn("atexit.register", some, bad), _run_exitfuncs=fn("atexit._run_exitfuncs", None, bad))), *[(m, n, v) for m in (P, V) for n, v in same.items()],
                 (V, "forkserver", server), (Q, "_fork_intent", Named(w, "_fork_intent")), (sys.modules["multiprocessing"], "resource_tracker", NS(getfd=fn("resource_tracker.getfd", fd, bad))), (K, "wait", fn("wait", r_(lambda w: known([5]), lambda w: known([5]), lambda w: known([]), None, X), bad)), *files)


class File(Lock):
    """An open file, whose __enter__() gives itself in most cases"""

    def __enter__(self):
        return self.w.call("with", (self,), {}, r_(*[lambda w: self] * 20, None), [OSError])


File.__name__ = File.__qualname__ = "AnObject"
fd = r_(*[3, 5, 7] * 6, 0, None, X)
code = r_(*[None] * 5, 0, 1, -9, X)
fds = lambda w: Sized(w, {"append": meth(None, [MemoryError]), "extend": meth(None, [MemoryError])})
Sized = type("AnObject", (X,), {"__len__": lambda self: self.w.call("len", (self,), {}, r_(1, 1, 2, 5), [TypeError])})
GIVES = {"returncode": code, "pid": r_(77, 77, 77, 0, 0, None, Odd), "sentinel": fd, "finalizer": r_(None, lambda w: X(w), lambda w: X(w), 5), "_launch": meth(some, bad), "poll": meth(r_(None, 0, 1, X), bad), "wait": meth(r_(None, None, 0, X), bad), "_send_signal": meth(some, bad), "_fds": fds}
me = lambda w, gives={}: X(w, GIVES)
process = lambda w: X(w, {"_bootstrap": meth(r_(0, 1, X), [KeyboardInterrupt, SystemExit, ValueError]), "_name": r_("Process-1", some)})


def fun(name, f, *fixed, **k):
    F.op(name, lambda *a, **kw: f(*a, **kw), *fixed, **{"self_": me, "outside": out, "bad": D_BAD, "weight": 2, **k})


class Super:
    def __init__(self, *a):
        C.LAST[0].call("super().__init__", a, {}, some, [OSError, TypeError])


class Popen(Super, X):
    """self of Popen: super() finds the __init__() of Super behind the class Popen."""


Popen.__name__ = Popen.__qualname__ = "AnObject"


def begun(f):
    """__init__() with the class Popen in the cell __class__"""
    assert f.__code__.co_freevars == ("__class__",)
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, None, (types.CellType(Popen),))


def popen(w, gives={}):
    o = Popen.__new__(Popen)
    X.__init__(o, w, {})
    return o


flag = {"left": ("flag",), "some": {"flag": r_(1, 0, 1, 0, None, 2, True, Odd)}}
fun("poForkInit", M.Popen.__init__, process)
fun("poForkDuplicate", M.Popen.duplicate_for_child, fd, weight=.5)
fun("poForkPoll", M.Popen.poll, **flag, weight=5)
fun("poForkWait", M.Popen.wait, left=("timeout",), some={"timeout": r_(None, 1, 0, lambda w: flt(w, 0.0), lambda w: flt(w, -0.0), lambda w: flt(w, .5), True, False, "a", Odd)}, weight=5)
fun("poSendSignal", M.Popen._send_signal, r_(2, 9, 15, None), weight=4, bad=(0, 0, .1, .2, .3))
for n in ("Interrupt", "Terminate", "Kill"):
    fun("po" + n, getattr(M.Popen, n.lower()), weight=1)
fun("poForkLaunch", M.Popen._launch, process, weight=10)
fun("poClose", M.Popen.close, weight=1)
fun("poSpawnFdInit", P._DupFd.__init__, fd, weight=.7)
fun("poSpawnFdDetach", P._DupFd.detach, self_=lambda w, gives={}: X(w, {"fd": fd}), weight=.7)
fun("poSpawnInit", begun(P.Popen.__init__), process, self_=popen, weight=1)
fun("poSpawnDuplicate", P.Popen.duplicate_for_child, fd, weight=1)
fun("poSpawnLaunch", P.Popen._launch, process, weight=16, bad=(0, 0, 0, 0, 0, 0, .01, .03, .1))
fun("poServerFdInit", V._DupFd.__init__, fd, weight=.7)
fun("poServerFdDetach", V._DupFd.detach, self_=lambda w, gives={}: X(w, {"ind": r_(*[0, 0, 1, 2, 3] * 5, -1, -2, -9, 9, None, "a", True, 10 ** 30, (1,), lambda w: flt(w, 1.0))}), weight=3)
fun("poServerInit", begun(V.Popen.__init__), process, self_=popen, weight=1)
fun("poServerDuplicate", V.Popen.duplicate_for_child, fd, weight=1)
fun("poServerLaunch", V.Popen._launch, process, weight=8, bad=(0, 0, 0, 0, 0, 0, .01, .03, .1))
fun("poServerPoll", V.Popen.poll, **flag, weight=5)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
