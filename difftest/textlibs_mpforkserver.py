"""Differential test of Lib/multiprocessing/forkserver.py.

    python3 difftest/textlibs_mpforkserver.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. os, sys, socket, selectors, signal, atexit, warnings, the connections, spawn, util, the resource tracker, the module's _forkserver and self are objects that write down what is asked of
them: no process is forked or started, no socket and no pipe is made, no signal handler is set, and no module is imported. A function calls the other functions of the module as they are.
"""

import builtins
import multiprocessing.connection as K
import multiprocessing.forkserver as M
import signal
import struct
import sys
import types

import common
import textlibs_mpreduction as R
from multiprocessing import AuthenticationError
from textlibs_mpreduction import D_BAD
from textlibs_mpserver import C, F, NS, Named, Patch, T, U, X, flt, known, meth, r_, real, some
from textlibs_mpspawn import Dic, Odd, Opened
from textlibs_mptracker import Lock
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
S = M.ForkServer
assert M.main.__defaults__ == (None, None) and M.main.__kwdefaults__ == {"sys_argv": None, "authkey_r": None, "on_error": "ignore"} and M._handle_preload.__defaults__ == (None, None, None, "ignore")
assert S.set_forkserver_preload.__kwdefaults__ == {"on_error": "ignore"} and sys.byteorder == "little" and M.errno.ECONNABORTED == 103
U.ERR = tuple(dict.fromkeys((*U.ERR, struct.error, EOFError, BrokenPipeError, ConnectionResetError, AuthenticationError, ChildProcessError, ImportError, ModuleNotFoundError)))
R.NAMES[M.util._exit_function] = {"m": "util._exit_function"}
C.SILENT.update({"exc.errno", "exc.add_note"})
bad = [OSError, ValueError, KeyboardInterrupt]
ADDED = {}


def tapped(c):
    """The class c, with an errno and an add_note() that are asked for by the module"""
    if not issubclass(c, (OSError, EOFError)) or issubclass(c, Tap):
        return c
    if c not in ADDED:
        ADDED[c] = type(c.__name__, (Tap, c), {"__module__": "builtins"})
    return ADDED[c]


class Tap(Exception):
    errno = property(lambda e: C.LAST[0].call("exc.errno", (e,), {}, r_(103, 103, None, 9), sure=True))
    add_note = lambda e, t: C.LAST[0].call("exc.add_note", (e, t), {}, lambda w: None, sure=True)


make = U.P.make


def made(c, text):
    w = C.LAST[0]
    return make(tapped(c) if w is not None and getattr(w, "tap", False) else c, text)


U.P.make = made


class Sock(Opened):
    """A socket is equal to nothing but itself."""
    __eq__, __hash__ = object.__eq__, object.__hash__


Sock.__name__ = Sock.__qualname__ = "AnObject"


def by_name(f, *names):
    """f with the arguments that come last given by their names, also when all of them are given"""
    def g(*a, **k):
        n = f.__code__.co_argcount
        return f(*a[:n], **dict(zip(names, a[n:])), **k)
    return g


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    w.tap = True
    fn = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))
    nil = lambda w: None

    def mod(n, gives, **held):
        m = Mod(w, n, gives)
        m.__dict__["held"] = held
        return m
    w.pipes = []

    def pipe(w):
        r = w.rng.choice([(w.rng.randrange(20, 30), w.rng.randrange(30, 40))] * 60 + [None, (1,), (1, 2, 3)])
        w.pipes.append(r)
        return r
    waited = r_(*[lambda w: (w.rng.choice([77, 78, 79]), w.rng.choice([0, 256, 9]))] * 60, *[(0, 0)] * 60, None, (1,)) if w.main else r_(*[(0, 0)] * 6, *[(77, 9)] * 6, lambda w: (X(w), 0), None, (1,))
    kill = [OSError, ChildProcessError, ChildProcessError]

    def readinto(fd, buf):
        t = w.call("os.readinto", (fd, len(buf)), {}, lambda w: bytes(w.rng.choice([0, 1, 127, 128, 255, w.rng.randrange(256)]) for _ in range(w.rng.choice([len(buf)] * 6 + [0, 1, w.rng.randrange(len(buf) + 1)]))), [OSError])
        buf[:len(t)] = t
        return len(t)

    def read(fd, n):
        if n == 32:
            return w.call("os.read", (fd, n), {}, r_(*[b"k" * 32] * 30, b"k" * 31, b"", lambda w: Sized(w)), bad)
        return w.call("os.read", (fd, n), {}, r_(*[b""] * 30, b"x") if n == 1 else r_(b"\0", b""), bad)
    write = lambda fd, b: w.call("os.write", (fd, b), {}, (lambda w: w.rng.choice([len(b)] * 8 + [0, 1, 3, 20, 7])) if type(b) is bytes and len(b) <= 8 else some, [BrokenPipeError, OSError])
    os_ = NS(close=fn("os.close", nil, bad), waitpid=fn("os.waitpid", waited, kill), waitstatus_to_exitcode=fn("os.waitstatus_to_exitcode", r_(0, 1, -9), [ValueError]), unlink=fn("os.unlink", nil, [FileNotFoundError]), pipe=fn("os.pipe", pipe, bad), chmod=fn("os.chmod", nil, bad), urandom=fn("os.urandom", r_(b"k" * 32), [NotImplementedError]),
             write=write, read=read, readinto=readinto, set_blocking=fn("os.set_blocking", nil, bad), fork=fn("os.fork", r_(0, 77, 78, 79), bad), _exit=fn("os._exit", nil, [SystemExit]), dup=fn("os.dup", r_(5, 9), bad), WNOHANG=1)
    conn = lambda w: X(w, {"_detach": meth(some, [OSError] if w.rng.random() < .5 else bad)})
    hands = [EOFError, ConnectionResetError, BrokenPipeError, AuthenticationError, OSError, KeyboardInterrupt]
    pairs = lambda w: known([w.rng.randrange(40, 50) for _ in range(w.rng.choice([2, 3, 4, 4, 5, 1, 0] if w.rng.random() < .3 else [4]))]) if w.rng.random() < .97 else known(list(range(w.rng.choice([256, 257]))))
    sock = lambda w: Sock(w, {"connect": meth(nil, [ConnectionRefusedError, OSError]), "setblocking": meth(nil, bad), "fileno": meth(r_(*[8] * 20, None), [OSError]), "bind": meth(nil, bad), "listen": meth(nil, bad), "getsockname": meth(r_("/s", b"\0s"), bad), "close": meth(nil, bad),
                                "accept": meth(lambda w: w.rng.choice([(sock(w), "")] * 20 + [None, (), (None, "")]), [ConnectionAbortedError, OSError, OSError])})

    def listener(*a, **k):
        w.listener = w.call("socket.socket", a, k, lambda w: w.rng.choice([sock(w)] * 40 + [None]), bad)
        return w.listener

    def ready(w):
        l = [w.alive if w.rng.random() < .25 or len(w.log) > 150 else None, w.pipes[0][0] if w.pipes and w.rng.random() < .5 else None, w.listener if w.rng.random() < .6 else None]
        l = [x for x in l if x is not None]
        w.rng.shuffle(l)
        return known([(X(w, {"fileobj": really(x)}), 1) for x in l]) if w.rng.random() < .98 else w.rng.choice([None, known([5])])
    selector = lambda w: Opened(w, {"register": meth(some, bad), "select": meth(ready, [OSError, KeyboardInterrupt] if w.rng.random() < .5 else [OSError]), "close": meth(nil, bad)})
    hook = fn("sys.excepthook", nil, [KeyboardInterrupt, ValueError])
    sys_ = mod("sys", {n: lambda w: Dic(w, {}) for n in ("argv", "path")} | {"stderr": lambda w: w.rng.choice([X(w, {"flush": meth(nil, bad)})] * 20 + [None])}, exc_info=sys.exc_info, excepthook=lambda t, v, tb: hook(v) if t is type(v) and tb is v.__traceback__ else hook("another exception"))
    util = NS(is_abstract_socket_namespace=fn("util.is_abstract_socket_namespace", r_(True, False, False, X), [TypeError]), _args_from_interpreter_flags=fn("util._args_from_interpreter_flags", r_(*[lambda w: known(w.rng.choice([[], ["-I"], ["-E", "-X", "dev"]]))] * 20, None, ()), bad), spawnv_passfds=fn("util.spawnv_passfds", r_(77, some), bad),
              _flush_std_streams=fn("util._flush_std_streams", nil, bad), _close_stdin=fn("util._close_stdin", nil, bad), _exit_function=M.util._exit_function)
    current = lambda w: X(w, {})

    def handler(s, h):
        if type(h) is types.FunctionType and h.__qualname__ == "main.<locals>.sigchld_handler":
            assert h() is None and h(17, None) is None
            h = Named(w, "main.sigchld_handler")
        return w.call("signal.signal", (s, h), {}, some, bad)
    data = lambda w: Dic(w, {"has": lambda w: w.rng.random() < .8, "item": r_(lambda w: known(["", "/a"]), lambda w: known(["prog", "-x"]), lambda w: known([]), "/a/prog.py", None)}) if not w.words else Dic(w, {"has": True, "item": lambda w: known(["prog", "-x"])})
    imports = [ImportError, ImportError, ModuleNotFoundError, ValueError, KeyboardInterrupt]
    signals = {"SIGCHLD": signal.SIGCHLD, "SIGINT": signal.SIGINT, "SIG_IGN": Named(w, "signal.SIG_IGN")}
    return Patch((M, "os", os_), (M, "sys", sys_), (M, "util", util), (M, "signal", NS(signal=handler, set_wakeup_fd=fn("signal.set_wakeup_fd", r_(-1), bad), **signals)), (M, "atexit", NS(_clear=fn("atexit._clear", nil, bad), register=fn("atexit.register", some, bad), _run_exitfuncs=fn("atexit._run_exitfuncs", nil, bad))),
                 (M, "socket", NS(socket=listener, AF_UNIX=Named(w, "socket.AF_UNIX"))), (M, "selectors", NS(DefaultSelector=fn("selectors.DefaultSelector", selector, bad), EVENT_READ=Named(w, "selectors.EVENT_READ"))), (M, "threading", NS(Lock=fn("threading.Lock", some, [RuntimeError]))),
                 (M, "warnings", NS(warn=fn("warnings.warn", nil, [ValueError]))), (M, "ImportWarning", Named(w, "ImportWarning")), (M, "process", NS(current_process=fn("process.current_process", current, [RuntimeError]))),
                 (M, "reduction", NS(sendfds=fn("reduction.sendfds", nil, [RuntimeError, OSError]), recvfds=fn("reduction.recvfds", pairs, [EOFError, RuntimeError, OSError]))), (M, "connection", NS(Connection=fn("connection.Connection", conn, bad), answer_challenge=fn("connection.answer_challenge", nil, hands), deliver_challenge=fn("connection.deliver_challenge", nil, hands), arbitrary_address=fn("connection.arbitrary_address", r_("/s", "\0s"), [ValueError]))),
                 (M, "spawn", NS(get_preparation_data=fn("spawn.get_preparation_data", data, [RuntimeError]), get_executable=fn("spawn.get_executable", r_(b"/bin/py", None)), import_main_path=fn("spawn.import_main_path", nil, imports), _main=fn("spawn._main", r_(0, 1), bad))),
                 (M, "resource_tracker", NS(getfd=fn("resource_tracker.getfd", r_(6, X), bad), ensure_running=fn("resource_tracker.ensure_running", nil, bad), _resource_tracker=Named(w, "_resource_tracker"))), (M, "_forkserver", Named(w, "_forkserver")), (M, "__import__", fn("__import__", some, imports)))


really = lambda x: lambda w: x
Sized = type("AnObject", (X,), {"__len__": lambda self: self.w.call("len", (self,), {}, r_(32, 31), [TypeError])})
mods = r_(*[lambda w: known(w.rng.choice([["__main__"], ["__main__", "a"], ["a", "b.c"], ["a'"]]))] * 9, lambda w: known([]), ("__main__", "a"), None)
fd = r_(*[3, 5, 7] * 6, 0, None, X)
error = r_(*["ignore", "warn", "fail"] * 6, "x", None, 5, lambda w: Odd(w))
GIVES = {"_lock": lambda w: w.rng.choice([Lock(w)] * 30 + [None]), "_stop_unlocked": meth(some, bad), "_forkserver_pid": r_(None, 77, 77, 77, X), "_forkserver_alive_fd": fd, "_forkserver_address": r_("/s", "\0s", None), "_inherited_fds": some, "ensure_running": meth(some, bad), "_forkserver_authkey": r_(*[b"k" * 32] * 20, None, b"", X),
         "_preload_modules": mods, "_preload_on_error": error}
me = lambda w, gives={}: X(w, GIVES)


def fun(name, f, *fixed, main=False, words=False, **k):
    def outside(w):
        w.main, w.words = main, words
        return out(w)
    F.op(name, lambda *a, **kw: f(*a, **kw), *fixed, **{"self_": me, "outside": outside, "bad": D_BAD, "weight": 2, **k})


few = (0, 0, 0, 0, 0, 0, .01, .02, .05)
modules = r_(*[mods] * 9, 5, "ab", lambda w: known(["a", 5]), lambda w: known([b"a"]), lambda w: C.Each(w, r_("a", "a", None)), lambda w: known(["a", X(w)]))
fun("fsInit", S.__init__)
fun("fsStop", S._stop)
fun("fsStopUnlocked", S._stop_unlocked)
fun("fsPreload", by_name(S.set_forkserver_preload, "on_error"), modules, left=("on_error",), some={"on_error": error}, weight=3)
fun("fsInherited", S.get_inherited_fds, weight=.5)
listed = r_(*[lambda w: known([w.rng.randrange(9) for _ in range(w.rng.randrange(4))])] * 14, lambda w: known([5] * w.rng.choice([251, 252, 253])), None, 5)
fun("fsConnect", S.connect_to_new_process, listed, weight=12, bad=few)
fun("fsEnsure", S.ensure_running, weight=20, bad=few, words=True)


def import_error(p, i, n, c, t, h):
    """_handle_import_error() as a handler of the exception calls it, or without one"""
    e = getattr(builtins, c)(t)
    if not h:
        return M._handle_import_error(p, i, e, warn_stacklevel=n)
    try:
        raise e
    except Exception as x:
        return M._handle_import_error(p, i, x, warn_stacklevel=n)


fun("fsImportError", import_error, error, r_("module 'a'", some), r_(1, 2, 2, None, True), r_("ImportError", "ModuleNotFoundError", "ValueError"), r_("", "m", "é %s"), r_(True, True, True, False), self_=None, weight=3)
path_ = r_(None, "/a/prog.py", "/a'b", 5)
paths = r_(None, lambda w: known(["", "/a"]), some)
fun("fsHandlePreload", M._handle_preload, r_(*[mods] * 9, 5, "ab"), self_=None, left=("main_path", "sys_path", "sys_argv", "on_error"), some={"main_path": path_, "sys_path": paths, "sys_argv": paths, "on_error": error}, weight=6)


def main(l, a, p, *r, **k):
    C.LAST[0].alive = a
    return by_name(M.main, "sys_argv", "authkey_r", "on_error")(l, a, p, *r, **k)


fun("fsMain", main, r_(3), r_(4), mods, self_=None, main=True, left=("main_path", "sys_path", "sys_argv", "authkey_r", "on_error"), some={"main_path": path_, "sys_path": paths, "sys_argv": paths, "authkey_r": r_(5, 5, 5, 5, None), "on_error": r_("ignore", "warn", "fail")}, weight=30, bad=few)
ints = lambda n: lambda w: known([w.rng.randrange(40, 50) for _ in range(w.rng.randrange(n))])
fun("fsServeOne", M._serve_one, fd, r_(ints(6), lambda w: known([1, 2, 3])), ints(6), lambda w: {signal.SIGCHLD: some(w), signal.SIGINT: some(w)}, self_=None, weight=3)
fun("fsRead", M.read_signed, fd, self_=None, weight=3)
fun("fsWrite", M.write_signed, fd, r_(0, 1, -1, 77, 255, 256, -9, 2 ** 31, -2 ** 31, 2 ** 63 - 1, -2 ** 63, 2 ** 63, -2 ** 63 - 1, True, None, "a", lambda w: flt(w, 1.0), lambda w: w.rng.randrange(-2 ** 63, 2 ** 63)), self_=None, weight=4)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
