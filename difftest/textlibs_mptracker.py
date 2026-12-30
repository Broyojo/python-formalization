"""Differential test of Lib/multiprocessing/resource_tracker.py.

    python3 difftest/textlibs_mptracker.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. os, signal, sys, time, threading, warnings, spawn, util, open() and self are objects that write down what is asked of them: no process is started, no pipe is made, no descriptor is
closed, no signal mask is changed and nothing is unlinked. The JSON and the Base64 of a message that goes out are those of the real modules; json.loads() and base64.urlsafe_b64decode() are the real functions, whose answers are in the log.
"""

import base64
import json
import multiprocessing.resource_tracker as M
import os
import signal
import sys
import time
import types

import common
import textlibs_mpserver as S
import textlibs_mpsharedctypes as D
from textlibs_mpserver import C, F, Lock, NS, Named, Num, Patch, T, Text, U, X, flt, known, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
TR, LOCKED, decode = M.ResourceTracker, M.ResourceTracker._stop_locked, M._decode_message
U.ERR = (*U.ERR, M.ReentrantCallError)
before = U.val


def val(x):
    if isinstance(x, (signal.Signals, signal.Handlers, signal.Sigmasks)):
        return {"m": "signal." + x.name}
    if isinstance(x, BaseException):
        r = before(x)
        return [r[0], val(r[1])] if type(r) is list and len(r) == 2 and type(r[1]) is str else r
    return before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = S.val = D.val = val


C.SILENT.add("the order of a set")


class Names:
    """A set of names: the order in which it gives them is drawn when it is looked at, and stays until the set changes."""

    def __init__(self, w):
        self.w, self.l, self.order = w, [], None

    def add(self, n):
        self.order = None
        if n not in self.l:
            self.l.append(n)

    def remove(self, n):
        self.order = None
        if n not in self.l:
            raise KeyError(n)
        self.l.remove(n)

    def look(self):
        if self.order is None and self.l:
            self.order = self.w.call("the order of a set", (tuple(self.l),), {}, lambda w: tuple(w.rng.sample(self.l, len(self.l))), [], sure=True)
        return self.order or ()

    __len__ = lambda self: len(self.l)
    __iter__ = lambda self: iter(self.look())
    __repr__ = lambda self: "{" + ", ".join(map(repr, self.look())) + "}"


real_call = U.World.call


def call(self, name, args=(), kw={}, give=None, exc=None, sure=False):
    """A call that is sure does not fail."""
    if not sure:
        return real_call(self, name, args, kw, give, exc)
    bad, self.bad = self.bad, 0
    try:
        return real_call(self, name, args, kw, give, exc)
    finally:
        self.bad = bad


U.World.call = call


def answers(name, f, *more):
    """The real function f, whose answer or exception is written down; now and then it is another one."""
    def g(x):
        w = C.LAST[0]
        try:
            v = f(x)
        except Exception as e:
            S.fails(w, name, (x,), e)
        return w.call(name, (x,), {}, lambda w: given(v), [KeyboardInterrupt, *more])
    return g


def given(v):
    if type(v) is dict:
        return known({k: given(x) for k, x in v.items()})
    if type(v) is list:
        return known([given(x) for x in v])
    return flt(C.LAST[0], v) if type(v) is float else v


def leaves(w, c):
    """sys.exit(c), with the exception that is handled in the log"""
    e = sys.exception()
    S.fails(w, "sys.exit", (c,), SystemExit(c)) if e is None else None
    n = len(w.log)
    try:
        S.fails(w, "sys.exit", (c,), SystemExit(c))
    finally:
        w.log[n][2].append(["sys.exception()", val(e)])


def dumps(o, **k):
    """A resource type that is an object is out of scope: the text of the error has the name of its class."""
    if isinstance(o["rtype"], U.P.Obj):
        raise U.P.Shape
    return json.dumps(o, **k)


def out(w, mask=None, table=None, **more):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=None, exc=(OSError,): w.fn(n, give, list(exc))
    pipe = r_(*[lambda w: (w.rng.randrange(3, 9), w.rng.randrange(10, 20))] * 30, lambda w: (X(w), X(w)), None, (1,), (1, 2, 3))
    signals = NS(**{n: getattr(signal, n) for n in ("SIGINT", "SIGTERM", "SIG_IGN", "SIG_BLOCK", "SIG_UNBLOCK", "SIG_SETMASK")}, signal=fn("signal.signal", some, [ValueError]),
                 pthread_sigmask=fn("signal.pthread_sigmask", r_(*[X] * 6, None), [OSError, ValueError]))
    hook = fn("sys.excepthook", None, [KeyboardInterrupt, ValueError])
    std = lambda w: w.rng.choice([None] + [X(w, {"fileno": meth(lambda w: w.rng.randrange(1, 5), [OSError, ValueError]), "close": meth(None, [OSError, KeyboardInterrupt])})] * 9)
    own = [(M, "_HAVE_SIGMASK", mask)] if mask is not None else []
    if table is not None:
        own.append((M, "_CLEANUP_FUNCS", dict(table)))
    sys_ = Sys(w, "sys", {"stderr": std, "stdin": std, "stdout": std})
    sys_.__dict__.update(exc_info=sys.exc_info, exit=lambda c: w.call("sys.exit", (c,), {}, None, [SystemExit]) if w.rng.random() < .1 else leaves(w, c),
                         excepthook=lambda t, v, tb: hook(v) if t is type(v) and tb is v.__traceback__ else hook("another exception"))
    write = lambda w: w.rng.choice([w.size, w.size, w.size, w.size, 0, w.size - 1, True, None, X(w, {})])

    def os_write(f, m):
        w.size = len(m) if isinstance(m, bytes) else 3
        return w.call("os.write", (f, m), {}, write, [OSError, BrokenPipeError])
    made = lambda n: lambda exe, args, fds: w.call("util.spawnv_passfds", (exe, tuple(args), tuple(fds)) if type(args) is type(fds) is list else (exe, "no lists"), {}, r_(77, X), [OSError, ValueError])
    return Patch((M, "os", NS(close=fn("os.close"), waitpid=fn("os.waitpid", lambda w: (5, 0), [ChildProcessError, ChildProcessError, OSError]), pipe=fn("os.pipe", pipe), write=os_write)), (M, "signal", signals), (M, "sys", sys_),
                 (M, "threading", NS(RLock=fn("threading.RLock", some, [RuntimeError]))), (M, "deque", fn("deque", some, [MemoryError])), (M, "warnings", NS(warn=fn("warnings.warn", None, [UserWarning, KeyboardInterrupt]))),
                 (M, "spawn", NS(get_executable=fn("spawn.get_executable", r_("/usr/bin/python3", b"/bin/py", None)))), (M, "util", NS(_args_from_interpreter_flags=fn("util._args_from_interpreter_flags", flags), spawnv_passfds=made(0))),
                 (M, "json", NS(dumps=dumps, loads=answers("json.loads", json.loads, RecursionError))), (M, "base64", NS(urlsafe_b64encode=base64.urlsafe_b64encode, urlsafe_b64decode=answers("base64.urlsafe_b64decode", base64.urlsafe_b64decode))),
                 (M, "_fork_intent", Named(w, "_fork_intent", {"preserve_fd": r_(True, False, False, None, X)})), (M, "_decode_message", D.caused(decode)), (M, "set", lambda: Names(w)), (M, "open", fn("open", file)), *own)


class Sys(Named):
    """sys: three of its functions are asked when they are called, not when they are read."""

    def __getattribute__(self, n):
        return object.__getattribute__(self, "__dict__")[n] if n in ("exc_info", "exit", "excepthook") else super().__getattribute__(n)


Sys.__name__ = "AnObject"
flags = r_(*[lambda w: known(w.rng.choice([[], ["-I"], ["-E", "-X", "dev"]]))] * 9, (), None, 5, lambda w: C.Each(w, r_("-s", "-B")), "ab")
fd = r_(*[3, 4, 5, 7] * 3, 0, None, None, X)
pid = r_(*[77, 88] * 6, None, None, X)
deep = r_(1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 3, True, None, X, lambda w: flt(w, 1.5))
lock = lambda w: Lock(w, {"_recursion_count": meth(deep, [RuntimeError]), "_at_fork_reinit": meth(None, [RuntimeError]), "acquire": meth(r_(True, True, False, X), [RuntimeError]), "release": meth(None, [RuntimeError])})
lock_ = r_(*[lock] * 40, None)
queue = lambda w: X(w, {"clear": meth(None, [RuntimeError]), "append": meth(r_(None, None, None, some), [MemoryError]), "popleft": meth(r_(b"PROBE:0:noop\n", b"x", X), [IndexError, IndexError, RuntimeError]) if w.rng.random() < .3 else pops})


def pops(w):
    """A queue with few messages"""
    l = [some] * w.rng.choice([0, 0, 0, 1, 1, 2, 3])

    def f():
        return w.call("()", (g,), {}, l.pop(), [IndexError, RuntimeError]) if l else S.fails(w, "()", (g,), IndexError("pop from an empty deque"))
    g = X(w)
    g.__dict__["does"] = f
    return g


class Me(X):
    """self, whose block may be left with something true"""


exit_ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None] * 6 + [False, True, 1, 0, X(w)]), [RuntimeError])
Lock = type("AnObject", (S.Lock,), {"__exit__": exit_})
X_call = X.__call__
X.__call__ = lambda self, *a, **k: self.__dict__["does"](*a, **k) if "does" in self.__dict__ else X_call(self, *a, **k)
Me.__name__ = Me.__qualname__ = "AnObject"
me = lambda w, gives={}: Me(w, {"_lock": lock_, "_fd": fd, "_pid": pid, "_exitcode": some, "_reentrant_messages": queue, "_use_simple_format": r_(True, True, False, None, X), "_waitpid_timed_out": False,
                                "_reentrant_call_error": meth(None, [M.ReentrantCallError]) if w.rng.random() < .1 else raises, "_stop": meth(some, [M.ReentrantCallError, OSError]), "_stop_locked": meth(some, [M.ReentrantCallError, OSError, KeyboardInterrupt]),
                                "ensure_running": meth(some, [M.ReentrantCallError, OSError]), "_ensure_running_and_write": meth(some, [OSError, M.ReentrantCallError]), "_write": meth(some, [OSError, BrokenPipeError, BrokenPipeError, AssertionError, TypeError]),
                                "_teardown_dead_process": meth(None, [OSError]), "_launch": meth(None, [OSError, ValueError]), "_make_probe_message": meth(r_(b"PROBE:0:noop\n", some), [RuntimeError]), "_send": meth(some, [ValueError, OSError]), **gives})


def raises(w):
    g = X(w)
    g.__dict__["does"] = lambda: S.fails(w, "()", (g,), M.ReentrantCallError("Reentrant call into the multiprocessing resource tracker"))
    return g


BAD = (0, 0, 0, 0, .01, .03, .1)


def fun(name, f, *fixed, **k):
    F.op(name, f, *fixed, **{"self_": me, "outside": out, "bad": BAD, "weight": 2, **k})


class Msg(X):
    """A message that is no bytes object"""
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(4), [TypeError])


class NameX(X):
    """A name that is no text; what `encode` of it gives is out of scope."""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(True, False), [TypeError])


Msg.__name__ = Msg.__qualname__ = NameX.__name__ = NameX.__qualname__ = "AnObject"


def fails_(w):
    g = X(w)
    g.__dict__["does"] = lambda *a: S.fails(w, "()", (g, *a), AttributeError("no encode here"))
    return g


thing = r_("x", None, 5, X, "é", "")
is_ = lambda make: {"self_": lambda w, gives={}: make(w)}
held = {"_lock": r_(*[lambda w: Lock(w, lock(w).__dict__["gives"])] * 40, None)}
mine = {"self_": lambda w, gives={}: me(w, held)}
fun("trCleanupNoop", M.cleanup_noop, **is_(thing), weight=.3)
fun("trInit", TR.__init__, weight=1, bad=(0, 0, .05, .1))
fun("trReentrant", TR._reentrant_call_error, weight=.3)
fun("trDel", TR.__del__, weight=1)
fun("trAfterFork", TR._after_fork_in_child, weight=3)
number = r_(*[lambda w: flt(w, w.rng.choice([1.0, 0.5, 0.001, 0.0015, 0.01, 0.0, 2.0]))] * 6, 1, 0, -1, True)
fun("trStop", TR._stop, **mine, weight=4, left=("use_blocking_lock", "wait_timeout"), some={"use_blocking_lock": r_(True, False, False, None, 1, X), "wait_timeout": r_(None, number, number)})


def clock(w):
    """The time goes on by steps of the test."""
    w.__dict__.setdefault("time", w.rng.choice([0.0, 100.5, 1e6]))
    w.time += w.rng.choice([0.0, 0.0001, 0.001, 0.01, 0.05, 0.3, 0.3, 1.0, 5.0, 100.0])
    return w.rng.choice([flt(w, w.time)] * 9 + [int(w.time) + 1])


status = r_(*[lambda w: (77, w.rng.choice([0, 256, 9]))] * 4, *[lambda w: (0, 0)] * 9, lambda w: (77, X(w)), lambda w: (Q(w), 0))
status0 = r_(*[lambda w: (77, w.rng.choice([0, 256, 9]))] * 30, None, (1,), (1, 2, 3), lambda w: known([1, 2]))
Q = type("AnObject", (X,), {"__ne__": lambda self, o: self.w.call("!=", (self, o), {}, r_(True, False, X, 0), [TypeError]), "__hash__": object.__hash__})
code = r_(0, 1, -9, X)
CALLS = {"close": (os.close, "os.close", None), "waitpid": (os.waitpid, "os.waitpid", lambda w: (status0 if w.wait is None else status)(w)), "waitstatus_to_exitcode": (os.waitstatus_to_exitcode, "os.waitstatus_to_exitcode", code), "monotonic": (time.monotonic, "time.monotonic", clock), "sleep": (time.sleep, "time.sleep", None)}
ERRS = {"waitpid": [ChildProcessError, ChildProcessError, OSError], "waitstatus_to_exitcode": [ValueError, ValueError, OverflowError], "sleep": [KeyboardInterrupt, ValueError], "close": [OSError], "monotonic": [RuntimeError]}


class Asked(Named):
    """A function that raises exceptions of its own"""

    def __init__(self, w, k, name=None):
        super().__init__(w, name or "f")
        self.__dict__["k"], self.__dict__["called"] = k, name

    def __call__(self, *a, **k):
        n = self.__dict__["k"]
        return self.w.call("()", (self, *a), k, CALLS[n][2], ERRS[n])


class Own(X):
    def __call__(self, *a, **k):
        return self.w.call("()", (self, *a), k, CALLS[self.__dict__["k"]][2], ERRS[self.__dict__["k"]])


Asked.__name__ = Asked.__qualname__ = Own.__name__ = Own.__qualname__ = "AnObject"


def own_of(k):
    def f(w):
        o = Own(w)
        o.__dict__["k"] = k
        return w.rng.choice([o] * 30 + [None])
    return f


def stop_locked(o, *a, **k):
    """The functions among the defaults are found by what they are."""
    w = o.w
    w.wait = k.get("wait_timeout", a[6] if len(a) > 6 else None)

    def own(v):
        return next((Asked(w, n, s) for n, (f, s, _) in CALLS.items() if v is f), v)
    return types.FunctionType(LOCKED.__code__, LOCKED.__globals__, LOCKED.__name__, tuple(own(v) for v in LOCKED.__defaults__), LOCKED.__closure__)(o, *a, **k)


fun("trStopLocked", stop_locked, weight=12, left=(*CALLS, "WNOHANG", "wait_timeout"), some={**{k: own_of(k) for k in CALLS}, "WNOHANG": r_(1, 1, None, 5), "wait_timeout": r_(None, *[number] * 9, "a", (1,))})
fun("trGetfd", TR.getfd, weight=1)
fun("trEnsure", TR.ensure_running, weight=1)
fun("trTeardown", TR._teardown_dead_process, weight=2)
fun("trLaunch", lambda o, m: with_(TR._launch, o, mask=m), r_(True, True, True, False), weight=9)
fun("trProbe", TR._make_probe_message, weight=1)
message = r_(b"PROBE:0:noop\n", b"REGISTER:/x:semaphore\n", b"", X, Text("a"), some)
fun("trEnsureWrite", TR._ensure_running_and_write, **mine, weight=12, left=("msg",), some={"msg": r_(None, *[message] * 4)})
fun("trAlive", TR._check_alive, weight=2)
fun("trRegister", TR.register, thing, thing, weight=1)
fun("trUnregister", TR.unregister, thing, thing, weight=1)
fun("trWrite", TR._write, r_(*[b"PROBE:0:noop\n", b"", b"abc", Msg] * 3, None, 5, "ab"), weight=3)


def with_(f, *a, **k):
    with out(C.LAST[0], **k):
        return f(*a)


CHARS = ["a", "Z", "/", "-", "_", ":", " ", "é", "\n", "\t", "\udc80", "\udcff", "\ud800", "\udfff", "€", "\U0001f600", '"', "\\", "\x7f", "\0", "~", "\udc7f", "\udd00"]
word = lambda w: "/" + "".join(w.rng.choice(CHARS[:7] if w.rng.random() < .6 else CHARS) for _ in range(w.rng.choice([0, 1, 2, 3, 5, 9, 14])))
name = r_(*[word] * 12, "/psm_1234abcd", "/mp-x1y2", "", "x" * 255, "x" * 256, "é" * 127, "é" * 128, "a" * 480, "a" * 494, "a" * 495, "\udc80" * 255, "\udc80" * 256, Text("/ab"), None, 5, b"/ab", lambda w: known([1]), lambda w: known(["\n"]), (1,), lambda w: NameX(w, {"encode": fails_}), real)
rtype = r_(*["semaphore", "shared_memory", "noop", "dummy"] * 5, "é", 'a"b\\', "\n\t\r\b\f\x01\x7f€\U0001f600", "x" * 100, "x" * 440, "x" * 456, "x" * 457, "x" * 458, "x" * 600, None, True, False, 7, -10 ** 30, 10 ** 5000, b"a", X, Text("noop"))
fun("trSend", TR._send, r_(*["REGISTER", "UNREGISTER", "PROBE"] * 6, "é", None), name, rtype, weight=14)
KINDS = ["semaphore", "shared_memory", "noop", "dummy"]
b64 = lambda t: base64.urlsafe_b64encode(t.encode("utf-8", "surrogatepass")).decode()
NAMES = ["/a", "/b", "/c", "/é", "/it's", "/x:y", "/a", "/b"]


def line(w):
    r = w.rng
    c, n, k = r.choice(["REGISTER"] * 9 + ["UNREGISTER"] * 5 + ["PROBE", "PROBE", "register", "", "é"]), r.choice(NAMES), r.choice(KINDS * 5 + ["other", ""])
    if r.random() < .3:
        return f"{c}:{n}:{k}\n".encode()
    o = {"cmd": c, "rtype": k, "base64_name": b64(n)}
    x = r.random()
    if x < .06:
        del o[r.choice(list(o))]
    elif x < .12:
        o[r.choice(list(o))] = r.choice([None, 5, 1.5, [1], {"a": [None, "é"]}, True, "a", "é", "/+==", "gICA", "7aCA", "4pwK", "", "x\n"])
    elif x < .14:
        o = {**{"other": 1}, **dict(reversed(o.items()))}
    return json.dumps(o, separators=(",", ":")).encode() + b"\n"


broken = r_(b"{", b"{}\n", b'{"cmd":\xc3\xa9}', b'{"cmd":1}\n', b"\n", b"", b"abc", b"a:b\n", b" a:b:c \r\n", b"\x0b\x0ca:b:c:d\x85", b"\xe9:a:b\n", b"::\n", b":\n", b'{"cmd": "a", "cmd": "PROBE", "rtype": "noop"}', b"{} x", b"PROBE:0:noop\n",
            lambda w: b'{"cmd":"PROBE","rtype":"' + bytes(w.rng.choice(b"ab\"\\\xff}{") for _ in range(4)) + b'"}')
fun("trDecode", lambda v: M._decode_message(v), **is_(r_(*[line] * 9, *[broken] * 4, lambda w: bytearray(line(w)), None, 5, "PROBE:0:noop\n", "{}")), weight=9)


class File(Lock):
    """An open file. Its members are bytes, a text or None: a line that is an object is out of scope."""

    def __enter__(self):
        return self.w.call("with", (self,), {}, r_(*[lambda w: self] * 20, None, 5, lambda w: (line(w), line(w)), "ab", lambda w: known([None, 5, line(w)])), [OSError, KeyboardInterrupt])

    __iter__ = lambda self: self.w.call("iter", (self,), {}, lambda w: lines(self), [OSError])


File.__name__ = File.__qualname__ = "AnObject"


def file(w):
    f = File(w)
    f.__dict__["lines"] = [r_(*[line] * 14, broken, broken, None, "a")] * w.rng.choice([0, 1, 1, 2, 3, 4, 5, 6, 8])
    return w.rng.choice([f] * 60 + [None])


def lines(self):
    i = C.It(self.w)
    i.__dict__["members"] = list(self.__dict__["lines"])
    return i


class Clean(X):
    def __call__(self, *a, **k):
        return self.w.call("()", (self, *a), k, None, [OSError, FileNotFoundError, KeyError, RuntimeError, KeyboardInterrupt])


Clean.__name__ = Clean.__qualname__ = "AnObject"
table = lambda w: tuple((k, w.rng.choice([Clean(w)] * 15 + [None])) for k in w.rng.choice([KINDS, KINDS, ["noop", "dummy", "semaphore", "shared_memory"], KINDS[1:], []]))
fun("trMain", lambda f, m, t: with_(M.main, f, mask=m, table=t), r_(True, True, False), table, **is_(r_(3, 5, "a", X)), weight=30, bad=(0, 0, 0, .01, .03, .1))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
