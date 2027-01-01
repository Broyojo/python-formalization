"""Differential test of Lib/asyncio/unix_events.py.

    python3 difftest/textlibs_aiounix.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aiowire.py. self, the loop, the sockets, the pipes, the protocols, the processes and the threads are stand-ins that write down what is asked of them. No signal is sent and no handler is set, no process or thread is started, no file and no socket is opened: signal, os, stat, socket, subprocess, threading and warnings are stand-ins in the module.
"""

import asyncio.unix_events as M
import io
import signal
import socket
import sys
import types

import common
import textlibs_aiowire as Y
from textlibs_aiowire import A, B, C, CANCEL, E, EXIT, F, N, NS, Patch, Q, T, U, V, W, X, addr, an_error, ans, boolish, buf, conn, flt, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, wargs, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"signal.set_wakeup_fd": .3, "signal.signal": .3, "signal.siginterrupt": .3, "os.stat": .3, "os.remove": .3, "bind": .3, "os.unlink": .3, "fileno": .2, "os.fstat": .3, "os.sendfile": .4, "os.read": .5, "os.write": .5, "os.waitpid": .4, "getsockname": .2, "getpeername": .2, "call_soon_threadsafe": .3, "os.pidfd_open": .3, "await": .2}
Y.ERRNO[0] = r_(22, 22, 22, 98, 98, 107, 107, 5, 5, 13, 9, None)
L = M._UnixSelectorEventLoop


class NoBase(type):
    """A class that is not seen as one derived from ConnectionError, whose name it has"""
    mro = lambda cls: [cls, *ConnectionError.__mro__[1:]]


class Lost(ConnectionError, metaclass=NoBase):
    """The ConnectionError of the module: that its __cause__ is set is written down."""
    errno = property(lambda self: Y.NOW[0].call("errno", (self,), {}, Y.ERRNO[0], []))

    def __setattr__(self, n, v):
        if n == "__cause__":
            Y.NOW[0].call("setattr", (self, n, v), {}, None, [])
        ConnectionError.__setattr__(self, n, v)


Lost.__name__ = Lost.__qualname__ = "ConnectionError"
Y.CLASSES[Lost] = Lost
for c in (signal.Handlers,):
    T.VALUES[c] = lambda x: U.val(int(x))


class Me(A.Me, L):
    __del__ = lambda self: None


Me.__name__ = Me.__qualname__ = "AnObject"
sig = r_(10, 10, signal.SIGUSR1, signal.SIGINT, 2, signal.SIGTERM, True, False, 0, -1, 64, 9999)
any_sig = lambda w: sig(w) if w.rng.random() < .9 else w.rng.choice([X(w), X(w), X(w), None, "SIGINT", "é", (), (1, 2), known([1]), b"a", flt(w, 2.0)])
hand = lambda w: X(w, {"_cancelled": no})
SIG = [ValueError, OSError, OSError, OSError, RuntimeError, *EXIT]


def handlers(w):
    """The dict _signal_handlers"""
    if w.op == "augClose":
        o = A.Rows(w, sig)
        o.__dict__["gives"] = {"clear": nothing(RuntimeError)}
        return o
    if w.rng.random() > .985:
        return w.rng.choice([None, 5])
    return Q.Pipes(w, {"get": meth(maybe(hand, .3), [TypeError])})


LOOP = {**Y.LOOP, "_signal_handlers": handlers, "_csock": W.sock, "_check_signal": nothing(ValueError, TypeError), "_check_closed": nothing(RuntimeError), "remove_signal_handler": meth(yes, [RuntimeError, ValueError, OSError]), "_handle_signal": nothing(RuntimeError), "_add_callback_signalsafe": nothing(RuntimeError)}
me = {"self_": lambda w, gives={}: Me(w, LOOP)}


class System:
    """The module sys, whose platform is asked for"""
    maxsize = sys.maxsize

    def __init__(self, w):
        self.w, self.is_finalizing = w, w.fn("sys.is_finalizing", r_(False, False, True), [])

    platform = property(lambda self: self.w.call("getattr", (N.Named(self.w, "sys"), "platform"), {}, r_(*["linux"] * 20, "darwin", "ios", "tvos", "watchos", "sunos5", "aix", "aix7", "freebsd14", "cygwin"), []))


class Os(NS):
    """The module os; that there is an os.sendfile() is asked for in _sock_sendfile_native()"""

    def __getattribute__(self, n):
        w = object.__getattribute__(self, "__dict__")["w"]
        if n == "sendfile" and w.op == "ausNative":
            return w.call("getattr", (N.Named(w, "os"), n), {}, X, [AttributeError])
        return super().__getattribute__(n)


def function(f):
    """The function that _sock_add_cancellation_callback() makes: it is known by what it holds on to."""
    assert f.__name__ == "cb" and f.__code__.co_freevars == ("self", "sock")
    return [{"m": "cb"}, *(U.val(c.cell_contents) for c in f.__closure__)]


T.VALUES[types.FunctionType] = function
path = r_(*["/tmp/s"] * 12, "/tmp/é", b"/tmp/x", "\0abs", b"\0y", "", b"")
status = lambda w: X(w, {"st_mode": r_(49663, 4480, 33188, X), "st_ino": r_(77, 77, 77, 78, 0, None, X), "st_size": r_(0, 1000, 1000, 2 ** 62 + 5, X), "st_nlink": r_(0, 0, 1, 1, 2, X)})
GONE = [FileNotFoundError, FileNotFoundError, PermissionError, OSError, ValueError, *EXIT]
end = lambda w: X(w, {"close": nothing(OSError), "detach": meth(r_(11, X), [OSError])})
kid = lambda w: X(w, {"get_pid": meth(r_(4242, None, X), [RuntimeError]), "close": nothing(RuntimeError, OSError), "_wait": meth(X, [RuntimeError])})
kid_loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "is_closed": meth(r_(False, False, True, X), [RuntimeError]), **{n: nothing(RuntimeError, OSError) for n in ("_add_reader", "_remove_reader")}, "call_soon_threadsafe": nothing(RuntimeError, RuntimeError, ValueError)})
SENT = [*[BlockingIOError] * 3, InterruptedError, OSError, OSError, BrokenPipeError, Lost, ConnectionResetError, TypeError, *EXIT]


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    log = lambda n: fn("logger." + n, None, [OSError])

    def isinstance_(v, c):
        c = {bytearray_: bytearray}.get(c, c) if not isinstance(c, tuple) else (bytes, bytearray, memoryview)
        if not isinstance(c, tuple) and c is not bytearray and not isinstance(v, U.P.Obj):
            return isinstance(v, c)
        odds = [True, True, True, True, True, False, X(w)] if isinstance(c, tuple) else [True, True, False, X(w)]
        return w.call("isinstance", (v, c), {}, lambda w: w.rng.choice(odds) if isinstance(v, U.P.Obj) else isinstance(v, c), [])
    bytearray_ = fn("bytearray", Buffer, [])
    named = lambda n: N.Named(w, n)
    os = Os(w=w, fspath=fn("os.fspath", path, [TypeError]), stat=fn("os.stat", status, GONE), remove=fn("os.remove", None, GONE), unlink=fn("os.unlink", None, GONE), fstat=fn("os.fstat", status, [OSError, OSError, ValueError]), set_blocking=fn("os.set_blocking", None, [OSError]), lseek=fn("os.lseek", r_(0, 5), [OSError]),
            sendfile=fn("os.sendfile", r_(100, 100, 7, 0), SENT), read=fn("os.read", r_(b"ab", b"ab", b"ab", b"", X), SENT), write=fn("os.write", r_(2, 2, 2, 1, 0, 3), SENT),
            waitstatus_to_exitcode=fn("os.waitstatus_to_exitcode", r_(0, 1, -9, 255), [ValueError, ValueError, TypeError, OverflowError]), waitpid=fn("os.waitpid", lambda w: (4242, w.rng.choice([0, 256, 9, X(w)])) if w.rng.random() < .95 else w.rng.choice([(1,), None, (1, 2, 3)]), [ChildProcessError, ChildProcessError, OSError, KeyboardInterrupt]), waitid=fn("os.waitid", lambda w: X(w, {"si_code": r_(1, 1, 2, 5, 5, X)}) if w.rng.random() < .97 else None, [ChildProcessError, OSError]), SEEK_SET=0, P_PID=1, WEXITED=4, WNOWAIT=0x1000000, WSTOPPED=2, WNOHANG=1, CLD_STOPPED=5,
            getpid=fn("os.getpid", 4242, []), pidfd_open=fn("os.pidfd_open", r_(7, 8), [OSError, OSError, PermissionError, ValueError]), close=fn("os.close", None, [OSError]))
    sg = NS(set_wakeup_fd=fn("signal.set_wakeup_fd", r_(-1, 5), SIG), signal=fn("signal.signal", r_(None, 0, X), [OSError, OSError, OSError, ValueError, TypeError]), siginterrupt=fn("signal.siginterrupt", None, [OSError, ValueError]), valid_signals=fn("signal.valid_signals", lambda w: Signals(w), []),
            SIGINT=signal.SIGINT, SIG_DFL=signal.SIG_DFL, default_int_handler=named("signal.default_int_handler"))
    return V.Both(Y.out(w), Patch((M, "ConnectionError", Lost), (M, "os", os), (M, "signal", sg), (M, "logger", NS(debug=log("debug"), info=log("info"), warning=log("warning"), error=log("error"))), (M, "isinstance", isinstance_), (M, "hasattr", lambda o, n: w.call("hasattr", (named("os") if o is os else o, n), {}, r_(True, True, True, False), [])), (M, "sys", System(w)),
                                  (M, "warnings", NS(warn=fn("warnings.warn", None, [ResourceWarning]))), (M, "coroutines", NS(iscoroutine=fn("coroutines.iscoroutine", r_(*[False] * 9, True, X), []), _iscoroutinefunction=fn("coroutines._iscoroutinefunction", r_(*[False] * 9, True, X), []))),
                                  (M, "subprocess", NS(PIPE=-1, Popen=fn("subprocess.Popen", lambda w: X(w), [OSError, FileNotFoundError, ValueError]))), (M, "open", fn("open", X, [OSError, ValueError])), (M, "itertools", NS(count=fn("itertools.count", X, []))), (M, "next", fn("next", r_(0, 1, 27, X), [RuntimeError])), (M, "threading", NS(Thread=fn("threading.Thread", lambda w: X(w, {"start": nothing(RuntimeError)}), [TypeError]))),
                                  (M, "_UnixSubprocessTransport", fn("_UnixSubprocessTransport", kid, [OSError, OSError, RuntimeError, *EXIT])), (M, "events", NS(get_running_loop=fn("events.get_running_loop", kid_loop, [RuntimeError]), Handle=fn("events.Handle", hand, [TypeError]))), (M, "_sighandler_noop", named("_sighandler_noop")), (M, "bytearray", bytearray_), (M, "memoryview", fn("memoryview", Y.Part, [TypeError])), (M, "stat", NS(**{n: fn("stat." + n, flag, [TypeError]) for n in ("S_ISSOCK", "S_ISFIFO", "S_ISCHR")})),
                                  (M, "socket", NS(AF_UNIX=socket.AF_UNIX, socketpair=fn("socket.socketpair", lambda w: (end(w), end(w)) if w.rng.random() < .95 else w.rng.choice([(1,), (1, 2, 3)]), [OSError]), SOCK_STREAM=socket.SOCK_STREAM, socket=fn("socket.socket", unix, [OSError]))), (M, "base_events", NS(Server=fn("base_events.Server", lambda w: X(w, {"_start_serving": nothing(RuntimeError, OSError)}), [TypeError]))), (M, "tasks", NS(sleep=fn("tasks.sleep", ans(None, CANCEL), []), shield=fn("tasks.shield", ans(r_(0, -9), CANCEL, RuntimeError), [TypeError]))),
                                  (M, "futures", NS(_set_result_unless_cancelled=named("futures._set_result_unless_cancelled"))), *((M, n, fn(n, X, [TypeError, ValueError])) for n in ("_PidfdChildWatcher", "_ThreadedChildWatcher", "_UnixReadPipeTransport", "_UnixWritePipeTransport"))))


flag = r_(False, False, True, True, X)


class Buffer(X):
    """The bytearray _buffer"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(2, 2, 2, 3, 1, 0), [ValueError])
    __iadd__ = lambda self, o: self.w.call("+=", (self, o), {}, lambda w: self, [BufferError, TypeError])
    __delitem__ = lambda self, k: self.w.call("del []", (self, k), {}, None, [BufferError])


Buffer.__name__ = Buffer.__qualname__ = "AnObject"


def unix(w):
    """A socket of create_unix_connection() and create_unix_server()"""
    return X(w, {"setblocking": nothing(OSError), "close": nothing(OSError), "bind": nothing(*[OSError] * 6, FileNotFoundError, TypeError, *EXIT), "family": r_(*[1, socket.AF_UNIX] * 9, 2, socket.AF_INET, X), "type": r_(*[1, socket.SOCK_STREAM] * 9, 2, socket.SOCK_DGRAM, X), "getsockname": meth(path, [OSError]), "fileno": meth(r_(5, 7, -1, X), [OSError])})


class Signals(C.Dict):
    """The set that signal.valid_signals() gives"""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(True, True, True, False), [TypeError])


Signals.__name__ = Signals.__qualname__ = "AnObject"


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool, Y.NOW[0] = n, None, w          # an errno may be the first thing that is asked for
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


free = {"self_": None}
NOOP, CODE, CAN = M._sighandler_noop, M.waitstatus_to_exitcode, M.can_use_pidfd
add("augNoop", lambda a, b: NOOP(a, b), any_sig, some, **free, weight=.3)
add("augCode", CODE, r_(0, 256, 9, 127, 65535, -1, None, X), **free)
add("augCan", CAN, **free)
add("augInit", L.__init__, **me, **opt(selector=maybe(W.Picker)), weight=3)
add("augClose", L.close, **me, weight=5)
add("augData", L._process_self_data, r_(b"", b"\0", b"\0\n\2", b"\x0f", bytearray(b"\1\0"), None, 5, "ab", lambda w: A.Rows(w, sig)), **me, weight=2)
add("augCheck", L._check_signal, any_sig, **me, weight=2)
add("augAdd", lambda o, s, c, a: L.add_signal_handler(o, s, c, *a), any_sig, X, wargs, **me, weight=8)
add("augHandle", L._handle_signal, sig, **me, weight=2)
add("augRemove", L.remove_signal_handler, any_sig, **me, weight=6)
PIPE = dict(waiter=maybe(X), extra=Y.extra)
add("augPipeR", L._make_read_pipe_transport, X, X, **me, **opt(**PIPE))
add("augPipeW", L._make_write_pipe_transport, X, X, **me, **opt(**PIPE))

# ---- create_unix_connection(), create_unix_server(), _stop_serving()
LOOP.update({"sock_connect": meth(ans(None, *[OSError] * 3, CANCEL, KeyboardInterrupt), [ValueError]), "_create_connection_transport": meth(ans(N.two, OSError, CANCEL), [RuntimeError]), "_unix_server_sockets": lambda w: Inodes(w, {}, r_(77, 77, 78, None)) if w.rng.random() < .98 else None, "remove_writer": nothing(OSError, RuntimeError), "add_writer": nothing(OSError, RuntimeError),
             "create_future": meth(Y.future, [RuntimeError]), **{n: nothing(OSError, RuntimeError) for n in ("_sock_sendfile_update_filepos", "_sock_add_cancellation_callback", "_sock_sendfile_native_impl")}})


class Inodes(Q.Pipes):
    """The dict _unix_server_sockets"""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(True, True, False), [TypeError])


Inodes.__name__ = Inodes.__qualname__ = "AnObject"
LOOP["is_running"] = lambda w: meth(r_(*[False] * 8, True, X) if w.op == "augClose" else yes)(w)
given = lambda make, p: lambda w: make(w) if w.rng.random() < p else None


def told_of(name, make):
    """What make gives, with a note in the world, for what is given later often goes with it."""
    def give(w):
        v = make(w)
        setattr(w, name, v is not None and v is not False and v != 0 if type(v) in (bool, int, type(None)) else True)
        return v
    return give


go_with = lambda note, make, p, q: lambda w: make(w) if w.rng.random() < (p if getattr(w, note, False) else q) else None
time_ = go_with("has_ssl", lambda w: w.rng.choice([5, 0, X(w)]), .3, .04)
name = go_with("has_ssl", lambda w: w.rng.choice(["h", "h", "h", "h", "", "é", 5, b"h", X(w)]), .85, .08)
DIAL = dict(ssl=told_of("has_ssl", r_(*[None] * 5, X, X, X, True, False, 0)), sock=go_with("has_path", unix, .06, .85), server_hostname=name, ssl_handshake_timeout=time_, ssl_shutdown_timeout=time_)
somewhere = told_of("has_path", given(some, .85))
add("aucDial", N.co(L.create_unix_connection, 2, **opt(**DIAL)), W.is_awaited, X, **me, **opt(path=somewhere, **DIAL), weight=12)
HOST = dict(sock=go_with("has_path", unix, .06, .85), backlog=r_(100, 1, 0, None, X), ssl=told_of("has_ssl", r_(*[None] * 18, *[X] * 6, True, False, 0)), ssl_handshake_timeout=time_, ssl_shutdown_timeout=time_, start_serving=r_(True, False, None, X), cleanup_socket=r_(True, False, None, X))


def hosted(o, *a, **k):
    """create_unix_server(); that an OSError of its own was raised `from None` is written down behind it."""
    try:
        return N.co(L.create_unix_server, 2, **opt(**HOST))(o, *a, **k)
    except OSError as e:
        if type(e) is OSError and e.__suppress_context__:
            o.w.call("setattr", (e, "__suppress_context__", True), {}, None, [])
        raise


add("aucHost", hosted, W.is_awaited, X, **me, **opt(path=somewhere, **HOST), weight=16)
add("aucStop", L._stop_serving, unix, **me, weight=6)

# ---- sendfile
file = lambda w: X(w, {"fileno": meth(r_(9, 9, 9, X), [AttributeError, io.UnsupportedOperation, OSError, ValueError])}) if w.rng.random() < .95 else w.rng.choice([None, 5])
place, size = r_(0, 0, 5, 100), r_(None, None, 0, 100, 100, 1000, 2 ** 63)
add("ausNative", N.co(L._sock_sendfile_native, 4), W.is_awaited, unix, file, place, size, **me, weight=4)
waiter = lambda w: X(w, {"cancelled": meth(r_(*[False] * 7, True, X), [RuntimeError]), "set_result": nothing(RuntimeError), "set_exception": nothing(RuntimeError), "add_done_callback": nothing(RuntimeError)})
add("ausStep", L._sock_sendfile_native_impl, waiter, r_(None, 5, 5, 7), unix, r_(9, 9, X), place, size, r_(100, 1000, 2 ** 62, 2 ** 62 + 1, 2 ** 64), r_(0, 0, 5, 100), **me, weight=14)
add("ausPlace", L._sock_sendfile_update_filepos, r_(9, X), place, **me, weight=.5)
add("ausWatch", L._sock_add_cancellation_callback, waiter, unix, **me, weight=.5)


def called_back(o, q, f):
    """What the function does that _sock_add_cancellation_callback() makes"""
    made = []
    L._sock_add_cancellation_callback(o, NS(add_done_callback=made.append), q)
    return made[0](f)


add("ausCb", called_back, unix, waiter, **me, weight=2)


# ---- the transports of pipes
def transport_of(cls, state):
    class Wire(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
            return super().__getattribute__(n)
    Wire.__name__ = Wire.__qualname__ = "AnObject"
    return {"self_": lambda w, gives={}: Wire(w, {**state, **({"_paused": yes} if w.op == "aurResume" else {}), **({"_closing": no} if w.op in ("auwWrite", "auwEof", "auwClose") else {})})}


RT, WT = M._UnixReadPipeTransport, M._UnixWritePipeTransport
pipe = lambda w: X(w, {"fileno": meth(r_(5, 7, X), [OSError, ValueError]), "close": nothing(OSError)})
loop = lambda w: X(w, {"get_debug": meth(given_flag, [RuntimeError]), "call_soon": meth(X, [RuntimeError]), "call_exception_handler": nothing(RuntimeError), **({"_selector": maybe(W.selector, .15)} if w.rng.random() < .9 else {}), **{n: nothing(RuntimeError, OSError) for n in ("_add_reader", "_add_writer", "_remove_reader", "_remove_writer")}}) if w.rng.random() < .98 else None
STATE = {**{n: v for n, v in Y.STATE.items() if n in ("_protocol", "_extra", "_set_write_buffer_limits", "_read_ready", "_maybe_pause_protocol", "_maybe_resume_protocol", "_fatal_error", "_add_reader")}, "_pipe": maybe(pipe, .12), "_fileno": r_(5, 5, 7, None, X), "_loop": loop, "_closing": r_(False, False, False, True, boolish), "_paused": no, "max_size": r_(262144, X), "_write_ready": X,
         "_buffer": lambda w: Buffer(w, {"clear": nothing(BufferError)}) if w.rng.random() < .98 else None, "_conn_lost": r_(0, 0, 0, 0, 0, 0, 1, 4, 5, 6, Y.Count), "is_reading": meth(yes, [RuntimeError]), "_close": nothing(RuntimeError), "_call_connection_lost": nothing(RuntimeError, OSError), "get_write_buffer_size": meth(r_(0, 5, X), [RuntimeError]), "write_eof": nothing(RuntimeError, AssertionError)}
an_error = lambda w: U.P.make(E(w.rng.choice([OSError, OSError, BrokenPipeError, RuntimeError, ValueError, CANCEL])), w.rng.choice(["", "m", "é"]))


def deleted(cls):
    """The default of _warn was bound when the module was read; here the stand-in is in its place."""
    real = cls.__del__.__defaults__

    def run(o, *a, **k):
        cls.__del__.__defaults__ = (o.w.fn("warnings.warn", None, [ResourceWarning]),)
        try:
            return cls.__del__(o, *a, **k)
        finally:
            cls.__del__.__defaults__ = real
    return run


for c, n in (RT, "aur"), (WT, "auw"):
    it = transport_of(c, STATE)
    add(n + "Init", c.__init__, loop, pipe, Y.protocol, **it, **opt(waiter=maybe(X), extra=Y.extra), weight=8)
    add(n + "Repr", c.__repr__, **it, weight=5)
    add(n + "Ready", c._read_ready, **it, weight=5)
    add(n + "SetProto", c.set_protocol, Y.protocol, **it, weight=.5)
    for g, k in (c.get_protocol, "_protocol"), (c.is_closing, "_closing"):
        add(n + "Field" + k, g, **it, weight=.5)
    add(n + "Close", c.close, **it, weight=1.5)
    add(n + "Del", deleted(c), **it, weight=2, **opt(_warn=X))
    add(n + "Fatal", c._fatal_error, an_error, **it, weight=4, **opt(message=r_("Fatal read error on pipe transport", "", None, X)))
    add(n + "Gone", c._call_connection_lost, maybe(an_error), **it, weight=3)
    if c is RT:
        add(n + "Shut", c._close, maybe(an_error), **it, weight=2)
        add(n + "Add", c._add_reader, r_(5, X), X, **it)
        add(n + "Reading", c.is_reading, **it)
        add(n + "Pause", c.pause_reading, **it, weight=2)
        add(n + "Resume", c.resume_reading, **it, weight=3)
    else:
        add(n + "Shut", c._close, **it, weight=3, **opt(exc=maybe(an_error)))
        add(n + "Size", c.get_write_buffer_size, **it, weight=.5)
        add(n + "Write", c.write, Y.data, **it, weight=14)
        add(n + "Next", c._write_ready, **it, weight=9)
        add(n + "Can", c.can_write_eof, **it, weight=.3)
        add(n + "Eof", c.write_eof, **it, weight=3)
        add(n + "Abort", c.abort, **it, weight=.5)

# ---- child processes
LOOP.update({"_watcher": lambda w: X(w, {"add_child_handler": nothing(RuntimeError, OSError)}), "_child_watcher_callback": X})
pipe_or = r_(-1, -1, None, 5, X)
bufs = r_(0, -1, X)
GIVEN = (X, lambda w: (b"ls", "é") if w.rng.random() < .5 else some(w), r_(True, False), pipe_or, pipe_or, pipe_or, bufs)


def kids_of(cls, state):
    class Kid(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
            return super().__getattribute__(n)
    Kid.__name__ = Kid.__qualname__ = "AnObject"
    return {"self_": lambda w, gives={}: Kid(w, state)}


PW, TW, KT = M._PidfdChildWatcher, M._ThreadedChildWatcher, M._UnixSubprocessTransport
thread = lambda w: X(w, {"is_alive": meth(yes, [RuntimeError])})
threads = lambda w: Q.Pipes(w, {"values": meth(rows(thread, 0, 1, 2, 3), [RuntimeError]), "pop": nothing(KeyError, KeyError)}) if w.rng.random() < .98 else None
reaped = lambda w: (4242, w.rng.choice([0, 1, -9, 255])) if w.rng.random() < .96 else w.rng.choice([(1,), None, (1, 2, 3), 5])
pid = r_(4242, 4242, 4242, X)
told = meth(X, [RuntimeError])
late = lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))) if w.rng.random() < .96 else w.rng.choice([None, 5, known([1, 2])])
WATCH = {"_do_wait": X, "_do_waitpid": X, "_pid_counter": X, "_threads": threads, "_reap": meth(reaped, [RuntimeError, OSError]), "_reap_and_notify": X}
pw, tw, kt = kids_of(PW, WATCH), kids_of(TW, WATCH), kids_of(KT, {"_proc": X})
add("aukMake", lambda o, b, p, a, s, i, u, e, z, kw, *x, **k: N.finished(L._make_subprocess_transport(o, p, a, s, i, u, e, z, *x, **k, **kw), b), W.is_awaited, *GIVEN, Q.start_more, **me, **opt(extra=Y.extra), weight=7)
add("aukTell", L._child_watcher_callback, pid, r_(0, 1, -9, X), lambda w: X(w, {"_process_exited": nothing(RuntimeError)}), **me, weight=.5)
add("aukStart", lambda o, a, s, i, u, e, z, kw: KT._start(o, a, s, i, u, e, z, **kw), *GIVEN[1:], Q.start_more, **kt, weight=8)
add("aukAdd", lambda o, p, c, a: PW.add_child_handler(o, p, c, *a), pid, X, wargs, **pw)
add("aukWait", PW._do_wait, pid, r_(7, X), told, late, **pw, weight=5)
add("aukInit", TW.__init__, **tw, weight=.5)
add("aukDel", deleted(TW), **tw, weight=2, **opt(_warn=X))
add("aukThread", lambda o, p, c, a: TW.add_child_handler(o, p, c, *a), pid, X, wargs, **tw, weight=2)
add("aukRun", TW._do_waitpid, kid_loop, r_(4242, 4242, 4242, 4242, 4242, 1, 0, -1, True), told, late, **tw, weight=10)
add("aukNotify", TW._reap_and_notify, kid_loop, pid, told, late, **tw, weight=2)
add("aukReap", TW._reap, kid_loop, pid, **tw, weight=4)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), f(w))[1])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
