"""Differential test of Lib/asyncio/subprocess.py and Lib/asyncio/base_subprocess.py.

    python3 difftest/textlibs_aiosubproc.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioconn.py. self, the loop, the transports, the protocols, the pipes, the process and the waiters are stand-ins that write down what is asked of them. No process is started and no signal is sent: os.kill(),
logger, warnings.warn() and the methods of the loop are stand-ins too.
"""

import asyncio.base_subprocess as BS
import asyncio.streams as ST
import asyncio.subprocess as P
import signal
import sys
import types
import warnings

import common
import textlibs_aioconn as N
from textlibs_aioconn import A, Aw, B, C, CANCEL, EXIT, F, Kls, Named, NS, Patch, T, Text, U, V, X, ans, boolish, finished, flt, given_flag, known, meth, no, r_, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"send_signal": .4, "kill": .4, "drain": .3, "await": .2, "write": .3}
opt = lambda **k: {"left": tuple(k), "some": k}
BROKEN = [BrokenPipeError] * 3 + [ConnectionResetError] * 3
REAL_WARN = warnings.warn
assert P.PIPE == BS.subprocess.PIPE and signal.SIGTERM and signal.SIGKILL
T.VALUES[signal.Signals] = lambda x: U.val(int(x))
T.VALUES[type(CANCEL)] = T.VALUES[type]


class Pipes(C.Dict):
    """The dict _pipes: its methods, `in` and its items are asked"""


real_str = X.__str__


def text_of(self):
    """The str() of _returncode is the text of an AssertionError and is asked only when somebody wants it: there it never raises, a limit of the entry."""
    w = self.w
    if getattr(w, "op", None) != "abpExited":
        return real_str(self)
    bad, w.bad = w.bad, 0
    try:
        return w.call("str", (self,), {}, r_("7", "é", ""), [])
    finally:
        w.bad = bad


X.__str__ = text_of
Pipes.__name__ = Pipes.__qualname__ = "AnObject"


def self_of(cls, state):
    class Me(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename in (P.__file__, BS.__file__):
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, B.klass, [AttributeError])
            return super().__getattribute__(n)
    Me.__name__ = Me.__qualname__ = "AnObject"
    return lambda w, gives={}: Me(w, state)


def function(f):
    """A function that a body made: for a protocol it is known by its class, self and the number, for the factory of a stream protocol by the limit and the loop."""
    assert f.__name__ == "<lambda>" and f.__code__.co_filename in (P.__file__, BS.__file__)
    if f.__code__.co_filename == P.__file__:
        v = dict(zip(f.__code__.co_freevars, [c.cell_contents for c in f.__closure__]))
        return [{"m": "<lambda>"}, U.val(v["limit"]), U.val(v["loop"])]
    c, a = types.FunctionType(f.__code__, {n: (lambda n: lambda *a: (n, a))(n) for n in ("WriteSubprocessPipeProto", "ReadSubprocessPipeProto")}, f.__name__, None, f.__closure__)()
    return [{"m": "<lambda>"}, {"m": c}, *map(U.val, a)]


T.VALUES[types.FunctionType] = function
nothing = lambda *e: meth(None, list(e))
debug = r_(False, True, True, given_flag)
fut = lambda w: N.Ans(w, {"done": meth(no, EXIT), "cancelled": meth(no, EXIT), "set_result": nothing(RuntimeError), "set_exception": nothing(RuntimeError, TypeError)})
future = lambda w: (lambda a: (a.__dict__.update(give=r_(0, 0, 1, -9, None, X), exc=[CANCEL, RuntimeError]), a)[1])(fut(w)) if w.rng.random() < .98 else w.rng.choice([None, 5])
maybe = lambda f, p=.4: lambda w: None if w.rng.random() < p else f(w)
closer = lambda w: X(w, {"close": nothing(OSError, RuntimeError), "set_transport": nothing(RuntimeError)})
pipe = lambda w: X(w, {"pipe": closer, "disconnected": r_(True, True, True, False, boolish)}) if w.rng.random() < .97 else 5
two = lambda w: (X(w), pipe(w)) if w.rng.random() < .95 else w.rng.choice([(), (1,), None, 5, "ab", known([X(w), X(w)]), A.Rows(w, pipe), (1, 2, 3)])
rows = lambda f, *n: lambda w: known([f(w) for _ in range(w.rng.choice(n))]) if w.rng.random() < .6 else A.Rows(w, f) if w.rng.random() < .95 else None
loop = lambda w: X(w, {"get_debug": meth(debug, [RuntimeError]), "is_closed": meth(no, [RuntimeError]), "create_future": meth(future, [RuntimeError]), "create_task": meth(X, [RuntimeError]), "call_soon": meth(X, [RuntimeError]),
                       **{n: meth(ans(two, OSError, CANCEL, KeyboardInterrupt), [OSError, ValueError]) for n in ("connect_write_pipe", "connect_read_pipe")},
                       **{n: meth(ans(pair, OSError, CANCEL), [OSError, TypeError]) for n in ("subprocess_shell", "subprocess_exec")}}) if w.rng.random() < .98 else None
code = r_(None, None, 0, 1, -9, X)
proc = lambda w: X(w, {"pid": r_(4242, 4243, X), "returncode": code, "poll": meth(code, [OSError]), "kill": nothing(ProcessLookupError, ProcessLookupError, PermissionError, OSError), **{n: maybe(closer) for n in ("stdin", "stdout", "stderr")}}) if w.rng.random() < .98 else None
stream = lambda w: X(w, {"close": nothing(OSError), "write": nothing(*BROKEN, OSError, TypeError), "drain": meth(ans(None, *BROKEN, OSError, CANCEL), BROKEN), "read": meth(ans(r_(b"out", b"", X), OSError, CANCEL), [RuntimeError]), "feed_data": nothing(ValueError), "feed_eof": nothing(ValueError), "set_exception": nothing(TypeError), "set_transport": nothing(RuntimeError)})
stream_or = lambda w: stream(w) if w.rng.random() < .7 else None
transport = lambda w: X(w, {"get_pipe_transport": meth(maybe(closer, .3), [RuntimeError]), "get_pid": meth(r_(4242, None, X), [RuntimeError]), "get_returncode": meth(code, [RuntimeError]), "_wait": meth(ans(r_(0, 1, -9), CANCEL, OSError), [RuntimeError]), "send_signal": nothing(ProcessLookupError, OSError), "terminate": nothing(ProcessLookupError), "kill": nothing(ProcessLookupError), "close": nothing(RuntimeError)}) if w.rng.random() < .98 else None
protocol = lambda w: X(w, {**{n: stream_or for n in ("stdin", "stdout", "stderr")}, **{n: X for n in ("connection_made", "pipe_connection_lost", "pipe_data_received", "process_exited")}, **{n: nothing(RuntimeError, OSError) for n in ("connection_lost", "pause_writing", "resume_writing")}}) if w.rng.random() < .98 else None
pair = lambda w: (transport(w), protocol(w)) if w.rng.random() < .96 else w.rng.choice([(), (1,), None, 5, (1, 2, 3)])
an_exc = lambda w: U.P.make(w.rng.choice([OSError, BrokenPipeError, ConnectionResetError, RuntimeError]), w.rng.choice(["", "m", "é"])) if w.rng.random() < .95 else some(w)
maybe_exc = maybe(an_exc)
limit = r_(65536, 65536, 10, 0, -1, None, X)
fd = r_(0, 1, 1, 2, 2, 3, True, False, None, X, "1", lambda w: flt(w, 1.0), -1)
fds = lambda w: (lambda d: (d.__dict__.update(gives={"append": nothing(MemoryError), "remove": nothing(ValueError)}), d)[1])(Fds(w))
given_bytes = r_(b"", b"x" * 7, bytearray(b"ab"), "text", None, None, 5, X, (1, 2), lambda w: known([1]))


class Fds(C.Dict):
    """The list _pipe_fds"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 0, 0, 1, 2), [TypeError])


Fds.__name__ = Fds.__qualname__ = "AnObject"
STREAMS = {**{n: stream_or for n in ("stdin", "stdout", "stderr")}, "_limit": limit, "_loop": loop, "_pipe_fds": fds, "_transport": transport, "_process_exited": r_(True, True, True, False, boolish), "_stdin_closed": fut, "connection_lost": nothing(RuntimeError), "_maybe_close_transport": nothing(RuntimeError)}
PROC = {**{n: stream_or for n in ("stdin", "stdout", "stderr")}, "_transport": transport, "_protocol": protocol, "_loop": loop, "pid": r_(4242, None, X, "é"), "_feed_stdin": meth(X, [RuntimeError]), "_read_stream": meth(X, [RuntimeError]), "_noop": meth(X, [RuntimeError]), "wait": meth(ans(r_(0, 1), CANCEL, OSError), [RuntimeError])}


def pipes(w):
    if w.rng.random() > .985:
        return w.rng.choice([None, 5])
    return Pipes(w, {"get": meth(maybe(pipe), [RuntimeError]), "values": meth(rows(maybe(pipe, .15 if w.op == "abpFinish" else .3), 0, 1, 2, 3, 3), [RuntimeError])}, pipe)


waiting = lambda w: known([(X(w), w.rng.choice([(), (1, X(w)), (None,)])) for _ in range(w.rng.randrange(3))]) if w.rng.random() < .7 else A.Rows(w, lambda w: w.rng.choice([(X(w), (1, "a")), (X(w), ()), (X(w), known([1])), (X(w), A.Rows(w, some)), (X(w), 5), (1,), None, (X(w), (), 1)]))
calls = lambda w: X(w, {"append": nothing(MemoryError)}) if w.op in ("abpCall",) else waiting(w)
waiters = lambda w: rows(fut, 0, 1, 2, 3)(w) if w.op == "abpExited" else X(w, {"add": nothing(TypeError), "discard": nothing(TypeError)}) if w.rng.random() < .8 else None
TRANS = {"_closed": no, "_proc": proc, "_pid": r_(4242, 4242, None, X), "_returncode": lambda w: w.rng.choice([0, 1, -9, 255, X(w)]) if w.rng.random() < (.8 if w.op == "abpFinish" else .25) else None, "_pipes": pipes, "_loop": lambda w: None if w.op == "abpClose" and w.rng.random() < .1 else loop(w), "_protocol": protocol,
         "_exit_waiters": waiters, "_pending_calls": lambda w: None if w.rng.random() < (.4 if w.op == "abpCall" else .05) else calls(w), "_finished": r_(*[False] * 9, True, boolish), "_extra": lambda w: Pipes(w) if w.rng.random() < .97 else None, "_start": nothing(OSError, OSError, ValueError, NotImplementedError, CANCEL), "close": nothing(RuntimeError, OSError),
         "_check_proc": nothing(ProcessLookupError), "send_signal": nothing(ProcessLookupError), "_call": X, "_try_finish": nothing(AssertionError), "_connect_pipes": meth(X, [RuntimeError]), "_call_connection_lost": X}
OWNER = lambda w: X(w, {"_pipe_connection_lost": X, "_pipe_data_received": X, "_protocol": protocol}) if w.rng.random() < .97 else None
PIPE = {"proc": OWNER, "fd": r_(0, 1, 2, X), "pipe": some, "disconnected": no}
SP, PR, TR, WP, RP = P.SubprocessStreamProtocol, P.Process, BS.BaseSubprocessTransport, BS.WriteSubprocessPipeProto, BS.ReadSubprocessPipeProto
OF_SP, OF_PR, OF_TR, OF_WP, OF_RP = self_of(SP, STREAMS), self_of(PR, PROC), self_of(TR, TRANS), self_of(WP, PIPE), self_of(RP, PIPE)


def out(w):
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))

    def isinstance_(v, c):
        return w.call("isinstance", (v, c), {}, lambda w: w.rng.choice([True, False, X(w)]) if isinstance(v, U.P.Obj) else isinstance(v, c), [])
    log = lambda n: fn("logger." + n, None, [OSError])
    logger = NS(debug=log("debug"), info=log("info"), warning=log("warning"))
    streams = NS(StreamReader=fn("streams.StreamReader", stream, [ValueError]), StreamWriter=fn("streams.StreamWriter", stream, [AssertionError]))
    collections = NS(deque=fn("collections.deque", X, []))
    warn = fn("warnings.warn", None, [ResourceWarning])
    return V.Both(B.out(w), Patch((ST, "events", NS(get_event_loop=fn("events.get_event_loop", loop))), (ST, "collections", collections), (P, "streams", streams), (P, "logger", logger), (P, "events", NS(get_running_loop=fn("events.get_running_loop", loop))),
                                  (P, "tasks", NS(gather=fn("tasks.gather", ans(lambda w: (None, b"out", w.rng.choice([b"err", None])) if w.rng.random() < .95 else w.rng.choice([(), (1, 2), None, (1, 2, 3, 4)]), CANCEL, OSError)))), (P, "SubprocessStreamProtocol", fn("SubprocessStreamProtocol", X)), (P, "Process", fn("Process", X, [AttributeError])),
                                  (BS, "logger", logger), (BS, "collections", collections), (BS, "set", fn("set", X, [])), (BS, "isinstance", isinstance_), (BS, "os", NS(kill=fn("os.kill", None, [ProcessLookupError, ProcessLookupError, PermissionError]))), (BS, "warnings", NS(warn=warn)),
                                  (BS, "WriteSubprocessPipeProto", fn("WriteSubprocessPipeProto", X)), (BS, "ReadSubprocessPipeProto", fn("ReadSubprocessPipeProto", X))))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


def co(f):
    return lambda o, b, *a, **k: finished(f(o, *a, **k), b)


is_awaited = r_(*[True] * 30, False)
SURE = lambda w: stream(w) if w.rng.random() < .97 else None
pr_streams = {"self_": self_of(PR, {**PROC, **{n: SURE for n in ("stdin", "stdout", "stderr")}})}
sp, pr, tr, wp, rp = [{"self_": f} for f in (OF_SP, OF_PR, OF_TR, OF_WP, OF_RP)]
add("spcInit", SP.__init__, limit, maybe(loop, .2), **sp)
add("spcRepr", SP.__repr__, **sp, weight=2)
add("spcMade", SP.connection_made, transport, **sp, weight=3)
add("spcData", SP.pipe_data_received, fd, given_bytes, **sp, weight=2)
add("spcLost", SP.pipe_connection_lost, fd, maybe_exc, **sp, weight=4)
add("spcExited", SP.process_exited, **sp, weight=.5)
add("spcMaybe", SP._maybe_close_transport, **sp, weight=2)
add("spcInit2", PR.__init__, transport, protocol, loop, **pr)
add("spcShow", PR.__repr__, **pr)
add("spcCode", PR.returncode.fget, **pr, weight=.5)
add("spcWait", co(PR.wait), is_awaited, **pr)
add("spcSignal", PR.send_signal, r_(2, 15, 9, None, X, signal.SIGINT), **pr, weight=.5)
add("spcTerm", PR.terminate, **pr, weight=.5)
add("spcKill", PR.kill, **pr, weight=.5)
add("spcFeed", co(PR._feed_stdin), is_awaited, given_bytes, **pr_streams, weight=5)
add("spcNoop", co(PR._noop), is_awaited, **pr, weight=.5)
add("spcRead", co(PR._read_stream), is_awaited, r_(*[1, 2] * 7, 0, True, None, X, lambda w: flt(w, 2.0)), **pr_streams, weight=4)
add("spcComm", co(PR.communicate), is_awaited, **pr, weight=4, **opt(input=given_bytes))


def waiter_op(w):
    """The stream is self.stdin itself, or another one."""
    w.op, w.pool = "spcWaiter", None
    w.bad = w.rng.choice([0, 0, .05])
    s, t = stream(w), stream(w)
    o = self_of(SP, {**STREAMS, "stdin": r_(None, lambda w: s, lambda w: s, lambda w: t)})(w)
    a = w.rng.choice([s, s, s, t, None])

    def run():
        with out(w):
            return SP._get_close_waiter(o, a)
    return F.Left([o, a]), None, [], run, []


option = r_(None, -1, -2, -3, X, 5)
more = lambda w: known({k: some(w) for k in ("cwd", "env", "é", "start_new_session") if w.rng.random() < .25})
CHILD = opt(stdin=option, stdout=option, stderr=option, limit=limit)
KEYS = ("stdin", "stdout", "stderr", "limit")
free = {"self_": None}
add("spcShell", lambda b, c, kw, *a, **k: finished(P.create_subprocess_shell(c, *a, **k, **kw), b), is_awaited, r_("ls", b"ls", X, None), more, **free, weight=3, **CHILD)
add("spcExec", lambda b, p, args, kw, *a, **k: finished(P.create_subprocess_exec(p, *args, **dict(zip(KEYS, a)), **k, **kw), b), is_awaited, r_("ls", b"ls", X, None), lambda w: tuple(some(w) for _ in range(w.rng.randrange(4))), more, **free, weight=3, **CHILD)


def factory(l, o):
    """The function that create_subprocess_exec() gives to the loop, called"""
    got = []
    real = P.events
    P.events = NS(get_running_loop=lambda: NS(subprocess_exec=lambda f, *a, **k: got.append(f)))
    try:
        c = P.create_subprocess_exec("x", limit=l)
        try:
            c.send(None)
        except TypeError:
            pass
    finally:
        P.events = real
    f = got[0]
    f.__closure__[f.__code__.co_freevars.index("loop")].cell_contents = o
    return f()


add("spcMake", factory, limit, loop, **free, weight=.5)

ARGS = [loop, protocol, r_("ls -l", b"ls", X, None, (), lambda w: known(["ls", "-l"]), lambda w: ("ls", "é"), lambda w: known([b"a", 1]), 5), r_(True, False, None), *[r_(-1, -1, None, -2, 5, X, True, lambda w: flt(w, -1.0))] * 3, r_(0, -1, 100, None)]
extra = r_(None, None, lambda w: Pipes(w), lambda w: known({"a": 1}), 5)
start_more = lambda w: known({k: some(w) for k in ("cwd", "env", "é") if w.rng.random() < .3})
add("abpInit", lambda o, *a, **k: TR.__init__(o, *a[:8], *a[9:], **a[8], **k), *ARGS, start_more, **tr, weight=8, **opt(waiter=maybe(fut), extra=extra))
add("abpRepr", TR.__repr__, **tr, weight=4)
add("abpStart", lambda o, *a: TR._start(o, *a[:6], **a[6]), *ARGS[2:], start_more, **tr, weight=.5)
add("abpSetProto", TR.set_protocol, some, **tr, weight=.5)
for n, f in ("_protocol", TR.get_protocol), ("_closed", TR.is_closing), ("_pid", TR.get_pid), ("_returncode", TR.get_returncode):
    add("abpField" + n, f, **tr, weight=.5)
add("abpClose", TR.close, **tr, weight=8)


def deleted(o, *a, **k):
    """The default of _warn was bound when the module was read; here the stand-in is in its place."""
    assert TR.__del__.__defaults__ == (REAL_WARN,)
    TR.__del__.__defaults__ = (BS.warnings.warn,)
    try:
        return TR.__del__(o, *a, **k)
    finally:
        TR.__del__.__defaults__ = (REAL_WARN,)


add("abpDel", deleted, **tr, weight=2, **opt(_warn=lambda w: X(w) if w.rng.random() < .95 else None))
add("abpPipeT", TR.get_pipe_transport, fd, **tr, weight=2)
add("abpCheck", TR._check_proc, **tr, weight=.5)
add("abpSignal", TR.send_signal, r_(2, 15, 9, None, X, signal.SIGINT), **tr, weight=3)
add("abpTerm", TR.terminate, **tr, weight=.5)
add("abpKill", TR.kill, **tr, weight=.5)
add("abpPipes", co(TR._connect_pipes), is_awaited, maybe(fut, .2), **tr, weight=14)
add("abpCall", lambda o, c, a: TR._call(o, c, *a), X, lambda w: tuple(some(w) for _ in range(w.rng.randrange(3))), **tr, weight=2)
add("abpLost", TR._pipe_connection_lost, r_(0, 1, 2), maybe_exc, **tr)
add("abpData", TR._pipe_data_received, r_(1, 2), given_bytes, **tr)
add("abpExited", TR._process_exited, r_(0, 1, -9, 255, X, None), **tr, weight=8)
add("abpWait", co(TR._wait), is_awaited, **tr, weight=4)
add("abpFinish", TR._try_finish, **tr, weight=6)
add("abpGone", TR._call_connection_lost, maybe_exc, **tr)


def proto_of(o, k):
    """The function that _connect_pipes() gives to the loop for the pipe k, called: a real run with stand-ins finds it."""
    got = []

    async def connect(f, p):
        got.append(f)
        return None, None
    lo = NS(connect_write_pipe=connect, connect_read_pipe=connect, call_soon=lambda *a: None)
    me = NS(_proc=NS(stdin=5 if k == 0 else None, stdout=5 if k == 1 else None, stderr=5 if k == 2 else None), _loop=lo, _pipes={}, _pending_calls=[], _protocol=NS(connection_made=None))
    finished(TR._connect_pipes(me, None), True)
    f = got[0]
    f.__closure__[f.__code__.co_freevars.index("self")].cell_contents = o
    return f()


def proto_case(w):
    k = w.rng.randrange(3)
    w.op, w.pool, w.bad = "abpProto", None, w.rng.choice([0, .1])
    o = X(w)

    def run():
        with out(w):
            return proto_of(o, k)
    return F.Left(["WriteSubprocessPipeProto" if k == 0 else "ReadSubprocessPipeProto", o, k]), None, [], run, []


add("awpInit", WP.__init__, OWNER, r_(0, 1, 2), **wp, weight=.5)
add("awpMade", WP.connection_made, some, **wp, weight=.5)
add("awpRepr", WP.__repr__, **wp)
add("awpLost", WP.connection_lost, maybe_exc, **wp)
add("awpPause", WP.pause_writing, **wp, weight=.5)
add("awpResume", WP.resume_writing, **wp, weight=.5)
add("awpData", RP.data_received, given_bytes, **rp, weight=.5)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f, k in ("spcWaiter", waiter_op, .5), ("abpProto", proto_case, .5):
    U.OPS[n], U.WEIGHTS[n] = f, k
for n, f in list(U.OPS.items()):       # the name of the case is there before self is made
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), f(w))[1])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
