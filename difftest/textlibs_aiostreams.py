"""Differential test of Lib/asyncio/streams.py.

    python3 difftest/textlibs_aiostreams.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioevents.py. The loop, the transports, the futures and the protocols write down what is asked of them; there is no event loop, no socket and no server. While a future is awaited, the attributes of the reader change as the callbacks of a protocol would change them.
"""

import asyncio.streams as M
import random
import sys
import types

import common
import textlibs_aioevents as E
from textlibs_aioevents import A, Aw, BAD, C, EXIT, F, T, U, X, awaitable, boolish, finished, flt, known, meth, r_, some
from textlibs_mpprocess import NS, Named, Patch, Text

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"pause_reading": .5, "await": .2}
R = M.StreamReader
T.VALUES[R] = lambda x: {"m": "self"}


class Broken(ConnectionResetError):
    """An exception whose repr() is asked"""
    __repr__ = lambda self: self.w.call("repr", (self,), {}, r_("Broken('m')", "é"), [ValueError])


def broken(w):
    e = Broken("lost")
    e.w = w
    return e


T.VALUES[Broken] = lambda x: [[k.__name__ for k in type(x).__mro__], str(x)]


def an_exception(w):
    return w.rng.choice([ConnectionResetError, ConnectionResetError, OSError, ValueError, RuntimeError, StopIteration, KeyboardInterrupt, TimeoutError, EOFError])(w.rng.choice(["", "m", "é"]))


def bytes_(w, most=7):
    return bytes(w.rng.choices(b"aaabbb\n\n\r\xff", k=w.rng.randrange(most)))


class Wait(Aw):
    """A future of the reader: while it is awaited, somebody feeds the reader."""

    def __await__(self):
        w, o = self.w, self.w.reader
        try:
            return (yield from super().__await__())
        finally:
            r = w.rng
            w.waits += 1
            new = []
            if r.random() < .85:
                new.append(("_buffer", bytearray((bytes(o.__dict__.get("_buffer", b"")) if r.random() < .93 else b"") + bytes_(w))))
            if r.random() < .25 or w.waits > 12:
                new.append(("_eof", True))
            if r.random() < .03:
                new.append(("_exception", an_exception(w)))
            if r.random() < .1:
                new.append(("_paused", r.random() < .5))
            for n, v in new:
                setattr(o, n, v)
                w.script[-1][2].append(["self." + n, U.val(v)])


Wait.__name__ = Wait.__qualname__ = "AnObject"
waiter = lambda w: Wait(w, {"cancelled": meth(boolish, [ValueError]), "set_result": meth(some, EXIT), "set_exception": meth(some, EXIT)}) if w.rng.random() < .97 else w.rng.choice([5, "a"])
future = lambda w: waiter(w) if w.rng.random() < .97 else w.rng.choice([5, "a", (), known([1]), flt(w, 1.0)])
transport = lambda w: X(w, {"pause_reading": meth(some, [NotImplementedError, NotImplementedError, RuntimeError]), "resume_reading": meth(some, EXIT)})
loop = lambda w: X(w, {"get_debug": meth(r_(True, False, False, boolish), [NotImplementedError]), "create_future": meth(future, [RuntimeError])})
size = r_(1, 2, 3, 3, 4, 5, 8, 65536, lambda w: flt(w, w.rng.choice([2.5, 4.0, 65536.0, float("inf"), float("nan")])))
limit = lambda w: size(w) if w.rng.random() < .9 else IntLike(w, w.rng.choice([1, 2, 3, 5])) if w.op == "asrRead" else A.Size(w)
STATE = {"_limit": limit, "_loop": loop, "_buffer": lambda w: bytearray(bytes_(w, 12)), "_eof": r_(*[False] * 8, True, boolish), "_waiter": lambda w: None if w.rng.random() < (.4 if w.op in TOLD else .97) else waiter(w),
         "_exception": lambda w: None if w.rng.random() < .93 else broken(w) if w.op == "asrRepr" else w.rng.choice([an_exception, an_exception, an_exception, an_exception, some])(w), "_transport": lambda w: transport(w) if w.rng.random() < (.4 if w.op == "asrSetTransport" else .85) else None, "_paused": r_(False, False, True, boolish)}
TOLD = ("asrSetException", "asrWakeup", "asrFeedEof", "asrFeedData", "asrRepr")
FIELDS = [*STATE, "_source_traceback"]


def reader(w, gives={}):
    o = w.reader = R.__new__(R)
    w.waits = 0
    o.__dict__.update({n: g(w) for n, g in STATE.items() if w.rng.random() < .997})
    return o


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    return Patch((M, "events", NS(get_event_loop=fn("events.get_event_loop", loop), get_running_loop=fn("events.get_running_loop", loop))), (M, "sys", NS(_getframe=fn("sys._getframe", X, [ValueError]))),
                 (M, "format_helpers", NS(extract_stack=fn("format_helpers.extract_stack"))))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op on a reader whose attributes are given before, may change with each call, and are looked at behind"""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": reader, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        w.op = name
        fixed, holder, names, run, *_ = made(w)
        o = fixed[0]
        if w.rng.random() < .3:
            w.sets = [(o, "self.", [lambda w, n=n: (n, STATE[n](w)) for n in STATE])]
        return fixed, holder, names, run, [["self." + n, U.val(v)] for n, v in vars(o).items()], [("self.", o, n) for n in FIELDS if n != "_source_traceback" or name == "asrInit"]
    F.OPS[name] = run_op


opt = lambda **k: {"left": tuple(k), "some": k}


def ended(c, awaited):
    """What a read ends with; the two exceptions of asyncio have attributes."""
    try:
        return finished(c, awaited)
    except M.exceptions.IncompleteReadError as e:
        assert type(e) is M.exceptions.IncompleteReadError and type(e.partial) is bytes
        return "IncompleteReadError", str(e), e.partial, e.expected
    except M.exceptions.LimitOverrunError as e:
        assert type(e) is M.exceptions.LimitOverrunError
        return "LimitOverrunError", str(e), e.consumed


truly = r_(*[True] * 12, False)


class IntLike(A.Size):
    """A number like those of numpy: a whole number in an object that is no int; it answers as the number does."""

    def __init__(self, w, n):
        super().__init__(w)
        self.__dict__["number"] = n
    __index__ = lambda self: quiet(self.w, lambda: self.w.call("__index__", (self,), {}, self.__dict__["number"], [TypeError]))


for n_, k_ in (("__eq__", "=="), ("__lt__", "<"), ("__gt__", ">"), ("__le__", "<="), ("__ge__", ">=")):
    setattr(IntLike, n_, (lambda n, k: lambda self, o: quiet(self.w, lambda: self.w.call(k, (self, o), {}, getattr(int, n)(self.__dict__["number"], o), [TypeError])))(n_, k_))
IntLike.__hash__ = object.__hash__
IntLike.__name__ = IntLike.__qualname__ = "AnObject"


def int_like(w):
    return IntLike(w, w.rng.choice([1, 1, 2, 3, 4, 6, 9, 0, -1]))


def filled(self, flags):
    """The bytes of an object with a buffer; outside of the function that is tested nobody asks for them."""
    if sys._getframe(1).f_code.co_filename != M.__file__:
        raise TypeError
    return memoryview(quiet(self.w, lambda: self.w.call("buffer", (self,), {}, lambda w: bytes_(w, 12), [TypeError, BufferError, KeyboardInterrupt, StopIteration])))


def quiet(w, f):
    """What data is asked for leaves the buffer of the reader alone, a limit of the entry."""
    old, w.sets = w.sets, [(o, p, [g for g in l if g.__defaults__ != ("_buffer",)]) for o, p, l in w.sets]
    try:
        return f()
    finally:
        w.sets = old


class Member(A.Row):
    """An iterator of numbers"""
    __next__ = lambda self: quiet(self.w, super().__next__)


class Seq(A.Rows):
    """An iterable of numbers, as an array.array or a deque is"""
    __bool__ = lambda self: self.w.call("bool", (self,), {}, r_(*[True] * 9, False))

    def __iter__(self):
        def it(w):
            i = Member(w)
            i.__dict__["members"] = [self.__dict__["make"]] * w.rng.randrange(5)
            return i
        return quiet(self.w, lambda: self.w.call("iter", (self,), {}, it, [TypeError, ValueError, StopIteration]))


Member.__name__ = Member.__qualname__ = "AnObject"
NAMES = ["memoryview", "array.array", "Data", "é" * 60, "a" + "é" * 50, "x" * 100, "y" * 101]


def type_name(w):
    """The name of the type of the objects of one case that are data"""
    if "buf" not in w.__dict__:
        n = w.rng.choice(NAMES)
        w.buf = type(n, (X,), {"__buffer__": filled, "__bool__": Seq.__bool__})
        w.seq = type(n, (Seq,), {})
    return w.buf.__name__


byte = r_(*[97, 98, 10, 0, 255] * 5, True, 256, -1, 10 ** 5000, -10 ** 5000, None, "a", "", b"a", lambda w: flt(w, 1.5), (), lambda w: known([1]), int_like, int_like, int_like, lambda w: IntLike(w, w.rng.choice([255, 256, 10 ** 30])))
some_bytes = lambda w: [byte(w) if w.rng.random() < .3 else w.rng.choice(b"ab\n\xff") for _ in range(w.rng.randrange(6))]


def data(w):
    type_name(w)
    if w.rng.random() < .5:
        return bytes_(w, 12)
    if w.rng.random() < .3:
        return w.rng.choice([bytearray(b"ab"), bytearray(), "", "ab", 0, 5, True, None, (), known([]), known({}), flt(w, 0.0), flt(w, 1.5)])
    seq = lambda: w.seq(w, lambda w: byte(w) if w.rng.random() < .2 else w.rng.choice([1, 2, 10, 255]))
    return w.rng.choice([w.buf, w.buf, w.buf, *[lambda w: seq()] * 3, *[lambda w: known(some_bytes(w))] * 2, lambda w: tuple(some_bytes(w)), lambda w: known({byte_key(w): some(w) for _ in range(w.rng.randrange(4))})])(w)


def data_(w):
    w.data_ = data(w)
    return w.data_


byte_key = r_(1, 2, 97, 255, 256, True, None, "a", (1,), b"k")
sep = r_(b"\n", b"a", b"b", b"ab", b"\r\n", b"ba", b"abb", b"\xff\n", bytearray(b"ab"), b"bbb")
odd_sep = r_(b"", (), (b"", b"a"), "ab", "", 5, None, lambda w: known([b"a"]), lambda w: known([]), ("a", b"b"), (b"abc", "a"), ("abc", b"a"), (b"a", 5), (b"a", None, ""), lambda w: flt(w, 1.0), True, lambda w: known({}), lambda w: (b"a", known({b"b": 1})), (b"a", (b"b",)))
seps = lambda w: odd_sep(w) if w.rng.random() < .12 else sep(w) if w.rng.random() < .5 else tuple(sep(w) for _ in range(w.rng.choice([1, 2, 2, 3, 4])))
count = r_(-1, -1, 0, 1, 2, 3, 4, 5, 9, 100, True, False, -7, 10 ** 5000, lambda w: flt(w, w.rng.choice([0.0, 2.0, 1.5, -1.0, 100.0, float("nan"), float("inf")])), None, "a", b"a", (), (1,), lambda w: known([1]), lambda w: known({}), int_like, int_like, int_like, int_like, int_like)
number = lambda w: w.rng.choice([1, 2, 3, 4, 5, 6, 7, 9]) if w.rng.random() < .7 else count(w)
fun("asrInit", R.__init__, weight=3, **opt(limit=lambda w: limit(w) if w.rng.random() < .7 else w.rng.choice([0, -1, None, "a", True, False, flt(w, 0.0), flt(w, -1.5), 10 ** 5000]), loop=lambda w: loop(w) if w.rng.random() < .8 else None))
fun("asrRepr", R.__repr__, weight=6)
fun("asrException", R.exception, weight=.5)
fun("asrSetException", R.set_exception, lambda w: an_exception(w) if w.rng.random() < .8 else some(w), weight=3)
fun("asrWakeup", R._wakeup_waiter, weight=2)
fun("asrSetTransport", R.set_transport, transport)
fun("asrReplaceTransport", R._replace_transport, transport)
fun("asrResume", R._maybe_resume_transport, weight=3)
fun("asrFeedEof", R.feed_eof, weight=2)
fun("asrAtEof", R.at_eof, weight=2)
fun("asrFeedData", lambda o, d, n, b: R.feed_data(o, d), data_, type_name, lambda w: type(w.data_) is w.buf, weight=16)
fun("asrWait", lambda o, n, b: finished(R._wait_for_data(o, n), b), r_("read", "readuntil", "é", None, 5, X, Text("f")), truly, weight=4)
fun("asrReadline", lambda o, b: ended(R.readline(o), b), truly, weight=12)
fun("asrReaduntil", lambda o, b, *a, **k: ended(R.readuntil(o, *a, **k), b), truly, weight=18, **opt(separator=seps))
fun("asrRead", lambda o, b, *a, **k: ended(R.read(o, *a, **k), b), truly, weight=14, **opt(n=number))
fun("asrReadexactly", lambda o, n, b: ended(R.readexactly(o, n), b), number, truly, weight=12)
fun("asrAiter", R.__aiter__, weight=.3)
fun("asrAnext", lambda o, b: ended(R.__anext__(o), b), truly, weight=7)


# ---- the openers, FlowControlMixin, StreamReaderProtocol and StreamWriter: self is an object that is asked
W, P, FL = M.StreamWriter, M.StreamReaderProtocol, M.FlowControlMixin


def held(f):
    """A function that a body of the module made, with what it holds on to"""
    assert f.__module__ == M.__name__ and f.__closure__
    return [{"m": f.__name__}, *[U.val(c.cell_contents) for n, c in sorted(zip(f.__code__.co_freevars, f.__closure__))]]


T.VALUES[types.FunctionType] = held


def inner(f, name, **cells):
    """The function that the body of f makes, with other things to hold on to"""
    code = next(c for c in f.__code__.co_consts if isinstance(c, types.CodeType) and c.co_name == name)
    assert sorted(code.co_freevars) == sorted(cells)
    return types.FunctionType(code, M.__dict__, name, None, tuple(types.CellType(cells[n]) for n in code.co_freevars))


class NoDel:
    """self.__class__ in a body is asked too; a __del__ is called by the test only."""

    def __del__(self):
        pass

    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


class SelfF(NoDel, A.Me, FL):
    pass


class SelfP(NoDel, A.Me, P):
    pass


class SelfW(NoDel, A.Me, W):
    pass


class Gives(Aw):
    """What is awaited and gives something of its own"""

    def __await__(self):
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        try:
            return self.w.call("await", (self,), {}, self.__dict__["ret"], [OSError, ConnectionRefusedError, TimeoutError, E.M.format_helpers.sys.modules["asyncio"].CancelledError])
        finally:
            U.P.EXC[:] = old
        yield


for c in (SelfF, SelfP, SelfW, Gives):
    c.__name__ = c.__qualname__ = "AnObject"


def giving(ret):
    def make(w):
        if w.rng.random() < .03:
            return w.rng.choice([None, 5, "a", ()])
        a = Gives(w)
        a.__dict__["ret"] = ret
        return a
    return make


def waiters(w):
    q = A.Rows(w, lambda w: X(w, {"done": meth(boolish, [ValueError]), "set_result": meth(some, EXIT), "set_exception": meth(some, EXIT)}))
    q.__dict__["gives"] = {"append": meth(None, [TypeError]), "remove": meth(None, [ValueError, StopIteration])}
    return q


excs = lambda w: None if w.rng.random() < .5 else an_exception(w) if w.rng.random() < .9 else some(w)
loop2 = lambda w: X(w, {"get_debug": meth(boolish, [NotImplementedError]), "create_future": meth(future2, [RuntimeError]), "call_exception_handler": meth(some, EXIT), "create_task": meth(task, [TypeError]), "is_closed": meth(boolish, [NotImplementedError]), "start_tls": meth(giving(X), [TypeError]),
      **{n: meth(giving(pair), BAD) for n in ("create_connection", "create_unix_connection")}, **{n: meth(giving(some), BAD) for n in ("create_server", "create_unix_server")}})
pair = lambda w: (X(w), X(w)) if w.rng.random() < .9 else w.rng.choice([(X(w),), (1, 2, 3), None, 5, "ab", "a", A.Rows(w, some), A.Rows(w, some), known([1, 2]), (None, None)])
future2 = lambda w: Aw(w, {"done": meth(boolish, [ValueError]), "cancelled": meth(boolish, [ValueError]), "exception": meth(excs, EXIT), "set_result": meth(some, EXIT), "set_exception": meth(some, EXIT)})
task = lambda w: X(w, {"cancelled": meth(r_(False, False, False, True, boolish), [ValueError]), "exception": meth(excs, EXIT), "add_done_callback": meth(None, [RuntimeError])})
trans2 = lambda w: X(w, {"get_extra_info": meth(r_(None, None, X, "a", 0), EXIT), "abort": meth(some, EXIT), "close": meth(some, EXIT), "is_closing": meth(r_(True, False, False, boolish), EXIT), **{n: meth(some, EXIT) for n in ("write", "writelines", "write_eof", "can_write_eof")}})
read2 = lambda w: None if w.rng.random() < .2 else X(w, {**{n: meth(some, EXIT) for n in ("feed_eof", "set_exception", "feed_data", "set_transport", "_replace_transport")}, "exception": meth(lambda w: None if w.rng.random() < .75 else excs(w), EXIT), "_source_traceback": r_(None, X)})
proto2 = lambda w: X(w, {"_get_close_waiter": meth(awaitable, EXIT), "_drain_helper": meth(awaitable, EXIT), "_client_connected_cb": r_(None, X, 0), "_replace_transport": meth(some, EXIT)})
flag = r_(True, False, False, True, boolish)
klass = lambda w: X(w, {"__name__": r_(*["StreamWriter", "MyWriter", "é"] * 4, Text("H"), None)})
GIVES = {"_loop": loop2, "_paused": flag, "_drain_waiters": waiters, "_connection_lost": r_(False, False, False, True, boolish), "_stream_reader_wr": lambda w: meth(r_(None, X), EXIT)(w) if w.rng.random() < .8 else None, "_stream_reader": read2, "_over_ssl": flag, "_closed": future2, "_task": task, "_transport": trans2,
         "_reject_connection": r_(*[False] * 6, True, boolish), "_source_traceback": r_(None, None, X, (), "a"), "_client_connected_cb": lambda w: None if w.rng.random() < .25 else meth(some, EXIT)(w), "_strong_reader": None, "_reader": read2, "_protocol": proto2, "_complete_fut": future2, "__class__": klass,
         "drain": meth(awaitable, EXIT), "close": meth(some, EXIT)}


def out2(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    more = [(M, "StreamWriter", fn("StreamWriter", X))] if w.op.startswith("aso") or w.op == "aspMade" else []
    if w.op.startswith("aso"):
        more += [(M, n, fn(n, X, [ValueError, TypeError])) for n in ("StreamReader", "StreamReaderProtocol")]
    if w.op == "aswDel":
        more += [(W.__del__, "__defaults__", (Named(w, "warnings", {"warn": meth(None, [ResourceWarning])}),))]
    return Patch((M, "events", NS(get_event_loop=fn("events.get_event_loop", loop2), get_running_loop=fn("events.get_running_loop", loop2, [RuntimeError]))), (M, "logger", NS(debug=fn("logger.debug", None))), (M, "collections", NS(deque=fn("collections.deque", waiters))),
                 (M, "weakref", NS(ref=fn("weakref.ref", X, [TypeError]))), (M, "coroutines", NS(iscoroutine=fn("coroutines.iscoroutine", r_(True, True, False, boolish)))), (M, "isinstance", fn("isinstance", r_(*[True] * 9, False, boolish))), (M, "sleep", fn("sleep", awaitable)), *more)


def fun2(name, f, *fixed, **k):
    def outside(w):
        w.op = name
        return out2(w)
    F.op(name, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .03, .1), **k})


of = lambda cls: lambda w, gives={}: cls(w, GIVES)
Fl, Pr, Wr = of(SelfF), of(SelfP), of(SelfW)
fun2("asfInit", FL.__init__, self_=Fl, weight=2, **opt(loop=lambda w: loop2(w) if w.rng.random() < .8 else None))
fun2("asfPause", FL.pause_writing, self_=Fl, weight=2)
fun2("asfResume", FL.resume_writing, self_=Fl, weight=5)
fun2("asfLost", FL.connection_lost, excs, self_=Fl, weight=5)
fun2("asfDrain", lambda o, b: finished(FL._drain_helper(o), b), truly, self_=Fl, weight=6)
fun2("asfWaiter", FL._get_close_waiter, some, self_=Fl, weight=.4)
fun2("aspInit", P.__init__, read2, self_=Pr, weight=5, **opt(client_connected_cb=lambda w: X(w) if w.rng.random() < .8 else None, loop=lambda w: loop2(w) if w.rng.random() < .8 else None))
fun2("aspReader", P._stream_reader.fget, self_=Pr)
fun2("aspReplace", P._replace_transport, trans2, self_=Pr, weight=2)
fun2("aspMade", P.connection_made, trans2, self_=Pr, weight=14)
fun2("aspCallback", lambda o, t, k: inner(P.connection_made, "callback", self=o, transport=t)(k), trans2, task, self_=Pr, weight=3)
fun2("aspLost", P.connection_lost, excs, self_=Pr, weight=9)
fun2("aspData", P.data_received, some, self_=Pr)
fun2("aspEof", P.eof_received, self_=Pr)
fun2("aspWaiter", P._get_close_waiter, some, self_=Pr, weight=.4)
fun2("aspDel", P.__del__, self_=Pr, weight=2)
fun2("aswInit", W.__init__, trans2, proto2, read2, loop2, self_=Wr, weight=3)
fun2("aswRepr", W.__repr__, self_=Wr, weight=3)
fun2("aswTransport", W.transport.fget, self_=Wr, weight=.4)
fun2("aswWrite", W.write, some, self_=Wr, weight=.7)
fun2("aswWritelines", W.writelines, some, self_=Wr, weight=.7)
for n, f in dict(aswWriteEof=W.write_eof, aswCanWriteEof=W.can_write_eof, aswClose=W.close, aswIsClosing=W.is_closing).items():
    fun2(n, f, self_=Wr, weight=.7)
fun2("aswExtra", W.get_extra_info, r_("peername", "socket", None, 5), self_=Wr, **opt(default=some))
fun2("aswWaitClosed", lambda o, b: finished(W.wait_closed(o), b), truly, self_=Wr, weight=2)
fun2("aswDrain", lambda o, b: finished(W.drain(o), b), truly, self_=Wr, weight=6)
fun2("aswDel", W.__del__, self_=Wr, weight=4, **opt(warnings=lambda w: X(w, {"warn": meth(None, [ResourceWarning])})))
kwds = lambda w: known({n: some(w) for n in w.rng.sample(["ssl", "family", "sock", "é", "server_hostname"], w.rng.randrange(3))})
place = dict(host=some, port=some, limit=r_(1, 65536, 5, None, X))


def by_name(f, fixed, *names):
    """names are the arguments that may be left out; those of KEYWORD are given by name only, the others also by place."""
    def call(*a, **k):
        *first, b = a[:fixed]
        more = {}
        if f in OPENERS:
            *first, more = first
        k = {**dict(zip(names, a[fixed:])), **k}
        for n in names:
            if n not in k or n in KEYWORD or not RNG.random() < .7:
                break
            first.append(k.pop(n))
        return finished(f(*first, **k, **more), b)
    return call


RNG = random.Random(1)
KEYWORD = {"limit", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"}
OPENERS = [M.open_connection, M.open_unix_connection, M.start_server, M.start_unix_server]
fun2("aswStartTls", by_name(W.start_tls, 3, "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"), some, truly, self_=Wr, weight=5, **opt(server_hostname=some, ssl_handshake_timeout=some, ssl_shutdown_timeout=some))
fun2("asoOpen", by_name(M.open_connection, 2, "host", "port", "limit"), kwds, truly, weight=5, **opt(**place))
unix = {"path": some, "limit": place["limit"]}
fun2("asoOpenUnix", by_name(M.open_unix_connection, 2, "path", "limit"), kwds, truly, weight=4, **opt(**unix))
fun2("asoLambda", lambda p: inner(M.open_connection, "<lambda>", protocol=p)(), some, weight=.3)
fun2("asoStart", by_name(M.start_server, 3, "host", "port", "limit"), some, kwds, truly, weight=3, **opt(**place))
fun2("asoStartUnix", by_name(M.start_unix_server, 3, "path", "limit"), some, kwds, truly, weight=3, **opt(**unix))
fun2("asoFactory", lambda c, m, l: inner(M.start_server, "factory", client_connected_cb=c, limit=m, loop=l)(), some, some, loop2, weight=1)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
