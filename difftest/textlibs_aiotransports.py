"""Differential test of Lib/asyncio/transports.py.

    python3 difftest/textlibs_aiotransports.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpsync.py. self, the loop, the protocol and the objects among the arguments write down what is asked of them; there is no event loop and no socket.
"""

import asyncio.transports as M
import sys

import common
import textlibs_mpprocess as S
from textlibs_mpprocess import BAD, C, F, Me, Num, T, Text, U, X, boolish, flt, known, meth, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"pause_writing": .4, "resume_writing": .4}
U.ERR += [NotImplementedError]
C.World.aimed = .4
for l in (U.P.EXC, U.ERR):
    l[:] = [e for e in l if not issubclass(e, SystemExit)]
one_nan = lambda x: x if x == x else float("nan")       # the sign of the nan of inf // 4 is that of the machine
F.Flt.__rmul__ = lambda self, o: flt(self.w, float.__rmul__(self, o))
F.Flt.__floordiv__ = lambda self, o: flt(self.w, one_nan(float.__floordiv__(self, o)))


class Self(Me, M._FlowControlMixin):
    """self, also for super()"""


class Row(C.It):
    """An iterator whose length is not asked, a limit of the entries"""
    __len__ = None


class Rows(C.Each):
    """An iterable: each member is asked for"""

    def __iter__(self):
        def it(w):
            i = Row(w)
            i.__dict__["members"] = [self.__dict__["make"]] * w.rng.randrange(5)
            return i
        return self.w.call("iter", (self,), {}, it, [TypeError, ValueError, StopIteration])


class Size(Num):
    """A size that is an object"""
    __rmul__ = lambda self, o: self.w.call("*", (o, self), {}, size, [TypeError])
    __floordiv__ = lambda self, o: self.w.call("//", (self, o), {}, size, [TypeError])


Self.__name__ = Self.__qualname__ = Row.__name__ = Row.__qualname__ = Rows.__name__ = Rows.__qualname__ = Size.__name__ = Size.__qualname__ = "AnObject"
EXIT = [*BAD, SystemExit, StopIteration, NotImplementedError]
size = r_(0, 1, 5, 100, 1024, 16384, 65535, 65536, 65537, 262144, 2 ** 64, 10 ** 5000, -1, -4, -10 ** 5000, 3, True, False, *[lambda w: flt(w, w.rng.choice([0.0, -0.0, 0.5, 100.0, 65536.0, -0.5, 1e308, -7.25, 5e-324, float("nan"), float("inf"), -float("inf")]))] * 2, Size, Size)
odd_size = r_(None, "a", "", "0", b"x", (1,), (), lambda w: known([1]), lambda w: known({}), lambda w: known({"a": 1}), Text("ab"), bytearray(b"y"))
in_use = r_(0, 1, 100, 16384, 16385, 65536, 65537, 10 ** 6, -1, True, lambda w: flt(w, 65536.5), lambda w: flt(w, float("nan")), None, "a", Size)
high_mark = r_(*[65536] * 6, 0, 100, 2 ** 70, lambda w: flt(w, 65536.0), None, Size, "b")
low_mark = r_(*[16384] * 6, 0, 25, 2 ** 70, lambda w: flt(w, 16384.0), None, Size, "b")
protocol = lambda w: X(w, {n: meth(some, EXIT) for n in ("pause_writing", "resume_writing")}) if w.rng.random() < .95 else None
loop = lambda w: X(w, {"call_exception_handler": meth(some, BAD)}) if w.rng.random() < .97 else None
word = r_("peername", "socket", "sslcontext", "é", "", 1, True, 0, None, (1, 2), ("a", None), lambda w: flt(w, 1.0), X, Text("socket"), b"socket")
unhashable = r_(lambda w: known([1]), lambda w: known({}), lambda w: (1, known([])), bytearray(b"a"))
extra = r_(*[lambda w: known({word(w): some(w) for _ in range(w.rng.randrange(5))})] * 6, lambda w: X(w, {"get": meth(some, [KeyError, TypeError])}), lambda w: X(w, {"get": meth(some, [KeyError, TypeError])}), None, 5, "a", lambda w: known([1]), (1,), b"a", lambda w: flt(w, 1.5))
ME = {"_extra": extra, "_loop": loop, "_protocol": protocol, "_protocol_paused": r_(True, False, False, True, boolish), "_high_water": high_mark, "_low_water": low_mark, "get_write_buffer_size": meth(in_use, [NotImplementedError, OSError]),
      "write": meth(some, EXIT), "_set_write_buffer_limits": meth(None, [ValueError, TypeError]), "_maybe_pause_protocol": meth(None, EXIT)}
me = lambda w, gives={}: Self(w, ME)


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    return Running(w)


class Running:
    """While the function runs, a buffer is asked for by the function, and else by the test."""

    def __init__(self, w):
        self.w = w

    def __enter__(self):
        self.w.running = True

    def __exit__(self, *a):
        self.w.running = False


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})


opt = lambda **k: {"left": tuple(k), "some": k}
B, R, W, D, P, FL = M.BaseTransport, M.ReadTransport, M.WriteTransport, M.DatagramTransport, M.SubprocessTransport, M._FlowControlMixin
for n, f in dict(aioIsClosing=B.is_closing, aioCloseT=B.close, aioGetProtocol=B.get_protocol, aioIsReading=R.is_reading, aioPauseReading=R.pause_reading, aioResumeReading=R.resume_reading, aioBufferSizeW=W.get_write_buffer_size, aioGetLimitsW=W.get_write_buffer_limits,
                 aioWriteEof=W.write_eof, aioCanWriteEof=W.can_write_eof, aioAbortW=W.abort, aioAbortD=D.abort, aioGetPid=P.get_pid, aioGetReturncode=P.get_returncode, aioTerminateS=P.terminate, aioKillS=P.kill, aioBufferSizeF=FL.get_write_buffer_size).items():
    fun(n, f, weight=.4)
for n, f in dict(aioSetProtocol=B.set_protocol, aioWriteW=W.write, aioGetPipe=P.get_pipe_transport, aioSendSignal=P.send_signal).items():
    fun(n, f, some, weight=.4)
limits = opt(high=lambda w: size(w) if w.rng.random() < .9 else odd_size(w), low=lambda w: size(w) if w.rng.random() < .9 else odd_size(w))
fun("aioSetLimitsW", W.set_write_buffer_limits, weight=.4, **limits)
fun("aioSendtoD", D.sendto, some, weight=.4, **opt(addr=some))
fun("aioTransInit", B.__init__, weight=2, **opt(extra=r_(None, X, lambda w: known({}), lambda w: known({"a": 1}), 0, "", some)))
fun("aioGetExtra", B.get_extra_info, lambda w: word(w) if w.rng.random() < .95 else unhashable(w), weight=8, **opt(default=some))


def buffer(self, flags):
    if not getattr(self.w, "running", False):
        raise TypeError
    return memoryview(self.w.call("buffer", (self,), {}, r_(b"", b"q", b"\0\xff"), [TypeError, BufferError, KeyboardInterrupt, StopIteration]))


def type_name(w):
    """The name of the type of all the objects of one case that have a buffer, or fail to give one"""
    if "buf" not in w.__dict__:
        n = w.rng.choice(["memoryview", "Data", "é" * 45, "a" + "é" * 45, "x" * 80, "y" * 81])
        w.buf = type(n, (X,), {"__buffer__": buffer})
    return w.buf.__name__


def data(w):
    """What writelines() gets"""
    type_name(w)
    piece = r_(b"a", b"bc", b"", b"\xff\0", bytearray(b"x"), bytearray(), w.buf)
    item = lambda w: piece(w) if w.rng.random() < .95 else w.rng.choice([None, 5, "a", "", (b"a",), known([b"a"]), flt(w, 1.0), known({})])
    n = w.rng.randrange(5)
    return w.rng.choice([*[lambda: known([item(w) for _ in range(n)])] * 4, lambda: tuple(item(w) for _ in range(n)), *[lambda: Rows(w, item)] * 3, lambda: w.rng.choice([None, 5, "", "ab", b"", b"ab", known({}), known({b"k": 1, b"l": None}), known({"a": 1}), bytearray(), flt(w, 2.0)])])()


fun("aioWriteLines", lambda o, d, n: W.writelines(o, d), data, type_name, weight=8)
fun("aioFlowInit", FL.__init__, weight=4, **opt(extra=r_(None, X, lambda w: known({"a": 1})), loop=r_(X, X, X, None, 0)))
fun("aioPauseMaybe", FL._maybe_pause_protocol, weight=14, bad=(0, 0, .03, .1, .3))
fun("aioResumeMaybe", FL._maybe_resume_protocol, weight=14, bad=(0, 0, .03, .1, .3))
fun("aioGetLimits", FL.get_write_buffer_limits)


def outside_law(h, l):
    """Two tuples, two lists or two of bytes and bytearray that the caller gives would be compared: the entry leaves them out."""
    kind = lambda x: next((t for t in (tuple, list, (bytes, bytearray)) if isinstance(x, t)), None)
    return kind(l) is not None and kind(h) == kind(l)


fun("aioSetLimits", FL._set_write_buffer_limits, weight=16, **limits)
made = F.OPS["aioSetLimits"]


def op_limits(w):
    """A case whose limits are two containers of one kind is made once more."""
    while True:
        r = made(w)
        l = [None if x is None else x[0] for x in r[0].left]
        if not outside_law(*l):
            return r


F.OPS["aioSetLimits"] = op_limits
fun("aioSetLimitsF", FL.set_write_buffer_limits, weight=3, **limits)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
