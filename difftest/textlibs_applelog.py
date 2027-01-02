"""Differential test of Lib/_apple_support.py.

    python3 difftest/textlibs_applelog.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. sys, log_write(), super(), the two classes where init_streams() makes their objects, and the memoryview of a stand-in write down what is asked of them and give or raise something made at random. Nothing is written to a log of the system.
"""

import sys

import _apple_support as M

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"memoryview": .3, "bytes": .2, "super().write": .1, "()": .1}
BAD = [TypeError, ValueError, KeyboardInterrupt, OSError]


class View(X):
    """What memoryview() gives for a stand-in"""
    __bytes__ = lambda self: self.w.call("bytes", (self,), {}, r_(b"ab", b"", b"a\0", b"\0\0\xff"), [TypeError, ValueError, KeyboardInterrupt])


class Sly(str):
    """A text of a subclass whose own methods must not be used"""
    __str__ = __len__ = __iter__ = splitlines = lambda self, *a, **k: 1 / 0


View.__name__ = View.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    new = {"super": lambda: NS(__init__=fn("super().__init__", None), write=fn("super().write", r_(None, 3))), "memoryview": lambda o: w.call("memoryview", (o,), {}, View, [TypeError, BufferError, KeyboardInterrupt]) if isinstance(o, X) else memoryview(o)}
    if w.op == "AS.init":
        new.update(sys=Mod(w, "sys", {"stderr": lambda w: X(w, {"errors": r_("backslashreplace", "strict", None, X)})}), SystemLog=fn("SystemLog"))
    if w.op == "AS.make":
        new["LogStream"] = fn("LogStream")
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


level = r_(0, 16, 4, None, "a", X)
words = lambda w: tuple((n, w.rng.choice([None, True, False, "utf-8", 5, X(w)])) for n in w.rng.sample(["encoding", "line_buffering", "errors", "newline"], w.rng.randrange(5)))
text = r_("", "a", "a\n", "a\nb", "\n\n", "a\r\nb\rc", "x\x0by\x0cz", "\x1c\x1d\x1e", "\x85é\u2028\u2029", "a\x1fb\t", "\0", "Hello\nworld\n")
more = lambda w: "".join(w.rng.choice(["a", "é", " ", "\n", "\r", "\r\n", "\x0b", "\x85", "\u2028", "\x1f", "\0"]) for _ in range(w.rng.randrange(9)))
odd = r_(None, 5, True, b"a", b"", bytearray(b"a\n"), (), ("a",), X, lambda w: known(["a"]), lambda w: known({}), lambda w: flt(w, 1.5))
add("AS.init", M.init_streams, X, level, level)
add("AS.make", lambda o, a, b, k: M.SystemLog.__init__(o, a, b, **dict(k)), X, X, level, words)
add("AS.show", M.SystemLog.__repr__, lambda w: X(w, {"buffer": lambda w: X(w, {"level": level})}))
add("AS.write", M.SystemLog.write, X, most(r_(text, more), odd), weight=4)
add("AS.sly", lambda o, s: M.SystemLog.write(o, Sly(s)), X, r_(text, more))
add("AS.stream", M.LogStream.__init__, X, X, level, weight=.5)
add("AS.name", M.LogStream.__repr__, lambda w: X(w, {"level": level}))
add("AS.can", M.LogStream.writable, X, weight=.3)
data = most(r_(b"", b"a", b"a\0b", b"\0\0", b"\xc0\x80", b"Hello\n", bytearray(b""), bytearray(b"q\0"), X, X), r_(None, 5, True, "a", "", (), (1, 2), lambda w: known([1]), lambda w: known({}), lambda w: flt(w, 1.5)))
add("AS.put", M.LogStream.write, lambda w: X(w, {"log_write": lambda w: X(w, ret=some, **{}), "level": level}), data, weight=4)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
