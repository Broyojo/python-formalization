"""Differential test of Lib/pty.py.

    python3 difftest/textlibs_ptymod.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. os, fcntl, select(), sys.audit(), the functions of tty and the module's own functions where another one calls them are stand-ins that write down what is asked of them and give or raise something made at random. No terminal is opened and no process is made.
"""

import pty as M
import sys
import termios

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"os.openpty": .7, "os.forkpty": .6, "import": .2, "fcntl.ioctl": .3, "os.setsid": .5, "os.write": .15, "_copy": .3, "tcgetattr": .2, "setraw": .2, "()": .15}
BAD = [OSError, ValueError, KeyboardInterrupt]
ABSENT = [AttributeError, OSError, AttributeError, OSError, RuntimeError]
COPY = M._copy
READ = M._read
U.ERR += [termios.error]


class Given:
    """A module in the place of fcntl for as long as a case runs"""

    def __init__(self, w):
        self.w = w

    def __enter__(self):
        w, self.was = self.w, sys.modules.get("fcntl")

        class Fcntl:
            def __getattr__(self, n):
                if n not in ("ioctl", "I_PUSH"):
                    raise AttributeError(n)
                try:
                    return w.call("import", ("fcntl", n), {}, X if n == "ioctl" else 21266, [ImportError])
                except ImportError:
                    raise AttributeError(n) from None
        sys.modules["fcntl"] = Fcntl()

    def __exit__(self, *a):
        sys.modules["fcntl"] = self.was


class Args(C.Each):
    """An argv that is asked; it has no len(), for which Python would ask as a hint"""
    __getitem__ = lambda self, i: self.w.call("[]", (self, i), {}, some, [IndexError, KeyError, TypeError])


Args.__name__ = Args.__qualname__ = "AnObject"
fd = most(r_(3, 4, 5, 9), r_(0, 1, True, X))
pid = most(r_(0, 0, 1234, 77), r_(X, None, False, lambda w: flt(w, 0.0)))
pairs = lambda a, b: most(lambda w: (a(w), b(w)), r_(lambda w: known([a(w), b(w)]), (), (3,), (3, 4, 5), None, 5, "ab", lambda w: C.Each(w, fd)))


def chosen(w, r, k, e):
    """What select() gives: some of what it was asked for, and now and then something else"""
    some_of = lambda l: known([x for x in l if w.rng.random() < .8])
    return (some_of(r), some_of(k), known([])) if w.rng.random() < .97 else w.rng.choice([(), (known([]), known([])), None, (known([0, 1]), known([1, 0]), known([])), (5, known([]), known([])), (known([1]), None, known([])), (tuple(r), tuple(k), ())])


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    L.N_NAMES[id(READ)] = "_read", READ
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))
    if w.op == "PT.find":               # now and then no terminal is left
        w.__dict__["aims"] = {"os.open": 1.0 if w.rng.random() < .2 else .6}

    def write(d, b):
        return w.call("os.write", (d, b), {}, lambda w: w.rng.choice([1, 0, 2, 5000, len(b) if isinstance(b, bytes) else 3]), BAD)
    os_ = NS(O_RDWR=2, open=fn("os.open", fd, [OSError, PermissionError]), openpty=fn("os.openpty", pairs(fd, fd), ABSENT), forkpty=fn("os.forkpty", pairs(pid, fd), ABSENT), fork=fn("os.fork", pid), setsid=fn("os.setsid", None), close=fn("os.close", None), login_tty=fn("os.login_tty", None), read=fn("os.read", r_(b"a", b"", X)),
             get_blocking=fn("os.get_blocking", r_(True, True, False, X)), set_blocking=fn("os.set_blocking", None), execlp=fn("os.execlp", None),
             write=write)
    new = {"os": os_, "sys": NS(audit=fn("sys.audit", None, [RuntimeError])), "select": lambda r, k, e: w.call("select", (known(r), known(k), known(e)), {}, lambda w: chosen(w, r, k, e), BAD), "tcgetattr": fn("tcgetattr", X, [termios.error]), "setraw": fn("setraw", X, [termios.error, ValueError]),
           "tcsetattr": fn("tcsetattr", None, [termios.error]), "close": fn("close", None), "waitpid": fn("waitpid", most(lambda w: (77, w.rng.choice([0, 256, X(w)])), r_((), (5,), None, lambda w: known([1, 2]))))}
    for n, give in {"_open_terminal": pairs(fd, r_("/dev/ttyp0", X)), "openpty": pairs(fd, fd), "fork": pairs(pid, fd), "_copy": some}.items():
        new[n] = fn(n, give)
    return V.Both(V.Both(P.out(w), Given(w)), Patch(*[(M, n, v) for n, v in new.items()]))


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})



add("PT.open", M.openpty, weight=2)
add("PT.find", M._open_terminal, bad=(0,), weight=1)
add("PT.fork", M.fork, weight=3)
add("PT.read", READ, fd, weight=.3)
piece = lambda w: w.rng.choice([b"a", b"xy", b"q" * 4095, b"q" * 4096, bytearray(b"k"), b"", b"", X(w) if w.rng.random() < .2 else b"z", None if w.rng.random() < .2 else b"z", "a" if w.rng.random() < .2 else b"z"])
reader = lambda w: X(w, ret=piece)
add("PT.copy", COPY, fd, **opt(master_read=reader, stdin_read=reader), weight=5)
words = most(r_(("sh",), ("sh", "-c", "ls"), "sh", "", lambda w: known(["a", "b"])), r_((), None, 5, b"sh", lambda w: Args(w, some), lambda w: Args(w, some), lambda w: known({0: "sh", "a": 1}), lambda w: known({})))
add("PT.spawn", M.spawn, words, **opt(master_read=X, stdin_read=X), weight=4)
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
