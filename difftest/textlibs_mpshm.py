"""Differential test of Lib/multiprocessing/shared_memory.py: _make_filename and class SharedMemory.

    python3 difftest/textlibs_mpshm.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. secrets, _posixshmem, os, mmap, resource_tracker and memoryview() are objects that write down what is asked of them: no shared memory is made.
"""

import os
import sys

import multiprocessing.shared_memory as M

import common
import textlibs_mpserver as S
from textlibs_mpserver import C, F, NS, Patch, T, U, X, known, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
SHM = M.SharedMemory
size = r_(*[1, 8, 100, 4096, 4097, 10 ** 6, 2 ** 70] * 4, 0, 0, -1, True, False, None, "8", b"8", (1, 2), X, lambda w: real(w, 0.0, -0.0, 5.5, -2.0, float("nan"), float("inf")), lambda w: known([8]), lambda w: known({}))
name = r_(*["psm_1", "a", "/b", "é", "", "x" * 300] * 3, *[None] * 6, 5, b"ab", True, (1,), X, real, lambda w: known(["a"]))
stored = r_(*["/psm_1", "/a", "//b", "/", "/é", "psm_2", "a/b"] * 4, "", None, 5, b"/ab", b"ab", (1,), (), X, real, lambda w: known(["/"]), lambda w: known({}))
fd = r_(-1, *[0, 3, 3, 7] * 3, None, True, "x", X, lambda w: real(w, -1.0, 3.0, -0.0), (1,))
flag = r_(*[True] * 6, *[False] * 3, None, 0, 1, "", "x", X)
flags = r_(*[os.O_RDWR] * 9, 194, 130, True, 128, -1, -129, 0)
view = r_(*[lambda w: X(w, {"release": meth(None, [BufferError])})] * 5, None, None)
mapping = r_(*[lambda w: X(w, {"close": meth(None, [BufferError, ValueError])})] * 5, None, None)


class Shared(X):
    """An object whose class is asked for by the module"""

    def __getattribute__(self, n):
        if str.__str__(n) == "__class__" and sys._getframe(1).f_globals.get("__name__") == M.__name__:
            return self.w.call("getattr", (self, n), {}, lambda w: X(w, {"__name__": S.type_name}), [AttributeError])
        return super().__getattribute__(n)


Shared.__name__ = Shared.__qualname__ = "AnObject"
shm = lambda w, gives={}: Shared(w, {"_flags": flags, "_mode": r_(0o600, some), "_prepend_leading_slash": flag, "_track": flag, "_name": stored, "_fd": fd, "_mmap": mapping, "_buf": view, "_size": r_(size, some), "name": r_("psm_1", "it's", some), "size": size,
                                "unlink": meth(None, [OSError, FileNotFoundError, ValueError]), "close": meth(some, [OSError, OSError, BufferError, ValueError])})
stat = lambda w: X(w, {"st_size": size})
token = r_(*["0a1b2c3d", "ffffffff", "00000000"] * 5, "a", "0123456789")


def out(w, **more):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w

    def fn(n, give=some, exc=(OSError,)):
        f = w.fn(n, give, list(exc))
        f.__name__ = n
        return f
    return Patch((M, "secrets", NS(token_hex=fn("secrets.token_hex", token, [NotImplementedError]))),
                 (M, "_posixshmem", NS(shm_open=fn("_posixshmem.shm_open", fd, [FileExistsError, FileExistsError, FileNotFoundError, OSError, ValueError, TypeError]), shm_unlink=fn("_posixshmem.shm_unlink", None, [FileNotFoundError, OSError, TypeError]))),
                 (M, "os", NS(O_EXCL=os.O_EXCL, O_RDWR=os.O_RDWR, close=fn("os.close", None, [OSError]), ftruncate=fn("os.ftruncate", None, [OSError, OverflowError, TypeError]), fstat=fn("os.fstat", stat, [OSError]))),
                 (M, "mmap", NS(mmap=fn("mmap.mmap", r_(mapping, some), [OSError, ValueError, PermissionError]))),
                 (M, "resource_tracker", NS(register=fn("resource_tracker.register", None, [OSError, ValueError]), unregister=fn("resource_tracker.unregister", None, [OSError, ValueError]))),
                 (M, "memoryview", fn("memoryview", view, [TypeError])), *more.get("own", ()))


def fun(name, f, *fixed, **k):
    F.op(name, f, *fixed, **{"self_": shm, "outside": out, "bad": (0, 0, 0, .03, .1), "weight": 1, **k})


def init(o, *a, **k):
    """track is given by its name only."""
    return SHM.__init__(o, *a[:3], **k, **({"track": a[3]} if a[3:] else {}))


fun("shmMakeName", M._make_filename, self_=None)
fun("shmInit", init, left=("name", "create", "size", "track"), some={"name": name, "create": flag, "size": size, "track": flag}, weight=12, bad=(0, 0, 0, .05, .15, .3))
fun("shmDel", SHM.__del__, bad=(0, .3))
fun("shmReduce", SHM.__reduce__)
fun("shmRepr", SHM.__repr__)
fun("shmBuf", SHM.buf.fget)
fun("shmName", SHM.name.fget, weight=3)
fun("shmSize", SHM.size.fget)
fun("shmClose", SHM.close, weight=3)
fun("shmUnlink", SHM.unlink, weight=3)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def good(case):
    v = case["_py"].get("ok", case["_py"]) if isinstance(case["_py"], dict) else case["_py"]
    return isinstance(v, list) and v[0] == "ok" or isinstance(v, list) and isinstance(v[0], list) and v[0][:1] == ["ok"]


def gen_case(r):
    """Of the calls of SharedMemory() that raise, more than a half are drawn again, so that enough of them give a block."""
    while True:
        case = T.gen_case(r)
        if case["op"] != "shmInit" or good(case) or r.random() > .6:
            return case


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
