"""Differential test of Lib/multiprocessing/heap.py: Arena, reduce_arena, rebuild_arena and BufferWrapper.

    python3 difftest/textlibs_mparena.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. tempfile, os, util, mmap, reduction, the heap and memoryview() are objects that write down what is asked of them: no file and no mapping is made.
"""

import multiprocessing.heap as M

import common
import textlibs_mpserver as S
from textlibs_mpserver import C, F, NS, Named, Patch, T, U, X, known, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
ARENA, WRAP = M.Arena, M.BufferWrapper
number = r_(0, 1, 8, 4096, 4096, 4097, 10 ** 6, 2 ** 40, -1)
size = r_(*[number] * 6, True, False, None, "8", (1, 2), X, real)
fd = r_(-1, -1, -1, lambda w: real(w, -1.0, 3.0), 0, 3, 3, 7, None, True, "x", X)
triple = r_(*[lambda w: (block_arena(w), number(w), some(w) if w.rng.random() < .2 else number(w))] * 12, None, (1, 2), lambda w: (X(w), some(w), 16), 5, "abc", lambda w: known([block_arena(w), 8, 16]), X)
block_arena = lambda w: X(w, {"buffer": some})
stat = lambda w: X(w, {"f_bavail": number, "f_frsize": r_(1, 512, 4096, 4096, 0)})
dirs = r_(*[lambda w: known(["/dev/shm"])] * 4, *[lambda w: known(w.rng.sample(["/dev/shm", "/a", "/b", "é"], w.rng.randrange(5)))] * 4, ("/x", "/y"), (), None, 5, "ab", lambda w: S.Each(w, r_("/a", "/b", None)))
arena = lambda w, gives={}: X(w, {"fd": fd, "size": size, "_choose_dir": meth(r_("/dev/shm", "/tmp", some), [OSError]), "_dir_candidates": dirs, "_state": r_(*[lambda w: (triple(w), size(w))] * 12, None, (1,), (1, 2, 3), 5, "ab", X)})
heap = lambda w: X(w, {"malloc": meth(some, [ValueError, OverflowError, TypeError, OSError]), "free": some})


def out(w, **more):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w

    def fn(n, give=some, exc=(OSError,)):
        f = w.fn(n, give, list(exc))
        f.__name__ = n
        return f
    return Patch((M, "tempfile", NS(mkstemp=fn("tempfile.mkstemp", r_(*[lambda w: (number(w), "/tmp/pym-7-x")] * 12, None, (1,), (1, 2, 3), lambda w: known([5, "n"]), lambda w: (X(w), some(w))), [OSError, FileNotFoundError]))),
                 (M, "os", NS(getpid=fn("os.getpid", r_(7, 4242, 1), [RuntimeError]), unlink=fn("os.unlink", None), close=fn("os.close"), ftruncate=fn("os.ftruncate", None, [OSError, TypeError]), statvfs=fn("os.statvfs", stat, [OSError, FileNotFoundError]))),
                 (M, "util", NS(Finalize=fn("util.Finalize"), get_temp_dir=fn("util.get_temp_dir", r_("/tmp/pymp-1", some)))), (M, "mmap", NS(mmap=fn("mmap.mmap", some, [OSError, ValueError, TypeError]))), (M, "reduction", NS(DupFd=fn("reduction.DupFd", some, [OSError, ValueError]))),
                 (M, "rebuild_arena", fn("rebuild_arena")), (M, "Arena", fn("Arena", some, [OSError, ValueError])), (M, "BufferWrapper", Named(w, "BufferWrapper", {"_heap": heap})), (M, "memoryview", fn("memoryview", lambda w: X(w), [TypeError])), *more.get("own", ()))


def fun(name, f, *fixed, **k):
    F.op(name, f, *fixed, **{"self_": arena, "outside": out, "bad": (0, 0, 0, .03, .1), "weight": 1, **k})


fun("arenaInit", ARENA.__init__, size, left=("fd",), some={"fd": fd}, weight=4)
fun("chooseDir", ARENA._choose_dir, size, weight=3)
fun("reduceArena", M.reduce_arena, weight=2)
fun("rebuildArena", lambda o, z: M_rebuild(z, o), size, self_=lambda w, gives={}: X(w, {"detach": meth(number, [ValueError, OSError])}))
fun("heapWrapInit", WRAP.__init__, size, weight=2)
fun("heapWrapView", WRAP.create_memoryview, weight=3)
M_rebuild = M.rebuild_arena
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
