"""Differential test of Lib/multiprocessing/heap.py: the class Heap, on tables of every kind.

    python3 difftest/textlibs_mpheap.py --cases 50000 --seed 1

A case is a heap and a list of calls of its methods. Half of the cases start with a new Heap and call malloc() and free() on it; the others start with tables made at random, which often do not fit together, and call one method.
After each call its outcome and all tables are compared. Arena, util.info(), os.getpid() and threading.Lock are stand-ins: no file and no mapping is made, and a lock that is held and has to be waited for ends the case.
"""

import collections
import json
import multiprocessing.heap as M
import sys

import common
import textlibs_cpprocess as C

BIG = 4 * 1024 ** 2
SEEN = collections.Counter()


class Arena:
    def __init__(self, n, size):
        self.n, self.size = n, size


class Waits(BaseException):
    pass


class Lock:
    held = False

    def acquire(self, wait=True):
        if self.held:
            if wait:
                raise Waits
            return False
        self.held = True
        return True

    def release(self):
        assert self.held
        self.held = False

    __enter__ = acquire
    __exit__ = lambda self, *a: self.release()


class NS:
    def __init__(self, **k):
        self.__dict__.update(k)


ERR = [OSError("no space"), MemoryError("m"), KeyboardInterrupt("k"), ValueError("é")]


def ja(a):
    return [a.n, a.size]


def jb(b):
    return [ja(b[0]), b[1], b[2]]


def is_block(b):
    return type(b) is tuple and len(b) == 3 and type(b[0]) is Arena


def jitem(b):
    return {"b": jb(b)} if is_block(b) else C.val(b)


def exc(e):
    if type(e) is KeyError and len(e.args) == 1:
        k = e.args[0]
        if type(k) is int:
            return ["len", k]
        if type(k) is Arena:
            return ["arena", ja(k)]
        if type(k) is tuple and len(k) == 2:
            return ["block", ja(k[0]), k[1]] if type(k[0]) is Arena else ["pair", *k]
    return [type(e).__name__, str(e)]


def dump(h, asked):
    order = lambda d: sorted(([ja(a), n, jb(b)] for (a, n), b in d.items()), key=lambda x: x[:2])
    return {"last": h._lastpid, "locked": h._lock.held, "size": h._size, "lengths": list(h._lengths), "arenas": [ja(a) for a in h._arenas], "pending": [jitem(b) for b in h._pending_free_blocks], "mallocs": h._n_mallocs, "frees": h._n_frees, "asked": list(asked),
            "seqs": sorted([n, [jb(b) for b in l]] for n, l in h._len_to_seq.items()), "starts": order(h._start_to_block), "stops": order(h._stop_to_block), "used": sorted([ja(a), sorted([list(p) for p in s])] for a, s in h._allocated_blocks.items())}


def number(n):
    """An int for the model, one with thousands of digits too"""
    return {"p": n[1:]} if type(n) is tuple and n and n[0] == "p" else C.val(n)


def really(n):
    return n[1] * 10 ** n[2] + n[3] if type(n) is tuple and n and n[0] == "p" else n


class Run:
    """The outside for one heap"""

    def __init__(self, r):
        self.r, self.asked, self.count, self.calls, self.out = r, [], 0, [], []
        self.patch = {"os": NS(getpid=lambda: self.pid), "util": NS(info=self.info, Finalize=None), "Arena": self.arena, "threading": NS(Lock=Lock)}

    def info(self, text, length):
        assert text == "allocating a new mmap of length %d", text
        self.asked.append(["info", length])
        if self.bad_info:
            raise self.bad_info

    def arena(self, length):
        self.asked.append(["arena", length])
        if self.bad_arena:
            raise self.bad_arena
        self.count += 1
        return Arena(self.count, length)

    def call(self, name, f, given=..., pid=None, bad=.03, **more):
        """One call: f does it, and given is its argument for the model."""
        r = self.r
        self.pid = pid if pid is not None else 77
        self.bad_info, self.bad_arena = [r.choice(ERR) if r.random() < bad else None for _ in "12"]
        c = {"f": name, "pid": self.pid, "make": self.count + 1 if not self.bad_arena else self.err(self.bad_arena), **more}
        if self.bad_info:
            c["info"] = self.err(self.bad_info)
        if given is not ...:
            c["a"] = given
        self.calls.append(c)
        kept = {n: getattr(M, n) for n in self.patch}
        for n, v in self.patch.items():
            setattr(M, n, v)
        got = None
        try:
            got = f()
            shown = [got[0].n, got[0].size] if is_block(got) else got
            res = {"ok": jb(got) if is_block(got) else list(got) if type(got) is tuple else got} if name not in ("init", "roundup") else got
            SEEN[name, "ok"] += 1
        except Waits:
            self.out.append("waits")
            SEEN[name, "waits"] += 1
            return Waits
        except BaseException as e:
            if type(e) not in (KeyError, ValueError, AssertionError, OSError, MemoryError, KeyboardInterrupt, OverflowError, TypeError, IndexError):
                raise
            res = {"exc": exc(e)}
            SEEN[name, type(e).__name__] += 1
        finally:
            for n, v in kept.items():
                setattr(M, n, v)
        self.out += [res, json.dumps(dump(self.h, self.asked), sort_keys=True, separators=(",", ":"), ensure_ascii=False)]      # one text, to save memory
        return got

    def err(self, e):
        return [type(e).__name__, [k.__name__ for k in type(e).__mro__[1:-2] if k is not Exception], str(e)]


OTHER = [None, 5, 2.5, (1, 2), (), "ab", b"ab", True, "", 0]


def size(r):
    k = r.random()
    if k < .75:
        return r.choice([0, 1, 7, 8, 9, 16, 17, 24, 100, 1000, 4088, 4095, 4096, 4097, 8192, r.randrange(1, 300), r.randrange(1, 9000), r.randrange(1, 40000)])
    if k < .85:
        return r.choice([BIG - 8, BIG, BIG + 1, BIG - 4096, 3 * BIG, 2 ** 40, 2 ** 62, sys.maxsize - 8, sys.maxsize - 1, 2 ** 22 - 7])
    return r.choice([-1, -5, sys.maxsize, sys.maxsize + 1, 2 ** 64, -2 ** 70, ("p", 1, 5000, 0), ("p", -1, 4300, 0), ("p", 1, 4299, 0), ("p", -1, 4300, 1), None, True, False, "8", "", b"8", (1, 2), C.known([8]), {}, 0.0, -0.0, 0.5, 1.0, 1.5, 100.0, -0.5, -1e300, 1e300, 2.0 ** 63, 9.2e18, float("inf"), float("-inf"), float("nan"), 5e-324])


def fmt(x):
    return {"fmt": format(x, "g")} if type(x) is float else {}


def lengths(r):
    """A new heap, and a run of malloc() and free() on it"""
    w = Run(r)
    w.h = M.Heap.__new__(M.Heap)
    w.h._lock = Lock()
    w.start = None
    live, h = [], w.h
    first = r.choice([None, None, None, 4096, 1, 100, 5000, 65536, BIG, BIG - 1, BIG // 2])
    pid = 77
    w.call("init", (lambda: h.__init__()) if first is None else lambda: h.__init__(first), ... if first is None else first, pid)
    small = r.random() < .5
    for _ in range(r.choice([2, 5, 12, 30])):
        k = r.random()
        if k < .5 or not live:
            n = r.choice([8, 16, 24, 40, 1000, 4096]) if small else size(r)
            b = w.call("malloc", lambda: h.malloc(really(n)), number(n), pid, **fmt(n))
            if is_block(b):
                live.append(b)
            elif b is Waits:
                break
        elif k < .9:
            b = live.pop(r.randrange(len(live)))
            w.call("free", lambda: h.free(b), jitem(b), pid)
        elif k < .94:
            # free() while another call holds the lock
            h._lock.held = True
            w.calls.append({"f": "lock"})
            for b in [live.pop(r.randrange(len(live))) for _ in range(r.randrange(1, min(3, len(live)) + 1))]:
                w.call("free", lambda: h.free(b), jitem(b), pid)
            if r.random() < .1:
                w.call("malloc", lambda: h.malloc(8), number(8), pid)
                break
            h._lock.held = False
            w.calls.append({"f": "unlock"})
        elif k < .97:
            b = r.choice([*OTHER, *live]) if r.random() < .7 else (live[0][0], live[0][1], live[0][2] + 8)
            if is_block(b) and b in live:
                live.remove(b)
                w.call("free", lambda: h.free(b), jitem(b), pid)
            w.call("free", lambda: h.free(b), jitem(b), pid)
        elif k < .985:
            b = r.choice(live)
            w.call("free", lambda: h.free(b), jitem(b), r.choice([5, 10 ** 9]))
        else:
            # a child process
            pid += 1
            live = []
            h._lock.held = r.random() < .3
            if h._lock.held:
                w.calls.append({"f": "lock"})
    return w


def tables(r):
    """Tables made at random, and one call"""
    w = Run(r)
    w.h = h = M.Heap.__new__(M.Heap)
    w.pid = 77
    kept, M.threading = M.threading, NS(Lock=Lock)
    try:
        h.__init__(r.choice([4096, 4096, 1, BIG, BIG + 8, 100, 0]))
    finally:
        M.threading = kept
    h._lastpid = 77
    large = r.random() < .3
    unit = BIG // 4 if large else 8
    arenas = [Arena(i + 1, unit * r.choice([4, 4, 5, 6])) for i in range(r.choice([1, 1, 2, 3]))]
    w.count = len(arenas)
    free, used = [], []
    for a in arenas:
        p = 0
        whole = r.random() < .3
        while p < a.size:
            q = a.size if whole else min(a.size, p + unit * r.choice([1, 1, 2, 3]))
            (free if r.random() < .55 else used).append((a, p, q))
            p = q
    r.shuffle(free)
    drop = r.choice([0, 0, .1, .3])
    for b in free:
        a, s, e = b
        if r.random() >= drop:
            h._len_to_seq.setdefault(e - s, []).append(b)
        if r.random() >= drop:
            h._start_to_block[a, s] = b
        if r.random() >= drop:
            h._stop_to_block[a, e] = b
    h._lengths = sorted(n for n in h._len_to_seq if r.random() >= drop)
    if drop and r.random() < .1:
        h._lengths.append(r.choice([8, 16, 40, unit * 2]))
        r.shuffle(h._lengths)
    if drop and r.random() < .1 and h._len_to_seq:
        h._len_to_seq[r.choice(list(h._len_to_seq))] = []
    for a in arenas:
        if r.random() >= drop / 2:
            h._arenas.append(a)
        if r.random() >= drop / 2:
            h._allocated_blocks[a] = {b[1:] for b in used if b[0] is a and r.random() >= drop}
    any_ = lambda: r.choice(used or free) if r.random() < .8 else (r.choice(arenas), unit * r.randrange(4), unit * r.randrange(1, 6))
    if r.random() < .4:
        h._pending_free_blocks = [any_() if r.random() < .9 else r.choice(OTHER) for _ in range(r.randrange(1, 4))]
    h._lock.held = r.random() < .08
    w.start = dump(h, [])
    w.as_ = [ja(a) for a in arenas]
    n = r.choice([0, 8, 16, 24, 32, 40, 48, 5, unit, unit * 2, unit * 3, unit * 4, 4096, 4097, 10 ** 7])
    pid = 77 if r.random() < .9 else r.choice([5, 78])
    b = any_()
    kind = r.choice(["newArena", "discardArena", "discardArena", "mallocIn", "mallocIn", "addFree", "addFree", "addFree", "absorb", "absorb", "removeAllocated", "removeAllocated", "removeAllocated", "freePending", "freePending", "free", "free", "malloc", "malloc", "roundup"])
    if kind == "newArena":
        w.call(kind, lambda: h._new_arena(n), n, bad=.2)
    elif kind == "discardArena":
        a = r.choice(arenas)
        if r.random() < .5:
            h._allocated_blocks[a] = set()
        if r.random() < .3:
            h._start_to_block[a, 0] = h._stop_to_block[a, a.size] = (a, 0, a.size)
            h._len_to_seq.setdefault(a.size, []).append((a, 0, a.size))
            if a.size not in h._lengths and r.random() < .8:
                h._lengths = sorted([*h._lengths, a.size])
        w.start = dump(h, [])
        w.call(kind, lambda: h._discard_arena(a), ja(a))
    elif kind == "mallocIn":
        w.call(kind, lambda: h._malloc(n), n)
    elif kind == "addFree":
        w.call(kind, lambda: h._add_free_block(b), jb(b))
    elif kind == "absorb":
        b = r.choice(free) if free and r.random() < .9 else b
        w.call(kind, lambda: h._absorb(b), jb(b))
    elif kind == "removeAllocated":
        if r.random() < .3:
            h._allocated_blocks[b[0]] = {b[1:]}
            w.start = dump(h, [])
        w.call(kind, lambda: h._remove_allocated_block(b), jb(b))
    elif kind == "freePending":
        w.call(kind, h._free_pending_blocks)
    elif kind == "free":
        b = r.choice(OTHER) if r.random() < .1 else b
        w.call(kind, lambda: h.free(b), jitem(b), pid)
    elif kind == "malloc":
        n = n if r.random() < .7 else size(r)
        w.call(kind, lambda: h.malloc(really(n)), number(n), pid, **fmt(n))
    else:
        x, k = r.choice([n, -n, r.randrange(-10 ** 6, 10 ** 6), 2 ** 70 + r.randrange(100)]), 2 ** r.choice([0, 1, 3, 3, 12, 12, 40, 70])
        w.call(kind, lambda: h._roundup(x, k), [x, k])
    return w


EMPTY = {"last": 0, "locked": False, "size": 0, "lengths": [], "arenas": [], "pending": [], "mallocs": 0, "frees": 0, "seqs": [], "starts": [], "stops": [], "used": []}


def gen_case(r):
    w = lengths(r) if r.random() < .5 else tables(r)
    s = w.start or EMPTY
    s = {**s, "as": getattr(w, "as_", []), "starts": [[[a, n], b] for a, n, b in s["starts"]], "stops": [[[a, n], b] for a, n, b in s["stops"]]}
    s.pop("asked", None)
    return {"mod": "textlibs", "fn": "mpheap.run", "h": s, "calls": w.calls, "_py": w.out}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(*(f"{k[0]} {k[1]} {v}" for k, v in sorted(SEEN.items())), sep="\n"))
    common.main(gen_case, run_python)
