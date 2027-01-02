"""_queue.SimpleQueue of python3 itself: what the entries simplequeue-* say, with real threads, signals, weak references and timeouts."""

import collections
import fractions
import gc
import queue
import random
import signal
import sys
import threading
import time
import weakref

import _queue

Q = _queue.SimpleQueue


def same(a, b):
    assert a == b, (a, b)


def raises(f, *a, **k):
    try:
        r = f(*a, **k)
    except BaseException as e:
        return type(e).__name__, str(e)
    return "value", r


EMPTY = ("Empty", "")


def times():
    q = Q()
    negative = ("ValueError", "'timeout' must be a non-negative number")
    for full in False, True:
        if full:
            for i in range(100):
                q.put(i)
        for t in -1, -0.5, fractions.Fraction(-1, 2), -5.0:
            same(raises(q.get, True, t), negative)
        # rounded up: this is 0
        same(raises(q.get, True, -1e-10), ("value", 0) if full else EMPTY)
        same(raises(q.get, True, "1"), ("TypeError", "must be real number, not str"))
        same(raises(q.get, True, float("nan")), ("ValueError", "Invalid value NaN (not a number)"))
        for t in 2**63, 1e10, float("inf"):
            same(raises(q.get, True, t), ("OverflowError", "timestamp out of range for C PyTime_t"))
        # without block the timeout is not looked at
        for n, t in enumerate((-1, "1", float("nan"), 1e10)):
            same(raises(q.get, False, t), ("value", n + 1) if full else EMPTY)
        for n, t in enumerate((0, 0.0, 0.001, True if full else 0)):
            same(raises(q.get, True, t), ("value", n + 5) if full else EMPTY)
    q = Q()
    for t in .05, fractions.Fraction(1, 20):
        a = time.monotonic()
        same(raises(q.get, timeout=t), EMPTY)
        assert .05 <= time.monotonic() - a < 5
    # the queue can be used further
    q.put(1)
    same((q.qsize(), q.get()), (1, 1))


def puts():
    q = Q()
    same([q.put(1), q.put(2, False), q.put(3, True, "x"), q.put(4, timeout=-1), q.put_nowait(5)], [None] * 5)
    same([q.get() for _ in range(4)] + [q.get_nowait(), raises(q.get_nowait)], [1, 2, 3, 4, 5, EMPTY])
    same(queue.Empty is _queue.Empty and queue.SimpleQueue is Q, True)
    e = None
    try:
        q.get_nowait()
    except queue.Empty as x:
        e = x
    same((e.args, type(e).__module__, type(e).__doc__), ((), "_queue", "Exception raised by Queue.get(block=0)/get_nowait()."))

    class Sub(Q):
        pass
    s = Sub()
    same((raises(s.get_nowait), s.put(1), s.get()), (EMPTY, None, 1))


def sizes():
    q = Q()
    places = lambda: (q.__sizeof__() - 72) // 8
    same((q.__sizeof__(), sys.getsizeof(q), places()), (136, 152, 8))
    seen = [places()]
    for i in range(1000):
        q.put(i)
        if places() != seen[-1]:
            seen.append(places())
            same(q.qsize(), seen[-2] + 1)
    same(seen, [8, 16, 32, 64, 128, 256, 512, 1024])
    down = []
    for i in range(1000):
        before, n = places(), q.qsize()
        same(q.get(), i)
        if places() != before:
            down.append(places())
            same((n, places()), (before // 4 - 1, before // 2))
    same((down, q.empty(), q.qsize()), ([512, 256, 128, 64, 32, 16, 8], True, 0))
    rng, d = random.Random(1), collections.deque()
    for _ in range(200):
        up = rng.random()
        for _ in range(rng.randrange(200)):
            if rng.random() < up:
                d.append(object())
                q.put(d[-1])
            else:
                same(raises(q.get_nowait), ("value", d.popleft()) if d else EMPTY)
            same((q.qsize(), q.empty()), (len(d), not d))


def dropped():
    log = []

    class Thing:
        def __init__(self, n): self.n = n
        def __del__(self):
            q = ref()
            log.append((self.n, q and q.qsize()))
            if q is not None and self.n == 1:
                q.put("late")
    q = Q()
    ref = weakref.ref(q, lambda r: log.append("dead"))
    for n in range(3):
        q.put(Thing(n))
    # tp_clear()
    import ctypes
    slot = ctypes.pythonapi.PyType_GetSlot
    slot.restype, slot.argtypes = ctypes.c_void_p, [ctypes.py_object, ctypes.c_int]
    clear = ctypes.PYFUNCTYPE(ctypes.c_int, ctypes.py_object)(slot(Q, 51))
    same(clear(q), 0)
    same((log, q.qsize(), q.__sizeof__()), ([(0, 0), (1, 0), (2, 1)], 1, 136))
    same((clear(q), q.__sizeof__(), q.empty()), (0, 72, True))
    q.put(1)
    same((q.__sizeof__(), q.get()), (136, 1))
    log.clear()
    for n in range(2):
        q.put(Thing(n))
    del q
    # the items first, then the weak references; the queue is no longer reachable
    same(log, [(0, None), (1, None), "dead"])
    # a cycle
    q = Q()
    q.put(q)
    w = weakref.ref(q)
    del q
    gc.collect()
    same(w(), None)


def wait_for(f):
    end = time.monotonic() + 20
    while not f():
        assert time.monotonic() < end
        time.sleep(.001)


def waiting():
    # the thread that waits longest gets the item
    for _ in range(20):
        q, got, ts = Q(), [], []
        for n in range(4):
            t = threading.Thread(target=lambda n=n: got.append((n, q.get(True, 20))))
            t.start()
            ts.append(t)
            time.sleep(.002)
        for x in range(4):
            q.put(x)
            same(q.qsize(), 0) if x < 4 else None
        for t in ts:
            t.join()
        same(sorted(got), [(n, n) for n in range(4)])
    # the flag is left by a timeout
    q = Q()
    same(raises(q.get, True, .001), EMPTY)
    q.put(1)
    same((q.qsize(), q.get()), (1, 1))
    # many threads: each item comes out once
    q, out = Q(), []

    def take():
        mine = []
        while True:
            try:
                x = q.get(True, rng.choice([None, .0001, .001]))
            except queue.Empty:
                continue
            if x is None:
                break
            mine.append(x)
        out.append(mine)
    rng = random.Random(2)
    ts = [threading.Thread(target=take) for _ in range(6)]
    [t.start() for t in ts]
    for i in range(20000):
        q.put(i)
    [q.put(None) for _ in ts]
    [t.join() for t in ts]
    same(sorted(sum(out, [])), list(range(20000)))
    assert all(l == sorted(l) for l in out)


def signals():
    q, log = Q(), []

    def handler(*a):
        log.append(1)
        if len(log) == 2:
            q.put("from the handler")
        if len(log) == 3:
            raise KeyError("h")
    signal.signal(signal.SIGALRM, handler)
    signal.setitimer(signal.ITIMER_REAL, .03, .03)
    try:
        # the first signal goes on waiting, the second puts an item
        same(q.get(True, 20), "from the handler")
        same(len(log), 2)
        same(raises(q.get), ("KeyError", "'h'"))
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    q.put(5)
    same(q.get(), 5)
    # the deadline stays the same with many signals
    signal.signal(signal.SIGALRM, lambda *a: None)
    signal.setitimer(signal.ITIMER_REAL, .01, .01)
    a = time.monotonic()
    same(raises(q.get, True, .2), EMPTY)
    signal.setitimer(signal.ITIMER_REAL, 0)
    assert .2 <= time.monotonic() - a < 5


def memory():
    import _testcapi
    q = Q()
    for i in range(8):
        q.put(i)
    _testcapi.set_nomemory(0, 1)
    try:
        r = None
        q.put(8)
    except MemoryError:
        r = "MemoryError"
    finally:
        _testcapi.remove_mem_hooks()
    same((r, q.qsize()), ("MemoryError", 8))
    q.put(9)
    same([q.get() for _ in range(9)], [*range(8), 9])


for f in times, puts, sizes, dropped, waiting, signals, memory:
    f()
print("the queues are checked")
