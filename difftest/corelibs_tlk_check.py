"""What the entries thread-lock-object and thread-rlock-* say, on python3 itself, with threads and signals."""

import _thread
import re
import signal
import threading
import time
import warnings
import weakref

Lock, RLock = _thread.lock, _thread.RLock


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, t, f, *a, **k):
    try:
        f(*a, **k)
    except e as x:
        same((type(x), str(x)), (e, t))
    else:
        raise AssertionError(t)


def elsewhere(f, *a, **k):
    """f(*a) in another thread"""
    out = []

    def go():
        try:
            out.append(f(*a, **k))
        except BaseException as e:
            out.append((type(e).__name__, str(e)))

    t = threading.Thread(target=go)
    t.start()
    t.join()
    return out[0]


# the timeout: of both kinds, and for acquire_lock()
l, r = Lock(), RLock()
for f in l.acquire, l.acquire_lock, r.acquire:
    no = "can't specify a timeout for a non-blocking call"
    for t in 0, 0.0, 1, 1.5, -2, 1e-9:
        raises(ValueError, no, f, False, t)
        raises(ValueError, no, f, timeout=t, blocking=0)
    for t in -2, -0.5, -1e-9, -1.5:
        raises(ValueError, "timeout value must be a non-negative number", f, True, t)
    for t in 9223372037, 1e10, 10**30:
        raises(OverflowError, "timestamp out of range for C PyTime_t", f, True, t)
        raises(OverflowError, "timestamp out of range for C PyTime_t", f, False, t)
    for t in None, "1", []:
        raises(TypeError, "must be real number, not %s" % type(t).__name__, f, True, t)
        raises(TypeError, "must be real number, not %s" % type(t).__name__, f, False, t)
    raises(ValueError, "Invalid value NaN (not a number)", f, True, float("nan"))
same((l.locked(), r.locked()), (False, False))
for a in (), (True,), (True, -1), (True, -1.0), (False, -1), (False,), (5, 9223372036), (True, 0), (True, True):
    for f in l.acquire, l.acquire_lock:
        same(f(*a), True)
        same((l.locked(), l.locked_lock()), (True, True))
        l.release()
    same((r.acquire(*a), r._recursion_count(), r.release()), (True, 1, None))

# a lock: any thread may release it, and a second acquire() of the same thread waits
same((l.acquire(), l.acquire(False), l.acquire(timeout=.01), l.acquire(True, 0)), (True, False, False, False))
same(elsewhere(l.release), None)
for f in l.release, l.release_lock, lambda: l.__exit__(1, 2, 3):
    raises(RuntimeError, "release unlocked lock", f)
same((l.__enter__(), l.__exit__(None, None, None), l.locked()), (True, None, False))
l.acquire()
threading.Timer(.05, l.release_lock).start()
same(l.acquire(), True)
same(l._at_fork_reinit(), None)
same((l.locked(), l.acquire(False)), (False, True))
same(re.sub("0x[0-9a-f]+", "P", repr(l)), "<locked _thread.lock object at P>")
same(repr(l), "<locked _thread.lock object at %#x>" % id(l))
l.release()
same(repr(l), "<unlocked _thread.lock object at %#x>" % id(l))

# -1 second after the rounding
signal.signal(signal.SIGALRM, lambda *a: l.release())
for f in l.acquire, l.acquire_lock:
    l.acquire(False)
    signal.setitimer(signal.ITIMER_REAL, .05)
    same(f(True, -0.9999999999), True)
l.release()

# an RLock: its owner counts
me = _thread.get_ident()
same([r.acquire() for _ in range(3)], [True] * 3)
same((r._recursion_count(), r._is_owned(), r.locked()), (3, True, True))
same(repr(r), "<locked _thread.RLock object owner=%d count=3 at %#x>" % (me, id(r)))
same((elsewhere(r._recursion_count), elsewhere(r._is_owned), elsewhere(r.locked), elsewhere(r.acquire, False), elsewhere(r.acquire, True, .01)), (0, False, True, False, False))
un = ("RuntimeError", "cannot release un-acquired lock")
same((elsewhere(r.release), elsewhere(r._release_save), elsewhere(r.__exit__, 1, 2, 3)), (un,) * 3)
same(r._release_save(), (3, me))
same((r.locked(), r._is_owned(), r._recursion_count()), (False, False, 0))
same(repr(r), "<unlocked _thread.RLock object owner=0 count=0 at %#x>" % id(r))
for f in r.release, r._release_save, lambda: r.__exit__(None, None, None):
    raises(RuntimeError, un[1], f)
same(r._acquire_restore((3, me)), None)
same((r._recursion_count(), r.release(), r.release(), r.locked(), r.release(), r.locked()), (3, None, None, True, None, False))
# the owner and the count of _acquire_restore() are taken as they are
r._acquire_restore((2, me + 1))
same((r._is_owned(), r.locked(), repr(r).split()[3:5]), (False, True, ["owner=%d" % (me + 1), "count=2"]))
same(r._at_fork_reinit(), None)
r._acquire_restore((0, me))
same((r._recursion_count(), r._at_fork_reinit(), r.locked(), r._is_owned()), (0, None, False, False))
r.acquire()
r._acquire_restore((1, me))
same((r._recursion_count(), r.release(), r.locked()), (1, None, False))
for a, n, t in ([2, me], 2, me), (range(0, 2), 0, 1), ((1, -1), 1, 2**64 - 1), ((3, -2**63), 3, 2**63), ([1, 2**64 - 1], 1, 2**64 - 1), ((True, True), 1, 1):
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        same((r._acquire_restore(a), r.locked()), (None, True))
    same(repr(r).split()[3:5], ["owner=%d" % t, "count=%d" % n])
    same(r._at_fork_reinit(), None)
for i in 2**64 + 5, -2**63 - 1:
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        same(r._acquire_restore((1, i)), None)
    same([(x.category, str(x.message)) for x in w], [(DeprecationWarning, "integer value out of range")])
    same(repr(r).split()[3], "owner=%d" % (i % 2**64))
    same(r._at_fork_reinit(), None)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        raises(DeprecationWarning, "integer value out of range", r._acquire_restore, (1, i))
    same(r.locked(), False)
for a, t in (None, TypeError), (5, TypeError), ((1,), TypeError), ((1, 2, 3), TypeError), (("a", 1), TypeError), ((2**63, 1), OverflowError), ("ab", TypeError), (b"ab", TypeError), (bytearray(b"ab"), TypeError), ([1], TypeError), ([1, 2, 3], TypeError), (range(3), TypeError), ({1, 2}, TypeError), ({1: 2, 3: 4}, TypeError), ((1, 2.0), TypeError), (["a", 1], TypeError):
    try:
        r._acquire_restore(a)
    except t:
        same(r.locked(), False)
    else:
        raise AssertionError(a)
same((r.__enter__(), r.__enter__(), r.__exit__(1, 2, 3), r._recursion_count(), r.__exit__(1, 2, 3)), (True, True, None, 1, None))


class Mine(RLock):
    pass


same(repr(Mine()).split(" at ")[0], "<unlocked Mine object owner=0 count=0")
same((Lock().locked(), RLock().locked(), RLock()._recursion_count()), (False, False, 0))
same(type(_thread.allocate_lock()), Lock)

# weak references are called while the lock goes away
for c in Lock, RLock:
    seen = []
    x = c()
    w = weakref.ref(x, seen.append)
    del x
    same((w(), len(seen)), (None, 1))

# signals: the wait goes on, or ends with the exception of the handler
l.acquire()
elsewhere(r.acquire)
seen = []
signal.signal(signal.SIGALRM, lambda *a: seen.append(1))
signal.setitimer(signal.ITIMER_REAL, .05, .05)
for f in l.acquire, r.acquire:
    t = time.monotonic()
    same(f(True, .3), False)
    assert time.monotonic() - t >= .3 and len(seen) >= 3, seen


def handler(*a):
    raise KeyError("h")


signal.setitimer(signal.ITIMER_REAL, 0)
signal.signal(signal.SIGALRM, handler)
for f in l.acquire, r.acquire, l.__enter__, r.__enter__:
    signal.setitimer(signal.ITIMER_REAL, .05)
    raises(KeyError, "'h'", f)
print("the locks are checked")
