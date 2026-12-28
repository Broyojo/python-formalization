"""Direct tests of the laws of Lib/threading.py that are proven in lean/PyLean/CoreLibs/ThreadMod (RlockLaw, SemProof, EventLaw), and of two statements that are open (threadingprims-condition-notify-exact and threadingprims-barrier-state, in lean/PyLean/ThreadingPrims/Open.lean); corelibs_laws.py runs them. No model is used.

The classes are the real ones, with the real `Condition`, in real threads. Only one thread runs at a time: the locks and the clock that the module gets are of this file, and at each lock step and at each read and change of a field of the object the thread stops and a random one of those that can go on is taken. So a case is one random schedule, the same for the same seed. A thread that waits for ever at the end of a case is thrown out of its wait. No thread ends before the others: a new thread can get the number of one that has ended, and could then release an RLock that this one still has; the laws are about threads with different numbers, and their entries say so."""

import _thread
import threading
from unittest import mock


class Out(BaseException):
    """ends a thread at the end of a case"""


class Sched:
    def __init__(self, rng):
        self.rng, self.back, self.ts, self.byid = rng, _thread.allocate_lock(), [], {}
        self.back.acquire()
        self.over, self.now = False, 0

    def spawn(self, f):
        t = Task(self, f)
        self.ts.append(t)

    def pause(self, can=None):
        """Another thread may run; this one goes on when `can()` holds."""
        t = self.byid.get(_thread.get_ident())
        if t is None or self.over:
            if t is not None and can is not None and not can():
                raise Out
            return
        t.can = can
        self.back.release()
        t.go.acquire()
        if self.over:
            raise Out

    def clock(self):
        self.now += self.rng.choice([0, 0, 1, 3])
        return self.now

    def run(self, look):
        """Runs all threads until none can go on; `look()` is called between the steps. Gives the threads that still wait."""
        try:
            while True:
                able = [t for t in self.ts if not t.ended and (t.can is None or t.can())]
                if not able:
                    return [t for t in self.ts if not t.ended]
                self.rng.choice(able).step()
                look()
        finally:
            self.over = True
            for t in self.ts:
                while not t.ended:
                    t.step()
            for t in self.ts:
                t.go.release()
            for t in self.ts:
                if t.error is not None:
                    raise t.error


class Task:
    def __init__(self, s, f):
        self.s, self.f, self.can, self.ended, self.error = s, f, None, False, None
        self.go = _thread.allocate_lock()
        self.go.acquire()
        self.begun = False

    def step(self):
        if not self.begun:
            self.begun = True
            _thread.start_new_thread(self.main, ())
        self.go.release()
        self.s.back.acquire()

    def main(self):
        self.go.acquire()
        self.s.byid[_thread.get_ident()] = self
        try:
            if not self.s.over:
                self.f()
        except Out:
            pass
        except BaseException as e:
            self.error = e
        self.ended = True
        del self.s.byid[_thread.get_ident()]
        self.s.back.release()
        self.go.acquire()       # stays until the end of the case, so that no other thread gets its number


class Lock:
    """`_thread.lock` with the schedule: a wait with a timeout can end at any time."""

    def __init__(self, s):
        self.s, self.held = s, False

    def acquire(self, blocking=True, timeout=-1):
        s = self.s
        if not blocking:
            s.pause()
        elif timeout is None or timeout == -1:
            s.pause(lambda: not self.held)
        else:
            s.pause()
            while self.held and s.rng.random() < 0.7:
                s.pause()
        if self.held:
            return False
        self.held = True
        return True

    def release(self):
        self.s.pause()
        if not self.held:
            raise RuntimeError("release unlocked lock")
        self.held = False

    def locked(self):
        return self.held

    __enter__ = acquire

    def __exit__(self, *a):
        self.release()


def watched(cls, s, names):
    """a subclass that stops before each read and change of these fields"""
    class Watched(cls):
        def __getattribute__(self, n):
            if n in names:
                s.pause()
            return super().__getattribute__(n)

        def __setattr__(self, n, v):
            if n in names:
                s.pause()
            super().__setattr__(n, v)
    return Watched


def world(s):
    return mock.patch.multiple(threading, _allocate_lock=lambda: Lock(s), Lock=lambda: Lock(s), _time=s.clock)


def raw(o, n):
    return object.__getattribute__(o, n)


def call(log, t, name, f, *a):
    """log: [thread, call, what it gave], None while it runs"""
    e = [t, name, None]
    log.append(e)
    try:
        r = ("ok", f(*a))
    except Out:
        raise
    except Exception as x:
        r = (type(x), x.args)
    e[2] = r
    return r


def law_rlock(rng):
    """threading-rlock-law"""
    s, log = Sched(rng), []
    with world(s):
        l = watched(threading._RLock, s, ("_owner", "_count", "_block"))()
    kinds = [(), (False,), (True, -1), (True, rng.choice([0, 1, 7]))]
    n = rng.randint(1, 4)

    def depth(t, pending=True):
        d = 0
        for u, c, r in log:
            if u == t and c != "release" and r is not None and r[0] == "ok" and r[1]:
                d += 1
            if u == t and c == "release" and (r is None and pending or r is not None and r[0] == "ok"):
                d -= 1
        return d

    def body(t):
        for _ in range(rng.randint(1, 6)):
            if rng.random() < 0.5:
                a = rng.choice(kinds)
                r = call(log, t, a, l.acquire, *a)
                assert r[0] == "ok" and (r[1] or a not in ((), (True, -1))), (a, r)
            else:
                d = depth(t)
                r = call(log, t, "release", l.release)
                assert r == (("ok", None) if d else (RuntimeError, ("cannot release un-acquired lock",))), (d, r)
    for t in range(n):
        s.spawn(lambda t=t: body(t))

    def look():
        have = [t for t in range(n) if depth(t) > 0]
        assert len(have) <= 1 and (not have or raw(l, "_block").held), log
    with world(s):
        s.run(look)
    if all(r is not None for *_, r in log) and all(depth(t) == 0 for t in range(n)):
        assert (raw(l, "_block").held, raw(l, "_owner"), raw(l, "_count")) == (False, None, 0), log


def law_semaphore(rng, bounded=False):
    """threading-semaphore-law and threading-bounded-semaphore-law"""
    s, log, v = Sched(rng), [], rng.choice([0, 0, 1, 1, 2, 3])
    with world(s):
        l = watched(threading.BoundedSemaphore if bounded else threading.Semaphore, s, ("_value", "_cond", "_initial_value"))(v)

    def body(t):
        for _ in range(rng.randint(1, 4)):
            if rng.random() < 0.55:
                a = rng.choice([(), (), (False,), (True, rng.choice([0, 1, 2, 5]))])
                r = call(log, t, 0, l.acquire, *a)
                assert r == ("ok", True) or r == ("ok", False) and a != (), (a, r)
            else:
                n = rng.choice([1, 1, 1, 2, 3, 0, -1])
                r = call(log, t, n, l.release, n)
                if n < 1:
                    assert r == (ValueError, ("n must be one or more",)), r
                else:
                    assert r == ("ok", None) or bounded and r == (ValueError, ("Semaphore released too many times",)), r
    for t in range(rng.randint(1, 5)):
        s.spawn(lambda t=t: body(t))

    def balance():
        return sum(0 if r is None or r[0] != "ok" else n if n else -bool(r[1]) for _, n, r in log)

    def look():
        i = raw(l, "_value")
        assert i >= 0 and (not bounded or i <= v), (i, v, log)
        if not any(n and r is None for _, n, r in log):
            assert v + balance() >= 0, (v, log)
    with world(s):
        waiting = s.run(look)
        if not waiting:
            assert raw(l, "_value") == v + balance() and not raw(l, "_cond")._waiters and not raw(l, "_cond")._lock.held, log
        else:       # nobody can go on, so nobody has been woken and the lock is free: then there is no permit
            assert raw(l, "_value") == 0, (v, log)


def law_bounded(rng):
    law_semaphore(rng, True)


def law_event(rng):
    """threading-event-law"""
    s, log = Sched(rng), []
    with world(s):
        l = watched(threading.Event, s, ("_flag", "_cond"))()
    calls = rng.choice([["wait", "wait", "set", "clear"], ["wait", "wait", "wait", "clear"], ["wait", "wait", "wait", "set"]])

    def body(t):
        for _ in range(rng.randint(1, 4)):
            c = rng.choice(calls)
            if c == "wait":
                a = rng.choice([(), (None,), (0,), (3,), (-1,)])
                r = call(log, t, c, l.wait, *a)
                assert r == ("ok", True) or r == ("ok", False) and a not in ((), (None,)), (a, r)
                assert r[1] is False or any(c == "set" for _, c, _ in log), log
            else:
                assert call(log, t, c, getattr(l, c)) == ("ok", None)
    for t in range(rng.randint(1, 5)):
        s.spawn(lambda t=t: body(t))

    def look():
        # with the lock free and the flag set nobody is left in the deque who sleeps
        c = raw(l, "_cond")
        if not c._lock.held and raw(l, "_flag"):
            assert not [w for w in c._waiters if w.held], log
    with world(s):
        if s.run(look):
            assert raw(l, "_flag") is False, log


def law_notify(rng):
    """The first part of threadingprims-condition-notify-exact, which is open: `notify(n)` frees the locks of the first min(n, len) waiters and takes these out, and the others stay as they are."""
    s, log = Sched(rng), []
    with world(s):
        l = threading.Condition(Lock(s) if rng.random() < 0.5 else threading._RLock())

    def body(t):
        for _ in range(rng.randint(1, 4)):
            with l:
                if rng.random() < 0.6:
                    a = rng.choice([(), (0,), (2,), (-1,)])
                    r = call(log, t, "wait", l.wait, *a)
                    assert r == ("ok", True) or r == ("ok", False) and a, (a, r)
                else:
                    before = list(l._waiters)
                    n = rng.choice([1, 1, 2, 3, 0, -1, None])
                    assert all(w.held for w in before) and len({id(w) for w in before}) == len(before)
                    assert call(log, t, "notify", *((l.notify_all,) if n is None else (l.notify, n))) == ("ok", None)
                    k = len(before) if n is None else min(max(n, 0), len(before))
                    assert list(l._waiters) == before[k:] and all(w.held for w in before[k:]), (n, before, l._waiters)
    for t in range(rng.randint(1, 5)):
        s.spawn(lambda t=t: body(t))
    with world(s):
        s.run(lambda: None)


def law_barrier(rng):
    """threadingprims-barrier-state, which is open, and what `wait` gives. Without a timeout, `reset` and `abort` each `parties` calls that end together have the indices 0 .. parties - 1."""
    s, log, p = Sched(rng), [], rng.randint(1, 4)
    quiet = rng.random() < 0.5
    with world(s):
        l = watched(threading.Barrier, s, ("_state", "_count"))(p, timeout=None if quiet else rng.choice([None, None, 4]))

    def body(t):
        for _ in range(rng.randint(1, 3)):
            c = "wait" if quiet or rng.random() < 0.8 else rng.choice(["reset", "abort"])
            a = () if quiet or c != "wait" else rng.choice([(), (), (0,), (5,)])
            r = call(log, t, c, getattr(l, c), *a)
            if c == "wait":
                assert r == (threading.BrokenBarrierError, ()) and not quiet or r[0] == "ok" and r[1] in range(p), r
            else:
                assert r == ("ok", None), r
    for t in range(rng.randint(1, 6)):
        s.spawn(lambda t=t: body(t))

    def look():
        count, state = raw(l, "_count"), raw(l, "_state")
        assert 0 <= count <= p and state in (0, 1, -1, -2), (count, state)
        if not raw(l, "_cond")._lock.held:
            assert state != 0 or count < p, (count, state)
    with world(s):
        waiting = s.run(look)
    if quiet:
        got = [r[1] for _, _, r in log if r is not None]
        assert len(got) % p == 0 and all(got.count(i) == len(got) // p for i in range(p)) and len(waiting) < p, (p, log)


LAWS = {"threading-rlock-law": (law_rlock, 1), "threading-semaphore-law": (law_semaphore, 1), "threading-bounded-semaphore-law": (law_bounded, 1), "threading-event-law": (law_event, 1),
        "threading-semaphore-condition": (law_semaphore, 1), "threading-bounded-semaphore-condition": (law_bounded, 1), "threading-event-condition": (law_event, 1),
        "threading-condition-unproved": (law_notify, 1), "threading-barrier-unproved": (law_barrier, 1)}
if __name__ == "__main__":
    import lawtest
    lawtest.main(LAWS)
