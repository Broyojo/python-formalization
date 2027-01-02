"""What the entries thread-handle-* say, on python3 itself, with threads and a fork."""

import _thread
import os
import signal
import threading
import time
import warnings

Handle = _thread._ThreadHandle
warnings.simplefilter("ignore", DeprecationWarning)


def same(a, b):
    assert a == b, (a, b)


def raises(e, t, f, *a):
    try:
        f(*a)
    except e as x:
        same((type(x), str(x)), (e, t))
    else:
        raise AssertionError(t)


# a new handle
h = Handle(1, 2, x=3)
same((h.ident, repr(h), h.is_done()), (0, "<_thread._ThreadHandle object: ident=0>", False))
raises(RuntimeError, "thread not started", h.join)
raises(RuntimeError, "thread not started", h._set_done)
# the timeout is looked at first
raises(TypeError, "must be real number, not str", h.join, "x")
raises(ValueError, "Invalid value NaN (not a number)", h.join, float("nan"))
raises(TypeError, "join() takes at most 1 argument (2 given)", h.join, None, 1)
raises(RuntimeError, "thread not started", h.join, None)

# a thread
go = threading.Event()
box = []


def run():
    try:
        h.join()
    except RuntimeError as e:
        box.append(str(e))
    go.wait()


same(_thread.start_joinable_thread(run, h) is h, True)
start = time.monotonic()
same([h.join(0), h.join(.05), h.is_done()], [None, None, False])
assert .04 < time.monotonic() - start < 5
same((h.ident in [t for t in __import__("sys")._current_frames()], repr(h)), (True, "<_thread._ThreadHandle object: ident=%d>" % h.ident))


class Stop(Exception):
    pass


def stop(*a):
    raise Stop


signal.signal(signal.SIGALRM, stop)
for t in (), (20,), (-1,):
    signal.setitimer(signal.ITIMER_REAL, .05)
    raises(Stop, "", h.join, *t)
# a handler that returns lets it go on until the time is over
signal.signal(signal.SIGALRM, lambda *a: None)
signal.setitimer(signal.ITIMER_REAL, .05)
start = time.monotonic()
same(h.join(.2), None)
assert .15 < time.monotonic() - start < 5


# in a child process the thread is over, and a handle that was not started can be started
def child():
    same((h.is_done(), h.join(), h._set_done()), (True, None, None))
    n, out = Handle(), []
    _thread.start_joinable_thread(lambda: out.append(1), n)
    n.join()
    same((out, n.is_done()), ([1], True))


fresh = Handle()
pid = os.fork()
if pid == 0:
    try:
        child()
        _thread.start_joinable_thread(int, fresh)
        fresh.join()
        os._exit(0)
    except BaseException as e:
        print(repr(e))
    os._exit(1)
same(os.waitpid(pid, 0)[1], 0)
same(h.is_done(), False)
go.set()
same((h.join(), h.join(5), h.is_done(), h._set_done(), box), (None, None, True, None, ["Cannot join current thread"]))
raises(RuntimeError, "thread already started", _thread.start_joinable_thread, int, h)

# _set_done() of a running thread, after which join() does not wait
go.clear()
g = _thread.start_joinable_thread(go.wait)
same((g._set_done(), g.is_done(), g.join(), g._set_done()), (None, True, None, None))
go.set()
# a handle without a thread of its own
m = _thread._make_thread_handle(12345)
same((m.ident, m.join(.01), m.is_done(), m._set_done(), m.is_done()), (12345, None, False, None, True))
raises(RuntimeError, "Cannot join current thread", _thread._make_thread_handle(_thread.get_ident()).join)
del g, m, h
print("the handles are checked")
