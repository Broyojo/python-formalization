"""What the entries thread-* say, on python3 itself: by sys, threading and signal, and by ctypes for the functions of the C API."""

import ctypes
import signal
import subprocess
import sys
import threading
import time


def same(a, b):
    assert a == b, (a, b)


def raises(e, t, f, *a):
    try:
        f(*a)
    except e as x:
        same(str(x), t)
    else:
        raise AssertionError(t)


i = sys.thread_info
same((i.name, i.lock, type(i).__name__, len(i)), ("pthread", "pymutex", "thread_info", 3))
assert i.version is None or i.version.startswith("NPTL "), i

stack = threading.stack_size
# without an argument it is stack_size(0)
same((stack(), stack(1 << 20), stack(1 << 21), stack(), stack()), (0, 0, 1 << 20, 1 << 21, 0))

api = ctypes.pythonapi
P, L = ctypes.c_void_p, ctypes.c_longlong


def fn(name, res, *args):
    f = getattr(api, name)
    f.restype, f.argtypes = res, list(args)
    return f


new, free = fn("PyThread_allocate_lock", P), fn("PyThread_free_lock", None, P)
acquire, timed, release = fn("PyThread_acquire_lock", ctypes.c_int, P, ctypes.c_int), fn("PyThread_acquire_lock_timed", ctypes.c_int, P, L, ctypes.c_int), fn("PyThread_release_lock", None, P)
l = new()
bits = ctypes.cast(l, ctypes.POINTER(ctypes.c_ubyte))
same(bits[0], 0)
same((acquire(l, 0), bits[0], acquire(l, 0), timed(l, 0, 0), timed(l, 1000, 0)), (1, 1, 0, 0, 0))
release(l)
same((bits[0], timed(l, 2**63 - 1, 1), timed(l, 2000, 1)), (0, 1, 0))
release(l)
same((acquire(l, 5), timed(l, 0, 1)), (1, 0))
threading.Timer(.05, release, [l]).start()
# it does not detach the thread state, so the call has to
unheld = ctypes.CDLL(None).PyThread_acquire_lock_timed
unheld.restype, unheld.argtypes = ctypes.c_int, [P, L, ctypes.c_int]
same(unheld(l, -7, 0), 1)
free(l)
free(None)
same((fn("PyThread_get_stacksize", ctypes.c_size_t)(), fn("PyThread_set_stacksize", ctypes.c_int, ctypes.c_size_t)(5)), (0, -1))
key = fn("PyThread_tss_alloc", P)()
made, create, drop = fn("PyThread_tss_is_created", ctypes.c_int, P), fn("PyThread_tss_create", ctypes.c_int, P), fn("PyThread_tss_free", None, P)
same((made(key), create(key), made(key)), (0, 0, 1))
drop(key)
drop(None)

parse = fn("PyThread_ParseTimeoutArg", ctypes.c_int, ctypes.py_object, ctypes.c_int, ctypes.POINTER(L))


def parsed(o, blocking):
    n = L(77)
    same(parse(o, blocking, n), 0)
    return n.value


same((parsed(None, 1), parsed(None, 0), parsed(0, 1), parsed(1.5, 1), parsed(1e-10, 5), parsed(ctypes.py_object(), 1)), (-10**9, 0, 0, 1500000000, 1, -10**9))
same(parsed(9223372036, 1), 9223372036 * 10**9)
raises(ValueError, "can't specify a timeout for a non-blocking call", parsed, "x", 0)
raises(ValueError, "timeout value must be a non-negative number", parsed, -1, 1)
raises(ValueError, "timeout value must be a non-negative number", parsed, -1e-10, 1)
raises(OverflowError, "timestamp out of range for C PyTime_t", parsed, 9223372037, 1)
raises(TypeError, "must be real number, not str", parsed, "x", 1)

# a wait goes on after a signal, for the time that is left, and ends when the handler raises
wait = fn("PyThread_acquire_lock_timed_with_retries", ctypes.c_int, P, L)
l = new()
same((wait(l, 0), wait(l, 0), wait(l, 1), wait(l, 999999), wait(l, -999)), (1, 0, 0, 0, 0))
seen = []
signal.signal(signal.SIGALRM, lambda *a: seen.append(1))
signal.setitimer(signal.ITIMER_REAL, .05, .05)
t = time.monotonic()
same(wait(l, 3 * 10**8), 0)
d = time.monotonic() - t
assert .3 <= d < 5 and len(seen) >= 3, (d, seen)
t = threading.Timer(.2, release, [l])
t.start()
same(wait(l, -10**9), 1)
signal.setitimer(signal.ITIMER_REAL, 0)


def handler(*a):
    raise KeyError("h")


def slow(*a):
    time.sleep(.2)
    seen.append(2)


# a handler that takes longer than the time
signal.signal(signal.SIGALRM, slow)
signal.setitimer(signal.ITIMER_REAL, .05)
same((wait(l, 10**8), seen[-1]), (0, 2))
signal.signal(signal.SIGALRM, handler)
for n in 5 * 10**9, -10**9:
    signal.setitimer(signal.ITIMER_REAL, .05)
    raises(KeyError, "'h'", wait, l, n)

# the first thread of a new process: init twice does nothing
same(subprocess.run([sys.executable, "-c", "import ctypes\nf = ctypes.pythonapi.PyThread_init_thread\nf.restype = None\nf(); f()\nimport threading\nt = threading.Thread(target=print, args=('on',)); t.start(); t.join()"], capture_output=True, text=True).stdout, "on\n")
print("the threads are checked")
