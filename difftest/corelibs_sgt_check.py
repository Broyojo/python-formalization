"""What the entries signal-timers, signal-send and signal-mask-sets say, on python3 itself."""

import errno
import signal
import sys
import threading
import time


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, t, f, *a, **k):
    try:
        r = f(*a, **k)
    except BaseException as x:
        assert type(x) is e and (t is None or str(x) == t), (type(x), str(x), e, t)
        return x
    raise AssertionError(("no exception", r))


def os_error(n, f, *a):
    same(raises(OSError, None, f, *a).errno, n)


def timer_error(f, *a):
    same(raises(signal.ItimerError, None, f, *a).errno, errno.EINVAL)


REAL, VIRTUAL = signal.ITIMER_REAL, signal.ITIMER_VIRTUAL
seen = []
signal.signal(signal.SIGALRM, lambda *a: seen.append(a[0]))
signal.signal(signal.SIGUSR1, lambda *a: seen.append(a[0]))

# signal-timers
same(signal.ItimerError.__bases__, (OSError,))
same(signal.setitimer(VIRTUAL, 100, 7), (0.0, 0.0))
a, b = signal.getitimer(VIRTUAL)
assert 99 < a <= 100.01 and b == 7.0 and type(b) is float
a, b = signal.setitimer(VIRTUAL, 50.25, 1e-12)
assert 99 < a <= 100.01 and b == 7.0
# 1e-12 is rounded up to a microsecond; the system may round up to its tick
assert 0 < signal.getitimer(VIRTUAL)[1] <= .01
signal.setitimer(VIRTUAL, 30)
same(signal.getitimer(VIRTUAL)[1], 0.0)
signal.setitimer(VIRTUAL, 0)
same(signal.getitimer(VIRTUAL), (0.0, 0.0))
timer_error(signal.setitimer, 99, 1)
timer_error(signal.getitimer, 99)
timer_error(signal.setitimer, REAL, -1)
timer_error(signal.setitimer, REAL, 1, -1)
raises(TypeError, None, signal.setitimer, REAL, "x")
raises(TypeError, None, signal.setitimer, REAL, None)
raises(TypeError, None, signal.setitimer, REAL, 1, None)
raises(ValueError, "Invalid value NaN (not a number)", signal.setitimer, REAL, float("nan"))
raises(OverflowError, None, signal.setitimer, REAL, 1e300)
same(signal.alarm(100), 0)
same(signal.alarm(0), 100)
same(signal.alarm(-1), 0)
assert signal.alarm(0) > 2**30
raises(OverflowError, None, signal.alarm, 2**31)

# signal-send
x = raises(KeyboardInterrupt, "", signal.default_int_handler, 1, None)
same(x.args, ())
raises(KeyboardInterrupt, "", signal.default_int_handler, -5, "frame")
ran = []
threading.Thread(target=lambda: ran.append(1)).start()
signal.setitimer(REAL, .1)
same(signal.pause(), None)
same(seen, [signal.SIGALRM])
same(ran, [1])
seen.clear()
same(signal.raise_signal(signal.SIGUSR1), None)
same(seen, [signal.SIGUSR1])
same(signal.raise_signal(0), None)
os_error(errno.EINVAL, signal.raise_signal, 65)
os_error(errno.EINVAL, signal.raise_signal, -1)
me, events, stop = threading.get_ident(), [], []


def hook(event, args):
    if event == "signal.pthread_kill":
        events.append(args)
        if stop:
            raise stop[0]


sys.addaudithook(hook)
same(signal.pthread_kill(me, signal.SIGUSR1), None)
same(seen, [signal.SIGUSR1] * 2)
same(events.pop(), (me, int(signal.SIGUSR1)))
same(signal.pthread_kill(me, 0), None)
os_error(errno.EINVAL, signal.pthread_kill, me, 65)
stop.append(KeyError("no"))
raises(KeyError, "'no'", signal.pthread_kill, me, signal.SIGUSR1)
same(len(seen), 2)
stop.clear()


def bad(*a):
    raise LookupError("handler")


old = signal.signal(signal.SIGUSR1, bad)
raises(LookupError, "handler", signal.raise_signal, signal.SIGUSR1)
raises(LookupError, "handler", signal.pthread_kill, me, signal.SIGUSR1)
signal.signal(signal.SIGALRM, bad)
signal.setitimer(REAL, .05)
raises(LookupError, "handler", signal.pause)
signal.signal(signal.SIGUSR1, old)
same([signal.strsignal(n) for n in (1, 2, 15, 64, 32, 33)], ["Hangup", "Interrupt", "Terminated", "Real-time signal 30", None, None])
for n in (0, -1, 65, 2**31 - 1):
    raises(ValueError, "signal number out of range", signal.strsignal, n)
    raises(ValueError, "signal number out of range", signal.siginterrupt, n, False)
os_error(errno.EINVAL, signal.siginterrupt, signal.SIGKILL, True)
os_error(errno.EINVAL, signal.siginterrupt, 32, False)


def flags(n):
    import ctypes
    b = ctypes.create_string_buffer(152)
    ctypes.CDLL(None).sigaction(int(n), None, b)
    # sa_handler, a mask of 128 bytes of which the system sets 8, sa_flags
    return int.from_bytes(b.raw[136:140], "little"), b.raw[:16]


a = flags(signal.SIGUSR1)
same(signal.siginterrupt(signal.SIGUSR1, False), None)
b = flags(signal.SIGUSR1)
signal.siginterrupt(signal.SIGUSR1, 5)
c = flags(signal.SIGUSR1)
same((b[0], c[0]), (a[0] | 0x10000000, a[0] & ~0x10000000))
same((b[1], c[1]), (a[1], a[1]))

# signal-mask-sets
same(signal.pthread_sigmask(signal.SIG_BLOCK, []), set())
same(signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGUSR1, 64, 1]), set())
same(signal.pthread_sigmask(signal.SIG_BLOCK, []), {1, signal.SIGUSR1, 64})
same(signal.sigpending(), set())
n = len(seen)
signal.raise_signal(signal.SIGUSR1)
same(signal.sigpending(), {signal.SIGUSR1})
same(signal.sigwait([signal.SIGUSR1, 64]), signal.SIGUSR1)
same(signal.sigpending(), set())
same(len(seen), n)
# the exception of a handler comes out, and the mask is changed
signal.signal(signal.SIGUSR1, bad)
signal.raise_signal(signal.SIGUSR1)
raises(LookupError, "handler", signal.pthread_sigmask, signal.SIG_UNBLOCK, [signal.SIGUSR1])
same(signal.pthread_sigmask(signal.SIG_SETMASK, []), {1, 64})
os_error(errno.EINVAL, signal.pthread_sigmask, 99, [1])
same(signal.valid_signals(), set(range(1, 65)) - {32, 33})
assert signal.valid_signals() is not signal.valid_signals()
# another thread runs while this one waits
signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGUSR1])
threading.Timer(.1, signal.pthread_kill, (me, signal.SIGUSR1)).start()
same(signal.sigwait({signal.SIGUSR1}), signal.SIGUSR1)

# In a worker each of the four gives its result; the handler and its exception come in the main thread.
signal.pthread_sigmask(signal.SIG_SETMASK, [])


def mine(n, frame):
    seen.append(threading.current_thread() is threading.main_thread())
    raise KeyError("main")


def unblock():
    signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGUSR1])
    signal.pthread_kill(threading.get_ident(), signal.SIGUSR1)
    same(signal.sigpending(), {signal.SIGUSR1})
    return signal.pthread_sigmask(signal.SIG_UNBLOCK, [signal.SIGUSR1])


def worker(f, want, other=None):
    """f() in a thread, while other() runs in this one"""
    got, ready = [], threading.Event()

    def body():
        ready.set()
        try:
            got.append(f())
        except BaseException as e:
            got.append(e)

    seen.clear()
    th = threading.Thread(target=body)
    caught = []
    try:
        th.start()
        ready.wait()
        if other:
            time.sleep(.2)
            other(th)
        for _ in range(500):
            time.sleep(.01)
    except KeyError as e:
        caught.append(str(e))
    th.join()
    same((got, caught, seen), ([want], ["'main'"], [True]))


signal.signal(signal.SIGUSR1, mine)
for _ in range(3):
    worker(lambda: signal.raise_signal(signal.SIGUSR1), None)
    worker(lambda: signal.pthread_kill(threading.main_thread().ident, signal.SIGUSR1), None)
    worker(signal.pause, None, lambda th: signal.pthread_kill(th.ident, signal.SIGUSR1))
    worker(unblock, {signal.SIGUSR1})
print("ok")
