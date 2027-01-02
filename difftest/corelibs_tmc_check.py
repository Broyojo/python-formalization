"""What the entries time-clocks, time-cpu-clocks, time-clock-ids, time-sleep and time-get-clock-info say, on python3 itself."""

import errno
import signal
import subprocess
import sys
import threading
import time
import types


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


# time-clocks
for name in "time monotonic perf_counter process_time thread_time".split():
    f, g = getattr(time, name), getattr(time, name + "_ns")
    a, b, c, d = g(), f(), g(), f()
    assert type(a) is int and type(b) is float, name
    assert a / 1e9 <= b + 1e-6 and b <= c / 1e9 + 1e-6 and c / 1e9 <= d + 1e-6, (name, a, b, c, d)
    raises(TypeError, "time.%s() takes no arguments (1 given)" % name, f, 1)
    raises(TypeError, "time.%s_ns() takes no arguments (1 given)" % name, g, None)

# time-cpu-clocks: the work of this thread counts for both, the work of another one only for the process, and a sleep for none
t0, p0 = time.thread_time_ns(), time.process_time_ns()
done = time.perf_counter() + .3
th = threading.Thread(target=lambda: [None for _ in iter(lambda: time.perf_counter() < done, False)])
th.start()
th.join()
t1, p1 = time.thread_time_ns() - t0, time.process_time_ns() - p0
assert t1 < 150_000_000 < p1, (t1, p1)
p0 = time.process_time()
time.sleep(.2)
assert time.process_time() - p0 < .1

# time-clock-ids
same([time.CLOCK_REALTIME, time.CLOCK_MONOTONIC, time.CLOCK_MONOTONIC_RAW, time.CLOCK_PROCESS_CPUTIME_ID, time.CLOCK_THREAD_CPUTIME_ID, time.CLOCK_BOOTTIME, time.CLOCK_TAI], [0, 1, 4, 2, 3, 7, 11])
for f in (time.clock_gettime, time.clock_gettime_ns):
    for bad in ("x", None, 1.0, 2**31, -2**31 - 1, 10**5000, [1]):
        raises(TypeError, "clk_id should be integer, not " + type(bad).__name__, f, bad)
    long = type("L" * 300, (), {})()
    raises(TypeError, "clk_id should be integer, not " + "L" * 300, f, long)

    class Bad:
        def __index__(self):
            raise ZeroDivisionError
    raises(TypeError, "clk_id should be integer, not Bad", f, Bad())
    os_error(errno.EINVAL, f, 99)
    os_error(errno.EINVAL, f, 2**31 - 1)
same([type(time.clock_gettime(True)), type(time.clock_gettime_ns(1))], [float, int])
a, b, c = time.clock_gettime_ns(1), time.monotonic_ns(), time.clock_gettime_ns(1)
assert a <= b <= c
a, b, c = time.clock_gettime_ns(0), time.time_ns(), time.clock_gettime_ns(0)
assert a <= b <= c
same(time.clock_getres(1), 1e-9)
os_error(errno.EINVAL, time.clock_getres, 99)
raises(TypeError, "'str' object cannot be interpreted as an integer", time.clock_getres, "x")
raises(TypeError, "clock_getres() takes exactly 1 argument (0 given)", time.clock_getres)
raises(OverflowError, "signed integer is greater than maximum", time.clock_getres, 2**31)
# CLOCK_MONOTONIC cannot be set, by nobody
for f in (time.clock_settime, time.clock_settime_ns):
    os_error(errno.EINVAL, f, 1, 5)
    os_error(errno.EINVAL, f, 99, 5)
    raises(TypeError, "clock_settime() takes exactly 2 arguments (1 given)", f, 1)
    raises(TypeError, None, f, 1, "x")
    raises(OverflowError, None, f, 1, 10**30)
for f in (time.clock_settime, time.clock_settime_ns):
    raises(TypeError, "'str' object cannot be interpreted as an integer", f, "x", 5)
    raises(OverflowError, "signed integer is greater than maximum", f, 2**31, 5)
raises(OverflowError, "signed integer is greater than maximum", time.clock_getres, 2**31)
raises(OverflowError, None, time.sleep, -1e30)
for y in (-2**31, -2147481749):
    raises(OverflowError, "year out of range", time.asctime, (y, 1, 1, 0, 0, 0, 0, 1, 0))
raises(OverflowError, "signed integer is less than minimum", time.asctime, (-2**31 - 1, 1, 1, 0, 0, 0, 0, 1, 0))
for n in (0, 8, 10):
    raises(TypeError, "asctime(): illegal time tuple argument", time.asctime, (0,) * n)
    raises(TypeError, "mktime(): illegal time tuple argument", time.mktime, (0,) * n)
    raises(TypeError, "strftime(): illegal time tuple argument", time.strftime, "", (0,) * n)
raises(TypeError, None, time.clock_settime_ns, 1, 5.0)
os_error(errno.EINVAL, time.clock_settime, 1, 5.5)
raises(ValueError, "Invalid value NaN (not a number)", time.clock_settime, 1, float("nan"))
me = time.pthread_getcpuclockid(threading.get_ident())
same(type(me), int)
a, b, c = time.clock_gettime_ns(me), time.thread_time_ns(), time.clock_gettime_ns(me)
assert a <= b <= c, (a, b, c)
same(time.pthread_getcpuclockid(threading.get_ident() + 2**64), me)
raises(TypeError, None, time.pthread_getcpuclockid, "x")
raises(TypeError, "pthread_getcpuclockid() takes exactly 1 argument (0 given)", time.pthread_getcpuclockid)

# time-sleep
events = []
stop = [None]


def hook(event, args):
    if event == "time.sleep":
        events.append(args)
        if stop[0]:
            raise stop[0]


sys.addaudithook(hook)
for x in (0, 0.0, -0.0, 1e-9, 1e-300, False):
    same(time.sleep(x), None)
    assert events.pop() == (x,)
for x in (-1, -1e-300, -0.5):
    raises(ValueError, "sleep length must be non-negative", time.sleep, x)
    assert events.pop() == (x,)
raises(TypeError, None, time.sleep, "x")
same(events.pop(), ("x",))
raises(ValueError, "Invalid value NaN (not a number)", time.sleep, float("nan"))
raises(OverflowError, None, time.sleep, 1e300)
raises(OverflowError, None, time.sleep, 9223372037)
# the end of the sleep wraps around
os_error(errno.EINVAL, time.sleep, 9223372036)
stop[0] = KeyError("no")
raises(KeyError, "'no'", time.sleep, "x")
stop[0] = None
a = time.monotonic()
time.sleep(.05)
assert time.monotonic() - a >= .05
# a signal does not change the end, an exception of its handler ends it
seen = []
signal.signal(signal.SIGALRM, lambda *a: seen.append(1))
signal.setitimer(signal.ITIMER_REAL, .05, .05)
a = time.monotonic()
time.sleep(.3)
b = time.monotonic() - a
signal.setitimer(signal.ITIMER_REAL, 0)
assert len(seen) >= 3 and .3 <= b < .6, (seen, b)


def handler(*a):
    raise LookupError("signal")


signal.signal(signal.SIGALRM, handler)
signal.setitimer(signal.ITIMER_REAL, .05)
a = time.monotonic()
raises(LookupError, "signal", time.sleep, 5)
assert time.monotonic() - a < 3
# another thread runs while this one sleeps
ran = []
th = threading.Thread(target=lambda: ran.append(time.monotonic()))
th.start()
time.sleep(.2)
b = time.monotonic()
assert ran and ran[0] < b - .1

# time-get-clock-info
want = {"time": ("clock_gettime(CLOCK_REALTIME)", False, True), "monotonic": ("clock_gettime(CLOCK_MONOTONIC)", True, False), "perf_counter": ("clock_gettime(CLOCK_MONOTONIC)", True, False),
        "process_time": ("clock_gettime(CLOCK_PROCESS_CPUTIME_ID)", True, False), "thread_time": ("clock_gettime(CLOCK_THREAD_CPUTIME_ID)", True, False)}
for name, (impl, mono, adj) in want.items():
    i = time.get_clock_info(name)
    same(type(i), types.SimpleNamespace)
    same(list(vars(i)), ["implementation", "monotonic", "adjustable", "resolution"])
    same([i.implementation, i.monotonic, i.adjustable, i.resolution], [impl, mono, adj, 1e-9])
for name in ("", "clock", "Time", "time ", "\u00e9", "time_ns"):
    raises(ValueError, "unknown clock", time.get_clock_info, name)
raises(ValueError, "embedded null character", time.get_clock_info, "time\0")
raises(TypeError, "get_clock_info() argument 1 must be str, not int", time.get_clock_info, 1)
raises(TypeError, "get_clock_info() argument 1 must be str, not bytes", time.get_clock_info, b"time")
raises(UnicodeEncodeError, None, time.get_clock_info, "\ud800")
print("ok")
