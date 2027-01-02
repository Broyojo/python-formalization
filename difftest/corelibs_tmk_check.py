"""What the entries time-struct-time, time-strftime, time-asctime-mktime and time-module-itself say, on python3 itself."""

import os
import subprocess
import sys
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


def zone(name):
    os.environ["TZ"] = name
    same(time.tzset(), None)


BIG = 2**31 - 1
zone("UTC0")

# time-struct-time
t = time.gmtime(0)
same([*t, t.tm_zone, t.tm_gmtoff], [1970, 1, 1, 0, 0, 0, 3, 1, 0, "GMT", 0])
same([tuple(time.gmtime(x))[:6] for x in (-1, -.5, 1.9, True)], [(1969, 12, 31, 23, 59, 59), (1969, 12, 31, 23, 59, 59), (1970, 1, 1, 0, 0, 1), (1970, 1, 1, 0, 0, 1)])
for f in (time.gmtime, time.localtime, time.ctime):
    a, b, c = f(time.time()), f(None), f()
    assert type(a) is type(b) is type(c), f
    raises(TypeError, None, f, "x")
    raises(TypeError, None, f, 1, 2)
    raises(OverflowError, None, f, 10**30)
    raises(ValueError, "Invalid value NaN (not a number)", f, float("nan"))
    raises(OSError, None, f, 2**62)
same(time.gmtime(67767976233532800).tm_year, -2**31)
zone("CET-1CEST,M3.5.0,M10.5.0/3")
t = time.localtime(1750000000)
same([t.tm_zone, t.tm_gmtoff, t.tm_isdst, t.tm_hour, t.tm_wday, t.tm_yday], ["CEST", 7200, 1, 17, 6, 166])
zone("UTC0")
base = (2026, 6, 15, 12, 30, 45, 0, 166, 0)
both = (lambda t: time.strftime("%Y", t)), time.asctime
for f in (*both, time.mktime):
    for bad in (None, list(base), 5, "x"):
        raises(TypeError, "Tuple or struct_time argument required", f, bad)
    raises(TypeError, None, f, base[:8])
    raises(TypeError, None, f, base + (0,))
    raises(TypeError, None, f, base[:8] + (.5,))
    raises(OverflowError, None, f, (2**31,) + base[1:])
    raises(OverflowError, "year out of range", f, (-2**31 + 1899,) + base[1:])


class Sub(tuple):
    pass


same(time.asctime(Sub(base)), "Mon Jun 15 12:30:45 2026")


def put(i, x):
    return base[:i] + (x,) + base[i + 1:]


RANGES = [(1, 0, 12, "month"), (2, 0, 31, "day of month"), (3, 0, 23, "hour"), (4, 0, 59, "minute"), (5, 0, 61, "seconds"), (7, 0, 366, "day of year")]
for f in both:
    for i, lo, hi, what in RANGES:
        f(put(i, lo)), f(put(i, hi))
        for x in (lo - 1, hi + 1, BIG, -BIG):
            raises(ValueError, what + " out of range", f, put(i, x))
    # the first wrong field is the one of the message
    for k in range(len(RANGES) - 1):
        b = put(RANGES[k][0], 400)
        b = b[:RANGES[k + 1][0]] + (400,) + b[RANGES[k + 1][0] + 1:]
        raises(ValueError, RANGES[k][3] + " out of range", f, b)
    for x in (-2, -7, BIG, -2**31):
        raises(ValueError, "day of week out of range", f, put(6, x))
    raises(ValueError, "day of week out of range", f, put(6, -2)[:7] + (400, 0))
same([time.strftime("%w", put(6, x)) for x in (-1, -8, 0, 5, 6, 7, 13)], ["0", "0", "1", "6", "0", "1", "0"])
same(time.strftime("%m %d %j", (2026, 0, 0, 0, 0, 0, 0, 0, 0)), "01 01 001")
# the zone of a struct_time is kept, the one of a tuple is not
s = time.struct_time(base + ("XYZ", 5400))
same(time.strftime("%z", s), "+0130")
same(time.strftime("%Z", s), "XYZ")
same(time.strftime("%z", tuple(s)), "+0000")
raises(TypeError, None, time.strftime, "%z", time.struct_time(base + (5, 0)))
raises(TypeError, None, time.strftime, "%z", time.struct_time(base + ("X", "x")))
same(time.strftime("%z", time.struct_time(base + (None, None))), "+0000")

# time-strftime
raises(TypeError, None, time.strftime, b"%Y")
raises(TypeError, None, time.strftime)
raises(TypeError, None, time.strftime, "%Y", base, 1)
same(time.strftime(""), "")
same(time.strftime("%Y-%m-%d", base), "2026-06-15")
same(time.strftime("\u00e9%Y\u20ac \0%H%%\U0001f600", base), "\u00e9" + "2026\u20ac \0" + "12%\U0001f600")
same(time.strftime("a\0b%Y", base), "a\0b2026")
same(time.strftime("\u00e9Y%Y", base), "\u00e9Y2026")
same(time.strftime("%\u00e9", base), "%\u00e9")
same(time.strftime("%", base), "%")
same(time.strftime("%\0Y", base), "%\0Y")
same(time.strftime("\ud800%Y", base), "\ud8002026")
same(time.strftime("%2000Y", base), "0" * 1996 + "2026")
same(time.strftime("%300Y" * 5, base), ("0" * 296 + "2026") * 5)
same([time.strftime("%p", put(3, h)) for h in (1, 13)], ["AM", "PM"])
# 256 times the length is the limit: the text is longer than the buffer may be
same(time.strftime("%99999Y", base), "")
same(time.strftime("%Z", put(8, 9)[:9]), time.strftime("%Z", put(8, 1)))
assert time.strftime("%Y") in (str(time.localtime().tm_year), str(time.localtime(time.time() - 1).tm_year))
same(time.strptime("2026", "%Y").tm_year, 2026)
raises(TypeError, None, time.strptime)
raises(ValueError, "time data 'x' does not match format '%Y'", time.strptime, "x", "%Y")
import _strptime
old = _strptime._strptime_time
_strptime._strptime_time = lambda *a: ("told", a)
same(time.strptime(1, 2, 3), ("told", (1, 2, 3)))
_strptime._strptime_time = old

# time-asctime-mktime
same(time.asctime((1998, 6, 6, 16, 26, 11, 5, 157, 0)), "Sat Jun  6 16:26:11 1998")
same(time.asctime((-5, 12, 31, 1, 2, 3, 6, 1, 0)), "Sun Dec 31 01:02:03 -5")
same(time.asctime((2**31 - 1, 1, 1, 0, 0, 0, 0, 1, 0)), "Mon Jan  1 00:00:00 2147483647")
raises(TypeError, "asctime expected at most 1 argument, got 2", time.asctime, base, base)
same(len(time.asctime()), 24)
same(time.ctime(0), "Thu Jan  1 00:00:00 1970")
days = [time.asctime(put(6, i))[:3] for i in range(7)]
same(days, "Mon Tue Wed Thu Fri Sat Sun".split())
same([time.asctime(put(1, i))[4:7] for i in range(1, 13)], "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split())
same(time.mktime((1970, 1, 1, 0, 0, 0, 0, 0, 0)), 0.0)
same(time.mktime((1969, 12, 31, 23, 59, 59, 0, 0, 0)), -1.0)
same(time.mktime((1970, 13, 40, 25, 70, 99, 99, 999, 0)), time.mktime((1971, 2, 10, 2, 11, 39, 0, 0, 0)))
raises(OverflowError, "mktime argument out of range", time.mktime, (BIG, BIG, BIG, BIG, BIG, BIG, 0, 0, 0))
raises(TypeError, None, time.mktime)
for x in (0, 1750000000, -10**9, 2**40):
    same(time.mktime(time.localtime(x)), float(x))

# time-module-itself
for tz, want in [("UTC0", (0, 0, 0, ("UTC", "UTC"))), ("CET-1CEST,M3.5.0,M10.5.0/3", (-3600, -7200, 1, ("CET", "CEST"))), ("EST5EDT,M3.2.0,M11.1.0", (18000, 14400, 1, ("EST", "EDT"))),
                 ("AEST-10AEDT,M10.1.0,M4.1.0/3", (-36000, -39600, 1, ("AEST", "AEDT"))), ("<abcdefghijkl>3", (10800, 10800, 0, ("abcdefghi",) * 2))]:
    zone(tz)
    same((time.timezone, time.altzone, time.daylight, time.tzname), want)
zone("UTC0")
mod = type(sys)("time")
sys.modules["time"] = mod
time.tzset()
sys.modules["time"] = time
same(list(vars(mod))[-4:], ["timezone", "altzone", "daylight", "tzname"])
sys.modules["time"] = None
raises(ModuleNotFoundError, "import of time halted; None in sys.modules", time.tzset)
sys.modules["time"] = time
raises(TypeError, "time.tzset() takes no arguments (1 given)", time.tzset, 1)
same([time._STRUCT_TM_ITEMS, time.struct_time.n_fields, time.struct_time.__name__, time.struct_time.__module__, time.__name__], [11, 11, "struct_time", "time", "time"])
names = [n for n in vars(time) if not n.startswith("__")]
i = names.index("timezone")
same(names[i:], "timezone altzone daylight tzname CLOCK_REALTIME CLOCK_MONOTONIC CLOCK_MONOTONIC_RAW CLOCK_PROCESS_CPUTIME_ID CLOCK_THREAD_CPUTIME_ID CLOCK_BOOTTIME CLOCK_TAI _STRUCT_TM_ITEMS struct_time".split())
del sys.modules["time"]
import time as again
assert again is not time and again.struct_time is not time.struct_time
same(type(again.gmtime(0)), again.struct_time)
print("ok")
