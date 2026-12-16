"""Differential test for the `Lib/_pydatetime.py` rows modelled in lean/PyLean/Datetime/T12*.lean
(`"fn": "t12_..."`): timedelta.total_seconds, IsoCalendarDate.__reduce__,
timezone.__init_subclass__ and timezone.__repr__, timedelta.__new__ on floats, date/time
strftime, tzinfo.fromutc, datetime._fromtimestamp / fromtimestamp / utcfromtimestamp and
datetime.timestamp. Each case names its twin (`"impl": "py"` is _pydatetime, `"c"` _datetime).

Usage: python3 difftest/datetime_t12_diff.py [--cases N] [--seed S]
"""

import builtins
import math
import struct
import sys
import time

import _datetime
import _pydatetime

import common

IMPL = {"py": _pydatetime, "c": _datetime}
EXC = ["RuntimeError", "IndexError", "ValueError", "LookupError", "ArithmeticError"]

# The C library's strftime as both twins see it: `time.strftime`, looked up at call time (C imports
# `time.strftime` per call, Modules/_datetimemodule.c:1897; Python calls `_time.strftime`). The
# century probes are primed first so they run on the real one; during a case it is `fake_strftime`,
# which the Lean handler mirrors (`fakeLib`).
REAL_STRFTIME = time.strftime
_pydatetime._need_normalize_century()
_datetime.date(99, 1, 1).strftime("%Y")
NORM = bool(_pydatetime._normalize_century)


def fake_strftime(fmt, tt=None):
    if fmt == "%G":
        return REAL_STRFTIME(fmt, tt)
    if "!" in fmt:
        raise ValueError("fake")
    return "LIB(" + fmt + ")" + ",".join(str(x) for x in tuple(tt))


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def raiser(spec):
    return getattr(builtins, spec[1])(spec[2])


def outcome(spec):
    """The value of a `["ok", v]` outcome, or raise a `["raise", cls, msg]` one."""
    if spec[0] == "ok":
        return spec[1]
    raise raiser(spec)


def rand_exc(rng):
    return ["raise", rng.choice(EXC), rng.choice(["boom", "", "x y"])]


def rand_delta(rng):
    d = rng.choice([0, 1, -1, 2, 999999999, -999999999, 999999998, 933969, rng.randint(-999999999, 999999999),
                    rng.randint(-1000, 1000)])
    s = rng.choice([0, 1, 86399, 3600, rng.randrange(86400)])
    us = rng.choice([0, 1, 999999, 500000, rng.randrange(10**6)])
    return [d, s, us]


def rand_num(rng):
    if rng.random() < 0.5:
        return ["i", rng.choice([0, 1, -1, 2, 10**20, -10**20, 10**400, 2**1024, -2**1024, 2**53 + 1,
                                 rng.randint(-10**9, 10**9)])]
    x = rng.choice([0.0, -0.0, 0.5, 2.5, -1.5, 1e-7, 1e300, -1e300, float("inf"), float("-inf"), float("nan"),
                    rng.uniform(-1e9, 1e9), 5e-324])
    return ["f", bits(x)]


def num_value(n):
    return n[1] if n[0] == "i" else unbits(n[1])


def gen_case(rng):
    fn = rng.choice(["t12_total", "t12_isored", "t12_tzsub", "t12_tzrepr", "t12_dstrf", "t12_dstrf",
                     "t12_tstrf", "t12_fromutc", "t12_fromutc"])
    impl = rng.choice(["py", "c"])
    c = {"mod": "datetime", "fn": fn, "impl": impl}
    if fn in ("t12_dstrf", "t12_tstrf"):
        return gen_strf(rng, c)
    if fn == "t12_fromutc":
        return gen_fromutc(rng, c)
    if fn == "t12_total":
        c["td"] = rand_delta(rng)
        for k in ("p_days", "p_seconds", "p_us"):
            r = rng.random()
            c[k] = None if r < 0.6 else rand_exc(rng) if r < 0.7 else ["ok", rand_num(rng)]
        if any(c[k] is not None and c[k][0] == "ok" and c[k][1][0] == "i" and abs(c[k][1][1]) > 10**300
               for k in ("p_days", "p_seconds", "p_us")) and rng.random() < 0.5:
            c["p_days"] = None
    elif fn == "t12_isored":
        c["items"] = [rng.randint(-5, 10000), rng.randint(-1, 60), rng.randint(-1, 8)]
        r = rng.random()
        c["iter"] = None if impl == "c" or r < 0.5 else rand_exc(rng) if r < 0.7 else \
            ["ok", [rng.randint(0, 9) for _ in range(rng.randint(0, 4))]]
    elif fn == "t12_tzsub":
        c["setnames"] = [rng.choice([None, None, ["ok", None], rand_exc(rng)]) for _ in range(rng.randint(0, 3))]
        c["kw"] = rng.sample(["foo", "cls", "clss", "x", "abc", "c"], rng.choice([0, 0, 1, 2]))
    else:
        c["offset"] = rng.choice([[0, 0, 0], [-1, 68400, 0], [0, 3600, 0], [-1, 86399, 999999], [0, 1, 0],
                                  [0, 0, 1], [0, 19800, 0], [-1, 0, 1], [0, 86399, 999999]])
        c["name"] = rng.choice([None, None, "EST", "", "UTC", "a'b", 'a"b', "a'\"b", "\\", "tab\there", "\x01"])
        c["off_repr"] = None if rng.random() < 0.7 else rand_exc(rng) if rng.random() < 0.5 else \
            ["ok", rng.choice(["TREPR", "", "x(y)"])]
        c["name_repr"] = None if c["name"] is None or rng.random() < 0.7 else \
            rand_exc(rng) if rng.random() < 0.5 else ["ok", rng.choice(["SREPR", ""])]
        c["utc_obj"] = c["offset"] == [0, 0, 0] and c["name"] is None and c["off_repr"] is None and rng.random() < 0.5
        if impl == "py" and rng.random() < 0.2:
            c["module"] = rng.choice(["mod", "datetime", "_pydatetime", ""])
    return c


STRF_PIECES = ["%Y", "%G", "%F", "%C", "%f", "%z", "%:z", "%Z", "%:", "%:x", "%%", "%a", "%H", "%M", "abc",
               "!", "%", "%%f", "%:%Z", "\u00e9", "%j", "%w", "%%Z", " ", "%:Z"]


def rand_off_outcome(rng):
    r = rng.random()
    if r < 0.15:
        return rand_exc(rng)
    if r < 0.35:
        return ["ok", None]
    return ["ok", rng.choice([0, 3600 * 10**6, -3600 * 10**6, 1, -1, 86399999999, -86399999999,
                              86400 * 10**6, 19800 * 10**6, 90 * 10**6, rng.randint(-10**11, 10**11)])]


def rand_tz(rng):
    r = rng.random()
    if r < 0.35:
        return None
    if r < 0.65:
        return ["tz", rng.choice([0, 3600 * 10**6, -18000 * 10**6, 1, -86399999999, 19800 * 10**6]),
                rng.choice([None, "EST", "a%b", "", "%Z"])]
    n = rng.random()
    name = rand_exc(rng) if n < 0.15 else ["ok", None] if n < 0.35 else ["ok", 5] if n < 0.45 else \
        ["ok", rng.choice(["N", "x%y", "%%", ""])]
    return ["custom", rand_off_outcome(rng), rand_off_outcome(rng), name]


def gen_strf(rng, c):
    c["fmt"] = "".join(rng.choice(STRF_PIECES) for _ in range(rng.randint(0, 5)))
    c["tz"] = rand_tz(rng)
    c["norm"] = NORM
    if c["fn"] == "t12_tstrf":
        c["v"] = [rng.randint(0, 23), rng.randint(0, 59), rng.randint(0, 59),
                  rng.choice([0, 1, 999999, rng.randrange(10**6)])]
        c["gyear"] = 1900
        return c
    c["kind"] = rng.choice(["date", "dt"])
    y = rng.choice([1, 9, 99, 999, 1000, 1900, 2020, 9999, rng.randint(1, 999), rng.randint(1000, 9999)])
    c["v"] = [y, rng.randint(1, 12), rng.randint(1, 28), rng.randint(0, 23), rng.randint(0, 59),
              rng.randint(0, 59), rng.choice([0, 7, rng.randrange(10**6)])]
    if c["kind"] == "date":
        c["tz"] = None
    r = rng.random()
    if r < 0.15:
        c["tt_override"] = rand_exc(rng)
    elif r < 0.35:
        oy = rng.choice([5, 999, 1999])
        c["tt_override"] = ["ok", [oy, 3, 4, 5, 6, 7, 2, 63, rng.choice([-1, 0, 1])]]
    else:
        c["tt_override"] = None
    return c


def gyear_of(c, m):
    """`int(time.strftime('%G', timetuple))` for the tuple the case's strftime sees (the
    environment's answer, read from the real C library)."""
    if c["fn"] != "t12_dstrf":
        return 0
    if c["tt_override"] is not None:
        if c["tt_override"][0] != "ok":
            return 0
        tt = tuple(c["tt_override"][1])
    else:
        v = c["v"]
        tt = tuple(m.date(*v[:3]).timetuple())
        if c["kind"] == "dt":
            tt = tt[:3] + (v[3], v[4], v[5]) + tt[6:]
    try:
        return int(REAL_STRFTIME("%G", tt))
    except Exception:
        return 0


def make_tz(m, spec):
    if spec is None:
        return None
    if spec[0] == "tz":
        off = m.timedelta(microseconds=spec[1])
        return m.timezone(off) if spec[2] is None else m.timezone(off, spec[2])
    _, u, d, n = spec

    def off(o):
        v = outcome(o)
        return None if v is None else m.timedelta(microseconds=v)
    return type("TZ", (m.tzinfo,), {"utcoffset": lambda self, dt: off(u), "dst": lambda self, dt: off(d),
                                    "tzname": lambda self, dt: outcome(n)})()


def run_strf(c, m):
    v = c["v"]
    tz = make_tz(m, c["tz"])
    if c["fn"] == "t12_tstrf":
        obj = m.time(*v, tzinfo=tz)
    else:
        base = m.date if c["kind"] == "date" else m.datetime
        ns = {}
        if c["tt_override"] is not None:
            spec = c["tt_override"]
            ns["timetuple"] = lambda self, spec=spec: tuple(outcome(spec))
        cls = type("S", (base,), ns) if ns else base
        obj = cls(*v[:3]) if c["kind"] == "date" else cls(*v, tzinfo=tz)
    time.strftime = fake_strftime
    try:
        return obj.strftime(c["fmt"])
    finally:
        time.strftime = REAL_STRFTIME


HOUR = 3600 * 10**6


def rand_fu_off(rng):
    r = rng.random()
    if r < 0.08:
        return rand_exc(rng)
    if r < 0.14:
        return ["ok", None]
    if r < 0.17:
        return ["ok", rng.choice([86400 * 10**6, -86400 * 10**6, 10**12])]
    return ["ok", rng.choice([0, HOUR, -HOUR, 2 * HOUR, HOUR // 2, -HOUR // 2, 86399999999, -86399999999,
                              23 * HOUR, -23 * HOUR, 1, -1, 19800 * 10**6, rng.randint(-86399999999, 86399999999)])]


def gen_fromutc(rng, c):
    if rng.random() < 0.05:
        c.update(v=None, own=True, u=["ok", 0], d0=["ok", 0], d1=["ok", 0])
        return c
    y = rng.choice([1, 9999, 2020, 1970, rng.randint(1, 9999)])
    mo = 12 if y == 9999 and rng.random() < 0.7 else 1 if y == 1 and rng.random() < 0.7 else rng.randint(1, 12)
    d = 31 if mo == 12 and rng.random() < 0.5 else 1 if rng.random() < 0.3 else rng.randint(1, 28)
    c["v"] = [y, mo, d, rng.choice([0, 23, rng.randint(0, 23)]), rng.randint(0, 59), rng.randint(0, 59),
              rng.choice([0, 999999, rng.randrange(10**6)]), rng.choice([0, 0, 1])]
    c["own"] = rng.random() < 0.95
    c["u"] = rand_fu_off(rng)
    c["d0"] = c["u"] if rng.random() < 0.3 else rand_fu_off(rng)
    c["d1"] = c["d0"] if rng.random() < 0.4 else rand_fu_off(rng)
    return c


def run_fromutc(c, m):
    calls = [0]

    def off(spec):
        v = outcome(spec)
        return None if v is None else m.timedelta(microseconds=v) if isinstance(v, int) else v

    class TZ(m.tzinfo):
        def utcoffset(self, dt):
            return off(c["u"])

        def dst(self, dt):
            n = calls[0]
            calls[0] += 1
            return off(c["d0"] if n == 0 else c["d1"])

    tz = TZ()
    if c["v"] is None:
        r = tz.fromutc(m.date(2020, 1, 1))
    else:
        v = c["v"]
        r = tz.fromutc(m.datetime(*v[:7], tzinfo=tz if c["own"] else TZ(), fold=v[7]))
    return [r.year, r.month, r.day, r.hour, r.minute, r.second, r.microsecond, r.fold]


def run_python(c):
    fn, m = c["fn"], IMPL[c["impl"]]
    if fn == "t12_fromutc":
        return common.py_result(lambda: run_fromutc(c, m))
    if fn in ("t12_dstrf", "t12_tstrf"):
        return common.py_result(lambda: run_strf(c, m))

    def thunk():
        if fn == "t12_total":
            ns = {}
            for k, attr in (("p_days", "days"), ("p_seconds", "seconds"), ("p_us", "microseconds")):
                spec = c[k]
                if spec is not None:
                    ns[attr] = property(lambda self, spec=spec: num_value(outcome(spec)))
            T = type("T", (m.timedelta,), ns)
            return repr(T(*c["td"]).total_seconds())
        if fn == "t12_isored":
            cls = type(m.date(2020, 1, 1).isocalendar())
            obj = cls(*c["items"])
            if c["iter"] is not None:
                spec = c["iter"]
                S = type("S", (cls,), {"__iter__": lambda self, spec=spec: iter(outcome(spec))})
                obj = S(*c["items"])
            r = obj.__reduce__()
            assert r[0] is tuple and len(r[1]) == 1 and type(r[1][0]) is tuple
            return [r[0].__name__, [["tuple", list(r[1][0])]]]
        if fn == "t12_tzsub":
            ns = {}
            for i, spec in enumerate(c["setnames"]):
                if spec is None:
                    ns[f"a{i}"] = i
                else:
                    ns[f"a{i}"] = type("D", (), {"__set_name__": lambda self, o, n, spec=spec: outcome(spec)})()
            kw = {k: 1 for k in c["kw"]}
            type("X", (m.timezone,), ns, **kw)
            return None
        if fn == "t12_tzrepr":
            offv = m.timedelta(*c["offset"])
            if c["off_repr"] is not None:
                spec = c["off_repr"]
                offv = type("T", (m.timedelta,), {"__repr__": lambda self, spec=spec: outcome(spec)})(*c["offset"])
            if c["name"] is None:
                z = m.timezone.utc if c["utc_obj"] else m.timezone(offv)
            else:
                nm = c["name"]
                if c["name_repr"] is not None:
                    spec = c["name_repr"]
                    nm = type("S", (str,), {"__repr__": lambda self, spec=spec: outcome(spec)})(nm)
                z = m.timezone(offv, nm)
            if "module" not in c:
                return repr(z)
            old = m.timezone.__module__
            m.timezone.__module__ = c["module"]
            try:
                return repr(z)
            finally:
                m.timezone.__module__ = old
        raise AssertionError(fn)

    return common.py_result(thunk)


def prepare(c):
    """Fields the model needs that follow from the Python-side construction (not results):
    the `timezone` constructor returns `timezone.utc` for a zero offset without a name."""
    if c["fn"] == "t12_dstrf":
        c["gyear"] = gyear_of(c, IMPL[c["impl"]])
    if c["fn"] == "t12_tzrepr":
        c["is_utc"] = c["utc_obj"] or (c["name"] is None and c["offset"] == [0, 0, 0])
    return c


def gen(rng):
    return prepare(gen_case(rng))


if __name__ == "__main__":
    common.main(gen, run_python, default_cases=17000)
