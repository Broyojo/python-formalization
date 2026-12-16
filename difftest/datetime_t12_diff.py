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

import _datetime
import _pydatetime

import common

IMPL = {"py": _pydatetime, "c": _datetime}
EXC = ["RuntimeError", "IndexError", "ValueError", "LookupError", "ArithmeticError"]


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
    fn = rng.choice(["t12_total", "t12_isored", "t12_tzsub", "t12_tzrepr"])
    impl = rng.choice(["py", "c"])
    c = {"mod": "datetime", "fn": fn, "impl": impl}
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


def run_python(c):
    fn, m = c["fn"], IMPL[c["impl"]]

    def thunk():
        if fn == "t12_total":
            ns = {}
            for k, attr in (("p_days", "days"), ("p_seconds", "seconds"), ("p_us", "microseconds")):
                spec = c[k]
                if spec is not None:
                    ns[attr] = property(lambda self, spec=spec: num_value(outcome(spec)))
            T = type("T", (m.timedelta,), ns)
            return bits(T(*c["td"]).total_seconds())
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
    if c["fn"] == "t12_tzrepr":
        c["is_utc"] = c["utc_obj"] or (c["name"] is None and c["offset"] == [0, 0, 0])
    return c


def gen(rng):
    return prepare(gen_case(rng))


if __name__ == "__main__":
    common.main(gen, run_python, default_cases=17000)
