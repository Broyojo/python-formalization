"""Differential test of timezone(offset, name) in both twins (`Lib/_pydatetime.py:2462-2475`, `new_timezone` of
`Modules/_datetimemodule.c`; model `Datetime/TzNewObj.lean`) on scripted arguments.

The offset is a timedelta, an instance of a subclass that overrides `__bool__`, `__ge__`, `__le__` or `__repr__` (each logs its call
and may raise, answer NotImplemented or an object that is only true or false), or no timedelta at all, with a `__class__` that may
raise or claim to be one. The name is a str, an instance of a subclass, None, or an object that claims to be a str.
"""

import _datetime
import _pydatetime
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main, py_result  # noqa: E402

MOD = {"py": _pydatetime, "c": _datetime}
LOG = []
DAY = 86400 * 10**6
LONG = "L" * 60


def fields(us):
    d, us = divmod(us, DAY)
    return [d, *divmod(us, 10**6)]


def rand_us(rng):
    r = rng.random()
    if r < 0.2:
        return 0
    if r < 0.6:
        return rng.choice([-1, 1]) * rng.choice([DAY, 10**6, 0, 3600 * 10**6]) + rng.randint(-2, 2)
    return rng.randint(-DAY - DAY // 4, DAY + DAY // 4) if r < 0.9 else rng.randint(-10**9 + 1, 10**9 - 1) * DAY


def gen_case(rng):
    c = {"mod": "datetime", "fn": "tzn_new", "impl": rng.choice(["py", "py", "c"]), "var": rng.randint(0, 3)}
    r = rng.random()
    if r < 0.2:
        c["off"] = {"td": fields(rand_us(rng)), "b": "inh", "g": "inh", "l": "inh"}
    elif r < 0.8:
        h = lambda ks: rng.choice(ks) if rng.random() < 0.6 else "inh"
        o = c["off"] = {"td": fields(rand_us(rng)), "b": h("tfr"), "g": h("tttfnr"), "l": h("tttfnr"), "sub": True, "inhrepr": rng.random() < 0.4}
        if o["inhrepr"]:
            o["repr"] = repr(offset(MOD[c["impl"]], {**o, "b": "inh", "g": "inh", "l": "inh"}, 0))
        else:
            o["repr"] = rng.choice([None, "R{x}%s", "", "\u00e9\u4e00" * rng.randint(1, 80)])
    else:
        lie = rng.random() < 0.4
        o = c["off"] = {"type": rng.choice(["int", "NoneType", "str", LONG, "Fake", "datetime.date"]), "is": "f", "b": "inh", "g": "inh", "l": "inh"}
        if lie or rng.random() < 0.3:
            o |= {"type": rng.choice(["Fake", LONG]), "is": "t" if lie else "r", "b": rng.choice("tttfr"), "g": rng.choice("tttfr"), "l": rng.choice("tttfr")}
        elif o["type"] == "NoneType" and c["impl"] == "c":
            o["type"] = "None"
    if rng.random() < 0.6:
        k = rng.choice(["str", "str", "str", "sub", "None", "int", "bytes", LONG, "lie", "raise"])
        c["name"] = {"type": "Fake" if k in ("lie", "raise") else k, "is": "r" if k == "raise" else "t" if k in ("str", "sub", "lie") else "f",
                     "exact": k in ("str", "sub"), "kind": k}
    return c


class Truth:
    def __init__(self, b):
        self.b = b

    def __bool__(self):
        return self.b


def method(key, h, var):
    def f(self, *args):
        LOG.append(key)
        if h == "r":
            if key != "b" and var == 3:
                class Bad:
                    def __bool__(self):
                        raise RuntimeError(key)
                return Bad()
            raise RuntimeError(key)
        if h == "n":
            return NotImplemented
        b = h == "t"
        return b if key == "b" else [b, int(b), [1] * b, Truth(b)][var]
    return f


def offset(m, o, var):
    if "td" in o:
        if "sub" not in o:
            return m.timedelta(*o["td"])
        ns = {d: method(k, o[k], var) for k, d in (("b", "__bool__"), ("g", "__ge__"), ("l", "__le__")) if o[k] != "inh"}
        if not o["inhrepr"]:
            def rep(self):
                LOG.append("repr")
                if o["repr"] is None:
                    raise RuntimeError("repr")
                return o["repr"]
            ns["__repr__"] = rep
        return type("Sub", (m.timedelta,), ns)(*o["td"])
    if o["is"] == "f":
        return {"int": 5, "NoneType": None, "None": None, "str": "x", "datetime.date": _datetime.date(1, 1, 1)}.get(o["type"], type(o["type"], (), {})())
    return liar(o["type"], m.timedelta, o["is"], {
        "__bool__": method("b", o["b"], var), "__le__": method("l", o["l"], var),
        # `_minoffset <= offset` is answered by timedelta.__le__, which asks for this
        "_getstate": lambda self: (0, 1, 0) if method("g", o["g"], 0)(self) else (-5, 0, 0),
        "__repr__": lambda self: LOG.append("repr") or "FAKE"})


def liar(name, cls, how, ns):
    def get(self):
        if how == "r":
            raise RuntimeError("class")
        return cls
    return type(name, (), {"__class__": property(get), **ns})()


class sub(str):
    pass


def make_name(n):
    k = n["kind"]
    if k in ("lie", "raise"):
        return liar("Fake", str, n["is"], {})
    return {"str": "na\u00efve", "sub": sub("s"), "None": None, "int": 7, "bytes": b"x"}[k] if k != LONG else type(LONG, (), {})()


def run_python(c):
    m = MOD[c["impl"]]
    off = offset(m, c["off"], c["var"])
    args = (off, make_name(c["name"])) if "name" in c else (off,)
    LOG.clear()

    def call():
        t = m.timezone(*args)
        if t is m.timezone.utc:
            return "utc"
        got = t.__getinitargs__()
        assert type(t) is m.timezone and len(got) == len(args) and all(a is b for a, b in zip(got, args))
        return ["new", "named" if len(args) == 2 else "none"]
    r = py_result(call)
    return {"ok": {"r": r, "log": list(LOG)}}


if __name__ == "__main__":
    main(gen_case, run_python)
