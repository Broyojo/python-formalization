"""Differential test of Lib/colorsys.py against lean/PyLean/CoreLibs/Colorsys/.

Usage: python3 difftest/corelibs_colorsys_diff.py [--cases N] [--seed S]

Arguments are floats, ints and objects `S` whose operators write to a log and take their outcome from a tape. All floats are compared by
their bits, NaNs as one value.
"""

import colorsys
import math
import struct

import common

STATE = {}


def bits(x):
    return 0x7FF8000000000000 if x != x else struct.unpack("<Q", struct.pack("<d", x))[0]


def name(x):
    return f"S{x.k}" if type(x) is S else f"f{bits(x)}" if type(x) is float else str(int(x))


def take(line, default):
    STATE["log"].append(line)
    if not STATE["tape"]:
        return default
    o = STATE["tape"].pop(0)
    if o is None:
        raise ValueError("S")
    return dec(o)


class S:
    def __init__(self, k):
        self.k = k

    def __int__(self):
        r = take("int " + name(self), 3)
        return r if type(r) is int else 3

    __hash__ = None


def method(sym, rev, default):
    if rev:
        return lambda self, o: take(name(o) + sym + name(self), default)
    return lambda self, o: take(name(self) + sym + name(o), default)


for n, sym in {"add": "+", "sub": "-", "mul": "*", "truediv": "/", "mod": "%"}.items():
    setattr(S, f"__{n}__", method(sym, False, 1.0))
    setattr(S, f"__r{n}__", method(sym, True, 1.0))
for n, sym in {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "=="}.items():
    setattr(S, f"__{n}__", method(sym, False, 1))


def dec(j):
    if type(j) is dict:
        return struct.unpack("<d", struct.pack("<Q", j["f"]))[0] if "f" in j else S(j["s"])
    return j


def run(c):
    STATE.update(tape=list(c["tape"]), log=[])
    try:
        out = getattr(colorsys, c["fn"].split(".")[1])(*map(dec, c["args"]))
        out = [name(x) for x in (out if type(out) is tuple else (out,) * 3)]
    except Exception as e:
        out = {"exc": type(e).__name__, "msg": str(e.args[0])}
    return {"ok": [out, STATE["log"]]}


FNS = ["rgb_to_yiq", "yiq_to_rgb", "rgb_to_hls", "hls_to_rgb", "rgb_to_hsv", "hsv_to_rgb", "_v"]


def number(rng, wild):
    k = rng.random()
    if k < wild:
        x = rng.choice([math.inf, -math.inf, math.nan, 1e308, -1e308, -0.0, 5e-324, -5e-324, 1e300, 3.5, -1.0, -0.3, 7.25, 1e17, -2.5])
    elif k < 0.35:
        return rng.choice([0, 1, 0, 1, 0, 1, 2, -1, 3, 10**400, -(10**400), 2**53 + 1, 255])
    elif k < 0.6:
        x = rng.randint(0, 12) / 12
    elif k < 0.75:
        x = rng.choice([0.0, 1 / 3, 2 / 3, 0.5, 1 / 6, 1.0, 5 / 6, 0.25])
        for _ in range(rng.randint(0, 3)):
            x = math.nextafter(x, rng.choice([-1, 2]))
    else:
        x = rng.random()
    return {"f": bits(x)}


def gen(rng):
    wild = rng.choice([0, 0, 0.1, 0.4])
    scripted = rng.choice([0, 0, 0, 0.4])
    value = lambda: {"s": rng.randint(0, 5)} if rng.random() < scripted else number(rng, wild)
    args = [value() for _ in range(3)]
    if rng.random() < 0.15:
        args[rng.randrange(3)] = args[rng.randrange(3)]
    tape = [None if rng.random() < 0.04 else rng.choice([value(), number(rng, 0), rng.randint(0, 1)]) for _ in range(rng.randint(0, 40))]
    return {"mod": "corelibs", "fn": "colorsys." + rng.choice(FNS), "args": args, "tape": tape if scripted else []}


if __name__ == "__main__":
    common.main(gen, run)
