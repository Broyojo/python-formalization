"""Differential test of lean/PyLean/MathInt/CmathFns.lean against the `cmath` module.

The model takes the C library as a parameter. It says on stderr which calls it makes; this script asks
the libm of the platform for just these and runs the case again, until no call is missing. The
arguments of the calls are thus those of the model, never computed here.
"""

import argparse
import cmath
import ctypes
import json
import math
import random
import subprocess
import sys

from common import PYDIFF
from mathint_float_diff import b2f, f2b

LIBM = ctypes.CDLL("libm.so.6")
ARITY = {n: 1 for n in "cos sin tan cosh sinh tanh exp log log1p asinh".split()} | {"atan2": 2, "hypot": 2}
for n, k in ARITY.items():
    getattr(LIBM, n).restype = ctypes.c_double
    getattr(LIBM, n).argtypes = [ctypes.c_double] * k

FNS = "sqrt acos acosh asinh asin atanh atan cosh cos sinh sin tanh tan exp log10".split()
MAX, MIN = sys.float_info.max, sys.float_info.min
EDGE = [0.0, 0.0, 1.0, 2.0, 0.5, math.inf, math.inf, math.nan, MAX, MIN, MIN / 2, 5e-324, 1e-310, MAX / 4, MAX / 2, MAX / 5, math.sqrt(MAX / 4), 7e153, 6.6e153,
        math.sqrt(MIN), 1.4e-154, 1e-155, 1e-200, 0.71, 1.73, 0.7, 1.75, math.log(MAX / 4), 708.0, 709.0, 709.5, 710.0, 711.5, 712.0, 745.0, 750.0, math.pi, math.pi / 2, math.pi / 4, 1e-9, 1e300, 1e22]


def number(r):
    k = r.random()
    if k < .5:
        x = r.choice(EDGE)
        while r.random() < .25 and math.isfinite(x):
            x = math.nextafter(x, r.choice([math.inf, -math.inf]))
    elif k < .7:
        x = r.uniform(0, 4)
    elif k < .8:
        x = r.uniform(690, 760)
    elif k < .9:
        x = math.ldexp(r.random(), r.randrange(-1074, 1024))
    else:
        x = b2f(r.getrandbits(64))
    return x if r.random() < .5 else -x


def point(r):
    if r.random() < .12:  # near the unit circle, and near 1 and i
        t, d = r.choice([0, math.pi / 2, math.pi, r.uniform(-4, 4)]), r.choice([1, 1 + 1e-12, .72, 1.7, 1 - 1e-7])
        return complex(d * math.cos(t), d * math.sin(t))
    return complex(number(r), number(r))


class Num:
    """An object with __complex__ or __float__, which may raise; what it does before leaves an errno."""

    def __init__(self, z, how, before):
        self.z, self.how, self.before = z, how, before
        if how == "float":
            self.__class__ = NumF

    def get(self):
        if self.before == 34:
            try:
                math.exp(1000)
            except OverflowError:
                pass
        elif self.before == 33:
            try:
                math.gamma(-1.0)
            except ValueError:
                pass
        if self.how == "raise":
            raise KeyError("k")
        return self.z

    def __complex__(self):
        return self.get()


class NumF(Num):
    __complex__ = None

    def __float__(self):
        return self.get()


def enc(*xs):
    return {"v": [f2b(x) for x in xs]}


def arg(r, c, key):
    """The argument for Python, and what its conversion gives for the model"""
    z = point(r)
    k = r.random()
    if k < .8:
        o = z
    elif k < .86:
        z = complex(z.real, 0.0)
        o = z.real
    elif k < .89:
        o = r.choice([0, 1, -1, 2, True, 10 ** 300])
        z = complex(o, 0.0)
    elif k < .97:
        c["errno"] = r.choice([0, 33, 34])
        o = Num(z, r.choice(["complex", "complex", "raise"]), c["errno"])
        if o.how == "raise":
            c[key] = {"exc": "KeyError", "msg": "'k'"}
            return o
    else:
        o = r.choice(["1", None, 10 ** 400])
        c[key] = {"exc": "OverflowError", "msg": "int too large to convert to float"} if isinstance(o, int) else {"exc": "TypeError", "msg": f"must be real number, not {type(o).__name__}"}
        return o
    c[key] = enc(z.real, z.imag)
    return o


def real(r, c, key):
    x = number(r)
    if r.random() < .05:
        c[key] = {"exc": "KeyError", "msg": "'k'"}
        return Raise()
    c[key] = enc(x)
    return x


class Raise:
    def __float__(self):
        raise KeyError("k")


def case(r, i):
    c = {"mod": "mathint", "id": str(i), "errno": 0, "lib": []}
    k = r.random()
    if k < .8:
        n = r.choice(FNS)
        args = [arg(r, c, "z")]
    elif k < .9:
        n = "log"
        args = [arg(r, c, "z")]
        c["errno"] = 0
        if r.random() < .7:
            args.append(arg(r, c, "w"))
    elif k < .999:
        n = "rect"
        args = [real(r, c, "z"), real(r, c, "w")]
    else:
        n, args = "exec", []
    c["fn"] = "cm." + n
    return c, n, args


def fl(x):
    return "nan" if x != x else f2b(x)


def python(n, args):
    if n == "exec":
        return {"ok": [[k, fl(v), math.copysign(1, v) < 0] if type(v) is float else [k, [fl(v.real), fl(v.imag)], math.copysign(1, v.imag) < 0]
                       for k, v in vars(cmath).items() if type(v) in (float, complex)]}
    try:
        z = getattr(cmath, n)(*args)
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": [fl(z.real), fl(z.imag)]}


def lean(cases):
    """The answers; each call that a case misses is asked of the platform."""
    out, todo = {}, {c["id"]: c for c in cases}
    while todo:
        p = subprocess.run([str(PYDIFF)], input="".join(json.dumps(c) + "\n" for c in todo.values()), capture_output=True, text=True, check=True)
        need = {}
        for line in p.stderr.splitlines():
            _, i, n, *a = line.split()
            need.setdefault(i, set()).add((n, *map(int, a)))
        for i, line in zip(todo, p.stdout.splitlines(), strict=True):
            out[i] = json.loads(line)
        for i, calls in need.items():
            for n, *a in calls:
                todo[i]["lib"].append([n, a, f2b(getattr(LIBM, n)(*map(b2f, a)))])
        todo = {i: todo[i] for i in need}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    r = random.Random(a.seed)
    cases = [case(r, i) for i in range(a.cases)]
    out = lean([c for c, _, _ in cases])
    bad, seen = 0, {}
    for c, n, args in cases:
        y, l = python(n, args), out[c["id"]]
        k = f"{n} {y.get('exc', 'ok')}"
        seen[k] = seen.get(k, 0) + 1
        if y != l:
            bad += 1
            if bad <= 6:
                print("MISMATCH", n, args, json.dumps(c), "\n  python:", y, "\n  lean:  ", l)
    print(dict(sorted(seen.items())))
    print(f"python {sys.version.split()[0]}: {len(cases) - bad}/{len(cases)} agree")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
