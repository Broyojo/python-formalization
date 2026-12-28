"""How the tests of actual values (corelibs_values.py) write a value of Python for the model, and how they make texts."""

import re


class Float(int):
    """A float of integer value"""


class Obj:
    """An object of which the model knows the attributes `fields`; `make()` is the real one."""

    def __init__(self, cls, fields, real=None):
        self.cls, self.fields, self.real = cls, fields, real


class Named:
    """A module or a function, of which the model knows the name"""

    def __init__(self, name):
        self.name = name


def enc(x):
    if x is None or isinstance(x, bool):
        return x
    if isinstance(x, float):
        assert x == int(x), x
        return {"f": int(x)}
    if isinstance(x, int):
        return int(x)
    if isinstance(x, str):
        return {"s": [ord(c) for c in x]}
    if isinstance(x, (bytes, bytearray)):
        return {"b": list(x)}
    if isinstance(x, tuple):
        return {"t": [enc(v) for v in x]}
    if isinstance(x, list):
        return {"l": [enc(v) for v in x]}
    if isinstance(x, dict):
        return {"d": [[enc(k), enc(v)] for k, v in x.items()]}
    if isinstance(x, re.Match):
        return {"m": [[ord(c) for c in x.string], x.start(), x.end(), [enc(g) for g in x.groups()]]}
    if isinstance(x, Obj):
        return {"c": x.cls, "o": [[k, enc(v)] for k, v in x.fields.items()]}
    if isinstance(x, Named):
        return {"name": x.name}
    if x is NotImplemented:
        return {"name": "NotImplemented"}
    raise TypeError(type(x))


def word(rng, pool, most=8):
    return "".join(rng.choice(pool) for _ in range(rng.randrange(most + 1)))


def mutate(rng, s, pool, p=0.4):
    """`s`, sometimes with a character put in, taken out or changed"""
    while rng.random() < p:
        i = rng.randrange(len(s) + 1)
        k = rng.randrange(3)
        s = s[:i] + (rng.choice(pool) if k else "") + s[i + (k != 1):]
    return s
